module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Barry, "$d$-orthogonal polynomials,
   Fuss-Catalan matrices and lattice paths", arXiv:2505.16718, https://arxiv.org/abs/2505.16718.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16718.GeneralizedCatalan
public import Papers.arxiv_2505_16718.RiordanCharacterization

import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Pre-Fuss–Catalan–Riordan Arrays and Fuss–Catalan Matrices

This module formalizes Sections 5, 6, and 7 of Paul Barry, *$d$-orthogonal polynomials,
Fuss-Catalan matrices and lattice paths* (`arXiv:2505.16718v1`), under standard Lean axioms.

## Main declarations

- **Pre-Fuss–Catalan–Riordan general term via Lagrange inversion**:
  `mul_preFussCatalanRiordan_entry_eq_two_genBinomInt`,
  `mul_preFussCatalanRiordan_entry_eq_genBinomInt`,
  `dvd_mul_choose_preFussCatalan`, `preFussCatalanRiordan_entry_natCast`,
  `preFussCatalanRiordan_entry_algebra`.
- **Fuss–Catalan matrices, canonical factorizations, and right binomial transform**:
  `fussCatalanMatrix`, `unitShiftFussCatalanRiordan`, `aSeriesActionRiordan`,
  `fussCatalanRiordan_eq_mul_unitShift`, `fussCatalanRiordan_eq_inv_mul_unitShift`,
  `fussCatalanRiordan_three_eq_inv_mul_unitShift`, `fussCatalanRiordan_four_eq_inv_mul_unitShift`,
  `aSeries_unitShiftFussCatalanRiordan_eq`, `aSeriesActionRiordan_ltMulVec_zpow_oneAddXUnit`,
  `mulPascalTranspose_preFussCatalanRiordan`, `mulPascalTranspose_inv_invPreFussCatalanRiordan`,
  `fussCatalanMatrix_natCast_eq_sum_choose`,
  `mulPascalTranspose_preFussCatalanRiordan_four_ne_three`.
- **General-case closed forms and concrete matrix / production-matrix tables**:
  `mul_fussCatalanMatrix_eq_genBinomInt`, `mul_fussCatalanRiordan_entry_eq_genBinomInt`,
  `dvd_mul_choose_fussCatalanMatrix`, `dvd_mul_choose_fussCatalanRiordan`,
  `fussCatalanMatrix_natCast_apply`, `fussCatalanRiordan_natCast_entry`,
  `ternary_and_quaternary_matrix_tables`,
  `fussCatalanRiordan_leadPrincipal_tables`, `fussCatalanRiordan_productionMatrix_tables`,
  `preFussCatalanRiordan_leadPrincipal_tables`, `preFussCatalanRiordan_productionMatrix_tables`,
  `erratum_lines_547_754_int`.

## Source correspondence

- Section 5, lines 430–445 (Proposition 13):
  `mul_preFussCatalanRiordan_entry_eq_two_genBinomInt`,
  `mul_preFussCatalanRiordan_entry_eq_genBinomInt`, `dvd_mul_choose_preFussCatalan`,
  `preFussCatalanRiordan_entry_natCast`, `preFussCatalanRiordan_entry_algebra`.
- Section 6, lines 446–631 (Propositions 14, 15, 16, 17):
  `fussCatalanMatrix`, `unitShiftFussCatalanRiordan`, `fussCatalanRiordan_eq_mul_unitShift`,
  `fussCatalanRiordan_three_eq_inv_mul_unitShift`, `fussCatalanRiordan_four_eq_inv_mul_unitShift`,
  `aSeries_unitShiftFussCatalanRiordan_eq`, `aSeriesActionRiordan_ltMulVec_zpow_oneAddXUnit`,
  `mulPascalTranspose_preFussCatalanRiordan`, `fussCatalanMatrix_natCast_eq_sum_choose`,
  `ternary_and_quaternary_matrix_tables`.
- Section 7, lines 633–801:
  `mul_fussCatalanMatrix_eq_genBinomInt`, `mul_fussCatalanRiordan_entry_eq_genBinomInt`,
  `fussCatalanMatrix_natCast_apply`, `fussCatalanRiordan_natCast_entry`,
  `fussCatalanRiordan_leadPrincipal_tables`, `fussCatalanRiordan_productionMatrix_tables`,
  `preFussCatalanRiordan_leadPrincipal_tables`, `preFussCatalanRiordan_productionMatrix_tables`,
  `erratum_lines_547_754_int`.

## Formalization Notes

- In Section 6, line 621, the prose preceding Proposition 17 writes
  $\left(\frac{1}{1+x}, \frac{x}{(1+x)^{r+1}}\right)^{-1}$ for the left factor before multiplying by
  $\mathbf{B}^T$, whereas line 622 and Proposition 17 (line 623) use the exponent $r$, i.e.,
  $\left(\frac{1}{1+x}, \frac{x}{(1+x)^r}\right)^{-1}$. The inequality for exponent $r + 1$ at
  $r = 3$ is witnessed in `mulPascalTranspose_preFussCatalanRiordan_four_ne_three`, and the exact
  identity for exponent $r$ is proved in `mulPascalTranspose_preFussCatalanRiordan` and
  `mulPascalTranspose_inv_invPreFussCatalanRiordan`.
- Minor typographical slips appear in displayed numerical tables (row $6$, columns $2$–$3$ of the
  $r = 4$ Fuss–Catalan table on line 547, and column $1$, rows $3$–$4$ of the $r = 4$
  pre-Fuss–Catalan table on lines 754–755). Witnessed in `erratum_lines_547_754_int` and repaired in
  `ternary_and_quaternary_matrix_tables` and `preFussCatalanRiordan_leadPrincipal_tables`.
-/

@[expose] public section

namespace Papers.arxiv_2505_16718

open scoped PowerSeries

/-! ### 1. General Pre-Fuss–Catalan–Riordan Matrix via Lagrange Inversion -/

private theorem succ_mul_genBinomInt_succ (N : ℤ) (j : ℕ) :
    ((j + 1 : ℕ) : ℤ) * genBinomInt N (j + 1) = N * genBinomInt (N - 1) j := by
  have hj : (j.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  apply mul_left_cancel₀ hj
  have h1 : (j.factorial : ℤ) * (((j + 1 : ℕ) : ℤ) * genBinomInt N (j + 1)) =
      ((j + 1).factorial : ℤ) * genBinomInt N (j + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; ring
  rw [h1, factorial_mul_genBinomInt, Finset.prod_range_succ']
  have hprod : ∏ x ∈ Finset.range j, (N - ((x + 1 : ℕ) : ℤ)) =
      ∏ x ∈ Finset.range j, (N - 1 - (x : ℤ)) :=
    Finset.prod_congr rfl fun x _ ↦ by push_cast; ring
  rw [hprod, ← factorial_mul_genBinomInt (N - 1) j, Nat.cast_zero, sub_zero]
  ring

private theorem succ_mul_genBinomInt_succ_eq_sub (N : ℤ) (j : ℕ) :
    ((j + 1 : ℕ) : ℤ) * genBinomInt N (j + 1) = (N - (j : ℤ)) * genBinomInt N j := by
  have hj : (j.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  apply mul_left_cancel₀ hj
  have h1 : (j.factorial : ℤ) * (((j + 1 : ℕ) : ℤ) * genBinomInt N (j + 1)) =
      ((j + 1).factorial : ℤ) * genBinomInt N (j + 1) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; ring
  rw [h1, factorial_mul_genBinomInt, Finset.prod_range_succ, ← factorial_mul_genBinomInt N j]
  ring

private theorem preFussCatalanRiordan_f_eq_lagrangeSeries (R : Type*) [CommRing R] (r : ℤ) :
    (preFussCatalanRiordan R r).f =
      PowerSeries.lagrangeSeries (((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧))
        (isUnit_constantCoeff_zpow_oneAddXUnit R r) := by
  have h1 := fussCatalanSeries_eq R r
  have h2 := fussCatalanSeries_def R r
  rw [preFussCatalanRiordan_f]
  linear_combination h2 - h1

private theorem map_preFussCatalanRiordan_entry {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : ℤ) (n k : ℕ) :
    φ ((preFussCatalanRiordan R r).entry n k) = (preFussCatalanRiordan S r).entry n k := by
  simp only [Combinatorics.RiordanArray.entry_def, ← PowerSeries.coeff_map, map_mul, map_pow,
    preFussCatalanRiordan_g, preFussCatalanRiordan_f, map_fussCatalanSeries, PowerSeries.map_X,
    map_zpow_fussCatalanUnit]

/-- **Division-free Lagrange-inversion two-binomial formula for `preFussCatalanRiordan`.**
Over any commutative ring `R`, for all `r : ℤ`, `n ≥ 1`, and `k : ℕ`,
`n * τ_{n, k}` decomposes as `(k + 1) * binom(r * n, n - k - 1) + k * binom(r * n, n - k)`
with exact upper-triangular range guards. -/
theorem mul_preFussCatalanRiordan_entry_eq_two_genBinomInt (R : Type*) [CommRing R] (r : ℤ)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : R) * (preFussCatalanRiordan R r).entry n k =
      (if k + 1 ≤ n then ((k + 1 : ℕ) : R) * (genBinomInt (r * (n : ℤ)) (n - k - 1) : R) else 0) +
        (if k ≤ n then (k : R) * (genBinomInt (r * (n : ℤ)) (n - k) : R) else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let φ : R⟦X⟧ := ((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧)
  have hφ : IsUnit (PowerSeries.constantCoeff φ) := isUnit_constantCoeff_zpow_oneAddXUnit R r
  let T : R⟦X⟧ := PowerSeries.lagrangeSeries φ hφ
  have hTs : PowerSeries.HasSubst T := PowerSeries.hasSubst_lagrangeSeries φ hφ
  let G : R⟦X⟧ := PowerSeries.X ^ (k + 1) + PowerSeries.X ^ k
  have hGT : G.subst T = (preFussCatalanRiordan R r).g * (preFussCatalanRiordan R r).f ^ k := by
    rw [PowerSeries.subst_add hTs, PowerSeries.subst_pow hTs, PowerSeries.subst_pow hTs,
      PowerSeries.subst_X hTs, preFussCatalanRiordan_g, fussCatalanSeries_def,
      preFussCatalanRiordan_f_eq_lagrangeSeries]
    change T ^ (k + 1) + T ^ k = (1 + T) * T ^ k
    rw [pow_succ']
    ring
  have hpow : φ ^ (m + 1) = ((oneAddXUnit R ^ (r * ((m + 1 : ℕ) : ℤ)) : R⟦X⟧ˣ) : R⟦X⟧) := by
    change (((oneAddXUnit R ^ r) ^ (m + 1) : R⟦X⟧ˣ) : R⟦X⟧) = _
    rw [← zpow_natCast _ (m + 1), ← zpow_mul]
  have hlag := PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries φ G hφ m
  rw [nsmul_eq_mul, hGT, ← Combinatorics.RiordanArray.entry_def, hpow] at hlag
  rw [hlag]
  cases k with
  | zero =>
    have hdG : d⁄dX G = 1 := by
      change d⁄dX (PowerSeries.X ^ 1 + PowerSeries.X ^ 0 : R⟦X⟧) = 1
      rw [pow_one, pow_zero, map_add, PowerSeries.derivative_X, PowerSeries.derivative_one,
        add_zero]
    rw [hdG, one_mul, coeff_zpow_oneAddXUnit]
    simp
  | succ j =>
    have hdG : d⁄dX G =
        (j + 2) • PowerSeries.X ^ (j + 1) + (j + 1) • PowerSeries.X ^ j := by
      change d⁄dX (PowerSeries.X ^ (j + 2) + PowerSeries.X ^ (j + 1) : R⟦X⟧) = _
      rw [map_add, PowerSeries.derivative_pow, PowerSeries.derivative_pow,
        PowerSeries.derivative_X, mul_one, mul_one, Nat.add_sub_cancel,
        show j + 2 - 1 = j + 1 by omega, ← nsmul_eq_mul, ← nsmul_eq_mul]
    rw [hdG, add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_nsmul, map_nsmul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
      coeff_zpow_oneAddXUnit, coeff_zpow_oneAddXUnit, nsmul_eq_mul, nsmul_eq_mul]
    have hcond1 : (j + 1 ≤ m) ↔ (j + 1 + 1 ≤ m + 1) := by omega
    have hcond2 : (j ≤ m) ↔ (j + 1 ≤ m + 1) := by omega
    have hsub1 : m - (j + 1) = m + 1 - (j + 1) - 1 := by omega
    have hsub2 : m - j = m + 1 - (j + 1) := by omega
    simp only [hcond1, hcond2, hsub1, hsub2]
    split_ifs <;> simp <;> ring

/-- **Cleared-denominator general-term identity for `preFussCatalanRiordan`.**
Over every commutative ring `R`, for every `r : ℤ` and all `k ≤ n`,
`((r - 1) * n + k + 1) * (preFussCatalanRiordan R r).entry n k =
(r * k + 1) * genBinomInt (r * n) (n - k)`. -/
theorem mul_preFussCatalanRiordan_entry_eq_genBinomInt (R : Type*) [CommRing R] (r : ℤ)
    {n k : ℕ} (hkn : k ≤ n) :
    (((r - 1) * (n : ℤ) + (k : ℤ) + 1 : ℤ) : R) * (preFussCatalanRiordan R r).entry n k =
      ((r * (k : ℤ) + 1 : ℤ) : R) * (genBinomInt (r * (n : ℤ)) (n - k) : R) := by
  have hZ : (((r - 1) * (n : ℤ) + (k : ℤ) + 1) * (preFussCatalanRiordan ℤ r).entry n k) =
      (r * (k : ℤ) + 1) * genBinomInt (r * (n : ℤ)) (n - k) := by
    cases n with
    | zero =>
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
      have h00 : (preFussCatalanRiordan ℤ r).entry 0 0 = 1 := by
        rw [Combinatorics.RiordanArray.entry_diag]
        simp [preFussCatalanRiordan_g, preFussCatalanRiordan_f]
      rw [h00]
      simp
    | succ m =>
      have hn0 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hn0
      have htwo := mul_preFussCatalanRiordan_entry_eq_two_genBinomInt ℤ r (Nat.succ_pos m) k
      simp only [Int.cast_id, Nat.succ_eq_add_one] at htwo
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · have hnot : ¬ (m + 1 + 1 ≤ m + 1) := by omega
        rw [ite_eq_right hnot, ite_eq_left le_rfl, zero_add, Nat.sub_self,
          genBinomInt_zero_right] at htwo
        calc
          ((m + 1 : ℕ) : ℤ) *
              (((r - 1) * ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + 1) *
                (preFussCatalanRiordan ℤ r).entry (m + 1) (m + 1))
            = ((r - 1) * ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + 1) *
                (((m + 1 : ℕ) : ℤ) * (preFussCatalanRiordan ℤ r).entry (m + 1) (m + 1)) := by ring
          _ = ((r - 1) * ((m + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) + 1) *
                (((m + 1 : ℕ) : ℤ) * 1) := by rw [htwo]
          _ = ((m + 1 : ℕ) : ℤ) *
                ((r * ((m + 1 : ℕ) : ℤ) + 1) *
                  genBinomInt (r * ((m + 1 : ℕ) : ℤ)) (m + 1 - (m + 1))) := by
              rw [Nat.sub_self, genBinomInt_zero_right]; ring
      · have hle1 : k + 1 ≤ m + 1 := hlt
        rw [ite_eq_left hle1, ite_eq_left hkn] at htwo
        let j : ℕ := m + 1 - k - 1
        have hj_succ : m + 1 - k = j + 1 := by omega
        have hj_eq : m + 1 - k - 1 = j := rfl
        have habs := succ_mul_genBinomInt_succ_eq_sub (r * ((m + 1 : ℕ) : ℤ)) j
        have hcoeff_eq : r * ((m + 1 : ℕ) : ℤ) - (j : ℤ) =
            (r - 1) * ((m + 1 : ℕ) : ℤ) + (k : ℤ) + 1 := by
          have hj_nat : (j : ℤ) = ((m + 1 : ℕ) : ℤ) - (k : ℤ) - 1 := by omega
          rw [hj_nat]; ring
        rw [hcoeff_eq] at habs
        calc
          ((m + 1 : ℕ) : ℤ) *
              (((r - 1) * ((m + 1 : ℕ) : ℤ) + (k : ℤ) + 1) *
                (preFussCatalanRiordan ℤ r).entry (m + 1) k)
            = ((r - 1) * ((m + 1 : ℕ) : ℤ) + (k : ℤ) + 1) *
                (((m + 1 : ℕ) : ℤ) * (preFussCatalanRiordan ℤ r).entry (m + 1) k) := by ring
          _ = ((r - 1) * ((m + 1 : ℕ) : ℤ) + (k : ℤ) + 1) *
                (((k + 1 : ℕ) : ℤ) * genBinomInt (r * ((m + 1 : ℕ) : ℤ)) j +
                  (k : ℤ) * genBinomInt (r * ((m + 1 : ℕ) : ℤ)) (j + 1)) := by
              rw [htwo, hj_eq, hj_succ]
          _ = ((k + 1 : ℕ) : ℤ) *
                (((r - 1) * ((m + 1 : ℕ) : ℤ) + (k : ℤ) + 1) *
                  genBinomInt (r * ((m + 1 : ℕ) : ℤ)) j) +
              (k : ℤ) * ((r - 1) * ((m + 1 : ℕ) : ℤ) + (k : ℤ) + 1) *
                genBinomInt (r * ((m + 1 : ℕ) : ℤ)) (j + 1) := by ring
          _ = (((k + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ) +
                (k : ℤ) * ((r - 1) * ((m + 1 : ℕ) : ℤ) + (k : ℤ) + 1)) *
                genBinomInt (r * ((m + 1 : ℕ) : ℤ)) (j + 1) := by
              rw [← habs]; ring
          _ = ((m + 1 : ℕ) : ℤ) *
                ((r * (k : ℤ) + 1) * genBinomInt (r * ((m + 1 : ℕ) : ℤ)) (m + 1 - k)) := by
              rw [← hj_succ]
              have hsub_cast : ((m + 1 - k : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - (k : ℤ) :=
                Nat.cast_sub hkn
              rw [hsub_cast]; push_cast; ring
  have hmap := congrArg (Int.castRingHom R) hZ
  simpa only [map_mul, Int.coe_castRingHom, map_preFussCatalanRiordan_entry] using hmap


/-- **Exact divisibility for the pre-Fuss–Catalan–Riordan entries.**
For every integer `r ≥ 1` and all `k ≤ n`, `(r - 1) * n + k + 1` divides
`(r * k + 1) * (r * n).choose (n - k)` in `ℕ`. -/
theorem dvd_mul_choose_preFussCatalan {r : ℕ} (hr : 1 ≤ r) {n k : ℕ} (hkn : k ≤ n) :
    (r - 1) * n + k + 1 ∣ (r * k + 1) * (r * n).choose (n - k) := by
  have hZ := mul_preFussCatalanRiordan_entry_eq_genBinomInt ℤ (r : ℤ) hkn
  simp only [Int.cast_id] at hZ
  have hlhs : ((r : ℤ) - 1) * (n : ℤ) + (k : ℤ) + 1 = (((r - 1) * n + k + 1 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]
  have hrhs : ((r : ℤ) * (k : ℤ) + 1) * genBinomInt ((r : ℤ) * (n : ℤ)) (n - k) =
      (((r * k + 1) * (r * n).choose (n - k) : ℕ) : ℤ) := by
    rw [← Nat.cast_mul r n, genBinomInt_natCast]
    push_cast; ring
  rw [hlhs, hrhs] at hZ
  have hdvdZ : (((r - 1) * n + k + 1 : ℕ) : ℤ) ∣
      (((r * k + 1) * (r * n).choose (n - k) : ℕ) : ℤ) :=
    ⟨(preFussCatalanRiordan ℤ (r : ℤ)).entry n k, hZ.symm⟩
  exact Int.ofNat_dvd.mp hdvdZ

/-- **Exact closed-form entry formula for `preFussCatalanRiordan` at `r ≥ 1`.**
Over any commutative ring `R`, for all `r : ℕ` with `1 ≤ r` and all `n, k : ℕ`,
`(preFussCatalanRiordan R r).entry n k` equals
`((r * k + 1) * (r * n).choose (n - k)) / ((r - 1) * n + k + 1)` for `k ≤ n` and `0` for `n < k`.
-/
theorem preFussCatalanRiordan_entry_natCast (R : Type*) [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (n k : ℕ) :
    (preFussCatalanRiordan R (r : ℤ)).entry n k =
      if k ≤ n then
        ((((r * k + 1) * (r * n).choose (n - k)) / ((r - 1) * n + k + 1) : ℕ) : R)
      else 0 := by
  split_ifs with hkn
  · have hZ := mul_preFussCatalanRiordan_entry_eq_genBinomInt ℤ (r : ℤ) hkn
    simp only [Int.cast_id] at hZ
    have hlhs : ((r : ℤ) - 1) * (n : ℤ) + (k : ℤ) + 1 = (((r - 1) * n + k + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]
    have hrhs : ((r : ℤ) * (k : ℤ) + 1) * genBinomInt ((r : ℤ) * (n : ℤ)) (n - k) =
        (((r * k + 1) * (r * n).choose (n - k) : ℕ) : ℤ) := by
      rw [← Nat.cast_mul r n, genBinomInt_natCast]
      push_cast; ring
    rw [hlhs, hrhs] at hZ
    have hdvd := dvd_mul_choose_preFussCatalan hr hkn
    have hdiv := Nat.mul_div_cancel' hdvd
    have hpos : (((r - 1) * n + k + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    have hentryZ : (preFussCatalanRiordan ℤ (r : ℤ)).entry n k =
        ((((r * k + 1) * (r * n).choose (n - k)) / ((r - 1) * n + k + 1) : ℕ) : ℤ) := by
      apply mul_left_cancel₀ hpos
      rw [hZ, ← Nat.cast_mul, hdiv]
    have hmap := congrArg (Int.castRingHom R) hentryZ
    simpa only [Int.coe_castRingHom, Int.cast_natCast,
      map_preFussCatalanRiordan_entry] using hmap
  · exact (preFussCatalanRiordan R (r : ℤ)).entry_eq_zero_of_lt (Nat.lt_of_not_ge hkn)

/-- **Rational-algebra general-term formula for `preFussCatalanRiordan`.**
Over any commutative `ℚ`-algebra `R`, for all `r : ℤ` and `k ≤ n` with
`(r - 1) * n + k + 1 ≠ 0`, `(preFussCatalanRiordan R r).entry n k` equals
`((r * k + 1) / ((r - 1) * n + k + 1)) * genBinomInt (r * n) (n - k)`. -/
theorem preFussCatalanRiordan_entry_algebra (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℤ)
    {n k : ℕ} (hkn : k ≤ n) (hden : (r - 1) * (n : ℤ) + (k : ℤ) + 1 ≠ 0) :
    (preFussCatalanRiordan R r).entry n k =
      algebraMap ℚ R
          (((r * (k : ℤ) + 1 : ℤ) : ℚ) / (((r - 1) * (n : ℤ) + (k : ℤ) + 1 : ℤ) : ℚ)) *
        (genBinomInt (r * (n : ℤ)) (n - k) : R) := by
  have hdenQ : (((r - 1) * (n : ℤ) + (k : ℤ) + 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden
  have h := congrArg
      (algebraMap ℚ R (1 / (((r - 1) * (n : ℤ) + (k : ℤ) + 1 : ℤ) : ℚ)) * ·)
      (mul_preFussCatalanRiordan_entry_eq_genBinomInt R r hkn)
  have hcastL : (((r - 1) * (n : ℤ) + (k : ℤ) + 1 : ℤ) : R) =
      algebraMap ℚ R (((r - 1) * (n : ℤ) + (k : ℤ) + 1 : ℤ) : ℚ) := by simp
  have hcastR : ((r * (k : ℤ) + 1 : ℤ) : R) =
      algebraMap ℚ R ((r * (k : ℤ) + 1 : ℤ) : ℚ) := by simp
  rw [hcastL, hcastR, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    one_div_mul_cancel hdenQ, map_one, one_mul, one_div_mul_eq_div] at h
  exact h

/-! ### 2. Fuss–Catalan Matrices, Canonical Factorizations, and Binomial Transform -/

private theorem subst_val_zpow {R : Type*} [CommRing R] (U : R⟦X⟧ˣ) (r : ℤ) {u : R⟦X⟧}
    (hu : PowerSeries.HasSubst u) {V : R⟦X⟧ˣ} (hUV : (U : R⟦X⟧).subst u = (V : R⟦X⟧)) :
    (((U ^ r : R⟦X⟧ˣ) : R⟦X⟧)).subst u = ((V ^ r : R⟦X⟧ˣ) : R⟦X⟧) := by
  let ψ : R⟦X⟧ˣ →* R⟦X⟧ˣ := Units.map (PowerSeries.substAlgHom hu).toRingHom.toMonoidHom
  have hψ : ψ U = V := Units.ext <| by
    change PowerSeries.substAlgHom hu (U : R⟦X⟧) = (V : R⟦X⟧)
    rwa [PowerSeries.coe_substAlgHom]
  have hz : ψ (U ^ r) = V ^ r := by rw [map_zpow, hψ]
  have hval := congrArg (fun w : R⟦X⟧ˣ ↦ (w : R⟦X⟧)) hz
  change PowerSeries.substAlgHom hu (((U ^ r : R⟦X⟧ˣ) : R⟦X⟧)) = ((V ^ r : R⟦X⟧ˣ) : R⟦X⟧) at hval
  rwa [PowerSeries.coe_substAlgHom] at hval

/-- The `r`-th Fuss–Catalan matrix `(g_r(X), g_r(X))`, defined as the rectification of the
Fuss–Catalan–Riordan array `(g_r(X), X * g_r(X))`. -/
noncomputable def fussCatalanMatrix (R : Type*) [CommRing R] (r : ℤ) : Matrix ℕ ℕ R :=
  rectify (fussCatalanRiordan R r)

/-- Unfolding formula for `fussCatalanMatrix`. -/
theorem fussCatalanMatrix_def (R : Type*) [CommRing R] (r : ℤ) :
    fussCatalanMatrix R r = rectify (fussCatalanRiordan R r) :=
  rfl

/-- Entry evaluation for `fussCatalanMatrix` in terms of `fussCatalanRiordan`. -/
@[simp, grind =]
theorem fussCatalanMatrix_apply (R : Type*) [CommRing R] (r : ℤ) (n k : ℕ) :
    fussCatalanMatrix R r n k = (fussCatalanRiordan R r).entry (n + k) k := by
  rw [fussCatalanMatrix_def, rectify_eq_entry_add]

/-- Generating-series coefficient characterization:
`fussCatalanMatrix R r n k = PowerSeries.coeff n (fussCatalanSeries R r ^ (k + 1))`. -/
theorem fussCatalanMatrix_eq_coeff_pow (R : Type*) [CommRing R] (r : ℤ) (n k : ℕ) :
    fussCatalanMatrix R r n k = PowerSeries.coeff n (fussCatalanSeries R r ^ (k + 1)) := by
  rw [fussCatalanMatrix_def, rectify_apply, fussCatalanRiordan_g, fussCatalanRiordan_f,
    PowerSeries.shift_X_mul, pow_succ']

/-- Downshifting `fussCatalanMatrix R r` recovers the matrix of `fussCatalanRiordan R r`. -/
@[simp]
theorem downshift_fussCatalanMatrix (R : Type*) [CommRing R] (r : ℤ) :
    downshift (fussCatalanMatrix R r) = (fussCatalanRiordan R r).toMatrix := by
  rw [fussCatalanMatrix_def, downshift_rectify]

private theorem map_fussCatalanMatrix_apply {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : ℤ) (n k : ℕ) :
    φ (fussCatalanMatrix R r n k) = fussCatalanMatrix S r n k := by
  rw [fussCatalanMatrix_eq_coeff_pow, fussCatalanMatrix_eq_coeff_pow,
    ← PowerSeries.coeff_map, map_pow, map_fussCatalanSeries]

private theorem map_fussCatalanRiordan_entry {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (r : ℤ) (n k : ℕ) :
    φ ((fussCatalanRiordan R r).entry n k) = (fussCatalanRiordan S r).entry n k := by
  simp only [Combinatorics.RiordanArray.entry_def, ← PowerSeries.coeff_map, map_mul, map_pow,
    fussCatalanRiordan_g, fussCatalanRiordan_f, map_fussCatalanSeries, PowerSeries.map_X]

/-- Auxiliary Appell Riordan factor `(1, X * (1 + X)^{-(r - 1)})` appearing in the canonical
factorization of `fussCatalanRiordan R r`. -/
noncomputable def unitShiftFussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    Combinatorics.RiordanArray R where
  g := 1
  f := PowerSeries.X * ((oneAddXUnit R ^ (-(r - 1)) : R⟦X⟧ˣ) : R⟦X⟧)
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_zpow_oneAddXUnit]
    exact isUnit_one

/-- Unfolding formula for `unitShiftFussCatalanRiordan`. -/
theorem unitShiftFussCatalanRiordan_def (R : Type*) [CommRing R] (r : ℤ) :
    unitShiftFussCatalanRiordan R r =
      { g := 1
        f := PowerSeries.X * ((oneAddXUnit R ^ (-(r - 1)) : R⟦X⟧ˣ) : R⟦X⟧)
        isUnit_constantCoeff_g := by simp
        constantCoeff_f := by simp
        isUnit_coeff_one_f := by
          rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
            constantCoeff_zpow_oneAddXUnit]
          exact isUnit_one } :=
  rfl

/-- Column-`0` generating series of `unitShiftFussCatalanRiordan R r`. -/
@[simp, grind =]
theorem unitShiftFussCatalanRiordan_g (R : Type*) [CommRing R] (r : ℤ) :
    (unitShiftFussCatalanRiordan R r).g = 1 :=
  rfl

/-- Multiplier generating series of `unitShiftFussCatalanRiordan R r`. -/
@[simp, grind =]
theorem unitShiftFussCatalanRiordan_f (R : Type*) [CommRing R] (r : ℤ) :
    (unitShiftFussCatalanRiordan R r).f =
      PowerSeries.X * ((oneAddXUnit R ^ (-(r - 1)) : R⟦X⟧ˣ) : R⟦X⟧) :=
  rfl

/-- `unitShiftFussCatalanRiordan R r` is normalized. -/
theorem isNormalized_unitShiftFussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    (unitShiftFussCatalanRiordan R r).IsNormalized := by
  simp [Combinatorics.RiordanArray.isNormalized_iff]

/-- **Canonical factorization of the Fuss–Catalan–Riordan array.**
For every commutative ring `R` and all `r : ℤ`,
`(g_r(X), X * g_r(X)) = (g_r(X), X * g_r(X)^r) * (1, X / (1 + X)^{r - 1})`. -/
theorem fussCatalanRiordan_eq_mul_unitShift (R : Type*) [CommRing R] (r : ℤ) :
    fussCatalanRiordan R r = preFussCatalanRiordan R r * unitShiftFussCatalanRiordan R r := by
  let D₁ := preFussCatalanRiordan R r
  have hs : PowerSeries.HasSubst D₁.f := D₁.hasSubst_f
  have h1D₁ : ((oneAddXUnit R : R⟦X⟧ˣ) : R⟦X⟧).subst D₁.f =
      ((fussCatalanUnit R r : R⟦X⟧ˣ) : R⟦X⟧) := by
    rw [val_oneAddXUnit, PowerSeries.subst_add hs, PowerSeries.subst_one,
      PowerSeries.subst_X hs, val_fussCatalanUnit, fussCatalanSeries_eq R r]
    rfl
  have hpow : (((oneAddXUnit R ^ (-(r - 1)) : R⟦X⟧ˣ) : R⟦X⟧)).subst D₁.f =
      ((fussCatalanUnit R r ^ (-(r - 1)) : R⟦X⟧ˣ) : R⟦X⟧) :=
    subst_val_zpow (oneAddXUnit R) (-(r - 1)) hs h1D₁
  ext : 1
  · rw [Combinatorics.RiordanArray.mul_g, unitShiftFussCatalanRiordan_g,
      PowerSeries.subst_one, mul_one, fussCatalanRiordan_g, preFussCatalanRiordan_g]
  · rw [Combinatorics.RiordanArray.mul_f, unitShiftFussCatalanRiordan_f,
      PowerSeries.subst_mul hs, PowerSeries.subst_X hs, hpow]
    change (fussCatalanRiordan R r).f =
      D₁.f * ((fussCatalanUnit R r ^ (-(r - 1)) : R⟦X⟧ˣ) : R⟦X⟧)
    rw [fussCatalanRiordan_f, show D₁.f = PowerSeries.X *
      ((fussCatalanUnit R r ^ r : R⟦X⟧ˣ) : R⟦X⟧) from rfl,
      mul_assoc, ← Units.val_mul, ← zpow_add, show r + -(r - 1) = 1 by omega, zpow_one,
      val_fussCatalanUnit]

/-- **Canonical factorization via the explicit inverse array.**
For every commutative ring `R` and all `r : ℤ`,
`fussCatalanRiordan R r = (invPreFussCatalanRiordan R r)⁻¹ * unitShiftFussCatalanRiordan R r`. -/
theorem fussCatalanRiordan_eq_inv_mul_unitShift (R : Type*) [CommRing R] (r : ℤ) :
    fussCatalanRiordan R r =
      (invPreFussCatalanRiordan R r)⁻¹ * unitShiftFussCatalanRiordan R r := by
  rw [inv_invPreFussCatalanRiordan, fussCatalanRiordan_eq_mul_unitShift]

/-- **Ternary (`r = 3`) canonical factorization.** -/
theorem fussCatalanRiordan_three_eq_mul_unitShift (R : Type*) [CommRing R] :
    fussCatalanRiordan R 3 = preFussCatalanRiordan R 3 * unitShiftFussCatalanRiordan R 3 :=
  fussCatalanRiordan_eq_mul_unitShift R 3

/-- **Ternary (`r = 3`) canonical factorization via `invPreFussCatalanRiordan`.** -/
theorem fussCatalanRiordan_three_eq_inv_mul_unitShift (R : Type*) [CommRing R] :
    fussCatalanRiordan R 3 =
      (invPreFussCatalanRiordan R 3)⁻¹ * unitShiftFussCatalanRiordan R 3 :=
  fussCatalanRiordan_eq_inv_mul_unitShift R 3

/-- **Quaternary (`r = 4`) canonical factorization.** -/
theorem fussCatalanRiordan_four_eq_mul_unitShift (R : Type*) [CommRing R] :
    fussCatalanRiordan R 4 = preFussCatalanRiordan R 4 * unitShiftFussCatalanRiordan R 4 :=
  fussCatalanRiordan_eq_mul_unitShift R 4

/-- **Quaternary (`r = 4`) canonical factorization via `invPreFussCatalanRiordan`.** -/
theorem fussCatalanRiordan_four_eq_inv_mul_unitShift (R : Type*) [CommRing R] :
    fussCatalanRiordan R 4 =
      (invPreFussCatalanRiordan R 4)⁻¹ * unitShiftFussCatalanRiordan R 4 :=
  fussCatalanRiordan_eq_inv_mul_unitShift R 4

/-- The Riordan array `(D.aSeries, X / D.aSeries)` associated to any proper Riordan array `D`. -/
noncomputable def aSeriesActionRiordan (R : Type*) [CommRing R]
    (D : Combinatorics.RiordanArray R) : Combinatorics.RiordanArray R where
  g := D.aSeries
  f := PowerSeries.X * ((D.isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
  isUnit_constantCoeff_g := D.isUnit_constantCoeff_aSeries
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (PowerSeries.isUnit_iff_constantCoeff.mp (Units.isUnit _))

/-- Unfolding formula for `aSeriesActionRiordan`. -/
theorem aSeriesActionRiordan_def (R : Type*) [CommRing R] (D : Combinatorics.RiordanArray R) :
    aSeriesActionRiordan R D =
      { g := D.aSeries
        f := PowerSeries.X * ((D.isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
        isUnit_constantCoeff_g := D.isUnit_constantCoeff_aSeries
        constantCoeff_f := by simp
        isUnit_coeff_one_f := by
          rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply]
          exact (PowerSeries.isUnit_iff_constantCoeff.mp (Units.isUnit _)) } :=
  rfl

/-- Column-`0` generating series of `aSeriesActionRiordan R D`. -/
@[simp, grind =]
theorem aSeriesActionRiordan_g (R : Type*) [CommRing R] (D : Combinatorics.RiordanArray R) :
    (aSeriesActionRiordan R D).g = D.aSeries :=
  rfl

/-- Multiplier generating series of `aSeriesActionRiordan R D`. -/
@[simp, grind =]
theorem aSeriesActionRiordan_f (R : Type*) [CommRing R] (D : Combinatorics.RiordanArray R) :
    (aSeriesActionRiordan R D).f =
      PowerSeries.X * ((D.isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  rfl

/-- **$A$-series functional equation for `(1, X / (1 + X)^{r - 1})`.**
Denoting `A(X) = (unitShiftFussCatalanRiordan R r).aSeries`,
`A(X) * (1 + X / A(X))^r = g_{r - 1}(X)` for all `CommRing R` and `r : ℤ`. -/
theorem aSeries_unitShiftFussCatalanRiordan_eq (R : Type*) [CommRing R] (r : ℤ) :
    (unitShiftFussCatalanRiordan R r).aSeries *
        (((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧)).subst
          (PowerSeries.X *
            (((unitShiftFussCatalanRiordan R r).isUnit_aSeries.unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) =
      fussCatalanSeries R (r - 1) := by
  have hmul := aSeries_mul (preFussCatalanRiordan R r) (unitShiftFussCatalanRiordan R r)
  rw [← fussCatalanRiordan_eq_mul_unitShift, aSeries_fussCatalanRiordan,
    aSeries_preFussCatalanRiordan] at hmul
  exact hmul.symm

/-- **Riordan-array action form of the $A$-series equation.**
Applying `(A(X), X / A(X))` to the coefficient sequence of `(1 + X)^r` yields the coefficient
sequence of `g_{r - 1}(X)`. -/
theorem aSeriesActionRiordan_ltMulVec_zpow_oneAddXUnit (R : Type*) [CommRing R] (r : ℤ) :
    PowerSeries.mk
        ((aSeriesActionRiordan R (unitShiftFussCatalanRiordan R r)).toMatrix.ltMulVec
          (fun k ↦ PowerSeries.coeff k (((oneAddXUnit R ^ r : R⟦X⟧ˣ) : R⟦X⟧)))) =
      fussCatalanSeries R (r - 1) := by
  rw [Combinatorics.RiordanArray.mk_ltMulVec_toMatrix, aSeriesActionRiordan_g,
    aSeriesActionRiordan_f]
  exact aSeries_unitShiftFussCatalanRiordan_eq R r

/-- Entrywise form of `aSeriesActionRiordan_ltMulVec_zpow_oneAddXUnit`. -/
theorem aSeriesActionRiordan_ltMulVec_zpow_oneAddXUnit_apply (R : Type*) [CommRing R]
    (r : ℤ) (n : ℕ) :
    (aSeriesActionRiordan R (unitShiftFussCatalanRiordan R r)).toMatrix.ltMulVec
        (fun k ↦ (genBinomInt r k : R)) n =
      PowerSeries.coeff n (fussCatalanSeries R (r - 1)) := by
  have h := congrArg (PowerSeries.coeff n) (aSeriesActionRiordan_ltMulVec_zpow_oneAddXUnit R r)
  simpa only [PowerSeries.coeff_mk, coeff_zpow_oneAddXUnit] using h

/-- **Right binomial transform of `preFussCatalanRiordan`.**
Multiplying `(preFussCatalanRiordan R r).toMatrix` on the right by the transpose `Bᵀ` of
Pascal's binomial matrix yields `fussCatalanMatrix R r` for every `CommRing R` and `r : ℤ`. -/
theorem mulPascalTranspose_preFussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    mulPascalTranspose (preFussCatalanRiordan R r).toMatrix = fussCatalanMatrix R r := by
  ext n k
  rw [mulPascalTranspose_toMatrix_apply, fussCatalanMatrix_eq_coeff_pow,
    preFussCatalanRiordan_g, preFussCatalanRiordan_f, ← fussCatalanSeries_eq R r,
    ← pow_succ']

/-- **Right binomial transform via `(invPreFussCatalanRiordan R r)⁻¹`.** -/
theorem mulPascalTranspose_inv_invPreFussCatalanRiordan (R : Type*) [CommRing R] (r : ℤ) :
    mulPascalTranspose ((invPreFussCatalanRiordan R r)⁻¹).toMatrix = fussCatalanMatrix R r := by
  rw [inv_invPreFussCatalanRiordan, mulPascalTranspose_preFussCatalanRiordan]

/-- **Explicit binomial-sum formula for `fussCatalanMatrix` (`r ≥ 1`).** -/
theorem fussCatalanMatrix_natCast_eq_sum_choose (R : Type*) [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (n k : ℕ) :
    fussCatalanMatrix R (r : ℤ) n k =
      ∑ j ∈ Finset.range (n + 1),
        ((((r * j + 1) * (r * n).choose (n - j)) / ((r - 1) * n + j + 1) : ℕ) : R) *
          (k.choose j : R) := by
  rw [← mulPascalTranspose_preFussCatalanRiordan, mulPascalTranspose_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Combinatorics.RiordanArray.toMatrix_apply, preFussCatalanRiordan_entry_natCast R hr n j,
    ite_eq_left hjle]

/-- Witness of the prose exponent slip (`r + 1` instead of `r`): multiplying
`((invPreFussCatalanRiordan ℤ 4)⁻¹).toMatrix` on the right by `Bᵀ` does not equal
`fussCatalanMatrix ℤ 3`. -/
theorem mulPascalTranspose_preFussCatalanRiordan_four_ne_three :
    mulPascalTranspose ((invPreFussCatalanRiordan ℤ 4)⁻¹).toMatrix ≠ fussCatalanMatrix ℤ 3 := by
  intro h
  have h20 := congrArg (fun M : Matrix ℕ ℕ ℤ ↦ M 2 0) h
  rw [mulPascalTranspose_inv_invPreFussCatalanRiordan, fussCatalanMatrix_eq_coeff_pow,
    fussCatalanMatrix_eq_coeff_pow, pow_one, pow_one] at h20
  have hc4 : PowerSeries.coeff 2 (fussCatalanSeries ℤ 4) = 4 := by
    simp only [coeff_fussCatalanSeries_int]; decide
  have hc3 : PowerSeries.coeff 2 (fussCatalanSeries ℤ 3) = 3 := by
    simp only [coeff_fussCatalanSeries_int]; decide
  rw [hc4, hc3] at h20
  omega

/-! ### 3. General-Case Closed Forms and Concrete Matrix / Production Tables -/

/-- **Cleared-denominator closed form for `fussCatalanMatrix`.**
Over every commutative ring `R`, for all `r : ℤ` and `n, k : ℕ`,
`(r * n + k + 1) * fussCatalanMatrix R r n k = (k + 1) * genBinomInt (r * n + k + 1) n`. -/
theorem mul_fussCatalanMatrix_eq_genBinomInt (R : Type*) [CommRing R] (r : ℤ) (n k : ℕ) :
    ((r * (n : ℤ) + (k : ℤ) + 1 : ℤ) : R) * fussCatalanMatrix R r n k =
      ((k + 1 : ℕ) : R) * (genBinomInt (r * (n : ℤ) + (k : ℤ) + 1) n : R) := by
  have hZ : (r * (n : ℤ) + (k : ℤ) + 1) * fussCatalanMatrix ℤ r n k =
      ((k + 1 : ℕ) : ℤ) * genBinomInt (r * (n : ℤ) + (k : ℤ) + 1) n := by
    cases n with
    | zero =>
      rw [fussCatalanMatrix_eq_coeff_pow, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        map_pow, constantCoeff_fussCatalanSeries, one_pow]
      simp
    | succ m =>
      let φ : ℤ⟦X⟧ := ((oneAddXUnit ℤ ^ r : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
      have hφ : IsUnit (PowerSeries.constantCoeff φ) := isUnit_constantCoeff_zpow_oneAddXUnit ℤ r
      let T : ℤ⟦X⟧ := PowerSeries.lagrangeSeries φ hφ
      have hTs : PowerSeries.HasSubst T := PowerSeries.hasSubst_lagrangeSeries φ hφ
      let G : ℤ⟦X⟧ := (1 + PowerSeries.X) ^ (k + 1)
      have hGT : G.subst T = fussCatalanSeries ℤ r ^ (k + 1) := by
        rw [PowerSeries.subst_pow hTs, PowerSeries.subst_add hTs, PowerSeries.subst_one,
          PowerSeries.subst_X hTs, fussCatalanSeries_def]
      have hdG : d⁄dX G = (k + 1) • (1 + PowerSeries.X) ^ k := by
        dsimp [G]
        rw [PowerSeries.derivative_pow, map_add, PowerSeries.derivative_one,
          PowerSeries.derivative_X, zero_add, mul_one, Nat.add_sub_cancel, ← nsmul_eq_mul]
      have hpow : (1 + PowerSeries.X : ℤ⟦X⟧) ^ k * φ ^ (m + 1) =
          ((oneAddXUnit ℤ ^ (r * ((m + 1 : ℕ) : ℤ) + (k : ℤ)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
        have hk : (1 + PowerSeries.X : ℤ⟦X⟧) ^ k = ((oneAddXUnit ℤ ^ (k : ℤ) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
          rw [zpow_natCast, Units.val_pow_eq_pow_val, val_oneAddXUnit]
        have hm : φ ^ (m + 1) =
            ((oneAddXUnit ℤ ^ (r * ((m + 1 : ℕ) : ℤ)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
          change (((oneAddXUnit ℤ ^ r) ^ (m + 1) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = _
          rw [← zpow_natCast _ (m + 1), ← zpow_mul]
        rw [hk, hm, ← Units.val_mul, ← zpow_add, add_comm (k : ℤ)]
      have hlag := PowerSeries.nsmul_coeff_succ_subst_lagrangeSeries φ G hφ m
      rw [nsmul_eq_mul, hGT, ← fussCatalanMatrix_eq_coeff_pow, hdG, smul_mul_assoc, map_nsmul,
        nsmul_eq_mul, hpow, coeff_zpow_oneAddXUnit, Int.cast_id] at hlag
      have hm0 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hm0
      have hsub := succ_mul_genBinomInt_succ (r * ((m + 1 : ℕ) : ℤ) + (k : ℤ) + 1) m
      rw [add_sub_cancel_right] at hsub
      calc
        ((m + 1 : ℕ) : ℤ) *
            ((r * ((m + 1 : ℕ) : ℤ) + (k : ℤ) + 1) * fussCatalanMatrix ℤ r (m + 1) k)
          = (r * ((m + 1 : ℕ) : ℤ) + (k : ℤ) + 1) *
              (((m + 1 : ℕ) : ℤ) * fussCatalanMatrix ℤ r (m + 1) k) := by ring
        _ = (r * ((m + 1 : ℕ) : ℤ) + (k : ℤ) + 1) *
              (((k + 1 : ℕ) : ℤ) * genBinomInt (r * ((m + 1 : ℕ) : ℤ) + (k : ℤ)) m) := by
            rw [hlag]
        _ = ((k + 1 : ℕ) : ℤ) *
              ((r * ((m + 1 : ℕ) : ℤ) + (k : ℤ) + 1) *
                genBinomInt (r * ((m + 1 : ℕ) : ℤ) + (k : ℤ)) m) := by ring
        _ = ((k + 1 : ℕ) : ℤ) *
              (((m + 1 : ℕ) : ℤ) *
                genBinomInt (r * ((m + 1 : ℕ) : ℤ) + (k : ℤ) + 1) (m + 1)) := by
            rw [← hsub]
        _ = ((m + 1 : ℕ) : ℤ) *
              (((k + 1 : ℕ) : ℤ) *
                genBinomInt (r * ((m + 1 : ℕ) : ℤ) + (k : ℤ) + 1) (m + 1)) := by ring
  have hmap := congrArg (Int.castRingHom R) hZ
  simpa only [map_mul, Int.coe_castRingHom, Int.cast_natCast,
    map_fussCatalanMatrix_apply] using hmap

/-- **Cleared-denominator closed form for `fussCatalanRiordan`.**
Over every commutative ring `R`, for all `r : ℤ` and `k ≤ n`,
`(r * (n - k) + k + 1) * (fussCatalanRiordan R r).entry n k =
(k + 1) * genBinomInt (r * (n - k) + k + 1) (n - k)`. -/
theorem mul_fussCatalanRiordan_entry_eq_genBinomInt (R : Type*) [CommRing R] (r : ℤ)
    {n k : ℕ} (hkn : k ≤ n) :
    (((r * ((n - k : ℕ) : ℤ) + (k : ℤ) + 1 : ℤ) : R)) * (fussCatalanRiordan R r).entry n k =
      ((k + 1 : ℕ) : R) * (genBinomInt (r * ((n - k : ℕ) : ℤ) + (k : ℤ) + 1) (n - k) : R) := by
  have h := mul_fussCatalanMatrix_eq_genBinomInt R r (n - k) k
  rw [fussCatalanMatrix_apply, Nat.sub_add_cancel hkn] at h
  exact h

/-- **Exact divisibility for the Fuss–Catalan matrix entries.**
For all `r, n, k : ℕ`, `r * n + k + 1` divides `(k + 1) * (r * n + k + 1).choose n` in `ℕ`. -/
theorem dvd_mul_choose_fussCatalanMatrix (r n k : ℕ) :
    r * n + k + 1 ∣ (k + 1) * (r * n + k + 1).choose n := by
  have hZ := mul_fussCatalanMatrix_eq_genBinomInt ℤ (r : ℤ) n k
  simp only [Int.cast_id] at hZ
  have hlhs : (r : ℤ) * (n : ℤ) + (k : ℤ) + 1 = (((r * n + k + 1 : ℕ) : ℤ)) := by push_cast; ring
  have hrhs : genBinomInt (((r * n + k + 1 : ℕ) : ℤ)) n =
      (((r * n + k + 1).choose n : ℕ) : ℤ) :=
    genBinomInt_natCast (r * n + k + 1) n
  rw [hlhs, hrhs] at hZ
  have hdvdZ : (((r * n + k + 1 : ℕ) : ℤ)) ∣
      (((k + 1) * (r * n + k + 1).choose n : ℕ) : ℤ) := by
    refine ⟨fussCatalanMatrix ℤ (r : ℤ) n k, ?_⟩
    push_cast
    exact hZ.symm
  exact Int.ofNat_dvd.mp hdvdZ

/-- **Exact divisibility for the Fuss–Catalan–Riordan entries.**
For all `r, n, k : ℕ`, `r * (n - k) + k + 1` divides
`(k + 1) * (r * (n - k) + k + 1).choose (n - k)` in `ℕ`. -/
theorem dvd_mul_choose_fussCatalanRiordan (r n k : ℕ) :
    r * (n - k) + k + 1 ∣ (k + 1) * (r * (n - k) + k + 1).choose (n - k) :=
  dvd_mul_choose_fussCatalanMatrix r (n - k) k

/-- **Closed-form general term `FC(n, k; r)` for `r : ℕ`.**
Over any commutative ring `R`, for all `r, n, k : ℕ`,
`fussCatalanMatrix R r n k = ((k + 1) * (r * n + k + 1).choose n) / (r * n + k + 1)`. -/
theorem fussCatalanMatrix_natCast_apply (R : Type*) [CommRing R] (r n k : ℕ) :
    fussCatalanMatrix R (r : ℤ) n k =
      ((((k + 1) * (r * n + k + 1).choose n) / (r * n + k + 1) : ℕ) : R) := by
  have hZ := mul_fussCatalanMatrix_eq_genBinomInt ℤ (r : ℤ) n k
  simp only [Int.cast_id] at hZ
  have hlhs : (r : ℤ) * (n : ℤ) + (k : ℤ) + 1 = (((r * n + k + 1 : ℕ) : ℤ)) := by push_cast; ring
  have hrhs : genBinomInt (((r * n + k + 1 : ℕ) : ℤ)) n =
      (((r * n + k + 1).choose n : ℕ) : ℤ) :=
    genBinomInt_natCast (r * n + k + 1) n
  rw [hlhs, hrhs] at hZ
  have hdiv := Nat.mul_div_cancel' (dvd_mul_choose_fussCatalanMatrix r n k)
  have hpos : (((r * n + k + 1 : ℕ) : ℤ)) ≠ 0 := by positivity
  have hentryZ : fussCatalanMatrix ℤ (r : ℤ) n k =
      ((((k + 1) * (r * n + k + 1).choose n) / (r * n + k + 1) : ℕ) : ℤ) := by
    apply mul_left_cancel₀ hpos
    rw [hZ, ← Nat.cast_mul, ← Nat.cast_mul]
    exact congrArg Nat.cast hdiv.symm
  have hmap := congrArg (Int.castRingHom R) hentryZ
  simpa only [Int.coe_castRingHom, Int.cast_natCast, map_fussCatalanMatrix_apply] using hmap

/-- **Closed-form general term `FCR(n, k; r)` for `r : ℕ`.**
Over any commutative ring `R`, for all `r, n, k : ℕ`,
`(fussCatalanRiordan R r).entry n k` equals
`((k + 1) * (r * (n - k) + k + 1).choose (n - k)) / (r * (n - k) + k + 1)` for `k ≤ n` and `0`
for `n < k`. -/
theorem fussCatalanRiordan_natCast_entry (R : Type*) [CommRing R] (r n k : ℕ) :
    (fussCatalanRiordan R (r : ℤ)).entry n k =
      if k ≤ n then
        ((((k + 1) * (r * (n - k) + k + 1).choose (n - k)) /
          (r * (n - k) + k + 1) : ℕ) : R)
      else 0 := by
  split_ifs with hkn
  · have h := fussCatalanMatrix_natCast_apply R r (n - k) k
    rwa [fussCatalanMatrix_apply, Nat.sub_add_cancel hkn] at h
  · exact (fussCatalanRiordan R (r : ℤ)).entry_eq_zero_of_lt (Nat.lt_of_not_ge hkn)

/-- **Rational-algebra closed form for `fussCatalanMatrix`.** -/
theorem fussCatalanMatrix_algebra (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℤ) (n k : ℕ)
    (hden : r * (n : ℤ) + (k : ℤ) + 1 ≠ 0) :
    fussCatalanMatrix R r n k =
      algebraMap ℚ R (((k + 1 : ℕ) : ℚ) / ((r * (n : ℤ) + (k : ℤ) + 1 : ℤ) : ℚ)) *
        (genBinomInt (r * (n : ℤ) + (k : ℤ) + 1) n : R) := by
  have hdenQ : ((r * (n : ℤ) + (k : ℤ) + 1 : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden
  have h := congrArg (algebraMap ℚ R (1 / ((r * (n : ℤ) + (k : ℤ) + 1 : ℤ) : ℚ)) * ·)
    (mul_fussCatalanMatrix_eq_genBinomInt R r n k)
  have hcastL : ((r * (n : ℤ) + (k : ℤ) + 1 : ℤ) : R) =
      algebraMap ℚ R ((r * (n : ℤ) + (k : ℤ) + 1 : ℤ) : ℚ) := by simp
  have hcastR : ((k + 1 : ℕ) : R) = algebraMap ℚ R ((k + 1 : ℕ) : ℚ) := by simp
  rw [hcastL, hcastR, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    one_div_mul_cancel hdenQ, map_one, one_mul, one_div_mul_eq_div] at h
  exact h

/-- Explicit integer evaluator for `fussCatalanRiordan ℤ r` entries when `r : ℕ`. -/
private theorem fussCatalanRiordan_int_natCast (r n k : ℕ) :
    (fussCatalanRiordan ℤ (r : ℤ)).entry n k =
      if k ≤ n then
        ((((k + 1) * (r * (n - k) + k + 1).choose (n - k)) /
          (r * (n - k) + k + 1) : ℕ) : ℤ)
      else 0 := by
  simpa only [Int.cast_natCast] using fussCatalanRiordan_natCast_entry ℤ r n k

private theorem preFussCatalanRiordan_int_natCast {r : ℕ} (hr : 1 ≤ r) (n k : ℕ) :
    (preFussCatalanRiordan ℤ (r : ℤ)).entry n k =
      if k ≤ n then
        ((((r * k + 1) * (r * n).choose (n - k)) / ((r - 1) * n + k + 1) : ℕ) : ℤ)
      else 0 := by
  simpa only [Int.cast_natCast] using preFussCatalanRiordan_entry_natCast ℤ hr n k

private theorem fussCatalanMatrix_int_natCast (r n k : ℕ) :
    fussCatalanMatrix ℤ (r : ℤ) n k =
      ((((k + 1) * (r * n + k + 1).choose n) / (r * n + k + 1) : ℕ) : ℤ) := by
  simpa only [Int.cast_natCast] using fussCatalanMatrix_natCast_apply ℤ r n k

private theorem preFussCatalanRiordan_zero_entry (n k : ℕ) :
    (preFussCatalanRiordan ℤ 0).entry n k =
      if k = n then 1 else if k + 1 = n then 1 else 0 := by
  rw [Combinatorics.RiordanArray.entry_def, preFussCatalanRiordan_g, preFussCatalanRiordan_f,
    fussCatalanSeries_zero, zpow_zero, Units.val_one, mul_one, add_mul, one_mul, map_add,
    PowerSeries.coeff_X_pow]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      add_zero]
    omega
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow]
    omega

/-- Concrete `7 × 7` matrix verifications for the ternary (`r = 3`) and quaternary (`r = 4`)
Fuss–Catalan matrices and pre-Fuss–Catalan–Riordan arrays. -/
theorem ternary_and_quaternary_matrix_tables :
    (Matrix.of (fun i j : Fin 7 ↦ fussCatalanMatrix ℤ 3 i.1 j.1) =
      !![1, 1, 1, 1, 1, 1, 1; 1, 2, 3, 4, 5, 6, 7; 3, 7, 12, 18, 25, 33, 42;
         12, 30, 55, 88, 130, 182, 245; 55, 143, 273, 455, 700, 1020, 1428;
         273, 728, 1428, 2448, 3876, 5814, 8379;
         1428, 3876, 7752, 13566, 21945, 33649, 49588]) ∧
    (Matrix.of (fun i j : Fin 7 ↦ fussCatalanMatrix ℤ 4 i.1 j.1) =
      !![1, 1, 1, 1, 1, 1, 1; 1, 2, 3, 4, 5, 6, 7; 4, 9, 15, 22, 30, 39, 49;
         22, 52, 91, 140, 200, 272, 357; 140, 340, 612, 969, 1425, 1995, 2695;
         969, 2394, 4389, 7084, 10626, 15180, 20930;
         7084, 17710, 32890, 53820, 81900, 118755, 166257]) ∧
    (Matrix.of (fun i j : Fin 7 ↦ (preFussCatalanRiordan ℤ 3).entry i.1 j.1) =
      !![1, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0; 3, 4, 1, 0, 0, 0, 0;
         12, 18, 7, 1, 0, 0, 0; 55, 88, 42, 10, 1, 0, 0; 273, 455, 245, 75, 13, 1, 0;
         1428, 2448, 1428, 510, 117, 16, 1]) ∧
    (Matrix.of (fun i j : Fin 7 ↦ (preFussCatalanRiordan ℤ 4).entry i.1 j.1) =
      !![1, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0, 0; 4, 5, 1, 0, 0, 0, 0;
         22, 30, 9, 1, 0, 0, 0; 140, 200, 72, 13, 1, 0, 0; 969, 1425, 570, 130, 17, 1, 0;
         7084, 10626, 4554, 1196, 204, 21, 1]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.of_apply, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, fussCatalanMatrix_int_natCast]
    fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.of_apply, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, fussCatalanMatrix_int_natCast]
    fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.of_apply, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
      preFussCatalanRiordan_int_natCast (by omega)]
    fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.of_apply, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl,
      preFussCatalanRiordan_int_natCast (by omega)]
    fin_cases i <;> fin_cases j <;> decide

/-- Concrete `5 × 5` leading principal matrix verifications for the first five
Fuss–Catalan–Riordan arrays (`r = 0, 1, 2, 3, 4`). -/
theorem fussCatalanRiordan_leadPrincipal_tables :
    ((fussCatalanRiordan ℤ 0).leadPrincipal 4 =
      !![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 0, 2, 1, 0, 0; 0, 1, 3, 1, 0; 0, 0, 3, 4, 1]) ∧
    ((fussCatalanRiordan ℤ 1).leadPrincipal 4 =
      !![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 1, 2, 1, 0, 0; 1, 3, 3, 1, 0; 1, 4, 6, 4, 1]) ∧
    ((fussCatalanRiordan ℤ 2).leadPrincipal 4 =
      !![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 2, 2, 1, 0, 0; 5, 5, 3, 1, 0; 14, 14, 9, 4, 1]) ∧
    ((fussCatalanRiordan ℤ 3).leadPrincipal 4 =
      !![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 3, 2, 1, 0, 0; 12, 7, 3, 1, 0; 55, 30, 12, 4, 1]) ∧
    ((fussCatalanRiordan ℤ 4).leadPrincipal 4 =
      !![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 4, 2, 1, 0, 0; 22, 9, 3, 1, 0; 140, 52, 15, 4, 1]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    rw [Combinatorics.RiordanArray.leadPrincipal_apply,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, fussCatalanRiordan_int_natCast]
    fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Combinatorics.RiordanArray.leadPrincipal_apply,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, fussCatalanRiordan_int_natCast]
    fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Combinatorics.RiordanArray.leadPrincipal_apply,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, fussCatalanRiordan_int_natCast]
    fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Combinatorics.RiordanArray.leadPrincipal_apply,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, fussCatalanRiordan_int_natCast]
    fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Combinatorics.RiordanArray.leadPrincipal_apply,
      show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, fussCatalanRiordan_int_natCast]
    fin_cases i <;> fin_cases j <;> decide

/-- Concrete `5 × 5` production-matrix verifications for the first five
Fuss–Catalan–Riordan arrays (`r = 0, 1, 2, 3, 4`). -/
theorem fussCatalanRiordan_productionMatrix_tables :
    let P (r : ℤ) :=
      productionMatrix (fussCatalanRiordan ℤ r).toMatrix
        (fussCatalanRiordan ℤ r).isLowerTriangular_toMatrix
        (fussCatalanRiordan ℤ r).isUnit_entry_diag
    ((P 0).leadPrincipal 4 =
      !![1, 1, 0, 0, 0; -1, 1, 1, 0, 0; 2, -1, 1, 1, 0; -5, 2, -1, 1, 1; 14, -5, 2, -1, 1]) ∧
    ((P 1).leadPrincipal 4 =
      !![1, 1, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 1, 1, 0; 0, 0, 0, 1, 1; 0, 0, 0, 0, 1]) ∧
    ((P 2).leadPrincipal 4 =
      !![1, 1, 0, 0, 0; 1, 1, 1, 0, 0; 1, 1, 1, 1, 0; 1, 1, 1, 1, 1; 1, 1, 1, 1, 1]) ∧
    ((P 3).leadPrincipal 4 =
      !![1, 1, 0, 0, 0; 2, 1, 1, 0, 0; 5, 2, 1, 1, 0; 14, 5, 2, 1, 1; 42, 14, 5, 2, 1]) ∧
    ((P 4).leadPrincipal 4 =
      !![1, 1, 0, 0, 0; 3, 1, 1, 0, 0; 12, 3, 1, 1, 0; 55, 12, 3, 1, 1; 273, 55, 12, 3, 1]) := by
  intro P
  have hcol0 : ∀ r : ℤ, ∀ i : ℕ, P r i 0 =
      PowerSeries.coeff i ((fussCatalanRiordan ℤ r).zSeries
        (isNormalized_fussCatalanRiordan ℤ r)) := fun r i ↦
    productionMatrix_riordanArray_zero (fussCatalanRiordan ℤ r)
      (isNormalized_fussCatalanRiordan ℤ r) i
  have hcolS : ∀ r : ℤ, ∀ i k : ℕ, P r i (k + 1) =
      if k ≤ i then PowerSeries.coeff (i - k) (fussCatalanSeries ℤ (r - 1)) else 0 := by
    intro r i k
    have hp := productionMatrix_riordanArray_succ (fussCatalanRiordan ℤ r) i k
    change P r i (k + 1) = _ at hp
    rw [hp]
    simp_rw [Combinatorics.RiordanArray.aSeq_def, aSeries_fussCatalanRiordan]
  have h0 : ((fussCatalanRiordan ℤ 0).zSeries (isNormalized_fussCatalanRiordan ℤ 0)) =
      PowerSeries.shift (fussCatalanSeries ℤ (-1)) := by
    have hshift : (((fussCatalanUnit ℤ (-1))⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
        PowerSeries.shift (fussCatalanSeries ℤ (-1)) := by
      have heq := fussCatalanSeries_eq ℤ (-1)
      rw [zpow_neg_one] at heq
      ext n
      rw [PowerSeries.coeff_shift, heq, map_add, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero n), zero_add, PowerSeries.coeff_succ_X_mul]
    refine ((fussCatalanRiordan ℤ 0).eq_zSeries_of_g_mul_one_sub_X_mul_subst
      (isNormalized_fussCatalanRiordan ℤ 0) ?_).symm
    rw [← hshift, fussCatalanRiordan_g, fussCatalanSeries_zero, fussCatalanRiordan_f,
      fussCatalanSeries_zero]
    let u : ℤ⟦X⟧ := PowerSeries.X * (1 + PowerSeries.X)
    have hu : PowerSeries.HasSubst u := .of_constantCoeff_zero' (by simp [u])
    have hU : ((oneAddXUnit ℤ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
        1 + u * ((oneAddXUnit ℤ ^ (-1 : ℤ) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
      rw [zpow_neg_one, val_oneAddXUnit]
      have hmul : (1 + PowerSeries.X : ℤ⟦X⟧) *
          (((oneAddXUnit ℤ)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
        rw [← val_oneAddXUnit ℤ, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc
        (1 + PowerSeries.X : ℤ⟦X⟧) = 1 + PowerSeries.X * 1 := by ring
        _ = 1 + PowerSeries.X * ((1 + PowerSeries.X : ℤ⟦X⟧) *
            (((oneAddXUnit ℤ)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) := by rw [hmul]
        _ = 1 + u * (((oneAddXUnit ℤ)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by dsimp [u]; ring
    have hg1 : (fussCatalanSeries ℤ (-1)).subst u = 1 + PowerSeries.X := by
      have h := (eq_subst_fussCatalanSeries_of_eq (-1) (by simp [u]) hU).symm
      rwa [val_oneAddXUnit] at h
    have hinv_sub :
        ((((fussCatalanUnit ℤ (-1))⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)).subst u =
          (((oneAddXUnit ℤ)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
      have hmul : (fussCatalanUnit ℤ (-1) : ℤ⟦X⟧ˣ) * (fussCatalanUnit ℤ (-1))⁻¹ = 1 :=
        mul_inv_cancel _
      have hsub := congrArg (fun p : ℤ⟦X⟧ˣ ↦ (p : ℤ⟦X⟧).subst u) hmul
      rw [Units.val_mul, Units.val_one, val_fussCatalanUnit, PowerSeries.subst_mul hu,
        PowerSeries.subst_one, hg1, ← val_oneAddXUnit ℤ] at hsub
      exact (oneAddXUnit ℤ).isUnit.mul_left_cancel <| by
        rw [hsub, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hinv_sub]
    have hmul : (1 + PowerSeries.X : ℤ⟦X⟧) *
        (((oneAddXUnit ℤ)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
      rw [← val_oneAddXUnit ℤ, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      (1 + PowerSeries.X : ℤ⟦X⟧) *
          (1 - PowerSeries.X * (((oneAddXUnit ℤ)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧))
        = (1 + PowerSeries.X) -
            PowerSeries.X * ((1 + PowerSeries.X : ℤ⟦X⟧) *
              (((oneAddXUnit ℤ)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) := by ring
      _ = 1 := by rw [hmul, mul_one, add_sub_cancel_right]
  have hm : ∀ m : ℕ,
      (fussCatalanRiordan ℤ ((m + 1 : ℕ) : ℤ)).zSeries
        (isNormalized_fussCatalanRiordan ℤ ((m + 1 : ℕ) : ℤ)) =
        fussCatalanSeries ℤ (m : ℤ) ^ m := by
    intro m
    refine ((fussCatalanRiordan ℤ ((m + 1 : ℕ) : ℤ)).eq_zSeries_of_g_mul_one_sub_X_mul_subst
      (isNormalized_fussCatalanRiordan ℤ ((m + 1 : ℕ) : ℤ)) ?_).symm
    let G := fussCatalanSeries ℤ ((m + 1 : ℕ) : ℤ)
    let f := (fussCatalanRiordan ℤ ((m + 1 : ℕ) : ℤ)).f
    have hGeq : G = 1 + PowerSeries.X * G ^ (m + 1) := by
      have h := fussCatalanSeries_eq ℤ ((m + 1 : ℕ) : ℤ)
      rw [zpow_natCast, Units.val_pow_eq_pow_val, val_fussCatalanUnit] at h
      exact h
    have hGm1 : (fussCatalanSeries ℤ (m : ℤ)).subst f = G := by
      let Gu : ℤ⟦X⟧ˣ := fussCatalanUnit ℤ ((m + 1 : ℕ) : ℤ)
      have hGu : (Gu : ℤ⟦X⟧) = 1 + f * ((Gu ^ (m : ℤ) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
        rw [val_fussCatalanUnit]
        change G = 1 + (PowerSeries.X * G) * ((Gu ^ (m : ℤ) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
        rw [zpow_natCast, Units.val_pow_eq_pow_val, val_fussCatalanUnit, mul_assoc, ← pow_succ']
        exact hGeq
      exact (eq_subst_fussCatalanSeries_of_eq (m : ℤ) (fussCatalanRiordan ℤ _).constantCoeff_f
        hGu).symm
    rw [PowerSeries.subst_pow (fussCatalanRiordan ℤ _).hasSubst_f, hGm1, fussCatalanRiordan_g]
    change G * (1 - PowerSeries.X * G ^ m) = 1
    calc
      G * (1 - PowerSeries.X * G ^ m) = G - PowerSeries.X * G ^ (m + 1) := by
        rw [mul_sub, mul_one, mul_left_comm, ← pow_succ']
      _ = 1 := by linear_combination hGeq
  have hpow2 : ∀ i : ℕ, i < 5 → PowerSeries.coeff i (fussCatalanSeries ℤ 2 ^ (2 : ℕ)) =
      match i with | 0 => 1 | 1 => 2 | 2 => 5 | 3 => 14 | _ => 42 := by
    have hcoeff2 : ∀ j : ℕ, j < 5 → PowerSeries.coeff j (fussCatalanSeries ℤ 2) =
        match j with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 5 | _ => 14 := by
      intro j _hj
      interval_cases j <;> simp only [coeff_fussCatalanSeries_int] <;> decide
    intro i _hi
    rw [show fussCatalanSeries ℤ 2 ^ (2 : ℕ) = fussCatalanSeries ℤ 2 * fussCatalanSeries ℤ 2
        from pow_two _, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ PowerSeries.coeff x (fussCatalanSeries ℤ 2) *
          PowerSeries.coeff y (fussCatalanSeries ℤ 2))]
    interval_cases i <;>
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      repeat rw [hcoeff2 _ (by omega)]
      decide
  have hpow3 : ∀ i : ℕ, i < 5 → PowerSeries.coeff i (fussCatalanSeries ℤ 3 ^ (3 : ℕ)) =
      match i with | 0 => 1 | 1 => 3 | 2 => 12 | 3 => 55 | _ => 273 := by
    have hcoeff3 : ∀ j : ℕ, j < 5 → PowerSeries.coeff j (fussCatalanSeries ℤ 3) =
        match j with | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 12 | _ => 55 := by
      intro j _hj
      interval_cases j <;> simp only [coeff_fussCatalanSeries_int] <;> decide
    have hsq : ∀ i : ℕ, i < 5 →
        PowerSeries.coeff i (fussCatalanSeries ℤ 3 * fussCatalanSeries ℤ 3) =
          match i with | 0 => 1 | 1 => 2 | 2 => 7 | 3 => 30 | _ => 143 := by
      intro i _hi
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ PowerSeries.coeff x (fussCatalanSeries ℤ 3) *
          PowerSeries.coeff y (fussCatalanSeries ℤ 3))]
      interval_cases i <;>
      · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        repeat rw [hcoeff3 _ (by omega)]
        decide
    intro i _hi
    rw [show fussCatalanSeries ℤ 3 ^ (3 : ℕ) =
        fussCatalanSeries ℤ 3 * (fussCatalanSeries ℤ 3 * fussCatalanSeries ℤ 3) from by ring,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ PowerSeries.coeff x (fussCatalanSeries ℤ 3) *
          PowerSeries.coeff y (fussCatalanSeries ℤ 3 * fussCatalanSeries ℤ 3))]
    interval_cases i <;>
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      repeat rw [hcoeff3 _ (by omega)]
      repeat rw [hsq _ (by omega)]
      decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.leadPrincipal_apply]
    fin_cases j
    · rw [hcol0 0 i.1, h0, PowerSeries.coeff_shift]
      fin_cases i <;> simp only [coeff_fussCatalanSeries_int] <;> decide
    all_goals
    · fin_cases i <;>
      · simp only [hcolS, show (0 : ℤ) - 1 = -1 from rfl, coeff_fussCatalanSeries_int]
        decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.leadPrincipal_apply]
    fin_cases j
    · rw [hcol0 1 i.1, show (1 : ℤ) = ((0 + 1 : ℕ) : ℤ) from rfl, hm 0, pow_zero,
        PowerSeries.coeff_one]
      fin_cases i <;> decide
    all_goals
    · fin_cases i <;>
      · simp only [hcolS, show (1 : ℤ) - 1 = 0 from rfl, fussCatalanSeries_zero, map_add,
          PowerSeries.coeff_one, PowerSeries.coeff_X]
        decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.leadPrincipal_apply]
    fin_cases j
    · rw [hcol0 2 i.1, show (2 : ℤ) = ((1 + 1 : ℕ) : ℤ) from rfl, hm 1, pow_one,
        Nat.cast_one, fussCatalanSeries_one, Combinatorics.coeff_invOneSubX]
      fin_cases i <;> decide
    all_goals
    · fin_cases i <;>
      · simp only [hcolS, show (2 : ℤ) - 1 = 1 from rfl, fussCatalanSeries_one,
          Combinatorics.coeff_invOneSubX]
        decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.leadPrincipal_apply]
    fin_cases j
    · rw [hcol0 3 i.1, show (3 : ℤ) = ((2 + 1 : ℕ) : ℤ) from rfl, hm 2, Nat.cast_ofNat,
        hpow2 i.1 i.isLt]
      fin_cases i <;> decide
    all_goals
    · fin_cases i <;>
      · simp only [hcolS, show (3 : ℤ) - 1 = 2 from rfl, coeff_fussCatalanSeries_int]
        decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.leadPrincipal_apply]
    fin_cases j
    · rw [hcol0 4 i.1, show (4 : ℤ) = ((3 + 1 : ℕ) : ℤ) from rfl, hm 3, Nat.cast_ofNat,
        hpow3 i.1 i.isLt]
      fin_cases i <;> decide
    all_goals
    · fin_cases i <;>
      · simp only [hcolS, show (4 : ℤ) - 1 = 3 from rfl, coeff_fussCatalanSeries_int]
        decide

/-- Concrete `5 × 5` leading principal matrix verifications for the first five
pre-Fuss–Catalan–Riordan arrays (`r = 0, 1, 2, 3, 4`). -/
theorem preFussCatalanRiordan_leadPrincipal_tables :
    ((preFussCatalanRiordan ℤ 0).leadPrincipal 4 =
      !![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 1, 1, 0; 0, 0, 0, 1, 1]) ∧
    ((preFussCatalanRiordan ℤ 1).leadPrincipal 4 =
      !![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 1, 2, 1, 0, 0; 1, 3, 3, 1, 0; 1, 4, 6, 4, 1]) ∧
    ((preFussCatalanRiordan ℤ 2).leadPrincipal 4 =
      !![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 2, 3, 1, 0, 0; 5, 9, 5, 1, 0; 14, 28, 20, 7, 1]) ∧
    ((preFussCatalanRiordan ℤ 3).leadPrincipal 4 =
      !![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 3, 4, 1, 0, 0; 12, 18, 7, 1, 0; 55, 88, 42, 10, 1]) ∧
    ((preFussCatalanRiordan ℤ 4).leadPrincipal 4 =
      !![1, 0, 0, 0, 0; 1, 1, 0, 0, 0; 4, 5, 1, 0, 0; 22, 30, 9, 1, 0; 140, 200, 72, 13, 1]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    rw [Combinatorics.RiordanArray.leadPrincipal_apply, preFussCatalanRiordan_zero_entry]
    fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Combinatorics.RiordanArray.leadPrincipal_apply, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
      preFussCatalanRiordan_int_natCast (by omega)]
    fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Combinatorics.RiordanArray.leadPrincipal_apply, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      preFussCatalanRiordan_int_natCast (by omega)]
    fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Combinatorics.RiordanArray.leadPrincipal_apply, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
      preFussCatalanRiordan_int_natCast (by omega)]
    fin_cases i <;> fin_cases j <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Combinatorics.RiordanArray.leadPrincipal_apply, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl,
      preFussCatalanRiordan_int_natCast (by omega)]
    fin_cases i <;> fin_cases j <;> decide

/-- Concrete `5 × 5` production-matrix verifications for the first five
pre-Fuss–Catalan–Riordan arrays (`r = 0, 1, 2, 3, 4`). -/
theorem preFussCatalanRiordan_productionMatrix_tables :
    let P (r : ℤ) :=
      productionMatrix (preFussCatalanRiordan ℤ r).toMatrix
        (preFussCatalanRiordan ℤ r).isLowerTriangular_toMatrix
        (preFussCatalanRiordan ℤ r).isUnit_entry_diag
    ((P 0).leadPrincipal 4 =
      !![1, 1, 0, 0, 0; -1, 0, 1, 0, 0; 1, 0, 0, 1, 0; -1, 0, 0, 0, 1; 1, 0, 0, 0, 0]) ∧
    ((P 1).leadPrincipal 4 =
      !![1, 1, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 1, 1, 0; 0, 0, 0, 1, 1; 0, 0, 0, 0, 1]) ∧
    ((P 2).leadPrincipal 4 =
      !![1, 1, 0, 0, 0; 1, 2, 1, 0, 0; 0, 1, 2, 1, 0; 0, 0, 1, 2, 1; 0, 0, 0, 1, 2]) ∧
    ((P 3).leadPrincipal 4 =
      !![1, 1, 0, 0, 0; 2, 3, 1, 0, 0; 1, 3, 3, 1, 0; 0, 1, 3, 3, 1; 0, 0, 1, 3, 3]) ∧
    ((P 4).leadPrincipal 4 =
      !![1, 1, 0, 0, 0; 3, 4, 1, 0, 0; 3, 6, 4, 1, 0; 1, 4, 6, 4, 1; 0, 1, 4, 6, 4]) := by
  intro P
  have hcol0 : ∀ r : ℤ, ∀ i : ℕ, P r i 0 = genBinomInt (r - 1) i := by
    intro r i
    have hp := productionMatrix_riordanArray_zero (preFussCatalanRiordan ℤ r)
      (isNormalized_preFussCatalanRiordan ℤ r) i
    change P r i 0 = _ at hp
    rw [hp, Combinatorics.RiordanArray.zSeq_def, zSeries_preFussCatalanRiordan,
      coeff_zpow_oneAddXUnit, Int.cast_id]
  have hcolS : ∀ r : ℤ, ∀ i k : ℕ, P r i (k + 1) =
      if k ≤ i then genBinomInt r (i - k) else 0 := by
    intro r i k
    have hp := productionMatrix_riordanArray_succ (preFussCatalanRiordan ℤ r) i k
    change P r i (k + 1) = _ at hp
    rw [hp]
    simp_rw [Combinatorics.RiordanArray.aSeq_def, aSeries_preFussCatalanRiordan,
      coeff_zpow_oneAddXUnit, Int.cast_id]
  have hz0 : ∀ i : ℕ, genBinomInt (-1) i = (-1 : ℤ) ^ i := by
    intro i
    rw [genBinomInt_def, zpow_neg_one, val_inv_oneAddXUnit, PowerSeries.coeff_mk]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.leadPrincipal_apply]
    fin_cases j
    · rw [hcol0 0 i.1, show (0 : ℤ) - 1 = -1 from rfl, hz0]
      fin_cases i <;> decide
    all_goals
    · rw [hcolS, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, genBinomInt_natCast]
      fin_cases i <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.leadPrincipal_apply]
    fin_cases j
    · rw [hcol0 1 i.1, show (1 : ℤ) - 1 = ((0 : ℕ) : ℤ) from rfl, genBinomInt_natCast]
      fin_cases i <;> decide
    all_goals
    · rw [hcolS, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, genBinomInt_natCast]
      fin_cases i <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.leadPrincipal_apply]
    fin_cases j
    · rw [hcol0 2 i.1, show (2 : ℤ) - 1 = ((1 : ℕ) : ℤ) from rfl, genBinomInt_natCast]
      fin_cases i <;> decide
    all_goals
    · rw [hcolS, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, genBinomInt_natCast]
      fin_cases i <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.leadPrincipal_apply]
    fin_cases j
    · rw [hcol0 3 i.1, show (3 : ℤ) - 1 = ((2 : ℕ) : ℤ) from rfl, genBinomInt_natCast]
      fin_cases i <;> decide
    all_goals
    · rw [hcolS, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, genBinomInt_natCast]
      fin_cases i <;> decide
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.leadPrincipal_apply]
    fin_cases j
    · rw [hcol0 4 i.1, show (4 : ℤ) - 1 = ((3 : ℕ) : ℤ) from rfl, genBinomInt_natCast]
      fin_cases i <;> decide
    all_goals
    · rw [hcolS, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, genBinomInt_natCast]
      fin_cases i <;> decide

/-- Counterexample witness for the quaternary numerical table slips (`r = 4` Fuss–Catalan row `6`,
columns `2`–`3`, and `r = 4` pre-Fuss–Catalan column `1`, rows `3`–`4`). -/
theorem erratum_lines_547_754_int :
    fussCatalanMatrix ℤ 4 6 2 = 32890 ∧
      fussCatalanMatrix ℤ 4 6 2 ≠ 7752 ∧
      fussCatalanMatrix ℤ 4 6 3 = 53820 ∧
      fussCatalanMatrix ℤ 4 6 3 ≠ 32890 ∧
      (preFussCatalanRiordan ℤ 4).entry 3 1 = 30 ∧
      (preFussCatalanRiordan ℤ 4).entry 3 1 ≠ 10 ∧
      (preFussCatalanRiordan ℤ 4).entry 4 1 = 200 ∧
      (preFussCatalanRiordan ℤ 4).entry 4 1 ≠ 20 := by
  have hfc2 : fussCatalanMatrix ℤ 4 6 2 = 32890 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, fussCatalanMatrix_int_natCast]
    decide
  have hfc3 : fussCatalanMatrix ℤ 4 6 3 = 53820 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, fussCatalanMatrix_int_natCast]
    decide
  have hp3 : (preFussCatalanRiordan ℤ 4).entry 3 1 = 30 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, preFussCatalanRiordan_int_natCast (by omega)]
    decide
  have hp4 : (preFussCatalanRiordan ℤ 4).entry 4 1 = 200 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, preFussCatalanRiordan_int_natCast (by omega)]
    decide
  rw [hfc2, hfc3, hp3, hp4]
  decide

end Papers.arxiv_2505_16718

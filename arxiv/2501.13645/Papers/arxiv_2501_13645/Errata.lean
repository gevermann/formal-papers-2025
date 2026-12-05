module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Cornerless, peakless,
   valleyless Motzkin paths (regular and skew) and applications to bargraphs", arXiv:2501.13645,
   https://arxiv.org/abs/2501.13645v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13645.RegularAutomaton
public import Papers.arxiv_2501_13645.SkewKernel

/-!
# Formal Counterexamples for Source Discrepancies

Standard-Lean-axioms counterexamples and disproofs for the four repairable source discrepancies
in Helmut Prodinger, *Cornerless, peakless, valleyless Motzkin paths (regular and skew) and
applications to bargraphs* (`arXiv:2501.13645v1`):

1. Missing factor `z` before `H(u)` in the printed bivariate functional equation for `G(u)`
   (`regGGen_literal_ne`).
2. Swapped prose assignment of `σ` to peaks (`UD`) and `τ` to valleys (`DU`), whereas the
   automaton recursions and all derived generating functions attach `σ` to valleys (`DU`) and
   `τ` to peaks (`UD`) (`regTotalWeight_prose_swap_ne`,
   `regTotalWeight_zero_one_ne_card_peakless`, `skewTotalWeight_prose_swap_ne`,
   `skewTotalWeight_zero_one_ne_card_peakless`).
3. Duplicated `σ = 0, τ = 1` bivariate expansion printed under `σ = 1, τ = 0`
   (`regTotalWeight_one_zero_two_zero_eq`, `regTotalWeight_one_zero_two_zero_ne_printed`,
   `regBiv_one_zero_two_eq`, `regBiv_one_zero_two_ne_printed`).
4. Missing leading minus sign in the printed reduced numerator for the skew generating function
   `H(u)`: the concrete specialization at `(σ, τ) = (1, 1)` over `ℚ` is proved as
   `Papers.arxiv_2501_13645.skewReducedNumH_literal_ne` in `SkewKernel.lean`, and
   `skewReducedNumH_literal_ne_general` below generalizes this disproof to arbitrary parameters
   `σ, τ` over any nontrivial commutative ring in which `2` is invertible.

## Main declarations

* `Papers.arxiv_2501_13645.regGGen_literal_ne`: refutation of the literal bivariate equation
  for `G(u)` omitting the factor `z` on `H(u)`.
* `Papers.arxiv_2501_13645.regTotalWeight_prose_swap_ne`,
  `Papers.arxiv_2501_13645.regTotalWeight_zero_one_ne_card_peakless`,
  `Papers.arxiv_2501_13645.skewTotalWeight_prose_swap_ne`,
  `Papers.arxiv_2501_13645.skewTotalWeight_zero_one_ne_card_peakless`: refutations of the
  prose-swapped `σ`/`τ` convention for regular and skew Motzkin paths.
* `Papers.arxiv_2501_13645.regTotalWeight_one_zero_two_zero_eq`,
  `Papers.arxiv_2501_13645.regTotalWeight_one_zero_two_zero_ne_printed`,
  `Papers.arxiv_2501_13645.regBiv_one_zero_two_eq`,
  `Papers.arxiv_2501_13645.regBiv_one_zero_two_ne_printed`: exact evaluation and refutation of
  the duplicated `z^2` coefficient printed at `σ = 1, τ = 0`.
* `Papers.arxiv_2501_13645.skewReducedNumH_literal_ne_general`: general refutation of the
  unsigned reduced numerator for skew `H(u)` for arbitrary parameters `σ, τ`.
-/

public section

namespace Papers.arxiv_2501_13645

open Combinatorics PowerSeries

/-! ## Missing Factor in the Bivariate Equation for `G(u)` -/

/-- The literal bivariate equation `G(u) = 1 + z F(u) + z G(u) + H(u)` without the factor `z` on
`H(u)` fails already at `(σ, τ) = (1, 1)` in coefficient `[u^0 z^2]`. -/
theorem regGGen_literal_ne :
    regGGen (1 : ℚ) 1 ≠
      1 + C (X : ℚ⟦X⟧) * regFGen 1 1 + C (X : ℚ⟦X⟧) * regGGen 1 1 + regHGen 1 1 := by
  intro hlit
  have htrue :
      regGGen (1 : ℚ) 1 =
        1 + C (X : ℚ⟦X⟧) * regFGen 1 1 + C (X : ℚ⟦X⟧) * regGGen 1 1 +
          C (X : ℚ⟦X⟧) * regHGen 1 1 :=
    regGGen_eq (1 : ℚ) 1
  have hH : C (X : ℚ⟦X⟧) * regHGen 1 1 = regHGen 1 1 :=
    add_left_cancel (htrue.symm.trans hlit)
  have h2 := congrArg (fun P ↦ coeff 2 (constantCoeff P)) hH
  simp only [map_mul, constantCoeff_C, ← coeff_zero_eq_constantCoeff, coeff_regHGen,
    coeff_succ_X_mul, coeff_regHSeries] at h2
  have h10 : regLayerWeight (1 : ℚ) 1 1 .layerH 0 = 0 := by simp
  have h20 : regLayerWeight (1 : ℚ) 1 2 .layerH 0 = 1 := by simp
  rw [h10, h20] at h2
  exact zero_ne_one h2

/-! ## Exact Low-Degree Evaluations and Prose Swap Refutations -/

private theorem regTotalWeight_zero_one_two_zero_eq :
    regTotalWeight (0 : ℕ) 1 2 0 = 2 := by
  simp [regTotalWeight_def]

/-- Exact peakless regular excursion count at length `2`: only the path `HH` avoids peaks `UD`. -/
theorem regTotalWeight_one_zero_two_zero_eq :
    regTotalWeight (1 : ℕ) 0 2 0 = 1 := by
  simp [regTotalWeight_def]

private theorem skewTotalWeight_zero_one_two_zero_eq :
    skewTotalWeight (0 : ℕ) 1 2 0 = 2 := by
  simp [skewTotalWeight_def]

private theorem skewTotalWeight_one_zero_two_zero_eq :
    skewTotalWeight (1 : ℕ) 0 2 0 = 1 := by
  simp [skewTotalWeight_def]

/-- The automaton weight at `(σ, τ) = (0, 1)` does not match the prose-swapped weighting
`σ^{#UD} τ^{#DU}`: at length `2` and terminal height `0`, the former is `2` while the latter is
`1`. -/
theorem regTotalWeight_prose_swap_ne :
    regTotalWeight (0 : ℕ) 1 2 0 ≠
      ∑ ω : MotzkinPath 2 0 0, (0 : ℕ) ^ countUD ω * (1 : ℕ) ^ countDU ω := by
  have hrhs :
      (∑ ω : MotzkinPath 2 0 0, (0 : ℕ) ^ countUD ω * (1 : ℕ) ^ countDU ω) =
        regTotalWeight (1 : ℕ) 0 2 0 := by
    rw [regTotalWeight_eq_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ mul_comm _ _
  rw [hrhs, regTotalWeight_zero_one_two_zero_eq, regTotalWeight_one_zero_two_zero_eq]
  decide

/-- Setting `(σ, τ) = (0, 1)` in the regular automaton does not count peakless Motzkin paths:
at length `2` and terminal height `0`, `regTotalWeight 0 1 2 0 = 2` whereas there is only `1`
peakless excursion. -/
theorem regTotalWeight_zero_one_ne_card_peakless :
    regTotalWeight (0 : ℕ) 1 2 0 ≠
      Fintype.card {ω : MotzkinPath 2 0 0 // IsPeakless ω} := by
  rw [← regTotalWeight_one_zero 2 0, regTotalWeight_zero_one_two_zero_eq,
    regTotalWeight_one_zero_two_zero_eq]
  decide

/-- The skew automaton weight at `(σ, τ) = (0, 1)` does not match the prose-swapped weighting
`σ^{#UD} τ^{#DU}` over admissible skew Motzkin paths of length `2` ending at height `0`. -/
theorem skewTotalWeight_prose_swap_ne :
    skewTotalWeight (0 : ℕ) 1 2 0 ≠
      ∑ ω ∈ (Finset.univ : Finset (SkewMotzkinPath 2 0 0)).filter IsSkewAdmissible,
        (0 : ℕ) ^ skewCountUD ω * (1 : ℕ) ^ skewCountDU ω := by
  have hrhs :
      (∑ ω ∈ (Finset.univ : Finset (SkewMotzkinPath 2 0 0)).filter IsSkewAdmissible,
        (0 : ℕ) ^ skewCountUD ω * (1 : ℕ) ^ skewCountDU ω) =
        skewTotalWeight (1 : ℕ) 0 2 0 := by
    rw [skewTotalWeight_eq_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ mul_comm _ _
  rw [hrhs, skewTotalWeight_zero_one_two_zero_eq, skewTotalWeight_one_zero_two_zero_eq]
  decide

/-- Setting `(σ, τ) = (0, 1)` in the skew automaton does not count peakless admissible skew
Motzkin paths: at length `2` and terminal height `0`, `skewTotalWeight 0 1 2 0 = 2` whereas
there is only `1` peakless skew excursion. -/
theorem skewTotalWeight_zero_one_ne_card_peakless :
    skewTotalWeight (0 : ℕ) 1 2 0 ≠
      Fintype.card {ω : SkewMotzkinPath 2 0 0 // IsSkewPeakless ω} := by
  rw [← skewTotalWeight_one_zero 2 0, skewTotalWeight_zero_one_two_zero_eq,
    skewTotalWeight_one_zero_two_zero_eq]
  decide

/-! ## Duplicated Bivariate Expansion at `σ = 1, τ = 0` -/

/-- The printed constant term `2` of the `[z^2]` coefficient at `σ = 1, τ = 0` disagrees with
the true peakless excursion count `1`. -/
theorem regTotalWeight_one_zero_two_zero_ne_printed :
    regTotalWeight (1 : ℕ) 0 2 0 ≠ 2 := by
  rw [regTotalWeight_one_zero_two_zero_eq]
  decide

/-- Exact bivariate `[z^2]` polynomial at `σ = 1, τ = 0`: `1 + 2 u + u^2` (rather than the
printed duplicate `2 + 2 u + u^2`). -/
theorem regBiv_one_zero_two_eq (u : ℤ) :
    (∑ i ∈ Finset.range 3, regTotalWeight (1 : ℤ) 0 2 i * u ^ i) = 1 + 2 * u + u ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : regTotalWeight (1 : ℤ) 0 2 0 = 1 := by simp [regTotalWeight_def]
  have h1 : regTotalWeight (1 : ℤ) 0 2 1 = 2 := by simp [regTotalWeight_def]
  have h2 : regTotalWeight (1 : ℤ) 0 2 2 = 1 := by simp [regTotalWeight_def]
  rw [h0, h1, h2]
  simp only [pow_zero, pow_one, one_mul, mul_one]

/-- Evaluating the `[z^2]` bivariate polynomial for `σ = 1, τ = 0` at `u = 0` gives `1 ≠ 2`,
refuting the duplicated printed expansion `(2 u + u^2 + 2) z^2`. -/
theorem regBiv_one_zero_two_ne_printed :
    (∑ i ∈ Finset.range 3, regTotalWeight (1 : ℤ) 0 2 i * (0 : ℤ) ^ i) ≠ 2 := by
  rw [regBiv_one_zero_two_eq 0]
  decide

/-! ## Unsigned Reduced Numerator for Skew `H(u)` -/

/-- General refutation of the printed unsigned reduced numerator for skew `H(u)`: over any
nontrivial commutative ring `R` in which `2` is invertible and for arbitrary parameters
`σ, τ : R`, omitting the leading minus sign contradicts `[u^0 z^3]`. -/
theorem skewReducedNumH_literal_ne_general {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Nontrivial R] (σ τ : R) :
    (C (X : R⟦X⟧) * X - C (skewZR1 σ τ)) * skewHGen σ τ ≠
      C (X ^ 2 * (-1 + C τ +
        (skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0))) := by
  intro hlit
  have htrue := skewReducedDenom_mul_skewHGen σ τ
  rw [skewReducedNumH_def] at htrue
  have hEq :
      -C (X ^ 2 * (-1 + C τ +
        (skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0))) =
      C (X ^ 2 * (-1 + C τ +
        (skewGSeries σ τ 0 + skewHSeries σ τ 0 + skewKSeries σ τ 0))) :=
    htrue.symm.trans hlit
  have h3 := congrArg (fun P ↦ coeff 3 (constantCoeff P)) hEq
  simp only [map_neg, constantCoeff_C, coeff_X_pow_mul', show (2 : ℕ) ≤ 3 by decide, ↓reduceIte,
    show 3 - 2 = 1 by rfl, map_add, coeff_one, coeff_C, show (1 : ℕ) ≠ 0 by decide,
    coeff_skewGSeries, coeff_skewHSeries, coeff_skewKSeries] at h3
  have h1G : skewLayerWeight σ τ 1 .layerG 0 = 1 := by simp
  have h1H : skewLayerWeight σ τ 1 .layerH 0 = 0 := by simp
  have h1K : skewLayerWeight σ τ 1 .layerK 0 = 0 := by simp
  rw [h1G, h1H, h1K] at h3
  simp only [neg_zero, zero_add, add_zero] at h3
  have htwo : (2 : R) = 0 := by
    have hadd : (1 : R) + 1 = 0 := by
      calc
        (1 : R) + 1 = 1 + -1 := congrArg ((1 : R) + ·) h3.symm
        _ = 0 := add_neg_cancel 1
    rwa [one_add_one_eq_two] at hadd
  have hone : (1 : R) = 0 := by
    calc
      (1 : R) = ⅟(2 : R) * 2 := (invOf_mul_self (2 : R)).symm
      _ = ⅟(2 : R) * 0 := congrArg (⅟(2 : R) * ·) htwo
      _ = 0 := mul_zero _
  exact one_ne_zero hone

end Papers.arxiv_2501_13645

module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Christophe Vignat,
"Powers of the arcsine and infinite classes of series involving central binomial coefficients",
arXiv:2511.18032 (v1), https://arxiv.org/abs/2511.18032. Original paper copyright (c) 2025
Karl Dilcher, Christophe Vignat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Papers.arxiv_2511_18032.FirstPower
import Papers.arxiv_2511_18032.PowerSeriesTransform
import Papers.arxiv_2511_18032.SecondPower

/-!
# Hypergeometric Series Identifications and Transformations from Powers of the Arcsine

This module formalizes Section 9 of Dilcher and Vignat (`arXiv:2511.18032v1`) on
connections between central-binomial series arising from `Real.arcsin` and `Real.arcsin ^ 2` and the
Gaussian (`ordinaryHypergeometric`, `${}_2F_1`) and generalized (`Hypergeometric.generalized`,
`${}_pF_q`) hypergeometric functions. Specifically, we establish:

1. **Hypergeometric series and tail-sum identifications** on `|x| < 1` expressing shifted
   central-binomial infinite series and finite partial sums in terms of `ordinaryHypergeometric`
   (`${}_2F_1`) and `Hypergeometric.generalized` (`${}_3F_2`), together with the classical Gaussian
   hypergeometric representation `Real.arcsin x = x * ordinaryHypergeometric (1 / 2) (1 / 2) (3 / 2)
   (x ^ 2)`.
2. **Gaussian hypergeometric transformation for shifted first-power series**: unconditional proof of
   `ordinaryHypergeometric (1 / 2) (n + 1 / 2) (n + 3 / 2) (x ^ 2) = √(1 - x ^ 2) *
   ordinaryHypergeometric 1 (n + 1) (n + 3 / 2) (x ^ 2)` (and its `Hypergeometric.generalized`
   counterpart) for `n : ℕ` and `|x| < 1`, alongside the direct algebraic equivalence with the
   even-shift first-power arcsine series identity on `|x| < 1`, `x ≠ 0`.
3. **Pfaff's transformation, analytic continuation on `(-1, 1)`, and `${}_3F_2`–`${}_2F_1` product
   identity**: Euler-integral proof of Pfaff's transformation
   `ordinaryHypergeometric a b c u = (1 - u) ^ (-a) * ordinaryHypergeometric a (c - b) c
   (u / (u - 1))` for `0 < b < c` and `-1 < u < 1 / 2`, derivation of the intermediate `${}_3F_2`
   linear combination identity at `u = x ^ 2`, extension to all `|u| < 1` via complex analytic
   continuation on `Metric.ball (0 : ℂ) 1`, unconditional proof of the headline identity expressing
   `(2n - 1) * {}_3F_2(1, 1, n; 3 / 2, n + 1; x) + {}_3F_2(1, n, n; n + 1 / 2, n + 1; x)` as
   `2n * {}_2F_1(1 / 2, 1; 3 / 2; x / (x - 1)) * {}_2F_1(1, n; n + 1 / 2; x)` for `1 ≤ n` and
   `-1 < x < 1 / 2`, and direct algebraic equivalence with the even-shift second-power series
   identity.

## Main declarations

All declarations live in `namespace Papers.arxiv_2511_18032`.

* `tsum_centralBinom_div_eq_ordinaryHypergeometric`,
  `sum_odd_div_centralBinom_eq_arcsin_sub_ordinaryHypergeometric`,
  `arcsin_eq_mul_ordinaryHypergeometric`, `tsum_even_div_centralBinom_eq_generalized_three_two`,
  `half_sum_even_div_centralBinom_eq_arcsin_sq_sub_generalized_three_two`: hypergeometric
  representations of central-binomial series and partial sums on `|x| < 1`.
* `tsum_centralBinom_even_iff_ordinaryHypergeometric`,
  `ordinaryHypergeometric_half_add_half_eq_sqrt_mul`,
  `generalized_two_one_half_add_half_eq_sqrt_mul`: equivalence with the even first-power series
  evaluation and unconditional `${}_2F_1` quadratic-argument identity on `|x| < 1`.
* `ordinaryHypergeometric_pfaff_transform`, `ordinaryHypergeometric_half_half_three_halves_pfaff`:
  Pfaff's linear fractional transformation on `(-1, 1 / 2)` and its `(1 / 2, 1 / 2; 3 / 2)`
  specialization.
* `generalized_three_two_sq_combination_eq`, `not_printed_eq_8_14_at_zero_one_half`,
  `generalized_three_two_combination_eq`: intermediate `${}_3F_2` combination identity at `x ^ 2`,
  counterexample witness at `n = 0`, `x = 1 / 2` to the unamended display without `√(1 - x ^ 2)`,
  and analytic extension to all `|u| < 1`.
* `generalized_three_two_linear_comb_eq_mul_ordinaryHypergeometric`,
  `generalized_three_two_linear_comb_eq_mul_generalized_two_one`,
  `tsum_two_mul_pow_even_iff_generalized_three_two`: unconditional `${}_3F_2` linear combination /
  `${}_2F_1` product identity on `(-1, 1 / 2)` for `1 ≤ n` and direct equivalence with the even
  second-power series evaluation.

## Source correspondence

* `\label{8.7}`: represented canonically by `Hypergeometric.generalized` and
  `ordinaryHypergeometric` (`Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric`).
* `\label{cor:8.2}`:
  `tsum_centralBinom_div_eq_ordinaryHypergeometric`,
  `sum_odd_div_centralBinom_eq_arcsin_sub_ordinaryHypergeometric`,
  `tsum_centralBinom_even_iff_ordinaryHypergeometric`,
  `ordinaryHypergeometric_half_add_half_eq_sqrt_mul`,
  `generalized_two_one_half_add_half_eq_sqrt_mul`.
* `\label{cor:8.3}` (`\label{8.11}`, repaired `\label{8.14}`, and
  Pfaff's transformation):
  `arcsin_eq_mul_ordinaryHypergeometric`, `tsum_even_div_centralBinom_eq_generalized_three_two`,
  `half_sum_even_div_centralBinom_eq_arcsin_sq_sub_generalized_three_two`,
  `ordinaryHypergeometric_pfaff_transform`, `ordinaryHypergeometric_half_half_three_halves_pfaff`,
  `generalized_three_two_sq_combination_eq`, `not_printed_eq_8_14_at_zero_one_half`,
  `generalized_three_two_combination_eq`,
  `generalized_three_two_linear_comb_eq_mul_ordinaryHypergeometric`,
  `generalized_three_two_linear_comb_eq_mul_generalized_two_one`,
  `tsum_two_mul_pow_even_iff_generalized_three_two`.

## Formalization Notes

* Statement discrepancy in the proof of `\label{cor:8.3}`, intermediate equation `\label{8.14}`:
  when substituting `\eqref{8.10}`, `\eqref{8.12}`, and `\eqref{8.13}` into `\eqref{4.12}` at `2n`,
  the factor `√(1 - x ^ 2)` multiplying the finite odd sum in `\eqref{4.12}` remains on the
  right-hand side of `\eqref{8.14}`, yielding `(2n + 2) / (2n + 1) * √(1 - x ^ 2) *
  {}_2F_1(1 / 2, 1 / 2; 3 / 2; x ^ 2) * {}_2F_1(1, n + 1; n + 3 / 2; x ^ 2)`. That `√(1 - x ^ 2)`
  factor was omitted in the displayed equation `\eqref{8.14}` (which fails as printed at `n = 0`,
  `x = 1 / 2`; see `not_printed_eq_8_14_at_zero_one_half`), but was retained in the subsequent step
  where substituting Pfaff's transformation `{}_2F_1(1 / 2, 1 / 2; 3 / 2; x ^ 2) =
  (1 / √(1 - x ^ 2)) * {}_2F_1(1 / 2, 1; 3 / 2; x ^ 2 / (x ^ 2 - 1))` cancels `√(1 - x ^ 2)` to
  give the exact headline identity `\eqref{8.11}` in `\label{cor:8.3}`. Also, because the series
  in `\eqref{8.11}` are defined by the power series `\eqref{8.7}` with arguments `x` and
  `x / (x - 1)`, their simultaneous domain of convergence is `|x| < 1` and `|x / (x - 1)| < 1`,
  i.e., `-1 < x < 1 / 2`.
-/

public section

namespace Papers.arxiv_2511_18032

noncomputable section

open Filter Finset Polynomial Real
open scoped Topology

/-! ### Auxiliary arithmetic, Pochhammer, and real-to-complex hypergeometric lemmas -/

private lemma centralBinom_cast_ne_zero (m : ℕ) : ((2 * m).choose m : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.centralBinom_eq_two_mul_choose m ▸ (Nat.centralBinom_pos m).ne')

private lemma succ_mul_centralBinom_succ_cast (m : ℕ) :
    ((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
  have h := Nat.succ_mul_centralBinom_succ m
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  exact_mod_cast h

private lemma centralBinom_succ_cast_eq (m : ℕ) :
    ((2 * (m + 1)).choose (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hm1]
  linarith [succ_mul_centralBinom_succ_cast m]

private lemma norm_sq_lt_one_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : ‖(x ^ 2 : ℝ)‖ < 1 := by
  rw [Real.norm_of_nonneg (sq_nonneg x), ← sq_abs]
  exact pow_lt_one₀ (abs_nonneg x) hx (by norm_num)

private lemma abs_sq_lt_one_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : |x ^ 2| < 1 := by
  simpa only [Real.norm_eq_abs] using norm_sq_lt_one_of_abs_lt_one hx

private lemma one_sub_sq_pos_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : 0 < 1 - x ^ 2 := by
  nlinarith [abs_lt.mp hx]

private lemma ascPochhammer_pos_of_pos {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma nonResonantLower_of_pos {q : ℕ} {b : Fin q → ℝ} (hb : ∀ j, 0 < b j) :
    Hypergeometric.NonResonantLower (fun j ↦ (b j : ℂ)) := by
  rw [Hypergeometric.nonResonantLower_iff]
  intro j m
  have hpos : 0 < b j + (m : ℝ) := add_pos_of_pos_of_nonneg (hb j) (Nat.cast_nonneg m)
  exact_mod_cast hpos.ne'

private lemma summable_generalizedCoeff_real_of_abs_lt_one {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℝ) {b : Fin q → ℝ} (hb : ∀ j, 0 < b j) {u : ℝ} (hu : |u| < 1) :
    Summable (fun k : ℕ ↦ Hypergeometric.generalizedCoeff a b u k) := by
  have hu_c : ‖(u : ℂ)‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have hsum_c := Hypergeometric.summable_generalizedCoeff_of_norm_lt_one hpq
    (fun i ↦ (a i : ℂ)) (nonResonantLower_of_pos hb) hu_c
  have hnorm : Summable (fun k : ℕ ↦ ‖Hypergeometric.generalizedCoeff a b u k‖) := by
    refine hsum_c.norm.congr fun k ↦ ?_
    have hm : ((Hypergeometric.generalizedCoeff a b u k : ℝ) : ℂ) =
        Hypergeometric.generalizedCoeff (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) (u : ℂ) k :=
      Hypergeometric.map_generalizedCoeff (algebraMap ℝ ℂ) a b u k
    rw [← hm]
    exact Complex.norm_real _
  exact hnorm.of_norm

private lemma hasSum_generalized_real_of_abs_lt_one {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℝ) {b : Fin q → ℝ} (hb : ∀ j, 0 < b j) {u : ℝ} (hu : |u| < 1) :
    HasSum (fun k : ℕ ↦ Hypergeometric.generalizedCoeff a b u k)
      (Hypergeometric.generalized a b u) := by
  rw [Hypergeometric.generalized_def]
  exact (summable_generalizedCoeff_real_of_abs_lt_one hpq a hb hu).hasSum

private lemma ofReal_generalized_eq {p q : ℕ} (hpq : p ≤ q + 1)
    (a : Fin p → ℝ) {b : Fin q → ℝ} (hb : ∀ j, 0 < b j) {u : ℝ} (hu : |u| < 1) :
    ((Hypergeometric.generalized a b u : ℝ) : ℂ) =
      Hypergeometric.generalized (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) (u : ℂ) := by
  have hsum := summable_generalizedCoeff_real_of_abs_lt_one hpq a hb hu
  rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def]
  have htsum := Complex.ofRealCLM.map_tsum hsum
  simp only [Complex.ofRealCLM_apply] at htsum
  rw [htsum]
  exact tsum_congr fun k ↦ Hypergeometric.map_generalizedCoeff (algebraMap ℝ ℂ) a b u k

private lemma generalizedCoeff_succ_real {p q : ℕ} (a : Fin p → ℝ) {b : Fin q → ℝ}
    (hb : ∀ j, 0 < b j) (z : ℝ) (k : ℕ) :
    Hypergeometric.generalizedCoeff a b z (k + 1) =
      (((∏ i : Fin p, (a i + (k : ℝ))) * z) /
          (((k : ℝ) + 1) * ∏ j : Fin q, (b j + (k : ℝ)))) *
        Hypergeometric.generalizedCoeff a b z k :=
  Hypergeometric.generalizedCoeff_succ a b z k
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (fun j ↦ (ascPochhammer_pos_of_pos (hb j) (k + 1)).ne')

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, f j = ∑ j ∈ Finset.range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, Finset.sum_range_succ]

/-! ### 1. Hypergeometric Series and Partial-Sum Identifications -/

/-- Shifted central-binomial power series representation in terms of Gauss's ordinary
hypergeometric function for `n : ℕ` and `|x| < 1`:
`∑' k, ((2k).choose k / (2k + 2n + 1)) * (x / 2)^{2k} =
(1 / (2n + 1)) * ₂F₁(1 / 2, n + 1 / 2; n + 3 / 2; x^2)`. -/
theorem tsum_centralBinom_div_eq_ordinaryHypergeometric (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    (∑' k : ℕ, ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1) * (x / 2) ^ (2 * k)) =
      1 / (2 * (n : ℝ) + 1) *
        ordinaryHypergeometric (1 / 2) ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2) (x ^ 2) := by
  have hx2 : ‖(x ^ 2 : ℝ)‖ < 1 := norm_sq_lt_one_of_abs_lt_one hx
  have hsum := (hasSum_ordinaryHypergeometric (1 / 2 : ℝ) ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2)
    hx2).mul_left (1 / (2 * (n : ℝ) + 1))
  have hb_pos : ∀ j : Fin 1, 0 < (![(n : ℝ) + 3 / 2] : Fin 1 → ℝ) j := fun j ↦ by
    fin_cases j; dsimp; positivity
  have hterm : ∀ k : ℕ,
      1 / (2 * (n : ℝ) + 1) *
          (ordinaryHypergeometricCoefficient (1 / 2 : ℝ) ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2) k *
            (x ^ 2) ^ k) =
        ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1) * (x / 2) ^ (2 * k) := by
    intro k
    rw [← Hypergeometric.generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient]
    induction k with
    | zero =>
      rw [Hypergeometric.generalizedCoeff_zero]
      simp
    | succ k ih =>
      rw [generalizedCoeff_succ_real _ hb_pos (x ^ 2) k, Fin.prod_univ_two, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : 1 / (2 * (n : ℝ) + 1) *
          ((((1 / 2 + (k : ℝ)) * ((n : ℝ) + 1 / 2 + (k : ℝ)) * x ^ 2) /
              (((k : ℝ) + 1) * ((n : ℝ) + 3 / 2 + (k : ℝ)))) *
            Hypergeometric.generalizedCoeff ![1 / 2, (n : ℝ) + 1 / 2] ![(n : ℝ) + 3 / 2]
              (x ^ 2) k) =
          (((1 / 2 + (k : ℝ)) * ((n : ℝ) + 1 / 2 + (k : ℝ)) * x ^ 2) /
              (((k : ℝ) + 1) * ((n : ℝ) + 3 / 2 + (k : ℝ)))) *
            (1 / (2 * (n : ℝ) + 1) *
              Hypergeometric.generalizedCoeff ![1 / 2, (n : ℝ) + 1 / 2] ![(n : ℝ) + 3 / 2]
                (x ^ 2) k) := by ring
      rw [h1, ih]
      have hpow : (x / 2) ^ (2 * (k + 1)) = (x ^ 2 / 4) * (x / 2) ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
        ring
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hn3 : ((n : ℝ) + 3 / 2 + (k : ℝ)) ≠ 0 := by positivity
      have hd0 : (2 * (k : ℝ) + 2 * (n : ℝ) + 1) ≠ 0 := by positivity
      have hd1 : (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ) + 1) ≠ 0 := by positivity
      rw [centralBinom_succ_cast_eq k, hpow]
      push_cast at hd1 ⊢
      field_simp [hk1, hn3, hd0, hd1]
      ring
  exact (hsum.congr_fun fun k ↦ (hterm k).symm).tsum_eq

/-- Finite odd central-binomial partial-sum identity in terms of `Real.arcsin` and Gauss's ordinary
hypergeometric function for `n : ℕ` and `|x| < 1`. -/
theorem sum_odd_div_centralBinom_eq_arcsin_sub_ordinaryHypergeometric
    (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    (∑ j ∈ Finset.range n,
        (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ))) =
      2 * (Real.arcsin x / √(1 - x ^ 2)) -
        (2 * x) ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) *
          ordinaryHypergeometric 1 ((n : ℝ) + 1) ((n : ℝ) + 3 / 2) (x ^ 2) := by
  have hx2 : ‖(x ^ 2 : ℝ)‖ < 1 := norm_sq_lt_one_of_abs_lt_one hx
  have htail := hasSum_two_mul_pow_odd_div_centralBinom_tail hx n
  set C : ℝ := (2 * x) ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ))
  have hhg := (hasSum_ordinaryHypergeometric (1 : ℝ) ((n : ℝ) + 1) ((n : ℝ) + 3 / 2)
    hx2).mul_left C
  have hb_pos : ∀ j : Fin 1, 0 < (![(n : ℝ) + 3 / 2] : Fin 1 → ℝ) j := fun j ↦ by
    fin_cases j; dsimp; positivity
  have hterm : ∀ k : ℕ,
      (2 * x) ^ (2 * (n + k) + 1) /
          (((2 * (n + k)).choose (n + k) : ℝ) * (2 * ((n + k : ℕ) : ℝ) + 1)) =
        C * (ordinaryHypergeometricCoefficient (1 : ℝ) ((n : ℝ) + 1) ((n : ℝ) + 3 / 2) k *
          (x ^ 2) ^ k) := by
    intro k
    rw [← Hypergeometric.generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient]
    induction k with
    | zero =>
      rw [Hypergeometric.generalizedCoeff_zero]
      simp only [C, Nat.add_zero, mul_one]
      rw [mul_comm (2 * (n : ℝ) + 1)]
    | succ k ih =>
      rw [generalizedCoeff_succ_real _ hb_pos (x ^ 2) k, Fin.prod_univ_two, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hassoc : C * ((((1 + (k : ℝ)) * ((n : ℝ) + 1 + (k : ℝ)) * x ^ 2) /
              (((k : ℝ) + 1) * ((n : ℝ) + 3 / 2 + (k : ℝ)))) *
            Hypergeometric.generalizedCoeff ![1, (n : ℝ) + 1] ![(n : ℝ) + 3 / 2] (x ^ 2) k) =
          ((((1 + (k : ℝ)) * ((n : ℝ) + 1 + (k : ℝ)) * x ^ 2) /
              (((k : ℝ) + 1) * ((n : ℝ) + 3 / 2 + (k : ℝ))))) *
            (C * Hypergeometric.generalizedCoeff ![1, (n : ℝ) + 1] ![(n : ℝ) + 3 / 2]
              (x ^ 2) k) := by ring
      rw [hassoc, ← ih]
      set m : ℕ := n + k
      have hm_succ : n + (k + 1) = m + 1 := by omega
      have hpow : (2 * x) ^ (2 * (m + 1) + 1) = 4 * x ^ 2 * (2 * x) ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
        ring
      have hc0 : ((2 * m).choose m : ℝ) ≠ 0 := centralBinom_cast_ne_zero m
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hn3 : ((n : ℝ) + 3 / 2 + (k : ℝ)) ≠ 0 := by positivity
      have hm1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have hm1_pos : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hm3 : (2 * ((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hm_cast : (m : ℝ) = (n : ℝ) + (k : ℝ) := by dsimp [m]; push_cast; rfl
      rw [hm_succ, centralBinom_succ_cast_eq m, hpow]
      push_cast at hm3 ⊢
      field_simp [hc0, hk1, hn3, hm1, hm1_pos, hm3]
      rw [hm_cast]
      ring
  have heq := htail.unique (hhg.congr_fun hterm)
  have hsum_comm : (∑ j ∈ Finset.range n,
      (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ))) =
      ∑ j ∈ Finset.range n,
        (2 * x) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (2 * (j : ℝ) + 1)]
  rw [hsum_comm]
  linear_combination -heq

/-- Gaussian hypergeometric representation `Real.arcsin x = x * ₂F₁(1 / 2, 1 / 2; 3 / 2; x^2)` for
`|x| < 1`. -/
theorem arcsin_eq_mul_ordinaryHypergeometric {x : ℝ} (hx : |x| < 1) :
    Real.arcsin x = x * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (3 / 2) (x ^ 2) := by
  have h0 := tsum_centralBinom_div_eq_ordinaryHypergeometric 0 hx
  simp only [Nat.cast_zero, mul_zero, add_zero, zero_add, div_one, one_mul] at h0
  rw [arcsin_eq_tsum hx.le, ← h0, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hpow : (x / 2) ^ (2 * k) = x ^ (2 * k) / 4 ^ k := by
    rw [div_pow, pow_mul 2 2 k]
    norm_num
  rw [hpow, pow_succ x (2 * k)]
  ring

/-- Shifted inverse-central-binomial even series representation in terms of a `${}_3F_2`
generalized hypergeometric function for `n : ℕ` and `|x| < 1`. -/
theorem tsum_even_div_centralBinom_eq_generalized_three_two (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    (∑' k : ℕ, (2 * x) ^ (2 * (k + 1)) /
        (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
          (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ)))) =
      x ^ 2 / ((n : ℝ) + 1) *
        Hypergeometric.generalized ![1, 1, (n : ℝ) + 1] ![3 / 2, (n : ℝ) + 2] (x ^ 2) := by
  have hx2 : |x ^ 2| < 1 := abs_sq_lt_one_of_abs_lt_one hx
  have hb_pos : ∀ j : Fin 2, 0 < (![3 / 2, (n : ℝ) + 2] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j <;> (dsimp; positivity)
  have hhg := (hasSum_generalized_real_of_abs_lt_one (le_refl 3)
    ![1, 1, (n : ℝ) + 1] hb_pos hx2).mul_left (x ^ 2 / ((n : ℝ) + 1))
  have hterm : ∀ k : ℕ,
      x ^ 2 / ((n : ℝ) + 1) *
          Hypergeometric.generalizedCoeff ![1, 1, (n : ℝ) + 1] ![3 / 2, (n : ℝ) + 2] (x ^ 2) k =
        (2 * x) ^ (2 * (k + 1)) /
          (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ))) := by
    intro k
    induction k with
    | zero =>
      rw [Hypergeometric.generalizedCoeff_zero]
      have hc1 : ((2 * 1).choose 1 : ℝ) = 2 := by norm_num [Nat.choose]
      simp only [mul_one, zero_add, hc1, Nat.cast_one]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hn2 : (2 * (1 : ℝ) + 2 * (n : ℝ)) ≠ 0 := by positivity
      field_simp [hn1, hn2]
      ring
    | succ k ih =>
      rw [generalizedCoeff_succ_real _ hb_pos (x ^ 2) k, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have hassoc : x ^ 2 / ((n : ℝ) + 1) *
          ((((1 + (k : ℝ)) * (1 + (k : ℝ)) * ((n : ℝ) + 1 + (k : ℝ)) * x ^ 2) /
              (((k : ℝ) + 1) * ((3 / 2 + (k : ℝ)) * ((n : ℝ) + 2 + (k : ℝ))))) *
            Hypergeometric.generalizedCoeff ![1, 1, (n : ℝ) + 1] ![3 / 2, (n : ℝ) + 2]
              (x ^ 2) k) =
          ((((1 + (k : ℝ)) * (1 + (k : ℝ)) * ((n : ℝ) + 1 + (k : ℝ)) * x ^ 2) /
              (((k : ℝ) + 1) * ((3 / 2 + (k : ℝ)) * ((n : ℝ) + 2 + (k : ℝ)))))) *
            (x ^ 2 / ((n : ℝ) + 1) *
              Hypergeometric.generalizedCoeff ![1, 1, (n : ℝ) + 1] ![3 / 2, (n : ℝ) + 2]
                (x ^ 2) k) := by ring
      rw [hassoc, ih]
      have hpow : (2 * x) ^ (2 * (k + 1 + 1)) = 4 * x ^ 2 * (2 * x) ^ (2 * (k + 1)) := by
        rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega, pow_add]
        ring
      have hc1 : ((2 * (k + 1)).choose (k + 1) : ℝ) ≠ 0 := centralBinom_cast_ne_zero (k + 1)
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hk1_cast : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk2 : ((k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hb1 : (3 / 2 + (k : ℝ)) ≠ 0 := by positivity
      have hb2 : ((n : ℝ) + 2 + (k : ℝ)) ≠ 0 := by positivity
      have hd1 : (2 * ((k + 1 : ℕ) : ℝ) + 2 * (n : ℝ)) ≠ 0 := by positivity
      have hd2 : (2 * ((k + 1 + 1 : ℕ) : ℝ) + 2 * (n : ℝ)) ≠ 0 := by positivity
      rw [centralBinom_succ_cast_eq (k + 1), hpow]
      push_cast at hk1_cast hk2 hd1 hd2 ⊢
      field_simp [hc1, hk1, hk1_cast, hk2, hb1, hb2, hd1, hd2]
      ring
  exact (hhg.congr_fun fun k ↦ (hterm k).symm).tsum_eq

/-- Finite even inverse-central-binomial partial-sum identity in terms of `Real.arcsin x ^ 2` and a
`${}_3F_2` generalized hypergeometric function for `n : ℕ` and `|x| < 1`. -/
theorem half_sum_even_div_centralBinom_eq_arcsin_sq_sub_generalized_three_two
    (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    (1 / 2 : ℝ) *
        (∑ j ∈ Finset.Icc 1 n, (2 * x) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2)) =
      Real.arcsin x ^ 2 -
        (2 * x) ^ (2 * n + 2) /
            (2 * ((n : ℝ) + 1) ^ 2 * ((2 * n + 2).choose (n + 1) : ℝ)) *
          Hypergeometric.generalized ![1, (n : ℝ) + 1, (n : ℝ) + 1] ![(n : ℝ) + 3 / 2, (n : ℝ) + 2]
            (x ^ 2) := by
  have hx2 : |x ^ 2| < 1 := abs_sq_lt_one_of_abs_lt_one hx
  let g : ℕ → ℝ := fun m ↦
    (1 / 2 : ℝ) * ((2 * x) ^ (2 * (m + 1)) /
      (((2 * (m + 1)).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2))
  have htail := (hasSum_nat_add_iff' (f := g) n).mpr (hasSum_arcsin_sq hx.le)
  have hb_pos : ∀ j : Fin 2, 0 < (![(n : ℝ) + 3 / 2, (n : ℝ) + 2] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j <;> (dsimp; positivity)
  set C : ℝ := (2 * x) ^ (2 * n + 2) /
    (2 * ((n : ℝ) + 1) ^ 2 * ((2 * n + 2).choose (n + 1) : ℝ))
  have hhg := (hasSum_generalized_real_of_abs_lt_one (le_refl 3)
    ![1, (n : ℝ) + 1, (n : ℝ) + 1] hb_pos hx2).mul_left C
  have hterm : ∀ k : ℕ,
      g (k + n) =
        C * Hypergeometric.generalizedCoeff ![1, (n : ℝ) + 1, (n : ℝ) + 1]
          ![(n : ℝ) + 3 / 2, (n : ℝ) + 2] (x ^ 2) k := by
    intro k
    induction k with
    | zero =>
      rw [Hypergeometric.generalizedCoeff_zero]
      dsimp only [g, C]
      have hc_eq : ((2 * (0 + n + 1)).choose (0 + n + 1) : ℝ) =
          ((2 * n + 2).choose (n + 1) : ℝ) := by
        congr 1; rw [zero_add, Nat.mul_add]
      have hc_ne : ((2 * n + 2).choose (n + 1) : ℝ) ≠ 0 := by
        simpa [Nat.mul_add] using centralBinom_cast_ne_zero (n + 1)
      have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [hc_eq, zero_add, mul_one, show 2 * (n + 1) = 2 * n + 2 by omega]
      push_cast
      field_simp [hc_ne, hn1_ne]
    | succ k ih =>
      rw [generalizedCoeff_succ_real _ hb_pos (x ^ 2) k, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      have hassoc : C * ((((1 + (k : ℝ)) * ((n : ℝ) + 1 + (k : ℝ)) *
              ((n : ℝ) + 1 + (k : ℝ)) * x ^ 2) /
              (((k : ℝ) + 1) * (((n : ℝ) + 3 / 2 + (k : ℝ)) * ((n : ℝ) + 2 + (k : ℝ))))) *
            Hypergeometric.generalizedCoeff ![1, (n : ℝ) + 1, (n : ℝ) + 1]
              ![(n : ℝ) + 3 / 2, (n : ℝ) + 2] (x ^ 2) k) =
          ((((1 + (k : ℝ)) * ((n : ℝ) + 1 + (k : ℝ)) *
              ((n : ℝ) + 1 + (k : ℝ)) * x ^ 2) /
              (((k : ℝ) + 1) * (((n : ℝ) + 3 / 2 + (k : ℝ)) * ((n : ℝ) + 2 + (k : ℝ)))))) *
            (C * Hypergeometric.generalizedCoeff ![1, (n : ℝ) + 1, (n : ℝ) + 1]
              ![(n : ℝ) + 3 / 2, (n : ℝ) + 2] (x ^ 2) k) := by ring
      rw [hassoc, ← ih]
      dsimp only [g]
      set m : ℕ := k + n + 1
      have hm1_eq : k + 1 + n + 1 = m + 1 := by omega
      have hpow : (2 * x) ^ (2 * (m + 1)) = 4 * x ^ 2 * (2 * x) ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
        ring
      have hc0 : ((2 * m).choose m : ℝ) ≠ 0 := centralBinom_cast_ne_zero m
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hb1 : ((n : ℝ) + 3 / 2 + (k : ℝ)) ≠ 0 := by positivity
      have hb2 : ((n : ℝ) + 2 + (k : ℝ)) ≠ 0 := by positivity
      have hm_ne : (m : ℝ) ≠ 0 := by dsimp [m]; positivity
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm_cast : (m : ℝ) = (n : ℝ) + 1 + (k : ℝ) := by dsimp [m]; push_cast; ring
      rw [hm1_eq, centralBinom_succ_cast_eq m, hpow]
      push_cast at hm1_ne ⊢
      field_simp [hc0, hk1, hb1, hb2, hm_ne, hm1_ne]
      rw [hm_cast]
      ring
  have heq := htail.unique (hhg.congr_fun hterm)
  have hsum_eq : ∑ i ∈ Finset.range n, g i =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 n,
        (2 * x) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2) := by
    rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
  rw [hsum_eq] at heq
  linarith [heq]

/-! ### 2. Gaussian Hypergeometric Transformation for First-Power Arcsine Series -/

/-- Direct algebraic equivalence for `n : ℕ` and `|x| < 1`, `x ≠ 0` between the even-shift
first-power central-binomial series evaluation and the quadratic-argument Gaussian hypergeometric
transformation. -/
theorem tsum_centralBinom_even_iff_ordinaryHypergeometric
    (n : ℕ) {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    ((∑' k : ℕ,
        ((2 * k).choose k : ℝ) / (2 * (k : ℝ) + 2 * (n : ℝ) + 1) * (x / 2) ^ (2 * k)) =
      ((2 * n).choose n : ℝ) / (2 * x) ^ (2 * n + 1) *
        (2 * Real.arcsin x - √(1 - x ^ 2) *
          ∑ j ∈ Finset.range n,
            (2 * x) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)))) ↔
      ordinaryHypergeometric (1 / 2) ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2) (x ^ 2) =
        √(1 - x ^ 2) * ordinaryHypergeometric 1 ((n : ℝ) + 1) ((n : ℝ) + 3 / 2) (x ^ 2) := by
  rw [tsum_centralBinom_div_eq_ordinaryHypergeometric n hx,
    sum_odd_div_centralBinom_eq_arcsin_sub_ordinaryHypergeometric n hx]
  have hsqrt_ne : √(1 - x ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (one_sub_sq_pos_of_abs_lt_one hx)
  have h2x_ne : (2 * x) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hx0)
  have hcb_ne : ((2 * n).choose n : ℝ) ≠ 0 := centralBinom_cast_ne_zero n
  have h2n1_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hrhs : ((2 * n).choose n : ℝ) / (2 * x) ^ (2 * n + 1) *
      (2 * Real.arcsin x - √(1 - x ^ 2) *
        (2 * (Real.arcsin x / √(1 - x ^ 2)) -
          (2 * x) ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) * ((2 * n).choose n : ℝ)) *
            ordinaryHypergeometric 1 ((n : ℝ) + 1) ((n : ℝ) + 3 / 2) (x ^ 2))) =
      1 / (2 * (n : ℝ) + 1) *
        (√(1 - x ^ 2) * ordinaryHypergeometric 1 ((n : ℝ) + 1) ((n : ℝ) + 3 / 2) (x ^ 2)) := by
    field_simp [hsqrt_ne, h2x_ne, hcb_ne, h2n1_ne]
    ring
  rw [hrhs]
  exact mul_right_inj' (one_div_ne_zero h2n1_ne)

/-- Unconditional Gaussian hypergeometric identity
`₂F₁(1 / 2, n + 1 / 2; n + 3 / 2; x^2) = √(1 - x^2) * ₂F₁(1, n + 1; n + 3 / 2; x^2)` for
`n : ℕ` and `|x| < 1`. -/
theorem ordinaryHypergeometric_half_add_half_eq_sqrt_mul (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    ordinaryHypergeometric (1 / 2) ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2) (x ^ 2) =
      √(1 - x ^ 2) * ordinaryHypergeometric 1 ((n : ℝ) + 1) ((n : ℝ) + 3 / 2) (x ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · refine (tsum_centralBinom_even_iff_ordinaryHypergeometric n hx hx0).mp ?_
    have hev := tsum_centralBinom_div_add_even (even_two_mul n) hx.le hx0
    have hdiv : 2 * n / 2 = n := Nat.mul_div_right n zero_lt_two
    rw [hdiv] at hev
    simpa [Nat.cast_mul] using hev

/-- Generalized hypergeometric `${}_2F_1` form of the quadratic-argument transformation for `n : ℕ`
and `|x| < 1`. -/
theorem generalized_two_one_half_add_half_eq_sqrt_mul (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    Hypergeometric.generalized ![1 / 2, (n : ℝ) + 1 / 2] ![(n : ℝ) + 3 / 2] (x ^ 2) =
      √(1 - x ^ 2) *
        Hypergeometric.generalized ![1, (n : ℝ) + 1] ![(n : ℝ) + 3 / 2] (x ^ 2) := by
  rw [Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
    Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric]
  exact ordinaryHypergeometric_half_add_half_eq_sqrt_mul n hx

/-! ### 3. Pfaff's Transformation, Analytic Continuation, and `${}_3F_2`–`${}_2F_1` Identity -/

private lemma abs_div_sub_one_lt_one {u : ℝ} (hu2 : u < 1 / 2) : |u / (u - 1)| < 1 := by
  have hu_sub : u - 1 < 0 := by linarith
  rw [abs_div, abs_of_neg hu_sub, div_lt_one (by linarith)]
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0]; linarith
  · rw [abs_of_neg hu0]; linarith

/-- Pfaff's linear fractional transformation for Gauss's ordinary hypergeometric function: for real
parameters `a, b, c` with `0 < b`, `b < c`, and argument `u` satisfying `-1 < u < 1 / 2`,
`₂F₁(a, b; c; u) = (1 - u) ^ (-a) * ₂F₁(a, c - b; c; u / (u - 1))`. -/
theorem ordinaryHypergeometric_pfaff_transform {a b c u : ℝ}
    (hb : 0 < b) (hbc : b < c) (hu1 : -1 < u) (hu2 : u < 1 / 2) :
    ordinaryHypergeometric a b c u =
      (1 - u) ^ (-a) * ordinaryHypergeometric a (c - b) c (u / (u - 1)) := by
  have hu_abs : |u| < 1 := abs_lt.mpr ⟨hu1, by linarith⟩
  have hw_abs : |u / (u - 1)| < 1 := abs_div_sub_one_lt_one hu2
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hcb_lt : c - b < c := sub_lt_self c hb
  have h1u_pos : 0 < 1 - u := by linarith
  have hu1_ne : u - 1 ≠ 0 := by linarith
  rw [ordinaryHypergeometric_symm a b c u,
    Real.ordinaryHypergeometric_eq_euler_integral a hb hbc hu_abs,
    ordinaryHypergeometric_symm a (c - b) c (u / (u - 1)),
    Real.ordinaryHypergeometric_eq_euler_integral a hcb hcb_lt hw_abs]
  have hsub_cb : c - (c - b) = b := sub_sub_cancel c b
  rw [hsub_cb]
  let f : ℝ → ℝ := fun t ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - u * t) ^ (-a)
  have hcomp : ∫ t in (0 : ℝ)..1, f t = ∫ s in (0 : ℝ)..1, f (1 - s) := by
    have h := intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
    simpa only [sub_zero, sub_self] using h.symm
  have hcongr : ∫ s in (0 : ℝ)..1, f (1 - s) =
      ∫ s in (0 : ℝ)..1,
        (1 - u) ^ (-a) *
          (s ^ (c - b - 1) * (1 - s) ^ (b - 1) * (1 - u / (u - 1) * s) ^ (-a)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    dsimp only [f]
    have hlin : 1 - u * (1 - s) = (1 - u) * (1 - u / (u - 1) * s) := by
      field_simp [hu1_ne]
      ring
    have hw_s_abs : |u / (u - 1) * s| < 1 := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans_lt hw_abs
    have hw_s_nonneg : 0 ≤ 1 - u / (u - 1) * s := by linarith [(abs_lt.mp hw_s_abs).2]
    rw [show 1 - (1 - s) = s by ring, hlin, Real.mul_rpow h1u_pos.le hw_s_nonneg]
    ring
  change Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) * ∫ t in (0 : ℝ)..1, f t = _
  rw [hcomp, hcongr, intervalIntegral.integral_const_mul, mul_comm (Real.Gamma (c - b))]
  ring

/-- Specialization of Pfaff's transformation at `(a, b, c) = (1 / 2, 1 / 2, 3 / 2)` for
`-1 < u < 1 / 2`:
`₂F₁(1 / 2, 1 / 2; 3 / 2; u) = (1 / √(1 - u)) * ₂F₁(1 / 2, 1; 3 / 2; u / (u - 1))`. -/
theorem ordinaryHypergeometric_half_half_three_halves_pfaff {u : ℝ}
    (hu1 : -1 < u) (hu2 : u < 1 / 2) :
    ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (3 / 2) u =
      1 / √(1 - u) * ordinaryHypergeometric (1 / 2 : ℝ) 1 (3 / 2) (u / (u - 1)) := by
  have h := ordinaryHypergeometric_pfaff_transform (a := (1 / 2 : ℝ))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3 / 2) hu1 hu2
  have h1u : 0 ≤ 1 - u := by linarith
  rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, Real.rpow_neg h1u, ← Real.sqrt_eq_rpow,
    ← one_div] at h
  exact h

private lemma tsum_two_mul_pow_even_iff_sq_combination (m : ℕ) {y : ℝ}
    (hy : |y| < 1) (hy0 : y ≠ 0) :
    ((∑' k : ℕ,
        (2 * y) ^ (2 * (k + 1)) /
          (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ) + 2 * (m : ℝ)))) =
      ((2 * m).choose m : ℝ) / (2 * y) ^ (2 * m) *
        (Real.arcsin y ^ 2 -
          √(1 - y ^ 2) * Real.arcsin y *
            (∑ j ∈ Finset.range m,
              (2 * y) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 m,
            (2 * y) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2))) ↔
      Hypergeometric.generalized ![1, 1, (m : ℝ) + 1] ![3 / 2, (m : ℝ) + 2] (y ^ 2) +
          1 / (2 * (m : ℝ) + 1) *
            Hypergeometric.generalized ![1, (m : ℝ) + 1, (m : ℝ) + 1]
              ![(m : ℝ) + 3 / 2, (m : ℝ) + 2] (y ^ 2) =
        (2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1) * √(1 - y ^ 2) *
          ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (3 / 2) (y ^ 2) *
          ordinaryHypergeometric 1 ((m : ℝ) + 1) ((m : ℝ) + 3 / 2) (y ^ 2) := by
  have hsum_comm : (∑ j ∈ Finset.range m,
      (2 * y) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) =
      ∑ j ∈ Finset.range m,
        (2 * y) ^ (2 * j + 1) / ((2 * (j : ℝ) + 1) * ((2 * j).choose j : ℝ)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (((2 * j).choose j : ℝ))]
  rw [tsum_even_div_centralBinom_eq_generalized_three_two m hy, hsum_comm,
    sum_odd_div_centralBinom_eq_arcsin_sub_ordinaryHypergeometric m hy,
    half_sum_even_div_centralBinom_eq_arcsin_sq_sub_generalized_three_two m hy]
  set B := Hypergeometric.generalized ![1, (m : ℝ) + 1, (m : ℝ) + 1]
    ![(m : ℝ) + 3 / 2, (m : ℝ) + 2] (y ^ 2)
  set F1 := ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (3 / 2) (y ^ 2)
  set F2 := ordinaryHypergeometric 1 ((m : ℝ) + 1) ((m : ℝ) + 3 / 2) (y ^ 2)
  have harcsin : Real.arcsin y = y * F1 := arcsin_eq_mul_ordinaryHypergeometric hy
  have hsqrt_ne : √(1 - y ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (one_sub_sq_pos_of_abs_lt_one hy)
  have hcb_m : ((2 * m).choose m : ℝ) ≠ 0 := centralBinom_cast_ne_zero m
  have hcb_succ : ((2 * m + 2).choose (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega]
    exact centralBinom_succ_cast_eq m
  have h2y_pow : (2 * y) ^ (2 * m) ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hy0)
  have hm1_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h2m1_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hy2_ne : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0
  have hpow1 : (2 * y) ^ (2 * m + 1) = 2 * y * (2 * y) ^ (2 * m) := pow_succ' (2 * y) (2 * m)
  have hpow2 : (2 * y) ^ (2 * m + 2) = 4 * y ^ 2 * (2 * y) ^ (2 * m) := by
    rw [pow_add]; ring
  have hrhs_simp : ((2 * m).choose m : ℝ) / (2 * y) ^ (2 * m) *
      (Real.arcsin y ^ 2 -
        √(1 - y ^ 2) * Real.arcsin y *
          (2 * (Real.arcsin y / √(1 - y ^ 2)) -
            (2 * y) ^ (2 * m + 1) / ((2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ)) * F2) +
        (Real.arcsin y ^ 2 -
          (2 * y) ^ (2 * m + 2) / (2 * ((m : ℝ) + 1) ^ 2 * ((2 * m + 2).choose (m + 1) : ℝ)) *
            B)) =
      y ^ 2 / ((m : ℝ) + 1) *
        ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1) * √(1 - y ^ 2) * F1 * F2 -
          1 / (2 * (m : ℝ) + 1) * B) := by
    rw [harcsin, hpow1, hpow2, hcb_succ]
    field_simp [hsqrt_ne, hcb_m, h2y_pow, hm1_ne, h2m1_ne]
    ring
  rw [hrhs_simp, mul_right_inj' (div_ne_zero hy2_ne hm1_ne)]
  constructor <;> intro h <;> linarith

/-- Quadratic-argument linear combination identity expressing `${}_3F_2` hypergeometric functions
at `x ^ 2` in terms of a product of two `${}_2F_1` functions and `√(1 - x ^ 2)` for `n : ℕ` and
`|x| < 1`. -/
theorem generalized_three_two_sq_combination_eq (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    Hypergeometric.generalized ![1, 1, (n : ℝ) + 1] ![3 / 2, (n : ℝ) + 2] (x ^ 2) +
        1 / (2 * (n : ℝ) + 1) *
          Hypergeometric.generalized ![1, (n : ℝ) + 1, (n : ℝ) + 1] ![(n : ℝ) + 3 / 2, (n : ℝ) + 2]
            (x ^ 2) =
      (2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1) * √(1 - x ^ 2) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (3 / 2) (x ^ 2) *
        ordinaryHypergeometric 1 ((n : ℝ) + 1) ((n : ℝ) + 3 / 2) (x ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one,
      Hypergeometric.generalized_zero, ordinaryHypergeometric_zero, mul_one]
    have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [h2n1]
    ring
  · refine (tsum_two_mul_pow_even_iff_sq_combination n hx hx0).mp ?_
    have hev := tsum_two_mul_pow_div_centralBinom_even (even_two_mul n) hx.le hx0
    have hdiv : 2 * n / 2 = n := Nat.mul_div_right n zero_lt_two
    rw [hdiv] at hev
    simpa [Nat.cast_mul] using hev

/-- At `n = 0` and `x = 1 / 2`, the `${}_3F_2` series at `x ^ 2` converge and their combination is
strictly unequal to the product formula when the factor `√(1 - x ^ 2)` is omitted. -/
theorem not_printed_eq_8_14_at_zero_one_half :
    Summable (fun k : ℕ ↦
      Hypergeometric.generalizedCoeff ![1, 1, (0 : ℝ) + 1] ![3 / 2, (0 : ℝ) + 2]
        ((1 / 2 : ℝ) ^ 2) k) ∧
    Summable (fun k : ℕ ↦
      Hypergeometric.generalizedCoeff ![1, (0 : ℝ) + 1, (0 : ℝ) + 1] ![(0 : ℝ) + 3 / 2, (0 : ℝ) + 2]
        ((1 / 2 : ℝ) ^ 2) k) ∧
    Hypergeometric.generalized ![1, 1, (0 : ℝ) + 1] ![3 / 2, (0 : ℝ) + 2] ((1 / 2 : ℝ) ^ 2) +
        1 / (2 * (0 : ℝ) + 1) *
          Hypergeometric.generalized ![1, (0 : ℝ) + 1, (0 : ℝ) + 1] ![(0 : ℝ) + 3 / 2, (0 : ℝ) + 2]
            ((1 / 2 : ℝ) ^ 2) ≠
      (2 * (0 : ℝ) + 2) / (2 * (0 : ℝ) + 1) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (3 / 2) ((1 / 2 : ℝ) ^ 2) *
        ordinaryHypergeometric 1 ((0 : ℝ) + 1) ((0 : ℝ) + 3 / 2) ((1 / 2 : ℝ) ^ 2) := by
  have hx : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hu : |((1 / 2 : ℝ) ^ 2)| < 1 := abs_sq_lt_one_of_abs_lt_one hx
  have hb1 : ∀ j : Fin 2, 0 < (![3 / 2, (0 : ℝ) + 2] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j <;> (dsimp; positivity)
  have hb2 : ∀ j : Fin 2, 0 < (![(0 : ℝ) + 3 / 2, (0 : ℝ) + 2] : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j <;> (dsimp; positivity)
  refine ⟨summable_generalizedCoeff_real_of_abs_lt_one (le_refl 3) _ hb1 hu,
    summable_generalizedCoeff_real_of_abs_lt_one (le_refl 3) _ hb2 hu, ?_⟩
  have h814 := generalized_three_two_sq_combination_eq 0 hx
  simp only [Nat.cast_zero] at h814
  rw [h814]
  have hF1_eq := arcsin_eq_mul_ordinaryHypergeometric hx
  have h_arcsin_pos : 0 < Real.arcsin (1 / 2 : ℝ) := Real.arcsin_pos.mpr (by norm_num)
  have hF1_pos : 0 < ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (3 / 2) ((1 / 2 : ℝ) ^ 2) := by
    nlinarith [hF1_eq, h_arcsin_pos]
  have h88 := ordinaryHypergeometric_half_add_half_eq_sqrt_mul 0 hx
  simp only [Nat.cast_zero, zero_add] at h88
  have hsqrt_pos : 0 < √(1 - (1 / 2 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : √(1 - (1 / 2 : ℝ) ^ 2) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hF2_pos : 0 < ordinaryHypergeometric 1 ((0 : ℝ) + 1) ((0 : ℝ) + 3 / 2)
      ((1 / 2 : ℝ) ^ 2) := by
    simp only [zero_add]
    exact pos_of_mul_pos_right (by linarith [hF1_pos, h88]) hsqrt_pos.le
  have hprod_pos : 0 < ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (3 / 2) ((1 / 2 : ℝ) ^ 2) *
      ordinaryHypergeometric 1 ((0 : ℝ) + 1) ((0 : ℝ) + 3 / 2) ((1 / 2 : ℝ) ^ 2) :=
    mul_pos hF1_pos hF2_pos
  intro heq
  have hlt : (2 * (0 : ℝ) + 2) / (2 * (0 : ℝ) + 1) * √(1 - (1 / 2 : ℝ) ^ 2) *
      ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (3 / 2) ((1 / 2 : ℝ) ^ 2) *
      ordinaryHypergeometric 1 ((0 : ℝ) + 1) ((0 : ℝ) + 3 / 2) ((1 / 2 : ℝ) ^ 2) <
      (2 * (0 : ℝ) + 2) / (2 * (0 : ℝ) + 1) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (3 / 2) ((1 / 2 : ℝ) ^ 2) *
        ordinaryHypergeometric 1 ((0 : ℝ) + 1) ((0 : ℝ) + 3 / 2) ((1 / 2 : ℝ) ^ 2) := by
    nlinarith [hprod_pos, hsqrt_lt]
  linarith [heq, hlt]

private lemma ordinaryHypergeometric_half_add_half_eq_sqrt_mul_of_abs_lt_one
    (n : ℕ) {u : ℝ} (hu : |u| < 1) :
    ordinaryHypergeometric (1 / 2) ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2) u =
      √(1 - u) * ordinaryHypergeometric 1 ((n : ℝ) + 1) ((n : ℝ) + 3 / 2) u := by
  have hc : ∀ k : ℕ, (n : ℝ) + 3 / 2 + (k : ℝ) ≠ 0 := fun k ↦ by positivity
  have h := Real.ordinaryHypergeometric_euler_transform (1 / 2 : ℝ) ((n : ℝ) + 1 / 2) hc hu
  have he : (n : ℝ) + 3 / 2 - 1 / 2 - ((n : ℝ) + 1 / 2) = 1 / 2 := by ring
  have ha : (n : ℝ) + 3 / 2 - 1 / 2 = (n : ℝ) + 1 := by ring
  have hb : (n : ℝ) + 3 / 2 - ((n : ℝ) + 1 / 2) = 1 := by ring
  rw [he, ha, hb, ← Real.sqrt_eq_rpow, ordinaryHypergeometric_symm ((n : ℝ) + 1) 1] at h
  exact h

/-- Extension of the `${}_3F_2` linear combination identity to all real `u` with `|u| < 1`
(including negative `u ∈ (-1, 0)`) by complex analytic continuation on the open unit disk. -/
theorem generalized_three_two_combination_eq (n : ℕ) {u : ℝ} (hu : |u| < 1) :
    Hypergeometric.generalized ![1, 1, (n : ℝ) + 1] ![3 / 2, (n : ℝ) + 2] u +
        1 / (2 * (n : ℝ) + 1) *
          Hypergeometric.generalized ![1, (n : ℝ) + 1, (n : ℝ) + 1] ![(n : ℝ) + 3 / 2, (n : ℝ) + 2]
            u =
      (2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1) * √(1 - u) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (3 / 2) u *
        ordinaryHypergeometric 1 ((n : ℝ) + 1) ((n : ℝ) + 3 / 2) u := by
  let a₁ : Fin 3 → ℝ := ![1, 1, (n : ℝ) + 1]
  let b₁ : Fin 2 → ℝ := ![3 / 2, (n : ℝ) + 2]
  let a₂ : Fin 3 → ℝ := ![1, (n : ℝ) + 1, (n : ℝ) + 1]
  let b₂ : Fin 2 → ℝ := ![(n : ℝ) + 3 / 2, (n : ℝ) + 2]
  let a₃ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let b₃ : Fin 1 → ℝ := ![3 / 2]
  let a₄ : Fin 2 → ℝ := ![1 / 2, (n : ℝ) + 1 / 2]
  let b₄ : Fin 1 → ℝ := ![(n : ℝ) + 3 / 2]
  have hb₁ : ∀ j, 0 < b₁ j := fun j ↦ by fin_cases j <;> (dsimp [b₁]; positivity)
  have hb₂ : ∀ j, 0 < b₂ j := fun j ↦ by fin_cases j <;> (dsimp [b₂]; positivity)
  have hb₃ : ∀ j, 0 < b₃ j := fun j ↦ by fin_cases j; dsimp [b₃]; positivity
  have hb₄ : ∀ j, 0 < b₄ j := fun j ↦ by fin_cases j; dsimp [b₄]; positivity
  let Lc : ℂ → ℂ := fun z ↦
    Hypergeometric.generalized (fun i ↦ (a₁ i : ℂ)) (fun j ↦ (b₁ j : ℂ)) z +
      ((1 / (2 * (n : ℝ) + 1) : ℝ) : ℂ) *
        Hypergeometric.generalized (fun i ↦ (a₂ i : ℂ)) (fun j ↦ (b₂ j : ℂ)) z
  let Rc : ℂ → ℂ := fun z ↦
    (((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1) : ℝ) : ℂ) *
      Hypergeometric.generalized (fun i ↦ (a₃ i : ℂ)) (fun j ↦ (b₃ j : ℂ)) z *
      Hypergeometric.generalized (fun i ↦ (a₄ i : ℂ)) (fun j ↦ (b₄ j : ℂ)) z
  have hL_ana : AnalyticOnNhd ℂ Lc (Metric.ball (0 : ℂ) 1) :=
    (Hypergeometric.analyticOnNhd_generalized_ball _ (nonResonantLower_of_pos hb₁)).add
      (analyticOnNhd_const.mul
        (Hypergeometric.analyticOnNhd_generalized_ball _ (nonResonantLower_of_pos hb₂)))
  have hR_ana : AnalyticOnNhd ℂ Rc (Metric.ball (0 : ℂ) 1) :=
    (analyticOnNhd_const.mul
      (Hypergeometric.analyticOnNhd_generalized_ball _ (nonResonantLower_of_pos hb₃))).mul
      (Hypergeometric.analyticOnNhd_generalized_ball _ (nonResonantLower_of_pos hb₄))
  have hreal_cast : ∀ v : ℝ, |v| < 1 →
      Lc (v : ℂ) = ((Hypergeometric.generalized a₁ b₁ v +
        1 / (2 * (n : ℝ) + 1) * Hypergeometric.generalized a₂ b₂ v : ℝ) : ℂ) ∧
      Rc (v : ℂ) = (((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (3 / 2) v *
        ordinaryHypergeometric (1 / 2) ((n : ℝ) + 1 / 2) ((n : ℝ) + 3 / 2) v : ℝ) : ℂ) := by
    intro v hv
    refine ⟨?_, ?_⟩
    · dsimp only [Lc]
      rw [← ofReal_generalized_eq (le_refl 3) a₁ hb₁ hv,
        ← ofReal_generalized_eq (le_refl 3) a₂ hb₂ hv]
      push_cast; ring
    · dsimp only [Rc]
      rw [← ofReal_generalized_eq (le_refl 2) a₃ hb₃ hv,
        ← ofReal_generalized_eq (le_refl 2) a₄ hb₄ hv]
      dsimp only [a₃, b₃, a₄, b₄]
      rw [Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
        Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric]
      push_cast; ring
  let seq : ℕ → ℂ := fun k ↦ (((1 / ((k : ℝ) + 2)) ^ 2 : ℝ) : ℂ)
  have hseq_tend : Tendsto seq atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
    · have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsq : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 2)) ^ 2) atTop (𝓝 (0 : ℝ)) := by
        simpa using h0.pow 2
      exact ((Complex.continuous_ofReal.tendsto 0).comp hsq).congr fun k ↦ rfl
    · rw [Set.mem_compl_singleton_iff]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Lc z = Rc z := by
    refine hseq_tend.frequently ((Eventually.of_forall fun k ↦ ?_).frequently)
    set xk : ℝ := 1 / ((k : ℝ) + 2)
    have hxk_pos : 0 < xk := by dsimp [xk]; positivity
    have hxk_lt : |xk| < 1 := by
      rw [abs_of_pos hxk_pos]
      dsimp [xk]
      exact (div_lt_one (by positivity)).mpr (by linarith)
    have hxk2_lt : |xk ^ 2| < 1 := abs_sq_lt_one_of_abs_lt_one hxk_lt
    obtain ⟨hL_xk, hR_xk⟩ := hreal_cast (xk ^ 2) hxk2_lt
    have hsq_eq := generalized_three_two_sq_combination_eq n hxk_lt
    dsimp only [seq]
    rw [hL_xk, hR_xk]
    congr 1
    dsimp only [a₁, b₁, a₂, b₂]
    rw [hsq_eq, ordinaryHypergeometric_half_add_half_eq_sqrt_mul n hxk_lt]
    ring
  have heqOn := hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hfreq
  have hu_mem : (u : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have hu_eq := heqOn hu_mem
  obtain ⟨hLu, hRu⟩ := hreal_cast u hu
  rw [hLu, hRu] at hu_eq
  have hreal_eq := Complex.ofReal_injective hu_eq
  dsimp only [a₁, b₁, a₂, b₂] at hreal_eq
  rw [ordinaryHypergeometric_half_add_half_eq_sqrt_mul_of_abs_lt_one n hu] at hreal_eq
  linarith [hreal_eq]

private lemma combination_succ_iff_linear_comb (m : ℕ) {z : ℝ} (hz1 : -1 < z) (hz2 : z < 1 / 2) :
    (Hypergeometric.generalized ![1, 1, (m : ℝ) + 1] ![3 / 2, (m : ℝ) + 2] z +
        1 / (2 * (m : ℝ) + 1) *
          Hypergeometric.generalized ![1, (m : ℝ) + 1, (m : ℝ) + 1]
            ![(m : ℝ) + 3 / 2, (m : ℝ) + 2] z =
      (2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1) * √(1 - z) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) (3 / 2) z *
        ordinaryHypergeometric 1 ((m : ℝ) + 1) ((m : ℝ) + 3 / 2) z) ↔
    ((2 * ((m + 1 : ℕ) : ℝ) - 1) *
        Hypergeometric.generalized ![1, 1, ((m + 1 : ℕ) : ℝ)] ![3 / 2, ((m + 1 : ℕ) : ℝ) + 1] z +
      Hypergeometric.generalized ![1, ((m + 1 : ℕ) : ℝ), ((m + 1 : ℕ) : ℝ)]
        ![((m + 1 : ℕ) : ℝ) + 1 / 2, ((m + 1 : ℕ) : ℝ) + 1] z =
      2 * ((m + 1 : ℕ) : ℝ) *
        ordinaryHypergeometric (1 / 2 : ℝ) 1 (3 / 2) (z / (z - 1)) *
        ordinaryHypergeometric 1 ((m + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) + 1 / 2) z) := by
  have hpfaff := ordinaryHypergeometric_half_half_three_halves_pfaff hz1 hz2
  have hsqrt_ne : √(1 - z) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  have h2m1_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have ha1 : (![1, 1, ((m + 1 : ℕ) : ℝ)] : Fin 3 → ℝ) = ![1, 1, (m : ℝ) + 1] := by
    funext i; fin_cases i <;> simp
  have hb1 : (![3 / 2, ((m + 1 : ℕ) : ℝ) + 1] : Fin 2 → ℝ) = ![3 / 2, (m : ℝ) + 2] := by
    funext j; fin_cases j
    · rfl
    · dsimp; push_cast; ring
  have ha2 : (![1, ((m + 1 : ℕ) : ℝ), ((m + 1 : ℕ) : ℝ)] : Fin 3 → ℝ) =
      ![1, (m : ℝ) + 1, (m : ℝ) + 1] := by
    funext i; fin_cases i <;> simp
  have hb2 : (![((m + 1 : ℕ) : ℝ) + 1 / 2, ((m + 1 : ℕ) : ℝ) + 1] : Fin 2 → ℝ) =
      ![(m : ℝ) + 3 / 2, (m : ℝ) + 2] := by
    funext j; fin_cases j <;> (dsimp; push_cast; ring)
  have hc_arg : ((m + 1 : ℕ) : ℝ) + 1 / 2 = (m : ℝ) + 3 / 2 := by push_cast; ring
  have hm_arg : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
  rw [hpfaff, ha1, hb1, ha2, hb2, hc_arg, hm_arg, ← mul_right_inj' h2m1_ne]
  have hlhs : (2 * (m : ℝ) + 1) *
      (Hypergeometric.generalized ![1, 1, (m : ℝ) + 1] ![3 / 2, (m : ℝ) + 2] z +
        1 / (2 * (m : ℝ) + 1) *
          Hypergeometric.generalized ![1, (m : ℝ) + 1, (m : ℝ) + 1]
            ![(m : ℝ) + 3 / 2, (m : ℝ) + 2] z) =
      (2 * ((m : ℝ) + 1) - 1) *
          Hypergeometric.generalized ![1, 1, (m : ℝ) + 1] ![3 / 2, (m : ℝ) + 2] z +
        Hypergeometric.generalized ![1, (m : ℝ) + 1, (m : ℝ) + 1]
          ![(m : ℝ) + 3 / 2, (m : ℝ) + 2] z := by
    field_simp [h2m1_ne]; ring
  have hrhs : (2 * (m : ℝ) + 1) *
      ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1) * √(1 - z) *
        (1 / √(1 - z) * ordinaryHypergeometric (1 / 2 : ℝ) 1 (3 / 2) (z / (z - 1))) *
        ordinaryHypergeometric 1 ((m : ℝ) + 1) ((m : ℝ) + 3 / 2) z) =
      2 * ((m : ℝ) + 1) *
        ordinaryHypergeometric (1 / 2 : ℝ) 1 (3 / 2) (z / (z - 1)) *
        ordinaryHypergeometric 1 ((m : ℝ) + 1) ((m : ℝ) + 3 / 2) z := by
    field_simp [hsqrt_ne, h2m1_ne]
  rw [hlhs, hrhs]

/-- Linear combination of two `${}_3F_2` hypergeometric series expressed as a product of two
Gaussian `${}_2F_1` hypergeometric series for `1 ≤ n` and `-1 < x < 1 / 2`. -/
theorem generalized_three_two_linear_comb_eq_mul_ordinaryHypergeometric
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1 / 2) :
    (2 * (n : ℝ) - 1) * Hypergeometric.generalized ![1, 1, (n : ℝ)] ![3 / 2, (n : ℝ) + 1] x +
        Hypergeometric.generalized ![1, (n : ℝ), (n : ℝ)] ![(n : ℝ) + 1 / 2, (n : ℝ) + 1] x =
      2 * (n : ℝ) *
        ordinaryHypergeometric (1 / 2 : ℝ) 1 (3 / 2) (x / (x - 1)) *
        ordinaryHypergeometric 1 (n : ℝ) ((n : ℝ) + 1 / 2) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (combination_succ_iff_linear_comb m hx1 hx2).mp
    (generalized_three_two_combination_eq m (abs_lt.mpr ⟨hx1, by linarith⟩))

/-- Uniform `Hypergeometric.generalized` formulation of the `${}_3F_2`–`${}_2F_1` product identity
for `1 ≤ n` and `-1 < x < 1 / 2`. -/
theorem generalized_three_two_linear_comb_eq_mul_generalized_two_one
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1 / 2) :
    (2 * (n : ℝ) - 1) * Hypergeometric.generalized ![1, 1, (n : ℝ)] ![3 / 2, (n : ℝ) + 1] x +
        Hypergeometric.generalized ![1, (n : ℝ), (n : ℝ)] ![(n : ℝ) + 1 / 2, (n : ℝ) + 1] x =
      2 * (n : ℝ) *
        Hypergeometric.generalized ![1 / 2, 1] ![3 / 2] (x / (x - 1)) *
        Hypergeometric.generalized ![1, (n : ℝ)] ![(n : ℝ) + 1 / 2] x := by
  rw [Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric,
    Hypergeometric.generalized_two_one_eq_ordinaryHypergeometric]
  exact generalized_three_two_linear_comb_eq_mul_ordinaryHypergeometric hn hx1 hx2

/-- Direct algebraic equivalence for `1 ≤ n`, `y ≠ 0`, and `y ^ 2 < 1 / 2` between the even-shift
second-power central-binomial series evaluation at `(2 * (n - 1), y)` and the `${}_3F_2`–`${}_2F_1`
product identity at `(n, y ^ 2)`. -/
theorem tsum_two_mul_pow_even_iff_generalized_three_two
    {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy0 : y ≠ 0) (hy : y ^ 2 < 1 / 2) :
    ((∑' k : ℕ,
        (2 * y) ^ (2 * (k + 1)) /
          (((2 * (k + 1)).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
            (2 * ((k + 1 : ℕ) : ℝ) + 2 * ((n - 1 : ℕ) : ℝ)))) =
      ((2 * (n - 1)).choose (n - 1) : ℝ) / (2 * y) ^ (2 * (n - 1)) *
        (Real.arcsin y ^ 2 -
          √(1 - y ^ 2) * Real.arcsin y *
            (∑ j ∈ Finset.range (n - 1),
              (2 * y) ^ (2 * j + 1) / (((2 * j).choose j : ℝ) * (2 * (j : ℝ) + 1))) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 (n - 1),
            (2 * y) ^ (2 * j) / (((2 * j).choose j : ℝ) * (j : ℝ) ^ 2))) ↔
      (2 * (n : ℝ) - 1) *
          Hypergeometric.generalized ![1, 1, (n : ℝ)] ![3 / 2, (n : ℝ) + 1] (y ^ 2) +
        Hypergeometric.generalized ![1, (n : ℝ), (n : ℝ)] ![(n : ℝ) + 1 / 2, (n : ℝ) + 1]
          (y ^ 2) =
        2 * (n : ℝ) *
          ordinaryHypergeometric (1 / 2 : ℝ) 1 (3 / 2) (y ^ 2 / (y ^ 2 - 1)) *
          ordinaryHypergeometric 1 (n : ℝ) ((n : ℝ) + 1 / 2) (y ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hy_abs : |y| < 1 := by
    have hsq : |y| ^ 2 < 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg y]
  exact (tsum_two_mul_pow_even_iff_sq_combination m hy_abs hy0).trans
    (combination_succ_iff_linear_comb m (by linarith [sq_nonneg y]) hy)

end

end Papers.arxiv_2511_18032

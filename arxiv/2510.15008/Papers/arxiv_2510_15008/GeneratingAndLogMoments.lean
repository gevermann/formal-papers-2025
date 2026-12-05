module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Antonio González Layja, "Evaluating
   Six Apéry-like Series of Weight $5$", arXiv:2510.15008, https://arxiv.org/abs/2510.15008,
   DOI: https://doi.org/10.1080/10652469.2025.2507205. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15008.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Inverse-Sine Generating Series and Logarithmic Beta Moments

This module formalizes the inverse-sine central-binomial generating series and unit-interval
logarithmic moment identities in Section 2 of Jorge Antonio González Layja, *Evaluating Six
Apéry-like Series of Weight $5$*, `arXiv:2510.15008v1`, under standard Lean axioms on canonical
shared carriers (`Real.arcsin`, `Real.sqrt`, `Real.log`, `Nat.centralBinom`, `harmonic`,
`Harmonic.genHarmonic`, and `riemannZeta`).

## Main declarations

- `Papers.arxiv_2510_15008.summable_lemma1_i`, `Papers.arxiv_2510_15008.hasSum_lemma1_i`,
  `Papers.arxiv_2510_15008.lemma1_i`: central-binomial Taylor series for
  $\arcsin(x) / \sqrt{1 - x^2}$ on $|x| < 1$.
- `Papers.arxiv_2510_15008.summable_lemma1_ii`, `Papers.arxiv_2510_15008.hasSum_lemma1_ii`,
  `Papers.arxiv_2510_15008.lemma1_ii`: central-binomial Taylor series for $\arcsin^2(x)$ on
  $|x| \le 1$.
- `Papers.arxiv_2510_15008.summable_lemma1_iii_left`,
  `Papers.arxiv_2510_15008.summable_lemma1_iii_right`,
  `Papers.arxiv_2510_15008.hasSum_lemma1_iii`, `Papers.arxiv_2510_15008.lemma1_iii`:
  harmonic central-binomial generating series for $\arcsin^4(x)$ on $|x| \le 1$.
- `Papers.arxiv_2510_15008.intervalIntegrable_lemma2_i`,
  `Papers.arxiv_2510_15008.intervalIntegrable_lemma2_ii`,
  `Papers.arxiv_2510_15008.intervalIntegrable_lemma2_iii`,
  `Papers.arxiv_2510_15008.intervalIntegrable_lemma2_iv`,
  `Papers.arxiv_2510_15008.intervalIntegrable_lemma2_v`,
  `Papers.arxiv_2510_15008.lemma2_i`, `Papers.arxiv_2510_15008.lemma2_ii`,
  `Papers.arxiv_2510_15008.lemma2_iii`, `Papers.arxiv_2510_15008.lemma2_iv`,
  `Papers.arxiv_2510_15008.lemma2_v`:
  interval integrability and harmonic-zeta closed forms of the five logarithmic moments
  $\int_0^1 x^{k-1} \ln^p(x) \ln^q(1 - x)\,dx$ for $k \ge 1$.

## Source correspondence

- `main.tex` (`arXiv:2510.15008v1`), Section 2:
  - Lemma 1 (`\label{lma1}`, `main.tex:101-110`): `summable_lemma1_i`, `hasSum_lemma1_i`,
    `lemma1_i`, `summable_lemma1_ii`, `hasSum_lemma1_ii`, `lemma1_ii`,
    `summable_lemma1_iii_left`, `summable_lemma1_iii_right`, `hasSum_lemma1_iii`, `lemma1_iii`
  - Lemma 2 (`\label{lma2}`, `main.tex:112-123`): `intervalIntegrable_lemma2_i`, `lemma2_i`,
    `intervalIntegrable_lemma2_ii`, `lemma2_ii`, `intervalIntegrable_lemma2_iii`, `lemma2_iii`,
    `intervalIntegrable_lemma2_iv`, `lemma2_iv`, `intervalIntegrable_lemma2_v`, `lemma2_v`
-/

public section

namespace Papers.arxiv_2510_15008

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Central-Binomial Even Power Series and Inverse-Sine Generating Functions -/

private noncomputable def arcsinSqCoeff (k : ℕ) : ℝ :=
  (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))

private lemma centralBinom_cast_pos (k : ℕ) : (0 : ℝ) < (Nat.centralBinom (k + 1) : ℝ) :=
  Nat.cast_pos.mpr (Nat.centralBinom_pos (k + 1))

private lemma arcsinSqCoeff_nonneg (k : ℕ) : 0 ≤ arcsinSqCoeff k := by
  dsimp [arcsinSqCoeff]
  have hcb := centralBinom_cast_pos k
  positivity

private lemma arcsinSqCoeff_zero : arcsinSqCoeff 0 = 2 := by
  dsimp [arcsinSqCoeff]
  rw [show Nat.centralBinom 1 = 2 by decide]
  norm_num

private lemma succ_mul_centralBinom_succ_cast (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) * (Nat.centralBinom (k + 2) : ℝ) =
      2 * (2 * ((k + 1 : ℕ) : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) := by
  have hcast : (((k + 1 + 1) * Nat.centralBinom (k + 1 + 1) : ℕ) : ℝ) =
      ((2 * (2 * (k + 1) + 1) * Nat.centralBinom (k + 1) : ℕ) : ℝ) :=
    by exact_mod_cast Nat.succ_mul_centralBinom_succ (k + 1)
  push_cast at hcast ⊢
  linarith

private lemma four_pow_div_mul_centralBinom_le_two (k : ℕ) :
    (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)) ≤ 2 := by
  induction k with
  | zero =>
    rw [show Nat.centralBinom 1 = 2 by decide]
    norm_num
  | succ k ih =>
    have hcb1 := centralBinom_cast_pos k
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (4 : ℝ) ^ (k + 2) / (((k + 2 : ℕ) : ℝ) * (Nat.centralBinom (k + 2) : ℝ)) =
        2 * ((k + 1 : ℕ) : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) *
          ((4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ))) := by
      rw [succ_mul_centralBinom_succ_cast k,
        show (4 : ℝ) ^ (k + 2) = 4 * (4 : ℝ) ^ (k + 1) by ring]
      field_simp [hcb1.ne', hk1.ne']
      ring
    rw [show k + 1 + 1 = k + 2 from rfl, hstep]
    have hfrac : 2 * ((k + 1 : ℕ) : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    have hnn : 0 ≤ (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)) := by
      positivity
    nlinarith

private lemma arcsinSqCoeff_le_two (k : ℕ) : arcsinSqCoeff k ≤ 2 := by
  dsimp [arcsinSqCoeff]
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have hcb := centralBinom_cast_pos k
  calc (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))
      ≤ (4 : ℝ) ^ (k + 1) / (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right (by nlinarith) hcb.le)
    _ ≤ 2 := four_pow_div_mul_centralBinom_le_two k

private lemma arcsinSqCoeff_recurrence (k : ℕ) :
    (2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * arcsinSqCoeff (k + 1) =
      4 * ((k + 1 : ℕ) : ℝ) ^ 2 * arcsinSqCoeff k := by
  dsimp [arcsinSqCoeff]
  have hcb1 := centralBinom_cast_pos k
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  rw [show 2 * ((k + 1 : ℕ) : ℝ) + 2 = 2 * ((k + 2 : ℕ) : ℝ) by push_cast; ring,
    show (4 : ℝ) ^ (k + 1 + 1) = 4 * (4 : ℝ) ^ (k + 1) by ring, show k + 1 + 1 = k + 2 from rfl,
    show ((k + 2 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 2) : ℝ) =
      ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) * (Nat.centralBinom (k + 2) : ℝ)) by ring,
    succ_mul_centralBinom_succ_cast k]
  field_simp [hcb1.ne', hk1.ne', hk2.ne']

private noncomputable def evenSeries0 (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, c k * x ^ (2 * (k + 1))

private noncomputable def evenSeries1 (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ)) * c k * x ^ (2 * k + 1)

private noncomputable def evenSeries2 (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ)) * (2 * (k : ℝ) + 1) * c k * x ^ (2 * k)

private lemma summable_pow_succ_mul_geometric {m : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ m * q ^ k) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [zero_pow (by simpa using hk), mul_zero]
  · have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq_pos]
    have h1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ m * q ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one m hnorm
    have h2 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ m * q ^ (k + 1)) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ m * q ^ n) 1).mpr h1
    refine (h2.mul_left q⁻¹).congr fun k ↦ ?_
    rw [pow_succ]
    field_simp [hq_pos.ne']

private lemma summable_evenSeries_of_linear_bound {c : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ k : ℕ, |c k| ≤ M * ((k + 1 : ℕ) : ℝ)) {x : ℝ} (hx : |x| < 1) :
    Summable (fun k : ℕ ↦ c k * x ^ (2 * (k + 1))) ∧
      Summable (fun k : ℕ ↦ (2 * ((k + 1 : ℕ) : ℝ)) * c k * x ^ (2 * k + 1)) ∧
      Summable (fun k : ℕ ↦ (2 * ((k + 1 : ℕ) : ℝ)) * (2 * (k : ℝ) + 1) * c k * x ^ (2 * k)) := by
  have hsq0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hsq1 : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  refine ⟨?_, ?_, ?_⟩
  · refine Summable.of_norm_bounded
      ((summable_pow_succ_mul_geometric (m := 1) hsq0 hsq1).mul_left M) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_one]
    have hxpow : |x| ^ (2 * (k + 1)) ≤ (x ^ 2) ^ k := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_mul, sq_abs]
      exact mul_le_of_le_one_right (by positivity) (by nlinarith [sq_nonneg x])
    exact (mul_le_mul (hc k) hxpow (by positivity) (by positivity)).trans_eq (by ring)
  · refine Summable.of_norm_bounded
      ((summable_pow_succ_mul_geometric (m := 2) hsq0 hsq1).mul_left (2 * M)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow]
    have hxpow : |x| ^ (2 * k + 1) ≤ (x ^ 2) ^ k := by
      rw [pow_add, pow_one, pow_mul, sq_abs]
      exact mul_le_of_le_one_right (by positivity) hx.le
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hc k) (by positivity)) hxpow (by positivity)
      (by positivity)).trans_eq (by ring)
  · refine Summable.of_norm_bounded
      ((summable_pow_succ_mul_geometric (m := 3) hsq0 hsq1).mul_left (4 * M)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), abs_pow, pow_mul, sq_abs]
    have h2k : 2 * (k : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left h2k (by positivity)) (hc k) (abs_nonneg _)
        (by positivity)) (by positivity)).trans_eq (by ring)

private lemma hasDerivAt_evenSeries_of_linear_bound {c : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ k : ℕ, |c k| ≤ M * ((k + 1 : ℕ) : ℝ)) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (evenSeries0 c) (evenSeries1 c x) x ∧
      HasDerivAt (evenSeries1 c) (evenSeries2 c x) x := by
  let r : ℝ := (|x| + 1) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [abs_nonneg x]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hx_mem : x ∈ Ioo (-r) r := abs_lt.mp (by dsimp [r]; linarith)
  have h0_mem : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr_pos⟩
  have hsum_0 := summable_evenSeries_of_linear_bound hM hc (by norm_num : |(0 : ℝ)| < 1)
  constructor
  · refine hasDerivAt_tsum_of_isPreconnected
      (g := fun k y ↦ c k * y ^ (2 * (k + 1)))
      (g' := fun k y ↦ (2 * ((k + 1 : ℕ) : ℝ)) * c k * y ^ (2 * k + 1))
      (u := fun k : ℕ ↦ (2 * ((k + 1 : ℕ) : ℝ)) * |c k| * r ^ (2 * k + 1)) ?_
      isOpen_Ioo isPreconnected_Ioo ?_ ?_ h0_mem hsum_0.1 hx_mem
    · refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
        ((summable_pow_succ_mul_geometric (m := 2) (sq_nonneg r) (by nlinarith)).mul_left (2 * M))
      have hrpow : r ^ (2 * k + 1) ≤ (r ^ 2) ^ k := by
        rw [pow_add, pow_one, pow_mul]
        exact mul_le_of_le_one_right (by positivity) hr_lt.le
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hc k) (by positivity)) hrpow (by positivity)
        (by positivity)).trans_eq (by ring)
    · intro k y _
      refine ((hasDerivAt_pow (2 * (k + 1)) y).const_mul (c k)).congr_deriv ?_
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; push_cast; ring
    · intro k y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le _)
        (by positivity)
  · refine hasDerivAt_tsum_of_isPreconnected
      (g := fun k y ↦ (2 * ((k + 1 : ℕ) : ℝ)) * c k * y ^ (2 * k + 1))
      (g' := fun k y ↦ (2 * ((k + 1 : ℕ) : ℝ)) * (2 * (k : ℝ) + 1) * c k * y ^ (2 * k))
      (u := fun k : ℕ ↦ (2 * ((k + 1 : ℕ) : ℝ)) * (2 * (k : ℝ) + 1) * |c k| * r ^ (2 * k)) ?_
      isOpen_Ioo isPreconnected_Ioo ?_ ?_ h0_mem hsum_0.2.1 hx_mem
    · refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
        ((summable_pow_succ_mul_geometric (m := 3) (sq_nonneg r) (by nlinarith)).mul_left (4 * M))
      have h2k : 2 * (k : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [pow_mul]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left h2k (by positivity)) (hc k) (abs_nonneg _)
          (by positivity)) (by positivity)).trans_eq (by ring)
    · intro k y _
      refine ((hasDerivAt_pow (2 * k + 1) y).const_mul
        ((2 * ((k + 1 : ℕ) : ℝ)) * c k)).congr_deriv ?_
      simp only [Nat.add_sub_cancel]; push_cast; ring
    · intro k y hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le _)
        (by positivity)

private lemma evenSeries_ode_lhs {c : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ k : ℕ, |c k| ≤ M * ((k + 1 : ℕ) : ℝ)) {x : ℝ} (hx : |x| < 1) :
    (1 - x ^ 2) * evenSeries2 c x - x * evenSeries1 c x =
      2 * c 0 + ∑' k : ℕ,
        ((2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * c (k + 1) -
          4 * ((k + 1 : ℕ) : ℝ) ^ 2 * c k) * x ^ (2 * (k + 1)) := by
  have hsum := summable_evenSeries_of_linear_bound hM hc hx
  have hs_shift : Summable (fun k : ℕ ↦
      (2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * c (k + 1) *
        x ^ (2 * (k + 1))) := by
    refine ((summable_nat_add_iff 1).mpr hsum.2.2).congr fun k ↦ ?_
    push_cast; ring
  have heq2 : evenSeries2 c x = 2 * c 0 + ∑' k : ℕ,
      (2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * c (k + 1) *
        x ^ (2 * (k + 1)) := by
    rw [evenSeries2, hsum.2.2.tsum_eq_zero_add]
    congr 1
    · push_cast; ring
    · exact tsum_congr fun k ↦ by push_cast; ring
  have hx2s2 : x ^ 2 * evenSeries2 c x =
      ∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ)) * (2 * (k : ℝ) + 1) * c k * x ^ (2 * (k + 1)) := by
    rw [evenSeries2, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; ring
  have hxs1 : x * evenSeries1 c x =
      ∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ)) * c k * x ^ (2 * (k + 1)) := by
    rw [evenSeries1, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ]; ring
  have hs_mul2 : Summable (fun k : ℕ ↦
      (2 * ((k + 1 : ℕ) : ℝ)) * (2 * (k : ℝ) + 1) * c k * x ^ (2 * (k + 1))) :=
    (hsum.2.2.mul_left (x ^ 2)).congr fun k ↦ by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; ring
  have hs_mul1 : Summable (fun k : ℕ ↦ (2 * ((k + 1 : ℕ) : ℝ)) * c k * x ^ (2 * (k + 1))) :=
    (hsum.2.1.mul_left x).congr fun k ↦ by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ]; ring
  calc (1 - x ^ 2) * evenSeries2 c x - x * evenSeries1 c x
      = evenSeries2 c x - x ^ 2 * evenSeries2 c x - x * evenSeries1 c x := by ring
    _ = 2 * c 0 +
          ((∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) *
              c (k + 1) * x ^ (2 * (k + 1))) -
            (∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ)) * (2 * (k : ℝ) + 1) * c k * x ^ (2 * (k + 1))) -
            (∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ)) * c k * x ^ (2 * (k + 1)))) := by
        rw [hx2s2, hxs1, heq2]; ring
    _ = 2 * c 0 + ∑' k : ℕ,
          ((2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * c (k + 1) -
            4 * ((k + 1 : ℕ) : ℝ) ^ 2 * c k) * x ^ (2 * (k + 1)) := by
        rw [← hs_shift.tsum_sub hs_mul2, ← (hs_shift.sub hs_mul2).tsum_sub hs_mul1]
        congr 1; exact tsum_congr fun k ↦ by push_cast; ring

private lemma eq_zero_on_Ioo_of_hasDerivAt_zero {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hdf : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f 0 x) {x : ℝ} (hx : |x| < 1) : f x = 0 := by
  have hconst := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (fun y hy ↦ (hdf y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hdf y hy).deriv) (abs_lt.mp hx) (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)
  rwa [hf0] at hconst

private lemma hasDerivAt_sqrt_one_sub_sq {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 - y ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have hd : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub 1).congr_deriv (by ring)
  exact ((Real.hasDerivAt_sqrt hpos.ne').comp x hd).congr_deriv (by ring)

private lemma hasDerivAt_arcsin_pow (n : ℕ) {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z : ℝ ↦ (Real.arcsin z) ^ n)
      ((n : ℝ) * (Real.arcsin y) ^ (n - 1) * (1 / Real.sqrt (1 - y ^ 2))) y :=
  (Real.hasDerivAt_arcsin (x := y) hy.1.ne' hy.2.ne).pow n

private noncomputable def radialSeq (x : ℝ) (n : ℕ) : ℝ :=
  (1 - 1 / ((n : ℝ) + 2)) * x

private lemma tendsto_radialSeq (x : ℝ) : Tendsto (radialSeq x) atTop (𝓝 x) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine hc.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    push_cast; ring
  have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul_const x
  rw [sub_zero, one_mul] at hsub
  exact hsub

private lemma abs_radialSeq_lt_one {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : |radialSeq x n| < 1 := by
  dsimp [radialSeq]
  have hdiv : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by linarith
  rw [abs_mul, abs_of_pos h1]
  calc (1 - 1 / ((n : ℝ) + 2)) * |x| ≤ (1 - 1 / ((n : ℝ) + 2)) * 1 :=
        mul_le_mul_of_nonneg_left hx h1.le
    _ < 1 := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]

/-! ### Inverse-Sine Generating Series: Summability and Closed Forms -/

/-- Summability of the central-binomial inverse-sine series
$\sum_{k=1}^\infty \frac{4^k x^{2k-1}}{k \binom{2k}{k}}$ on $|x| < 1$. -/
theorem summable_lemma1_i {x : ℝ} (hx : |x| < 1) :
    Summable (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1) - 1) /
        (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ))) := by
  have hsq : x ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (sq_nonneg x) hsq).mul_left 2) fun k ↦ ?_
  rw [Real.norm_eq_abs, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have hcb := centralBinom_cast_pos k
  rw [mul_div_right_comm, abs_mul, abs_of_nonneg (by positivity), abs_pow]
  have hxpow : |x| ^ (2 * k + 1) ≤ (x ^ 2) ^ k := by
    rw [pow_add, pow_one, pow_mul, sq_abs]
    exact mul_le_of_le_one_right (by positivity) hx.le
  exact mul_le_mul (four_pow_div_mul_centralBinom_le_two k) hxpow (by positivity) (by positivity)

/-- Summability of the central-binomial squared inverse-sine series
$\sum_{k=1}^\infty \frac{4^k x^{2k}}{k^2 \binom{2k}{k}}$ on $|x| \le 1$. -/
theorem summable_lemma1_ii {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1)) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) := by
  refine Summable.of_norm_bounded
    (summable_aperyHarmonicTerm [] (by simp) (by norm_num : 2 ≤ 2)) fun k ↦ ?_
  rw [aperyHarmonicTerm_apply, List.map_nil, List.prod_nil, mul_one, Real.norm_eq_abs]
  have hden : 0 < ((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ) :=
    mul_pos (by positivity) (centralBinom_cast_pos k)
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity), abs_pow, abs_of_pos hden]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg x) hx)) hden.le

/-- Summability of the harmonic central-binomial series
$\sum_{k=1}^\infty \frac{4^k H_k^{(2)}}{k^2 \binom{2k}{k}} x^{2k}$ on $|x| \le 1$. -/
theorem summable_lemma1_iii_left {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * (k + 1))) := by
  refine Summable.of_norm_bounded
    (summable_aperyHarmonicTerm [2] (by simp) (by norm_num : 2 ≤ 2)) fun k ↦ ?_
  rw [aperyHarmonicTerm_apply]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Nat.cast_ofNat,
    Real.norm_eq_abs]
  have hden : 0 < ((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ) :=
    mul_pos (by positivity) (centralBinom_cast_pos k)
  have hgh : 0 ≤ Harmonic.genHarmonic (k + 1) 2 := Harmonic.genHarmonic_nonneg (k + 1) 2
  rw [abs_mul, abs_div, abs_of_nonneg (by positivity), abs_of_pos hden, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg x) hx)

/-- Summability of the weight-$4$ central-binomial series
$\sum_{k=1}^\infty \frac{4^k}{k^4 \binom{2k}{k}} x^{2k}$ on $|x| \le 1$. -/
theorem summable_lemma1_iii_right {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun k : ℕ ↦
      (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * (k + 1))) := by
  refine Summable.of_norm_bounded
    (summable_aperyHarmonicTerm [] (by simp) (by norm_num : 2 ≤ 4)) fun k ↦ ?_
  rw [aperyHarmonicTerm_apply, List.map_nil, List.prod_nil, mul_one, Real.norm_eq_abs]
  have hden : 0 < ((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ) :=
    mul_pos (by positivity) (centralBinom_cast_pos k)
  rw [abs_mul, abs_div, abs_of_nonneg (by positivity), abs_of_pos hden, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg x) hx)

private lemma half_arcsinSqCoeff_bound (k : ℕ) :
    |1 / 2 * arcsinSqCoeff k| ≤ 1 * ((k + 1 : ℕ) : ℝ) := by
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (arcsinSqCoeff_nonneg k))]
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  linarith [arcsinSqCoeff_le_two k]

private lemma evenSeries1_half_arcsinSqCoeff_eq {x : ℝ} (hx : |x| < 1) :
    evenSeries1 (fun k ↦ 1 / 2 * arcsinSqCoeff k) x =
      2 * Real.arcsin x / Real.sqrt (1 - x ^ 2) := by
  let c : ℕ → ℝ := fun k ↦ 1 / 2 * arcsinSqCoeff k
  let W : ℝ → ℝ := fun y ↦ Real.sqrt (1 - y ^ 2) * evenSeries1 c y - 2 * Real.arcsin y
  have hW0 : W 0 = 0 := by simp [W, evenSeries1]
  have hW_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt W 0 y := by
    intro y hy
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    have hpos : 0 < 1 - y ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
    have hsqrt_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hpos
    have hd_ser := (hasDerivAt_evenSeries_of_linear_bound (by norm_num)
      half_arcsinSqCoeff_bound hy_abs).2
    have hode_val : (1 - y ^ 2) * evenSeries2 c y - y * evenSeries1 c y = 2 := by
      rw [evenSeries_ode_lhs (c := c) (by norm_num) half_arcsinSqCoeff_bound hy_abs]
      have hc0 : 2 * c 0 = 2 := by dsimp [c]; rw [arcsinSqCoeff_zero]; ring
      have hterm0 : ∀ k : ℕ,
          ((2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * c (k + 1) -
            4 * ((k + 1 : ℕ) : ℝ) ^ 2 * c k) = 0 := fun k ↦ by
        dsimp [c]; linear_combination (1 / 2) * arcsinSqCoeff_recurrence k
      rw [hc0]
      simp_rw [hterm0, zero_mul, tsum_zero, add_zero]
    have hd_prod := (hasDerivAt_sqrt_one_sub_sq hy_abs).mul hd_ser
    have hd_arcsin := (Real.hasDerivAt_arcsin (x := y) hy.1.ne' hy.2.ne).const_mul 2
    refine (hd_prod.sub hd_arcsin).congr_deriv ?_
    calc -y / Real.sqrt (1 - y ^ 2) * evenSeries1 c y +
            Real.sqrt (1 - y ^ 2) * evenSeries2 c y - 2 * (1 / Real.sqrt (1 - y ^ 2))
        = ((Real.sqrt (1 - y ^ 2) * Real.sqrt (1 - y ^ 2)) * evenSeries2 c y -
            y * evenSeries1 c y - 2) / Real.sqrt (1 - y ^ 2) := by
          field_simp [hsqrt_pos.ne']; ring
      _ = 0 := by rw [Real.mul_self_sqrt hpos.le, hode_val, sub_self, zero_div]
  have hW_eq := eq_zero_on_Ioo_of_hasDerivAt_zero hW0 hW_deriv hx
  have hpos : 0 < 1 - x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  exact eq_div_of_mul_eq (Real.sqrt_pos.mpr hpos).ne' (by linarith [sub_eq_zero.mp hW_eq])

/-- `HasSum` form of the central-binomial series for $2 \arcsin(x) / \sqrt{1 - x^2}$ on
$|x| < 1$. -/
theorem hasSum_lemma1_i {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (4 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1) - 1) /
        (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ)))
      (2 * Real.arcsin x / Real.sqrt (1 - x ^ 2)) := by
  rw [← evenSeries1_half_arcsinSqCoeff_eq hx]
  convert (summable_lemma1_i hx).hasSum using 1
  rw [evenSeries1]
  refine tsum_congr fun k ↦ ?_
  dsimp [arcsinSqCoeff]
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcb : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 := (centralBinom_cast_pos k).ne'
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  field_simp [hk1, hcb]

/-- Central-binomial Taylor series identity
$\frac{1}{2} \sum_{k=1}^\infty \frac{4^k x^{2k-1}}{k \binom{2k}{k}} =
\frac{\arcsin(x)}{\sqrt{1 - x^2}}$ for $|x| < 1$. -/
theorem lemma1_i {x : ℝ} (hx : |x| < 1) :
    1 / 2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1) - 1) /
        (((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ))) =
      Real.arcsin x / Real.sqrt (1 - x ^ 2) := by
  rw [(hasSum_lemma1_i hx).tsum_eq]; ring

private lemma evenSeries0_half_arcsinSqCoeff_eq_Ioo {x : ℝ} (hx : |x| < 1) :
    evenSeries0 (fun k ↦ 1 / 2 * arcsinSqCoeff k) x = (Real.arcsin x) ^ 2 := by
  let c : ℕ → ℝ := fun k ↦ 1 / 2 * arcsinSqCoeff k
  let D : ℝ → ℝ := fun y ↦ evenSeries0 c y - (Real.arcsin y) ^ 2
  have hD0 : D 0 = 0 := by simp [D, evenSeries0]
  have hD_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt D 0 y := fun y hy ↦ by
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    have hd0 := (hasDerivAt_evenSeries_of_linear_bound (by norm_num)
      half_arcsinSqCoeff_bound hy_abs).1
    refine (hd0.sub (hasDerivAt_arcsin_pow 2 hy)).congr_deriv ?_
    rw [evenSeries1_half_arcsinSqCoeff_eq hy_abs]; push_cast; ring
  exact sub_eq_zero.mp (eq_zero_on_Ioo_of_hasDerivAt_zero hD0 hD_deriv hx)

/-- `HasSum` form of the central-binomial series for $2 \arcsin^2(x)$ on $|x| \le 1$. -/
theorem hasSum_lemma1_ii {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦ (4 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1)) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)))
      (2 * (Real.arcsin x) ^ 2) := by
  suffices htsum : (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1)) /
      (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) = 2 * (Real.arcsin x) ^ 2 by
    exact htsum ▸ (summable_lemma1_ii hx).hasSum
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ ∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (radialSeq x n) ^ (2 * (k + 1)) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) atTop
      (𝓝 (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1)) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)))) := by
    refine tendsto_tsum_of_dominated_convergence
      (summable_aperyHarmonicTerm [] (by simp) (by norm_num : 2 ≤ 2))
      (fun k ↦ (((tendsto_radialSeq x).pow (2 * (k + 1))).const_mul _).div_const _)
      (Eventually.of_forall fun n k ↦ ?_)
    rw [aperyHarmonicTerm_apply, List.map_nil, List.prod_nil, mul_one, Real.norm_eq_abs]
    have hden : 0 < ((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ) :=
      mul_pos (by positivity) (centralBinom_cast_pos k)
    have hpow : |radialSeq x n| ^ (2 * (k + 1)) ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (abs_radialSeq_lt_one hx n).le
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity), abs_pow, abs_of_pos hden]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hpow) hden.le
  have hval_n : ∀ n : ℕ,
      (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (radialSeq x n) ^ (2 * (k + 1)) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) =
      2 * (Real.arcsin (radialSeq x n)) ^ 2 := fun n ↦ by
    have h0 := evenSeries0_half_arcsinSqCoeff_eq_Ioo (abs_radialSeq_lt_one hx n)
    have heq : evenSeries0 (fun k ↦ 1 / 2 * arcsinSqCoeff k) (radialSeq x n) =
        1 / 2 * ∑' k : ℕ, (4 : ℝ) ^ (k + 1) * (radialSeq x n) ^ (2 * (k + 1)) /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) := by
      rw [evenSeries0, ← tsum_mul_left]; exact tsum_congr fun k ↦ by dsimp [arcsinSqCoeff]; ring
    linarith
  simp_rw [hval_n] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs
    (((Real.continuous_arcsin.tendsto x).comp (tendsto_radialSeq x) |>.pow 2).const_mul 2)

/-- Central-binomial Taylor series identity
$\frac{1}{2} \sum_{k=1}^\infty \frac{4^k x^{2k}}{k^2 \binom{2k}{k}} = \arcsin^2(x)$ for
$|x| \le 1$. -/
theorem lemma1_ii {x : ℝ} (hx : |x| ≤ 1) :
    1 / 2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1)) /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) = (Real.arcsin x) ^ 2 := by
  rw [(hasSum_lemma1_ii hx).tsum_eq]; ring

private noncomputable def arcsinFourthCoeff (k : ℕ) : ℝ :=
  3 / 2 * arcsinSqCoeff k * Harmonic.genHarmonic k 2

private lemma arcsinFourthCoeff_eq_sub (k : ℕ) :
    arcsinFourthCoeff k =
      3 / 2 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) -
        3 / 2 * ((4 : ℝ) ^ (k + 1) /
          (((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ))) := by
  dsimp [arcsinFourthCoeff, arcsinSqCoeff]
  rw [Harmonic.genHarmonic_succ k 2]
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hrpow : ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [Real.rpow_neg hk1.le, ← one_div]; norm_cast
  rw [hrpow]
  have hcb : (Nat.centralBinom (k + 1) : ℝ) ≠ 0 := (centralBinom_cast_pos k).ne'
  field_simp [hk1.ne', hcb]; ring

private lemma arcsinFourthCoeff_bound (k : ℕ) :
    |arcsinFourthCoeff k| ≤ 3 * ((k + 1 : ℕ) : ℝ) := by
  dsimp [arcsinFourthCoeff]
  have hgh_nn : 0 ≤ Harmonic.genHarmonic k 2 := Harmonic.genHarmonic_nonneg k 2
  have ha_nn : 0 ≤ arcsinSqCoeff k := arcsinSqCoeff_nonneg k
  rw [abs_of_nonneg (by positivity)]
  have hgh_le : Harmonic.genHarmonic k 2 ≤ ((k + 1 : ℕ) : ℝ) := by
    calc Harmonic.genHarmonic k 2
        ≤ Harmonic.genHarmonic k 0 := Harmonic.genHarmonic_anti_right k (by norm_num)
      _ = (k : ℝ) := Harmonic.genHarmonic_zero k
      _ ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (arcsinSqCoeff_le_two k) (by norm_num))
    hgh_le hgh_nn (by norm_num)).trans_eq (by ring)

private lemma arcsinFourthCoeff_recurrence (k : ℕ) :
    (2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * arcsinFourthCoeff (k + 1) -
      4 * ((k + 1 : ℕ) : ℝ) ^ 2 * arcsinFourthCoeff k = 6 * arcsinSqCoeff k := by
  dsimp [arcsinFourthCoeff]
  rw [Harmonic.genHarmonic_succ k 2]
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hrpow : ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [Real.rpow_neg hk1.le, ← one_div]; norm_cast
  rw [hrpow]
  calc (2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) *
          (3 / 2 * arcsinSqCoeff (k + 1) *
            (Harmonic.genHarmonic k 2 + 1 / ((k + 1 : ℕ) : ℝ) ^ 2)) -
        4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 2 * arcsinSqCoeff k * Harmonic.genHarmonic k 2)
      = 3 / 2 * ((2 * ((k + 1 : ℕ) : ℝ) + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) *
          arcsinSqCoeff (k + 1)) * (Harmonic.genHarmonic k 2 + 1 / ((k + 1 : ℕ) : ℝ) ^ 2) -
        4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 2 * arcsinSqCoeff k * Harmonic.genHarmonic k 2) := by
        ring
    _ = 3 / 2 * (4 * ((k + 1 : ℕ) : ℝ) ^ 2 * arcsinSqCoeff k) *
          (Harmonic.genHarmonic k 2 + 1 / ((k + 1 : ℕ) : ℝ) ^ 2) -
        4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 2 * arcsinSqCoeff k * Harmonic.genHarmonic k 2) := by
        rw [arcsinSqCoeff_recurrence k]
    _ = 6 * arcsinSqCoeff k := by field_simp [hk1.ne']; ring

private lemma evenSeries0_arcsinFourthCoeff_eq_Ioo {x : ℝ} (hx : |x| < 1) :
    evenSeries0 arcsinFourthCoeff x = (Real.arcsin x) ^ 4 := by
  let V : ℝ → ℝ := fun y ↦
    Real.sqrt (1 - y ^ 2) * evenSeries1 arcsinFourthCoeff y - 4 * (Real.arcsin y) ^ 3
  have hV0 : V 0 = 0 := by simp [V, evenSeries1]
  have hV_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt V 0 y := fun y hy ↦ by
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    have hpos : 0 < 1 - y ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
    have hsqrt_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hpos
    have hd_ser := (hasDerivAt_evenSeries_of_linear_bound (by norm_num)
      arcsinFourthCoeff_bound hy_abs).2
    have hb0 : arcsinFourthCoeff 0 = 0 := by
      simp [arcsinFourthCoeff, Harmonic.genHarmonic_zero_left]
    have hode_val :
        (1 - y ^ 2) * evenSeries2 arcsinFourthCoeff y - y * evenSeries1 arcsinFourthCoeff y =
          12 * (Real.arcsin y) ^ 2 := by
      rw [evenSeries_ode_lhs (by norm_num) arcsinFourthCoeff_bound hy_abs, hb0, mul_zero,
        zero_add]
      simp_rw [arcsinFourthCoeff_recurrence]
      have heq_a : (∑' k : ℕ, 6 * arcsinSqCoeff k * y ^ (2 * (k + 1))) =
          12 * evenSeries0 (fun k ↦ 1 / 2 * arcsinSqCoeff k) y := by
        rw [evenSeries0, ← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
      rw [heq_a, evenSeries0_half_arcsinSqCoeff_eq_Ioo hy_abs]
    have hd_prod := (hasDerivAt_sqrt_one_sub_sq hy_abs).mul hd_ser
    refine (hd_prod.sub ((hasDerivAt_arcsin_pow 3 hy).const_mul 4)).congr_deriv ?_
    push_cast
    calc -y / Real.sqrt (1 - y ^ 2) * evenSeries1 arcsinFourthCoeff y +
            Real.sqrt (1 - y ^ 2) * evenSeries2 arcsinFourthCoeff y -
            4 * (3 * (Real.arcsin y) ^ (3 - 1) * (1 / Real.sqrt (1 - y ^ 2)))
        = ((Real.sqrt (1 - y ^ 2) * Real.sqrt (1 - y ^ 2)) * evenSeries2 arcsinFourthCoeff y -
            y * evenSeries1 arcsinFourthCoeff y - 12 * (Real.arcsin y) ^ 2) /
            Real.sqrt (1 - y ^ 2) := by field_simp [hsqrt_pos.ne']; ring
      _ = 0 := by rw [Real.mul_self_sqrt hpos.le, hode_val, sub_self, zero_div]
  let D : ℝ → ℝ := fun y ↦ evenSeries0 arcsinFourthCoeff y - (Real.arcsin y) ^ 4
  have hD0 : D 0 = 0 := by simp [D, evenSeries0]
  have hD_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt D 0 y := fun y hy ↦ by
    have hy_abs : |y| < 1 := abs_lt.mpr hy
    have hpos : 0 < 1 - y ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
    have hV_eq := eq_zero_on_Ioo_of_hasDerivAt_zero hV0 hV_deriv hy_abs
    have hs1_eq : evenSeries1 arcsinFourthCoeff y =
        4 * (Real.arcsin y) ^ 3 / Real.sqrt (1 - y ^ 2) :=
      eq_div_of_mul_eq (Real.sqrt_pos.mpr hpos).ne' (by linarith [sub_eq_zero.mp hV_eq])
    have hd0 := (hasDerivAt_evenSeries_of_linear_bound (by norm_num)
      arcsinFourthCoeff_bound hy_abs).1
    refine (hd0.sub (hasDerivAt_arcsin_pow 4 hy)).congr_deriv ?_
    rw [hs1_eq]; push_cast; ring
  exact sub_eq_zero.mp (eq_zero_on_Ioo_of_hasDerivAt_zero hD0 hD_deriv hx)

/-- `HasSum` form of the harmonic central-binomial generating series for $\arcsin^4(x)$ on
$|x| \le 1$. -/
theorem hasSum_lemma1_iii {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ ↦
        3 / 2 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
            (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * (k + 1))) -
          3 / 2 * ((4 : ℝ) ^ (k + 1) /
            (((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * (k + 1))))
      ((Real.arcsin x) ^ 4) := by
  have hs := ((summable_lemma1_iii_left hx).mul_left (3 / 2)).sub
    ((summable_lemma1_iii_right hx).mul_left (3 / 2))
  have hterm : ∀ k : ℕ,
      3 / 2 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
          (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * (k + 1))) -
        3 / 2 * ((4 : ℝ) ^ (k + 1) /
          (((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * (k + 1))) =
      arcsinFourthCoeff k * x ^ (2 * (k + 1)) := fun k ↦ by
    rw [arcsinFourthCoeff_eq_sub]; ring
  suffices htsum : (∑' k : ℕ, arcsinFourthCoeff k * x ^ (2 * (k + 1))) = (Real.arcsin x) ^ 4 by
    have htsum2 : (∑' k : ℕ,
        (3 / 2 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
            (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * (k + 1))) -
          3 / 2 * ((4 : ℝ) ^ (k + 1) /
            (((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * (k + 1))))) =
        (Real.arcsin x) ^ 4 := by
      rwa [tsum_congr hterm]
    exact htsum2 ▸ hs.hasSum
  have hdom : Summable (fun k : ℕ ↦ 3 / 2 * aperyHarmonicTerm [2] 2 (k + 1)) :=
    (summable_aperyHarmonicTerm [2] (by simp) (by norm_num : 2 ≤ 2)).mul_left (3 / 2)
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ ∑' k : ℕ, arcsinFourthCoeff k * (radialSeq x n) ^ (2 * (k + 1)))
      atTop (𝓝 (∑' k : ℕ, arcsinFourthCoeff k * x ^ (2 * (k + 1)))) := by
    refine tendsto_tsum_of_dominated_convergence hdom
      (fun k ↦ ((tendsto_radialSeq x).pow (2 * (k + 1))).const_mul (arcsinFourthCoeff k))
      (Eventually.of_forall fun n k ↦ ?_)
    rw [aperyHarmonicTerm_apply]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Nat.cast_ofNat, Real.norm_eq_abs]
    have hgh_mono := Harmonic.genHarmonic_mono_left (Nat.le_succ k) (2 : ℝ)
    have hgh_nn := Harmonic.genHarmonic_nonneg k 2
    have ha_nn := arcsinSqCoeff_nonneg k
    have hcoeff_nn : 0 ≤ arcsinFourthCoeff k := by dsimp [arcsinFourthCoeff]; positivity
    have hpow : |radialSeq x n| ^ (2 * (k + 1)) ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (abs_radialSeq_lt_one hx n).le
    rw [abs_mul, abs_pow, abs_of_nonneg hcoeff_nn]
    calc arcsinFourthCoeff k * |radialSeq x n| ^ (2 * (k + 1))
        ≤ arcsinFourthCoeff k * 1 := mul_le_mul_of_nonneg_left hpow hcoeff_nn
      _ = 3 / 2 * arcsinSqCoeff k * Harmonic.genHarmonic k 2 := by dsimp [arcsinFourthCoeff]; ring
      _ ≤ 3 / 2 * arcsinSqCoeff k * Harmonic.genHarmonic (k + 1) 2 :=
          mul_le_mul_of_nonneg_left hgh_mono (by positivity)
      _ = 3 / 2 * ((4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
            (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ))) := by
          dsimp [arcsinSqCoeff]; ring
  have hval_n : ∀ n : ℕ,
      (∑' k : ℕ, arcsinFourthCoeff k * (radialSeq x n) ^ (2 * (k + 1))) =
        (Real.arcsin (radialSeq x n)) ^ 4 :=
    fun n ↦ evenSeries0_arcsinFourthCoeff_eq_Ioo (abs_radialSeq_lt_one hx n)
  simp_rw [hval_n] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs
    ((Real.continuous_arcsin.tendsto x).comp (tendsto_radialSeq x) |>.pow 4)

/-- Harmonic central-binomial generating series identity
$\frac{3}{2} \sum_{k=1}^\infty \frac{4^k H_k^{(2)}}{k^2 \binom{2k}{k}} x^{2k} -
\frac{3}{2} \sum_{k=1}^\infty \frac{4^k}{k^4 \binom{2k}{k}} x^{2k} = \arcsin^4(x)$
for $|x| \le 1$. -/
theorem lemma1_iii {x : ℝ} (hx : |x| ≤ 1) :
    3 / 2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) * Harmonic.genHarmonic (k + 1) 2 /
        (((k + 1 : ℕ) : ℝ) ^ 2 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * (k + 1))) -
      3 / 2 * (∑' k : ℕ, (4 : ℝ) ^ (k + 1) /
        (((k + 1 : ℕ) : ℝ) ^ 4 * (Nat.centralBinom (k + 1) : ℝ)) * x ^ (2 * (k + 1))) =
      (Real.arcsin x) ^ 4 := by
  have hs_left := summable_lemma1_iii_left hx
  have hs_right := summable_lemma1_iii_right hx
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← (hs_left.mul_left (3 / 2)).tsum_sub (hs_right.mul_left (3 / 2))]
  exact (hasSum_lemma1_iii hx).tsum_eq

/-! ### Parametric Logarithmic Beta Moments and Unit-Interval Evaluations -/

private noncomputable def betaLogMoment (p q : ℕ) (a b : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    x ^ (a - 1) * (1 - x) ^ (b - 1) * (Real.log x) ^ p * (Real.log (1 - x)) ^ q

private lemma abs_log_pow_le_rpow {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (p : ℕ) {c : ℝ}
    (hc : 0 < c) :
    |(Real.log y) ^ p| ≤ ((2 * ((p : ℝ) + 1)) / c) ^ p * y ^ (-(c / 2)) := by
  let δ : ℝ := c / (2 * ((p : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have habs_log : |Real.log y| ≤ δ⁻¹ * y ^ (-δ) := by
    rw [abs_of_neg (Real.log_neg hy0 hy1), ← Real.log_inv]
    calc Real.log y⁻¹ ≤ (y⁻¹) ^ δ / δ := Real.log_le_rpow_div (inv_pos.mpr hy0).le hδ
      _ = δ⁻¹ * y ^ (-δ) := by rw [div_eq_inv_mul, Real.inv_rpow hy0.le, Real.rpow_neg hy0.le]
  have hexp_ge : -(c / 2) ≤ -(p : ℝ) * δ := by
    dsimp [δ]
    have hmul : (p : ℝ) * (c / (2 * ((p : ℝ) + 1))) ≤ c / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hc.le]
    linarith
  rw [abs_pow]
  calc |Real.log y| ^ p ≤ (δ⁻¹ * y ^ (-δ)) ^ p := pow_le_pow_left₀ (abs_nonneg _) habs_log p
    _ = ((2 * ((p : ℝ) + 1)) / c) ^ p * y ^ (-(p : ℝ) * δ) := by
        rw [mul_pow, ← Real.rpow_natCast (y ^ (-δ)) p, ← Real.rpow_mul hy0.le]
        dsimp [δ]; rw [inv_div]; congr 2; ring
    _ ≤ ((2 * ((p : ℝ) + 1)) / c) ^ p * y ^ (-(c / 2)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hy0 hy1.le hexp_ge)
          (by positivity)

private lemma continuousOn_betaLogIntegrand (p q : ℕ) (a b : ℝ) :
    ContinuousOn
      (fun x : ℝ ↦ x ^ (a - 1) * (1 - x) ^ (b - 1) * (Real.log x) ^ p * (Real.log (1 - x)) ^ q)
      (Ioo (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ x ^ (a - 1)) (Ioo (0 : ℝ) 1) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.1.ne'
  have h2 : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (b - 1)) (Ioo (0 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun _ hx ↦ Or.inl (sub_pos.mpr hx.2).ne'
  have h3 : ContinuousOn (fun x : ℝ ↦ (Real.log x) ^ p) (Ioo (0 : ℝ) 1) :=
    (Real.continuousOn_log.mono fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne').pow p
  have h4 : ContinuousOn (fun x : ℝ ↦ (Real.log (1 - x)) ^ q) (Ioo (0 : ℝ) 1) :=
    ((Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
      fun _ (hx : _ ∈ Ioo (0 : ℝ) 1) ↦ (sub_pos.mpr hx.2).ne').pow q)
  exact ((h1.mul h2).mul h3).mul h4

private lemma integrableOn_betaLogMoment (p q : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ (a - 1) * (1 - x) ^ (b - 1) * (Real.log x) ^ p * (Real.log (1 - x)) ^ q)
      (Ioo (0 : ℝ) 1) := by
  let C : ℝ := ((2 * ((p : ℝ) + 1)) / a) ^ p * ((2 * ((q : ℝ) + 1)) / b) ^ q
  have hdom : IntegrableOn (fun x : ℝ ↦ C * (x ^ (a / 2 - 1) * (1 - x) ^ (b / 2 - 1)))
      (Ioo (0 : ℝ) 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, by positivity⟩).const_mul
      C
  refine hdom.mono'
    ((continuousOn_betaLogIntegrand p q a b).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  have h1x0 : 0 < 1 - x := sub_pos.mpr hx.2
  have hp_bd := abs_log_pow_le_rpow hx0 hx.2 p ha
  have hq_bd := abs_log_pow_le_rpow h1x0 (by linarith [hx0]) q hb
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _),
    abs_of_pos (Real.rpow_pos_of_pos h1x0 _)]
  have hbase_nn : 0 ≤ x ^ (a - 1) * (1 - x) ^ (b - 1) :=
    mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg h1x0.le _)
  calc x ^ (a - 1) * (1 - x) ^ (b - 1) * |(Real.log x) ^ p| * |(Real.log (1 - x)) ^ q|
      ≤ x ^ (a - 1) * (1 - x) ^ (b - 1) *
          (((2 * ((p : ℝ) + 1)) / a) ^ p * x ^ (-(a / 2))) *
          (((2 * ((q : ℝ) + 1)) / b) ^ q * (1 - x) ^ (-(b / 2))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp_bd hbase_nn) hq_bd (abs_nonneg _)
          (mul_nonneg hbase_nn (by positivity))
    _ = C * ((x ^ (a - 1) * x ^ (-(a / 2))) * ((1 - x) ^ (b - 1) * (1 - x) ^ (-(b / 2)))) := by
        dsimp [C]; ring
    _ = C * (x ^ (a / 2 - 1) * (1 - x) ^ (b / 2 - 1)) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add h1x0,
          show a - 1 + -(a / 2) = a / 2 - 1 by ring, show b - 1 + -(b / 2) = b / 2 - 1 by ring]

private lemma betaLogMoment_symm (p q : ℕ) (a b : ℝ) :
    betaLogMoment p q a b = betaLogMoment q p b a := by
  dsimp [betaLogMoment]
  have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun x : ℝ ↦ x ^ (b - 1) * (1 - x) ^ (a - 1) * (Real.log x) ^ q * (Real.log (1 - x)) ^ p) 1
  rw [sub_self, sub_zero] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ ?_)
  rw [sub_sub_cancel]
  ring

private lemma hasDerivAt_betaLogMoment_left (p q : ℕ) {a₀ b : ℝ} (ha₀ : 0 < a₀) (hb : 0 < b) :
    HasDerivAt (fun a : ℝ ↦ betaLogMoment p q a b) (betaLogMoment (p + 1) q a₀ b) a₀ := by
  have heq : (fun a : ℝ ↦ betaLogMoment p q a b) = fun a : ℝ ↦
      ∫ x in Ioo (0 : ℝ) 1,
        x ^ (a - 1) * (1 - x) ^ (b - 1) * (Real.log x) ^ p * (Real.log (1 - x)) ^ q := by
    ext a; rw [betaLogMoment, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  have hrhs : betaLogMoment (p + 1) q a₀ b =
      ∫ x in Ioo (0 : ℝ) 1,
        x ^ (a₀ - 1) * (1 - x) ^ (b - 1) * (Real.log x) ^ (p + 1) * (Real.log (1 - x)) ^ q := by
    rw [betaLogMoment, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [heq, hrhs]
  let s : Set ℝ := Ioo (a₀ / 2) (2 * a₀)
  have hs_nhds : s ∈ 𝓝 a₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hdom_norm :=
    (integrableOn_betaLogMoment (p + 1) q (by positivity : 0 < a₀ / 2) hb).integrable.norm
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (F := fun a x ↦ x ^ (a - 1) * (1 - x) ^ (b - 1) * (Real.log x) ^ p * (Real.log (1 - x)) ^ q)
    (F' := fun a x ↦
      x ^ (a - 1) * (1 - x) ^ (b - 1) * (Real.log x) ^ (p + 1) * (Real.log (1 - x)) ^ q)
    hs_nhds ?_ (integrableOn_betaLogMoment p q ha₀ hb).integrable
    ((continuousOn_betaLogIntegrand (p + 1) q a₀ b).aestronglyMeasurable measurableSet_Ioo)
    ?_ hdom_norm ?_).2
  · filter_upwards [hs_nhds] with a _
    exact (continuousOn_betaLogIntegrand p q a b).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx a ha
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    have hpow_le : x ^ (a - 1) ≤ x ^ (a₀ / 2 - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith [ha.1])
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx a _
    have hd_rpow : HasDerivAt (fun u : ℝ ↦ x ^ (u - 1)) (x ^ (a - 1) * Real.log x) a := by
      have hc := (Real.hasStrictDerivAt_const_rpow hx.1 (a - 1)).hasDerivAt.comp a
        ((hasDerivAt_id a).sub_const 1)
      exact hc.congr_deriv (mul_one _)
    exact (((hd_rpow.mul_const ((1 - x) ^ (b - 1))).mul_const ((Real.log x) ^ p)).mul_const
      ((Real.log (1 - x)) ^ q)).congr_deriv (by rw [pow_succ]; ring)

private lemma hasDerivAt_betaLogMoment_right (p q : ℕ) {a b₀ : ℝ} (ha : 0 < a) (hb₀ : 0 < b₀) :
    HasDerivAt (fun b : ℝ ↦ betaLogMoment p q a b) (betaLogMoment p (q + 1) a b₀) b₀ := by
  have heq : (fun b : ℝ ↦ betaLogMoment p q a b) = fun b : ℝ ↦ betaLogMoment q p b a := by
    ext b; exact betaLogMoment_symm p q a b
  rw [heq, betaLogMoment_symm p (q + 1) a b₀]
  exact hasDerivAt_betaLogMoment_left q p hb₀ ha

private lemma betaLogMoment_zero_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaLogMoment 0 0 a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have h0 : betaLogMoment 0 0 a b = ProbabilityTheory.beta a b := by
    rw [betaLogMoment, ← TauCeti.integral_rpow_mul_one_sub_rpow ha hb]
    simp only [pow_zero, mul_one]
  rw [h0, ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb,
    Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa) (by simpa),
    Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    show (a : ℂ) + (b : ℂ) = ((a + b : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
  have hcast : ((Real.Gamma a : ℂ) * (Real.Gamma b : ℂ) / (Real.Gamma (a + b) : ℂ)) =
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]

private lemma hasDerivAt_real_Gamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.Gamma (Real.Gamma x * Real.polygamma 0 x) x := by
  have hd : DifferentiableAt ℝ Real.Gamma x :=
    Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  refine hd.hasDerivAt.congr_deriv ?_
  rw [Real.polygamma_zero, Real.digamma_def, logDeriv_apply,
    mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hx).ne']

private lemma hasDerivAt_real_polygamma_of_pos (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Real.polygamma m) (Real.polygamma (m + 1) x) x := by
  have hd : DifferentiableAt ℝ (Real.polygamma m) x :=
    Real.differentiableAt_polygamma m fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Real.polygamma_succ]
  exact hd.hasDerivAt

private lemma hasDerivAt_real_polygamma_const_add (m : ℕ) {a b : ℝ} (hab : 0 < a + b) :
    HasDerivAt (fun y : ℝ ↦ Real.polygamma m (a + y)) (Real.polygamma (m + 1) (a + b)) b := by
  have hd := (hasDerivAt_real_polygamma_of_pos m hab).comp b ((hasDerivAt_id b).const_add a)
  exact hd.congr_deriv (mul_one _)

private lemma hasDerivAt_real_polygamma_add_one (m : ℕ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x : ℝ ↦ Real.polygamma m (x + 1)) (Real.polygamma (m + 1) (a + 1)) a := by
  have hd := (hasDerivAt_real_polygamma_of_pos m (by linarith : 0 < a + 1)).comp a
    ((hasDerivAt_id a).add_const 1)
  exact hd.congr_deriv (mul_one _)

private noncomputable def polygammaDiff (m : ℕ) (a b : ℝ) : ℝ :=
  Real.polygamma m b - Real.polygamma m (a + b)

private lemma hasDerivAt_polygammaDiff_right (m : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun y : ℝ ↦ polygammaDiff m a y) (polygammaDiff (m + 1) a b) b :=
  (hasDerivAt_real_polygamma_of_pos m hb).sub
    (hasDerivAt_real_polygamma_const_add m (by linarith))

private lemma hasDerivAt_polygammaDiff_left_one (m : ℕ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x : ℝ ↦ polygammaDiff m x 1) (-Real.polygamma (m + 1) (a + 1)) a :=
  ((hasDerivAt_real_polygamma_add_one m ha).const_sub (Real.polygamma m 1)).congr_deriv rfl

private lemma hasDerivAt_beta_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun y : ℝ ↦ Real.Gamma a * Real.Gamma y / Real.Gamma (a + y))
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) * polygammaDiff 0 a b) b := by
  have hd_num := (hasDerivAt_real_Gamma_of_pos hb).const_mul (Real.Gamma a)
  have hd_den : HasDerivAt (fun y : ℝ ↦ Real.Gamma (a + y))
      (Real.Gamma (a + b) * Real.polygamma 0 (a + b)) b := by
    have hc := (hasDerivAt_real_Gamma_of_pos (by linarith : 0 < a + b)).comp b
      ((hasDerivAt_id b).const_add a)
    exact hc.congr_deriv (mul_one _)
  have hden_ne : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  refine (hd_num.div hd_den hden_ne).congr_deriv ?_
  dsimp [polygammaDiff]
  field_simp [hden_ne]

private lemma betaLogMoment_zero_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaLogMoment 0 1 a b =
      (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) * polygammaDiff 0 a b := by
  have hd1 := hasDerivAt_betaLogMoment_right 0 0 ha hb
  have hd2 : HasDerivAt (fun y : ℝ ↦ betaLogMoment 0 0 a y)
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) * polygammaDiff 0 a b) b :=
    (hasDerivAt_beta_right ha hb).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hb] with y hy
      exact betaLogMoment_zero_zero ha hy)
  exact hd1.unique hd2

private lemma betaLogMoment_zero_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaLogMoment 0 2 a b =
      (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) *
        ((polygammaDiff 0 a b) ^ 2 + polygammaDiff 1 a b) := by
  have hd1 := hasDerivAt_betaLogMoment_right 0 1 ha hb
  have hd_rhs : HasDerivAt
      (fun y : ℝ ↦ (Real.Gamma a * Real.Gamma y / Real.Gamma (a + y)) * polygammaDiff 0 a y)
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) *
        ((polygammaDiff 0 a b) ^ 2 + polygammaDiff 1 a b)) b :=
    ((hasDerivAt_beta_right ha hb).mul (hasDerivAt_polygammaDiff_right 0 ha hb)).congr_deriv
      (by ring)
  have hd2 : HasDerivAt (fun y : ℝ ↦ betaLogMoment 0 1 a y)
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) *
        ((polygammaDiff 0 a b) ^ 2 + polygammaDiff 1 a b)) b :=
    hd_rhs.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hb] with y hy
      exact betaLogMoment_zero_one ha hy)
  exact hd1.unique hd2

private lemma betaLogMoment_zero_three {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaLogMoment 0 3 a b =
      (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) *
        ((polygammaDiff 0 a b) ^ 3 + 3 * polygammaDiff 0 a b * polygammaDiff 1 a b +
          polygammaDiff 2 a b) := by
  have hd1 := hasDerivAt_betaLogMoment_right 0 2 ha hb
  have hd_inner : HasDerivAt (fun y : ℝ ↦ (polygammaDiff 0 a y) ^ 2 + polygammaDiff 1 a y)
      (2 * polygammaDiff 0 a b * polygammaDiff 1 a b + polygammaDiff 2 a b) b :=
    (((hasDerivAt_polygammaDiff_right 0 ha hb).pow 2).add
      (hasDerivAt_polygammaDiff_right 1 ha hb)).congr_deriv (by push_cast; ring)
  have hd_rhs : HasDerivAt
      (fun y : ℝ ↦ (Real.Gamma a * Real.Gamma y / Real.Gamma (a + y)) *
        ((polygammaDiff 0 a y) ^ 2 + polygammaDiff 1 a y))
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) *
        ((polygammaDiff 0 a b) ^ 3 + 3 * polygammaDiff 0 a b * polygammaDiff 1 a b +
          polygammaDiff 2 a b)) b :=
    ((hasDerivAt_beta_right ha hb).mul hd_inner).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun y : ℝ ↦ betaLogMoment 0 2 a y)
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) *
        ((polygammaDiff 0 a b) ^ 3 + 3 * polygammaDiff 0 a b * polygammaDiff 1 a b +
          polygammaDiff 2 a b)) b :=
    hd_rhs.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hb] with y hy
      exact betaLogMoment_zero_two ha hy)
  exact hd1.unique hd2

private lemma gamma_ratio_one_right {a : ℝ} (ha : 0 < a) :
    Real.Gamma a * Real.Gamma 1 / Real.Gamma (a + 1) = 1 / a := by
  rw [← betaLogMoment_zero_zero ha zero_lt_one, betaLogMoment]
  simp only [pow_zero, mul_one, sub_self, Real.rpow_zero]
  have h := TauCeti.integral_rpow_mul_one_sub_rpow ha zero_lt_one
  simp only [sub_self, Real.rpow_zero, mul_one] at h
  rw [h, ProbabilityTheory.beta_one_right ha]

private lemma betaLogMoment_one_one_at_one {a : ℝ} (ha : 0 < a) :
    betaLogMoment 1 1 a 1 =
      -polygammaDiff 0 a 1 / a ^ 2 - Real.polygamma 1 (a + 1) / a := by
  have hd1 := hasDerivAt_betaLogMoment_left 0 1 ha zero_lt_one
  have hd_quot : HasDerivAt (fun x : ℝ ↦ polygammaDiff 0 x 1 / x)
      (-polygammaDiff 0 a 1 / a ^ 2 - Real.polygamma 1 (a + 1) / a) a :=
    ((hasDerivAt_polygammaDiff_left_one 0 ha).div (hasDerivAt_id a) ha.ne').congr_deriv
      (by dsimp only [id_eq]; field_simp [ha.ne']; ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ betaLogMoment 0 1 x 1)
      (-polygammaDiff 0 a 1 / a ^ 2 - Real.polygamma 1 (a + 1) / a) a :=
    hd_quot.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ha] with x hx
      rw [betaLogMoment_zero_one hx zero_lt_one, gamma_ratio_one_right hx, one_div_mul_eq_div])
  exact hd1.unique hd2

private lemma betaLogMoment_two_one_at_one {a : ℝ} (ha : 0 < a) :
    betaLogMoment 2 1 a 1 =
      2 * polygammaDiff 0 a 1 / a ^ 3 + 2 * Real.polygamma 1 (a + 1) / a ^ 2 -
        Real.polygamma 2 (a + 1) / a := by
  have hd1 := hasDerivAt_betaLogMoment_left 1 1 ha zero_lt_one
  have hd_u : HasDerivAt (fun x : ℝ ↦ -polygammaDiff 0 x 1) (Real.polygamma 1 (a + 1)) a :=
    ((hasDerivAt_polygammaDiff_left_one 0 ha).neg).congr_deriv (neg_neg _)
  have hd_term1 := hd_u.div (hasDerivAt_pow 2 a) (pow_ne_zero 2 ha.ne')
  have hd_term2 := (hasDerivAt_real_polygamma_add_one 1 ha).div (hasDerivAt_id a) ha.ne'
  have hd_rhs : HasDerivAt
      (fun x : ℝ ↦ -polygammaDiff 0 x 1 / x ^ 2 - Real.polygamma 1 (x + 1) / x)
      (2 * polygammaDiff 0 a 1 / a ^ 3 + 2 * Real.polygamma 1 (a + 1) / a ^ 2 -
        Real.polygamma 2 (a + 1) / a) a :=
    (hd_term1.sub hd_term2).congr_deriv (by
      dsimp only [id_eq]; push_cast; field_simp [ha.ne']; ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ betaLogMoment 1 1 x 1)
      (2 * polygammaDiff 0 a 1 / a ^ 3 + 2 * Real.polygamma 1 (a + 1) / a ^ 2 -
        Real.polygamma 2 (a + 1) / a) a :=
    hd_rhs.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ha] with x hx
      exact betaLogMoment_one_one_at_one hx)
  exact hd1.unique hd2

private lemma betaLogMoment_one_two_at_one {a : ℝ} (ha : 0 < a) :
    betaLogMoment 1 2 a 1 =
      -((polygammaDiff 0 a 1) ^ 2 + polygammaDiff 1 a 1) / a ^ 2 -
        (2 * polygammaDiff 0 a 1 * Real.polygamma 1 (a + 1) + Real.polygamma 2 (a + 1)) / a := by
  have hd1 := hasDerivAt_betaLogMoment_left 0 2 ha zero_lt_one
  have hd_num : HasDerivAt (fun x : ℝ ↦ (polygammaDiff 0 x 1) ^ 2 + polygammaDiff 1 x 1)
      (-2 * polygammaDiff 0 a 1 * Real.polygamma 1 (a + 1) - Real.polygamma 2 (a + 1)) a :=
    (((hasDerivAt_polygammaDiff_left_one 0 ha).pow 2).add
      (hasDerivAt_polygammaDiff_left_one 1 ha)).congr_deriv (by push_cast; ring)
  have hd_quot : HasDerivAt (fun x : ℝ ↦ ((polygammaDiff 0 x 1) ^ 2 + polygammaDiff 1 x 1) / x)
      (-((polygammaDiff 0 a 1) ^ 2 + polygammaDiff 1 a 1) / a ^ 2 -
        (2 * polygammaDiff 0 a 1 * Real.polygamma 1 (a + 1) + Real.polygamma 2 (a + 1)) / a) a :=
    (hd_num.div (hasDerivAt_id a) ha.ne').congr_deriv (by
      dsimp only [id_eq]; field_simp [ha.ne']; ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ betaLogMoment 0 2 x 1)
      (-((polygammaDiff 0 a 1) ^ 2 + polygammaDiff 1 a 1) / a ^ 2 -
        (2 * polygammaDiff 0 a 1 * Real.polygamma 1 (a + 1) + Real.polygamma 2 (a + 1)) / a) a :=
    hd_quot.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ha] with x hx
      rw [betaLogMoment_zero_two hx zero_lt_one, gamma_ratio_one_right hx, one_div_mul_eq_div])
  exact hd1.unique hd2

private lemma polygammaDiff_zero_nat (k : ℕ) :
    polygammaDiff 0 (k : ℝ) 1 = -(harmonic k : ℝ) := by
  dsimp [polygammaDiff]
  rw [Real.polygamma_zero, Real.polygamma_zero, Real.digamma_one]
  have hc := Complex.digamma_nat_add_one k
  rw [show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.digamma_ofReal] at hc
  have hcast : ((harmonic k : ℂ) - (Real.eulerMascheroniConstant : ℂ)) =
      (((harmonic k : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast] at hc
  linarith [Complex.ofReal_injective hc]

private lemma real_polygamma_one_nat_add_one (k : ℕ) :
    Real.polygamma 1 ((k : ℝ) + 1) = (riemannZeta 2).re - Harmonic.genHarmonic k 2 := by
  have h := real_polygamma_nat_add_one (by norm_num : 1 ≤ 1) k
  norm_num at h
  exact h

private lemma real_polygamma_two_nat_add_one (k : ℕ) :
    Real.polygamma 2 ((k : ℝ) + 1) = -2 * ((riemannZeta 3).re - Harmonic.genHarmonic k 3) := by
  have h := real_polygamma_nat_add_one (by norm_num : 1 ≤ 2) k
  norm_num [Nat.factorial] at h
  linarith

private lemma polygammaDiff_one_nat (k : ℕ) :
    polygammaDiff 1 (k : ℝ) 1 = Harmonic.genHarmonic k 2 := by
  dsimp [polygammaDiff]
  have h0 := real_polygamma_one_nat_add_one 0
  simp only [Nat.cast_zero, zero_add, Harmonic.genHarmonic_zero_left, sub_zero] at h0
  rw [h0, real_polygamma_one_nat_add_one k]; ring

private lemma polygammaDiff_two_nat (k : ℕ) :
    polygammaDiff 2 (k : ℝ) 1 = -2 * Harmonic.genHarmonic k 3 := by
  dsimp [polygammaDiff]
  have h0 := real_polygamma_two_nat_add_one 0
  simp only [Nat.cast_zero, zero_add, Harmonic.genHarmonic_zero_left, sub_zero] at h0
  rw [h0, real_polygamma_two_nat_add_one k]; ring

private lemma intervalIntegrable_pow_mul_log_mul_log_one_sub {k : ℕ} (hk : 1 ≤ k) (p q : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ (k - 1) * (Real.log x) ^ p * (Real.log (1 - x)) ^ q)
      volume (0 : ℝ) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_sub : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]
  refine IntegrableOn.congr_fun (integrableOn_betaLogMoment p q hk_pos zero_lt_one)
    (fun x _ ↦ ?_) measurableSet_Ioo
  rw [sub_self, Real.rpow_zero, mul_one, hk_sub, Real.rpow_natCast]

private lemma integral_pow_mul_log_mul_log_one_sub_eq_betaLogMoment {k : ℕ} (hk : 1 ≤ k)
    (p q : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ (k - 1) * (Real.log x) ^ p * (Real.log (1 - x)) ^ q) =
      betaLogMoment p q (k : ℝ) 1 := by
  have hk_sub : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [betaLogMoment, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [sub_self, Real.rpow_zero, mul_one, hk_sub, Real.rpow_natCast]

/-- Interval integrability of $x^{k-1} \ln(1 - x)$ on $[0, 1]$ for $k \ge 1$. -/
theorem intervalIntegrable_lemma2_i {k : ℕ} (hk : 1 ≤ k) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (k - 1) * Real.log (1 - x)) volume (0 : ℝ) 1 := by
  simpa using intervalIntegrable_pow_mul_log_mul_log_one_sub hk 0 1

/-- Evaluation of $\int_0^1 x^{k-1} \ln(1 - x)\,dx = -\frac{H_k}{k}$ for $k \ge 1$. -/
theorem lemma2_i {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, x ^ (k - 1) * Real.log (1 - x) = -(harmonic k : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq := integral_pow_mul_log_mul_log_one_sub_eq_betaLogMoment hk 0 1
  simp only [pow_zero, mul_one, pow_one] at heq
  rw [heq, betaLogMoment_zero_one hk_pos zero_lt_one, gamma_ratio_one_right hk_pos,
    polygammaDiff_zero_nat]
  ring

/-- Interval integrability of $x^{k-1} \ln^2(x) \ln(1 - x)$ on $[0, 1]$ for $k \ge 1$. -/
theorem intervalIntegrable_lemma2_ii {k : ℕ} (hk : 1 ≤ k) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (k - 1) * (Real.log x) ^ 2 * Real.log (1 - x))
      volume (0 : ℝ) 1 := by
  simpa using intervalIntegrable_pow_mul_log_mul_log_one_sub hk 2 1

/-- Evaluation of $\int_0^1 x^{k-1} \ln^2(x) \ln(1 - x)\,dx$ in terms of harmonic numbers and
$\zeta(2), \zeta(3)$ for $k \ge 1$. -/
theorem lemma2_ii {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, x ^ (k - 1) * (Real.log x) ^ 2 * Real.log (1 - x) =
      -2 * (harmonic k : ℝ) / (k : ℝ) ^ 3 - 2 * Harmonic.genHarmonic k 2 / (k : ℝ) ^ 2 -
        2 * Harmonic.genHarmonic k 3 / (k : ℝ) + 2 * (riemannZeta 2).re * (1 / (k : ℝ) ^ 2) +
        2 * (riemannZeta 3).re * (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq := integral_pow_mul_log_mul_log_one_sub_eq_betaLogMoment hk 2 1
  simp only [pow_one] at heq
  rw [heq, betaLogMoment_two_one_at_one hk_pos, polygammaDiff_zero_nat,
    real_polygamma_one_nat_add_one, real_polygamma_two_nat_add_one]
  ring

/-- Interval integrability of $x^{k-1} \ln^2(1 - x)$ on $[0, 1]$ for $k \ge 1$. -/
theorem intervalIntegrable_lemma2_iii {k : ℕ} (hk : 1 ≤ k) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (k - 1) * (Real.log (1 - x)) ^ 2) volume (0 : ℝ) 1 := by
  simpa using intervalIntegrable_pow_mul_log_mul_log_one_sub hk 0 2

/-- Evaluation of $\int_0^1 x^{k-1} \ln^2(1 - x)\,dx = \frac{H_k^2 + H_k^{(2)}}{k}$ for
$k \ge 1$. -/
theorem lemma2_iii {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, x ^ (k - 1) * (Real.log (1 - x)) ^ 2 =
      ((harmonic k : ℝ) ^ 2 + Harmonic.genHarmonic k 2) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq := integral_pow_mul_log_mul_log_one_sub_eq_betaLogMoment hk 0 2
  simp only [pow_zero, mul_one] at heq
  rw [heq, betaLogMoment_zero_two hk_pos zero_lt_one, gamma_ratio_one_right hk_pos,
    polygammaDiff_zero_nat, polygammaDiff_one_nat]
  ring

/-- Interval integrability of $x^{k-1} \ln(x) \ln^2(1 - x)$ on $[0, 1]$ for $k \ge 1$. -/
theorem intervalIntegrable_lemma2_iv {k : ℕ} (hk : 1 ≤ k) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (k - 1) * Real.log x * (Real.log (1 - x)) ^ 2)
      volume (0 : ℝ) 1 := by
  simpa using intervalIntegrable_pow_mul_log_mul_log_one_sub hk 1 2

/-- Evaluation of $\int_0^1 x^{k-1} \ln(x) \ln^2(1 - x)\,dx$ in terms of harmonic numbers and
$\zeta(2), \zeta(3)$ for $k \ge 1$. -/
theorem lemma2_iv {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, x ^ (k - 1) * Real.log x * (Real.log (1 - x)) ^ 2 =
      -(harmonic k : ℝ) ^ 2 / (k : ℝ) ^ 2 - Harmonic.genHarmonic k 2 / (k : ℝ) ^ 2 -
        2 * Harmonic.genHarmonic k 3 / (k : ℝ) -
        2 * ((harmonic k : ℝ) * Harmonic.genHarmonic k 2) / (k : ℝ) +
        2 * (riemannZeta 2).re * ((harmonic k : ℝ) / (k : ℝ)) +
        2 * (riemannZeta 3).re * (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq := integral_pow_mul_log_mul_log_one_sub_eq_betaLogMoment hk 1 2
  simp only [pow_one] at heq
  rw [heq, betaLogMoment_one_two_at_one hk_pos, polygammaDiff_zero_nat, polygammaDiff_one_nat,
    real_polygamma_one_nat_add_one, real_polygamma_two_nat_add_one]
  ring

/-- Interval integrability of $x^{k-1} \ln^3(1 - x)$ on $[0, 1]$ for $k \ge 1$. -/
theorem intervalIntegrable_lemma2_v {k : ℕ} (hk : 1 ≤ k) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ (k - 1) * (Real.log (1 - x)) ^ 3) volume (0 : ℝ) 1 := by
  simpa using intervalIntegrable_pow_mul_log_mul_log_one_sub hk 0 3

/-- Evaluation of
$\int_0^1 x^{k-1} \ln^3(1 - x)\,dx = -\frac{H_k^3 + 3 H_k H_k^{(2)} + 2 H_k^{(3)}}{k}$ for
$k \ge 1$. -/
theorem lemma2_v {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, x ^ (k - 1) * (Real.log (1 - x)) ^ 3 =
      -((harmonic k : ℝ) ^ 3 + 3 * (harmonic k : ℝ) * Harmonic.genHarmonic k 2 +
          2 * Harmonic.genHarmonic k 3) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq := integral_pow_mul_log_mul_log_one_sub_eq_betaLogMoment hk 0 3
  simp only [pow_zero, mul_one] at heq
  rw [heq, betaLogMoment_zero_three hk_pos zero_lt_one, gamma_ratio_one_right hk_pos,
    polygammaDiff_zero_nat, polygammaDiff_one_nat, polygammaDiff_two_nat]
  ring

end Papers.arxiv_2510_15008

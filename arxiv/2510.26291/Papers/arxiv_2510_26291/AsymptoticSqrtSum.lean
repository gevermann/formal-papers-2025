module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Chamberland, Karl Dilcher, "An
   alternating sum of the floor function of square roots", arXiv:2510.26291,
   https://arxiv.org/abs/2510.26291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2510_26291.PairingAndEulerMaclaurin

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Asymptotic Expansion of the Unfloored Alternating Square-Root Sum

This module completes the analytic asymptotic derivation under standard Lean axioms of display
`(1.3)` from Marc Chamberland and Karl Dilcher, *"An alternating sum of the floor function of
square roots"* (`arXiv:2510.26291`, `https://arxiv.org/abs/2510.26291`), building on
`Papers.arxiv_2510_26291.PairingAndEulerMaclaurin`. It evaluates the secondary Euler–Maclaurin
series, provides a divergence counterexample for the typographical factor printed in `(4.8)`, and
proves the uniform $O(1/n)$ asymptotic expansion:
$$\sum_{j=1}^n (-1)^{j+1}\sqrt{jn} = \frac{n}{2} + C\sqrt{n} + \frac{1}{8} + O(n^{-1})
  \quad (n \text{ odd}).$$

## Main declarations

- `Papers.arxiv_2510_26291.secondZetaTermSeries`,
  `Papers.arxiv_2510_26291.summable_secondZetaTermSeries`,
  `Papers.arxiv_2510_26291.isBigO_secondZetaTermSeries`: convergence and asymptotic evaluation
  $-\frac{1}{2}\sqrt{n} + \frac{1}{4\sqrt{n}} - \frac{1}{8\sqrt{n}} + O(n^{-3/2})$ of the
  integral Euler–Maclaurin series `(4.7)`.
- `Papers.arxiv_2510_26291.not_summable_literal_thirdZetaTerm`,
  `Papers.arxiv_2510_26291.not_summable_literal_thirdZetaTerm_three`: divergence proof for the
  literal factor $(1/(2n))^{1/2 - k}$ printed in `(4.8)`.
- `Papers.arxiv_2510_26291.thirdZetaTermSeries`,
  `Papers.arxiv_2510_26291.summable_thirdZetaTermSeries`,
  `Papers.arxiv_2510_26291.isBigO_thirdZetaTermSeries`: convergence and asymptotic evaluation
  $-\frac{1}{4\sqrt{n}} + O(n^{-3/2})$ of the repaired endpoint series from `(4.8)`.
- `Papers.arxiv_2510_26291.isBigO_paired_inner_sum_odd`,
  `Papers.arxiv_2510_26291.exists_abs_alternatingSqrtSum_sub_le`,
  `Papers.arxiv_2510_26291.isBigO_alternatingSqrtSum_odd`,
  `Papers.arxiv_2510_26291.isBigO_alternatingSqrtSum_two_mul_add_one`: quantitative and
  asymptotic $O(1/n)$ expansion `(1.3)` of `alternatingSqrtSum n` over odd integers.

## Source correspondence

- `alternating9.tex`:
  - Section 3, display `(4.7)`: `secondZetaTermSeries`, `summable_secondZetaTermSeries`,
    `isBigO_secondZetaTermSeries`.
  - Section 3, display `(4.8)`: `not_summable_literal_thirdZetaTerm`,
    `not_summable_literal_thirdZetaTerm_three`, `thirdZetaTermSeries`,
    `summable_thirdZetaTermSeries`, `isBigO_thirdZetaTermSeries`.
  - Section 3 conclusion and Section 1, display `(1.3)`: `isBigO_paired_inner_sum_odd`,
    `exists_abs_alternatingSqrtSum_sub_le`, `isBigO_alternatingSqrtSum_odd`,
    `isBigO_alternatingSqrtSum_two_mul_add_one`.

## Formalization Notes

In display `(4.8)` of `arXiv:2510.26291`, the printed factor $(1 / (2n))^{1/2 - k}$ is a
typographical slip for $((n - 1) / 2)^{1/2 - k}$ arising when substituting $N = (n - 1) / 2$ and
$s = k - 1/2$ into the term $1 / (2 N^s)$ of `(4.6)` (note that the right-hand side of `(4.8)`
already evaluates the $k = 1$ summand correctly using $\sqrt{n - 1}$). With $(1 / (2n))^{1/2 - k}$
read literally, the series diverges for every integer $n \ge 3$
(`not_summable_literal_thirdZetaTerm`, `not_summable_literal_thirdZetaTerm_three`); replacing this
factor by $((n - 1) / 2)^{1/2 - k}$ yields a convergent series with asymptotic
$-\frac{1}{4\sqrt{n}} + O(n^{-3/2})$ (`thirdZetaTermSeries`, `isBigO_thirdZetaTermSeries`),
matching the right-hand side of `(4.8)`.
-/

public section

namespace Papers.arxiv_2510_26291

open Filter Finset Asymptotics
open scoped Topology

/-! ### Section 4: Secondary Series, Typographical Divergence Witness, and Main Estimate -/

/-- The infinite series contribution from the integral term $\frac{N^{1-s}}{1-s}$ of the
Euler–Maclaurin formula with $N = (n - 1) / 2$ and $s = k - 1 / 2$:
$$\sqrt{2}\sum_{k=1}^{\infty} \frac{(-1)^k}{(2k-1)8^k}\binom{2k}{k}
  \frac{((n-1)/2)^{3/2 - k}}{3/2 - k}.$$ -/
noncomputable def secondZetaTermSeries (n : ℕ) : ℝ :=
  √2 * ∑' k : {k : ℕ // 1 ≤ k},
    (-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
      (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
      ((((n : ℝ) - 1) / 2) ^ ((3 / 2 : ℝ) - (k : ℝ)) / ((3 / 2 : ℝ) - (k : ℝ)))

/-- Unfolding identity for `secondZetaTermSeries`. -/
theorem secondZetaTermSeries_def (n : ℕ) :
    secondZetaTermSeries n =
      √2 * ∑' k : {k : ℕ // 1 ≤ k},
        (-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
          (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
          ((((n : ℝ) - 1) / 2) ^ ((3 / 2 : ℝ) - (k : ℝ)) / ((3 / 2 : ℝ) - (k : ℝ))) := by
  rfl

/-- For every integer $n \ge 3$, the series defining `secondZetaTermSeries n` is absolutely
summable. -/
theorem summable_secondZetaTermSeries {n : ℕ} (hn : 3 ≤ n) :
    Summable (fun k : {k : ℕ // 1 ≤ k} ↦
      (-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
        (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
        ((((n : ℝ) - 1) / 2) ^ ((3 / 2 : ℝ) - (k : ℝ)) / ((3 / 2 : ℝ) - (k : ℝ)))) := by
  set u : ℝ := ((n : ℝ) - 1) / 2
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hu1 : 1 ≤ u := by dsimp [u]; linarith
  have hu_pos : 0 < u := by linarith
  set C : ℝ := 2 * u ^ (1 / 2 : ℝ)
  have hgeom : Summable (fun k : {k : ℕ // 1 ≤ k} ↦ C * (1 / 2 : ℝ) ^ (k : ℕ)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C).subtype _
  refine .of_norm_bounded hgeom fun k ↦ ?_
  have hk1 : 1 ≤ (k : ℕ) := k.2
  have hk_real : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
  have hk_denom : 0 < (2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ) :=
    mul_pos (by linarith) (by positivity)
  have hfac_le : |u ^ ((3 / 2 : ℝ) - (k : ℝ)) / ((3 / 2 : ℝ) - (k : ℝ))| ≤ C := by
    have hpow_le : u ^ ((3 / 2 : ℝ) - (k : ℝ)) ≤ u ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have hden_ge : (1 / 2 : ℝ) ≤ |(3 / 2 : ℝ) - (k : ℝ)| := by
      rcases eq_or_lt_of_le hk1 with h1 | hk2
      · have h1' : (k : ℝ) = 1 := by exact_mod_cast h1.symm
        rw [h1']; norm_num
      · have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        rw [abs_of_neg (by linarith)]; linarith
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    exact (div_le_div₀ (by positivity) hpow_le (by norm_num) hden_ge).trans_eq (by dsimp [C]; ring)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos hk_denom, abs_of_nonneg (Nat.cast_nonneg _), one_div, inv_mul_eq_div]
  have hC : 0 ≤ C := by positivity
  calc
    (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
        |u ^ ((3 / 2 : ℝ) - (k : ℝ)) / ((3 / 2 : ℝ) - (k : ℝ))|
        ≤ (1 / 2 : ℝ) ^ (k : ℕ) * C := by gcongr; exact binomial_div_eight_pow_le hk1
    _ = C * (1 / 2 : ℝ) ^ (k : ℕ) := mul_comm _ _

private lemma abs_secondZetaTermSeries_sub_sqrt_sub_one_le {n : ℕ} (hn : 3 ≤ n) :
    |secondZetaTermSeries n - (-(1 / 2 : ℝ) * √((n : ℝ) - 1) - 1 / (8 * √((n : ℝ) - 1)))| ≤
      4 / ((n : ℝ) - 1) ^ (3 / 2 : ℝ) := by
  let g : ℕ → ℝ := fun k ↦
    √2 * ((-1 : ℝ) ^ k / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k) * (Nat.choose (2 * k) k : ℝ) *
      ((((n : ℝ) - 1) / 2) ^ ((3 / 2 : ℝ) - (k : ℝ)) / ((3 / 2 : ℝ) - (k : ℝ))))
  have hg_sum : Summable (fun j : ℕ ↦ g (j + 1)) :=
    (summable_subtype_ge_one_iff_succ g).mp ((summable_secondZetaTermSeries hn).mul_left √2)
  have htsum_eq : secondZetaTermSeries n = ∑' j : ℕ, g (j + 1) := by
    rw [secondZetaTermSeries_def, ← tsum_mul_left, tsum_subtype_ge_one_eq_tsum_succ g]
  have hsplit := hg_sum.sum_add_tsum_nat_add 2
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hu_pos : 0 < ((n : ℝ) - 1) / 2 := by linarith
  have hsq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hg1 : g 1 = -(1 / 2 : ℝ) * √((n : ℝ) - 1) := by
    dsimp [g]; norm_num
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div hn1_pos.le]
    field_simp [(by positivity : √(2 : ℝ) ≠ 0)]; ring
  have hg2 : g 2 = -1 / (8 * √((n : ℝ) - 1)) := by
    dsimp [g]
    have hc42 : (Nat.choose (2 * 2) 2 : ℝ) = 6 := by norm_cast
    rw [hc42]
    norm_num
    have hr : (((n : ℝ) - 1) / 2) ^ (-(1 / 2 : ℝ)) = √2 / √((n : ℝ) - 1) := by
      rw [Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_div hn1_pos.le, inv_div]
    rw [hr]
    field_simp [(by positivity : √((n : ℝ) - 1) ≠ 0)]
    linear_combination -16 * hsq2
  have hsum2 : (∑ i ∈ Finset.range 2, g (i + 1)) =
      -(1 / 2 : ℝ) * √((n : ℝ) - 1) - 1 / (8 * √((n : ℝ) - 1)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hg1, hg2]; ring
  rw [htsum_eq, ← hsplit, hsum2, add_sub_cancel_left]
  set u : ℝ := ((n : ℝ) - 1) / 2
  have hu1 : 1 ≤ u := by dsimp [u]; linarith
  have htail_sum : Summable (fun j : ℕ ↦ ‖g (j + 2 + 1)‖) :=
    (hg_sum.comp_injective (add_left_injective 2)).norm
  have hgeom : Summable (fun j : ℕ ↦ (u ^ (-(3 / 2 : ℝ)) / 8) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hbound : ∀ j : ℕ, ‖g (j + 2 + 1)‖ ≤ (u ^ (-(3 / 2 : ℝ)) / 8) * (1 / 2 : ℝ) ^ j := by
    intro j
    set k : ℕ := j + 3
    have hk1 : 1 ≤ k := by omega
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
    have h2k_pos : 0 < 2 * (k : ℝ) - 1 := by linarith
    have hk_denom : 0 < (2 * (k : ℝ) - 1) * (8 : ℝ) ^ k := mul_pos h2k_pos (by positivity)
    rw [Real.norm_eq_abs]
    change |g k| ≤ _
    dsimp [g]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √2), abs_mul, abs_mul, abs_div,
      abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hk_denom,
      abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    have hpow_le : u ^ ((3 / 2 : ℝ) - (k : ℝ)) ≤ u ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have hden3 : (3 / 2 : ℝ) ≤ |(3 / 2 : ℝ) - (k : ℝ)| := by
      rw [abs_of_neg (by linarith)]; linarith
    have hbin := binomial_div_eight_pow_le hk1
    have hbin_nonneg : 0 ≤ (Nat.choose (2 * k) k : ℝ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k) := by
      positivity
    have hsqrt2 : √(2 : ℝ) ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hpow2 : (1 / 2 : ℝ) ^ k = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ j := by dsimp [k]; rw [pow_add]; ring
    calc
      √2 * (1 / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k) * (Nat.choose (2 * k) k : ℝ) *
          (u ^ ((3 / 2 : ℝ) - (k : ℝ)) / |(3 / 2 : ℝ) - (k : ℝ)|))
          = √2 * ((Nat.choose (2 * k) k : ℝ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k)) *
              (u ^ ((3 / 2 : ℝ) - (k : ℝ)) / |(3 / 2 : ℝ) - (k : ℝ)|) := by ring
      _ ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * (u ^ (-(3 / 2 : ℝ)) / (3 / 2 : ℝ)) := by gcongr
      _ = (u ^ (-(3 / 2 : ℝ)) / 8) * (1 / 2 : ℝ) ^ j := by rw [hpow2]; ring
  have hnorm_tsum : ‖∑' j : ℕ, g (j + 2 + 1)‖ ≤
      ∑' j : ℕ, (u ^ (-(3 / 2 : ℝ)) / 8) * (1 / 2 : ℝ) ^ j :=
    (norm_tsum_le_tsum_norm htail_sum).trans (hasSum_le hbound htail_sum.hasSum hgeom.hasSum)
  have hgeom_val : (∑' j : ℕ, (u ^ (-(3 / 2 : ℝ)) / 8) * (1 / 2 : ℝ) ^ j) =
      u ^ (-(3 / 2 : ℝ)) / 4 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  rw [hgeom_val,
    show u ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) / ((n : ℝ) - 1) ^ (3 / 2 : ℝ) by
      dsimp [u]; rw [Real.rpow_neg hu_pos.le, Real.div_rpow hn1_pos.le zero_le_two, inv_div]]
    at hnorm_tsum
  have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    have h2 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) one_le_two
      (by norm_num : (3 / 2 : ℝ) ≤ 2)
    norm_num at h2; exact h2
  rw [← Real.norm_eq_abs]
  exact hnorm_tsum.trans (by
    calc
      (2 : ℝ) ^ (3 / 2 : ℝ) / ((n : ℝ) - 1) ^ (3 / 2 : ℝ) / 4
          = ((2 : ℝ) ^ (3 / 2 : ℝ) / 4) / ((n : ℝ) - 1) ^ (3 / 2 : ℝ) := by ring
      _ ≤ 4 / ((n : ℝ) - 1) ^ (3 / 2 : ℝ) := by gcongr; linarith)

private lemma abs_sqrt_sub_one_approx {x : ℝ} (hx : 2 ≤ x) :
    |√(x - 1) - √x * (1 - 1 / (2 * x))| ≤ 1 / x ^ (3 / 2 : ℝ) ∧
      |1 / √(x - 1) - 1 / √x| ≤ 2 / x ^ (3 / 2 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have hx1_ge : x / 2 ≤ x - 1 := by linarith
  have hsqrt_x : 0 < √x := Real.sqrt_pos.mpr hx_pos
  have hsqrt_x1 : 0 < √(x - 1) := Real.sqrt_pos.mpr hx1_pos
  have hsq_x : √x ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hsq_x1 : √(x - 1) ^ 2 = x - 1 := Real.sq_sqrt hx1_pos.le
  have hxrpow : x ^ (3 / 2 : ℝ) = x * √x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  constructor
  · have h12 : 1 / 2 ≤ 1 - 1 / (2 * x) := by
      have : 1 / (2 * x) ≤ 1 / 4 := by gcongr; linarith
      linarith
    have hsum_pos : 0 < √(x - 1) + √x * (1 - 1 / (2 * x)) := by nlinarith
    have hdiff_sq :
        (√(x - 1) - √x * (1 - 1 / (2 * x))) * (√(x - 1) + √x * (1 - 1 / (2 * x))) =
          -1 / (4 * x) := by
      calc
        (√(x - 1) - √x * (1 - 1 / (2 * x))) * (√(x - 1) + √x * (1 - 1 / (2 * x)))
            = √(x - 1) ^ 2 - √x ^ 2 * (1 - 1 / (2 * x)) ^ 2 := by ring
        _ = (x - 1) - x * (1 - 1 / (2 * x)) ^ 2 := by rw [hsq_x1, hsq_x]
        _ = -1 / (4 * x) := by field_simp [hx_pos.ne']; ring
    rw [show √(x - 1) - √x * (1 - 1 / (2 * x)) =
        (-1 / (4 * x)) / (√(x - 1) + √x * (1 - 1 / (2 * x))) by
          rw [eq_div_iff hsum_pos.ne', hdiff_sq],
      abs_div, abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < 4 * x),
      abs_of_pos hsum_pos, hxrpow]
    calc
      1 / (4 * x) / (√(x - 1) + √x * (1 - 1 / (2 * x)))
          ≤ 1 / (4 * x) / ((1 / 2 : ℝ) * √x) :=
        div_le_div₀ (by positivity) le_rfl (by positivity) (by nlinarith)
      _ = (1 / 2 : ℝ) / (x * √x) := by field_simp [hx_pos.ne', hsqrt_x.ne']; ring
      _ ≤ 1 / (x * √x) := by gcongr; norm_num
  · have hdiff : 1 / √(x - 1) - 1 / √x = 1 / (√(x - 1) * √x * (√x + √(x - 1))) := by
      field_simp [hsqrt_x1.ne', hsqrt_x.ne', (by positivity : √x + √(x - 1) ≠ 0)]
      nlinarith [hsq_x, hsq_x1]
    have hge_half : √x / 2 ≤ √(x - 1) := by
      have hs2 : √(2 : ℝ) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
      exact (div_le_div_of_nonneg_left hsqrt_x.le (by positivity) hs2).trans
        ((Real.sqrt_div hx_pos.le 2).symm.trans_le (Real.sqrt_le_sqrt hx1_ge))
    have hprod_ge : x * √x / 2 ≤ √(x - 1) * √x * (√x + √(x - 1)) := by
      have h1 : √x ≤ √x + √(x - 1) := le_add_of_nonneg_right hsqrt_x1.le
      calc
        x * √x / 2 = √x ^ 2 * √x / 2 := by rw [hsq_x]
        _ = (√x / 2) * √x * √x := by ring
        _ ≤ √(x - 1) * √x * (√x + √(x - 1)) := by gcongr
    rw [hdiff, abs_of_pos (by positivity), hxrpow]
    exact (one_div_le_one_div_of_le (by positivity) hprod_ge).trans_eq (by ring)

private lemma rpow_three_halves_sub_one_ge {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) ^ (3 / 2 : ℝ) / 3 ≤ ((n : ℝ) - 1) ^ (3 / 2 : ℝ) := by
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hr : ((n : ℝ) / 2) ^ (3 / 2 : ℝ) ≤ ((n : ℝ) - 1) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hs2 : √(2 : ℝ) ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  rw [Real.div_rpow hn_pos.le zero_le_two] at hr
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) h2_32).trans hr

/-- Asymptotic expansion of `secondZetaTermSeries n`:
$$\mathrm{secondZetaTermSeries}(n) = -\frac{1}{2}\sqrt{n} + \frac{1}{4\sqrt{n}} -
  \frac{1}{8\sqrt{n}} + O(n^{-3/2}).$$ -/
theorem isBigO_secondZetaTermSeries :
    (fun n : ℕ ↦
      secondZetaTermSeries n -
        (-(1 / 2 : ℝ) * √(n : ℝ) + 1 / (4 * √(n : ℝ)) - 1 / (8 * √(n : ℝ))))
      =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine Asymptotics.isBigO_iff.mpr ⟨16, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hb1 := abs_secondZetaTermSeries_sub_sqrt_sub_one_le hn
  obtain ⟨ha1, ha2⟩ := abs_sqrt_sub_one_approx (x := (n : ℝ)) (by linarith)
  have hlin : -(1 / 2 : ℝ) * (√(n : ℝ) * (1 - 1 / (2 * (n : ℝ)))) - 1 / (8 * √(n : ℝ)) =
      -(1 / 2 : ℝ) * √(n : ℝ) + 1 / (4 * √(n : ℝ)) - 1 / (8 * √(n : ℝ)) := by
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have h1 : √(n : ℝ) * (1 - 1 / (2 * (n : ℝ))) = √(n : ℝ) - 1 / (2 * √(n : ℝ)) := by
      field_simp [hn_pos.ne', (by positivity : √(n : ℝ) ≠ 0)]
      nlinarith [hsq]
    rw [h1]
    ring
  have hsplit_err :
      secondZetaTermSeries n -
          (-(1 / 2 : ℝ) * √(n : ℝ) + 1 / (4 * √(n : ℝ)) - 1 / (8 * √(n : ℝ))) =
        (secondZetaTermSeries n -
          (-(1 / 2 : ℝ) * √((n : ℝ) - 1) - 1 / (8 * √((n : ℝ) - 1)))) -
        (1 / 2 : ℝ) * (√((n : ℝ) - 1) - √(n : ℝ) * (1 - 1 / (2 * (n : ℝ)))) -
        (1 / 8 : ℝ) * (1 / √((n : ℝ) - 1) - 1 / √(n : ℝ)) := by rw [← hlin]; ring
  have hn1_rpow : 4 / ((n : ℝ) - 1) ^ (3 / 2 : ℝ) ≤ 12 / (n : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      4 / ((n : ℝ) - 1) ^ (3 / 2 : ℝ)
          ≤ 4 / ((n : ℝ) ^ (3 / 2 : ℝ) / 3) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (rpow_three_halves_sub_one_ge hn)
      _ = 12 / (n : ℝ) ^ (3 / 2 : ℝ) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
    Real.rpow_neg hn_pos.le, ← one_div, hsplit_err]
  have htri1 := abs_sub (secondZetaTermSeries n -
      (-(1 / 2 : ℝ) * √((n : ℝ) - 1) - 1 / (8 * √((n : ℝ) - 1))) -
      (1 / 2 : ℝ) * (√((n : ℝ) - 1) - √(n : ℝ) * (1 - 1 / (2 * (n : ℝ)))))
    ((1 / 8 : ℝ) * (1 / √((n : ℝ) - 1) - 1 / √(n : ℝ)))
  have htri2 := abs_sub (secondZetaTermSeries n -
      (-(1 / 2 : ℝ) * √((n : ℝ) - 1) - 1 / (8 * √((n : ℝ) - 1))))
    ((1 / 2 : ℝ) * (√((n : ℝ) - 1) - √(n : ℝ) * (1 - 1 / (2 * (n : ℝ)))))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at htri1
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri2
  have h1 := hb1.trans hn1_rpow
  have halg : 12 / (n : ℝ) ^ (3 / 2 : ℝ) + 1 / 2 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) +
      1 / 8 * (2 / (n : ℝ) ^ (3 / 2 : ℝ)) = (51 / 4 : ℝ) * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by ring
  have hle16 : (51 / 4 : ℝ) * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) ≤
      16 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by gcongr; norm_num
  linarith

/-- Divergence counterexample for the literal printed factor $(1 / (2n))^{1/2 - k}$ in the
endpoint series display: for every integer $n \ge 3$ (in particular every odd $n \ge 3$), the series
does not converge because its $k$-th term has norm bounded below by $\frac{1}{4\sqrt{n}}$. -/
theorem not_summable_literal_thirdZetaTerm {n : ℕ} (hn : 3 ≤ n) :
    ¬ Summable (fun k : {k : ℕ // 1 ≤ k} ↦
      √2 * ((-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
        (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) * (1 / 2 : ℝ) *
        (1 / (2 * (n : ℝ))) ^ ((1 / 2 : ℝ) - (k : ℝ)))) := by
  intro hsum
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  let g : ℕ → ℝ := fun k ↦
    √2 * ((-1 : ℝ) ^ k / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k) *
      (Nat.choose (2 * k) k : ℝ) * (1 / 2 : ℝ) *
      (1 / (2 * (n : ℝ))) ^ ((1 / 2 : ℝ) - (k : ℝ)))
  have hg_sum : Summable (fun j : ℕ ↦ g (j + 1)) :=
    (summable_subtype_ge_one_iff_succ g).mp hsum
  have hnorm0 : Tendsto (fun j : ℕ ↦ ‖g (j + 1)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hg_sum.tendsto_atTop_zero
  have hchoose_lb : ∀ m : ℕ,
      (2 : ℝ) ^ m ≤ (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) - 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · have hc42 : (Nat.choose (2 * (0 + 1 + 1)) (0 + 1 + 1) : ℝ) = 6 := by norm_cast
        rw [hc42]; norm_num
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hrec_r : (((m + 1 : ℕ) : ℝ) + 1) *
            (Nat.choose (2 * (m + 1) + 2) (m + 1 + 1) : ℝ) =
            2 * (2 * ((m + 1 : ℕ) : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) := by
          exact_mod_cast succ_mul_choose_two_mul_succ (m + 1)
        have h2m_prev : 0 < 2 * ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
        have hm2_pos : 0 < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
        have h2k_eq : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
        have hd1 : (2 * ((m + 1 + 1 : ℕ) : ℝ) - 1) = 2 * ((m + 1 : ℕ) : ℝ) + 1 := by
          push_cast; ring
        rw [h2k_eq, hd1]
        have hident :
            (Nat.choose (2 * (m + 1) + 2) (m + 1 + 1) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) + 1) =
              ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) - 1)) *
                (2 * (2 * ((m + 1 : ℕ) : ℝ) - 1) / (((m + 1 : ℕ) : ℝ) + 1)) := by
          have hd_next : 2 * ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
          rw [div_mul_div_comm, div_eq_div_iff hd_next (mul_ne_zero h2m_prev.ne' hm2_pos.ne')]
          linear_combination (2 * ((m + 1 : ℕ) : ℝ) - 1) * hrec_r
        have hfac_ge : (2 : ℝ) ≤
            2 * (2 * ((m + 1 : ℕ) : ℝ) - 1) / (((m + 1 : ℕ) : ℝ) + 1) := by
          rw [le_div_iff₀ hm2_pos]
          have hm_r : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
          push_cast; linarith
        rw [hident, pow_succ]
        nlinarith [(by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)]
  have hge_const : ∀ j : ℕ, 1 / (4 * √(n : ℝ)) ≤ ‖g (j + 1)‖ := by
    intro j
    set k : ℕ := j + 1
    have hk1 : 1 ≤ k := by omega
    have h2k_pos : 0 < 2 * (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
      linarith
    have hrpow : (1 / (2 * (n : ℝ))) ^ ((1 / 2 : ℝ) - (k : ℝ)) =
        (2 * (n : ℝ)) ^ k / √(2 * (n : ℝ)) := by
      rw [one_div, Real.inv_rpow h2n_pos.le, ← Real.rpow_neg h2n_pos.le,
        show -((1 / 2 : ℝ) - (k : ℝ)) = (k : ℝ) - 1 / 2 by ring,
        Real.rpow_sub h2n_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    rw [Real.norm_eq_abs]
    dsimp [g]
    rw [hrpow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √2),
      abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (mul_pos h2k_pos (by positivity)),
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_div, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hsqrt_2n : √2 / √(2 * (n : ℝ)) = 1 / √(n : ℝ) := by
      rw [Real.sqrt_mul zero_le_two, div_mul_eq_div_div, div_self (by positivity)]
    have hpow_ratio : (2 : ℝ) ^ j * (2 * (n : ℝ)) ^ k / (8 : ℝ) ^ k =
        (1 / 2 : ℝ) * ((n : ℝ) / 2) ^ k := by
      have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ j := by dsimp [k]; rw [pow_succ']
      have h8k : (8 : ℝ) ^ k = (2 : ℝ) ^ k * (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      have h2nk : (2 * (n : ℝ)) ^ k = (2 : ℝ) ^ k * (n : ℝ) ^ k := mul_pow _ _ _
      rw [h8k, h4k, h2nk, div_pow, h2k]
      have h2j_ne : (2 : ℝ) ^ j ≠ 0 := by positivity
      field_simp [h2j_ne]
    have hn2_ge1 : (1 : ℝ) ≤ ((n : ℝ) / 2) ^ k := one_le_pow₀ (by linarith)
    have hlb : (2 : ℝ) ^ j ≤ (Nat.choose (2 * k) k : ℝ) / (2 * (k : ℝ) - 1) := hchoose_lb j
    have hrew :
        √2 * (1 / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k) * (Nat.choose (2 * k) k : ℝ) *
            (1 / 2) * ((2 * (n : ℝ)) ^ k / √(2 * (n : ℝ)))) =
          (1 / 2 : ℝ) * (√2 / √(2 * (n : ℝ))) *
            ((Nat.choose (2 * k) k : ℝ) / (2 * (k : ℝ) - 1)) *
            ((2 * (n : ℝ)) ^ k / (8 : ℝ) ^ k) := by
      field_simp [h2k_pos.ne', (by positivity : (8 : ℝ) ^ k ≠ 0),
        (by positivity : √(2 * (n : ℝ)) ≠ 0)]
    rw [hrew, hsqrt_2n]
    calc
      1 / (4 * √(n : ℝ)) = (1 / 2 : ℝ) * (1 / √(n : ℝ)) * ((1 / 2 : ℝ) * 1) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 / √(n : ℝ)) * ((1 / 2 : ℝ) * ((n : ℝ) / 2) ^ k) := by gcongr
      _ = (1 / 2 : ℝ) * (1 / √(n : ℝ)) * ((2 : ℝ) ^ j * (2 * (n : ℝ)) ^ k / (8 : ℝ) ^ k) := by
          rw [← hpow_ratio]
      _ = (1 / 2 : ℝ) * (1 / √(n : ℝ)) * (2 : ℝ) ^ j * ((2 * (n : ℝ)) ^ k / (8 : ℝ) ^ k) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 / √(n : ℝ)) * ((Nat.choose (2 * k) k : ℝ) / (2 * (k : ℝ) - 1)) *
            ((2 * (n : ℝ)) ^ k / (8 : ℝ) ^ k) := by gcongr
  have hlim_le := ge_of_tendsto hnorm0 (Eventually.of_forall hge_const)
  have hpos_const : 0 < 1 / (4 * √(n : ℝ)) := by positivity
  linarith

/-- Concrete divergence witness at $n = 3$ for the literal printed factor $(1 / (2n))^{1/2 - k}$. -/
theorem not_summable_literal_thirdZetaTerm_three :
    ¬ Summable (fun k : {k : ℕ // 1 ≤ k} ↦
      √2 * ((-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
        (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) * (1 / 2 : ℝ) *
        (1 / (2 * ((3 : ℕ) : ℝ))) ^ ((1 / 2 : ℝ) - (k : ℝ)))) :=
  not_summable_literal_thirdZetaTerm le_rfl

/-- Repaired infinite series contribution from the endpoint term $\frac{1}{2 N^s}$ of the
Euler–Maclaurin formula with $N = (n - 1) / 2$ and $s = k - 1 / 2$:
$$\sqrt{2}\sum_{k=1}^{\infty}\frac{(-1)^k}{(2k-1)8^k}\binom{2k}{k}\cdot\frac{1}{2}
  \left(\frac{n - 1}{2}\right)^{1/2 - k}.$$ -/
noncomputable def thirdZetaTermSeries (n : ℕ) : ℝ :=
  √2 * ∑' k : {k : ℕ // 1 ≤ k},
    (-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
      (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) * (1 / 2 : ℝ) *
      (((n : ℝ) - 1) / 2) ^ ((1 / 2 : ℝ) - (k : ℝ))

/-- Unfolding identity for `thirdZetaTermSeries`. -/
theorem thirdZetaTermSeries_def (n : ℕ) :
    thirdZetaTermSeries n =
      √2 * ∑' k : {k : ℕ // 1 ≤ k},
        (-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
          (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) * (1 / 2 : ℝ) *
          (((n : ℝ) - 1) / 2) ^ ((1 / 2 : ℝ) - (k : ℝ)) := by
  rfl

private lemma choose_two_mul_le_four_pow_div_sqrt (k : ℕ) :
    (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ≤ (4 : ℝ) ^ (k + 1) / √((k : ℝ) + 1) := by
  have hsq : ∀ m : ℕ,
      (2 * (m : ℝ) + 3) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) ^ 2 ≤
        (16 : ℝ) ^ (m + 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hrec : (((m + 1 : ℕ) : ℝ) + 1) *
          (Nat.choose (2 * (m + 1) + 2) (m + 1 + 1) : ℝ) =
          2 * (2 * ((m + 1 : ℕ) : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) := by
        exact_mod_cast succ_mul_choose_two_mul_succ (m + 1)
      have h2k : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
      rw [h2k]
      have hm2_pos : 0 < (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ hm2_pos
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hlhs : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 *
          ((2 * ((m + 1 : ℕ) : ℝ) + 3) *
            (Nat.choose (2 * (m + 1) + 2) (m + 1 + 1) : ℝ) ^ 2) =
          4 * (2 * (m : ℝ) + 5) * (2 * (m : ℝ) + 3) *
            ((2 * (m : ℝ) + 3) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) ^ 2) := by
        have hsq_rec : ((((m + 1 : ℕ) : ℝ) + 1) *
            (Nat.choose (2 * (m + 1) + 2) (m + 1 + 1) : ℝ)) ^ 2 =
            (2 * (2 * ((m + 1 : ℕ) : ℝ) + 1) *
              (Nat.choose (2 * (m + 1)) (m + 1) : ℝ)) ^ 2 := by rw [hrec]
        rw [hcast] at hsq_rec ⊢
        linear_combination (2 * (m : ℝ) + 5) * hsq_rec
      have hpoly : 4 * (2 * (m : ℝ) + 5) * (2 * (m : ℝ) + 3) ≤
          16 * ((m : ℝ) + 2) ^ 2 := by nlinarith
      calc
        (((m + 1 : ℕ) : ℝ) + 1) ^ 2 *
            ((2 * ((m + 1 : ℕ) : ℝ) + 3) *
              (Nat.choose (2 * (m + 1) + 2) (m + 1 + 1) : ℝ) ^ 2)
            = 4 * (2 * (m : ℝ) + 5) * (2 * (m : ℝ) + 3) *
                ((2 * (m : ℝ) + 3) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) ^ 2) := hlhs
        _ ≤ (16 * ((m : ℝ) + 2) ^ 2) * (16 : ℝ) ^ (m + 1) :=
          mul_le_mul hpoly ih (by positivity) (by positivity)
        _ = (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (16 : ℝ) ^ (m + 1 + 1) := by
          rw [hcast, pow_succ (16 : ℝ)]; ring
  have hk_pos : 0 < √((k : ℝ) + 1) := by positivity
  rw [le_div_iff₀ hk_pos]
  have hsq_le : ((Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * √((k : ℝ) + 1)) ^ 2 ≤
      ((4 : ℝ) ^ (k + 1)) ^ 2 := by
    have h4sq : ((4 : ℝ) ^ (k + 1)) ^ 2 = (16 : ℝ) ^ (k + 1) := by
      rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]; norm_num
    rw [mul_pow, Real.sq_sqrt (by positivity), h4sq]
    calc
      (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ^ 2 * ((k : ℝ) + 1)
          ≤ (2 * (k : ℝ) + 3) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ^ 2 := by nlinarith
      _ ≤ (16 : ℝ) ^ (k + 1) := hsq k
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- For every integer $n \ge 2$, the repaired series defining `thirdZetaTermSeries n` is absolutely
summable. -/
theorem summable_thirdZetaTermSeries {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun k : {k : ℕ // 1 ≤ k} ↦
      (-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
        (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) * (1 / 2 : ℝ) *
        (((n : ℝ) - 1) / 2) ^ ((1 / 2 : ℝ) - (k : ℝ))) := by
  let f : ℕ → ℝ := fun k ↦
    (-1 : ℝ) ^ k / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k) *
      (Nat.choose (2 * k) k : ℝ) * (1 / 2 : ℝ) *
      (((n : ℝ) - 1) / 2) ^ ((1 / 2 : ℝ) - (k : ℝ))
  refine (summable_subtype_ge_one_iff_succ f).mpr ?_
  set u : ℝ := ((n : ℝ) - 1) / 2
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have h2u1 : 1 ≤ 2 * u := by dsimp [u]; linarith
  have hp : Summable (fun j : ℕ ↦ u ^ (1 / 2 : ℝ) * (((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)))) :=
    (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (by norm_num : (1 : ℝ) < 3 / 2)).summable
      |>.mul_left _
  refine .of_norm_bounded hp fun j ↦ ?_
  have hj_pos : 0 < (j : ℝ) + 1 := by positivity
  have h2j_pos : 0 < 2 * ((j + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have h2j_ge : (j : ℝ) + 1 ≤ 2 * ((j + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hk_denom : 0 < (2 * ((j + 1 : ℕ) : ℝ) - 1) * (8 : ℝ) ^ (j + 1) :=
    mul_pos h2j_pos (by positivity)
  rw [Real.norm_eq_abs]
  dsimp [f]
  rw [abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos hk_denom, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.rpow_pos_of_pos hu_pos _),
    Real.rpow_sub hu_pos, Real.rpow_natCast]
  have h8u : (4 : ℝ) ^ (j + 1) ≤ (8 : ℝ) ^ (j + 1) * u ^ (j + 1) := by
    have hprod : (8 : ℝ) ^ (j + 1) * u ^ (j + 1) = (4 : ℝ) ^ (j + 1) * (2 * u) ^ (j + 1) := by
      rw [← mul_pow, ← mul_pow]; congr 1; ring
    rw [hprod]
    have h2u_pow : (1 : ℝ) ≤ (2 * u) ^ (j + 1) := one_le_pow₀ h2u1
    nlinarith [(by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (j + 1))]
  have hch := choose_two_mul_le_four_pow_div_sqrt j
  have hrpow_j : (((j : ℝ) + 1) * √((j : ℝ) + 1))⁻¹ = ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.rpow_neg hj_pos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hj_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hstep1 :
      1 / ((2 * ((j + 1 : ℕ) : ℝ) - 1) * (8 : ℝ) ^ (j + 1)) *
          (Nat.choose (2 * (j + 1)) (j + 1) : ℝ) * (1 / 2) *
          (u ^ (1 / 2 : ℝ) / u ^ (j + 1)) =
        (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) *
          ((Nat.choose (2 * (j + 1)) (j + 1) : ℝ) /
            ((2 * ((j + 1 : ℕ) : ℝ) - 1) * ((8 : ℝ) ^ (j + 1) * u ^ (j + 1)))) := by
    have hpow_u : u ^ (j + 1) ≠ 0 := by positivity
    have h8_ne : (8 : ℝ) ^ (j + 1) ≠ 0 := by positivity
    field_simp [h2j_pos.ne', h8_ne, hpow_u]
  rw [hstep1]
  have hden_pos : 0 < (2 * ((j + 1 : ℕ) : ℝ) - 1) * ((8 : ℝ) ^ (j + 1) * u ^ (j + 1)) := by
    positivity
  have hle_num : (Nat.choose (2 * (j + 1)) (j + 1) : ℝ) ≤ (4 : ℝ) ^ (j + 1) / √((j : ℝ) + 1) := hch
  have hle_den : ((j : ℝ) + 1) * (4 : ℝ) ^ (j + 1) ≤
      (2 * ((j + 1 : ℕ) : ℝ) - 1) * ((8 : ℝ) ^ (j + 1) * u ^ (j + 1)) :=
    mul_le_mul h2j_ge h8u (by positivity) (by linarith)
  have hfrac : (Nat.choose (2 * (j + 1)) (j + 1) : ℝ) /
      ((2 * ((j + 1 : ℕ) : ℝ) - 1) * ((8 : ℝ) ^ (j + 1) * u ^ (j + 1))) ≤
      ((4 : ℝ) ^ (j + 1) / √((j : ℝ) + 1)) / (((j : ℝ) + 1) * (4 : ℝ) ^ (j + 1)) :=
    div_le_div₀ (by positivity) hle_num (by positivity) hle_den
  calc
    (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) *
        ((Nat.choose (2 * (j + 1)) (j + 1) : ℝ) /
          ((2 * ((j + 1 : ℕ) : ℝ) - 1) * ((8 : ℝ) ^ (j + 1) * u ^ (j + 1))))
        ≤ 1 * u ^ (1 / 2 : ℝ) *
            (((4 : ℝ) ^ (j + 1) / √((j : ℝ) + 1)) /
              (((j : ℝ) + 1) * (4 : ℝ) ^ (j + 1))) := by
          gcongr
          norm_num
    _ = u ^ (1 / 2 : ℝ) * (((j : ℝ) + 1) * √((j : ℝ) + 1))⁻¹ := by
          have h4_ne : (4 : ℝ) ^ (j + 1) ≠ 0 := by positivity
          have hs_ne : √((j : ℝ) + 1) ≠ 0 := by positivity
          field_simp [h4_ne, hs_ne, hj_pos.ne']
    _ = u ^ (1 / 2 : ℝ) * ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by rw [hrpow_j]

private lemma abs_thirdZetaTermSeries_sub_le {n : ℕ} (hn : 3 ≤ n) :
    |thirdZetaTermSeries n - (-(1 / (4 * √((n : ℝ) - 1))))| ≤
      2 / ((n : ℝ) - 1) ^ (3 / 2 : ℝ) := by
  let g : ℕ → ℝ := fun k ↦
    √2 * ((-1 : ℝ) ^ k / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k) * (Nat.choose (2 * k) k : ℝ) *
      (1 / 2 : ℝ) * (((n : ℝ) - 1) / 2) ^ ((1 / 2 : ℝ) - (k : ℝ)))
  have hg_sum : Summable (fun j : ℕ ↦ g (j + 1)) :=
    (summable_subtype_ge_one_iff_succ g).mp
      ((summable_thirdZetaTermSeries (by omega : 2 ≤ n)).mul_left √2)
  have htsum_eq : thirdZetaTermSeries n = ∑' j : ℕ, g (j + 1) := by
    rw [thirdZetaTermSeries_def, ← tsum_mul_left, tsum_subtype_ge_one_eq_tsum_succ g]
  have hsplit := hg_sum.sum_add_tsum_nat_add 1
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hu_pos : 0 < ((n : ℝ) - 1) / 2 := by linarith
  have hsq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hg1 : g 1 = -(1 / (4 * √((n : ℝ) - 1))) := by
    dsimp [g]; norm_num
    have hr : (((n : ℝ) - 1) / 2) ^ (-(1 / 2 : ℝ)) = √2 / √((n : ℝ) - 1) := by
      rw [Real.rpow_neg hu_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_div hn1_pos.le, inv_div]
    rw [hr]
    have hm2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt zero_le_two
    field_simp [(by positivity : √((n : ℝ) - 1) ≠ 0), (by positivity : √(2 : ℝ) ≠ 0)]
    nlinarith [hm2]
  rw [Finset.range_one, Finset.sum_singleton, hg1] at hsplit
  rw [htsum_eq, ← hsplit, add_sub_cancel_left]
  set u : ℝ := ((n : ℝ) - 1) / 2
  have hu1 : 1 ≤ u := by dsimp [u]; linarith
  have htail_sum : Summable (fun j : ℕ ↦ ‖g (j + 1 + 1)‖) :=
    (hg_sum.comp_injective (add_left_injective 1)).norm
  have hgeom : Summable (fun j : ℕ ↦ (u ^ (-(3 / 2 : ℝ)) / 4) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hbound : ∀ j : ℕ, ‖g (j + 1 + 1)‖ ≤ (u ^ (-(3 / 2 : ℝ)) / 4) * (1 / 2 : ℝ) ^ j := by
    intro j
    set k : ℕ := j + 2
    have hk1 : 1 ≤ k := by omega
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have h2k_pos : 0 < 2 * (k : ℝ) - 1 := by linarith
    have hk_denom : 0 < (2 * (k : ℝ) - 1) * (8 : ℝ) ^ k := mul_pos h2k_pos (by positivity)
    rw [Real.norm_eq_abs]
    dsimp [g]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √2), abs_mul, abs_mul,
      abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hk_denom,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    have hpow_le : u ^ ((1 / 2 : ℝ) - (k : ℝ)) ≤ u ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have hbin := binomial_div_eight_pow_le hk1
    have hbin_nonneg : 0 ≤ (Nat.choose (2 * k) k : ℝ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k) := by
      positivity
    have hsqrt2 : √(2 : ℝ) ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have hpow2 : (1 / 2 : ℝ) ^ k = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by dsimp [k]; rw [pow_add]; ring
    calc
      √2 * (1 / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k) * (Nat.choose (2 * k) k : ℝ) * (1 / 2) *
          u ^ ((1 / 2 : ℝ) - (k : ℝ)))
          = (√2 * (1 / 2)) * ((Nat.choose (2 * k) k : ℝ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k)) *
              u ^ ((1 / 2 : ℝ) - (k : ℝ)) := by ring
      _ ≤ (2 * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k * u ^ (-(3 / 2 : ℝ)) := by
          gcongr
      _ = (u ^ (-(3 / 2 : ℝ)) / 4) * (1 / 2 : ℝ) ^ j := by rw [hpow2]; ring
  have hnorm_tsum : ‖∑' j : ℕ, g (j + 1 + 1)‖ ≤
      ∑' j : ℕ, (u ^ (-(3 / 2 : ℝ)) / 4) * (1 / 2 : ℝ) ^ j :=
    (norm_tsum_le_tsum_norm htail_sum).trans (hasSum_le hbound htail_sum.hasSum hgeom.hasSum)
  have hgeom_val : (∑' j : ℕ, (u ^ (-(3 / 2 : ℝ)) / 4) * (1 / 2 : ℝ) ^ j) =
      u ^ (-(3 / 2 : ℝ)) / 2 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  rw [hgeom_val,
    show u ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) / ((n : ℝ) - 1) ^ (3 / 2 : ℝ) by
      dsimp [u]; rw [Real.rpow_neg hu_pos.le, Real.div_rpow hn1_pos.le zero_le_two, inv_div]]
    at hnorm_tsum
  have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    have h2 := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) one_le_two
      (by norm_num : (3 / 2 : ℝ) ≤ 2)
    norm_num at h2; exact h2
  rw [← Real.norm_eq_abs]
  exact hnorm_tsum.trans (by
    calc
      (2 : ℝ) ^ (3 / 2 : ℝ) / ((n : ℝ) - 1) ^ (3 / 2 : ℝ) / 2
          = ((2 : ℝ) ^ (3 / 2 : ℝ) / 2) / ((n : ℝ) - 1) ^ (3 / 2 : ℝ) := by ring
      _ ≤ 2 / ((n : ℝ) - 1) ^ (3 / 2 : ℝ) := by gcongr; linarith)

/-- Asymptotic expansion of the repaired endpoint series `thirdZetaTermSeries n`:
$$\mathrm{thirdZetaTermSeries}(n) = -\frac{1}{4\sqrt{n}} + O(n^{-3/2}).$$ -/
theorem isBigO_thirdZetaTermSeries :
    (fun n : ℕ ↦ thirdZetaTermSeries n - (-(1 / (4 * √(n : ℝ)))))
      =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine Asymptotics.isBigO_iff.mpr ⟨7, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hb := abs_thirdZetaTermSeries_sub_le hn
  obtain ⟨_, ha2⟩ := abs_sqrt_sub_one_approx (x := (n : ℝ)) (by linarith)
  have hsplit : thirdZetaTermSeries n - (-(1 / (4 * √(n : ℝ)))) =
      (thirdZetaTermSeries n - (-(1 / (4 * √((n : ℝ) - 1))))) -
        (1 / 4 : ℝ) * (1 / √((n : ℝ) - 1) - 1 / √(n : ℝ)) := by ring
  have hn1_rpow : 2 / ((n : ℝ) - 1) ^ (3 / 2 : ℝ) ≤ 6 / (n : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      2 / ((n : ℝ) - 1) ^ (3 / 2 : ℝ)
          ≤ 2 / ((n : ℝ) ^ (3 / 2 : ℝ) / 3) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (rpow_three_halves_sub_one_ge hn)
      _ = 6 / (n : ℝ) ^ (3 / 2 : ℝ) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
    Real.rpow_neg hn_pos.le, ← one_div, hsplit]
  have htri := abs_sub (thirdZetaTermSeries n - (-(1 / (4 * √((n : ℝ) - 1)))))
    ((1 / 4 : ℝ) * (1 / √((n : ℝ) - 1) - 1 / √(n : ℝ)))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at htri
  have h1 := hb.trans hn1_rpow
  have halg : 6 / (n : ℝ) ^ (3 / 2 : ℝ) + 1 / 4 * (2 / (n : ℝ) ^ (3 / 2 : ℝ)) =
      (13 / 2 : ℝ) * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by ring
  have hle7 : (13 / 2 : ℝ) * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) ≤
      7 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by gcongr; norm_num
  linarith

private lemma abs_zetaRemainderSeries_odd_le {n : ℕ} (hn_odd : Odd n) (hn : 3 ≤ n) :
    |(∑ m ∈ Finset.Icc 1 ((n - 1) / 2), √(2 * (m : ℝ)) * (1 - √(1 + (2 * (m : ℝ))⁻¹))) -
      ((1 - alternatingSqrtConst) + secondZetaTermSeries n + thirdZetaTermSeries n)| ≤
      2 / (n : ℝ) ^ (3 / 2 : ℝ) := by
  set N : ℕ := (n - 1) / 2
  obtain ⟨K, hK⟩ := hn_odd
  have hN_eq_K : N = K := by dsimp [N]; omega
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hN_cast : (N : ℝ) = ((n : ℝ) - 1) / 2 := by
    rw [hN_eq_K, hK]; push_cast; ring
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hN_pos : (0 : ℝ) < N := by linarith
  let c : {k : ℕ // 1 ≤ k} → ℝ := fun k ↦
    (-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
      (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ)
  let S : {k : ℕ // 1 ≤ k} → ℝ := fun k ↦
    ∑ m ∈ Finset.Icc 1 N, 1 / (m : ℝ) ^ ((k : ℝ) - 1 / 2)
  let Z1 : {k : ℕ // 1 ≤ k} → ℝ := fun k ↦ (riemannZeta ((k : ℂ) - 1 / 2)).re
  let Z2 : {k : ℕ // 1 ≤ k} → ℝ := fun k ↦
    (((n : ℝ) - 1) / 2) ^ ((3 / 2 : ℝ) - (k : ℝ)) / ((3 / 2 : ℝ) - (k : ℝ))
  let Z3 : {k : ℕ // 1 ≤ k} → ℝ := fun k ↦
    (1 / 2 : ℝ) * (((n : ℝ) - 1) / 2) ^ ((1 / 2 : ℝ) - (k : ℝ))
  let R : {k : ℕ // 1 ≤ k} → ℝ := fun k ↦ S k - (Z1 k + Z2 k + Z3 k)
  have hS_sum : Summable (fun k ↦ c k * S k) := by
    have hfin : ∀ m ∈ Finset.Icc 1 N,
        Summable (fun k : {k : ℕ // 1 ≤ k} ↦ c k * (1 / (m : ℝ) ^ ((k : ℝ) - 1 / 2))) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hs :=
        (hasSum_one_sub_sqrt_one_add_inv_two_mul hm1).summable.mul_left ((m : ℝ) ^ (1 / 2 : ℝ))
      refine hs.congr fun k ↦ ?_
      dsimp [c]
      rw [div_pow, mul_pow]
      have hr : (m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ (k : ℕ) = 1 / (m : ℝ) ^ ((k : ℝ) - 1 / 2) := by
        rw [← Real.rpow_natCast (m : ℝ) (k : ℕ), ← Real.rpow_sub hm_pos,
          show (1 / 2 : ℝ) - (k : ℝ) = -((k : ℝ) - 1 / 2) by ring, Real.rpow_neg hm_pos.le,
          inv_eq_one_div]
      have h2k_ne : (2 * (k : ℝ) - 1) ≠ 0 := by
        have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr k.2
        linarith
      have h8_ne : (8 : ℝ) ^ (k : ℕ) ≠ 0 := by positivity
      have hm_ne : (m : ℝ) ^ (k : ℕ) ≠ 0 := by positivity
      calc
        (m : ℝ) ^ (1 / 2 : ℝ) *
            (1 / (2 * (k : ℝ) - 1) * (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
              ((-1 : ℝ) ^ (k : ℕ) / ((8 : ℝ) ^ (k : ℕ) * (m : ℝ) ^ (k : ℕ))))
            = (-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
                (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
                ((m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ (k : ℕ)) := by
              field_simp [h2k_ne, h8_ne, hm_ne]
        _ = (-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
              (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
              (1 / (m : ℝ) ^ ((k : ℝ) - 1 / 2)) := by rw [hr]
    refine (summable_sum hfin).congr fun k ↦ ?_
    dsimp [S]
    rw [Finset.mul_sum]
  have hZ1_sum : Summable (fun k ↦ c k * Z1 k) := by
    refine summable_alternatingSqrtConst_term.neg.congr fun k ↦ ?_
    dsimp [c, Z1]
    rw [pow_succ (-1 : ℝ)]
    ring
  have hZ2_sum : Summable (fun k ↦ c k * Z2 k) := summable_secondZetaTermSeries hn
  have hZ3_sum : Summable (fun k ↦ c k * Z3 k) := by
    refine (summable_thirdZetaTermSeries (by omega : 2 ≤ n)).congr fun k ↦ ?_
    dsimp [c, Z3]; ring
  have hR_sum : Summable (fun k ↦ c k * R k) := by
    refine (hS_sum.sub ((hZ1_sum.add hZ2_sum).add hZ3_sum)).congr fun k ↦ ?_
    dsimp [R]; ring
  have h1_sub_C : 1 - alternatingSqrtConst = √2 * ∑' k, c k * Z1 k := by
    rw [alternatingSqrtConst_def]
    have ht : (∑' k : {k : ℕ // 1 ≤ k},
        (-1 : ℝ) ^ ((k : ℕ) + 1) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
          (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) * (riemannZeta ((k : ℂ) - 1 / 2)).re) =
        -(∑' k, c k * Z1 k) := by
      rw [← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      dsimp [c, Z1]; rw [pow_succ (-1 : ℝ)]; ring
    rw [ht]; ring
  have hZ3_eq : thirdZetaTermSeries n = √2 * ∑' k, c k * Z3 k := by
    rw [thirdZetaTermSeries_def]; congr 1; refine tsum_congr fun k ↦ by dsimp [c, Z3]; ring
  have hdecomp :
      (∑ m ∈ Finset.Icc 1 N, √(2 * (m : ℝ)) * (1 - √(1 + (2 * (m : ℝ))⁻¹))) -
        ((1 - alternatingSqrtConst) + secondZetaTermSeries n + thirdZetaTermSeries n) =
        √2 * ∑' k, c k * R k := by
    rw [sum_sqrt_two_mul_one_sub_eq_tsum n, h1_sub_C, secondZetaTermSeries_def, hZ3_eq]
    have hadd1 := hZ1_sum.tsum_add hZ2_sum
    have hadd2 := (hZ1_sum.add hZ2_sum).tsum_add hZ3_sum
    have hsub := hS_sum.tsum_sub ((hZ1_sum.add hZ2_sum).add hZ3_sum)
    have hR_eq : (∑' k, c k * R k) =
        (∑' k, c k * S k) - ((∑' k, c k * Z1 k) + (∑' k, c k * Z2 k) + (∑' k, c k * Z3 k)) := by
      rw [← hadd1, ← hadd2, ← hsub]
      refine tsum_congr fun k ↦ ?_
      dsimp [R]; ring
    rw [hR_eq]
    dsimp [N, c, S, Z2]
    ring
  rw [hdecomp, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √2)]
  -- Bound ∑' k, |c k * R k| by geometric series (1 / (8 * N^(3/2))) * ∑_{k≥1} (1/2)^k
  have hgeom : Summable (fun k : {k : ℕ // 1 ≤ k} ↦
      (1 / (8 * (N : ℝ) ^ (3 / 2 : ℝ))) * (1 / 2 : ℝ) ^ (k : ℕ)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).subtype _
  have hterm_bound : ∀ k : {k : ℕ // 1 ≤ k},
      ‖c k * R k‖ ≤ (1 / (8 * (N : ℝ) ^ (3 / 2 : ℝ))) * (1 / 2 : ℝ) ^ (k : ℕ) := by
    intro k
    have hk1 : 1 ≤ (k : ℕ) := k.2
    have hk_r : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    set s : ℝ := (k : ℝ) - 1 / 2
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs_ne1 : s ≠ 1 := by
      intro h
      have h2 : (2 * (k : ℕ) : ℕ) = 3 := by
        have : ((2 * (k : ℕ) : ℕ) : ℝ) = 3 := by push_cast; dsimp [s] at h; linarith
        exact_mod_cast this
      omega
    have hEM := abs_sum_rpow_neg_sub_zeta_le hs_pos hs_ne1 hN1
    have hZ_match : R k =
        (∑ m ∈ Finset.Icc 1 N, 1 / (m : ℝ) ^ s) -
          ((riemannZeta (s : ℂ)).re + (N : ℝ) ^ (1 - s) / (1 - s) + 1 / (2 * (N : ℝ) ^ s)) := by
      dsimp [R, S, Z1, Z2, Z3]
      have hcs : ((k : ℂ) - 1 / 2) = (s : ℂ) := by dsimp [s]; push_cast; ring
      have h1s : 1 - s = (3 / 2 : ℝ) - (k : ℝ) := by dsimp [s]; ring
      have hNs : 1 / (2 * (N : ℝ) ^ s) =
          (1 / 2 : ℝ) * (((n : ℝ) - 1) / 2) ^ ((1 / 2 : ℝ) - (k : ℝ)) := by
        rw [← hN_cast, show (1 / 2 : ℝ) - (k : ℝ) = -s by dsimp [s]; ring,
          Real.rpow_neg hN_pos.le]
        ring
      rw [hcs, h1s, hNs, hN_cast]
    have hR_le : |R k| ≤ ((k : ℝ) - 1 / 2) / (8 * (N : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [hZ_match]
      refine hEM.trans ?_
      have hpow_ge : (N : ℝ) ^ (3 / 2 : ℝ) ≤ (N : ℝ) ^ (s + 1) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp [s]; linarith)
      exact div_le_div_of_nonneg_left hs_pos.le (by positivity) (by gcongr)
    have hc_le : |c k| * ((k : ℝ) - 1 / 2) ≤ (1 / 2 : ℝ) ^ (k : ℕ) := by
      dsimp [c]
      have h2k_pos : 0 < 2 * (k : ℝ) - 1 := by linarith
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (mul_pos h2k_pos (by positivity)), abs_of_nonneg (Nat.cast_nonneg _)]
      have hhalf : (k : ℝ) - 1 / 2 = (1 / 2 : ℝ) * (2 * (k : ℝ) - 1) := by ring
      have hch := choose_two_mul_le_four_pow (k : ℕ)
      calc
        1 / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
            (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) * ((k : ℝ) - 1 / 2)
            = (1 / 2 : ℝ) * ((Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) / (8 : ℝ) ^ (k : ℕ)) := by
              rw [hhalf]; field_simp [h2k_pos.ne']
        _ ≤ 1 * ((4 : ℝ) ^ (k : ℕ) / (8 : ℝ) ^ (k : ℕ)) := by gcongr; norm_num
        _ = (1 / 2 : ℝ) ^ (k : ℕ) := by rw [one_mul, ← div_pow]; norm_num
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |c k| * |R k|
          ≤ |c k| * (((k : ℝ) - 1 / 2) / (8 * (N : ℝ) ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hR_le (abs_nonneg _)
      _ = (|c k| * ((k : ℝ) - 1 / 2)) * (1 / (8 * (N : ℝ) ^ (3 / 2 : ℝ))) := by ring
      _ ≤ (1 / 2 : ℝ) ^ (k : ℕ) * (1 / (8 * (N : ℝ) ^ (3 / 2 : ℝ))) := by gcongr
      _ = (1 / (8 * (N : ℝ) ^ (3 / 2 : ℝ))) * (1 / 2 : ℝ) ^ (k : ℕ) := mul_comm _ _
  have htsum_le := (norm_tsum_le_tsum_norm hR_sum.norm).trans
    (hasSum_le hterm_bound hR_sum.norm.hasSum hgeom.hasSum)
  have hgeom_val : (∑' k : {k : ℕ // 1 ≤ k},
      (1 / (8 * (N : ℝ) ^ (3 / 2 : ℝ))) * (1 / 2 : ℝ) ^ (k : ℕ)) =
      1 / (8 * (N : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [tsum_mul_left,
      tsum_subtype_ge_one_eq_tsum_succ (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m)]
    have hpow :
        (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) = fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
      ext j; rw [pow_succ']
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  rw [Real.norm_eq_abs, hgeom_val] at htsum_le
  have hN_rpow : (N : ℝ) ^ (3 / 2 : ℝ) = ((n : ℝ) - 1) ^ (3 / 2 : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ) := by
    rw [hN_cast, Real.div_rpow (by linarith) zero_le_two]
  have hn1_ge := rpow_three_halves_sub_one_ge hn
  have h2_32 : √2 * (2 : ℝ) ^ (3 / 2 : ℝ) = 4 := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsq2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt zero_le_two
    linear_combination 2 * hsq2
  calc
    √2 * |∑' k, c k * R k|
        ≤ √2 * (1 / (8 * (N : ℝ) ^ (3 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = (√2 * (2 : ℝ) ^ (3 / 2 : ℝ)) / (8 * ((n : ℝ) - 1) ^ (3 / 2 : ℝ)) := by
          rw [hN_rpow]
          have hnm1 : ((n : ℝ) - 1) ^ (3 / 2 : ℝ) ≠ 0 :=
            (Real.rpow_pos_of_pos (by linarith) _).ne'
          field_simp [hnm1, (by positivity : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0)]
    _ = 1 / (2 * ((n : ℝ) - 1) ^ (3 / 2 : ℝ)) := by rw [h2_32]; ring
    _ ≤ 1 / (2 * ((n : ℝ) ^ (3 / 2 : ℝ) / 3)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = (3 / 2 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) := by ring
    _ ≤ 2 / (n : ℝ) ^ (3 / 2 : ℝ) := by gcongr; norm_num

/-- Asymptotic expansion of the paired inner sum over odd integers $n = 2m + 1$:
$$\sum_{j=1}^{(n-1)/2} \sqrt{2j}\left(1 - \sqrt{1 + \frac{1}{2j}}\right)
  = -\frac{1}{2}\sqrt{n} + (1 - C) - \frac{1}{8\sqrt{n}} + O(n^{-3/2}).$$ -/
theorem isBigO_paired_inner_sum_odd :
    (fun m : ℕ ↦
      (∑ j ∈ Finset.Icc 1 m, √(2 * (j : ℝ)) * (1 - √(1 + (2 * (j : ℝ))⁻¹))) -
        (-(1 / 2 : ℝ) * √((2 * m + 1 : ℕ) : ℝ) + (1 - alternatingSqrtConst) -
          1 / (8 * √((2 * m + 1 : ℕ) : ℝ))))
      =O[Filter.atTop]
      (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have htodd : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ le_trans hm (by omega)⟩
  have h2 := isBigO_secondZetaTermSeries.comp_tendsto htodd
  have h3 := isBigO_thirdZetaTermSeries.comp_tendsto htodd
  have hrem :
      (fun m : ℕ ↦
        (∑ j ∈ Finset.Icc 1 m, √(2 * (j : ℝ)) * (1 - √(1 + (2 * (j : ℝ))⁻¹))) -
          ((1 - alternatingSqrtConst) + secondZetaTermSeries (2 * m + 1) +
            thirdZetaTermSeries (2 * m + 1)))
        =O[Filter.atTop]
        (fun m : ℕ ↦ ((2 * m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
    refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hn3 : 3 ≤ 2 * m + 1 := by omega
    have hn_odd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
    have hb := abs_zetaRemainderSeries_odd_le hn_odd hn3
    rw [hdiv] at hb
    have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hpos _),
      Real.rpow_neg hpos.le, ← div_eq_mul_inv]
    exact hb
  refine ((hrem.add h2).add h3).congr' ?_ EventuallyEq.rfl
  filter_upwards with m
  dsimp [Function.comp_def]
  ring

/-- Uniform quantitative $O(n^{-1})$ error bound for the unfloored alternating square-root sum over
all odd integers $n \ge 1$: there exists an explicit constant $K > 0$ such that for every odd $n$,
$$\left|\sum_{j=1}^n (-1)^{j+1}\sqrt{jn} - \left(\frac{n}{2} + C\sqrt{n} + \frac{1}{8}\right)\right|
  \le \frac{K}{n}.$$ -/
theorem exists_abs_alternatingSqrtSum_sub_le :
    ∃ K > 0, ∀ n : ℕ, Odd n →
      |alternatingSqrtSum n - ((n : ℝ) / 2 + alternatingSqrtConst * √(n : ℝ) + 1 / 8)| ≤
        K / (n : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := isBigO_paired_inner_sum_odd.exists_pos
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hC₀
  obtain ⟨M₀, hM₀⟩ := hC₀
  let B : Finset ℕ := Finset.range (M₀ + 1)
  let err : ℕ → ℝ := fun m ↦
    ((2 * m + 1 : ℕ) : ℝ) *
      |alternatingSqrtSum (2 * m + 1) -
        (((2 * m + 1 : ℕ) : ℝ) / 2 + alternatingSqrtConst * √((2 * m + 1 : ℕ) : ℝ) + 1 / 8)|
  let K : ℝ := max C₀ ((B.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ err) + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨K, hK_pos, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := hn
  have hn_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  by_cases hm : M₀ ≤ m
  · have hbound := hM₀ m hm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)] at hbound
    have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
    have hfac := alternatingSqrtSum_eq_factorized (n := 2 * m + 1) ⟨m, rfl⟩
    rw [hdiv] at hfac
    have hsq : √((2 * m + 1 : ℕ) : ℝ) * √((2 * m + 1 : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) :=
      Real.mul_self_sqrt hn_pos.le
    have hident :
        alternatingSqrtSum (2 * m + 1) -
            (((2 * m + 1 : ℕ) : ℝ) / 2 + alternatingSqrtConst * √((2 * m + 1 : ℕ) : ℝ) + 1 / 8) =
          -√((2 * m + 1 : ℕ) : ℝ) *
            ((∑ j ∈ Finset.Icc 1 m, √(2 * (j : ℝ)) * (1 - √(1 + (2 * (j : ℝ))⁻¹))) -
              (-(1 / 2 : ℝ) * √((2 * m + 1 : ℕ) : ℝ) + (1 - alternatingSqrtConst) -
                1 / (8 * √((2 * m + 1 : ℕ) : ℝ)))) := by
      rw [hfac]
      have hs_ne : √((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hs_ne]
      nlinarith [hsq]
    rw [hident, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < √((2 * m + 1 : ℕ) : ℝ))]
    have hrpow_mul : √((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
        1 / ((2 * m + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos,
        show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
    calc
      √((2 * m + 1 : ℕ) : ℝ) *
      |(∑ j ∈ Finset.Icc 1 m, √(2 * (j : ℝ)) * (1 - √(1 + (2 * (j : ℝ))⁻¹))) -
          (-(1 / 2 : ℝ) * √((2 * m + 1 : ℕ) : ℝ) + (1 - alternatingSqrtConst) -
            1 / (8 * √((2 * m + 1 : ℕ) : ℝ)))|
          ≤ √((2 * m + 1 : ℕ) : ℝ) * (C₀ * ((2 * m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = C₀ * (√((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
      _ = C₀ / ((2 * m + 1 : ℕ) : ℝ) := by rw [hrpow_mul]; ring
      _ ≤ K / ((2 * m + 1 : ℕ) : ℝ) := by gcongr; exact le_max_left _ _
  · have hm_mem : m ∈ B := Finset.mem_range.mpr (by omega)
    have herr_le : err m ≤ K :=
      (Finset.le_sup' err hm_mem).trans
        ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
    rw [le_div_iff₀ hn_pos, mul_comm]
    exact herr_le

/-- Filter-restricted $O(1/n)$ asymptotic expansion of `alternatingSqrtSum n` over odd integers:
$$\sum_{j=1}^n (-1)^{j+1}\sqrt{jn} = \frac{n}{2} + C\sqrt{n} + \frac{1}{8} + O(1/n)
  \quad (n \to \infty,\ n\text{ odd}).$$ -/
theorem isBigO_alternatingSqrtSum_odd :
    (fun n : ℕ ↦
      alternatingSqrtSum n - ((n : ℝ) / 2 + alternatingSqrtConst * √(n : ℝ) + 1 / 8))
      =O[Filter.atTop ⊓ 𝓟 {n : ℕ | Odd n}]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_abs_alternatingSqrtSum_sub_le
  refine Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩
  rw [Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop 1] with n hn hn_odd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (n : ℝ)),
    ← div_eq_mul_one_div]
  exact hK n hn_odd

/-- Indexed $O(1/(2m+1))$ asymptotic expansion of `alternatingSqrtSum (2 * m + 1)` as
$m \to \infty$. -/
theorem isBigO_alternatingSqrtSum_two_mul_add_one :
    (fun m : ℕ ↦
      alternatingSqrtSum (2 * m + 1) -
        (((2 * m + 1 : ℕ) : ℝ) / 2 + alternatingSqrtConst * √((2 * m + 1 : ℕ) : ℝ) + 1 / 8))
      =O[Filter.atTop]
      (fun m : ℕ ↦ 1 / ((2 * m + 1 : ℕ) : ℝ)) := by
  obtain ⟨K, _, hK⟩ := exists_abs_alternatingSqrtSum_sub_le
  refine Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩
  filter_upwards with m
  have hn_pos : (0 : ℝ) < 1 / ((2 * m + 1 : ℕ) : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn_pos, ← div_eq_mul_one_div]
  exact hK (2 * m + 1) ⟨m, rfl⟩

end Papers.arxiv_2510_26291

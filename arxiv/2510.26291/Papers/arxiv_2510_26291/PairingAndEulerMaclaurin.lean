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

import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
import PaperLib.NumberTheory.LSeries.DirichletEta.Series
import PaperLib.NumberTheory.LSeries.DirichletEta.SpecialValues
import PaperLib.NumberTheory.Harmonic.EulerConstant
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Pairing, Binomial Series, and Euler–Maclaurin Zeta Estimate

This module establishes the first half of the analytic derivation of `(1.3)` from Marc
Chamberland and Karl Dilcher, *"An alternating sum of the floor function of square roots"*
(`arXiv:2510.26291`, `https://arxiv.org/abs/2510.26291`): the definition and convergence of the
series constant `alternatingSqrtConst`, the odd-$n$ pairing and fractional binomial series
identities `(4.2)`–`(4.5)`, and the uniform Euler–Maclaurin trapezoid remainder bound `(4.6)`
for $\sum_{m=1}^N m^{-s}$ ($s > 0$, $s \ne 1$).

## Main declarations

- `Papers.arxiv_2510_26291.alternatingSqrtSum`: the unfloored alternating sum
  $\sum_{j=1}^n (-1)^{j+1}\sqrt{jn}$.
- `Papers.arxiv_2510_26291.alternatingSqrtConst`: the asymptotic series constant $C$, together
  with absolute summability (`summable_alternatingSqrtConst_term`), real-valuedness of
  $\zeta(k - 1/2)$ (`riemannZeta_sub_half_im_eq_zero`), and the complex-valued identity
  (`complexCast_alternatingSqrtConst`).
- `Papers.arxiv_2510_26291.alternatingSqrtSum_eq_paired`,
  `Papers.arxiv_2510_26291.alternatingSqrtSum_eq_factorized`: odd-$n$ pairing and factorization
  identities.
- `Papers.arxiv_2510_26291.hasSum_sqrt_one_sub`,
  `Papers.arxiv_2510_26291.sqrt_one_sub_eq_tsum`,
  `Papers.arxiv_2510_26291.hasSum_one_sub_sqrt_one_add_inv_two_mul`,
  `Papers.arxiv_2510_26291.one_sub_sqrt_one_add_inv_two_mul_eq_tsum`,
  `Papers.arxiv_2510_26291.sum_sqrt_two_mul_one_sub_eq_tsum`: fractional binomial expansion of
  $\sqrt{1 - x}$ and interchange of summation.
- `Papers.arxiv_2510_26291.abs_sum_rpow_neg_sub_zeta_le`,
  `Papers.arxiv_2510_26291.isBigO_sum_rpow_neg_sub_zeta`: explicit uniform Euler–Maclaurin
  trapezoid bound and $O(N^{-(s+1)})$ asymptotic for $\sum_{m=1}^N m^{-s}$.

## Source correspondence

- `alternating9.tex`:
  - Section 1, display `(1.3)` and Section 3, display `(4.1)`: `alternatingSqrtSum`,
    `alternatingSqrtConst`, `summable_alternatingSqrtConst_term`, `riemannZeta_sub_half_im_eq_zero`,
    `complexCast_alternatingSqrtConst`.
  - Section 3, displays `(4.2)`–`(4.5)`: `alternatingSqrtSum_eq_paired`,
    `alternatingSqrtSum_eq_factorized`, `hasSum_sqrt_one_sub`, `sqrt_one_sub_eq_tsum`,
    `hasSum_one_sub_sqrt_one_add_inv_two_mul`, `one_sub_sqrt_one_add_inv_two_mul_eq_tsum`,
    `sum_sqrt_two_mul_one_sub_eq_tsum`.
  - Section 3, display `(4.6)`: `abs_sum_rpow_neg_sub_zeta_le`, `isBigO_sum_rpow_neg_sub_zeta`.

## Formalization Notes

None in this module (the typographical slip in display `(4.8)` is documented and proved in
`Papers.arxiv_2510_26291.AsymptoticSqrtSum`).
-/

public section

namespace Papers.arxiv_2510_26291

open Filter Finset Asymptotics
open scoped Topology

/-! ### Section 1: Unfloored Alternating Sum and Series Constant -/

/-- The unfloored alternating square-root sum $\sum_{j=1}^n (-1)^{j+1}\sqrt{jn}$. -/
noncomputable def alternatingSqrtSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j + 1) * √((j : ℝ) * (n : ℝ))

/-- Unfolding identity for `alternatingSqrtSum`. -/
theorem alternatingSqrtSum_def (n : ℕ) :
    alternatingSqrtSum n =
      ∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j + 1) * √((j : ℝ) * (n : ℝ)) := by
  rfl

/-- At $n = 0$, the alternating square-root sum is empty and evaluates to $0$. -/
@[simp, grind =]
theorem alternatingSqrtSum_zero : alternatingSqrtSum 0 = 0 := by
  simp [alternatingSqrtSum]

/-- At $n = 1$, the alternating square-root sum evaluates to $1$. -/
@[simp, grind =]
theorem alternatingSqrtSum_one : alternatingSqrtSum 1 = 1 := by
  simp [alternatingSqrtSum]

/-- The asymptotic constant
$C = 1 + \sqrt{2}\sum_{k=1}^{\infty}\frac{(-1)^{k+1}}{(2k-1)8^k}\binom{2k}{k}
\mathrm{Re}\,\zeta(k - \tfrac{1}{2})$ governing the $\sqrt{n}$ term in the expansion of
`alternatingSqrtSum`. -/
noncomputable def alternatingSqrtConst : ℝ :=
  1 + √2 * ∑' k : {k : ℕ // 1 ≤ k},
    (-1 : ℝ) ^ ((k : ℕ) + 1) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
      (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) * (riemannZeta ((k : ℂ) - 1 / 2)).re

/-- Unfolding identity for `alternatingSqrtConst`. -/
theorem alternatingSqrtConst_def :
    alternatingSqrtConst =
      1 + √2 * ∑' k : {k : ℕ // 1 ≤ k},
        (-1 : ℝ) ^ ((k : ℕ) + 1) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
          (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) * (riemannZeta ((k : ℂ) - 1 / 2)).re := by
  rfl

/-- Upper bound $\binom{2k}{k} \le 4^k$ on central binomial coefficients. -/
lemma choose_two_mul_le_four_pow (k : ℕ) :
    (Nat.choose (2 * k) k : ℝ) ≤ (4 : ℝ) ^ k := by
  have hnat : Nat.choose (2 * k) k ≤ 4 ^ k := by
    have hmem : k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    have hle : Nat.choose (2 * k) k ≤ ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    rw [Nat.sum_range_choose, pow_mul] at hle
    exact hle
  exact_mod_cast hnat

/-- Geometric decay bound $\binom{2k}{k} / ((2k - 1) 8^k) \le 2^{-k}$ for $k \ge 1$. -/
lemma binomial_div_eight_pow_le {k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose (2 * k) k : ℝ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k) ≤ (1 / 2 : ℝ) ^ k := by
  have hk1 : (1 : ℝ) ≤ 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    linarith
  have hden : (8 : ℝ) ^ k ≤ (2 * (k : ℝ) - 1) * (8 : ℝ) ^ k := by
    nlinarith [(by positivity : (0 : ℝ) < (8 : ℝ) ^ k)]
  calc
    (Nat.choose (2 * k) k : ℝ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ k)
        ≤ (4 : ℝ) ^ k / (8 : ℝ) ^ k := by
          gcongr
          exact choose_two_mul_le_four_pow k
    _ = (1 / 2 : ℝ) ^ k := by
          rw [← div_pow]
          norm_num

private lemma riemannZeta_re_nonneg_and_le_three_halves {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ (riemannZeta ((k : ℂ) - 1 / 2)).re ∧
      (riemannZeta ((k : ℂ) - 1 / 2)).re ≤ (riemannZeta (3 / 2 : ℂ)).re := by
  set s : ℝ := (k : ℝ) - 1 / 2
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs32 : (3 / 2 : ℝ) ≤ s := by dsimp [s]; linarith
  have hs1 : 1 < s := by linarith
  have hcast_s : ((k : ℂ) - 1 / 2) = (s : ℂ) := by dsimp [s]; push_cast; ring
  have hcast_32 : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast_s, hcast_32]
  have hsum_s := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs1
  have hsum_32 :=
    TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (by norm_num : (1 : ℝ) < 3 / 2)
  refine ⟨by rw [← hsum_s.tsum_eq]; exact tsum_nonneg fun _ ↦ by positivity,
    hasSum_le (fun m ↦ ?_) hsum_s hsum_32⟩
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith)

/-- The infinite series defining `alternatingSqrtConst` is absolutely summable over $k \ge 1$. -/
theorem summable_alternatingSqrtConst_term :
    Summable (fun k : {k : ℕ // 1 ≤ k} ↦
      (-1 : ℝ) ^ ((k : ℕ) + 1) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
        (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) * (riemannZeta ((k : ℂ) - 1 / 2)).re) := by
  set M : ℝ := max |(riemannZeta (1 / 2 : ℂ)).re| |(riemannZeta (3 / 2 : ℂ)).re|
  have hgeom : Summable (fun k : {k : ℕ // 1 ≤ k} ↦ M * (1 / 2 : ℝ) ^ (k : ℕ)) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M).subtype _
  refine .of_norm_bounded hgeom fun k ↦ ?_
  have hk1 : 1 ≤ (k : ℕ) := k.2
  have h2k_pos : 0 < 2 * (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    linarith
  have hk_denom : 0 < (2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ) := mul_pos h2k_pos (by positivity)
  have hzeta : |(riemannZeta ((k : ℂ) - 1 / 2)).re| ≤ M := by
    rcases eq_or_lt_of_le hk1 with h1 | hk2
    · have hk_eq : ((k : ℂ) - 1 / 2) = (1 / 2 : ℂ) := by
        rw [← h1]
        norm_num
      rw [hk_eq]
      exact le_max_left _ _
    · obtain ⟨h0, hle⟩ := riemannZeta_re_nonneg_and_le_three_halves hk2
      exact (abs_of_nonneg h0).trans_le (hle.trans (le_abs_self _ |>.trans (le_max_right _ _)))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos hk_denom, abs_of_nonneg (Nat.cast_nonneg _), one_div, inv_mul_eq_div]
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  calc
    (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
        |(riemannZeta ((k : ℂ) - 1 / 2)).re|
        ≤ (1 / 2 : ℝ) ^ (k : ℕ) * M := by
          gcongr
          exact binomial_div_eight_pow_le hk1
    _ = M * (1 / 2 : ℝ) ^ (k : ℕ) := mul_comm _ _

/-- For every integer $k \ge 1$, the value $\zeta(k - 1/2)$ of the Riemann zeta function is real
(its imaginary part vanishes). -/
theorem riemannZeta_sub_half_im_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    (riemannZeta ((k : ℂ) - 1 / 2)).im = 0 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hcast : ((1 : ℕ) : ℂ) - 1 / 2 = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
    rw [hcast]
    have hne : ((1 / 2 : ℝ) : ℂ) ≠ 1 := by norm_num
    have heta := PaperLib.DirichletEta.dirichletEta_eq_of_ne_one hne
    have hpow : (1 : ℂ) - (2 : ℂ) ^ (1 - ((1 / 2 : ℝ) : ℂ)) =
        ((1 - (2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      have hexp : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
      rw [hexp, ← Complex.ofReal_ofNat, ← Complex.ofReal_cpow zero_le_two, Complex.ofReal_sub,
        Complex.ofReal_one]
    rw [hpow] at heta
    have him := congrArg Complex.im heta
    rw [PaperLib.DirichletEta.dirichletEta_ofReal_im, Complex.im_ofReal_mul] at him
    have h2gt : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
    have hfac_ne : 1 - (2 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := sub_ne_zero.mpr h2gt.ne
    exact (mul_eq_zero.mp him.symm).resolve_left hfac_ne
  · set s : ℝ := (k : ℝ) - 1 / 2
    have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hs1 : 1 < s := by dsimp [s]; linarith
    have hcast : ((k : ℂ) - 1 / 2) = (s : ℂ) := by dsimp [s]; push_cast; ring
    rw [hcast]
    have hζ : riemannZeta (s : ℂ) = ((∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) : ℝ) : ℂ) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs1), Complex.ofReal_tsum]
      congr 1 with n
      rw [Complex.ofReal_cpow (by positivity), one_div, ← Complex.cpow_neg]
      norm_cast
    rw [hζ, Complex.ofReal_im]

/-- Coerced to $\mathbb{C}$, the constant `alternatingSqrtConst` matches the complex series
$1 + \sqrt{2}\sum_{k=1}^{\infty}\frac{(-1)^{k+1}}{(2k-1)8^k}\binom{2k}{k}\zeta(k - \tfrac{1}{2})$
directly on `riemannZeta : ℂ → ℂ`. -/
theorem complexCast_alternatingSqrtConst :
    (alternatingSqrtConst : ℂ) =
      1 + (√2 : ℂ) * ∑' k : {k : ℕ // 1 ≤ k},
        (-1 : ℂ) ^ ((k : ℕ) + 1) / ((2 * (k : ℂ) - 1) * (8 : ℂ) ^ (k : ℕ)) *
          (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℂ) * riemannZeta ((k : ℂ) - 1 / 2) := by
  rw [alternatingSqrtConst_def, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_tsum]
  congr 2
  refine tsum_congr fun k ↦ ?_
  have him := riemannZeta_sub_half_im_eq_zero k.2
  have hre : (((riemannZeta ((k : ℂ) - 1 / 2)).re : ℝ) : ℂ) = riemannZeta ((k : ℂ) - 1 / 2) :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans him.symm)
  push_cast
  rw [hre]

/-! ### Section 2: Pairing and Fractional Binomial Series Identities -/

private lemma sum_Icc_alternating_sqrt_odd (K : ℕ) :
    (∑ j ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ (j + 1) * √(j : ℝ)) =
      1 - ∑ m ∈ Finset.Icc 1 K, (√(2 * (m : ℝ)) - √(2 * (m : ℝ) + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : 2 * (K + 1) + 1 = (2 * K + 2) + 1 := by omega
    have h2 : 2 * K + 2 = (2 * K + 1) + 1 := by omega
    rw [h1, Finset.sum_Icc_succ_top (by omega), h2, Finset.sum_Icc_succ_top (by omega), ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]
    have hp1 : (-1 : ℝ) ^ (2 * K + 1 + 1 + 1) = -1 := by
      rw [show 2 * K + 1 + 1 + 1 = 2 * (K + 1) + 1 by omega, pow_add, pow_mul]
      norm_num
    have hp2 : (-1 : ℝ) ^ (2 * K + 1 + 1 + 1 + 1) = 1 := by
      rw [show 2 * K + 1 + 1 + 1 + 1 = 2 * (K + 2) by omega, pow_mul]
      norm_num
    have hs1 : √(((2 * K + 1 + 1 : ℕ) : ℝ)) = √(2 * ((K + 1 : ℕ) : ℝ)) := by
      congr 1; push_cast; ring
    have hs2 : √(((2 * K + 1 + 1 + 1 : ℕ) : ℝ)) = √(2 * ((K + 1 : ℕ) : ℝ) + 1) := by
      congr 1; push_cast; ring
    rw [hp1, hp2, hs1, hs2]
    ring

/-- For any odd integer $n$, pairing consecutive even and odd indices rewrites
`alternatingSqrtSum n` as $\sqrt{n} - \sqrt{n}\sum_{m=1}^{(n-1)/2}(\sqrt{2m} - \sqrt{2m+1})$. -/
theorem alternatingSqrtSum_eq_paired {n : ℕ} (hn : Odd n) :
    alternatingSqrtSum n =
      √(n : ℝ) - √(n : ℝ) * ∑ m ∈ Finset.Icc 1 ((n - 1) / 2),
        (√(2 * (m : ℝ)) - √(2 * (m : ℝ) + 1)) := by
  obtain ⟨K, rfl⟩ := hn
  have hdiv : (2 * K + 1 - 1) / 2 = K := by omega
  rw [alternatingSqrtSum_def, hdiv]
  have hfactor :
      (∑ j ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ (j + 1) * √((j : ℝ) * ((2 * K + 1 : ℕ) : ℝ))) =
        √((2 * K + 1 : ℕ) : ℝ) *
          ∑ j ∈ Finset.Icc 1 (2 * K + 1), (-1 : ℝ) ^ (j + 1) * √(j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg j)]
    ring
  rw [hfactor, sum_Icc_alternating_sqrt_odd K]
  ring

/-- Factorized form of the odd-$n$ pairing identity:
$\sum_{j=1}^n (-1)^{j+1}\sqrt{jn} = \sqrt{n} - \sqrt{n}\sum_{m=1}^{(n-1)/2}\sqrt{2m}
(1 - \sqrt{1 + (2m)^{-1}})$. -/
theorem alternatingSqrtSum_eq_factorized {n : ℕ} (hn : Odd n) :
    alternatingSqrtSum n =
      √(n : ℝ) - √(n : ℝ) * ∑ m ∈ Finset.Icc 1 ((n - 1) / 2),
        √(2 * (m : ℝ)) * (1 - √(1 + (2 * (m : ℝ))⁻¹)) := by
  rw [alternatingSqrtSum_eq_paired hn]
  congr 2
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    positivity
  have hrad : 2 * (m : ℝ) + 1 = (2 * (m : ℝ)) * (1 + (2 * (m : ℝ))⁻¹) := by
    field_simp [hm_pos.ne']
  rw [hrad, Real.sqrt_mul hm_pos.le]
  ring

/-- Recurrence $(k + 1)\binom{2k+2}{k+1} = 2(2k+1)\binom{2k}{k}$ for central binomial
coefficients. -/
lemma succ_mul_choose_two_mul_succ (k : ℕ) :
    (k + 1) * Nat.choose (2 * k + 2) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 2 * k + 2)
  have hsub1 : 2 * k + 2 - (k + 1) = k + 1 := by omega
  rw [hsub1] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
  have hsub2 : 2 * k - k = k := by omega
  rw [hsub2] at h2
  have hfac : (2 * k + 2).factorial = 2 * (k + 1) * (2 * k + 1) * (2 * k).factorial := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ (2 * k)]
    ring
  have hfac_k : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hpos : 0 < (k + 1) * k.factorial * k.factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) (Nat.factorial_pos k)) (Nat.factorial_pos k)
  apply Nat.mul_right_cancel hpos
  calc
    (k + 1) * Nat.choose (2 * k + 2) (k + 1) * ((k + 1) * k.factorial * k.factorial)
        = Nat.choose (2 * k + 2) (k + 1) * (k + 1).factorial * (k + 1).factorial := by
          rw [hfac_k]; ring
    _ = (2 * k + 2).factorial := h1
    _ = 2 * (k + 1) * (2 * k + 1) * (Nat.choose (2 * k) k * k.factorial * k.factorial) := by
          rw [hfac, ← h2]
    _ = 2 * (2 * k + 1) * Nat.choose (2 * k) k * ((k + 1) * k.factorial * k.factorial) := by
          ring

private lemma ringChoose_half (k : ℕ) :
    Ring.choose (1 / 2 : ℝ) k =
      (-1 : ℝ) ^ k * (Nat.choose (2 * k) k : ℝ) / ((1 - 2 * (k : ℝ)) * (4 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpoch1 := Ring.descPochhammer_eq_factorial_smul_choose (1 / 2 : ℝ) (k + 1)
    have hpoch0 := Ring.descPochhammer_eq_factorial_smul_choose (1 / 2 : ℝ) k
    rw [nsmul_eq_mul] at hpoch1 hpoch0
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one,
      hpoch0] at hpoch1
    have hfk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h1_sub_ne : (1 : ℝ) - 2 * (k : ℝ) ≠ 0 := by
      intro h
      have h' : (2 * k : ℕ) = (1 : ℕ) := by
        have : ((2 * k : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    have h1_sub_succ_ne : (1 : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) ≠ 0 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hstep : Ring.choose (1 / 2 : ℝ) (k + 1) =
        Ring.choose (1 / 2 : ℝ) k * (1 / 2 - (k : ℝ)) / ((k : ℝ) + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hpoch1
      apply mul_left_cancel₀ (mul_ne_zero hk1_ne hfk)
      rw [← hpoch1]
      field_simp [hk1_ne, hfk]
    have hchoose_cast :
        ((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
          2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
      exact_mod_cast succ_mul_choose_two_mul_succ k
    rw [hstep, ih]
    have hpow4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hpow4_succ : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    have hden_l : ((1 - 2 * (k : ℝ)) * (4 : ℝ) ^ k) * ((k : ℝ) + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h1_sub_ne hpow4) hk1_ne
    have hden_r : (1 - 2 * ((k + 1 : ℕ) : ℝ)) * (4 : ℝ) ^ (k + 1) ≠ 0 :=
      mul_ne_zero h1_sub_succ_ne hpow4_succ
    rw [div_mul_eq_mul_div, div_div, div_eq_div_iff hden_l hden_r]
    have hcast_k : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast_k, pow_succ (-1 : ℝ), pow_succ (4 : ℝ)]
    linear_combination
      (-1 : ℝ) ^ k * (1 - 2 * (k : ℝ)) * (4 : ℝ) ^ k * hchoose_cast

/-- Fractional binomial power series for $\sqrt{1 - x}$ on $|x| < 1$:
$\sum_{k=0}^{\infty} \binom{2k}{k}\frac{x^k}{(1 - 2k)4^k} = \sqrt{1 - x}$. -/
theorem hasSum_sqrt_one_sub {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦
      (Nat.choose (2 * k) k : ℝ) * x ^ k / ((1 - 2 * (k : ℝ)) * (4 : ℝ) ^ k)) √(1 - x) := by
  have hy : (-x : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
      Real.norm_eq_abs, abs_neg]
    exact hx
  have hfp := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum hy
  have hval : ((1 : ℝ) + (-x)) ^ (1 / 2 : ℝ) = √(1 - x) := by
    rw [← sub_eq_add_neg, Real.sqrt_eq_rpow]
  rw [zero_add, hval] at hfp
  refine hfp.congr_fun fun k ↦ ?_
  rw [binomialSeries_apply]
  simp only [List.ofFn_const, List.prod_replicate, smul_eq_mul, ringChoose_half k]
  have hpow : (-1 : ℝ) ^ k * (-x) ^ k = x ^ k := by
    rw [← mul_pow]
    ring_nf
  calc
    (Nat.choose (2 * k) k : ℝ) * x ^ k / ((1 - 2 * (k : ℝ)) * (4 : ℝ) ^ k)
        = (Nat.choose (2 * k) k : ℝ) * ((-1 : ℝ) ^ k * (-x) ^ k) /
            ((1 - 2 * (k : ℝ)) * (4 : ℝ) ^ k) := by rw [hpow]
    _ = (-1 : ℝ) ^ k * (Nat.choose (2 * k) k : ℝ) /
          ((1 - 2 * (k : ℝ)) * (4 : ℝ) ^ k) * (-x) ^ k := by ring

/-- Series identity $\sqrt{1 - x} = \sum_{k=0}^{\infty}\binom{2k}{k}\frac{x^k}{(1 - 2k)4^k}$ for
$|x| < 1$. -/
theorem sqrt_one_sub_eq_tsum {x : ℝ} (hx : |x| < 1) :
    √(1 - x) = ∑' k : ℕ,
      (Nat.choose (2 * k) k : ℝ) * x ^ k / ((1 - 2 * (k : ℝ)) * (4 : ℝ) ^ k) :=
  (hasSum_sqrt_one_sub hx).tsum_eq.symm

/-- Canonical equivalence `{k : ℕ // 1 ≤ k} ≃ ℕ` shifting positive indices by `1`. -/
def subtypeGeOneEquivNat : {k : ℕ // 1 ≤ k} ≃ ℕ where
  toFun k := (k : ℕ) - 1
  invFun j := ⟨j + 1, by omega⟩
  left_inv := fun ⟨k, hk⟩ ↦ Subtype.ext (by dsimp; omega)
  right_inv j := Nat.add_sub_cancel j 1

/-- Reindexing an infinite sum over `{k : ℕ // 1 ≤ k}` to `ℕ` via `j ↦ j + 1`. -/
lemma tsum_subtype_ge_one_eq_tsum_succ (g : ℕ → ℝ) :
    (∑' k : {k : ℕ // 1 ≤ k}, g (k : ℕ)) = ∑' j : ℕ, g (j + 1) := by
  rw [← subtypeGeOneEquivNat.tsum_eq]
  refine tsum_congr fun ⟨k, hk⟩ ↦ ?_
  dsimp [subtypeGeOneEquivNat]
  rw [Nat.sub_add_cancel hk]

/-- Reindexing summability over `{k : ℕ // 1 ≤ k}` to `ℕ` via `j ↦ j + 1`. -/
lemma summable_subtype_ge_one_iff_succ (g : ℕ → ℝ) :
    Summable (fun k : {k : ℕ // 1 ≤ k} ↦ g (k : ℕ)) ↔ Summable (fun j : ℕ ↦ g (j + 1)) := by
  rw [← subtypeGeOneEquivNat.summable_iff]
  refine summable_congr fun ⟨k, hk⟩ ↦ ?_
  dsimp [subtypeGeOneEquivNat]
  rw [Nat.sub_add_cancel hk]

/-- For every integer $m \ge 1$, the series
$\sum_{k=1}^{\infty} \frac{1}{2k - 1}\binom{2k}{k}\left(\frac{-1}{8m}\right)^k$ converges to
$1 - \sqrt{1 + (2m)^{-1}}$. -/
theorem hasSum_one_sub_sqrt_one_add_inv_two_mul {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : {k : ℕ // 1 ≤ k} ↦
      1 / (2 * (k : ℝ) - 1) * (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
        (-1 / (8 * (m : ℝ))) ^ (k : ℕ))
      (1 - √(1 + (2 * (m : ℝ))⁻¹)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hx : |-(2 * (m : ℝ))⁻¹| < 1 := by
    rw [abs_neg, abs_of_pos (by positivity), inv_lt_one_iff₀]
    right
    linarith
  have h0 := hasSum_sqrt_one_sub hx
  rw [sub_neg_eq_add] at h0
  have hshift := (hasSum_nat_add_iff' 1).mpr h0
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, Nat.choose_zero_right, Nat.cast_one,
    pow_zero, mul_one, CharP.cast_eq_zero, sub_zero, div_one] at hshift
  have hneg := hshift.neg
  have hval : -(√(1 + (2 * (m : ℝ))⁻¹) - 1) = 1 - √(1 + (2 * (m : ℝ))⁻¹) := by ring
  rw [hval] at hneg
  rw [← subtypeGeOneEquivNat.hasSum_iff] at hneg
  refine hneg.congr_fun fun k ↦ ?_
  have hk_sub : (k : ℕ) - 1 + 1 = (k : ℕ) := Nat.sub_add_cancel k.2
  dsimp [subtypeGeOneEquivNat]
  rw [hk_sub]
  have h2k_ne : (2 * (k : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr k.2
    linarith
  have h1_2k : (1 : ℝ) - 2 * (k : ℝ) = -(2 * (k : ℝ) - 1) := by ring
  have hpow : (-(2 * (m : ℝ))⁻¹) ^ (k : ℕ) / (4 : ℝ) ^ (k : ℕ) =
      (-1 / (8 * (m : ℝ))) ^ (k : ℕ) := by
    rw [← div_pow]
    congr 1
    field_simp [hm_pos.ne']
    ring
  symm
  calc
    -((Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) * (-(2 * (m : ℝ))⁻¹) ^ (k : ℕ) /
        ((1 - 2 * (k : ℝ)) * (4 : ℝ) ^ (k : ℕ)))
        = 1 / (2 * (k : ℝ) - 1) * (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
            ((-(2 * (m : ℝ))⁻¹) ^ (k : ℕ) / (4 : ℝ) ^ (k : ℕ)) := by
          rw [h1_2k]
          field_simp [h2k_ne]
    _ = 1 / (2 * (k : ℝ) - 1) * (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
          (-1 / (8 * (m : ℝ))) ^ (k : ℕ) := by rw [hpow]

/-- Series identity
$1 - \sqrt{1 + (2m)^{-1}} = \sum_{k=1}^{\infty}\frac{1}{2k - 1}\binom{2k}{k}
\left(\frac{-1}{8m}\right)^k$ for every integer $m \ge 1$. -/
theorem one_sub_sqrt_one_add_inv_two_mul_eq_tsum {m : ℕ} (hm : 1 ≤ m) :
    1 - √(1 + (2 * (m : ℝ))⁻¹) =
      ∑' k : {k : ℕ // 1 ≤ k},
        1 / (2 * (k : ℝ) - 1) * (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
          (-1 / (8 * (m : ℝ))) ^ (k : ℕ) :=
  (hasSum_one_sub_sqrt_one_add_inv_two_mul hm).tsum_eq.symm

/-- Interchanging the finite sum over $1 \le m \le (n - 1)/2$ and the infinite binomial series
expresses the inner sum in terms of zeta partial sums $\sum_{m=1}^{(n-1)/2} m^{-(k - 1/2)}$. -/
theorem sum_sqrt_two_mul_one_sub_eq_tsum (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 ((n - 1) / 2), √(2 * (m : ℝ)) * (1 - √(1 + (2 * (m : ℝ))⁻¹))) =
      √2 * ∑' k : {k : ℕ // 1 ≤ k},
        (-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
          (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
          ∑ m ∈ Finset.Icc 1 ((n - 1) / 2), 1 / (m : ℝ) ^ ((k : ℝ) - 1 / 2) := by
  have hterm :
      ∀ m ∈ Finset.Icc 1 ((n - 1) / 2),
        HasSum (fun k : {k : ℕ // 1 ≤ k} ↦
          √2 * ((-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
            (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
            (1 / (m : ℝ) ^ ((k : ℝ) - 1 / 2))))
          (√(2 * (m : ℝ)) * (1 - √(1 + (2 * (m : ℝ))⁻¹))) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    refine ((hasSum_one_sub_sqrt_one_add_inv_two_mul hm1).mul_left (√(2 * (m : ℝ)))).congr_fun
      fun k ↦ ?_
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (m : ℝ)]
    have hpow : (-1 / (8 * (m : ℝ))) ^ (k : ℕ) =
        (-1 : ℝ) ^ (k : ℕ) / ((8 : ℝ) ^ (k : ℕ) * (m : ℝ) ^ (k : ℕ)) := by
      rw [div_pow, mul_pow]
    have hrpow : (m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ (k : ℕ) =
        1 / (m : ℝ) ^ ((k : ℝ) - 1 / 2) := by
      rw [← Real.rpow_natCast (m : ℝ) (k : ℕ), ← Real.rpow_sub hm_pos,
        show (1 / 2 : ℝ) - (k : ℝ) = -((k : ℝ) - 1 / 2) by ring, Real.rpow_neg hm_pos.le,
        inv_eq_one_div]
    have h2k_ne : (2 * (k : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr k.2
      linarith
    have h8_ne : (8 : ℝ) ^ (k : ℕ) ≠ 0 := by positivity
    have hm_pow_ne : (m : ℝ) ^ (k : ℕ) ≠ 0 := by positivity
    rw [hpow]
    symm
    calc
      √2 * (m : ℝ) ^ (1 / 2 : ℝ) *
          (1 / (2 * (k : ℝ) - 1) * (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
            ((-1 : ℝ) ^ (k : ℕ) / ((8 : ℝ) ^ (k : ℕ) * (m : ℝ) ^ (k : ℕ))))
          = √2 * ((-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
              (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
              ((m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ (k : ℕ))) := by
            field_simp [h2k_ne, h8_ne, hm_pow_ne]
      _ = √2 * ((-1 : ℝ) ^ (k : ℕ) / ((2 * (k : ℝ) - 1) * (8 : ℝ) ^ (k : ℕ)) *
            (Nat.choose (2 * (k : ℕ)) (k : ℕ) : ℝ) *
            (1 / (m : ℝ) ^ ((k : ℝ) - 1 / 2))) := by rw [hrpow]
  have hsum := hasSum_sum hterm
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  congr 1
  ext k
  rw [← Finset.mul_sum, ← Finset.mul_sum]

/-! ### Section 3: Euler–Maclaurin Zeta Partial-Sum Bound -/

open PaperLib.DirichletEta in
private lemma genEulerSeq_dyadic_diff {s : ℝ} (hs1 : s ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    Real.genEulerSeq s (2 * N) - (2 : ℝ) ^ (1 - s) * Real.genEulerSeq s N =
      (∑ n ∈ Finset.range (2 * N), (dirichletEtaTerm (s : ℂ) n).re) +
        (1 - (2 : ℝ) ^ (1 - s)) / (1 - s) := by
  have h2N : 1 ≤ 2 * N := by omega
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  rw [Real.genEulerSeq_of_ne_one hs1 h2N, Real.genEulerSeq_of_ne_one hs1 hN]
  have hpow2N : ((2 * N : ℕ) : ℝ) ^ (1 - s) = (2 : ℝ) ^ (1 - s) * (N : ℝ) ^ (1 - s) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow zero_le_two (Nat.cast_nonneg N)]
  have halt :
      Harmonic.genHarmonic (2 * N) s - (2 : ℝ) ^ (1 - s) * Harmonic.genHarmonic N s =
        ∑ n ∈ Finset.range (2 * N), (dirichletEtaTerm (s : ℂ) n).re := by
    have hrec : ∀ K : ℕ,
        Harmonic.genHarmonic (2 * K) s - (2 : ℝ) ^ (1 - s) * Harmonic.genHarmonic K s =
          ∑ n ∈ Finset.range (2 * K), (dirichletEtaTerm (s : ℂ) n).re := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        have hstep1 : 2 * (K + 1) = 2 * K + 1 + 1 := by omega
        rw [hstep1, Harmonic.genHarmonic_succ, Harmonic.genHarmonic_succ,
          Harmonic.genHarmonic_succ K s, Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
        have heven : (dirichletEtaTerm (s : ℂ) (2 * K)).re =
            ((2 * K + 1 : ℕ) : ℝ) ^ (-s) := by
          rw [dirichletEtaTerm_two_mul]
          have hpos : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := by positivity
          have hc : (2 * (K : ℂ) + 1) = (((2 * K + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
          rw [hc, one_div, ← Complex.cpow_neg, ← Complex.ofReal_neg,
            ← Complex.ofReal_cpow hpos.le, Complex.ofReal_re]
        have hodd : (dirichletEtaTerm (s : ℂ) (2 * K + 1)).re =
            -(((2 * K + 1 + 1 : ℕ) : ℝ) ^ (-s)) := by
          rw [dirichletEtaTerm_two_mul_add_one, Complex.neg_re]
          have hpos : (0 : ℝ) < ((2 * K + 1 + 1 : ℕ) : ℝ) := by positivity
          have hc : (2 * (K : ℂ) + 2) = (((2 * K + 1 + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
          rw [hc, one_div, ← Complex.cpow_neg, ← Complex.ofReal_neg,
            ← Complex.ofReal_cpow hpos.le, Complex.ofReal_re]
        have hscale : (2 : ℝ) ^ (1 - s) * ((K + 1 : ℕ) : ℝ) ^ (-s) =
            2 * ((2 * K + 1 + 1 : ℕ) : ℝ) ^ (-s) := by
          have h2K : ((2 * K + 1 + 1 : ℕ) : ℝ) = 2 * ((K + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [h2K, Real.mul_rpow zero_le_two (by positivity),
            show (1 : ℝ) - s = 1 + (-s) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
          ring
        rw [heven, hodd, mul_add, hscale]
        ring
    exact hrec N
  rw [hpow2N]
  calc
    Harmonic.genHarmonic (2 * N) s - ((2 : ℝ) ^ (1 - s) * (N : ℝ) ^ (1 - s) - 1) / (1 - s) -
        (2 : ℝ) ^ (1 - s) * (Harmonic.genHarmonic N s - ((N : ℝ) ^ (1 - s) - 1) / (1 - s))
        = (Harmonic.genHarmonic (2 * N) s - (2 : ℝ) ^ (1 - s) * Harmonic.genHarmonic N s) +
            (1 - (2 : ℝ) ^ (1 - s)) / (1 - s) := by
          field_simp [h1s_ne]
          ring
    _ = (∑ n ∈ Finset.range (2 * N), (dirichletEtaTerm (s : ℂ) n).re) +
          (1 - (2 : ℝ) ^ (1 - s)) / (1 - s) := by rw [halt]

open PaperLib.DirichletEta in
private lemma genEulerConstant_eq_zeta_add {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    Real.genEulerConstant s = (riemannZeta (s : ℂ)).re + 1 / (1 - s) := by
  have hs_re : 0 < (s : ℂ).re := by simpa using hs
  have hs_c_ne : (s : ℂ) ≠ 1 := by exact_mod_cast hs1
  have ht1 : Tendsto (fun N : ℕ ↦ Real.genEulerSeq s (2 * N)) atTop
      (𝓝 (Real.genEulerConstant s)) :=
    (Real.tendsto_genEulerSeq hs).comp
      (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have htLHS : Tendsto
      (fun N : ℕ ↦ Real.genEulerSeq s (2 * N) - (2 : ℝ) ^ (1 - s) * Real.genEulerSeq s N)
      atTop (𝓝 ((1 - (2 : ℝ) ^ (1 - s)) * Real.genEulerConstant s)) := by
    simpa [sub_mul, one_mul] using
      ht1.sub ((Real.tendsto_genEulerSeq hs).const_mul ((2 : ℝ) ^ (1 - s)))
  have htEtaC := (tendsto_sum_dirichletEtaTerm_of_ne_one hs_re hs_c_ne).comp
    (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have htEtaR : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range (2 * N), (dirichletEtaTerm (s : ℂ) n).re) atTop
      (𝓝 ((1 - (2 : ℝ) ^ (1 - s)) * (riemannZeta (s : ℂ)).re)) := by
    have hre := (Complex.continuous_re.tendsto _).comp htEtaC
    have hpow : (1 : ℂ) - (2 : ℂ) ^ (1 - (s : ℂ)) = ((1 - (2 : ℝ) ^ (1 - s) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_cpow zero_le_two, Complex.ofReal_sub, Complex.ofReal_one]
    rw [Function.comp_def] at hre
    simpa [Complex.re_sum, hpow, Complex.re_ofReal_mul] using hre
  have htRHS := htEtaR.add_const ((1 - (2 : ℝ) ^ (1 - s)) / (1 - s))
  have heq : (1 - (2 : ℝ) ^ (1 - s)) * Real.genEulerConstant s =
      (1 - (2 : ℝ) ^ (1 - s)) * (riemannZeta (s : ℂ)).re +
        (1 - (2 : ℝ) ^ (1 - s)) / (1 - s) := by
    refine tendsto_nhds_unique htLHS (htRHS.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (genEulerSeq_dyadic_diff hs1 hN).symm
  have hfac_ne : 1 - (2 : ℝ) ^ (1 - s) ≠ 0 := by
    rcases lt_or_gt_of_ne hs1 with hlt | hgt
    · have : (1 : ℝ) < (2 : ℝ) ^ (1 - s) := Real.one_lt_rpow one_lt_two (by linarith)
      linarith
    · have : (2 : ℝ) ^ (1 - s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
      linarith
  apply mul_left_cancel₀ hfac_ne
  rw [heq]
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [h1s_ne]

private noncomputable def zetaTrapRem (s : ℝ) (M : ℕ) : ℝ :=
  (∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) ^ s) -
    (M : ℝ) ^ (1 - s) / (1 - s) - 1 / (2 * (M : ℝ) ^ s)

private lemma tendsto_zetaTrapRem {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    Tendsto (zetaTrapRem s) atTop (𝓝 (riemannZeta (s : ℂ)).re) := by
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hmain : Tendsto
      (fun M : ℕ ↦ (∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) ^ s) - (M : ℝ) ^ (1 - s) / (1 - s))
      atTop (𝓝 (riemannZeta (s : ℂ)).re) := by
    have hE := (Real.tendsto_genEulerSeq hs).sub_const (1 / (1 - s))
    rw [genEulerConstant_eq_zeta_add hs hs1, add_sub_cancel_right] at hE
    refine hE.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [Real.genEulerSeq_of_ne_one hs1 hM, Harmonic.genHarmonic_def]
    have hsum_eq : (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-s)) =
        ∑ m ∈ Finset.Icc 1 M, 1 / (m : ℝ) ^ s := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_pos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [Real.rpow_neg hm_pos, inv_eq_one_div]
    rw [hsum_eq]
    field_simp [h1s_ne]
    ring
  have hhalf : Tendsto (fun M : ℕ ↦ 1 / (2 * (M : ℝ) ^ s)) atTop (𝓝 0) := by
    have hr : Tendsto (fun M : ℕ ↦ (M : ℝ) ^ (-s)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
    have hr' := hr.const_mul (1 / 2 : ℝ)
    rw [mul_zero] at hr'
    refine hr'.congr fun M ↦ ?_
    rw [Real.rpow_neg (Nat.cast_nonneg M)]
    ring
  have hsub := hmain.sub hhalf
  rw [sub_zero] at hsub
  exact hsub.congr fun _ ↦ rfl

private lemma zetaTrapRem_succ_sub_bounds {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) {M : ℕ}
    (hM : 1 ≤ M) :
    0 ≤ zetaTrapRem s (M + 1) - zetaTrapRem s M ∧
      zetaTrapRem s (M + 1) - zetaTrapRem s M ≤
        s / 8 * ((M : ℝ) ^ (-(s + 1)) - ((M + 1 : ℕ) : ℝ) ^ (-(s + 1))) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  let F : ℝ → ℝ := fun t ↦
    (t - 1 / 2) * ((M : ℝ) + t) ^ (-s) - ((M : ℝ) + t) ^ (1 - s) / (1 - s)
  let f' : ℝ → ℝ := fun t ↦ (t - 1 / 2) * (-s * ((M : ℝ) + t) ^ (-s - 1))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f' t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hMt : 0 < (M : ℝ) + t := by linarith [ht.1]
    have hd_add : HasDerivAt (fun x : ℝ ↦ (M : ℝ) + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add (M : ℝ)
    have hd1 : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ ↦ ((M : ℝ) + x) ^ (-s))
        (-s * ((M : ℝ) + t) ^ (-s - 1)) t := by
      simpa using hd_add.rpow (hasDerivAt_const t (-s)) hMt
    have hd3 : HasDerivAt (fun x : ℝ ↦ ((M : ℝ) + x) ^ (1 - s) / (1 - s))
        (((M : ℝ) + t) ^ (-s)) t := by
      have h := (hd_add.rpow (hasDerivAt_const t (1 - s)) hMt).div_const (1 - s)
      convert h using 1
      have hexp : 1 - s - 1 = -s := by ring
      rw [hexp]
      field_simp [h1s_ne]
      ring
    convert (hd1.mul hd2).sub hd3 using 1
    dsimp [f']
    ring
  have hf'_cont : ContinuousOn f' (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have hMt : (M : ℝ) + t ≠ 0 := by linarith [ht.1]
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_id.sub continuousAt_const).mul
      (continuousAt_const.mul
        ((Real.continuousAt_rpow_const _ _ (Or.inl hMt)).comp
          (continuousAt_const.add continuousAt_id)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf'_cont.intervalIntegrable
  have hdiff_eq : zetaTrapRem s (M + 1) - zetaTrapRem s M = F 1 - F 0 := by
    dsimp [zetaTrapRem, F]
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos M)]
    have hMp1 : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
    have hMp0 : (M : ℝ) + 0 = (M : ℝ) := add_zero _
    have hr1 : ((M : ℝ) + 1) ^ (-s) = 1 / ((M : ℝ) + 1) ^ s := by
      rw [Real.rpow_neg (by positivity), inv_eq_one_div]
    have hr0 : (M : ℝ) ^ (-s) = 1 / (M : ℝ) ^ s := by
      rw [Real.rpow_neg hM_pos.le, inv_eq_one_div]
    rw [hMp1, hMp0, hr1, hr0]
    have hp1 : ((M : ℝ) + 1) ^ s ≠ 0 := by positivity
    have hp0 : (M : ℝ) ^ s ≠ 0 := by positivity
    field_simp [h1s_ne, hp1, hp0]
    ring
  have hint_left : IntervalIntegrable f' MeasureTheory.volume (0 : ℝ) (1 / 2) := by
    refine ContinuousOn.intervalIntegrable (hf'_cont.mono ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right (by norm_num)
  have hint_right : IntervalIntegrable f' MeasureTheory.volume (1 / 2 : ℝ) 1 := by
    refine ContinuousOn.intervalIntegrable (hf'_cont.mono ?_)
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_left (by norm_num)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
  have hreflect : (∫ t in (1 / 2 : ℝ)..1, f' t) =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), f' (1 - t) := by
    have hcomp := intervalIntegral.integral_comp_sub_left f' (1 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
    have hsub1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [sub_zero, hsub1] at hcomp
    exact hcomp.symm
  let g : ℝ → ℝ := fun t ↦
    s * (1 / 2 - t) * (((M : ℝ) + t) ^ (-(s + 1)) - ((M : ℝ) + 1 - t) ^ (-(s + 1)))
  have hg_cont : ContinuousOn g (Set.uIcc (0 : ℝ) (1 / 2)) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    have h1 : (M : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h2 : (M : ℝ) + 1 - t ≠ 0 := by linarith [ht.2]
    refine ContinuousAt.continuousWithinAt ?_
    exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).mul
      (((Real.continuousAt_rpow_const _ _ (Or.inl h1)).comp
          (continuousAt_const.add continuousAt_id)).sub
        ((Real.continuousAt_rpow_const _ _ (Or.inl h2)).comp
          ((continuousAt_const.add continuousAt_const).sub continuousAt_id)))
  have hint_sub : IntervalIntegrable (fun t : ℝ ↦ f' (1 - t)) MeasureTheory.volume (0 : ℝ)
      (1 / 2) := by
    refine ContinuousOn.intervalIntegrable (hf'_cont.comp
      (continuousOn_const.sub continuousOn_id) fun t ht ↦ ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    rw [Set.uIcc_of_le zero_le_one]
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hfold : (∫ t in (0 : ℝ)..1, f' t) = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), g t := by
    rw [← hsplit, hreflect, ← intervalIntegral.integral_add hint_left hint_sub]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [f', g]
    have hexp : -s - 1 = -(s + 1) := by ring
    have harg : (M : ℝ) + (1 - t) = (M : ℝ) + 1 - t := by ring
    rw [hexp, harg]
    ring
  rw [hdiff_eq, ← hftc, hfold]
  set C_M : ℝ := (M : ℝ) ^ (-(s + 1)) - ((M + 1 : ℕ) : ℝ) ^ (-(s + 1))
  have hpointwise : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 ≤ g t ∧ g t ≤ s * (1 / 2 - t) * C_M := by
    intro t ht
    have h12 : 0 ≤ 1 / 2 - t := by linarith [ht.2]
    have hMt_le : (M : ℝ) + t ≤ (M : ℝ) + 1 - t := by linarith [ht.2]
    have hMt_pos : 0 < (M : ℝ) + t := by linarith [ht.1]
    have hM1t_le : (M : ℝ) + 1 - t ≤ ((M + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; linarith [ht.1]
    have hM_le_Mt : (M : ℝ) ≤ (M : ℝ) + t := by linarith [ht.1]
    have hexp_neg : -(s + 1) ≤ 0 := by linarith
    have hlow_rpow : ((M : ℝ) + 1 - t) ^ (-(s + 1)) ≤ ((M : ℝ) + t) ^ (-(s + 1)) :=
      Real.rpow_le_rpow_of_nonpos hMt_pos hMt_le hexp_neg
    have hup1 : ((M : ℝ) + t) ^ (-(s + 1)) ≤ (M : ℝ) ^ (-(s + 1)) :=
      Real.rpow_le_rpow_of_nonpos hM_pos hM_le_Mt hexp_neg
    have hup2 : ((M + 1 : ℕ) : ℝ) ^ (-(s + 1)) ≤ ((M : ℝ) + 1 - t) ^ (-(s + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [ht.2]) hM1t_le hexp_neg
    have hdiff_nonneg : 0 ≤ ((M : ℝ) + t) ^ (-(s + 1)) - ((M : ℝ) + 1 - t) ^ (-(s + 1)) :=
      sub_nonneg.mpr hlow_rpow
    have hdiff_le : ((M : ℝ) + t) ^ (-(s + 1)) - ((M : ℝ) + 1 - t) ^ (-(s + 1)) ≤ C_M := by
      dsimp [C_M]; linarith
    refine ⟨mul_nonneg (mul_nonneg hs.le h12) hdiff_nonneg, ?_⟩
    exact mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg hs.le h12)
  have hint_lin : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), s * (1 / 2 - t) * C_M) = s / 8 * C_M := by
    have hfun : (fun t : ℝ ↦ s * (1 / 2 - t) * C_M) =
        fun t : ℝ ↦ (s * C_M / 2) - (s * C_M) * t := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_id.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_id]
    simp only [smul_eq_mul]
    ring
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ (hpointwise t ht).1, ?_⟩
  rw [← hint_lin]
  exact intervalIntegral.integral_mono_on (by norm_num) hg_cont.intervalIntegrable
    (Continuous.intervalIntegrable (by continuity) _ _) fun t ht ↦ (hpointwise t ht).2

private lemma zetaTrapRem_telescope_bounds {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) {N : ℕ}
    (hN : 1 ≤ N) (K : ℕ) :
    0 ≤ zetaTrapRem s (N + K) - zetaTrapRem s N ∧
      zetaTrapRem s (N + K) - zetaTrapRem s N ≤
        s / 8 * ((N : ℝ) ^ (-(s + 1)) - ((N + K : ℕ) : ℝ) ^ (-(s + 1))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hNK : 1 ≤ N + K := by omega
    obtain ⟨h0, hle⟩ := zetaTrapRem_succ_sub_bounds hs hs1 hNK
    rw [Nat.add_succ]
    refine ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- Uniform Euler–Maclaurin trapezoid remainder bound for partial sums of $\zeta(s)$: for every
real $s > 0$ with $s \ne 1$ and every integer $N \ge 1$,
$$\left|\sum_{m=1}^N \frac{1}{m^s} - \left(\mathrm{Re}\,\zeta(s) + \frac{N^{1-s}}{1 - s} +
  \frac{1}{2 N^s}\right)\right| \le \frac{s}{8 N^{s+1}}.$$ -/
theorem abs_sum_rpow_neg_sub_zeta_le {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) {N : ℕ}
    (hN : 1 ≤ N) :
    |(∑ m ∈ Finset.Icc 1 N, 1 / (m : ℝ) ^ s) -
      ((riemannZeta (s : ℂ)).re + (N : ℝ) ^ (1 - s) / (1 - s) + 1 / (2 * (N : ℝ) ^ s))| ≤
      s / (8 * (N : ℝ) ^ (s + 1)) := by
  have hshift : Tendsto (fun K : ℕ ↦ zetaTrapRem s (N + K)) atTop
      (𝓝 (riemannZeta (s : ℂ)).re) := by
    simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat N).mpr (tendsto_zetaTrapRem hs hs1)
  have hlim_diff : Tendsto (fun K : ℕ ↦ zetaTrapRem s (N + K) - zetaTrapRem s N) atTop
      (𝓝 ((riemannZeta (s : ℂ)).re - zetaTrapRem s N)) :=
    hshift.sub_const _
  have hnonneg : 0 ≤ (riemannZeta (s : ℂ)).re - zetaTrapRem s N :=
    ge_of_tendsto hlim_diff (Eventually.of_forall fun K ↦
      (zetaTrapRem_telescope_bounds hs hs1 hN K).1)
  have hupper : (riemannZeta (s : ℂ)).re - zetaTrapRem s N ≤
      s / 8 * (N : ℝ) ^ (-(s + 1)) := by
    refine le_of_tendsto hlim_diff (Eventually.of_forall fun K ↦ ?_)
    have hpos : 0 ≤ ((N + K : ℕ) : ℝ) ^ (-(s + 1)) := by positivity
    have ht := (zetaTrapRem_telescope_bounds hs hs1 hN K).2
    nlinarith
  have hrew : (∑ m ∈ Finset.Icc 1 N, 1 / (m : ℝ) ^ s) -
      ((riemannZeta (s : ℂ)).re + (N : ℝ) ^ (1 - s) / (1 - s) + 1 / (2 * (N : ℝ) ^ s)) =
      -((riemannZeta (s : ℂ)).re - zetaTrapRem s N) := by
    dsimp [zetaTrapRem]
    ring
  rw [hrew, abs_neg, abs_of_nonneg hnonneg]
  have hrpow : (N : ℝ) ^ (-(s + 1)) = 1 / (N : ℝ) ^ (s + 1) := by
    rw [Real.rpow_neg (Nat.cast_nonneg N), inv_eq_one_div]
  calc
    (riemannZeta (s : ℂ)).re - zetaTrapRem s N
        ≤ s / 8 * (N : ℝ) ^ (-(s + 1)) := hupper
    _ = s / (8 * (N : ℝ) ^ (s + 1)) := by rw [hrpow]; ring

/-- Asymptotic $O(N^{-(s+1)})$ form of the Euler–Maclaurin zeta partial-sum expansion for $s > 0$,
$s \ne 1$. -/
theorem isBigO_sum_rpow_neg_sub_zeta {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1) :
    (fun N : ℕ ↦
      (∑ m ∈ Finset.Icc 1 N, 1 / (m : ℝ) ^ s) -
        ((riemannZeta (s : ℂ)).re + (N : ℝ) ^ (1 - s) / (1 - s) + 1 / (2 * (N : ℝ) ^ s)))
      =O[Filter.atTop]
      (fun N : ℕ ↦ 1 / (N : ℝ) ^ (s + 1)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨s / 8, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hpos : 0 ≤ 1 / (N : ℝ) ^ (s + 1) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos]
  refine (abs_sum_rpow_neg_sub_zeta_le hs hs1 hN).trans_eq ?_
  ring

end Papers.arxiv_2510_26291

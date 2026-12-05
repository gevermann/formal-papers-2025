module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "On Some Series Involving the Central Binomial Coefficients", arXiv:2505.11575 (v1),
   https://arxiv.org/abs/2505.11575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2505_11575.MainSeries

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Trigonometric Central-Binomial Series and Special-Angle Evaluations

This module formalizes the trigonometric central-binomial power series and special-angle
evaluations at $\varphi = \pi / 6$ and $\varphi = \pi / 8$ from Section 2 of Adegoke, Frontczak,
and Goy (`arXiv:2505.11575v1`), proved under standard Lean axioms:

* Odd-denominator trigonometric central-binomial series in $\tan^n \varphi$ with sign patterns
  $(-1)^{\lceil n/2 \rceil}$ and $(-1)^{\lfloor n/2 \rfloor}$, proved in three forms: the verbatim
  real $\mathrm{sgn}\,\varphi$ formulas on $(0, \pi / 4]$, the unified principal-branch complex
  $\mathrm{sgn}\,\varphi$ formulas across all $0 < |\varphi| \le \pi / 4$ (where the removable
  singularity of $\cot\varphi$ at $\varphi = 0$ has value $1$), and explicit real formulas across
  the full closed interval $[-\pi / 4, \pi / 4]$.
* Unweighted trigonometric central-binomial series in $\tan^n \varphi$ on $(-\pi / 4, \pi / 4)$,
  together with ordered partial-sum convergence across $[-\pi / 4, \pi / 4]$.
* Weighted trigonometric central-binomial series in $n \tan^n \varphi$ on $(-\pi / 4, \pi / 4)$,
  together with endpoint divergence of partial sums at $|\varphi| = \pi / 4$.
* Exact nested-radical evaluations of sine, cosine, tangent, and cotangent at $\pi / 8$,
  $\pi / 16$, and $\pi / 12$, and the six resulting numerical central-binomial series involving
  $4\sqrt{3}$ and $4\delta$ (where $\delta = 1 + \sqrt{2}$ is the silver ratio).

## Main declarations

* `hasSum_ceil_centralBinom_div_odd_tan_of_pos`, `tsum_ceil_centralBinom_div_odd_tan_of_pos`,
  `hasSum_floor_centralBinom_div_odd_tan_of_pos`, `tsum_floor_centralBinom_div_odd_tan_of_pos`,
  `hasSum_ceil_centralBinom_div_odd_tan`, `tsum_ceil_centralBinom_div_odd_tan`,
  `hasSum_floor_centralBinom_div_odd_tan`, `tsum_floor_centralBinom_div_odd_tan`,
  `hasSum_ofReal_ceil_centralBinom_div_odd_tan`, `tsum_ofReal_ceil_centralBinom_div_odd_tan`,
  `hasSum_ofReal_floor_centralBinom_div_odd_tan`, `tsum_ofReal_floor_centralBinom_div_odd_tan`.
* `hasSum_ceil_centralBinom_tan`, `tsum_ceil_centralBinom_tan`,
  `tendsto_sum_ceil_centralBinom_tan`, `hasSum_floor_centralBinom_tan`,
  `tsum_floor_centralBinom_tan`, `tendsto_sum_floor_centralBinom_tan`.
* `hasSum_ceil_mul_centralBinom_tan`, `tsum_ceil_mul_centralBinom_tan`,
  `hasSum_ceil_mul_centralBinom_tan_succ`, `tsum_ceil_mul_centralBinom_tan_succ`,
  `tsum_ceil_mul_centralBinom_tan_pi_div_six_ne`, `hasSum_floor_mul_centralBinom_tan`,
  `tsum_floor_mul_centralBinom_tan`, `hasSum_floor_mul_centralBinom_tan_succ`,
  `tsum_floor_mul_centralBinom_tan_succ`,
  `not_tendsto_sum_Icc_ceil_mul_centralBinom_tan_of_abs_eq`,
  `not_tendsto_sum_Icc_floor_mul_centralBinom_tan_of_abs_eq`.
* `sin_pi_div_eight`, `sin_pi_div_eight_eq_sqrt_div_four`, `sin_pi_div_eight_ne_sqrt_div_two`,
  `cos_pi_div_eight`, `cos_pi_div_eight_eq_sqrt_div_four`, `cos_pi_div_eight_ne_sqrt_div_two`,
  `sin_pi_div_sixteen`, `cos_pi_div_sixteen`, `sin_pi_div_twelve`, `cos_pi_div_twelve`,
  `tan_pi_div_twelve`, `tan_pi_div_eight`, `cot_pi_div_eight`, `tan_pi_div_sixteen`.
* `hasSum_ceil_centralBinom_div_odd_four_mul_sqrt_three`,
  `tsum_ceil_centralBinom_div_odd_four_mul_sqrt_three`,
  `hasSum_ceil_centralBinom_four_mul_sqrt_three`, `tsum_ceil_centralBinom_four_mul_sqrt_three`,
  `hasSum_ceil_mul_centralBinom_four_mul_sqrt_three`,
  `tsum_ceil_mul_centralBinom_four_mul_sqrt_three`,
  `hasSum_ceil_centralBinom_div_odd_four_mul_silverRatio`,
  `tsum_ceil_centralBinom_div_odd_four_mul_silverRatio`,
  `hasSum_ceil_centralBinom_four_mul_silverRatio`, `tsum_ceil_centralBinom_four_mul_silverRatio`,
  `hasSum_ceil_mul_centralBinom_four_mul_silverRatio`,
  `tsum_ceil_mul_centralBinom_four_mul_silverRatio`,
  `tsum_ceil_mul_centralBinom_four_mul_silverRatio_ne`.

## Source correspondence

* Section 2, p. 5, Theorem 7 (`\label{trigo}`): `hasSum_ceil_centralBinom_div_odd_tan_of_pos`
  through `not_tendsto_sum_Icc_floor_mul_centralBinom_tan_of_abs_eq`.
* Section 2, pp. 5–6, Example 8: `sin_pi_div_eight` through
  `tsum_ceil_mul_centralBinom_four_mul_silverRatio_ne`.
-/

public section

noncomputable section

open Filter
open scoped Topology Real

namespace Papers.arxiv_2505_11575

/-! ### Half-angle, tangent, and cotangent helpers on $[-\pi/4, \pi/4]$ -/

private lemma cos_pos_of_abs_le_pi_div_four {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4) : 0 < Real.cos φ := by
  obtain ⟨h1, h2⟩ := abs_le.mp hφ
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma cos_half_pos_of_abs_le_pi_div_four {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4) :
    0 < Real.cos (φ / 2) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hφ
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma mem_Ioo_pi_div_two_of_abs_le_pi_div_four {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4) :
    φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hφ
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma pi_div_four_mem_Ioo_pi_div_two :
    Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma neg_pi_div_four_mem_Ioo_pi_div_two :
    -(Real.pi / 4) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma abs_tan_le_one_of_abs_le_pi_div_four {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4) :
    |Real.tan φ| ≤ 1 := by
  have hm := mem_Ioo_pi_div_two_of_abs_le_pi_div_four hφ
  obtain ⟨h1, h2⟩ := abs_le.mp hφ
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h := Real.strictMonoOn_tan.monotoneOn neg_pi_div_four_mem_Ioo_pi_div_two hm h1
    rwa [Real.tan_neg, Real.tan_pi_div_four] at h
  · have h := Real.strictMonoOn_tan.monotoneOn hm pi_div_four_mem_Ioo_pi_div_two h2
    rwa [Real.tan_pi_div_four] at h

private lemma abs_tan_lt_one_of_abs_lt_pi_div_four {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    |Real.tan φ| < 1 := by
  have hm := mem_Ioo_pi_div_two_of_abs_le_pi_div_four hφ.le
  obtain ⟨h1, h2⟩ := abs_lt.mp hφ
  refine abs_lt.mpr ⟨?_, ?_⟩
  · have h := Real.strictMonoOn_tan neg_pi_div_four_mem_Ioo_pi_div_two hm (by linarith)
    rwa [Real.tan_neg, Real.tan_pi_div_four] at h
  · have h := Real.strictMonoOn_tan hm pi_div_four_mem_Ioo_pi_div_two h2
    rwa [Real.tan_pi_div_four] at h

private lemma abs_tan_eq_one_of_abs_eq_pi_div_four {φ : ℝ} (hφ : |φ| = Real.pi / 4) :
    |Real.tan φ| = 1 := by
  rcases abs_eq (by positivity : (0 : ℝ) ≤ Real.pi / 4) |>.mp hφ with rfl | rfl <;>
    simp [Real.tan_pi_div_four]

private lemma one_add_tan_sq_eq_inv_cos_sq {φ : ℝ} (hc : Real.cos φ ≠ 0) :
    1 + Real.tan φ ^ 2 = 1 / Real.cos φ ^ 2 := by
  rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hc]; linarith [Real.cos_sq_add_sin_sq φ]

private lemma sqrt_one_add_tan_sq {φ : ℝ} (hc : 0 < Real.cos φ) :
    Real.sqrt (1 + Real.tan φ ^ 2) = 1 / Real.cos φ := by
  rw [one_add_tan_sq_eq_inv_cos_sq hc.ne', one_div, ← inv_pow,
    Real.sqrt_sq (inv_pos.mpr hc).le, one_div]

private lemma neg_one_ceil_mul_neg_one_pow' (n : ℕ) :
    (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) := by
  rw [neg_one_zpow_ceil_half, neg_one_zpow_floor_half, ← pow_add]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show (2 * k + 1) / 2 + 2 * k = 2 * k + k by omega, show (2 * k) / 2 = k by omega,
      pow_add, Even.neg_one_pow ⟨k, by ring⟩, one_mul]
  · rw [show (2 * k + 1 + 1) / 2 + (2 * k + 1) = 2 * (k + 1) + k by omega,
      show (2 * k + 1) / 2 = k by omega, pow_add, Even.neg_one_pow ⟨k + 1, by ring⟩, one_mul]

private lemma neg_one_floor_mul_neg_one_pow' (n : ℕ) :
    (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) := by
  rw [← neg_one_ceil_mul_neg_one_pow', mul_assoc, ← pow_add, Even.neg_one_pow ⟨n, by ring⟩, mul_one]

private lemma cot_neg_eq (x : ℝ) : Real.cot (-x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

/-! ### Odd-denominator trigonometric central-binomial series -/

private lemma tan_pos_of_pos_le_pi_div_four {φ : ℝ} (h0 : 0 < φ) (hφ : φ ≤ Real.pi / 4) :
    0 < Real.tan φ := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))
    (cos_pos_of_abs_le_pi_div_four (abs_le.mpr ⟨by linarith, hφ⟩))

private lemma sqrt_tan_div_sqrt_one_add {φ : ℝ} (h0 : 0 < φ) (hφ : φ ≤ Real.pi / 4) :
    Real.sqrt (Real.tan φ) / Real.sqrt (1 + Real.sqrt (1 + Real.tan φ ^ 2)) =
      Real.sqrt (Real.tan (φ / 2)) := by
  have habs : |φ| ≤ Real.pi / 4 := abs_le.mpr ⟨by linarith, hφ⟩
  have hc : 0 < Real.cos φ := cos_pos_of_abs_le_pi_div_four habs
  have hch : 0 < Real.cos (φ / 2) := cos_half_pos_of_abs_le_pi_div_four habs
  rw [← Real.sqrt_div (tan_pos_of_pos_le_pi_div_four h0 hφ).le, sqrt_one_add_tan_sq hc]; congr 1
  have hphi : φ = 2 * (φ / 2) := by ring
  have hsin : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    conv_lhs => rw [hphi, Real.sin_two_mul]
  have hcos : 1 + Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 := by
    have := Real.cos_two_mul (φ / 2); rw [← hphi] at this; linarith
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]; field_simp [hc.ne', hch.ne']
  rw [hsin, show Real.cos φ + 1 = 1 + Real.cos φ by ring, hcos]; ring

private lemma sqrt_two_div_sqrt_tan {φ : ℝ} (h0 : 0 < φ) (hφ : φ ≤ Real.pi / 4) :
    Real.sqrt 2 / Real.sqrt (Real.tan φ) = Real.sign φ * Real.sqrt (2 * Real.cot φ) := by
  have hc : 0 < Real.cos φ := cos_pos_of_abs_le_pi_div_four (abs_le.mpr ⟨by linarith, hφ⟩)
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  rw [Real.sign_of_pos h0, one_mul, ← Real.sqrt_div zero_le_two]; congr 1
  rw [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin]; field_simp [hc.ne', hs.ne']

private lemma hasSum_signed_centralBinom_div_odd_tan_of_pos {s : ℕ → ℝ} {g : ℝ → ℝ} {φ : ℝ}
    (h0 : 0 < φ) (hφ : φ ≤ Real.pi / 4)
    (hser : ∀ {x : ℝ}, |x| ≤ 1 → HasSum (fun n : ℕ ↦ s n * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * x ^ (2 * n + 1))
      (Real.sqrt 2 * g (x / Real.sqrt (1 + Real.sqrt (1 + x ^ 4))))) :
    HasSum (fun n : ℕ ↦ s n * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * Real.tan φ ^ n)
      (Real.sign φ * Real.sqrt (2 * Real.cot φ) * g (Real.sqrt (Real.tan (φ / 2)))) := by
  have habs : |φ| ≤ Real.pi / 4 := abs_le.mpr ⟨by linarith, hφ⟩
  have ht_pos : 0 < Real.tan φ := tan_pos_of_pos_le_pi_div_four h0 hφ
  set x : ℝ := Real.sqrt (Real.tan φ)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr ht_pos
  have hx_abs : |x| ≤ 1 := by
    rw [abs_of_pos hx_pos]
    exact Real.sqrt_le_one.mpr (abs_le.mp (abs_tan_le_one_of_abs_le_pi_div_four habs)).2
  have hx_sq : x ^ 2 = Real.tan φ := Real.sq_sqrt ht_pos.le
  have hx_four : x ^ 4 = Real.tan φ ^ 2 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx_sq]
  have hmain := (hser hx_abs).div_const x
  rw [mul_div_right_comm, hx_four, sqrt_tan_div_sqrt_one_add h0 hφ,
    sqrt_two_div_sqrt_tan h0 hφ] at hmain
  refine hmain.congr_fun fun n ↦ ?_
  rw [pow_succ x (2 * n), pow_mul x 2 n, hx_sq, ← mul_assoc,
    mul_div_cancel_right₀ _ hx_pos.ne']

/-- Ceiling-signed odd-denominator trigonometric central-binomial series on $(0, \pi / 4]$ in
`HasSum` form. -/
theorem hasSum_ceil_centralBinom_div_odd_tan_of_pos {φ : ℝ} (h0 : 0 < φ) (hφ : φ ≤ Real.pi / 4) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * Real.tan φ ^ n)
      (Real.sign φ * Real.sqrt (2 * Real.cot φ) * Real.arctan (Real.sqrt (Real.tan (φ / 2)))) :=
  hasSum_signed_centralBinom_div_odd_tan_of_pos h0 hφ hasSum_ceil_centralBinom_div_odd

/-- `tsum` form of `hasSum_ceil_centralBinom_div_odd_tan_of_pos` on $(0, \pi / 4]$. -/
theorem tsum_ceil_centralBinom_div_odd_tan_of_pos {φ : ℝ} (h0 : 0 < φ) (hφ : φ ≤ Real.pi / 4) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * Real.tan φ ^ n) =
      Real.sign φ * Real.sqrt (2 * Real.cot φ) * Real.arctan (Real.sqrt (Real.tan (φ / 2))) :=
  (hasSum_ceil_centralBinom_div_odd_tan_of_pos h0 hφ).tsum_eq

/-- Floor-signed odd-denominator trigonometric central-binomial series on $(0, \pi / 4]$ in
`HasSum` form. -/
theorem hasSum_floor_centralBinom_div_odd_tan_of_pos {φ : ℝ} (h0 : 0 < φ) (hφ : φ ≤ Real.pi / 4) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * Real.tan φ ^ n)
      (Real.sign φ * Real.sqrt (2 * Real.cot φ) * Real.artanh (Real.sqrt (Real.tan (φ / 2)))) :=
  hasSum_signed_centralBinom_div_odd_tan_of_pos h0 hφ hasSum_floor_centralBinom_div_odd

/-- `tsum` form of `hasSum_floor_centralBinom_div_odd_tan_of_pos` on $(0, \pi / 4]$. -/
theorem tsum_floor_centralBinom_div_odd_tan_of_pos {φ : ℝ} (h0 : 0 < φ) (hφ : φ ≤ Real.pi / 4) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * Real.tan φ ^ n) =
      Real.sign φ * Real.sqrt (2 * Real.cot φ) * Real.artanh (Real.sqrt (Real.tan (φ / 2))) :=
  (hasSum_floor_centralBinom_div_odd_tan_of_pos h0 hφ).tsum_eq

/-- Unified all-sign ceiling-signed odd-denominator trigonometric central-binomial series across
all $|\varphi| \le \pi / 4$ in `HasSum` form. -/
theorem hasSum_ceil_centralBinom_div_odd_tan {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * Real.tan φ ^ n)
      (if φ = 0 then 1
       else if 0 < φ then Real.sqrt (2 * Real.cot φ) * Real.arctan (Real.sqrt (Real.tan (φ / 2)))
       else Real.sqrt (-2 * Real.cot φ) * Real.artanh (Real.sqrt (-Real.tan (φ / 2)))) := by
  split_ifs with hzero hpos
  · subst hzero
    convert hasSum_single (0 : ℕ) (fun n hn ↦ ?_) using 1
    · norm_num
    · simp [Real.tan_zero, zero_pow hn]
  · have h := hasSum_ceil_centralBinom_div_odd_tan_of_pos hpos (abs_le.mp hφ).2
    rwa [Real.sign_of_pos hpos, one_mul] at h
  · have hpsi_pos : 0 < -φ := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hzero)
    have h := hasSum_floor_centralBinom_div_odd_tan_of_pos hpsi_pos
      (by linarith [(abs_le.mp hφ).1])
    rw [Real.sign_of_pos hpsi_pos, one_mul, cot_neg_eq,
      show 2 * -Real.cot φ = -2 * Real.cot φ by ring,
      show (-φ) / 2 = -(φ / 2) by ring, Real.tan_neg (φ / 2)] at h
    refine h.congr_fun fun n ↦ ?_
    rw [show Real.tan φ ^ n = (-1 : ℝ) ^ n * Real.tan (-φ) ^ n by
      rw [Real.tan_neg, ← mul_pow]; congr 1; ring, ← neg_one_ceil_mul_neg_one_pow']; ring

/-- `tsum` form of `hasSum_ceil_centralBinom_div_odd_tan` on $[-\pi / 4, \pi / 4]$. -/
theorem tsum_ceil_centralBinom_div_odd_tan {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * Real.tan φ ^ n) =
      if φ = 0 then 1
      else if 0 < φ then Real.sqrt (2 * Real.cot φ) * Real.arctan (Real.sqrt (Real.tan (φ / 2)))
      else Real.sqrt (-2 * Real.cot φ) * Real.artanh (Real.sqrt (-Real.tan (φ / 2))) :=
  (hasSum_ceil_centralBinom_div_odd_tan hφ).tsum_eq

/-- Unified all-sign floor-signed odd-denominator trigonometric central-binomial series across
all $|\varphi| \le \pi / 4$ in `HasSum` form. -/
theorem hasSum_floor_centralBinom_div_odd_tan {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * Real.tan φ ^ n)
      (if φ = 0 then 1
       else if 0 < φ then Real.sqrt (2 * Real.cot φ) * Real.artanh (Real.sqrt (Real.tan (φ / 2)))
       else Real.sqrt (-2 * Real.cot φ) * Real.arctan (Real.sqrt (-Real.tan (φ / 2)))) := by
  split_ifs with hzero hpos
  · subst hzero
    convert hasSum_single (0 : ℕ) (fun n hn ↦ ?_) using 1
    · norm_num
    · simp [Real.tan_zero, zero_pow hn]
  · have h := hasSum_floor_centralBinom_div_odd_tan_of_pos hpos (abs_le.mp hφ).2
    rwa [Real.sign_of_pos hpos, one_mul] at h
  · have hpsi_pos : 0 < -φ := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hzero)
    have h := hasSum_ceil_centralBinom_div_odd_tan_of_pos hpsi_pos
      (by linarith [(abs_le.mp hφ).1])
    rw [Real.sign_of_pos hpsi_pos, one_mul, cot_neg_eq,
      show 2 * -Real.cot φ = -2 * Real.cot φ by ring,
      show (-φ) / 2 = -(φ / 2) by ring, Real.tan_neg (φ / 2)] at h
    refine h.congr_fun fun n ↦ ?_
    rw [show Real.tan φ ^ n = (-1 : ℝ) ^ n * Real.tan (-φ) ^ n by
      rw [Real.tan_neg, ← mul_pow]; congr 1; ring, ← neg_one_floor_mul_neg_one_pow']; ring

/-- `tsum` form of `hasSum_floor_centralBinom_div_odd_tan` on $[-\pi / 4, \pi / 4]$. -/
theorem tsum_floor_centralBinom_div_odd_tan {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * Real.tan φ ^ n) =
      if φ = 0 then 1
      else if 0 < φ then Real.sqrt (2 * Real.cot φ) * Real.artanh (Real.sqrt (Real.tan (φ / 2)))
      else Real.sqrt (-2 * Real.cot φ) * Real.arctan (Real.sqrt (-Real.tan (φ / 2))) :=
  (hasSum_floor_centralBinom_div_odd_tan hφ).tsum_eq

private lemma ofReal_cpow_one_half_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ ((1 : ℂ) / 2) = (Real.sqrt x : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]; push_cast; rfl

private lemma ofReal_cpow_one_half_of_neg {x : ℝ} (hx : x < 0) :
    (x : ℂ) ^ ((1 : ℂ) / 2) = Complex.I * (Real.sqrt (-x) : ℂ) := by
  set y : ℝ := -x; have hy : 0 < y := neg_pos.mpr hx
  have hx_eq : (x : ℂ) = Complex.exp ((Real.log y : ℂ) + (Real.pi : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hy, Complex.exp_pi_mul_I]
    dsimp [y]; push_cast; ring
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne), hx_eq,
    Complex.log_exp (by simp [Real.pi_pos]) (by simp),
    show ((Real.log y : ℂ) + (Real.pi : ℂ) * Complex.I) * ((1 : ℂ) / 2) =
      ((Real.log (Real.sqrt y) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      rw [Real.log_sqrt hy.le]; push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (Real.sqrt_pos.mpr hy),
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring

private lemma cot_pos_of_pos_le_pi_div_four {φ : ℝ} (h0 : 0 < φ) (hφ : φ ≤ Real.pi / 4) :
    0 < Real.cot φ := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (cos_pos_of_abs_le_pi_div_four (abs_le.mpr ⟨by linarith, hφ⟩))
    (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]))

private lemma abs_sqrt_tan_half_lt_one {φ : ℝ} (h0 : 0 < φ) (hφ : φ ≤ Real.pi / 4) :
    |Real.sqrt (Real.tan (φ / 2))| < 1 := by
  have ht_pos : 0 < Real.tan (φ / 2) :=
    tan_pos_of_pos_le_pi_div_four (by positivity) (by linarith)
  have ht_lt : Real.tan (φ / 2) < 1 := (abs_lt.mp (abs_tan_lt_one_of_abs_lt_pi_div_four
    (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]))).2
  rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt ht_pos.le ht_lt

private lemma neg_one_mul_I_mul_I (a b : ℂ) :
    (-1 : ℂ) * (Complex.I * a) * (Complex.I * b) = a * b := by
  calc (-1 : ℂ) * (Complex.I * a) * (Complex.I * b) = -(Complex.I ^ 2) * a * b := by ring
    _ = a * b := by rw [Complex.I_sq]; ring

/-- Unified principal-branch complex ceiling-signed odd-denominator trigonometric central-binomial
series across all $0 < |\varphi| \le \pi / 4$ in `HasSum` form. -/
theorem hasSum_ofReal_ceil_centralBinom_div_odd_tan {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4)
    (hne : φ ≠ 0) :
    HasSum (fun n : ℕ ↦ (((-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * Real.tan φ ^ n : ℝ) : ℂ))
      ((Real.sign φ : ℂ) * ((2 * Real.cot φ : ℂ) ^ ((1 : ℂ) / 2)) *
        Complex.arctan ((Real.tan (φ / 2) : ℂ) ^ ((1 : ℂ) / 2))) := by
  have hreal := Complex.hasSum_ofReal.mpr (hasSum_ceil_centralBinom_div_odd_tan hφ)
  suffices h : (((if φ = 0 then 1
      else if 0 < φ then Real.sqrt (2 * Real.cot φ) * Real.arctan (Real.sqrt (Real.tan (φ / 2)))
      else Real.sqrt (-2 * Real.cot φ) * Real.artanh (Real.sqrt (-Real.tan (φ / 2)))) : ℝ) : ℂ) =
      (Real.sign φ : ℂ) * ((2 * Real.cot φ : ℂ) ^ ((1 : ℂ) / 2)) *
        Complex.arctan ((Real.tan (φ / 2) : ℂ) ^ ((1 : ℂ) / 2)) by rwa [← h]
  simp only [hne, ↓reduceIte]
  rw [show (2 * Real.cot φ : ℂ) = ((2 * Real.cot φ : ℝ) : ℂ) by push_cast; rfl]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · simp only [not_lt.mpr hneg.le, ↓reduceIte, Real.sign_of_neg hneg]
    have hpsi0 : 0 < -φ := neg_pos.mpr hneg
    have hpsi : -φ ≤ Real.pi / 4 := by linarith [(abs_le.mp hφ).1]
    have hcot_neg : 2 * Real.cot φ < 0 := by
      have := cot_pos_of_pos_le_pi_div_four hpsi0 hpsi; rw [cot_neg_eq] at this; linarith
    have htan_eq : -Real.tan (φ / 2) = Real.tan (-φ / 2) := by
      rw [show -φ / 2 = -(φ / 2) by ring, Real.tan_neg]
    have htan_neg : Real.tan (φ / 2) < 0 := by
      have := tan_pos_of_pos_le_pi_div_four (by positivity : 0 < -φ / 2) (by linarith)
      linarith [htan_eq]
    have hlt : |Real.sqrt (-Real.tan (φ / 2))| < 1 := by
      rw [htan_eq]; exact abs_sqrt_tan_half_lt_one hpsi0 hpsi
    rw [ofReal_cpow_one_half_of_neg hcot_neg, ofReal_cpow_one_half_of_neg htan_neg,
      arctan_mul_I (by simpa [Real.norm_eq_abs] using hlt), complexArtanh_ofReal hlt,
      show -(2 * Real.cot φ) = -2 * Real.cot φ by ring]; push_cast
    exact (neg_one_mul_I_mul_I _ _).symm
  · simp only [hpos, ↓reduceIte, Real.sign_of_pos hpos]
    have hcot_nn : 0 ≤ 2 * Real.cot φ :=
      mul_nonneg zero_le_two (cot_pos_of_pos_le_pi_div_four hpos (abs_le.mp hφ).2).le
    have htan_nn : 0 ≤ Real.tan (φ / 2) :=
      (tan_pos_of_pos_le_pi_div_four (by positivity) (by linarith [(abs_le.mp hφ).2])).le
    rw [ofReal_cpow_one_half_of_nonneg hcot_nn, ofReal_cpow_one_half_of_nonneg htan_nn,
      ← Complex.ofReal_arctan]; push_cast; ring

/-- `tsum` form of `hasSum_ofReal_ceil_centralBinom_div_odd_tan` on $0 < |\varphi| \le \pi / 4$. -/
theorem tsum_ofReal_ceil_centralBinom_div_odd_tan {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4)
    (hne : φ ≠ 0) :
    (∑' n : ℕ, (((-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * Real.tan φ ^ n : ℝ) : ℂ)) =
      (Real.sign φ : ℂ) * ((2 * Real.cot φ : ℂ) ^ ((1 : ℂ) / 2)) *
        Complex.arctan ((Real.tan (φ / 2) : ℂ) ^ ((1 : ℂ) / 2)) :=
  (hasSum_ofReal_ceil_centralBinom_div_odd_tan hφ hne).tsum_eq

/-- Unified principal-branch complex floor-signed odd-denominator trigonometric central-binomial
series across all $0 < |\varphi| \le \pi / 4$ in `HasSum` form. -/
theorem hasSum_ofReal_floor_centralBinom_div_odd_tan {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4)
    (hne : φ ≠ 0) :
    HasSum (fun n : ℕ ↦ (((-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * Real.tan φ ^ n : ℝ) : ℂ))
      ((Real.sign φ : ℂ) * ((2 * Real.cot φ : ℂ) ^ ((1 : ℂ) / 2)) *
        complexArtanh ((Real.tan (φ / 2) : ℂ) ^ ((1 : ℂ) / 2))) := by
  have hreal := Complex.hasSum_ofReal.mpr (hasSum_floor_centralBinom_div_odd_tan hφ)
  suffices h : (((if φ = 0 then 1
      else if 0 < φ then Real.sqrt (2 * Real.cot φ) * Real.artanh (Real.sqrt (Real.tan (φ / 2)))
      else Real.sqrt (-2 * Real.cot φ) * Real.arctan (Real.sqrt (-Real.tan (φ / 2)))) : ℝ) : ℂ) =
      (Real.sign φ : ℂ) * ((2 * Real.cot φ : ℂ) ^ ((1 : ℂ) / 2)) *
        complexArtanh ((Real.tan (φ / 2) : ℂ) ^ ((1 : ℂ) / 2)) by rwa [← h]
  simp only [hne, ↓reduceIte]
  rw [show (2 * Real.cot φ : ℂ) = ((2 * Real.cot φ : ℝ) : ℂ) by push_cast; rfl]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · simp only [not_lt.mpr hneg.le, ↓reduceIte, Real.sign_of_neg hneg]
    have hpsi0 : 0 < -φ := neg_pos.mpr hneg
    have hpsi : -φ ≤ Real.pi / 4 := by linarith [(abs_le.mp hφ).1]
    have hcot_neg : 2 * Real.cot φ < 0 := by
      have := cot_pos_of_pos_le_pi_div_four hpsi0 hpsi; rw [cot_neg_eq] at this; linarith
    have htan_eq : -Real.tan (φ / 2) = Real.tan (-φ / 2) := by
      rw [show -φ / 2 = -(φ / 2) by ring, Real.tan_neg]
    have htan_neg : Real.tan (φ / 2) < 0 := by
      have := tan_pos_of_pos_le_pi_div_four (by positivity : 0 < -φ / 2) (by linarith)
      linarith [htan_eq]
    have hlt : |Real.sqrt (-Real.tan (φ / 2))| < 1 := by
      rw [htan_eq]; exact abs_sqrt_tan_half_lt_one hpsi0 hpsi
    rw [ofReal_cpow_one_half_of_neg hcot_neg, ofReal_cpow_one_half_of_neg htan_neg,
      complexArtanh_mul_I (by simpa [Real.norm_eq_abs] using hlt), ← Complex.ofReal_arctan,
      show -(2 * Real.cot φ) = -2 * Real.cot φ by ring]; push_cast
    exact (neg_one_mul_I_mul_I _ _).symm
  · simp only [hpos, ↓reduceIte, Real.sign_of_pos hpos]
    have hcot_nn : 0 ≤ 2 * Real.cot φ :=
      mul_nonneg zero_le_two (cot_pos_of_pos_le_pi_div_four hpos (abs_le.mp hφ).2).le
    have htan_nn : 0 ≤ Real.tan (φ / 2) :=
      (tan_pos_of_pos_le_pi_div_four (by positivity) (by linarith [(abs_le.mp hφ).2])).le
    have hlt : |Real.sqrt (Real.tan (φ / 2))| < 1 :=
      abs_sqrt_tan_half_lt_one hpos (abs_le.mp hφ).2
    rw [ofReal_cpow_one_half_of_nonneg hcot_nn, ofReal_cpow_one_half_of_nonneg htan_nn,
      complexArtanh_ofReal hlt]; push_cast; ring

/-- `tsum` form of `hasSum_ofReal_floor_centralBinom_div_odd_tan` on $0 < |\varphi| \le \pi / 4$. -/
theorem tsum_ofReal_floor_centralBinom_div_odd_tan {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4)
    (hne : φ ≠ 0) :
    (∑' n : ℕ, (((-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * Real.tan φ ^ n : ℝ) : ℂ)) =
      (Real.sign φ : ℂ) * ((2 * Real.cot φ : ℂ) ^ ((1 : ℂ) / 2)) *
        complexArtanh ((Real.tan (φ / 2) : ℂ) ^ ((1 : ℂ) / 2)) :=
  (hasSum_ofReal_floor_centralBinom_div_odd_tan hφ hne).tsum_eq

/-! ### Unweighted trigonometric central-binomial series and endpoint partial sums -/

private lemma two_mul_cos_half_add_pi_div_four_sq (φ : ℝ) :
    2 * Real.cos (φ / 2 + Real.pi / 4) ^ 2 = 1 - Real.sin φ := by
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hsin : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    conv_lhs => rw [show φ = 2 * (φ / 2) by ring, Real.sin_two_mul]
  calc 2 * (Real.cos (φ / 2) * (Real.sqrt 2 / 2) - Real.sin (φ / 2) * (Real.sqrt 2 / 2)) ^ 2
    _ = 2 * ((Real.cos (φ / 2) - Real.sin (φ / 2)) ^ 2 * (Real.sqrt 2 / 2) ^ 2) := by ring
    _ = (Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2) -
          2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by rw [hsq2]; ring
    _ = 1 - Real.sin φ := by rw [Real.cos_sq_add_sin_sq, hsin]

private lemma two_mul_cos_half_sub_pi_div_four_sq (φ : ℝ) :
    2 * Real.cos (φ / 2 - Real.pi / 4) ^ 2 = 1 + Real.sin φ := by
  have h := two_mul_cos_half_add_pi_div_four_sq (-φ)
  rwa [Real.sin_neg, sub_neg_eq_add,
    show (-φ) / 2 + Real.pi / 4 = -(φ / 2 - Real.pi / 4) by ring, Real.cos_neg] at h

private lemma sqrt_tan_ceil_eq_cos {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4) :
    Real.sqrt ((Real.sqrt (1 + Real.tan φ ^ 2) - Real.tan φ) / (1 + Real.tan φ ^ 2)) =
      Real.sqrt (2 * Real.cos φ) * Real.cos (φ / 2 + Real.pi / 4) := by
  have hc : 0 < Real.cos φ := cos_pos_of_abs_le_pi_div_four hφ
  obtain ⟨h1, h2⟩ := abs_le.mp hφ
  have hcos_add : 0 ≤ Real.cos (φ / 2 + Real.pi / 4) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hcos_add)]; congr 1
  rw [sqrt_one_add_tan_sq hc, one_add_tan_sq_eq_inv_cos_sq hc.ne', Real.tan_eq_sin_div_cos,
    mul_pow, Real.sq_sqrt (by positivity),
    show 2 * Real.cos φ * Real.cos (φ / 2 + Real.pi / 4) ^ 2 =
      Real.cos φ * (2 * Real.cos (φ / 2 + Real.pi / 4) ^ 2) by ring,
    two_mul_cos_half_add_pi_div_four_sq]; field_simp [hc.ne']

private lemma sqrt_tan_floor_eq_cos {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4) :
    Real.sqrt ((Real.sqrt (1 + Real.tan φ ^ 2) + Real.tan φ) / (1 + Real.tan φ ^ 2)) =
      Real.sqrt (2 * Real.cos φ) * Real.cos (φ / 2 - Real.pi / 4) := by
  have hc : 0 < Real.cos φ := cos_pos_of_abs_le_pi_div_four hφ
  obtain ⟨h1, h2⟩ := abs_le.mp hφ
  have hcos_sub : 0 ≤ Real.cos (φ / 2 - Real.pi / 4) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hcos_sub)]; congr 1
  rw [sqrt_one_add_tan_sq hc, one_add_tan_sq_eq_inv_cos_sq hc.ne', Real.tan_eq_sin_div_cos,
    mul_pow, Real.sq_sqrt (by positivity),
    show 2 * Real.cos φ * Real.cos (φ / 2 - Real.pi / 4) ^ 2 =
      Real.cos φ * (2 * Real.cos (φ / 2 - Real.pi / 4) ^ 2) by ring,
    two_mul_cos_half_sub_pi_div_four_sq]; field_simp [hc.ne']

/-- Ceiling-signed trigonometric central-binomial series on $(-\pi / 4, \pi / 4)$ in `HasSum`
form. -/
theorem hasSum_ceil_centralBinom_tan {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * Real.tan φ ^ n)
      (Real.sqrt (2 * Real.cos φ) * Real.cos (φ / 2 + Real.pi / 4)) := by
  rw [← sqrt_tan_ceil_eq_cos hφ.le]
  exact hasSum_ceil_centralBinom (abs_tan_lt_one_of_abs_lt_pi_div_four hφ)

/-- `tsum` form of `hasSum_ceil_centralBinom_tan` on $(-\pi / 4, \pi / 4)$. -/
theorem tsum_ceil_centralBinom_tan {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    (∑' n : ℕ,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * Real.tan φ ^ n) =
      Real.sqrt (2 * Real.cos φ) * Real.cos (φ / 2 + Real.pi / 4) :=
  (hasSum_ceil_centralBinom_tan hφ).tsum_eq

/-- Ordered partial-sum convergence of the ceiling-signed trigonometric central-binomial series on
the full closed interval $[-\pi / 4, \pi / 4]$. -/
theorem tendsto_sum_ceil_centralBinom_tan {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * Real.tan φ ^ n)
      atTop (𝓝 (Real.sqrt (2 * Real.cos φ) * Real.cos (φ / 2 + Real.pi / 4))) := by
  rw [← sqrt_tan_ceil_eq_cos hφ]
  exact tendsto_sum_ceil_centralBinom (abs_tan_le_one_of_abs_le_pi_div_four hφ)

/-- Floor-signed trigonometric central-binomial series on $(-\pi / 4, \pi / 4)$ in `HasSum`
form. -/
theorem hasSum_floor_centralBinom_tan {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * Real.tan φ ^ n)
      (Real.sqrt (2 * Real.cos φ) * Real.cos (φ / 2 - Real.pi / 4)) := by
  rw [← sqrt_tan_floor_eq_cos hφ.le]
  exact hasSum_floor_centralBinom (abs_tan_lt_one_of_abs_lt_pi_div_four hφ)

/-- `tsum` form of `hasSum_floor_centralBinom_tan` on $(-\pi / 4, \pi / 4)$. -/
theorem tsum_floor_centralBinom_tan {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    (∑' n : ℕ,
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * Real.tan φ ^ n) =
      Real.sqrt (2 * Real.cos φ) * Real.cos (φ / 2 - Real.pi / 4) :=
  (hasSum_floor_centralBinom_tan hφ).tsum_eq

/-- Ordered partial-sum convergence of the floor-signed trigonometric central-binomial series on
the full closed interval $[-\pi / 4, \pi / 4]$. -/
theorem tendsto_sum_floor_centralBinom_tan {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * Real.tan φ ^ n)
      atTop (𝓝 (Real.sqrt (2 * Real.cos φ) * Real.cos (φ / 2 - Real.pi / 4))) := by
  rw [← sqrt_tan_floor_eq_cos hφ]
  exact tendsto_sum_floor_centralBinom (abs_tan_le_one_of_abs_le_pi_div_four hφ)

/-! ### Weighted trigonometric central-binomial series and endpoint divergence -/

private lemma sqrt_div_one_add_tan_sq_cube {c φ : ℝ} (hc_nonneg : 0 ≤ c) (hcos : 0 < Real.cos φ) :
    Real.sqrt (c / (1 + Real.tan φ ^ 2) ^ 3) =
      Real.cos φ ^ 2 * Real.sqrt (c / (1 + Real.tan φ ^ 2)) := by
  have h1 : 0 < 1 + Real.tan φ ^ 2 := by positivity
  rw [show c / (1 + Real.tan φ ^ 2) ^ 3 =
      (c / (1 + Real.tan φ ^ 2)) / (1 + Real.tan φ ^ 2) ^ 2 by field_simp [h1.ne'],
    Real.sqrt_div (div_nonneg hc_nonneg h1.le), Real.sqrt_sq h1.le,
    one_add_tan_sq_eq_inv_cos_sq hcos.ne']; field_simp [hcos.ne']

private lemma ceil_mul_tan_rhs_eq {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4) :
    -(Real.tan φ / 2) * (Real.sqrt (1 + Real.tan φ ^ 2) + 2 * Real.tan φ) *
        Real.sqrt ((Real.sqrt (1 + Real.tan φ ^ 2) - Real.tan φ) / (1 + Real.tan φ ^ 2) ^ 3) =
      (1 + 2 * Real.sin φ) / (2 * Real.sqrt (2 * Real.cos φ)) *
        Real.sin (2 * φ) * Real.sin (φ / 2 - Real.pi / 4) := by
  have hc : 0 < Real.cos φ := cos_pos_of_abs_le_pi_div_four hφ
  have hnum_nonneg : 0 ≤ Real.sqrt (1 + Real.tan φ ^ 2) - Real.tan φ := by
    rw [sqrt_one_add_tan_sq hc, Real.tan_eq_sin_div_cos, ← sub_div]
    exact div_nonneg (by linarith [Real.sin_le_one φ]) hc.le
  have hsin_shift : Real.sin (φ / 2 - Real.pi / 4) = -Real.cos (φ / 2 + Real.pi / 4) := by
    rw [show φ / 2 - Real.pi / 4 = (φ / 2 + Real.pi / 4) - Real.pi / 2 by ring,
      Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  rw [sqrt_div_one_add_tan_sq_cube hnum_nonneg hc, sqrt_tan_ceil_eq_cos hφ,
    sqrt_one_add_tan_sq hc, Real.tan_eq_sin_div_cos, Real.sin_two_mul, hsin_shift]
  set s : ℝ := Real.sqrt (2 * Real.cos φ); set c : ℝ := Real.cos (φ / 2 + Real.pi / 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * Real.cos φ := Real.sq_sqrt (by positivity)
  field_simp [hc.ne', hs_pos.ne']; rw [hs_sq]; ring

private lemma floor_mul_tan_rhs_eq {φ : ℝ} (hφ : |φ| ≤ Real.pi / 4) :
    (Real.tan φ / 2) * (Real.sqrt (1 + Real.tan φ ^ 2) - 2 * Real.tan φ) *
        Real.sqrt ((Real.sqrt (1 + Real.tan φ ^ 2) + Real.tan φ) / (1 + Real.tan φ ^ 2) ^ 3) =
      Real.cos (φ / 2) * Real.sin (φ / 2 + Real.pi / 4) ^ 2 / Real.sqrt (Real.cos φ) *
        (Real.cos (2 * φ) - Real.sin (2 * φ) + Real.cos φ + 3 * Real.sin φ - 2) := by
  have hc : 0 < Real.cos φ := cos_pos_of_abs_le_pi_div_four hφ
  have hnum_nonneg : 0 ≤ Real.sqrt (1 + Real.tan φ ^ 2) + Real.tan φ := by
    rw [sqrt_one_add_tan_sq hc, Real.tan_eq_sin_div_cos, ← add_div]
    exact div_nonneg (by linarith [Real.neg_one_le_sin φ]) hc.le
  have hsqc_pos : 0 < Real.sqrt (Real.cos φ) := Real.sqrt_pos.mpr hc
  have hpoly : Real.cos (2 * φ) - Real.sin (2 * φ) + Real.cos φ + 3 * Real.sin φ - 2 =
      (1 - 2 * Real.sin φ) * (Real.cos φ - 1 + Real.sin φ) := by
    rw [Real.cos_two_mul', Real.sin_two_mul]; linear_combination Real.cos_sq_add_sin_sq φ
  have hhalf : Real.cos (φ / 2) * (Real.cos φ - 1 + Real.sin φ) =
      Real.sqrt 2 * Real.sin φ * Real.cos (φ / 2 + Real.pi / 4) := by
    have hphi : φ = 2 * (φ / 2) := by ring
    have hcos_phi : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      conv_lhs => rw [hphi, Real.cos_two_mul']
      linarith [Real.cos_sq_add_sin_sq (φ / 2)]
    have hsin_phi : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
      conv_lhs => rw [hphi, Real.sin_two_mul]
    rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four, hcos_phi, hsin_phi]
    have hsq2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
      have := Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2); linarith
    calc Real.cos (φ / 2) * (1 - 2 * Real.sin (φ / 2) ^ 2 - 1 +
            2 * Real.sin (φ / 2) * Real.cos (φ / 2))
      _ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) *
            (Real.cos (φ / 2) - Real.sin (φ / 2)) * (Real.sqrt 2 * (Real.sqrt 2 / 2)) := by
            rw [hsq2]; ring
      _ = Real.sqrt 2 * (2 * Real.sin (φ / 2) * Real.cos (φ / 2)) *
            (Real.cos (φ / 2) * (Real.sqrt 2 / 2) - Real.sin (φ / 2) * (Real.sqrt 2 / 2)) := by ring
  have hsin_shift : Real.sin (φ / 2 + Real.pi / 4) = Real.cos (φ / 2 - Real.pi / 4) := by
    rw [show φ / 2 + Real.pi / 4 = (φ / 2 - Real.pi / 4) + Real.pi / 2 by ring,
      Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  have hsin_cos_prod :
      Real.sin (φ / 2 + Real.pi / 4) * Real.cos (φ / 2 + Real.pi / 4) = Real.cos φ / 2 := by
    have h2 := Real.sin_two_mul (φ / 2 + Real.pi / 4)
    rw [show 2 * (φ / 2 + Real.pi / 4) = φ + Real.pi / 2 by ring, Real.sin_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two] at h2; linarith
  rw [sqrt_div_one_add_tan_sq_cube hnum_nonneg hc, sqrt_tan_floor_eq_cos hφ,
    sqrt_one_add_tan_sq hc, Real.tan_eq_sin_div_cos]
  have hlhs : Real.sin φ / Real.cos φ / 2 * (1 / Real.cos φ - 2 * (Real.sin φ / Real.cos φ)) *
      (Real.cos φ ^ 2 * (Real.sqrt (2 * Real.cos φ) * Real.cos (φ / 2 - Real.pi / 4))) =
      (1 / 2 : ℝ) * Real.sin φ * (1 - 2 * Real.sin φ) *
        Real.sqrt (2 * Real.cos φ) * Real.cos (φ / 2 - Real.pi / 4) := by field_simp [hc.ne']
  rw [hlhs, hpoly,
    show Real.cos (φ / 2) * Real.sin (φ / 2 + Real.pi / 4) ^ 2 / Real.sqrt (Real.cos φ) *
        ((1 - 2 * Real.sin φ) * (Real.cos φ - 1 + Real.sin φ)) =
      (Real.cos (φ / 2) * (Real.cos φ - 1 + Real.sin φ)) * Real.sin (φ / 2 + Real.pi / 4) ^ 2 /
        Real.sqrt (Real.cos φ) * (1 - 2 * Real.sin φ) by ring,
    hhalf,
    show Real.sqrt 2 * Real.sin φ * Real.cos (φ / 2 + Real.pi / 4) *
        Real.sin (φ / 2 + Real.pi / 4) ^ 2 =
      Real.sqrt 2 * Real.sin φ *
        (Real.sin (φ / 2 + Real.pi / 4) * Real.cos (φ / 2 + Real.pi / 4)) *
        Real.sin (φ / 2 + Real.pi / 4) by ring,
    hsin_cos_prod, hsin_shift, Real.sqrt_mul zero_le_two]
  set sc : ℝ := Real.sqrt (Real.cos φ); set cm : ℝ := Real.cos (φ / 2 - Real.pi / 4)
  have hsc_sq : sc ^ 2 = Real.cos φ := Real.sq_sqrt hc.le
  field_simp [hsqc_pos.ne']; rw [hsc_sq]; ring

/-- Ceiling-signed weighted trigonometric central-binomial series starting at $n = 0$ on
$(-\pi / 4, \pi / 4)$ in `HasSum` form (with the exact $1 / 2$ factor). -/
theorem hasSum_ceil_mul_centralBinom_tan {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) *
        ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * Real.tan φ ^ n)
      ((1 + 2 * Real.sin φ) / (2 * Real.sqrt (2 * Real.cos φ)) *
        Real.sin (2 * φ) * Real.sin (φ / 2 - Real.pi / 4)) := by
  rw [← ceil_mul_tan_rhs_eq hφ.le]
  exact (hasSum_ceil_mul_centralBinom (abs_tan_lt_one_of_abs_lt_pi_div_four hφ)).congr_fun
    fun n ↦ by ring

/-- `tsum` form of `hasSum_ceil_mul_centralBinom_tan` on $(-\pi / 4, \pi / 4)$. -/
theorem tsum_ceil_mul_centralBinom_tan {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) *
        ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * Real.tan φ ^ n) =
      (1 + 2 * Real.sin φ) / (2 * Real.sqrt (2 * Real.cos φ)) *
        Real.sin (2 * φ) * Real.sin (φ / 2 - Real.pi / 4) :=
  (hasSum_ceil_mul_centralBinom_tan hφ).tsum_eq

/-- Ceiling-signed weighted trigonometric central-binomial series indexed from $n + 1$ on
$(-\pi / 4, \pi / 4)$ in `HasSum` form. -/
theorem hasSum_ceil_mul_centralBinom_tan_succ {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈((n + 1 : ℕ) : ℝ) / 2⌉ : ℤ) * (n + 1 : ℝ) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) / 2 ^ (2 * (n + 1)) * Real.tan φ ^ (n + 1))
      ((1 + 2 * Real.sin φ) / (2 * Real.sqrt (2 * Real.cos φ)) *
        Real.sin (2 * φ) * Real.sin (φ / 2 - Real.pi / 4)) := by
  rw [← ceil_mul_tan_rhs_eq hφ.le]
  exact (hasSum_ceil_mul_centralBinom_succ (abs_tan_lt_one_of_abs_lt_pi_div_four hφ)).congr_fun
    fun n ↦ by ring

/-- `tsum` form of `hasSum_ceil_mul_centralBinom_tan_succ` on $(-\pi / 4, \pi / 4)$. -/
theorem tsum_ceil_mul_centralBinom_tan_succ {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈((n + 1 : ℕ) : ℝ) / 2⌉ : ℤ) * (n + 1 : ℝ) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) / 2 ^ (2 * (n + 1)) * Real.tan φ ^ (n + 1)) =
      (1 + 2 * Real.sin φ) / (2 * Real.sqrt (2 * Real.cos φ)) *
        Real.sin (2 * φ) * Real.sin (φ / 2 - Real.pi / 4) :=
  (hasSum_ceil_mul_centralBinom_tan_succ hφ).tsum_eq

/-- Counterexample at $\varphi = \pi / 6 \in (-\pi / 4, \pi / 4)$ showing that the ceiling-signed
weighted trigonometric series equals $-\sqrt{\sqrt{3}} / 4$ rather than the unhalved expression
$-\sqrt{\sqrt{3}} / 2$. -/
theorem tsum_ceil_mul_centralBinom_tan_pi_div_six_ne :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) *
        ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * Real.tan (Real.pi / 6) ^ n) ≠
      (1 + 2 * Real.sin (Real.pi / 6)) / Real.sqrt (2 * Real.cos (Real.pi / 6)) *
        Real.sin (2 * (Real.pi / 6)) * Real.sin ((Real.pi / 6) / 2 - Real.pi / 4) := by
  rw [tsum_ceil_mul_centralBinom_tan (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])]
  set A : ℝ := (1 + 2 * Real.sin (Real.pi / 6)) / Real.sqrt (2 * Real.cos (Real.pi / 6)) *
    Real.sin (2 * (Real.pi / 6)) * Real.sin ((Real.pi / 6) / 2 - Real.pi / 4)
  rw [show (1 + 2 * Real.sin (Real.pi / 6)) / (2 * Real.sqrt (2 * Real.cos (Real.pi / 6))) *
      Real.sin (2 * (Real.pi / 6)) * Real.sin ((Real.pi / 6) / 2 - Real.pi / 4) = A / 2 by
    dsimp [A]; ring]
  have hA_ne : A ≠ 0 := by
    dsimp [A]
    rw [Real.sin_pi_div_six, Real.cos_pi_div_six, show 2 * (Real.pi / 6) = Real.pi / 3 by ring,
      Real.sin_pi_div_three, show (Real.pi / 6) / 2 - Real.pi / 4 = -(Real.pi / 6) by ring,
      Real.sin_neg, Real.sin_pi_div_six]
    exact mul_ne_zero (mul_ne_zero
      (div_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by positivity)).ne') (by positivity))
      (by norm_num)
  exact fun heq ↦ hA_ne (by linarith)

/-- Floor-signed weighted trigonometric central-binomial series starting at $n = 0$ on
$(-\pi / 4, \pi / 4)$ in `HasSum` form. -/
theorem hasSum_floor_mul_centralBinom_tan {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) *
        ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * Real.tan φ ^ n)
      (Real.cos (φ / 2) * Real.sin (φ / 2 + Real.pi / 4) ^ 2 / Real.sqrt (Real.cos φ) *
        (Real.cos (2 * φ) - Real.sin (2 * φ) + Real.cos φ + 3 * Real.sin φ - 2)) := by
  rw [← floor_mul_tan_rhs_eq hφ.le]
  exact (hasSum_floor_mul_centralBinom (abs_tan_lt_one_of_abs_lt_pi_div_four hφ)).congr_fun
    fun n ↦ by ring

/-- `tsum` form of `hasSum_floor_mul_centralBinom_tan` on $(-\pi / 4, \pi / 4)$. -/
theorem tsum_floor_mul_centralBinom_tan {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) *
        ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * Real.tan φ ^ n) =
      Real.cos (φ / 2) * Real.sin (φ / 2 + Real.pi / 4) ^ 2 / Real.sqrt (Real.cos φ) *
        (Real.cos (2 * φ) - Real.sin (2 * φ) + Real.cos φ + 3 * Real.sin φ - 2) :=
  (hasSum_floor_mul_centralBinom_tan hφ).tsum_eq

/-- Floor-signed weighted trigonometric central-binomial series indexed from $n + 1$ on
$(-\pi / 4, \pi / 4)$ in `HasSum` form. -/
theorem hasSum_floor_mul_centralBinom_tan_succ {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌊((n + 1 : ℕ) : ℝ) / 2⌋ : ℤ) * (n + 1 : ℝ) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) / 2 ^ (2 * (n + 1)) * Real.tan φ ^ (n + 1))
      (Real.cos (φ / 2) * Real.sin (φ / 2 + Real.pi / 4) ^ 2 / Real.sqrt (Real.cos φ) *
        (Real.cos (2 * φ) - Real.sin (2 * φ) + Real.cos φ + 3 * Real.sin φ - 2)) := by
  rw [← floor_mul_tan_rhs_eq hφ.le]
  exact (hasSum_floor_mul_centralBinom_succ (abs_tan_lt_one_of_abs_lt_pi_div_four hφ)).congr_fun
    fun n ↦ by ring

/-- `tsum` form of `hasSum_floor_mul_centralBinom_tan_succ` on $(-\pi / 4, \pi / 4)$. -/
theorem tsum_floor_mul_centralBinom_tan_succ {φ : ℝ} (hφ : |φ| < Real.pi / 4) :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌊((n + 1 : ℕ) : ℝ) / 2⌋ : ℤ) * (n + 1 : ℝ) *
        ((2 * (n + 1)).choose (n + 1) : ℝ) / 2 ^ (2 * (n + 1)) * Real.tan φ ^ (n + 1)) =
      Real.cos (φ / 2) * Real.sin (φ / 2 + Real.pi / 4) ^ 2 / Real.sqrt (Real.cos φ) *
        (Real.cos (2 * φ) - Real.sin (2 * φ) + Real.cos φ + 3 * Real.sin φ - 2) :=
  (hasSum_floor_mul_centralBinom_tan_succ hφ).tsum_eq

/-- Endpoint divergence of the ceiling-signed weighted trigonometric central-binomial partial sums
at $|\varphi| = \pi / 4$. -/
theorem not_tendsto_sum_Icc_ceil_mul_centralBinom_tan_of_abs_eq {φ : ℝ}
    (hφ : |φ| = Real.pi / 4) (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) *
          ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * Real.tan φ ^ n)
      atTop (𝓝 L) := fun hL ↦
  not_tendsto_sum_Icc_ceil_mul_centralBinom_of_abs_eq_one
    (abs_tan_eq_one_of_abs_eq_pi_div_four hφ) L
    (hL.congr fun _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring)

/-- Endpoint divergence of the floor-signed weighted trigonometric central-binomial partial sums
at $|\varphi| = \pi / 4$. -/
theorem not_tendsto_sum_Icc_floor_mul_centralBinom_tan_of_abs_eq {φ : ℝ}
    (hφ : |φ| = Real.pi / 4) (L : ℝ) :
    ¬ Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (⌊(n : ℝ) / 2⌋ : ℤ) * (n : ℝ) *
          ((2 * n).choose n : ℝ) / 2 ^ (2 * n) * Real.tan φ ^ n)
      atTop (𝓝 L) := fun hL ↦
  not_tendsto_sum_Icc_floor_mul_centralBinom_of_abs_eq_one
    (abs_tan_eq_one_of_abs_eq_pi_div_four hφ) L
    (hL.congr fun _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring)

/-! ### Radical trigonometric evaluations at $\pi/8$, $\pi/16$, and $\pi/12$ -/

private lemma sqrt_two_lt_two : Real.sqrt 2 < 2 := by
  nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

private lemma sin_half_eq_sqrt_two_sub {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    Real.sin θ = Real.sqrt (2 - 2 * Real.cos (2 * θ)) / 2 := by
  have hs_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hsq : Real.sin θ ^ 2 = (2 - 2 * Real.cos (2 * θ)) / 4 := by
    rw [Real.cos_two_mul']; linarith [Real.cos_sq_add_sin_sq θ]
  rw [← Real.sqrt_sq hs_nonneg, hsq, Real.sqrt_div (by linarith [Real.cos_le_one (2 * θ)]),
    sqrt_four_eq_two]

private lemma cos_half_eq_sqrt_two_add {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    Real.cos θ = Real.sqrt (2 + 2 * Real.cos (2 * θ)) / 2 := by
  have hc_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩
  have hsq : Real.cos θ ^ 2 = (2 + 2 * Real.cos (2 * θ)) / 4 := by
    rw [Real.cos_two_mul']; linarith [Real.cos_sq_add_sin_sq θ]
  rw [← Real.sqrt_sq hc_nonneg, hsq, Real.sqrt_div (by linarith [Real.neg_one_le_cos (2 * θ)]),
    sqrt_four_eq_two]

/-- Exact value $\sin(\pi / 8) = \sqrt{2 - \sqrt{2}} / 2$. -/
theorem sin_pi_div_eight : Real.sin (Real.pi / 8) = Real.sqrt (2 - Real.sqrt 2) / 2 := by
  rw [sin_half_eq_sqrt_two_sub (by positivity) (by linarith [Real.pi_pos]),
    show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]; ring_nf

/-- Equivalent single-radical form $\sin(\pi / 8) = \sqrt{(2 - \sqrt{2}) / 4}$. -/
theorem sin_pi_div_eight_eq_sqrt_div_four :
    Real.sin (Real.pi / 8) = Real.sqrt ((2 - Real.sqrt 2) / 4) := by
  rw [sin_pi_div_eight, Real.sqrt_div (by linarith [sqrt_two_lt_two]), sqrt_four_eq_two]

/-- Counterexample showing $\sin(\pi / 8) \ne \sqrt{(2 - \sqrt{2}) / 2}$ (the denominator inside
the square root is $4$, not $2$). -/
theorem sin_pi_div_eight_ne_sqrt_div_two :
    Real.sin (Real.pi / 8) ≠ Real.sqrt ((2 - Real.sqrt 2) / 2) := fun h ↦ by
  have hsq : Real.sqrt ((2 - Real.sqrt 2) / 4) ^ 2 = Real.sqrt ((2 - Real.sqrt 2) / 2) ^ 2 :=
    congr_arg (· ^ 2) (sin_pi_div_eight_eq_sqrt_div_four.symm.trans h)
  rw [Real.sq_sqrt (by linarith [sqrt_two_lt_two]),
    Real.sq_sqrt (by linarith [sqrt_two_lt_two])] at hsq
  linarith [sqrt_two_lt_two]

/-- Exact value $\cos(\pi / 8) = \sqrt{2 + \sqrt{2}} / 2$. -/
theorem cos_pi_div_eight : Real.cos (Real.pi / 8) = Real.sqrt (2 + Real.sqrt 2) / 2 := by
  rw [cos_half_eq_sqrt_two_add (by positivity) (by linarith [Real.pi_pos]),
    show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four]; ring_nf

/-- Equivalent single-radical form $\cos(\pi / 8) = \sqrt{(2 + \sqrt{2}) / 4}$. -/
theorem cos_pi_div_eight_eq_sqrt_div_four :
    Real.cos (Real.pi / 8) = Real.sqrt ((2 + Real.sqrt 2) / 4) := by
  rw [cos_pi_div_eight, Real.sqrt_div (by positivity), sqrt_four_eq_two]

/-- Counterexample showing $\cos(\pi / 8) \ne \sqrt{(2 + \sqrt{2}) / 2}$ (the right-hand side
exceeds $1 \ge \cos(\pi / 8)$). -/
theorem cos_pi_div_eight_ne_sqrt_div_two :
    Real.cos (Real.pi / 8) ≠ Real.sqrt ((2 + Real.sqrt 2) / 2) := fun h ↦ by
  have hsq : Real.sqrt ((2 + Real.sqrt 2) / 4) ^ 2 = Real.sqrt ((2 + Real.sqrt 2) / 2) ^ 2 :=
    congr_arg (· ^ 2) (cos_pi_div_eight_eq_sqrt_div_four.symm.trans h)
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
  linarith [Real.sqrt_pos.mpr zero_lt_two]

/-- Exact value $\sin(\pi / 16) = \sqrt{2 - \sqrt{2 + \sqrt{2}}} / 2$. -/
theorem sin_pi_div_sixteen :
    Real.sin (Real.pi / 16) = Real.sqrt (2 - Real.sqrt (2 + Real.sqrt 2)) / 2 := by
  rw [sin_half_eq_sqrt_two_sub (by positivity) (by linarith [Real.pi_pos]),
    show 2 * (Real.pi / 16) = Real.pi / 8 by ring, cos_pi_div_eight]; ring_nf

/-- Exact value $\cos(\pi / 16) = \sqrt{2 + \sqrt{2 + \sqrt{2}}} / 2$. -/
theorem cos_pi_div_sixteen :
    Real.cos (Real.pi / 16) = Real.sqrt (2 + Real.sqrt (2 + Real.sqrt 2)) / 2 := by
  rw [cos_half_eq_sqrt_two_add (by positivity) (by linarith [Real.pi_pos]),
    show 2 * (Real.pi / 16) = Real.pi / 8 by ring, cos_pi_div_eight]; ring_nf

/-- Exact value $\sin(\pi / 12) = \sqrt{2 - \sqrt{3}} / 2$. -/
theorem sin_pi_div_twelve : Real.sin (Real.pi / 12) = Real.sqrt (2 - Real.sqrt 3) / 2 := by
  rw [sin_half_eq_sqrt_two_sub (by positivity) (by linarith [Real.pi_pos]),
    show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six]; ring_nf

/-- Exact value $\cos(\pi / 12) = \sqrt{2 + \sqrt{3}} / 2$. -/
theorem cos_pi_div_twelve : Real.cos (Real.pi / 12) = Real.sqrt (2 + Real.sqrt 3) / 2 := by
  rw [cos_half_eq_sqrt_two_add (by positivity) (by linarith [Real.pi_pos]),
    show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six]; ring_nf

/-- Exact tangent evaluation $\tan(\pi / 12) = 2 - \sqrt{3}$. -/
theorem tan_pi_div_twelve : Real.tan (Real.pi / 12) = 2 - Real.sqrt 3 := by
  have h3_lt : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hprod : Real.sqrt (2 - Real.sqrt 3) * Real.sqrt (2 + Real.sqrt 3) = 1 := by
    rw [← Real.sqrt_mul (by linarith),
      show (2 - Real.sqrt 3) * (2 + Real.sqrt 3) = 4 - Real.sqrt 3 ^ 2 by ring,
      Real.sq_sqrt (by norm_num), show (4 : ℝ) - 3 = 1 by norm_num, Real.sqrt_one]
  have hpos : 0 < Real.sqrt (2 + Real.sqrt 3) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.tan_eq_sin_div_cos, sin_pi_div_twelve, cos_pi_div_twelve,
    div_div_div_cancel_right₀ two_ne_zero, div_eq_iff hpos.ne']
  calc Real.sqrt (2 - Real.sqrt 3)
    _ = Real.sqrt (2 - Real.sqrt 3) ^ 2 * Real.sqrt (2 + Real.sqrt 3) := by
          linear_combination -Real.sqrt (2 - Real.sqrt 3) * hprod
    _ = (2 - Real.sqrt 3) * Real.sqrt (2 + Real.sqrt 3) := by rw [Real.sq_sqrt (by linarith)]

/-- Exact tangent evaluation $\tan(\pi / 8) = \delta^{-1} = \sqrt{2} - 1$. -/
theorem tan_pi_div_eight : Real.tan (Real.pi / 8) = silverRatio⁻¹ := by
  have h1_lt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have ht_pos : 0 < Real.tan (Real.pi / 8) :=
    tan_pos_of_pos_le_pi_div_four (by positivity) (by linarith [Real.pi_pos])
  rw [inv_silverRatio, ← Real.sqrt_sq ht_pos.le,
    ← Real.sqrt_sq (by linarith : 0 ≤ Real.sqrt 2 - 1)]; congr 1
  rw [Real.tan_eq_sin_div_cos, sin_pi_div_eight, cos_pi_div_eight, div_pow, div_pow,
    div_pow, Real.sq_sqrt (by linarith [sqrt_two_lt_two]), Real.sq_sqrt (by positivity)]
  have hden : 2 + Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hden]; nlinarith [Real.sq_sqrt zero_le_two]

/-- Exact cotangent evaluation $\cot(\pi / 8) = \delta = 1 + \sqrt{2}$. -/
theorem cot_pi_div_eight : Real.cot (Real.pi / 8) = silverRatio := by
  rw [Real.cot_eq_cos_div_sin, ← inv_div, ← Real.tan_eq_sin_div_cos, tan_pi_div_eight, inv_inv]

private lemma sqrt_eight_eq_two_mul_sqrt_two : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num), sqrt_four_eq_two]

private lemma one_add_silverRatio_sq_eq : 1 + silverRatio ^ 2 = Real.sqrt 8 * silverRatio := by
  rw [silverRatio_sq, sqrt_eight_eq_two_mul_sqrt_two, silverRatio_def]
  nlinarith [Real.sq_sqrt zero_le_two]

/-- Exact tangent evaluation $\tan(\pi / 16) = \sqrt{\sqrt{8}\,\delta} - \delta$. -/
theorem tan_pi_div_sixteen :
    Real.tan (Real.pi / 16) = Real.sqrt (Real.sqrt 8 * silverRatio) - silverRatio := by
  have hs : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (Real.pi / 16) :=
    cos_pos_of_abs_le_pi_div_four (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])
  have hhalf : Real.tan (Real.pi / 16) = (1 - Real.cos (Real.pi / 8)) / Real.sin (Real.pi / 8) := by
    have hsin : Real.sin (Real.pi / 8) = 2 * Real.sin (Real.pi / 16) * Real.cos (Real.pi / 16) := by
      rw [show Real.pi / 8 = 2 * (Real.pi / 16) by ring, Real.sin_two_mul]
    have hcos : 1 - Real.cos (Real.pi / 8) = 2 * Real.sin (Real.pi / 16) ^ 2 := by
      rw [show Real.pi / 8 = 2 * (Real.pi / 16) by ring, Real.cos_two_mul']
      linarith [Real.cos_sq_add_sin_sq (Real.pi / 16)]
    rw [Real.tan_eq_sin_div_cos, hsin, hcos]; field_simp [hc.ne', hs.ne']
  have hcsc : 1 / Real.sin (Real.pi / 8) = Real.sqrt (1 + Real.cot (Real.pi / 8) ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / Real.sin (Real.pi / 8))]; congr 1
    rw [Real.cot_eq_cos_div_sin]; field_simp [hs.ne']
    linarith [Real.cos_sq_add_sin_sq (Real.pi / 8)]
  rw [hhalf, sub_div, hcsc, ← Real.cot_eq_cos_div_sin, cot_pi_div_eight, one_add_silverRatio_sq_eq]

/-! ### Special-angle central-binomial series at $\pi/6$ and $\pi/8$ -/

private lemma div_odd_two_pow_mul_inv_pow (a c : ℝ) (n : ℕ) :
    a / ((2 * (n : ℝ) + 1) * 2 ^ (2 * n)) * c⁻¹ ^ n = a / ((2 * (n : ℝ) + 1) * (4 * c) ^ n) := by
  have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  rw [h4, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv,
    show ((2 * (n : ℝ) + 1) * 4 ^ n) * c ^ n = (2 * (n : ℝ) + 1) * (4 * c) ^ n by
      rw [mul_pow]; ring]

private lemma div_two_pow_mul_inv_pow (a c : ℝ) (n : ℕ) :
    a / 2 ^ (2 * n) * c⁻¹ ^ n = a / (4 * c) ^ n := by
  have h4 : (2 : ℝ) ^ (2 * n) = 4 ^ n := by rw [pow_mul]; norm_num
  rw [h4, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv, ← mul_pow]

/-- Odd-denominator ceiling-signed central-binomial series with $(4\sqrt{3})^n$ in `HasSum`
form ($\varphi = \pi / 6$). -/
theorem hasSum_ceil_centralBinom_div_odd_four_mul_sqrt_three :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * (4 * Real.sqrt 3) ^ n))
      (Real.sqrt (2 * Real.sqrt 3) * Real.arctan (Real.sqrt (2 - Real.sqrt 3))) := by
  have h := hasSum_ceil_centralBinom_div_odd_tan_of_pos (φ := Real.pi / 6)
    (by positivity) (by linarith [Real.pi_pos])
  have hcot : Real.cot (Real.pi / 6) = Real.sqrt 3 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]; ring
  rw [Real.sign_of_pos (by positivity), one_mul, hcot,
    show (Real.pi / 6) / 2 = Real.pi / 12 by ring, tan_pi_div_twelve] at h
  exact h.congr_fun fun n ↦ by
    rw [Real.tan_pi_div_six, one_div]; exact (div_odd_two_pow_mul_inv_pow _ (Real.sqrt 3) n).symm

/-- `tsum` form of `hasSum_ceil_centralBinom_div_odd_four_mul_sqrt_three`. -/
theorem tsum_ceil_centralBinom_div_odd_four_mul_sqrt_three :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * (4 * Real.sqrt 3) ^ n)) =
      Real.sqrt (2 * Real.sqrt 3) * Real.arctan (Real.sqrt (2 - Real.sqrt 3)) :=
  hasSum_ceil_centralBinom_div_odd_four_mul_sqrt_three.tsum_eq

/-- Unweighted ceiling-signed central-binomial series with $(4\sqrt{3})^n$ in `HasSum` form
($\varphi = \pi / 6$). -/
theorem hasSum_ceil_centralBinom_four_mul_sqrt_three :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / (4 * Real.sqrt 3) ^ n)
      (Real.sqrt (Real.sqrt 3) / 2) := by
  have h := hasSum_ceil_centralBinom_tan (φ := Real.pi / 6)
    (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six, show 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring,
    show (Real.pi / 6) / 2 + Real.pi / 4 = Real.pi / 3 by ring, Real.cos_pi_div_three,
    ← div_eq_mul_one_div] at h
  exact h.congr_fun fun n ↦ by
    rw [Real.tan_pi_div_six, one_div]; exact (div_two_pow_mul_inv_pow _ (Real.sqrt 3) n).symm

/-- `tsum` form of `hasSum_ceil_centralBinom_four_mul_sqrt_three`. -/
theorem tsum_ceil_centralBinom_four_mul_sqrt_three :
    (∑' n : ℕ,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / (4 * Real.sqrt 3) ^ n) =
      Real.sqrt (Real.sqrt 3) / 2 :=
  hasSum_ceil_centralBinom_four_mul_sqrt_three.tsum_eq

/-- Weighted ceiling-signed central-binomial series with $(4\sqrt{3})^n$ in `HasSum` form
($\varphi = \pi / 6$). -/
theorem hasSum_ceil_mul_centralBinom_four_mul_sqrt_three :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) *
        ((2 * n).choose n : ℝ) / (4 * Real.sqrt 3) ^ n)
      (-Real.sqrt (Real.sqrt 3) / 4) := by
  have h := hasSum_ceil_mul_centralBinom_tan (φ := Real.pi / 6)
    (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])
  have hrhs : (1 + 2 * Real.sin (Real.pi / 6)) / (2 * Real.sqrt (2 * Real.cos (Real.pi / 6))) *
      Real.sin (2 * (Real.pi / 6)) * Real.sin ((Real.pi / 6) / 2 - Real.pi / 4) =
      -Real.sqrt (Real.sqrt 3) / 4 := by
    rw [Real.sin_pi_div_six, Real.cos_pi_div_six,
      show 2 * (Real.pi / 6) = Real.pi / 3 by ring, Real.sin_pi_div_three,
      show (Real.pi / 6) / 2 - Real.pi / 4 = -(Real.pi / 6) by ring, Real.sin_neg,
      Real.sin_pi_div_six, show 2 * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring]
    have hsq : 0 < Real.sqrt (Real.sqrt 3) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hsq.ne']; rw [Real.sq_sqrt (by positivity)]; ring
  rw [hrhs] at h
  exact h.congr_fun fun n ↦ by
    rw [Real.tan_pi_div_six, one_div]; exact (div_two_pow_mul_inv_pow _ (Real.sqrt 3) n).symm

/-- `tsum` form of `hasSum_ceil_mul_centralBinom_four_mul_sqrt_three`. -/
theorem tsum_ceil_mul_centralBinom_four_mul_sqrt_three :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) *
        ((2 * n).choose n : ℝ) / (4 * Real.sqrt 3) ^ n) =
      -Real.sqrt (Real.sqrt 3) / 4 :=
  hasSum_ceil_mul_centralBinom_four_mul_sqrt_three.tsum_eq

/-- Odd-denominator ceiling-signed central-binomial series with $(4\delta)^n$ in `HasSum` form
($\varphi = \pi / 8$). -/
theorem hasSum_ceil_centralBinom_div_odd_four_mul_silverRatio :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * (4 * silverRatio) ^ n))
      (Real.sqrt (2 * silverRatio) *
        Real.arctan (Real.sqrt (Real.sqrt (Real.sqrt 8 * silverRatio) - silverRatio))) := by
  have h := hasSum_ceil_centralBinom_div_odd_tan_of_pos (φ := Real.pi / 8)
    (by positivity) (by linarith [Real.pi_pos])
  rw [Real.sign_of_pos (by positivity), one_mul, cot_pi_div_eight,
    show (Real.pi / 8) / 2 = Real.pi / 16 by ring, tan_pi_div_sixteen] at h
  exact h.congr_fun fun n ↦ by
    rw [tan_pi_div_eight]; exact (div_odd_two_pow_mul_inv_pow _ silverRatio n).symm

/-- `tsum` form of `hasSum_ceil_centralBinom_div_odd_four_mul_silverRatio`. -/
theorem tsum_ceil_centralBinom_div_odd_four_mul_silverRatio :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) /
        ((2 * (n : ℝ) + 1) * (4 * silverRatio) ^ n)) =
      Real.sqrt (2 * silverRatio) *
        Real.arctan (Real.sqrt (Real.sqrt (Real.sqrt 8 * silverRatio) - silverRatio)) :=
  hasSum_ceil_centralBinom_div_odd_four_mul_silverRatio.tsum_eq

private lemma sqrt_two_mul_silverRatio_eq : Real.sqrt 2 * silverRatio = 2 + Real.sqrt 2 := by
  rw [silverRatio_def]; nlinarith [Real.sq_sqrt zero_le_two]

private lemma sqrt_sqrt_two_mul_silverRatio_lt_two :
    Real.sqrt (Real.sqrt 2 * silverRatio) < 2 := by
  have h1 : Real.sqrt 2 * silverRatio < 4 := by
    rw [sqrt_two_mul_silverRatio_eq]; linarith [sqrt_two_lt_two]
  have hsq := Real.sq_sqrt (by positivity [silverRatio_pos] : 0 ≤ Real.sqrt 2 * silverRatio)
  nlinarith [Real.sqrt_nonneg (Real.sqrt 2 * silverRatio)]

private lemma cos_pi_div_sixteen_add_pi_div_four_eq :
    Real.cos (Real.pi / 16 + Real.pi / 4) =
      Real.sqrt (Real.sqrt 2 * silverRatio) /
        (Real.sqrt 2 * (Real.sqrt (2 + Real.sqrt (Real.sqrt 2 * silverRatio)) +
          Real.sqrt (2 - Real.sqrt (Real.sqrt 2 * silverRatio)))) := by
  have hinner_lt := sqrt_sqrt_two_mul_silverRatio_lt_two
  set A : ℝ := Real.sqrt (2 + Real.sqrt (Real.sqrt 2 * silverRatio))
  set B : ℝ := Real.sqrt (2 - Real.sqrt (Real.sqrt 2 * silverRatio))
  have hAB_pos : 0 < A + B := add_pos (Real.sqrt_pos.mpr (by positivity [silverRatio_pos]))
    (Real.sqrt_pos.mpr (by linarith))
  have hdiff : (A - B) * (A + B) = 2 * Real.sqrt (Real.sqrt 2 * silverRatio) := by
    calc (A - B) * (A + B) = A ^ 2 - B ^ 2 := by ring
      _ = (2 + Real.sqrt (Real.sqrt 2 * silverRatio)) -
            (2 - Real.sqrt (Real.sqrt 2 * silverRatio)) := by
            rw [Real.sq_sqrt (by positivity [silverRatio_pos]), Real.sq_sqrt (by linarith)]
      _ = 2 * Real.sqrt (Real.sqrt 2 * silverRatio) := by ring
  rw [Real.cos_add, cos_pi_div_sixteen, sin_pi_div_sixteen, Real.cos_pi_div_four,
    Real.sin_pi_div_four, ← sqrt_two_mul_silverRatio_eq]
  change A / 2 * (Real.sqrt 2 / 2) - B / 2 * (Real.sqrt 2 / 2) =
    Real.sqrt (Real.sqrt 2 * silverRatio) / (Real.sqrt 2 * (A + B))
  set s2 : ℝ := Real.sqrt 2
  have hs2_ne : s2 ≠ 0 := by dsimp [s2]; positivity
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [hs2_ne, hAB_pos.ne']; rw [hs2_sq]; linear_combination 2 * hdiff

/-- Unweighted ceiling-signed central-binomial series with $(4\delta)^n$ in `HasSum` form
($\varphi = \pi / 8$). -/
theorem hasSum_ceil_centralBinom_four_mul_silverRatio :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / (4 * silverRatio) ^ n)
      (Real.sqrt (silverRatio * Real.sqrt (Real.sqrt 8 * silverRatio)) /
        (Real.sqrt 2 * (Real.sqrt (2 + Real.sqrt (Real.sqrt 2 * silverRatio)) +
          Real.sqrt (2 - Real.sqrt (Real.sqrt 2 * silverRatio))))) := by
  have h := hasSum_ceil_centralBinom_tan (φ := Real.pi / 8)
    (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])
  have hnum : Real.sqrt (2 * Real.cos (Real.pi / 8)) * Real.sqrt (Real.sqrt 2 * silverRatio) =
      Real.sqrt (silverRatio * Real.sqrt (Real.sqrt 8 * silverRatio)) := by
    have h2cos : 2 * Real.cos (Real.pi / 8) = Real.sqrt (Real.sqrt 2 * silverRatio) := by
      rw [cos_pi_div_eight, sqrt_two_mul_silverRatio_eq]; ring
    rw [h2cos, ← Real.sqrt_mul (by positivity [silverRatio_pos])]; congr 1
    have h4 : Real.sqrt 2 * Real.sqrt 8 = 4 := by
      rw [sqrt_eight_eq_two_mul_sqrt_two]; nlinarith [Real.sq_sqrt zero_le_two]
    have hprod : Real.sqrt (Real.sqrt 2 * silverRatio) *
        Real.sqrt (Real.sqrt 8 * silverRatio) = 2 * silverRatio := by
      rw [← Real.sqrt_mul (by positivity [silverRatio_pos]),
        show (Real.sqrt 2 * silverRatio) * (Real.sqrt 8 * silverRatio) =
          (Real.sqrt 2 * Real.sqrt 8) * silverRatio ^ 2 by ring,
        h4, show (4 : ℝ) * silverRatio ^ 2 = (2 * silverRatio) ^ 2 by ring,
        Real.sqrt_sq (by positivity [silverRatio_pos])]
    have hsq8_pos : 0 < Real.sqrt (Real.sqrt 8 * silverRatio) :=
      Real.sqrt_pos.mpr (by positivity [silverRatio_pos])
    apply mul_right_cancel₀ hsq8_pos.ne'
    calc Real.sqrt (Real.sqrt 2 * silverRatio) * (Real.sqrt 2 * silverRatio) *
          Real.sqrt (Real.sqrt 8 * silverRatio)
      _ = (Real.sqrt (Real.sqrt 2 * silverRatio) * Real.sqrt (Real.sqrt 8 * silverRatio)) *
            (Real.sqrt 2 * silverRatio) := by ring
      _ = silverRatio * (Real.sqrt 8 * silverRatio) := by
            rw [hprod, sqrt_eight_eq_two_mul_sqrt_two]; ring
      _ = silverRatio * Real.sqrt (Real.sqrt 8 * silverRatio) *
            Real.sqrt (Real.sqrt 8 * silverRatio) := by
            rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity [silverRatio_pos])]
  rw [show (Real.pi / 8) / 2 = Real.pi / 16 by ring, cos_pi_div_sixteen_add_pi_div_four_eq,
    mul_div_assoc', hnum] at h
  exact h.congr_fun fun n ↦ by
    rw [tan_pi_div_eight]; exact (div_two_pow_mul_inv_pow _ silverRatio n).symm

/-- `tsum` form of `hasSum_ceil_centralBinom_four_mul_silverRatio`. -/
theorem tsum_ceil_centralBinom_four_mul_silverRatio :
    (∑' n : ℕ,
        (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * ((2 * n).choose n : ℝ) / (4 * silverRatio) ^ n) =
      Real.sqrt (silverRatio * Real.sqrt (Real.sqrt 8 * silverRatio)) /
        (Real.sqrt 2 * (Real.sqrt (2 + Real.sqrt (Real.sqrt 2 * silverRatio)) +
          Real.sqrt (2 - Real.sqrt (Real.sqrt 2 * silverRatio)))) :=
  hasSum_ceil_centralBinom_four_mul_silverRatio.tsum_eq

/-- Weighted ceiling-signed central-binomial series with $(4\delta)^n$ in `HasSum` form
($\varphi = \pi / 8$, with the exact denominator factor $4\sqrt{\sqrt{\sqrt{8}\,\delta}}$). -/
theorem hasSum_ceil_mul_centralBinom_four_mul_silverRatio :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) *
        ((2 * n).choose n : ℝ) / (4 * silverRatio) ^ n)
      (-(Real.sqrt (2 * silverRatio) + Real.sqrt (Real.sqrt 8)) /
        (4 * Real.sqrt (Real.sqrt (Real.sqrt 8 * silverRatio)) *
          (Real.sqrt (2 + Real.sqrt (Real.sqrt 2 * silverRatio)) +
            Real.sqrt (2 - Real.sqrt (Real.sqrt 2 * silverRatio))))) := by
  have h := hasSum_ceil_mul_centralBinom_tan (φ := Real.pi / 8)
    (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])
  have h2_lt := sqrt_two_lt_two
  have hinner_lt := sqrt_sqrt_two_mul_silverRatio_lt_two
  set S : ℝ := Real.sqrt (2 + Real.sqrt (Real.sqrt 2 * silverRatio)) +
    Real.sqrt (2 - Real.sqrt (Real.sqrt 2 * silverRatio))
  have hS_pos : 0 < S := add_pos (Real.sqrt_pos.mpr (by positivity [silverRatio_pos]))
    (Real.sqrt_pos.mpr (by linarith))
  have hsin_diff : Real.sin ((Real.pi / 8) / 2 - Real.pi / 4) =
      -(Real.sqrt (Real.sqrt 2 * silverRatio) / (Real.sqrt 2 * S)) := by
    rw [show (Real.pi / 8) / 2 - Real.pi / 4 =
        (Real.pi / 16 + Real.pi / 4) - Real.pi / 2 by ring,
      Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
      cos_pi_div_sixteen_add_pi_div_four_eq]; dsimp [S]; ring
  have hrad_prod : Real.sqrt (Real.sqrt (Real.sqrt 2 * silverRatio)) *
      Real.sqrt (Real.sqrt (Real.sqrt 8 * silverRatio)) = Real.sqrt (2 * silverRatio) := by
    rw [← Real.sqrt_mul (by positivity [silverRatio_pos])]; congr 1
    rw [← Real.sqrt_mul (by positivity [silverRatio_pos]),
      show (Real.sqrt 2 * silverRatio) * (Real.sqrt 8 * silverRatio) =
        (Real.sqrt 2 * Real.sqrt 8) * silverRatio ^ 2 by ring,
      sqrt_eight_eq_two_mul_sqrt_two,
      show Real.sqrt 2 * (2 * Real.sqrt 2) = 2 * Real.sqrt 2 ^ 2 by ring,
      Real.sq_sqrt zero_le_two, show 2 * 2 * silverRatio ^ 2 = (2 * silverRatio) ^ 2 by ring,
      Real.sqrt_sq (by positivity [silverRatio_pos])]
  have hsin_mul_rad : 2 * Real.sin (Real.pi / 8) * Real.sqrt (2 * silverRatio) =
      Real.sqrt (Real.sqrt 8) := by
    rw [sin_pi_div_eight, show 2 * (Real.sqrt (2 - Real.sqrt 2) / 2) =
      Real.sqrt (2 - Real.sqrt 2) by ring, ← Real.sqrt_mul (by linarith)]; congr 1
    rw [silverRatio_def, sqrt_eight_eq_two_mul_sqrt_two]; nlinarith [Real.sq_sqrt zero_le_two]
  have hrhs : (1 + 2 * Real.sin (Real.pi / 8)) / (2 * Real.sqrt (2 * Real.cos (Real.pi / 8))) *
      Real.sin (2 * (Real.pi / 8)) * Real.sin ((Real.pi / 8) / 2 - Real.pi / 4) =
      -(Real.sqrt (2 * silverRatio) + Real.sqrt (Real.sqrt 8)) /
        (4 * Real.sqrt (Real.sqrt (Real.sqrt 8 * silverRatio)) * S) := by
    have h2cos : 2 * Real.cos (Real.pi / 8) = Real.sqrt (Real.sqrt 2 * silverRatio) := by
      rw [cos_pi_div_eight, sqrt_two_mul_silverRatio_eq]; ring
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four, hsin_diff, h2cos]
    set r2 : ℝ := Real.sqrt (Real.sqrt 2 * silverRatio); set d1 : ℝ := Real.sqrt r2
    set d2 : ℝ := Real.sqrt (Real.sqrt (Real.sqrt 8 * silverRatio)); set s2 : ℝ := Real.sqrt 2
    have hd1 : 0 < d1 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity [silverRatio_pos]))
    have hd2 : 0 < d2 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity [silverRatio_pos]))
    have hs2_ne : s2 ≠ 0 := by dsimp [s2]; positivity
    have hr2_eq : r2 = d1 ^ 2 := (Real.sq_sqrt (by dsimp [r2]; positivity [silverRatio_pos])).symm
    have hnum_rel : (1 + 2 * Real.sin (Real.pi / 8)) * (d1 * d2) =
        Real.sqrt (2 * silverRatio) + Real.sqrt (Real.sqrt 8) := by
      rw [hrad_prod, add_mul, one_mul, hsin_mul_rad]
    change (1 + 2 * Real.sin (Real.pi / 8)) / (2 * d1) * (s2 / 2) * -(r2 / (s2 * S)) =
      -(Real.sqrt (2 * silverRatio) + Real.sqrt (Real.sqrt 8)) / (4 * d2 * S)
    rw [hr2_eq]; field_simp [hd1.ne', hd2.ne', hS_pos.ne', hs2_ne]
    linear_combination -4 * hnum_rel
  rw [hrhs] at h
  exact h.congr_fun fun n ↦ by
    rw [tan_pi_div_eight]; exact (div_two_pow_mul_inv_pow _ silverRatio n).symm

/-- `tsum` form of `hasSum_ceil_mul_centralBinom_four_mul_silverRatio`. -/
theorem tsum_ceil_mul_centralBinom_four_mul_silverRatio :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) *
        ((2 * n).choose n : ℝ) / (4 * silverRatio) ^ n) =
      -(Real.sqrt (2 * silverRatio) + Real.sqrt (Real.sqrt 8)) /
        (4 * Real.sqrt (Real.sqrt (Real.sqrt 8 * silverRatio)) *
          (Real.sqrt (2 + Real.sqrt (Real.sqrt 2 * silverRatio)) +
            Real.sqrt (2 - Real.sqrt (Real.sqrt 2 * silverRatio)))) :=
  hasSum_ceil_mul_centralBinom_four_mul_silverRatio.tsum_eq

/-- Counterexample showing that the weighted ceiling-signed $(4\delta)^n$ series does not equal
the expression with $\delta$ placed outside the inner square root
$4\sqrt{\sqrt{\sqrt{8}}\,\delta}$. -/
theorem tsum_ceil_mul_centralBinom_four_mul_silverRatio_ne :
    (∑' n : ℕ, (-1 : ℝ) ^ (⌈(n : ℝ) / 2⌉ : ℤ) * (n : ℝ) *
        ((2 * n).choose n : ℝ) / (4 * silverRatio) ^ n) ≠
      -(Real.sqrt (2 * silverRatio) + Real.sqrt (Real.sqrt 8)) /
        (4 * Real.sqrt (Real.sqrt (Real.sqrt 8) * silverRatio) *
          (Real.sqrt (2 + Real.sqrt (Real.sqrt 2 * silverRatio)) +
            Real.sqrt (2 - Real.sqrt (Real.sqrt 2 * silverRatio)))) := by
  rw [tsum_ceil_mul_centralBinom_four_mul_silverRatio]
  intro heq
  have hinner_lt := sqrt_sqrt_two_mul_silverRatio_lt_two
  set N : ℝ := -(Real.sqrt (2 * silverRatio) + Real.sqrt (Real.sqrt 8))
  set S : ℝ := Real.sqrt (2 + Real.sqrt (Real.sqrt 2 * silverRatio)) +
    Real.sqrt (2 - Real.sqrt (Real.sqrt 2 * silverRatio))
  have hN_ne : N ≠ 0 := neg_ne_zero.mpr (by positivity [silverRatio_pos])
  have hS_ne : S ≠ 0 := (add_pos (Real.sqrt_pos.mpr (by positivity [silverRatio_pos]))
    (Real.sqrt_pos.mpr (by linarith))).ne'
  have hr1 : 0 < Real.sqrt (Real.sqrt (Real.sqrt 8 * silverRatio)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity [silverRatio_pos]))
  have hr2 : 0 < Real.sqrt (Real.sqrt (Real.sqrt 8) * silverRatio) :=
    Real.sqrt_pos.mpr (by positivity [silverRatio_pos])
  have hden_eq : 4 * Real.sqrt (Real.sqrt (Real.sqrt 8 * silverRatio)) * S =
      4 * Real.sqrt (Real.sqrt (Real.sqrt 8) * silverRatio) * S :=
    mul_left_cancel₀ hN_ne ((div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hr1.ne') hS_ne)
      (mul_ne_zero (mul_ne_zero (by norm_num) hr2.ne') hS_ne)).mp heq).symm
  have hrad_eq : Real.sqrt (Real.sqrt (Real.sqrt 8 * silverRatio)) =
      Real.sqrt (Real.sqrt (Real.sqrt 8) * silverRatio) := by
    have := mul_right_cancel₀ hS_ne hden_eq; linarith
  have hsq1 : Real.sqrt (Real.sqrt (Real.sqrt 8 * silverRatio)) ^ 2 =
      Real.sqrt (Real.sqrt (Real.sqrt 8) * silverRatio) ^ 2 := congr_arg (· ^ 2) hrad_eq
  rw [Real.sq_sqrt (by positivity [silverRatio_pos]),
    Real.sq_sqrt (by positivity [silverRatio_pos]), Real.sqrt_mul (by positivity)] at hsq1
  have hsq_sr : Real.sqrt silverRatio = silverRatio :=
    mul_left_cancel₀ (by positivity : Real.sqrt (Real.sqrt 8) ≠ 0) hsq1
  have hsq2 : Real.sqrt silverRatio ^ 2 = silverRatio ^ 2 := congr_arg (· ^ 2) hsq_sr
  rw [Real.sq_sqrt silverRatio_pos.le, silverRatio_sq] at hsq2
  linarith [silverRatio_pos]

end Papers.arxiv_2505_11575

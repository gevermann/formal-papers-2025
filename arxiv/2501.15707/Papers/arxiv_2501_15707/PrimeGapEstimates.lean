module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Zhao, "Proof of Existence of Integers
   Excluding Two Residue Values in a Specific Range", arXiv:2501.15707v1,
   https://arxiv.org/abs/2501.15707v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.LargeSieve.Arithmetic
public import PaperLib.NumberTheory.EulerProduct.MertensProduct

/-!
# Discrete-Difference Estimates, Short-Interval Brun--Titchmarsh Bridge, and Parity Obstructions

This module establishes the calculus discrete-difference estimates, the short-interval
Brun--Titchmarsh prime-counting upper bound across consecutive prime squares, and the parity /
modulo-$2$ residue obstructions supporting `main.tex`
(lines 255--486):
* the main approximation $\widetilde{R}_c(p) = \frac{c_{\mathrm{gen}}(c)^c}{2^c}
  \frac{p^2}{(\ln p)^c}$ (`Papers.arxiv_2501_15707.mainApprox`), positivity for $p > 1$, and
  $c = 2$ specialization;
* mean-value discrete-difference bounds for $(\ln x)^{-c}$, $x^2 / (\ln x)^c$, and
  `Papers.arxiv_2501_15707.mainApprox`, together with the $c = 2$ asymptotic
  $\widetilde{R}_2(x + h) - \widetilde{R}_2(x) =
  \frac{c_{\mathrm{gen}}(2)^2 h}{2} \frac{x}{(\ln x)^2} [1 + O(1 / \ln x)]$;
* the short-interval Brun--Titchmarsh bridge specializing `LargeSieve.brun_titchmarsh_bound` to
  modulus $1$ and bounding the number of primes in $(p_k^2, p_{k+1}^2]$ for $p_{k+1} - p_k = h$;
* the exact parity discrepancy $|\#([a, b) \cap (2\mathbb{Z} + 1)) - (b - a) / 2| \le 1 / 2$
  (including on $[p_k^2, p_{k+1}^2)$) and the impossibility of avoiding two distinct residue classes
  modulo $2$.

## Main declarations

- `Papers.arxiv_2501_15707.mainApprox`, `Papers.arxiv_2501_15707.mainApprox_def`,
  `Papers.arxiv_2501_15707.mainApprox_apply`, `Papers.arxiv_2501_15707.mainApprox_pos`,
  `Papers.arxiv_2501_15707.mainApprox_ne_zero`, `Papers.arxiv_2501_15707.mainApprox_two_eq`
- `Papers.arxiv_2501_15707.exists_abs_inv_rpow_log_add_sub_le`,
  `Papers.arxiv_2501_15707.exists_abs_sq_div_rpow_log_add_sub_le`,
  `Papers.arxiv_2501_15707.exists_abs_sq_div_log_sq_add_sub_le`,
  `Papers.arxiv_2501_15707.exists_abs_mainApprox_add_sub_le`,
  `Papers.arxiv_2501_15707.exists_abs_mainApprox_two_div_sub_one_le`,
  `Papers.arxiv_2501_15707.mainApprox_two_add_sub_asymptotic`,
  `Papers.arxiv_2501_15707.tendsto_mainApprox_two_add_sub_div`
- `Papers.arxiv_2501_15707.primeCountMod_one_eq_primeCounting_floor`,
  `Papers.arxiv_2501_15707.primeCounting_floor_sub_le_brunTitchmarsh`,
  `Papers.arxiv_2501_15707.one_le_of_nth_prime_gap_ge_two`,
  `Papers.arxiv_2501_15707.three_le_nth_prime_of_gap_ge_two`,
  `Papers.arxiv_2501_15707.card_primes_Ioc_sq_prime_succ_le`
- `Papers.arxiv_2501_15707.abs_odd_count_Ico_sub_half_le`,
  `Papers.arxiv_2501_15707.abs_odd_count_Ico_sq_nth_prime_sub_half_le`,
  `Papers.arxiv_2501_15707.not_exists_avoiding_residues_mod_two`,
  `Papers.arxiv_2501_15707.not_exists_avoiding_two_residues_mod_two`

## Source correspondence

`main.tex` (lines 255--486):
- Lines 255--269 (`\widetilde{R}(p)` definition and $c = 2$ form):
  `Papers.arxiv_2501_15707.mainApprox`, `Papers.arxiv_2501_15707.mainApprox_def`,
  `Papers.arxiv_2501_15707.mainApprox_apply`, `Papers.arxiv_2501_15707.mainApprox_pos`,
  `Papers.arxiv_2501_15707.mainApprox_ne_zero`, `Papers.arxiv_2501_15707.mainApprox_two_eq`.
- Lines 310--456 (discrete difference of $x^2 / (\ln x)^2$ and
  $\widetilde{R}(p+h) - \widetilde{R}(p)$) and lines 485--486 (Remark 3, extension to real $c > 0$,
  making explicit the leading constant $c_{\mathrm{gen}}(c)^c / 2^{c - 1} \cdot h$ suppressed by
  $\approx$):
  `Papers.arxiv_2501_15707.exists_abs_inv_rpow_log_add_sub_le`,
  `Papers.arxiv_2501_15707.exists_abs_sq_div_rpow_log_add_sub_le`,
  `Papers.arxiv_2501_15707.exists_abs_sq_div_log_sq_add_sub_le`,
  `Papers.arxiv_2501_15707.exists_abs_mainApprox_add_sub_le`,
  `Papers.arxiv_2501_15707.exists_abs_mainApprox_two_div_sub_one_le`,
  `Papers.arxiv_2501_15707.mainApprox_two_add_sub_asymptotic`,
  `Papers.arxiv_2501_15707.tendsto_mainApprox_two_add_sub_div`.
- Lines 271--302 (gap telescoping bridge via short-interval prime counting):
  `Papers.arxiv_2501_15707.primeCountMod_one_eq_primeCounting_floor`,
  `Papers.arxiv_2501_15707.primeCounting_floor_sub_le_brunTitchmarsh`,
  `Papers.arxiv_2501_15707.one_le_of_nth_prime_gap_ge_two`,
  `Papers.arxiv_2501_15707.three_le_nth_prime_of_gap_ge_two`,
  `Papers.arxiv_2501_15707.card_primes_Ioc_sq_prime_succ_le`.
- Lines 472--480 (Remark 1, parity counting in $[p_k^2, p_{k+1}^2)$) and Introduction (excluding
  $p = 2$ for two residues):
  `Papers.arxiv_2501_15707.abs_odd_count_Ico_sub_half_le`,
  `Papers.arxiv_2501_15707.abs_odd_count_Ico_sq_nth_prime_sub_half_le`,
  `Papers.arxiv_2501_15707.not_exists_avoiding_residues_mod_two`,
  `Papers.arxiv_2501_15707.not_exists_avoiding_two_residues_mod_two`.
-/

@[expose] public section

open Asymptotics Filter Finset EulerProduct
open scoped Topology

namespace Papers.arxiv_2501_15707

/-! ### Main Approximation Function -/

section MainApproximation

/-- Main asymptotic approximation
$\widetilde{R}_c(p) = \frac{c_{\mathrm{gen}}(c)^c}{2^c} \frac{p^2}{(\ln p)^c}$
for $p^2 \prod_{c < q < p^2} (1 - c / q)$. -/
noncomputable def mainApprox (c p : ℝ) : ℝ :=
  (mertensGenConst c) ^ c / (2 : ℝ) ^ c * (p ^ 2 / (Real.log p) ^ c)

/-- Function-level defining equation for `Papers.arxiv_2501_15707.mainApprox`. -/
lemma mainApprox_def :
    mainApprox = fun c p : ℝ ↦
      (mertensGenConst c) ^ c / (2 : ℝ) ^ c * (p ^ 2 / (Real.log p) ^ c) := rfl

/-- Evaluation equation for `Papers.arxiv_2501_15707.mainApprox`. -/
@[simp, grind =]
lemma mainApprox_apply (c p : ℝ) :
    mainApprox c p = (mertensGenConst c) ^ c / (2 : ℝ) ^ c * (p ^ 2 / (Real.log p) ^ c) := rfl

/-- For every real $c$ and every $p > 1$, `Papers.arxiv_2501_15707.mainApprox c p` is strictly
positive. -/
theorem mainApprox_pos (c : ℝ) {p : ℝ} (hp : 1 < p) : 0 < mainApprox c p := by
  rw [mainApprox_apply]
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hlog_pos : 0 < Real.log p := Real.log_pos hp
  have hconst_pos : 0 < mertensGenConst c := mertensGenConst_pos c
  positivity

/-- For every real $c$ and every $p > 1$, `Papers.arxiv_2501_15707.mainApprox c p` is nonzero. -/
theorem mainApprox_ne_zero (c : ℝ) {p : ℝ} (hp : 1 < p) : mainApprox c p ≠ 0 :=
  (mainApprox_pos c hp).ne'

/-- Explicit $c = 2$ specialization:
`mainApprox 2 p = (mertensGenConst 2) ^ 2 / 4 * (p ^ 2 / (Real.log p) ^ 2)`. -/
theorem mainApprox_two_eq (p : ℝ) :
    mainApprox 2 p = (mertensGenConst 2) ^ 2 / 4 * (p ^ 2 / (Real.log p) ^ 2) := by
  rw [mainApprox_apply]
  norm_num

end MainApproximation

/-! ### Discrete-Difference Estimates for `x ^ 2 / (Real.log x) ^ c` and `mainApprox` -/

section DiscreteDifference

/-- Mean-value discrete-difference bound for $(\ln x)^{-c}$: for every real $c > 0$, there exists
$C > 0$ such that for all $x \ge 3$ and $h \ge 0$,
$|(\ln(x + h))^{-c} - (\ln x)^{-c}| \le \frac{C h}{x (\ln x)^{c + 1}}$. -/
theorem exists_abs_inv_rpow_log_add_sub_le {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x → ∀ h : ℝ, 0 ≤ h →
      |(Real.log (x + h)) ^ (-c) - (Real.log x) ^ (-c)| ≤
        C * h / (x * (Real.log x) ^ (c + 1)) := by
  refine ⟨c, hc, fun x hx h hh ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let f : ℝ → ℝ := fun t ↦ (Real.log t) ^ (-c)
  let f' : ℝ → ℝ := fun t ↦ t⁻¹ * (-c) * (Real.log t) ^ (-c - 1)
  have hderiv : ∀ t ∈ Set.Icc x (x + h), HasDerivWithinAt f (f' t) (Set.Icc x (x + h)) t := by
    intro t ht
    have ht_ge3 : 3 ≤ t := hx.trans ht.1
    have ht_ne : t ≠ 0 := by linarith
    have hlogt_ne : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    exact ((Real.hasDerivAt_log ht_ne).rpow_const (Or.inl hlogt_ne)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc x (x + h), ‖f' t‖ ≤ c / (x * (Real.log x) ^ (c + 1)) := by
    intro t ht
    have ht_ge : x ≤ t := ht.1
    have ht_pos : 0 < t := hx_pos.trans_le ht_ge
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have hlog_le : Real.log x ≤ Real.log t := Real.log_le_log hx_pos ht_ge
    have hrpow_le : (Real.log x) ^ (c + 1) ≤ (Real.log t) ^ (c + 1) :=
      Real.rpow_le_rpow hlogx_pos.le hlog_le (by linarith)
    have hden_le : x * (Real.log x) ^ (c + 1) ≤ t * (Real.log t) ^ (c + 1) :=
      mul_le_mul ht_ge hrpow_le (Real.rpow_pos_of_pos hlogx_pos (c + 1)).le ht_pos.le
    have hnorm : ‖f' t‖ = c / (t * (Real.log t) ^ (c + 1)) := by
      rw [Real.norm_eq_abs]
      dsimp only [f']
      have hsub : -c - 1 = -(c + 1) := by ring
      rw [hsub, Real.rpow_neg hlogt_pos.le, abs_mul, abs_mul, abs_inv, abs_neg,
        abs_of_pos ht_pos, abs_of_pos hc, abs_inv,
        abs_of_pos (Real.rpow_pos_of_pos hlogt_pos (c + 1))]
      ring
    rw [hnorm]
    exact div_le_div_of_nonneg_left hc.le
      (mul_pos hx_pos (Real.rpow_pos_of_pos hlogx_pos _)) hden_le
  have hmvt := (convex_Icc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hh] at hmvt
  simpa only [f, div_mul_eq_mul_div] using hmvt

/-- Discrete-difference remainder estimate for $x^2 / (\ln x)^c$: for every real $c > 0$, there
exists $C > 0$ such that for all $x \ge 3$ and $h \ge 0$,
$\left|\frac{(x + h)^2}{(\ln(x + h))^c} - \frac{x^2}{(\ln x)^c} -
\frac{2 h x}{(\ln x)^c}\right| \le C (h + h^2) \frac{x}{(\ln x)^{c + 1}}$. -/
theorem exists_abs_sq_div_rpow_log_add_sub_le {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x → ∀ h : ℝ, 0 ≤ h →
      |(x + h) ^ 2 / (Real.log (x + h)) ^ c - x ^ 2 / (Real.log x) ^ c -
          2 * h * x / (Real.log x) ^ c| ≤
        C * (h + h ^ 2) * (x / (Real.log x) ^ (c + 1)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_inv_rpow_log_add_sub_le hc
  refine ⟨2 * C₁ + 1, by positivity, fun x hx h hh ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogxh_pos : 0 < Real.log (x + h) := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ Real.log (x + h) := Real.log_le_log hx_pos (by linarith)
  have hL_le : (Real.log (x + h)) ^ (-c) ≤ (Real.log x) ^ (-c) := by
    rw [Real.rpow_neg hlogxh_pos.le, Real.rpow_neg hlogx_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hlogx_pos c)
      (Real.rpow_le_rpow hlogx_pos.le hlogx_le hc.le)
  have hsplit :
      (x + h) ^ 2 / (Real.log (x + h)) ^ c - x ^ 2 / (Real.log x) ^ c -
          2 * h * x / (Real.log x) ^ c =
        x ^ 2 * ((Real.log (x + h)) ^ (-c) - (Real.log x) ^ (-c)) +
          2 * h * x * ((Real.log (x + h)) ^ (-c) - (Real.log x) ^ (-c)) +
          h ^ 2 * (Real.log (x + h)) ^ (-c) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ← Real.rpow_neg hlogxh_pos.le, ← Real.rpow_neg hlogx_pos.le]
    ring
  rw [hsplit]
  have hdiff := hC₁ x hx h hh
  have hden_pos : 0 < (Real.log x) ^ (c + 1) := Real.rpow_pos_of_pos hlogx_pos (c + 1)
  have h1 : |x ^ 2 * ((Real.log (x + h)) ^ (-c) - (Real.log x) ^ (-c))| ≤
      C₁ * h * (x / (Real.log x) ^ (c + 1)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    calc x ^ 2 * |(Real.log (x + h)) ^ (-c) - (Real.log x) ^ (-c)|
        ≤ x ^ 2 * (C₁ * h / (x * (Real.log x) ^ (c + 1))) :=
          mul_le_mul_of_nonneg_left hdiff (sq_nonneg x)
      _ = C₁ * h * (x / (Real.log x) ^ (c + 1)) := by
          have hx_ne : x ≠ 0 := hx_pos.ne'
          field_simp
  have h2 : |2 * h * x * ((Real.log (x + h)) ^ (-c) - (Real.log x) ^ (-c))| ≤
      2 * C₁ * h ^ 2 * (x / (Real.log x) ^ (c + 1)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * h * x)]
    have hx_ge1 : 1 ≤ x := by linarith
    calc 2 * h * x * |(Real.log (x + h)) ^ (-c) - (Real.log x) ^ (-c)|
        ≤ 2 * h * x * (C₁ * h / (x * (Real.log x) ^ (c + 1))) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 2 * C₁ * h ^ 2 * (1 / (Real.log x) ^ (c + 1)) := by
          have hx_ne : x ≠ 0 := hx_pos.ne'
          field_simp
      _ ≤ 2 * C₁ * h ^ 2 * (x / (Real.log x) ^ (c + 1)) := by
          gcongr
  have h3 : |h ^ 2 * (Real.log (x + h)) ^ (-c)| ≤ h ^ 2 * (x / (Real.log x) ^ (c + 1)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg h),
      abs_of_pos (Real.rpow_pos_of_pos hlogxh_pos (-c))]
    have hlog_self : Real.log x ≤ x := Real.log_le_self hx_pos.le
    have hL_eq : (Real.log x) ^ (-c) = Real.log x / (Real.log x) ^ (c + 1) := by
      rw [Real.rpow_add hlogx_pos, Real.rpow_one, Real.rpow_neg hlogx_pos.le]
      have hlogx_ne : Real.log x ≠ 0 := hlogx_pos.ne'
      field_simp
    calc h ^ 2 * (Real.log (x + h)) ^ (-c)
        ≤ h ^ 2 * (Real.log x) ^ (-c) := mul_le_mul_of_nonneg_left hL_le (sq_nonneg h)
      _ = h ^ 2 * (Real.log x / (Real.log x) ^ (c + 1)) := by rw [hL_eq]
      _ ≤ h ^ 2 * (x / (Real.log x) ^ (c + 1)) := by gcongr
  have htri :
      |x ^ 2 * ((Real.log (x + h)) ^ (-c) - (Real.log x) ^ (-c)) +
          2 * h * x * ((Real.log (x + h)) ^ (-c) - (Real.log x) ^ (-c)) +
          h ^ 2 * (Real.log (x + h)) ^ (-c)| ≤
        |x ^ 2 * ((Real.log (x + h)) ^ (-c) - (Real.log x) ^ (-c))| +
          |2 * h * x * ((Real.log (x + h)) ^ (-c) - (Real.log x) ^ (-c))| +
          |h ^ 2 * (Real.log (x + h)) ^ (-c)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  refine htri.trans ?_
  have hsum_le :
      C₁ * h * (x / (Real.log x) ^ (c + 1)) + 2 * C₁ * h ^ 2 * (x / (Real.log x) ^ (c + 1)) +
          h ^ 2 * (x / (Real.log x) ^ (c + 1)) ≤
        (2 * C₁ + 1) * (h + h ^ 2) * (x / (Real.log x) ^ (c + 1)) := by
    have hcoeff : C₁ * h + (2 * C₁ + 1) * h ^ 2 ≤ (2 * C₁ + 1) * (h + h ^ 2) := by
      nlinarith
    have hxr_nn : 0 ≤ x / (Real.log x) ^ (c + 1) := div_nonneg hx_pos.le hden_pos.le
    calc C₁ * h * (x / (Real.log x) ^ (c + 1)) + 2 * C₁ * h ^ 2 * (x / (Real.log x) ^ (c + 1)) +
            h ^ 2 * (x / (Real.log x) ^ (c + 1))
        = (C₁ * h + (2 * C₁ + 1) * h ^ 2) * (x / (Real.log x) ^ (c + 1)) := by ring
      _ ≤ (2 * C₁ + 1) * (h + h ^ 2) * (x / (Real.log x) ^ (c + 1)) :=
          mul_le_mul_of_nonneg_right hcoeff hxr_nn
  linarith

/-- Specialization of `Papers.arxiv_2501_15707.exists_abs_sq_div_rpow_log_add_sub_le` to $c = 2$:
there exists $C > 0$ such that for all $x \ge 3$ and $h \ge 0$,
$\left|\frac{(x + h)^2}{(\ln(x + h))^2} - \frac{x^2}{(\ln x)^2} -
\frac{2 h x}{(\ln x)^2}\right| \le C (h + h^2) \frac{x}{(\ln x)^3}$. -/
theorem exists_abs_sq_div_log_sq_add_sub_le :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x → ∀ h : ℝ, 0 ≤ h →
      |(x + h) ^ 2 / (Real.log (x + h)) ^ 2 - x ^ 2 / (Real.log x) ^ 2 -
          2 * h * x / (Real.log x) ^ 2| ≤
        C * (h + h ^ 2) * (x / (Real.log x) ^ 3) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_sq_div_rpow_log_add_sub_le zero_lt_two
  refine ⟨C, hC_pos, fun x hx h hh ↦ ?_⟩
  have h2 := hC x hx h hh
  have h3 : (Real.log x) ^ ((2 : ℝ) + 1) = (Real.log x) ^ 3 := by
    rw [show (2 : ℝ) + 1 = (3 : ℝ) by norm_num, Real.rpow_ofNat]
  simpa only [Real.rpow_ofNat, h3] using h2

/-- Discrete-difference remainder estimate for `Papers.arxiv_2501_15707.mainApprox`: for every real
$c > 0$,
there exists $C > 0$ such that for all $x \ge 3$ and $h \ge 0$,
$\left|\widetilde{R}_c(x + h) - \widetilde{R}_c(x) -
\frac{c_{\mathrm{gen}}(c)^c}{2^{c - 1}} \frac{h x}{(\ln x)^c}\right| \le
C (h + h^2) \frac{x}{(\ln x)^{c + 1}}$. -/
theorem exists_abs_mainApprox_add_sub_le {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x → ∀ h : ℝ, 0 ≤ h →
      |mainApprox c (x + h) - mainApprox c x -
          (mertensGenConst c) ^ c / (2 : ℝ) ^ (c - 1) * (h * x / (Real.log x) ^ c)| ≤
        C * (h + h ^ 2) * (x / (Real.log x) ^ (c + 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_sq_div_rpow_log_add_sub_le hc
  let K : ℝ := (mertensGenConst c) ^ c / (2 : ℝ) ^ c
  have hK_pos : 0 < K := div_pos (Real.rpow_pos_of_pos (mertensGenConst_pos c) c)
    (Real.rpow_pos_of_pos two_pos c)
  have h2c : (2 : ℝ) ^ c = 2 * (2 : ℝ) ^ (c - 1) := by
    conv_lhs => rw [show c = 1 + (c - 1) by ring, Real.rpow_add two_pos, Real.rpow_one]
  refine ⟨K * C, mul_pos hK_pos hC_pos, fun x hx h hh ↦ ?_⟩
  have hfactor :
      mainApprox c (x + h) - mainApprox c x -
          (mertensGenConst c) ^ c / (2 : ℝ) ^ (c - 1) * (h * x / (Real.log x) ^ c) =
        K * ((x + h) ^ 2 / (Real.log (x + h)) ^ c - x ^ 2 / (Real.log x) ^ c -
          2 * h * x / (Real.log x) ^ c) := by
    rw [mainApprox_apply, mainApprox_apply]
    have hK_two : (mertensGenConst c) ^ c / (2 : ℝ) ^ (c - 1) * (h * x / (Real.log x) ^ c) =
        K * (2 * h * x / (Real.log x) ^ c) := by
      dsimp only [K]
      rw [h2c]
      have h2_ne : (2 : ℝ) ^ (c - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos (c - 1)).ne'
      field_simp
    rw [hK_two]
    dsimp only [K]
    ring
  rw [hfactor, abs_mul, abs_of_pos hK_pos]
  calc K * |(x + h) ^ 2 / (Real.log (x + h)) ^ c - x ^ 2 / (Real.log x) ^ c -
          2 * h * x / (Real.log x) ^ c|
      ≤ K * (C * (h + h ^ 2) * (x / (Real.log x) ^ (c + 1))) :=
        mul_le_mul_of_nonneg_left (hC x hx h hh) hK_pos.le
    _ = K * C * (h + h ^ 2) * (x / (Real.log x) ^ (c + 1)) := by ring

/-- Quantitative relative error bound for `mainApprox 2 (x + h) - mainApprox 2 x`: for every
natural number $h \ge 1$, there exists $C > 0$ such that for all $x \ge 3$,
$\left|\frac{\widetilde{R}_2(x + h) - \widetilde{R}_2(x)}
{\frac{c_{\mathrm{gen}}(2)^2 h}{2} \frac{x}{(\ln x)^2}} - 1\right| \le \frac{C}{\ln x}$. -/
theorem exists_abs_mainApprox_two_div_sub_one_le {h : ℕ} (hh : 1 ≤ h) :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x →
      |(mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x) /
          ((mertensGenConst 2) ^ 2 * (h : ℝ) / 2 * (x / (Real.log x) ^ 2)) - 1| ≤
        C / Real.log x := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_mainApprox_add_sub_le zero_lt_two
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hc2_pos : 0 < (mertensGenConst 2) ^ 2 := sq_pos_of_pos (mertensGenConst_pos 2)
  let C' : ℝ := 2 * C * (1 + (h : ℝ)) / (mertensGenConst 2) ^ 2
  refine ⟨C', by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let M : ℝ := (mertensGenConst 2) ^ 2 * (h : ℝ) / 2 * (x / (Real.log x) ^ 2)
  have hM_pos : 0 < M := by positivity
  have hbound : |mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x - M| ≤
      C * ((h : ℝ) + (h : ℝ) ^ 2) * (x / (Real.log x) ^ 3) := by
    have hraw := hC x hx (h : ℝ) hh_pos.le
    have h21 : (2 : ℝ) - 1 = 1 := by norm_num
    have h23 : (2 : ℝ) + 1 = (3 : ℝ) := by norm_num
    rw [h21, Real.rpow_one, Real.rpow_ofNat, Real.rpow_ofNat, h23, Real.rpow_ofNat] at hraw
    have hM_eq : (mertensGenConst 2) ^ 2 / 2 * ((h : ℝ) * x / (Real.log x) ^ 2) = M := by
      dsimp only [M]
      ring
    rwa [hM_eq] at hraw
  have hdiv_eq : (mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x) / M - 1 =
      (mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x - M) / M := by
    have hM_ne : M ≠ 0 := hM_pos.ne'
    field_simp
  rw [hdiv_eq, abs_div, abs_of_pos hM_pos]
  calc |mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x - M| / M
      ≤ (C * ((h : ℝ) + (h : ℝ) ^ 2) * (x / (Real.log x) ^ 3)) / M :=
        div_le_div_of_nonneg_right hbound hM_pos.le
    _ = C' / Real.log x := by
        dsimp only [C', M]
        have hx_ne : x ≠ 0 := hx_pos.ne'
        have hh_ne : (h : ℝ) ≠ 0 := hh_pos.ne'
        have hlogx_ne : Real.log x ≠ 0 := hlogx_pos.ne'
        have hc2_ne : (mertensGenConst 2) ^ 2 ≠ 0 := hc2_pos.ne'
        field_simp

/-- Asymptotic $1 + O(1 / \ln x)$ expansion of the discrete difference
$\widetilde{R}_2(x + h) - \widetilde{R}_2(x)$ for every fixed integer step $h \ge 1$. -/
theorem mainApprox_two_add_sub_asymptotic {h : ℕ} (hh : 1 ≤ h) :
    (fun x : ℝ ↦
      (mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x) /
        ((mertensGenConst 2) ^ 2 * (h : ℝ) / 2 * (x / (Real.log x) ^ 2)) - 1) =O[atTop]
      (fun x : ℝ ↦ 1 / Real.log x) := by
  obtain ⟨C, _, hC⟩ := exists_abs_mainApprox_two_div_sub_one_le hh
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hlogx_pos), mul_one_div]
  exact hC x hx

/-- Limit form of the $c = 2$ discrete-difference asymptotic: for every $h \ge 1$, the ratio
$(\widetilde{R}_2(x + h) - \widetilde{R}_2(x)) /
\bigl(\frac{c_{\mathrm{gen}}(2)^2 h}{2} \frac{x}{(\ln x)^2}\bigr)$ converges to $1$ as
$x \to \infty$. -/
theorem tendsto_mainApprox_two_add_sub_div {h : ℕ} (hh : 1 ≤ h) :
    Tendsto
      (fun x : ℝ ↦
        (mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x) /
          ((mertensGenConst 2) ^ 2 * (h : ℝ) / 2 * (x / (Real.log x) ^ 2)))
      atTop (𝓝 1) := by
  have h0 :
      Tendsto
        (fun x : ℝ ↦
          (mainApprox 2 (x + (h : ℝ)) - mainApprox 2 x) /
            ((mertensGenConst 2) ^ 2 * (h : ℝ) / 2 * (x / (Real.log x) ^ 2)) - 1)
        atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ ↦ 1 / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    exact (mainApprox_two_add_sub_asymptotic hh).trans_tendsto hlog
  simpa using h0.add_const 1

end DiscreteDifference

/-! ### Short-Interval Brun--Titchmarsh Prime-Counting Bridge -/

section BrunTitchmarshBridge

/-- At modulus $k = 1$ and residue $0 \pmod 1$, `LargeSieve.primeCountMod` coincides with
`Nat.primeCounting ⌊x⌋₊` for every $x \ge 0$. -/
theorem primeCountMod_one_eq_primeCounting_floor {x : ℝ} (hx : 0 ≤ x) :
    LargeSieve.primeCountMod 1 (0 : ZMod 1) x = Nat.primeCounting ⌊x⌋₊ := by
  rcases lt_or_ge x 2 with hx2 | _
  · have hfl : ⌊x⌋₊ < 2 := (Nat.floor_lt hx).mpr (by exact_mod_cast hx2)
    rw [LargeSieve.primeCountMod_of_lt_two 0 hx2, Nat.primeCounting_eq_zero_iff.mpr (by omega)]
  · rw [LargeSieve.primeCountMod_def]
    have hflt : (Icc 1 ⌊x⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ ((p : ℕ) : ZMod 1) = (0 : ZMod 1)) =
        (Icc 1 ⌊x⌋₊).filter Nat.Prime := by
      refine Finset.ext fun p ↦ ?_
      simp only [mem_filter, Subsingleton.elim ((p : ℕ) : ZMod 1) (0 : ZMod 1), and_true]
    rw [hflt, ← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]

/-- Short-interval Brun--Titchmarsh prime-counting upper bound: for all reals $a \ge 0$ and
$b$ with $b - a \ge 2$,
$\pi(\lfloor b \rfloor) - \pi(\lfloor a \rfloor) \le \frac{(3\pi + 4)(b - a)}{\ln(b - a)}$. -/
theorem primeCounting_floor_sub_le_brunTitchmarsh {a b : ℝ} (ha : 0 ≤ a) (hab : 2 ≤ b - a) :
    (Nat.primeCounting ⌊b⌋₊ : ℝ) - (Nat.primeCounting ⌊a⌋₊ : ℝ) ≤
      (3 * Real.pi + 4) * (b - a) / Real.log (b - a) := by
  have hb : 0 ≤ b := by linarith
  have hunit : IsUnit (0 : ZMod 1) := by
    rw [Subsingleton.elim (0 : ZMod 1) 1]
    exact isUnit_one
  have hbt := LargeSieve.brun_titchmarsh_bound (k := 1) (a := (0 : ZMod 1)) hunit ha
    (by simpa using hab)
  rw [add_sub_cancel, primeCountMod_one_eq_primeCounting_floor hb,
    primeCountMod_one_eq_primeCounting_floor ha, Nat.totient_one] at hbt
  simpa using hbt.le

/-- Any prime gap $p_{k+1} - p_k = h \ge 2$ forces $k \ge 1$ (since $p_1 - p_0 = 3 - 2 = 1$). -/
theorem one_le_of_nth_prime_gap_ge_two {h k : ℕ} (hh : 2 ≤ h)
    (hgap : Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h) : 1 ≤ k := by
  by_contra! hk0
  have hk_eq : k = 0 := by omega
  subst hk_eq
  rw [zero_add, Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two] at hgap
  omega

/-- Any prime gap $p_{k+1} - p_k = h \ge 2$ forces $p_k \ge 3$. -/
theorem three_le_nth_prime_of_gap_ge_two {h k : ℕ} (hh : 2 ≤ h)
    (hgap : Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h) :
    3 ≤ Nat.nth Nat.Prime k := by
  have hk1 : 1 ≤ k := one_le_of_nth_prime_gap_ge_two hh hgap
  exact (Nat.add_le_add_right hk1 2).trans (Nat.add_two_le_nth_prime k)

/-- Explicit Brun--Titchmarsh upper bound on the number of primes in $(p_k^2, p_{k+1}^2]$ when
$p_{k+1} - p_k = h \ge 1$ and $k \ge 1$:
$\#\{p \text{ prime} : p_k^2 < p \le p_{k+1}^2\} \le (3\pi + 4)(2h + h^2) \frac{p_k}{\ln p_k}$. -/
theorem card_primes_Ioc_sq_prime_succ_le {h k : ℕ} (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hgap : Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h) :
    (((Finset.Ioc (Nat.nth Nat.Prime k ^ 2) (Nat.nth Nat.Prime (k + 1) ^ 2)).filter
        Nat.Prime).card : ℝ) ≤
      (3 * Real.pi + 4) * (2 * (h : ℝ) + (h : ℝ) ^ 2) *
        ((Nat.nth Nat.Prime k : ℝ) / Real.log (Nat.nth Nat.Prime k : ℝ)) := by
  set p : ℕ := Nat.nth Nat.Prime k
  set q : ℕ := Nat.nth Nat.Prime (k + 1)
  have hp_ge3 : 3 ≤ p := (Nat.add_le_add_right hk 2).trans (Nat.add_two_le_nth_prime k)
  have hp_lt_q : p < q :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
  have hq_eq : q = p + h := by omega
  have hp_sq_le : p ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hp_lt_q.le 2
  have hset_eq :
      (Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime =
        Nat.primesLE (q ^ 2) \ Nat.primesLE (p ^ 2) := by
    refine Finset.ext fun r ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE,
      Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hr1, hr2⟩, hrp⟩
      exact ⟨⟨hr2, hrp⟩, fun ⟨hr3, _⟩ ↦ by omega⟩
    · rintro ⟨⟨hr2, hrp⟩, hrnot⟩
      have hr1 : p ^ 2 < r := by
        by_contra! hle
        exact hrnot ⟨hle, hrp⟩
      exact ⟨⟨hr1, hr2⟩, hrp⟩
  have hsub : Nat.primesLE (p ^ 2) ⊆ Nat.primesLE (q ^ 2) := Nat.primesLE_mono hp_sq_le
  have hcard_eq :
      (((Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime).card : ℝ) =
        (Nat.primeCounting (q ^ 2) : ℝ) - (Nat.primeCounting (p ^ 2) : ℝ) := by
    rw [hset_eq, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  rw [hcard_eq]
  have hpR_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge3
  have hhR_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hdiff_eq : ((q ^ 2 : ℕ) : ℝ) - ((p ^ 2 : ℕ) : ℝ) =
      2 * (h : ℝ) * (p : ℝ) + (h : ℝ) ^ 2 := by
    rw [hq_eq]
    push_cast
    ring
  have hdiff_ge2 : 2 ≤ ((q ^ 2 : ℕ) : ℝ) - ((p ^ 2 : ℕ) : ℝ) := by
    rw [hdiff_eq]
    nlinarith
  have hbt := primeCounting_floor_sub_le_brunTitchmarsh (a := ((p ^ 2 : ℕ) : ℝ))
    (b := ((q ^ 2 : ℕ) : ℝ)) (Nat.cast_nonneg _) hdiff_ge2
  rw [Nat.floor_natCast, Nat.floor_natCast] at hbt
  refine hbt.trans ?_
  rw [hdiff_eq]
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hnum_le : 2 * (h : ℝ) * (p : ℝ) + (h : ℝ) ^ 2 ≤
      (2 * (h : ℝ) + (h : ℝ) ^ 2) * (p : ℝ) := by
    nlinarith
  have hlog_le : Real.log (p : ℝ) ≤ Real.log (2 * (h : ℝ) * (p : ℝ) + (h : ℝ) ^ 2) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hpi_pos : 0 ≤ 3 * Real.pi + 4 := by positivity [Real.pi_pos]
  calc (3 * Real.pi + 4) * (2 * (h : ℝ) * (p : ℝ) + (h : ℝ) ^ 2) /
          Real.log (2 * (h : ℝ) * (p : ℝ) + (h : ℝ) ^ 2)
      ≤ (3 * Real.pi + 4) * ((2 * (h : ℝ) + (h : ℝ) ^ 2) * (p : ℝ)) / Real.log (p : ℝ) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le hpi_pos) hlogp_pos hlog_le
    _ = (3 * Real.pi + 4) * (2 * (h : ℝ) + (h : ℝ) ^ 2) * ((p : ℝ) / Real.log (p : ℝ)) := by
        ring

end BrunTitchmarshBridge

/-! ### Parity Counting and Modulo-2 Residue Obstruction -/

section ParityAndModTwo

private lemma odd_count_Ico_add_two (a d : ℕ) :
    ((Ico a (a + (d + 2))).filter Odd).card = ((Ico a (a + d)).filter Odd).card + 1 := by
  have hsplit : Ico a (a + (d + 2)) = Ico a (a + d) ∪ Ico (a + d) (a + d + 2) := by
    ext n
    simp only [mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (Ico a (a + d)) (Ico (a + d) (a + d + 2)) := by
    rw [disjoint_left]
    intro n hn1 hn2
    simp only [mem_Ico] at hn1 hn2
    omega
  have hpair : Ico (a + d) (a + d + 2) = {a + d, a + d + 1} := by
    ext n
    simp only [mem_Ico, mem_insert, mem_singleton]
    omega
  have h1 : ((Ico (a + d) (a + d + 2)).filter Odd).card = 1 := by
    rw [hpair]
    rcases Nat.even_or_odd (a + d) with hev | hod
    · have hod1 : Odd (a + d + 1) := hev.add_one
      have hnot0 : ¬ Odd (a + d) := Nat.not_odd_iff_even.mpr hev
      rw [filter_insert, ite_eq_right hnot0, filter_singleton, ite_eq_left hod1, card_singleton]
    · have hnot1 : ¬ Odd (a + d + 1) := Nat.not_odd_iff_even.mpr (hod.add_one)
      rw [filter_insert, ite_eq_left hod, filter_singleton, ite_eq_right hnot1,
        card_insert_of_notMem (notMem_empty _), card_empty]
  rw [hsplit, filter_union, card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), h1]

private lemma abs_two_mul_odd_count_Ico_add_sub_le (a d : ℕ) :
    |2 * (((Ico a (a + d)).filter Odd).card : ℤ) - (d : ℤ)| ≤ 1 := by
  induction d using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    have hpair : Ico a (a + 1) = {a} := by
      ext n
      simp only [mem_Ico, mem_singleton]
      omega
    rw [hpair]
    by_cases ha : Odd a
    · rw [filter_singleton, ite_eq_left ha, card_singleton]
      norm_num
    · rw [filter_singleton, ite_eq_right ha, card_empty]
      norm_num
  | more d ih1 _ =>
    rw [odd_count_Ico_add_two a d]
    push_cast
    simpa only [show 2 * ((((Ico a (a + d)).filter Odd).card : ℤ) + 1) - ((d : ℤ) + 2) =
      2 * (((Ico a (a + d)).filter Odd).card : ℤ) - (d : ℤ) by ring] using ih1

/-- Exact parity discrepancy on `[a, b)`: for all natural numbers $a \le b$, the number of odd
integers in `[a, b)` differs from $(b - a) / 2$ by at most $1 / 2$. -/
theorem abs_odd_count_Ico_sub_half_le {a b : ℕ} (hab : a ≤ b) :
    |(((Ico a b).filter Odd).card : ℝ) - ((b : ℝ) - (a : ℝ)) / 2| ≤ 1 / 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hz : |2 * (((Ico a (a + d)).filter Odd).card : ℤ) - (d : ℤ)| ≤ 1 :=
    abs_two_mul_odd_count_Ico_add_sub_le a d
  have hr : |2 * (((Ico a (a + d)).filter Odd).card : ℝ) - (d : ℝ)| ≤ 1 := by
    exact_mod_cast hz
  have hcast : ((a + d : ℕ) : ℝ) - (a : ℝ) = (d : ℝ) := by
    push_cast
    ring
  rw [hcast]
  have hdiv :
      (((Ico a (a + d)).filter Odd).card : ℝ) - (d : ℝ) / 2 =
        (2 * (((Ico a (a + d)).filter Odd).card : ℝ) - (d : ℝ)) / 2 := by
    ring
  rw [hdiv, abs_div, abs_two]
  linarith

/-- Specialization of `Papers.arxiv_2501_15707.abs_odd_count_Ico_sub_half_le` to the interval
`[Nat.nth Nat.Prime k ^ 2, Nat.nth Nat.Prime (k + 1) ^ 2)`. -/
theorem abs_odd_count_Ico_sq_nth_prime_sub_half_le (k : ℕ) :
    |(((Ico (Nat.nth Nat.Prime k ^ 2) (Nat.nth Nat.Prime (k + 1) ^ 2)).filter Odd).card : ℝ) -
        ((Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2 - (Nat.nth Nat.Prime k : ℝ) ^ 2) / 2| ≤
      1 / 2 := by
  have hle : Nat.nth Nat.Prime k ^ 2 ≤ Nat.nth Nat.Prime (k + 1) ^ 2 :=
    Nat.pow_le_pow_left
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)).le 2
  have h := abs_odd_count_Ico_sub_half_le hle
  push_cast at h
  exact h

/-- Modulo-$2$ covering obstruction for arbitrary distinct residue classes: if
$r_1, r_2 \in \mathbb{Z}$ have distinct parities ($r_1 \bmod 2 \ne r_2 \bmod 2$), then no integer
can avoid both residue classes modulo $2$. -/
theorem not_exists_avoiding_residues_mod_two (r₁ r₂ : ℤ) (hr : r₁ % 2 ≠ r₂ % 2) :
    ¬ ∃ n : ℤ, n % 2 ≠ r₁ % 2 ∧ n % 2 ≠ r₂ % 2 := by
  rintro ⟨n, hn1, hn2⟩
  omega

/-- Modulo-$2$ covering obstruction explaining why $p = 2$ must be excluded from two-residue
sieving: no integer avoids both $0 \pmod 2$ and $1 \pmod 2$. -/
theorem not_exists_avoiding_two_residues_mod_two :
    ¬ ∃ n : ℤ, n % 2 ≠ 0 ∧ n % 2 ≠ 1 :=
  not_exists_avoiding_residues_mod_two 0 1 (by decide)

end ParityAndModTwo

end Papers.arxiv_2501_15707

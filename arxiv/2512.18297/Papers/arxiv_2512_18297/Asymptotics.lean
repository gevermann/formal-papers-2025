module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Zapata, "Sharp large deviation
   estimates for Gaussian extrema", arXiv:2512.18297, https://arxiv.org/abs/2512.18297. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18297.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Asymptotic Bounds for Gaussian Extreme-Value Normalizations, Tails, and Densities

Establishes the standard normal log-CDF and power tail bounds, the asymptotic behavior of the
normalization sequences $a_n$, $b_n$, and $t_n(x)$, the logarithmic upper tail `limsup` bound, and
the uniform logarithmic convergence of the rescaled maximum density $f_n(x)$ on compact intervals
$[0, M]$.

## Main declarations

- `Papers.arxiv_2512_18297.one_sub_cdf_gaussianReal_le`,
  `Papers.arxiv_2512_18297.neg_log_cdf_gaussianReal_le`,
  `Papers.arxiv_2512_18297.exists_threshold_neg_log_cdf_gaussianReal_le`,
  `Papers.arxiv_2512_18297.one_sub_cdf_gaussianReal_pow_le`: Mills' ratio tail bound
  $1 - \Phi(t) \le \phi(t) / t$, logarithmic bound $0 \le -\log \Phi(t) \le 2 \phi(t) / t$
  for $t > t_0$, and power bound $1 - \Phi(t)^n \le n\,\phi(t)/t$ for all $t > 0$ and
  $n \in \mathbb{N}$.
- `Papers.arxiv_2512_18297.tendsto_normScale_atTop`,
  `Papers.arxiv_2512_18297.tendsto_normShift_div_normScale_atTop`,
  `Papers.arxiv_2512_18297.tendsto_normShift_atTop`,
  `Papers.arxiv_2512_18297.tendsto_thresholdShift_div_normScale_atTop`,
  `Papers.arxiv_2512_18297.tendsto_nat_mul_gaussianPDFReal_normShift_div_atTop`: asymptotic
  identities and limits for $a_n$, $b_n$, $t_n(x)$, and $n\,\phi(b_n)/b_n \to 1$.
- `Papers.arxiv_2512_18297.limsup_log_one_sub_rescaledMaxCDF_le`,
  `Papers.arxiv_2512_18297.limsup_log_probReal_rescaledMax_gt_le`: upper tail bound
  $\limsup_{n\to\infty} (\log n)^{-1} \log \mathbb{P}(Z_n > x) \le -I(x)$ for every $x > 0$.
- `Papers.arxiv_2512_18297.tendstoUniformlyOn_log_rescaledMaxPDF`: uniform convergence
  $(\log n)^{-1} \log f_n(x) \to -I(x)$ on $[0, M]$ for every $M \in \mathbb{R}$.

## Source correspondence

`paper.tex` (`arXiv:2512.18297`):
- Section 2, Lemma 2 (`lem:ineqNormal`, `eq:normalI`, `eq:normalII`, lines 216–251):
  `neg_log_cdf_gaussianReal_le`, `exists_threshold_neg_log_cdf_gaussianReal_le`,
  `one_sub_cdf_gaussianReal_pow_le`.
- Section 2, Lemma 3 (`lem:limsup`, lines 254–287):
  `limsup_log_one_sub_rescaledMaxCDF_le`, `limsup_log_probReal_rescaledMax_gt_le`.
- Section 2, Lemma 4 (`lem:density`, `eq:T2`, lines 291–374):
  `tendsto_nat_mul_gaussianPDFReal_normShift_div_atTop`, `tendstoUniformlyOn_log_rescaledMaxPDF`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_18297

/-! ### Normal CDF logarithmic and power bounds -/

private lemma neg_log_le_two_mul_one_sub {u : ℝ} (hu0 : 1 / 2 ≤ u) (hu1 : u ≤ 1) :
    -Real.log u ≤ 2 * (1 - u) := by
  have hu_pos : 0 < u := by linarith
  have hinv_pos : 0 < u⁻¹ := inv_pos.mpr hu_pos
  have hlog : -Real.log u ≤ u⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos hinv_pos
  have hinv_eq : u⁻¹ - 1 = (1 - u) / u := by
    field_simp [hu_pos.ne']
  have hdiv : (1 - u) / u ≤ 2 * (1 - u) := by
    rw [div_le_iff₀ hu_pos]
    nlinarith
  linarith

/-- Mills' ratio upper bound $1 - \Phi(t) \le \phi(t) / t$ for all $t > 0$. -/
theorem one_sub_cdf_gaussianReal_le {t : ℝ} (ht : 0 < t) :
    1 - cdf (gaussianReal 0 1) t ≤ gaussianPDFReal 0 1 t / t := by
  rw [← ProbabilityTheory.gaussianQ_eq_one_sub_cdf t, le_div_iff₀ ht, mul_comm]
  exact (ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal t).le

/-- Explicit logarithmic tail bound $0 \le -\log \Phi(t) \le 2\phi(t)/t$ for all $t > 0$. -/
theorem neg_log_cdf_gaussianReal_le {t : ℝ} (ht : 0 < t) :
    0 ≤ -Real.log (cdf (gaussianReal 0 1) t) ∧
      -Real.log (cdf (gaussianReal 0 1) t) ≤ 2 * gaussianPDFReal 0 1 t / t := by
  have hpos : 0 < cdf (gaussianReal 0 1) t :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t
  have hle1 : cdf (gaussianReal 0 1) t ≤ 1 :=
    (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t).le
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hpos.le hle1), ?_⟩
  have hhalf : 1 / 2 ≤ cdf (gaussianReal 0 1) t := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone ht.le
  calc
    -Real.log (cdf (gaussianReal 0 1) t)
      ≤ 2 * (1 - cdf (gaussianReal 0 1) t) := neg_log_le_two_mul_one_sub hhalf hle1
    _ ≤ 2 * (gaussianPDFReal 0 1 t / t) :=
      mul_le_mul_of_nonneg_left (one_sub_cdf_gaussianReal_le ht) zero_le_two
    _ = 2 * gaussianPDFReal 0 1 t / t := by ring

/-- There exists $t_0 \in \mathbb{R}$ such that $0 \le -\log \Phi(t) \le 2\phi(t)/t$ for all
$t > t_0$. -/
theorem exists_threshold_neg_log_cdf_gaussianReal_le :
    ∃ t₀ : ℝ, ∀ {t : ℝ}, t₀ < t →
      0 ≤ -Real.log (cdf (gaussianReal 0 1) t) ∧
        -Real.log (cdf (gaussianReal 0 1) t) ≤ 2 * gaussianPDFReal 0 1 t / t :=
  ⟨0, fun ht ↦ neg_log_cdf_gaussianReal_le ht⟩

private lemma one_sub_pow_le_nat_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    1 - u ^ n ≤ (n : ℝ) * (1 - u) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hpow_le : u ^ k ≤ 1 := pow_le_one₀ hu0 hu1
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hstep : u ^ k * (1 - u) ≤ 1 - u := mul_le_of_le_one_left h1u hpow_le
    push_cast
    calc
      1 - u ^ (k + 1) = (1 - u ^ k) + u ^ k * (1 - u) := by ring
      _ ≤ (k : ℝ) * (1 - u) + (1 - u) := add_le_add ih hstep
      _ = ((k : ℝ) + 1) * (1 - u) := by ring

/-- Power tail bound $1 - \Phi(t)^n \le n\,\phi(t)/t$ for all $t > 0$ and $n \in \mathbb{N}$. -/
theorem one_sub_cdf_gaussianReal_pow_le {t : ℝ} (ht : 0 < t) (n : ℕ) :
    1 - (cdf (gaussianReal 0 1) t) ^ n ≤ (n : ℝ) * (gaussianPDFReal 0 1 t / t) := by
  have hpos : 0 ≤ cdf (gaussianReal 0 1) t :=
    (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t).le
  have hle1 : cdf (gaussianReal 0 1) t ≤ 1 :=
    (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t).le
  calc
    1 - (cdf (gaussianReal 0 1) t) ^ n
      ≤ (n : ℝ) * (1 - cdf (gaussianReal 0 1) t) := one_sub_pow_le_nat_mul hpos hle1 n
    _ ≤ (n : ℝ) * (gaussianPDFReal 0 1 t / t) :=
      mul_le_mul_of_nonneg_left (one_sub_cdf_gaussianReal_le ht) (Nat.cast_nonneg n)

/-! ### Asymptotics of $a_n$, $b_n$, $t_n(x)$, and $\phi(b_n)$ -/

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
  have hmaj : Tendsto (fun y : ℝ ↦ 2 / Real.sqrt y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact div_nonneg (Real.log_nonneg hy) (zero_le_one.trans hy)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy_pos
    have hlog_sq : Real.log y = 2 * Real.log (Real.sqrt y) := by
      have h : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy_pos.le
      calc
        Real.log y = Real.log (Real.sqrt y ^ 2) := by rw [h]
        _ = 2 * Real.log (Real.sqrt y) := by rw [Real.log_pow]; norm_num
    have hlog_le : Real.log (Real.sqrt y) ≤ Real.sqrt y := by
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    rw [div_le_div_iff₀ hy_pos hs_pos, hlog_sq]
    calc
      2 * Real.log (Real.sqrt y) * Real.sqrt y
        ≤ 2 * Real.sqrt y * Real.sqrt y := by nlinarith
      _ = 2 * Real.sqrt y ^ 2 := by ring
      _ = 2 * y := by rw [Real.sq_sqrt hy_pos.le]

private lemma tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The scaling sequence $a_n = \sqrt{2 \log n}$ diverges to $+\infty$ as $n \to \infty$. -/
theorem tendsto_normScale_atTop : Tendsto normScale atTop atTop := by
  have h2log : Tendsto (fun n : ℕ ↦ 2 * Real.log n) atTop atTop :=
    Tendsto.const_mul_atTop two_pos tendsto_log_nat_atTop
  exact (Real.tendsto_sqrt_atTop.comp h2log).congr fun n ↦ (normScale_def n).symm

private lemma tendsto_log_const_mul_normScale_div_sq :
    Tendsto (fun n : ℕ ↦ Real.log (Real.sqrt (2 * Real.pi) * normScale n) / normScale n ^ 2)
      atTop (𝓝 0) := by
  have h2log : Tendsto (fun n : ℕ ↦ 2 * Real.log n) atTop atTop :=
    Tendsto.const_mul_atTop two_pos tendsto_log_nat_atTop
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (Real.sqrt (2 * Real.pi)) / (2 * Real.log n))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h2log
  have h2 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (Real.log (2 * Real.log n) / (2 * Real.log n)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_log_div_self_atTop.comp h2log)
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have ha_pos : 0 < normScale n := normScale_pos hn
  have hsq : normScale n ^ 2 = 2 * Real.log n := normScale_sq (le_trans (by decide : 1 ≤ 2) hn)
  have hc_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hlog_a : Real.log (normScale n) = (1 / 2 : ℝ) * Real.log (2 * Real.log n) := by
    rw [normScale_def, Real.log_sqrt (by linarith [show 0 < normScale n ^ 2 by positivity, hsq])]
    ring
  rw [hsq, Real.log_mul hc_pos.ne' ha_pos.ne', hlog_a]
  ring

/-- Asymptotic ratio $b_n / a_n \to 1$ as $n \to \infty$. -/
theorem tendsto_normShift_div_normScale_atTop :
    Tendsto (fun n : ℕ ↦ normShift n / normScale n) atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1 : ℝ)).sub tendsto_log_const_mul_normScale_div_sq
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have ha : normScale n ≠ 0 := normScale_ne_zero hn
  rw [normShift_def, sub_div, div_self ha, div_div, sq]

/-- The centering sequence $b_n$ diverges to $+\infty$ as $n \to \infty$. -/
theorem tendsto_normShift_atTop : Tendsto normShift atTop atTop := by
  have hmul : Tendsto (fun n : ℕ ↦ (normShift n / normScale n) * normScale n) atTop atTop :=
    Tendsto.pos_mul_atTop zero_lt_one tendsto_normShift_div_normScale_atTop tendsto_normScale_atTop
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact div_mul_cancel₀ _ (normScale_ne_zero hn)

/-- Asymptotic ratio $t_n(x) / a_n \to 1 + x / 2$ as $n \to \infty$ for every $x \in \mathbb{R}$. -/
theorem tendsto_thresholdShift_div_normScale_atTop (x : ℝ) :
    Tendsto (fun n : ℕ ↦ thresholdShift n x / normScale n) atTop (𝓝 (1 + x / 2)) := by
  have h := tendsto_normShift_div_normScale_atTop.add (tendsto_const_nhds (x := x / 2))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have ha : normScale n ≠ 0 := normScale_ne_zero hn
  rw [thresholdShift_def, add_div]
  congr 1
  field_simp [ha]

/-- For $x > -2$, $t_n(x) \to +\infty$ as $n \to \infty$. -/
theorem tendsto_thresholdShift_atTop {x : ℝ} (hx : -2 < x) :
    Tendsto (fun n : ℕ ↦ thresholdShift n x) atTop atTop := by
  have hc : 0 < 1 + x / 2 := by linarith
  have hmul : Tendsto (fun n : ℕ ↦ (thresholdShift n x / normScale n) * normScale n)
      atTop atTop :=
    Tendsto.pos_mul_atTop hc (tendsto_thresholdShift_div_normScale_atTop x) tendsto_normScale_atTop
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact div_mul_cancel₀ _ (normScale_ne_zero hn)

/-- For $x > -2$, $\log t_n(x) / \log n \to 0$ as $n \to \infty$. -/
theorem tendsto_log_thresholdShift_div_log_atTop {x : ℝ} (hx : -2 < x) :
    Tendsto (fun n : ℕ ↦ Real.log (thresholdShift n x) / Real.log n) atTop (𝓝 0) := by
  have h2log : Tendsto (fun n : ℕ ↦ 2 * Real.log n) atTop atTop :=
    Tendsto.const_mul_atTop two_pos tendsto_log_nat_atTop
  set C : ℝ := 2 + |x|
  have hC_pos : 0 < C := by positivity
  have hmaj : Tendsto (fun n : ℕ ↦ (Real.log C + Real.log (2 * Real.log n)) / Real.log n)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log C / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    have h2 : Tendsto (fun n : ℕ ↦ 2 * (Real.log (2 * Real.log n) / (2 * Real.log n)))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_log_div_self_atTop.comp h2log)
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_ne : Real.log n ≠ 0 := by
      have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
      exact (Real.log_pos hn1).ne'
    field_simp [hlog_ne]
  have hev_t : ∀ᶠ n : ℕ in atTop, 1 ≤ thresholdShift n x :=
    (tendsto_thresholdShift_atTop hx).eventually (eventually_ge_atTop 1)
  have hev_ratio : ∀ᶠ n : ℕ in atTop, thresholdShift n x / normScale n ≤ C := by
    have hlt : 1 + x / 2 < C := by
      dsimp only [C]
      linarith [le_abs_self x]
    exact (tendsto_thresholdShift_div_normScale_atTop x).eventually (eventually_le_nhds hlt)
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop 2, hev_t] with n hn ht1
    have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
    exact div_nonneg (Real.log_nonneg ht1) (Real.log_pos hn1).le
  · filter_upwards [eventually_ge_atTop 2, hev_t, hev_ratio] with n hn ht1 hrat
    have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
    have hlog_pos : 0 < Real.log n := Real.log_pos hn1
    have ha_pos : 0 < normScale n := normScale_pos hn
    have hsq : normScale n ^ 2 = 2 * Real.log n := normScale_sq (le_trans (by decide : 1 ≤ 2) hn)
    have h2l : 1 ≤ 2 * Real.log n := by
      have hlog2 : Real.log 2 ≤ Real.log n :=
        Real.log_le_log two_pos (by exact_mod_cast hn)
      have hexp1 : (1 : ℝ) ≤ 2 * Real.log 2 := by
        have h12 : (1 : ℝ) - (2 : ℝ)⁻¹ ≤ Real.log 2 :=
          Real.one_sub_inv_le_log_of_pos (by norm_num)
        linarith
      linarith
    have ha_le : normScale n ≤ 2 * Real.log n := by
      by_cases ha1 : 1 ≤ normScale n
      · nlinarith
      · linarith
    have ht_le : thresholdShift n x ≤ C * (2 * Real.log n) := by
      calc
        thresholdShift n x = (thresholdShift n x / normScale n) * normScale n :=
          (div_mul_cancel₀ _ ha_pos.ne').symm
        _ ≤ C * normScale n := mul_le_mul_of_nonneg_right hrat ha_pos.le
        _ ≤ C * (2 * Real.log n) := mul_le_mul_of_nonneg_left ha_le hC_pos.le
    have hlog_le : Real.log (thresholdShift n x) ≤ Real.log C + Real.log (2 * Real.log n) := by
      rw [← Real.log_mul hC_pos.ne' (by positivity)]
      exact Real.log_le_log (zero_lt_one.trans_le ht1) ht_le
    exact div_le_div_of_nonneg_right hlog_le hlog_pos.le

/-- Logarithmic density limit $\log \phi(t_n(x)) / \log n \to -(1 + x / 2)^2$ as $n \to \infty$
for every $x \in \mathbb{R}$. -/
theorem tendsto_log_gaussianPDFReal_thresholdShift_div_log_atTop (x : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) / Real.log n)
      atTop (𝓝 (-(1 + x / 2) ^ 2)) := by
  have h1 : Tendsto (fun n : ℕ ↦ -Real.log (Real.sqrt (2 * Real.pi)) / Real.log n)
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
  have h2 : Tendsto (fun n : ℕ ↦ -((thresholdShift n x / normScale n) ^ 2))
      atTop (𝓝 (-(1 + x / 2) ^ 2)) :=
    ((tendsto_thresholdShift_div_normScale_atTop x).pow 2).neg
  have hsum := h1.add h2
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
  have hlog_ne : Real.log n ≠ 0 := (Real.log_pos hn1).ne'
  have ha_ne : normScale n ≠ 0 := normScale_ne_zero hn
  have hsq : normScale n ^ 2 = 2 * Real.log n := normScale_sq (le_trans (by decide : 1 ≤ 2) hn)
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_ne_zero _),
    Real.log_inv, Real.log_exp]
  field_simp [hlog_ne, ha_ne]
  rw [hsq]
  ring

/-- Exact formula
$\phi(b_n) = \frac{a_n}{n} \exp\!\left(-\frac{\log^2(\sqrt{2\pi}\,a_n)}{2 a_n^2}\right)$
for `2 ≤ n`. -/
theorem gaussianPDFReal_normShift_eq {n : ℕ} (hn : 2 ≤ n) :
    gaussianPDFReal 0 1 (normShift n) =
      (normScale n / n) *
        Real.exp (-(Real.log (Real.sqrt (2 * Real.pi) * normScale n)) ^ 2 /
          (2 * normScale n ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn
  have ha_pos : 0 < normScale n := normScale_pos hn
  have hc_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsq : normScale n ^ 2 = 2 * Real.log n := normScale_sq (le_trans (by decide : 1 ≤ 2) hn)
  set L : ℝ := Real.log (Real.sqrt (2 * Real.pi) * normScale n)
  have hquad : -(normShift n ^ 2 / 2) =
      -Real.log n + L + (-L ^ 2 / (2 * normScale n ^ 2)) := by
    rw [normShift_def]
    change -((normScale n - L / normScale n) ^ 2 / 2) =
      -Real.log n + L + (-L ^ 2 / (2 * normScale n ^ 2))
    field_simp [ha_pos.ne']
    rw [hsq]
    ring
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, hquad, Real.exp_add, Real.exp_add,
    Real.exp_neg, Real.exp_log hn_pos, Real.exp_log (mul_pos hc_pos ha_pos)]
  field_simp [hc_pos.ne', hn_pos.ne']

private lemma tendsto_log_const_mul_normScale_div_normScale_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.sqrt (2 * Real.pi) * normScale n) / normScale n)
      atTop (𝓝 0) := by
  have hc_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have ha_ratio : Tendsto
      (fun n : ℕ ↦ (Real.sqrt (2 * Real.pi) * normScale n) / normScale n)
      atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (mul_div_cancel_right₀ _ (normScale_ne_zero hn)).symm
  have hprod := (tendsto_log_div_self_atTop.comp
    (Tendsto.const_mul_atTop hc_pos tendsto_normScale_atTop)).mul ha_ratio
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have ha_pos : 0 < normScale n := normScale_pos hn
  exact div_mul_div_cancel₀ (mul_pos hc_pos ha_pos).ne'

/-- Convergence $n\,\phi(b_n)/b_n \to 1$ as $n \to \infty$. -/
theorem tendsto_nat_mul_gaussianPDFReal_normShift_div_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * gaussianPDFReal 0 1 (normShift n) / normShift n)
      atTop (𝓝 1) := by
  have hratio : Tendsto (fun n : ℕ ↦ normScale n / normShift n) atTop (𝓝 1) := by
    have h := tendsto_normShift_div_normScale_atTop.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun n ↦ inv_div (normShift n) (normScale n)
  have hexp_arg : Tendsto
      (fun n : ℕ ↦ -(Real.log (Real.sqrt (2 * Real.pi) * normScale n)) ^ 2 /
        (2 * normScale n ^ 2)) atTop (𝓝 0) := by
    have hsq := tendsto_log_const_mul_normScale_div_normScale_atTop.pow 2
    have hmul := (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul hsq
    rw [zero_pow two_ne_zero, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have ha_ne : normScale n ≠ 0 := normScale_ne_zero hn
    field_simp [ha_ne]
  have hprod := hratio.mul ((Real.continuous_exp.tendsto 0).comp hexp_arg)
  rw [Real.exp_zero, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn
  rw [gaussianPDFReal_normShift_eq hn]
  dsimp only [Function.comp_apply]
  field_simp [hn_pos.ne']

/-! ### Logarithmic upper-tail `limsup` bound -/

/-- For every $x > 0$, $\limsup_{n\to\infty} (\log n)^{-1} \log (1 - F_n(x)) \le -I(x)$. -/
theorem limsup_log_one_sub_rescaledMaxCDF_le {x : ℝ} (hx : 0 < x) :
    Filter.limsup (fun n : ℕ ↦ (1 / Real.log n) * Real.log (1 - rescaledMaxCDF n x)) atTop ≤
      -rateFunction x := by
  have hx2 : -2 < x := by linarith
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      1 + Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) / Real.log n -
        Real.log (thresholdShift n x) / Real.log n) atTop (𝓝 (-rateFunction x)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_log_gaussianPDFReal_thresholdShift_div_log_atTop x)
    have h' := h.sub (tendsto_log_thresholdShift_div_log_atTop hx2)
    have hval : 1 + -(1 + x / 2) ^ 2 - 0 = -rateFunction x := by
      rw [rateFunction_def]
      ring
    rwa [hval] at h'
  have hev_t : ∀ᶠ n : ℕ in atTop, 1 < thresholdShift n x :=
    (tendsto_thresholdShift_atTop hx2).eventually (eventually_gt_atTop 1)
  have hev_le : (fun n : ℕ ↦ (1 / Real.log n) * Real.log (1 - rescaledMaxCDF n x)) ≤ᶠ[atTop]
      (fun n : ℕ ↦ 1 + Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) / Real.log n -
        Real.log (thresholdShift n x) / Real.log n) := by
    filter_upwards [eventually_ge_atTop 2, hev_t] with n hn ht1
    have ht : 0 < thresholdShift n x := zero_lt_one.trans ht1
    have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
    have hn_pos : (0 : ℝ) < n := zero_lt_one.trans hn1
    have hlog_pos : 0 < Real.log n := Real.log_pos hn1
    have h1F_pos : 0 < 1 - rescaledMaxCDF n x :=
      sub_pos.mpr (rescaledMaxCDF_lt_one (le_trans (by decide : 1 ≤ 2) hn) x)
    have hφ_pos : 0 < gaussianPDFReal 0 1 (thresholdShift n x) :=
      gaussianPDFReal_pos 0 1 _ one_ne_zero
    have hpow := one_sub_cdf_gaussianReal_pow_le ht n
    rw [← rescaledMaxCDF_def] at hpow
    have hlog_le : Real.log (1 - rescaledMaxCDF n x) ≤
        Real.log n + Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) -
          Real.log (thresholdShift n x) := by
      calc
        Real.log (1 - rescaledMaxCDF n x)
          ≤ Real.log ((n : ℝ) * (gaussianPDFReal 0 1 (thresholdShift n x) / thresholdShift n x)) :=
            Real.log_le_log h1F_pos hpow
        _ = Real.log n + Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) -
              Real.log (thresholdShift n x) := by
            rw [Real.log_mul hn_pos.ne' (div_pos hφ_pos ht).ne', Real.log_div hφ_pos.ne' ht.ne']
            ring
    calc
      (1 / Real.log n) * Real.log (1 - rescaledMaxCDF n x)
        ≤ (1 / Real.log n) * (Real.log n + Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) -
            Real.log (thresholdShift n x)) :=
          mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr hlog_pos.le)
      _ = 1 + Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) / Real.log n -
            Real.log (thresholdShift n x) / Real.log n := by
          field_simp [hlog_pos.ne']
  have hlim_lb : Tendsto (fun n : ℕ ↦
      Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) / Real.log n -
        Real.log (4 * thresholdShift n x) / Real.log n)
      atTop (𝓝 (-(1 + x / 2) ^ 2)) := by
    have hlog4 : Tendsto (fun n : ℕ ↦ Real.log 4 / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    have hsum := (tendsto_log_gaussianPDFReal_thresholdShift_div_log_atTop x).sub
      (hlog4.add (tendsto_log_thresholdShift_div_log_atTop hx2))
    rw [add_zero, sub_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hev_t] with n hn ht1
    have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
    have hlog_ne : Real.log n ≠ 0 := (Real.log_pos hn1).ne'
    have ht_ne : thresholdShift n x ≠ 0 := (zero_lt_one.trans ht1).ne'
    rw [Real.log_mul (by norm_num) ht_ne]
    field_simp [hlog_ne]
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (1 / Real.log n) * Real.log (1 - rescaledMaxCDF n x)) := by
    have hlt_c : -(1 + x / 2) ^ 2 - 1 < -(1 + x / 2) ^ 2 := by linarith
    refine Filter.isCoboundedUnder_le_of_eventually_le atTop (x := -(1 + x / 2) ^ 2 - 1) ?_
    filter_upwards [eventually_ge_atTop 2, hev_t,
      hlim_lb.eventually (eventually_gt_nhds hlt_c)] with n hn ht1 hlb
    have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
    have hlog_pos : 0 < Real.log n := Real.log_pos hn1
    have ht : 0 < thresholdShift n x := zero_lt_one.trans ht1
    have hφ_pos : 0 < gaussianPDFReal 0 1 (thresholdShift n x) :=
      gaussianPDFReal_pos 0 1 _ one_ne_zero
    have hcdf_pos : 0 < cdf (gaussianReal 0 1) (thresholdShift n x) :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
    have hcdf_le1 : cdf (gaussianReal 0 1) (thresholdShift n x) ≤ 1 :=
      (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le
    have hpow_le : (cdf (gaussianReal 0 1) (thresholdShift n x)) ^ n ≤
        cdf (gaussianReal 0 1) (thresholdShift n x) :=
      pow_le_of_le_one hcdf_pos.le hcdf_le1 (by omega)
    have hbirn := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ
      (thresholdShift n x)
    rw [ProbabilityTheory.gaussianQ_eq_one_sub_cdf] at hbirn
    have hden_le : Real.sqrt (thresholdShift n x ^ 2 + 4) + thresholdShift n x ≤
        4 * thresholdShift n x := by
      have hsq : thresholdShift n x ^ 2 + 4 ≤ (3 * thresholdShift n x) ^ 2 := by nlinarith
      have hs : Real.sqrt (thresholdShift n x ^ 2 + 4) ≤ 3 * thresholdShift n x :=
        (Real.sqrt_le_iff).mpr ⟨by linarith, hsq⟩
      linarith
    have hq_lb : gaussianPDFReal 0 1 (thresholdShift n x) / (4 * thresholdShift n x) ≤
        1 - rescaledMaxCDF n x := by
      rw [rescaledMaxCDF_def]
      calc
        gaussianPDFReal 0 1 (thresholdShift n x) / (4 * thresholdShift n x)
          ≤ 2 * gaussianPDFReal 0 1 (thresholdShift n x) /
              (Real.sqrt (thresholdShift n x ^ 2 + 4) + thresholdShift n x) := by
            rw [div_le_div_iff₀ (by linarith) (by positivity)]
            nlinarith
        _ ≤ 1 - cdf (gaussianReal 0 1) (thresholdShift n x) := hbirn.le
        _ ≤ 1 - (cdf (gaussianReal 0 1) (thresholdShift n x)) ^ n := by linarith
    have hlog_ge : Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) -
        Real.log (4 * thresholdShift n x) ≤ Real.log (1 - rescaledMaxCDF n x) := by
      rw [← Real.log_div hφ_pos.ne' (by linarith)]
      exact Real.log_le_log (by positivity) hq_lb
    have hterm_ge : Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) / Real.log n -
        Real.log (4 * thresholdShift n x) / Real.log n ≤
        (1 / Real.log n) * Real.log (1 - rescaledMaxCDF n x) := by
      calc
        Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) / Real.log n -
            Real.log (4 * thresholdShift n x) / Real.log n
          = (1 / Real.log n) * (Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) -
              Real.log (4 * thresholdShift n x)) := by field_simp [hlog_pos.ne']
        _ ≤ (1 / Real.log n) * Real.log (1 - rescaledMaxCDF n x) :=
            mul_le_mul_of_nonneg_left hlog_ge (one_div_nonneg.mpr hlog_pos.le)
    linarith
  calc
    Filter.limsup (fun n : ℕ ↦ (1 / Real.log n) * Real.log (1 - rescaledMaxCDF n x)) atTop
      ≤ Filter.limsup (fun n : ℕ ↦
          1 + Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) / Real.log n -
            Real.log (thresholdShift n x) / Real.log n) atTop :=
        Filter.limsup_le_limsup hev_le hcobdd hlim_rhs.isBoundedUnder_le
    _ = -rateFunction x := hlim_rhs.limsup_eq

/-- For every $x > 0$, $\limsup_{n\to\infty} (\log n)^{-1} \log \mathbb{P}(Z_n > x) \le -I(x)$. -/
theorem limsup_log_probReal_rescaledMax_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) (hX_indep : iIndepFun X P)
    {x : ℝ} (hx : 0 < x) :
    Filter.limsup (fun n : ℕ ↦ (1 / Real.log n) * Real.log (P.real {ω | x < rescaledMax X n ω}))
      atTop ≤ -rateFunction x := by
  have hcongr :
      (fun n : ℕ ↦ (1 / Real.log n) * Real.log (P.real {ω | x < rescaledMax X n ω})) =ᶠ[atTop]
        (fun n : ℕ ↦ (1 / Real.log n) * Real.log (1 - rescaledMaxCDF n x)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [probReal_rescaledMax_gt_eq_one_sub_cdf hX_meas hX_law hX_indep hn x]
  rw [Filter.limsup_congr hcongr]
  exact limsup_log_one_sub_rescaledMaxCDF_le hx

/-! ### Uniform convergence of the log-density on compact intervals $[0, M]$ -/

private lemma log_rescaledMaxPDF_decomp {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (1 / Real.log n) * Real.log (rescaledMaxPDF n x) + rateFunction x =
      ((2 / normScale n ^ 2) * Real.log (n * normScale n / 2) - 1) +
        (2 * (n - 1 : ℝ) / normScale n ^ 2) *
          Real.log (cdf (gaussianReal 0 1) (thresholdShift n x)) +
        ((2 / normScale n ^ 2) * Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) +
          (1 + x / 2) ^ 2) := by
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn
  have ha_pos : 0 < normScale n := normScale_pos hn
  have hlog_ne : Real.log n ≠ 0 := by
    have hn1' : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
    exact (Real.log_pos hn1').ne'
  have hsq : normScale n ^ 2 = 2 * Real.log n := normScale_sq hn1
  have h1log : 1 / Real.log n = 2 / normScale n ^ 2 := by
    rw [hsq]
    field_simp [hlog_ne]
  have hcdf_pos : 0 < cdf (gaussianReal 0 1) (thresholdShift n x) :=
    TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hφ_pos : 0 < gaussianPDFReal 0 1 (thresholdShift n x) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  rw [rescaledMaxPDF_def,
    Real.log_mul (mul_pos (by positivity) (pow_pos hcdf_pos _)).ne' hφ_pos.ne',
    Real.log_mul (by positivity) (pow_pos hcdf_pos _).ne',
    Real.log_pow, hcast, h1log, rateFunction_def]
  ring

private lemma third_term_rescaledMaxPDF_eq {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    (2 / normScale n ^ 2) * Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) +
        (1 + x / 2) ^ 2 =
      (2 * (1 + x / 2) * Real.log (Real.sqrt (2 * Real.pi) * normScale n) -
          Real.log (2 * Real.pi)) / normScale n ^ 2 -
        (Real.log (Real.sqrt (2 * Real.pi) * normScale n)) ^ 2 / normScale n ^ 4 := by
  have ha_pos : 0 < normScale n := normScale_pos hn
  have hc_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  set L : ℝ := Real.log (Real.sqrt (2 * Real.pi) * normScale n)
  have ht : thresholdShift n x = normScale n * (1 + x / 2) - L / normScale n := by
    rw [thresholdShift_def, normShift_def]
    change normScale n - L / normScale n + 1 / 2 * normScale n * x =
      normScale n * (1 + x / 2) - L / normScale n
    ring
  have hlogφ : Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - thresholdShift n x ^ 2 / 2 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      Real.log_mul (inv_ne_zero hc_pos.ne') (Real.exp_ne_zero _),
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
    ring
  rw [hlogφ, ht]
  field_simp [ha_pos.ne']
  ring

/-- Uniform logarithmic convergence $\lim_{n\to\infty} (\log n)^{-1} \log f_n(x) = -I(x)$ on
$[0, M]$ for every $M \in \mathbb{R}$. -/
theorem tendstoUniformlyOn_log_rescaledMaxPDF (M : ℝ) :
    TendstoUniformlyOn
      (fun (n : ℕ) (x : ℝ) ↦ (1 / Real.log n) * Real.log (rescaledMaxPDF n x))
      (fun x ↦ -rateFunction x) atTop (Set.Icc 0 M) := by
  have hT1 : Tendsto (fun n : ℕ ↦ |(2 / normScale n ^ 2) * Real.log (n * normScale n / 2) - 1|)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (Real.log (normScale n) - Real.log 2) / Real.log n)
        atTop (𝓝 0) := by
      have ha_le : Tendsto (fun n : ℕ ↦ Real.log (normScale n) / Real.log n) atTop (𝓝 0) := by
        have h2log : Tendsto (fun n : ℕ ↦ 2 * Real.log n) atTop atTop :=
          Tendsto.const_mul_atTop two_pos tendsto_log_nat_atTop
        have h := (tendsto_const_nhds (x := (1 : ℝ))).mul (tendsto_log_div_self_atTop.comp h2log)
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        have ha2_pos : 0 < normScale n ^ 2 := sq_pos_of_pos (normScale_pos hn)
        have hsq : normScale n ^ 2 = 2 * Real.log n :=
          normScale_sq (le_trans (by decide : 1 ≤ 2) hn)
        have hlog_ne : Real.log n ≠ 0 := by
          have hn1 : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
          exact (Real.log_pos hn1).ne'
        have hlog_a : Real.log (normScale n) = (1 / 2 : ℝ) * Real.log (2 * Real.log n) := by
          rw [normScale_def, Real.log_sqrt (by linarith)]
          ring
        dsimp only [Function.comp_apply]
        rw [hlog_a]
        field_simp [hlog_ne]
      have hc : Tendsto (fun n : ℕ ↦ Real.log 2 / Real.log n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
      simpa [sub_div] using ha_le.sub hc
    have hnorm := hlim.norm
    rw [norm_zero] at hnorm
    refine hnorm.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn
    have ha_pos : 0 < normScale n := normScale_pos hn
    have hlog_ne : Real.log n ≠ 0 := by
      have hn1' : (1 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hn
      exact (Real.log_pos hn1').ne'
    have hsq : normScale n ^ 2 = 2 * Real.log n := normScale_sq hn1
    rw [Real.norm_eq_abs]
    congr 1
    rw [hsq, Real.log_div (mul_pos hn_pos ha_pos).ne' two_ne_zero,
      Real.log_mul hn_pos.ne' ha_pos.ne']
    field_simp [hlog_ne]
    ring
  have hB2 : Tendsto (fun n : ℕ ↦
      (2 * ((n : ℝ) - 1) / normScale n ^ 2) *
        (2 * gaussianPDFReal 0 1 (normShift n) / normShift n)) atTop (𝓝 0) := by
    have hpref : Tendsto (fun n : ℕ ↦ 4 * (((n : ℝ) - 1) / n) / normScale n ^ 2)
        atTop (𝓝 0) := by
      have hfrac : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / n) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn_ne : (n : ℝ) ≠ 0 := by
          exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn).ne'
        field_simp [hn_ne]
      have hsq_atTop : Tendsto (fun n : ℕ ↦ normScale n ^ 2) atTop atTop := by
        have h2log : Tendsto (fun n : ℕ ↦ 2 * Real.log n) atTop atTop :=
          Tendsto.const_mul_atTop two_pos tendsto_log_nat_atTop
        refine h2log.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        exact (normScale_sq (le_trans (by decide : 1 ≤ 2) hn)).symm
      have hdiv := (tendsto_const_nhds (x := (4 : ℝ))).mul (hfrac.div_atTop hsq_atTop)
      simpa [mul_div_assoc] using hdiv
    have hprod := hpref.mul tendsto_nat_mul_gaussianPDFReal_normShift_div_atTop
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn).ne'
    field_simp [hn_ne]
    ring
  set C_M : ℝ := 1 + |M| / 2
  have hB3 : Tendsto (fun n : ℕ ↦
      (2 * C_M * |Real.log (Real.sqrt (2 * Real.pi) * normScale n)| +
        |Real.log (2 * Real.pi)|) / normScale n ^ 2 +
      (Real.log (Real.sqrt (2 * Real.pi) * normScale n)) ^ 2 / normScale n ^ 4) atTop (𝓝 0) := by
    have hL1 : Tendsto (fun n : ℕ ↦
        |Real.log (Real.sqrt (2 * Real.pi) * normScale n)| / normScale n ^ 2) atTop (𝓝 0) := by
      simpa [abs_div] using tendsto_log_const_mul_normScale_div_sq.norm
    have hsq_atTop : Tendsto (fun n : ℕ ↦ normScale n ^ 2) atTop atTop := by
      have h2log : Tendsto (fun n : ℕ ↦ 2 * Real.log n) atTop atTop :=
        Tendsto.const_mul_atTop two_pos tendsto_log_nat_atTop
      refine h2log.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      exact (normScale_sq (le_trans (by decide : 1 ≤ 2) hn)).symm
    have hL2 : Tendsto (fun n : ℕ ↦ |Real.log (2 * Real.pi)| / normScale n ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsq_atTop
    have hL3 : Tendsto (fun n : ℕ ↦
        (Real.log (Real.sqrt (2 * Real.pi) * normScale n)) ^ 2 / normScale n ^ 4)
        atTop (𝓝 0) := by
      have h := tendsto_log_const_mul_normScale_div_sq.pow 2
      rw [zero_pow two_ne_zero] at h
      refine h.congr fun n ↦ ?_
      ring
    have hsum := ((tendsto_const_nhds (x := 2 * C_M)).mul hL1).add (hL2.add hL3)
    rw [mul_zero, add_zero, add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htot : Tendsto (fun n : ℕ ↦
      |(2 / normScale n ^ 2) * Real.log (n * normScale n / 2) - 1| +
      (2 * ((n : ℝ) - 1) / normScale n ^ 2) *
        (2 * gaussianPDFReal 0 1 (normShift n) / normShift n) +
      ((2 * C_M * |Real.log (Real.sqrt (2 * Real.pi) * normScale n)| +
        |Real.log (2 * Real.pi)|) / normScale n ^ 2 +
      (Real.log (Real.sqrt (2 * Real.pi) * normScale n)) ^ 2 / normScale n ^ 4)) atTop (𝓝 0) := by
    simpa only [add_zero, add_assoc] using (hT1.add hB2).add hB3
  have hev_b : ∀ᶠ n : ℕ in atTop, 0 < normShift n :=
    tendsto_normShift_atTop.eventually (eventually_gt_atTop 0)
  filter_upwards [eventually_ge_atTop 2, hev_b, htot.eventually (eventually_lt_nhds hε)]
    with n hn hb hbound x hx
  have hx0 : 0 ≤ x := hx.1
  have hxM : x ≤ M := hx.2
  have ht_ge_b : normShift n ≤ thresholdShift n x := by
    simpa [thresholdShift_zero] using thresholdShift_mono n hx0
  have hT2_bound : |(2 * (n - 1 : ℝ) / normScale n ^ 2) *
      Real.log (cdf (gaussianReal 0 1) (thresholdShift n x))| ≤
      (2 * ((n : ℝ) - 1) / normScale n ^ 2) *
        (2 * gaussianPDFReal 0 1 (normShift n) / normShift n) := by
    have hpref_nonneg : 0 ≤ 2 * ((n : ℝ) - 1) / normScale n ^ 2 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hn
      positivity
    have hcdf_b_pos : 0 < cdf (gaussianReal 0 1) (normShift n) :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
    have hcdf_le : cdf (gaussianReal 0 1) (normShift n) ≤
        cdf (gaussianReal 0 1) (thresholdShift n x) :=
      (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone ht_ge_b
    have hlog_le : -Real.log (cdf (gaussianReal 0 1) (thresholdShift n x)) ≤
        -Real.log (cdf (gaussianReal 0 1) (normShift n)) :=
      neg_le_neg (Real.log_le_log hcdf_b_pos hcdf_le)
    have hlog_nonpos : Real.log (cdf (gaussianReal 0 1) (thresholdShift n x)) ≤ 0 :=
      Real.log_nonpos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le
        (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le
    rw [abs_mul, abs_of_nonneg hpref_nonneg, abs_of_nonpos hlog_nonpos]
    exact mul_le_mul_of_nonneg_left
      (hlog_le.trans (neg_log_cdf_gaussianReal_le hb).2) hpref_nonneg
  have hT3_bound : |(2 / normScale n ^ 2) *
      Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) + (1 + x / 2) ^ 2| ≤
      (2 * C_M * |Real.log (Real.sqrt (2 * Real.pi) * normScale n)| +
        |Real.log (2 * Real.pi)|) / normScale n ^ 2 +
      (Real.log (Real.sqrt (2 * Real.pi) * normScale n)) ^ 2 / normScale n ^ 4 := by
    rw [third_term_rescaledMaxPDF_eq hn x]
    set L : ℝ := Real.log (Real.sqrt (2 * Real.pi) * normScale n)
    have hx_abs : |1 + x / 2| ≤ C_M := by
      dsimp only [C_M]
      rw [abs_of_nonneg (by linarith)]
      linarith [le_abs_self M]
    have ha2_nonneg : 0 ≤ normScale n ^ 2 := sq_nonneg _
    have hnum_le : |2 * (1 + x / 2) * L - Real.log (2 * Real.pi)| ≤
        2 * C_M * |L| + |Real.log (2 * Real.pi)| := by
      calc
        |2 * (1 + x / 2) * L - Real.log (2 * Real.pi)|
          ≤ |2 * (1 + x / 2) * L| + |Real.log (2 * Real.pi)| := abs_sub _ _
        _ = 2 * |1 + x / 2| * |L| + |Real.log (2 * Real.pi)| := by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * C_M * |L| + |Real.log (2 * Real.pi)| := by gcongr
    have hsub : |(2 * (1 + x / 2) * L - Real.log (2 * Real.pi)) / normScale n ^ 2 -
        L ^ 2 / normScale n ^ 4| ≤
        |(2 * (1 + x / 2) * L - Real.log (2 * Real.pi)) / normScale n ^ 2| +
          |L ^ 2 / normScale n ^ 4| := abs_sub _ _
    rw [abs_div, abs_of_nonneg ha2_nonneg, abs_div,
      abs_of_nonneg (by positivity : 0 ≤ normScale n ^ 4), abs_of_nonneg (sq_nonneg L)] at hsub
    have h1 := div_le_div_of_nonneg_right hnum_le ha2_nonneg
    linarith
  rw [Real.dist_eq, abs_sub_comm, sub_neg_eq_add, log_rescaledMaxPDF_decomp hn x]
  have htri : |((2 / normScale n ^ 2) * Real.log (n * normScale n / 2) - 1) +
      (2 * (n - 1 : ℝ) / normScale n ^ 2) *
        Real.log (cdf (gaussianReal 0 1) (thresholdShift n x)) +
      ((2 / normScale n ^ 2) * Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) +
        (1 + x / 2) ^ 2)| ≤
      |(2 / normScale n ^ 2) * Real.log (n * normScale n / 2) - 1| +
      |(2 * (n - 1 : ℝ) / normScale n ^ 2) *
        Real.log (cdf (gaussianReal 0 1) (thresholdShift n x))| +
      |(2 / normScale n ^ 2) * Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) +
        (1 + x / 2) ^ 2| := by
    calc
      |((2 / normScale n ^ 2) * Real.log (n * normScale n / 2) - 1) +
          (2 * (n - 1 : ℝ) / normScale n ^ 2) *
            Real.log (cdf (gaussianReal 0 1) (thresholdShift n x)) +
          ((2 / normScale n ^ 2) * Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) +
            (1 + x / 2) ^ 2)|
        ≤ |((2 / normScale n ^ 2) * Real.log (n * normScale n / 2) - 1) +
            (2 * (n - 1 : ℝ) / normScale n ^ 2) *
              Real.log (cdf (gaussianReal 0 1) (thresholdShift n x))| +
          |(2 / normScale n ^ 2) * Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) +
            (1 + x / 2) ^ 2| := abs_add_le _ _
      _ ≤ |(2 / normScale n ^ 2) * Real.log (n * normScale n / 2) - 1| +
          |(2 * (n - 1 : ℝ) / normScale n ^ 2) *
            Real.log (cdf (gaussianReal 0 1) (thresholdShift n x))| +
          |(2 / normScale n ^ 2) * Real.log (gaussianPDFReal 0 1 (thresholdShift n x)) +
            (1 + x / 2) ^ 2| := add_le_add_left (abs_add_le _ _) _
  linarith

end Papers.arxiv_2512_18297

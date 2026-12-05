module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexsandro A. Ferreira, Gauss M. Cordeiro,
   "The modified odd Burr XII-G family of distributions: Properties and Applications",
   arXiv:2510.17567 (v1), https://arxiv.org/abs/2510.17567. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17567.LikelihoodAndResiduals
public import Papers.arxiv_2510_17567.MomentsAndLikelihood
public import Papers.arxiv_2510_17567.SpecialModels

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Counterexamples and Repairs for Statement Discrepancies in `arXiv:2510.17567v1`

This module formalizes concrete counterexamples on canonical carriers and exact repaired
statements for the mathematical statement discrepancies identified in Ferreira and Cordeiro
(`arXiv:2510.17567v1`, `artigo_MOBXII-G.tex`):

1. **Missing scale factor $\sigma^{-1}$ in the MOBXIIN density (Section 2.3, lines 159–162)**:
   For $X \sim \text{MOBXIIN}(\tau, \lambda, \mu, \sigma)$ with baseline $N(\mu, \sigma^2)$, the
   chain rule $\frac{d}{dx}\Phi((x - \mu)/\sigma) = \sigma^{-1}\phi((x - \mu)/\sigma)$ produces a
   factor $\sigma^{-1}$. The unnumbered display in Section 2.3 omits $\sigma^{-1}$
   (`mobxiinPdfPaperUnscaled`). At $(\tau, \lambda, \mu, \sigma) = (1, 1, 0, 2)$ and $x = 0$, we
   prove `mobxiinPdfPaperUnscaled 1 1 0 2 0 ≠ mobxiinPdf 1 1 0 2 0` and
   `¬ HasDerivAt (mobxiinCdf 1 1 0 2) (mobxiinPdfPaperUnscaled 1 1 0 2 0) 0`.
2. **Divergence of the series $b_m(\tau)$ for non-integer $\tau > 0$ (Section 3.1, Equation 9
   `\label{expdenominadorMOB}`, lines 202–207)**:
   At $\tau = 1/2 > 0$ and $m = 2$, the $k$-th summand has magnitude at least $1/8$ for all
   $k \in \mathbb{N}$ (`abs_mobxiiBCoeffTerm_half_two_ge`), so the series is not summable in
   $\mathbb{R}$ (`not_summable_mobxiiBCoeffTerm_half_two`).
3. **Convergence radius strictly less than $1$ for Equations (10)–(12) at $\tau = 2$ (Section 3.1,
   `\label{MOLLexpcdf}`, `\label{MOBXIIexpcdf}`, `\label{MOBXIIexppdf}`, lines 213–235)**:
   Even when $\tau = 2 \in \mathbb{N}$ (where $b_m(2) = \delta_{m, 2}$ terminates), the denominator
   $(1 - u(1 + u)/2)^2 + u^2 = 0$ has complex roots $z_0 \approx 0.6939 + 0.5812 i$ of modulus
   $|z_0| \approx 0.9051 < 19/20 < 1$, so $\sum_{m=0}^\infty \omega_m(2) (19/20)^m$ diverges
   (`not_summable_mobxiiFamilyOmegaCoeff_two_at_nineteen_twentieths`).
4. **Divergence of the ordinary moment series $\mu_r'$ at the $u = 1$ boundary (Section 3.3,
   line 275)**:
   Even at $\tau = 1, \lambda = 1$, $r = 1$, and standard uniform baseline
   $G = \mathrm{cdf}(\mathrm{kumaraswamyMeasure}\;1\;1)$, the $m$-th term of $\mu_1'$ satisfies
   $|\mathrm{term}_m| \ge 1/6$ for all $m \in \mathbb{N}$
   (`abs_mobxiiMomentTerm_one_one_uniform_ge`, bound $\ge 1/6$), so the series diverges
   (`not_summable_mobxiiMomentTerm_one_one_uniform`) and its totalized `tsum` returns `0` whereas
   the true expectation $\int x\,d\mu_{\text{MOBXII}}(x)$ is strictly positive
   (`mobxiiMomentSeries_one_one_uniform_ne_integral`).
5. **Omissions in the i.i.d. sample log-likelihood (Section 3.4, Equation 14 `\label{MOBXIImle}`,
   lines 307–308)** (plus the dropped subscript $i$ on the final $z$ in Equation 17
   `\label{LMOBXIImle}`, line 336):
   Equation (14) omits $+\sum_{i=1}^n \log g(x_i)$ and prints $-1$ in place of $-(\lambda + 1)$.
   On the canonical uniform baseline `kumaraswamyMeasure 1 1` at $n = 1, x_0 = 1/2, \tau = \lambda =
   1$, `mobxiiSampleLogLik ≠ mobxiiSampleLogLikPaperPrinted`
   (`mobxiiSampleLogLik_ne_paperPrinted_kumaraswamy`).

## Main declarations

* `mobxiinPdf_pos`, `mobxiinPdfPaperUnscaled_ne_mobxiinPdf_at_zero`,
  `not_hasDerivAt_mobxiinCdf_paperUnscaled`: counterexamples for Section 2.3 MOBXIIN PDF.
* `mobxiiBCoeffTerm`, `abs_mobxiiBCoeffTerm_half_two_ge`,
  `not_summable_mobxiiBCoeffTerm_half_two`: counterexample for Equation (9) at $\tau = 1/2, m = 2$.
* `not_summable_mobxiiFamilyOmegaCoeff_two_at_nineteen_twentieths`: counterexample showing
  Equations (10)–(12) diverge at $\tau = 2, G(x) = 19/20$.
* `not_summable_mobxiiMomentTerm_one_one_uniform`,
  `mobxiiMomentSeries_one_one_uniform_ne_integral`: counterexample for Section 3.3 $\mu_1'$ at
  $\tau = 1, \lambda = 1$, $G = \mathrm{cdf}(\mathrm{kumaraswamyMeasure}\;1\;1)$.
* `mobxiiSampleLogLik_ne_paperPrinted_kumaraswamy`: counterexample for Equation (14) on
  `kumaraswamyMeasure 1 1`.

## Source correspondence

* Section 2.3 (unnumbered display, line 160) in
  `artigo_MOBXII-G.tex`:
  `mobxiinPdfPaperUnscaled_ne_mobxiinPdf_at_zero`, `not_hasDerivAt_mobxiinCdf_paperUnscaled`.
* `\label{expdenominadorMOB}` (Equation 9, line 206) in
  `artigo_MOBXII-G.tex`: `not_summable_mobxiiBCoeffTerm_half_two`.
* `\label{MOLLexpcdf}`, `\label{MOBXIIexpcdf}`, `\label{MOBXIIexppdf}` (Equations 10–12,
  lines 215–233) in `artigo_MOBXII-G.tex`:
  `not_summable_mobxiiFamilyOmegaCoeff_two_at_nineteen_twentieths`.
* Section 3.3 (unlabelled display, line 275) in
  `artigo_MOBXII-G.tex`:
  `not_summable_mobxiiMomentTerm_one_one_uniform`,
  `mobxiiMomentSeries_one_one_uniform_ne_integral`.
* `\label{MOBXIImle}` (Equation 14, lines 307–308) in
  `artigo_MOBXII-G.tex`:
  `mobxiiSampleLogLik_ne_paperPrinted_kumaraswamy`.

-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2510_17567

/-! ### Erratum 1: Missing $\sigma^{-1}$ factor in MOBXIIN density (Section 2.3, line 160) -/

/-- Strict positivity of `mobxiinPdf` for $\tau, \lambda, \sigma > 0$ and all $x \in \mathbb{R}$. -/
theorem mobxiinPdf_pos {τ lam μ σ : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) (hσ : 0 < σ) (x : ℝ) :
    0 < mobxiinPdf τ lam μ σ x := by
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := by
    intro h
    have hcoe : ((Real.toNNReal (σ ^ 2) : ℝ≥0) : ℝ) = 0 := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)] at hcoe
    exact (sq_pos_of_pos hσ).ne' hcoe
  rw [← mobxiiPdf_gaussian_eq hσ]
  exact mobxiiPdf_pos hτ hlam
    (TauCeti.Probability.cdf_gaussianReal_pos μ hv x)
    (TauCeti.Probability.cdf_gaussianReal_lt_one μ hv x)
    (gaussianPDFReal_pos μ _ x hv)

/-- Counterexample to the unscaled MOBXIIN density display: for $\tau = 1, \lambda = 1, \mu = 0,
\sigma = 2 > 0$, at $x = 0$, the printed formula `mobxiinPdfPaperUnscaled 1 1 0 2 0` equals
$2 \cdot \mathrm{mobxiinPdf}\;1\;1\;0\;2\;0 \ne \mathrm{mobxiinPdf}\;1\;1\;0\;2\;0$. -/
theorem mobxiinPdfPaperUnscaled_ne_mobxiinPdf_at_zero :
    mobxiinPdfPaperUnscaled 1 1 0 2 0 ≠ mobxiinPdf 1 1 0 2 0 := by
  have hpos : 0 < mobxiinPdf 1 1 0 2 0 :=
    mobxiinPdf_pos zero_lt_one zero_lt_one zero_lt_two 0
  rw [mobxiinPdfPaperUnscaled_eq_mul_mobxiinPdf two_ne_zero]
  linarith

/-- Derivative refutation for the unscaled MOBXIIN density display: at $(\tau, \lambda, \mu,
\sigma) = (1, 1, 0, 2)$ and $x = 0$, `mobxiinCdf 1 1 0 2` does not have derivative
`mobxiinPdfPaperUnscaled 1 1 0 2 0` (its true derivative is `mobxiinPdf 1 1 0 2 0`). -/
theorem not_hasDerivAt_mobxiinCdf_paperUnscaled :
    ¬ HasDerivAt (mobxiinCdf 1 1 0 2) (mobxiinPdfPaperUnscaled 1 1 0 2 0) 0 := by
  intro hbad
  have htrue : HasDerivAt (mobxiinCdf 1 1 0 2) (mobxiinPdf 1 1 0 2 0) 0 :=
    hasDerivAt_mobxiinCdf zero_lt_two 0
  exact mobxiinPdfPaperUnscaled_ne_mobxiinPdf_at_zero (hbad.unique htrue)

/-! ### Erratum 2: Divergence of $b_m(\tau)$ for non-integer $\tau > 0$ (Equation 9, line 206) -/

/-- The $k$-th summand $(-1)^{k + 2m}\binom{\tau}{k + m}\binom{k + m}{m}$ in the series defining
$b_m(\tau)$. -/
noncomputable def mobxiiBCoeffTerm (τ : ℝ) (m k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + 2 * m) * Ring.choose τ (k + m) * (Nat.choose (k + m) m : ℝ)

/-- Unfolding lemma for `mobxiiBCoeffTerm`. -/
theorem mobxiiBCoeffTerm_def (τ : ℝ) (m k : ℕ) :
    mobxiiBCoeffTerm τ m k =
      (-1 : ℝ) ^ (k + 2 * m) * Ring.choose τ (k + m) * (Nat.choose (k + m) m : ℝ) := by
  rw [mobxiiBCoeffTerm]

private lemma mul_ringChoose_succ (r : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * Ring.choose r (n + 1) = (r - (n : ℝ)) * Ring.choose r n := by
  have h := Ring.choose_smul_choose r (Nat.le_succ n)
  have hsub : n.succ - n = 1 := by omega
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, hsub,
    Ring.choose_one_right, mul_comm (Ring.choose r n)] at h
  exact h

private lemma choose_add_three_two_mul (k : ℕ) :
    Nat.choose (k + 3) 2 * (k + 1) = Nat.choose (k + 2) 2 * (k + 3) := by
  have hd1 : 2 ∣ (k + 3) * (k + 2) := by
    simpa [mul_comm] using (Nat.even_mul_succ_self (k + 2)).two_dvd
  have hd2 : 2 ∣ (k + 2) * (k + 1) := by
    simpa [mul_comm] using (Nat.even_mul_succ_self (k + 1)).two_dvd
  have h1 : Nat.choose (k + 3) 2 * 2 = (k + 3) * (k + 2) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel hd1
  have h2 : Nat.choose (k + 2) 2 * 2 = (k + 2) * (k + 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel hd2
  have hm : (Nat.choose (k + 3) 2 * (k + 1)) * 2 = (Nat.choose (k + 2) 2 * (k + 3)) * 2 := by
    calc
      (Nat.choose (k + 3) 2 * (k + 1)) * 2
        = (Nat.choose (k + 3) 2 * 2) * (k + 1) := by ring
      _ = (k + 3) * (k + 2) * (k + 1) := by rw [h1]
      _ = ((k + 2) * (k + 1)) * (k + 3) := by ring
      _ = (Nat.choose (k + 2) 2 * 2) * (k + 3) := by rw [← h2]
      _ = (Nat.choose (k + 2) 2 * (k + 3)) * 2 := by ring
  exact Nat.eq_of_mul_eq_mul_right zero_lt_two hm

private lemma abs_mobxiiBCoeffTerm_half_two_succ (k : ℕ) :
    |mobxiiBCoeffTerm (1 / 2) 2 (k + 1)| =
      ((2 * (k : ℝ) + 3) / (2 * ((k : ℝ) + 1))) * |mobxiiBCoeffTerm (1 / 2) 2 k| := by
  rw [mobxiiBCoeffTerm_def, mobxiiBCoeffTerm_def]
  have hk3 : k + 1 + 2 = (k + 2) + 1 := by omega
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk3_ne : (((k + 2) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hr_eq : Ring.choose (1 / 2 : ℝ) ((k + 2) + 1) =
      ((1 / 2 : ℝ) - ((k + 2 : ℕ) : ℝ)) * Ring.choose (1 / 2 : ℝ) (k + 2) /
        (((k + 2) + 1 : ℕ) : ℝ) := by
    rw [eq_div_iff hk3_ne, mul_comm, mul_ringChoose_succ]
  have hchR : (Nat.choose ((k + 2) + 1) 2 : ℝ) * ((k : ℝ) + 1) =
      (Nat.choose (k + 2) 2 : ℝ) * ((k : ℝ) + 3) := by
    exact_mod_cast choose_add_three_two_mul k
  have hch_eq : (Nat.choose ((k + 2) + 1) 2 : ℝ) =
      (Nat.choose (k + 2) 2 : ℝ) * ((k : ℝ) + 3) / ((k : ℝ) + 1) := by
    rw [eq_div_iff hk1_ne]
    exact hchR
  rw [hk3, hr_eq, hch_eq]
  have hval :
      (-1 : ℝ) ^ (k + 1 + 2 * 2) *
          (((1 / 2 : ℝ) - ((k + 2 : ℕ) : ℝ)) * Ring.choose (1 / 2 : ℝ) (k + 2) /
            (((k + 2) + 1 : ℕ) : ℝ)) *
          ((Nat.choose (k + 2) 2 : ℝ) * ((k : ℝ) + 3) / ((k : ℝ) + 1)) =
        ((2 * (k : ℝ) + 3) / (2 * ((k : ℝ) + 1))) *
          ((-1 : ℝ) ^ (k + 2 * 2) * Ring.choose (1 / 2 : ℝ) (k + 2) *
            (Nat.choose (k + 2) 2 : ℝ)) := by
    have hpow : (-1 : ℝ) ^ (k + 1 + 2 * 2) = -((-1 : ℝ) ^ (k + 2 * 2)) := by
      have hidx : k + 1 + 2 * 2 = (k + 2 * 2) + 1 := by omega
      rw [hidx, pow_succ]
      ring
    rw [hpow]
    push_cast at hk3_ne ⊢
    field_simp [hk1_ne, hk3_ne]
    ring
  rw [hval, abs_mul, abs_of_pos (by positivity)]

/-- Lower bound on summands of $b_2(1/2)$: for every $k \in \mathbb{N}$,
$$|\mathrm{mobxiiBCoeffTerm}(1/2, 2, k)| \ge \frac{1}{8}.$$ -/
theorem abs_mobxiiBCoeffTerm_half_two_ge (k : ℕ) :
    (1 / 8 : ℝ) ≤ |mobxiiBCoeffTerm (1 / 2) 2 k| := by
  induction k with
  | zero =>
    rw [mobxiiBCoeffTerm_def]
    have hc2 : Ring.choose (1 / 2 : ℝ) 2 = -(1 / 8 : ℝ) := by
      have h := mul_ringChoose_succ (1 / 2 : ℝ) 1
      rw [Ring.choose_one_right] at h
      push_cast at h
      linarith
    simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one, hc2]
    norm_num
  | succ k ih =>
    rw [abs_mobxiiBCoeffTerm_half_two_succ]
    have hratio : (1 : ℝ) ≤ (2 * (k : ℝ) + 3) / (2 * ((k : ℝ) + 1)) := by
      rw [one_le_div (by positivity)]
      linarith
    nlinarith [abs_nonneg (mobxiiBCoeffTerm (1 / 2) 2 k)]

/-- Counterexample for non-integer $\tau > 0$: at $\tau = 1/2 > 0$ and $m = 2$, the series
$\sum_{k=0}^\infty (-1)^{k + 4} \binom{1/2}{k + 2} \binom{k + 2}{2}$ is not summable in
$\mathbb{R}$. -/
theorem not_summable_mobxiiBCoeffTerm_half_two :
    ¬ Summable (mobxiiBCoeffTerm (1 / 2) 2) := by
  intro hsum
  have hlim : Tendsto (fun k ↦ |mobxiiBCoeffTerm (1 / 2) 2 k|) atTop (nhds 0) := by
    simpa using hsum.tendsto_atTop_zero.abs
  have hge : (1 / 8 : ℝ) ≤ 0 :=
    ge_of_tendsto' hlim abs_mobxiiBCoeffTerm_half_two_ge
  norm_num at hge

/-! ### Erratum 3: Radius of Convergence $< 1$ for Equations (10)–(12) at $\tau = 2$ -/

private lemma mobxiiACoeff_two_of_gt_four {m : ℕ} (hm : 4 < m) : mobxiiACoeff 2 m = 0 := by
  rw [mobxiiACoeff_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  obtain ⟨hsum, hle⟩ := mem_mobxiiIndexSet.mp hp
  have hc : Ring.choose (2 : ℝ) p.1 = 0 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]
    exact Nat.cast_eq_zero.mpr (Nat.choose_eq_zero_of_lt (by omega))
  simp [hc]

private lemma mobxiiFamilyDCoeff_two_of_gt_four {m : ℕ} (hm : 4 < m) :
    mobxiiFamilyDCoeff 2 m = 0 := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [mobxiiFamilyDCoeff_apply, mobxiiACoeff_two_of_gt_four hm, h2, mobxiiBCoeff_natCast]
  simp [show m ≠ 2 by omega]

private lemma mobxiiACoeff_two_values :
    mobxiiACoeff 2 0 = 1 ∧ mobxiiACoeff 2 1 = -1 ∧ mobxiiACoeff 2 2 = -(3 / 4 : ℝ) ∧
      mobxiiACoeff 2 3 = 1 / 2 ∧ mobxiiACoeff 2 4 = 1 / 4 := by
  have h0 : mobxiiACoeff 2 0 = 1 := mobxiiACoeff_zero 2
  have heval : ∀ v : ℝ, 0 ≤ v → v < 1 →
      1 + mobxiiACoeff 2 1 * v + mobxiiACoeff 2 2 * v ^ 2 +
        mobxiiACoeff 2 3 * v ^ 3 + mobxiiACoeff 2 4 * v ^ 4 =
      (1 - v * (1 + v) / 2) ^ (2 : ℝ) := by
    intro v hv0 hv1
    have hs := hasSum_mobxiiACoeff_mul_pow hv0 hv1 2
    rw [← hs.tsum_eq, tsum_eq_sum (s := Finset.range 5)]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0]
      ring
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [mobxiiACoeff_two_of_gt_four (by omega : 4 < k), zero_mul]
  have h1 := heval (1 / 5) (by norm_num) (by norm_num)
  have h2 := heval (2 / 5) (by norm_num) (by norm_num)
  have h3 := heval (3 / 5) (by norm_num) (by norm_num)
  have h4 := heval (4 / 5) (by norm_num) (by norm_num)
  have hr1 : ((1 - (1 / 5 : ℝ) * (1 + 1 / 5) / 2) : ℝ) ^ (2 : ℝ) = (22 / 25 : ℝ) ^ 2 := by
    have hbase : (1 - (1 / 5 : ℝ) * (1 + 1 / 5) / 2) = 22 / 25 := by norm_num
    rw [hbase]
    norm_num
  have hr2 : ((1 - (2 / 5 : ℝ) * (1 + 2 / 5) / 2) : ℝ) ^ (2 : ℝ) = (18 / 25 : ℝ) ^ 2 := by
    have hbase : (1 - (2 / 5 : ℝ) * (1 + 2 / 5) / 2) = 18 / 25 := by norm_num
    rw [hbase]
    norm_num
  have hr3 : ((1 - (3 / 5 : ℝ) * (1 + 3 / 5) / 2) : ℝ) ^ (2 : ℝ) = (13 / 25 : ℝ) ^ 2 := by
    have hbase : (1 - (3 / 5 : ℝ) * (1 + 3 / 5) / 2) = 13 / 25 := by norm_num
    rw [hbase]
    norm_num
  have hr4 : ((1 - (4 / 5 : ℝ) * (1 + 4 / 5) / 2) : ℝ) ^ (2 : ℝ) = (7 / 25 : ℝ) ^ 2 := by
    have hbase : (1 - (4 / 5 : ℝ) * (1 + 4 / 5) / 2) = 7 / 25 := by norm_num
    rw [hbase]
    norm_num
  rw [hr1] at h1
  rw [hr2] at h2
  rw [hr3] at h3
  rw [hr4] at h4
  norm_num at h1 h2 h3 h4
  refine ⟨h0, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma mobxiiFamilyDCoeff_two_values :
    mobxiiFamilyDCoeff 2 0 = 1 ∧ mobxiiFamilyDCoeff 2 1 = -1 ∧
      mobxiiFamilyDCoeff 2 2 = 1 / 4 ∧ mobxiiFamilyDCoeff 2 3 = 1 / 2 ∧
      mobxiiFamilyDCoeff 2 4 = 1 / 4 := by
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := mobxiiACoeff_two_values
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  simp only [mobxiiFamilyDCoeff_apply, h2, mobxiiBCoeff_natCast]
  rw [← h2, ha0, ha1, ha2, ha3, ha4]
  norm_num

private lemma complex_sum_mobxiiFamilyDCoeff_two_eq (z : ℂ) :
    (∑ m ∈ Finset.range 5, (mobxiiFamilyDCoeff 2 m : ℂ) * z ^ m) =
      (1 - z * (1 + z) / 2) ^ 2 + z ^ 2 := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := mobxiiFamilyDCoeff_two_values
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [hd0, hd1, hd2, hd3, hd4]
  push_cast
  ring

private lemma exists_complex_root_denom_two :
    ∃ z₀ : ℂ, (1 - z₀ * (1 + z₀) / 2) ^ 2 + z₀ ^ 2 = 0 ∧ ‖z₀‖ < 19 / 20 := by
  let P : ℝ → ℝ := fun a ↦ a ^ 2 - (2 * a / (2 * a + 1)) ^ 2 + a + 2 * (2 * a / (2 * a + 1)) - 2
  have hP_cont : ContinuousOn P (Set.Icc (69 / 100 : ℝ) (70 / 100)) := by
    have hq : ContinuousOn (fun x : ℝ ↦ 2 * x / (2 * x + 1))
        (Set.Icc (69 / 100 : ℝ) (70 / 100)) :=
      (continuous_const.mul continuous_id).continuousOn.div
        ((continuous_const.mul continuous_id).add continuous_const).continuousOn
        (fun x hx ↦ by linarith [hx.1])
    exact ((((continuous_pow 2).continuousOn.sub (hq.pow 2)).add continuous_id.continuousOn).add
      (hq.const_mul 2)).sub continuous_const.continuousOn
  have hP_left : P (69 / 100) ≤ 0 := by dsimp [P]; norm_num
  have hP_right : 0 ≤ P (70 / 100) := by dsimp [P]; norm_num
  obtain ⟨a, ha_mem, ha_root⟩ :=
    intermediate_value_Icc (by norm_num : (69 / 100 : ℝ) ≤ 70 / 100) hP_cont ⟨hP_left, hP_right⟩
  let b : ℝ := 2 * a / (2 * a + 1)
  let z₀ : ℂ := ⟨a, b⟩
  refine ⟨z₀, ?_, ?_⟩
  · have h2a1 : 2 * a + 1 ≠ 0 := by linarith [ha_mem.1]
    have hre : a ^ 2 - b ^ 2 + a + 2 * b - 2 = 0 := ha_root
    have him : 2 * a * b + b - 2 * a = 0 := by
      dsimp [b]
      field_simp [h2a1]
      ring
    have hquad : z₀ ^ 2 + (1 - 2 * Complex.I) * z₀ - 2 = 0 := by
      apply Complex.ext
      · simp [z₀, sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im]
        linarith
      · simp [z₀, sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im]
        linarith
    have hlin : 1 - z₀ * (1 + z₀) / 2 = -Complex.I * z₀ := by
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      have hmul2 : (1 - z₀ * (1 + z₀) / 2) * 2 = (-Complex.I * z₀) * 2 := by
        calc
          (1 - z₀ * (1 + z₀) / 2) * 2
            = 2 - z₀ * (1 + z₀) := by field_simp [h2ne]
          _ = (-Complex.I * z₀) * 2 := by linear_combination -hquad
      exact mul_right_cancel₀ h2ne hmul2
    rw [hlin]
    calc
      (-Complex.I * z₀) ^ 2 + z₀ ^ 2 = (Complex.I ^ 2 + 1) * z₀ ^ 2 := by ring
      _ = 0 := by simp [Complex.I_sq]
  · have hb_nonneg : 0 ≤ b := by dsimp [b]; positivity [ha_mem.1]
    have hb_le : b ≤ 3 / 5 := by
      dsimp [b]
      rw [div_le_iff₀ (by linarith [ha_mem.1])]
      linarith [ha_mem.2]
    have hsq_lt : ‖z₀‖ ^ 2 < (19 / 20 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [z₀]
      nlinarith [ha_mem.1, ha_mem.2]
    nlinarith [norm_nonneg z₀]

/-- Counterexample showing the convergence radius of Equations (10)–(12) is strictly less than $1$
even for integer $\tau = 2$: $\sum_{m=0}^\infty \omega_m(2) (19/20)^m$ is not summable in
$\mathbb{R}$. -/
theorem not_summable_mobxiiFamilyOmegaCoeff_two_at_nineteen_twentieths :
    ¬ Summable (fun m : ℕ ↦ mobxiiFamilyOmegaCoeff 2 m * (19 / 20 : ℝ) ^ m) := by
  intro hsum_real
  obtain ⟨z₀, hz₀_root, hz₀_norm⟩ := exists_complex_root_denom_two
  have hsum_norm : Summable (fun m : ℕ ↦ ‖(mobxiiFamilyOmegaCoeff 2 m : ℂ) * z₀ ^ m‖) := by
    have hcomp : Summable (fun m : ℕ ↦ ‖mobxiiFamilyOmegaCoeff 2 m * (19 / 20 : ℝ) ^ m‖) :=
      hsum_real.norm
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hcomp
    rw [Complex.norm_mul, Complex.norm_real, Complex.norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 19 / 20)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z₀) hz₀_norm.le m)
      (abs_nonneg _)
  have hd_norm : Summable (fun m : ℕ ↦ ‖(mobxiiFamilyDCoeff 2 m : ℂ) * z₀ ^ m‖) := by
    refine summable_of_ne_finset_zero (s := Finset.range 5) fun m hm ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    rw [mobxiiFamilyDCoeff_two_of_gt_four (by omega : 4 < m), Complex.ofReal_zero, zero_mul,
      norm_zero]
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hd_norm hsum_norm
  have hcongr :
      (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
        ((mobxiiFamilyDCoeff 2 k : ℂ) * z₀ ^ k) *
          ((mobxiiFamilyOmegaCoeff 2 (m - k) : ℂ) * z₀ ^ (m - k))) =
      fun m : ℕ ↦ (mobxiiACoeff 2 m : ℂ) * z₀ ^ m := by
    ext m
    have hstep :
        ∑ k ∈ Finset.range (m + 1),
          ((mobxiiFamilyDCoeff 2 k : ℂ) * z₀ ^ k) *
            ((mobxiiFamilyOmegaCoeff 2 (m - k) : ℂ) * z₀ ^ (m - k)) =
        ((∑ k ∈ Finset.range (m + 1),
          mobxiiFamilyDCoeff 2 k * mobxiiFamilyOmegaCoeff 2 (m - k) : ℝ) : ℂ) * z₀ ^ m := by
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hzp : z₀ ^ k * z₀ ^ (m - k) = z₀ ^ m := by
        rw [← pow_add, Nat.add_sub_of_le hkm]
      rw [Complex.ofReal_mul]
      calc
        (mobxiiFamilyDCoeff 2 k : ℂ) * z₀ ^ k *
            ((mobxiiFamilyOmegaCoeff 2 (m - k) : ℂ) * z₀ ^ (m - k))
          = (mobxiiFamilyDCoeff 2 k : ℂ) * (mobxiiFamilyOmegaCoeff 2 (m - k) : ℂ) *
              (z₀ ^ k * z₀ ^ (m - k)) := by ring
        _ = (mobxiiFamilyDCoeff 2 k : ℂ) * (mobxiiFamilyOmegaCoeff 2 (m - k) : ℂ) *
              z₀ ^ m := by rw [hzp]
    have hd0 : mobxiiFamilyDCoeff 2 0 = 1 :=
      mobxiiFamilyDCoeff_natCast_zero (n := 2) (by omega)
    have hrec : ∑ k ∈ Finset.range (m + 1),
        mobxiiFamilyDCoeff 2 k * mobxiiFamilyOmegaCoeff 2 (m - k) = mobxiiACoeff 2 m := by
      simp_rw [mobxiiFamilyOmegaCoeff_apply]
      exact sum_mobxiiDCoeff_mul_mobxiiOmegaCoeff _ _ (by rw [hd0]; exact one_ne_zero) m
    rw [hstep, hrec]
  rw [hcongr] at hprod
  have htsum_d : (∑' m : ℕ, (mobxiiFamilyDCoeff 2 m : ℂ) * z₀ ^ m) = 0 := by
    rw [tsum_eq_sum (s := Finset.range 5), complex_sum_mobxiiFamilyDCoeff_two_eq, hz₀_root]
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [mobxiiFamilyDCoeff_two_of_gt_four (by omega : 4 < k), Complex.ofReal_zero, zero_mul]
  rw [htsum_d, zero_mul] at hprod
  have htsum_a : (∑' m : ℕ, (mobxiiACoeff 2 m : ℂ) * z₀ ^ m) = (1 - z₀ * (1 + z₀) / 2) ^ 2 := by
    rw [tsum_eq_sum (s := Finset.range 5)]
    · obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := mobxiiACoeff_two_values
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [ha0, ha1, ha2, ha3, ha4]
      push_cast
      ring
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [mobxiiACoeff_two_of_gt_four (by omega : 4 < k), Complex.ofReal_zero, zero_mul]
  rw [htsum_a] at hprod
  have hz₀_eq_zero : z₀ = 0 := by
    have hsq : (1 - z₀ * (1 + z₀) / 2) ^ 2 = 0 := hprod.symm
    rw [hsq, zero_add] at hz₀_root
    exact sq_eq_zero_iff.mp hz₀_root
  rw [hz₀_eq_zero] at hz₀_root
  norm_num at hz₀_root

/-! ### Erratum 4: Divergence of the Full Moment Series $\mu_1'$ (Section 3.3, line 275) -/

private lemma genInvCdf_kumaraswamy_one_one {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    genInvCdf (cdf (TauCeti.Probability.kumaraswamyMeasure 1 1)) u = u := by
  rw [genInvCdf_apply]
  refine le_antisymm ?_ ?_
  · refine csInf_le
      ⟨(0 : ℝ), fun y (hy : u ≤ cdf (TauCeti.Probability.kumaraswamyMeasure 1 1) y) ↦ ?_⟩ ?_
    · by_contra! hy_neg
      rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_nonpos zero_lt_one zero_lt_one hy_neg.le]
        at hy
      linarith [hu.1]
    · change u ≤ cdf (TauCeti.Probability.kumaraswamyMeasure 1 1) u
      rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc zero_lt_one zero_lt_one
        ⟨hu.1.le, hu.2.le⟩]
      norm_num
  · refine le_csInf ⟨u, ?_⟩ fun y (hy : u ≤ cdf (TauCeti.Probability.kumaraswamyMeasure 1 1) y) ↦ ?_
    · change u ≤ cdf (TauCeti.Probability.kumaraswamyMeasure 1 1) u
      rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc zero_lt_one zero_lt_one
        ⟨hu.1.le, hu.2.le⟩]
      norm_num
    · by_contra! hyu
      rcases le_or_gt y 0 with hy0 | hy0
      · rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_nonpos zero_lt_one zero_lt_one hy0] at hy
        linarith [hu.1]
      · rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc zero_lt_one zero_lt_one
          ⟨hy0.le, (hyu.trans_le hu.2.le).le⟩] at hy
        norm_num at hy
        linarith

/-- Lower bound on the $m$-th moment series term for $\tau = 1, \lambda = 1$, $r = 1$, and
uniform baseline `kumaraswamyMeasure 1 1`: $|\mathrm{mobxiiMomentTerm}| \ge 1/6$ for all $m \in
\mathbb{N}$. -/
theorem abs_mobxiiMomentTerm_one_one_uniform_ge (m : ℕ) :
    (1 / 6 : ℝ) ≤
      |mobxiiMomentTerm (mobxiiFamilyOmegaCoeff 1) 1
        (genInvCdf (cdf (TauCeti.Probability.kumaraswamyMeasure 1 1))) 1 m| := by
  rw [mobxiiMomentTerm_apply]
  have hint :
      (∫ u in (0 : ℝ)..1,
          genInvCdf (cdf (TauCeti.Probability.kumaraswamyMeasure 1 1)) u ^ 1 * u ^ m) =
        1 / ((m : ℝ) + 2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr :
        (∫ u in Set.Ioo (0 : ℝ) 1,
          genInvCdf (cdf (TauCeti.Probability.kumaraswamyMeasure 1 1)) u ^ 1 * u ^ m) =
        ∫ u in Set.Ioo (0 : ℝ) 1, u ^ (m + 1) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [genInvCdf_kumaraswamy_one_one hu, pow_one, ← pow_succ']
    rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
    ring
  rw [hint, mobxiiPhiCoeff_apply, ← mobxiiFamilyThetaCoeff_apply]
  have hθ : mobxiiFamilyThetaCoeff 1 1 (m + 1) = mobxiiFamilyOmegaCoeff 1 (m + 1) := by
    rw [mobxiiFamilyThetaCoeff_apply]
    exact mobxiiThetaCoeff_one (mobxiiFamilyOmegaCoeff 1)
      (by rw [mobxiiFamilyOmegaCoeff_one_zero]; exact one_ne_zero) (m + 1)
  rw [hθ, mobxiiFamilyOmegaCoeff_one_of_pos (by omega)]
  have hcoef :
      (m + 1 : ℝ) * -((2 / 3 : ℝ) * ((-1 : ℝ) ^ (m + 1) - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))) *
          (1 / ((m : ℝ) + 2)) =
        -((2 / 3 : ℝ) * (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
          ((-1 : ℝ) ^ (m + 1) - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))) := by
    ring
  rw [hcoef, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3),
    abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) + 1) / ((m : ℝ) + 2))]
  have hfrac : (1 / 2 : ℝ) ≤ ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hdiff_ge : (1 / 2 : ℝ) ≤ |(-1 : ℝ) ^ (m + 1) - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))| := by
    have hpow2_le : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) ≤ 1 / 2 := by
      have he : -((m + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(m : ℤ) := by omega
      rw [he, zpow_add₀ two_ne_zero]
      have h1 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
      have h2 : (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      rw [h1]
      nlinarith
    have hpow2_pos : 0 < (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by positivity
    rcases Nat.even_or_odd (m + 1) with heven | hodd
    · rw [heven.neg_one_pow, abs_of_pos (by linarith)]
      linarith
    · rw [hodd.neg_one_pow, abs_of_neg (by linarith)]
      linarith
  have hprod : (1 / 4 : ℝ) ≤
      (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
        |(-1 : ℝ) ^ (m + 1) - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))| := by
    calc
      (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
          |(-1 : ℝ) ^ (m + 1) - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))| :=
        mul_le_mul hfrac hdiff_ge (by norm_num) (by positivity)
  calc
    (1 / 6 : ℝ) = (2 / 3) * (1 / 4) := by norm_num
    _ ≤ (2 / 3) * (((m : ℝ) + 1) / ((m : ℝ) + 2) *
        |(-1 : ℝ) ^ (m + 1) - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))|) :=
      mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = 2 / 3 * (((m : ℝ) + 1) / ((m : ℝ) + 2)) *
        |(-1 : ℝ) ^ (m + 1) - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))| := by ring

/-- Counterexample showing the full moment series $\mu_1'$ diverges even at $\tau = 1, \lambda = 1$,
$r = 1$, and standard uniform baseline `kumaraswamyMeasure 1 1`. -/
theorem not_summable_mobxiiMomentTerm_one_one_uniform :
    ¬ Summable (mobxiiMomentTerm (mobxiiFamilyOmegaCoeff 1) 1
        (genInvCdf (cdf (TauCeti.Probability.kumaraswamyMeasure 1 1))) 1) := by
  intro hsum
  have hlim : Tendsto (fun m ↦ |mobxiiMomentTerm (mobxiiFamilyOmegaCoeff 1) 1
      (genInvCdf (cdf (TauCeti.Probability.kumaraswamyMeasure 1 1))) 1 m|) atTop (nhds 0) := by
    simpa using hsum.tendsto_atTop_zero.abs
  have hge : (1 / 6 : ℝ) ≤ 0 :=
    ge_of_tendsto' hlim abs_mobxiiMomentTerm_one_one_uniform_ge
  norm_num at hge

/-- Because the series diverges, Lean's totalized `tsum` in `mobxiiMomentSeries` evaluates to `0`,
whereas the true first moment $\int_{\mathbb{R}} x\,d\mu_{\text{MOBXII}}(x)$ is strictly
positive. -/
theorem mobxiiMomentSeries_one_one_uniform_ne_integral
    (hG : IsCdf (cdf (TauCeti.Probability.kumaraswamyMeasure 1 1))) :
    mobxiiMomentSeries (mobxiiFamilyOmegaCoeff 1) 1
        (genInvCdf (cdf (TauCeti.Probability.kumaraswamyMeasure 1 1))) 1 ≠
      ∫ x, x ∂(mobxiiMeasure hG zero_lt_one zero_lt_one) := by
  rw [mobxiiMomentSeries_def,
    tsum_eq_zero_of_not_summable not_summable_mobxiiMomentTerm_one_one_uniform]
  have hmom :
      (∫ x, x ∂(mobxiiMeasure hG zero_lt_one zero_lt_one)) =
        ∫ u in Set.Ioo (0 : ℝ) 1,
          mobxiiQuantile (genInvCdf (cdf (TauCeti.Probability.kumaraswamyMeasure 1 1))) 1 1 u := by
    simpa [pow_one] using
      integral_pow_mobxiiMeasure_eq_setIntegral_mobxiiQuantile hG zero_lt_one zero_lt_one 1
  rw [hmom]
  let Q : ℝ → ℝ :=
    mobxiiQuantile (genInvCdf (cdf (TauCeti.Probability.kumaraswamyMeasure 1 1))) 1 1
  have hQ_eq : Set.EqOn Q (mobxiiLinkQuantile 1 1) (Set.Ioo (0 : ℝ) 1) := by
    intro u hu
    have hq_mem := mobxiiLinkQuantile_mem_Ioo 1 zero_lt_one hu
    dsimp [Q]
    rw [mobxiiQuantile_apply, genInvCdf_kumaraswamy_one_one hq_mem]
  have hcongr :
      (∫ u in Set.Ioo (0 : ℝ) 1, Q u) = ∫ u in Set.Ioo (0 : ℝ) 1, mobxiiLinkQuantile 1 1 u :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hQ_eq
  rw [hcongr]
  have hnonneg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ mobxiiLinkQuantile 1 1 u := fun u hu ↦
    (mobxiiLinkQuantile_mem_Ioo 1 zero_lt_one hu).1.le
  have hint_on : IntegrableOn (mobxiiLinkQuantile 1 1) (Set.Ioo (0 : ℝ) 1) := by
    have hmeas : AEStronglyMeasurable (mobxiiLinkQuantile 1 1)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have hcont : ContinuousOn (mobxiiLinkQuantile 1 1) (Set.Ioo (0 : ℝ) 1) := by
        have hq_form : Set.EqOn (mobxiiLinkQuantile 1 1)
            (fun u ↦ -(1 / 2) - (1 - u) / u +
              1 / 2 * Real.sqrt ((1 + 2 * ((1 - u) / u)) ^ 2 + 8)) (Set.Ioo (0 : ℝ) 1) := by
          intro u hu
          rw [mobxiiLinkQuantile_def]
          have h1u : 1 - u ≠ 0 := by linarith [hu.2]
          have he : (-1 / 1 : ℝ) = -1 := by norm_num
          have hpow1 : (1 - u) ^ (-1 / 1 : ℝ) - 1 = u / (1 - u) := by
            rw [he, Real.rpow_neg_one]
            field_simp [h1u]
            ring
          have hpow2 : ((1 - u) ^ (-1 / 1 : ℝ) - 1) ^ (-1 / 1 : ℝ) = (1 - u) / u := by
            rw [hpow1, he, Real.rpow_neg_one, inv_div]
          rw [hpow2]
        refine ContinuousOn.congr ?_ hq_form
        have hw_cont : ContinuousOn (fun u : ℝ ↦ (1 - u) / u) (Set.Ioo (0 : ℝ) 1) :=
          (continuous_const.sub continuous_id).continuousOn.div continuous_id.continuousOn
            (fun u hu ↦ hu.1.ne')
        exact ((continuousOn_const.sub hw_cont).add
          (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
            (((continuousOn_const.add (continuousOn_const.mul hw_cont)).pow 2).add
              continuousOn_const))))
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    have hfin : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by simp
    refine Integrable.mono' (g := fun _ : ℝ ↦ (1 : ℝ))
      (integrableOn_const (hs := hfin)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hmem := mobxiiLinkQuantile_mem_Ioo 1 zero_lt_one hu
    rw [Real.norm_eq_abs, abs_of_pos hmem.1]
    exact hmem.2.le
  have hpos_int : 0 < ∫ u in Set.Ioo (0 : ℝ) 1, mobxiiLinkQuantile 1 1 u := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo hnonneg) hint_on]
    have hsub : Set.Ioo (0 : ℝ) 1 ⊆
        Function.support (mobxiiLinkQuantile 1 1) ∩ Set.Ioo (0 : ℝ) 1 := by
      intro u hu
      exact ⟨Function.mem_support.mpr (mobxiiLinkQuantile_mem_Ioo 1 zero_lt_one hu).1.ne', hu⟩
    calc
      0 < volume (Set.Ioo (0 : ℝ) 1) := by simp
      _ ≤ volume (Function.support (mobxiiLinkQuantile 1 1) ∩ Set.Ioo (0 : ℝ) 1) :=
          measure_mono hsub
  linarith

/-! ### Erratum 5: Omissions in Equation (14) sample log-likelihood (Section 3.4, lines 307–308) -/

/-- Counterexample to the printed Equation (14) log-likelihood (`\label{MOBXIImle}`,
lines 307–308): for $n = 1$, canonical uniform baseline `kumaraswamyMeasure 1 1`, observation
$x_0 = 1/2$, and parameters $\tau = 1 > 0, \lambda = 1 > 0$, `mobxiiSampleLogLik` differs from
`mobxiiSampleLogLikPaperPrinted` by $-\log(9/5) \ne 0$. -/
theorem mobxiiSampleLogLik_ne_paperPrinted_kumaraswamy :
    mobxiiSampleLogLik (cdf (TauCeti.Probability.kumaraswamyMeasure 1 1))
        (TauCeti.Probability.kumaraswamyPDFReal 1 1) 1 1 (fun _ : Fin 1 ↦ 1 / 2) ≠
      mobxiiSampleLogLikPaperPrinted (cdf (TauCeti.Probability.kumaraswamyMeasure 1 1))
        1 1 (fun _ : Fin 1 ↦ 1 / 2) := by
  have hx_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG_half : cdf (TauCeti.Probability.kumaraswamyMeasure 1 1) (1 / 2) = 1 / 2 := by
    rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc zero_lt_one zero_lt_one hx_mem]
    norm_num
  have hg_half : TauCeti.Probability.kumaraswamyPDFReal 1 1 (1 / 2) = 1 := by
    rw [TauCeti.Probability.kumaraswamyPDFReal_of_mem_Ioo zero_lt_one zero_lt_one hx_Ioo]
    norm_num
  rw [mobxiiSampleLogLik_eq_expanded _ _ zero_lt_one zero_lt_one _
    (fun _ ↦ by rw [hG_half]; norm_num)
    (fun _ ↦ by rw [hG_half]; norm_num)
    (fun _ ↦ by rw [hg_half]; exact zero_lt_one)]
  intro heq
  have hsub := mobxiiSampleLogLikExpanded_sub_paperPrinted
    (cdf (TauCeti.Probability.kumaraswamyMeasure 1 1))
    (TauCeti.Probability.kumaraswamyPDFReal 1 1) 1 1 (fun _ : Fin 1 ↦ 1 / 2)
  rw [heq, sub_self] at hsub
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hG_half, hg_half,
    Real.log_one, zero_sub, one_mul, Real.rpow_one] at hsub
  have hval : 1 + 2 * (1 / 2 : ℝ) / (2 - (1 / 2 : ℝ) * (1 + (1 / 2 : ℝ))) = 9 / 5 := by
    norm_num
  rw [hval] at hsub
  have hlog_pos : 0 < Real.log (9 / 5 : ℝ) := Real.log_pos (by norm_num)
  linarith

end Papers.arxiv_2510_17567

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asena Çetinkaya and Şahsene Altınkaya,
   "Briot-Bouquet differential subordinations of analytic functions involving the Mittag-Leffler
   function defined in Cardioid domain", arXiv:2510.23560 (v1), https://arxiv.org/abs/2510.23560.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2510_23560.Operators
public import PaperLib.Analysis.UnivalentFunctions.HallenbeckRuscheweyh
public import PaperLib.Analysis.UnivalentFunctions.BriotBouquetExt

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Polynomial Truncation Helpers and Literal Theorem 3.1 Counterexample

Provides polynomial truncation approximation lemmas for starlike cardioid maps on
`Metric.ball (0 : ℂ) 1` and proves the genuine-carrier counterexample to the literal hypothesis of
Theorem 3.1 of Asena Çetinkaya and Şahsene Altınkaya, *"Briot-Bouquet differential subordinations
of analytic functions involving the Mittag-Leffler function defined in Cardioid domain"*
(`arXiv:2510.23560v1`), using only standard Lean axioms.

## Main declarations

- `taylor_truncation_of_differentiableOn_ball`: Taylor polynomial truncation preserving
  cardioid-starlikeness on the unit disc.
- `theorem_3_1_literal_counterexample`: refutes the literal hypothesis of Theorem 3.1
  ($f \in \mathcal{S}^\gamma_{\alpha,\beta}(h_c)$ instead of
  $\mathcal{S}^{\gamma+1}_{\alpha,\beta}(h_c)$) for every real $\alpha, \beta > 0$ and
  $\gamma \ge 1$.

## Source correspondence

In `arXiv:2510.23560v1`:
- Theorem 3.1 (`\label{thm1}`, literal hypothesis): `theorem_3_1_literal_counterexample`.
-/

public section

namespace Papers.arxiv_2510_23560

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### Part 1: Elementary exponential bounds and polynomial truncation -/

section PolynomialApproximation

private lemma cont_exp_neg : Continuous (fun s : ℝ ↦ Real.exp (-s)) :=
  Real.continuous_exp.comp continuous_neg

private lemma cont_exp_neg_div (c : ℝ) : Continuous (fun s : ℝ ↦ Real.exp (-s / c)) :=
  Real.continuous_exp.comp (continuous_neg.div_const c)

lemma norm_exp_sub_one_le (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * w)) (w * Complex.exp ((t : ℂ) * w)) t :=
    fun t _ ↦ by simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).cexp
  have hcont : Continuous (fun t : ℝ ↦ w * Complex.exp ((t : ℂ) * w)) :=
    continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  rw [show Complex.exp w - 1 = ∫ t in (0 : ℝ)..1, w * Complex.exp ((t : ℂ) * w) by
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable 0 1)).symm]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖w‖ * Real.exp ‖w‖)
    fun t ht ↦ ?_).trans (by simp)
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [norm_mul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm w) ht.1.le).trans
      (by simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w))) (norm_nonneg w)

lemma norm_exp_sub_one_sub_le (w : ℂ) :
    ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * Real.exp ‖w‖ := by
  let F : ℝ → ℂ := fun t ↦ (1 + ((1 - t : ℝ) : ℂ) * w) * Complex.exp ((t : ℂ) * w)
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((((1 - t : ℝ) : ℂ) * w ^ 2) * Complex.exp ((t : ℂ) * w)) t := fun t _ ↦ by
    have he : HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * w))
        (w * Complex.exp ((t : ℂ) * w)) t :=
      by simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).cexp
    have hl : HasDerivAt (fun s : ℝ ↦ 1 + ((1 - s : ℝ) : ℂ) * w) (-w) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1 : ℝ) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      simpa using (h1.ofReal_comp.mul_const w).const_add (1 : ℂ)
    exact (hl.fun_mul he).congr_deriv (by ring)
  have hcont : Continuous (fun t : ℝ ↦ (((1 - t : ℝ) : ℂ) * w ^ 2) * Complex.exp ((t : ℂ) * w)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  rw [show Complex.exp w - 1 - w = F 1 - F 0 by simp [F]; ring,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖w‖ ^ 2 * Real.exp ‖w‖)
    fun t ht ↦ ?_).trans (by simp)
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), norm_pow,
    Complex.norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  have he : Real.exp (t * w.re) ≤ Real.exp ‖w‖ := Real.exp_le_exp.mpr <|
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm w) ht.1.le).trans
      (by simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w))
  have h1t : (1 - t) * ‖w‖ ^ 2 ≤ 1 * ‖w‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [ht.1]) (sq_nonneg _)
  exact (mul_le_mul h1t he (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

lemma mem_cardioidExterior_of_re_lt_one_third_of_im_eq_zero {w : ℂ}
    (hre : w.re < 1 / 3) (him : w.im = 0) :
    4 * (‖3 * w - 1‖ + 3 * w.re - 1) < ‖3 * w - 1‖ ^ 2 := by
  have hnorm : ‖3 * w - 1‖ = 1 - 3 * w.re := by
    rw [show 3 * w - 1 = (((3 * w.re - 1 : ℝ) : ℂ)) by apply Complex.ext <;> simp [him],
      norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
  rw [hnorm]; nlinarith

lemma dslope_poly_sum_eq (a : ℕ → ℂ) (N : ℕ) :
    dslope (fun z : ℂ ↦ ∑ n ∈ Finset.range N, a n * z ^ (n + 1)) 0 =
      fun z : ℂ ↦ ∑ n ∈ Finset.range N, a n * z ^ n := by
  ext z; by_cases hz : z = 0
  · subst hz; rw [dslope_same]
    have hd : HasDerivAt (fun w : ℂ ↦ ∑ n ∈ Finset.range N, a n * w ^ (n + 1))
        (∑ n ∈ Finset.range N, a n * ((n + 1 : ℕ) * (0 : ℂ) ^ n)) 0 :=
      HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_pow (n + 1) (0 : ℂ)).const_mul (a n)
    rw [hd.deriv]; exact Finset.sum_congr rfl fun n _ ↦ by cases n <;> simp
  · rw [dslope_of_ne _ hz, slope_def_field, sub_zero]
    simp only [zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, sub_zero,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [pow_succ, mul_div_assoc, mul_div_cancel_right₀ _ hz]

lemma tendsto_tail_tsum_zero {u : ℕ → ℝ} (hu : Summable u) :
    Tendsto (fun N : ℕ ↦ ∑' k : ℕ, u (k + N)) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, u k) - ∑ k ∈ Finset.range N, u k) atTop (𝓝 0) := by
    simpa [sub_self] using
      (tendsto_const_nhds (x := (∑' k : ℕ, u k))).sub hu.hasSum.tendsto_sum_nat
  exact h.congr fun N ↦ by linarith [hu.sum_add_tsum_nat_add N]

lemma taylor_truncation_of_differentiableOn_ball {q : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hq : DifferentiableOn ℂ q (Metric.ball 0 R)) (hq0 : q 0 = 1)
    (hq_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, q z ≠ 0)
    (himg : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      1 + z * deriv q z / q z ∈ cardioidMap '' Metric.ball (0 : ℂ) 1) :
    let a : ℕ → ℂ := fun n ↦ taylorCoeffZero (fun w ↦ q ((R : ℂ) * w)) n / (R : ℂ) ^ n
    let P : ℕ → ℂ → ℂ := fun N z ↦ ∑ n ∈ Finset.range N, a n * z ^ (n + 1)
    a 0 = 1 ∧ Summable (fun n : ℕ ↦ ‖a n‖) ∧
      (∀ N : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        ‖dslope (P N) 0 z - q z‖ ≤ ∑' k : ℕ, ‖a (k + N)‖) ∧
      (∀ N : ℕ, 2 ≤ N → deriv (logDerivNormalized (P N)) 0 = deriv q 0) ∧
      (∀ᶠ N : ℕ in atTop, IsCardioidStarlike (P N)) := by
  intro a P
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hR_ne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR_pos.ne'
  let qR : ℂ → ℂ := fun w ↦ q ((R : ℂ) * w)
  have hqR_diff : DifferentiableOn ℂ qR (Metric.ball 0 1) :=
    hq.comp (differentiableOn_id.const_mul (R : ℂ)) fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR_pos.le]
      nlinarith [mem_ball_zero_iff.mp hw]
  have ha0 : a 0 = 1 := by simp [a, taylorCoeffZero_zero, hq0]
  have hd_qR : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv qR w = (R : ℂ) * deriv q ((R : ℂ) * w) := by
    intro w hw
    have hwR : (R : ℂ) * w ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR_pos.le]
      nlinarith [mem_ball_zero_iff.mp hw]
    have hc := (hq.differentiableAt (isOpen_ball.mem_nhds hwR)).hasDerivAt.comp w
      (by simpa using (hasDerivAt_id' w).const_mul (R : ℂ))
    rw [show qR = q ∘ fun u : ℂ ↦ (R : ℂ) * u from rfl, hc.deriv, mul_comm]
  have ha1 : a 1 = deriv q 0 := by
    change taylorCoeffZero qR 1 / (R : ℂ) ^ 1 = deriv q 0
    rw [pow_one, taylorCoeffZero_one, hd_qR 0 (mem_ball_self one_pos), mul_zero,
      mul_div_cancel_left₀ _ hR_ne]
  set ρ : ℝ := (1 + R) / 2
  have hρ_gt : 1 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < R := by dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt
  have hsum_rho : Summable (fun n : ℕ ↦ ‖a n‖ * ρ ^ n) := by
    let r_nn : ℝ≥0 := ⟨ρ / R, div_nonneg hρ_pos.le hR_pos.le⟩
    have hr_lt : (r_nn : ℝ≥0∞) <
        (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero qR)).radius :=
      lt_of_lt_of_le (by exact_mod_cast ((div_lt_one hR_pos).mpr hρ_lt : (r_nn : ℝ) < 1))
        (hasFPowerSeriesOnBall_taylorCoeffZero hqR_diff).r_le
    refine ((FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero qR)).summable_norm_mul_pow
      hr_lt).congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, show (r_nn : ℝ) = ρ / R from rfl]
    simp only [a, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hR_pos.le, div_pow, qR]; ring
  have hsum_a : Summable (fun n : ℕ ↦ ‖a n‖) :=
    hsum_rho.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
      le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hρ_gt.le)
  have hsum_da : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖) := by
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) / ρ ^ n) atTop (𝓝 0) :=
      (tendsto_pow_const_div_const_pow_of_one_lt 1 hρ_gt).congr fun n ↦ by rw [pow_one]
    obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    refine (summable_nat_add_iff 1).mpr ((hsum_rho.mul_left (max M 0)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)) fun n ↦ ?_)
    have hnM : (n : ℝ) / ρ ^ n ≤ M := by
      have h1 := mem_closedBall_zero_iff.mp (hM ⟨n, rfl⟩)
      rwa [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg n) (pow_nonneg hρ_pos.le n))] at h1
    nlinarith [(div_le_iff₀ (pow_pos hρ_pos n)).mp (hnM.trans (le_max_left M 0)), norm_nonneg (a n)]
  have hdiv_mem : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z / (R : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hR_pos.le, div_lt_one hR_pos]
      exact (mem_closedBall_zero_iff.mp hz).trans_lt hR
  have hq_hasSum : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (q z) :=
    fun z hz ↦ by
      have hs := hasSum_taylorCoeffZero_mul_pow hqR_diff (hdiv_mem z hz)
      rw [show qR (z / (R : ℂ)) = q z by simp [qR, mul_div_cancel₀ _ hR_ne]] at hs
      exact hs.congr_fun fun n ↦ by simp only [a, div_pow]; ring
  have hdq_hasSum : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * a (n + 1) * z ^ n) (deriv q z) := fun z hz ↦ by
    have hs := (hasSum_taylorCoeffZero_mul_pow (hqR_diff.deriv isOpen_ball) (hdiv_mem z hz))
    rw [hd_qR _ (hdiv_mem z hz), mul_div_cancel₀ _ hR_ne] at hs
    have hs' := hs.div_const (R : ℂ); rw [mul_div_cancel_left₀ _ hR_ne] at hs'
    refine hs'.congr_fun fun n ↦ ?_
    have ht : taylorCoeffZero (deriv qR) n = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero qR (n + 1) := by
      rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
        Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
    rw [ht]; simp only [a, div_pow, pow_succ]; field_simp [hR_ne, pow_ne_zero n hR_ne]; ring
  let Q : ℕ → ℂ → ℂ := fun N z ↦ ∑ n ∈ Finset.range N, a n * z ^ n
  have hdslope_P : ∀ N : ℕ, dslope (P N) 0 = Q N := fun N ↦ dslope_poly_sum_eq a N
  have hQ_err : ∀ N : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖Q N z - q z‖ ≤ ∑' k : ℕ, ‖a (k + N)‖ := fun N z hz ↦ by
    have hs_z := (hq_hasSum z hz).summable
    have htail : q z - Q N z = ∑' k : ℕ, a (k + N) * z ^ (k + N) := by
      have h1 := hs_z.sum_add_tsum_nat_add N; rw [(hq_hasSum z hz).tsum_eq] at h1
      dsimp only [Q]; linear_combination h1.symm
    have hs_t := ((summable_nat_add_iff N).mpr hs_z).norm
    rw [norm_sub_rev, htail]
    refine (norm_tsum_le_tsum_norm hs_t).trans (hs_t.tsum_le_tsum (fun k ↦ ?_)
      ((summable_nat_add_iff N).mpr hsum_a))
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz))
  have hdQ_eq : ∀ N : ℕ, ∀ z : ℂ,
      deriv (Q (N + 1)) z = ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * a (n + 1) * z ^ n :=
    fun N z ↦ by
      have hd : HasDerivAt (Q (N + 1))
          (∑ n ∈ Finset.range (N + 1), a n * ((n : ℂ) * z ^ (n - 1))) z :=
        HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_pow n z).const_mul (a n)
      rw [hd.deriv, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
  have hdQ_err : ∀ N : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖deriv (Q (N + 1)) z - deriv q z‖ ≤ ∑' k : ℕ, ((k + N + 1 : ℕ) : ℝ) * ‖a (k + N + 1)‖ :=
    fun N z hz ↦ by
      have hs_z := (hdq_hasSum z hz).summable
      have htail : deriv q z - deriv (Q (N + 1)) z =
          ∑' k : ℕ, ((k + N + 1 : ℕ) : ℂ) * a (k + N + 1) * z ^ (k + N) := by
        have h1 := hs_z.sum_add_tsum_nat_add N
        rw [(hdq_hasSum z hz).tsum_eq, ← hdQ_eq N z] at h1; linear_combination h1.symm
      have hs_t := ((summable_nat_add_iff N).mpr hs_z).norm
      rw [norm_sub_rev, htail]
      refine (norm_tsum_le_tsum_norm hs_t).trans (hs_t.tsum_le_tsum (fun k ↦ ?_)
        ((summable_nat_add_iff N).mpr hsum_da))
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
        (pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz))
  have hderiv_log : ∀ N : ℕ, 2 ≤ N → deriv (logDerivNormalized (P N)) 0 = deriv q 0 := by
    intro N hN; obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hQ0 : Q (M + 1) 0 = 1 := by simp [Q, Finset.sum_range_succ', ha0]
    have hdQ0 : deriv (Q (M + 1)) 0 = deriv q 0 := by
      rw [hdQ_eq M 0, Finset.sum_eq_single 0]
      · simp [ha1]
      · intro n _ hn; simp [zero_pow hn]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    have hQ_d : Differentiable ℂ (Q (M + 1)) :=
      Differentiable.fun_sum fun n _ ↦ (differentiable_pow n).const_mul (a n)
    have hdQ_d : Differentiable ℂ (deriv (Q (M + 1))) := by
      rw [show deriv (Q (M + 1)) = fun z ↦
          ∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) * a (n + 1) * z ^ n from funext (hdQ_eq M)]
      exact Differentiable.fun_sum fun n _ ↦ (differentiable_pow n).const_mul _
    have hhd : HasDerivAt (fun w : ℂ ↦ 1 + w * (deriv (Q (M + 1)) w / Q (M + 1) w))
        (deriv (Q (M + 1)) 0 / Q (M + 1) 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).mul
        ((hdQ_d 0).div (hQ_d 0) (by rw [hQ0]; exact one_ne_zero)).hasDerivAt).const_add (1 : ℂ)
    rw [show logDerivNormalized (P (M + 1)) =
        fun w ↦ 1 + w * (deriv (Q (M + 1)) w / Q (M + 1) w) from funext fun w ↦ by
          rw [logDerivNormalized_def, hdslope_P (M + 1), mul_div_assoc], hhd.deriv, hdQ0, hQ0,
      div_one]
  have hev_cardioid : ∀ᶠ N : ℕ in atTop, IsCardioidStarlike (P N) := by
    have hcb : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R := fun w hw ↦
      mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt hR)
    have hq_c := (hq.mono hcb).continuousOn
    have hdq_c := ((hq.deriv isOpen_ball).mono hcb).continuousOn
    obtain ⟨z₀, hz₀, hz₀_min⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
      ⟨0, mem_closedBall_self zero_le_one⟩ hq_c.norm
    set δ : ℝ := ‖q z₀‖; have hδ_pos : 0 < δ := norm_pos_iff.mpr (hq_ne z₀ hz₀)
    obtain ⟨Mdq, hMdq⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      hdq_c.norm).bddAbove
    set B_dq : ℝ := max Mdq 0
    let ψ : ℂ → ℂ := fun z ↦ 1 + z * deriv q z / q z
    have hψ_c : ContinuousOn ψ (Metric.closedBall 0 1) :=
      continuousOn_const.add ((continuousOn_id.mul hdq_c).div hq_c hq_ne)
    let margin : ℂ → ℝ := fun w ↦ 4 * (‖3 * w - 1‖ + 3 * w.re - 1) - ‖3 * w - 1‖ ^ 2
    have hm_c : Continuous margin := by
      have hl : Continuous (fun w : ℂ ↦ 3 * w - 1) :=
        (continuous_const.mul continuous_id).sub continuous_const
      exact (continuous_const.mul ((hl.norm.add
        (continuous_const.mul continuous_re)).sub continuous_const)).sub (hl.norm.pow 2)
    obtain ⟨z₁, hz₁, hz₁_min⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
      ⟨0, mem_closedBall_self zero_le_one⟩ (hm_c.comp_continuousOn hψ_c)
    set η : ℝ := margin (ψ z₁)
    have hη_pos : 0 < η := sub_pos.mpr ((mem_image_cardioidMap_ball_iff (ψ z₁)).mp (himg z₁ hz₁))
    obtain ⟨Mψ, hMψ⟩ := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hψ_c.norm).bddAbove
    set Rψ : ℝ := max Mψ 0 + 1
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_closedBall (0 : ℂ) Rψ).uniformContinuousOn_of_continuous hm_c.continuousOn)
      (η / 2) (half_pos hη_pos)
    set ε : ℝ := min 1 ε₁; have hε_pos : 0 < ε := lt_min one_pos hε₁_pos
    set τ : ℝ := min (δ / 2) (ε * δ ^ 2 / (2 * (2 * δ + 2 * B_dq + 1)))
    have hτ_pos : 0 < τ := lt_min (half_pos hδ_pos)
      (div_pos (mul_pos hε_pos (sq_pos_of_pos hδ_pos)) (by linarith [le_max_right Mdq 0]))
    have ht2 : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ((k + (N - 1) + 1 : ℕ) : ℝ) * ‖a (k + (N - 1) + 1)‖)
        atTop (𝓝 0) :=
      (tendsto_tail_tsum_zero hsum_da).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩)
    filter_upwards [eventually_ge_atTop 2, (tendsto_tail_tsum_zero hsum_a).eventually
      (gt_mem_nhds hτ_pos), ht2.eventually (gt_mem_nhds hτ_pos)] with N hN htail1 htail2
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have htail2' : ∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) * ‖a (k + M + 1)‖ < τ := by simpa using htail2
    have hQ_ge : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, δ / 2 ≤ ‖Q (M + 1) z‖ := fun z hz ↦ by
      have htri := norm_sub_norm_le (q z) (Q (M + 1) z); rw [norm_sub_rev] at htri
      have hqz : δ ≤ ‖q z‖ := hz₀_min hz
      have hτ_le : τ ≤ δ / 2 := min_le_left _ _
      linarith [(hQ_err (M + 1) z hz).trans htail1.le]
    have hQ_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Q (M + 1) z ≠ 0 := fun z hz ↦
      norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ_pos) (hQ_ge z hz))
    have hP_norm : IsNormalizedAnalytic (P (M + 1)) := by
      rw [isNormalizedAnalytic_iff]
      refine ⟨(Differentiable.fun_sum fun n _ ↦
        (differentiable_pow (n + 1)).const_mul (a n)).differentiableOn, by simp [P], ?_⟩
      rw [← dslope_same (P (M + 1)) 0, hdslope_P (M + 1)]; simp [Q, Finset.sum_range_succ', ha0]
    rw [isCardioidStarlike_iff, isMaMindaStarlike_iff]
    refine ⟨hP_norm, fun z hz ↦ by rw [hdslope_P]; exact hQ_ne z (ball_subset_closedBall hz),
      isSubordinate_of_injOn (Complex.differentiableOn_logDerivNormalized isOpen_ball
        (mem_ball_self one_pos) hP_norm.differentiableOn
        (fun z hz ↦ by rw [hdslope_P]; exact hQ_ne z (ball_subset_closedBall hz)))
        differentiableOn_cardioidMap injOn_cardioidMap_ball (by simp) ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hzc := ball_subset_closedBall hz
    have hdiff_lt : ‖logDerivNormalized (P (M + 1)) z - ψ z‖ < ε := by
      rw [logDerivNormalized_def, hdslope_P (M + 1)]; dsimp only [ψ]
      have hqz := hq_ne z hzc; have hQz := hQ_ne z hzc
      rw [show (1 + z * deriv (Q (M + 1)) z / Q (M + 1) z) - (1 + z * deriv q z / q z) =
          z * ((deriv (Q (M + 1)) z - deriv q z) * q z -
            deriv q z * (Q (M + 1) z - q z)) / (Q (M + 1) z * q z) by field_simp [hqz, hQz]; ring,
        norm_div, norm_mul, norm_mul,
        div_lt_iff₀
          (mul_pos (lt_of_lt_of_le (half_pos hδ_pos) (hQ_ge z hzc)) (norm_pos_iff.mpr hqz))]
      have hB_nn : 0 ≤ B_dq := le_max_right Mdq 0
      have hnum : ‖(deriv (Q (M + 1)) z - deriv q z) * q z -
            deriv q z * (Q (M + 1) z - q z)‖ ≤ τ * ‖q z‖ + B_dq * τ :=
        (norm_sub_le _ _).trans <| by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_right ((hdQ_err M z hzc).trans htail2'.le)
            (norm_nonneg _)) (mul_le_mul ((hMdq ⟨z, hzc, rfl⟩).trans (le_max_left _ _))
            ((hQ_err (M + 1) z hzc).trans htail1.le) (norm_nonneg _) hB_nn)
      have hτ_mul : τ * (2 * δ + 2 * B_dq + 1) ≤ ε * δ ^ 2 / 2 := by
        have hτ_le2 : τ ≤ ε * δ ^ 2 / (2 * (2 * δ + 2 * B_dq + 1)) := min_le_right _ _
        linarith [(le_div_iff₀ (by linarith : 0 < 2 * (2 * δ + 2 * B_dq + 1))).mp hτ_le2]
      have hq_ge : δ ≤ ‖q z‖ := hz₀_min hzc
      have h2 : τ * ‖q z‖ + B_dq * τ < ε * (δ / 2) * ‖q z‖ := by
        have hsum_le : τ * (δ + B_dq) < ε * δ ^ 2 / 2 := by nlinarith [hτ_mul, hτ_pos]
        have h4 : (τ * ‖q z‖ + B_dq * τ) * δ ≤ τ * (δ + B_dq) * ‖q z‖ := by
          linarith [mul_le_mul_of_nonneg_left hq_ge (mul_nonneg hB_nn hτ_pos.le)]
        exact lt_of_mul_lt_mul_right
          (h4.trans_lt (by
            linarith [mul_lt_mul_of_pos_right hsum_le (lt_of_lt_of_le hδ_pos hq_ge)]))
          hδ_pos.le
      have h3 : ε * (δ / 2) * ‖q z‖ ≤ ε * (‖Q (M + 1) z‖ * ‖q z‖) := by
        linarith [mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hQ_ge z hzc) (norm_nonneg (q z))) hε_pos.le]
      have h1 := (mul_le_mul_of_nonneg_left hnum (norm_nonneg z)).trans
        (mul_le_of_le_one_left (by positivity) (mem_closedBall_zero_iff.mp hzc))
      linarith
    have hψ_mem : ψ z ∈ Metric.closedBall (0 : ℂ) Rψ := by
      rw [mem_closedBall_zero_iff]; linarith [hMψ ⟨z, hzc, rfl⟩, le_max_left Mψ 0]
    have hlog_mem : logDerivNormalized (P (M + 1)) z ∈ Metric.closedBall (0 : ℂ) Rψ := by
      rw [mem_closedBall_zero_iff]
      have h1 := norm_add_le (logDerivNormalized (P (M + 1)) z - ψ z) (ψ z)
      rw [sub_add_cancel] at h1
      linarith [hdiff_lt, min_le_left (1 : ℝ) ε₁, hMψ ⟨z, hzc, rfl⟩, le_max_left Mψ 0]
    have hmdist := hε₁ _ hlog_mem _ hψ_mem
      (by rw [dist_eq_norm]; exact hdiff_lt.trans_le (min_le_right 1 ε₁))
    rw [Real.dist_eq, abs_lt] at hmdist
    have hmz : η ≤ margin (ψ z) := hz₁_min hzc
    have hm_pos : 0 < margin (logDerivNormalized (P (M + 1)) z) := by linarith [hmdist.1]
    exact (mem_image_cardioidMap_ball_iff _).mpr (sub_pos.mp hm_pos)
  exact ⟨ha0, hsum_a, fun N z hz ↦ by rw [hdslope_P N]; exact hQ_err N z hz, hderiv_log,
    hev_cardioid⟩

end PolynomialApproximation

/-! ### Part 2: Counterexample to the literal Theorem 3.1 hypothesis -/

section LiteralTheorem31

private lemma norm_deriv_zero_le_of_isSubordinate {φ q : ℂ → ℂ} (hq : DifferentiableAt ℂ q 0)
    (hsub : IsSubordinate φ q) : ‖deriv φ 0‖ ≤ ‖deriv q 0‖ := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hsub
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hderiv_eq := (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq
  have hq' : HasDerivAt q (deriv q 0) (ω 0) := by rw [hω.map_zero]; exact hq.hasDerivAt
  have hcomp := hq'.comp 0
    (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
  rw [hderiv_eq, hcomp.deriv, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (by simpa [dslope_same] using hω.norm_dslope_le_one h0)

lemma intervalIntegrable_cpow_sub_one_mul {r : ℝ} (hr : 0 < r) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ ((r : ℂ) - 1) * φ u) volume 0 1 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hφ.norm).bddAbove
  refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < r - 1)).mul_const M
    ).mono_fun' ?_ ?_
  · have h1 : AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ ((r : ℂ) - 1))
        (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
      rw [Set.uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hc : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ ((r : ℂ) - 1)) (Set.Ioo 0 1) :=
        fun u hu ↦ (Complex.continuousAt_ofReal_cpow_const u ((r : ℂ) - 1)
          (Or.inr hu.1.ne')).continuousWithinAt
      exact hc.aestronglyMeasurable isOpen_Ioo.measurableSet
    have h2 : AEStronglyMeasurable φ (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
      rw [Set.uIoc_of_le zero_le_one]
      exact (hφ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact h1.mul h2
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, sub_re, ofReal_re, one_re]
    exact mul_le_mul_of_nonneg_left (hM ⟨u, Ioc_subset_Icc_self hu, rfl⟩)
      (Real.rpow_nonneg hu.1.le _)

private lemma hasDerivAt_briotBouquetSolution_cardioid_zero {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (briotBouquetSolution 1 ((γ : ℂ) - 1) cardioidMap)
      ((4 * (γ : ℂ)) / (3 * ((γ : ℂ) + 1))) 0 := by
  have hγ_ne : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ.ne'
  have hγ1_ne : (γ : ℂ) + 1 ≠ 0 := fun h0 ↦ by
    have := congrArg re h0; simp only [add_re, ofReal_re, one_re, zero_re] at this; linarith
  have hdslope_card : dslope (fun w : ℂ ↦ cardioidMap w - 1) 0 = fun w ↦ 4 / 3 + 2 * w / 3 := by
    ext w; by_cases hw : w = 0
    · subst hw; rw [dslope_same]; simpa using ((hasDerivAt_cardioidMap 0).sub_const (1 : ℂ)).deriv
    · rw [dslope_of_ne _ hw, slope_def_field, cardioidMap_zero, sub_self, sub_zero, sub_zero,
        cardioidMap_apply]; field_simp [hw]; ring
  let wExp : ℝ → ℂ → ℂ := fun u z ↦
    -(4 / 3 : ℂ) * ((1 - u : ℝ) : ℂ) * z - (1 / 3 : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * z ^ 2
  have hdenom_eq : ∀ z : ℂ, briotBouquetDenom 1 ((γ : ℂ) - 1) cardioidMap z =
      ∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((γ : ℂ) - 1) * Complex.exp (wExp u z) := fun z ↦ by
    rw [briotBouquetDenom_apply, one_mul, show (1 : ℂ) + ((γ : ℂ) - 1) - 1 = (γ : ℂ) - 1 by ring]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_; congr 2; rw [hdslope_card]
    have hF : ∀ s ∈ Set.uIcc u (1 : ℝ),
        HasDerivAt (fun t : ℝ ↦ (4 / 3 : ℂ) * (t : ℂ) + (1 / 3 : ℂ) * z * (t : ℂ) ^ 2)
          (4 / 3 + 2 * ((s : ℂ) * z) / 3) s := fun s _ ↦
      (((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (4 / 3 : ℂ)).fun_add
        (((hasDerivAt_pow 2 (s : ℂ)).comp_ofReal).const_mul ((1 / 3 : ℂ) * z))).congr_deriv
        (by simp; ring)
    have hcont : Continuous (fun s : ℝ ↦ (4 / 3 : ℂ) + 2 * ((s : ℂ) * z) / 3) :=
      continuous_const.add
        ((continuous_const.mul (Complex.continuous_ofReal.mul continuous_const)).div_const _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable u 1)]
    dsimp only [wExp]; push_cast; ring
  have hint_pow : ∀ r : ℝ, 0 < r → (∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((r : ℂ) - 1)) = ((r : ℂ))⁻¹ :=
    fun r hr ↦ by
      rw [integral_cpow (Or.inl (by simp only [sub_re, ofReal_re, one_re]; linarith)),
        ofReal_one, one_cpow, ofReal_zero,
        Complex.zero_cpow (by simpa using ofReal_ne_zero.mpr hr.ne'), sub_zero, sub_add_cancel,
        one_div]
  set D' : ℂ := -(4 / 3 : ℂ) / ((γ : ℂ) * ((γ : ℂ) + 1))
  have hint_lin : ∫ u in (0 : ℝ)..1,
      (u : ℂ) ^ ((γ : ℂ) - 1) * (-(4 / 3 : ℂ) * ((1 - u : ℝ) : ℂ)) = D' := by
    have h1 := intervalIntegral.intervalIntegrable_cpow' (r := (γ : ℂ) - 1) (a := 0) (b := 1)
      (by simp only [sub_re, ofReal_re, one_re]; linarith)
    have h2 := intervalIntegral.intervalIntegrable_cpow' (r := (γ : ℂ)) (a := 0) (b := 1)
      (by simp only [ofReal_re]; linarith)
    have hcongr : (∫ u in (0 : ℝ)..1,
        (u : ℂ) ^ ((γ : ℂ) - 1) * (-(4 / 3 : ℂ) * ((1 - u : ℝ) : ℂ))) =
        -(4 / 3 : ℂ) * ∫ u in (0 : ℝ)..1, ((u : ℂ) ^ ((γ : ℂ) - 1) - (u : ℂ) ^ (γ : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hpow : (u : ℂ) ^ ((γ : ℂ) - 1) * (u : ℂ) = (u : ℂ) ^ (γ : ℂ) := by
        conv_rhs => rw [show (γ : ℂ) = ((γ : ℂ) - 1) + 1 by ring]
        rw [cpow_add _ _ (ofReal_ne_zero.mpr hu.1.ne'), cpow_one]
      push_cast; linear_combination (4 / 3 : ℂ) * hpow
    rw [hcongr, intervalIntegral.integral_sub h1 h2, hint_pow γ hγ,
      show (∫ u in (0 : ℝ)..1, (u : ℂ) ^ (γ : ℂ)) = ((γ : ℂ) + 1)⁻¹ by
        simpa using hint_pow (γ + 1) (by linarith)]
    dsimp only [D']; field_simp [hγ_ne, hγ1_ne]; ring
  have hD_deriv : HasDerivAt (briotBouquetDenom 1 ((γ : ℂ) - 1) cardioidMap) D' 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hC_pos : 0 < (4 * Real.exp 1 + 1 / 3) / γ := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
      (lt_min (show (0 : ℝ) < 1 / 2 by norm_num) (div_pos hc hC_pos))] with z hz
    rw [mem_ball_zero_iff] at hz
    have hz_half : ‖z‖ < 1 / 2 := lt_of_lt_of_le hz (min_le_left _ _)
    have hz_c : ‖z‖ < c / ((4 * Real.exp 1 + 1 / 3) / γ) := lt_of_lt_of_le hz (min_le_right _ _)
    rw [zero_add, smul_eq_mul, hdenom_eq z, hdenom_eq 0,
      show (∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((γ : ℂ) - 1) * Complex.exp (wExp u 0)) =
        ∫ u in (0 : ℝ)..1, (u : ℂ) ^ ((γ : ℂ) - 1) from
        intervalIntegral.integral_congr fun _ _ ↦ by simp [wExp],
      show z * D' = ∫ u in (0 : ℝ)..1,
        (u : ℂ) ^ ((γ : ℂ) - 1) * (-(4 / 3 : ℂ) * ((1 - u : ℝ) : ℂ) * z) by
        rw [← hint_lin, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
    have hI1 := intervalIntegrable_cpow_sub_one_mul hγ (φ := fun u ↦ Complex.exp (wExp u z))
      (Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))).mul
        continuous_const).sub ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_pow 2)))).mul continuous_const))).continuousOn
    have hI2 := intervalIntegral.intervalIntegrable_cpow' (r := (γ : ℂ) - 1) (a := 0) (b := 1)
      (by simp only [sub_re, ofReal_re, one_re]; linarith)
    have hI3 := intervalIntegrable_cpow_sub_one_mul hγ
      (φ := fun u ↦ -(4 / 3 : ℂ) * ((1 - u : ℝ) : ℂ) * z)
      (((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id))).mul continuous_const)).continuousOn
    rw [← intervalIntegral.integral_sub hI1 hI2, ← intervalIntegral.integral_sub (hI1.sub hI2) hI3]
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one (f := fun u : ℝ ↦
        (u : ℂ) ^ ((γ : ℂ) - 1) * Complex.exp (wExp u z) - (u : ℂ) ^ ((γ : ℂ) - 1) -
          (u : ℂ) ^ ((γ : ℂ) - 1) * (-(4 / 3 : ℂ) * ((1 - u : ℝ) : ℂ) * z))
      (g := fun u : ℝ ↦ ((4 * Real.exp 1 + 1 / 3) * ‖z‖ ^ 2) * u ^ (γ - 1))
      (ae_of_all _ fun u hu ↦ ?_)
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < γ - 1)).const_mul _)
    · rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < γ - 1)),
        Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, sub_add_cancel] at hnorm_le
      have h1 := ((lt_div_iff₀' hC_pos).mp hz_c).le
      have h2 : ((4 * Real.exp 1 + 1 / 3) * ‖z‖ ^ 2) * (1 / γ) =
          ((4 * Real.exp 1 + 1 / 3) / γ * ‖z‖) * ‖z‖ := by ring
      rw [h2] at hnorm_le; nlinarith [norm_nonneg z]
    · have hfac : (u : ℂ) ^ ((γ : ℂ) - 1) * Complex.exp (wExp u z) - (u : ℂ) ^ ((γ : ℂ) - 1) -
          (u : ℂ) ^ ((γ : ℂ) - 1) * (-(4 / 3 : ℂ) * ((1 - u : ℝ) : ℂ) * z) =
          (u : ℂ) ^ ((γ : ℂ) - 1) * ((Complex.exp (wExp u z) - 1 - wExp u z) -
            (1 / 3 : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * z ^ 2) := by dsimp only [wExp]; ring
      rw [hfac, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, sub_re, ofReal_re, one_re]
      have hquad : ‖(1 / 3 : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * z ^ 2‖ ≤ (1 / 3 : ℝ) * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by nlinarith [hu.1, hu.2]),
          norm_pow, show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num]
        nlinarith [sq_nonneg ‖z‖, sq_nonneg u]
      have hw_le : ‖wExp u z‖ ≤ 2 * ‖z‖ := by
        have h1 : ‖-(4 / 3 : ℂ) * ((1 - u : ℝ) : ℂ) * z‖ ≤ (4 / 3 : ℝ) * ‖z‖ := by
          rw [norm_mul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg (by linarith [hu.2]),
            show ‖(4 / 3 : ℂ)‖ = (4 / 3 : ℝ) by norm_num]; nlinarith [norm_nonneg z, hu.1]
        have := norm_sub_le (-(4 / 3 : ℂ) * ((1 - u : ℝ) : ℂ) * z)
          ((1 / 3 : ℂ) * ((1 - u ^ 2 : ℝ) : ℂ) * z ^ 2)
        dsimp only [wExp]; nlinarith [norm_nonneg z]
      have hexp_err : ‖Complex.exp (wExp u z) - 1 - wExp u z‖ ≤ 4 * Real.exp 1 * ‖z‖ ^ 2 :=
        (norm_exp_sub_one_sub_le _).trans <|
          (mul_le_mul (show ‖wExp u z‖ ^ 2 ≤ 4 * ‖z‖ ^ 2 by nlinarith [norm_nonneg (wExp u z)])
            (Real.exp_le_exp.mpr (show ‖wExp u z‖ ≤ 1 by linarith))
            (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith))
        (Real.rpow_nonneg hu.1.le _)
  have hD0 : briotBouquetDenom 1 ((γ : ℂ) - 1) cardioidMap 0 = (γ : ℂ)⁻¹ := by
    rw [briotBouquetDenom_zero (by rw [add_sub_cancel]; simpa using hγ) cardioidMap, add_sub_cancel,
      one_div]
  have hq_deriv := (hD_deriv.fun_inv (by rw [hD0]; exact inv_ne_zero hγ_ne)).sub_const
    (((γ : ℂ) - 1) / (1 : ℂ))
  rw [show (fun z ↦ (briotBouquetDenom 1 ((γ : ℂ) - 1) cardioidMap z)⁻¹ - ((γ : ℂ) - 1) / 1) =
      briotBouquetSolution 1 ((γ : ℂ) - 1) cardioidMap from (briotBouquetSolution_def _ _ _).symm]
    at hq_deriv
  refine hq_deriv.congr_deriv ?_; rw [hD0]; dsimp only [D']; field_simp [hγ_ne, hγ1_ne]

/-- **Counterexample to the literal Theorem 3.1 hypothesis** (`arXiv:2510.23560v1`, `\label{thm1}`):
for every real `α, β > 0` and `1 ≤ γ`, there exists `f ∈ S^γ_{α,β}(h_c)` (the literal hypothesis
written in Theorem 3.1 instead of `S^{γ+1}_{α,β}(h_c)`) such that `mittagLefflerOp α β γ f` is
nonvanishing on `Metric.ball 0 1 \ {0}` and `Re(4z/3 + 2z^2/3 + γ) > 0` on `Metric.ball 0 1`, yet
`logDerivNormalized (mittagLefflerOp α β γ f)` is not subordinate to
`briotBouquetSolution 1 (γ - 1) cardioidMap`. -/
theorem theorem_3_1_literal_counterexample {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 1 ≤ γ) :
    ∃ f : ℂ → ℂ,
      IsCardioidMittagLefflerStarlike (α : ℂ) (β : ℂ) (γ : ℂ) f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (4 * z / 3 + 2 * z ^ 2 / 3 + (γ : ℂ)).re) ∧
      ¬ IsSubordinate (logDerivNormalized (mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f))
          (briotBouquetSolution 1 ((γ : ℂ) - 1) cardioidMap) := by
  have hγ_pos : 0 < γ := by linarith
  set r : ℝ := (2 * γ + 1) / (2 * γ + 2)
  have hr_pos : 0 < r := div_pos (by linarith) (by linarith)
  have hr_lt : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let q : ℂ → ℂ := fun z ↦
    Complex.exp ((4 / 3 : ℂ) * (r : ℂ) * z + (1 / 3 : ℂ) * (r : ℂ) ^ 2 * z ^ 2)
  have hq_deriv : ∀ z : ℂ,
      HasDerivAt q (((4 / 3 : ℂ) * (r : ℂ) + (2 / 3 : ℂ) * (r : ℂ) ^ 2 * z) * q z) z := fun z ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ (4 / 3 : ℂ) * (r : ℂ) * w) ((4 / 3 : ℂ) * (r : ℂ)) z := by
      simpa using (hasDerivAt_id' z).const_mul ((4 / 3 : ℂ) * (r : ℂ))
    have h2 : HasDerivAt (fun w : ℂ ↦ (1 / 3 : ℂ) * (r : ℂ) ^ 2 * w ^ 2)
        ((2 / 3 : ℂ) * (r : ℂ) ^ 2 * z) z :=
      ((hasDerivAt_pow 2 z).const_mul ((1 / 3 : ℂ) * (r : ℂ) ^ 2)).congr_deriv (by push_cast; ring)
    exact ((h1.fun_add h2).cexp).congr_deriv (by dsimp only [q]; ring)
  have himg : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      1 + z * deriv q z / q z ∈ cardioidMap '' Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    refine ⟨(r : ℂ) * z, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr_pos.le]
      exact (mul_le_of_le_one_right hr_pos.le (mem_closedBall_zero_iff.mp hz)).trans_lt hr_lt
    · rw [(hq_deriv z).deriv, cardioidMap_apply]
      have hne := Complex.exp_ne_zero
        ((4 / 3 : ℂ) * (r : ℂ) * z + (1 / 3 : ℂ) * (r : ℂ) ^ 2 * z ^ 2)
      dsimp only [q]; field_simp [hne]; ring
  obtain ⟨ha0, -, -, hderiv_P, hev_star⟩ := taylor_truncation_of_differentiableOn_ball (R := 2)
    (by norm_num) (fun z _ ↦ (hq_deriv z).differentiableAt.differentiableWithinAt)
    (by simp [q]) (fun _ _ ↦ Complex.exp_ne_zero _) himg
  obtain ⟨N, hN2, hP_star⟩ := (eventually_ge_atTop 2 |>.and hev_star).exists
  set a : ℕ → ℂ := fun n ↦ taylorCoeffZero (fun w ↦ q (((2 : ℝ) : ℂ) * w)) n / ((2 : ℝ) : ℂ) ^ n
  let P : ℂ → ℂ := fun z ↦ ∑ n ∈ Finset.range N, a n * z ^ (n + 1)
  obtain ⟨f, hf_norm, hf_eq⟩ := exists_poly_mittagLefflerOp_eq (α := (α : ℂ)) (β := (β : ℂ))
    (γ := (γ : ℂ)) (by simpa using hα) (by simpa using hβ) (by simpa using hγ_pos)
    (le_trans (by norm_num) hN2) a ha0
  have hml_eq : mittagLefflerOp (α : ℂ) (β : ℂ) (γ : ℂ) f = P := funext hf_eq
  have hml_star : IsCardioidMittagLefflerStarlike (α : ℂ) (β : ℂ) (γ : ℂ) f := by
    rw [isCardioidMittagLefflerStarlike_iff_isCardioidStarlike
      (by simpa using hα) (by simpa using hβ) (γ : ℂ), hml_eq]
    exact ⟨hf_norm, hP_star⟩
  refine ⟨f, hml_star, fun z hz hz0 ↦ (forall_dslope_ne_zero_iff
      (isNormalizedAnalytic_mittagLefflerOp
        (by simpa using hα) (by simpa using hβ) (γ : ℂ) hf_norm)).mp
      (isCardioidMittagLefflerStarlike_iff.mp hml_star).2.1 z hz hz0,
    fun z hz ↦ by
      rw [show 4 * z / 3 + 2 * z ^ 2 / 3 + (γ : ℂ) = cardioidMap z + ((γ : ℂ) - 1) by
        rw [cardioidMap_apply]; ring, add_re, sub_re, ofReal_re, one_re]
      linarith [re_cardioidMap_pos hz],
    fun hsub ↦ ?_⟩
  have hq_sol := hasDerivAt_briotBouquetSolution_cardioid_zero hγ_pos
  have hle := norm_deriv_zero_le_of_isSubordinate hq_sol.differentiableAt hsub
  rw [hml_eq, show deriv (logDerivNormalized P) 0 = deriv q 0 from hderiv_P N hN2,
    (hq_deriv 0).deriv, show q 0 = 1 by simp [q], mul_zero, add_zero, mul_one, hq_sol.deriv,
    show (4 / 3 : ℂ) * (r : ℂ) = ((4 * r / 3 : ℝ) : ℂ) by push_cast; ring,
    show (4 * (γ : ℂ)) / (3 * ((γ : ℂ) + 1)) = ((4 * γ / (3 * (γ + 1)) : ℝ) : ℂ) by
      push_cast; ring,
    norm_real, norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hle
  have hlt : 4 * γ / (3 * (γ + 1)) < 4 * r / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    have h1 : 4 * r * (3 * (γ + 1)) = 6 * (2 * γ + 1) := by
      dsimp only [r]; field_simp [show (2 * γ + 2 : ℝ) ≠ 0 by linarith]; ring
    linarith
  linarith

end LiteralTheorem31


end Papers.arxiv_2510_23560

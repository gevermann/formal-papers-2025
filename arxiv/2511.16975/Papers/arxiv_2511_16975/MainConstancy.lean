module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartosh Singh Bal, "Constancy of an
   Infinite Cyclotomic Product via Ramanujan Sums", arXiv:2511.16975 (v2),
   https://arxiv.org/abs/2511.16975v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.MoebiusReciprocal
public import Papers.arxiv_2511_16975.CyclotomicLogSeries

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Constancy of the Infinite Cyclotomic Product (Theorem 1.1 & Remark 2.1)

Formalization of Theorem 1.1 and Remark 2.1 of Hartosh Singh Bal,
*"Constancy of an Infinite Cyclotomic Product via Ramanujan Sums"* (`arXiv:2511.16975v2`):
- Finite-sum / infinite-series interchange for $P_N(z)$ and unconditional uniform convergence
  $P_N(z) \to 1$ on closed subdisks $|z| \le r$ ($r < 1$), giving $P(z) = 1$ and $z P'(z)/P(z) = 0$;
- Unconditional converse via Fourier extraction on $|z| = 1/3$, equating $P_N(z) \to 1$
  (pointwise or uniformly on subdisks) with `ArithmeticFunction.MoebiusReciprocalSumZero`;
- Remark 2.1 unit-circle singularities, blow-up $\|P_N(z)\| \to \infty$ at primitive roots,
  density of primitive roots on $|z| = 1$, and interior non-vanishing.

## Source correspondence

- `arxivupdate__1_.tex` (`arXiv:2511.16975v2`):
  - Section 1 (`\label{thm:main}`, lines 84–90) and Section 2 (proof of Theorem 1.1 and
    Remark 2.1, lines 116–230).
-/

open Filter Topology

namespace Papers.arxiv_2511_16975

public section

/-! ### Finite-sum / infinite-series interchange on the open unit disk -/

private noncomputable def seriesTerm (N m : ℕ) (z : ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N,
    (ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / (n : ℂ)) *
    (z ^ (m + 1) / ((m + 1 : ℕ) : ℂ))

private lemma card_divisors_le_self_of_pos {m : ℕ} (hm : 1 ≤ m) : m.divisors.card ≤ m := by
  have hsub : m.divisors ⊆ Finset.Icc 1 m := fun d hd ↦ by
    rw [Nat.mem_divisors] at hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd.1 (by omega), Nat.le_of_dvd (by omega) hd.1⟩
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma abs_sum_ramanujanSum_div_le (N m : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.ramanujanSum (m + 1) n : ℝ) / (n : ℝ)| ≤
      2 * ((m + 1 : ℕ) : ℝ) := by
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  calc |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.ramanujanSum (m + 1) n : ℝ) / (n : ℝ)|
      ≤ 2 * ((m + 1).divisors.card : ℝ) :=
        ArithmeticFunction.abs_sum_Icc_ramanujanSum_div_le hm1 N
    _ ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
        gcongr; exact Nat.cast_le.mpr (card_divisors_le_self_of_pos hm1)

private lemma norm_seriesTerm_eq (N m : ℕ) (z : ℂ) :
    ‖seriesTerm N m z‖ =
      |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.ramanujanSum (m + 1) n : ℝ) / (n : ℝ)| *
        (‖z‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
  have hcast :
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / (n : ℂ)) =
        ((∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.ramanujanSum (m + 1) n : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [seriesTerm, norm_mul, hcast, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow,
    Complex.norm_natCast]

private lemma norm_seriesTerm_le (z : ℂ) (N m : ℕ) :
    ‖seriesTerm N m z‖ ≤ 2 * ‖z‖ ^ (m + 1) := by
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  rw [norm_seriesTerm_eq]
  calc |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.ramanujanSum (m + 1) n : ℝ) / (n : ℝ)| *
        (‖z‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ))
      ≤ (2 * ((m + 1 : ℕ) : ℝ)) * (‖z‖ ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (abs_sum_ramanujanSum_div_le N m) (by positivity)
    _ = 2 * ‖z‖ ^ (m + 1) := by field_simp [hm1_pos.ne']

private lemma norm_seriesTerm_le_of_norm_le {z : ℂ} {r : ℝ} (hzr : ‖z‖ ≤ r) (N m : ℕ) :
    ‖seriesTerm N m z‖ ≤ 2 * r ^ (m + 1) :=
  (norm_seriesTerm_le z N m).trans (by gcongr)

private lemma norm_seriesTerm_le_abs_of_norm_le_one {z : ℂ} (hz1 : ‖z‖ ≤ 1) (N m : ℕ) :
    ‖seriesTerm N m z‖ ≤
      |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.ramanujanSum (m + 1) n : ℝ) / (n : ℝ)| := by
  rw [norm_seriesTerm_eq]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (div_le_one_of_le₀ ((pow_le_one₀ (norm_nonneg z) hz1).trans
      (Nat.one_le_cast.mpr (Nat.succ_pos m))) (by positivity))

private lemma summable_two_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ ↦ 2 * r ^ (m + 1)) :=
  ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr1)).mul_left 2

private lemma summable_seriesTerm (N : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun m : ℕ ↦ seriesTerm N m z) :=
  Summable.of_norm_bounded (summable_two_mul_pow (norm_nonneg z) hz) (norm_seriesTerm_le z N)

private lemma sum_range_add_tsum_nat_add {E : Type*} [NormedAddCommGroup E]
    (f : ℕ → E) (hf : Summable f) (M : ℕ) :
    (∑ m ∈ Finset.range M, f m) + ∑' m : ℕ, f (m + M) = ∑' m : ℕ, f m := by
  induction M with
  | zero => simp
  | succ M ih =>
    have htail : Summable (fun m : ℕ ↦ f (m + M)) := (summable_nat_add_iff M).mpr hf
    have h0 : f M + ∑' m : ℕ, f (m + (M + 1)) = ∑' m : ℕ, f (m + M) := by
      simpa only [zero_add, add_assoc, add_comm 1 M] using htail.tsum_eq_zero_add.symm
    rw [Finset.sum_range_succ, add_assoc, h0, ih]

private lemma sum_tsum_eq_tsum_sum {ι α E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Summable (f i)) :
    (∑ i ∈ s, ∑' a, f i a) = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj),
      ← (hf i (Finset.mem_insert_self i s)).tsum_add
        (summable_sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
    exact tsum_congr fun a ↦ (Finset.sum_insert hi (f := fun j ↦ f j a)).symm

/-- Interchange of finite product index `1 ≤ n ≤ N` and Taylor series index `m ≥ 1` on `‖z‖ < 1`:
`P_N(z) = exp(∑_{m ≥ 1} (∑_{n=1}^N c_n(m) / n) (z^m / m))`. -/
theorem cyclotomicPartialProduct_eq_exp_tsum {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    cyclotomicPartialProduct N z =
      Complex.exp (∑' m : ℕ,
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / (n : ℂ)) *
          (z ^ (m + 1) / ((m + 1 : ℕ) : ℂ))) := by
  rw [cyclotomicPartialProduct_eq_exp hN hz]
  congr 1
  let f : ℕ → ℕ → ℂ := fun n m ↦
    ((ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / (n : ℂ)) *
      (z ^ (m + 1) / ((m + 1 : ℕ) : ℂ))
  have hf_summ : ∀ n ∈ Finset.Icc 1 N, Summable (f n) := fun n hn ↦
    ((summable_ramanujanSum_div_mul_pow
      (Finset.mem_Icc.mp hn).1 hz).mul_left (1 / (n : ℂ))).congr fun m ↦ by simp [f]; ring
  have hrew : (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℂ)) * ∑' m : ℕ,
        ((ArithmeticFunction.ramanujanSum (m + 1) n : ℂ) / ((m + 1 : ℕ) : ℂ)) * z ^ (m + 1)) =
      ∑ n ∈ Finset.Icc 1 N, ∑' m : ℕ, f n m :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by simp [f]; ring
  rw [hrew, sum_tsum_eq_tsum_sum (Finset.Icc 1 N) f hf_summ]
  exact tsum_congr fun m ↦ by simp [f, Finset.sum_mul]

/-! ### Theorem 1.1: Unconditional uniform convergence and constancy on `|z| < 1` -/

private lemma cyclotomicPartialProduct_zero {N : ℕ} (hN : 1 ≤ N) :
    cyclotomicPartialProduct N 0 = 1 := by
  rw [cyclotomicPartialProduct_eq_exp_tsum hN (by simp)]; simp

private lemma tendsto_tsum_tail_two_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun M : ℕ ↦ ∑' m : ℕ, 2 * r ^ (m + M + 1)) atTop (𝓝 0) := by
  have heq : (fun M : ℕ ↦ ∑' m : ℕ, 2 * r ^ (m + M + 1)) =
      fun M : ℕ ↦ (2 * r ^ (M + 1)) * (1 - r)⁻¹ := by
    ext M
    have hterm : (fun m : ℕ ↦ 2 * r ^ (m + M + 1)) = fun m : ℕ ↦ (2 * r ^ (M + 1)) * r ^ m := by
      ext m; ring
    rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  rw [heq]
  have hpow : Tendsto (fun M : ℕ ↦ r ^ (M + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1)
  simpa using (hpow.const_mul 2).mul_const (1 - r)⁻¹

private lemma tendsto_sum_range_abs_ramanujan (M : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range M,
      |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.ramanujanSum (m + 1) n : ℝ) / (n : ℝ)|)
      atTop (𝓝 0) := by
  induction M with
  | zero => simp
  | succ M ih =>
    simp only [Finset.sum_range_succ]
    simpa using ih.add
      (ArithmeticFunction.tendsto_sum_Icc_ramanujanSum_div_zero (Nat.succ_pos M)).abs

/-- **Uniform convergence on closed subdisks**: For every `r < 1`, the partial cyclotomic
products `P_N(z)` converge uniformly to `1` on `Metric.closedBall (0 : ℂ) r` as `N → ∞`. -/
theorem tendstoUniformlyOn_cyclotomicPartialProduct_one {r : ℝ} (hr : r < 1) :
    TendstoUniformlyOn (fun N : ℕ ↦ fun z : ℂ ↦ cyclotomicPartialProduct N z)
      (fun _ ↦ (1 : ℂ)) atTop (Metric.closedBall (0 : ℂ) r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases le_or_gt r 0 with hr0 | hr0
  · filter_upwards [eventually_ge_atTop 1] with N hN z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [norm_le_zero_iff.mp (hz.trans hr0), cyclotomicPartialProduct_zero hN, dist_self]
    exact hε
  · obtain ⟨δ, hδ_pos, hδ⟩ :=
      (Metric.continuousAt_iff.mp Complex.continuous_exp.continuousAt) ε hε
    rw [Complex.exp_zero] at hδ
    obtain ⟨M, hM⟩ := ((tendsto_tsum_tail_two_mul_pow hr0.le hr).eventually
      (gt_mem_nhds (half_pos hδ_pos))).exists
    have hfin_ev : ∀ᶠ N : ℕ in atTop,
        (∑ m ∈ Finset.range M,
          |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.ramanujanSum (m + 1) n : ℝ) / (n : ℝ)|) <
          δ / 2 :=
      (tendsto_sum_range_abs_ramanujan M).eventually (gt_mem_nhds (half_pos hδ_pos))
    filter_upwards [eventually_ge_atTop 1, hfin_ev] with N hN hN_fin z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hz1 : ‖z‖ < 1 := hz.trans_lt hr
    rw [cyclotomicPartialProduct_eq_exp_tsum hN hz1, dist_comm]
    refine hδ ?_
    rw [dist_zero_right]
    have hf_summ : Summable (fun m : ℕ ↦ seriesTerm N m z) := summable_seriesTerm N hz1
    have htail_summ : Summable (fun m : ℕ ↦ ‖seriesTerm N (m + M) z‖) :=
      (summable_nat_add_iff M).mpr hf_summ.norm
    have hgeom_summ : Summable (fun m : ℕ ↦ 2 * r ^ (m + M + 1)) := by
      simpa only [add_assoc, add_comm 1 M] using
        (summable_nat_add_iff M).mpr (summable_two_mul_pow hr0.le hr)
    have htail_le : ‖∑' m : ℕ, seriesTerm N (m + M) z‖ ≤ ∑' m : ℕ, 2 * r ^ (m + M + 1) :=
      (norm_tsum_le_tsum_norm htail_summ).trans
        (htail_summ.tsum_le_tsum (fun m ↦ norm_seriesTerm_le_of_norm_le hz N (m + M)) hgeom_summ)
    have hhead_le : ‖∑ m ∈ Finset.range M, seriesTerm N m z‖ ≤
        ∑ m ∈ Finset.range M,
          |∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.ramanujanSum (m + 1) n : ℝ) / (n : ℝ)| :=
      (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun m _ ↦ norm_seriesTerm_le_abs_of_norm_le_one hz1.le N m)
    calc ‖∑' m : ℕ, seriesTerm N m z‖
        = ‖(∑ m ∈ Finset.range M, seriesTerm N m z) + ∑' m : ℕ, seriesTerm N (m + M) z‖ := by
          rw [sum_range_add_tsum_nat_add _ hf_summ M]
      _ ≤ ‖∑ m ∈ Finset.range M, seriesTerm N m z‖ + ‖∑' m : ℕ, seriesTerm N (m + M) z‖ :=
          norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hhead_le.trans_lt hN_fin) (htail_le.trans_lt hM)
      _ = δ := add_halves δ

/-- **Theorem 1.1 (unconditional pointwise convergence)**: At every point `z` of the open unit
disk `|z| < 1`, `P_N(z) → 1` as `N → ∞`. -/
theorem tendsto_cyclotomicPartialProduct_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Tendsto (fun N : ℕ ↦ cyclotomicPartialProduct N z) atTop (𝓝 1) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact (tendstoUniformlyOn_cyclotomicPartialProduct_one hz).tendsto_at
    (by simp [Metric.mem_closedBall, dist_zero_right])

/-- **Theorem 1.1**: The infinite cyclotomic product
`P(z) = -∏_{n=1}^∞ Φ_n(z)^{-1/n}` is identically equal to `1` inside the open unit disk
`|z| < 1`. -/
theorem cyclotomicProduct_eq_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cyclotomicProduct z = 1 := by
  rw [cyclotomicProduct_def]
  exact (tendsto_cyclotomicPartialProduct_one hz).limUnder_eq

/-- On the open unit disk `|z| < 1`, `cyclotomicProduct` is complex-differentiable with
derivative `0`. -/
theorem hasDerivAt_cyclotomicProduct {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt cyclotomicProduct 0 z :=
  (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)
      fun _ hw ↦ cyclotomicProduct_eq_one hw)

/-- On the open unit disk `|z| < 1`, the logarithmic derivative `z P'(z) / P(z)` vanishes
identically. -/
theorem cyclotomicProduct_logDeriv_eq_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * (deriv cyclotomicProduct z / cyclotomicProduct z) = 0 := by
  rw [(hasDerivAt_cyclotomicProduct hz).deriv, cyclotomicProduct_eq_one hz]; ring

/-! ### Unconditional converse of Theorem 1.1 via Fourier extraction on `|z| = 1/3` -/

private noncomputable def circlePoint (θ : ℝ) : ℂ :=
  (1 / 3 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private noncomputable def circleChar (k : ℕ) (θ : ℝ) : ℂ :=
  Complex.exp (-(((k + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))

private lemma norm_exp_real_mul_I (t : ℝ) : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp, Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]

private lemma norm_circlePoint (θ : ℝ) : ‖circlePoint θ‖ = 1 / 3 := by
  rw [circlePoint, norm_mul, norm_exp_real_mul_I, mul_one]; norm_num

private lemma norm_circleChar (k : ℕ) (θ : ℝ) : ‖circleChar k θ‖ = 1 := by
  have harg : -(((k + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) =
      (((-((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  rw [circleChar, harg, norm_exp_real_mul_I]

private lemma continuous_circleChar (k : ℕ) : Continuous (circleChar k) :=
  Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg

private lemma continuous_seriesTerm_circle (N j : ℕ) :
    Continuous (fun θ : ℝ ↦ seriesTerm N j (circlePoint θ)) :=
  continuous_const.mul (((continuous_const.mul (Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const))).pow (j + 1)).div_const _)

private lemma norm_tsum_seriesTerm_le_one (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    ‖∑' m : ℕ, seriesTerm N m z‖ ≤ 1 := by
  have hf_summ : Summable (fun m : ℕ ↦ ‖seriesTerm N m z‖) :=
    (summable_seriesTerm N (hz.trans_lt (by norm_num))).norm
  have hsum1 : (∑' m : ℕ, 2 * (1 / 3 : ℝ) ^ (m + 1)) = 1 := by
    have hterm : (fun m : ℕ ↦ 2 * (1 / 3 : ℝ) ^ (m + 1)) =
        fun m : ℕ ↦ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ m := by ext m; ring
    rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc ‖∑' m : ℕ, seriesTerm N m z‖
      ≤ ∑' m : ℕ, ‖seriesTerm N m z‖ := norm_tsum_le_tsum_norm hf_summ
    _ ≤ ∑' m : ℕ, 2 * (1 / 3 : ℝ) ^ (m + 1) :=
      hf_summ.tsum_le_tsum (fun m ↦ norm_seriesTerm_le_of_norm_le hz N m)
        (summable_two_mul_pow (by norm_num) (by norm_num))
    _ = 1 := hsum1

private lemma tendsto_tsum_seriesTerm_zero
    (hlim : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun N : ℕ ↦ cyclotomicPartialProduct N z) atTop (𝓝 1))
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 3) :
    Tendsto (fun N : ℕ ↦ ∑' m : ℕ, seriesTerm N m z) atTop (𝓝 0) := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hlog : Tendsto (fun N : ℕ ↦ Complex.log (cyclotomicPartialProduct N z)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ Complex.log (cyclotomicPartialProduct N z))
        atTop (𝓝 (Complex.log 1)) :=
      (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp (hlim z hz_ball)
    rwa [Complex.log_one] at h1
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have habs := abs_le.mp ((Complex.abs_im_le_norm _).trans (norm_tsum_seriesTerm_le_one N hz))
  dsimp only [seriesTerm] at habs
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  rw [cyclotomicPartialProduct_eq_exp_tsum hN (hz.trans_lt (by norm_num))]
  exact Complex.log_exp (by linarith [habs.1]) (by linarith [habs.2])

private lemma intervalIntegral_exp_int_mul_I (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ)) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn]
    let a : ℂ := (n : ℂ) * Complex.I
    have ha : a ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    let G : ℝ → ℂ := fun θ ↦ a⁻¹ * Complex.exp (a * (θ : ℂ))
    have hG : ∀ θ : ℝ, HasDerivAt G (Complex.exp (a * (θ : ℂ))) θ := fun θ ↦ by
      have haθ : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ)) a θ := by
        simpa using Complex.ofRealCLM.hasDerivAt.const_mul a
      convert haθ.cexp.const_mul a⁻¹ using 1
      field_simp [ha]
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (a * (θ : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hG θ) hint]
    have h2pi : a * ((2 * Real.pi : ℝ) : ℂ) = ((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [a]; push_cast; ring
    simp only [G, h2pi, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self]

private lemma tendsto_intervalIntegral_circle_zero
    (hlim : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun N : ℕ ↦ cyclotomicPartialProduct N z) atTop (𝓝 1)) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑' j : ℕ, seriesTerm N j (circlePoint θ)) * circleChar k θ)
      atTop (𝓝 0) := by
  let F : ℕ → ℝ → ℂ := fun N θ ↦ (∑' j : ℕ, seriesTerm N j (circlePoint θ)) * circleChar k θ
  let μ : MeasureTheory.Measure ℝ :=
    MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hF_meas : ∀ N : ℕ, MeasureTheory.AEStronglyMeasurable (F N) μ := fun N ↦
    ((continuous_tsum (continuous_seriesTerm_circle N)
      (summable_two_mul_pow (by norm_num) (by norm_num))
      (fun j θ ↦ norm_seriesTerm_le_of_norm_le (norm_circlePoint θ).le N j)).mul
      (continuous_circleChar k)).aestronglyMeasurable
  have hbound : ∀ N : ℕ, ∀ᵐ θ ∂μ, ‖F N θ‖ ≤ 1 := fun N ↦
    Eventually.of_forall fun θ ↦ by
      dsimp only [F]
      rw [norm_mul, norm_circleChar, mul_one]
      exact norm_tsum_seriesTerm_le_one N (norm_circlePoint θ).le
  have hlim_ae : ∀ᵐ θ ∂μ, Tendsto (fun N : ℕ ↦ F N θ) atTop (𝓝 0) :=
    Eventually.of_forall fun θ ↦ by
      simpa only [F, zero_mul] using
        (tendsto_tsum_seriesTerm_zero hlim (norm_circlePoint θ).le).mul_const (circleChar k θ)
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ : ℝ ↦ (1 : ℝ)) hF_meas
    (MeasureTheory.integrableOn_const (ne_of_lt measure_Ioc_lt_top))
    hbound hlim_ae
  rw [MeasureTheory.integral_zero] at hdom
  exact hdom.congr fun N ↦ (intervalIntegral.integral_of_le Real.two_pi_pos.le).symm

private lemma intervalIntegral_circle_eq (N k : ℕ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∑' j : ℕ, seriesTerm N j (circlePoint θ)) * circleChar k θ) =
      (((2 * Real.pi : ℝ) : ℂ) * ((1 / 3 : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))) *
        ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.ramanujanSum (k + 1) n : ℂ) / (n : ℂ) := by
  let h : ℕ → ℝ → ℂ := fun j θ ↦ seriesTerm N j (circlePoint θ) * circleChar k θ
  let μ : MeasureTheory.Measure ℝ :=
    MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hh_meas : ∀ j : ℕ, MeasureTheory.AEStronglyMeasurable (h j) μ := fun j ↦
    ((continuous_seriesTerm_circle N j).mul (continuous_circleChar k)).aestronglyMeasurable
  have h13 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hh_lint_ne_top : (∑' j : ℕ, ∫⁻ θ : ℝ, ‖h j θ‖ₑ ∂μ) ≠ ⊤ := by
    have hle_j : ∀ j : ℕ,
        (∫⁻ θ : ℝ, ‖h j θ‖ₑ ∂μ) ≤
          ENNReal.ofReal (2 * (1 / 3 : ℝ) ^ (j + 1) * (2 * Real.pi)) := fun j ↦ by
      have hpt : ∀ θ : ℝ, ‖h j θ‖ₑ ≤ ENNReal.ofReal (2 * (1 / 3 : ℝ) ^ (j + 1)) := fun θ ↦ by
        rw [← ofReal_norm (h j θ)]
        exact ENNReal.ofReal_le_ofReal (by
          dsimp only [h]; rw [norm_mul, norm_circleChar, mul_one]
          exact norm_seriesTerm_le_of_norm_le (norm_circlePoint θ).le N j)
      calc (∫⁻ θ : ℝ, ‖h j θ‖ₑ ∂μ)
          ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (2 * (1 / 3 : ℝ) ^ (j + 1)) ∂μ :=
            MeasureTheory.lintegral_mono hpt
        _ = ENNReal.ofReal (2 * (1 / 3 : ℝ) ^ (j + 1)) * ENNReal.ofReal (2 * Real.pi) := by
            rw [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ,
              Real.volume_Ioc, sub_zero]
        _ = ENNReal.ofReal (2 * (1 / 3 : ℝ) ^ (j + 1) * (2 * Real.pi)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_two (pow_nonneg h13 _))]
    refine lt_top_iff_ne_top.mp ((tsum_le_tsum hle_j).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ mul_nonneg (mul_nonneg zero_le_two (pow_nonneg h13 _)) Real.two_pi_pos.le)
      ((summable_two_mul_pow h13 (by norm_num)).mul_right (2 * Real.pi))]
    exact ENNReal.ofReal_lt_top
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp_rw [← tsum_mul_right]
  rw [MeasureTheory.integral_tsum hh_meas hh_lint_ne_top]
  have hterm_int : ∀ j : ℕ,
      (∫ θ : ℝ, h j θ ∂μ) =
        if j = k then
          (((2 * Real.pi : ℝ) : ℂ) * ((1 / 3 : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))) *
            ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.ramanujanSum (k + 1) n : ℂ) / (n : ℂ)
        else 0 := fun j ↦ by
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    let c : ℂ :=
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.ramanujanSum (j + 1) n : ℂ) / (n : ℂ)) *
        ((1 / 3 : ℂ) ^ (j + 1) / ((j + 1 : ℕ) : ℂ))
    have hrew : (fun θ : ℝ ↦ h j θ) =
        fun θ : ℝ ↦ c * Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
      ext θ
      calc seriesTerm N j (circlePoint θ) * circleChar k θ
          = c * (Complex.exp (((j + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(((k + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I))) := by
            simp only [seriesTerm, circlePoint, circleChar, c, mul_pow, ← Complex.exp_nat_mul]
            ring
        _ = c * Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
    rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral_exp_int_mul_I]
    simp only [show ((j : ℤ) - (k : ℤ) = 0) ↔ j = k by omega]
    split_ifs with hjk_eq
    · subst hjk_eq; simp only [c]; ring
    · rw [mul_zero]
  simp_rw [hterm_int, tsum_ite_eq]

/-- **Theorem 1.1 (unconditional converse per mode)**: If `P_N(z) → 1` pointwise on the open
unit disk `|z| < 1` (with no prior convergence assumption on the partial sums), then
`∑_{n=1}^N c_n(m) / n → 0` as `N → ∞` for every `m ≥ 1`. -/
theorem tendsto_ramanujanSum_div_of_tendsto_cyclotomicPartialProduct_one
    (hlim : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun N : ℕ ↦ cyclotomicPartialProduct N z) atTop (𝓝 1))
    {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.ramanujanSum m n : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let κ : ℂ := ((2 * Real.pi : ℝ) : ℂ) * ((1 / 3 : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ))
  have hκ : κ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')
      (div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
  have hC_lim : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.ramanujanSum (k + 1) n : ℂ) / (n : ℂ))
      atTop (𝓝 0) := by
    have hmul := (tendsto_intervalIntegral_circle_zero hlim k).const_mul κ⁻¹
    rw [mul_zero] at hmul
    exact hmul.congr fun N ↦ by rw [intervalIntegral_circle_eq N k, inv_mul_cancel_left₀ hκ]
  have hR_lim := (Complex.continuous_re.tendsto 0).comp hC_lim
  rw [Complex.zero_re] at hR_lim
  refine hR_lim.congr fun N ↦ ?_
  simp only [Function.comp_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have : ((ArithmeticFunction.ramanujanSum (k + 1) n : ℂ) / (n : ℂ)) =
      (((ArithmeticFunction.ramanujanSum (k + 1) n : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this, Complex.ofReal_re]

/-- **Theorem 1.1 (unconditional converse)**: If the partial products `P_N(z)` converge pointwise
to `1` throughout the open unit disk `|z| < 1`, then `ArithmeticFunction.MoebiusReciprocalSumZero`
holds. -/
theorem moebiusReciprocalSumZero_of_tendsto_cyclotomicPartialProduct_one
    (hlim : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun N : ℕ ↦ cyclotomicPartialProduct N z) atTop (𝓝 1)) :
    ArithmeticFunction.MoebiusReciprocalSumZero :=
  ArithmeticFunction.moebiusReciprocalSumZero_iff_forall_ramanujanSum_tendsto.mpr
    fun _ hm ↦ tendsto_ramanujanSum_div_of_tendsto_cyclotomicPartialProduct_one hlim hm

/-- **Theorem 1.1 (`\label{thm:main}`, pointwise biconditional)**: Pointwise convergence
`P_N(z) → 1` on `|z| < 1` is equivalent to `ArithmeticFunction.MoebiusReciprocalSumZero`. -/
theorem tendsto_cyclotomicPartialProduct_one_iff :
    (∀ z ∈ Metric.ball (0 : ℂ) 1,
      Tendsto (fun N : ℕ ↦ cyclotomicPartialProduct N z) atTop (𝓝 1)) ↔
      ArithmeticFunction.MoebiusReciprocalSumZero :=
  ⟨moebiusReciprocalSumZero_of_tendsto_cyclotomicPartialProduct_one,
    fun _ _ hz ↦ tendsto_cyclotomicPartialProduct_one hz⟩

/-- **Theorem 1.1 (`\label{thm:main}`, uniform biconditional)**: Uniform convergence `P_N(z) → 1`
on all closed subdisks `|z| ≤ r` (`r < 1`) is equivalent to
`ArithmeticFunction.MoebiusReciprocalSumZero`. -/
theorem tendstoUniformlyOn_cyclotomicPartialProduct_one_iff :
    (∀ r : ℝ, r < 1 →
      TendstoUniformlyOn (fun N : ℕ ↦ fun z : ℂ ↦ cyclotomicPartialProduct N z)
        (fun _ ↦ (1 : ℂ)) atTop (Metric.closedBall (0 : ℂ) r)) ↔
      ArithmeticFunction.MoebiusReciprocalSumZero := by
  constructor
  · intro hunif
    refine moebiusReciprocalSumZero_of_tendsto_cyclotomicPartialProduct_one fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact (hunif ‖z‖ hz).tendsto_at (by simp [Metric.mem_closedBall, dist_zero_right])
  · intro _ _ hr
    exact tendstoUniformlyOn_cyclotomicPartialProduct_one hr

/-! ### Remark 2.1: Boundary singularities, blow-up, and density on `|z| = 1` -/

/-- **Remark 2.1 (unit-circle singularities)**: For every `1 ≤ n` and every primitive `n`-th
root of unity `ζ`, `‖ζ‖ = 1` and `Φ_n(ζ) = 0`. -/
theorem cyclotomic_eval_eq_zero_of_isPrimitiveRoot {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    ‖ζ‖ = 1 ∧ (Polynomial.cyclotomic n ℂ).eval ζ = 0 := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by omega : n ≠ 0)).mp
      (by rw [← norm_pow, hζ.pow_eq_one, norm_one]),
    by rw [← Polynomial.IsRoot.def, Polynomial.isRoot_cyclotomic_iff]; exact hζ⟩

private lemma cyclotomic_eval_ne_zero_of_norm_lt_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ‖z‖ < 1) :
    (Polynomial.cyclotomic n ℂ).eval z ≠ 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [cyclotomic_eval_one_eq_neg_phiHat, neg_ne_zero]; exact phiHat_ne_zero hz
  · rw [cyclotomic_eval_eq_phiHat_of_two_le hn2]; exact phiHat_ne_zero hz

/-- **Remark 2.1 (interior regularity)**: Throughout the open unit disk `|z| < 1`, every
factor `cyclotomicProductTerm n z` (`n ≥ 1`) satisfies `(cyclotomicProductTerm n z) ^ n ≠ 0`. -/
theorem cyclotomicProductTerm_pow_ne_zero_of_norm_lt_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : ‖z‖ < 1) :
    cyclotomicProductTerm n z ^ n ≠ 0 := by
  rw [cyclotomicProductTerm_pow hn hz]
  exact inv_ne_zero (cyclotomic_eval_ne_zero_of_norm_lt_one hn hz)

private lemma half_le_norm_cyclotomicProductTerm {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 / 2 : ℝ) ≤ ‖cyclotomicProductTerm k z‖ := by
  let S := (Finset.Icc 1 k).filter (fun j ↦ Nat.Coprime j k)
  have hcyc_norm_le : ‖(Polynomial.cyclotomic k ℂ).eval z‖ ≤ (2 : ℝ) ^ k := by
    rw [cyclotomic_eval_eq_prod_sub_exp hk z, norm_prod]
    calc ∏ j ∈ S, ‖z - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ))‖
        ≤ ∏ _j ∈ S, (2 : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
          have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ))‖ = 1 := by
            have harg : 2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ) =
                ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [harg, norm_exp_real_mul_I]
          linarith [norm_sub_le z (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (k : ℂ)))]
      _ = (2 : ℝ) ^ S.card := by simp
      _ ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) ((Finset.card_filter_le _ _).trans (by simp))
  refine le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (norm_nonneg _) ?_
  rw [← norm_pow, cyclotomicProductTerm_pow hk hz, norm_inv, one_div, inv_pow]
  exact inv_anti₀ (norm_pos_iff.mpr (cyclotomic_eval_ne_zero_of_norm_lt_one hk hz)) hcyc_norm_le

/-- **Remark 2.1 (boundary blow-up at primitive roots of unity)**: For `1 ≤ n ≤ N` and any
primitive `n`-th root of unity `ζ`, `‖P_N(z)‖ → ∞` as `z → ζ` from within `|z| < 1`. -/
theorem tendsto_norm_cyclotomicPartialProduct_atTop_of_isPrimitiveRoot
    {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    Tendsto (fun z : ℂ ↦ ‖cyclotomicPartialProduct N z‖)
      (𝓝[Metric.ball (0 : ℂ) 1] ζ) atTop := by
  have hzero : ‖(Polynomial.cyclotomic n ℂ).eval ζ‖ = 0 := by
    rw [(cyclotomic_eval_eq_zero_of_isPrimitiveRoot hn hζ).2, norm_zero]
  have hgt0 : Tendsto (fun z : ℂ ↦ ‖(Polynomial.cyclotomic n ℂ).eval z‖)
      (𝓝[Metric.ball (0 : ℂ) 1] ζ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hzero ▸ (Polynomial.continuous _).continuousAt.norm.continuousWithinAt.tendsto)
      (eventually_nhdsWithin_of_forall fun z hz ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact norm_pos_iff.mpr (cyclotomic_eval_ne_zero_of_norm_lt_one hn hz))
  have hpow_top : Tendsto (fun z : ℂ ↦ ‖cyclotomicProductTerm n z‖ ^ n)
      (𝓝[Metric.ball (0 : ℂ) 1] ζ) atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp hgt0).congr'
      (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    rw [Metric.mem_ball, dist_zero_right] at hz
    change ‖(Polynomial.cyclotomic n ℂ).eval z‖⁻¹ = ‖cyclotomicProductTerm n z‖ ^ n
    rw [← norm_pow, cyclotomicProductTerm_pow hn hz, norm_inv]
  have hterm_top : Tendsto (fun z : ℂ ↦ ‖cyclotomicProductTerm n z‖)
      (𝓝[Metric.ball (0 : ℂ) 1] ζ) atTop := by
    rw [tendsto_atTop] at hpow_top ⊢
    intro B
    exact (hpow_top ((max B 0 + 1) ^ n)).mono fun z hz ↦ ((le_max_left B 0).trans
      (le_add_of_nonneg_right zero_le_one)).trans
      (le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (norm_nonneg _) hz)
  let C : ℝ := (1 / 2 : ℝ) ^ ((Finset.Icc 1 N).erase n).card
  refine Filter.tendsto_atTop_mono' (𝓝[Metric.ball (0 : ℂ) 1] ζ) ?_
    (hterm_top.const_mul_atTop (by positivity : 0 < C))
  refine eventually_nhdsWithin_of_forall fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hz
  dsimp only
  rw [cyclotomicPartialProduct_def, norm_neg, norm_prod, ← Finset.mul_prod_erase
    (Finset.Icc 1 N) (fun k ↦ ‖cyclotomicProductTerm k z‖) (Finset.mem_Icc.mpr ⟨hn, hnN⟩),
    mul_comm]
  refine mul_le_mul_of_nonneg_left ((by simp [C] :
    C = ∏ _k ∈ (Finset.Icc 1 N).erase n, (1 / 2 : ℝ)).trans_le
      (Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun k hk ↦
        half_le_norm_cyclotomicProductTerm
          (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)).1 hz)) (norm_nonneg _)

/-- **Remark 2.1 (density of primitive roots of unity on the unit circle)**: Every point `w`
on the unit circle `‖w‖ = 1` is arbitrarily well approximated by primitive `n`-th roots of
unity (`n ≥ 1`). -/
theorem exists_isPrimitiveRoot_norm_sub_lt {w : ℂ} (hw : ‖w‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ ζ : ℂ, IsPrimitiveRoot ζ n ∧ ‖ζ - w‖ < ε := by
  let γ : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * (t : ℂ) * Complex.I)
  let t₀ : ℝ := Complex.arg w / (2 * Real.pi)
  have hγ_t₀ : γ t₀ = w := by
    have hw_exp : Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      rwa [hw, Complex.ofReal_one, one_mul] at h
    have harg : 2 * Real.pi * ((t₀ : ℝ) : ℂ) * Complex.I = (Complex.arg w : ℂ) * Complex.I := by
      dsimp only [t₀]; push_cast; field_simp [Real.pi_ne_zero]
    dsimp only [γ]; rw [harg, hw_exp]
  have hγ_cont : Continuous γ := Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  obtain ⟨δ, _, hδ⟩ := Metric.continuousAt_iff.mp hγ_cont.continuousAt ε hε
  obtain ⟨q, hq_lt, hq_gt⟩ := exists_rat_btwn (show t₀ - δ < t₀ + δ by linarith)
  have hγ_q : ‖γ (q : ℝ) - w‖ < ε := by
    rw [← hγ_t₀, ← Complex.dist_eq]
    exact hδ (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩)
  let k : ℕ := (q.num % (q.den : ℤ)).toNat
  have hk_cast : (k : ℤ) = q.num % (q.den : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg q.num (Int.natCast_ne_zero.mpr q.den_nz))
  have hcop : Nat.Coprime k q.den := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Int.gcd (k : ℤ) (q.den : ℤ) = 1 := by
      rw [hk_cast]; exact (Int.gcd_emod q.num (q.den : ℤ)).trans q.reduced
    simpa [Int.gcd] using h1
  have hζ_eq : primRootExp q.den ^ k = γ (q : ℝ) := by
    rw [primRootExp_pow]
    have hn0 : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hnum_cast : (q.num : ℂ) = ((q.num / (q.den : ℤ) : ℤ) : ℂ) * (q.den : ℂ) + (k : ℂ) := by
      exact_mod_cast (by rw [hk_cast, mul_comm (q.num / (q.den : ℤ))]
                         exact (Int.mul_ediv_add_emod q.num (q.den : ℤ)).symm :
        (q.num : ℤ) = (q.num / (q.den : ℤ)) * (q.den : ℤ) + (k : ℤ))
    have hq_eq : ((q : ℝ) : ℂ) = ((q.num / (q.den : ℤ) : ℤ) : ℂ) + (k : ℂ) / (q.den : ℂ) := by
      rw [Rat.cast_def, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast,
        hnum_cast]
      field_simp [hn0]
    have harg : 2 * Real.pi * ((q : ℝ) : ℂ) * Complex.I =
        ((q.num / (q.den : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * (k : ℂ) / (q.den : ℂ) := by rw [hq_eq]; ring
    dsimp only [γ]; rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  exact ⟨q.den, q.pos, primRootExp q.den ^ k,
    (isPrimitiveRoot_primRootExp q.pos).pow_of_coprime k hcop, hζ_eq ▸ hγ_q⟩

end

end Papers.arxiv_2511_16975

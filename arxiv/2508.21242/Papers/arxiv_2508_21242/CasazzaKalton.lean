module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Jarosław Swaczyna, "The
   $\pi$-property of a Banach space along a filter", arXiv:2508.21242,
   https://arxiv.org/abs/2508.21242v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21242.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Central

/-!
# Casazza–Kalton Projection Refinement and Approximate Operator Criterion

This module formalizes Lemma 2.7 and Corollary 2.8
of Tomasz Kania and Jarosław Swaczyna, *"The $\pi$-property of a Banach space along a filter"*,
`arXiv:2508.21242v1`:

1. **Central binomial power series and Casazza–Kalton projection refinement**: for any continuous
   linear endomorphism $T \colon X \to X$ on a Banach space $X$ with $\|T - T^2\| \le \theta < 1/4$,
   we define the power series $S = \sum_{m=0}^\infty \binom{2m}{m}(T - T^2)^m$ and the corrected
   projection $P = \frac{1}{2}(I - (I - 2T)S)$ (`casazzaKaltonSeries`, `casazzaKaltonProj`),
   prove that $P$ is idempotent with $\{x : Tx = x\} \subseteq \mathrm{range}\,P \subseteq
   \mathrm{range}\,T$, and establish the operator-norm and approximation bounds in terms of
   $(1 - 4\theta)^{-1/2}$ (`exists_projection_of_norm_sub_sq_le`).
2. **Continuous threshold map $\Theta(\lambda, \varepsilon)$**: we define the explicit
   threshold map `casazzaKaltonTheta`, prove its joint continuity on $\mathbb{R} \times [0, \infty)$
   (`continuousOn_uncurry_casazzaKaltonTheta`), prove the refined projection lemma
   (`exists_theta_projection_casazzaKalton`), and deduce the approximate-operator criterion
   `hasFilterPiProperty_of_casazzaKalton` for `HasFilterPiProperty`.

## Main declarations

- `Papers.arxiv_2508_21242.casazzaKaltonTheta`,
  `Papers.arxiv_2508_21242.continuousOn_uncurry_casazzaKaltonTheta`,
  `Papers.arxiv_2508_21242.casazzaKaltonTheta_pos`,
  `Papers.arxiv_2508_21242.casazzaKaltonTheta_lt_quarter`: explicit continuous threshold map
  $\Theta(\lambda, \varepsilon)$ and its bounds in $(0, 1/4)$.
- `Papers.arxiv_2508_21242.casazzaKaltonSeries`,
  `Papers.arxiv_2508_21242.casazzaKaltonProj`,
  `Papers.arxiv_2508_21242.exists_projection_of_norm_sub_sq_le`,
  `Papers.arxiv_2508_21242.exists_theta_projection_casazzaKalton`: the Casazza–Kalton
  power-series projection refinement.
- `Papers.arxiv_2508_21242.hasFilterPiProperty_of_casazzaKalton`: approximate-operator
  criterion for the $\mathcal{F}$-$\pi$-property.

## Source correspondence

- `Filter_pi_bases.tex`, Lemma 2.7 (`\label{lem:cas}`, lines 334–431):
  `casazzaKaltonTheta`, `continuousOn_uncurry_casazzaKaltonTheta`, `casazzaKaltonSeries`,
  `casazzaKaltonProj`, `exists_projection_of_norm_sub_sq_le`,
  `exists_theta_projection_casazzaKalton`.
- `Filter_pi_bases.tex`, Corollary 2.8 (`\label{cor:Fpi-from-Tn}`, lines 432–482):
  `hasFilterPiProperty_of_casazzaKalton`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology Nat

namespace Papers.arxiv_2508_21242

/-! ### Continuous Casazza–Kalton threshold $\Theta(\lambda, \varepsilon)$ -/

section Threshold

/-- Explicit continuous threshold $\Theta(\lambda, \varepsilon) = \frac{1}{8}\bigl(1 -
(1 + \frac{\varepsilon}{2\max(\lambda, 0) + 1})^{-2}\bigr) \in (0, 1/4)$ for Lemma 2.7. -/
noncomputable def casazzaKaltonTheta (lam eps : ℝ) : ℝ :=
  (1 / 8 : ℝ) * (1 - 1 / (1 + eps / (2 * max lam 0 + 1)) ^ 2)

lemma casazzaKaltonTheta_def (lam eps : ℝ) :
    casazzaKaltonTheta lam eps =
      (1 / 8 : ℝ) * (1 - 1 / (1 + eps / (2 * max lam 0 + 1)) ^ 2) := rfl

/-- Joint continuity of `(lam, eps) ↦ casazzaKaltonTheta lam eps` on `ℝ × [0, ∞)`. -/
theorem continuousOn_uncurry_casazzaKaltonTheta :
    ContinuousOn (Function.uncurry casazzaKaltonTheta) (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  unfold Function.uncurry casazzaKaltonTheta
  refine continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.div ?_ fun p hp ↦ ?_))
  · refine (Continuous.pow ?_ 2).continuousOn
    refine continuous_const.add (continuous_snd.div ?_ fun p ↦ ?_)
    · exact (continuous_const.mul (continuous_fst.max continuous_const)).add continuous_const
    · have hden : 0 < 2 * max p.1 0 + 1 := by linarith [le_max_right p.1 0]
      exact hden.ne'
  · have hden : 0 < 2 * max p.1 0 + 1 := by linarith [le_max_right p.1 0]
    have hnonneg : 0 ≤ p.2 / (2 * max p.1 0 + 1) := div_nonneg hp.2 hden.le
    have hpos : 0 < 1 + p.2 / (2 * max p.1 0 + 1) := by linarith
    exact pow_ne_zero 2 hpos.ne'

/-- Continuity of `lam ↦ casazzaKaltonTheta lam eps` for every fixed `eps ≥ 0`. -/
theorem continuous_casazzaKaltonTheta_fst {eps : ℝ} (heps : 0 ≤ eps) :
    Continuous (fun lam : ℝ ↦ casazzaKaltonTheta lam eps) := by
  have _ := heps
  unfold casazzaKaltonTheta
  refine continuous_const.mul (continuous_const.sub (continuous_const.div ?_ fun lam ↦ ?_))
  · refine (Continuous.pow ?_ 2)
    refine continuous_const.add (continuous_const.div ?_ fun lam ↦ ?_)
    · exact (continuous_const.mul (continuous_id.max continuous_const)).add continuous_const
    · have hden : 0 < 2 * max lam 0 + 1 := by linarith [le_max_right lam 0]
      exact hden.ne'
  · have hden : 0 < 2 * max lam 0 + 1 := by linarith [le_max_right lam 0]
    have hnonneg : 0 ≤ eps / (2 * max lam 0 + 1) := div_nonneg heps hden.le
    have hpos : 0 < 1 + eps / (2 * max lam 0 + 1) := by linarith
    exact pow_ne_zero 2 hpos.ne'

/-- For `eps > 0`, `casazzaKaltonTheta lam eps` is strictly positive. -/
theorem casazzaKaltonTheta_pos (lam : ℝ) {eps : ℝ} (heps : 0 < eps) :
    0 < casazzaKaltonTheta lam eps := by
  have hden : 0 < 2 * max lam 0 + 1 := by linarith [le_max_right lam 0]
  have hu : 0 < eps / (2 * max lam 0 + 1) := div_pos heps hden
  have hsq : 1 < (1 + eps / (2 * max lam 0 + 1)) ^ 2 := by nlinarith
  have hinv : 1 / (1 + eps / (2 * max lam 0 + 1)) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hsq
  rw [casazzaKaltonTheta_def]
  linarith

/-- For `eps > 0`, `casazzaKaltonTheta lam eps` is strictly less than `1 / 8` (hence `< 1 / 4`). -/
theorem casazzaKaltonTheta_lt_eighth (lam : ℝ) {eps : ℝ} (heps : 0 < eps) :
    casazzaKaltonTheta lam eps < 1 / 8 := by
  have hden : 0 < 2 * max lam 0 + 1 := by linarith [le_max_right lam 0]
  have hu : 0 < eps / (2 * max lam 0 + 1) := div_pos heps hden
  have hinv_pos : 0 < 1 / (1 + eps / (2 * max lam 0 + 1)) ^ 2 := by positivity
  rw [casazzaKaltonTheta_def]
  linarith

/-- For `eps > 0`, `casazzaKaltonTheta lam eps` is strictly less than `1 / 4`. -/
theorem casazzaKaltonTheta_lt_quarter (lam : ℝ) {eps : ℝ} (heps : 0 < eps) :
    casazzaKaltonTheta lam eps < 1 / 4 :=
  (casazzaKaltonTheta_lt_eighth lam heps).trans (by norm_num)

/-- Key inequality linking `casazzaKaltonTheta lam eps` to the Casazza–Kalton error bound. -/
lemma casazzaKaltonTheta_bound {lam eps theta : ℝ} (heps : 0 < eps)
    (hθ : theta ≤ casazzaKaltonTheta lam eps) :
    (1 / 2 : ℝ) * (2 * max lam 0 + 1) * (1 / Real.sqrt (1 - 4 * theta) - 1) ≤ eps / 2 := by
  have hden : 0 < 2 * max lam 0 + 1 := by linarith [le_max_right lam 0]
  set u : ℝ := eps / (2 * max lam 0 + 1)
  have hu : 0 < u := div_pos heps hden
  have hu1 : 0 < 1 + u := by linarith
  have hθ_lt : theta < (1 / 4 : ℝ) * (1 - 1 / (1 + u) ^ 2) := by
    have h1 : 0 < 1 - 1 / (1 + u) ^ 2 := by
      have : 1 / (1 + u) ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
      linarith
    have h2 : casazzaKaltonTheta lam eps = (1 / 8 : ℝ) * (1 - 1 / (1 + u) ^ 2) := rfl
    linarith
  have h14θ : 1 / (1 + u) ^ 2 < 1 - 4 * theta := by linarith
  have hsqrt_gt : 1 / (1 + u) < Real.sqrt (1 - 4 * theta) := by
    have hsq : (1 / (1 + u)) ^ 2 < 1 - 4 * theta := by simpa [one_div, inv_pow] using h14θ
    have hrt := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by positivity)] at hrt
  have hsqrt_pos : 0 < Real.sqrt (1 - 4 * theta) := lt_trans (by positivity) hsqrt_gt
  have hinv_lt : 1 / Real.sqrt (1 - 4 * theta) < 1 + u := by
    rw [div_lt_iff₀ hsqrt_pos]
    have h1 := (div_lt_iff₀ hu1).mp hsqrt_gt
    linarith
  calc (1 / 2 : ℝ) * (2 * max lam 0 + 1) * (1 / Real.sqrt (1 - 4 * theta) - 1)
      ≤ (1 / 2 : ℝ) * (2 * max lam 0 + 1) * u := by gcongr; linarith
    _ = eps / 2 := by
        dsimp only [u]
        field_simp [hden.ne']

end Threshold

/-! ### Central binomial series and Vandermonde convolution -/

section CentralBinomSeries

private lemma centralBinom_succ_nat (n : ℕ) :
    (2 * (n + 1)).choose (n + 1) * (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
  have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  rw [h1, Nat.choose_succ_succ]
  have hsymm : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n := by
    have := Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
    have hsub : 2 * n + 1 - n = n + 1 := by omega
    rwa [hsub] at this
  rw [hsymm]
  have h2 : (2 * n + 1).choose n * (n + 1) = (2 * n + 1) * (2 * n).choose n := by
    have := Nat.add_one_mul_choose_eq (2 * n) n
    rw [hsymm] at this
    exact this.symm
  calc ((2 * n + 1).choose n + (2 * n + 1).choose n) * (n + 1)
      = 2 * ((2 * n + 1).choose n * (n + 1)) := by ring
    _ = 2 * ((2 * n + 1) * (2 * n).choose n) := by rw [h2]
    _ = 2 * (2 * n + 1) * (2 * n).choose n := by ring

private lemma ring_choose_half_sub_one_mul_four_pow (n : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n * (4 : ℝ) ^ n = ((2 * n).choose n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (1 / 2 : ℝ) + ((n + 1 : ℕ) : ℝ) - 1 = (1 / 2 : ℝ) + (n : ℝ) := by push_cast; ring
    rw [h1]
    have hchoose : Ring.choose ((1 / 2 : ℝ) + (n : ℝ)) (n + 1) =
        Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n * ((1 / 2 : ℝ) + (n : ℝ)) / ((n : ℝ) + 1) := by
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_left,
        Polynomial.smeval_mul, Polynomial.smeval_X, Polynomial.smeval_comp,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_one, Nat.factorial_succ]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, smul_eq_mul, mul_inv_rev]
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn1]
      congr 1
      ring
    rw [hchoose]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hcb : ((2 * (n + 1)).choose (n + 1) : ℝ) =
        ((2 * n).choose n : ℝ) * (2 * (2 * (n : ℝ) + 1)) / ((n : ℝ) + 1) := by
      have hnatR : (((2 * (n + 1)).choose (n + 1) : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) =
          (2 * (2 * n + 1) * (2 * n).choose n : ℕ) := by exact_mod_cast centralBinom_succ_nat n
      calc ((2 * (n + 1)).choose (n + 1) : ℝ)
          = (((2 * (n + 1)).choose (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ)) / ((n : ℝ) + 1) := by
              push_cast; field_simp [hn1]
        _ = ((2 * (2 * n + 1) * (2 * n).choose n : ℕ) : ℝ) / ((n : ℝ) + 1) := by rw [hnatR]
        _ = ((2 * n).choose n : ℝ) * (2 * (2 * (n : ℝ) + 1)) / ((n : ℝ) + 1) := by push_cast; ring
    rw [hcb, pow_succ, ← mul_assoc, ← mul_assoc]
    have hmul : Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n * ((1 / 2 : ℝ) + (n : ℝ)) /
        ((n : ℝ) + 1) * (4 : ℝ) ^ n * 4 =
        (Ring.choose ((1 / 2 : ℝ) + (n : ℝ) - 1) n * (4 : ℝ) ^ n) *
          (2 * (2 * (n : ℝ) + 1)) / ((n : ℝ) + 1) := by
      field_simp [hn1]
      ring
    rw [hmul, ih]
    ring

private lemma hasSum_centralBinom_mul_pow {r : ℝ} (hr : |r| < 1 / 4) :
    HasSum (fun m : ℕ ↦ ((2 * m).choose m : ℝ) * r ^ m) (1 / Real.sqrt (1 - 4 * r)) := by
  have hps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)
  have hmem : (4 * r : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, ENNReal.ofReal_lt_one,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hsum := hps.hasSum hmem
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at hsum
  have hval : 1 / (1 - 4 * r) ^ (1 / 2 : ℝ) = 1 / Real.sqrt (1 - 4 * r) := by
    rw [Real.sqrt_eq_rpow]
  rw [hval] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  rw [mul_pow, ← mul_assoc, ring_choose_half_sub_one_mul_four_pow m]

private lemma summable_centralBinom_mul_pow {r : ℝ} (hr : |r| < 1 / 4) :
    Summable (fun m : ℕ ↦ ((2 * m).choose m : ℝ) * r ^ m) :=
  (hasSum_centralBinom_mul_pow hr).summable

private lemma tsum_centralBinom_mul_pow {r : ℝ} (hr : |r| < 1 / 4) :
    (∑' m : ℕ, ((2 * m).choose m : ℝ) * r ^ m) = 1 / Real.sqrt (1 - 4 * r) :=
  (hasSum_centralBinom_mul_pow hr).tsum_eq

private lemma powerSeries_coeff_eq_of_tsum_eq {c d : ℕ → ℝ}
    (hc : ∀ x : ℝ, |x| < 1 / 8 → Summable (fun m : ℕ ↦ |c m| * |x| ^ m))
    (hd : ∀ x : ℝ, |x| < 1 / 8 → Summable (fun m : ℕ ↦ |d m| * |x| ^ m))
    (heq : ∀ x : ℝ, |x| < 1 / 8 → (∑' m : ℕ, c m * x ^ m) = ∑' m : ℕ, d m * x ^ m) :
    ∀ n : ℕ, c n = d n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hlim : Filter.Tendsto (fun k : ℕ ↦ (1 / 16 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) := by
      simpa only [zero_div] using
        (tendsto_const_nhds (x := (1 / 16 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcoeff_eq : ∀ k : ℕ,
        (∑' m : ℕ, c (m + n) * ((1 / 16 : ℝ) / ((k : ℝ) + 1)) ^ m) =
        ∑' m : ℕ, d (m + n) * ((1 / 16 : ℝ) / ((k : ℝ) + 1)) ^ m := fun k ↦ by
      let x : ℝ := (1 / 16 : ℝ) / ((k : ℝ) + 1)
      have hx_pos : 0 < x := by positivity
      have hx_lt : |x| < 1 / 8 := by
        rw [abs_of_pos hx_pos]
        have : x ≤ 1 / 16 :=
          div_le_self (by norm_num) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
        linarith
      have hsc : Summable (fun m : ℕ ↦ c m * x ^ m) :=
        Summable.of_norm_bounded (hc x hx_lt) fun m ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hsd : Summable (fun m : ℕ ↦ d m * x ^ m) :=
        Summable.of_norm_bounded (hd x hx_lt) fun m ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hsplit_c := hsc.sum_add_tsum_nat_add n
      have hsplit_d := hsd.sum_add_tsum_nat_add n
      have hpref : (∑ m ∈ Finset.range n, c m * x ^ m) = ∑ m ∈ Finset.range n, d m * x ^ m :=
        Finset.sum_congr rfl fun m hm ↦ by rw [ih m (Finset.mem_range.mp hm)]
      have htail : (∑' m : ℕ, c (m + n) * x ^ (m + n)) = ∑' m : ℕ, d (m + n) * x ^ (m + n) := by
        have htot := heq x hx_lt
        linarith
      have hfac_c : (∑' m : ℕ, c (m + n) * x ^ (m + n)) =
          (∑' m : ℕ, c (m + n) * x ^ m) * x ^ n := by
        rw [← tsum_mul_right]
        refine tsum_congr fun m ↦ ?_
        rw [pow_add]; ring
      have hfac_d : (∑' m : ℕ, d (m + n) * x ^ (m + n)) =
          (∑' m : ℕ, d (m + n) * x ^ m) * x ^ n := by
        rw [← tsum_mul_right]
        refine tsum_congr fun m ↦ ?_
        rw [pow_add]; ring
      rw [hfac_c, hfac_d] at htail
      exact mul_right_cancel₀ (pow_ne_zero n hx_pos.ne') htail
    have hcont_c : Filter.Tendsto
        (fun x : ℝ ↦ ∑' m : ℕ, c (m + n) * x ^ m) (𝓝 0) (𝓝 (c n)) := by
      have hdom : Summable (fun m : ℕ ↦ |c (m + n)| * (1 / 16 : ℝ) ^ m) := by
        have h1 := (summable_nat_add_iff n).mpr (hc (1 / 16) (by norm_num))
        refine (h1.mul_right ((16 : ℝ) ^ n)).congr fun m ↦ ?_
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), pow_add, ← mul_assoc,
          mul_assoc _ _ ((16 : ℝ) ^ n), ← mul_pow]
        norm_num
      have hct : ContinuousOn (fun x : ℝ ↦ ∑' m : ℕ, c (m + n) * x ^ m)
          (Metric.closedBall 0 (1 / 16)) := by
        refine continuousOn_tsum (fun m ↦ by fun_prop) hdom fun m x hx ↦ ?_
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx m) (abs_nonneg _)
      have h0 : (fun x : ℝ ↦ ∑' m : ℕ, c (m + n) * x ^ m) 0 = c n := by
        dsimp only
        have hdom0 : Summable (fun m : ℕ ↦ c (m + n) * (0 : ℝ) ^ m) := by
          refine Summable.of_norm_bounded hdom fun m ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_zero]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ le_rfl (by norm_num) m) (abs_nonneg _)
        rw [hdom0.tsum_eq_zero_add]
        simp
      have hnhds : Metric.closedBall (0 : ℝ) (1 / 16) ∈ 𝓝 (0 : ℝ) :=
        Metric.closedBall_mem_nhds 0 (by norm_num)
      simpa only [h0] using (hct.continuousAt hnhds).tendsto
    have hcont_d : Filter.Tendsto
        (fun x : ℝ ↦ ∑' m : ℕ, d (m + n) * x ^ m) (𝓝 0) (𝓝 (d n)) := by
      have hdom : Summable (fun m : ℕ ↦ |d (m + n)| * (1 / 16 : ℝ) ^ m) := by
        have h1 := (summable_nat_add_iff n).mpr (hd (1 / 16) (by norm_num))
        refine (h1.mul_right ((16 : ℝ) ^ n)).congr fun m ↦ ?_
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16), pow_add, ← mul_assoc,
          mul_assoc _ _ ((16 : ℝ) ^ n), ← mul_pow]
        norm_num
      have hct : ContinuousOn (fun x : ℝ ↦ ∑' m : ℕ, d (m + n) * x ^ m)
          (Metric.closedBall 0 (1 / 16)) := by
        refine continuousOn_tsum (fun m ↦ by fun_prop) hdom fun m x hx ↦ ?_
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx m) (abs_nonneg _)
      have h0 : (fun x : ℝ ↦ ∑' m : ℕ, d (m + n) * x ^ m) 0 = d n := by
        dsimp only
        have hdom0 : Summable (fun m : ℕ ↦ d (m + n) * (0 : ℝ) ^ m) := by
          refine Summable.of_norm_bounded hdom fun m ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_zero]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ le_rfl (by norm_num) m) (abs_nonneg _)
        rw [hdom0.tsum_eq_zero_add]
        simp
      have hnhds : Metric.closedBall (0 : ℝ) (1 / 16) ∈ 𝓝 (0 : ℝ) :=
        Metric.closedBall_mem_nhds 0 (by norm_num)
      simpa only [h0] using (hct.continuousAt hnhds).tendsto
    have hseq_c := hcont_c.comp hlim
    have hseq_d := (hcont_d.comp hlim).congr fun k ↦ (hcoeff_eq k).symm
    exact tendsto_nhds_unique hseq_c hseq_d

private lemma centralBinom_vandermonde (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (2 * k).choose k * (2 * (n - k)).choose (n - k) = 4 ^ n := by
  let a : ℕ → ℝ := fun k ↦ ((2 * k).choose k : ℝ)
  let c : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (m + 1), a k * a (m - k)
  let d : ℕ → ℝ := fun m ↦ (4 : ℝ) ^ m
  have hc_le : ∀ m : ℕ, |c m| ≤ (8 : ℝ) ^ m := fun m ↦ by
    have hc0 : 0 ≤ c m := Finset.sum_nonneg fun k _ ↦ by positivity
    rw [abs_of_nonneg hc0]
    have hterm : ∀ k ∈ Finset.range (m + 1), a k * a (m - k) ≤ (4 : ℝ) ^ m := by
      intro k hk
      have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have h1 : a k ≤ (4 : ℝ) ^ k := by
        have hnat : (2 * k).choose k ≤ 4 ^ k := by
          rw [← Nat.centralBinom_eq_two_mul_choose]; exact Nat.centralBinom_le_four_pow k
        dsimp only [a]; exact_mod_cast hnat
      have h2 : a (m - k) ≤ (4 : ℝ) ^ (m - k) := by
        have hnat : (2 * (m - k)).choose (m - k) ≤ 4 ^ (m - k) := by
          rw [← Nat.centralBinom_eq_two_mul_choose]; exact Nat.centralBinom_le_four_pow (m - k)
        dsimp only [a]; exact_mod_cast hnat
      calc a k * a (m - k) ≤ (4 : ℝ) ^ k * (4 : ℝ) ^ (m - k) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (4 : ℝ) ^ (k + (m - k)) := by rw [← pow_add]
        _ = (4 : ℝ) ^ m := by rw [Nat.add_sub_of_le hkm]
    have hm2 : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
      have hnat : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      exact_mod_cast hnat
    calc c m ≤ ∑ _ ∈ Finset.range (m + 1), (4 : ℝ) ^ m := Finset.sum_le_sum hterm
      _ = ((m + 1 : ℕ) : ℝ) * (4 : ℝ) ^ m := by simp
      _ ≤ (2 : ℝ) ^ m * (4 : ℝ) ^ m := mul_le_mul_of_nonneg_right hm2 (by positivity)
      _ = (8 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  have hc_sum : ∀ x : ℝ, |x| < 1 / 8 → Summable (fun m : ℕ ↦ |c m| * |x| ^ m) := fun x hx ↦ by
    have hgeom : Summable (fun m : ℕ ↦ (8 * |x|) ^ m) :=
      summable_geometric_of_lt_one (by positivity) (by linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hgeom
    calc |c m| * |x| ^ m ≤ (8 : ℝ) ^ m * |x| ^ m :=
          mul_le_mul_of_nonneg_right (hc_le m) (by positivity)
      _ = (8 * |x|) ^ m := (mul_pow 8 |x| m).symm
  have hd_sum : ∀ x : ℝ, |x| < 1 / 8 → Summable (fun m : ℕ ↦ |d m| * |x| ^ m) := fun x hx ↦ by
    have hgeom : Summable (fun m : ℕ ↦ (4 * |x|) ^ m) :=
      summable_geometric_of_lt_one (by positivity) (by linarith)
    refine hgeom.congr fun m ↦ ?_
    dsimp only [d]
    rw [abs_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ m), mul_pow]
  have heq_tsum : ∀ x : ℝ, |x| < 1 / 8 →
      (∑' m : ℕ, c m * x ^ m) = ∑' m : ℕ, d m * x ^ m := fun x hx ↦ by
    have hx4 : |x| < 1 / 4 := by linarith
    have hs := summable_centralBinom_mul_pow hx4
    have hpair_sum : Summable (fun z : ℕ × ℕ ↦
        (((2 * z.1).choose z.1 : ℝ) * x ^ z.1) * (((2 * z.2).choose z.2 : ℝ) * x ^ z.2)) := by
      refine (hs.norm.mul_of_nonneg hs.norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
        |>.of_norm_bounded fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    have hsq1 : (∑' m : ℕ, c m * x ^ m) = (1 / Real.sqrt (1 - 4 * x)) ^ 2 := by
      rw [sq, ← tsum_centralBinom_mul_pow hx4, hs.tsum_mul_tsum_eq_tsum_sum_range hs hpair_sum]
      refine tsum_congr fun m ↦ ?_
      dsimp only [c]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k + (m - k) = m := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      calc a k * a (m - k) * x ^ m
          = (a k * a (m - k)) * (x ^ k * x ^ (m - k)) := by rw [← pow_add, hkm]
        _ = (a k * x ^ k) * (a (m - k) * x ^ (m - k)) := by ring
    have hpos : 0 < 1 - 4 * x := by have := abs_lt.mp hx; linarith
    have hgeom4 : (∑' m : ℕ, d m * x ^ m) = 1 / (1 - 4 * x) := by
      have hg := tsum_geometric_of_abs_lt_one (r := 4 * x) (by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith)
      rw [one_div]
      refine (tsum_congr fun m ↦ ?_).trans hg
      dsimp only [d]; rw [mul_pow]
    rw [hsq1, div_pow, one_pow, Real.sq_sqrt hpos.le, hgeom4]
  have hres := powerSeries_coeff_eq_of_tsum_eq hc_sum hd_sum heq_tsum n
  dsimp only [c, d, a] at hres
  exact_mod_cast hres

end CentralBinomSeries

/-! ### Casazza–Kalton power series and projection refinement -/

section CasazzaKalton

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma opNorm_pow_le_of_le {T : X →L[𝕜] X} {θ : ℝ} (hTθ : ‖T‖ ≤ θ) (m : ℕ) :
    ‖T ^ m‖ ≤ θ ^ m := by
  have hθ0 : 0 ≤ θ := (norm_nonneg T).trans hTθ
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
    rw [pow_succ, pow_succ]
    calc ‖T ^ m * T‖ ≤ ‖T ^ m‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ θ ^ m * θ := mul_le_mul ih hTθ (norm_nonneg T) (pow_nonneg hθ0 m)

/-- The Casazza–Kalton power series $S(T) = \sum_{m=0}^\infty \binom{2m}{m} (T - T^2)^m$ in
`X →L[𝕜] X`. -/
noncomputable def casazzaKaltonSeries (T : X →L[𝕜] X) : X →L[𝕜] X :=
  ∑' m : ℕ, ((2 * m).choose m : 𝕜) • (T - T ^ 2) ^ m

/-- The Casazza–Kalton corrected operator $P(T) = \frac{1}{2}(1 - (1 - 2T) S(T))$ in
`X →L[𝕜] X`. -/
noncomputable def casazzaKaltonProj (T : X →L[𝕜] X) : X →L[𝕜] X :=
  (1 / 2 : 𝕜) • (1 - (1 - (2 : 𝕜) • T) * casazzaKaltonSeries T)

private noncomputable def casazzaKaltonTail (T : X →L[𝕜] X) : X →L[𝕜] X :=
  ∑' m : ℕ, ((2 * (m + 1)).choose (m + 1) : 𝕜) • (T - T ^ 2) ^ (m + 1)

private noncomputable def casazzaKaltonQuotient (T : X →L[𝕜] X) : X →L[𝕜] X :=
  ∑' m : ℕ, ((2 * (m + 1)).choose (m + 1) : 𝕜) • (T - T ^ 2) ^ m

omit [CompleteSpace X] in
private lemma summable_norm_casazzaKalton_term {T : X →L[𝕜] X} {θ : ℝ}
    (hTθ : ‖T - T ^ 2‖ ≤ θ) (hθ : θ < 1 / 4) :
    Summable (fun m : ℕ ↦ ‖((2 * m).choose m : 𝕜) • (T - T ^ 2) ^ m‖) := by
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hTθ
  have hbound : Summable (fun m : ℕ ↦ ((2 * m).choose m : ℝ) * θ ^ m) :=
    summable_centralBinom_mul_pow (r := θ) (by rw [abs_of_nonneg hθ0]; exact hθ)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hbound
  rw [norm_smul, norm_natCast]
  exact mul_le_mul_of_nonneg_left (opNorm_pow_le_of_le hTθ m) (Nat.cast_nonneg _)

private lemma summable_casazzaKalton_term {T : X →L[𝕜] X} {θ : ℝ}
    (hTθ : ‖T - T ^ 2‖ ≤ θ) (hθ : θ < 1 / 4) :
    Summable (fun m : ℕ ↦ ((2 * m).choose m : 𝕜) • (T - T ^ 2) ^ m) :=
  (summable_norm_casazzaKalton_term hTθ hθ).of_norm

private lemma summable_casazzaKaltonQuotient_term {T : X →L[𝕜] X} {θ : ℝ}
    (hTθ : ‖T - T ^ 2‖ ≤ θ) (hθ : θ < 1 / 4) :
    Summable (fun m : ℕ ↦ ((2 * (m + 1)).choose (m + 1) : 𝕜) • (T - T ^ 2) ^ m) := by
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hTθ
  have hgeom : Summable (fun m : ℕ ↦ (4 : ℝ) * (4 * θ) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left 4
  refine Summable.of_norm_bounded hgeom fun m ↦ ?_
  rw [norm_smul, norm_natCast]
  have hcb : ((2 * (m + 1)).choose (m + 1) : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by
    have hnat := Nat.centralBinom_le_four_pow (m + 1)
    rw [Nat.centralBinom_eq_two_mul_choose] at hnat
    exact_mod_cast hnat
  calc ((2 * (m + 1)).choose (m + 1) : ℝ) * ‖(T - T ^ 2) ^ m‖
      ≤ (4 : ℝ) ^ (m + 1) * θ ^ m :=
        mul_le_mul hcb (opNorm_pow_le_of_le hTθ m) (norm_nonneg _) (by positivity)
    _ = (4 : ℝ) * (4 * θ) ^ m := by rw [pow_succ', mul_pow]; ring

omit [CompleteSpace X] in
private lemma norm_casazzaKaltonSeries_le {T : X →L[𝕜] X} {θ : ℝ}
    (hTθ : ‖T - T ^ 2‖ ≤ θ) (hθ : θ < 1 / 4) :
    ‖casazzaKaltonSeries T‖ ≤ 1 / Real.sqrt (1 - 4 * θ) := by
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hTθ
  have hsum := summable_norm_casazzaKalton_term hTθ hθ
  have hbound : Summable (fun m : ℕ ↦ ((2 * m).choose m : ℝ) * θ ^ m) :=
    summable_centralBinom_mul_pow (r := θ) (by rw [abs_of_nonneg hθ0]; exact hθ)
  calc ‖casazzaKaltonSeries T‖
      ≤ ∑' m : ℕ, ‖((2 * m).choose m : 𝕜) • (T - T ^ 2) ^ m‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' m : ℕ, ((2 * m).choose m : ℝ) * θ ^ m := hsum.tsum_le_tsum (fun m ↦ by
        rw [norm_smul, norm_natCast]
        exact mul_le_mul_of_nonneg_left (opNorm_pow_le_of_le hTθ m) (Nat.cast_nonneg _))
        hbound
    _ = 1 / Real.sqrt (1 - 4 * θ) :=
        tsum_centralBinom_mul_pow (r := θ) (by rw [abs_of_nonneg hθ0]; exact hθ)

private lemma casazzaKaltonSeries_sq {T : X →L[𝕜] X} {θ : ℝ}
    (hTθ : ‖T - T ^ 2‖ ≤ θ) (hθ : θ < 1 / 4) :
    casazzaKaltonSeries T ^ 2 = ∑' n : ℕ, ((4 : 𝕜) • (T - T ^ 2)) ^ n := by
  have hsum := summable_norm_casazzaKalton_term hTθ hθ
  have hterm_sum := summable_casazzaKalton_term hTθ hθ
  have hpair_sum : Summable (fun z : ℕ × ℕ ↦
      (((2 * z.1).choose z.1 : 𝕜) • (T - T ^ 2) ^ z.1) *
        (((2 * z.2).choose z.2 : 𝕜) • (T - T ^ 2) ^ z.2)) := by
    refine (hsum.mul_of_nonneg hsum (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
      |>.of_norm_bounded fun z ↦ ContinuousLinearMap.opNorm_comp_le _ _
  rw [sq, casazzaKaltonSeries,
    hterm_sum.tsum_mul_tsum_eq_tsum_sum_range hterm_sum hpair_sum]
  refine tsum_congr fun n ↦ ?_
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (((2 * k).choose k : 𝕜) • (T - T ^ 2) ^ k) *
        (((2 * (n - k)).choose (n - k) : 𝕜) • (T - T ^ 2) ^ (n - k)) =
      (((2 * k).choose k * (2 * (n - k)).choose (n - k) : ℕ) : 𝕜) • (T - T ^ 2) ^ n := by
    intro k hk
    have hkn : k + (n - k) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    rw [smul_mul_smul_comm, ← pow_add, hkn, Nat.cast_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  have hv : (∑ k ∈ Finset.range (n + 1),
      (((2 * k).choose k * (2 * (n - k)).choose (n - k) : ℕ) : 𝕜)) = (4 : 𝕜) ^ n := by
    exact_mod_cast centralBinom_vandermonde n
  rw [hv, smul_pow]

private lemma one_sub_four_mul_casazzaKaltonSeries_sq {T : X →L[𝕜] X} {θ : ℝ}
    (hTθ : ‖T - T ^ 2‖ ≤ θ) (hθ : θ < 1 / 4) :
    (1 - (4 : 𝕜) • (T - T ^ 2)) * casazzaKaltonSeries T ^ 2 = 1 := by
  rw [casazzaKaltonSeries_sq hTθ hθ]
  let A : X →L[𝕜] X := (4 : 𝕜) • (T - T ^ 2)
  have hA : ‖A‖ < 1 := by
    rw [norm_smul, show ‖(4 : 𝕜)‖ = 4 by norm_num]
    linarith
  have hgeom : Summable (fun n : ℕ ↦ A ^ n) := summable_geometric_of_norm_lt_one hA
  have h1 : (1 - A) * ∑' n : ℕ, A ^ n =
      (∑' n : ℕ, A ^ n) - ∑' n : ℕ, A ^ (n + 1) := by
    rw [sub_mul, one_mul, ← hgeom.tsum_mul_left]
    congr 1
    exact tsum_congr fun n ↦ (pow_succ' A n).symm
  rw [h1, hgeom.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]

private lemma isIdempotentElem_casazzaKaltonProj {T : X →L[𝕜] X} {θ : ℝ}
    (hTθ : ‖T - T ^ 2‖ ≤ θ) (hθ : θ < 1 / 4) :
    IsIdempotentElem (casazzaKaltonProj T) := by
  let B : X →L[𝕜] X := 1 - (2 : 𝕜) • T
  have hcomm : Commute B (casazzaKaltonSeries T) := by
    refine Commute.tsum_right _ fun m ↦ ?_
    refine Commute.smul_right (Commute.pow_right ?_ m) _
    ext x
    simp [B, sq, sub_mul, mul_sub, smul_sub]
    module
  have hB2 : B ^ 2 = 1 - (4 : 𝕜) • (T - T ^ 2) := by
    ext x
    simp [B, sq, sub_mul, mul_sub, smul_sub]
    module
  have hBS2 : (B * casazzaKaltonSeries T) ^ 2 = 1 := by
    rw [hcomm.mul_pow, hB2, one_sub_four_mul_casazzaKaltonSeries_sq hTθ hθ]
  change casazzaKaltonProj T * casazzaKaltonProj T = casazzaKaltonProj T
  have hproj : casazzaKaltonProj T = (1 / 2 : 𝕜) • (1 - B * casazzaKaltonSeries T) := rfl
  rw [hproj, smul_mul_smul_comm]
  have hsq : (1 - B * casazzaKaltonSeries T) * (1 - B * casazzaKaltonSeries T) =
      (2 : 𝕜) • (1 - B * casazzaKaltonSeries T) := by
    have hcalc : (1 - B * casazzaKaltonSeries T) * (1 - B * casazzaKaltonSeries T) =
        1 - (B * casazzaKaltonSeries T) - (B * casazzaKaltonSeries T) +
          (B * casazzaKaltonSeries T) ^ 2 := by
      rw [sq]; noncomm_ring
    rw [hcalc, hBS2]
    ext x; simp [two_smul]; module
  rw [hsq, smul_smul]
  norm_num

private lemma casazzaKaltonSeries_eq_one_add_tail {T : X →L[𝕜] X} {θ : ℝ}
    (hTθ : ‖T - T ^ 2‖ ≤ θ) (hθ : θ < 1 / 4) :
    casazzaKaltonSeries T = 1 + casazzaKaltonTail T := by
  have hsum := summable_casazzaKalton_term hTθ hθ
  rw [casazzaKaltonSeries, hsum.tsum_eq_zero_add]
  simp [casazzaKaltonTail]

private lemma casazzaKaltonProj_eq_add_tail {T : X →L[𝕜] X} {θ : ℝ}
    (hTθ : ‖T - T ^ 2‖ ≤ θ) (hθ : θ < 1 / 4) :
    casazzaKaltonProj T = T + (1 / 2 : 𝕜) • (((2 : 𝕜) • T - 1) * casazzaKaltonTail T) := by
  rw [casazzaKaltonProj, casazzaKaltonSeries_eq_one_add_tail hTθ hθ]
  ext x
  simp [mul_add, sub_mul, add_sub, smul_add, smul_sub]
  module

omit [CompleteSpace X] in
private lemma norm_casazzaKaltonTail_le {T : X →L[𝕜] X} {θ : ℝ}
    (hTθ : ‖T - T ^ 2‖ ≤ θ) (hθ : θ < 1 / 4) :
    ‖casazzaKaltonTail T‖ ≤ 1 / Real.sqrt (1 - 4 * θ) - 1 := by
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hTθ
  have hsum_norm := summable_norm_casazzaKalton_term hTθ hθ
  have htail_norm :
      Summable (fun m : ℕ ↦ ‖((2 * (m + 1)).choose (m + 1) : 𝕜) • (T - T ^ 2) ^ (m + 1)‖) :=
    (summable_nat_add_iff 1).mpr hsum_norm
  have hbound_full : Summable (fun m : ℕ ↦ ((2 * m).choose m : ℝ) * θ ^ m) :=
    summable_centralBinom_mul_pow (r := θ) (by rw [abs_of_nonneg hθ0]; exact hθ)
  have hbound_tail : Summable (fun m : ℕ ↦ ((2 * (m + 1)).choose (m + 1) : ℝ) * θ ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hbound_full
  have htsum_tail : (∑' m : ℕ, ((2 * (m + 1)).choose (m + 1) : ℝ) * θ ^ (m + 1)) =
      1 / Real.sqrt (1 - 4 * θ) - 1 := by
    have hsplit := hbound_full.tsum_eq_zero_add
    rw [tsum_centralBinom_mul_pow (r := θ) (by rw [abs_of_nonneg hθ0]; exact hθ)] at hsplit
    simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at hsplit
    linarith
  calc ‖casazzaKaltonTail T‖
      ≤ ∑' m : ℕ, ‖((2 * (m + 1)).choose (m + 1) : 𝕜) • (T - T ^ 2) ^ (m + 1)‖ :=
        norm_tsum_le_tsum_norm htail_norm
    _ ≤ ∑' m : ℕ, ((2 * (m + 1)).choose (m + 1) : ℝ) * θ ^ (m + 1) :=
        htail_norm.tsum_le_tsum (fun m ↦ by
          rw [norm_smul, norm_natCast]
          exact mul_le_mul_of_nonneg_left (opNorm_pow_le_of_le hTθ (m + 1)) (Nat.cast_nonneg _))
          hbound_tail
    _ = 1 / Real.sqrt (1 - 4 * θ) - 1 := htsum_tail

private lemma casazzaKaltonTail_eq_mul_quotient {T : X →L[𝕜] X} {θ : ℝ}
    (hTθ : ‖T - T ^ 2‖ ≤ θ) (hθ : θ < 1 / 4) :
    casazzaKaltonTail T = (T - T ^ 2) * casazzaKaltonQuotient T := by
  have hquot := summable_casazzaKaltonQuotient_term hTθ hθ
  rw [casazzaKaltonQuotient, ← hquot.tsum_mul_left (T - T ^ 2)]
  refine tsum_congr fun m ↦ ?_
  rw [mul_smul_comm, ← pow_succ']

private lemma casazzaKaltonTail_eq_quotient_mul {T : X →L[𝕜] X} {θ : ℝ}
    (hTθ : ‖T - T ^ 2‖ ≤ θ) (hθ : θ < 1 / 4) :
    casazzaKaltonTail T = casazzaKaltonQuotient T * (T - T ^ 2) := by
  have hquot := summable_casazzaKaltonQuotient_term hTθ hθ
  rw [casazzaKaltonQuotient, ← hquot.tsum_mul_right (T - T ^ 2)]
  refine tsum_congr fun m ↦ ?_
  rw [smul_mul_assoc, ← pow_succ]

/-- **Quantitative Casazza–Kalton projection refinement**: if `T : X →L[𝕜] X` on a Banach space `X`
satisfies `‖T - T ^ 2‖ ≤ θ` with `θ < 1 / 4`, then `P = casazzaKaltonProj T` is a continuous
projection fixing every fixed point of `T`, mapping into `LinearMap.range (T : X →ₗ[𝕜] X)`, and
satisfying `‖P‖ ≤ (1 / 2) * (1 + (1 + 2 * ‖T‖) / Real.sqrt (1 - 4 * θ))` and
`‖P - T‖ ≤ (1 / 2) * (2 * ‖T‖ + 1) * (1 / Real.sqrt (1 - 4 * θ) - 1)`. -/
theorem exists_projection_of_norm_sub_sq_le {T : X →L[𝕜] X} {θ : ℝ}
    (hTθ : ‖T - T ^ 2‖ ≤ θ) (hθ : θ < 1 / 4) :
    ∃ P : X →L[𝕜] X,
      IsIdempotentElem P ∧
      (∀ x : X, T x = x → x ∈ LinearMap.range (P : X →ₗ[𝕜] X)) ∧
      LinearMap.range (P : X →ₗ[𝕜] X) ≤ LinearMap.range (T : X →ₗ[𝕜] X) ∧
      ‖P‖ ≤ (1 / 2 : ℝ) * (1 + (1 + 2 * ‖T‖) / Real.sqrt (1 - 4 * θ)) ∧
      ‖P - T‖ ≤ (1 / 2 : ℝ) * (2 * ‖T‖ + 1) * (1 / Real.sqrt (1 - 4 * θ) - 1) := by
  let P := casazzaKaltonProj T
  have hP_idem : IsIdempotentElem P := isIdempotentElem_casazzaKaltonProj hTθ hθ
  have hP_tail := casazzaKaltonProj_eq_add_tail hTθ hθ
  have htail_L := casazzaKaltonTail_eq_mul_quotient hTθ hθ
  have htail_R := casazzaKaltonTail_eq_quotient_mul hTθ hθ
  have hfactor : T - T ^ 2 = T * (1 - T) := by
    ext x; simp [sq, mul_sub]
  have hfactorR : T - T ^ 2 = (1 - T) * T := by
    ext x; simp [sq, sub_mul]
  have hhalf_norm : ‖(1 / 2 : 𝕜)‖ = 1 / 2 := by
    rw [one_div, norm_inv]
    norm_num
  have htwo_norm : ‖(2 : 𝕜)‖ = 2 := by norm_num
  refine ⟨P, hP_idem, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1Tx : (1 - T) x = 0 := by
      change x - T x = 0; rw [hx, sub_self]
    have htail_x : casazzaKaltonTail T x = 0 := by
      rw [htail_R, hfactorR]
      change casazzaKaltonQuotient T ((1 - T) (T x)) = 0
      rw [hx, h1Tx, map_zero]
    have hPx : P x = x := by
      dsimp only [P]
      rw [hP_tail]
      change T x + (1 / 2 : 𝕜) • (((2 : 𝕜) • T - 1) (casazzaKaltonTail T x)) = x
      rw [htail_x, map_zero, smul_zero, add_zero, hx]
    exact ⟨x, hPx⟩
  · rintro _ ⟨x, rfl⟩
    change casazzaKaltonProj T x ∈ LinearMap.range (T : X →ₗ[𝕜] X)
    rw [hP_tail, htail_L, hfactor]
    have hcommT : ((2 : 𝕜) • T - 1) * T = T * ((2 : 𝕜) • T - 1) := by
      ext z; simp [sub_mul, mul_sub]
    refine ⟨x + (1 / 2 : 𝕜) • (((2 : 𝕜) • T - 1) ((1 - T) (casazzaKaltonQuotient T x))), ?_⟩
    have heval : (((2 : 𝕜) • T - 1) * (T * (1 - T) * casazzaKaltonQuotient T)) x =
        T (((2 : 𝕜) • T - 1) ((1 - T) (casazzaKaltonQuotient T x))) := by
      have hassoc : ((2 : 𝕜) • T - 1) * (T * (1 - T) * casazzaKaltonQuotient T) =
          T * (((2 : 𝕜) • T - 1) * ((1 - T) * casazzaKaltonQuotient T)) := by
        rw [← mul_assoc, ← mul_assoc, hcommT]; simp only [mul_assoc]
      rw [hassoc]; rfl
    change T (x + (1 / 2 : 𝕜) • (((2 : 𝕜) • T - 1) ((1 - T) (casazzaKaltonQuotient T x)))) =
      T x + (1 / 2 : 𝕜) • (((2 : 𝕜) • T - 1) *
        (T * (1 - T) * casazzaKaltonQuotient T)) x
    rw [heval, map_add, map_smul]
  · have h12T : ‖1 - (2 : 𝕜) • T‖ ≤ 1 + 2 * ‖T‖ := by
      calc ‖1 - (2 : 𝕜) • T‖ ≤ ‖(1 : X →L[𝕜] X)‖ + ‖(2 : 𝕜) • T‖ := norm_sub_le _ _
        _ ≤ 1 + 2 * ‖T‖ := by
            gcongr
            · exact ContinuousLinearMap.norm_id_le
            · rw [norm_smul, htwo_norm]
    have hS_le := norm_casazzaKaltonSeries_le hTθ hθ
    dsimp only [P, casazzaKaltonProj]
    rw [norm_smul, hhalf_norm]
    have h1 : ‖1 - (1 - (2 : 𝕜) • T) * casazzaKaltonSeries T‖ ≤
        1 + (1 + 2 * ‖T‖) * (1 / Real.sqrt (1 - 4 * θ)) := by
      calc ‖1 - (1 - (2 : 𝕜) • T) * casazzaKaltonSeries T‖
          ≤ ‖(1 : X →L[𝕜] X)‖ + ‖(1 - (2 : 𝕜) • T) * casazzaKaltonSeries T‖ := norm_sub_le _ _
        _ ≤ 1 + ‖1 - (2 : 𝕜) • T‖ * ‖casazzaKaltonSeries T‖ := by
            gcongr
            · exact ContinuousLinearMap.norm_id_le
            · exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 + (1 + 2 * ‖T‖) * (1 / Real.sqrt (1 - 4 * θ)) := by
            gcongr
    have hmul_div : (1 + 2 * ‖T‖) * (1 / Real.sqrt (1 - 4 * θ)) =
        (1 + 2 * ‖T‖) / Real.sqrt (1 - 4 * θ) := mul_one_div _ _
    linarith
  · have h2T1 : ‖(2 : 𝕜) • T - 1‖ ≤ 2 * ‖T‖ + 1 := by
      calc ‖(2 : 𝕜) • T - 1‖ ≤ ‖(2 : 𝕜) • T‖ + ‖(1 : X →L[𝕜] X)‖ := norm_sub_le _ _
        _ ≤ 2 * ‖T‖ + 1 := by
            gcongr
            · rw [norm_smul, htwo_norm]
            · exact ContinuousLinearMap.norm_id_le
    have hPT : P - T = (1 / 2 : 𝕜) • (((2 : 𝕜) • T - 1) * casazzaKaltonTail T) := by
      dsimp only [P]
      rw [hP_tail]
      exact add_sub_cancel_left T _
    rw [hPT, norm_smul, hhalf_norm]
    have htail_le := norm_casazzaKaltonTail_le hTθ hθ
    have htail_nonneg : 0 ≤ 1 / Real.sqrt (1 - 4 * θ) - 1 :=
      (norm_nonneg _).trans htail_le
    calc (1 / 2 : ℝ) * ‖((2 : 𝕜) • T - 1) * casazzaKaltonTail T‖
        ≤ (1 / 2 : ℝ) * (‖(2 : 𝕜) • T - 1‖ * ‖casazzaKaltonTail T‖) := by
            gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 / 2 : ℝ) * ((2 * ‖T‖ + 1) * (1 / Real.sqrt (1 - 4 * θ) - 1)) := by
            gcongr
      _ = (1 / 2 : ℝ) * (2 * ‖T‖ + 1) * (1 / Real.sqrt (1 - 4 * θ) - 1) := by ring

/-- **Refined Casazza–Kalton projection lemma (Lemma 2.7)**: given `lam ≥ 0`, `eps > 0`, and
`T : X →L[𝕜] X` with `‖T‖ ≤ lam` and `‖T - T ^ 2‖ ≤ casazzaKaltonTheta lam eps`, there exists
a continuous projection `P : X →L[𝕜] X` satisfying all four properties of Lemma 2.7. -/
theorem exists_theta_projection_casazzaKalton {T : X →L[𝕜] X} {lam eps : ℝ}
    (hT_lam : ‖T‖ ≤ lam) (heps : 0 < eps)
    (hT_theta : ‖T - T ^ 2‖ ≤ casazzaKaltonTheta lam eps) :
    ∃ P : X →L[𝕜] X,
      IsIdempotentElem P ∧
      (∀ x : X, T x = x → x ∈ LinearMap.range (P : X →ₗ[𝕜] X)) ∧
      LinearMap.range (P : X →ₗ[𝕜] X) ≤ LinearMap.range (T : X →ₗ[𝕜] X) ∧
      (∀ x : X, ‖x‖ ≤ 1 → ‖T x - x‖ < eps / 2 → ‖P x - x‖ < eps) ∧
      ‖P‖ ≤ (1 / 2 : ℝ) * (1 + (1 + 2 * ‖T‖) / Real.sqrt (1 - 4 * casazzaKaltonTheta lam eps)) ∧
      ‖P - T‖ ≤ (1 / 2 : ℝ) * (2 * ‖T‖ + 1) *
        (1 / Real.sqrt (1 - 4 * casazzaKaltonTheta lam eps) - 1) := by
  set θ := casazzaKaltonTheta lam eps
  have hθ_lt : θ < 1 / 4 := casazzaKaltonTheta_lt_quarter lam heps
  obtain ⟨P, hP_idem, hP_fix, hP_range, hP_norm, hPT_norm⟩ :=
    exists_projection_of_norm_sub_sq_le hT_theta hθ_lt
  have hPT_half : ‖P - T‖ ≤ eps / 2 := by
    have hlam0 : ‖T‖ ≤ max lam 0 := hT_lam.trans (le_max_left lam 0)
    have hsqrt_ge : 0 ≤ 1 / Real.sqrt (1 - 4 * θ) - 1 := by
      have h14 : 0 < 1 - 4 * θ := by linarith
      have hsq : Real.sqrt (1 - 4 * θ) ≤ 1 := by
        calc Real.sqrt (1 - 4 * θ) ≤ Real.sqrt 1 :=
              Real.sqrt_le_sqrt (by have := casazzaKaltonTheta_pos lam heps; linarith)
          _ = 1 := Real.sqrt_one
      have hrt_pos : 0 < Real.sqrt (1 - 4 * θ) := Real.sqrt_pos.mpr h14
      have : 1 ≤ 1 / Real.sqrt (1 - 4 * θ) := (one_le_div hrt_pos).mpr hsq
      linarith
    calc ‖P - T‖
        ≤ (1 / 2 : ℝ) * (2 * ‖T‖ + 1) * (1 / Real.sqrt (1 - 4 * θ) - 1) := hPT_norm
      _ ≤ (1 / 2 : ℝ) * (2 * max lam 0 + 1) * (1 / Real.sqrt (1 - 4 * θ) - 1) := by gcongr
      _ ≤ eps / 2 := casazzaKaltonTheta_bound heps le_rfl
  refine ⟨P, hP_idem, hP_fix, hP_range, fun x hx1 hTx ↦ ?_, hP_norm, hPT_norm⟩
  calc ‖P x - x‖
      ≤ ‖P x - T x‖ + ‖T x - x‖ := by
        have h := norm_add_le (P x - T x) (T x - x)
        simpa [sub_add_sub_cancel] using h
    _ ≤ ‖P - T‖ * ‖x‖ + ‖T x - x‖ := by gcongr; exact (P - T).le_opNorm x
    _ ≤ (eps / 2) * 1 + ‖T x - x‖ := by gcongr
    _ < eps / 2 + eps / 2 := by linarith
    _ = eps := add_halves eps

/-- **Approximate-operator criterion for `HasFilterPiProperty` (Corollary 2.8)**: given a filter
`F ≤ Filter.cofinite` on `ℕ`, a sequence `x : ℕ → X`, scalars `lam : ℕ → ℝ` with `1 ≤ lam n`,
and finite-rank operators `T : ℕ → X →L[𝕜] X` with `‖T n‖ ≤ lam n` and
`‖T n - (T n) ^ 2‖ ≤ casazzaKaltonTheta (lam n) (1 / ((n : ℝ) + 1))` such that every `x₀ ∈ B_X`
and `ε > 0` admit `A ∈ F` where each `n ∈ A` has some `i : ℕ` with
`‖x₀ - x i‖ ≤ ε / (12 * lam n)` and `‖x i - T n (x i)‖ ≤ ε / 4`, the Banach space `X` has the
`F`-$\pi$-property. -/
theorem hasFilterPiProperty_of_casazzaKalton
    {F : Filter ℕ} (hF : F ≤ Filter.cofinite) {x : ℕ → X} {lam : ℕ → ℝ}
    (hlam : ∀ n : ℕ, 1 ≤ lam n) {T : ℕ → X →L[𝕜] X}
    (hT_fin : ∀ n : ℕ, FiniteDimensional 𝕜 (LinearMap.range (T n : X →ₗ[𝕜] X)))
    (hT_norm : ∀ n : ℕ, ‖T n‖ ≤ lam n)
    (hT_sq : ∀ n : ℕ,
      ‖T n - (T n) ^ 2‖ ≤ casazzaKaltonTheta (lam n) (1 / ((n : ℝ) + 1)))
    (happrox : ∀ (y : X), ‖y‖ ≤ 1 → ∀ {ε : ℝ}, 0 < ε →
      ∃ A ∈ F, ∀ n ∈ A, ∃ i : ℕ,
        ‖y - x i‖ ≤ ε / (12 * lam n) ∧ ‖x i - T n (x i)‖ ≤ ε / 4) :
    HasFilterPiProperty 𝕜 F X := by
  have hproj : ∀ n : ℕ, ∃ P : X →L[𝕜] X,
      IsFiniteRankProjection P ∧
      ‖P‖ ≤ (1 / 2 : ℝ) * (1 + (1 + 2 * ‖T n‖) /
        Real.sqrt (1 - 4 * casazzaKaltonTheta (lam n) (1 / ((n : ℝ) + 1)))) ∧
      ‖P - T n‖ ≤ 1 / (2 * ((n : ℝ) + 1)) := fun n ↦ by
    have heps_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨P, hP_idem, _, hP_range, _, hP_norm, hPT_norm⟩ :=
      exists_theta_projection_casazzaKalton (hT_norm n) heps_n (hT_sq n)
    have hP_fin : FiniteDimensional 𝕜 (LinearMap.range (P : X →ₗ[𝕜] X)) := by
      have := hT_fin n
      exact Submodule.finiteDimensional_of_le hP_range
    have hlam0 : ‖T n‖ ≤ max (lam n) 0 := (hT_norm n).trans (le_max_left _ _)
    set θn := casazzaKaltonTheta (lam n) (1 / ((n : ℝ) + 1))
    have hθn_pos : 0 < θn := casazzaKaltonTheta_pos (lam n) heps_n
    have hθn_lt : θn < 1 / 4 := casazzaKaltonTheta_lt_quarter (lam n) heps_n
    have hsqrt_ge : 0 ≤ 1 / Real.sqrt (1 - 4 * θn) - 1 := by
      have h14 : 0 < 1 - 4 * θn := by linarith
      have hsq : Real.sqrt (1 - 4 * θn) ≤ 1 := by
        calc Real.sqrt (1 - 4 * θn) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
          _ = 1 := Real.sqrt_one
      have h1 : 1 ≤ 1 / Real.sqrt (1 - 4 * θn) := (one_le_div (Real.sqrt_pos.mpr h14)).mpr hsq
      linarith
    have hPT_le : ‖P - T n‖ ≤ 1 / (2 * ((n : ℝ) + 1)) := by
      calc ‖P - T n‖
          ≤ (1 / 2 : ℝ) * (2 * ‖T n‖ + 1) * (1 / Real.sqrt (1 - 4 * θn) - 1) := hPT_norm
        _ ≤ (1 / 2 : ℝ) * (2 * max (lam n) 0 + 1) * (1 / Real.sqrt (1 - 4 * θn) - 1) := by gcongr
        _ ≤ (1 / ((n : ℝ) + 1)) / 2 := casazzaKaltonTheta_bound heps_n le_rfl
        _ = 1 / (2 * ((n : ℝ) + 1)) := by field_simp
    exact ⟨P, ⟨hP_idem, hP_fin⟩, hP_norm, hPT_le⟩
  choose P hP_proj hP_norm hPT_norm using hproj
  refine ⟨P, hP_proj, fun z ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  by_cases hz0 : z = 0
  · subst hz0
    filter_upwards with n
    simpa using hε
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let y : X := ((‖z‖⁻¹ : ℝ) : 𝕜) • z
    have hy1 : ‖y‖ ≤ 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hz_pos),
        inv_mul_cancel₀ hz_pos.ne']
    let δ : ℝ := ε / ‖z‖
    have hδ : 0 < δ := div_pos hε hz_pos
    obtain ⟨A, hAF, hA⟩ := happrox y hy1 hδ
    have hcof : {n : ℕ | (1 / (2 * ((n : ℝ) + 1))) * (1 + δ / 12) < δ / 4} ∈ F := by
      refine hF (Nat.cofinite_eq_atTop.symm ▸ ?_)
      have ht : Filter.Tendsto (fun n : ℕ ↦ (1 / (2 * ((n : ℝ) + 1))) * (1 + δ / 12))
          Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)))
            Filter.atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
        rw [mul_zero] at h1
        have h2 := h1.mul_const (1 + δ / 12)
        rw [zero_mul] at h2
        refine h2.congr fun n ↦ ?_
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn1]
      exact ht.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hAF, hcof] with n hnA hn_small
    obtain ⟨i, hxi_y, hxi_T⟩ := hA n hnA
    have hlam_pos : 0 < lam n := lt_of_lt_of_le zero_lt_one (hlam n)
    have hxi_norm : ‖x i‖ ≤ 1 + δ / 12 := by
      have h1 : ‖x i‖ ≤ ‖x i - y‖ + ‖y‖ := by
        simpa [sub_add_cancel] using norm_add_le (x i - y) y
      have h2 : ‖y - x i‖ ≤ δ / 12 := by
        calc ‖y - x i‖ ≤ δ / (12 * lam n) := hxi_y
          _ ≤ δ / 12 := div_le_div_of_nonneg_left hδ.le (by positivity) (by linarith [hlam n])
      rw [norm_sub_rev] at h2
      linarith
    have hxi_P : ‖x i - P n (x i)‖ < δ / 2 := by
      have h1 : ‖x i - P n (x i)‖ ≤ ‖x i - T n (x i)‖ + ‖(T n - P n) (x i)‖ := by
        have htri := norm_add_le (x i - T n (x i)) ((T n - P n) (x i))
        have heq : x i - T n (x i) + (T n - P n) (x i) = x i - P n (x i) := by
          change x i - T n (x i) + (T n (x i) - P n (x i)) = x i - P n (x i); abel
        rwa [heq] at htri
      have h2 : ‖(T n - P n) (x i)‖ ≤ (1 / (2 * ((n : ℝ) + 1))) * (1 + δ / 12) := by
        calc ‖(T n - P n) (x i)‖ ≤ ‖T n - P n‖ * ‖x i‖ := (T n - P n).le_opNorm (x i)
          _ = ‖P n - T n‖ * ‖x i‖ := by rw [norm_sub_rev]
          _ ≤ (1 / (2 * ((n : ℝ) + 1))) * (1 + δ / 12) :=
              mul_le_mul (hPT_norm n) hxi_norm (norm_nonneg _) (by positivity)
      linarith [mem_ofPred_eq.mp hn_small]
    have hPn_le : 1 + ‖P n‖ ≤ 6 * lam n := by
      set θn := casazzaKaltonTheta (lam n) (1 / ((n : ℝ) + 1))
      have hθn_lt8 : θn < 1 / 8 := casazzaKaltonTheta_lt_eighth (lam n) (by positivity)
      have h14 : 1 / 2 < 1 - 4 * θn := by linarith
      have hsqrt_gt : 1 / 2 < Real.sqrt (1 - 4 * θn) := by
        have hsq : (1 / 2 : ℝ) ^ 2 < 1 - 4 * θn := by linarith
        have hrt := Real.sqrt_lt_sqrt (by positivity) hsq
        rwa [Real.sqrt_sq (by positivity)] at hrt
      have hnum : 1 + 2 * ‖T n‖ ≤ 3 * lam n := by linarith [hT_norm n, hlam n]
      have hdiv : (1 + 2 * ‖T n‖) / Real.sqrt (1 - 4 * θn) ≤ (3 * lam n) / (1 / 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hsqrt_gt.le
      have hP_bound := hP_norm n
      linarith [hlam n]
    have hy_P : ‖y - P n y‖ < δ := by
      have htri : ‖y - P n y‖ ≤ ‖y - x i‖ + ‖x i - P n (x i)‖ + ‖P n (x i - y)‖ := by
        have h1 : ‖(y - x i) + (x i - P n (x i)) + P n (x i - y)‖ ≤
            ‖y - x i‖ + ‖x i - P n (x i)‖ + ‖P n (x i - y)‖ := norm_add₃_le
        have heq : y - x i + (x i - P n (x i)) + P n (x i - y) = y - P n y := by
          rw [map_sub]; abel
        rwa [heq] at h1
      have hlip : ‖P n (x i - y)‖ ≤ ‖P n‖ * ‖y - x i‖ :=
        ((P n).le_opNorm (x i - y)).trans_eq (by rw [norm_sub_rev])
      have hprod : (1 + ‖P n‖) * ‖y - x i‖ ≤ δ / 2 := by
        calc (1 + ‖P n‖) * ‖y - x i‖
            ≤ (6 * lam n) * (δ / (12 * lam n)) :=
              mul_le_mul hPn_le hxi_y (norm_nonneg _) (by positivity)
          _ = δ / 2 := by field_simp [hlam_pos.ne']; ring
      linarith
    have hz_eq : P n z - z = ((‖z‖ : ℝ) : 𝕜) • (P n y - y) := by
      dsimp only [y]
      rw [map_smul, ← smul_sub, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hz_pos.ne',
        RCLike.ofReal_one, one_smul]
    rw [hz_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos hz_pos, norm_sub_rev]
    calc ‖z‖ * ‖y - P n y‖ < ‖z‖ * δ := mul_lt_mul_of_pos_left hy_P hz_pos
      _ = ε := mul_div_cancel₀ ε hz_pos.ne'

end CasazzaKalton

end Papers.arxiv_2508_21242

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Nagai, "Beyond the Euler--Mascheroni
   Constant: A Family of Functionals", arXiv:2509.22289 (v1), https://arxiv.org/abs/2509.22289.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22289.Defs
public import Papers.arxiv_2509_22289.Identities

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Umbral Generating Function for $g_n(x)$

This module formalizes Proposition 4 of `arXiv:2509.22289v1` (with corrected sign and domain):
for $0 < x < 1$ and $\|z\| < 1$,
$$\sum_{n=0}^{\infty} g_{n+1}(x)\,z^{n+1}
  = \frac{z}{1 - z}\log(2\pi x) + \frac{\log(1 - z)}{1 - z}
    - \int_0^1 \log(2\sin(\pi x u)) \frac{z}{(1 - z(1 - u))^2}\,du.$$

## Main declarations

* `Papers.arxiv_2509_22289.hasSum_g_mul_pow_complex`: complex generating function for $\|z\| < 1$.
* `Papers.arxiv_2509_22289.hasSum_g_mul_pow_real`: real generating function for $|z| < 1$.

## Source correspondence

* `backup00_beyond_gamma_v1.0.tex` (`arXiv:2509.22289v1`):
  - Proposition 4 (Generating function): `hasSum_g_mul_pow_complex`, `hasSum_g_mul_pow_real`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2509_22289

/-! ### Proposition 4: Umbral generating function -/

private lemma summable_nat_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    simp only [Finset.mem_singleton] at hn
    simp [hn]
  · have hrew_pt : ∀ n : ℕ,
        (((n + 1 : ℕ) : ℝ) + 1) * r ^ (n + 1) / (((n : ℝ) + 1) * r ^ n) =
          (1 + 1 / ((n : ℝ) + 1)) * r := by
      intro n
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [pow_succ]
      push_cast
      field_simp [hn1, hr_pos.ne']
    have hratio : Tendsto
        (fun n : ℕ ↦ ‖(((n + 1 : ℕ) : ℝ) + 1) * r ^ (n + 1)‖ / ‖((n : ℝ) + 1) * r ^ n‖)
        atTop (𝓝 r) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) * r) atTop (𝓝 r) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul_const r
      refine hlim.congr fun n ↦ ?_
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hrew_pt n]
    refine summable_of_ratio_test_tendsto_lt_one hr1 ?_ hratio
    filter_upwards with n
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    positivity

private lemma harmonic_cast_nonneg (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ k ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    positivity

private lemma harmonic_cast_le (n : ℕ) : (harmonic n : ℝ) ≤ (n : ℝ) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ k ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    push_cast
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
    linarith

private lemma hasSum_harmonic_succ_mul_pow {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (harmonic (n + 1) : ℂ) * z ^ (n + 1)) (-Complex.log (1 - z) / (1 - z)) := by
  have h1z_ne : (1 : ℂ) - z ≠ 0 := by
    intro h0
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [hz1, norm_one] at hz
    exact lt_irrefl 1 hz
  have hlog := Complex.hasSum_taylorSeries_neg_log' hz
  have hlim_log : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, z ^ (n + 1) / ((n + 1 : ℕ) : ℂ))
      atTop (𝓝 (-Complex.log (1 - z))) := by
    simpa using hlog.tendsto_sum_nat
  have htail_zero : Tendsto (fun N : ℕ ↦ (harmonic N : ℂ) * z ^ (N + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsumm : Summable fun N : ℕ ↦ (N : ℝ) * ‖z‖ ^ (N + 1) := by
      have hg : Summable fun N : ℕ ↦ ((N : ℝ) + 1) * ‖z‖ ^ N :=
        summable_nat_add_one_mul_pow (norm_nonneg z) hz
      refine (hg.mul_right ‖z‖).of_nonneg_of_le (fun _ ↦ by positivity) fun N ↦ ?_
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg z) N)) (norm_nonneg z)
    refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_) hsumm.tendsto_atTop_zero
    rw [norm_mul, Complex.norm_ratCast, norm_pow, abs_of_nonneg (harmonic_cast_nonneg N)]
    exact mul_le_mul_of_nonneg_right (harmonic_cast_le N) (pow_nonneg (norm_nonneg z) _)
  have htel : ∀ N : ℕ,
      (1 - z) * (∑ n ∈ Finset.range N, (harmonic (n + 1) : ℂ) * z ^ (n + 1)) =
        (∑ n ∈ Finset.range N, z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) -
          (harmonic N : ℂ) * z ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp [harmonic_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ,
        harmonic_succ N, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      push_cast
      have hN1 : ((N : ℂ) + 1) ≠ 0 := by
        exact_mod_cast (by omega : N + 1 ≠ 0)
      rw [pow_succ z (N + 1)]
      field_simp [hN1]
      ring
  have hprod_lim : Tendsto
      (fun N : ℕ ↦ (1 - z) * ∑ n ∈ Finset.range N, (harmonic (n + 1) : ℂ) * z ^ (n + 1))
      atTop (𝓝 (-Complex.log (1 - z))) := by
    have hsub := hlim_log.sub htail_zero
    rw [sub_zero] at hsub
    exact hsub.congr fun N ↦ (htel N).symm
  have hsum_lim : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (harmonic (n + 1) : ℂ) * z ^ (n + 1))
      atTop (𝓝 (-Complex.log (1 - z) / (1 - z))) := by
    have hdiv := hprod_lim.const_mul (1 - z)⁻¹
    rw [← inv_mul_eq_div]
    refine hdiv.congr fun N ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ h1z_ne, one_mul]
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · exact hsum_lim
  · have hsumm : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * ‖z‖ ^ (n + 1) :=
      ((summable_nat_add_one_mul_pow (norm_nonneg z) hz).mul_right ‖z‖).congr fun n ↦ by
        rw [pow_succ]; ring
    refine hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_mul, Complex.norm_ratCast, norm_pow, abs_of_nonneg (harmonic_cast_nonneg (n + 1))]
    have hle := harmonic_cast_le (n + 1)
    push_cast at hle
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg (norm_nonneg z) _)

private lemma hasSum_succ_mul_pow_complex {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * w ^ n) ((1 - w) ^ 2)⁻¹ := by
  have h1w_ne : (1 : ℂ) - w ≠ 0 := by
    intro h0
    have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
    rw [hw1, norm_one] at hw
    exact lt_irrefl 1 hw
  obtain ⟨r, hwr, hr1⟩ := exists_between hw
  have hr_pos : 0 < r := (norm_nonneg w).trans_lt hwr
  have hmajor : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n :=
    summable_nat_add_one_mul_pow hr_pos.le hr1
  have hd := hasDerivAt_tsum_of_isPreconnected
    (g := fun n (ζ : ℂ) ↦ ζ ^ (n + 1))
    (g' := fun n (ζ : ℂ) ↦ ((n + 1 : ℕ) : ℂ) * ζ ^ n)
    (u := fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n)
    hmajor Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun n ζ _ ↦ by simpa using hasDerivAt_pow (n + 1) ζ)
    (fun n ζ hζ ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hζ
      rw [norm_mul, Complex.norm_natCast, norm_pow]
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg ζ) hζ.le n) (by positivity))
    (Metric.mem_ball_self hr_pos) (by simp)
    (by rwa [Metric.mem_ball, dist_zero_right])
  have heq_on : Set.EqOn (fun ζ : ℂ ↦ ∑' n : ℕ, ζ ^ (n + 1)) (fun ζ : ℂ ↦ ζ / (1 - ζ))
      (Metric.ball 0 r) := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    have hζ1 : ‖ζ‖ < 1 := hζ.trans hr1
    have hg := (hasSum_geometric_of_norm_lt_one hζ1).mul_left ζ
    dsimp only
    rw [div_eq_mul_inv, ← hg.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ']
  have hd_rhs : HasDerivAt (fun ζ : ℂ ↦ ζ / (1 - ζ)) (((1 - w) ^ 2)⁻¹) w := by
    have h1 : HasDerivAt (fun ζ : ℂ ↦ 1 - ζ) (-1) w := by
      simpa using (hasDerivAt_id w).const_sub (1 : ℂ)
    have hdiv := (hasDerivAt_id w).div h1 h1w_ne
    refine hdiv.congr_deriv ?_
    dsimp only [id]
    field_simp [h1w_ne]
    ring
  have hw_mem : w ∈ Metric.ball (0 : ℂ) r := by rwa [Metric.mem_ball, dist_zero_right]
  have hval := (hd.congr_of_eventuallyEq
    (heq_on.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw_mem)).symm).unique hd_rhs
  have hsumm : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * w ^ n := by
    refine hmajor.of_norm_bounded fun n ↦ ?_
    rw [norm_mul, Complex.norm_natCast, norm_pow]
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwr.le n) (by positivity)
  rw [← hval]
  exact hsumm.hasSum

/-- Complex umbral generating function from Proposition 4 of `arXiv:2509.22289v1`
(sign-corrected): for $0 < x < 1$ and $z \in \mathbb{C}$ with $\|z\| < 1$,
$$\sum_{n=0}^{\infty} g_{n+1}(x)\,z^{n+1}
  = \frac{z}{1 - z}\log(2\pi x) + \frac{\mathrm{Complex.log}(1 - z)}{1 - z}
    - \int_0^1 \log(2\sin(\pi x u)) \frac{z}{(1 - z(1 - u))^2}\,du.$$ -/
theorem hasSum_g_mul_pow_complex {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (g (n + 1) x : ℂ) * z ^ (n + 1))
      (z / (1 - z) * (Real.log (2 * Real.pi * x) : ℂ) +
        Complex.log (1 - z) / (1 - z) -
        ∫ u in (0 : ℝ)..1,
          (Real.log (2 * Real.sin (Real.pi * x * u)) : ℂ) *
            (z / (1 - z * ((1 - u : ℝ) : ℂ)) ^ 2)) := by
  have h1z_ne : (1 : ℂ) - z ≠ 0 := by
    intro h0
    have hz1 : z = 1 := (sub_eq_zero.mp h0).symm
    rw [hz1, norm_one] at hz
    exact lt_irrefl 1 hz
  have hgeom : HasSum (fun n : ℕ ↦ z ^ (n + 1) * (Real.log (2 * Real.pi * x) : ℂ))
      (z / (1 - z) * (Real.log (2 * Real.pi * x) : ℂ)) := by
    have hg := ((hasSum_geometric_of_norm_lt_one hz).mul_left z).mul_right
      (Real.log (2 * Real.pi * x) : ℂ)
    convert hg using 1
    · ext n; rw [pow_succ']
    · rw [div_eq_mul_inv]
  have hharm : HasSum (fun n : ℕ ↦ -((harmonic (n + 1) : ℂ) * z ^ (n + 1)))
      (Complex.log (1 - z) / (1 - z)) := by
    have hh := (hasSum_harmonic_succ_mul_pow hz).neg
    convert hh using 1
    ring
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  let F : ℕ → ℝ → ℂ := fun n u ↦
    ((n + 1 : ℕ) : ℂ) * z ^ (n + 1) *
      (((1 - u) ^ n * Real.log (2 * Real.sin (Real.pi * x * u)) : ℝ) : ℂ)
  have hint_log : IntervalIntegrable
      (fun u : ℝ ↦ Real.log (2 * Real.sin (Real.pi * x * u))) volume 0 1 := by
    simpa using intervalIntegrable_one_sub_pow_mul_log_two_sin 1 hx0 hx1
  have hint_n_io : ∀ n : ℕ, IntervalIntegrable
      (fun u : ℝ ↦ (1 - u) ^ n * Real.log (2 * Real.sin (Real.pi * x * u))) volume 0 1 := fun n ↦ by
    simpa using intervalIntegrable_one_sub_pow_mul_log_two_sin (n + 1) hx0 hx1
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hint_n_io n)).ofReal.const_mul _
  have hF_bound : ∀ n : ℕ, ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ‖F n u‖ ≤ ((n : ℝ) + 1) * ‖z‖ ^ (n + 1) * |Real.log (2 * Real.sin (Real.pi * x * u))| := by
    intro n u hu
    have h1u_nn : 0 ≤ 1 - u := by linarith [hu.2]
    have h1u_le : (1 - u) ^ n ≤ 1 := pow_le_one₀ h1u_nn (by linarith [hu.1])
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h1u_nn _)]
    push_cast
    calc ((n : ℝ) + 1) * ‖z‖ ^ (n + 1) *
          ((1 - u) ^ n * |Real.log (2 * Real.sin (Real.pi * x * u))|)
        ≤ ((n : ℝ) + 1) * ‖z‖ ^ (n + 1) *
          (1 * |Real.log (2 * Real.sin (Real.pi * x * u))|) := by gcongr
      _ = ((n : ℝ) + 1) * ‖z‖ ^ (n + 1) * |Real.log (2 * Real.sin (Real.pi * x * u))| := by ring
  have hF_sum : Summable fun n : ℕ ↦ ∫ u, ‖F n u‖ ∂μ := by
    let C : ℝ := ∫ u, |Real.log (2 * Real.sin (Real.pi * x * u))| ∂μ
    have hC_int : Integrable (fun u : ℝ ↦ |Real.log (2 * Real.sin (Real.pi * x * u))|) μ :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_log).norm
    have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
    have hgeom : Summable fun n : ℕ ↦ ((n : ℝ) + 1) * ‖z‖ ^ (n + 1) * C := by
      have hg := (summable_nat_add_one_mul_pow (norm_nonneg z) hz).mul_right ‖z‖
      refine (hg.mul_right C).congr fun n ↦ ?_
      rw [pow_succ]; ring
    refine hgeom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hle := integral_mono_ae (hF_int n).norm (hC_int.const_mul (((n : ℝ) + 1) * ‖z‖ ^ (n + 1)))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
        simpa [mul_assoc] using hF_bound n u hu)
    simpa [C, integral_const_mul, mul_assoc] using hle
  have htsum_eq : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      (∑' n : ℕ, F n u) =
        (Real.log (2 * Real.sin (Real.pi * x * u)) : ℂ) *
          (z / (1 - z * ((1 - u : ℝ) : ℂ)) ^ 2) := by
    intro u hu
    have h1u_nn : 0 ≤ 1 - u := by linarith [hu.2]
    have h1u_le : 1 - u ≤ 1 := by linarith [hu.1]
    have hw_norm : ‖z * ((1 - u : ℝ) : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1u_nn]
      calc ‖z‖ * (1 - u) ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left h1u_le (norm_nonneg z)
        _ = ‖z‖ := mul_one _
        _ < 1 := hz
    have hs := ((hasSum_succ_mul_pow_complex hw_norm).mul_left z).mul_right
      (Real.log (2 * Real.sin (Real.pi * x * u)) : ℂ)
    rw [div_eq_mul_inv, mul_comm (Real.log (2 * Real.sin (Real.pi * x * u)) : ℂ), ← hs.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    dsimp [F]
    rw [mul_pow, ← Complex.ofReal_pow, Complex.ofReal_mul, pow_succ' z n]
    ring
  have hint_term : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℂ) * z ^ (n + 1) *
        ((∫ u in (0 : ℝ)..1, (1 - u) ^ n * Real.log (2 * Real.sin (Real.pi * x * u)) : ℝ) : ℂ) =
        ∫ u, F n u ∂μ := by
    intro n
    dsimp [F]
    rw [integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
    congr 1
    exact (Complex.ofRealCLM.integral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (hint_n_io n))).symm
  have hint_sum :
      HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * z ^ (n + 1) *
        ((∫ u in (0 : ℝ)..1, (1 - u) ^ n * Real.log (2 * Real.sin (Real.pi * x * u)) : ℝ) : ℂ))
        (∫ u in (0 : ℝ)..1,
          (Real.log (2 * Real.sin (Real.pi * x * u)) : ℂ) *
            (z / (1 - z * ((1 - u : ℝ) : ℂ)) ^ 2)) := by
    have hsumm_lhs : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * z ^ (n + 1) *
        ((∫ u in (0 : ℝ)..1, (1 - u) ^ n * Real.log (2 * Real.sin (Real.pi * x * u)) : ℝ) : ℂ) := by
      refine hF_sum.of_norm_bounded fun n ↦ ?_
      rw [hint_term n]
      exact norm_integral_le_integral_norm _
    have hval : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * z ^ (n + 1) *
        ((∫ u in (0 : ℝ)..1, (1 - u) ^ n * Real.log (2 * Real.sin (Real.pi * x * u)) : ℝ) : ℂ)) =
        ∫ u in (0 : ℝ)..1,
          (Real.log (2 * Real.sin (Real.pi * x * u)) : ℂ) *
            (z / (1 - z * ((1 - u : ℝ) : ℂ)) ^ 2) := by
      rw [tsum_congr hint_term,
        MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum,
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ htsum_eq u hu
    rw [← hval]
    exact hsumm_lhs.hasSum
  have hcomb := (hgeom.add hharm).sub hint_sum
  refine hcomb.congr_fun fun n ↦ ?_
  rw [g_eq_integral (by omega : 1 ≤ n + 1) hx0 hx1]
  simp only [Nat.add_sub_cancel, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_ratCast, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

/-- Real umbral generating function from Proposition 4 of `arXiv:2509.22289v1`
(sign-corrected): for $0 < x < 1$ and $z \in \mathbb{R}$ with $|z| < 1$,
$$\sum_{n=0}^{\infty} g_{n+1}(x)\,z^{n+1}
  = \frac{z}{1 - z}\log(2\pi x) + \frac{\log(1 - z)}{1 - z}
    - \int_0^1 \log(2\sin(\pi x u)) \frac{z}{(1 - z(1 - u))^2}\,du.$$ -/
theorem hasSum_g_mul_pow_real {x z : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ g (n + 1) x * z ^ (n + 1))
      (z / (1 - z) * Real.log (2 * Real.pi * x) +
        Real.log (1 - z) / (1 - z) -
        ∫ u in (0 : ℝ)..1,
          Real.log (2 * Real.sin (Real.pi * x * u)) * (z / (1 - z * (1 - u)) ^ 2)) := by
  have hzC : ‖(z : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hz
  have h1z_pos : 0 < 1 - z := by linarith [(abs_lt.mp hz).2]
  have hC := hasSum_g_mul_pow_complex hx0 hx1 hzC
  have hre := Complex.hasSum_re hC
  convert hre using 1
  · ext n
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  · have hlog_c : Complex.log (1 - (z : ℂ)) = ((Real.log (1 - z) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log h1z_pos.le]
    have hint_int : IntegrableOn
        (fun u : ℝ ↦ (Real.log (2 * Real.sin (Real.pi * x * u)) : ℂ) *
          ((z : ℂ) / (1 - (z : ℂ) * ((1 - u : ℝ) : ℂ)) ^ 2)) (Set.Ioc 0 1) := by
      have hint_log : IntervalIntegrable
          (fun u : ℝ ↦ Real.log (2 * Real.sin (Real.pi * x * u))) volume 0 1 := by
        simpa using intervalIntegrable_one_sub_pow_mul_log_two_sin 1 hx0 hx1
      have hdom : IntegrableOn
          (fun u : ℝ ↦
            |Real.log (2 * Real.sin (Real.pi * x * u))| * (|z| / (1 - |z|) ^ 2))
          (Set.Ioc 0 1) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_log).norm.mul_const _
      refine hdom.mono' ?_ ?_
      · have hmeas : Measurable fun u : ℝ ↦
            (Real.log (2 * Real.sin (Real.pi * x * u)) : ℂ) *
              ((z : ℂ) / (1 - (z : ℂ) * ((1 - u : ℝ) : ℂ)) ^ 2) := by fun_prop
        exact hmeas.aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Ioc]
        refine ae_of_all _ fun u hu ↦ ?_
        have h1u_nn : 0 ≤ 1 - u := by linarith [hu.2]
        have h1u_le : 1 - u ≤ 1 := by linarith [hu.1]
        have hden_ge : 1 - |z| ≤ ‖(1 : ℂ) - (z : ℂ) * ((1 - u : ℝ) : ℂ)‖ := by
          calc 1 - |z| ≤ 1 - |z| * (1 - u) := by nlinarith [abs_nonneg z]
            _ = ‖(1 : ℂ)‖ - ‖(z : ℂ) * ((1 - u : ℝ) : ℂ)‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_of_nonneg h1u_nn]
            _ ≤ ‖(1 : ℂ) - (z : ℂ) * ((1 - u : ℝ) : ℂ)‖ := norm_sub_norm_le _ _
        have hden_pos : 0 < 1 - |z| := sub_pos.mpr hz
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real,
          Real.norm_eq_abs, norm_pow]
        gcongr
    have hint_re :
        (∫ u in (0 : ℝ)..1,
          (Real.log (2 * Real.sin (Real.pi * x * u)) : ℂ) *
            ((z : ℂ) / (1 - (z : ℂ) * ((1 - u : ℝ) : ℂ)) ^ 2)).re =
        ∫ u in (0 : ℝ)..1,
          Real.log (2 * Real.sin (Real.pi * x * u)) * (z / (1 - z * (1 - u)) ^ 2) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      change Complex.reCLM _ = _
      rw [← Complex.reCLM.integral_comp_comm hint_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      have hcast :
          (Real.log (2 * Real.sin (Real.pi * x * u)) : ℂ) *
            ((z : ℂ) / (1 - (z : ℂ) * ((1 - u : ℝ) : ℂ)) ^ 2) =
          ((Real.log (2 * Real.sin (Real.pi * x * u)) *
            (z / (1 - z * (1 - u)) ^ 2) : ℝ) : ℂ) := by
        push_cast; rfl
      change (Complex.reCLM _) = _
      rw [hcast]
      exact Complex.ofReal_re _
    have hsub : (1 : ℂ) - (z : ℂ) = (((1 - z : ℝ)) : ℂ) := by push_cast; rfl
    have h1 : ((z : ℂ) / (1 - (z : ℂ)) * (Real.log (2 * Real.pi * x) : ℂ)).re =
        z / (1 - z) * Real.log (2 * Real.pi * x) := by
      rw [hsub, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : ((Complex.log (1 - (z : ℂ))) / (1 - (z : ℂ))).re =
        Real.log (1 - z) / (1 - z) := by
      rw [hlog_c, hsub, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [Complex.sub_re, Complex.add_re, h1, h2, hint_re]

end Papers.arxiv_2509_22289

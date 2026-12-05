module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Antonio González Layja, "Evaluating
   Six Apéry-like Series of Weight $5$", arXiv:2510.15008, https://arxiv.org/abs/2510.15008,
   DOI: https://doi.org/10.1080/10652469.2025.2507205. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15008.Defs

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weight-$5$ Polylogarithm Branch Evaluation and Derivative API

This module formalizes the unit-interval logarithmic moment formula, the complex derivative and
unit-argument evaluation of `TauCeti.Polylog.polylog (k + 2 : ℕ)`, and the principal-branch
evaluation of $\mathrm{Li}_5(2)$ used in Section 2 (Lemma 7) of Jorge Antonio González Layja,
*Evaluating Six Apéry-like Series of Weight $5$*, `arXiv:2510.15008v1`, under standard Lean
axioms on canonical shared carriers (`TauCeti.Polylog.polylog`, `MultipleZeta.polylog`,
`riemannZeta`, `Real.log`, and `Complex.log`).

## Main declarations

- `Papers.arxiv_2510_15008.intervalIntegrable_pow_mul_log_pow` and
  `Papers.arxiv_2510_15008.integral_pow_mul_log_pow`: unit-interval integrability and closed
  form $\int_0^1 t^j \ln^n(t)\,dt = (-1)^n n! / (j + 1)^{n + 1}$.
- `Papers.arxiv_2510_15008.hasDerivAt_tauCeti_polylog_succ`: derivative
  $\frac{d}{dz}\mathrm{Li}_{k+2}(z) = \mathrm{Li}_{k+1}(z)/z$ for $z \neq 0$ with
  $1 - z \in \mathbb{C} \setminus (-\infty, 0]$.
- `Papers.arxiv_2510_15008.tauCeti_polylog_nat_add_two_one`: unit-argument evaluation
  $\mathrm{Li}_{k+2}(1) = \zeta(k + 2)$.
- `Papers.arxiv_2510_15008.tauCeti_polylog_five_two`: evaluation of the principal complex
  pentalogarithm $\mathrm{Li}_5(2)$ in terms of $\mathrm{Li}_5(1/2)$, $\zeta(4)$, $\zeta(2)$,
  $\ln 2$, and $-i\frac{\pi}{24}\ln^4(2)$.

## Source correspondence

- `main.tex` (`arXiv:2510.15008v1`), Section 2:
  - Identity $\mathrm{Li}_5(2)$ (`main.tex:310,348`, citing Olaikhan `(1.115)`):
    `tauCeti_polylog_five_two`
-/

public section

namespace Papers.arxiv_2510_15008

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Unit-Interval Logarithmic Integrals and Complex Polylogarithm Derivatives -/

private lemma tendsto_rpow_mul_log_pow_zero {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ ↦ x ^ a * (Real.log x) ^ k) (𝓝[>] 0) (𝓝 0) := by
  have hbase :=
    (tendsto_log_mul_rpow_nhdsGT_zero (div_pos ha (by positivity : 0 < (k : ℝ)))).pow k
  rw [zero_pow (by omega)] at hbase
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx.le,
    div_mul_cancel₀ _ (by positivity), mul_comm]

/-- Interval integrability of $t^j \ln^n(t)$ on $[0, 1]$ for all $j, n \in \mathbb{N}$. -/
theorem intervalIntegrable_pow_mul_log_pow (j n : ℕ) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ j * (Real.log t) ^ n) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  rcases n with _ | n
  · refine (integrableOn_const (C := 1) (hs := measure_Ioo_lt_top.ne)).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [pow_zero, mul_one, Real.norm_of_nonneg (pow_nonneg ht.1.le j)]
    exact pow_le_one₀ ht.1.le ht.2.le
  · refine (integrableOn_real_polygamma_unitInterval (m := n + 1) (by omega)
      (z := 1) zero_lt_one).norm.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [sub_self, Real.rpow_zero, one_mul, norm_mul, norm_div,
      Real.norm_of_nonneg (pow_nonneg ht.1.le j),
      Real.norm_of_nonneg (sub_pos.mpr ht.2).le]
    have hden : 1 ≤ 1 / (1 - t) := (one_le_div (sub_pos.mpr ht.2)).mpr (by linarith [ht.1])
    calc t ^ j * ‖(Real.log t) ^ (n + 1)‖
        ≤ 1 * ‖(Real.log t) ^ (n + 1)‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1.le ht.2.le) (norm_nonneg _)
      _ ≤ 1 * ‖(Real.log t) ^ (n + 1)‖ * (1 / (1 - t)) :=
          le_mul_of_one_le_right (by positivity) hden
      _ = ‖(Real.log t) ^ (n + 1)‖ / (1 - t) := by ring

/-- Closed-form logarithmic moment $\int_0^1 t^j \ln^n(t)\,dt = (-1)^n n! / (j + 1)^{n + 1}$. -/
theorem integral_pow_mul_log_pow (j n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ j * (Real.log t) ^ n =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) / ((j : ℝ) + 1) ^ (n + 1) := by
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  induction n with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add]
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ (j + 1) / ((j : ℝ) + 1)) (t ^ j) t := fun t _ ↦
      ((hasDerivAt_pow (j + 1) t).div_const ((j : ℝ) + 1)).congr_deriv
        (by simp only [Nat.add_sub_cancel]; push_cast; field_simp [hj1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp [zero_pow (Nat.succ_ne_zero j)]
  | succ n ih =>
    let f : ℝ → ℝ := fun t ↦ t ^ (j + 1) / ((j : ℝ) + 1) * (Real.log t) ^ (n + 1)
    let f' : ℝ → ℝ := fun t ↦
      t ^ j * (Real.log t) ^ (n + 1) +
        (((n : ℝ) + 1) / ((j : ℝ) + 1)) * (t ^ j * (Real.log t) ^ n)
    have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
      have ht0 : 0 < t := ht.1
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (j + 1) / ((j : ℝ) + 1)) (t ^ j) t :=
        ((hasDerivAt_pow (j + 1) t).div_const ((j : ℝ) + 1)).congr_deriv
          (by simp only [Nat.add_sub_cancel]; push_cast; field_simp [hj1])
      exact (hd1.mul ((Real.hasDerivAt_log ht0.ne').pow (n + 1))).congr_deriv
        (by dsimp [f']; rw [pow_succ t j]; push_cast; field_simp [ht0.ne', hj1])
    have ha : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      have hlim := (tendsto_rpow_mul_log_pow_zero (a := (j : ℝ) + 1) (by positivity)
        (k := n + 1) (by omega)).const_mul (1 / ((j : ℝ) + 1))
      rw [mul_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
      dsimp [f]
      rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      push_cast; ring
    have hb : Tendsto f (𝓝[<] 1) (𝓝 0) := by
      have hcont : ContinuousAt f 1 :=
        (ContinuousAt.div (by fun_prop) continuousAt_const hj1).mul
          ((Real.continuousAt_log one_ne_zero).pow (n + 1))
      exact (show f 1 = 0 by simp [f, zero_pow (Nat.succ_ne_zero n)]) ▸
        (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    have hint1 := intervalIntegrable_pow_mul_log_pow j (n + 1)
    have hint2 := (intervalIntegrable_pow_mul_log_pow j n).const_mul
      (((n : ℝ) + 1) / ((j : ℝ) + 1))
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd
      (hint1.add hint2) ha hb
    dsimp [f'] at hibp
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      ih, sub_zero] at hibp
    have hstep : ∫ t in (0 : ℝ)..1, t ^ j * (Real.log t) ^ (n + 1) =
        -((((n : ℝ) + 1) / ((j : ℝ) + 1)) *
          ((-1 : ℝ) ^ n * (n.factorial : ℝ) / ((j : ℝ) + 1) ^ (n + 1))) := by linarith
    rw [hstep, Nat.factorial_succ, pow_succ (-1 : ℝ) n, pow_succ ((j : ℝ) + 1) (n + 1)]
    push_cast; field_simp [hj1]

private lemma one_sub_mul_mem_slitPlane {z : ℂ} (hz : 1 - z ∈ Complex.slitPlane)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - (t : ℂ) * z ∈ Complex.slitPlane := by
  have h := StarConvex.add_smul_mem Complex.starConvex_one_slitPlane
    (show 1 + (-z) ∈ Complex.slitPlane by simpa [sub_eq_add_neg] using hz) ht0 ht1
  simpa [sub_eq_add_neg, Complex.real_smul] using h

private lemma exists_ball_slitPlane_bound {z₀ : ℂ} (hz₀ : 1 - z₀ ∈ Complex.slitPlane) :
    ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ Icc (0 : ℝ) 1,
        1 - (t : ℂ) * z ∈ Complex.slitPlane ∧ ‖(1 - (t : ℂ) * z)⁻¹‖ ≤ C := by
  have hopen : IsOpen {p : ℂ × ℝ | 1 - (p.2 : ℂ) * p.1 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage
      (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst))
  have hsub : {z₀} ×ˢ Icc (0 : ℝ) 1 ⊆
      {p : ℂ × ℝ | 1 - (p.2 : ℂ) * p.1 ∈ Complex.slitPlane} := by
    rintro ⟨z, t⟩ ⟨rfl, ht⟩; exact one_sub_mul_mem_slitPlane hz₀ ht.1 ht.2
  obtain ⟨u, v, hu_open, _, hzu, hIccv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hu_open z₀ (hzu rfl)
  have hcb_sub : Metric.closedBall z₀ (r / 2) ×ˢ Icc (0 : ℝ) 1 ⊆
      {p : ℂ × ℝ | 1 - (p.2 : ℂ) * p.1 ∈ Complex.slitPlane} := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact huv ⟨hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt
      (half_lt_self hr_pos))), hIccv ht⟩
  have hcont : ContinuousOn (fun p : ℂ × ℝ ↦ ‖(1 - (p.2 : ℂ) * p.1)⁻¹‖)
      (Metric.closedBall z₀ (r / 2) ×ˢ Icc (0 : ℝ) 1) :=
    ContinuousOn.norm (ContinuousOn.inv₀ (continuous_const.sub
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst)).continuousOn
      fun _ hp ↦ Complex.slitPlane_ne_zero (hcb_sub hp))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ (r / 2)).prod
    isCompact_Icc).exists_bound_of_continuousOn hcont
  refine ⟨r / 2, half_pos hr_pos, max C 0, le_max_right _ _, fun z hz t ht ↦ ?_⟩
  have hmem : (z, t) ∈ Metric.closedBall z₀ (r / 2) ×ˢ Icc (0 : ℝ) 1 :=
    ⟨Metric.ball_subset_closedBall hz, ht⟩
  refine ⟨hcb_sub hmem, ?_⟩
  have hb := hC (z, t) hmem
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
  exact hb.trans (le_max_left _ _)

private lemma neg_log_one_sub_mul_eq_integral {t : ℝ} {z : ℂ}
    (hmem : 1 - (t : ℂ) * z ∈ Complex.slitPlane) :
    -Complex.log (1 - (t : ℂ) * z) =
      ((t : ℂ) * z) * ∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z))⁻¹ := by
  have h := Complex.log_inv_eq_integral hmem
  rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hmem)] at h
  simpa [Complex.real_smul] using h

private lemma intervalIntegrable_polylog_kernel (k : ℕ) {z : ℂ}
    (hz : 1 - z ∈ Complex.slitPlane) :
    IntervalIntegrable
      (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))
      volume 0 1 := by
  obtain ⟨r, hr, C, _, hbound⟩ := exists_ball_slitPlane_bound hz
  have hcont : ContinuousOn
      (fun t : ℝ ↦ ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ))
      (Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.div (ContinuousOn.mul ?_ (ContinuousOn.neg ?_))
      Complex.continuous_ofReal.continuousOn (fun t ht ↦ Complex.ofReal_ne_zero.mpr ht.1.ne')
    · exact (Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.neg (Real.continuousOn_log.mono
          fun (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) ↦ ht.1.ne'))).pow k
    · intro t ht
      have hmem := one_sub_mul_mem_slitPlane hz ht.1.le ht.2.le
      have hlin : ContinuousAt (fun s : ℝ ↦ 1 - (s : ℂ) * z) t :=
        continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      exact (ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (s : ℂ) * z)
        (Complex.differentiableAt_log hmem).continuousAt hlin).continuousWithinAt
  have hdom := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    ((intervalIntegrable_pow_mul_log_pow 0 k).norm.const_mul (‖z‖ * C))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hmem := one_sub_mul_mem_slitPlane hz ht.1.le ht.2.le
  rw [neg_log_one_sub_mul_eq_integral hmem, mul_div_assoc, mul_assoc,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ht.1.ne'), norm_mul, norm_mul,
    norm_pow, Complex.norm_real, norm_neg, pow_zero, one_mul]
  have hnorm_le : ‖∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z))⁻¹‖ ≤
      C * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hst : s * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hs.1.le ht.1.le, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
    simpa [Complex.ofReal_mul, mul_assoc] using (hbound z (Metric.mem_ball_self hr) (s * t) hst).2
  rw [sub_zero, abs_one, mul_one] at hnorm_le
  calc ‖Real.log t‖ ^ k * (‖z‖ * ‖∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z))⁻¹‖)
      ≤ ‖Real.log t‖ ^ k * (‖z‖ * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg z))
          (by positivity)
    _ = ‖z‖ * C * ‖(Real.log t) ^ k‖ := by rw [norm_pow]; ring

/-- Complex derivative $\frac{d}{dz}\mathrm{Li}_{k+2}(z) = \mathrm{Li}_{k+1}(z) / z$ on the
slit domain $\{z \in \mathbb{C} \mid z \neq 0,\ 1 - z \in \mathbb{C} \setminus (-\infty, 0]\}$. -/
theorem hasDerivAt_tauCeti_polylog_succ (k : ℕ) {z₀ : ℂ}
    (hz₀ : 1 - z₀ ∈ Complex.slitPlane) (hz₀_ne : z₀ ≠ 0) :
    HasDerivAt (TauCeti.Polylog.polylog (k + 2 : ℕ))
      (TauCeti.Polylog.polylog (k + 1 : ℕ) z₀ / z₀) z₀ := by
  rcases k with _ | k
  · simpa [TauCeti.Polylog.polylog_one] using TauCeti.Polylog.hasDerivAt_polylog_two hz₀ hz₀_ne
  · obtain ⟨r, hr, C, _, hbound⟩ := exists_ball_slitPlane_bound hz₀
    let F : ℂ → ℝ → ℂ := fun z t ↦
      ((-Real.log t : ℝ) : ℂ) ^ (k + 1) * (-Complex.log (1 - (t : ℂ) * z)) / (t : ℂ)
    let F' : ℂ → ℝ → ℂ := fun z t ↦ ((-Real.log t : ℝ) : ℂ) ^ (k + 1) / (1 - (t : ℂ) * z)
    have hmeas_F : ∀ᶠ z in 𝓝 z₀,
        AEStronglyMeasurable (F z) (volume.restrict (uIoc 0 1)) := by
      filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
      have hz_slit : 1 - z ∈ Complex.slitPlane := by
        simpa using (hbound z hz 1 ⟨zero_le_one, le_rfl⟩).1
      rw [uIoc_of_le zero_le_one]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_polylog_kernel (k + 1) hz_slit)).1
    have hcont_F' : ContinuousOn (F' z₀) (Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.div
        ((Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.neg (Real.continuousOn_log.mono
            fun (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) ↦ ht.1.ne'))).pow (k + 1))
        (continuousOn_const.sub (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        fun t ht ↦ Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hz₀ ht.1.le ht.2.le)
    have hint_F' : IntervalIntegrable (F' z₀) volume 0 1 := by
      have hdom := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        ((intervalIntegrable_pow_mul_log_pow 0 (k + 1)).norm.const_mul C)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      refine hdom.mono' (hcont_F'.aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp [F']
      rw [div_eq_mul_inv, norm_mul, norm_pow, Complex.norm_real, norm_neg, pow_zero, one_mul,
        ← norm_pow]
      exact (mul_le_mul_of_nonneg_left
        (hbound z₀ (Metric.mem_ball_self hr) t ⟨ht.1.le, ht.2.le⟩).2 (by positivity)).trans_eq
        (mul_comm _ C)
    have hmeas_F' : AEStronglyMeasurable (F' z₀) (volume.restrict (uIoc 0 1)) := by
      rw [uIoc_of_le zero_le_one]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_F').1
    have hdom_ivl : IntervalIntegrable (fun t : ℝ ↦ C * ‖(Real.log t) ^ (k + 1)‖) volume 0 1 := by
      simpa [pow_zero, one_mul] using
        (intervalIntegrable_pow_mul_log_pow 0 (k + 1)).norm.const_mul C
    have hd_int : HasDerivAt (fun z : ℂ ↦ ∫ t : ℝ in (0 : ℝ)..1, F z t)
        (∫ t : ℝ in (0 : ℝ)..1, F' z₀ t) z₀ := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds z₀ hr) hmeas_F
        (intervalIntegrable_polylog_kernel (k + 1) hz₀) hmeas_F' ?_ hdom_ivl ?_).2
      · filter_upwards with t ht z hz
        rw [uIoc_of_le zero_le_one] at ht
        dsimp [F']
        rw [div_eq_mul_inv, norm_mul, norm_pow, Complex.norm_real, norm_neg, ← norm_pow]
        exact (mul_le_mul_of_nonneg_left (hbound z hz t ⟨ht.1.le, ht.2⟩).2
          (by positivity)).trans_eq (mul_comm _ C)
      · filter_upwards with t ht z hz
        rw [uIoc_of_le zero_le_one] at ht
        have hmem := (hbound z hz t ⟨ht.1.le, ht.2⟩).1
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
        have hlin : HasDerivAt (fun w : ℂ ↦ 1 - (t : ℂ) * w) (-(t : ℂ)) z := by
          simpa using ((hasDerivAt_id z).const_mul (t : ℂ)).const_sub (1 : ℂ)
        refine (((hlin.clog hmem).neg.const_mul
          (((-Real.log t : ℝ) : ℂ) ^ (k + 1))).div_const (t : ℂ)).congr_deriv ?_
        dsimp [F']; field_simp [ht0]
    have hibp_id : z₀ * (∫ t : ℝ in (0 : ℝ)..1, F' z₀ t) =
        ((k + 1 : ℕ) : ℂ) * ∫ t : ℝ in (0 : ℝ)..1,
          ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z₀)) / (t : ℂ) := by
      let u : ℝ → ℂ := fun t ↦
        (((-Real.log t) ^ (k + 1) : ℝ) : ℂ) * (-Complex.log (1 - (t : ℂ) * z₀))
      let u' : ℝ → ℂ := fun t ↦
        -(((k + 1 : ℕ) : ℂ) *
            (((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z₀)) / (t : ℂ))) +
          z₀ * F' z₀ t
      have hu_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t ht ↦ by
        have ht0 : 0 < t := ht.1
        have hmem := one_sub_mul_mem_slitPlane hz₀ ht0.le ht.2.le
        have hdu_real : HasDerivAt (fun s : ℝ ↦ (-Real.log s) ^ (k + 1))
            (-(((k + 1 : ℕ) : ℝ) * (-Real.log t) ^ k / t)) t := by
          refine (((Real.hasDerivAt_log ht0.ne').neg).pow (k + 1)).congr_deriv ?_
          change ((k + 1 : ℕ) : ℝ) * (-Real.log t) ^ (k + 1 - 1) * (-t⁻¹) = _
          rw [Nat.add_sub_cancel]; push_cast; field_simp [ht0.ne']
        have hdu : HasDerivAt (fun s : ℝ ↦ (((-Real.log s) ^ (k + 1) : ℝ) : ℂ))
            (-(((k + 1 : ℕ) : ℂ) * ((-Real.log t : ℝ) : ℂ) ^ k / (t : ℂ))) t := by
          refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hdu_real).congr_deriv ?_
          simp only [Complex.ofRealCLM_apply]; push_cast; ring
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ) * z₀) (-z₀) t := by
          refine (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z₀).const_sub
            (1 : ℂ)).congr_deriv ?_
          simp [Complex.ofRealCLM_apply]
        have hdv : HasDerivAt (fun s : ℝ ↦ -Complex.log (1 - (s : ℂ) * z₀))
            (z₀ / (1 - (t : ℂ) * z₀)) t :=
          ((hlin.clog_real hmem).neg).congr_deriv (by ring)
        refine (hdu.mul hdv).congr_deriv ?_
        dsimp [u', F']
        have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
        push_cast; field_simp [ht_c]
      have hu_a : Tendsto u (𝓝[>] 0) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hlim := (tendsto_rpow_mul_log_pow_zero zero_lt_one
          (by omega : 1 ≤ k + 1)).norm.const_mul (‖z₀‖ * C)
        rw [norm_zero, mul_zero] at hlim
        refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦ norm_nonneg _) ?_ hlim
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hmem := one_sub_mul_mem_slitPlane hz₀ ht.1.le ht.2.le
        dsimp [u]
        rw [neg_log_one_sub_mul_eq_integral hmem, norm_mul, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.1.le, Real.rpow_one,
          Real.norm_eq_abs, abs_pow, abs_neg, abs_mul, abs_of_pos ht.1]
        have hnorm_le : ‖∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z₀))⁻¹‖ ≤
            C * |1 - (0 : ℝ)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          rw [uIoc_of_le zero_le_one] at hs
          have hst : s * t ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg hs.1.le ht.1.le, by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩
          simpa [Complex.ofReal_mul, mul_assoc] using
            (hbound z₀ (Metric.mem_ball_self hr) (s * t) hst).2
        rw [sub_zero, abs_one, mul_one] at hnorm_le
        calc |Real.log t| ^ (k + 1) *
              (t * ‖z₀‖ * ‖∫ s : ℝ in (0 : ℝ)..1, (1 - (s : ℂ) * ((t : ℂ) * z₀))⁻¹‖)
            ≤ |Real.log t| ^ (k + 1) * (t * ‖z₀‖ * C) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hnorm_le (mul_nonneg ht.1.le (norm_nonneg z₀)))
                (by positivity)
          _ = ‖z₀‖ * C * (t * |Real.log t| ^ (k + 1)) := by ring
          _ = ‖z₀‖ * C * (t * |Real.log t ^ (k + 1)|) := by rw [abs_pow]
      have hu_b : Tendsto u (𝓝[<] 1) (𝓝 0) := by
        have hlin : ContinuousAt (fun s : ℝ ↦ 1 - (s : ℂ) * z₀) 1 :=
          continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
        have hcont : ContinuousAt u 1 :=
          (Complex.continuous_ofReal.continuousAt.comp
            (((Real.continuousAt_log one_ne_zero).neg).pow (k + 1))).mul
            ((ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (s : ℂ) * z₀)
              (Complex.differentiableAt_log (by simpa using hz₀)).continuousAt hlin).neg)
        exact (show u 1 = 0 by simp [u, zero_pow (Nat.succ_ne_zero k)]) ▸
          (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      have hint1 : IntervalIntegrable
          (fun t : ℝ ↦ -(((k + 1 : ℕ) : ℂ) *
            (((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z₀)) / (t : ℂ))))
          volume 0 1 :=
        ((intervalIntegrable_polylog_kernel k hz₀).const_mul ((k + 1 : ℕ) : ℂ)).neg
      have hint2 := hint_F'.const_mul z₀
      have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
        hu_deriv (hint1.add hint2) hu_a hu_b
      have hint_eq : ∫ t : ℝ in (0 : ℝ)..1, u' t =
          ∫ t : ℝ in (0 : ℝ)..1,
            (-(((k + 1 : ℕ) : ℂ) *
              (((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z₀)) / (t : ℂ))) +
              z₀ * F' z₀ t) :=
        intervalIntegral.integral_congr fun _ _ ↦ rfl
      rw [hint_eq, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        sub_zero] at hibp
      exact eq_of_sub_eq_zero (by linear_combination hibp)
    have hfn : TauCeti.Polylog.polylog ((k + 1) + 2 : ℕ) =
        fun z : ℂ ↦ (((k + 1).factorial : ℂ)⁻¹) * ∫ t : ℝ in (0 : ℝ)..1, F z t :=
      funext (TauCeti.Polylog.polylog_nat_add_two (k + 1))
    rw [hfn]
    refine (hd_int.const_mul (((k + 1).factorial : ℂ)⁻¹)).congr_deriv ?_
    rw [show (k + 1 + 1 : ℕ) = k + 2 from rfl, TauCeti.Polylog.polylog_nat_add_two k z₀,
      Nat.factorial_succ]
    have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hdiv : ∫ t : ℝ in (0 : ℝ)..1, F' z₀ t =
        (((k + 1 : ℕ) : ℂ) * ∫ t : ℝ in (0 : ℝ)..1,
          ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z₀)) / (t : ℂ)) / z₀ :=
      eq_div_of_mul_eq hz₀_ne (by rw [mul_comm, hibp_id])
    rw [hdiv]
    have hcomm : ∫ t : ℝ in (0 : ℝ)..1,
          ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * z₀)) / (t : ℂ) =
        ∫ t : ℝ in (0 : ℝ)..1,
          ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - z₀ * (t : ℂ))) / (t : ℂ) :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm (t : ℂ) z₀]
    rw [hcomm]
    push_cast at hk1 ⊢; field_simp [hfac, hk1, hz₀_ne]

/-! ### Evaluation of $\mathrm{Li}_5(2)$ -/

/-- Unit-argument evaluation $\mathrm{Li}_{k+2}(1) = \zeta(k + 2)$ for all $k \in \mathbb{N}$. -/
theorem tauCeti_polylog_nat_add_two_one (k : ℕ) :
    TauCeti.Polylog.polylog (k + 2 : ℕ) 1 = riemannZeta ((k + 2 : ℕ) : ℂ) := by
  have hint_term : ∀ j : ℕ, ∫ t in Ioo (0 : ℝ) 1,
        (t : ℂ) ^ j * ((-Real.log t : ℝ) : ℂ) ^ k / ((j + 1 : ℂ)) =
      (k.factorial : ℂ) / ((j + 1 : ℂ) ^ (k + 2)) := fun j ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have h1 : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ j * ((-Real.log t : ℝ) : ℂ) ^ k / ((j + 1 : ℂ)) =
        ((((-1 : ℝ) ^ k / ((j : ℝ) + 1) *
          ∫ t in (0 : ℝ)..1, t ^ j * (Real.log t) ^ k : ℝ) : ℂ)) := by
      rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show ((-Real.log t : ℝ) : ℂ) = (-1 : ℂ) * (Real.log t : ℂ) by push_cast; ring, mul_pow]
      push_cast; ring
    have hcalc : (-1 : ℝ) ^ k / ((j : ℝ) + 1) *
          ((-1 : ℝ) ^ k * (k.factorial : ℝ) / ((j : ℝ) + 1) ^ (k + 1)) =
        (k.factorial : ℝ) / ((j : ℝ) + 1) ^ (k + 2) := by
      rw [div_mul_div_comm, ← mul_assoc, ← mul_pow,
        show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, one_mul, ← pow_succ' ((j : ℝ) + 1) (k + 1)]
    rw [h1, integral_pow_mul_log_pow, hcalc]
    push_cast; rfl
  let F : ℕ → ℝ → ℂ := fun j t ↦ (t : ℂ) ^ j * ((-Real.log t : ℝ) : ℂ) ^ k / ((j + 1 : ℂ))
  have hF_int : ∀ j : ℕ, IntegrableOn (F j) (Ioo (0 : ℝ) 1) := fun j ↦ by
    have hi := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((intervalIntegrable_pow_mul_log_pow j k).const_mul ((-1 : ℝ) ^ k / ((j : ℝ) + 1))))
    refine IntegrableOn.congr_fun (Complex.ofRealCLM.integrable_comp hi)
      (fun t _ ↦ ?_) measurableSet_Ioo
    dsimp [F]
    change (((-1 : ℝ) ^ k / ((j : ℝ) + 1) * (t ^ j * (Real.log t) ^ k) : ℝ) : ℂ) = _
    rw [show ((-Real.log t : ℝ) : ℂ) = (-1 : ℂ) * (Real.log t : ℂ) by push_cast; ring, mul_pow]
    push_cast; ring
  have hF_norm : ∀ j : ℕ, ∫ t in Ioo (0 : ℝ) 1, ‖F j t‖ =
      (k.factorial : ℝ) / ((j : ℝ) + 1) ^ (k + 2) := fun j ↦ by
    have h1 : ∫ t in Ioo (0 : ℝ) 1, ‖F j t‖ =
        ∫ t in Ioo (0 : ℝ) 1, t ^ j * (-Real.log t) ^ k / ((j : ℝ) + 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp [F]
      have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
      rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg hlog,
        show ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 by
          rw [show (j : ℂ) + 1 = ((j + 1 : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    rw [h1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ t in (0 : ℝ)..1, t ^ j * (-Real.log t) ^ k / ((j : ℝ) + 1) =
        ((-1 : ℝ) ^ k / ((j : ℝ) + 1)) * ∫ t in (0 : ℝ)..1, t ^ j * (Real.log t) ^ k := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show -Real.log t = (-1 : ℝ) * Real.log t by ring, mul_pow]; ring
    rw [hcongr, integral_pow_mul_log_pow, div_mul_div_comm, ← mul_assoc, ← mul_pow]
    have hsign : ((-1 : ℝ) * -1) ^ k = 1 := by norm_num
    rw [hsign, one_mul, pow_succ' ((j : ℝ) + 1) (k + 1)]
  have hsum_F : Summable (fun j : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1, ‖F j t‖) := by
    simp_rw [hF_norm]
    exact ((Harmonic.summable_one_div_nat_add_one_pow (by omega : 2 ≤ k + 2)).mul_left
      (k.factorial : ℝ)).congr fun _ ↦ by ring
  have hcongr : ∫ t : ℝ in Ioo (0 : ℝ) 1,
        ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * 1)) / (t : ℂ) =
      ∫ t in Ioo (0 : ℝ) 1, ∑' j : ℕ, F j t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_norm : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
    have hsum := (TauCeti.Polylog.hasSum_polylog_one ht_norm).tsum_eq
    rw [TauCeti.Polylog.polylog_one] at hsum
    have hmul : ((-Real.log t : ℝ) : ℂ) ^ k * (-Complex.log (1 - (t : ℂ) * 1)) / (t : ℂ) =
        (-Complex.log (1 - (t : ℂ))) * (((-Real.log t : ℝ) : ℂ) ^ k / (t : ℂ)) := by
      rw [mul_one]; ring
    rw [hmul, ← hsum, ← tsum_mul_right]
    refine tsum_congr fun j ↦ ?_
    dsimp [F]
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hj1 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : j + 1 ≠ 0)
    rw [pow_succ]; field_simp [ht0, hj1]
  have hswap : ∫ t in Ioo (0 : ℝ) 1, ∑' j : ℕ, F j t = ∑' j : ℕ, ∫ t in Ioo (0 : ℝ) 1, F j t :=
    integral_tsum (fun j ↦ (hF_int j).aestronglyMeasurable) (by
      have hterm : (fun j : ℕ ↦ ∫⁻ t in Ioo (0 : ℝ) 1, ‖F j t‖ₑ) =
          fun j : ℕ ↦ ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, ‖F j t‖) := by
        ext j; exact (ofReal_integral_norm_eq_lintegral_eNorm (hF_int j)).symm
      rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_F]
      exact ENNReal.ofReal_ne_top)
  rw [TauCeti.Polylog.polylog_nat_add_two, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, hcongr, hswap]
  dsimp only [F]; simp_rw [hint_term]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [show (∑' j : ℕ, (k.factorial : ℂ) / ((j + 1 : ℂ) ^ (k + 2))) =
      (k.factorial : ℂ) * ∑' j : ℕ, (1 : ℂ) / ((j + 1 : ℂ) ^ (k + 2)) by
    rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring, inv_mul_cancel_left₀ hfac,
    ← Harmonic.coe_re_riemannZeta_nat (by omega : 2 ≤ k + 2),
    ← Harmonic.tsum_one_div_nat_add_one_pow (by omega : 2 ≤ k + 2),
    Complex.ofReal_tsum]
  refine tsum_congr fun j ↦ ?_; push_cast; rfl

private lemma image_half_mul_Ioo :
    (fun u : ℝ ↦ u / 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (1 / 2) := by
  ext t; simp only [mem_image, mem_Ioo]
  exact ⟨fun ⟨u, ⟨hu0, hu1⟩, h⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨ht0, ht1⟩ ↦ ⟨2 * t, ⟨by linarith, by linarith⟩, by ring⟩⟩

private lemma image_inv_two_mul_Ioo :
    (fun r : ℝ ↦ (2 * r)⁻¹) '' Ioo (1 / 2 : ℝ) 1 = Ioo (1 / 2 : ℝ) 1 := by
  ext t; simp only [mem_image, mem_Ioo]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩
    have hr_pos : 0 < 2 * r := by linarith
    refine ⟨?_, inv_lt_one_of_one_lt₀ (by linarith)⟩
    rw [one_div]; exact (inv_lt_inv₀ (by norm_num) hr_pos).mpr (by linarith)
  · rintro ⟨ht0, ht1⟩
    have ht_pos : 0 < 2 * t := by linarith
    refine ⟨(2 * t)⁻¹, ⟨?_, inv_lt_one_of_one_lt₀ (by linarith)⟩, ?_⟩
    · rw [one_div]; exact (inv_lt_inv₀ (by norm_num) ht_pos).mpr (by linarith)
    · field_simp [ht_pos.ne']

/-- Evaluation of the principal complex weight-$5$ polylogarithm at $z = 2$
(`main.tex:310,348`, citing Olaikhan `(1.115)`):
$$\mathrm{Li}_5(2) = \mathrm{Li}_5\left(\frac{1}{2}\right) + 2\ln(2)\zeta(4) +
  \frac{1}{3}\ln^3(2)\zeta(2) - \frac{1}{120}\ln^5(2) - i\frac{\pi}{24}\ln^4(2).$$ -/
theorem tauCeti_polylog_five_two :
    TauCeti.Polylog.polylog 5 (2 : ℂ) =
      ((MultipleZeta.polylog 5 (1 / 2) + 2 * Real.log 2 * (riemannZeta 4).re +
          1 / 3 * (Real.log 2) ^ 3 * (riemannZeta 2).re -
          1 / 120 * (Real.log 2) ^ 5 : ℝ) : ℂ) -
        Complex.I * ((Real.pi / 24 * (Real.log 2) ^ 4 : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun t ↦
    ((-Real.log t : ℝ) : ℂ) ^ 3 * (-Complex.log (1 - (t : ℂ) * 2)) / (t : ℂ)
  have hp5 : TauCeti.Polylog.polylog 5 (2 : ℂ) = (6 : ℂ)⁻¹ * ∫ t in (0 : ℝ)..1, g t := by
    have h := TauCeti.Polylog.polylog_nat_add_two 3 (2 : ℂ)
    rw [show (Nat.factorial 3 : ℂ)⁻¹ = (6 : ℂ)⁻¹ by norm_num [Nat.factorial]] at h
    exact h
  set L : ℝ := Real.log 2
  have hk_int : ∀ k : ℕ, IntegrableOn (fun u : ℝ ↦ (-Real.log u) ^ k * (-Real.log (1 - u)) / u)
      (Ioo (0 : ℝ) 1) := fun k ↦ by
    have hi1 : IntegrableOn (fun t : ℝ ↦ 2 * |Real.log t| ^ k) (Ioo (0 : ℝ) 1) := by
      have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        ((intervalIntegrable_pow_mul_log_pow 0 k).norm.const_mul 2)
      exact IntegrableOn.congr_fun h (fun t _ ↦ by simp [Real.norm_eq_abs]) measurableSet_Ioo
    have hi2 : IntegrableOn (fun t : ℝ ↦ 2 * L ^ k * |Real.log (1 - t)|) (Ioo (0 : ℝ) 1) := by
      have hlog := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_left 1
      rw [sub_zero, sub_self] at hlog
      have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (hlog.symm.norm.const_mul (2 * L ^ k))
      exact IntegrableOn.congr_fun h (fun t _ ↦ by simp [Real.norm_eq_abs]) measurableSet_Ioo
    refine (hi1.add hi2).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hlogt_nn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht1.le)
    have hlog1t_nn : 0 ≤ -Real.log (1 - t) :=
      neg_nonneg.mpr (Real.log_nonpos (sub_pos.mpr ht1).le (by linarith))
    have hL_nn : 0 ≤ L := Real.log_nonneg (by norm_num)
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hlogt_nn k) hlog1t_nn) ht0.le)]
    change _ ≤ 2 * |Real.log t| ^ k + 2 * L ^ k * |Real.log (1 - t)|
    rcases le_or_gt t (1 / 2) with hth | hth
    · have hlog_b : -Real.log (1 - t) ≤ 2 * t := by
        have h1 := Real.one_sub_inv_le_log_of_pos (sub_pos.mpr ht1)
        have h2 : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [(sub_pos.mpr ht1).ne']; ring
        have h3 : t / (1 - t) ≤ 2 * t := by rw [div_le_iff₀ (sub_pos.mpr ht1)]; nlinarith
        linarith
      have h1 : (-Real.log t) ^ k * (-Real.log (1 - t)) / t ≤ 2 * |Real.log t| ^ k := by
        rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1.le), div_le_iff₀ ht0]
        calc (-Real.log t) ^ k * (-Real.log (1 - t))
            ≤ (-Real.log t) ^ k * (2 * t) :=
              mul_le_mul_of_nonneg_left hlog_b (pow_nonneg hlogt_nn k)
          _ = 2 * (-Real.log t) ^ k * t := by ring
      have h2 : 0 ≤ 2 * L ^ k * |Real.log (1 - t)| := by positivity
      linarith
    · have hlogt_le : -Real.log t ≤ L := by
        have hlt := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hth.le
        rw [one_div, Real.log_inv] at hlt; linarith
      have hpow_le : (-Real.log t) ^ k ≤ L ^ k := pow_le_pow_left₀ hlogt_nn hlogt_le k
      have h2 : (-Real.log t) ^ k * (-Real.log (1 - t)) / t ≤
          2 * L ^ k * |Real.log (1 - t)| := by
        rw [abs_of_nonpos (Real.log_nonpos (sub_pos.mpr ht1).le (by linarith)), div_le_iff₀ ht0]
        calc (-Real.log t) ^ k * (-Real.log (1 - t))
            ≤ L ^ k * (-Real.log (1 - t)) := mul_le_mul_of_nonneg_right hpow_le hlog1t_nn
          _ ≤ L ^ k * (-Real.log (1 - t)) * (2 * t) :=
              le_mul_of_one_le_right (by positivity) (by linarith)
          _ = 2 * L ^ k * (-Real.log (1 - t)) * t := by ring
      have h1 : 0 ≤ 2 * |Real.log t| ^ k := by positivity
      linarith
  have hreal_poly : ∀ k : ℕ,
      ∫ t in (0 : ℝ)..1, (-Real.log t) ^ k * (-Real.log (1 - t)) / t =
        (k.factorial : ℝ) * (riemannZeta ((k + 2 : ℕ) : ℂ)).re := fun k ↦ by
    have hz := congrArg Complex.re (tauCeti_polylog_nat_add_two_one k)
    have hc : TauCeti.Polylog.polylog (k + 2 : ℕ) 1 =
        (((k.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (-Real.log t) ^ k * (-Real.log (1 - t)) / t :
          ℝ) : ℂ) := by
      rw [TauCeti.Polylog.polylog_nat_add_two, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast, ← integral_complex_ofReal]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [mul_one, show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log (sub_pos.mpr ht.2).le]
      push_cast; rfl
    rw [hc, Complex.ofReal_re] at hz
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    exact (inv_mul_eq_iff_eq_mul₀ hfac).mp hz
  have hpoly_int : ∀ a b : ℝ, IntegrableOn
      (fun u : ℝ ↦ (a + b * (-Real.log u)) ^ 3 * (-Real.log (1 - u)) / u) (Ioo (0 : ℝ) 1) :=
    fun a b ↦ IntegrableOn.congr_fun
      ((((hk_int 0).const_mul (a ^ 3)).add ((hk_int 1).const_mul (3 * a ^ 2 * b))).add
        (((hk_int 2).const_mul (3 * a * b ^ 2)).add ((hk_int 3).const_mul (b ^ 3))))
      (fun u _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioo
  have hpoly_eval : ∀ a b : ℝ,
      ∫ u in (0 : ℝ)..1, (a + b * (-Real.log u)) ^ 3 * (-Real.log (1 - u)) / u =
        a ^ 3 * (riemannZeta 2).re + 3 * a ^ 2 * b * (riemannZeta 3).re +
          6 * a * b ^ 2 * (riemannZeta 4).re + 6 * b ^ 3 * (riemannZeta 5).re := fun a b ↦ by
    have hi : ∀ k : ℕ, IntervalIntegrable
        (fun u : ℝ ↦ (-Real.log u) ^ k * (-Real.log (1 - u)) / u) volume 0 1 := fun k ↦
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hk_int k)
    have hcongr : ∫ u in (0 : ℝ)..1, (a + b * (-Real.log u)) ^ 3 * (-Real.log (1 - u)) / u =
        ∫ u in (0 : ℝ)..1,
          (a ^ 3 * ((-Real.log u) ^ 0 * (-Real.log (1 - u)) / u) +
            (3 * a ^ 2 * b) * ((-Real.log u) ^ 1 * (-Real.log (1 - u)) / u) +
            (3 * a * b ^ 2) * ((-Real.log u) ^ 2 * (-Real.log (1 - u)) / u) +
            b ^ 3 * ((-Real.log u) ^ 3 * (-Real.log (1 - u)) / u)) :=
      intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [hcongr,
      intervalIntegral.integral_add
        (((hi 0).const_mul _).add ((hi 1).const_mul _) |>.add ((hi 2).const_mul _))
        ((hi 3).const_mul _),
      intervalIntegral.integral_add (((hi 0).const_mul _).add ((hi 1).const_mul _))
        ((hi 2).const_mul _),
      intervalIntegral.integral_add ((hi 0).const_mul _) ((hi 1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hreal_poly 0, hreal_poly 1, hreal_poly 2, hreal_poly 3]
    norm_num [Nat.factorial]; ring
  have hphi1_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ s / 2) (1 / 2) (Ioo (0 : ℝ) 1) u := fun u _ ↦
    ((hasDerivAt_id' u).div_const 2).hasDerivWithinAt
  have hphi1_inj : InjOn (fun u : ℝ ↦ u / 2) (Ioo (0 : ℝ) 1) := fun _ _ _ _ h ↦ by linarith
  have hg_left_int : IntervalIntegrable g volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num), ← image_half_mul_Ioo,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        hphi1_deriv hphi1_inj]
    have hc : IntegrableOn
        (fun u : ℝ ↦ (((L + 1 * (-Real.log u)) ^ 3 * (-Real.log (1 - u)) / u : ℝ) : ℂ))
        (Ioo (0 : ℝ) 1) := Complex.ofRealCLM.integrable_comp (hpoly_int L 1)
    refine IntegrableOn.congr_fun hc (fun u hu ↦ ?_) measurableSet_Ioo
    dsimp [g, L]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.log_div hu.1.ne' two_ne_zero,
      show (1 : ℂ) - ((u / 2 : ℝ) : ℂ) * 2 = ((1 - u : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (sub_pos.mpr hu.2).le]
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
    push_cast; field_simp [hu_ne]; ring
  have hg_left_eval : ∫ t in (0 : ℝ)..(1 / 2), g t =
      (((L ^ 3 * (riemannZeta 2).re + 3 * L ^ 2 * (riemannZeta 3).re +
          6 * L * (riemannZeta 4).re + 6 * (riemannZeta 5).re : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      ← image_half_mul_Ioo,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hphi1_deriv hphi1_inj]
    have hcongr : ∫ u in Ioo (0 : ℝ) 1, |(1 : ℝ) / 2| • g (u / 2) =
        (((∫ u in (0 : ℝ)..1, (L + 1 * (-Real.log u)) ^ 3 * (-Real.log (1 - u)) / u : ℝ) :
          ℂ)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      dsimp [g, L]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.log_div hu.1.ne' two_ne_zero,
        show (1 : ℂ) - ((u / 2 : ℝ) : ℂ) * 2 = ((1 - u : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_log (sub_pos.mpr hu.2).le]
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
      push_cast; field_simp [hu_ne]; ring
    rw [hcongr, hpoly_eval L 1]; congr 1; ring
  have hphi2_deriv : ∀ r ∈ Ioo (1 / 2 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ (2 * s)⁻¹) (-(2 * r ^ 2)⁻¹) (Ioo (1 / 2 : ℝ) 1) r := by
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 r :=
      ((hasDerivAt_id' r).const_mul 2).congr_deriv (by ring)
    exact ((hlin.inv (by positivity)).congr_deriv
      (by field_simp [hr0.ne'])).hasDerivWithinAt
  have hphi2_inj : InjOn (fun r : ℝ ↦ (2 * r)⁻¹) (Ioo (1 / 2 : ℝ) 1) :=
    fun r₁ _ r₂ _ h ↦ by have h1 : 2 * r₁ = 2 * r₂ := inv_injective h; linarith
  have hpoint_right : ∀ r ∈ Ioo (1 / 2 : ℝ) 1,
      |-(2 * r ^ 2)⁻¹| • g ((2 * r)⁻¹) =
        ((((L + Real.log r) ^ 3 * (-Real.log (1 - r)) / r +
            (L + Real.log r) ^ 3 * Real.log r / r : ℝ) : ℂ)) -
          Complex.I * ((Real.pi * ((L + Real.log r) ^ 3 / r) : ℝ) : ℂ) := by
    intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
    have hlog_cut : Complex.log (1 - (((2 * r)⁻¹ : ℝ) : ℂ) * 2) =
        ((Real.log (1 - r) - Real.log r : ℝ) : ℂ) + Real.pi * Complex.I := by
      have hsub : (1 : ℂ) - (((2 * r)⁻¹ : ℝ) : ℂ) * 2 =
          (((1 - r) / r : ℝ) : ℂ) * (-1 : ℂ) := by
        have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
        push_cast; field_simp [hr_c]; ring
      rw [hsub, Complex.log_ofReal_mul (div_pos hr1 hr0) (by norm_num),
        Real.log_div hr1.ne' hr0.ne', Complex.log_neg_one, Complex.ofReal_sub]
    dsimp [g]
    rw [abs_neg, abs_of_pos (by positivity : 0 < (2 * r ^ 2)⁻¹), hlog_cut,
      Real.log_inv, neg_neg, Real.log_mul two_ne_zero hr0.ne']
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    dsimp [L]; push_cast; field_simp [hr_c]; ring
  have hint_A_sub : IntegrableOn
      (fun r : ℝ ↦ (L + Real.log r) ^ 3 * (-Real.log (1 - r)) / r) (Ioo (1 / 2 : ℝ) 1) :=
    (IntegrableOn.congr_fun (hpoly_int L (-1)) (fun r _ ↦ by ring) measurableSet_Ioo).mono_set
      fun r hr ↦ ⟨by linarith [hr.1], hr.2⟩
  have hlog_cont : ContinuousOn Real.log (Icc (1 / 2 : ℝ) 1) :=
    Real.continuousOn_log.mono fun r (hr : r ∈ Icc (1 / 2 : ℝ) 1) ↦
      (by linarith [hr.1] : 0 < r).ne'
  have hcont_B : ContinuousOn (fun r : ℝ ↦ (L + Real.log r) ^ 3 * Real.log r / r)
      (Icc (1 / 2 : ℝ) 1) :=
    ContinuousOn.div (((continuousOn_const.add hlog_cont).pow 3).mul hlog_cont) continuousOn_id
      fun r hr ↦ by linarith [hr.1]
  have hcont_C : ContinuousOn (fun r : ℝ ↦ (L + Real.log r) ^ 3 / r) (Icc (1 / 2 : ℝ) 1) :=
    ContinuousOn.div ((continuousOn_const.add hlog_cont).pow 3) continuousOn_id
      fun r hr ↦ by linarith [hr.1]
  have hg_right_int : IntervalIntegrable g volume (1 / 2) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num), ← image_inv_two_mul_Ioo,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hphi2_deriv hphi2_inj]
    have hre_int := hint_A_sub.add
      ((hcont_B.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
    have him_int := ((hcont_C.integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self).const_mul Real.pi
    have hc := (Complex.ofRealCLM.integrable_comp hre_int).sub
      ((Complex.ofRealCLM.integrable_comp him_int).const_mul Complex.I)
    exact IntegrableOn.congr_fun hc (fun r hr ↦ (hpoint_right r hr).symm) measurableSet_Ioo
  have heval_C : ∫ r in (1 / 2 : ℝ)..1, (L + Real.log r) ^ 3 / r = 1 / 4 * L ^ 4 := by
    have hd : ∀ r ∈ uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ 1 / 4 * (L + Real.log s) ^ 4)
          ((L + Real.log r) ^ 3 / r) r := fun r hr ↦ by
      rw [uIcc_of_le (by norm_num)] at hr
      have hr0 : 0 < r := by linarith [hr.1]
      exact ((((Real.hasDerivAt_log hr0.ne').const_add L).pow 4).const_mul
        (1 / 4 : ℝ)).congr_deriv (by field_simp [hr0.ne']; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
        (hcont_C.integrableOn_Icc (μ := volume)))]
    have hhalf : L + Real.log (1 / 2) = 0 := by dsimp [L]; rw [one_div, Real.log_inv]; ring
    rw [Real.log_one, add_zero, hhalf]; ring
  have heval_B : ∫ r in (1 / 2 : ℝ)..1, (L + Real.log r) ^ 3 * Real.log r / r =
      -1 / 20 * L ^ 5 := by
    have hd : ∀ r ∈ uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ 1 / 5 * (L + Real.log s) ^ 5 - 1 / 4 * L * (L + Real.log s) ^ 4)
          ((L + Real.log r) ^ 3 * Real.log r / r) r := fun r hr ↦ by
      rw [uIcc_of_le (by norm_num)] at hr
      have hr0 : 0 < r := by linarith [hr.1]
      have hd1 := (((Real.hasDerivAt_log hr0.ne').const_add L).pow 5).const_mul (1 / 5 : ℝ)
      have hd2 := (((Real.hasDerivAt_log hr0.ne').const_add L).pow 4).const_mul (1 / 4 * L)
      exact (hd1.sub hd2).congr_deriv (by field_simp [hr0.ne']; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
        (hcont_B.integrableOn_Icc (μ := volume)))]
    have hhalf : L + Real.log (1 / 2) = 0 := by dsimp [L]; rw [one_div, Real.log_inv]; ring
    rw [Real.log_one, add_zero, hhalf]; ring
  have heval_A : ∫ r in (1 / 2 : ℝ)..1, (L + Real.log r) ^ 3 * (-Real.log (1 - r)) / r =
      L ^ 3 * (riemannZeta 2).re - 3 * L ^ 2 * (riemannZeta 3).re +
        6 * L * (riemannZeta 4).re - 6 * (riemannZeta 5).re +
        6 * MultipleZeta.polylog 5 (1 / 2) := by
    have hi_all : IntegrableOn
        (fun r : ℝ ↦ (L + Real.log r) ^ 3 * (-Real.log (1 - r)) / r) (Ioo (0 : ℝ) 1) :=
      IntegrableOn.congr_fun (hpoly_int L (-1)) (fun r _ ↦ by ring) measurableSet_Ioo
    have hi_0_half : IntervalIntegrable
        (fun r : ℝ ↦ (L + Real.log r) ^ 3 * (-Real.log (1 - r)) / r) volume 0 (1 / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
        (hi_all.mono_set fun r hr ↦ ⟨hr.1, by linarith [hr.2]⟩)
    have hi_half_1 : IntervalIntegrable
        (fun r : ℝ ↦ (L + Real.log r) ^ 3 * (-Real.log (1 - r)) / r) volume (1 / 2) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hint_A_sub
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_0_half hi_half_1
    have hfull : ∫ r in (0 : ℝ)..1, (L + Real.log r) ^ 3 * (-Real.log (1 - r)) / r =
        L ^ 3 * (riemannZeta 2).re - 3 * L ^ 2 * (riemannZeta 3).re +
          6 * L * (riemannZeta 4).re - 6 * (riemannZeta 5).re := by
      have hc : ∫ r in (0 : ℝ)..1, (L + Real.log r) ^ 3 * (-Real.log (1 - r)) / r =
          ∫ r in (0 : ℝ)..1, (L + (-1) * (-Real.log r)) ^ 3 * (-Real.log (1 - r)) / r :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hc, hpoly_eval L (-1)]; ring
    have hhalf_li5 : ∫ r in (0 : ℝ)..(1 / 2), (L + Real.log r) ^ 3 * (-Real.log (1 - r)) / r =
        -6 * MultipleZeta.polylog 5 (1 / 2) := by
      rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
        ← image_half_mul_Ioo,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hphi1_deriv hphi1_inj]
      have hbridge := MultipleZeta.ofReal_polylog_eq_tauCeti_polylog 5 (z := 1 / 2) (by norm_num)
      rw [show (5 : ℕ) = 3 + 2 from rfl, TauCeti.Polylog.polylog_nat_add_two 3,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        show (Nat.factorial 3 : ℂ)⁻¹ = 1 / 6 by norm_num [Nat.factorial],
        show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl] at hbridge
      have hc_li : ∫ t : ℝ in Ioo (0 : ℝ) 1,
            ((-Real.log t : ℝ) : ℂ) ^ 3 * (-Complex.log (1 - (t : ℂ) * (1 / 2))) / (t : ℂ) =
          (((∫ u in Ioo (0 : ℝ) 1,
            (-Real.log u) ^ 3 * (-Real.log (1 - u / 2)) / u : ℝ) : ℂ)) := by
        rw [← integral_complex_ofReal]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        rw [show (1 : ℂ) - (u : ℂ) * (1 / 2) = ((1 - u / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_log (by linarith [hu.2] : 0 ≤ 1 - u / 2)]
        push_cast; ring
      rw [hc_li] at hbridge
      have hre_li := congrArg Complex.re hbridge
      simp only [Complex.ofReal_re, show (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) by norm_num,
        Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre_li
      have hcongr_u : ∫ u in Ioo (0 : ℝ) 1,
            |(1 : ℝ) / 2| • ((L + Real.log (u / 2)) ^ 3 * (-Real.log (1 - u / 2)) / (u / 2)) =
          -∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 3 * (-Real.log (1 - u / 2)) / u := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        dsimp [L]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.log_div hu.1.ne' two_ne_zero]
        field_simp [hu.1.ne']; ring
      rw [hcongr_u]; linarith
    linarith
  have hg_right_eval : ∫ t in (1 / 2 : ℝ)..1, g t =
      (((L ^ 3 * (riemannZeta 2).re - 3 * L ^ 2 * (riemannZeta 3).re +
          6 * L * (riemannZeta 4).re - 6 * (riemannZeta 5).re +
          6 * MultipleZeta.polylog 5 (1 / 2) - 1 / 20 * L ^ 5 : ℝ) : ℂ)) -
        Complex.I * ((Real.pi * (1 / 4 * L ^ 4) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      ← image_inv_two_mul_Ioo,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hphi2_deriv hphi2_inj,
      setIntegral_congr_fun measurableSet_Ioo hpoint_right]
    have hre_int := hint_A_sub.add
      ((hcont_B.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
    have him_int := ((hcont_C.integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self).const_mul Real.pi
    have hc_re : IntegrableOn
        (fun r : ℝ ↦ (((L + Real.log r) ^ 3 * (-Real.log (1 - r)) / r +
          (L + Real.log r) ^ 3 * Real.log r / r : ℝ) : ℂ)) (Ioo (1 / 2 : ℝ) 1) :=
      Complex.ofRealCLM.integrable_comp hre_int
    have hc_im : IntegrableOn
        (fun r : ℝ ↦ Complex.I * ((Real.pi * ((L + Real.log r) ^ 3 / r) : ℝ) : ℂ))
        (Ioo (1 / 2 : ℝ) 1) :=
      (Complex.ofRealCLM.integrable_comp him_int).const_mul Complex.I
    rw [integral_sub hc_re hc_im, integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal,
      integral_add hint_A_sub (hcont_B.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num), ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num), heval_A, heval_B, heval_C]
    push_cast; ring
  rw [hp5, ← intervalIntegral.integral_add_adjacent_intervals hg_left_int hg_right_int,
    hg_left_eval, hg_right_eval]
  dsimp [L]; push_cast; ring

end Papers.arxiv_2510_15008

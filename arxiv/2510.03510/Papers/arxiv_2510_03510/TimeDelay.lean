module

/-
Source paper attribution (adapted work):
Title: Generalized rational Prony and Bernoulli methods
Creators: Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor, Péter Kovács
Source: arXiv:2510.03510 (2025-10-03 staged source; metadata offline),
  https://arxiv.org/abs/2510.03510
Copyright: Copyright © 2025 Tamás Dózsa, Matthias Voigt, Zoltán Szabó, József Bokor,
  and Péter Kovács (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Warranty disclaimer: Provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
Modifications: Adapted into an AI-generated Lean 4 formalization with module documentation.
Non-endorsement: The original authors do not endorse this formalization or its modifications.
-/

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import PaperLib.Analysis.Complex.HardySpace.PaleyWiener
public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import PaperLib.Analysis.Complex.WienerDivision
public import Papers.arxiv_2510_03510.GeneralizedBernoulli
public import Papers.arxiv_2510_03510.RationalProny

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Pole Identification of Time-Delayed Continuous-Time LTI Systems

Formalization of Section 5.2 (and $\mathfrak{F}$ from Section 2.1) of
`arxiv_version.tex` (`arXiv:2510.03510`): delayed transfer
functions $H_\tau(s) = e^{-\tau s} \sum_{k=1}^M c_k / (s - \lambda_k) \in H^2(\mathbb{C}_+)$,
Laplace transforms of $h_\tau(t)$, principal-value Fourier–Laplace inversion, discrete sampling
into $W_+(\mathbb{D}) \subseteq H^2(\mathbb{T})$ (matching $\mathcal{Z}_w[g]$ at $w = 1$), strip
injectivity of $\lambda \mapsto e^{m_0 \lambda}$, pole isolation via $S^*$, repaired shifted
GOP/GROP Hankel recovery, generalized Bernoulli pole recovery, and the 3-pole benchmark.

## Main declarations

- `Papers.arxiv_2510_03510.delayedTransfer`, `Papers.arxiv_2510_03510.delayedImpulse`,
  `Papers.arxiv_2510_03510.memLp_delayedImpulse`,
  `Papers.arxiv_2510_03510.halfPlaneLaplace_delayedImpulse_eq`,
  `Papers.arxiv_2510_03510.isInHalfPlaneHardy_delayedTransfer`,
  `Papers.arxiv_2510_03510.tendsto_pv_exp_div_sub_of_neg`,
  `Papers.arxiv_2510_03510.tendsto_pv_exp_div_sub_of_pos`,
  `Papers.arxiv_2510_03510.tendsto_pv_delayedTransfer`,
  `Papers.arxiv_2510_03510.tendsto_pv_delaySampleSeq_zero`,
  `Papers.arxiv_2510_03510.tendsto_pv_delaySampleSeq_succ`,
  `Papers.arxiv_2510_03510.exp_mul_injOn_strip`,
  `Papers.arxiv_2510_03510.exp_mul_mem_ball_of_openLeftHalfPlane`,
  `Papers.arxiv_2510_03510.star_exp_mul_mem_ball_of_openLeftHalfPlane`,
  `Papers.arxiv_2510_03510.delaySampleSeq`,
  `Papers.arxiv_2510_03510.summable_norm_delaySampleSeq`,
  `Papers.arxiv_2510_03510.memℓp_delaySampleSeq`, `Papers.arxiv_2510_03510.delayHardy`,
  `Papers.arxiv_2510_03510.wienerSeries_delaySampleSeq_eq`,
  `Papers.arxiv_2510_03510.diskFunction_delayHardy`,
  `Papers.arxiv_2510_03510.diskFunction_delayHardy_eq_zTransform`,
  `Papers.arxiv_2510_03510.zTransform_delaySampleSeq_closedBall`,
  `Papers.arxiv_2510_03510.delayHardy_eq_reproducingKernel_sub`,
  `Papers.arxiv_2510_03510.hardyBackwardShift_delayHardy`,
  `Papers.arxiv_2510_03510.hardyBackwardShift_delayHardy_mem_modelSpace`,
  `Papers.arxiv_2510_03510.hardyBasis_repr_iterated_hardyBackwardShift_delayHardy`,
  `Papers.arxiv_2510_03510.delayHardy_meanEval_pow`,
  `Papers.arxiv_2510_03510.hardyBackwardShift_delayHardy_eq_rationalTransfer`,
  `Papers.arxiv_2510_03510.delayHardy_shifted_hankel_eq`,
  `Papers.arxiv_2510_03510.delayHardy_shifted_hankel_unique_solution`,
  `Papers.arxiv_2510_03510.delayHardy_recover_pole_of_root`,
  `Papers.arxiv_2510_03510.delaySampleSeq_shifted_gop_unique_solution`,
  `Papers.arxiv_2510_03510.hardyBackwardShift_delayHardy_gbern_rate`,
  `Papers.arxiv_2510_03510.hardyBackwardShift_delayHardy_gbern_recover`,
  `Papers.arxiv_2510_03510.hardyBackwardShift_delayHardy_gbern_recover_of_two_le`,
  `Papers.arxiv_2510_03510.delay_hankel_unrepaired_one_pole_counterexample`.
- `Papers.arxiv_2510_03510.delayBenchmarkLam`, `Papers.arxiv_2510_03510.delayBenchmarkCoeffs`,
  `Papers.arxiv_2510_03510.delayBenchmarkLam_mem_openLeftHalfPlane`,
  `Papers.arxiv_2510_03510.delayBenchmarkCoeffs_ne_zero`,
  `Papers.arxiv_2510_03510.delayBenchmarkLam_injective`,
  `Papers.arxiv_2510_03510.delayBenchmark_delay_bounds`,
  `Papers.arxiv_2510_03510.delayBenchmark_mem_strip`,
  `Papers.arxiv_2510_03510.delayBenchmark_discPoles_injective`,
  `Papers.arxiv_2510_03510.delayBenchmark_shifted_hankel_unique_solution`,
  `Papers.arxiv_2510_03510.delayBenchmark_gbern_recover`,
  `Papers.arxiv_2510_03510.delayBenchmark_unrepaired_hankel_counterexample`.

## Source correspondence

In `arxiv_version.tex` (`arXiv:2510.03510`):
- `\label{eq:trfcont}`, `\label{eq:trfDelayed}`: `Papers.arxiv_2510_03510.delayedTransfer`.
- `\label{eq:delayedEval}`, `\label{eq:conresp}`: `Papers.arxiv_2510_03510.delayedImpulse`,
  `Papers.arxiv_2510_03510.memLp_delayedImpulse`,
  `Papers.arxiv_2510_03510.halfPlaneLaplace_delayedImpulse_eq`,
  `Papers.arxiv_2510_03510.isInHalfPlaneHardy_delayedTransfer`,
  `Papers.arxiv_2510_03510.tendsto_pv_delayedTransfer`.
- `\label{eq:imprespdel}`, `\label{eq:discPolesDelaySys}`:
  `Papers.arxiv_2510_03510.delaySampleSeq`,
  `Papers.arxiv_2510_03510.delaySampleSeq_succ_eq_sum`,
  `Papers.arxiv_2510_03510.tendsto_pv_delaySampleSeq_zero`,
  `Papers.arxiv_2510_03510.tendsto_pv_delaySampleSeq_succ`,
  `Papers.arxiv_2510_03510.summable_norm_delaySampleSeq`,
  `Papers.arxiv_2510_03510.memℓp_delaySampleSeq`, `Papers.arxiv_2510_03510.exp_mul_injOn_strip`,
  `Papers.arxiv_2510_03510.exp_mul_mem_ball_of_openLeftHalfPlane`.
- `\label{eq:Gdel}`, lines 848–860 (repaired): `Papers.arxiv_2510_03510.delayHardy`,
  `Papers.arxiv_2510_03510.wienerSeries_delaySampleSeq_eq`,
  `Papers.arxiv_2510_03510.diskFunction_delayHardy`,
  `Papers.arxiv_2510_03510.diskFunction_delayHardy_eq_zTransform`,
  `Papers.arxiv_2510_03510.zTransform_delaySampleSeq_closedBall`,
  `Papers.arxiv_2510_03510.delayHardy_eq_reproducingKernel_sub`,
  `Papers.arxiv_2510_03510.hardyBackwardShift_delayHardy`,
  `Papers.arxiv_2510_03510.hardyBackwardShift_delayHardy_mem_modelSpace`,
  `Papers.arxiv_2510_03510.hardyBasis_repr_iterated_hardyBackwardShift_delayHardy`,
  `Papers.arxiv_2510_03510.delayHardy_meanEval_pow`,
  `Papers.arxiv_2510_03510.hardyBackwardShift_delayHardy_eq_rationalTransfer`,
  `Papers.arxiv_2510_03510.delayHardy_shifted_hankel_eq`,
  `Papers.arxiv_2510_03510.delayHardy_shifted_hankel_unique_solution`,
  `Papers.arxiv_2510_03510.delayHardy_recover_pole_of_root`,
  `Papers.arxiv_2510_03510.delaySampleSeq_shifted_gop_unique_solution`,
  `Papers.arxiv_2510_03510.hardyBackwardShift_delayHardy_gbern_rate`,
  `Papers.arxiv_2510_03510.hardyBackwardShift_delayHardy_gbern_recover`,
  `Papers.arxiv_2510_03510.hardyBackwardShift_delayHardy_gbern_recover_of_two_le`,
  `Papers.arxiv_2510_03510.delay_hankel_unrepaired_one_pole_counterexample`.
- Lines 863–870: `Papers.arxiv_2510_03510.delayBenchmarkLam`,
  `Papers.arxiv_2510_03510.delayBenchmarkCoeffs`, validation lemmas,
  `Papers.arxiv_2510_03510.delayBenchmark_shifted_hankel_unique_solution`,
  `Papers.arxiv_2510_03510.delayBenchmark_gbern_recover`, and
  `Papers.arxiv_2510_03510.delayBenchmark_unrepaired_hankel_counterexample`.

## Formalization Notes

- `eq:conresp` holds as a symmetric principal value at all `t ≠ τ` regardless of the Heaviside
  value at `t = τ`; with `0 < τ < m₀`, `(n + 1) * m₀` and `0` satisfy `t ≠ τ`.
- In `arXiv:2510.03510` (Section 5.2, lines 850–858), the GOP and GROP `M × M` Hankel systems
  for `g` (`eq:gseq`) and `G` (`eq:Gdel`) start at exponent `m + j = 0`, where `g_0 = 𝔉(G) = 0`
  due to the constant-term mirror-image pole at `0` with residue `-∑ \tilde{c}_k`. Whenever
  `∑ \tilde{c}_k ≠ 0`, row `0` drops `p_0 ∑ \tilde{c}_k`: for `M = 1` the unshifted `1 × 1`
  system has no solution (`delay_hankel_unrepaired_one_pole_counterexample`), and on the 3-pole
  benchmark `pronyPoly α id` fails row `0` (`delayBenchmark_unrepaired_hankel_counterexample`);
  moreover line 852 states that the roots of `P_{\Lambda(S^{\#})}` coincide with the
  continuous-time parameters `\lambda_k` rather than `\alpha_k = e^{m_0 \lambda_k}`. Shifting
  the Hankel exponent by `1` (applying GOP to `seqShiftOp g` or GROP/GB to `S^* G`) isolates the
  pole at `0` and uniquely recovers `pronyPoly α id` (`delaySampleSeq_shifted_gop_unique_solution`,
  `delayHardy_shifted_hankel_unique_solution`) and each `B_a`-dominant discrete pole
  (`hardyBackwardShift_delayHardy_gbern_recover`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2510_03510

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Interval Matrix

/-! ### Delayed Transfer Function, Impulse Response, and $H^2(\mathbb{C}_+)$ -/

section ContinuousTimeDelay

/-- Delayed continuous-time transfer function
$H_\tau(s) = e^{-\tau s} \sum_{k=1}^M \frac{c_k}{s - \lambda_k}$. -/
def delayedTransfer {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-(τ : ℂ) * s) * ∑ k : Fin M, c k / (s - lam k)

/-- Definitional unfolding of `Papers.arxiv_2510_03510.delayedTransfer`. -/
theorem delayedTransfer_def {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ) (s : ℂ) :
    delayedTransfer c lam τ s =
      Complex.exp (-(τ : ℂ) * s) * ∑ k : Fin M, c k / (s - lam k) := rfl

/-- Delayed impulse response
$h_\tau(t) = \sum_{k=1}^M c_k e^{\lambda_k (t - \tau)} u(t - \tau)$, modeled with `τ ≤ t`. -/
def delayedImpulse {M : ℕ} (c lam : Fin M → ℂ) (τ t : ℝ) : ℂ :=
  if τ ≤ t then ∑ k : Fin M, c k * Complex.exp (lam k * ((t - τ : ℝ) : ℂ)) else 0

/-- Definitional unfolding of `Papers.arxiv_2510_03510.delayedImpulse`. -/
theorem delayedImpulse_def {M : ℕ} (c lam : Fin M → ℂ) (τ t : ℝ) :
    delayedImpulse c lam τ t =
      if τ ≤ t then ∑ k : Fin M, c k * Complex.exp (lam k * ((t - τ : ℝ) : ℂ)) else 0 := rfl

/-- Below the delay threshold `t < τ`, `delayedImpulse` vanishes. -/
@[simp] theorem delayedImpulse_of_lt {M : ℕ} (c lam : Fin M → ℂ) {τ t : ℝ} (ht : t < τ) :
    delayedImpulse c lam τ t = 0 := by simp [delayedImpulse_def, not_le_of_gt ht]

/-- At or above the delay threshold `τ ≤ t`, `delayedImpulse` is a finite exponential sum. -/
theorem delayedImpulse_of_le {M : ℕ} (c lam : Fin M → ℂ) {τ t : ℝ} (ht : τ ≤ t) :
    delayedImpulse c lam τ t = ∑ k : Fin M, c k * Complex.exp (lam k * ((t - τ : ℝ) : ℂ)) := by
  simp [delayedImpulse_def, ht]

private lemma sub_pole_ne_zero_of_closedRightHalfPlane {lam : ℂ}
    (hlam : lam ∈ Complex.openLeftHalfPlane) {s : ℂ} (hs : s ∈ Complex.closedRightHalfPlane) :
    s - lam ≠ 0 := fun h0 ↦ by
  have hre : (s - lam).re = 0 := by rw [h0]; rfl
  simp only [Complex.sub_re] at hre
  linarith [Complex.mem_closedRightHalfPlane_iff.mp hs, Complex.mem_openLeftHalfPlane_iff.mp hlam]

private lemma ae_ne_Ioi (τ : ℝ) : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), t ≠ τ := by
  rw [ae_iff]
  exact measure_mono_null (fun t (ht : ¬t ≠ τ) ↦ not_not.mp ht)
    (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton τ)))

private lemma memLp_indicator_Ioi_exp {lam : ℂ} (hlam : lam ∈ Complex.openLeftHalfPlane)
    {τ : ℝ} (hτ : 0 ≤ τ) (c : ℂ) :
    MemLp (Set.indicator (Set.Ioi τ)
        (fun t : ℝ ↦ c * Complex.exp (lam * ((t - τ : ℝ) : ℂ))))
      2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hτ)]
  refine (memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by fun_prop))).mpr ?_
  have hre : 2 * lam.re < 0 := by linarith [Complex.mem_openLeftHalfPlane_iff.mp hlam]
  have heq : (fun t : ℝ ↦ ‖c * Complex.exp (lam * ((t - τ : ℝ) : ℂ))‖ ^ 2) =
      fun t : ℝ ↦ (‖c‖ ^ 2 * Real.exp (-2 * lam.re * τ)) * Real.exp ((2 * lam.re) * t) := by
    ext t; have hmr : (lam * ((t - τ : ℝ) : ℂ)).re = lam.re * (t - τ) := by simp
    rw [norm_mul, Complex.norm_exp, hmr, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
      mul_assoc, ← Real.exp_add]; congr 2; ring
  change Integrable (fun t : ℝ ↦ ‖c * Complex.exp (lam * ((t - τ : ℝ) : ℂ))‖ ^ 2)
    (volume.restrict (Set.Ioi τ))
  rw [heq]; exact (integrableOn_exp_mul_Ioi hre τ).const_mul _

/-- For `0 ≤ τ` and poles in `openLeftHalfPlane`, `delayedImpulse c lam τ` is in
$L^2(0, \infty)$. -/
theorem memLp_delayedImpulse {M : ℕ} (c lam : Fin M → ℂ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) :
    MemLp (delayedImpulse c lam τ) 2 (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine (memLp_finsetSum Finset.univ fun k _ ↦
    memLp_indicator_Ioi_exp (hlam k) hτ (c k)).ae_eq ?_
  filter_upwards [ae_ne_Ioi τ] with t ht
  by_cases hlt : τ < t
  · simp [hlt, delayedImpulse_of_le c lam hlt.le]
  · simp [hlt, delayedImpulse_of_lt c lam (lt_of_le_of_ne (not_lt.mp hlt) ht)]

/-- For `0 ≤ τ`, poles in `openLeftHalfPlane`, and `s ∈ openRightHalfPlane`, the unilateral
Laplace transform of `delayedImpulse c lam τ` equals `delayedTransfer c lam τ s`. -/
theorem halfPlaneLaplace_delayedImpulse_eq {M : ℕ} (c lam : Fin M → ℂ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    Complex.halfPlaneLaplace (delayedImpulse c lam τ) s = delayedTransfer c lam τ s := by
  rw [Complex.halfPlaneLaplace_def]
  let integrand : Fin M → ℝ → ℂ := fun k t ↦
    (c k * Complex.exp (-lam k * (τ : ℂ))) * Complex.exp ((lam k - s) * (t : ℂ))
  have hae : (fun t : ℝ ↦ delayedImpulse c lam τ t * Complex.exp (-s * (t : ℂ))) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))]
      Set.indicator (Set.Ioi τ) (fun t : ℝ ↦ ∑ k : Fin M, integrand k t) := by
    filter_upwards [ae_ne_Ioi τ] with t ht
    by_cases hlt : τ < t
    · rw [Set.indicator_of_mem hlt, delayedImpulse_of_le c lam hlt.le, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [integrand]; rw [mul_assoc, mul_assoc]; congr 1
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    · rw [Set.indicator_of_notMem hlt,
        delayedImpulse_of_lt c lam (lt_of_le_of_ne (not_lt.mp hlt) ht), zero_mul]
  have hre_lt (k : Fin M) : (lam k - s).re < 0 := by
    simp only [Complex.sub_re]
    linarith [Complex.mem_openLeftHalfPlane_iff.mp (hlam k),
      Complex.mem_openRightHalfPlane_iff.mp hs]
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hτ), MeasureTheory.integral_finsetSum _ fun k _ ↦
      (integrableOn_exp_mul_complex_Ioi (hre_lt k) τ).const_mul _,
    delayedTransfer_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (hre_lt k) τ,
    show -Complex.exp ((lam k - s) * (τ : ℂ)) / (lam k - s) = Complex.exp ((lam k - s) *
      (τ : ℂ)) / (s - lam k) from by rw [← neg_div_neg_eq, neg_neg, neg_sub],
    mul_div_assoc', mul_div_assoc', mul_assoc (c k), ← Complex.exp_add,
    show -lam k * (τ : ℂ) + (lam k - s) * (τ : ℂ) = -(τ : ℂ) * s by ring]; ring

private lemma isInHalfPlaneHardy_exp_mul_inv_sub {lam : ℂ}
    (hlam : lam ∈ Complex.openLeftHalfPlane) {τ : ℝ} (hτ : 0 ≤ τ) :
    Complex.IsInHalfPlaneHardy (fun s : ℂ ↦ Complex.exp (-(τ : ℂ) * s) * (s - lam)⁻¹) := by
  have ha : 0 < -lam.re := neg_pos.mpr (Complex.mem_openLeftHalfPlane_iff.mp hlam)
  have hne : ∀ s ∈ Complex.closedRightHalfPlane, s - lam ≠ 0 :=
    fun s hs ↦ sub_pole_ne_zero_of_closedRightHalfPlane hlam hs
  refine Complex.isInHalfPlaneHardy_of_norm_le_div
    ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuousOn_id.sub continuousOn_const).inv₀ hne))
    (fun s hs ↦ ((differentiableAt_id.const_mul (-(τ : ℂ))).cexp.mul
      ((differentiableAt_id.sub (differentiableAt_const lam)).inv (hne s
        (Complex.openRightHalfPlane_subset_closedRightHalfPlane hs)))).differentiableWithinAt)
    ⟨(1 + ‖lam‖) / (-lam.re) + 1, fun s hs ↦ ?_⟩
  · have hexp_le : ‖Complex.exp (-(τ : ℂ) * s)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      nlinarith [Complex.mem_closedRightHalfPlane_iff.mp hs]
    have hre_le : -lam.re ≤ ‖s - lam‖ := (show -lam.re ≤ (s - lam).re by
      simp only [Complex.sub_re]; linarith [Complex.mem_closedRightHalfPlane_iff.mp hs]).trans
      (Complex.re_le_norm _)
    have htri : ‖s‖ ≤ ‖s - lam‖ + ‖lam‖ := by
      simpa [sub_add_cancel] using norm_add_le (s - lam) lam
    have hmul : 1 + ‖lam‖ ≤ (1 + ‖lam‖) / (-lam.re) * ‖s - lam‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]; nlinarith [norm_nonneg lam]
    have hinv_le : ‖(s - lam)⁻¹‖ ≤ ((1 + ‖lam‖) / (-lam.re) + 1) / (1 + ‖s‖) := by
      rw [norm_inv, inv_eq_one_div]
      exact (div_le_div_iff₀ (ha.trans_le hre_le) (by positivity)).mpr (by linarith)
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)).trans_eq (one_mul _)).trans hinv_le

/-- For `0 ≤ τ` and poles in `openLeftHalfPlane`, `delayedTransfer c lam τ` belongs to
$H^2(\mathbb{C}_+)$. -/
theorem isInHalfPlaneHardy_delayedTransfer {M : ℕ} (c lam : Fin M → ℂ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) :
    Complex.IsInHalfPlaneHardy (delayedTransfer c lam τ) := by
  have hsum_hardy : ∀ s : Finset (Fin M), Complex.IsInHalfPlaneHardy
      (fun z : ℂ ↦ ∑ k ∈ s, c k • (Complex.exp (-(τ : ℂ) * z) * (z - lam k)⁻¹)) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simpa using Complex.isInHalfPlaneHardy_zero
    | @insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      exact ((isInHalfPlaneHardy_exp_mul_inv_sub (hlam k) hτ).smul (c k)).add ih
  refine (hsum_hardy Finset.univ).congr fun z _ ↦ ?_
  rw [delayedTransfer_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, div_eq_mul_inv]; ring

end ContinuousTimeDelay

/-! ### Principal-Value Fourier–Laplace Inversion -/

section PrincipalValueInversion

private def poleKernel (lam : ℂ) (a : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (s * (a : ℂ)) * (s - lam)⁻¹

private lemma poleKernel_imagAxis_mul (lam : ℂ) (a R : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ ω in (-R)..R, Complex.exp (Complex.I * (ω : ℂ) * (a : ℂ)) /
        (Complex.I * (ω : ℂ) - lam) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Complex.I • ∫ y in (-R)..R, poleKernel lam a ((0 : ℂ) + (y : ℂ) * Complex.I)) := by
  have heq : (fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (a : ℂ)) /
        (Complex.I * (ω : ℂ) - lam)) =
      fun y : ℝ ↦ poleKernel lam a ((0 : ℂ) + (y : ℂ) * Complex.I) := by
    ext y; simp [poleKernel, div_eq_mul_inv, mul_comm (y : ℂ) Complex.I]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  rw [heq, smul_eq_mul]
  calc (2 * (Real.pi : ℂ))⁻¹ * ∫ y in (-R)..R, poleKernel lam a ((0 : ℂ) + (y : ℂ) * Complex.I)
      = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I) *
          ∫ y in (-R)..R, poleKernel lam a ((0 : ℂ) + (y : ℂ) * Complex.I) := by
        congr 1; field_simp [hI]
    _ = _ := mul_assoc _ _ _

private lemma norm_exp_rect_pt (x y a : ℝ) :
    ‖Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * (a : ℂ))‖ = Real.exp (a * x) := by
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]; rw [mul_comm x a]

private lemma continuous_poleKernel_line {lam : ℂ} {a : ℝ} {γ : ℝ → ℂ}
    (hγ : Continuous γ) (hne : ∀ t : ℝ, γ t - lam ≠ 0) :
    Continuous (fun t : ℝ ↦ poleKernel lam a (γ t)) :=
  (Complex.continuous_exp.comp (hγ.mul continuous_const)).mul ((hγ.sub continuous_const).inv₀ hne)

private lemma norm_integral_horiz_le {lam : ℂ} {a u v y₀ R : ℝ} (huv : u ≤ v)
    (hR : |lam.im| < R) (hy : |y₀| = R) :
    ‖∫ x in u..v, poleKernel lam a ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖ ≤
      (R - |lam.im|)⁻¹ * ∫ x in u..v, Real.exp (a * x) := by
  have hden_pos : 0 < R - |lam.im| := sub_pos.mpr hR
  have him_ge : R - |lam.im| ≤ |y₀ - lam.im| := by linarith [abs_sub_abs_le_abs_sub y₀ lam.im, hy]
  have hcont : Continuous (fun x : ℝ ↦ poleKernel lam a ((x : ℂ) + (y₀ : ℂ) * Complex.I)) :=
    continuous_poleKernel_line (Complex.continuous_ofReal.add continuous_const) fun x h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
        Complex.zero_im] at him
      have h0' : |y₀ - lam.im| = 0 := by simp [him]
      linarith
  calc ‖∫ x in u..v, poleKernel lam a ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖
      ≤ ∫ x in u..v, ‖poleKernel lam a ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖ :=
        intervalIntegral.norm_integral_le_integral_norm huv
    _ ≤ ∫ x in u..v, (R - |lam.im|)⁻¹ * Real.exp (a * x) :=
        intervalIntegral.integral_mono_on huv ((Continuous.norm hcont).intervalIntegrable u v)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ ↦ by
            have h1 : |((x : ℂ) + (y₀ : ℂ) * Complex.I - lam).im| = |y₀ - lam.im| := by simp
            rw [poleKernel, norm_mul, norm_inv, norm_exp_rect_pt, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (inv_anti₀ hden_pos (him_ge.trans (h1 ▸ Complex.abs_im_le_norm _)))
              (Real.exp_pos _).le
    _ = (R - |lam.im|)⁻¹ * ∫ x in u..v, Real.exp (a * x) := intervalIntegral.integral_const_mul _ _

private lemma norm_integral_vert_le {lam : ℂ} {a x₀ δ R : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hre : δ ≤ |x₀ - lam.re|) :
    ‖Complex.I • ∫ y in (-R)..R, poleKernel lam a ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (2 * R) * δ⁻¹ * Real.exp (a * x₀) := by
  have hcont : Continuous (fun y : ℝ ↦ poleKernel lam a ((x₀ : ℂ) + (y : ℂ) * Complex.I)) :=
    continuous_poleKernel_line
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun y h0 ↦ by
        have hre0 := congrArg Complex.re h0
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.zero_re] at hre0
        have h0' : |x₀ - lam.re| = 0 := by simp [hre0]
        linarith
  rw [norm_smul, Complex.norm_I, one_mul]
  calc ‖∫ y in (-R)..R, poleKernel lam a ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ ∫ y in (-R)..R, ‖poleKernel lam a ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ _ in (-R)..R, δ⁻¹ * Real.exp (a * x₀) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((Continuous.norm hcont).intervalIntegrable (-R) R) intervalIntegrable_const fun y _ ↦ by
            have h1 : |((x₀ : ℂ) + (y : ℂ) * Complex.I - lam).re| = |x₀ - lam.re| := by simp
            rw [poleKernel, norm_mul, norm_inv, norm_exp_rect_pt, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (inv_anti₀ hδ (hre.trans (h1 ▸ Complex.abs_re_le_norm _))) (Real.exp_pos _).le
    _ = (2 * R) * δ⁻¹ * Real.exp (a * x₀) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma tendsto_horiz_exp_inv {lam : ℂ} {a : ℝ} (u v y₀ : ℝ → ℝ) (C R₀ : ℝ)
    (hR₀ : |lam.im| < R₀) (huv : ∀ R ≥ R₀, u R ≤ v R) (hy : ∀ R ≥ R₀, |y₀ R| = R)
    (hexp : ∀ R ≥ R₀, ∫ x in (u R)..(v R), Real.exp (a * x) ≤ C) :
    Tendsto (fun R : ℝ ↦ ∫ x in (u R)..(v R),
        poleKernel lam a ((x : ℂ) + (y₀ R : ℂ) * Complex.I)) atTop (𝓝 (0 : ℂ)) := by
  refine squeeze_zero_norm' (a := fun R ↦ (R - |lam.im|)⁻¹ * C) ?_ ?_
  · filter_upwards [eventually_ge_atTop R₀] with R hR
    have hRim : |lam.im| < R := hR₀.trans_le hR
    exact (norm_integral_horiz_le (huv R hR) hRim (hy R hR)).trans
      (mul_le_mul_of_nonneg_left (hexp R hR) (inv_nonneg.mpr (sub_pos.mpr hRim).le))
  · have hsub : Tendsto (fun R : ℝ ↦ R - |lam.im|) atTop atTop :=
      ((tendsto_id (x := (atTop : Filter ℝ))).atTop_add tendsto_const_nhds).congr
        fun R ↦ by dsimp; rw [sub_eq_add_neg]
    simpa using (tendsto_inv_atTop_zero.comp hsub).mul_const C

/-- Single-pole symmetric Cauchy principal value for `a < 0`: the integral along `iℝ` vanishes
by closing the contour in the right half-plane. -/
theorem tendsto_pv_exp_div_sub_of_neg {lam : ℂ} (hlam : lam ∈ Complex.openLeftHalfPlane)
    {a : ℝ} (ha : a < 0) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ ω in (-R)..R, Complex.exp (Complex.I * (ω : ℂ) * (a : ℂ)) /
          (Complex.I * (ω : ℂ) - lam))
      atTop (𝓝 0) := by
  let R₀ : ℝ := |lam.im| + 1; have hR₀ : |lam.im| < R₀ := lt_add_one _
  have hev : (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
      ∫ ω in (-R)..R, Complex.exp (Complex.I * (ω : ℂ) * (a : ℂ)) /
        (Complex.I * (ω : ℂ) - lam)) =ᶠ[atTop] fun R : ℝ ↦
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ x in (0 : ℝ)..R, poleKernel lam a ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
          (∫ x in (0 : ℝ)..R, poleKernel lam a ((x : ℂ) + (R : ℂ) * Complex.I)) +
          Complex.I • ∫ y in (-R)..R, poleKernel lam a ((R : ℂ) + (y : ℂ) * Complex.I)) := by
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hR_pos : 0 < R := (abs_nonneg lam.im).trans_lt (hR₀.trans_le hR)
    have hdiff : DifferentiableOn ℂ (poleKernel lam a) ([[0, R]] ×ℂ [[-R, R]]) := fun z hz ↦ by
      rw [uIcc_of_le hR_pos.le] at hz
      have hne := sub_pole_ne_zero_of_closedRightHalfPlane hlam
        (Complex.mem_closedRightHalfPlane_iff.mpr hz.1.1)
      exact ((differentiableAt_id.mul_const (a : ℂ)).cexp.mul
        ((differentiableAt_id.sub (differentiableAt_const lam)).inv hne)).differentiableWithinAt
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (poleKernel lam a) ⟨0, -R⟩ ⟨R, R⟩ hdiff
    change (∫ x in (0 : ℝ)..R, poleKernel lam a ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ x in (0 : ℝ)..R, poleKernel lam a ((x : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I • (∫ y in (-R)..R, poleKernel lam a ((R : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in (-R)..R, poleKernel lam a ((0 : ℂ) + (y : ℂ) * Complex.I)) = 0
      at hrect
    rw [poleKernel_imagAxis_mul, show Complex.I •
        ∫ y in (-R)..R, poleKernel lam a ((0 : ℂ) + (y : ℂ) * Complex.I) =
      (∫ x in (0 : ℝ)..R, poleKernel lam a ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) -
        (∫ x in (0 : ℝ)..R, poleKernel lam a ((x : ℂ) + (R : ℂ) * Complex.I)) +
        Complex.I • (∫ y in (-R)..R, poleKernel lam a ((R : ℂ) + (y : ℂ) * Complex.I))
      from by linear_combination -hrect]
  refine Tendsto.congr' hev.symm ?_
  have hexp (R : ℝ) (hR : R₀ ≤ R) : ∫ x in (0 : ℝ)..R, Real.exp (a * x) ≤ (-a)⁻¹ := by
    rw [intervalIntegral.integral_of_le ((abs_nonneg lam.im).trans (hR₀.trans_le hR).le)]
    exact (setIntegral_mono_set (integrableOn_exp_mul_Ioi ha 0)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) Set.Ioc_subset_Ioi_self.eventuallySubset).trans_eq
      (by rw [integral_exp_mul_Ioi ha 0, mul_zero, Real.exp_zero]; simp [div_eq_mul_inv])
  have hbot := tendsto_horiz_exp_inv (fun _ ↦ 0) (fun R ↦ R) (fun R ↦ -R) (-a)⁻¹ R₀ hR₀
    (fun R hR ↦ (abs_nonneg lam.im).trans (hR₀.trans_le hR).le)
    (fun R hR ↦ by rw [abs_neg, abs_of_pos ((abs_nonneg lam.im).trans_lt (hR₀.trans_le hR))]) hexp
  have htop := tendsto_horiz_exp_inv (fun _ ↦ 0) (fun R ↦ R) (fun R ↦ R) (-a)⁻¹ R₀ hR₀
    (fun R hR ↦ (abs_nonneg lam.im).trans (hR₀.trans_le hR).le)
    (fun R hR ↦ abs_of_pos ((abs_nonneg lam.im).trans_lt (hR₀.trans_le hR))) hexp
  have hright : Tendsto (fun R : ℝ ↦
      Complex.I • ∫ y in (-R)..R, poleKernel lam a ((R : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (0 : ℂ)) := by
    refine squeeze_zero_norm' (a := fun R ↦ 2 * Real.exp (a * R)) ?_ (by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)).const_mul 2)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
    exact (norm_integral_vert_le hR hR ((show R ≤ R - lam.re by
      linarith [Complex.mem_openLeftHalfPlane_iff.mp hlam]).trans (le_abs_self _))).trans_eq
      (by field_simp [hR.ne'])
  simpa only [sub_self, zero_add, mul_zero] using
    (tendsto_const_nhds (x := (2 * (Real.pi : ℂ) * Complex.I)⁻¹)).mul ((hbot.sub htop).add hright)

/-- Single-pole symmetric Cauchy principal value for `0 < a`: closing the contour in the left
half-plane encloses `lam` and picks up its residue `exp (lam * a)`. -/
theorem tendsto_pv_exp_div_sub_of_pos {lam : ℂ} (hlam : lam ∈ Complex.openLeftHalfPlane)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ ω in (-R)..R, Complex.exp (Complex.I * (ω : ℂ) * (a : ℂ)) /
          (Complex.I * (ω : ℂ) - lam))
      atTop (𝓝 (Complex.exp (lam * (a : ℂ)))) := by
  have hlam_re : lam.re < 0 := Complex.mem_openLeftHalfPlane_iff.mp hlam
  let R₀ : ℝ := max (2 * (-lam.re)) (|lam.im| + 1)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hR₀_im : |lam.im| < R₀ := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hev : (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
      ∫ ω in (-R)..R, Complex.exp (Complex.I * (ω : ℂ) * (a : ℂ)) /
        (Complex.I * (ω : ℂ) - lam)) =ᶠ[atTop] fun R : ℝ ↦
      Complex.exp (lam * (a : ℂ)) + (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (-(∫ x in (-R)..(0 : ℝ), poleKernel lam a ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) +
          (∫ x in (-R)..(0 : ℝ), poleKernel lam a ((x : ℂ) + (R : ℂ) * Complex.I)) +
          Complex.I • ∫ y in (-R)..R, poleKernel lam a (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hrect := Complex.integral_boundary_rect_sub_inv_smul
      (F := fun s : ℂ ↦ Complex.exp (s * (a : ℂ))) (a := -R) (b := 0) (c := -R) (d := R)
      (s₀ := lam) (by linarith [(le_max_left _ _).trans hR]) hlam_re
      (by linarith [(le_max_right _ _).trans hR, neg_abs_le lam.im])
      (by linarith [(le_max_right _ _).trans hR, le_abs_self lam.im])
      fun z _ ↦ (differentiableAt_id.mul_const (a : ℂ)).cexp
    have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
    have hisol : Complex.I • ∫ y in (-R)..R, poleKernel lam a ((0 : ℂ) + (y : ℂ) * Complex.I) =
        (2 * (Real.pi : ℂ) * Complex.I) * Complex.exp (lam * (a : ℂ)) +
          (-(∫ x in (-R)..(0 : ℝ), poleKernel lam a ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)) +
            (∫ x in (-R)..(0 : ℝ), poleKernel lam a ((x : ℂ) + (R : ℂ) * Complex.I)) +
            Complex.I •
              ∫ y in (-R)..R, poleKernel lam a (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
      simp only [poleKernel, smul_eq_mul]
      simp only [smul_eq_mul, mul_comm _ (Complex.exp _), Complex.ofReal_zero] at hrect
      linear_combination hrect
    rw [poleKernel_imagAxis_mul, hisol, mul_add, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  refine Tendsto.congr' hev.symm ?_
  have hexp (R : ℝ) (hR : R₀ ≤ R) : ∫ x in (-R)..(0 : ℝ), Real.exp (a * x) ≤ a⁻¹ := by
    rw [intervalIntegral.integral_of_le (neg_nonpos.mpr (hR₀_pos.trans_le hR).le)]
    exact (setIntegral_mono_set (integrableOn_exp_mul_Iic ha 0)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) Set.Ioc_subset_Iic_self.eventuallySubset).trans_eq
      (by rw [integral_exp_mul_Iic ha 0, mul_zero, Real.exp_zero, one_div])
  have hbot := tendsto_horiz_exp_inv (fun R ↦ -R) (fun _ ↦ 0) (fun R ↦ -R) a⁻¹ R₀ hR₀_im
    (fun R hR ↦ neg_nonpos.mpr (hR₀_pos.trans_le hR).le)
    (fun R hR ↦ by rw [abs_neg, abs_of_pos (hR₀_pos.trans_le hR)]) hexp
  have htop := tendsto_horiz_exp_inv (fun R ↦ -R) (fun _ ↦ 0) (fun R ↦ R) a⁻¹ R₀ hR₀_im
    (fun R hR ↦ neg_nonpos.mpr (hR₀_pos.trans_le hR).le)
    (fun R hR ↦ abs_of_pos (hR₀_pos.trans_le hR)) hexp
  have hleft : Tendsto (fun R : ℝ ↦ Complex.I •
      ∫ y in (-R)..R, poleKernel lam a (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (0 : ℂ)) := by
    refine squeeze_zero_norm' (a := fun R ↦ 4 * Real.exp ((-a) * R)) ?_ (by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).const_mul 4)
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hR_pos : 0 < R := hR₀_pos.trans_le hR
    exact (norm_integral_vert_le hR_pos (half_pos hR_pos) ((show R / 2 ≤ -(-R - lam.re) by
      linarith [(le_max_left _ _).trans hR]).trans (neg_le_abs _))).trans_eq
      (by rw [mul_neg, neg_mul]; field_simp [hR_pos.ne']; ring)
  simpa only [neg_zero, add_zero, mul_zero] using (tendsto_const_nhds (x :=
    Complex.exp (lam * (a : ℂ)))).add ((tendsto_const_nhds (x :=
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹)).mul ((hbot.neg.add htop).add hleft))

/-- **Principal-value Fourier–Laplace inversion**: for any `t ≠ τ`, the symmetric Cauchy principal
value of `(2π)⁻¹ ∫_{-R}^R H_τ(iω) e^{iωt} dω` converges to `delayedImpulse c lam τ t`. -/
theorem tendsto_pv_delayedTransfer {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) (τ t : ℝ) (ht : t ≠ τ) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ ω in (-R)..R, delayedTransfer c lam τ (Complex.I * (ω : ℂ)) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
      atTop (𝓝 (delayedImpulse c lam τ t)) := by
  have heq (R : ℝ) : (2 * Real.pi : ℂ)⁻¹ *
      ∫ ω in (-R)..R, delayedTransfer c lam τ (Complex.I * (ω : ℂ)) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
      ∑ k : Fin M, c k * ((2 * Real.pi : ℂ)⁻¹ *
        ∫ ω in (-R)..R, Complex.exp (Complex.I * (ω : ℂ) * ((t - τ : ℝ) : ℂ)) /
          (Complex.I * (ω : ℂ) - lam k)) := by
    have hint (k : Fin M) : IntervalIntegrable (fun ω : ℝ ↦
        c k * (Complex.exp (Complex.I * (ω : ℂ) * ((t - τ : ℝ) : ℂ)) /
          (Complex.I * (ω : ℂ) - lam k))) volume (-R) R := by
      have hne : ∀ ω : ℝ, Complex.I * (ω : ℂ) - lam k ≠ 0 := fun ω ↦ by
        rw [← Complex.imagAxisParam_def ω]
        exact sub_pole_ne_zero_of_closedRightHalfPlane (hlam k)
          (Complex.imagAxisParam_mem_closedRightHalfPlane ω)
      exact (Continuous.continuousOn <| continuous_const.mul ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).div
        ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const)
        hne)).intervalIntegrable
    have hfun : (fun ω : ℝ ↦ delayedTransfer c lam τ (Complex.I * (ω : ℂ)) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) = fun ω : ℝ ↦ ∑ k : Fin M, c k *
          (Complex.exp (Complex.I * (ω : ℂ) * ((t - τ : ℝ) : ℂ)) /
            (Complex.I * (ω : ℂ) - lam k)) := by
      ext ω; rw [delayedTransfer_def, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_right_comm, show Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ))) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) =
          Complex.exp (Complex.I * (ω : ℂ) * ((t - τ : ℝ) : ℂ)) from by
            rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
    rw [hfun, intervalIntegral.integral_finsetSum fun k _ ↦ hint k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [heq]
  have hsum_tendsto : ∀ {g : Fin M → ℝ → ℂ} {L : Fin M → ℂ},
      (∀ k, Tendsto (g k) atTop (𝓝 (L k))) →
      Tendsto (fun R : ℝ ↦ ∑ k : Fin M, g k R) atTop (𝓝 (∑ k : Fin M, L k)) := by
    classical
    intro g L hL; induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih => simp_rw [Finset.sum_insert hks]; exact (hL k).add ih
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · rw [delayedImpulse_of_lt c lam hlt, show (0 : ℂ) = ∑ _k : Fin M, c _k * 0 by simp]
    exact hsum_tendsto fun k ↦
      (tendsto_pv_exp_div_sub_of_neg (hlam k) (sub_neg.mpr hlt)).const_mul (c k)
  · rw [delayedImpulse_of_le c lam hgt.le]
    exact hsum_tendsto fun k ↦
      (tendsto_pv_exp_div_sub_of_pos (hlam k) (sub_pos.mpr hgt)).const_mul (c k)

end PrincipalValueInversion

/-! ### Discrete Sampling, Stripe Injectivity, $G(z)$ Formula, and Pole Isolation -/

section DiscreteSampling

/-- Injectivity of $\lambda \mapsto e^{m_0 \lambda}$ on
$\{z \in \mathbb{C} \mid -\pi < \mathrm{Im}(m_0 z) \le \pi\}$ when `0 < m₀`. -/
theorem exp_mul_injOn_strip {m₀ : ℕ} (hm₀ : 0 < m₀) :
    Set.InjOn (fun z : ℂ ↦ Complex.exp ((m₀ : ℂ) * z))
      {z : ℂ | -Real.pi < ((m₀ : ℂ) * z).im ∧ ((m₀ : ℂ) * z).im ≤ Real.pi} := by
  rintro z₁ hz₁ z₂ hz₂ heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have him : ((m₀ : ℂ) * z₁).im = ((m₀ : ℂ) * z₂).im + (n : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hn
  have hn_int : (-1 : ℤ) < n ∧ n < (1 : ℤ) :=
    ⟨by exact_mod_cast (by nlinarith [Real.pi_pos, hz₁.1, hz₂.2] : (-1 : ℝ) < n),
     by exact_mod_cast (by nlinarith [Real.pi_pos, hz₁.2, hz₂.1] : (n : ℝ) < 1)⟩
  have hn0 : n = 0 := by omega
  rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm₀.ne') hn

/-- Every pole $\lambda \in \mathbb{C}_-$ maps under $\lambda \mapsto e^{m_0 \lambda}$ into
`Metric.ball (0 : ℂ) 1` when `0 < m₀`. -/
theorem exp_mul_mem_ball_of_openLeftHalfPlane {m₀ : ℕ} (hm₀ : 0 < m₀) {lam : ℂ}
    (hlam : lam ∈ Complex.openLeftHalfPlane) :
    Complex.exp ((m₀ : ℂ) * lam) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hm₀) (Complex.mem_openLeftHalfPlane_iff.mp hlam)

/-- The conjugate mirror-image pole $\overline{e^{m_0 \lambda}}$ lies in `Metric.ball 0 1`
when `0 < m₀` and `lam ∈ Complex.openLeftHalfPlane`. -/
theorem star_exp_mul_mem_ball_of_openLeftHalfPlane {m₀ : ℕ} (hm₀ : 0 < m₀) {lam : ℂ}
    (hlam : lam ∈ Complex.openLeftHalfPlane) :
    starRingEnd ℂ (Complex.exp ((m₀ : ℂ) * lam)) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_conj]
  exact mem_ball_zero_iff.mp (exp_mul_mem_ball_of_openLeftHalfPlane hm₀ hlam)

/-- The discrete sampling sequence `g`: `0` at index `0` and `delayedImpulse` evaluated at
`(n + 1) * m₀` at index `n + 1`. -/
def delaySampleSeq {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ) (m₀ : ℕ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => delayedImpulse c lam τ (((n + 1) * m₀ : ℕ) : ℝ)

/-- Evaluating `delaySampleSeq` at index `0` gives `0`. -/
@[simp] theorem delaySampleSeq_zero {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ) (m₀ : ℕ) :
    delaySampleSeq c lam τ m₀ 0 = 0 := rfl

/-- Evaluating `delaySampleSeq` at index `n + 1` samples `delayedImpulse` at `(n + 1) * m₀`. -/
@[simp] theorem delaySampleSeq_succ {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ) (m₀ n : ℕ) :
    delaySampleSeq c lam τ m₀ (n + 1) = delayedImpulse c lam τ (((n + 1) * m₀ : ℕ) : ℝ) := rfl

/-- Closed-form exponential-sum expression for `delaySampleSeq` at `n + 1` when `τ ≤ m₀`. -/
theorem delaySampleSeq_succ_eq_sum {M : ℕ} (c lam : Fin M → ℂ) {τ : ℝ} {m₀ : ℕ}
    (hm₀ : τ ≤ (m₀ : ℝ)) (n : ℕ) :
    delaySampleSeq c lam τ m₀ (n + 1) =
      ∑ k : Fin M, (c k * Complex.exp (-lam k * (τ : ℂ))) *
        (Complex.exp ((m₀ : ℂ) * lam k)) ^ (n + 1) := by
  have hle : τ ≤ (((n + 1) * m₀ : ℕ) : ℝ) :=
    hm₀.trans (by exact_mod_cast Nat.le_mul_of_pos_left m₀ (Nat.succ_pos n))
  rw [delaySampleSeq_succ, delayedImpulse_of_le c lam hle]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Zeroth entry of `delaySampleSeq` coincides with $\mathcal{F}_0 H_\tau$ when `0 < τ`. -/
theorem tendsto_pv_delaySampleSeq_zero {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) {τ : ℝ} (hτ : 0 < τ) (m₀ : ℕ) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ ω in (-R)..R, delayedTransfer c lam τ (Complex.I * (ω : ℂ)) *
          Complex.exp (Complex.I * (ω : ℂ) * (0 : ℝ)))
      atTop (𝓝 (delaySampleSeq c lam τ m₀ 0)) := by
  rw [delaySampleSeq_zero, ← delayedImpulse_of_lt c lam hτ]
  exact tendsto_pv_delayedTransfer c lam hlam τ 0 hτ.ne

/-- Positive-index entries of `delaySampleSeq` coincide with $\mathcal{F}_{(n+1)m_0} H_\tau$
when `τ < m₀`. -/
theorem tendsto_pv_delaySampleSeq_succ {M : ℕ} (c lam : Fin M → ℂ)
    (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) {τ : ℝ} {m₀ : ℕ}
    (hm₀ : τ < (m₀ : ℝ)) (n : ℕ) :
    Tendsto (fun R : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ *
        ∫ ω in (-R)..R, delayedTransfer c lam τ (Complex.I * (ω : ℂ)) *
          Complex.exp (Complex.I * (ω : ℂ) * (((n + 1) * m₀ : ℕ) : ℝ)))
      atTop (𝓝 (delaySampleSeq c lam τ m₀ (n + 1))) :=
  tendsto_pv_delayedTransfer c lam hlam τ (((n + 1) * m₀ : ℕ) : ℝ)
    (hm₀.trans_le (by exact_mod_cast Nat.le_mul_of_pos_left m₀ (Nat.succ_pos n))).ne'

/-- When `0 < τ < m₀` and all poles lie in `openLeftHalfPlane`, `delaySampleSeq` is in
$\ell^1(\mathbb{N})$. -/
theorem summable_norm_delaySampleSeq {M : ℕ} (c lam : Fin M → ℂ) {τ : ℝ} {m₀ : ℕ}
    (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ)) (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) :
    Summable fun n : ℕ ↦ ‖delaySampleSeq c lam τ m₀ n‖ := by
  have hm₀_pos : 0 < m₀ := by exact_mod_cast hτ.trans hm₀
  rw [← summable_nat_add_iff 1]
  have hterm (k : Fin M) : Summable fun n : ℕ ↦
      ‖c k * Complex.exp (-lam k * (τ : ℂ))‖ * ‖Complex.exp ((m₀ : ℂ) * lam k)‖ ^ (n + 1) := by
    have hlt := mem_ball_zero_iff.mp (exp_mul_mem_ball_of_openLeftHalfPlane hm₀_pos (hlam k))
    exact (((summable_geometric_of_lt_one (norm_nonneg _) hlt).mul_left
      ‖Complex.exp ((m₀ : ℂ) * lam k)‖).mul_left _).congr fun n ↦ by rw [pow_succ', ← mul_assoc]
  refine (summable_sum (s := Finset.univ) fun k _ ↦ hterm k).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [delaySampleSeq_succ_eq_sum c lam hm₀.le n]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_pow])

/-- When `0 < τ < m₀` and all poles lie in `openLeftHalfPlane`, `delaySampleSeq` belongs to
$\ell^2(\mathbb{N})$. -/
theorem memℓp_delaySampleSeq {M : ℕ} (c lam : Fin M → ℂ) {τ : ℝ} {m₀ : ℕ}
    (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ)) (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) :
    Memℓp (delaySampleSeq c lam τ m₀) 2 := by
  have ha := summable_norm_delaySampleSeq c lam hτ hm₀ hlam
  refine memℓp_gen ?_; simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact (ha.mul_left (Complex.wienerNorm (delaySampleSeq c lam τ m₀))).of_nonneg_of_le
    (fun _ ↦ sq_nonneg _) fun k ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_right (Complex.norm_le_wienerNorm ha k) (norm_nonneg _)

/-- Hardy-space function $G \in H^2(\mathbb{T})$ embedding `delaySampleSeq` into
`TauCeti.HardySpace`. -/
def delayHardy {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ) (m₀ : ℕ)
    (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ)) (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) :
    TauCeti.HardySpace :=
  Complex.wienerToHardySpace (delaySampleSeq c lam τ m₀)
    (summable_norm_delaySampleSeq c lam hτ hm₀ hlam)

/-- Definitional unfolding of `Papers.arxiv_2510_03510.delayHardy`. -/
theorem delayHardy_def {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ) (m₀ : ℕ)
    (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ)) (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) :
    delayHardy c lam τ m₀ hτ hm₀ hlam =
      Complex.wienerToHardySpace (delaySampleSeq c lam τ m₀)
        (summable_norm_delaySampleSeq c lam hτ hm₀ hlam) := rfl

/-- Exact decomposition of `delayHardy` as a linear combination of Szegő reproducing kernels at
$\overline{\alpha_k}$ minus the spurious constant kernel at $0$. -/
theorem delayHardy_eq_reproducingKernel_sub {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ) (m₀ : ℕ)
    (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ)) (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) :
    let hm₀_pos : 0 < m₀ := by exact_mod_cast hτ.trans hm₀
    let cTilde : Fin M → ℂ := fun k ↦ c k * Complex.exp (-lam k * (τ : ℂ))
    let α : Fin M → ℂ := fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)
    delayHardy c lam τ m₀ hτ hm₀ hlam =
      (∑ k : Fin M, cTilde k • TauCeti.HardySpace.reproducingKernel
          ⟨starRingEnd ℂ (α k), star_exp_mul_mem_ball_of_openLeftHalfPlane hm₀_pos (hlam k)⟩) -
        (∑ k : Fin M, cTilde k) •
          TauCeti.HardySpace.reproducingKernel ⟨0, mem_ball_self zero_lt_one⟩ := by
  intro hm₀_pos cTilde α; apply TauCeti.hardyBasis.repr.injective; ext m
  have hsum_lp : ∀ (s : Finset (Fin M)) (g : Fin M → lp (fun _ : ℕ ↦ ℂ) 2),
      (∑ k ∈ s, g k) m = ∑ k ∈ s, g k m := by
    classical
    intro s g; induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert hks]
  rw [delayHardy_def, Complex.hardyBasis_repr_wienerToHardySpace, map_sub, map_sum,
    lp.coeFn_sub, Pi.sub_apply, hsum_lp]
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    TauCeti.HardySpace.hardyBasis_repr_reproducingKernel, RingHomCompTriple.comp_apply,
    RingHom.id_apply, map_zero]
  cases m with
  | zero => simp [cTilde, α]
  | succ n =>
    rw [delaySampleSeq_succ_eq_sum c lam hm₀.le n, zero_pow n.succ_ne_zero, mul_zero, sub_zero]

/-- Closed-form rational representation of `wienerSeries (delaySampleSeq ...)` on
`Metric.closedBall (0 : ℂ) 1`. -/
theorem wienerSeries_delaySampleSeq_eq {M : ℕ} (c lam : Fin M → ℂ) {τ : ℝ} {m₀ : ℕ}
    (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ)) (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    Complex.wienerSeries (delaySampleSeq c lam τ m₀) z =
      (∑ k : Fin M, (c k * Complex.exp (-lam k * (τ : ℂ))) /
        (1 - Complex.exp ((m₀ : ℂ) * lam k) * z)) -
        ∑ k : Fin M, c k * Complex.exp (-lam k * (τ : ℂ)) := by
  have hm₀_pos : 0 < m₀ := by exact_mod_cast hτ.trans hm₀
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  have hsum := (Complex.summable_norm_wienerSeries_term
    (summable_norm_delaySampleSeq c lam hτ hm₀ hlam) hz1).of_norm
  rw [Complex.wienerSeries_def, hsum.tsum_eq_zero_add, delaySampleSeq_zero, zero_mul, zero_add]
  let cTilde : Fin M → ℂ := fun k ↦ c k * Complex.exp (-lam k * (τ : ℂ))
  let α : Fin M → ℂ := fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)
  have hmul_lt (k : Fin M) : ‖α k * z‖ < 1 := by
    have hα := mem_ball_zero_iff.mp (exp_mul_mem_ball_of_openLeftHalfPlane hm₀_pos (hlam k))
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hz1 (norm_nonneg _)).trans_lt (by linarith)
  have hterm_sum (k : Fin M) : Summable fun n : ℕ ↦ cTilde k * (α k * z) ^ n :=
    (summable_geometric_of_norm_lt_one (hmul_lt k)).mul_left (cTilde k)
  have hsplit (k : Fin M) : (∑' n : ℕ, cTilde k * (α k * z) ^ (n + 1)) =
      cTilde k / (1 - α k * z) - cTilde k := by
    have heq := (hterm_sum k).tsum_eq_zero_add
    rw [pow_zero, mul_one, tsum_mul_left, tsum_geometric_of_norm_lt_one (hmul_lt k),
      ← div_eq_mul_inv] at heq; exact eq_sub_of_add_eq' heq.symm
  have hfun : (fun n : ℕ ↦ delaySampleSeq c lam τ m₀ (n + 1) * z ^ (n + 1)) =
      fun n : ℕ ↦ ∑ k : Fin M, cTilde k * (α k * z) ^ (n + 1) := by
    ext n; rw [delaySampleSeq_succ_eq_sum c lam hm₀.le n, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, mul_assoc]
  rw [hfun, Summable.tsum_finsetSum fun k _ ↦ (summable_nat_add_iff 1).mpr (hterm_sum k)]
  simp_rw [hsplit, Finset.sum_sub_distrib]; dsimp only [cTilde, α]

/-- Closed-form rational transfer function of `delayHardy` on `Metric.ball 0 1`. -/
theorem diskFunction_delayHardy {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ) (m₀ : ℕ)
    (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ)) (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (delayHardy c lam τ m₀ hτ hm₀ hlam).diskFunction z =
      (∑ k : Fin M, (c k * Complex.exp (-lam k * (τ : ℂ))) /
        (1 - Complex.exp ((m₀ : ℂ) * lam k) * z)) -
        ∑ k : Fin M, c k * Complex.exp (-lam k * (τ : ℂ)) := by
  rw [delayHardy_def, Complex.diskFunction_wienerToHardySpace]
  exact wienerSeries_delaySampleSeq_eq c lam hτ hm₀ hlam (ball_subset_closedBall hz)

/-- The holomorphic disk function of `delayHardy` coincides with the unilateral
$\mathcal{Z}$-transform `zTransform` (i.e., `weightedZTransform` with weight `w = 1`, matching
line 860 of `arXiv:2510.03510`). -/
theorem diskFunction_delayHardy_eq_zTransform {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ) (m₀ : ℕ)
    (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ)) (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane)
    (z : ℂ) :
    (delayHardy c lam τ m₀ hτ hm₀ hlam).diskFunction z =
      zTransform (delaySampleSeq c lam τ m₀) z := by
  rw [delayHardy_def, Complex.diskFunction_wienerToHardySpace, zTransform_def]

/-- On `Metric.closedBall (0 : ℂ) 1`, the unilateral $\mathcal{Z}$-transform (`w = 1`) of
`delaySampleSeq` is norm-summable, coincides with `(delayHardy ...).diskFunction z`, and equals
the partial-fraction formula in `\eqref{eq:Gdel}`. -/
theorem zTransform_delaySampleSeq_closedBall {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ) (m₀ : ℕ)
    (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ)) (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane)
    {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    Summable (fun n : ℕ ↦ ‖delaySampleSeq c lam τ m₀ n * z ^ n‖) ∧
      (delayHardy c lam τ m₀ hτ hm₀ hlam).diskFunction z =
        zTransform (delaySampleSeq c lam τ m₀) z ∧
      zTransform (delaySampleSeq c lam τ m₀) z =
        (∑ k : Fin M, (c k * Complex.exp (-lam k * (τ : ℂ))) /
          (1 - Complex.exp ((m₀ : ℂ) * lam k) * z)) -
          ∑ k : Fin M, c k * Complex.exp (-lam k * (τ : ℂ)) :=
  ⟨Complex.summable_norm_wienerSeries_term (summable_norm_delaySampleSeq c lam hτ hm₀ hlam)
      (mem_closedBall_zero_iff.mp hz),
    diskFunction_delayHardy_eq_zTransform c lam τ m₀ hτ hm₀ hlam z,
    by rw [zTransform_def]; exact wienerSeries_delaySampleSeq_eq c lam hτ hm₀ hlam hz⟩

/-- Applying `TauCeti.hardyBackwardShift` to `delayHardy` eliminates the spurious mirror-image
pole at `0`, leaving only $\overline{\alpha_k}$ with residues $\tilde{c}_k \alpha_k$. -/
theorem hardyBackwardShift_delayHardy {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ) (m₀ : ℕ)
    (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ)) (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) :
    let hm₀_pos : 0 < m₀ := by exact_mod_cast hτ.trans hm₀
    let cTilde : Fin M → ℂ := fun k ↦ c k * Complex.exp (-lam k * (τ : ℂ))
    let α : Fin M → ℂ := fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)
    TauCeti.hardyBackwardShift (delayHardy c lam τ m₀ hτ hm₀ hlam) =
      ∑ k : Fin M, (cTilde k * α k) • TauCeti.HardySpace.reproducingKernel
        ⟨starRingEnd ℂ (α k), star_exp_mul_mem_ball_of_openLeftHalfPlane hm₀_pos (hlam k)⟩ := by
  intro hm₀_pos cTilde α
  rw [delayHardy_eq_reproducingKernel_sub c lam τ m₀ hτ hm₀ hlam, map_sub, map_sum, map_smul,
    ← TauCeti.HardySpace.genSzegoKernel_zero, TauCeti.hardyBackwardShift_genSzegoKernel_zero]
  simp only [map_zero, zero_smul, smul_zero, sub_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, ← TauCeti.HardySpace.genSzegoKernel_zero,
    TauCeti.hardyBackwardShift_genSzegoKernel_zero, TauCeti.HardySpace.genSzegoKernel_zero]
  dsimp only [cTilde, α]; simp [smul_smul]

/-- `TauCeti.hardyBackwardShift (delayHardy ...)` lies in the $M$-dimensional finite-Blaschke
model space `TauCeti.modelSpace` spanned by $\overline{\alpha_k}$. -/
theorem hardyBackwardShift_delayHardy_mem_modelSpace {M : ℕ} (c lam : Fin M → ℂ)
    (τ : ℝ) (m₀ : ℕ) (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ))
    (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) :
    let hm₀_pos : 0 < m₀ := by exact_mod_cast hτ.trans hm₀
    let σ : Fin M → ℂ := fun k ↦ starRingEnd ℂ (Complex.exp ((m₀ : ℂ) * lam k))
    TauCeti.hardyBackwardShift (delayHardy c lam τ m₀ hτ hm₀ hlam) ∈ TauCeti.modelSpace σ
      (fun k ↦ star_exp_mul_mem_ball_of_openLeftHalfPlane hm₀_pos (hlam k)) := by
  intro hm₀_pos σ
  let hσ : ∀ k, σ k ∈ Metric.ball (0 : ℂ) 1 :=
    fun k ↦ star_exp_mul_mem_ball_of_openLeftHalfPlane hm₀_pos (hlam k)
  rw [hardyBackwardShift_delayHardy c lam τ m₀ hτ hm₀ hlam]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  rw [TauCeti.modelSpace_def, Submodule.mem_orthogonal]; rintro _ ⟨g, rfl⟩
  rw [inner_eq_zero_symm]
  change ⟪TauCeti.HardySpace.reproducingKernel ⟨σ k, hσ k⟩,
    TauCeti.toeplitz (TauCeti.blaschkeBoundaryMultiplier σ hσ) g⟫_ℂ = 0
  rw [TauCeti.HardySpace.inner_reproducingKernel,
    TauCeti.diskFunction_toeplitz_blaschkeBoundaryMultiplier σ hσ g (mem_ball_zero_iff.mp (hσ k)),
    Complex.finiteBlaschkeProd_apply,
    Finset.prod_eq_zero (Finset.mem_univ k) (Complex.blaschkeFactor_self (σ k)), zero_mul]

/-- The shifted evaluation $\mathfrak{F} \circ (S^*)^{m+1}$ applied to `delayHardy` extracts
$\sum_{k=1}^M \tilde{c}_k \alpha_k^{m+1}$. -/
theorem hardyBasis_repr_iterated_hardyBackwardShift_delayHardy {M : ℕ} (c lam : Fin M → ℂ)
    (τ : ℝ) (m₀ : ℕ) (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ))
    (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) (m : ℕ) :
    TauCeti.hardyBasis.repr
        (TauCeti.hardyBackwardShift^[m + 1] (delayHardy c lam τ m₀ hτ hm₀ hlam)) 0 =
      ∑ k : Fin M, (c k * Complex.exp (-lam k * (τ : ℂ))) *
        (Complex.exp ((m₀ : ℂ) * lam k)) ^ (m + 1) := by
  have hshift : ∀ (j : ℕ) (f : TauCeti.HardySpace) (i : ℕ),
      TauCeti.hardyBasis.repr (TauCeti.hardyBackwardShift^[j] f) i =
        TauCeti.hardyBasis.repr f (i + j) := by
    intro j; induction j with
    | zero => intro f i; simp
    | succ j ih =>
      intro f i; rw [Function.iterate_succ_apply', TauCeti.hardyBasis_repr_hardyBackwardShift, ih]
      exact congrArg (fun n ↦ TauCeti.hardyBasis.repr f n) (by omega)
  rw [hshift, zero_add, delayHardy_def, Complex.hardyBasis_repr_wienerToHardySpace]
  exact delaySampleSeq_succ_eq_sum c lam hm₀.le m

private lemma hardyBasis_repr_hardyBackwardShift_pow (f : TauCeti.HardySpace) (k n : ℕ) :
    TauCeti.hardyBasis.repr ((TauCeti.hardyBackwardShift ^ k) f) n =
      TauCeti.hardyBasis.repr f (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      TauCeti.hardyBasis_repr_hardyBackwardShift, ih (n + 1), add_assoc, add_comm 1 k]

/-- Applying `meanEval ∘ (TauCeti.hardyBackwardShift ^ n)` to `delayHardy` recovers
`delaySampleSeq c lam τ m₀ n` (in particular, `0` at `n = 0`). -/
theorem delayHardy_meanEval_pow {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ) (m₀ : ℕ)
    (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ)) (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) (n : ℕ) :
    meanEval ((TauCeti.hardyBackwardShift ^ n) (delayHardy c lam τ m₀ hτ hm₀ hlam)) =
      delaySampleSeq c lam τ m₀ n := by
  rw [meanEval_eq_inner_hardyBasis_zero, ← HilbertBasis.repr_apply_apply,
    hardyBasis_repr_hardyBackwardShift_pow, zero_add, delayHardy_def,
    Complex.hardyBasis_repr_wienerToHardySpace]

/-- `TauCeti.hardyBackwardShift (delayHardy ...)` coincides with the `M`-pole rational transfer
function `rationalTransfer (cTilde * α) (conj ∘ α)`, isolating the spurious pole at `0`. -/
theorem hardyBackwardShift_delayHardy_eq_rationalTransfer {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ)
    (m₀ : ℕ) (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ))
    (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) :
    let hm₀_pos : 0 < m₀ := by exact_mod_cast hτ.trans hm₀
    let cTilde : Fin M → ℂ := fun k ↦ c k * Complex.exp (-lam k * (τ : ℂ))
    let α : Fin M → ℂ := fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)
    TauCeti.hardyBackwardShift (delayHardy c lam τ m₀ hτ hm₀ hlam) =
      rationalTransfer (fun k ↦ cTilde k * α k) (fun k ↦ starRingEnd ℂ (α k))
        (fun k ↦ star_exp_mul_mem_ball_of_openLeftHalfPlane hm₀_pos (hlam k)) := by
  intro hm₀_pos cTilde α
  rw [hardyBackwardShift_delayHardy c lam τ m₀ hτ hm₀ hlam,
    rationalTransfer_eq_sum_reproducingKernel]

private lemma pronyPoly_conj_conj {M : ℕ} (α : Fin M → ℂ) :
    pronyPoly (fun k ↦ starRingEnd ℂ (α k)) (starRingEnd ℂ) = pronyPoly α id := by
  rw [pronyPoly_def, pronyPoly_def]
  exact Finset.prod_congr rfl fun k _ ↦ by simp

/-- Repaired shifted GROP Hankel identity on `TauCeti.hardyBackwardShift (delayHardy ...)`:
shifting the exponent by `1` recovers the Prony polynomial `pronyPoly (exp (m₀ * lam ·)) id`. -/
theorem delayHardy_shifted_hankel_eq {M : ℕ} (c lam : Fin M → ℂ) (τ : ℝ) (m₀ : ℕ)
    (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ)) (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) (N : ℕ) :
    let α : Fin M → ℂ := fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)
    let G := delayHardy c lam τ m₀ hτ hm₀ hlam
    rationalHankelMatrix M N (TauCeti.hardyBackwardShift G) *ᵥ
        (fun k : Fin M ↦ (pronyPoly α id).coeff k.1) =
      -(fun m : Fin (N + 1) ↦ meanEval ((TauCeti.hardyBackwardShift ^ (m.1 + M + 1)) G)) := by
  intro α G
  have hm₀_pos : 0 < m₀ := by exact_mod_cast hτ.trans hm₀
  let cTilde : Fin M → ℂ := fun k ↦ c k * Complex.exp (-lam k * (τ : ℂ))
  let hσ : ∀ k, starRingEnd ℂ (α k) ∈ Metric.ball (0 : ℂ) 1 :=
    fun k ↦ star_exp_mul_mem_ball_of_openLeftHalfPlane hm₀_pos (hlam k)
  have hshift := rational_hankel_eq (fun k ↦ cTilde k * α k) (fun k ↦ starRingEnd ℂ (α k)) hσ N
  rw [← hardyBackwardShift_delayHardy_eq_rationalTransfer c lam τ m₀ hτ hm₀ hlam,
    pronyPoly_conj_conj] at hshift
  refine hshift.trans (congrArg Neg.neg ?_)
  ext m; rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]

/-- Repaired shifted GROP Hankel uniqueness for time-delayed LTI transfer functions: when `lam` is
injective, `m₀ * lam k` lies in the strip `-π < Im(·) ≤ π`, all `c k ≠ 0`, and `M ≤ N + 1`, the
shifted Hankel system on `TauCeti.hardyBackwardShift (delayHardy ...)` uniquely determines the
coefficients of `pronyPoly (fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)) id`. -/
theorem delayHardy_shifted_hankel_unique_solution {M : ℕ} {c lam : Fin M → ℂ} {τ : ℝ} {m₀ : ℕ}
    (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ)) (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane)
    (hlam_inj : Function.Injective lam)
    (hstrip : ∀ k : Fin M, -Real.pi < ((m₀ : ℂ) * lam k).im ∧
      ((m₀ : ℂ) * lam k).im ≤ Real.pi)
    (hc : ∀ k : Fin M, c k ≠ 0) {N : ℕ} (hN : M ≤ N + 1) {q : Fin M → ℂ}
    (hq : rationalHankelMatrix M N
          (TauCeti.hardyBackwardShift (delayHardy c lam τ m₀ hτ hm₀ hlam)) *ᵥ q =
        -(fun m : Fin (N + 1) ↦
          meanEval ((TauCeti.hardyBackwardShift ^ (m.1 + M + 1))
            (delayHardy c lam τ m₀ hτ hm₀ hlam)))) :
    q = fun k : Fin M ↦ (pronyPoly (fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)) id).coeff k.1 := by
  have hm₀_pos : 0 < m₀ := by exact_mod_cast hτ.trans hm₀
  let cTilde : Fin M → ℂ := fun k ↦ c k * Complex.exp (-lam k * (τ : ℂ))
  let α : Fin M → ℂ := fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)
  let σ : Fin M → ℂ := fun k ↦ starRingEnd ℂ (α k)
  have hσ : ∀ k, σ k ∈ Metric.ball (0 : ℂ) 1 :=
    fun k ↦ star_exp_mul_mem_ball_of_openLeftHalfPlane hm₀_pos (hlam k)
  have hσ_inj : Function.Injective σ :=
    (starRingEnd ℂ).injective.comp fun i j hij ↦
      hlam_inj (exp_mul_injOn_strip hm₀_pos (hstrip i) (hstrip j) hij)
  have hc'_ne : ∀ k, cTilde k * α k ≠ 0 := fun k ↦
    mul_ne_zero (mul_ne_zero (hc k) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  rw [hardyBackwardShift_delayHardy_eq_rationalTransfer c lam τ m₀ hτ hm₀ hlam] at hq
  have hq' : rationalHankelMatrix M N (rationalTransfer (fun k ↦ cTilde k * α k) σ hσ) *ᵥ q =
      -(fun m : Fin (N + 1) ↦
        meanEval ((TauCeti.hardyBackwardShift ^ (m.1 + M))
          (rationalTransfer (fun k ↦ cTilde k * α k) σ hσ))) := by
    refine hq.trans (congrArg Neg.neg ?_)
    ext m
    rw [← hardyBackwardShift_delayHardy_eq_rationalTransfer c lam τ m₀ hτ hm₀ hlam,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ]
  exact (rational_hankel_unique_solution hσ hσ_inj hc'_ne hN hq').trans
    (by ext k; exact congrArg (fun P ↦ P.coeff k.1) (pronyPoly_conj_conj α))

/-- Any root of `pronyPoly (fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)) id` uniquely recovers `lam k`
within the strip `-π < Im(m₀ * z) ≤ π`. -/
theorem delayHardy_recover_pole_of_root {M : ℕ} (lam : Fin M → ℂ) {m₀ : ℕ} (hm₀ : 0 < m₀)
    (hstrip : ∀ k : Fin M, -Real.pi < ((m₀ : ℂ) * lam k).im ∧
      ((m₀ : ℂ) * lam k).im ≤ Real.pi)
    {r z : ℂ} (hr : (pronyPoly (fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)) id).IsRoot r)
    (hz : -Real.pi < ((m₀ : ℂ) * z).im ∧ ((m₀ : ℂ) * z).im ≤ Real.pi)
    (hzr : Complex.exp ((m₀ : ℂ) * z) = r) :
    ∃ k : Fin M, z = lam k := by
  obtain ⟨k, rfl⟩ := (isRoot_pronyPoly_iff _ _ r).mp hr
  exact ⟨k, exp_mul_injOn_strip hm₀ hz (hstrip k) hzr⟩

/-- Repaired shifted sequence-space GOP Hankel uniqueness for time-delayed LTI systems:
shifting `g := delaySampleSeq c lam τ m₀` by `seqShiftOp` eliminates the spurious `n = 0` entry
(`seqShiftOp g = ∑ k, (cTilde k * α k) • seqAtom α k`), so `hankel_unique_solution` uniquely
recovers `pronyPoly (fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)) id`. -/
theorem delaySampleSeq_shifted_gop_unique_solution {M : ℕ} {c lam : Fin M → ℂ} {τ : ℝ} {m₀ : ℕ}
    (hm₀_pos : 0 < m₀) (hm₀ : τ ≤ (m₀ : ℝ)) (hlam_inj : Function.Injective lam)
    (hstrip : ∀ k : Fin M, -Real.pi < ((m₀ : ℂ) * lam k).im ∧
      ((m₀ : ℂ) * lam k).im ≤ Real.pi)
    (hc : ∀ k : Fin M, c k ≠ 0) {N : ℕ} (hN : M ≤ N + 1) {q : Fin M → ℂ}
    (hq : (Matrix.of fun (m : Fin (N + 1)) (j : Fin M) ↦
            ((seqShiftOp ^ (m.1 + j.1 + 1)) (delaySampleSeq c lam τ m₀)) 0) *ᵥ q =
          -(fun m : Fin (N + 1) ↦
            ((seqShiftOp ^ (m.1 + M + 1)) (delaySampleSeq c lam τ m₀)) 0)) :
    q = fun k : Fin M ↦ (pronyPoly (fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)) id).coeff k.1 := by
  let cTilde : Fin M → ℂ := fun k ↦ c k * Complex.exp (-lam k * (τ : ℂ))
  let α : Fin M → ℂ := fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)
  have hshift :
      seqShiftOp (delaySampleSeq c lam τ m₀) = ∑ k : Fin M, (cTilde k * α k) • seqAtom α k := by
    ext n
    rw [seqShiftOp_apply, delaySampleSeq_succ_eq_sum c lam hm₀ n, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, seqAtom_apply]
    dsimp only [cTilde, α]
    rw [pow_succ', ← mul_assoc]
  have hmem : seqShiftOp (delaySampleSeq c lam τ m₀) ∈ signalSpace (seqAtom α) := by
    rw [hshift]
    exact sum_smul_mem_signalSpace (seqAtom α) fun k ↦ cTilde k * α k
  let f : signalSpace (seqAtom α) := ⟨seqShiftOp (delaySampleSeq c lam τ m₀), hmem⟩
  have hf : f = ∑ k : Fin M, (cTilde k * α k) • atom (seqAtom α) k :=
    Subtype.ext (hshift.trans (sum_smul_atom_coe (seqAtom α) fun k ↦ cTilde k * α k).symm)
  have hiter_coe : ∀ (k : ℕ) (x : signalSpace (seqAtom α)),
      ((seqShiftIterOp α ^ k) x).1 = (seqShiftOp ^ k) x.1 := fun k ↦ by
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact (seqShiftIterOp_apply_coe α ((seqShiftIterOp α ^ k) x)).trans
        (congrArg seqShiftOp (ih x))
  have hseq_shift (k : ℕ) :
      ((seqShiftOp ^ k) f.1) 0 = ((seqShiftOp ^ (k + 1)) (delaySampleSeq c lam τ m₀)) 0 := by
    change ((seqShiftOp ^ k) (seqShiftOp (delaySampleSeq c lam τ m₀))) 0 = _
    rw [← mul_apply_eq_comp, ← pow_succ]
  have hα_inj : Function.Injective α := fun i j hij ↦
    hlam_inj (exp_mul_injOn_strip hm₀_pos (hstrip i) (hstrip j) hij)
  have hc'_ne : ∀ k : Fin M, cTilde k * α k ≠ 0 := fun k ↦
    mul_ne_zero (mul_ne_zero (hc k) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  refine hankel_unique_solution hf hc'_ne hα_inj (isIterationOp_seqShiftIterOp α)
    (isAdmissibleEvalScheme_seqCanonical hα_inj) hN ?_
  have hmat : samplingMatrixRect (canonicalEvalScheme (seqZeroEval α) (seqShiftIterOp α))
        (seqShiftIterOp α) N f =
      Matrix.of fun (m : Fin (N + 1)) (j : Fin M) ↦
        ((seqShiftOp ^ (m.1 + j.1 + 1)) (delaySampleSeq c lam τ m₀)) 0 := by
    ext m j
    rw [samplingMatrixRect_apply, canonicalEvalScheme_apply, seqZeroEval_apply, hiter_coe,
      hiter_coe, ← mul_apply_eq_comp, ← pow_add, hseq_shift, Matrix.of_apply]
  rw [hmat, hq]
  congr 1; ext m
  rw [canonicalEvalScheme_apply, seqZeroEval_apply, hiter_coe, hiter_coe, ← mul_apply_eq_comp,
    ← pow_add, hseq_shift]

/-- **Generalized Bernoulli sharp geometric rate for time-delayed LTI systems.** For `2 ≤ M`,
applying the `p`-periodic Takenaka–Malmquist Bernoulli scheme to
`TauCeti.hardyBackwardShift (delayHardy c lam τ m₀ hτ hm₀ hlam)` yields `0 ≤ bernRate < 1` and
`O(bernRate ^ k)` convergence whenever `σ i₀ := conj (exp (m₀ * lam i₀))` is `B_a`-dominant. -/
theorem hardyBackwardShift_delayHardy_gbern_rate {M : ℕ} (hM : 2 ≤ M) {c lam : Fin M → ℂ}
    {τ : ℝ} {m₀ : ℕ} (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ))
    (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) (hc : ∀ k : Fin M, c k ≠ 0)
    {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ) (ha : ∀ j : Fin p, a j ∈ Metric.ball (0 : ℂ) 1)
    (i₀ : Fin M)
    (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a)
      (fun k ↦ starRingEnd ℂ (Complex.exp ((m₀ : ℂ) * lam k))) i₀)
    (n : ℕ) :
    let σ : Fin M → ℂ := fun k ↦ starRingEnd ℂ (Complex.exp ((m₀ : ℂ) * lam k))
    let aPer := TauCeti.periodicSeq hp a
    let haPer := TauCeti.periodicSeq_mem_ball hp ha
    let G_shift := TauCeti.hardyBackwardShift (delayHardy c lam τ m₀ hτ hm₀ hlam)
    (0 ≤ bernRate a σ i₀ ∧ bernRate a σ i₀ < 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
        tmCoeff aPer haPer G_shift (n + k * p) ≠ 0 ∧
        ‖bernRatio aPer haPer G_shift n p k -
          starRingEnd ℂ
            ((TauCeti.takenakaMalmquistSeq aPer haPer (n + 1)).diskFunction (σ i₀)) /
          starRingEnd ℂ
            ((TauCeti.takenakaMalmquistSeq aPer haPer n).diskFunction (σ i₀))‖ ≤
          C * (bernRate a σ i₀) ^ k := by
  intro σ aPer haPer G_shift
  have hm₀_pos : 0 < m₀ := by exact_mod_cast hτ.trans hm₀
  let cTilde : Fin M → ℂ := fun k ↦ c k * Complex.exp (-lam k * (τ : ℂ))
  let α : Fin M → ℂ := fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)
  have hσ : ∀ k : Fin M, σ k ∈ Metric.ball (0 : ℂ) 1 :=
    fun k ↦ star_exp_mul_mem_ball_of_openLeftHalfPlane hm₀_pos (hlam k)
  have hc'_ne : cTilde i₀ * α i₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hc i₀) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hG : G_shift =
      ∑ k : Fin M, (cTilde k * α k) • TauCeti.HardySpace.reproducingKernel ⟨σ k, hσ k⟩ :=
    hardyBackwardShift_delayHardy c lam τ m₀ hτ hm₀ hlam
  exact gbern_rate hp a ha hM σ hσ (fun k ↦ cTilde k * α k) i₀ hc'_ne hG hdom n

/-- **Generalized Bernoulli pole recovery for time-delayed LTI systems (all `M ≥ 1`).**
Applying `bernMobiusInv` to the generalized Bernoulli ratios of
`TauCeti.hardyBackwardShift (delayHardy c lam τ m₀ hτ hm₀ hlam)` converges to
`σ i₀ := conj (exp (m₀ * lam i₀))`, its conjugate converges to `exp (m₀ * lam i₀)`, and by
strip injectivity this limit uniquely identifies `lam i₀` and `i₀`. -/
theorem hardyBackwardShift_delayHardy_gbern_recover {M : ℕ} {c lam : Fin M → ℂ}
    {τ : ℝ} {m₀ : ℕ} (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ))
    (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) (hlam_inj : Function.Injective lam)
    (hstrip : ∀ k : Fin M, -Real.pi < ((m₀ : ℂ) * lam k).im ∧
      ((m₀ : ℂ) * lam k).im ≤ Real.pi)
    (hc : ∀ k : Fin M, c k ≠ 0) {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ)
    (ha : ∀ j : Fin p, a j ∈ Metric.ball (0 : ℂ) 1) (i₀ : Fin M)
    (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a)
      (fun k ↦ starRingEnd ℂ (Complex.exp ((m₀ : ℂ) * lam k))) i₀)
    (hγ0 : Complex.finiteBlaschkeProd a (starRingEnd ℂ (Complex.exp ((m₀ : ℂ) * lam i₀))) ≠ 0)
    (n : ℕ) :
    let σ : Fin M → ℂ := fun k ↦ starRingEnd ℂ (Complex.exp ((m₀ : ℂ) * lam k))
    let aPer := TauCeti.periodicSeq hp a
    let haPer := TauCeti.periodicSeq_mem_ball hp ha
    let G_shift := TauCeti.hardyBackwardShift (delayHardy c lam τ m₀ hτ hm₀ hlam)
    Tendsto (fun k ↦ bernMobiusInv aPer n (bernRatio aPer haPer G_shift n p k))
      atTop (𝓝 (σ i₀)) ∧
    Tendsto (fun k ↦ starRingEnd ℂ (bernMobiusInv aPer n (bernRatio aPer haPer G_shift n p k)))
      atTop (𝓝 (Complex.exp ((m₀ : ℂ) * lam i₀))) ∧
    (∀ j : Fin M, Complex.exp ((m₀ : ℂ) * lam j) = Complex.exp ((m₀ : ℂ) * lam i₀) →
      lam j = lam i₀ ∧ j = i₀) ∧
    (∀ j : Fin M,
      Tendsto (fun k ↦ starRingEnd ℂ (bernMobiusInv aPer n (bernRatio aPer haPer G_shift n p k)))
        atTop (𝓝 (Complex.exp ((m₀ : ℂ) * lam j))) →
      lam j = lam i₀ ∧ j = i₀) := by
  intro σ aPer haPer G_shift
  have hm₀_pos : 0 < m₀ := by exact_mod_cast hτ.trans hm₀
  let cTilde : Fin M → ℂ := fun k ↦ c k * Complex.exp (-lam k * (τ : ℂ))
  let α : Fin M → ℂ := fun k ↦ Complex.exp ((m₀ : ℂ) * lam k)
  have hσ : ∀ k : Fin M, σ k ∈ Metric.ball (0 : ℂ) 1 :=
    fun k ↦ star_exp_mul_mem_ball_of_openLeftHalfPlane hm₀_pos (hlam k)
  have hc'_ne : cTilde i₀ * α i₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hc i₀) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hG : G_shift =
      ∑ k : Fin M, (cTilde k * α k) • TauCeti.HardySpace.reproducingKernel ⟨σ k, hσ k⟩ :=
    hardyBackwardShift_delayHardy c lam τ m₀ hτ hm₀ hlam
  have hlim_σ :
      Tendsto (fun k ↦ bernMobiusInv aPer n (bernRatio aPer haPer G_shift n p k))
        atTop (𝓝 (σ i₀)) :=
    gbern_recover_dominant_pole hp a ha σ hσ (fun k ↦ cTilde k * α k) i₀ hc'_ne hG hdom hγ0 n
  have hlim_α :
      Tendsto (fun k ↦ starRingEnd ℂ (bernMobiusInv aPer n (bernRatio aPer haPer G_shift n p k)))
        atTop (𝓝 (Complex.exp ((m₀ : ℂ) * lam i₀))) := by
    simpa only [σ, starRingEnd_self_apply, Function.comp_def] using
      (Complex.continuous_conj.tendsto (σ i₀)).comp hlim_σ
  have huniq : ∀ j : Fin M, Complex.exp ((m₀ : ℂ) * lam j) = Complex.exp ((m₀ : ℂ) * lam i₀) →
      lam j = lam i₀ ∧ j = i₀ := fun j hj ↦ by
    have hlam_eq : lam j = lam i₀ := exp_mul_injOn_strip hm₀_pos (hstrip j) (hstrip i₀) hj
    exact ⟨hlam_eq, hlam_inj hlam_eq⟩
  exact ⟨hlim_σ, hlim_α, huniq, fun j hj_lim ↦ huniq j (tendsto_nhds_unique hj_lim hlim_α)⟩

/-- Standalone `2 ≤ M` version of `hardyBackwardShift_delayHardy_gbern_recover` without a
separate `B_a (σ i₀) ≠ 0` hypothesis, also recording the sharp geometric convergence rate via
`bernRate`. -/
theorem hardyBackwardShift_delayHardy_gbern_recover_of_two_le {M : ℕ} (hM : 2 ≤ M)
    {c lam : Fin M → ℂ} {τ : ℝ} {m₀ : ℕ} (hτ : 0 < τ) (hm₀ : τ < (m₀ : ℝ))
    (hlam : ∀ k, lam k ∈ Complex.openLeftHalfPlane) (hlam_inj : Function.Injective lam)
    (hstrip : ∀ k : Fin M, -Real.pi < ((m₀ : ℂ) * lam k).im ∧
      ((m₀ : ℂ) * lam k).im ≤ Real.pi)
    (hc : ∀ k : Fin M, c k ≠ 0) {p : ℕ} (hp : 0 < p) (a : Fin p → ℂ)
    (ha : ∀ j : Fin p, a j ∈ Metric.ball (0 : ℂ) 1) (i₀ : Fin M)
    (hdom : IsGammaDominant (Complex.finiteBlaschkeProd a)
      (fun k ↦ starRingEnd ℂ (Complex.exp ((m₀ : ℂ) * lam k))) i₀)
    (n : ℕ) :
    let σ : Fin M → ℂ := fun k ↦ starRingEnd ℂ (Complex.exp ((m₀ : ℂ) * lam k))
    let aPer := TauCeti.periodicSeq hp a
    let haPer := TauCeti.periodicSeq_mem_ball hp ha
    let G_shift := TauCeti.hardyBackwardShift (delayHardy c lam τ m₀ hτ hm₀ hlam)
    (0 ≤ bernRate a σ i₀ ∧ bernRate a σ i₀ < 1) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      tmCoeff aPer haPer G_shift (n + k * p) ≠ 0 ∧
      ‖bernRatio aPer haPer G_shift n p k -
        starRingEnd ℂ
          ((TauCeti.takenakaMalmquistSeq aPer haPer (n + 1)).diskFunction (σ i₀)) /
        starRingEnd ℂ
          ((TauCeti.takenakaMalmquistSeq aPer haPer n).diskFunction (σ i₀))‖ ≤
        C * (bernRate a σ i₀) ^ k) ∧
    Tendsto (fun k ↦ bernMobiusInv aPer n (bernRatio aPer haPer G_shift n p k))
      atTop (𝓝 (σ i₀)) ∧
    Tendsto (fun k ↦ starRingEnd ℂ (bernMobiusInv aPer n (bernRatio aPer haPer G_shift n p k)))
      atTop (𝓝 (Complex.exp ((m₀ : ℂ) * lam i₀))) ∧
    (∀ j : Fin M, Complex.exp ((m₀ : ℂ) * lam j) = Complex.exp ((m₀ : ℂ) * lam i₀) →
      lam j = lam i₀ ∧ j = i₀) ∧
    (∀ j : Fin M,
      Tendsto (fun k ↦ starRingEnd ℂ (bernMobiusInv aPer n (bernRatio aPer haPer G_shift n p k)))
        atTop (𝓝 (Complex.exp ((m₀ : ℂ) * lam j))) →
      lam j = lam i₀ ∧ j = i₀) := by
  have hrate := hardyBackwardShift_delayHardy_gbern_rate hM hτ hm₀ hlam hc hp a ha i₀ hdom n
  have hrec := hardyBackwardShift_delayHardy_gbern_recover hτ hm₀ hlam hlam_inj hstrip hc hp a ha
    i₀ hdom (gamma_apply_ne_zero_of_two_le hM hdom) n
  exact ⟨hrate.1, hrate.2, hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩

/-- One-pole counterexample showing that the unshifted `1 × 1` delay-system GOP and GROP Hankel
equations starting at exponent `0` have no solution and that `exp (m₀ * lam 0) ≠ lam 0`: with
`M = 1`, `c = ![1]`, `lam = ![-1]`, `τ = 1`, and `m₀ = 2`, all delay-system hypotheses hold, yet
neither unshifted `1 × 1` system has a solution, and `exp (2 * lam 0) ≠ lam 0`. -/
theorem delay_hankel_unrepaired_one_pole_counterexample :
    let c : Fin 1 → ℂ := ![1]
    let lam : Fin 1 → ℂ := ![-1]
    let τ : ℝ := 1
    let m₀ : ℕ := 2
    have hτ : 0 < τ := zero_lt_one
    have hm₀ : τ < (m₀ : ℝ) := by norm_num [τ, m₀]
    have hlam : ∀ k : Fin 1, lam k ∈ Complex.openLeftHalfPlane := fun k ↦ by
      fin_cases k; simp [lam]
    let g := delaySampleSeq c lam τ m₀
    let G := delayHardy c lam τ m₀ hτ hm₀ hlam
    Function.Injective lam ∧
      (∀ k : Fin 1, c k ≠ 0) ∧
      (∀ k : Fin 1, -Real.pi < ((m₀ : ℂ) * lam k).im ∧ ((m₀ : ℂ) * lam k).im ≤ Real.pi) ∧
      (¬ ∃ q : Fin 1 → ℂ, rationalHankelMatrix 1 0 G *ᵥ q =
        -(fun m : Fin 1 ↦ meanEval ((TauCeti.hardyBackwardShift ^ (m.1 + 1)) G))) ∧
      (¬ ∃ q : Fin 1 → ℂ, (Matrix.of fun m j : Fin 1 ↦ ((seqShiftOp ^ (m.1 + j.1)) g) 0) *ᵥ q =
        -(fun m : Fin 1 ↦ ((seqShiftOp ^ (m.1 + 1)) g) 0)) ∧
      Complex.exp ((m₀ : ℂ) * lam 0) ≠ lam 0 := by
  intro c lam τ m₀ hτ hm₀ hlam g G
  have hseqPow : ∀ (n : ℕ) (x : ℕ → ℂ), ((seqShiftOp ^ n) x) 0 = x n := fun n ↦ by
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ, mul_apply_eq_comp, ih, seqShiftOp_apply]
  have hrhs : meanEval ((TauCeti.hardyBackwardShift ^ 1) G) = Complex.exp (-1 : ℂ) := by
    rw [delayHardy_meanEval_pow, delaySampleSeq_succ_eq_sum c lam hm₀.le 0]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, c, lam,
      τ, m₀, Matrix.cons_val_zero, one_mul, Complex.ofReal_one, neg_neg]
    rw [zero_add, pow_one, ← Complex.exp_add]; congr 1; norm_num
  refine ⟨fun i j _ ↦ Subsingleton.elim i j, fun k ↦ by fin_cases k; simp [c], fun k ↦ ?_,
    ?_, ?_, ?_⟩
  · have him : ((m₀ : ℂ) * lam k).im = 0 := by rw [Subsingleton.elim k 0]; simp [lam, m₀]
    rw [him]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  · rintro ⟨q, hq⟩
    have h0 := congrFun hq 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, rationalHankelMatrix_apply, Fin.val_zero,
      add_zero, pow_zero, one_apply_eq_self, Pi.neg_apply, Fin.val_zero, zero_add] at h0
    rw [show meanEval G = 0 from by
        simpa using delayHardy_meanEval_pow c lam τ m₀ hτ hm₀ hlam 0,
      zero_mul, hrhs] at h0
    exact Complex.exp_ne_zero (-1 : ℂ) (neg_eq_zero.mp h0.symm)
  · rintro ⟨q, hq⟩
    have h0 := congrFun hq 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Fin.val_zero, add_zero,
      hseqPow, Pi.neg_apply, Fin.val_zero, zero_add, hseqPow] at h0
    have hg1 : g 1 = Complex.exp (-1 : ℂ) := by
      dsimp only [g]
      rw [delaySampleSeq_succ_eq_sum c lam hm₀.le 0]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, c, lam,
        τ, m₀, Matrix.cons_val_zero, one_mul, Complex.ofReal_one, neg_neg]
      rw [zero_add, pow_one, ← Complex.exp_add]; congr 1; norm_num
    rw [show g 0 = 0 from rfl, zero_mul, hg1] at h0
    exact Complex.exp_ne_zero (-1 : ℂ) (neg_eq_zero.mp h0.symm)
  · intro h
    have hre := congrArg Complex.re h
    simp only [m₀, lam, Fin.isValue, Matrix.cons_val_zero, mul_neg, mul_one, Complex.neg_re,
      Complex.one_re] at hre
    norm_num at hre
    have hexp : (Complex.exp (-2 : ℂ)).re = Real.exp (-2) := by
      simpa using (Complex.exp_ofReal_re (-2))
    linarith [Real.exp_pos (-2)]

end DiscreteSampling

/-! ### Concrete 3-Pole Delay Benchmark (Section 5.2) -/

section Benchmark

/-- Poles $(\lambda_1, \lambda_2, \lambda_3) = (-0.157 + 0.359i, -0.157 - 0.359i, -2.3)$. -/
def delayBenchmarkLam : Fin 3 → ℂ
  | 0 => ⟨-157 / 1000, 359 / 1000⟩ | 1 => ⟨-157 / 1000, -359 / 1000⟩ | 2 => ⟨-23 / 10, 0⟩

/-- Residues $(c_1, c_2, c_3) = (0.026 + 0.195i, 0.026 - 0.195i, 0.022)$. -/
def delayBenchmarkCoeffs : Fin 3 → ℂ
  | 0 => ⟨26 / 1000, 195 / 1000⟩ | 1 => ⟨26 / 1000, -195 / 1000⟩ | 2 => ⟨22 / 1000, 0⟩

/-- All three poles of `delayBenchmarkLam` lie in `Complex.openLeftHalfPlane`. -/
theorem delayBenchmarkLam_mem_openLeftHalfPlane (k : Fin 3) :
    delayBenchmarkLam k ∈ Complex.openLeftHalfPlane := by
  fin_cases k <;> simp [delayBenchmarkLam] <;> norm_num

/-- All three residues of `delayBenchmarkCoeffs` are nonzero. -/
theorem delayBenchmarkCoeffs_ne_zero (k : Fin 3) : delayBenchmarkCoeffs k ≠ 0 := by
  fin_cases k <;> simp [delayBenchmarkCoeffs, Complex.ext_iff]

/-- The three benchmark poles are pairwise distinct. -/
theorem delayBenchmarkLam_injective : Function.Injective delayBenchmarkLam := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [delayBenchmarkLam, Complex.ext_iff] <;> norm_num at hij

/-- The benchmark delay $\tau = 3/2$ and sampling period $m_0 = 2$ satisfy $0 < \tau < m_0$. -/
theorem delayBenchmark_delay_bounds : (0 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num

/-- All scaled benchmark poles $2 \lambda_k$ lie in $-\pi < \mathrm{Im}(2 \lambda_k) \le \pi$. -/
theorem delayBenchmark_mem_strip (k : Fin 3) : -Real.pi < ((2 : ℂ) * delayBenchmarkLam k).im ∧
    ((2 : ℂ) * delayBenchmarkLam k).im ≤ Real.pi := by
  fin_cases k <;> simp [delayBenchmarkLam] <;> constructor <;> linarith [Real.pi_gt_three]

/-- Discrete mirror-image poles $e^{2 \lambda_k}$ of the 3-pole benchmark are distinct. -/
theorem delayBenchmark_discPoles_injective :
    Function.Injective (fun k : Fin 3 ↦ Complex.exp ((2 : ℂ) * delayBenchmarkLam k)) :=
  fun i j hij ↦ delayBenchmarkLam_injective <| (exp_mul_injOn_strip (by decide : 0 < 2))
    (delayBenchmark_mem_strip i) (delayBenchmark_mem_strip j) hij

/-- Repaired shifted GROP Hankel identification on the 3-pole delay benchmark (`τ = 3/2`,
`m₀ = 2`): the `3 × 3` Hankel system on `TauCeti.hardyBackwardShift G` uniquely recovers the
coefficients of `pronyPoly (fun k ↦ Complex.exp ((2 : ℂ) * delayBenchmarkLam k)) id`. -/
theorem delayBenchmark_shifted_hankel_unique_solution {q : Fin 3 → ℂ}
    (hq : rationalHankelMatrix 3 2
          (TauCeti.hardyBackwardShift (delayHardy delayBenchmarkCoeffs delayBenchmarkLam
            (3 / 2) 2 delayBenchmark_delay_bounds.1 delayBenchmark_delay_bounds.2
            delayBenchmarkLam_mem_openLeftHalfPlane)) *ᵥ q =
        -(fun m : Fin 3 ↦
          meanEval ((TauCeti.hardyBackwardShift ^ (m.1 + 4))
            (delayHardy delayBenchmarkCoeffs delayBenchmarkLam (3 / 2) 2
              delayBenchmark_delay_bounds.1 delayBenchmark_delay_bounds.2
              delayBenchmarkLam_mem_openLeftHalfPlane)))) :
    q = fun k : Fin 3 ↦
      (pronyPoly (fun k ↦ Complex.exp ((2 : ℂ) * delayBenchmarkLam k)) id).coeff k.1 := by
  refine delayHardy_shifted_hankel_unique_solution delayBenchmark_delay_bounds.1
    delayBenchmark_delay_bounds.2 delayBenchmarkLam_mem_openLeftHalfPlane
    delayBenchmarkLam_injective delayBenchmark_mem_strip delayBenchmarkCoeffs_ne_zero
    (le_refl 3) ?_
  simpa only [show ∀ m : ℕ, m + 3 + 1 = m + 4 from fun m ↦ by omega] using hq

/-- Generalized Bernoulli identification on the 3-pole delay benchmark (`τ = 3/2`, `m₀ = 2`):
for any target pole `i₀ : Fin 3`, choosing the `2`-periodic TM pole tuple
`a := fun j ↦ σ (i₀.succAbove j)` (where `σ k := conj (exp (2 * delayBenchmarkLam k))`) makes
`σ i₀` strictly `B_a`-dominant and recovers `exp (2 * delayBenchmarkLam i₀)` via `bernMobiusInv`
applied to `TauCeti.hardyBackwardShift G`. -/
theorem delayBenchmark_gbern_recover (i₀ : Fin 3) (n : ℕ) :
    let σ : Fin 3 → ℂ := fun k ↦ starRingEnd ℂ (Complex.exp ((2 : ℂ) * delayBenchmarkLam k))
    let a : Fin 2 → ℂ := fun j ↦ σ (i₀.succAbove j)
    let G_shift := TauCeti.hardyBackwardShift (delayHardy delayBenchmarkCoeffs delayBenchmarkLam
      (3 / 2) 2 delayBenchmark_delay_bounds.1 delayBenchmark_delay_bounds.2
      delayBenchmarkLam_mem_openLeftHalfPlane)
    ∃ (ha : ∀ j : Fin 2, a j ∈ Metric.ball (0 : ℂ) 1),
      let aPer := TauCeti.periodicSeq (by decide : 0 < 2) a
      let haPer := TauCeti.periodicSeq_mem_ball (by decide : 0 < 2) ha
      IsGammaDominant (Complex.finiteBlaschkeProd a) σ i₀ ∧
      (0 ≤ bernRate a σ i₀ ∧ bernRate a σ i₀ < 1) ∧
      Tendsto (fun k ↦ bernMobiusInv aPer n (bernRatio aPer haPer G_shift n 2 k))
        atTop (𝓝 (σ i₀)) ∧
      Tendsto (fun k ↦ starRingEnd ℂ (bernMobiusInv aPer n (bernRatio aPer haPer G_shift n 2 k)))
        atTop (𝓝 (Complex.exp ((2 : ℂ) * delayBenchmarkLam i₀))) := by
  intro σ a G_shift
  have hσ : ∀ k : Fin 3, σ k ∈ Metric.ball (0 : ℂ) 1 := fun k ↦
    star_exp_mul_mem_ball_of_openLeftHalfPlane (by decide : 0 < 2)
      (delayBenchmarkLam_mem_openLeftHalfPlane k)
  have hσ_inj : Function.Injective σ :=
    (starRingEnd ℂ).injective.comp delayBenchmark_discPoles_injective
  obtain ⟨ha, hdom⟩ := exists_blaschke_dominant_of_injective (m := 1) σ hσ hσ_inj i₀
  obtain ⟨hβ, _, hlim_σ, hlim_α, _, _⟩ := hardyBackwardShift_delayHardy_gbern_recover_of_two_le
    (by decide : 2 ≤ 3) delayBenchmark_delay_bounds.1 delayBenchmark_delay_bounds.2
    delayBenchmarkLam_mem_openLeftHalfPlane delayBenchmarkLam_injective delayBenchmark_mem_strip
    delayBenchmarkCoeffs_ne_zero (by decide : 0 < 2) a ha i₀ hdom n
  exact ⟨ha, hdom, hβ, hlim_σ, hlim_α⟩

/-- Three-pole benchmark counterexample to the unshifted GROP Hankel system: `pronyPoly α id`
fails row `0` of `rationalHankelMatrix 3 2 G *ᵥ p = -(fun m ↦ meanEval ((S^* ^ (m + 3)) G))`
because `∑ k, cTilde k ≠ 0`. -/
theorem delayBenchmark_unrepaired_hankel_counterexample :
    let G := delayHardy delayBenchmarkCoeffs delayBenchmarkLam (3 / 2) 2
      delayBenchmark_delay_bounds.1 delayBenchmark_delay_bounds.2
      delayBenchmarkLam_mem_openLeftHalfPlane
    let α : Fin 3 → ℂ := fun k ↦ Complex.exp ((2 : ℂ) * delayBenchmarkLam k)
    rationalHankelMatrix 3 2 G *ᵥ (fun k : Fin 3 ↦ (pronyPoly α id).coeff k.1) ≠
      -(fun m : Fin 3 ↦ meanEval ((TauCeti.hardyBackwardShift ^ (m.1 + 3)) G)) := by
  intro G α hEq
  let cTilde : Fin 3 → ℂ := fun k ↦
    delayBenchmarkCoeffs k * Complex.exp (-delayBenchmarkLam k * ((3 / 2 : ℝ) : ℂ))
  let σ : Fin 3 → ℂ := fun k ↦ starRingEnd ℂ (α k)
  have hσ : ∀ k, σ k ∈ Metric.ball (0 : ℂ) 1 := fun k ↦
    star_exp_mul_mem_ball_of_openLeftHalfPlane (by decide : 0 < 2)
      (delayBenchmarkLam_mem_openLeftHalfPlane k)
  have hRow_unshifted := congrFun hEq 0
  have hRow_ideal := congrFun (rational_hankel_eq cTilde σ hσ 2) 0
  rw [pronyPoly_conj_conj] at hRow_ideal
  simp only [Matrix.mulVec, dotProduct, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    zero_add, rationalHankelMatrix_apply, Pi.neg_apply,
    Fin.sum_univ_three] at hRow_unshifted hRow_ideal
  have h0_G : meanEval ((TauCeti.hardyBackwardShift ^ 0) G) = 0 := by
    simpa using delayHardy_meanEval_pow delayBenchmarkCoeffs delayBenchmarkLam (3 / 2) 2
      delayBenchmark_delay_bounds.1 delayBenchmark_delay_bounds.2
      delayBenchmarkLam_mem_openLeftHalfPlane 0
  have h1_G : meanEval ((TauCeti.hardyBackwardShift ^ 1) G) =
      meanEval ((TauCeti.hardyBackwardShift ^ 1) (rationalTransfer cTilde σ hσ)) := by
    rw [delayHardy_meanEval_pow, delaySampleSeq_succ_eq_sum _ _ delayBenchmark_delay_bounds.2.le 0,
      meanEval_hardyBackwardShift_pow_rationalTransfer]
    simp [cTilde, α, σ]
  have h2_G : meanEval ((TauCeti.hardyBackwardShift ^ 2) G) =
      meanEval ((TauCeti.hardyBackwardShift ^ 2) (rationalTransfer cTilde σ hσ)) := by
    rw [delayHardy_meanEval_pow, delaySampleSeq_succ_eq_sum _ _ delayBenchmark_delay_bounds.2.le 1,
      meanEval_hardyBackwardShift_pow_rationalTransfer]
    simp [cTilde, α, σ]
  have h3_G : meanEval ((TauCeti.hardyBackwardShift ^ 3) G) =
      meanEval ((TauCeti.hardyBackwardShift ^ 3) (rationalTransfer cTilde σ hσ)) := by
    rw [delayHardy_meanEval_pow, delaySampleSeq_succ_eq_sum _ _ delayBenchmark_delay_bounds.2.le 2,
      meanEval_hardyBackwardShift_pow_rationalTransfer]
    simp [cTilde, α, σ]
  have h0_ideal : meanEval ((TauCeti.hardyBackwardShift ^ 0) (rationalTransfer cTilde σ hσ)) =
      ∑ k : Fin 3, cTilde k := by
    simpa using meanEval_hardyBackwardShift_pow_rationalTransfer cTilde σ hσ 0
  rw [h0_G, h1_G, h2_G, h3_G, zero_mul, zero_add] at hRow_unshifted
  rw [h0_ideal] at hRow_ideal
  have hprod_zero : (∑ k : Fin 3, cTilde k) * (pronyPoly α id).coeff 0 = 0 := by
    linear_combination hRow_ideal - hRow_unshifted
  have hp0_ne : (pronyPoly α id).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, pronyPoly_eval, Fin.prod_univ_three]
    simp only [id_eq, zero_sub]
    exact mul_ne_zero
      (mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _))
        (neg_ne_zero.mpr (Complex.exp_ne_zero _)))
      (neg_ne_zero.mpr (Complex.exp_ne_zero _))
  have hcSum_zero : ∑ k : Fin 3, cTilde k = 0 := (mul_eq_zero.mp hprod_zero).resolve_right hp0_ne
  have hcSum_re : 0 < (∑ k : Fin 3, cTilde k).re := by
    have hconj01 : cTilde 1 = starRingEnd ℂ (cTilde 0) := by
      dsimp only [cTilde]
      rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]
      congr 1
      · apply Complex.ext <;> simp [delayBenchmarkCoeffs]; norm_num
      · congr 2; apply Complex.ext <;> simp [delayBenchmarkLam]; norm_num
    have h0_re : 0 < (cTilde 0).re := by
      have hexp0 : -delayBenchmarkLam 0 * ((3 / 2 : ℝ) : ℂ) =
          ({ re := 471 / 2000, im := -1077 / 2000 } : ℂ) := by
        apply Complex.ext <;> simp [delayBenchmarkLam] <;> norm_num
      have hc0 : cTilde 0 = delayBenchmarkCoeffs 0 *
          Complex.exp ({ re := 471 / 2000, im := -1077 / 2000 } : ℂ) := by
        dsimp only [cTilde]; rw [hexp0]
      rw [hc0, Complex.mul_re, Complex.exp_re, Complex.exp_im]
      simp only [delayBenchmarkCoeffs]
      rw [show (26 / 1000 : ℝ) * (Real.exp (471 / 2000) * Real.cos (-1077 / 2000)) -
          (195 / 1000 : ℝ) * (Real.exp (471 / 2000) * Real.sin (-1077 / 2000)) =
          Real.exp (471 / 2000) * ((26 / 1000 : ℝ) * Real.cos (1077 / 2000) +
            (195 / 1000 : ℝ) * Real.sin (1077 / 2000)) from by
        rw [show (-1077 / 2000 : ℝ) = -(1077 / 2000) from by norm_num, Real.cos_neg,
          Real.sin_neg]; ring]
      have hcos : 0 < Real.cos (1077 / 2000) := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
      have hsin : 0 < Real.sin (1077 / 2000) :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
      have hexp_pos : 0 < Real.exp (471 / 2000) := Real.exp_pos _
      positivity
    have h2_re : 0 < (cTilde 2).re := by
      have hexp2 : -delayBenchmarkLam 2 * ((3 / 2 : ℝ) : ℂ) = ((69 / 20 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [delayBenchmarkLam]; norm_num
      have hc2 : cTilde 2 = ((22 / 1000 : ℝ) * Real.exp (69 / 20) : ℝ) := by
        dsimp only [cTilde]; rw [hexp2, ← Complex.ofReal_exp]
        push_cast; congr 1; apply Complex.ext <;> simp [delayBenchmarkCoeffs]
      rw [hc2, Complex.ofReal_re]
      positivity
    rw [Fin.sum_univ_three, Complex.add_re, Complex.add_re, hconj01, Complex.conj_re]
    linarith
  rw [hcSum_zero] at hcSum_re
  simp at hcSum_re

end Benchmark

end Papers.arxiv_2510_03510

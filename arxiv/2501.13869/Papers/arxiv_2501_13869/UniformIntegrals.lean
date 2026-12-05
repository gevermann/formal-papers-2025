module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Engelstein, Ignasi Guillén-Mola,
   "Unique continuation for locally uniformly distributed measures", arXiv:2501.13869,
   https://arxiv.org/abs/2501.13869v2, DOI: https://doi.org/10.1007/s12220-025-01978-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13869.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Moment Identities, DKT Inequality, and Tangent Orthogonality for Locally Uniform Measures

Proofs of the fundamental ball-integral estimates and orthogonality property for locally
$k$-uniform measures in `Papers.arxiv_2501_13869`:

1. **Ball measure and integrability helpers**: real-valued ball mass formula and `IntegrableOn`
   lemmas for the second moment, quadratic form `qFormTilde`, and first-moment vector `bVecTilde`
   on `Metric.ball z r`.
2. **Second-moment radial identity (`uniform_integral_norm_sq`)**: layercake computation showing
   $\int_{B(z, r)} \|y - z\|^2 \, d\mu(y) = \frac{k w_k}{k + 2} r^{k + 2}$ for $z \in
   \mathrm{supp}\,\mu$ and $0 < r \le 1$, together with the quadratic-form bound
   $0 \le Q_{z, r}(x) \le k \|x\|^2$.
3. **DKT inequality (`inequality_bVec_qForm_modulus`)**: elementary quartic-moment comparison
   showing $|\langle 2 b_{z, r}, x - z \rangle + Q_{z, r}(x - z) - \|x - z\|^2| \le
   C \frac{\|x - z\|^3}{r}$ for $z \in \mathrm{supp}\,\mu$, $0 < r < 1/2$, and
   $x \in \mathrm{supp}\,\mu \cap B(z, r/2)$, with explicit $k$-dependent constant.
4. **Tangent orthogonality (`bVec_mem_orthogonal_tangent`, `splitFirst_bVec_eq_zero`)**: at a
   local $C^1$ or $C^2$ graph point $0 \in \mathrm{supp}\,\mu$, the normalized first-moment vector
   $b_{0, r}$ is orthogonal to the horizontal tangent $k$-plane $\mathbb{R}^k \times \{0\}^m$.

## Main declarations

- `Papers.arxiv_2501_13869.measureReal_ball_eq`
- `Papers.arxiv_2501_13869.integrableOn_norm_sq_ball`,
  `Papers.arxiv_2501_13869.integrableOn_sq_inner_ball`,
  `Papers.arxiv_2501_13869.integrableOn_bVecTilde_ball`,
  `Papers.arxiv_2501_13869.inner_bVecTilde_eq`
- `Papers.arxiv_2501_13869.uniform_integral_norm_sq`,
  `Papers.arxiv_2501_13869.qForm_nonneg`, `Papers.arxiv_2501_13869.qForm_le`
- `Papers.arxiv_2501_13869.inequality_bVec_qForm_modulus_explicit`,
  `Papers.arxiv_2501_13869.inequality_bVec_qForm_modulus`,
  `Papers.arxiv_2501_13869.abs_inner_two_smul_bVec_le`
- `Papers.arxiv_2501_13869.splitFirst_bVec_eq_zero_of_localGraph`,
  `Papers.arxiv_2501_13869.splitFirst_bVec_eq_zero`,
  `Papers.arxiv_2501_13869.splitFirst_bVecTilde_eq_zero`,
  `Papers.arxiv_2501_13869.bVec_apply_inl_eq_zero`,
  `Papers.arxiv_2501_13869.bVec_mem_orthogonal_tangent`,
  `Papers.arxiv_2501_13869.inner_bVec_eq_zero_of_mem_direction`

## Source correspondence (`main.tex`, `arXiv:2501.13869v2`)

- Eq. `(uniform measures integral 0)` (L568, Kowalski--Preiss (4.5)):
  `uniform_integral_norm_sq`.
- Eq. `(inequality b Q and modulus)` (L572, David--Kenig--Toro (10.3) /
  Preiss--Tolsa--Toro (2.12)): `inequality_bVec_qForm_modulus_explicit`,
  `inequality_bVec_qForm_modulus`, `abs_inner_two_smul_bVec_le`.
- Eq. `(statement orthogonal)` (L580): `bVec_mem_orthogonal_tangent`,
  `splitFirst_bVec_eq_zero`, `splitFirst_bVecTilde_eq_zero`,
  `inner_bVec_eq_zero_of_mem_direction`, `bVec_apply_inl_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_13869

open Filter MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

section BallMeasuresAndIntegrability

private lemma integrableOn_of_continuous_bounded {E F : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [SecondCountableTopologyEither E F]
    {μ : Measure E} {s : Set E} (hs_meas : MeasurableSet s) (hs_fin : μ s ≠ ⊤)
    {f : E → F} (hf_cont : Continuous f) {C : ℝ} (hf_bdd : ∀ y ∈ s, ‖f y‖ ≤ C) :
    IntegrableOn f s μ := by
  refine (integrableOn_const (C := C) hs_fin).mono'
    (hf_cont.continuousOn.aestronglyMeasurable hs_meas) ?_
  rw [ae_restrict_iff' hs_meas]
  exact Eventually.of_forall hf_bdd

/-- Real-valued measure of a ball `Metric.ball z r` for a locally `k`-uniform measure `μ`,
`z ∈ μ.support`, and `0 < r ≤ 1`. -/
theorem measureReal_ball_eq {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ)
    {z : E} (hz : z ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    μ.real (Metric.ball z r) = ballVolume k * r ^ k := by
  rw [Measure.real_def, isLocallyUniformMeasure_iff.mp hμ z hz r hr0 hr1,
    ← ballVolume_eq_unitBallVolume,
    ENNReal.toReal_ofReal (mul_nonneg (ballVolume_pos k).le (pow_nonneg hr0.le k))]

/-- Finiteness of `μ (Metric.ball z r)` for a locally `k`-uniform measure `μ`, `z ∈ μ.support`,
and `0 < r ≤ 1`. -/
theorem measure_ball_lt_top {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ)
    {z : E} (hz : z ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    μ (Metric.ball z r) < ⊤ := by
  rw [isLocallyUniformMeasure_iff.mp hμ z hz r hr0 hr1]
  exact ENNReal.ofReal_lt_top

/-- Integrability of `y ↦ ‖y - z‖ ^ 2` on `Metric.ball z r` for a locally `k`-uniform measure. -/
theorem integrableOn_norm_sq_ball {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ)
    {z : E} (hz : z ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IntegrableOn (fun y : E ↦ ‖y - z‖ ^ 2) (Metric.ball z r) μ := by
  refine integrableOn_of_continuous_bounded Metric.isOpen_ball.measurableSet
    (measure_ball_lt_top hμ hz hr0 hr1).ne (by fun_prop) (C := r ^ 2) fun y hy ↦ ?_
  have hy_lt : ‖y - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hy_lt.le 2

/-- Integrability of `y ↦ ⟪x, y - z⟫ ^ 2` on `Metric.ball z r` for a locally `k`-uniform
measure. -/
theorem integrableOn_sq_inner_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ)
    {z : E} (hz : z ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (x : E) :
    IntegrableOn (fun y : E ↦ ⟪x, y - z⟫ ^ 2) (Metric.ball z r) μ := by
  refine integrableOn_of_continuous_bounded Metric.isOpen_ball.measurableSet
    (measure_ball_lt_top hμ hz hr0 hr1).ne (by fun_prop) (C := (‖x‖ * r) ^ 2) fun y hy ↦ ?_
  have hy_lt : ‖y - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcs : |⟪x, y - z⟫| ≤ ‖x‖ * r :=
    (abs_real_inner_le_norm x (y - z)).trans (mul_le_mul_of_nonneg_left hy_lt.le (norm_nonneg _))
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2

/-- Integrability of `y ↦ (r ^ 2 - ‖y - z‖ ^ 2) • (y - z)` on `Metric.ball z r` for a locally
`k`-uniform measure. -/
theorem integrableOn_bVecTilde_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ)
    {z : E} (hz : z ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IntegrableOn (fun y : E ↦ (r ^ 2 - ‖y - z‖ ^ 2) • (y - z)) (Metric.ball z r) μ := by
  refine integrableOn_of_continuous_bounded Metric.isOpen_ball.measurableSet
    (measure_ball_lt_top hμ hz hr0 hr1).ne (by fun_prop) (C := r ^ 3) fun y hy ↦ ?_
  have hy_lt : ‖y - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hsq : ‖y - z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy_lt.le 2
  have hnn : 0 ≤ r ^ 2 - ‖y - z‖ ^ 2 := sub_nonneg.mpr hsq
  rw [norm_smul, Real.norm_of_nonneg hnn]
  have h1 : r ^ 2 - ‖y - z‖ ^ 2 ≤ r ^ 2 := sub_le_self _ (sq_nonneg _)
  calc
    (r ^ 2 - ‖y - z‖ ^ 2) * ‖y - z‖ ≤ r ^ 2 * r :=
      mul_le_mul h1 hy_lt.le (norm_nonneg _) (sq_nonneg _)
    _ = r ^ 3 := by ring

/-- Pairing `x` with `bVecTilde μ z r` moves `⟪x, ·⟫` inside the ball integral. -/
theorem inner_bVecTilde_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ)
    {z : E} (hz : z ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (x : E) :
    ⟪x, bVecTilde μ z r⟫ =
      ∫ y in Metric.ball z r, (r ^ 2 - ‖y - z‖ ^ 2) * ⟪x, y - z⟫ ∂μ := by
  rw [bVecTilde_apply]
  have hint := integrableOn_bVecTilde_ball hμ hz hr0 hr1
  have hcomm := (innerSL ℝ x).integral_comp_comm hint
  simpa [innerSL_apply_apply, real_inner_smul_right] using hcomm.symm

end BallMeasuresAndIntegrability

section RadialSecondMoment

/-- Second-moment radial identity `(uniform measures integral 0)` (Kowalski--Preiss (4.5)):
for any locally `k`-uniform measure `μ`, `z ∈ μ.support`, and `0 < r ≤ 1`,
$\int_{B(z, r)} \|y - z\|^2 \, d\mu(y) = \frac{k w_k}{k + 2} r^{k + 2}$. -/
theorem uniform_integral_norm_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ)
    {z : E} (hz : z ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫ y in Metric.ball z r, ‖y - z‖ ^ 2 ∂μ =
      ((k : ℝ) * ballVolume k / ((k : ℝ) + 2)) * r ^ (k + 2) := by
  let ν : Measure E := μ.restrict (Metric.ball z r)
  have hf_int : Integrable (fun y : E ↦ ‖y - z‖ ^ 2) ν :=
    integrableOn_norm_sq_ball hμ hz hr0 hr1
  have hf_nn : 0 ≤ᵐ[ν] fun y : E ↦ ‖y - z‖ ^ 2 :=
    Eventually.of_forall fun _ ↦ sq_nonneg _
  have hf_bdd : (fun y : E ↦ ‖y - z‖ ^ 2) ≤ᵐ[ν] fun _ ↦ r ^ 2 := by
    rw [EventuallyLE, ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    refine Eventually.of_forall fun y hy ↦ ?_
    have hy_lt : ‖y - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    exact pow_le_pow_left₀ (norm_nonneg _) hy_lt.le 2
  have hlayer := hf_int.integral_eq_integral_Ioc_meas_le hf_nn hf_bdd
  change ∫ y in Metric.ball z r, ‖y - z‖ ^ 2 ∂μ =
    ∫ t in Ioc 0 (r ^ 2), ν.real {y | t ≤ ‖y - z‖ ^ 2} at hlayer
  rw [hlayer, integral_Ioc_eq_integral_Ioo]
  have hcongr : EqOn (fun t : ℝ ↦ ν.real {y | t ≤ ‖y - z‖ ^ 2})
      (fun t : ℝ ↦ ballVolume k * r ^ k - ballVolume k * t ^ ((k : ℝ) / 2))
      (Ioo 0 (r ^ 2)) := by
    intro t ht
    rcases ht with ⟨ht0, htr⟩
    have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsr : Real.sqrt t < r := (Real.sqrt_lt' hr0).mpr htr
    have hs1 : Real.sqrt t ≤ 1 := hsr.le.trans hr1
    have hmeas_set : MeasurableSet {y : E | t ≤ ‖y - z‖ ^ 2} :=
      (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm.pow 2)).measurableSet
    have hinter : {y : E | t ≤ ‖y - z‖ ^ 2} ∩ Metric.ball z r =
        Metric.ball z r \ Metric.ball z (Real.sqrt t) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_ball, Set.mem_sdiff,
        dist_eq_norm, not_lt]
      constructor
      · rintro ⟨hty, hyr⟩
        refine ⟨hyr, ?_⟩
        by_contra hlt
        have hsq : ‖y - z‖ ^ 2 < (Real.sqrt t) ^ 2 :=
          pow_lt_pow_left₀ (not_le.mp hlt) (norm_nonneg _) two_ne_zero
        rw [Real.sq_sqrt ht0.le] at hsq
        linarith
      · rintro ⟨hyr, hys⟩
        refine ⟨?_, hyr⟩
        have hsq : (Real.sqrt t) ^ 2 ≤ ‖y - z‖ ^ 2 :=
          pow_le_pow_left₀ hs0.le hys 2
        rwa [Real.sq_sqrt ht0.le] at hsq
    have hpow_sqrt : (Real.sqrt t) ^ k = t ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      congr 1
      ring
    dsimp only
    rw [show ν.real {y | t ≤ ‖y - z‖ ^ 2} = μ.real ({y | t ≤ ‖y - z‖ ^ 2} ∩ Metric.ball z r) from
        measureReal_restrict_apply hmeas_set,
      hinter,
      measureReal_sdiff (Metric.ball_subset_ball hsr.le) Metric.isOpen_ball.measurableSet
        (measure_ball_lt_top hμ hz hr0 hr1).ne,
      measureReal_ball_eq hμ hz hr0 hr1, measureReal_ball_eq hμ hz hs0 hs1, hpow_sqrt]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (sq_nonneg r)]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ ballVolume k * r ^ k) volume 0 (r ^ 2) :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ ballVolume k * t ^ ((k : ℝ) / 2))
      volume 0 (r ^ 2) :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inl (by positivity))).const_mul _
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) k]))]
  have hexp_ne : (k : ℝ) / 2 + 1 ≠ 0 := by positivity
  have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
  have hzero_rpow : (0 : ℝ) ^ ((k : ℝ) / 2 + 1) = 0 := Real.zero_rpow hexp_ne
  have hr_rpow : (r ^ 2) ^ ((k : ℝ) / 2 + 1) = r ^ (k + 2) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
    have hexp : ((2 : ℕ) : ℝ) * ((k : ℝ) / 2 + 1) = ((k + 2 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
  rw [hzero_rpow, hr_rpow, sub_zero, sub_zero, smul_eq_mul]
  have hr_pow : r ^ 2 * (ballVolume k * r ^ k) = ballVolume k * r ^ (k + 2) := by ring
  rw [hr_pow]
  field_simp [hk2_ne, hexp_ne]
  ring

/-- Nonnegativity of `qForm k μ z r x` for `0 < r`. -/
theorem qForm_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (k : ℕ) (μ : Measure E) (z : E) {r : ℝ} (hr0 : 0 < r) (x : E) :
    0 ≤ qForm k μ z r x := by
  rw [qForm_apply, qFormTilde_apply]
  refine mul_nonneg (by have := (ballVolume_pos k).le; positivity) ?_
  exact setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ ↦ sq_nonneg _

/-- Upper bound `qForm k μ z r x ≤ k * ‖x‖ ^ 2` for a locally `k`-uniform measure, `z ∈ μ.support`,
and `0 < r ≤ 1`. -/
theorem qForm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ)
    {z : E} (hz : z ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (x : E) :
    qForm k μ z r x ≤ (k : ℝ) * ‖x‖ ^ 2 := by
  rw [qForm_apply, qFormTilde_apply]
  have hmono :
      ∫ y in Metric.ball z r, ⟪x, y - z⟫ ^ 2 ∂μ ≤
        ∫ y in Metric.ball z r, ‖x‖ ^ 2 * ‖y - z‖ ^ 2 ∂μ := by
    refine setIntegral_mono_on (integrableOn_sq_inner_ball hμ hz hr0 hr1 x)
      ((integrableOn_norm_sq_ball hμ hz hr0 hr1).const_mul (‖x‖ ^ 2))
      Metric.isOpen_ball.measurableSet fun y _ ↦ ?_
    have hcs : |⟪x, y - z⟫| ≤ ‖x‖ * ‖y - z‖ := abs_real_inner_le_norm x (y - z)
    calc
      ⟪x, y - z⟫ ^ 2 = |⟪x, y - z⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖x‖ * ‖y - z‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      _ = ‖x‖ ^ 2 * ‖y - z‖ ^ 2 := by ring
  have hconst_int :
      ∫ y in Metric.ball z r, ‖x‖ ^ 2 * ‖y - z‖ ^ 2 ∂μ =
        ‖x‖ ^ 2 * (((k : ℝ) * ballVolume k / ((k : ℝ) + 2)) * r ^ (k + 2)) := by
    rw [integral_const_mul, uniform_integral_norm_sq hμ hz hr0 hr1]
  have hcoef_nn : 0 ≤ (k + 2 : ℝ) / (ballVolume k * r ^ (k + 2)) := by
    have := (ballVolume_pos k).le
    positivity
  calc
    ((k + 2 : ℝ) / (ballVolume k * r ^ (k + 2))) * ∫ y in Metric.ball z r, ⟪x, y - z⟫ ^ 2 ∂μ
      ≤ ((k + 2 : ℝ) / (ballVolume k * r ^ (k + 2))) *
          (‖x‖ ^ 2 * (((k : ℝ) * ballVolume k / ((k : ℝ) + 2)) * r ^ (k + 2))) :=
        mul_le_mul_of_nonneg_left (hmono.trans_eq hconst_int) hcoef_nn
    _ = (k : ℝ) * ‖x‖ ^ 2 := by
        have hw : ballVolume k ≠ 0 := ballVolume_ne_zero k
        have hrk : r ^ (k + 2) ≠ 0 := (pow_pos hr0 (k + 2)).ne'
        have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hw, hrk, hk2]

end RadialSecondMoment

section DKTInequality

private lemma pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ k : ℕ, b ^ k - a ^ k ≤ (k : ℝ) * b ^ (k - 1) * (b - a)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_sub_pow_le ha hab k
    have hb : 0 ≤ b := ha.trans hab
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    cases k with
    | zero =>
      simp
    | succ m =>
      rw [Nat.add_sub_cancel] at ih
      push_cast at ih
      have hmul := mul_le_mul_of_nonneg_left ih ha
      have hpow : a * ((m + 1 : ℝ) * b ^ m * (b - a)) ≤
          b * ((m + 1 : ℝ) * b ^ m * (b - a)) :=
        mul_le_mul_of_nonneg_right hab (by positivity)
      calc
        b ^ (m + 2) - a ^ (m + 2) = (b - a) * b ^ (m + 1) + a * (b ^ (m + 1) - a ^ (m + 1)) := by
          ring
        _ ≤ (b - a) * b ^ (m + 1) + a * ((m + 1 : ℝ) * b ^ m * (b - a)) := by linarith
        _ ≤ (b - a) * b ^ (m + 1) + b * ((m + 1 : ℝ) * b ^ m * (b - a)) := by linarith
        _ = ((m + 2 : ℕ) : ℝ) * b ^ (m + 1) * (b - a) := by
          push_cast
          ring

private lemma measureReal_ball_sdiff_ball_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ)
    {c : E} (hc : c ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {d : E} (hcd : ‖c - d‖ < r / 2) :
    μ.real (Metric.ball c r \ Metric.ball d r) ≤
      (k : ℝ) * ballVolume k * r ^ (k - 1) * ‖c - d‖ := by
  have hs0 : 0 < r - ‖c - d‖ := by linarith
  have hs_le_r : r - ‖c - d‖ ≤ r := sub_le_self r (norm_nonneg _)
  have hs1 : r - ‖c - d‖ ≤ 1 := hs_le_r.trans hr1
  have hsub : Metric.ball c r \ Metric.ball d r ⊆
      Metric.ball c r \ Metric.ball c (r - ‖c - d‖) := by
    intro y hy
    rcases hy with ⟨hyc, hyd⟩
    refine ⟨hyc, ?_⟩
    simp only [Metric.mem_ball, dist_eq_norm, not_lt] at hyd ⊢
    have htri : ‖y - d‖ ≤ ‖y - c‖ + ‖c - d‖ := by
      calc
        ‖y - d‖ = ‖(y - c) + (c - d)‖ := by congr 1; abel
        _ ≤ ‖y - c‖ + ‖c - d‖ := norm_add_le _ _
    linarith
  have hmeas_le :
      μ.real (Metric.ball c r \ Metric.ball d r) ≤
        μ.real (Metric.ball c r \ Metric.ball c (r - ‖c - d‖)) :=
    measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset
      (measure_ball_lt_top hμ hc hr0 hr1).ne)
  rw [measureReal_sdiff (Metric.ball_subset_ball hs_le_r) Metric.isOpen_ball.measurableSet
      (measure_ball_lt_top hμ hc hr0 hr1).ne,
    measureReal_ball_eq hμ hc hr0 hr1, measureReal_ball_eq hμ hc hs0 hs1, ← mul_sub] at hmeas_le
  have hpow : r ^ k - (r - ‖c - d‖) ^ k ≤ (k : ℝ) * r ^ (k - 1) * ‖c - d‖ := by
    simpa [sub_sub_cancel] using pow_sub_pow_le hs0.le hs_le_r k
  have hmul : ballVolume k * (r ^ k - (r - ‖c - d‖) ^ k) ≤
      ballVolume k * ((k : ℝ) * r ^ (k - 1) * ‖c - d‖) :=
    mul_le_mul_of_nonneg_left hpow (ballVolume_pos k).le
  refine hmeas_le.trans (hmul.trans_eq (by ring))

private lemma integral_quartic_weight_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ)
    {x z : E} (hx : x ∈ μ.support) (hz : z ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫ y in Metric.ball x r, (r ^ 2 - ‖y - x‖ ^ 2) ^ 2 ∂μ =
      ∫ y in Metric.ball z r, (r ^ 2 - ‖y - z‖ ^ 2) ^ 2 ∂μ := by
  have hformula (c : E) (hc : c ∈ μ.support) :
      ∫ y in Metric.ball c r, (r ^ 2 - ‖y - c‖ ^ 2) ^ 2 ∂μ =
        ∫ t in Ioo 0 (r ^ 4),
          ballVolume k * (Real.sqrt (r ^ 2 - Real.sqrt t)) ^ k := by
    let ν : Measure E := μ.restrict (Metric.ball c r)
    have hbdd_c : ∀ y ∈ Metric.ball c r, (r ^ 2 - ‖y - c‖ ^ 2) ^ 2 ≤ r ^ 4 := by
      intro y hy
      have hy_lt : ‖y - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hnn : 0 ≤ r ^ 2 - ‖y - c‖ ^ 2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hy_lt.le 2)
      exact (pow_le_pow_left₀ hnn (sub_le_self _ (sq_nonneg _)) 2).trans_eq (by ring)
    have hf_int : Integrable (fun y : E ↦ (r ^ 2 - ‖y - c‖ ^ 2) ^ 2) ν := by
      refine integrableOn_of_continuous_bounded Metric.isOpen_ball.measurableSet
        (measure_ball_lt_top hμ hc hr0 hr1).ne (by fun_prop) (C := r ^ 4) fun y hy ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hbdd_c y hy
    have hf_nn : 0 ≤ᵐ[ν] fun y : E ↦ (r ^ 2 - ‖y - c‖ ^ 2) ^ 2 :=
      Eventually.of_forall fun _ ↦ sq_nonneg _
    have hf_bdd : (fun y : E ↦ (r ^ 2 - ‖y - c‖ ^ 2) ^ 2) ≤ᵐ[ν] fun _ ↦ r ^ 4 := by
      rw [EventuallyLE, ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      exact Eventually.of_forall hbdd_c
    have hlayer := hf_int.integral_eq_integral_Ioc_meas_le hf_nn hf_bdd
    change ∫ y in Metric.ball c r, (r ^ 2 - ‖y - c‖ ^ 2) ^ 2 ∂μ =
      ∫ t in Ioc 0 (r ^ 4), ν.real {y | t ≤ (r ^ 2 - ‖y - c‖ ^ 2) ^ 2} at hlayer
    rw [hlayer, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rcases ht with ⟨ht0, htr4⟩
    have hsqrt_t_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsqrt_t_lt : Real.sqrt t < r ^ 2 := by
      refine (Real.sqrt_lt' (sq_pos_of_pos hr0)).mpr ?_
      simpa [show (r ^ 2) ^ 2 = r ^ 4 by ring] using htr4
    let ρ : ℝ := Real.sqrt (r ^ 2 - Real.sqrt t)
    have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (sub_pos.mpr hsqrt_t_lt)
    have hρr : ρ < r := (Real.sqrt_lt' hr0).mpr (by linarith)
    have hρ1 : ρ < 1 := hρr.trans_le hr1
    have hmeas_set : MeasurableSet {y : E | t ≤ (r ^ 2 - ‖y - c‖ ^ 2) ^ 2} :=
      (isClosed_le continuous_const
        ((continuous_const.sub
          ((continuous_id.sub continuous_const).norm.pow 2)).pow 2)).measurableSet
    have hinter : {y : E | t ≤ (r ^ 2 - ‖y - c‖ ^ 2) ^ 2} ∩ Metric.ball c r =
        Metric.closedBall c ρ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_ball, Metric.mem_closedBall,
        dist_eq_norm]
      constructor
      · rintro ⟨htle, hyr⟩
        have hy_nn : 0 ≤ r ^ 2 - ‖y - c‖ ^ 2 :=
          sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hyr.le 2)
        have hsqrt_le : Real.sqrt t ≤ r ^ 2 - ‖y - c‖ ^ 2 := by
          rw [← Real.sqrt_sq hy_nn]
          exact Real.sqrt_le_sqrt htle
        have hnorm_sq : ‖y - c‖ ^ 2 ≤ ρ ^ 2 := by
          rw [Real.sq_sqrt (sub_pos.mpr hsqrt_t_lt).le]
          linarith
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hρ0.le]
        exact Real.sqrt_le_sqrt hnorm_sq
      · intro hyρ
        have hy_lt : ‖y - c‖ < r := hyρ.trans_lt hρr
        have hnorm_sq : ‖y - c‖ ^ 2 ≤ r ^ 2 - Real.sqrt t := by
          have h1 : ‖y - c‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyρ 2
          rwa [Real.sq_sqrt (sub_pos.mpr hsqrt_t_lt).le] at h1
        refine ⟨?_, hy_lt⟩
        have h2 : Real.sqrt t ≤ r ^ 2 - ‖y - c‖ ^ 2 := by linarith
        have h3 : (Real.sqrt t) ^ 2 ≤ (r ^ 2 - ‖y - c‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ hsqrt_t_pos.le h2 2
        rwa [Real.sq_sqrt ht0.le] at h3
    rw [show ν.real {y | t ≤ (r ^ 2 - ‖y - c‖ ^ 2) ^ 2} =
          μ.real ({y | t ≤ (r ^ 2 - ‖y - c‖ ^ 2) ^ 2} ∩ Metric.ball c r) from
        measureReal_restrict_apply hmeas_set,
      hinter, Measure.real_def, hμ.closedBall_eq hc hρ0 hρ1, ← ballVolume_eq_unitBallVolume,
      ENNReal.toReal_ofReal (mul_nonneg (ballVolume_pos k).le (pow_nonneg hρ0.le k))]
  rw [hformula x hx, hformula z hz]

/-- Explicit-constant DKT01 (10.3) / PTT09 (2.12) inequality for any locally `k`-uniform measure:
for `z ∈ μ.support`, `0 < r ≤ 1`, and `x ∈ μ.support ∩ Metric.ball z (r / 2)`,
$\left|\langle 2 b_{z, r}, x - z \rangle + Q_{z, r}(x - z) - \|x - z\|^2\right| \le
\frac{(k + 2)(13 k + 5)}{4} \frac{\|x - z\|^3}{r}$. -/
theorem inequality_bVec_qForm_modulus_explicit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ)
    {z : E} (hz : z ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {x : E} (hx : x ∈ μ.support ∩ Metric.ball z (r / 2)) :
    |⟪(2 : ℝ) • bVec k μ z r, x - z⟫ + qForm k μ z r (x - z) - ‖x - z‖ ^ 2| ≤
      ((k + 2 : ℝ) * (13 * k + 5) / 4) * (‖x - z‖ ^ 3 / r) := by
  rcases hx with ⟨hx_supp, hx_ball⟩
  have hxz_lt : ‖x - z‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx_ball
  let u : E := x - z
  let Bz : Set E := Metric.ball z r
  let Bx : Set E := Metric.ball x r
  let gz : E → ℝ := fun y ↦ (r ^ 2 - ‖y - z‖ ^ 2) ^ 2
  let gx : E → ℝ := fun y ↦ (r ^ 2 - ‖y - x‖ ^ 2) ^ 2
  have hBz_meas : MeasurableSet Bz := Metric.isOpen_ball.measurableSet
  have hBx_meas : MeasurableSet Bx := Metric.isOpen_ball.measurableSet
  have hBz_fin : μ Bz ≠ ⊤ := (measure_ball_lt_top hμ hz hr0 hr1).ne
  have hBx_fin : μ Bx ≠ ⊤ := (measure_ball_lt_top hμ hx_supp hr0 hr1).ne
  have hgx_cont : Continuous gx := by fun_prop
  have hgz_cont : Continuous gz := by fun_prop
  have hgx_bdd_Bx : ∀ y ∈ Bx, ‖gx y‖ ≤ r ^ 4 := by
    intro y hy
    have hy_lt : ‖y - x‖ < r := by simpa [Bx, Metric.mem_ball, dist_eq_norm] using hy
    have hnn : 0 ≤ r ^ 2 - ‖y - x‖ ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hy_lt.le 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ hnn (sub_le_self _ (sq_nonneg _)) 2).trans_eq (by ring)
  have hgx_bdd_Bz : ∀ y ∈ Bz, ‖gx y‖ ≤ (3 * r) ^ 4 := by
    intro y hy
    have hy_lt : ‖y - z‖ < r := by simpa [Bz, Metric.mem_ball, dist_eq_norm] using hy
    have hyx_le : ‖y - x‖ ≤ 3 * r := by
      calc
        ‖y - x‖ = ‖(y - z) - (x - z)‖ := by congr 1; abel
        _ ≤ ‖y - z‖ + ‖x - z‖ := norm_sub_le _ _
        _ ≤ r + r / 2 := add_le_add hy_lt.le hxz_lt.le
        _ ≤ 3 * r := by linarith
    have habs : |r ^ 2 - ‖y - x‖ ^ 2| ≤ (3 * r) ^ 2 := by
      rw [abs_le]
      have h1 : ‖y - x‖ ^ 2 ≤ (3 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyx_le 2
      constructor <;> nlinarith [sq_nonneg r, sq_nonneg ‖y - x‖]
    rw [Real.norm_of_nonneg (sq_nonneg _), show (r ^ 2 - ‖y - x‖ ^ 2) ^ 2 =
        |r ^ 2 - ‖y - x‖ ^ 2| ^ 2 from (sq_abs _).symm]
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
  have hgx_int_Bx : IntegrableOn gx Bx μ :=
    integrableOn_of_continuous_bounded hBx_meas hBx_fin hgx_cont hgx_bdd_Bx
  have hgx_int_Bz : IntegrableOn gx Bz μ :=
    integrableOn_of_continuous_bounded hBz_meas hBz_fin hgx_cont hgx_bdd_Bz
  have hgz_int_Bz : IntegrableOn gz Bz μ := by
    refine integrableOn_of_continuous_bounded hBz_meas hBz_fin hgz_cont (C := r ^ 4) fun y hy ↦ ?_
    have hy_lt : ‖y - z‖ < r := by simpa [Bz, Metric.mem_ball, dist_eq_norm] using hy
    have hnn : 0 ≤ r ^ 2 - ‖y - z‖ ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hy_lt.le 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ hnn (sub_le_self _ (sq_nonneg _)) 2).trans_eq (by ring)
  have hsdiff_eq :
      ∫ y in Bx, gx y ∂μ - ∫ y in Bz, gx y ∂μ =
        ∫ y in Bx \ Bz, gx y ∂μ - ∫ y in Bz \ Bx, gx y ∂μ := by
    have h1 := integral_inter_add_sdiff hBz_meas hgx_int_Bx
    have h2 := integral_inter_add_sdiff hBx_meas hgx_int_Bz
    rw [Set.inter_comm Bz Bx] at h2
    linarith
  have heq_int : ∫ y in Bx, gx y ∂μ = ∫ y in Bz, gz y ∂μ :=
    integral_quartic_weight_eq hμ hx_supp hz hr0 hr1
  have hdiff_eq :
      ∫ y in Bz, (gx y - gz y) ∂μ =
        ∫ y in Bz \ Bx, gx y ∂μ - ∫ y in Bx \ Bz, gx y ∂μ := by
    rw [integral_sub hgx_int_Bz hgz_int_Bz]
    linarith
  let T₁ : E → ℝ := fun y ↦ 4 * (r ^ 2 - ‖y - z‖ ^ 2) * ⟪u, y - z⟫
  let T₂ : E → ℝ := fun y ↦ -2 * (r ^ 2 - ‖y - z‖ ^ 2) * ‖u‖ ^ 2
  let T₃ : E → ℝ := fun y ↦ 4 * ⟪u, y - z⟫ ^ 2
  let T₄ : E → ℝ := fun y ↦ -4 * ⟪u, y - z⟫ * ‖u‖ ^ 2 + ‖u‖ ^ 4
  have hexpand : ∀ y : E, gx y - gz y = T₁ y + T₂ y + T₃ y + T₄ y := by
    intro y
    have hyx : y - x = (y - z) - u := by simp only [u]; abel
    have hnorm : ‖(y - z) - u‖ ^ 2 = ‖y - z‖ ^ 2 - 2 * ⟪u, y - z⟫ + ‖u‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm (y - z) u]
    dsimp only [gx, gz, T₁, T₂, T₃, T₄]
    rw [hyx, hnorm]
    ring
  have hT₁_int : IntegrableOn T₁ Bz μ := by
    refine integrableOn_of_continuous_bounded hBz_meas hBz_fin (by fun_prop)
      (C := 4 * r ^ 2 * (‖u‖ * r)) fun y hy ↦ ?_
    have hy_lt : ‖y - z‖ < r := by simpa [Bz, Metric.mem_ball, dist_eq_norm] using hy
    have hcs : |⟪u, y - z⟫| ≤ ‖u‖ * r :=
      (abs_real_inner_le_norm u (y - z)).trans (mul_le_mul_of_nonneg_left hy_lt.le (norm_nonneg _))
    have hsq : |r ^ 2 - ‖y - z‖ ^ 2| ≤ r ^ 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hy_lt.le 2))]
      exact sub_le_self _ (sq_nonneg _)
    calc
      ‖T₁ y‖ = 4 * |r ^ 2 - ‖y - z‖ ^ 2| * |⟪u, y - z⟫| := by
        simp only [T₁, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ 4 * r ^ 2 * (‖u‖ * r) := by
        gcongr
  have hT₂_int : IntegrableOn T₂ Bz μ := by
    have heq : T₂ = fun y ↦ (-2 * ‖u‖ ^ 2) * (r ^ 2 - ‖y - z‖ ^ 2) := by ext y; simp only [T₂]; ring
    rw [heq]
    exact ((integrableOn_const hBz_fin).sub (integrableOn_norm_sq_ball hμ hz hr0 hr1)).const_mul _
  have hT₃_int : IntegrableOn T₃ Bz μ :=
    (integrableOn_sq_inner_ball hμ hz hr0 hr1 u).const_mul 4
  have hT₄_bd : ∀ y ∈ Bz, ‖T₄ y‖ ≤ 5 * r * ‖u‖ ^ 3 := by
    intro y hy
    have hy_lt : ‖y - z‖ < r := by simpa [Bz, Metric.mem_ball, dist_eq_norm] using hy
    have hcs : |⟪u, y - z⟫| ≤ ‖u‖ * r :=
      (abs_real_inner_le_norm u (y - z)).trans (mul_le_mul_of_nonneg_left hy_lt.le (norm_nonneg _))
    have hu_le : ‖u‖ ^ 4 ≤ r * ‖u‖ ^ 3 := by
      calc
        ‖u‖ ^ 4 = ‖u‖ * ‖u‖ ^ 3 := by ring
        _ ≤ r * ‖u‖ ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (norm_nonneg _) 3)
    rw [Real.norm_eq_abs]
    calc
      |-4 * ⟪u, y - z⟫ * ‖u‖ ^ 2 + ‖u‖ ^ 4|
        ≤ |-4 * ⟪u, y - z⟫ * ‖u‖ ^ 2| + |‖u‖ ^ 4| := abs_add_le _ _
      _ = 4 * |⟪u, y - z⟫| * ‖u‖ ^ 2 + ‖u‖ ^ 4 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_nonneg (sq_nonneg ‖u‖), abs_of_nonneg (pow_nonneg (norm_nonneg u) 4)]
      _ ≤ 4 * (‖u‖ * r) * ‖u‖ ^ 2 + r * ‖u‖ ^ 3 := by gcongr
      _ = 5 * r * ‖u‖ ^ 3 := by ring
  have hT₄_int : IntegrableOn T₄ Bz μ :=
    integrableOn_of_continuous_bounded hBz_meas hBz_fin (by fun_prop) hT₄_bd
  have hLHS_split :
      ∫ y in Bz, (gx y - gz y) ∂μ =
        ∫ y in Bz, T₁ y ∂μ + ∫ y in Bz, T₂ y ∂μ + ∫ y in Bz, T₃ y ∂μ + ∫ y in Bz, T₄ y ∂μ := by
    have hcongr : EqOn (fun y ↦ gx y - gz y) (fun y ↦ T₁ y + T₂ y + T₃ y + T₄ y) Bz :=
      fun y _ ↦ hexpand y
    rw [setIntegral_congr_fun hBz_meas hcongr,
      integral_add (f := fun y ↦ T₁ y + T₂ y + T₃ y) (g := T₄)
        ((hT₁_int.add hT₂_int).add hT₃_int) hT₄_int,
      integral_add (f := fun y ↦ T₁ y + T₂ y) (g := T₃) (hT₁_int.add hT₂_int) hT₃_int,
      integral_add (f := T₁) (g := T₂) hT₁_int hT₂_int]
  let M_scale : ℝ := 4 * ballVolume k * r ^ (k + 2) / ((k : ℝ) + 2)
  have hM_pos : 0 < M_scale := by
    have := (ballVolume_pos k)
    positivity
  have hI₁ : ∫ y in Bz, T₁ y ∂μ = M_scale * ⟪(2 : ℝ) • bVec k μ z r, u⟫ := by
    have heq : T₁ = fun y ↦ 4 * ((r ^ 2 - ‖y - z‖ ^ 2) * ⟪u, y - z⟫) := by
      ext y; simp only [T₁]; ring
    rw [heq, integral_const_mul, ← inner_bVecTilde_eq hμ hz hr0 hr1 u,
      bVecTilde_eq_smul_bVec k μ z hr0.ne', real_inner_smul_right, real_inner_smul_left,
      real_inner_comm u (bVec k μ z r)]
    dsimp only [M_scale]
    ring
  have hI₂ : ∫ y in Bz, T₂ y ∂μ = M_scale * (-‖u‖ ^ 2) := by
    have heq : T₂ = fun y ↦ (-2 * ‖u‖ ^ 2) * (r ^ 2 - ‖y - z‖ ^ 2) := by
      ext y; simp only [T₂]; ring
    rw [heq, integral_const_mul,
      integral_sub (integrableOn_const hBz_fin) (integrableOn_norm_sq_ball hμ hz hr0 hr1),
      setIntegral_const, smul_eq_mul, measureReal_ball_eq hμ hz hr0 hr1,
      uniform_integral_norm_sq hμ hz hr0 hr1]
    dsimp only [M_scale]
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hk2]
    ring
  have hI₃ : ∫ y in Bz, T₃ y ∂μ = M_scale * qForm k μ z r u := by
    have heq : T₃ = fun y ↦ 4 * ⟪u, y - z⟫ ^ 2 := by ext y; simp only [T₃]
    rw [heq, integral_const_mul, ← qFormTilde_apply, qFormTilde_eq_mul_qForm k μ z hr0.ne' u]
    dsimp only [M_scale]
    ring
  have hmain_eq :
      M_scale * (⟪(2 : ℝ) • bVec k μ z r, u⟫ + qForm k μ z r u - ‖u‖ ^ 2) =
        ∫ y in Bz \ Bx, gx y ∂μ - ∫ y in Bx \ Bz, gx y ∂μ - ∫ y in Bz, T₄ y ∂μ := by
    linarith
  have hB₁ : |∫ y in Bz \ Bx, gx y ∂μ| ≤
      9 * (k : ℝ) * ballVolume k * r ^ (k + 1) * ‖u‖ ^ 3 := by
    have hbd : ∀ y ∈ Bz \ Bx, ‖gx y‖ ≤ 9 * r ^ 2 * ‖u‖ ^ 2 := by
      rintro y ⟨hyz, hyx⟩
      simp only [Bz, Bx, Metric.mem_ball, dist_eq_norm, not_lt] at hyz hyx
      have hyx_lt : ‖y - x‖ < r + ‖u‖ := by
        calc
          ‖y - x‖ = ‖(y - z) - u‖ := by simp only [u]; congr 1; abel
          _ ≤ ‖y - z‖ + ‖u‖ := norm_sub_le _ _
          _ < r + ‖u‖ := by linarith
      have habs : |r ^ 2 - ‖y - x‖ ^ 2| ≤ 3 * r * ‖u‖ := by
        have hdiff_le : ‖y - x‖ - r ≤ ‖u‖ := by linarith
        have hsum_le : ‖y - x‖ + r ≤ 3 * r := by linarith
        have hprod : (‖y - x‖ - r) * (‖y - x‖ + r) ≤ ‖u‖ * (3 * r) :=
          mul_le_mul hdiff_le hsum_le (by positivity) (norm_nonneg _)
        rw [abs_of_nonpos (by nlinarith [hyx, hr0.le])]
        linarith
      rw [Real.norm_of_nonneg (sq_nonneg _), show (r ^ 2 - ‖y - x‖ ^ 2) ^ 2 =
          |r ^ 2 - ‖y - x‖ ^ 2| ^ 2 from (sq_abs _).symm]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
    have hint_bound := norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono sdiff_subset) (measure_ball_lt_top hμ hz hr0 hr1)) hbd
    rw [Real.norm_eq_abs] at hint_bound
    have hmeas_bound := measureReal_ball_sdiff_ball_le hμ hz hr0 hr1 (d := x)
      (by simpa [norm_sub_rev] using hxz_lt)
    rw [norm_sub_rev] at hmeas_bound
    have hmul : (9 * r ^ 2 * ‖u‖ ^ 2) * μ.real (Bz \ Bx) ≤
        (9 * r ^ 2 * ‖u‖ ^ 2) * ((k : ℝ) * ballVolume k * r ^ (k - 1) * ‖u‖) :=
      mul_le_mul_of_nonneg_left hmeas_bound (by positivity)
    refine hint_bound.trans (hmul.trans_eq ?_)
    cases k with
    | zero => simp
    | succ m => push_cast; ring
  have hB₂ : |∫ y in Bx \ Bz, gx y ∂μ| ≤
      4 * (k : ℝ) * ballVolume k * r ^ (k + 1) * ‖u‖ ^ 3 := by
    have hbd : ∀ y ∈ Bx \ Bz, ‖gx y‖ ≤ 4 * r ^ 2 * ‖u‖ ^ 2 := by
      rintro y ⟨hyx, hyz⟩
      simp only [Bz, Bx, Metric.mem_ball, dist_eq_norm, not_lt] at hyx hyz
      have hyx_ge : r - ‖u‖ ≤ ‖y - x‖ := by
        have htri : ‖y - z‖ ≤ ‖y - x‖ + ‖u‖ := by
          calc
            ‖y - z‖ = ‖(y - x) + u‖ := by simp only [u]; congr 1; abel
            _ ≤ ‖y - x‖ + ‖u‖ := norm_add_le _ _
        linarith
      have hnn : 0 ≤ r ^ 2 - ‖y - x‖ ^ 2 :=
        sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hyx.le 2)
      have hle : r ^ 2 - ‖y - x‖ ^ 2 ≤ 2 * r * ‖u‖ := by
        have hprod := mul_le_mul (show r - ‖y - x‖ ≤ ‖u‖ by linarith)
          (show r + ‖y - x‖ ≤ 2 * r by linarith) (by positivity) (norm_nonneg _)
        linarith
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ hnn hle 2).trans_eq (by ring)
    have hint_bound := norm_setIntegral_le_of_norm_le_const
      (lt_of_le_of_lt (measure_mono sdiff_subset) (measure_ball_lt_top hμ hx_supp hr0 hr1)) hbd
    rw [Real.norm_eq_abs] at hint_bound
    have hmeas_bound := measureReal_ball_sdiff_ball_le hμ hx_supp hr0 hr1 (d := z) hxz_lt
    have hmul : (4 * r ^ 2 * ‖u‖ ^ 2) * μ.real (Bx \ Bz) ≤
        (4 * r ^ 2 * ‖u‖ ^ 2) * ((k : ℝ) * ballVolume k * r ^ (k - 1) * ‖u‖) :=
      mul_le_mul_of_nonneg_left hmeas_bound (by positivity)
    refine hint_bound.trans (hmul.trans_eq ?_)
    cases k with
    | zero => simp
    | succ m => push_cast; ring
  have hB₃ : |∫ y in Bz, T₄ y ∂μ| ≤ 5 * ballVolume k * r ^ (k + 1) * ‖u‖ ^ 3 := by
    have hint_bound := norm_setIntegral_le_of_norm_le_const
      (measure_ball_lt_top hμ hz hr0 hr1) hT₄_bd
    rw [Real.norm_eq_abs, measureReal_ball_eq hμ hz hr0 hr1] at hint_bound
    exact hint_bound.trans_eq (by ring)
  have htot :
      M_scale * |⟪(2 : ℝ) • bVec k μ z r, u⟫ + qForm k μ z r u - ‖u‖ ^ 2| ≤
        (13 * (k : ℝ) + 5) * ballVolume k * r ^ (k + 1) * ‖u‖ ^ 3 := by
    have hmul_abs :
        M_scale * |⟪(2 : ℝ) • bVec k μ z r, u⟫ + qForm k μ z r u - ‖u‖ ^ 2| =
          |M_scale * (⟪(2 : ℝ) • bVec k μ z r, u⟫ + qForm k μ z r u - ‖u‖ ^ 2)| := by
      rw [abs_mul, abs_of_pos hM_pos]
    rw [hmul_abs, hmain_eq]
    calc
      |∫ y in Bz \ Bx, gx y ∂μ - ∫ y in Bx \ Bz, gx y ∂μ - ∫ y in Bz, T₄ y ∂μ|
        ≤ |∫ y in Bz \ Bx, gx y ∂μ - ∫ y in Bx \ Bz, gx y ∂μ| + |∫ y in Bz, T₄ y ∂μ| :=
          abs_sub _ _
      _ ≤ |∫ y in Bz \ Bx, gx y ∂μ| + |∫ y in Bx \ Bz, gx y ∂μ| + |∫ y in Bz, T₄ y ∂μ| := by
          linarith [abs_sub (∫ y in Bz \ Bx, gx y ∂μ) (∫ y in Bx \ Bz, gx y ∂μ)]
      _ ≤ 9 * (k : ℝ) * ballVolume k * r ^ (k + 1) * ‖u‖ ^ 3 +
            4 * (k : ℝ) * ballVolume k * r ^ (k + 1) * ‖u‖ ^ 3 +
            5 * ballVolume k * r ^ (k + 1) * ‖u‖ ^ 3 := by linarith
      _ = (13 * (k : ℝ) + 5) * ballVolume k * r ^ (k + 1) * ‖u‖ ^ 3 := by ring
  have hdiv := (le_div_iff₀' hM_pos).mpr htot
  refine hdiv.trans_eq ?_
  dsimp only [M_scale]
  have hw : ballVolume k ≠ 0 := ballVolume_ne_zero k
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hrk : r ^ k ≠ 0 := (pow_pos hr0 k).ne'
  have hrne : r ≠ 0 := hr0.ne'
  rw [pow_succ r (k + 1), pow_succ r k]
  field_simp [hw, hk2, hrk, hrne]
  ring

/-- DKT01 (10.3) / PTT09 (2.12) inequality `(inequality b Q and modulus)`:
for any locally `k`-uniform measure `μ`, there exists `C > 0` such that for all `z ∈ μ.support`,
`0 < r < 1/2`, and `x ∈ μ.support ∩ Metric.ball z (r / 2)`,
$\left|\langle 2 b_{z, r}, x - z \rangle + Q_{z, r}(x - z) - \|x - z\|^2\right| \le
C \frac{\|x - z\|^3}{r}$. -/
theorem inequality_bVec_qForm_modulus {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ) :
    ∃ C > 0, ∀ {z : E}, z ∈ μ.support → ∀ {r : ℝ}, 0 < r → r < 1 / 2 →
      ∀ {x : E}, x ∈ μ.support ∩ Metric.ball z (r / 2) →
        |⟪(2 : ℝ) • bVec k μ z r, x - z⟫ + qForm k μ z r (x - z) - ‖x - z‖ ^ 2| ≤
          C * (‖x - z‖ ^ 3 / r) := by
  refine ⟨((k + 2 : ℝ) * (13 * k + 5) / 4), by positivity, fun {z} hz {r} hr0 hr1 {x} hx ↦ ?_⟩
  exact inequality_bVec_qForm_modulus_explicit hμ hz hr0 (by linarith) hx

/-- Quadratic bound on `⟪2 • bVec k μ z r, x - z⟫` for `x ∈ μ.support ∩ Metric.ball z (r / 2)`
and `0 < r < 1/2`. -/
theorem abs_inner_two_smul_bVec_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformMeasure k μ)
    {z : E} (hz : z ∈ μ.support) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    ∃ C' > 0, ∀ {x : E}, x ∈ μ.support ∩ Metric.ball z (r / 2) →
      |⟪(2 : ℝ) • bVec k μ z r, x - z⟫| ≤ C' * ‖x - z‖ ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := inequality_bVec_qForm_modulus hμ
  refine ⟨C / 2 + (k : ℝ) + 1, by positivity, fun {x} hx ↦ ?_⟩
  have hdk := hC hz hr0 hr1 hx
  have hxz_lt : ‖x - z‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx.2
  have hQ_nn : 0 ≤ qForm k μ z r (x - z) := qForm_nonneg k μ z hr0 (x - z)
  have hQ_le : qForm k μ z r (x - z) ≤ (k : ℝ) * ‖x - z‖ ^ 2 :=
    qForm_le hμ hz hr0 (by linarith) (x - z)
  have hC_bound : C * (‖x - z‖ ^ 3 / r) ≤ (C / 2) * ‖x - z‖ ^ 2 := by
    have hdiv : ‖x - z‖ / r ≤ 1 / 2 := (div_le_iff₀ hr0).mpr (by linarith)
    calc
      C * (‖x - z‖ ^ 3 / r) = C * (‖x - z‖ / r) * ‖x - z‖ ^ 2 := by ring
      _ ≤ C * (1 / 2) * ‖x - z‖ ^ 2 := by
        gcongr
      _ = (C / 2) * ‖x - z‖ ^ 2 := by ring
  calc
    |⟪(2 : ℝ) • bVec k μ z r, x - z⟫|
      = |(⟪(2 : ℝ) • bVec k μ z r, x - z⟫ + qForm k μ z r (x - z) - ‖x - z‖ ^ 2) -
          (qForm k μ z r (x - z) - ‖x - z‖ ^ 2)| := by ring_nf
    _ ≤ |⟪(2 : ℝ) • bVec k μ z r, x - z⟫ + qForm k μ z r (x - z) - ‖x - z‖ ^ 2| +
          |qForm k μ z r (x - z) - ‖x - z‖ ^ 2| := abs_sub _ _
    _ ≤ C * (‖x - z‖ ^ 3 / r) + (|qForm k μ z r (x - z)| + |‖x - z‖ ^ 2|) := by
        linarith [abs_sub (qForm k μ z r (x - z)) (‖x - z‖ ^ 2)]
    _ ≤ (C / 2) * ‖x - z‖ ^ 2 + ((k : ℝ) * ‖x - z‖ ^ 2 + ‖x - z‖ ^ 2) := by
        rw [abs_of_nonneg hQ_nn, abs_of_nonneg (sq_nonneg _)]
        linarith
    _ = (C / 2 + (k : ℝ) + 1) * ‖x - z‖ ^ 2 := by ring

end DKTInequality

section TangentOrthogonality

/-- Tangential projection `splitFirst hkm (bVec k μ 0 r)` vanishes whenever `0 ∈ μ.support`,
`0 < r < 1/2`, and `μ.support` agrees near `0` with the graph of `φ` satisfying `φ 0 = 0`,
`DifferentiableAt ℝ φ 0`, and `fderiv ℝ φ 0 = 0`. -/
theorem splitFirst_bVec_eq_zero_of_localGraph {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hφ0 : φ 0 = 0) (hφ_diff : DifferentiableAt ℝ φ 0) (hφ_deriv : fderiv ℝ φ 0 = 0)
    (hgraph : μ.support ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀ =
      Set.range (graphImmersionCodim hkm φ) ∩
        Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀) :
    splitFirst hkm (bVec k μ 0 r) = 0 := by
  obtain ⟨C', hC'_pos, hC'⟩ := abs_inner_two_smul_bVec_le hμ hz hr0 hr1
  have hinner_zero : ∀ x' : EuclideanSpace ℝ (Fin k),
      ⟪bVec k μ 0 r, ambientPair hkm (x', 0)⟫ = 0 := by
    intro x'
    by_contra hne
    have habs_pos : 0 < |⟪bVec k μ 0 r, ambientPair hkm (x', 0)⟫| := abs_pos.mpr hne
    let ε : ℝ := |⟪bVec k μ 0 r, ambientPair hkm (x', 0)⟫| / 2
    let B : ℝ := ‖bVec k μ 0 r‖ + 1
    let M : ℝ := C' * ‖x'‖ ^ 2 + 1
    have hε : 0 < ε := by positivity
    have hB : 0 < B := by positivity
    have hM : 0 < M := by positivity
    have hx'1 : (‖x'‖ + 1 : ℝ) ≠ 0 := by positivity
    let η : ℝ := min (1 / 2 : ℝ) (ε / (2 * B * (‖x'‖ + 1)))
    have hη : 0 < η := by positivity
    have hlittle : φ =o[𝓝 0] (fun u : EuclideanSpace ℝ (Fin k) ↦ u) := by
      have h0 := hasFDerivAt_iff_isLittleO_nhds_zero.mp (hφ_deriv ▸ hφ_diff.hasFDerivAt)
      exact h0.congr_left fun u ↦ by simp [hφ0]
    have hev : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin k)), ‖φ u‖ ≤ η * ‖u‖ :=
      Asymptotics.isLittleO_iff.mp hlittle hη
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp hev
    have hmin_pos : 0 < min r₀ (r / 2) := lt_min hr₀ (by linarith)
    let t : ℝ := min (min (δ / (2 * (‖x'‖ + 1))) (min r₀ (r / 2) / (2 * (‖x'‖ + 1))))
      (ε / (2 * M))
    have ht0 : 0 < t := by positivity
    have htx'_norm : ‖t • x'‖ = t * ‖x'‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
    have htx'_lt_δ : ‖t • x'‖ < δ := by
      rw [htx'_norm]
      have ht_le : t ≤ δ / (2 * (‖x'‖ + 1)) := (min_le_left _ _).trans (min_le_left _ _)
      have h1 : t * ‖x'‖ ≤ (δ / (2 * (‖x'‖ + 1))) * (‖x'‖ + 1) :=
        mul_le_mul ht_le (by linarith) (norm_nonneg _) (by positivity)
      have h2 : (δ / (2 * (‖x'‖ + 1))) * (‖x'‖ + 1) = δ / 2 := by field_simp [hx'1]
      linarith
    have hφ_bound : ‖φ (t • x')‖ ≤ η * ‖t • x'‖ := by
      have hmem : t • x' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k)) δ := by
        simpa [Metric.mem_ball, dist_zero_right] using htx'_lt_δ
      exact hδ hmem
    have hφ_le_tx' : ‖φ (t • x')‖ ≤ ‖t • x'‖ :=
      hφ_bound.trans (mul_le_of_le_one_left (norm_nonneg _) ((min_le_left _ _).trans (by norm_num)))
    have hφ_le_eps : ‖φ (t • x')‖ ≤ t * (ε / (2 * B)) := by
      have hη_le : η ≤ ε / (2 * B * (‖x'‖ + 1)) := min_le_right _ _
      calc
        ‖φ (t • x')‖ ≤ (ε / (2 * B * (‖x'‖ + 1))) * (t * ‖x'‖) := by
          rw [← htx'_norm]
          exact hφ_bound.trans (mul_le_mul_of_nonneg_right hη_le (norm_nonneg _))
        _ ≤ (ε / (2 * B * (‖x'‖ + 1))) * (t * (‖x'‖ + 1)) := by gcongr; linarith
        _ = t * (ε / (2 * B)) := by field_simp [hx'1]
    let x : EuclideanSpace ℝ (Fin (n + 1)) := graphImmersionCodim hkm φ (t • x')
    have hx_norm_sq : ‖x‖ ^ 2 ≤ 2 * (t * ‖x'‖) ^ 2 := by
      dsimp only [x]
      rw [graphImmersionCodim_apply, norm_sq_ambientPair]
      have hsq : ‖φ (t • x')‖ ^ 2 ≤ ‖t • x'‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hφ_le_tx' 2
      rw [htx'_norm] at hsq ⊢
      linarith
    have hx_norm_lt : ‖x‖ < min r₀ (r / 2) := by
      have ht_le : t ≤ min r₀ (r / 2) / (2 * (‖x'‖ + 1)) :=
        (min_le_left _ _).trans (min_le_right _ _)
      have htx : t * ‖x'‖ ≤ min r₀ (r / 2) / 2 := by
        calc
          t * ‖x'‖ ≤ (min r₀ (r / 2) / (2 * (‖x'‖ + 1))) * (‖x'‖ + 1) :=
            mul_le_mul ht_le (by linarith) (norm_nonneg _) (by positivity)
          _ = min r₀ (r / 2) / 2 := by field_simp [hx'1]
      have hsq_lt : ‖x‖ ^ 2 < (min r₀ (r / 2)) ^ 2 := by
        have hpos_sq : 0 < (min r₀ (r / 2)) ^ 2 := sq_pos_of_pos hmin_pos
        calc
          ‖x‖ ^ 2 ≤ 2 * (t * ‖x'‖) ^ 2 := hx_norm_sq
          _ ≤ 2 * (min r₀ (r / 2) / 2) ^ 2 := by gcongr
          _ = (min r₀ (r / 2)) ^ 2 / 2 := by ring
          _ < (min r₀ (r / 2)) ^ 2 := by linarith
      exact lt_of_pow_lt_pow_left₀ 2 hmin_pos.le hsq_lt
    have hx_ball_r0 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀ := by
      simpa [Metric.mem_ball, dist_zero_right] using hx_norm_lt.trans_le (min_le_left _ _)
    have hx_ball_r2 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (r / 2) := by
      simpa [Metric.mem_ball, dist_zero_right] using hx_norm_lt.trans_le (min_le_right _ _)
    have hx_supp : x ∈ μ.support := by
      have hx_in : x ∈ Set.range (graphImmersionCodim hkm φ) ∩
          Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r₀ := ⟨⟨t • x', rfl⟩, hx_ball_r0⟩
      rw [← hgraph] at hx_in
      exact hx_in.1
    have hbd := hC' ⟨hx_supp, hx_ball_r2⟩
    rw [sub_zero] at hbd
    have hx_decomp : x = t • ambientPair hkm (x', 0) + ambientPair hkm (0, φ (t • x')) := by
      dsimp only [x]
      rw [graphImmersionCodim_apply, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk,
        smul_zero, zero_add, add_zero]
    have hsplit_inner :
        ⟪(2 : ℝ) • bVec k μ 0 r, x⟫ =
          (2 * t) * ⟪bVec k μ 0 r, ambientPair hkm (x', 0)⟫ +
            2 * ⟪bVec k μ 0 r, ambientPair hkm (0, φ (t • x'))⟫ := by
      rw [hx_decomp, real_inner_smul_left, inner_add_right, real_inner_smul_right]
      ring
    have hperp_norm : ‖ambientPair hkm (0, φ (t • x'))‖ = ‖φ (t • x')‖ := by
      have hsq : ‖ambientPair hkm (0, φ (t • x'))‖ ^ 2 = ‖φ (t • x')‖ ^ 2 := by
        rw [norm_sq_ambientPair, norm_zero, zero_pow two_ne_zero, zero_add]
      exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
        (le_of_sq_le_sq hsq.ge (norm_nonneg _))
    have hrem : |2 * ⟪bVec k μ 0 r, ambientPair hkm (0, φ (t • x'))⟫| ≤
        2 * ‖bVec k μ 0 r‖ * ‖φ (t • x')‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        2 * |⟪bVec k μ 0 r, ambientPair hkm (0, φ (t • x'))⟫|
          ≤ 2 * (‖bVec k μ 0 r‖ * ‖ambientPair hkm (0, φ (t • x'))‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ = 2 * ‖bVec k μ 0 r‖ * ‖φ (t • x')‖ := by rw [hperp_norm, mul_assoc]
    have hlin : (2 * t) * |⟪bVec k μ 0 r, ambientPair hkm (x', 0)⟫| ≤
        C' * ‖x‖ ^ 2 + 2 * ‖bVec k μ 0 r‖ * ‖φ (t • x')‖ := by
      rw [← abs_of_pos (show (0 : ℝ) < 2 * t by positivity), ← abs_mul]
      have h2 : (2 * t) * ⟪bVec k μ 0 r, ambientPair hkm (x', 0)⟫ =
          ⟪(2 : ℝ) • bVec k μ 0 r, x⟫ - 2 * ⟪bVec k μ 0 r, ambientPair hkm (0, φ (t • x'))⟫ := by
        linarith [hsplit_inner]
      rw [h2]
      exact (abs_sub _ _).trans (add_le_add hbd hrem)
    have hdiv_t : |⟪bVec k μ 0 r, ambientPair hkm (x', 0)⟫| ≤ ε := by
      have ht_le_M : t ≤ ε / (2 * M) := min_le_right _ _
      have h1 : C' * ‖x‖ ^ 2 ≤ (2 * t) * (ε / 2) := by
        calc
          C' * ‖x‖ ^ 2 ≤ C' * (2 * (t * ‖x'‖) ^ 2) :=
            mul_le_mul_of_nonneg_left hx_norm_sq hC'_pos.le
          _ = (2 * t) * (C' * ‖x'‖ ^ 2 * t) := by ring
          _ ≤ (2 * t) * (M * (ε / (2 * M))) := by gcongr; linarith
          _ = (2 * t) * (ε / 2) := by have hne := hM.ne'; field_simp [hne]
      have h2 : 2 * ‖bVec k μ 0 r‖ * ‖φ (t • x')‖ ≤ (2 * t) * (ε / 2) := by
        calc
          2 * ‖bVec k μ 0 r‖ * ‖φ (t • x')‖ ≤ 2 * B * (t * (ε / (2 * B))) := by
            gcongr; linarith
          _ = (2 * t) * (ε / 2) := by have hne := hB.ne'; field_simp [hne]
      exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < 2 * t)
    dsimp only [ε] at hdiv_t
    linarith
  have hnorm_zero : ‖splitFirst hkm (bVec k μ 0 r)‖ ^ 2 = 0 := by
    have hsp := hinner_zero (splitFirst hkm (bVec k μ 0 r))
    rw [inner_eq_split hkm (bVec k μ 0 r) _, splitFirst_ambientPair, splitSecond_ambientPair,
      inner_zero_right, add_zero, real_inner_self_eq_norm_sq] at hsp
    exact hsp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero)

/-- Tangential projection `splitFirst hkm (bVec k μ 0 r)` vanishes under
`IsLocallyC2GraphAt hkm μ.support r₀ φ`. -/
theorem splitFirst_bVec_eq_zero {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ) :
    splitFirst hkm (bVec k μ 0 r) = 0 := by
  rw [isLocallyC2GraphAt_iff] at hgraph
  rcases hgraph with ⟨hr₀, hc2, hφ0, hfderiv, hset⟩
  exact splitFirst_bVec_eq_zero_of_localGraph hkm hμ hz hr₀ hr0 hr1 hφ0
    (hc2.differentiable (by decide)).differentiableAt hfderiv hset

/-- Tangential projection `splitFirst hkm (bVecTilde μ 0 r)` vanishes under
`IsLocallyC2GraphAt hkm μ.support r₀ φ`. -/
theorem splitFirst_bVecTilde_eq_zero {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ) :
    splitFirst hkm (bVecTilde μ 0 r) = 0 := by
  rw [bVecTilde_eq_smul_bVec k μ 0 hr0.ne', map_smul,
    splitFirst_bVec_eq_zero hkm hμ hz hr0 hr1 hgraph, smul_zero]

/-- Coordinate form of `(statement orthogonal)`: the first `k` coordinates of `bVec k μ 0 r`
vanish under `IsLocallyC2GraphAt hkm μ.support r₀ φ`. -/
theorem bVec_apply_inl_eq_zero {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ) (i : Fin k) :
    bVec k μ 0 r (finSumEquivOfEq hkm (Sum.inl i)) = 0 := by
  rw [← splitFirst_apply hkm, splitFirst_bVec_eq_zero hkm hμ hz hr0 hr1 hgraph]
  rfl

/-- Tangent orthogonality `(statement orthogonal)`: under `IsLocallyC2GraphAt hkm μ.support r₀ φ`,
`bVec k μ 0 r` lies in the orthogonal complement `(horizontalSubplane hkm).directionᗮ`. -/
theorem bVec_mem_orthogonal_tangent {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ) :
    bVec k μ 0 r ∈ (horizontalSubplane hkm).directionᗮ := by
  rw [Submodule.mem_orthogonal']
  intro e he
  have he_mem : e ∈ horizontalSubplane hkm := by
    have hmem0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ horizontalSubplane hkm := by simp
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction he hmem0
  rw [mem_horizontalSubplane_iff] at he_mem
  rw [inner_eq_split hkm, splitFirst_bVec_eq_zero hkm hμ hz hr0 hr1 hgraph, he_mem,
    inner_zero_left, inner_zero_right, add_zero]

/-- Tangent inner-product vanishing `(statement orthogonal)`: for every
`e ∈ (horizontalSubplane hkm).direction`, `⟪bVec k μ 0 r, e⟫ = 0`. -/
theorem inner_bVec_eq_zero_of_mem_direction {k m n : ℕ} (hkm : k + m = n + 1)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : IsLocallyUniformMeasure k μ)
    (hz : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ μ.support)
    {r₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin m)}
    (hgraph : IsLocallyC2GraphAt hkm μ.support r₀ φ)
    {e : EuclideanSpace ℝ (Fin (n + 1))} (he : e ∈ (horizontalSubplane hkm).direction) :
    ⟪bVec k μ 0 r, e⟫ = 0 :=
  (Submodule.mem_orthogonal' _ _).mp (bVec_mem_orthogonal_tangent hkm hμ hz hr0 hr1 hgraph) e he

end TangentOrthogonality

end Papers.arxiv_2501_13869

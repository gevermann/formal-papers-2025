module

/- Source paper attribution (adapted work):
Patrick Maheux and Vittoria Pierfelice,
"Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the
Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space", arXiv:2506.19582 (v1),
https://arxiv.org/abs/2506.19582 (DOI: https://doi.org/10.1016/j.na.2025.114035).
Copyright (c) 2025–2026 Patrick Maheux and Vittoria Pierfelice.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import PaperLib.Analysis.ParabolicCauchyRegularity.ClassicalMomentEvolution
public import Papers.arxiv_2506_19582.Corollaries
public import Papers.arxiv_2506_19582.LocalExistence

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Smooth Non-Vacuous Classical Solutions, Small-Variance Constructions, and Witnesses

Constructs explicit smooth compactly supported radial initial data on `ℝ²` with prescribed total
mass `M > 0`, variance `v > 0`, and center of mass `b₀ ∈ ℝ²` via `TauCeti.PDE.radialCutoff`, and
pairs them with local-in-time existence (`exists_local_isPKSSolution`, `pksMaximalTime_pos`) to
establish joint non-vacuity of Theorem 2.1, Remarks 2.5, 2.7, and 2.10, Corollary 3.2 (`classE`)
with nonzero center of mass, and Corollaries 3.4–3.6 on genuine classical PKS solutions, as well as
the literal ball-indicator Remark 2.10 datum, uniform small-variance blow-up time decay, and the
fixed-variance divergence of `K` and `L`, under standard Lean axioms.

## Main declarations

* `smoothEvenBump`, `smoothBumpDatum`: explicit smooth compactly supported nonnegative densities on
  `ℝ²` with prescribed mass, variance, and center of mass (`smoothBumpDatum_mem_classE`).
* `remark_ball_indicator_blowup_data`: literal Remark 2.10 ball indicator `c • 1_{B_ε}` with
  prescribed mass `M > 8π`, center of mass `0`, and `V₂(n₀) < γ*(α, M)`.
* `remark_small_variance_and_blowup_data`: Remarks 2.7 and 2.10 for smooth compactly supported data.
* `tendsto_tStarAlpha_small_variance`: uniform small-variance `T*_α → 0` and finite-time blow-up
  estimate (Remark 2.7).
* `tendsto_tStarAlpha_zero_right_of_barycenter_zero`, `remark_tStarKS_zero_limit_counterexample`:
  Remark 2.5 `α → 0⁺` limit for `T*_α` when `B₀ = 0` and centered datum witness showing
  `T*_{ks} = 4 T*_m ≠ T*_m`.
* `remark_kBound_lBound_unbounded_fixed_variance`: post-Corollary 3.5 divergence of `K` and `L` as
  `M → (8π e^{√(2α v)})⁺` at fixed variance `v`.
* `theorem_pks_blowup_nonvacuous`: joint non-vacuity of Theorem 2.1 on a genuine classical PKS
  solution with `0 < pksMaximalTime α n₀ ≤ ENNReal.ofReal (tStarAlpha α n₀) < ⊤`.
* `corollary_blowcreation_nonvacuous`: joint non-vacuity of Corollary 3.2 and strict Remark 2.4
  time-bound separation on genuine smooth solutions with nonzero center of mass.
* `corollary_explicit_thresholds_nonvacuous`: joint non-vacuity of Corollaries 3.4, 3.5, and 3.6
  on genuine smooth classical solutions.
* `remark_variance2D_probabilistic_moment_formula`: probabilistic normalized-density variance
  identities.

## Source correspondence

* `arXiv:2506.19582v1` (`Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`):
  - Theorem 2.1 (`\label{bupp}`), Remarks 2.5, 2.7 (`\label{lower}`), 2.10, and 2.13:
    `remark_ball_indicator_blowup_data`, `remark_small_variance_and_blowup_data`,
    `tendsto_tStarAlpha_small_variance`, `tendsto_tStarAlpha_zero_right_of_barycenter_zero`,
    `remark_tStarKS_zero_limit_counterexample`, `theorem_pks_blowup_nonvacuous`,
    `remark_variance2D_probabilistic_moment_formula`.
  - Section 3 (`\label{blowcreation}`, `\label{firstcoro}`, `\label{secondcoro}`,
    `\label{explicitbup}` and post-Corollary 3.5 remark): `corollary_blowcreation_nonvacuous`,
    `corollary_explicit_thresholds_nonvacuous`, `remark_kBound_lBound_unbounded_fixed_variance`.

## Formalization notes

* In Remark 2.5, `T*_{ks}` ((1.15), independent of `α`) equals `4 * T*_m` ((2.16));
  `remark_tStarKS_zero_limit_counterexample` exhibits a smooth centered supercritical-mass datum
  where `tStarKS = 4 * tStarM ≠ tStarM`, while `tendsto_tStarAlpha_zero_right_of_barycenter_zero`
  verifies `tStarAlpha → tStarM` for `B₀ = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19582

open Filter InnerProductSpace MeasureTheory Metric Real Set
open scoped ContDiff Topology

/-! ### Smooth compactly supported even bump and prescribed-moment data -/

/-- Even smooth compactly supported radial cutoff on `ℝ²` of radius parameter `R`:
`ζ_R(x) + ζ_R(-x)`. -/
def smoothEvenBump (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  PaperLib.Analysis.ParabolicCauchyRegularity.radialCutoff (d := 2) R x +
    PaperLib.Analysis.ParabolicCauchyRegularity.radialCutoff (d := 2) R (-x)

/-- Unfolds `smoothEvenBump`. -/
theorem smoothEvenBump_def (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    smoothEvenBump R x =
      PaperLib.Analysis.ParabolicCauchyRegularity.radialCutoff (d := 2) R x +
        PaperLib.Analysis.ParabolicCauchyRegularity.radialCutoff (d := 2) R (-x) := by
  rfl

/-- `smoothEvenBump R` is everywhere nonnegative. -/
theorem smoothEvenBump_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ smoothEvenBump R x :=
  add_nonneg
    (PaperLib.Analysis.ParabolicCauchyRegularity.radialCutoff_nonneg R x)
    (PaperLib.Analysis.ParabolicCauchyRegularity.radialCutoff_nonneg R (-x))

/-- `smoothEvenBump R` is even: `smoothEvenBump R (-x) = smoothEvenBump R x`. -/
@[simp]
theorem smoothEvenBump_neg (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    smoothEvenBump R (-x) = smoothEvenBump R x := by
  rw [smoothEvenBump_def, smoothEvenBump_def, neg_neg, add_comm]

/-- `smoothEvenBump R` is `C^∞` on `ℝ²`. -/
theorem contDiff_smoothEvenBump (R : ℝ) : ContDiff ℝ ∞ (smoothEvenBump R) :=
  (PaperLib.Analysis.ParabolicCauchyRegularity.contDiff_radialCutoff R).add
    ((PaperLib.Analysis.ParabolicCauchyRegularity.contDiff_radialCutoff R).comp
      contDiff_neg)

/-- `smoothEvenBump R` vanishes outside `‖x‖ < 2 R` for `R > 0`. -/
theorem smoothEvenBump_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : 2 * R ≤ ‖x‖) :
    smoothEvenBump R x = 0 := by
  rw [smoothEvenBump_def,
    PaperLib.Analysis.ParabolicCauchyRegularity.radialCutoff_eq_zero_of_le_norm hR hx,
    PaperLib.Analysis.ParabolicCauchyRegularity.radialCutoff_eq_zero_of_le_norm hR
      (by simpa only [norm_neg] using hx),
    add_zero]

/-- `smoothEvenBump R` has compact support on `ℝ²` for `R > 0`. -/
theorem hasCompactSupport_smoothEvenBump {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (smoothEvenBump R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hx (smoothEvenBump_eq_zero_of_le_norm hR hlt.le)

/-- `smoothEvenBump R` is integrable on `ℝ²` for `R > 0`. -/
theorem integrable_smoothEvenBump {R : ℝ} (hR : 0 < R) :
    Integrable (smoothEvenBump R) :=
  (contDiff_smoothEvenBump R).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_smoothEvenBump hR)

/-- The second moment integrand `x ↦ ‖x‖² smoothEvenBump R x` is integrable on `ℝ²` for
`R > 0`. -/
theorem integrable_secondMoment_smoothEvenBump {R : ℝ} (hR : 0 < R) :
    Integrable (fun x ↦ ‖x‖ ^ 2 * smoothEvenBump R x) :=
  ((continuous_norm.pow 2).mul
    (contDiff_smoothEvenBump R).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_smoothEvenBump hR).mul_left

/-- On `B(0, R)`, `smoothEvenBump R` equals `2`. -/
theorem smoothEvenBump_eq_two_of_norm_le {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ ≤ R) :
    smoothEvenBump R x = 2 := by
  rw [smoothEvenBump_def,
    PaperLib.Analysis.ParabolicCauchyRegularity.radialCutoff_eq_one_of_norm_le hR hx,
    PaperLib.Analysis.ParabolicCauchyRegularity.radialCutoff_eq_one_of_norm_le hR
      (by simpa only [norm_neg] using hx)]
  norm_num

/-- Total mass lower bound `2π R² ≤ M(smoothEvenBump R)` for `R > 0`. -/
theorem two_mul_pi_mul_sq_le_totalMass_smoothEvenBump {R : ℝ} (hR : 0 < R) :
    2 * π * R ^ 2 ≤ totalMass (smoothEvenBump R) := by
  have hind : Integrable
      ((2 : ℝ) • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
    (integrable_indicator_ball 0 R).smul 2
  have hle : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((2 : ℝ) • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) x ≤ smoothEvenBump R x := fun x ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
    · have hnx : ‖x‖ ≤ R := (by simpa only [Metric.mem_ball, dist_zero_right] using hx :
        ‖x‖ < R).le
      rw [indicator_of_mem hx, Pi.one_apply, mul_one, smoothEvenBump_eq_two_of_norm_le hR hnx]
    · rw [indicator_of_notMem hx, mul_zero]
      exact smoothEvenBump_nonneg R x
  have hm := integral_mono hind (integrable_smoothEvenBump hR) hle
  rw [← totalMass_def, ← totalMass_def, totalMass_smul_indicator_ball 0 hR 2] at hm
  exact hm

/-- Positive total mass of `smoothEvenBump R` for `R > 0`. -/
theorem totalMass_smoothEvenBump_pos {R : ℝ} (hR : 0 < R) :
    0 < totalMass (smoothEvenBump R) :=
  lt_of_lt_of_le (by positivity) (two_mul_pi_mul_sq_le_totalMass_smoothEvenBump hR)

/-- Center of mass of `smoothEvenBump R` vanishes for `R > 0`. -/
theorem barycenter_smoothEvenBump {R : ℝ} (hR : 0 < R) :
    barycenter (smoothEvenBump R) = 0 := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ smoothEvenBump R x • x) :=
    integrable_mul_id_of_secondMoment (smoothEvenBump_nonneg R)
      (integrable_smoothEvenBump hR) (integrable_secondMoment_smoothEvenBump hR)
  set J : EuclideanSpace ℝ (Fin 2) := ∫ x, smoothEvenBump R x • x
  have hJ : J = -J := by
    calc J = ∫ x, smoothEvenBump R (-x) • (-x) :=
          (integral_neg_eq_self (fun x ↦ smoothEvenBump R x • x) volume).symm
      _ = ∫ x, -(smoothEvenBump R x • x) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [smoothEvenBump_neg, smul_neg]
      _ = -J := integral_neg _
  have htwo : (2 : ℝ) • J = 0 := by
    rw [two_smul]
    nth_rw 2 [hJ]
    exact add_neg_cancel J
  have hJ0 : J = 0 := (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  rw [barycenter_def]
  change (totalMass (smoothEvenBump R))⁻¹ • J = 0
  rw [hJ0, smul_zero]

/-- Positive variance of `smoothEvenBump R` for `R > 0`. -/
theorem variance2D_smoothEvenBump_pos {R : ℝ} (hR : 0 < R) :
    0 < variance2D (smoothEvenBump R) :=
  variance2D_pos (smoothEvenBump_nonneg R) (integrable_smoothEvenBump hR)
    (integrable_secondMoment_smoothEvenBump hR) (totalMass_smoothEvenBump_pos hR)

/-- Upper bound `variance2D (smoothEvenBump R) ≤ 4 R²` for `R > 0`. -/
theorem variance2D_smoothEvenBump_le {R : ℝ} (hR : 0 < R) :
    variance2D (smoothEvenBump R) ≤ 4 * R ^ 2 := by
  have hM := totalMass_smoothEvenBump_pos hR
  have hdec := variance2D_eq_secondMoment_div_sub_norm_sq (smoothEvenBump_nonneg R)
    (integrable_smoothEvenBump hR) (integrable_secondMoment_smoothEvenBump hR) hM.ne'
  rw [barycenter_smoothEvenBump hR, norm_zero, zero_pow two_ne_zero, sub_zero] at hdec
  have hmom_le : secondMoment (smoothEvenBump R) ≤ (4 * R ^ 2) * totalMass (smoothEvenBump R) := by
    rw [secondMoment_def, totalMass_def, ← integral_const_mul]
    refine integral_mono (integrable_secondMoment_smoothEvenBump hR)
      ((integrable_smoothEvenBump hR).const_mul (4 * R ^ 2)) fun x ↦ ?_
    by_cases hx : 2 * R ≤ ‖x‖
    · rw [smoothEvenBump_eq_zero_of_le_norm hR hx, mul_zero, mul_zero]
    · push Not at hx
      have hsq : ‖x‖ ^ 2 ≤ 4 * R ^ 2 := by nlinarith [norm_nonneg x]
      exact mul_le_mul_of_nonneg_right hsq (smoothEvenBump_nonneg R x)
  rw [hdec]
  exact (div_le_iff₀ hM).mpr hmom_le

private lemma secondMoment_unitEvenBump_eq :
    secondMoment (smoothEvenBump 1) =
      variance2D (smoothEvenBump 1) * totalMass (smoothEvenBump 1) := by
  have hM := totalMass_smoothEvenBump_pos zero_lt_one
  have hdec := variance2D_eq_secondMoment_div_sub_norm_sq (smoothEvenBump_nonneg 1)
    (integrable_smoothEvenBump zero_lt_one) (integrable_secondMoment_smoothEvenBump zero_lt_one)
    hM.ne'
  rw [barycenter_smoothEvenBump zero_lt_one, norm_zero, zero_pow two_ne_zero, sub_zero] at hdec
  exact (div_eq_iff hM.ne').mp hdec.symm

/-- Smooth compactly supported nonnegative density on `ℝ²` normalized to have total mass `M`,
variance `v`, and center of mass `b₀`. -/
def smoothBumpDatum (M v : ℝ) (b₀ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let s : ℝ := √(v / variance2D (smoothEvenBump 1))
  let c : ℝ := M / (s ^ 2 * totalMass (smoothEvenBump 1))
  c * smoothEvenBump 1 (s⁻¹ • (x - b₀))

/-- Unfolds `smoothBumpDatum`. -/
theorem smoothBumpDatum_def (M v : ℝ) (b₀ x : EuclideanSpace ℝ (Fin 2)) :
    smoothBumpDatum M v b₀ x =
      (M / ((√(v / variance2D (smoothEvenBump 1))) ^ 2 * totalMass (smoothEvenBump 1))) *
        smoothEvenBump 1 ((√(v / variance2D (smoothEvenBump 1)))⁻¹ • (x - b₀)) := by
  rfl

/-- `smoothBumpDatum M v b₀` is everywhere nonnegative for `M ≥ 0`. -/
theorem smoothBumpDatum_nonneg {M : ℝ} (hM : 0 ≤ M) (v : ℝ) (b₀ x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ smoothBumpDatum M v b₀ x := by
  rw [smoothBumpDatum_def]
  exact mul_nonneg (div_nonneg hM (mul_nonneg (sq_nonneg _)
    (totalMass_smoothEvenBump_pos zero_lt_one).le)) (smoothEvenBump_nonneg 1 _)

/-- `smoothBumpDatum M v b₀` is `C^∞` on `ℝ²`. -/
theorem contDiff_smoothBumpDatum (M v : ℝ) (b₀ : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (smoothBumpDatum M v b₀) := by
  unfold smoothBumpDatum
  refine contDiff_const.mul ((contDiff_smoothEvenBump 1).comp ?_)
  exact (contDiff_const :
    ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (√(v / variance2D (smoothEvenBump 1)))⁻¹)).smul
      ((contDiff_id : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x)).sub contDiff_const)

/-- `smoothBumpDatum M v b₀` has compact support on `ℝ²` when `v > 0`. -/
theorem hasCompactSupport_smoothBumpDatum (M : ℝ) {v : ℝ} (hv : 0 < v)
    (b₀ : EuclideanSpace ℝ (Fin 2)) :
    HasCompactSupport (smoothBumpDatum M v b₀) := by
  set s : ℝ := √(v / variance2D (smoothEvenBump 1))
  have hs : 0 < s := sqrt_pos.mpr (div_pos hv (variance2D_smoothEvenBump_pos zero_lt_one))
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall b₀ (2 * s)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_contra hlt
  push Not at hlt
  have hnorm : 2 * (1 : ℝ) ≤ ‖s⁻¹ • (x - b₀)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), mul_one]
    exact (le_inv_mul_iff₀ hs).mpr (by linarith)
  have hzero : smoothBumpDatum M v b₀ x = 0 := by
    rw [smoothBumpDatum_def]
    change _ * smoothEvenBump 1 (s⁻¹ • (x - b₀)) = 0
    rw [smoothEvenBump_eq_zero_of_le_norm zero_lt_one hnorm, mul_zero]
  exact hx hzero

/-- `smoothBumpDatum M v b₀` is integrable on `ℝ²` when `v > 0`. -/
theorem integrable_smoothBumpDatum (M : ℝ) {v : ℝ} (hv : 0 < v)
    (b₀ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (smoothBumpDatum M v b₀) :=
  (contDiff_smoothBumpDatum M v b₀).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_smoothBumpDatum M hv b₀)

/-- `x ↦ ‖x‖² smoothBumpDatum M v b₀ x` is integrable on `ℝ²` when `v > 0`. -/
theorem integrable_secondMoment_smoothBumpDatum (M : ℝ) {v : ℝ} (hv : 0 < v)
    (b₀ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x ↦ ‖x‖ ^ 2 * smoothBumpDatum M v b₀ x) :=
  ((continuous_norm.pow 2).mul
    (contDiff_smoothBumpDatum M v b₀).continuous).integrable_of_hasCompactSupport
    (hasCompactSupport_smoothBumpDatum M hv b₀).mul_left

private lemma integral_comp_inv_smul_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → E) :
    (∫ x : EuclideanSpace ℝ (Fin 2), F (s⁻¹ • (x - b₀))) = s ^ 2 • ∫ z, F z := by
  have hshift : (∫ x : EuclideanSpace ℝ (Fin 2), F (s⁻¹ • (x - b₀))) =
      ∫ y : EuclideanSpace ℝ (Fin 2), F (s⁻¹ • y) := by
    rw [← integral_add_right_eq_self (fun x ↦ F (s⁻¹ • (x - b₀))) b₀]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right]
  rw [hshift, MeasureTheory.Measure.integral_comp_smul (μ := volume) F s⁻¹,
    finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg s)]

/-- Total mass of `smoothBumpDatum M v b₀` equals `M` for `v > 0`. -/
theorem totalMass_smoothBumpDatum (M : ℝ) {v : ℝ} (hv : 0 < v)
    (b₀ : EuclideanSpace ℝ (Fin 2)) :
    totalMass (smoothBumpDatum M v b₀) = M := by
  set s : ℝ := √(v / variance2D (smoothEvenBump 1))
  have hs : 0 < s := sqrt_pos.mpr (div_pos hv (variance2D_smoothEvenBump_pos zero_lt_one))
  set c : ℝ := M / (s ^ 2 * totalMass (smoothEvenBump 1))
  rw [totalMass_def]
  simp_rw [smoothBumpDatum_def]
  change (∫ x, c * smoothEvenBump 1 (s⁻¹ • (x - b₀))) = M
  rw [integral_const_mul, integral_comp_inv_smul_sub b₀ s (smoothEvenBump 1), smul_eq_mul,
    ← totalMass_def]
  dsimp only [c]
  field_simp [hs.ne', (totalMass_smoothEvenBump_pos zero_lt_one).ne']

/-- Center of mass of `smoothBumpDatum M v b₀` equals `b₀` for `M ≠ 0`, `v > 0`. -/
theorem barycenter_smoothBumpDatum {M v : ℝ} (hM : M ≠ 0) (hv : 0 < v)
    (b₀ : EuclideanSpace ℝ (Fin 2)) :
    barycenter (smoothBumpDatum M v b₀) = b₀ := by
  set s : ℝ := √(v / variance2D (smoothEvenBump 1))
  have hs : 0 < s := sqrt_pos.mpr (div_pos hv (variance2D_smoothEvenBump_pos zero_lt_one))
  set c : ℝ := M / (s ^ 2 * totalMass (smoothEvenBump 1))
  have hbase_first : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ smoothEvenBump 1 z • z) :=
    integrable_mul_id_of_secondMoment (smoothEvenBump_nonneg 1)
      (integrable_smoothEvenBump zero_lt_one)
      (integrable_secondMoment_smoothEvenBump zero_lt_one)
  have hodd : (∫ z : EuclideanSpace ℝ (Fin 2), smoothEvenBump 1 z • z) = 0 := by
    set J := ∫ z : EuclideanSpace ℝ (Fin 2), smoothEvenBump 1 z • z
    have hJ : J = -J := by
      calc J = ∫ z, smoothEvenBump 1 (-z) • (-z) :=
            (integral_neg_eq_self (fun z ↦ smoothEvenBump 1 z • z) volume).symm
        _ = ∫ z, -(smoothEvenBump 1 z • z) :=
            integral_congr_ae (Eventually.of_forall fun z ↦ by
              dsimp only; rw [smoothEvenBump_neg, smul_neg])
        _ = -J := integral_neg _
    have h2 : (2 : ℝ) • J = 0 := by rw [two_smul]; nth_rw 2 [hJ]; exact add_neg_cancel J
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hy_sub : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (c * smoothEvenBump 1 (s⁻¹ • y)) • y) =
      fun y ↦ (c * s) • (smoothEvenBump 1 (s⁻¹ • y) • (s⁻¹ • y)) := by
    funext y
    rw [smul_smul, smul_smul]
    congr 1
    calc c * smoothEvenBump 1 (s⁻¹ • y) = (c * (s * s⁻¹)) * smoothEvenBump 1 (s⁻¹ • y) := by
          rw [mul_inv_cancel₀ hs.ne', mul_one]
      _ = (c * s) * (smoothEvenBump 1 (s⁻¹ • y) * s⁻¹) := by ring
      _ = c * s * smoothEvenBump 1 (s⁻¹ • y) * s⁻¹ := by ring
  have hy_int1 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (c * smoothEvenBump 1 (s⁻¹ • y)) • y) := by
    rw [hy_sub]
    exact (hbase_first.comp_smul (inv_ne_zero hs.ne')).smul (c * s)
  have hy_int2 : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (c * smoothEvenBump 1 (s⁻¹ • y)) • b₀) :=
    (((integrable_smoothEvenBump zero_lt_one).comp_smul
      (inv_ne_zero hs.ne')).const_mul c).smul_const b₀
  have hfirst : (∫ x : EuclideanSpace ℝ (Fin 2), smoothBumpDatum M v b₀ x • x) = M • b₀ := by
    rw [← integral_add_right_eq_self (fun x ↦ smoothBumpDatum M v b₀ x • x) b₀]
    have hexp : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        smoothBumpDatum M v b₀ (y + b₀) • (y + b₀)) =
        fun y ↦ (c * smoothEvenBump 1 (s⁻¹ • y)) • y +
          (c * smoothEvenBump 1 (s⁻¹ • y)) • b₀ := by
      funext y
      simp only [smoothBumpDatum_def, add_sub_cancel_right]
      exact smul_add _ y b₀
    rw [hexp, integral_add hy_int1 hy_int2]
    have hterm1 : (∫ y : EuclideanSpace ℝ (Fin 2),
        (c * smoothEvenBump 1 (s⁻¹ • y)) • y) = 0 := by
      rw [hy_sub, integral_smul,
        MeasureTheory.Measure.integral_comp_smul (μ := volume)
          (fun z ↦ smoothEvenBump 1 z • z) s⁻¹,
        hodd, smul_zero, smul_zero]
    have hterm2 : (∫ y : EuclideanSpace ℝ (Fin 2),
        (c * smoothEvenBump 1 (s⁻¹ • y)) • b₀) = M • b₀ := by
      rw [integral_smul_const]
      have hmass : (∫ y : EuclideanSpace ℝ (Fin 2), c * smoothEvenBump 1 (s⁻¹ • y)) = M := by
        rw [integral_const_mul,
          MeasureTheory.Measure.integral_comp_smul (μ := volume) (smoothEvenBump 1) s⁻¹,
          finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg s),
          smul_eq_mul, ← totalMass_def]
        dsimp only [c]
        field_simp [hs.ne', (totalMass_smoothEvenBump_pos zero_lt_one).ne']
      rw [hmass]
    rw [hterm1, hterm2, zero_add]
  rw [barycenter_def, totalMass_smoothBumpDatum M hv b₀, hfirst, smul_smul, inv_mul_cancel₀ hM,
    one_smul]

/-- Variance of `smoothBumpDatum M v b₀` equals `v` for `M > 0`, `v > 0`. -/
theorem variance2D_smoothBumpDatum {M v : ℝ} (hM : 0 < M) (hv : 0 < v)
    (b₀ : EuclideanSpace ℝ (Fin 2)) :
    variance2D (smoothBumpDatum M v b₀) = v := by
  set s : ℝ := √(v / variance2D (smoothEvenBump 1))
  have hs : 0 < s := sqrt_pos.mpr (div_pos hv (variance2D_smoothEvenBump_pos zero_lt_one))
  set c : ℝ := M / (s ^ 2 * totalMass (smoothEvenBump 1))
  have hvar : (∫ x : EuclideanSpace ℝ (Fin 2),
      ‖x - b₀‖ ^ 2 * smoothBumpDatum M v b₀ x) = M * v := by
    have hshift : (∫ x : EuclideanSpace ℝ (Fin 2),
        ‖x - b₀‖ ^ 2 * smoothBumpDatum M v b₀ x) =
        ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ 2 * (c * smoothEvenBump 1 (s⁻¹ • y)) := by
      rw [← integral_add_right_eq_self
        (fun x ↦ ‖x - b₀‖ ^ 2 * smoothBumpDatum M v b₀ x) b₀]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [smoothBumpDatum_def, add_sub_cancel_right]
    have hcomp : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖y‖ ^ 2 * (c * smoothEvenBump 1 (s⁻¹ • y))) =
        fun y ↦ (c * s ^ 2) * (‖s⁻¹ • y‖ ^ 2 * smoothEvenBump 1 (s⁻¹ • y)) := by
      funext y
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), mul_pow, inv_pow]
      field_simp [hs.ne']
    rw [hshift, hcomp, integral_const_mul,
      MeasureTheory.Measure.integral_comp_smul (μ := volume)
        (fun z ↦ ‖z‖ ^ 2 * smoothEvenBump 1 z) s⁻¹,
      finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_nonneg (sq_nonneg s), smul_eq_mul,
      ← secondMoment_def, secondMoment_unitEvenBump_eq]
    have hs_sq : s ^ 2 = v / variance2D (smoothEvenBump 1) :=
      sq_sqrt (div_pos hv (variance2D_smoothEvenBump_pos zero_lt_one)).le
    dsimp only [c]
    field_simp [hs.ne', (totalMass_smoothEvenBump_pos zero_lt_one).ne',
      (variance2D_smoothEvenBump_pos zero_lt_one).ne']
    rw [hs_sq]
    field_simp [(variance2D_smoothEvenBump_pos zero_lt_one).ne']
  rw [variance2D_def, totalMass_smoothBumpDatum M hv b₀,
    barycenter_smoothBumpDatum hM.ne' hv b₀, hvar]
  field_simp [hM.ne']

/-- For `M > 0` and `v > 0`, `smoothBumpDatum M v b₀` belongs to `classE v b₀`. -/
theorem smoothBumpDatum_mem_classE {M v : ℝ} (hM : 0 < M) (hv : 0 < v)
    (b₀ : EuclideanSpace ℝ (Fin 2)) :
    smoothBumpDatum M v b₀ ∈ classE v b₀ := by
  rw [mem_classE_iff]
  exact ⟨smoothBumpDatum_nonneg hM.le v b₀, integrable_smoothBumpDatum M hv b₀,
    integrable_secondMoment_smoothBumpDatum M hv b₀, variance2D_smoothBumpDatum hM hv b₀,
    barycenter_smoothBumpDatum hM.ne' hv b₀⟩

/-! ### Non-vacuous classical PDE witnesses for Theorem 2.1 and Section 3 corollaries -/

/-- **Remarks 2.7 and 2.10 (smooth compactly supported classical initial data)**: for every `α > 0`,
`M > 8π`, `v₀ > 0`, and `b₀ ∈ ℝ²`, there exists a smooth compactly supported nonnegative initial
datum `n₀` with `totalMass n₀ = M`, `barycenter n₀ = b₀`, and `0 < V₂(n₀) < min v₀ γ*(α, M)`. -/
theorem remark_small_variance_and_blowup_data {α M v₀ : ℝ} (hα : 0 < α)
    (hM : 8 * π < M) (hv₀ : 0 < v₀) (b₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ n₀ : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ x, 0 ≤ n₀ x) ∧ ContDiff ℝ ∞ n₀ ∧ HasCompactSupport n₀ ∧
      Integrable n₀ ∧ Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x) ∧
      totalMass n₀ = M ∧ barycenter n₀ = b₀ ∧
      0 < variance2D n₀ ∧ variance2D n₀ < v₀ ∧ variance2D n₀ < gammaStar α M := by
  have hM0 : 0 < M := lt_trans (by positivity) hM
  have hγ : 0 < gammaStar α M := gammaStar_pos hα hM
  set v : ℝ := min v₀ (gammaStar α M) / 2
  have hv : 0 < v := half_pos (lt_min hv₀ hγ)
  refine ⟨smoothBumpDatum M v b₀, smoothBumpDatum_nonneg hM0.le v b₀,
    contDiff_smoothBumpDatum M v b₀, hasCompactSupport_smoothBumpDatum M hv b₀,
    integrable_smoothBumpDatum M hv b₀, integrable_secondMoment_smoothBumpDatum M hv b₀,
    totalMass_smoothBumpDatum M hv b₀, barycenter_smoothBumpDatum hM0.ne' hv b₀, ?_⟩
  rw [variance2D_smoothBumpDatum hM0 hv b₀]
  refine ⟨hv, ?_, ?_⟩
  · exact (half_lt_self (lt_min hv₀ hγ)).trans_le (min_le_left _ _)
  · exact (half_lt_self (lt_min hv₀ hγ)).trans_le (min_le_right _ _)

/-- **Joint non-vacuity of Theorem 2.1 (`\label{bupp}`) on genuine classical PKS solutions**: for
every `α > 0`, `M > 8π`, and `b₀ ∈ ℝ²`, there exist smooth compactly supported nonnegative initial
data `n₀`, a time horizon `T₁ > 0`, and a genuine classical solution `n` of `(1.1)` satisfying all
hypotheses of Theorem 2.1 jointly, with `0 < T₁`, `0 < T*(n₀) ≤ T*_α(n₀) < ∞`, and the sharp
pointwise variance bounds on `(0, T₁)`. -/
theorem theorem_pks_blowup_nonvacuous {α M : ℝ} (hα : 0 < α) (hM : 8 * π < M)
    (b₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T₁ : ℝ)
      (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ x, 0 ≤ n₀ x) ∧ ContDiff ℝ ∞ n₀ ∧ HasCompactSupport n₀ ∧
      totalMass n₀ = M ∧ barycenter n₀ = b₀ ∧
      8 * π < totalMass n₀ ∧ 0 < variance2D n₀ ∧ variance2D n₀ < gammaStar α (totalMass n₀) ∧
      0 < T₁ ∧ IsPKSSolution α n₀ (ENNReal.ofReal T₁) n ∧
      0 < pksMaximalTime α n₀ ∧ pksMaximalTime α n₀ ≤ ENNReal.ofReal (tStarAlpha α n₀) ∧
      pksMaximalTime α n₀ < ⊤ ∧
      ENNReal.ofReal T₁ ≤ ENNReal.ofReal (tStarAlpha α n₀) ∧
      ∀ t, 0 < t → t < T₁ →
        variance2D (n t) ≤ pksThetaInv α n₀ t ∧
        deriv (fun s ↦ variance2D (n s)) t ≤ pksRhs α (totalMass n₀) (variance2D (n t)) := by
  obtain ⟨n₀, hn₀_nn, hn₀_cd, hn₀_cs, -, hn₀_mom, hmass, hbar, hV_pos, -, hV_lt⟩ :=
    remark_small_variance_and_blowup_data hα hM zero_lt_one b₀
  have hM_n₀ : 8 * π < totalMass n₀ := hmass.symm ▸ hM
  have hV_n₀ : variance2D n₀ < gammaStar α (totalMass n₀) := hmass.symm ▸ hV_lt
  obtain ⟨T₁, hT₁, n, hsol⟩ := exists_local_isPKSSolution hα hn₀_nn hn₀_cd hn₀_cs
  obtain ⟨hmax_le, hmax_top⟩ := pksMaximalTime_le_tStarAlpha hα hn₀_nn hn₀_mom hM_n₀ hV_n₀
  have hmax_pos : 0 < pksMaximalTime α n₀ :=
    (ENNReal.ofReal_pos.mpr hT₁).trans_le (le_pksMaximalTime hsol)
  have hth := pks_blowup_theorem hα hsol (ENNReal.ofReal_pos.mpr hT₁) hn₀_nn hn₀_mom hM_n₀ hV_n₀
  refine ⟨n₀, T₁, n, hn₀_nn, hn₀_cd, hn₀_cs, hmass, hbar, hM_n₀, hV_pos, hV_n₀, hT₁, hsol,
    hmax_pos, hmax_le, hmax_top, hth.1.2, fun t ht0 htT ↦ ?_⟩
  have ht_enn : ENNReal.ofReal t < ENNReal.ofReal T₁ :=
    (ENNReal.ofReal_lt_ofReal_iff hT₁).mpr htT
  have hbd := hth.2.2.1 t ht0 ht_enn
  have hdv := hsol.deriv_variance2D_le hα (lt_trans (by positivity) hM_n₀) ht0 ht_enn
  rw [← pksRhs_def] at hdv
  exact ⟨hbd.1, hdv⟩

/-- **Joint non-vacuity of Corollary 3.2 (`\label{blowcreation}`) and strict Remark 2.4
separation on genuine classical PKS solutions with nonzero center of mass**: for every `α > 0`
and `v > 0`, there exist `b₀ ≠ 0` and smooth compactly supported `m₀ ∈ classE v b₀` such that for
every `λ > λ_α(v, m₀)`, the scaled datum `λ • m₀` admits a genuine classical solution `n` on
`(0, T₁)` (`T₁ > 0`) with `0 < T*(λ m₀) ≤ T*_α(λ m₀) < ∞` and `T*_v < T*_m`. -/
theorem corollary_blowcreation_nonvacuous {α v : ℝ} (hα : 0 < α) (hv : 0 < v) :
    ∃ (b₀ : EuclideanSpace ℝ (Fin 2)) (m₀ : EuclideanSpace ℝ (Fin 2) → ℝ),
      b₀ ≠ 0 ∧ ContDiff ℝ ∞ m₀ ∧ HasCompactSupport m₀ ∧ m₀ ∈ classE v b₀ ∧
      ∀ lam, lambdaAlpha α v m₀ < lam →
        ∃ T₁ : ℝ, 0 < T₁ ∧ ∃ n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
          IsPKSSolution α (lam • m₀) (ENNReal.ofReal T₁) n ∧
          0 < pksMaximalTime α (lam • m₀) ∧
          pksMaximalTime α (lam • m₀) ≤ ENNReal.ofReal (tStarAlpha α (lam • m₀)) ∧
          pksMaximalTime α (lam • m₀) < ⊤ ∧
          tStarV (totalMass (lam • m₀)) (variance2D (lam • m₀)) <
            tStarM (totalMass (lam • m₀)) (secondMoment (lam • m₀)) := by
  let b₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hb₀ : b₀ ≠ 0 := by
    intro hzero
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hzero
    simp [b₀] at h0
  let m₀ : EuclideanSpace ℝ (Fin 2) → ℝ := smoothBumpDatum 1 v b₀
  have hm₀_mem : m₀ ∈ classE v b₀ := smoothBumpDatum_mem_classE zero_lt_one hv b₀
  have hm₀_cd : ContDiff ℝ ∞ m₀ := contDiff_smoothBumpDatum 1 v b₀
  have hm₀_cs : HasCompactSupport m₀ := hasCompactSupport_smoothBumpDatum 1 hv b₀
  refine ⟨b₀, m₀, hb₀, hm₀_cd, hm₀_cs, hm₀_mem, fun lam hlam ↦ ?_⟩
  have hlam0_pos : 0 < lambdaAlpha α v m₀ := lambdaAlpha_pos hv hm₀_mem
  have hlam_pos : 0 < lam := hlam0_pos.trans hlam
  have hcd : ContDiff ℝ ∞ (lam • m₀) := contDiff_const.smul hm₀_cd
  have hcs : HasCompactSupport (lam • m₀) := hm₀_cs.smul_left
  have hnn : ∀ x, 0 ≤ (lam • m₀) x := fun x ↦
    mul_nonneg hlam_pos.le (smoothBumpDatum_nonneg zero_le_one v b₀ x)
  obtain ⟨T₁, hT₁, n, hsol⟩ := exists_local_isPKSSolution hα hnn hcd hcs
  have hmem_lam : lam • m₀ ∈ classE v b₀ := smul_mem_classE hlam_pos hm₀_mem
  rw [mem_classE_iff] at hmem_lam
  have hMlam : 8 * π < totalMass (lam • m₀) :=
    ((lambdaAlpha_lt_iff_variance2D_lt_gammaStar hα hv hm₀_mem hlam_pos).mp hlam).1
  have hmax := ((corollary_blowcreation hα hv hm₀_mem).1 lam hlam).1
  have hmax_pos : 0 < pksMaximalTime α (lam • m₀) :=
    (ENNReal.ofReal_pos.mpr hT₁).trans_le (le_pksMaximalTime hsol)
  have hrem := (remark_tStarV_le_tStarM hmem_lam.1 hmem_lam.2.1 hmem_lam.2.2.1 hMlam).2.2
    (by rw [hmem_lam.2.2.2.2]; exact hb₀)
  exact ⟨T₁, hT₁, n, hsol, hmax_pos, hmax.1, hmax.2, hrem⟩

/-- **Joint non-vacuity of Corollaries 3.4, 3.5, and 3.6 on genuine smooth classical PKS
solutions**: for every `α > 0` and `ε ∈ (0, 1)`, there exist `Mε > 8π`, smooth compactly
supported nonnegative initial data `n₀`, `T₁ > 0`, and a genuine classical solution `n` satisfying
`Mε < totalMass n₀`, `0 < V₂(n₀) < min (γ**(α, M)) (Γ*_ε(α, M))`, and all blow-up time bounds of
Corollaries 3.4, 3.5, and 3.6 jointly with `0 < pksMaximalTime α n₀ < ⊤`. -/
theorem corollary_explicit_thresholds_nonvacuous {α ε : ℝ} (hα : 0 < α)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Mε > 8 * π, ∃ (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T₁ : ℝ)
      (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ x, 0 ≤ n₀ x) ∧ ContDiff ℝ ∞ n₀ ∧ HasCompactSupport n₀ ∧
      Mε < totalMass n₀ ∧ 0 < variance2D n₀ ∧
      variance2D n₀ < gammaDoubleStar α (totalMass n₀) ∧
      variance2D n₀ < gammaExplicit ε α (totalMass n₀) ∧
      0 < T₁ ∧ IsPKSSolution α n₀ (ENNReal.ofReal T₁) n ∧
      0 < pksMaximalTime α n₀ ∧
      pksMaximalTime α n₀ ≤ ENNReal.ofReal (tStarDoubleVal α (totalMass n₀) (variance2D n₀)) ∧
      pksMaximalTime α n₀ ≤ ENNReal.ofReal (lBoundVal α (totalMass n₀) (variance2D n₀)) ∧
      pksMaximalTime α n₀ ≤ ENNReal.ofReal (kBoundVal α (totalMass n₀) (variance2D n₀)) ∧
      pksMaximalTime α n₀ < ⊤ := by
  obtain ⟨Mε, hMε, -⟩ := corollary_explicitbup hε0 hε1
  set cε : ℝ := (1 - ε) * √(π / 2)
  have hcε : 0 < cε := mul_pos (sub_pos.mpr hε1) (by positivity)
  set M : ℝ := max (Mε + 1) (8 * π * Real.exp 1 / cε + 1)
  have hM_gt : Mε < M := lt_of_lt_of_le (lt_add_one Mε) (le_max_left _ _)
  have hM_8 : 8 * π < M := hMε.trans hM_gt
  have hM0 : 0 < M := lt_trans (by positivity) hM_8
  have hγ2_pos : 0 < gammaDoubleStar α M := by
    rw [gammaDoubleStar_def]
    have hlog : 0 < log (M / (8 * π)) := log_pos ((one_lt_div (by positivity)).mpr hM_8)
    exact mul_pos (by positivity) (sq_pos_of_pos hlog)
  have hge_pos : 0 < gammaExplicit ε α M := by
    rw [gammaExplicit_def]
    have hM_big : 8 * π * Real.exp 1 / cε < M :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have harg_gt : Real.exp 1 < cε * M / (8 * π) := by
      rw [lt_div_iff₀ (by positivity), mul_comm (Real.exp 1)]
      exact (div_lt_iff₀' hcε).mp hM_big
    have hlog1 : 1 < log (cε * M / (8 * π)) := by
      calc (1 : ℝ) = log (Real.exp 1) := (log_exp 1).symm
        _ < log (cε * M / (8 * π)) := log_lt_log (Real.exp_pos 1) harg_gt
    have hsqrt1 : 1 < √(log (cε * M / (8 * π))) := by
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ < √(log (cε * M / (8 * π))) := Real.sqrt_lt_sqrt zero_le_one hlog1
    have hprod_gt : 1 < (cε * M / (8 * π)) * √(log (cε * M / (8 * π))) := by
      have hexp1 : (1 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      exact one_lt_mul_of_lt_of_le (lt_trans hexp1 harg_gt) hsqrt1.le
    have hlog_pos : 0 < log ((cε * M / (8 * π)) * √(log (cε * M / (8 * π)))) :=
      log_pos hprod_gt
    exact mul_pos (by positivity) (sq_pos_of_pos hlog_pos)
  set v : ℝ := min (gammaDoubleStar α M) (gammaExplicit ε α M) / 2
  have hv : 0 < v := half_pos (lt_min hγ2_pos hge_pos)
  let n₀ : EuclideanSpace ℝ (Fin 2) → ℝ := smoothBumpDatum M v 0
  have hnn : ∀ x, 0 ≤ n₀ x := smoothBumpDatum_nonneg hM0.le v 0
  have hcd : ContDiff ℝ ∞ n₀ := contDiff_smoothBumpDatum M v 0
  have hcs : HasCompactSupport n₀ := hasCompactSupport_smoothBumpDatum M hv 0
  have hmass : totalMass n₀ = M := totalMass_smoothBumpDatum M hv 0
  have hvar : variance2D n₀ = v := variance2D_smoothBumpDatum hM0 hv 0
  have hV_ds : variance2D n₀ < gammaDoubleStar α (totalMass n₀) := by
    rw [hvar, hmass]
    exact (half_lt_self (lt_min hγ2_pos hge_pos)).trans_le (min_le_left _ _)
  have hV_ex : variance2D n₀ < gammaExplicit ε α (totalMass n₀) := by
    rw [hvar, hmass]
    exact (half_lt_self (lt_min hγ2_pos hge_pos)).trans_le (min_le_right _ _)
  obtain ⟨T₁, hT₁, n, hsol⟩ := exists_local_isPKSSolution hα hnn hcd hcs
  have hmax_pos : 0 < pksMaximalTime α n₀ :=
    (ENNReal.ofReal_pos.mpr hT₁).trans_le (le_pksMaximalTime hsol)
  have hmom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x) :=
    integrable_secondMoment_smoothBumpDatum M hv 0
  have hc1 := corollary_firstcoro hα hnn hmom (hmass.symm ▸ hM_8) hV_ds
  have hc2 := corollary_secondcoro hα hnn hmom (hmass.symm ▸ hM_8) hV_ds
  exact ⟨Mε, hMε, n₀, T₁, n, hnn, hcd, hcs, hmass.symm ▸ hM_gt, hvar.symm ▸ hv,
    hV_ds, hV_ex, hT₁, hsol, hmax_pos, hc1.2.2.2.1, hc1.2.2.2.2.1, hc2.2.2.2.1.2,
    hc1.2.2.2.2.2.1⟩

/-- **Remark 2.13 (probabilistic variance representation)**: for a nonnegative integrable density
`f` with positive total mass `M` and finite second moment, its normalized probability density
`ρ = M⁻¹ • f` has unit mass, `E_ρ[X] = B₀(f)`, and
`V₂(f) = E_ρ[‖X‖²] - ‖E_ρ[X]‖² = (1 / 2) ∬ ‖x - y‖² ρ(x) ρ(y) dx dy`. -/
theorem remark_variance2D_probabilistic_moment_formula {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hf_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * f x)) (hM : 0 < totalMass f) :
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := (totalMass f)⁻¹ • f
    totalMass ρ = 1 ∧
      barycenter ρ = barycenter f ∧
      variance2D f = secondMoment ρ - ‖barycenter ρ‖ ^ 2 ∧
      variance2D f = (1 / 2 : ℝ) * ∫ x, ∫ y, ‖x - y‖ ^ 2 * (ρ x * ρ y) := by
  dsimp only
  set ρ : EuclideanSpace ℝ (Fin 2) → ℝ := (totalMass f)⁻¹ • f
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ mul_nonneg (inv_nonneg.mpr hM.le) (hf_nn x)
  have hρ_int : Integrable ρ := hf_int.smul _
  have hρ_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * ρ x) := by
    have heq : (fun x ↦ ‖x‖ ^ 2 * ρ x) = fun x ↦ (totalMass f)⁻¹ * (‖x‖ ^ 2 * f x) := by
      ext x; simp only [ρ, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact hf_mom.const_mul _
  have hρ_mass : totalMass ρ = 1 := by
    rw [totalMass_smul, inv_mul_cancel₀ hM.ne']
  have hρ_bar : barycenter ρ = barycenter f := barycenter_smul (inv_ne_zero hM.ne') f
  have hρ_var : variance2D ρ = variance2D f := variance2D_smul (inv_ne_zero hM.ne') f
  have hdec := variance2D_eq_secondMoment_div_sub_norm_sq hρ_nn hρ_int hρ_mom
    (hρ_mass.symm ▸ one_ne_zero)
  rw [hρ_var, hρ_mass, div_one] at hdec
  have hdbl := double_integral_norm_sq_sub_eq_variance2D hρ_nn hρ_int hρ_mom
    (hρ_mass.symm ▸ zero_lt_one)
  rw [hρ_mass, hρ_var, one_pow, mul_one] at hdbl
  refine ⟨hρ_mass, hρ_bar, hdec, ?_⟩
  linarith

/-- **Remark 2.10 (literal ball-indicator initial data)**: for every `α > 0` and `M > 8π`, setting
`ε₀ = √(2 γ*(α, M)) > 0`, for every `ε ∈ (0, ε₀)` and `c = M / (π ε²) > 0`, the uniform ball
density `n₀ = c • 1_{B_ε(0)}` satisfies `n₀ ≥ 0`, `Integrable n₀`, finite second moment,
`totalMass n₀ = M`, `barycenter n₀ = 0`, and `0 < V₂(n₀) < γ*(α, M)`. -/
theorem remark_ball_indicator_blowup_data {α M : ℝ} (hα : 0 < α) (hM : 8 * π < M) :
    let eps0 : ℝ := √(2 * gammaStar α M)
    0 < eps0 ∧ ∀ {ε : ℝ}, 0 < ε → ε < eps0 →
      let c : ℝ := M / (π * ε ^ 2)
      let n₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
        c • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ)
      0 < c ∧ (∀ x, 0 ≤ n₀ x) ∧ Integrable n₀ ∧
        Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x) ∧
        totalMass n₀ = M ∧ barycenter n₀ = 0 ∧
        0 < variance2D n₀ ∧ variance2D n₀ < gammaStar α (totalMass n₀) := by
  dsimp only
  have hγ : 0 < gammaStar α M := gammaStar_pos hα hM
  have heps0 : 0 < √(2 * gammaStar α M) := sqrt_pos.mpr (by positivity)
  have hM0 : 0 < M := lt_trans (by positivity) hM
  refine ⟨heps0, fun {ε} hε hε_lt ↦ ?_⟩
  set c : ℝ := M / (π * ε ^ 2)
  have hc : 0 < c := div_pos hM0 (by positivity)
  let n₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    c • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε).indicator
      (1 : EuclideanSpace ℝ (Fin 2) → ℝ)
  have hn₀_nn : ∀ x, 0 ≤ n₀ x := fun x ↦ by
    dsimp only [n₀, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hc.le (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hn₀_int : Integrable n₀ := (integrable_indicator_ball 0 ε).smul c
  have hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x) := by
    have heq : (fun x ↦ ‖x‖ ^ 2 * n₀ x) = fun x ↦
        c * (‖x‖ ^ 2 * (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x) := by
      funext x; dsimp only [n₀, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact (integrable_norm_sq_indicator_ball 0 ε).const_mul c
  have hmass : totalMass n₀ = M := by
    rw [totalMass_smul_indicator_ball 0 hε c]
    dsimp only [c]
    field_simp [pi_pos.ne', hε.ne']
  have hbar : barycenter n₀ = 0 := barycenter_smul_indicator_ball 0 hε hc.ne'
  have hvar : variance2D n₀ = ε ^ 2 / 2 := variance2D_smul_indicator_ball 0 hε hc.ne'
  have hvar_pos : 0 < variance2D n₀ := by rw [hvar]; positivity
  have hsq : ε ^ 2 < 2 * gammaStar α M := by
    have h := sq_lt_sq' (by linarith) hε_lt
    rwa [sq_sqrt (by positivity)] at h
  have hvar_lt : variance2D n₀ < gammaStar α (totalMass n₀) := by
    rw [hmass, hvar]
    linarith
  exact ⟨hc, hn₀_nn, hn₀_int, hn₀_mom, hmass, hbar, hvar_pos, hvar_lt⟩

/-- **Remark 2.7 (small-variance blow-up time vanishing)**: for fixed `α > 0` and `M > 8π`:
(1) for every `ε > 0`, there exists `δ ∈ (0, γ*(α, M))` such that every nonnegative datum `n₀`
with finite second moment, `totalMass n₀ = M`, and `V₂(n₀) < δ` satisfies `T*_α(n₀) < ε`,
`pksMaximalTime α n₀ ≤ ENNReal.ofReal ε`, and `T ≤ ENNReal.ofReal ε` for every solution;
(2) for any `b₀ ∈ ℝ²`, `tStarAlpha α (smoothBumpDatum M v b₀) → 0` and
`pksMaximalTime α (smoothBumpDatum M v b₀) → 0` as `v → 0⁺`. -/
theorem tendsto_tStarAlpha_small_variance {α M : ℝ} (hα : 0 < α) (hM : 8 * π < M)
    (b₀ : EuclideanSpace ℝ (Fin 2)) :
    (∀ ε > 0, ∃ δ > 0, δ < gammaStar α M ∧
      ∀ {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ},
        (∀ x, 0 ≤ n₀ x) → Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x) →
        totalMass n₀ = M → variance2D n₀ < δ →
        tStarAlpha α n₀ < ε ∧ pksMaximalTime α n₀ ≤ ENNReal.ofReal ε ∧
          ∀ T n, IsPKSSolution α n₀ T n → T ≤ ENNReal.ofReal ε) ∧
    Tendsto (fun v : ℝ ↦ tStarAlpha α (smoothBumpDatum M v b₀)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun v : ℝ ↦ pksMaximalTime α (smoothBumpDatum M v b₀)) (𝓝[>] 0) (𝓝 0) := by
  have hM0 : 0 < M := lt_trans (by positivity) hM
  have hγ : 0 < gammaStar α M := gammaStar_pos hα hM
  set v₁ : ℝ := gammaStar α M / 2
  have hv₁_pos : 0 < v₁ := half_pos hγ
  have hv₁_lt : v₁ < gammaStar α M := half_lt_self hγ
  have hrhs_neg : pksRhs α M v₁ < 0 := by
    have hlt := strictMonoOn_pksRhs hα hM0 hv₁_pos.le hγ.le hv₁_lt
    rwa [pksRhs_gammaStar hα hM] at hlt
  set d₁ : ℝ := M * gProfile 1 (√(2 * α * v₁)) - 8 * π
  have hd₁ : 0 < d₁ := by
    rw [pksRhs_def] at hrhs_neg
    have hdiv : 4 < (M / (2 * π)) * gProfile 1 (√(2 * α * v₁)) := by linarith
    have hmul := mul_lt_mul_of_pos_right hdiv (by positivity : 0 < 2 * π)
    have heq : (M / (2 * π)) * gProfile 1 (√(2 * α * v₁)) * (2 * π) =
        M * gProfile 1 (√(2 * α * v₁)) := by field_simp [pi_pos.ne']
    linarith
  have hpart1 : ∀ ε > 0, ∃ δ > 0, δ < gammaStar α M ∧
      ∀ {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ},
        (∀ x, 0 ≤ n₀ x) → Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x) →
        totalMass n₀ = M → variance2D n₀ < δ →
        tStarAlpha α n₀ < ε ∧ pksMaximalTime α n₀ ≤ ENNReal.ofReal ε ∧
          ∀ T n, IsPKSSolution α n₀ T n → T ≤ ENNReal.ofReal ε := by
    intro ε hε
    set δ : ℝ := min v₁ (ε * d₁ / (4 * π))
    have hδ_pos : 0 < δ := lt_min hv₁_pos (by positivity)
    have hδ_lt : δ < gammaStar α M := (min_le_left _ _).trans_lt hv₁_lt
    refine ⟨δ, hδ_pos, hδ_lt, fun {n₀} hn₀_nn hn₀_mom hmass hV_lt ↦ ?_⟩
    have hV_nn : 0 ≤ variance2D n₀ := variance2D_nonneg hn₀_nn
    have hV_v₁ : variance2D n₀ ≤ v₁ := (hV_lt.trans_le (min_le_left _ _)).le
    have hV_γ : variance2D n₀ < gammaStar α (totalMass n₀) := by
      rw [hmass]
      exact hV_lt.trans hδ_lt
    have hM_n₀ : 8 * π < totalMass n₀ := hmass.symm ▸ hM
    have hden_ge : d₁ ≤ totalMass n₀ * gProfile 1 (√(2 * α * variance2D n₀)) - 8 * π := by
      have hsqrt : √(2 * α * variance2D n₀) ≤ √(2 * α * v₁) :=
        sqrt_le_sqrt (mul_le_mul_of_nonneg_left hV_v₁ (by positivity))
      have hg : gProfile 1 (√(2 * α * v₁)) ≤ gProfile 1 (√(2 * α * variance2D n₀)) :=
        (strictAntiOn_gProfile one_pos).antitoneOn (sqrt_nonneg _) (sqrt_nonneg _) hsqrt
      rw [hmass]
      dsimp only [d₁]
      linarith [mul_le_mul_of_nonneg_left hg hM0.le]
    have hratio := tStarAlpha_le_ratio hα hn₀_nn hn₀_mom hM_n₀ hV_γ
    have hbound : tStarAlpha α n₀ ≤ 2 * π * variance2D n₀ / d₁ := by
      refine hratio.trans (div_le_div_of_nonneg_left (by positivity) hd₁ hden_ge)
    have hV_eps : variance2D n₀ < ε * d₁ / (4 * π) :=
      hV_lt.trans_le (min_le_right _ _)
    have ht_lt : tStarAlpha α n₀ < ε := by
      have hmul : 2 * π * variance2D n₀ / d₁ < 2 * π * (ε * d₁ / (4 * π)) / d₁ :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hV_eps (by positivity)) hd₁
      have heq : 2 * π * (ε * d₁ / (4 * π)) / d₁ = ε / 2 := by
        field_simp [pi_pos.ne', hd₁.ne']
        norm_num
      linarith
    have hmax := (pksMaximalTime_le_tStarAlpha hα hn₀_nn hn₀_mom hM_n₀ hV_γ).1.trans
      (ENNReal.ofReal_le_ofReal ht_lt.le)
    refine ⟨ht_lt, hmax, fun T n hsol ↦ ?_⟩
    rcases eq_zero_or_pos T with rfl | hT
    · exact zero_le
    · exact (pks_blowup_theorem hα hsol hT hn₀_nn hn₀_mom hM_n₀ hV_γ).1.2.trans
        (ENNReal.ofReal_le_ofReal ht_lt.le)
  refine ⟨hpart1, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_lt, hbd⟩ := hpart1 ε hε
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with v hv
    have hmass : totalMass (smoothBumpDatum M v b₀) = M := totalMass_smoothBumpDatum M hv.1 b₀
    have hvar : variance2D (smoothBumpDatum M v b₀) = v :=
      variance2D_smoothBumpDatum hM0 hv.1 b₀
    have hnn := smoothBumpDatum_nonneg hM0.le v b₀
    have hmom := integrable_secondMoment_smoothBumpDatum M hv.1 b₀
    have ht_lt := (hbd hnn hmom hmass (by rw [hvar]; exact hv.2)).1
    have ht_nn := tStarAlpha_nonneg hα (hmass.symm ▸ hM) (by rw [hvar]; exact hv.1.le)
      (by rw [hmass, hvar]; exact hv.2.trans hδ_lt)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht_nn]
    exact ht_lt
  · rw [ENNReal.tendsto_nhds_zero]
    intro r hr
    obtain ⟨ε, hε0, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ r := by
      by_cases hr_top : r = ⊤
      · exact ⟨1, zero_lt_one, hr_top ▸ le_top⟩
      · exact ⟨r.toReal, ENNReal.toReal_pos hr.ne' hr_top, (ENNReal.ofReal_toReal hr_top).le⟩
    obtain ⟨δ, hδ_pos, -, hbd⟩ := hpart1 ε hε0
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with v hv
    have hmass : totalMass (smoothBumpDatum M v b₀) = M := totalMass_smoothBumpDatum M hv.1 b₀
    have hvar : variance2D (smoothBumpDatum M v b₀) = v :=
      variance2D_smoothBumpDatum hM0 hv.1 b₀
    have hnn := smoothBumpDatum_nonneg hM0.le v b₀
    have hmom := integrable_secondMoment_smoothBumpDatum M hv.1 b₀
    exact (hbd hnn hmom hmass (by rw [hvar]; exact hv.2)).2.1.trans hεr

/-- **Remark 2.5 (`T*_α → T*_m` as `α → 0⁺` when `B₀ = 0`)**: for any nonnegative integrable
datum `n₀` with finite second moment, `8π < totalMass n₀`, and `barycenter n₀ = 0`, one has
`tStarV (totalMass n₀) (variance2D n₀) = tStarM (totalMass n₀) (secondMoment n₀)` and
`tStarAlpha α n₀ → tStarM (totalMass n₀) (secondMoment n₀)` as `α → 0⁺`. -/
theorem tendsto_tStarAlpha_zero_right_of_barycenter_zero {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : ∀ x, 0 ≤ n₀ x) (hn₀_int : Integrable n₀)
    (hn₀_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x)) (hM : 8 * π < totalMass n₀)
    (hB : barycenter n₀ = 0) :
    tStarV (totalMass n₀) (variance2D n₀) = tStarM (totalMass n₀) (secondMoment n₀) ∧
    Tendsto (fun α ↦ tStarAlpha α n₀) (𝓝[>] 0)
      (𝓝 (tStarM (totalMass n₀) (secondMoment n₀))) := by
  have hM0 : 0 < totalMass n₀ := lt_trans (by positivity) hM
  have hdec := variance2D_eq_secondMoment_div_sub_norm_sq hn₀_nn hn₀_int hn₀_mom hM0.ne'
  rw [hB, norm_zero, zero_pow two_ne_zero, sub_zero] at hdec
  have heq : tStarV (totalMass n₀) (variance2D n₀) = tStarM (totalMass n₀) (secondMoment n₀) := by
    rw [tStarV_def, tStarM_def, hdec]
    field_simp [hM0.ne']
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact tendsto_tStarAlpha_zero_right hn₀_nn hn₀_int hn₀_mom hM

/-- **Remark 2.5 (counterexample for `T*_{ks}` as `α → 0⁺` with `B₀ = 0`)**: for every
`M > 8π` and `v > 0`, `n₀ = smoothBumpDatum M v 0` is smooth, compactly supported, nonnegative,
satisfies `totalMass n₀ = M`, `barycenter n₀ = 0`, and `0 < secondMoment n₀`, while
`tStarKS (totalMass n₀) (secondMoment n₀) = 4 * tStarM (totalMass n₀) (secondMoment n₀)`, so
its `α → 0⁺` limit is `4 T*_m ≠ T*_m`. -/
theorem remark_tStarKS_zero_limit_counterexample {M v : ℝ} (hM : 8 * π < M) (hv : 0 < v) :
    let n₀ : EuclideanSpace ℝ (Fin 2) → ℝ := smoothBumpDatum M v 0
    (∀ x, 0 ≤ n₀ x) ∧ ContDiff ℝ ∞ n₀ ∧ HasCompactSupport n₀ ∧
    totalMass n₀ = M ∧ barycenter n₀ = 0 ∧ 0 < secondMoment n₀ ∧
    tStarKS (totalMass n₀) (secondMoment n₀) = 4 * tStarM (totalMass n₀) (secondMoment n₀) ∧
    tStarKS (totalMass n₀) (secondMoment n₀) ≠ tStarM (totalMass n₀) (secondMoment n₀) ∧
    ¬ Tendsto (fun _ : ℝ ↦ tStarKS (totalMass n₀) (secondMoment n₀)) (𝓝[>] 0)
      (𝓝 (tStarM (totalMass n₀) (secondMoment n₀))) := by
  dsimp only
  have hM0 : 0 < M := lt_trans (by positivity) hM
  let n₀ : EuclideanSpace ℝ (Fin 2) → ℝ := smoothBumpDatum M v 0
  have hnn : ∀ x, 0 ≤ n₀ x := smoothBumpDatum_nonneg hM0.le v 0
  have hcd : ContDiff ℝ ∞ n₀ := contDiff_smoothBumpDatum M v 0
  have hcs : HasCompactSupport n₀ := hasCompactSupport_smoothBumpDatum M hv 0
  have hint : Integrable n₀ := integrable_smoothBumpDatum M hv 0
  have hmom_int : Integrable (fun x ↦ ‖x‖ ^ 2 * n₀ x) :=
    integrable_secondMoment_smoothBumpDatum M hv 0
  have hmass : totalMass n₀ = M := totalMass_smoothBumpDatum M hv 0
  have hbar : barycenter n₀ = 0 := barycenter_smoothBumpDatum hM0.ne' hv 0
  have hvar : variance2D n₀ = v := variance2D_smoothBumpDatum hM0 hv 0
  have hmom_pos : 0 < secondMoment n₀ := by
    have hdec := variance2D_eq_secondMoment_div_sub_norm_sq hnn hint hmom_int (hmass.symm ▸ hM0.ne')
    rw [hvar, hmass, hbar, norm_zero, zero_pow two_ne_zero, sub_zero] at hdec
    have hmv : secondMoment n₀ = M * v := by
      have h1 := congrArg (· * M) hdec.symm
      field_simp [hM0.ne'] at h1
      linarith
    rw [hmv]
    exact mul_pos hM0 hv
  obtain ⟨heq, hneq⟩ := tStarKS_eq_four_mul_tStarM (I₀ := secondMoment n₀) (hmass.symm ▸ hM)
  refine ⟨hnn, hcd, hcs, hmass, hbar, hmom_pos, heq, hneq hmom_pos, fun ht ↦ ?_⟩
  exact hneq hmom_pos (tendsto_const_nhds_iff.mp ht)

/-- **Post-Corollary 3.5 remark (divergence of `L` and `K` at fixed variance)**: for every
`α > 0`, `v > 0`, and `b₀ ∈ ℝ²`, setting `m₀ = smoothBumpDatum 1 v b₀` and `Mc = 8π e^{√(2α v)}`,
every scaled datum `M • m₀` (`M > Mc`) has `totalMass (M • m₀) = M`, `variance2D (M • m₀) = v`,
and `v < γ**(α, M)`, while both `L(α, M, v) → +∞` and `K(α, M, v) → +∞` as `M → Mc⁺`. -/
theorem remark_kBound_lBound_unbounded_fixed_variance {α v : ℝ} (hα : 0 < α) (hv : 0 < v)
    (b₀ : EuclideanSpace ℝ (Fin 2)) :
    let m₀ := smoothBumpDatum 1 v b₀
    let Mc : ℝ := 8 * π * Real.exp (√(2 * α * v))
    (∀ M > Mc, totalMass (M • m₀) = M ∧ variance2D (M • m₀) = v ∧
      variance2D (M • m₀) < gammaDoubleStar α (totalMass (M • m₀))) ∧
    Tendsto (fun M : ℝ ↦ lBoundVal α (totalMass (M • m₀)) (variance2D (M • m₀)))
      (𝓝[>] Mc) atTop ∧
    Tendsto (fun M : ℝ ↦ kBoundVal α (totalMass (M • m₀)) (variance2D (M • m₀)))
      (𝓝[>] Mc) atTop := by
  dsimp only
  let m₀ := smoothBumpDatum 1 v b₀
  set r : ℝ := √(2 * α * v)
  have hr_pos : 0 < r := sqrt_pos.mpr (by positivity)
  set Mc : ℝ := 8 * π * exp r
  have hMc_gt : 8 * π < Mc := by
    have hexp : 1 < exp r := one_lt_exp_iff.mpr hr_pos
    dsimp [Mc]
    nlinarith [pi_pos]
  have hMc0 : 0 < Mc := lt_trans (by positivity) hMc_gt
  have hm0_mass : totalMass m₀ = 1 := totalMass_smoothBumpDatum 1 hv b₀
  have hm0_var : variance2D m₀ = v := variance2D_smoothBumpDatum zero_lt_one hv b₀
  have hscal : ∀ M : ℝ, 0 < M → totalMass (M • m₀) = M ∧ variance2D (M • m₀) = v := by
    intro M hM
    exact ⟨by rw [totalMass_smul, hm0_mass, mul_one], by rw [variance2D_smul hM.ne', hm0_var]⟩
  have hpart1 : ∀ M > Mc, totalMass (M • m₀) = M ∧ variance2D (M • m₀) = v ∧
      variance2D (M • m₀) < gammaDoubleStar α (totalMass (M • m₀)) := by
    intro M hM
    have hM0 : 0 < M := hMc0.trans hM
    obtain ⟨hmass, hvar⟩ := hscal M hM0
    refine ⟨hmass, hvar, ?_⟩
    rw [hmass, hvar, gammaDoubleStar_def]
    have hexp_lt : exp r < M / (8 * π) := by
      rw [lt_div_iff₀ (by positivity : 0 < 8 * π)]
      dsimp [Mc] at hM
      linarith
    have hlog_gt : r < log (M / (8 * π)) := by
      calc r = log (exp r) := (log_exp r).symm
        _ < log (M / (8 * π)) := log_lt_log (exp_pos r) hexp_lt
    have hsq_lt : 2 * α * v < (log (M / (8 * π))) ^ 2 := by
      have h := sq_lt_sq' (by linarith) hlog_gt
      rwa [show r ^ 2 = 2 * α * v from sq_sqrt (by positivity)] at h
    calc v = (1 / (2 * α)) * (2 * α * v) := by field_simp [hα.ne']
      _ < (1 / (2 * α)) * (log (M / (8 * π))) ^ 2 :=
          mul_lt_mul_of_pos_left hsq_lt (by positivity)
  have hid : Tendsto (fun M : ℝ ↦ M) (𝓝[>] Mc) (𝓝 Mc) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsub_pos : Tendsto (fun M : ℝ ↦ M - Mc) (𝓝[>] Mc) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [sub_self] using hid.sub (tendsto_const_nhds (x := Mc)))
      (Filter.mem_of_superset self_mem_nhdsWithin fun _ hM ↦ sub_pos.mpr hM)
  have hinv_top : Tendsto (fun M : ℝ ↦ (M - Mc)⁻¹) (𝓝[>] Mc) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub_pos
  refine ⟨hpart1, ?_, ?_⟩
  · have hlim : Tendsto (fun M : ℝ ↦ (2 * π * v * exp r) * (M - Mc)⁻¹) (𝓝[>] Mc) atTop :=
      hinv_top.const_mul_atTop (by positivity)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with M (hM : Mc < M)
    obtain ⟨hmass, hvar⟩ := hscal M (hMc0.trans hM)
    rw [hmass, hvar, lBoundVal_def]
    change 2 * π * v * exp r * (M - Mc)⁻¹ = 2 * π * v / (M * exp (-r) - 8 * π)
    have hden_eq : M * exp (-r) - 8 * π = exp (-r) * (M - Mc) := by
      dsimp [Mc]
      rw [mul_sub, ← mul_assoc (exp (-r)) (8 * π) (exp r),
        mul_comm (exp (-r)) (8 * π), mul_assoc (8 * π), ← exp_add, neg_add_cancel, exp_zero,
        mul_one]
      ring
    rw [hden_eq, exp_neg]
    field_simp [(exp_pos r).ne', (sub_pos.mpr hM).ne']
  · have hnum : Tendsto (fun M : ℝ ↦ M - 8 * π) (𝓝[>] Mc) (𝓝 (Mc - 8 * π)) :=
      hid.sub (tendsto_const_nhds (x := 8 * π))
    have hquo : Tendsto (fun M : ℝ ↦ (M - 8 * π) * (M - Mc)⁻¹) (𝓝[>] Mc) atTop :=
      hnum.pos_mul_atTop (sub_pos.mpr hMc_gt) hinv_top
    have hlog : Tendsto (fun M : ℝ ↦ log ((M - 8 * π) / (M - Mc))) (𝓝[>] Mc) atTop := by
      simpa only [Function.comp_def, div_eq_mul_inv] using tendsto_log_atTop.comp hquo
    have hcoef : 0 < ellConst α * √v := mul_pos (ellConst_pos hα) (sqrt_pos.mpr hv)
    have hlim : Tendsto (fun M : ℝ ↦ (ellConst α * √v) * log ((M - 8 * π) / (M - Mc)))
        (𝓝[>] Mc) atTop :=
      hlog.const_mul_atTop hcoef
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with M (hM : Mc < M)
    obtain ⟨hmass, hvar⟩ := hscal M (hMc0.trans hM)
    rw [hmass, hvar, kBoundVal_def]

end Papers.arxiv_2506_19582

end

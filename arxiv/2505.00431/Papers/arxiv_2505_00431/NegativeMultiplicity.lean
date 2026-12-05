module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Global multiplicity results in a Moore–Nehari type problem
   with a spectral parameter", arXiv:2505.00431, https://arxiv.org/abs/2505.00431, DOI:
   https://doi.org/10.1016/j.jde.2025.113628. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00431.PhasePlaneShooting
public import Papers.arxiv_2505_00431.SymmetricUnique

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Saddle Rays, Shooting Peaks, and Rescaled Amplitudes for Negative Spectral Parameters

Autonomous saddle-ray geometry, energy-to-peak inversion, full-turn and half-turn shooting peaks
and velocities, rescaled shooting amplitudes, uniform amplitude-ratio bounds, and the unstable-ray
time-map decomposition in the negative spectral regime `λ < 0` for the one-dimensional
Moore–Nehari Dirichlet problem `-u'' = λ u + a_h(x) u^p` on `(0, 1)` with `u(0) = u(1) = 0`.
Forward/backward shooting curves, asymmetric shooting solutions, and Theorem 4.1 are established
in `Papers.arxiv_2505_00431.NegativeShooting` under standard Lean axioms.

## Main declarations

* **Saddle rays and zero-energy cone**:
  `unstableRay`, `stableRay`, `setOf_nonneg_linearEnergy_eq_zero`, `unstableRay_inter_stableRay`.
* **Energy-to-peak inversion and shooting peaks/velocities**:
  `peakOfEnergy`, `peakOfEnergy_spec`, `continuousOn_peakOfEnergy`,
  `existsUnique_gt_homoclinicPeak_nonlinearHalfTime_eq`,
  `fullTurnPeak`, `halfTurnPeak`, `fullTurnVel`, `halfTurnVel`,
  `halfTurnPeak_lt_fullTurnPeak`, `halfTurnVel_lt_fullTurnVel`.
* **Rescaled amplitudes, ratio bounds, and `W^u` time-map decomposition**:
  `rescaledFullPeak`, `rescaledHalfPeak`, `rescaledHalfPeak_bounds`,
  `sqrt_neg_mul_nonlinearHalfTime_rescaled`, `exists_upper_bound_rescaledFullPeak`,
  `unstableRay_orbit_decomposition`, `strictAntiOn_nonlinearVelTime_unstable`.

## Source correspondence

Source: `LGMHZ_25.tex` (`arXiv:2505.00431`):
- Section 4 (`\label{sec4}`, eqs. `\label{d.1}`–`\label{d.5}`): `unstableRay`, `stableRay`,
  `setOf_nonneg_linearEnergy_eq_zero`, `fullTurnPeak`, `halfTurnPeak`, `fullTurnVel`,
  `halfTurnVel`.
- Section 4 (`\label{d.6}`–`\label{d.9}`): `unstableRay_orbit_decomposition`,
  `strictAntiOn_nonlinearVelTime_unstable`.
- Section 4 (`\label{d.17}`–`\label{d.18}`): `rescaledFullPeak`, `rescaledHalfPeak`,
  `rescaledHalfPeak_bounds`, `sqrt_neg_mul_nonlinearHalfTime_rescaled`,
  `exists_upper_bound_rescaledFullPeak`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2505_00431

/-! ### 1. Saddle Rays, Shooting Peaks, Rescaled Amplitudes, and `W^u` Time Split -/

section SaddleAndPeaks

/-- Unstable linear ray `{(u, v) : 0 ≤ u ∧ v = √(-λ) u}` of `-u'' = λ u` in the right half-plane
`u ≥ 0` for `λ < 0`. -/
def unstableRay (lam : ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | 0 ≤ q.1 ∧ q.2 = Real.sqrt (-lam) * q.1 }

theorem unstableRay_def (lam : ℝ) :
    unstableRay lam = { q : ℝ × ℝ | 0 ≤ q.1 ∧ q.2 = Real.sqrt (-lam) * q.1 } := by rfl

@[simp, grind =]
theorem mem_unstableRay_iff {lam : ℝ} {q : ℝ × ℝ} :
    q ∈ unstableRay lam ↔ 0 ≤ q.1 ∧ q.2 = Real.sqrt (-lam) * q.1 := by rfl

/-- Stable linear ray `{(u, v) : 0 ≤ u ∧ v = -√(-λ) u}` of `-u'' = λ u` in the right half-plane
`u ≥ 0` for `λ < 0`. -/
def stableRay (lam : ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | 0 ≤ q.1 ∧ q.2 = -Real.sqrt (-lam) * q.1 }

theorem stableRay_def (lam : ℝ) :
    stableRay lam = { q : ℝ × ℝ | 0 ≤ q.1 ∧ q.2 = -Real.sqrt (-lam) * q.1 } := by rfl

@[simp, grind =]
theorem mem_stableRay_iff {lam : ℝ} {q : ℝ × ℝ} :
    q ∈ stableRay lam ↔ 0 ≤ q.1 ∧ q.2 = -Real.sqrt (-lam) * q.1 := by rfl

/-- Decomposition of the zero-energy cone of `linearEnergy` in the right half-plane `u ≥ 0` into
the union of `unstableRay` and `stableRay` when `lam < 0`. -/
theorem setOf_nonneg_linearEnergy_eq_zero {lam : ℝ} (hlam : lam < 0) :
    { q : ℝ × ℝ | 0 ≤ q.1 ∧ linearEnergy lam q.1 q.2 = 0 } =
      unstableRay lam ∪ stableRay lam := by
  ext ⟨u, v⟩
  simp only [mem_ofPred_eq, mem_union, mem_unstableRay_iff, mem_stableRay_iff, linearEnergy_apply]
  have hsq : (Real.sqrt (-lam) * u) ^ 2 = -lam * u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hlam).le]
  constructor
  · rintro ⟨hu, hE⟩
    have hv2 : v ^ 2 = (Real.sqrt (-lam) * u) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv2 with hpos | hneg
    · exact Or.inl ⟨hu, hpos⟩
    · exact Or.inr ⟨hu, by linarith⟩
  · rintro (⟨hu, rfl⟩ | ⟨hu, rfl⟩)
    · exact ⟨hu, by linarith⟩
    · exact ⟨hu, by nlinarith [hsq]⟩

/-- For `lam < 0`, the unstable and stable rays in `u ≥ 0` intersect solely at the origin. -/
theorem unstableRay_inter_stableRay {lam : ℝ} (hlam : lam < 0) :
    unstableRay lam ∩ stableRay lam = {(0, 0)} := by
  have hω : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  ext ⟨u, v⟩
  simp only [mem_inter_iff, mem_unstableRay_iff, mem_stableRay_iff, mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_, hv1⟩, ⟨_, hv2⟩⟩
    have hu0 : u = 0 := by nlinarith
    exact ⟨hu0, by simp [hv1, hu0]⟩
  · rintro ⟨rfl, rfl⟩
    simp

private lemma nonlinearEnergy_zero_nonpos_of_le_homoclinicPeak {p lam u : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hu0 : 0 ≤ u) (hu : u ≤ homoclinicPeak p lam) :
    nonlinearEnergy p lam u 0 ≤ 0 := by
  have hp1 : 0 < p + 1 := by linarith
  rcases hu0.eq_or_lt with rfl | hpos
  · simp [nonlinearEnergy_apply, Real.zero_rpow hp1.ne']
  · have hpow : u ^ (p + 1) = u ^ 2 * u ^ (p - 1) := by
      conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
      rw [Real.rpow_add hpos, Real.rpow_two]
    have hrp : u ^ (p - 1) ≤ homoclinicPeak p lam ^ (p - 1) :=
      Real.rpow_le_rpow hpos.le hu (sub_pos.mpr hp).le
    rw [homoclinicPeak_rpow_sub_one hp hlam] at hrp
    have hcoef : lam / 2 + u ^ (p - 1) / (p + 1) ≤ 0 := by
      have hdiv := div_le_div_of_nonneg_right hrp hp1.le
      have hid : -lam * (p + 1) / 2 / (p + 1) = -lam / 2 := by field_simp [hp1.ne']
      linarith
    rw [nonlinearEnergy_apply, hpow,
      show 0 ^ 2 / 2 + lam * u ^ 2 / 2 + u ^ 2 * u ^ (p - 1) / (p + 1) =
        u ^ 2 * (lam / 2 + u ^ (p - 1) / (p + 1)) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hcoef

/-- Strict increase of `u ↦ nonlinearEnergy p lam u 0` on `[homoclinicPeak p lam, +∞)` for
`1 < p` and `lam < 0`. -/
theorem strictMonoOn_nonlinearEnergy_zero_homoclinicPeak {p lam : ℝ} (hp : 1 < p)
    (hlam : lam < 0) :
    StrictMonoOn (fun u ↦ nonlinearEnergy p lam u 0) (Ici (homoclinicPeak p lam)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hho : 0 < homoclinicPeak p lam := homoclinicPeak_pos hp hlam
  have hu₁_pos : 0 < u₁ := hho.trans_le hu₁
  have hu₂_pos : 0 < u₂ := hu₁_pos.trans hlt
  have hp1 : 0 < p + 1 := by linarith
  have hpow₁ : u₁ ^ (p + 1) = u₁ ^ 2 * u₁ ^ (p - 1) := by
    conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
    rw [Real.rpow_add hu₁_pos, Real.rpow_two]
  have hpow₂ : u₂ ^ (p + 1) = u₂ ^ 2 * u₂ ^ (p - 1) := by
    conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
    rw [Real.rpow_add hu₂_pos, Real.rpow_two]
  have hrp_ho : homoclinicPeak p lam ^ (p - 1) ≤ u₁ ^ (p - 1) :=
    Real.rpow_le_rpow hho.le hu₁ (sub_pos.mpr hp).le
  rw [homoclinicPeak_rpow_sub_one hp hlam] at hrp_ho
  have hcoef₁_nn : 0 ≤ lam / 2 + u₁ ^ (p - 1) / (p + 1) := by
    have hdiv := div_le_div_of_nonneg_right hrp_ho hp1.le
    have hid : -lam * (p + 1) / 2 / (p + 1) = -lam / 2 := by field_simp [hp1.ne']
    linarith
  have hrp_lt : u₁ ^ (p - 1) < u₂ ^ (p - 1) :=
    Real.rpow_lt_rpow hu₁_pos.le hlt (sub_pos.mpr hp)
  have hcoef_lt : lam / 2 + u₁ ^ (p - 1) / (p + 1) < lam / 2 + u₂ ^ (p - 1) / (p + 1) := by
    linarith [div_lt_div_of_pos_right hrp_lt hp1]
  have hsq_lt : u₁ ^ 2 < u₂ ^ 2 := sq_lt_sq₀ hu₁_pos.le hu₂_pos.le |>.mpr hlt
  change nonlinearEnergy p lam u₁ 0 < nonlinearEnergy p lam u₂ 0
  rw [nonlinearEnergy_apply, nonlinearEnergy_apply, hpow₁, hpow₂]
  have hid₁ : 0 ^ 2 / 2 + lam * u₁ ^ 2 / 2 + u₁ ^ 2 * u₁ ^ (p - 1) / (p + 1) =
      u₁ ^ 2 * (lam / 2 + u₁ ^ (p - 1) / (p + 1)) := by ring
  have hid₂ : 0 ^ 2 / 2 + lam * u₂ ^ 2 / 2 + u₂ ^ 2 * u₂ ^ (p - 1) / (p + 1) =
      u₂ ^ 2 * (lam / 2 + u₂ ^ (p - 1) / (p + 1)) := by ring
  rw [hid₁, hid₂]
  exact (mul_le_mul_of_nonneg_right hsq_lt.le hcoef₁_nn).trans_lt
    (mul_lt_mul_of_pos_left hcoef_lt (sq_pos_of_pos hu₂_pos))

private lemma continuousOn_nonlinearEnergy_zero {p lam : ℝ} (hp : 1 < p) :
    ContinuousOn (fun u : ℝ ↦ nonlinearEnergy p lam u 0) (Ici 0) := by
  have heq : (fun u : ℝ ↦ nonlinearEnergy p lam u 0) =
      fun u ↦ lam * u ^ 2 / 2 + u ^ (p + 1) / (p + 1) := by
    ext u; simp [nonlinearEnergy_apply]
  rw [heq]
  exact ((continuousOn_const.mul (continuousOn_id.pow 2)).div_const 2).add
    ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).div_const (p + 1))

private lemma tendsto_nonlinearEnergy_zero_atTop {p lam : ℝ} (hp : 1 < p) :
    Tendsto (fun u : ℝ ↦ nonlinearEnergy p lam u 0) atTop atTop := by
  have hfac : Tendsto (fun r : ℝ ↦ lam / 2 + r ^ (p - 1) / (p + 1)) atTop atTop :=
    tendsto_atTop_add_const_left _ (lam / 2)
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).atTop_div_const (by linarith : 0 < p + 1))
  refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  filter_upwards [eventually_gt_atTop 0, hfac.eventually_ge_atTop 1] with r hr hge1
  have hpow : r ^ (p + 1) = r ^ 2 * r ^ (p - 1) := by
    conv_lhs => rw [show p + 1 = (2 : ℝ) + (p - 1) by ring]
    rw [Real.rpow_add hr, Real.rpow_two]
  change r ^ 2 ≤ nonlinearEnergy p lam r 0
  rw [nonlinearEnergy_apply, hpow, zero_pow two_ne_zero,
    show 0 / 2 + lam * r ^ 2 / 2 + r ^ 2 * r ^ (p - 1) / (p + 1) =
      r ^ 2 * (lam / 2 + r ^ (p - 1) / (p + 1)) by ring]
  nlinarith [sq_nonneg r]

/-- Positive peak amplitude `u ≥ homoclinicPeak p lam` associated with nonlinear energy `E ≥ 0`
when `1 < p` and `lam < 0`, defined as `sSup { u ≥ 0 | nonlinearEnergy p lam u 0 ≤ E }`. -/
def peakOfEnergy (p lam E : ℝ) : ℝ :=
  sSup { u : ℝ | 0 ≤ u ∧ nonlinearEnergy p lam u 0 ≤ E }

theorem peakOfEnergy_def (p lam E : ℝ) :
    peakOfEnergy p lam E = sSup { u : ℝ | 0 ≤ u ∧ nonlinearEnergy p lam u 0 ≤ E } := by rfl

private lemma exists_ge_homoclinicPeak_nonlinearEnergy_eq {p lam E : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hE : 0 ≤ E) :
    ∃ u ≥ homoclinicPeak p lam, nonlinearEnergy p lam u 0 = E := by
  have hho : 0 < homoclinicPeak p lam := homoclinicPeak_pos hp hlam
  have hg_ho : nonlinearEnergy p lam (homoclinicPeak p lam) 0 = 0 :=
    nonlinearEnergy_homoclinicPeak_zero hp hlam
  obtain ⟨B, hB_ge, hB_gt⟩ :=
    (((tendsto_nonlinearEnergy_zero_atTop (lam := lam) hp).eventually
      (eventually_ge_atTop E)).and (eventually_gt_atTop (homoclinicPeak p lam))).exists
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hB_gt.le
    ((continuousOn_nonlinearEnergy_zero hp).mono fun _ hx ↦ hho.le.trans hx.1)
    ⟨by linarith, hB_ge⟩
  exact ⟨u, hu_mem.1, hu_eq⟩

private lemma setOf_nonlinearEnergy_zero_le_eq_Icc {p lam E u : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hu_ho : homoclinicPeak p lam ≤ u)
    (hu_eq : nonlinearEnergy p lam u 0 = E) :
    { r : ℝ | 0 ≤ r ∧ nonlinearEnergy p lam r 0 ≤ E } = Icc 0 u := by
  have hE : 0 ≤ E := by
    have h0 := nonlinearEnergy_homoclinicPeak_zero hp hlam
    have hle : nonlinearEnergy p lam (homoclinicPeak p lam) 0 ≤ nonlinearEnergy p lam u 0 :=
      (strictMonoOn_nonlinearEnergy_zero_homoclinicPeak hp hlam).monotoneOn le_rfl hu_ho hu_ho
    linarith
  ext r
  simp only [mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨hr0, hrE⟩
    refine ⟨hr0, ?_⟩
    by_contra hgt
    push Not at hgt
    have hlt := strictMonoOn_nonlinearEnergy_zero_homoclinicPeak hp hlam hu_ho
      (hu_ho.trans hgt.le) hgt
    linarith
  · rintro ⟨hr0, hru⟩
    refine ⟨hr0, ?_⟩
    rcases le_total r (homoclinicPeak p lam) with hle | hge
    · exact (nonlinearEnergy_zero_nonpos_of_le_homoclinicPeak hp hlam hr0 hle).trans hE
    · rw [← hu_eq]
      exact (strictMonoOn_nonlinearEnergy_zero_homoclinicPeak hp hlam).monotoneOn hge hu_ho hru

/-- Uniqueness characterization of `peakOfEnergy`: any `u ≥ homoclinicPeak p lam` with
`nonlinearEnergy p lam u 0 = E` equals `peakOfEnergy p lam E`. -/
theorem eq_peakOfEnergy_of_nonlinearEnergy_eq {p lam E u : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hu_ho : homoclinicPeak p lam ≤ u)
    (hu_eq : nonlinearEnergy p lam u 0 = E) :
    peakOfEnergy p lam E = u := by
  have hu0 : 0 ≤ u := (homoclinicPeak_pos hp hlam).le.trans hu_ho
  rw [peakOfEnergy_def, setOf_nonlinearEnergy_zero_le_eq_Icc hp hlam hu_ho hu_eq]
  exact csSup_Icc hu0

/-- Defining specification of `peakOfEnergy`: for `0 ≤ E`, `homoclinicPeak p lam ≤ peakOfEnergy`
and `nonlinearEnergy p lam (peakOfEnergy p lam E) 0 = E`. -/
theorem peakOfEnergy_spec {p lam E : ℝ} (hp : 1 < p) (hlam : lam < 0) (hE : 0 ≤ E) :
    homoclinicPeak p lam ≤ peakOfEnergy p lam E ∧
      nonlinearEnergy p lam (peakOfEnergy p lam E) 0 = E := by
  obtain ⟨u, hu_ho, hu_eq⟩ := exists_ge_homoclinicPeak_nonlinearEnergy_eq hp hlam hE
  rw [eq_peakOfEnergy_of_nonlinearEnergy_eq hp hlam hu_ho hu_eq]
  exact ⟨hu_ho, hu_eq⟩

theorem peakOfEnergy_zero {p lam : ℝ} (hp : 1 < p) (hlam : lam < 0) :
    peakOfEnergy p lam 0 = homoclinicPeak p lam :=
  eq_peakOfEnergy_of_nonlinearEnergy_eq hp hlam le_rfl
    (nonlinearEnergy_homoclinicPeak_zero hp hlam)

theorem peakOfEnergy_gt_of_pos {p lam E : ℝ} (hp : 1 < p) (hlam : lam < 0) (hE : 0 < E) :
    homoclinicPeak p lam < peakOfEnergy p lam E := by
  obtain ⟨hle, heq⟩ := peakOfEnergy_spec hp hlam hE.le
  refine lt_of_le_of_ne hle fun h ↦ ?_
  rw [← h, nonlinearEnergy_homoclinicPeak_zero hp hlam] at heq
  linarith

theorem peakOfEnergy_pos {p lam E : ℝ} (hp : 1 < p) (hlam : lam < 0) (hE : 0 ≤ E) :
    0 < peakOfEnergy p lam E :=
  (homoclinicPeak_pos hp hlam).trans_le (peakOfEnergy_spec hp hlam hE).1

theorem strictMonoOn_peakOfEnergy {p lam : ℝ} (hp : 1 < p) (hlam : lam < 0) :
    StrictMonoOn (peakOfEnergy p lam) (Ici 0) := by
  intro E₁ hE₁ E₂ hE₂ hlt
  obtain ⟨hu₁, he₁⟩ := peakOfEnergy_spec hp hlam hE₁
  obtain ⟨hu₂, he₂⟩ := peakOfEnergy_spec hp hlam hE₂
  exact ((strictMonoOn_nonlinearEnergy_zero_homoclinicPeak hp hlam).lt_iff_lt hu₁ hu₂).mp
    (by linarith)

/-- Continuity of `E ↦ peakOfEnergy p lam E` on `[0, +∞)` for `1 < p` and `lam < 0`. -/
theorem continuousOn_peakOfEnergy {p lam : ℝ} (hp : 1 < p) (hlam : lam < 0) :
    ContinuousOn (peakOfEnergy p lam) (Ici 0) :=
  ODE.strictMono_inv_continuousOn
    (strictMonoOn_nonlinearEnergy_zero_homoclinicPeak hp hlam)
    (fun _ hE ↦ (peakOfEnergy_spec hp hlam hE).1)
    (fun _ hE ↦ (peakOfEnergy_spec hp hlam hE).2)
    (convex_Ici _)

/-- For `1 < p`, `lam < 0`, and any target quarter-period `t > 0`, there exists a unique peak
`u > homoclinicPeak p lam` solving `nonlinearHalfTime p lam u = t`. -/
theorem existsUnique_gt_homoclinicPeak_nonlinearHalfTime_eq {p lam t : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (ht : 0 < t) :
    ∃! u : ℝ, homoclinicPeak p lam < u ∧ nonlinearHalfTime p lam u = t := by
  have hho : 0 < homoclinicPeak p lam := homoclinicPeak_pos hp hlam
  have hcont : ContinuousOn (nonlinearHalfTime p lam) (Ioi (homoclinicPeak p lam)) :=
    (continuousOn_nonlinearHalfTime hp).mono fun _ hu ↦ ⟨hho.trans hu, Or.inr hu⟩
  obtain ⟨u₁, hu₁_ge, hu₁_gt⟩ :=
    (((tendsto_nonlinearHalfTime_nhdsGT_homoclinicPeak hp hlam).eventually
      (eventually_ge_atTop t)).and self_mem_nhdsWithin).exists
  obtain ⟨u₂, hu₂_lt, hu₂_gt⟩ :=
    (((tendsto_nonlinearHalfTime_atTop (lam := lam) hp).eventually (gt_mem_nhds ht)).and
      (eventually_gt_atTop (homoclinicPeak p lam))).exists
  have hex : ∃ u, homoclinicPeak p lam < u ∧ nonlinearHalfTime p lam u = t := by
    rcases le_total u₁ u₂ with h12 | h21
    · obtain ⟨u, hu, heq⟩ := intermediate_value_Icc' h12
        (hcont.mono fun _ hx ↦ hu₁_gt.trans_le hx.1) ⟨hu₂_lt.le, hu₁_ge⟩
      exact ⟨u, hu₁_gt.trans_le hu.1, heq⟩
    · obtain ⟨u, hu, heq⟩ := intermediate_value_Icc h21
        (hcont.mono fun _ hx ↦ hu₂_gt.trans_le hx.1) ⟨hu₂_lt.le, hu₁_ge⟩
      exact ⟨u, hu₂_gt.trans_le hu.1, heq⟩
  obtain ⟨u, hu_gt, hu_eq⟩ := hex
  refine ⟨u, ⟨hu_gt, hu_eq⟩, fun v ⟨hv_gt, hv_eq⟩ ↦ ?_⟩
  have hanti := strictAntiOn_nonlinearHalfTime (lam := lam) hp
  rcases lt_trichotomy v u with hlt | rfl | hgt
  · exfalso
    have := hanti ⟨hho.trans hv_gt, Or.inr hv_gt⟩ ⟨hho.trans hu_gt, Or.inr hu_gt⟩ hlt
    linarith
  · rfl
  · exfalso
    have := hanti ⟨hho.trans hu_gt, Or.inr hu_gt⟩ ⟨hho.trans hv_gt, Or.inr hv_gt⟩ hgt
    linarith

/-- Full-half-lobe shooting peak `u₀ > homoclinicPeak p lam` for `1 < p`, `lam < 0`, and
`h ∈ (0, 1)`, characterized by `2 * nonlinearHalfTime p lam u₀ = (1 - h) / 2` (extended by `0`
outside that parameter domain). -/
def fullTurnPeak (p lam h : ℝ) : ℝ :=
  if hdom : 1 < p ∧ lam < 0 ∧ h ∈ Ioo (0 : ℝ) 1 then
    (existsUnique_gt_homoclinicPeak_nonlinearHalfTime_eq hdom.1 hdom.2.1
      (by linarith [hdom.2.2.2] : 0 < (1 - h) / 4)).choose
  else 0

theorem fullTurnPeak_def (p lam h : ℝ) :
    fullTurnPeak p lam h =
      if hdom : 1 < p ∧ lam < 0 ∧ h ∈ Ioo (0 : ℝ) 1 then
        (existsUnique_gt_homoclinicPeak_nonlinearHalfTime_eq hdom.1 hdom.2.1
          (by linarith [hdom.2.2.2] : 0 < (1 - h) / 4)).choose
      else 0 := by rfl

/-- Defining specification of `fullTurnPeak`: `homoclinicPeak p lam < fullTurnPeak p lam h` and
`2 * nonlinearHalfTime p lam (fullTurnPeak p lam h) = (1 - h) / 2`. -/
theorem fullTurnPeak_spec {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    homoclinicPeak p lam < fullTurnPeak p lam h ∧
      2 * nonlinearHalfTime p lam (fullTurnPeak p lam h) = (1 - h) / 2 := by
  have hdom : 1 < p ∧ lam < 0 ∧ h ∈ Ioo (0 : ℝ) 1 := ⟨hp, hlam, hh⟩
  rw [fullTurnPeak_def]; split_ifs
  obtain ⟨hgt, heq⟩ := (existsUnique_gt_homoclinicPeak_nonlinearHalfTime_eq hdom.1 hdom.2.1
    (by linarith [hh.2] : 0 < (1 - h) / 4)).choose_spec.1
  exact ⟨hgt, by linarith⟩

theorem nonlinearHalfTime_fullTurnPeak {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    nonlinearHalfTime p lam (fullTurnPeak p lam h) = (1 - h) / 4 := by
  linarith [(fullTurnPeak_spec hp hlam hh).2]

theorem fullTurnPeak_pos {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) :
    0 < fullTurnPeak p lam h :=
  (homoclinicPeak_pos hp hlam).trans (fullTurnPeak_spec hp hlam hh).1

/-- Uniqueness of `fullTurnPeak`: any `u > homoclinicPeak p lam` with
`2 * nonlinearHalfTime p lam u = (1 - h) / 2` equals `fullTurnPeak p lam h`. -/
theorem eq_fullTurnPeak_of_two_mul_nonlinearHalfTime {p lam h u : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) (hu : homoclinicPeak p lam < u)
    (ht : 2 * nonlinearHalfTime p lam u = (1 - h) / 2) :
    u = fullTurnPeak p lam h := by
  have hdom : 1 < p ∧ lam < 0 ∧ h ∈ Ioo (0 : ℝ) 1 := ⟨hp, hlam, hh⟩
  rw [fullTurnPeak_def]; split_ifs
  exact (existsUnique_gt_homoclinicPeak_nonlinearHalfTime_eq hdom.1 hdom.2.1
    (by linarith [hh.2] : 0 < (1 - h) / 4)).choose_spec.2 u ⟨hu, by linarith⟩

/-- Quarter-lobe shooting peak `u₁ > homoclinicPeak p lam` for `1 < p`, `lam < 0`, and
`h ∈ (0, 1)`, characterized by `nonlinearHalfTime p lam u₁ = (1 - h) / 2` (extended by `0`
outside that parameter domain). -/
def halfTurnPeak (p lam h : ℝ) : ℝ :=
  if hdom : 1 < p ∧ lam < 0 ∧ h ∈ Ioo (0 : ℝ) 1 then
    (existsUnique_gt_homoclinicPeak_nonlinearHalfTime_eq hdom.1 hdom.2.1
      (by linarith [hdom.2.2.2] : 0 < (1 - h) / 2)).choose
  else 0

theorem halfTurnPeak_def (p lam h : ℝ) :
    halfTurnPeak p lam h =
      if hdom : 1 < p ∧ lam < 0 ∧ h ∈ Ioo (0 : ℝ) 1 then
        (existsUnique_gt_homoclinicPeak_nonlinearHalfTime_eq hdom.1 hdom.2.1
          (by linarith [hdom.2.2.2] : 0 < (1 - h) / 2)).choose
      else 0 := by rfl

/-- Defining specification of `halfTurnPeak`: `homoclinicPeak p lam < halfTurnPeak p lam h` and
`nonlinearHalfTime p lam (halfTurnPeak p lam h) = (1 - h) / 2`. -/
theorem halfTurnPeak_spec {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    homoclinicPeak p lam < halfTurnPeak p lam h ∧
      nonlinearHalfTime p lam (halfTurnPeak p lam h) = (1 - h) / 2 := by
  have hdom : 1 < p ∧ lam < 0 ∧ h ∈ Ioo (0 : ℝ) 1 := ⟨hp, hlam, hh⟩
  rw [halfTurnPeak_def]; split_ifs
  exact (existsUnique_gt_homoclinicPeak_nonlinearHalfTime_eq hdom.1 hdom.2.1
    (by linarith [hh.2] : 0 < (1 - h) / 2)).choose_spec.1

theorem halfTurnPeak_pos {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) :
    0 < halfTurnPeak p lam h :=
  (homoclinicPeak_pos hp hlam).trans (halfTurnPeak_spec hp hlam hh).1

/-- Uniqueness of `halfTurnPeak`: any `u > homoclinicPeak p lam` with
`nonlinearHalfTime p lam u = (1 - h) / 2` equals `halfTurnPeak p lam h`. -/
theorem eq_halfTurnPeak_of_nonlinearHalfTime {p lam h u : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hh : h ∈ Ioo (0 : ℝ) 1) (hu : homoclinicPeak p lam < u)
    (ht : nonlinearHalfTime p lam u = (1 - h) / 2) :
    u = halfTurnPeak p lam h := by
  have hdom : 1 < p ∧ lam < 0 ∧ h ∈ Ioo (0 : ℝ) 1 := ⟨hp, hlam, hh⟩
  rw [halfTurnPeak_def]; split_ifs
  exact (existsUnique_gt_homoclinicPeak_nonlinearHalfTime_eq hdom.1 hdom.2.1
    (by linarith [hh.2] : 0 < (1 - h) / 2)).choose_spec.2 u ⟨hu, ht⟩

/-- Strict ordering `halfTurnPeak p lam h < fullTurnPeak p lam h` for `1 < p`, `lam < 0`, and
`h ∈ (0, 1)`. -/
theorem halfTurnPeak_lt_fullTurnPeak {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    halfTurnPeak p lam h < fullTurnPeak p lam h := by
  obtain ⟨hu₁, ht₁⟩ := halfTurnPeak_spec hp hlam hh
  obtain ⟨hu₀, _⟩ := fullTurnPeak_spec hp hlam hh
  have ht₀ := nonlinearHalfTime_fullTurnPeak hp hlam hh
  have hanti := strictAntiOn_nonlinearHalfTime (lam := lam) hp
  by_contra hge
  push Not at hge
  rcases hge.eq_or_lt with heq | hlt
  · rw [heq, ht₁] at ht₀; linarith [hh.2]
  · have := hanti ⟨fullTurnPeak_pos hp hlam hh, Or.inr hu₀⟩
      ⟨halfTurnPeak_pos hp hlam hh, Or.inr hu₁⟩ hlt
    linarith [hh.2]

/-- Initial shooting velocity `v₀ > 0` associated with `fullTurnPeak p lam h`, satisfying
`v₀ ^ 2 / 2 = nonlinearEnergy p lam (fullTurnPeak p lam h) 0`. -/
def fullTurnVel (p lam h : ℝ) : ℝ :=
  Real.sqrt (2 * nonlinearEnergy p lam (fullTurnPeak p lam h) 0)

theorem fullTurnVel_def (p lam h : ℝ) :
    fullTurnVel p lam h =
      Real.sqrt (2 * nonlinearEnergy p lam (fullTurnPeak p lam h) 0) := by rfl

/-- Initial shooting velocity `v₁ > 0` associated with `halfTurnPeak p lam h`, satisfying
`v₁ ^ 2 / 2 = nonlinearEnergy p lam (halfTurnPeak p lam h) 0`. -/
def halfTurnVel (p lam h : ℝ) : ℝ :=
  Real.sqrt (2 * nonlinearEnergy p lam (halfTurnPeak p lam h) 0)

theorem halfTurnVel_def (p lam h : ℝ) :
    halfTurnVel p lam h =
      Real.sqrt (2 * nonlinearEnergy p lam (halfTurnPeak p lam h) 0) := by rfl

private lemma nonlinearEnergy_zero_pos_of_gt_homoclinicPeak {p lam u : ℝ} (hp : 1 < p)
    (hlam : lam < 0) (hu : homoclinicPeak p lam < u) :
    0 < nonlinearEnergy p lam u 0 := by
  have h0 := nonlinearEnergy_homoclinicPeak_zero hp hlam
  have hlt : nonlinearEnergy p lam (homoclinicPeak p lam) 0 < nonlinearEnergy p lam u 0 :=
    strictMonoOn_nonlinearEnergy_zero_homoclinicPeak hp hlam le_rfl hu.le hu
  linarith

/-- Positivity and energy identity for `fullTurnVel`. -/
theorem fullTurnVel_spec {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    0 < fullTurnVel p lam h ∧
      fullTurnVel p lam h ^ 2 / 2 = nonlinearEnergy p lam (fullTurnPeak p lam h) 0 := by
  have hE : 0 < nonlinearEnergy p lam (fullTurnPeak p lam h) 0 :=
    nonlinearEnergy_zero_pos_of_gt_homoclinicPeak hp hlam (fullTurnPeak_spec hp hlam hh).1
  rw [fullTurnVel_def]
  exact ⟨Real.sqrt_pos.mpr (by linarith), by rw [Real.sq_sqrt (by linarith)]; ring⟩

/-- Positivity and energy identity for `halfTurnVel`. -/
theorem halfTurnVel_spec {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    0 < halfTurnVel p lam h ∧
      halfTurnVel p lam h ^ 2 / 2 = nonlinearEnergy p lam (halfTurnPeak p lam h) 0 := by
  have hE : 0 < nonlinearEnergy p lam (halfTurnPeak p lam h) 0 :=
    nonlinearEnergy_zero_pos_of_gt_homoclinicPeak hp hlam (halfTurnPeak_spec hp hlam hh).1
  rw [halfTurnVel_def]
  exact ⟨Real.sqrt_pos.mpr (by linarith), by rw [Real.sq_sqrt (by linarith)]; ring⟩

theorem peakOfEnergy_fullTurnVel {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    peakOfEnergy p lam (fullTurnVel p lam h ^ 2 / 2) = fullTurnPeak p lam h :=
  eq_peakOfEnergy_of_nonlinearEnergy_eq hp hlam (fullTurnPeak_spec hp hlam hh).1.le
    (fullTurnVel_spec hp hlam hh).2.symm

theorem peakOfEnergy_halfTurnVel {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    peakOfEnergy p lam (halfTurnVel p lam h ^ 2 / 2) = halfTurnPeak p lam h :=
  eq_peakOfEnergy_of_nonlinearEnergy_eq hp hlam (halfTurnPeak_spec hp hlam hh).1.le
    (halfTurnVel_spec hp hlam hh).2.symm

/-- Strict ordering `halfTurnVel p lam h < fullTurnVel p lam h` for `1 < p`, `lam < 0`, and
`h ∈ (0, 1)`. -/
theorem halfTurnVel_lt_fullTurnVel {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    halfTurnVel p lam h < fullTurnVel p lam h := by
  rw [halfTurnVel_def, fullTurnVel_def]
  have hE₁ : 0 < nonlinearEnergy p lam (halfTurnPeak p lam h) 0 :=
    nonlinearEnergy_zero_pos_of_gt_homoclinicPeak hp hlam (halfTurnPeak_spec hp hlam hh).1
  have hlt := strictMonoOn_nonlinearEnergy_zero_homoclinicPeak hp hlam
    (halfTurnPeak_spec hp hlam hh).1.le (fullTurnPeak_spec hp hlam hh).1.le
    (halfTurnPeak_lt_fullTurnPeak hp hlam hh)
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith)

/-- Rescaled full-turn amplitude `κ₀(λ) = u₀ (-λ)^{-1 / (p - 1)}`. -/
def rescaledFullPeak (p lam h : ℝ) : ℝ :=
  fullTurnPeak p lam h * (-lam) ^ (-1 / (p - 1))

theorem rescaledFullPeak_def :
    rescaledFullPeak = fun p lam h ↦ fullTurnPeak p lam h * (-lam) ^ (-1 / (p - 1)) := by rfl

@[simp, grind =]
theorem rescaledFullPeak_apply (p lam h : ℝ) :
    rescaledFullPeak p lam h = fullTurnPeak p lam h * (-lam) ^ (-1 / (p - 1)) := by rfl

/-- Rescaled quarter-turn amplitude `κ₁(λ) = u₁ (-λ)^{-1 / (p - 1)}`. -/
def rescaledHalfPeak (p lam h : ℝ) : ℝ :=
  halfTurnPeak p lam h * (-lam) ^ (-1 / (p - 1))

theorem rescaledHalfPeak_def :
    rescaledHalfPeak = fun p lam h ↦ halfTurnPeak p lam h * (-lam) ^ (-1 / (p - 1)) := by rfl

@[simp, grind =]
theorem rescaledHalfPeak_apply (p lam h : ℝ) :
    rescaledHalfPeak p lam h = halfTurnPeak p lam h * (-lam) ^ (-1 / (p - 1)) := by rfl

/-- Ordering and homoclinic lower bound `((p + 1) / 2) ^ (1 / (p - 1)) < κ₁(λ) < κ₀(λ)` for the
rescaled shooting amplitudes when `1 < p`, `lam < 0`, and `h ∈ (0, 1)`. -/
theorem rescaledHalfPeak_bounds {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    ((p + 1) / 2) ^ (1 / (p - 1)) < rescaledHalfPeak p lam h ∧
      rescaledHalfPeak p lam h < rescaledFullPeak p lam h := by
  have hnl : 0 < -lam := neg_pos.mpr hlam
  have hfac : 0 < (-lam) ^ (-1 / (p - 1)) := Real.rpow_pos_of_pos hnl _
  have hho_scale : homoclinicPeak p lam * (-lam) ^ (-1 / (p - 1)) =
      ((p + 1) / 2) ^ (1 / (p - 1)) := by
    rw [homoclinicPeak_apply, show -lam * (p + 1) / 2 = (-lam) * ((p + 1) / 2) by ring,
      Real.mul_rpow hnl.le (by positivity)]
    have hmul : (-lam) ^ (1 / (p - 1)) * (-lam) ^ (-1 / (p - 1)) = 1 := by
      rw [← Real.rpow_add hnl, show 1 / (p - 1) + -1 / (p - 1) = 0 by ring, Real.rpow_zero]
    calc (-lam) ^ (1 / (p - 1)) * ((p + 1) / 2) ^ (1 / (p - 1)) * (-lam) ^ (-1 / (p - 1))
        = ((p + 1) / 2) ^ (1 / (p - 1)) *
            ((-lam) ^ (1 / (p - 1)) * (-lam) ^ (-1 / (p - 1))) := by ring
      _ = ((p + 1) / 2) ^ (1 / (p - 1)) := by rw [hmul, mul_one]
  refine ⟨?_, ?_⟩
  · rw [← hho_scale, rescaledHalfPeak_apply]
    exact mul_lt_mul_of_pos_right (halfTurnPeak_spec hp hlam hh).1 hfac
  · rw [rescaledHalfPeak_apply, rescaledFullPeak_apply]
    exact mul_lt_mul_of_pos_right (halfTurnPeak_lt_fullTurnPeak hp hlam hh) hfac

/-- Rescaled quadrature identities `(1 - h) / 2 * √(-λ) = ∫_0^1 (√(s² - 1 + ...))⁻¹ ds` for
`rescaledHalfPeak` and `rescaledFullPeak`. -/
theorem sqrt_neg_mul_nonlinearHalfTime_rescaled {p lam h : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (hh : h ∈ Ioo (0 : ℝ) 1) :
    (1 - h) / 2 * Real.sqrt (-lam) =
        (∫ s in (0 : ℝ)..1,
          (Real.sqrt (s ^ 2 - 1 +
            2 / (p + 1) * rescaledHalfPeak p lam h ^ (p - 1) * (1 - s ^ (p + 1))))⁻¹) ∧
      (1 - h) / 2 * Real.sqrt (-lam) =
        2 * ∫ s in (0 : ℝ)..1,
          (Real.sqrt (s ^ 2 - 1 +
            2 / (p + 1) * rescaledFullPeak p lam h ^ (p - 1) * (1 - s ^ (p + 1))))⁻¹ := by
  have hnl : 0 < -lam := neg_pos.mpr hlam
  have hsq : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr hnl
  have hscale : ∀ u : ℝ, 0 < u →
      Real.sqrt (-lam) * nonlinearHalfTime p lam u =
        ∫ s in (0 : ℝ)..1,
          (Real.sqrt (s ^ 2 - 1 +
            2 / (p + 1) * (u * (-lam) ^ (-1 / (p - 1))) ^ (p - 1) * (1 - s ^ (p + 1))))⁻¹ := by
    intro u hu
    rw [nonlinearHalfTime_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hrp : (u * (-lam) ^ (-1 / (p - 1))) ^ (p - 1) = u ^ (p - 1) / (-lam) := by
      rw [Real.mul_rpow hu.le (Real.rpow_nonneg hnl.le _),
        ← Real.rpow_mul hnl.le, show -1 / (p - 1) * (p - 1) = -1 by
          field_simp [(sub_pos.mpr hp).ne'],
        Real.rpow_neg_one, div_eq_mul_inv]
    have hker : nonlinearKernel p lam u s =
        (-lam) * (s ^ 2 - 1 +
          2 / (p + 1) * (u * (-lam) ^ (-1 / (p - 1))) ^ (p - 1) * (1 - s ^ (p + 1))) := by
      rw [nonlinearKernel_apply, hrp]
      field_simp [hlam.ne]
      ring
    rw [hker, Real.sqrt_mul hnl.le, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul]
  have h1 := hscale (halfTurnPeak p lam h) (halfTurnPeak_pos hp hlam hh)
  have h0 := hscale (fullTurnPeak p lam h) (fullTurnPeak_pos hp hlam hh)
  rw [(halfTurnPeak_spec hp hlam hh).2] at h1
  rw [nonlinearHalfTime_fullTurnPeak hp hlam hh] at h0
  refine ⟨by rw [← rescaledHalfPeak_apply] at h1; linarith, ?_⟩
  rw [← rescaledFullPeak_apply] at h0
  linarith

private lemma nonlinearHalfTime_le_pi_div_two_sqrt {p lam u₀ : ℝ} (hp : 1 < p) (hu₀ : 0 < u₀)
    (hdom : 0 ≤ lam ∨ homoclinicPeak p lam < u₀) :
    nonlinearHalfTime p lam u₀ ≤
      Real.pi / (2 * Real.sqrt (lam + 2 / (p + 1) * u₀ ^ (p - 1))) := by
  let C : ℝ := lam + 2 / (p + 1) * u₀ ^ (p - 1)
  have hC : 0 < C := nonlinearKernel_peak_coeff_pos hp hu₀ hdom
  have hi := intervalIntegrable_inv_sqrt_nonlinearKernel hp hu₀ hdom le_rfl zero_le_one
  have hdom_i : IntervalIntegrable (fun s ↦ (Real.sqrt C)⁻¹ * (Real.sqrt (1 - s ^ 2))⁻¹)
      volume 0 1 := intervalIntegrable_inv_sqrt_one_sub_sq_01.const_mul _
  have hisin : ∫ s in (0 : ℝ)..1, (Real.sqrt (1 - s ^ 2))⁻¹ = Real.pi / 2 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      Real.continuous_arcsin.continuousOn
      (fun s hs ↦ by simpa [one_div] using Real.hasDerivAt_arcsin (by linarith [hs.1]) hs.2.ne)
      intervalIntegrable_inv_sqrt_one_sub_sq_01
  rw [nonlinearHalfTime_def]
  calc ∫ s in (0 : ℝ)..1, (Real.sqrt (nonlinearKernel p lam u₀ s))⁻¹
      ≤ ∫ s in (0 : ℝ)..1, (Real.sqrt C)⁻¹ * (Real.sqrt (1 - s ^ 2))⁻¹ := by
        refine intervalIntegral.integral_mono_ae_restrict zero_le_one hi hdom_i ?_
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with s hs hmem
        have hlt_s : s < 1 := lt_of_le_of_ne hmem.2 hs
        rw [← mul_inv, ← Real.sqrt_mul hC.le]
        exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hC (by nlinarith [hmem.1, hlt_s])))
          (Real.sqrt_le_sqrt (nonlinearKernel_lb_of_one_lt hp hu₀ ⟨hmem.1, hlt_s.le⟩))
    _ = Real.pi / (2 * Real.sqrt C) := by
        rw [intervalIntegral.integral_const_mul, hisin]; ring

/-- Uniform upper bound on `rescaledFullPeak p lam h` and the ratio
`fullTurnPeak p lam h / halfTurnPeak p lam h` for all `lam ≤ lamStar < 0`. -/
theorem exists_upper_bound_rescaledFullPeak {p h lamStar : ℝ} (hp : 1 < p)
    (hh : h ∈ Ioo (0 : ℝ) 1) (hlamStar : lamStar < 0) :
    ∃ M > 0, ∀ lam ≤ lamStar,
      rescaledFullPeak p lam h < M ∧
        fullTurnPeak p lam h / halfTurnPeak p lam h <
          M * (2 / (p + 1)) ^ (1 / (p - 1)) := by
  have hp1 : 0 < p + 1 := by linarith
  have hns : 0 < -lamStar := neg_pos.mpr hlamStar
  let P₀ : ℝ := (2 * Real.pi / (1 - h)) ^ 2
  let B : ℝ := (p + 1) / 2 * (1 + P₀ / (-lamStar))
  have hB_pos : 0 < B := by dsimp [B, P₀]; positivity
  let M : ℝ := B ^ (1 / (p - 1)) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM_pos, fun lam hle ↦ ?_⟩
  have hlam : lam < 0 := hle.trans_lt hlamStar
  have hnl : 0 < -lam := neg_pos.mpr hlam
  let u₀ := fullTurnPeak p lam h
  have hu₀_pos : 0 < u₀ := fullTurnPeak_pos hp hlam hh
  have hu₀_ho : homoclinicPeak p lam < u₀ := (fullTurnPeak_spec hp hlam hh).1
  have hT_eq : nonlinearHalfTime p lam u₀ = (1 - h) / 4 := nonlinearHalfTime_fullTurnPeak hp hlam hh
  let C : ℝ := lam + 2 / (p + 1) * u₀ ^ (p - 1)
  have hC_pos : 0 < C := nonlinearKernel_peak_coeff_pos hp hu₀_pos (Or.inr hu₀_ho)
  have hT_ub : (1 - h) / 4 ≤ Real.pi / (2 * Real.sqrt C) := by
    rw [← hT_eq]; exact nonlinearHalfTime_le_pi_div_two_sqrt hp hu₀_pos (Or.inr hu₀_ho)
  have hsqC_le : Real.sqrt C ≤ 2 * Real.pi / (1 - h) := by
    have hsqC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC_pos
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hT_ub
    rw [le_div_iff₀ (sub_pos.mpr hh.2)]; linarith
  have hC_le : C ≤ P₀ :=
    Real.sq_sqrt hC_pos.le ▸ pow_le_pow_left₀ (Real.sqrt_nonneg C) hsqC_le 2
  have hκ_pos : 0 < rescaledFullPeak p lam h :=
    mul_pos hu₀_pos (Real.rpow_pos_of_pos hnl _)
  have hκ_pow : rescaledFullPeak p lam h ^ (p - 1) = u₀ ^ (p - 1) / (-lam) := by
    rw [rescaledFullPeak_apply, Real.mul_rpow hu₀_pos.le (Real.rpow_nonneg hnl.le _),
      ← Real.rpow_mul hnl.le, show -1 / (p - 1) * (p - 1) = -1 by
        field_simp [(sub_pos.mpr hp).ne'],
      Real.rpow_neg_one, div_eq_mul_inv]
  have hκ_pow_le : rescaledFullPeak p lam h ^ (p - 1) ≤ B := by
    have hdiv_le : P₀ / (-lam) ≤ P₀ / (-lamStar) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hns (by linarith)
    have hu_le : 2 / (p + 1) * u₀ ^ (p - 1) ≤ -lam + P₀ := by dsimp [C] at hC_le; linarith
    have h1 : 2 / (p + 1) * (u₀ ^ (p - 1) / (-lam)) ≤ 1 + P₀ / (-lam) := by
      have := div_le_div_of_nonneg_right hu_le hnl.le
      rwa [add_div, div_self hnl.ne', mul_div_assoc] at this
    rw [hκ_pow]
    dsimp [B]
    have hm := mul_le_mul_of_nonneg_left (h1.trans (add_le_add_right hdiv_le 1))
      (div_nonneg hp1.le zero_le_two)
    have hid : (p + 1) / 2 * (2 / (p + 1) * (u₀ ^ (p - 1) / -lam)) = u₀ ^ (p - 1) / -lam := by
      field_simp [hp1.ne']
    rwa [hid] at hm
  have hκ_lt_M : rescaledFullPeak p lam h < M := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hκ_pos.le _) hκ_pow_le
      (div_pos one_pos (sub_pos.mpr hp)).le
    rw [← Real.rpow_mul hκ_pos.le, mul_one_div_cancel (sub_pos.mpr hp).ne', Real.rpow_one] at hr
    dsimp [M]; linarith
  refine ⟨hκ_lt_M, ?_⟩
  have hfac_pos : 0 < (-lam) ^ (-1 / (p - 1)) := Real.rpow_pos_of_pos hnl _
  have hquot : fullTurnPeak p lam h / halfTurnPeak p lam h =
      rescaledFullPeak p lam h / rescaledHalfPeak p lam h := by
    rw [rescaledFullPeak_apply, rescaledHalfPeak_apply, mul_div_mul_right _ _ hfac_pos.ne']
  obtain ⟨hκ₁_gt, _⟩ := rescaledHalfPeak_bounds hp hlam hh
  have hbase_pos : 0 < ((p + 1) / 2) ^ (1 / (p - 1)) := Real.rpow_pos_of_pos (by positivity) _
  have hinv_eq : (((p + 1) / 2) ^ (1 / (p - 1)))⁻¹ = (2 / (p + 1)) ^ (1 / (p - 1)) := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  rw [hquot]
  calc rescaledFullPeak p lam h / rescaledHalfPeak p lam h
      < M / ((p + 1) / 2) ^ (1 / (p - 1)) := by
        have h1 : rescaledFullPeak p lam h / rescaledHalfPeak p lam h <
            M / rescaledHalfPeak p lam h :=
          div_lt_div_of_pos_right hκ_lt_M (hbase_pos.trans hκ₁_gt)
        exact h1.trans (div_lt_div_of_pos_left hM_pos hbase_pos hκ₁_gt)
    _ = M * (2 / (p + 1)) ^ (1 / (p - 1)) := by rw [div_eq_mul_inv, hinv_eq]

/-- Time-map decomposition along the nonlinear orbit through `(u_ω, √(-λ) u_ω) ∈ unstableRay lam`
for `1 < p`, `lam < 0`, and `uOmega > 0`: exhibits the unique positive peak `uPlus > u_ho` and
initial velocity `vPlus > 0` on the same energy surface, the ratio formula for `uOmega / uPlus`,
the additive split `nonlinearHalfTime = nonlinearVelTime + nonlinearArcTime`, and exact evaluation
of `nonlinearOrbitByPeak p lam uPlus` at the `W^u` crossing time. -/
theorem unstableRay_orbit_decomposition {p lam uOmega : ℝ} (hp : 1 < p) (hlam : lam < 0)
    (huOmega : 0 < uOmega) :
    let vOmega := Real.sqrt (-lam) * uOmega
    ∃ uPlus > homoclinicPeak p lam, ∃ vPlus > 0,
      vPlus ^ 2 / 2 = uOmega ^ (p + 1) / (p + 1) ∧
      nonlinearEnergy p lam uOmega vOmega = uOmega ^ (p + 1) / (p + 1) ∧
      nonlinearEnergy p lam uPlus 0 = uOmega ^ (p + 1) / (p + 1) ∧
      uOmega < uPlus ∧
      uOmega / uPlus = ((p + 1) * (lam / 2) * uPlus ^ (1 - p) + 1) ^ (1 / (p + 1)) ∧
      nonlinearVelTime p lam uOmega vOmega + nonlinearArcTime p lam uPlus uOmega =
        nonlinearHalfTime p lam uPlus ∧
      nonlinearOrbitByPeak p lam uPlus (nonlinearVelTime p lam uOmega vOmega) = uOmega ∧
      nonlinearOrbitByPeakDeriv p lam uPlus (nonlinearVelTime p lam uOmega vOmega) = vOmega := by
  dsimp only
  set vOmega := Real.sqrt (-lam) * uOmega
  have hp1 : 0 < p + 1 := by linarith
  have hω : 0 < Real.sqrt (-lam) := Real.sqrt_pos.mpr (neg_pos.mpr hlam)
  have hvOmega_pos : 0 < vOmega := mul_pos hω huOmega
  let E : ℝ := uOmega ^ (p + 1) / (p + 1)
  have hE_pos : 0 < E := div_pos (Real.rpow_pos_of_pos huOmega _) hp1
  have hE_om : nonlinearEnergy p lam uOmega vOmega = E := by
    rw [nonlinearEnergy_apply]
    have hsq : vOmega ^ 2 = -lam * uOmega ^ 2 := by
      dsimp [vOmega]; rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hlam).le]
    rw [hsq]; dsimp [E]; ring
  let uPlus := peakOfEnergy p lam E
  have huPlus_ho : homoclinicPeak p lam < uPlus := peakOfEnergy_gt_of_pos hp hlam hE_pos
  have huPlus_pos : 0 < uPlus := (homoclinicPeak_pos hp hlam).trans huPlus_ho
  have huPlus_E : nonlinearEnergy p lam uPlus 0 = E := (peakOfEnergy_spec hp hlam hE_pos.le).2
  let vPlus := Real.sqrt (2 * E)
  have hvPlus_pos : 0 < vPlus := Real.sqrt_pos.mpr (by linarith)
  have hvPlus_sq : vPlus ^ 2 / 2 = E := by
    dsimp [vPlus]; rw [Real.sq_sqrt (by linarith)]; ring
  have huOmega_lt : uOmega < uPlus := by
    have hlt_E : nonlinearEnergy p lam uOmega 0 < nonlinearEnergy p lam uPlus 0 := by
      rw [huPlus_E, nonlinearEnergy_apply]
      dsimp [E]
      have : lam * uOmega ^ 2 / 2 < 0 := by nlinarith [sq_pos_of_pos huOmega]
      linarith
    rcases le_or_gt uOmega (homoclinicPeak p lam) with hle | hgt
    · exact hle.trans_lt huPlus_ho
    · exact ((strictMonoOn_nonlinearEnergy_zero_homoclinicPeak hp hlam).lt_iff_lt
        hgt.le huPlus_ho.le).mp hlt_E
  have hratio : uOmega / uPlus =
      ((p + 1) * (lam / 2) * uPlus ^ (1 - p) + 1) ^ (1 / (p + 1)) := by
    have h_eq := huPlus_E
    simp only [nonlinearEnergy_apply, zero_pow two_ne_zero, zero_div, zero_add] at h_eq
    have huP_pow : uPlus ^ 2 = uPlus ^ (p + 1) * uPlus ^ (1 - p) := by
      rw [← Real.rpow_add huPlus_pos, show p + 1 + (1 - p) = (2 : ℝ) by ring, Real.rpow_two]
    have hpow_div : (uOmega / uPlus) ^ (p + 1) =
        (p + 1) * (lam / 2) * uPlus ^ (1 - p) + 1 := by
      rw [Real.div_rpow huOmega.le huPlus_pos.le]
      have hup1_pos : 0 < uPlus ^ (p + 1) := Real.rpow_pos_of_pos huPlus_pos _
      dsimp [E] at h_eq
      rw [huP_pow] at h_eq
      field_simp [hp1.ne', hup1_pos.ne'] at h_eq ⊢
      linarith
    have hq_nn : 0 ≤ uOmega / uPlus := div_nonneg huOmega.le huPlus_pos.le
    rw [← hpow_div, ← Real.rpow_mul hq_nn, mul_one_div_cancel hp1.ne', Real.rpow_one]
  have hsplit := nonlinearVelTime_add_nonlinearArcTime_eq_nonlinearHalfTime hp huPlus_pos
    (Or.inr huPlus_ho) huOmega huOmega_lt.le (hE_om.trans huPlus_E.symm)
  obtain ⟨_, heval_u, heval_v⟩ := nonlinearOrbitByPeak_eval_at_velTime hp huPlus_pos
    (Or.inr huPlus_ho) huOmega huOmega_lt hvOmega_pos (hE_om.trans huPlus_E.symm)
  exact ⟨uPlus, huPlus_ho, vPlus, hvPlus_pos, hvPlus_sq, hE_om, huPlus_E, huOmega_lt, hratio,
    hsplit, heval_u, heval_v⟩

/-- Strict decrease of `uOmega ↦ nonlinearVelTime p lam uOmega (√(-lam) * uOmega)` on `(0, +∞)`
for `1 < p` and `lam < 0`. -/
theorem strictAntiOn_nonlinearVelTime_unstable {p lam : ℝ} (hp : 1 < p) (hlam : lam < 0) :
    StrictAntiOn (fun uOmega ↦ nonlinearVelTime p lam uOmega (Real.sqrt (-lam) * uOmega))
      (Ioi 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  dsimp only
  rw [nonlinearVelTime_on_unstable hlam hu₁, nonlinearVelTime_on_unstable hlam hu₂]
  have hnl : 0 < -lam := neg_pos.mpr hlam
  have hi : ∀ u > 0, IntervalIntegrable
      (fun s ↦ (Real.sqrt (-lam * s ^ 2 + 2 / (p + 1) * u ^ (p - 1) * (1 - s ^ (p + 1))))⁻¹)
      volume 0 1 := by
    intro u hu
    have hpos : ∀ s ∈ Icc (0 : ℝ) 1,
        0 < -lam * s ^ 2 + 2 / (p + 1) * u ^ (p - 1) * (1 - s ^ (p + 1)) := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · simp only [one_pow, mul_one, Real.one_rpow, sub_self, mul_zero, add_zero]; exact hnl
      · have hs1 : 0 < 1 - s ^ (p + 1) := sub_pos.mpr (Real.rpow_lt_one hs.1 hslt (by linarith))
        have h1 : 0 ≤ -lam * s ^ 2 := mul_nonneg hnl.le (sq_nonneg s)
        have h2 : 0 < 2 / (p + 1) * u ^ (p - 1) * (1 - s ^ (p + 1)) :=
          mul_pos (mul_pos (div_pos (by norm_num) (by linarith)) (Real.rpow_pos_of_pos hu _)) hs1
        linarith
    have hc : ContinuousOn
        (fun s ↦ -lam * s ^ 2 + 2 / (p + 1) * u ^ (p - 1) * (1 - s ^ (p + 1))) (Icc 0 1) :=
      (continuousOn_const.mul (continuousOn_id.pow 2)).add
        (continuousOn_const.mul (continuousOn_const.sub
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith))))
    exact (ContinuousOn.inv₀ hc.sqrt fun s hs ↦
      (Real.sqrt_pos.mpr (hpos s hs)).ne').intervalIntegrable_of_Icc zero_le_one
  rw [← sub_pos, ← intervalIntegral.integral_sub (hi u₁ hu₁) (hi u₂ hu₂)]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((hi u₁ hu₁).sub (hi u₂ hu₂))
    (fun s hs ↦ ?_) zero_lt_one
  have hs1 : 0 < 1 - s ^ (p + 1) := sub_pos.mpr (Real.rpow_lt_one hs.1.le hs.2 (by linarith))
  have hD₁ : 0 < -lam * s ^ 2 + 2 / (p + 1) * u₁ ^ (p - 1) * (1 - s ^ (p + 1)) := by
    have h1 : 0 < -lam * s ^ 2 := mul_pos hnl (sq_pos_of_pos hs.1)
    have h2 : 0 < 2 / (p + 1) * u₁ ^ (p - 1) * (1 - s ^ (p + 1)) :=
      mul_pos (mul_pos (div_pos (by norm_num) (by linarith)) (Real.rpow_pos_of_pos hu₁ _)) hs1
    linarith
  have hD_lt : -lam * s ^ 2 + 2 / (p + 1) * u₁ ^ (p - 1) * (1 - s ^ (p + 1)) <
      -lam * s ^ 2 + 2 / (p + 1) * u₂ ^ (p - 1) * (1 - s ^ (p + 1)) := by
    have hrp : u₁ ^ (p - 1) < u₂ ^ (p - 1) :=
      Real.rpow_lt_rpow (mem_Ioi.mp hu₁).le hlt (sub_pos.mpr hp)
    have hm := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left hrp
        (div_pos (by norm_num : (0 : ℝ) < 2) (by linarith : (0 : ℝ) < p + 1))) hs1
    linarith
  exact sub_pos.mpr (inv_strictAnti₀ (Real.sqrt_pos.mpr hD₁) (Real.sqrt_lt_sqrt hD₁.le hD_lt))

end SaddleAndPeaks

end Papers.arxiv_2505_00431


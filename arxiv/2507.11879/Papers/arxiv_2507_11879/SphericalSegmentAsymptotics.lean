module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ding, Xiang Wei, Shuai Ma, "Asymptotic
   Critical Radii in Random Geometric Graphs over Higher-dimensional Regions", arXiv:2507.11879,
   https://arxiv.org/abs/2507.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Papers.arxiv_2507_11879.Defs
public import Papers.arxiv_2507_11879.ShadowVolumeBound

/-!
# Major Spherical Segment Volume and Asymptotics (Section 3.1, Lemma 1)

This module formalizes Section 3.1 (`\label{sec:Pro-1}`, `RGGHD.tex`, lines 293–521) of
Jie Ding, Xiang Wei, and Shuai Ma, *Asymptotic Critical Radii in Random Geometric Graphs over
Higher-dimensional Regions* (`arXiv:2507.11879v1`):

- `sphericalSegmentKernel d u` and `sphericalSegmentVolume d r t`: the volume
  $a(r, t) = V_{d-1}(1) r^d \int_{-1}^{t/r} (1 - u^2)^{(d-1)/2} \, \mathrm{d}u$ of a major
  spherical segment (`RGGHD.tex`, Eq. (12) and line 305).
- `sphericalSegmentDeriv d r t` and `sphericalSegmentSecondDeriv d r t`: the derivatives $a'(t)$
  and $a''(t)$ (`RGGHD.tex`, lines 327–335), together with `hasDerivAt_sphericalSegmentVolume` and
  the curvature ratio bound
  $|a''(t) / (a'(t))^3| \le \frac{4^d (d-1)}{2 \cdot 3^d V_{d-1}(1)^2 r^{2d-1}}$ on $[0, r / 2]$
  (`RGGHD.tex`, lines 460–466).
- `constB d`, `constA d`, `constD d`, and `constE d`: the constants $B, A, D, E$ in the proof of
  Lemma 1 (`RGGHD.tex`, lines 339–378), including the Euler beta/gamma half-ball identity
  $V_{d-1}(1) \int_{-1}^0 (1 - u^2)^{(d-1)/2} \, \mathrm{d}u = \frac{1}{2} V_d(1)$, the evaluation
  $B = \frac{d-1}{d}$, the strict inequality $B < A$, and the exponent cancellation identities.
- `constB_pow_div_constD_eq_asymptoticBoundaryFactor` and `asymptoticBoundaryFactor_two`: the
  closed-form evaluation $\frac{B^k}{e^{B\xi} D k!}$ and its $d = 2$ and $d = 3$ specializations
  (`RGGHD.tex`, lines 504, 510–520).
- `tendsto_secondTermLeading_atTop`: the asymptotic convergence of the main boundary contribution
  $\frac{1}{a'(0)} e^{-f(0)} \frac{f(0)^k}{k!} \to \frac{B^k}{e^{B\xi} D k!}$ as $n \to \infty$
  (`RGGHD.tex`, lines 427–444, 504).
-/

public section

namespace Papers.arxiv_2507_11879

open MeasureTheory Metric Filter Topology Real intervalIntegral
open scoped ENNReal NNReal Nat Topology

/-- The cross-sectional kernel $(1 - u^2)^{(d-1)/2}$ in the integral representation of $a(r, t)$
(`RGGHD.tex`, line 305). -/
noncomputable def sphericalSegmentKernel (d : ℕ) (u : ℝ) : ℝ :=
  (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2)

theorem sphericalSegmentKernel_def (d : ℕ) (u : ℝ) :
    sphericalSegmentKernel d u = (1 - u ^ 2) ^ (((d : ℝ) - 1) / 2) := by
  rfl

theorem sphericalSegmentKernel_nonneg {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) (d : ℕ) :
    0 ≤ sphericalSegmentKernel d u := by
  rw [sphericalSegmentKernel_def]
  exact Real.rpow_nonneg (by nlinarith) _

theorem continuous_sphericalSegmentKernel {d : ℕ} (hd : 1 ≤ d) :
    Continuous (sphericalSegmentKernel d) := by
  unfold sphericalSegmentKernel
  have hd1 : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  exact Continuous.rpow_const (continuous_const.sub (continuous_id.pow 2)) (fun _ ↦ Or.inr hd1)

/-- The major spherical segment volume
$$a(r, t) = V_{d-1}(1) r^d \int_{-1}^{t / r} (1 - u^2)^{\frac{d-1}{2}} \, \mathrm{d}u$$
defined in Eq. (12) and line 305 (`RGGHD.tex`, lines 297–306). -/
noncomputable def sphericalSegmentVolume (d : ℕ) (r t : ℝ) : ℝ :=
  unitBallVolume (d - 1) * r ^ d * ∫ u in (-1 : ℝ)..(t / r), sphericalSegmentKernel d u

theorem sphericalSegmentVolume_def (d : ℕ) (r t : ℝ) :
    sphericalSegmentVolume d r t =
      unitBallVolume (d - 1) * r ^ d *
        ∫ u in (-1 : ℝ)..(t / r), sphericalSegmentKernel d u := by
  rfl

/-- First derivative $a'(t) = V_{d-1}(1) r^{d-1} (1 - t^2 / r^2)^{(d-1)/2}$ of the major spherical
segment volume with respect to $t$ (`RGGHD.tex`, lines 327–330). -/
noncomputable def sphericalSegmentDeriv (d : ℕ) (r t : ℝ) : ℝ :=
  unitBallVolume (d - 1) * r ^ (d - 1) * (1 - t ^ 2 / r ^ 2) ^ (((d : ℝ) - 1) / 2)

theorem sphericalSegmentDeriv_def (d : ℕ) (r t : ℝ) :
    sphericalSegmentDeriv d r t =
      unitBallVolume (d - 1) * r ^ (d - 1) *
        (1 - t ^ 2 / r ^ 2) ^ (((d : ℝ) - 1) / 2) := by
  rfl

/-- Second derivative $a''(t) = -(d-1) V_{d-1}(1) t r^{d-3} (1 - t^2 / r^2)^{(d-3)/2}$ of the major
spherical segment volume with respect to $t$ (`RGGHD.tex`, lines 333–335). -/
noncomputable def sphericalSegmentSecondDeriv (d : ℕ) (r t : ℝ) : ℝ :=
  -((d : ℝ) - 1) * unitBallVolume (d - 1) * t * r ^ ((d : ℝ) - 3) *
    (1 - t ^ 2 / r ^ 2) ^ (((d : ℝ) - 3) / 2)

theorem sphericalSegmentSecondDeriv_def (d : ℕ) (r t : ℝ) :
    sphericalSegmentSecondDeriv d r t =
      -((d : ℝ) - 1) * unitBallVolume (d - 1) * t * r ^ ((d : ℝ) - 3) *
        (1 - t ^ 2 / r ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  rfl

/-- Fundamental theorem of calculus for $a(r, t)$ (`RGGHD.tex`, lines 327–330):
for $d \ge 1$ and $r > 0$, $\frac{\mathrm{d}}{\mathrm{d}t} a(r, t) = a'(r, t)$. -/
theorem hasDerivAt_sphericalSegmentVolume {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (sphericalSegmentVolume d r) (sphericalSegmentDeriv d r t) t := by
  unfold sphericalSegmentVolume
  have hcont := continuous_sphericalSegmentKernel hd
  have hftc : HasDerivAt (fun u : ℝ ↦ ∫ x in (-1 : ℝ)..u, sphericalSegmentKernel d x)
      (sphericalSegmentKernel d (t / r)) (t / r) :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / r) (1 / r) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const r⁻¹
  have hchain := (hftc.comp t hdiv).const_mul (unitBallVolume (d - 1) * r ^ d)
  refine hchain.congr_deriv ?_
  rw [sphericalSegmentDeriv_def, sphericalSegmentKernel_def, div_pow]
  have hr_ne : r ≠ 0 := hr.ne'
  have hpow : r ^ d = r ^ (d - 1) * r := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  rw [hpow]
  field_simp [hr_ne]

/-- The half-ball slice integral equals $\frac{1}{2} \mathrm{B}(1/2, (d+1)/2)$ (`RGGHD.tex`,
line 373). -/
theorem integral_sphericalSegmentKernel_neg_one_zero (d : ℕ) :
    (∫ u in (-1 : ℝ)..0, sphericalSegmentKernel d u) =
      ProbabilityTheory.beta (1 / 2) (((d : ℝ) + 1) / 2) / 2 := by
  have hb : 0 < ((d : ℝ) + 1) / 2 := by positivity
  have hsym :
      (∫ u in (-1 : ℝ)..0, sphericalSegmentKernel d u) =
        ∫ u in (0 : ℝ)..1, sphericalSegmentKernel d u := by
    simpa only [neg_zero, sphericalSegmentKernel, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
        (sphericalSegmentKernel d)).symm
  rw [hsym]
  convert TauCeti.integral_one_sub_rpow_rpow (p := (2 : ℝ)) (by norm_num) hb using 1
  · refine intervalIntegral.integral_congr (fun u _ ↦ ?_)
    dsimp [sphericalSegmentKernel]
    have hexp : ((d : ℝ) - 1) / 2 = ((d : ℝ) + 1) / 2 - 1 := by ring
    rw [Real.rpow_two, hexp]
  · norm_num

/-- Half-ball volume identity (`RGGHD.tex`, lines 373–374):
$$V_{d-1}(1) \int_{-1}^0 (1 - u^2)^{\frac{d-1}{2}} \, \mathrm{d}u = \frac{1}{2} V_d(1).$$ -/
theorem halfBall_slice_integral_eq {d : ℕ} (hd : 1 ≤ d) :
    unitBallVolume (d - 1) * (∫ u in (-1 : ℝ)..0, sphericalSegmentKernel d u) =
      1 / 2 * unitBallVolume d := by
  rw [integral_sphericalSegmentKernel_neg_one_zero, unitBallVolume_pred_eq hd,
    unitBallVolume_def, ProbabilityTheory.beta]
  have hb : 0 < ((d : ℝ) + 1) / 2 := by positivity
  have hg_ne : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hsum : (1 / 2 : ℝ) + ((d : ℝ) + 1) / 2 = (d : ℝ) / 2 + 1 := by ring
  have hg_sum_ne : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hsum, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have hpi : Real.pi ^ (((d : ℝ) - 1) / 2) * Real.pi ^ (1 / 2 : ℝ) =
      Real.pi ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add pi_pos]
    ring_nf
  calc
    Real.pi ^ (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) *
        (Real.pi ^ (1 / 2 : ℝ) * Real.Gamma (((d : ℝ) + 1) / 2) /
          Real.Gamma ((d : ℝ) / 2 + 1) / 2)
      = (Real.pi ^ (((d : ℝ) - 1) / 2) * Real.pi ^ (1 / 2 : ℝ)) *
          (Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) /
          (2 * Real.Gamma ((d : ℝ) / 2 + 1)) := by ring
    _ = 1 / 2 * (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) := by
      rw [hpi, div_self hg_ne]
      ring

/-- The constant $B = \frac{V_{d-1}(1) \int_{-1}^0 (1 - u^2)^{(d-1)/2} \, \mathrm{d}u}{c_d}$
in the proof of Lemma 1 (`RGGHD.tex`, lines 341–342, 369). -/
noncomputable def constB (d : ℕ) : ℝ :=
  unitBallVolume (d - 1) * (∫ u in (-1 : ℝ)..0, sphericalSegmentKernel d u) /
    criticalRadiusDenomCoeff d

theorem constB_def (d : ℕ) :
    constB d =
      unitBallVolume (d - 1) * (∫ u in (-1 : ℝ)..0, sphericalSegmentKernel d u) /
        criticalRadiusDenomCoeff d := by
  rfl

/-- Evaluation $B = \frac{d - 1}{d}$ (`RGGHD.tex`, line 378). -/
theorem constB_eq {d : ℕ} (hd : 2 ≤ d) :
    constB d = ((d : ℝ) - 1) / (d : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  rw [constB_def, halfBall_slice_integral_eq hd1, criticalRadiusDenomCoeff_def]
  have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hv : unitBallVolume d ≠ 0 := unitBallVolume_ne_zero d
  field_simp [hd0, hdm1, hv]

/-- The constant $A = \frac{V_{d-1}(1) \int_{-1}^{1/2} (1 - u^2)^{(d-1)/2} \, \mathrm{d}u}{c_d}$
in the proof of Lemma 1 (`RGGHD.tex`, lines 345–346). -/
noncomputable def constA (d : ℕ) : ℝ :=
  unitBallVolume (d - 1) * (∫ u in (-1 : ℝ)..(1 / 2 : ℝ), sphericalSegmentKernel d u) /
    criticalRadiusDenomCoeff d

theorem constA_def (d : ℕ) :
    constA d =
      unitBallVolume (d - 1) * (∫ u in (-1 : ℝ)..(1 / 2 : ℝ), sphericalSegmentKernel d u) /
        criticalRadiusDenomCoeff d := by
  rfl

/-- Strict inequality $B < A$ (`RGGHD.tex`, lines 359–364). -/
theorem constB_lt_constA {d : ℕ} (hd : 2 ≤ d) : constB d < constA d := by
  have hd1 : 1 ≤ d := by omega
  rw [constB_def, constA_def]
  refine div_lt_div_of_pos_right ?_ (criticalRadiusDenomCoeff_pos hd)
  refine mul_lt_mul_of_pos_left ?_ (unitBallVolume_pos (d - 1))
  have hcont := continuous_sphericalSegmentKernel hd1
  have hint1 : IntervalIntegrable (sphericalSegmentKernel d) volume (-1) 0 :=
    hcont.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (sphericalSegmentKernel d) volume 0 (1 / 2) :=
    hcont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpos : 0 < ∫ u in (0 : ℝ)..(1 / 2), sphericalSegmentKernel d u := by
    have hlow :
        (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (((d : ℝ) - 1) / 2) ≤
          ∫ u in (0 : ℝ)..(1 / 2), sphericalSegmentKernel d u := by
      have hconst :
          (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (((d : ℝ) - 1) / 2) =
            ∫ _u in (0 : ℝ)..(1 / 2), (3 / 4 : ℝ) ^ (((d : ℝ) - 1) / 2) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (continuous_const.intervalIntegrable _ _) hint2 (fun u hu ↦ ?_)
      rw [sphericalSegmentKernel_def]
      have hd_nonneg : 0 ≤ ((d : ℝ) - 1) / 2 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        linarith
      exact Real.rpow_le_rpow (by norm_num) (by nlinarith [hu.1, hu.2]) hd_nonneg
    have hstrict : 0 < (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (((d : ℝ) - 1) / 2) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
    exact hstrict.trans_le hlow
  linarith

/-- The constant $D = \frac{V_{d-1}(1)}{c_d^{1 - 1/d}}$ in the proof of Lemma 1
(`RGGHD.tex`, lines 349–350). -/
noncomputable def constD (d : ℕ) : ℝ :=
  unitBallVolume (d - 1) / (criticalRadiusDenomCoeff d) ^ (1 - 1 / (d : ℝ))

theorem constD_def (d : ℕ) :
    constD d = unitBallVolume (d - 1) / (criticalRadiusDenomCoeff d) ^ (1 - 1 / (d : ℝ)) := by
  rfl

theorem constD_pos {d : ℕ} (hd : 2 ≤ d) : 0 < constD d := by
  rw [constD_def]
  exact div_pos (unitBallVolume_pos (d - 1))
    (Real.rpow_pos_of_pos (criticalRadiusDenomCoeff_pos hd) _)

/-- The constant $E = (3/4)^{(d-1)/2} D$ in the proof of Lemma 1 (`RGGHD.tex`, lines 353–354). -/
noncomputable def constE (d : ℕ) : ℝ :=
  (3 / 4 : ℝ) ^ (((d : ℝ) - 1) / 2) * constD d

theorem constE_def (d : ℕ) :
    constE d = (3 / 4 : ℝ) ^ (((d : ℝ) - 1) / 2) * constD d := by
  rfl

theorem constE_pos {d : ℕ} (hd : 2 ≤ d) : 0 < constE d := by
  rw [constE_def]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (constD_pos hd)

/-- Exponent cancellation $B + \frac{1}{d} - 1 = 0$ (`RGGHD.tex`, lines 415, 437). -/
theorem constB_add_inv_sub_one {d : ℕ} (hd : 2 ≤ d) :
    constB d + 1 / (d : ℝ) - 1 = 0 := by
  rw [constB_eq hd]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  field_simp [hd0]
  ring

/-- Strict positivity $A + \frac{1}{d} - 1 > 0$ (`RGGHD.tex`, line 415). -/
theorem constA_add_inv_sub_one_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < constA d + 1 / (d : ℝ) - 1 := by
  have hlt := constB_lt_constA hd
  have hB := constB_add_inv_sub_one hd
  linarith

/-- Exponent cancellation $B C_k + 1 - \frac{1}{d} = k$ (`RGGHD.tex`, lines 438–440). -/
theorem constB_mul_criticalRadiusLogCoeff_add {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    constB d * criticalRadiusLogCoeff d k + 1 - 1 / (d : ℝ) = (k : ℝ) := by
  rw [constB_eq hd, criticalRadiusLogCoeff_def]
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hd0, hdm1]
  ring

/-- Exponent cancellation $B C_k + 2 - \frac{1}{d} = k + 1$ (`RGGHD.tex`, lines 493–495). -/
theorem constB_mul_criticalRadiusLogCoeff_add_two {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    constB d * criticalRadiusLogCoeff d k + 2 - 1 / (d : ℝ) = (k : ℝ) + 1 := by
  have h := constB_mul_criticalRadiusLogCoeff_add hd k
  linarith

/-- Third-term curvature ratio bound on $[0, r / 2]$ (`RGGHD.tex`, lines 460–466):
for $d \ge 2$, $r > 0$, and $0 \le t \le r / 2$,
$$\left|\frac{a''(t)}{(a'(t))^3}\right| \le
  \frac{4^d (d - 1)}{2 \cdot 3^d V_{d-1}(1)^2 r^{2d - 1}}.$$ -/
theorem abs_sphericalSegmentSecondDeriv_div_cube_le {d : ℕ} (hd : 2 ≤ d) {r t : ℝ}
    (hr : 0 < r) (ht0 : 0 ≤ t) (ht : t ≤ r / 2) :
    |sphericalSegmentSecondDeriv d r t / (sphericalSegmentDeriv d r t) ^ 3| ≤
      4 ^ d * ((d : ℝ) - 1) /
        (2 * 3 ^ d * (unitBallVolume (d - 1)) ^ 2 * r ^ (2 * d - 1)) := by
  set u : ℝ := 1 - t ^ 2 / r ^ 2
  have hu_ge : 3 / 4 ≤ u := by
    dsimp [u]
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have ht2 : t ^ 2 ≤ (r / 2) ^ 2 := by nlinarith
    have hdiv : t ^ 2 / r ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ hr2]
      nlinarith
    linarith
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < unitBallVolume (d - 1) := unitBallVolume_pos (d - 1)
  have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hpow_r :
      r ^ ((d : ℝ) - 3) / ((r ^ (d - 1)) ^ 3 : ℝ) = 1 / r ^ (2 * d) := by
    have h1 : ((r ^ (d - 1)) ^ 3 : ℝ) = r ^ ((3 : ℝ) * ((d : ℝ) - 1)) := by
      rw [← pow_mul, ← Real.rpow_natCast]
      have hcast : (((d - 1) * 3 : ℕ) : ℝ) = (3 : ℝ) * ((d : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        ring
      rw [hcast]
    rw [h1, ← Real.rpow_sub hr]
    have hexp : (d : ℝ) - 3 - 3 * ((d : ℝ) - 1) = -((2 * d : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_neg hr.le, Real.rpow_natCast, one_div]
  have hpow_u :
      u ^ (((d : ℝ) - 3) / 2) / ((u ^ (((d : ℝ) - 1) / 2)) ^ 3 : ℝ) = 1 / u ^ d := by
    have h1 : ((u ^ (((d : ℝ) - 1) / 2)) ^ 3 : ℝ) =
        u ^ ((3 : ℝ) * (((d : ℝ) - 1) / 2)) := by
      rw [← Real.rpow_natCast (u ^ (((d : ℝ) - 1) / 2)) 3, ← Real.rpow_mul hu_pos.le]
      ring_nf
    rw [h1, ← Real.rpow_sub hu_pos]
    have hexp : ((d : ℝ) - 3) / 2 - 3 * (((d : ℝ) - 1) / 2) = -((d : ℝ)) := by ring
    rw [hexp, Real.rpow_neg hu_pos.le, Real.rpow_natCast, one_div]
  have hquot :
      sphericalSegmentSecondDeriv d r t / (sphericalSegmentDeriv d r t) ^ 3 =
        -(((d : ℝ) - 1) * t /
          ((unitBallVolume (d - 1)) ^ 2 * r ^ (2 * d) * u ^ d)) := by
    rw [sphericalSegmentSecondDeriv_def, sphericalSegmentDeriv_def]
    change -((d : ℝ) - 1) * unitBallVolume (d - 1) * t * r ^ ((d : ℝ) - 3) *
        u ^ (((d : ℝ) - 3) / 2) /
        (unitBallVolume (d - 1) * r ^ (d - 1) * u ^ (((d : ℝ) - 1) / 2)) ^ 3 = _
    have hcube :
        (unitBallVolume (d - 1) * r ^ (d - 1) * u ^ (((d : ℝ) - 1) / 2)) ^ 3 =
          (unitBallVolume (d - 1)) ^ 3 * ((r ^ (d - 1)) ^ 3 : ℝ) *
            ((u ^ (((d : ℝ) - 1) / 2)) ^ 3 : ℝ) := by ring
    rw [hcube]
    have hfactor :
        -((d : ℝ) - 1) * unitBallVolume (d - 1) * t * r ^ ((d : ℝ) - 3) *
            u ^ (((d : ℝ) - 3) / 2) /
            ((unitBallVolume (d - 1)) ^ 3 * ((r ^ (d - 1)) ^ 3 : ℝ) *
              ((u ^ (((d : ℝ) - 1) / 2)) ^ 3 : ℝ)) =
          -(((d : ℝ) - 1) * t *
            (unitBallVolume (d - 1) / (unitBallVolume (d - 1)) ^ 3) *
            (r ^ ((d : ℝ) - 3) / ((r ^ (d - 1)) ^ 3 : ℝ)) *
            (u ^ (((d : ℝ) - 3) / 2) / ((u ^ (((d : ℝ) - 1) / 2)) ^ 3 : ℝ))) := by ring
    rw [hfactor, hpow_r, hpow_u]
    have hv_ne : unitBallVolume (d - 1) ≠ 0 := hv_pos.ne'
    field_simp [hv_ne]
  rw [hquot, abs_neg]
  have hnonneg :
      0 ≤ ((d : ℝ) - 1) * t /
        ((unitBallVolume (d - 1)) ^ 2 * r ^ (2 * d) * u ^ d) := by
    refine div_nonneg (mul_nonneg (by linarith) ht0) ?_
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr.le _)) (pow_nonneg hu_pos.le _)
  rw [abs_of_nonneg hnonneg]
  have hu_pow : (3 / 4 : ℝ) ^ d ≤ u ^ d := pow_le_pow_left₀ (by norm_num) hu_ge d
  have hnum_le : ((d : ℝ) - 1) * t ≤ ((d : ℝ) - 1) * (r / 2) :=
    mul_le_mul_of_nonneg_left ht (by linarith)
  have hden_le :
      (unitBallVolume (d - 1)) ^ 2 * r ^ (2 * d) * (3 / 4 : ℝ) ^ d ≤
        (unitBallVolume (d - 1)) ^ 2 * r ^ (2 * d) * u ^ d :=
    mul_le_mul_of_nonneg_left hu_pow (mul_nonneg (sq_nonneg _) (pow_nonneg hr.le _))
  have hden_pos : 0 < (unitBallVolume (d - 1)) ^ 2 * r ^ (2 * d) * (3 / 4 : ℝ) ^ d :=
    mul_pos (mul_pos (sq_pos_of_pos hv_pos) (pow_pos hr _)) (pow_pos (by norm_num) _)
  have hstep :
      ((d : ℝ) - 1) * t / ((unitBallVolume (d - 1)) ^ 2 * r ^ (2 * d) * u ^ d) ≤
        ((d : ℝ) - 1) * (r / 2) /
          ((unitBallVolume (d - 1)) ^ 2 * r ^ (2 * d) * (3 / 4 : ℝ) ^ d) :=
    div_le_div₀ (mul_nonneg (by linarith) (by linarith)) hnum_le hden_pos hden_le
  refine hstep.trans_eq ?_
  have hr_split : r ^ (2 * d) = r ^ (2 * d - 1) * r := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * d), pow_succ]
  rw [hr_split, div_pow]
  have hr_ne : r ≠ 0 := hr.ne'
  have hv_ne : unitBallVolume (d - 1) ≠ 0 := hv_pos.ne'
  have h3_ne : (3 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  have h4_ne : (4 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  field_simp [hr_ne, hv_ne, h3_ne, h4_ne]

/-- Identity connecting $\frac{B^k}{e^{B\xi} D k!}$ to the asymptotic boundary factor in Lemma 1
(`RGGHD.tex`, line 504):
$$\frac{B^k}{e^{B\xi} D k!} =
  \frac{((d-1)/d)^k (\frac{d}{2(d-1)} V_d(1))^{(d-1)/d}}{e^{\frac{d-1}{d}\xi} V_{d-1}(1) k!}.$$ -/
theorem constB_pow_div_constD_eq_asymptoticBoundaryFactor {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (ξ : ℝ) :
    constB d ^ k / (Real.exp (constB d * ξ) * constD d * (k ! : ℝ)) =
      asymptoticBoundaryFactor d k ξ := by
  rw [constB_eq hd, constD_def, asymptoticBoundaryFactor_def]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hexp : (1 : ℝ) - 1 / (d : ℝ) = ((d : ℝ) - 1) / (d : ℝ) := by
    field_simp [hd0]
  rw [hexp]
  have hv_ne : unitBallVolume (d - 1) ≠ 0 := unitBallVolume_ne_zero (d - 1)
  have hrpow_ne : (criticalRadiusDenomCoeff d) ^ (((d : ℝ) - 1) / (d : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (criticalRadiusDenomCoeff_pos hd) _).ne'
  field_simp [hv_ne, hrpow_ne]

/-- Special case $d = 2$ (`RGGHD.tex`, lines 510–514):
for $d = 2$, $V_1(1) = 2$ and $V_2(1) = \pi$, so
$$\frac{B^k}{e^{B\xi} D k!} = \frac{1}{2^{k+1}} \frac{\pi^{1/2}}{e^{\xi/2} k!}.$$ -/
theorem asymptoticBoundaryFactor_two (k : ℕ) (ξ : ℝ) :
    asymptoticBoundaryFactor 2 k ξ =
      1 / 2 ^ (k + 1) * (Real.pi ^ (1 / 2 : ℝ) / (Real.exp (1 / 2 * ξ) * (k ! : ℝ))) := by
  rw [asymptoticBoundaryFactor_def, criticalRadiusDenomCoeff_def, unitBallVolume_two]
  have hsub : (2 - 1 : ℕ) = 1 := rfl
  rw [hsub, unitBallVolume_one]
  have hfrac : (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
  have hcd : ((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) - 1)) * Real.pi = Real.pi := by
    norm_num
  rw [hfrac, hcd, pow_succ, div_pow, one_pow]
  ring

/-- The logarithmic numerator $L_n = \log n + C_k \log \log n + \xi$ in Eq. (5)
(`RGGHD.tex`, lines 204, 341). -/
noncomputable def criticalRadiusLogNum (d k : ℕ) (ξ : ℝ) (n : ℕ) : ℝ :=
  Real.log (n : ℝ) + criticalRadiusLogCoeff d k * Real.log (Real.log (n : ℝ)) + ξ

theorem criticalRadiusLogNum_def (d k : ℕ) (ξ : ℝ) (n : ℕ) :
    criticalRadiusLogNum d k ξ n =
      Real.log (n : ℝ) + criticalRadiusLogCoeff d k * Real.log (Real.log (n : ℝ)) + ξ := by
  rfl

/-- The normalized ratio $\frac{\log n + C_k \log \log n + \xi}{\log n} \to 1$ as $n \to \infty$,
which drives the asymptotic equivalences in items (i), (ii), and (iii) of the proof of Lemma 1
(`RGGHD.tex`, lines 411–444, 488–499). -/
theorem tendsto_criticalRadiusLogNum_div_log (d k : ℕ) (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦ criticalRadiusLogNum d k ξ n / Real.log (n : ℝ)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_div :
      Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h1.comp hlog
  have hxi_div : Tendsto (fun n : ℕ ↦ ξ / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hsum :
      Tendsto (fun n : ℕ ↦
        1 + criticalRadiusLogCoeff d k * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
          ξ / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have h0 : (1 : ℝ) + criticalRadiusLogCoeff d k * 0 + 0 = 1 := by ring
    conv => rhs; rw [← h0]
    exact (tendsto_const_nhds.add (hloglog_div.const_mul _)).add hxi_div
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn_gt).ne'
  rw [criticalRadiusLogNum_def]
  field_simp [hlog_ne]

/-- The main boundary contribution
$$\frac{B^k}{e^{B\xi} D k!}
  \frac{(\log n + C_k \log \log n + \xi)^k}{n^{B + 1/d - 1} (\log n)^{B C_k}
    (\log n + C_k \log \log n + \xi)^{1 - 1/d}}$$
from item (ii) in the proof of Lemma 1 (`RGGHD.tex`, lines 431–444). -/
noncomputable def secondTermLeading (d k : ℕ) (ξ : ℝ) (n : ℕ) : ℝ :=
  constB d ^ k / (Real.exp (constB d * ξ) * constD d * (k ! : ℝ)) *
    ((criticalRadiusLogNum d k ξ n) ^ k /
      ((n : ℝ) ^ (constB d + 1 / (d : ℝ) - 1) *
        (Real.log (n : ℝ)) ^ (constB d * criticalRadiusLogCoeff d k) *
        (criticalRadiusLogNum d k ξ n) ^ (1 - 1 / (d : ℝ))))

theorem secondTermLeading_def (d k : ℕ) (ξ : ℝ) (n : ℕ) :
    secondTermLeading d k ξ n =
      constB d ^ k / (Real.exp (constB d * ξ) * constD d * (k ! : ℝ)) *
        ((criticalRadiusLogNum d k ξ n) ^ k /
          ((n : ℝ) ^ (constB d + 1 / (d : ℝ) - 1) *
            (Real.log (n : ℝ)) ^ (constB d * criticalRadiusLogCoeff d k) *
            (criticalRadiusLogNum d k ξ n) ^ (1 - 1 / (d : ℝ)))) := by
  rfl

/-- **Lemma 1, Main Term Asymptotics** (`\label{lemma:a(t)}`, `RGGHD.tex`, lines 431–444, 504):
For $d \ge 2$, $k \ge 0$, and $\xi \in \mathbb{R}$, as $n \to \infty$, the leading boundary
contribution `secondTermLeading d k ξ n` converges to
$\frac{B^k}{e^{B\xi} D k!} = \mathrm{asymptoticBoundaryFactor}(d, k, \xi)$. -/
theorem tendsto_secondTermLeading_atTop {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (ξ : ℝ) :
    Tendsto (secondTermLeading d k ξ) atTop (𝓝 (asymptoticBoundaryFactor d k ξ)) := by
  rw [← constB_pow_div_constD_eq_asymptoticBoundaryFactor hd k ξ]
  have hratio := tendsto_criticalRadiusLogNum_div_log d k ξ
  have hrpow :
      Tendsto (fun n : ℕ ↦
        (criticalRadiusLogNum d k ξ n / Real.log (n : ℝ)) ^
          (constB d * criticalRadiusLogCoeff d k))
        atTop (𝓝 1) := by
    have h1 : (1 : ℝ) ^ (constB d * criticalRadiusLogCoeff d k) = 1 := Real.one_rpow _
    conv => rhs; rw [← h1]
    exact hratio.rpow_const (Or.inl one_ne_zero)
  have hmul :
      Tendsto (fun n : ℕ ↦
        constB d ^ k / (Real.exp (constB d * ξ) * constD d * (k ! : ℝ)) *
          (criticalRadiusLogNum d k ξ n / Real.log (n : ℝ)) ^
            (constB d * criticalRadiusLogCoeff d k))
        atTop (𝓝 (constB d ^ k / (Real.exp (constB d * ξ) * constD d * (k ! : ℝ)))) := by
    simpa only [mul_one] using hrpow.const_mul
      (constB d ^ k / (Real.exp (constB d * ξ) * constD d * (k ! : ℝ)))
  refine hmul.congr' ?_
  have hpos_ev : ∀ᶠ n : ℕ in atTop, 0 < criticalRadiusLogNum d k ξ n / Real.log (n : ℝ) :=
    hratio.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop 1, hpos_ev] with n hn hq_pos
  have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt
  have hnum_pos : 0 < criticalRadiusLogNum d k ξ n := by
    have := mul_pos hq_pos hlog_pos
    rwa [div_mul_cancel₀ _ hlog_pos.ne'] at this
  dsimp [secondTermLeading]
  congr 1
  rw [constB_add_inv_sub_one hd, Real.rpow_zero, one_mul]
  rw [Real.div_rpow hnum_pos.le hlog_pos.le]
  have hexp := constB_mul_criticalRadiusLogCoeff_add hd k
  have hnum_split :
      (criticalRadiusLogNum d k ξ n) ^ k =
        (criticalRadiusLogNum d k ξ n) ^ (constB d * criticalRadiusLogCoeff d k) *
          (criticalRadiusLogNum d k ξ n) ^ (1 - 1 / (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← hexp, ← Real.rpow_add hnum_pos]
    ring_nf
  rw [hnum_split]
  have hr2_ne : (criticalRadiusLogNum d k ξ n) ^ (1 - 1 / (d : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hnum_pos _).ne'
  have hlog_rpow_ne : (Real.log (n : ℝ)) ^ (constB d * criticalRadiusLogCoeff d k) ≠ 0 :=
    (Real.rpow_pos_of_pos hlog_pos _).ne'
  field_simp [hr2_ne, hlog_rpow_ne]

end Papers.arxiv_2507_11879

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Jeffrey W. Banks, William D.
   Henshaw, Donald W. Schwendeman, "An Optimal O(N) Helmholtz Solver for Complex Geometry using
   WaveHoltz and Overset Grids", arXiv:2504.03074, https://arxiv.org/abs/2504.03074. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03074.Defs
public import PaperLib.Analysis.SpecialFunctions.CosineFilter
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.Complex.Norm

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Discrete Time-Stepping Corrections, Discrete Filter Contraction, and CFL Stability

Formalizes Appendix A (`timeCorrections.tex`, `discreteBeta.tex`) and the Cartesian von Neumann
CFL stability analysis (`numericalApproach.tex`) of `arXiv:2504.03074` under standard Lean axioms:
explicit/implicit dispersion corrections, trapezoidal and discrete-sinc filter identities, global
strict contraction $|\beta_d(\lambda)| < 1$ ($N_t \ge 5$), and order-2/4 Cartesian CFL bounds.
-/

public section

namespace Papers.arxiv_2504_03074

open Real
open scoped Real

/-! ### Elementary trigonometric and grid helpers -/

private lemma cos_lt_inv_one_add_sq_div_two {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π / 2) :
    cos θ < 1 / (1 + θ ^ 2 / 2) := by
  set s := θ / 2 with hs_def; have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith [pi_lt_four]
  have hcos : cos θ ≤ 1 - 2 * (s - s ^ 3 / 6) ^ 2 := by
    rw [show θ = 2 * s by linarith, cos_two_mul']
    nlinarith only [sin_gt_sub_cube hs0, sin_sq_add_cos_sq s, hs0,
      show s ^ 3 < s by nlinarith only [hs0, show s ^ 2 < 1 by nlinarith only [hs0, hs1]]]
  rw [lt_div_iff₀ (by positivity), show θ ^ 2 / 2 = 2 * s ^ 2 by rw [hs_def]; ring]
  have hq : 0 < 60 - 23 * s ^ 2 + 2 * s ^ 4 := by nlinarith only [hs0, hs1, sq_nonneg (s ^ 2)]
  nlinarith only [hcos, show 0 < s ^ 4 * (60 - 23 * s ^ 2 + 2 * s ^ 4) / 18 by positivity,
    show 1 - (1 - 2 * (s - s ^ 3 / 6) ^ 2) * (1 + 2 * s ^ 2) =
      s ^ 4 * (60 - 23 * s ^ 2 + 2 * s ^ 4) / 18 by ring, sq_nonneg s]

private lemma sinc_mul_quad_lt_one {y : ℝ} (hy0 : y ≠ 0) (hy : |y| ≤ π) :
    sinc y * (1 + y ^ 2 / (3 * π ^ 2)) < 1 := by
  set z := |y|; have hz0 : 0 < z := abs_pos.mpr hy0
  have hz_eq : sinc y = sin z / z := by
    rcases lt_or_gt_of_ne hy0 with h | h <;>
      simp [z, sinc_of_ne_zero hy0, abs_of_neg, abs_of_pos, h]
  have hsinc_le : sinc y ≤ 1 - y ^ 2 / (2 * π ^ 2) := by
    have hcos := cos_le_one_sub_mul_cos_sq (x := z / 2) (by
      rw [abs_of_pos (by linarith)]; linarith)
    rw [div_pow, show z ^ 2 = y ^ 2 by simp only [z, sq_abs],
      show 2 / π ^ 2 * (y ^ 2 / 2 ^ 2) = y ^ 2 / (2 * π ^ 2) by ring] at hcos
    rw [hz_eq, div_le_iff₀ hz0, show sin z = 2 * sin (z / 2) * cos (z / 2) by
      rw [← sin_two_mul (z / 2)]; congr 1; ring]
    nlinarith only [sin_le (show 0 ≤ z / 2 by linarith), hcos, hz0,
      cos_nonneg_of_mem_Icc (x := z / 2) ⟨by linarith [pi_pos], by linarith⟩,
      sin_nonneg_of_nonneg_of_le_pi (x := z / 2) (by linarith) (by linarith)]
  nlinarith only [hsinc_le, show 0 < y ^ 2 / (6 * π ^ 2) + y ^ 4 / (6 * π ^ 4) by positivity,
    show (0 : ℝ) < 1 + y ^ 2 / (3 * π ^ 2) by positivity,
    show 1 - (1 - y ^ 2 / (2 * π ^ 2)) * (1 + y ^ 2 / (3 * π ^ 2)) =
      y ^ 2 / (6 * π ^ 2) + y ^ 4 / (6 * π ^ 4) by ring]

private lemma tan_le_tan_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < π / 2) :
    tan a ≤ tan b :=
  strictMonoOn_tan.monotoneOn ⟨by linarith [pi_pos], by linarith⟩ ⟨by linarith [pi_pos], hb⟩ hab

private lemma div_tan_bounds {t : ℝ} (ht0 : t ≠ 0) (ht : |t| ≤ π / 6) :
    0 < t / tan t ∧ t / tan t < 1 ∧ 0 < t * tan t ∧ t * tan t ≤ 2 * t ^ 2 := by
  set z := |t|; have hz0 : 0 < z := abs_pos.mpr ht0
  have hlt : z < tan z := lt_tan hz0 (by linarith [pi_pos])
  have hcos : (1 : ℝ) / 2 ≤ cos z := cos_pi_div_three ▸
    cos_le_cos_of_nonneg_of_le_pi hz0.le (by linarith [pi_pos]) (by linarith)
  have hle : tan z ≤ 2 * z := by
    rw [tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]; nlinarith only [sin_le hz0.le, hcos, hz0]
  have hsign : t / tan t = z / tan z ∧ t * tan t = z * tan z := by
    rcases lt_or_gt_of_ne ht0 with h | h <;> simp [z, abs_of_neg, abs_of_pos, h]
  rw [hsign.1, hsign.2]
  exact ⟨div_pos hz0 (hz0.trans hlt), (div_lt_one (hz0.trans hlt)).mpr hlt,
    mul_pos hz0 (hz0.trans hlt), by nlinarith only [hz0, hle, show z ^ 2 = t ^ 2 by simp [z]]⟩

private lemma cos_add_div_sin_add {a b : ℝ} (hca : cos a ≠ 0) (hcb : cos b ≠ 0)
    (hs : sin (a + b) ≠ 0) :
    cos (a + b) / sin (a + b) = (1 - tan a * tan b) / (tan a + tan b) := by
  have hsum : tan a + tan b ≠ 0 := fun hz ↦ hs <| by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos] at hz
    have h1 := congr_arg (· * (cos a * cos b)) hz; field_simp [hca, hcb] at h1
    rw [sin_add]; linarith
  rw [div_eq_div_iff hs hsum, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  field_simp [hca, hcb]; rw [cos_add, sin_add]

private lemma tan_sub_eq {a b : ℝ} (ha : cos a ≠ 0) (hb : cos b ≠ 0) (hab : cos (a - b) ≠ 0) :
    tan a - tan b = tan (a - b) * (1 + tan a * tan b) := by
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  field_simp [ha, hb, hab]; rw [sin_sub, cos_sub]

private lemma secondOrderDiff_mul_cos (dt ω U : ℝ) (n : ℤ) :
    secondOrderDiff dt (fun k ↦ U * cos (ω * ((k : ℝ) * dt))) n =
      -(4 * sin (ω * dt / 2) ^ 2 / dt ^ 2) * U * cos (ω * ((n : ℝ) * dt)) := by
  have harg : ∀ k : ℤ, ω * ((k : ℝ) * dt) = (ω * dt) * (k : ℝ) := fun k ↦ by ring
  rw [show secondOrderDiff dt (fun k ↦ U * cos (ω * ((k : ℝ) * dt))) n =
      U * secondOrderDiff dt (fun k ↦ cos ((ω * dt) * (k : ℝ))) n by
      simp only [secondOrderDiff_apply, harg]; ring,
    secondOrderDiff_cos, ← harg n]; ring

private lemma filter_grid_params {ω T dt : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt)
    (hT : T = waveHoltzPeriod ω) (hdt : dt = T / (Nt : ℝ)) :
    1 ≤ Nt ∧ (Nt : ℝ) ≠ 0 ∧ 0 < dt ∧ T = (Nt : ℝ) * dt ∧
      ω * dt = 2 * π / (Nt : ℝ) ∧ 0 < ω * dt ∧ ω * dt < π / 2 := by
  have hNtR : (Nt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNt_ge : (5 : ℝ) ≤ Nt := by exact_mod_cast hNt
  have hθ : ω * dt = 2 * π / (Nt : ℝ) := by
    rw [hdt, hT, waveHoltzPeriod_apply]; field_simp [hω.ne', hNtR]
  exact ⟨by omega, hNtR, by rw [hdt, hT]; exact div_pos (waveHoltzPeriod_pos hω) (by positivity),
    by rw [hdt]; exact (mul_div_cancel₀ T hNtR).symm, hθ,
    by rw [hθ]; positivity, by rw [hθ, div_lt_div_iff₀ (by linarith) two_pos]; nlinarith [pi_pos]⟩

/-! ### 1. Explicit time-stepping dispersion correction -/

/-- Positivity of `explicitTimeStep ω Nt` for $\omega > 0$ and $N_t \ge 2$. -/
theorem explicitTimeStep_pos {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 2 ≤ Nt) :
    0 < explicitTimeStep ω Nt := by
  rw [explicitTimeStep_apply]; have hNt_ge : (2 : ℝ) ≤ Nt := by exact_mod_cast hNt
  exact mul_pos (by positivity) (sin_pos_of_pos_of_lt_pi (div_pos pi_pos (by linarith))
    (by rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos]))

/-- Positivity of `explicitModifiedFreq ω Nt` for $\omega > 0$ and $N_t \ge 2$. -/
theorem explicitModifiedFreq_pos {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 2 ≤ Nt) :
    0 < explicitModifiedFreq ω Nt := by
  rw [explicitModifiedFreq_apply]; have := explicitTimeStep_pos hω hNt; positivity

/-- Phase increment identity $\omega_e \Delta t = 2\pi / N_t$ for explicit time-stepping. -/
theorem explicitModifiedFreq_mul_timeStep {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 2 ≤ Nt) :
    explicitModifiedFreq ω Nt * explicitTimeStep ω Nt = 2 * π / (Nt : ℝ) := by
  rw [explicitModifiedFreq_apply, div_mul_eq_div_div,
    div_mul_cancel₀ _ (explicitTimeStep_pos hω hNt).ne']

/-- Modified fundamental period identity $\tilde{T} = 2\pi / \omega_e = N_t \Delta t$. -/
theorem explicitModifiedPeriod_eq {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 2 ≤ Nt) :
    waveHoltzPeriod (explicitModifiedFreq ω Nt) = (Nt : ℝ) * explicitTimeStep ω Nt := by
  have hdt := (explicitTimeStep_pos hω hNt).ne'
  rw [waveHoltzPeriod_apply, explicitModifiedFreq_apply]; field_simp [hdt]

/-- Explicit dispersion relation $\sin(\omega_e \Delta t / 2) / (\Delta t / 2) = \omega$. -/
theorem explicitModifiedFreq_dispersion {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 2 ≤ Nt) :
    sin (explicitModifiedFreq ω Nt * explicitTimeStep ω Nt / 2) /
      (explicitTimeStep ω Nt / 2) = ω := by
  rw [explicitModifiedFreq_mul_timeStep hω hNt,
    show 2 * π / (Nt : ℝ) / 2 = π / (Nt : ℝ) by ring, explicitTimeStep_apply]
  have hNt_ge : (2 : ℝ) ≤ Nt := by exact_mod_cast hNt
  have hsin : sin (π / (Nt : ℝ)) ≠ 0 := (sin_pos_of_pos_of_lt_pi (div_pos pi_pos (by linarith))
    (by rw [div_lt_iff₀ (by linarith)]; nlinarith [pi_pos])).ne'
  field_simp [hω.ne', hsin]

/-- Inverse-sine formula $\omega_e = \frac{2}{\Delta t}\arcsin(\omega \Delta t / 2)$. -/
theorem explicitModifiedFreq_eq_arcsin {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 2 ≤ Nt) :
    explicitModifiedFreq ω Nt = explicitAdjustedEig (explicitTimeStep ω Nt) ω := by
  have hNt_ge : (2 : ℝ) ≤ Nt := by exact_mod_cast hNt
  have hdt := (explicitTimeStep_pos hω hNt).ne'
  rw [explicitAdjustedEig_apply, show ω * explicitTimeStep ω Nt / 2 = sin (π / (Nt : ℝ)) by
      rw [explicitTimeStep_apply]; field_simp [hω.ne'],
    arcsin_sin (by linarith [div_pos pi_pos (show (0 : ℝ) < Nt by linarith), pi_pos])
      (div_le_div_of_nonneg_left pi_pos.le two_pos hNt_ge), explicitModifiedFreq_apply]
  field_simp [hdt]

/-- Strict frequency shift $\omega < \omega_e$ for explicit time-stepping with $N_t \ge 2$. -/
theorem lt_explicitModifiedFreq {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 2 ≤ Nt) :
    ω < explicitModifiedFreq ω Nt := by
  have hNt_pos : (0 : ℝ) < Nt := by positivity
  rw [explicitModifiedFreq_apply, lt_div_iff₀ (mul_pos hNt_pos (explicitTimeStep_pos hω hNt)),
    explicitTimeStep_apply, show ω * ((Nt : ℝ) * ((2 / ω) * sin (π / (Nt : ℝ)))) =
      2 * ((Nt : ℝ) * sin (π / (Nt : ℝ))) by field_simp [hω.ne']]
  nlinarith only [sin_lt (div_pos pi_pos hNt_pos), hNt_pos, mul_div_cancel₀ π hNt_pos.ne']

/-- Explicit time-periodic cosine solution iff $L_{ph} U + \omega^2 U = f$. -/
theorem explicitTimePeriodic_iff_discreteHelmholtz {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 2 ≤ Nt)
    (U f L_U : ℝ) :
    (∀ n : ℤ, secondOrderDiff (explicitTimeStep ω Nt)
        (fun k ↦ U * cos (explicitModifiedFreq ω Nt * ((k : ℝ) * explicitTimeStep ω Nt))) n =
      L_U * cos (explicitModifiedFreq ω Nt * ((n : ℝ) * explicitTimeStep ω Nt)) -
        f * cos (explicitModifiedFreq ω Nt * ((n : ℝ) * explicitTimeStep ω Nt))) ↔
      L_U + ω ^ 2 * U = f := by
  set dt := explicitTimeStep ω Nt; set ωe := explicitModifiedFreq ω Nt
  have hdt := (explicitTimeStep_pos hω hNt).ne'
  have hdisp : 4 * sin (ωe * dt / 2) ^ 2 / dt ^ 2 = ω ^ 2 := by
    rw [show 4 * sin (ωe * dt / 2) ^ 2 / dt ^ 2 = (sin (ωe * dt / 2) / (dt / 2)) ^ 2 by
      field_simp [hdt]; ring, explicitModifiedFreq_dispersion hω hNt]
  refine ⟨fun h ↦ ?_, fun h n ↦ by
    rw [secondOrderDiff_mul_cos, hdisp]; linear_combination -cos (ωe * ((n : ℝ) * dt)) * h⟩
  have h0 := h 0; rw [secondOrderDiff_mul_cos, hdisp] at h0; simp at h0; linarith

/-! ### 2. Implicit time-stepping dispersion correction -/

/-- Exact threshold characterization $0 < \cos(2\pi / N_t) < 1 \iff N_t \ge 5$ ($N_t \ge 1$). -/
theorem cos_two_pi_div_pos_and_lt_one_iff {Nt : ℕ} (hNt : 1 ≤ Nt) :
    0 < cos (2 * π / (Nt : ℝ)) ∧ cos (2 * π / (Nt : ℝ)) < 1 ↔ 5 ≤ Nt := by
  refine ⟨fun ⟨hpos, hlt⟩ ↦ by_contra fun h ↦ ?_, fun h5 ↦ ?_⟩
  · push Not at h; interval_cases Nt
    · norm_num [cos_two_pi] at hlt
    · norm_num [cos_pi] at hpos
    · linarith [cos_neg_of_pi_div_two_lt_of_lt (x := 2 * π / 3) (by linarith [pi_pos])
        (by linarith [pi_pos]), show 2 * π / ((3 : ℕ) : ℝ) = 2 * π / 3 by norm_num]
    · rw [show 2 * π / ((4 : ℕ) : ℝ) = π / 2 by push_cast; ring, cos_pi_div_two] at hpos; linarith
  · have hNt_ge : (5 : ℝ) ≤ Nt := by exact_mod_cast h5
    have harg0 : 0 < 2 * π / (Nt : ℝ) := by positivity
    have harg1 : 2 * π / (Nt : ℝ) < π / 2 := by
      rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith [pi_pos]
    exact ⟨cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], harg1⟩, by
      simpa [cos_zero] using strictAntiOn_cos ⟨le_refl 0, pi_pos.le⟩
        ⟨harg0.le, by linarith [pi_pos]⟩ harg0⟩

/-- Positivity of `implicitTimeStep ω Nt` for $\omega > 0$ and $N_t \ge 5$. -/
theorem implicitTimeStep_pos {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt) :
    0 < implicitTimeStep ω Nt := by
  obtain ⟨hpos, hlt⟩ := (cos_two_pi_div_pos_and_lt_one_iff (by omega)).mpr hNt
  rw [implicitTimeStep_apply]
  exact mul_pos (by positivity) (sqrt_pos.mpr (by rw [sub_pos, lt_div_iff₀ hpos]; linarith))

/-- Positivity of `implicitModifiedFreq ω Nt` for $\omega > 0$ and $N_t \ge 5$. -/
theorem implicitModifiedFreq_pos {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt) :
    0 < implicitModifiedFreq ω Nt := by
  rw [implicitModifiedFreq_apply]; have := implicitTimeStep_pos hω hNt; positivity

/-- Phase increment identity $\omega_i \Delta t = 2\pi / N_t$ for implicit time-stepping. -/
theorem implicitModifiedFreq_mul_timeStep {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt) :
    implicitModifiedFreq ω Nt * implicitTimeStep ω Nt = 2 * π / (Nt : ℝ) := by
  rw [implicitModifiedFreq_apply, div_mul_eq_div_div,
    div_mul_cancel₀ _ (implicitTimeStep_pos hω hNt).ne']

/-- Sub-quarter-period phase range $\omega_i \Delta t \in (0, \pi / 2)$ for $N_t \ge 5$. -/
theorem implicitModifiedFreq_mul_timeStep_mem_Ioo {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt) :
    implicitModifiedFreq ω Nt * implicitTimeStep ω Nt ∈ Set.Ioo 0 (π / 2) := by
  rw [implicitModifiedFreq_mul_timeStep hω hNt]
  have hNt_ge : (5 : ℝ) ≤ Nt := by exact_mod_cast hNt
  exact ⟨by positivity, by rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith [pi_pos]⟩

/-- Modified fundamental period identity $\tilde{T} = 2\pi / \omega_i = N_t \Delta t$. -/
theorem implicitModifiedPeriod_eq {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt) :
    waveHoltzPeriod (implicitModifiedFreq ω Nt) = (Nt : ℝ) * implicitTimeStep ω Nt := by
  have hdt := (implicitTimeStep_pos hω hNt).ne'
  rw [waveHoltzPeriod_apply, implicitModifiedFreq_apply]; field_simp [hdt]

/-- Cosine dispersion identity $\cos(\omega_i \Delta t) = 1 / (1 + (\omega \Delta t)^2 / 2)$. -/
theorem cos_implicitModifiedFreq_mul_timeStep {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt) :
    cos (implicitModifiedFreq ω Nt * implicitTimeStep ω Nt) =
      1 / (1 + (ω * implicitTimeStep ω Nt) ^ 2 / 2) := by
  obtain ⟨hpos, hlt⟩ := (cos_two_pi_div_pos_and_lt_one_iff (by omega)).mpr hNt
  rw [implicitModifiedFreq_mul_timeStep hω hNt,
    show (ω * implicitTimeStep ω Nt) ^ 2 = 2 / cos (2 * π / (Nt : ℝ)) - 2 by
      rw [implicitTimeStep_apply, show ω * ((1 / ω) * sqrt (2 / cos (2 * π / (Nt : ℝ)) - 2)) =
        sqrt (2 / cos (2 * π / (Nt : ℝ)) - 2) by field_simp [hω.ne'],
        sq_sqrt (by rw [sub_nonneg, le_div_iff₀ hpos]; linarith)]]
  field_simp [hpos.ne']; ring

/-- Implicit dispersion relation for `implicitModifiedFreq` and `implicitTimeStep`. -/
theorem implicitModifiedFreq_dispersion {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt) :
    (2 - 2 * cos (implicitModifiedFreq ω Nt * implicitTimeStep ω Nt)) /
      (implicitTimeStep ω Nt ^ 2 * cos (implicitModifiedFreq ω Nt * implicitTimeStep ω Nt)) =
      ω ^ 2 := by
  have hdt := (implicitTimeStep_pos hω hNt).ne'
  rw [cos_implicitModifiedFreq_mul_timeStep hω hNt]; field_simp [hdt]; ring

/-- Inverse-cosine formula $\omega_i = \Delta t^{-1}\arccos((1 + (\omega\Delta t)^2/2)^{-1})$. -/
theorem implicitModifiedFreq_eq_arccos {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt) :
    implicitModifiedFreq ω Nt = implicitAdjustedEig (implicitTimeStep ω Nt) ω := by
  have hmem := implicitModifiedFreq_mul_timeStep_mem_Ioo hω hNt
  have hdt := (implicitTimeStep_pos hω hNt).ne'
  rw [implicitAdjustedEig_apply, ← cos_implicitModifiedFreq_mul_timeStep hω hNt,
    arccos_cos hmem.1.le (by linarith [hmem.2, pi_pos])]; field_simp [hdt]

/-- Strict downward frequency shift $\omega_i < \omega$ for implicit time-stepping. -/
theorem implicitModifiedFreq_lt {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt) :
    implicitModifiedFreq ω Nt < ω := by
  have hdt := implicitTimeStep_pos hω hNt
  have hmem := implicitModifiedFreq_mul_timeStep_mem_Ioo hω hNt
  have hlt := cos_lt_inv_one_add_sq_div_two hmem.1 hmem.2
  rw [cos_implicitModifiedFreq_mul_timeStep hω hNt,
    div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
  have h1 := mul_pos (implicitModifiedFreq_pos hω hNt) hdt
  have h2 := mul_pos hω hdt
  exact lt_of_mul_lt_mul_right (by nlinarith only [hlt, h1, h2]) hdt.le

/-- Implicit time-periodic cosine solution iff $L_{ph} U + \omega^2 U = f$. -/
theorem implicitTimePeriodic_iff_discreteHelmholtz {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 5 ≤ Nt)
    (U f L_U : ℝ) :
    (∀ n : ℤ, secondOrderDiff (implicitTimeStep ω Nt)
        (fun k ↦ U * cos (implicitModifiedFreq ω Nt * ((k : ℝ) * implicitTimeStep ω Nt))) n =
      (1 / 2) * (L_U * cos (implicitModifiedFreq ω Nt *
          (((n + 1 : ℤ) : ℝ) * implicitTimeStep ω Nt)) +
        L_U * cos (implicitModifiedFreq ω Nt * (((n - 1 : ℤ) : ℝ) * implicitTimeStep ω Nt))) -
      f * cos (implicitModifiedFreq ω Nt * ((n : ℝ) * implicitTimeStep ω Nt)) *
        cos (implicitModifiedFreq ω Nt * implicitTimeStep ω Nt)) ↔ L_U + ω ^ 2 * U = f := by
  set dt := implicitTimeStep ω Nt; set ωi := implicitModifiedFreq ω Nt
  have hmem := implicitModifiedFreq_mul_timeStep_mem_Ioo hω hNt
  have hcos_pos := cos_pos_of_mem_Ioo ⟨by linarith [hmem.1, pi_pos], hmem.2⟩
  have hdt := (implicitTimeStep_pos hω hNt).ne'
  have hdisp : 4 * sin (ωi * dt / 2) ^ 2 / dt ^ 2 = ω ^ 2 * cos (ωi * dt) := by
    have h := implicitModifiedFreq_dispersion hω hNt; have hc := cos_two_mul' (ωi * dt / 2)
    rw [show 2 * (ωi * dt / 2) = ωi * dt by ring] at hc
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 hdt) hcos_pos.ne')] at h
    rw [div_eq_iff (pow_ne_zero 2 hdt)]; linear_combination h + 2 * hc + 2 * sin_sq_add_cos_sq _
  have hrhs : ∀ n : ℤ, (1 / 2) * (L_U * cos (ωi * (((n + 1 : ℤ) : ℝ) * dt)) +
        L_U * cos (ωi * (((n - 1 : ℤ) : ℝ) * dt))) -
      f * cos (ωi * ((n : ℝ) * dt)) * cos (ωi * dt) =
        (L_U - f) * cos (ωi * ((n : ℝ) * dt)) * cos (ωi * dt) := fun n ↦ by
    rw [show ωi * (((n + 1 : ℤ) : ℝ) * dt) = ωi * ((n : ℝ) * dt) + ωi * dt by push_cast; ring,
      show ωi * (((n - 1 : ℤ) : ℝ) * dt) = ωi * ((n : ℝ) * dt) - ωi * dt by push_cast; ring,
      cos_add, cos_sub]; ring
  refine ⟨fun h ↦ ?_, fun h n ↦ by
    rw [secondOrderDiff_mul_cos, hdisp, hrhs n]
    linear_combination -(cos (ωi * ((n : ℝ) * dt)) * cos (ωi * dt)) * h⟩
  have h0 := h 0; rw [secondOrderDiff_mul_cos, hdisp, hrhs 0] at h0; simp at h0
  nlinarith only [h0, hcos_pos]

/-! ### 3. Discrete cosine filter, trapezoidal bridge, and global strict contraction -/

/-- Uniform trapezoidal discrete cosine filter as `intervalIntegral.compositeTrapezoidal`. -/
theorem discreteCosineFilter_eq_compositeTrapezoidal {ω T α dt : ℝ} {Nt : ℕ}
    (hNt : 1 ≤ Nt) (hdt : dt = T / (Nt : ℝ)) (lam : ℝ) :
    discreteCosineFilter ω T α dt Nt (fun n ↦ dt * uniformTrapWeight Nt n) lam =
      (2 / T) * intervalIntegral.compositeTrapezoidal
        (fun t ↦ (cos (ω * t) - α / 2) * cos (lam * t)) 0 T Nt := by
  have hNt0 : Nt ≠ 0 := by omega
  let g : ℝ → ℝ := fun t ↦ (cos (ω * t) - α / 2) * cos (lam * t)
  have hstep : intervalIntegral.trapezoidalStep 0 T Nt = dt := by
    rw [intervalIntegral.trapezoidalStep_def, sub_zero, hdt]
  rw [discreteCosineFilter_def,
    intervalIntegral.compositeTrapezoidal_eq_step_mul_sum_Ico g 0 T hNt0, hstep]; congr 1
  simp_rw [mul_assoc, show ∀ t, (cos (ω * t) - α / 2) * cos (lam * t) = g t from fun _ ↦ rfl]
  rw [Finset.sum_range_succ, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_of_lt_of_le Nat.zero_lt_one hNt)]
  simp only [Nat.cast_zero, zero_mul, uniformTrapWeight_zero, uniformTrapWeight_self,
    show (Nt : ℝ) * dt = T by rw [hdt]; exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hNt0)]
  rw [show ∑ k ∈ Finset.Ico 1 Nt, dt * (uniformTrapWeight Nt k * g ((k : ℝ) * dt)) =
      dt * ∑ k ∈ Finset.Ico 1 Nt, g (intervalIntegral.trapezoidalNode 0 T Nt k) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [uniformTrapWeight_of_mem_Ioo ⟨by linarith [(Finset.mem_Ico.mp hk).1],
      (Finset.mem_Ico.mp hk).2⟩, intervalIntegral.trapezoidalNode_def, hstep, zero_add, one_mul]]
  ring

/-- Three-term discrete-sinc decomposition of the uniform trapezoidal discrete cosine filter. -/
theorem discreteCosineFilter_eq_three_discreteSinc {ω T α dt : ℝ} {Nt : ℕ}
    (hNt : 1 ≤ Nt) (hdt : dt = T / (Nt : ℝ)) (hT : T ≠ 0) (lam : ℝ) :
    discreteCosineFilter ω T α dt Nt (fun n ↦ dt * uniformTrapWeight Nt n) lam =
      discreteSinc (ω + lam) T Nt + discreteSinc (ω - lam) T Nt - α * discreteSinc lam T Nt := by
  have hNtR : (Nt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [discreteCosineFilter_uniformTrap_eq hNt (by rw [hdt]; exact div_ne_zero hT hNtR)
    (by rw [hdt]; exact (mul_div_cancel₀ T hNtR).symm) lam]
  simp_rw [discreteSinc_eq_trapezoidalCosSum_div hNt hT, ← hdt]; ring

/-- Vanishing of `discreteSinc` at non-aliased integer harmonics $m\omega$ ($N_t \nmid m$). -/
theorem discreteSinc_mul_omega_eq_zero_of_not_dvd {ω : ℝ} {Nt m : ℕ}
    (hω : 0 < ω) (hNt : 1 ≤ Nt) (hm : ¬ Nt ∣ m) :
    discreteSinc ((m : ℝ) * ω) (waveHoltzPeriod ω) Nt = 0 := by
  have hNtR : (Nt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [discreteSinc_eq_trapezoidalCosSum_div hNt (waveHoltzPeriod_pos hω).ne',
    show (m : ℝ) * ω * (waveHoltzPeriod ω / (Nt : ℝ)) = 2 * π * (m : ℝ) / (Nt : ℝ) by
      rw [waveHoltzPeriod_apply]; field_simp [hω.ne', hNtR]]
  have hsin : sin (2 * π * (m : ℝ) / (Nt : ℝ) / 2) ≠ 0 := fun hz ↦ by
    rw [show 2 * π * (m : ℝ) / (Nt : ℝ) / 2 = (m : ℝ) * π / (Nt : ℝ) by ring,
      sin_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    have hmul : (k : ℝ) * (Nt : ℝ) * π = (m : ℝ) * π := by
      rw [mul_right_comm, hk, div_mul_cancel₀ _ hNtR]
    have heqZ : k * (Nt : ℤ) = (m : ℤ) := by
      exact_mod_cast mul_right_cancel₀ pi_ne_zero hmul
    exact hm (Int.ofNat_dvd.mp ⟨k, by linarith⟩)
  rw [trapezoidalCosSum_eq_zero_of_mul_eq_two_pi_int hNt hsin
    ⟨(m : ℤ), by push_cast; field_simp [hNtR]⟩, mul_zero]

/-- Aliasing at the sampling harmonic $N_t \omega$: `discreteSinc` evaluates to $1$. -/
theorem discreteSinc_mul_Nt_omega_eq_one {ω : ℝ} {Nt : ℕ} (hω : 0 < ω) (hNt : 1 ≤ Nt) :
    discreteSinc ((Nt : ℝ) * ω) (waveHoltzPeriod ω) Nt = 1 := by
  have hNtR : (Nt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [discreteSinc_def]; dsimp only
  rw [show (Nt : ℝ) * ω * (waveHoltzPeriod ω / (Nt : ℝ)) / 2 = π by
    rw [waveHoltzPeriod_apply]; field_simp [hω.ne', hNtR], sin_pi]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Exact derivative of the uniform trapezoidal discrete cosine filter at $\lambda = \omega$. -/
theorem deriv_discreteCosineFilter_self_eq {ω T α dt : ℝ} {Nt : ℕ}
    (hω : 0 < ω) (hNt : 5 ≤ Nt) (hT : T = waveHoltzPeriod ω) (hdt : dt = T / (Nt : ℝ)) :
    deriv (discreteCosineFilter ω T α dt Nt (fun n ↦ dt * uniformTrapWeight Nt n)) ω =
      (dt / 2) * (1 / tan (ω * dt) - α / tan (ω * dt / 2)) := by
  obtain ⟨hNt1, hNtR, hdt_pos, hT_eq, hθ, hθ_pos, hθ_lt⟩ := filter_grid_params hω hNt hT hdt
  rw [show discreteCosineFilter ω T α dt Nt (fun n ↦ dt * uniformTrapWeight Nt n) =
      fun x ↦ (1 / (Nt : ℝ)) * (trapezoidalCosSum Nt ((ω - x) * dt) +
        trapezoidalCosSum Nt ((ω + x) * dt) - α * trapezoidalCosSum Nt (x * dt)) from
    funext fun x ↦ discreteCosineFilter_uniformTrap_eq hNt1 hdt_pos.ne' hT_eq x]
  have hd (f : ℝ → ℝ) (c : ℝ) (hf : HasDerivAt f c ω) : HasDerivAt
      (fun x ↦ trapezoidalCosSum Nt (f x)) (deriv (trapezoidalCosSum Nt) (f ω) * c) ω :=
    (hasDerivAt_trapezoidalCosSum Nt (f ω)).differentiableAt.hasDerivAt.comp ω hf
  have h1 := hd (fun x ↦ (ω - x) * dt) (-dt)
    (by simpa using ((hasDerivAt_const ω ω).fun_sub (hasDerivAt_id' ω)).mul_const dt)
  have h2 := hd (fun x ↦ (ω + x) * dt) dt
    (by simpa using ((hasDerivAt_const ω ω).fun_add (hasDerivAt_id' ω)).mul_const dt)
  have h3 := hd (fun x ↦ x * dt) dt (by simpa using (hasDerivAt_id' ω).mul_const dt)
  rw [(((h1.fun_add h2).fun_sub (h3.const_mul α)).const_mul (1 / (Nt : ℝ))).deriv]
  have hsθ := (sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [pi_pos])).ne'
  have hsh := (sin_pos_of_pos_of_lt_pi (x := ω * dt / 2) (by linarith) (by linarith [pi_pos])).ne'
  rw [show (ω - ω) * dt = 0 by ring, (hasDerivAt_trapezoidalCosSum Nt 0).deriv,
    deriv_trapezoidalCosSum_of_mul_eq_two_pi_int hNt1
      (by rwa [show (ω + ω) * dt / 2 = ω * dt by ring])
      ⟨2, by rw [show (ω + ω) * dt = 2 * (ω * dt) by ring, hθ]; push_cast; field_simp [hNtR]⟩,
    show (ω + ω) * dt / 2 = ω * dt by ring,
    deriv_trapezoidalCosSum_of_mul_eq_two_pi_int hNt1 hsh
      ⟨1, by rw [hθ]; push_cast; field_simp [hNtR]⟩, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  simp only [sin_zero, mul_zero, zero_mul, Finset.sum_const_zero, neg_zero, zero_add]
  field_simp [hNtR, hsθ, hsh, (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ_lt⟩).ne',
    (cos_pos_of_mem_Ioo (x := ω * dt / 2) ⟨by linarith [pi_pos], by linarith⟩).ne']

/-- Stationarity at $\lambda = \omega$ iff $\alpha = \alpha_{\mathrm{opt}}(\omega\Delta t)$. -/
theorem deriv_discreteCosineFilter_self_eq_zero_iff {ω T α dt : ℝ} {Nt : ℕ}
    (hω : 0 < ω) (hNt : 5 ≤ Nt) (hT : T = waveHoltzPeriod ω) (hdt : dt = T / (Nt : ℝ)) :
    deriv (discreteCosineFilter ω T α dt Nt (fun n ↦ dt * uniformTrapWeight Nt n)) ω = 0 ↔
      α = optimalDiscreteFilterAlpha (ω * dt) := by
  obtain ⟨_, _, hdt_pos, _, _, hθ_pos, hθ_lt⟩ := filter_grid_params hω hNt hT hdt
  have hth := (tan_pos_of_pos_of_lt_pi_div_two (x := ω * dt / 2) (by linarith) (by linarith)).ne'
  rw [deriv_discreteCosineFilter_self_eq hω hNt hT hdt,
    optimalDiscreteFilterAlpha_eq_tan_div_tan ⟨hθ_pos, by linarith [pi_pos]⟩ hθ_lt.ne]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h, div_div, mul_comm (tan (ω * dt)), ← div_div, div_self hth, sub_self, mul_zero]⟩
  have hsub := (mul_eq_zero.mp h).resolve_left (by linarith : dt / 2 ≠ 0)
  rw [(div_eq_iff hth).mp (by linarith : α / tan (ω * dt / 2) = 1 / tan (ω * dt))]; ring

/-! #### Tangent factorization and global strict contraction of `β_d` -/

private noncomputable def optTanKernel (Nt : ℕ) (φ : ℝ) : ℝ :=
  let c := tan (π / (Nt : ℝ)); let u := tan (φ / 2)
  (sin ((Nt : ℝ) * φ) / (2 * (Nt : ℝ))) *
    (2 * u * (1 + c ^ 2) / (u ^ 2 - c ^ 2) - (1 - c ^ 2) / (2 * u))

private lemma trapSum_add_period {Nt : ℕ} {θ ψ : ℝ} (hNt : 1 ≤ Nt) (hNθ : (Nt : ℝ) * θ = 2 * π)
    (hcθ : cos (θ / 2) ≠ 0) (hcψ : cos (ψ / 2) ≠ 0) (hs : sin ((θ + ψ) / 2) ≠ 0) :
    trapezoidalCosSum Nt (θ + ψ) =
      (sin ((Nt : ℝ) * ψ) / 2) *
        ((1 - tan (θ / 2) * tan (ψ / 2)) / (tan (θ / 2) + tan (ψ / 2))) := by
  rw [trapezoidalCosSum_eq_sin_mul_cos_div hNt hs,
    show (Nt : ℝ) * (θ + ψ) = (Nt : ℝ) * ψ + 2 * π by linarith, sin_add_two_pi,
    mul_div_mul_comm, show (θ + ψ) / 2 = θ / 2 + ψ / 2 by ring,
    cos_add_div_sin_add hcθ hcψ (by rwa [show θ / 2 + ψ / 2 = (θ + ψ) / 2 by ring])]

private lemma discreteCosineFilter_opt_eq_kernel {ω T dt lam : ℝ} {Nt : ℕ}
    (hω : 0 < ω) (hNt : 5 ≤ Nt) (hT : T = waveHoltzPeriod ω) (hdt : dt = T / (Nt : ℝ))
    (hφ0 : 0 < lam * dt) (hφπ : lam * dt < π) (hne : lam ≠ ω) :
    discreteCosineFilter ω T (optimalDiscreteFilterAlpha (ω * dt)) dt Nt
        (fun n ↦ dt * uniformTrapWeight Nt n) lam = optTanKernel Nt (lam * dt) := by
  obtain ⟨hNt1, hNtR, hdt_pos, hT_eq, hθ_eq, hθ_pos, hθ_lt⟩ := filter_grid_params hω hNt hT hdt
  set θ := ω * dt; set φ := lam * dt
  set c := tan (θ / 2) with hc_def; set u := tan (φ / 2) with hu_def
  have hNθ : (Nt : ℝ) * θ = 2 * π := by rw [hθ_eq]; exact mul_div_cancel₀ _ hNtR
  have hφ_ne : φ ≠ θ := fun h ↦ hne (mul_right_cancel₀ hdt_pos.ne' h)
  have hc_pos : 0 < c := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hu_pos : 0 < u := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hu_ne_c : u ≠ c := fun h ↦ hφ_ne <| by
    have h1 := strictMonoOn_tan.injOn (⟨by linarith, by linarith⟩ : φ / 2 ∈ Set.Ioo _ _)
      ⟨by linarith, by linarith⟩ h; linarith
  have hcθ := (cos_pos_of_mem_Ioo (x := θ / 2) ⟨by linarith [pi_pos], by linarith⟩).ne'
  have hcφ := (cos_pos_of_mem_Ioo (x := φ / 2) ⟨by linarith [pi_pos], by linarith⟩).ne'
  have hsφ := (sin_pos_of_pos_of_lt_pi (x := φ / 2) (by linarith) (by linarith)).ne'
  have huc1 : u - c ≠ 0 := sub_ne_zero.mpr hu_ne_c; have huc2 : u + c ≠ 0 := by linarith
  have hS1 : trapezoidalCosSum Nt (θ - φ) =
      (sin ((Nt : ℝ) * φ) / 2) * ((1 + c * u) / (u - c)) := by
    have hs : sin ((θ + -φ) / 2) ≠ 0 := by
      rcases lt_or_gt_of_ne hφ_ne with h | h
      · exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      · rw [show (θ + -φ) / 2 = -((φ - θ) / 2) by ring, sin_neg]
        linarith [sin_pos_of_pos_of_lt_pi (x := (φ - θ) / 2) (by linarith) (by linarith)]
    have h := trapSum_add_period hNt1 hNθ hcθ (by rwa [neg_div, cos_neg]) hs
    rw [← sub_eq_add_neg, mul_neg, sin_neg, show -φ / 2 = -(φ / 2) by ring, tan_neg,
      ← hc_def, ← hu_def, show c + -u = -(u - c) by ring] at h
    rw [h]; field_simp [huc1]; ring
  have hS2 : trapezoidalCosSum Nt (θ + φ) =
      (sin ((Nt : ℝ) * φ) / 2) * ((1 - c * u) / (u + c)) := by
    have h := trapSum_add_period hNt1 hNθ hcθ hcφ
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    rwa [← hc_def, ← hu_def, add_comm c u] at h
  have hα_eq : optimalDiscreteFilterAlpha θ = (1 - c ^ 2) / 2 := by
    rw [optimalDiscreteFilterAlpha_def, hc_def, tan_eq_sin_div_cos, div_pow,
      show cos θ = 2 * cos (θ / 2) ^ 2 - 1 by rw [← cos_two_mul (θ / 2)]; congr 1; ring,
      show sin (θ / 2) ^ 2 = 1 - cos (θ / 2) ^ 2 by linarith [sin_sq_add_cos_sq (θ / 2)]]
    field_simp [hcθ]; ring
  dsimp only [optTanKernel]
  rw [discreteCosineFilter_uniformTrap_eq hNt1 hdt_pos.ne' hT_eq lam,
    show π / (Nt : ℝ) = θ / 2 by rw [hθ_eq]; ring, show (ω - lam) * dt = θ - φ by ring,
    show (ω + lam) * dt = θ + φ by ring, show lam * dt = φ by rfl, hS1, hS2,
    trapezoidalCosSum_eq_sin_div_two_mul_tan hNt1 hsφ hcφ, hα_eq, ← hc_def, ← hu_def,
    show u ^ 2 - c ^ 2 = (u - c) * (u + c) by ring]
  field_simp [hNtR, hu_pos.ne', huc1, huc2]; ring

private lemma abs_optTanKernel_lt_one {Nt : ℕ} (hNt : 5 ≤ Nt) {φ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < π) (hφ_ne : φ ≠ 2 * π / (Nt : ℝ)) : |optTanKernel Nt φ| < 1 := by
  have hNt_ge : (5 : ℝ) ≤ Nt := by exact_mod_cast hNt
  have hNt_pos : (0 : ℝ) < Nt := by linarith
  set α := π / (2 * (Nt : ℝ)); set ul := tan α
  set c := tan (π / (Nt : ℝ)) with hc_def; set u := tan (φ / 2) with hu_def
  obtain ⟨h2α, h4α, h6α⟩ : 2 * α = π / (Nt : ℝ) ∧ 4 * α = 2 * π / (Nt : ℝ) ∧
      6 * α = 3 * π / (Nt : ℝ) := ⟨by simp [α]; ring, by simp [α]; ring, by simp [α]; ring⟩
  have hα_pos : 0 < α := div_pos pi_pos (by linarith)
  have hα_lt6 : α < π / 6 := div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith)
  have hu_pos : 0 < u := tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hul_pos : 0 < ul := tan_pos_of_pos_of_lt_pi_div_two hα_pos (by linarith [pi_pos])
  have hul_sq : ul ^ 2 ≤ 1 / 3 := by
    nlinarith only [hul_pos,
      tan_pi_div_six ▸ tan_le_tan_of_nonneg hα_pos.le hα_lt6.le (by linarith [pi_pos]),
      show (1 / sqrt 3) ^ 2 = 1 / 3 by rw [div_pow, one_pow, sq_sqrt (by norm_num)]]
  have hc_eq : c = 2 * ul / (1 - ul ^ 2) := by have h := tan_two_mul (x := α); rwa [h2α] at h
  have hc_pos : 0 < c := by rw [hc_eq]; exact div_pos (by linarith) (by linarith)
  have hc_lt : c < 1 := hc_def.symm ▸ tan_pi_div_four ▸ strictMonoOn_tan
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    (div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith))
  have h1c : 0 < 1 - c ^ 2 := by nlinarith only [hc_pos, hc_lt]
  have hul_lt_c : ul < c := by
    rw [hc_eq, lt_div_iff₀ (by linarith)]; nlinarith only [hul_pos, hul_sq]
  by_cases h1 : φ ≤ π / (Nt : ℝ)
  · have hu_le : u ≤ ul := tan_le_tan_of_nonneg (by linarith) (by linarith) (by linarith [pi_pos])
    have hsin_nn : 0 ≤ sin ((Nt : ℝ) * φ) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by rw [← mul_div_cancel₀ π hNt_pos.ne']; exact mul_le_mul_of_nonneg_left h1 hNt_pos.le)
    have hcu : 0 < c ^ 2 - u ^ 2 := by nlinarith only [hu_pos, hu_le, hul_lt_c]
    have hneg : -optTanKernel Nt φ =
        (sin ((Nt : ℝ) * φ) / (2 * (Nt : ℝ))) * (2 * u * (1 + c ^ 2) / (c ^ 2 - u ^ 2)) +
        ((1 - c ^ 2) / 2) * (sin ((Nt : ℝ) * φ) / (2 * (Nt : ℝ) * u)) := by
      dsimp only [optTanKernel]; rw [← hc_def, ← hu_def]
      field_simp [hNt_pos.ne', hu_pos.ne', hcu.ne', (by linarith : u ^ 2 - c ^ 2 ≠ 0)]; ring
    rw [← abs_neg, hneg, abs_of_nonneg (by positivity)]
    have h2 : ((1 - c ^ 2) / 2) * (sin ((Nt : ℝ) * φ) / (2 * (Nt : ℝ) * u)) < 1 / 2 := by
      have hsd : sin ((Nt : ℝ) * φ) / (2 * (Nt : ℝ) * u) ≤ 1 := (div_le_one (by positivity)).mpr
        (by nlinarith only [sin_le (show 0 ≤ (Nt : ℝ) * φ by positivity),
          lt_tan (show 0 < φ / 2 by linarith) (by linarith), hNt_pos])
      nlinarith only [hsd, h1c, sq_pos_of_pos hc_pos]
    have hfac : 3 < 3 + 2 * ul ^ 2 - ul ^ 4 := by nlinarith only [sq_pos_of_pos hul_pos, hul_sq]
    have hterm1_lt : (sin ((Nt : ℝ) * φ) / (2 * (Nt : ℝ))) *
        (2 * u * (1 + c ^ 2) / (c ^ 2 - u ^ 2)) < 1 / 2 := calc
      _ ≤ (1 / (2 * (Nt : ℝ))) * (2 * ul * (1 + c ^ 2) / (c ^ 2 - ul ^ 2)) :=
          mul_le_mul (div_le_div_of_nonneg_right (sin_le_one _) (by positivity))
            (div_le_div₀ (by positivity) (by nlinarith only [hu_le, sq_nonneg c])
              (by nlinarith only [hul_pos, hul_lt_c]) (by nlinarith only [hu_pos, hu_le]))
            (div_nonneg (by positivity) hcu.le) (by positivity)
      _ = (1 + ul ^ 2) ^ 2 / ((3 + 2 * ul ^ 2 - ul ^ 4) * (Nt : ℝ) * ul) := by
          have h1u : 1 - ul ^ 2 ≠ 0 := by linarith
          have hden : 3 + 2 * ul ^ 2 - ul ^ 4 ≠ 0 := by linarith
          rw [show c ^ 2 - ul ^ 2 = ul ^ 2 * (3 + 2 * ul ^ 2 - ul ^ 4) / (1 - ul ^ 2) ^ 2 by
            rw [hc_eq]; field_simp [h1u]; ring, hc_eq]
          field_simp [h1u, hNt_pos.ne', hul_pos.ne', hden]; ring
      _ < 1 / 2 := by
          have hNul : (3 : ℝ) / 2 < (Nt : ℝ) * ul := by
            nlinarith only [lt_tan hα_pos (by linarith [pi_pos]), hNt_pos, pi_gt_three,
              show (Nt : ℝ) * α = π / 2 by simp only [α]; field_simp [hNt_pos.ne']]
          rw [div_lt_iff₀ (by positivity)]
          nlinarith only [show (1 + ul ^ 2) ^ 2 ≤ 16 / 9 by nlinarith only [hul_sq, sq_nonneg ul],
            hfac, hNul, mul_pos hNt_pos hul_pos]
    linarith
  · push Not at h1; by_cases h2 : φ ≤ 3 * π / (Nt : ℝ)
    · set θ := 2 * π / (Nt : ℝ); set ψ := φ - θ; set s := tan (ψ / 2)
      have hψ_ne : ψ ≠ 0 := sub_ne_zero.mpr hφ_ne
      have hNψ_ne : (Nt : ℝ) * ψ ≠ 0 := mul_ne_zero hNt_pos.ne' hψ_ne
      have hψ_abs : |ψ| ≤ π / (Nt : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      have hNψ_abs : |(Nt : ℝ) * ψ| ≤ π := by
        rw [abs_mul, abs_of_pos hNt_pos, ← mul_div_cancel₀ π hNt_pos.ne']
        exact mul_le_mul_of_nonneg_left hψ_abs hNt_pos.le
      have hu_ge : ul ≤ u := tan_le_tan_of_nonneg hα_pos.le (by linarith) (by linarith)
      have hψ2_abs : |ψ / 2| ≤ α := by rw [abs_div, abs_two]; linarith
      obtain ⟨ht_dp, ht_dl, ht_mp, ht_ml⟩ :=
        div_tan_bounds (div_ne_zero hψ_ne two_ne_zero) (le_trans hψ2_abs hα_lt6.le)
      have hs_ne : s ≠ 0 := right_ne_zero_of_mul ht_mp.ne'
      have huc_sub : u - c = s * (1 + u * c) := by
        have hψ2_eq : φ / 2 - π / (Nt : ℝ) = ψ / 2 := by simp only [ψ, θ]; ring
        have h := tan_sub_eq (a := φ / 2) (b := π / (Nt : ℝ))
          (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩).ne'
          (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne'
          (cos_pos_of_mem_Ioo (by rw [hψ2_eq]; exact ⟨by linarith [(abs_le.mp hψ2_abs).1, pi_pos],
            by linarith [(abs_le.mp hψ2_abs).2, pi_pos]⟩)).ne'
        rwa [hψ2_eq] at h
      have huc_ne : u - c ≠ 0 := by rw [huc_sub]; exact mul_ne_zero hs_ne (by positivity)
      have hup : u + c ≠ 0 := (by positivity); have h1uc : 1 + u * c ≠ 0 := (by positivity)
      set F := (ψ / 2 / s) * (((3 + 5 * c ^ 2) * u ^ 2 + c ^ 2 * (1 - c ^ 2)) /
        (2 * u * (u + c) * (1 + u * c)))
      have hfactor : optTanKernel Nt φ = sinc ((Nt : ℝ) * ψ) * F := by
        dsimp only [optTanKernel, F]; rw [← hc_def, ← hu_def,
          show 2 * u * (1 + c ^ 2) / (u ^ 2 - c ^ 2) - (1 - c ^ 2) / (2 * u) =
            ((3 + 5 * c ^ 2) * u ^ 2 + c ^ 2 * (1 - c ^ 2)) / (2 * u * (u - c) * (u + c)) by
            rw [show u ^ 2 - c ^ 2 = (u - c) * (u + c) by ring]
            field_simp [hu_pos.ne', huc_ne, hup]; ring,
          show sin ((Nt : ℝ) * φ) = sin ((Nt : ℝ) * ψ) by
            rw [show (Nt : ℝ) * φ = (Nt : ℝ) * ψ + 2 * π by
              simp only [ψ, θ]; field_simp [hNt_pos.ne']; ring, sin_add_two_pi],
          sinc_of_ne_zero hNψ_ne, huc_sub]
        field_simp [hNt_pos.ne', hψ_ne, hs_ne, hu_pos.ne', hup, h1uc]
      have hsinc_nn : 0 ≤ sinc ((Nt : ℝ) * ψ) := sinc_nonneg_of_abs_le_pi hNψ_abs
      rw [hfactor, abs_of_nonneg (by positivity)]
      have hF_lt : F < 1 + ((Nt : ℝ) * ψ) ^ 2 / (3 * π ^ 2) := by
        have hF_split : F = (ψ / 2) / s +
            ((ψ / 2) * s) * ((1 + u * c) * (1 - c ^ 2 - 2 * c * u)) / (2 * u * (u + c)) := by
          dsimp only [F]
          rw [show (3 + 5 * c ^ 2) * u ^ 2 + c ^ 2 * (1 - c ^ 2) = 2 * u * (u + c) * (1 + u * c) +
            (u - c) ^ 2 * (1 - c ^ 2 - 2 * c * u) by ring, huc_sub]
          field_simp [hs_ne, hu_pos.ne', hup, h1uc]
        have hprod_le : (1 + u * c) * (1 - c ^ 2 - 2 * c * u) ≤ 1 := by
          linarith [show 1 - (1 + u * c) * (1 - c ^ 2 - 2 * c * u) =
            c ^ 2 + c * u + u * c ^ 3 + 2 * c ^ 2 * u ^ 2 by ring,
            show 0 < c ^ 2 + c * u + u * c ^ 3 + 2 * c ^ 2 * u ^ 2 by positivity]
        have hden_ge : 3 * π ^ 2 / (2 * (Nt : ℝ) ^ 2) < 2 * u * (u + c) := by
          have hc_gt : 2 * ul < c := by
            rw [hc_eq, lt_div_iff₀ (by linarith)]; nlinarith only [hul_pos, sq_pos_of_pos hul_pos]
          nlinarith only [hα_pos, lt_tan hα_pos (by linarith [pi_pos]), hul_pos, hu_ge, hc_gt,
            show 6 * α ^ 2 = 3 * π ^ 2 / (2 * (Nt : ℝ) ^ 2) by
              simp only [α]; field_simp [hNt_pos.ne']; ring]
        have hfrac : ((ψ / 2) * s) * ((1 + u * c) * (1 - c ^ 2 - 2 * c * u)) / (2 * u * (u + c)) ≤
            ((Nt : ℝ) * ψ) ^ 2 / (3 * π ^ 2) := calc
          _ ≤ ((ψ / 2) * s) / (2 * u * (u + c)) := div_le_div_of_nonneg_right
                (by nlinarith only [hprod_le, ht_mp]) (by positivity)
          _ ≤ (ψ ^ 2 / 2) / (3 * π ^ 2 / (2 * (Nt : ℝ) ^ 2)) := div_le_div₀ (by positivity)
                (by linarith [ht_ml, show 2 * (ψ / 2) ^ 2 = ψ ^ 2 / 2 by ring])
                (by positivity) hden_ge.le
          _ = ((Nt : ℝ) * ψ) ^ 2 / (3 * π ^ 2) := by field_simp [hNt_pos.ne', pi_ne_zero]
        linarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hF_lt.le hsinc_nn)
        (sinc_mul_quad_lt_one hNψ_ne hNψ_abs)
    · push Not at h2; have h3α_lt : 3 * α < π / 2 := by linarith
      have hur_le : tan (3 * α) ≤ u :=
        tan_le_tan_of_nonneg (by linarith) (by linarith) (by linarith)
      have hc_lt_ur : c < tan (3 * α) := hc_def.symm ▸ h2α ▸ strictMonoOn_tan
        ⟨by linarith [pi_pos], by linarith⟩ ⟨by linarith [pi_pos], h3α_lt⟩ (by linarith)
      have huc_gt : α * (1 + c ^ 2) < u - c := by
        have hsub := tan_sub_eq (a := 3 * α) (b := 2 * α)
          (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h3α_lt⟩).ne'
          (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩).ne'
          (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩).ne'
        rw [show 3 * α - 2 * α = α by ring, h2α, ← hc_def] at hsub
        nlinarith only [hsub, show 1 + c ^ 2 < 1 + tan (3 * α) * c by
          nlinarith only [hc_pos, hc_lt_ur], lt_tan hα_pos (by linarith), hur_le, hα_pos,
          sq_nonneg c]
      have huc_pos : 0 < u - c := lt_trans (by positivity) huc_gt
      have hsq_pos : 0 < u ^ 2 - c ^ 2 := by nlinarith only [huc_pos, hu_pos, hc_pos]
      set B := 2 * u * (1 + c ^ 2) / (u ^ 2 - c ^ 2) - (1 - c ^ 2) / (2 * u)
      have hB_pos : 0 < B := by
        dsimp only [B]; rw [sub_pos, div_lt_div_iff₀ (by positivity) hsq_pos]
        nlinarith only [hc_pos, hc_lt, huc_pos, hu_pos, hsq_pos]
      have hB_lt : B < 2 * (Nt : ℝ) := calc
        B < 2 * u * (1 + c ^ 2) / (u ^ 2 - c ^ 2) := by
            dsimp only [B]; linarith [div_pos h1c (show 0 < 2 * u by positivity)]
        _ < 2 * (1 + c ^ 2) / (u - c) := by
            rw [div_lt_div_iff₀ hsq_pos huc_pos]
            linarith [mul_pos (show 0 < 2 * (1 + c ^ 2) by positivity) (mul_pos huc_pos hc_pos),
              show 2 * (1 + c ^ 2) * (u ^ 2 - c ^ 2) - 2 * u * (1 + c ^ 2) * (u - c) =
                2 * (1 + c ^ 2) * ((u - c) * c) by ring]
        _ < 2 * (Nt : ℝ) := by
            rw [div_lt_iff₀ huc_pos]
            have hNtα : 2 * (Nt : ℝ) * α = π := by simp only [α]; field_simp [hNt_pos.ne']
            nlinarith only [huc_gt, hNtα, pi_gt_three, hNt_pos, sq_nonneg c]
      dsimp only [optTanKernel]; rw [← hc_def, ← hu_def]
      change |sin ((Nt : ℝ) * φ) / (2 * (Nt : ℝ)) * B| < 1
      rw [abs_mul, abs_div, abs_of_pos (show 0 < 2 * (Nt : ℝ) by positivity), abs_of_pos hB_pos,
        div_mul_eq_mul_div, div_lt_one (by positivity)]
      nlinarith only [abs_sin_le_one ((Nt : ℝ) * φ), hB_pos, hB_lt]

/-- Global strict contraction of the optimal discrete cosine filter ($N_t \ge 5$):
$|\beta_d(\lambda)| < 1$ for every $\lambda \in [0, \pi / \Delta t] \setminus \{\omega\}$. -/
theorem abs_discreteCosineFilter_opt_lt_one {ω T dt lam : ℝ} {Nt : ℕ}
    (hω : 0 < ω) (hNt : 5 ≤ Nt) (hT : T = waveHoltzPeriod ω) (hdt : dt = T / (Nt : ℝ))
    (hlam : lam ∈ Set.Icc 0 (π / dt)) (hne : lam ≠ ω) :
    |discreteCosineFilter ω T (optimalDiscreteFilterAlpha (ω * dt)) dt Nt
        (fun n ↦ dt * uniformTrapWeight Nt n) lam| < 1 := by
  obtain ⟨hNt1, hNtR, hdt_pos, hT_eq, hθ_eq, hθ_pos, hθ_lt⟩ := filter_grid_params hω hNt hT hdt
  set φ := lam * dt
  have hφ_le : φ ≤ π := le_trans (mul_le_mul_of_nonneg_right hlam.2 hdt_pos.le)
    (le_of_eq (div_mul_cancel₀ _ hdt_pos.ne'))
  rcases eq_or_lt_of_le (mul_nonneg hlam.1 hdt_pos.le) with hφ0 | hφ_pos
  · rw [(mul_eq_zero.mp hφ0.symm).resolve_right hdt_pos.ne',
      discreteCosineFilter_uniformTrap_eq hNt1 hdt_pos.ne' hT_eq 0]
    simp only [sub_zero, add_zero, zero_mul]
    rw [trapezoidalCosSum_eq_zero_of_mul_eq_two_pi_int hNt1
        (sin_pos_of_pos_of_lt_pi (x := ω * dt / 2) (by linarith) (by linarith [pi_pos])).ne'
        ⟨1, by rw [hθ_eq]; push_cast; field_simp [hNtR]⟩,
      trapezoidalCosSum_of_mul_eq_two_pi_int hNt1 ⟨0, by simp⟩, add_zero, zero_sub, mul_neg,
      abs_neg, show (1 / (Nt : ℝ)) * (optimalDiscreteFilterAlpha (ω * dt) * (Nt : ℝ)) =
        optimalDiscreteFilterAlpha (ω * dt) by field_simp [hNtR],
      optimalDiscreteFilterAlpha_def, hθ_eq]
    have hcos_pos := ((cos_two_pi_div_pos_and_lt_one_iff hNt1).mpr hNt).1
    rw [abs_of_pos (div_pos hcos_pos (by linarith)), div_lt_one (by linarith)]; linarith
  · rcases eq_or_lt_of_le hφ_le with hφπ | hφ_lt
    · have hSzero : ∀ ψ : ℝ, sin ((Nt : ℝ) * ψ) * cos (ψ / 2) = 0 → sin (ψ / 2) ≠ 0 →
          trapezoidalCosSum Nt ψ = 0 := fun ψ h1 h2 ↦
        (mul_eq_zero.mp (h1 ▸ two_mul_sin_half_mul_trapezoidalCosSum hNt1 ψ)).resolve_left
          (mul_ne_zero two_ne_zero h2)
      have hSsub : trapezoidalCosSum Nt (ω * dt - π) = 0 := hSzero _ (by
        rw [show (Nt : ℝ) * (ω * dt - π) = ((2 - (Nt : ℤ) : ℤ) : ℝ) * π by
          rw [hθ_eq]; push_cast; field_simp [hNtR], sin_int_mul_pi, zero_mul]) (by
        rw [show (ω * dt - π) / 2 = -(π / 2 - ω * dt / 2) by ring, sin_neg]
        linarith [sin_pos_of_pos_of_lt_pi (x := π / 2 - ω * dt / 2) (by linarith) (by linarith)])
      have hSadd : trapezoidalCosSum Nt (ω * dt + π) = 0 := hSzero _ (by
        rw [show (Nt : ℝ) * (ω * dt + π) = ((2 + (Nt : ℤ) : ℤ) : ℝ) * π by
          rw [hθ_eq]; push_cast; field_simp [hNtR], sin_int_mul_pi, zero_mul])
        (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      rw [discreteCosineFilter_uniformTrap_eq hNt1 hdt_pos.ne' hT_eq lam,
        show (ω - lam) * dt = ω * dt - φ by ring, show (ω + lam) * dt = ω * dt + φ by ring,
        show lam * dt = φ by rfl, hφπ, hSsub, hSadd,
        hSzero π (by rw [cos_pi_div_two, mul_zero]) (by rw [sin_pi_div_two]; norm_num)]; norm_num
    · rw [discreteCosineFilter_opt_eq_kernel hω hNt hT hdt hφ_pos hφ_lt hne]
      exact abs_optTanKernel_lt_one hNt hφ_pos hφ_lt
        (fun heq ↦ hne (mul_right_cancel₀ hdt_pos.ne' (heq.trans hθ_eq.symm)))

/-! ### 4. Cartesian von Neumann CFL stability -/

private lemma exists_gt_pow_of_gt_one {r : ℝ} (hr : 1 < r) (M : ℝ) : ∃ n : ℕ, M < r ^ n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (M / (r - 1)))
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) n; rw [add_sub_cancel] at this
  exact ⟨n, by linarith [(div_lt_iff₀ (by linarith)).mp (lt_of_le_of_lt (le_max_right _ _) hn)]⟩

private lemma leapfrog_roots_of_gt_four {μ : ℝ} (hμ : 4 < μ) :
    ∃ r₁ r₂ : ℝ, r₁ < -1 ∧ r₁ * r₂ = 1 ∧
      r₁ ^ 2 - (2 - μ) * r₁ + 1 = 0 ∧ r₂ ^ 2 - (2 - μ) * r₂ + 1 = 0 := by
  refine ⟨((2 - μ) - sqrt (μ * (μ - 4))) / 2, ((2 - μ) + sqrt (μ * (μ - 4))) / 2, ?_⟩
  have hs0 : 0 < sqrt (μ * (μ - 4)) := sqrt_pos.mpr (by nlinarith)
  have hsq : sqrt (μ * (μ - 4)) ^ 2 = μ * (μ - 4) := sq_sqrt (by nlinarith)
  exact ⟨by linarith, by nlinarith only [hsq], by nlinarith only [hsq], by nlinarith only [hsq]⟩

private lemma leapfrog_nat_unique {μ : ℝ} {W V : ℕ → ℝ}
    (hW : ∀ n, W (n + 2) - (2 - μ) * W (n + 1) + W n = 0)
    (hV : ∀ n, V (n + 2) - (2 - μ) * V (n + 1) + V n = 0)
    (h0 : W 0 = V 0) (h1 : W 1 = V 1) (n : ℕ) : W n = V n := by
  suffices ∀ k, W k = V k ∧ W (k + 1) = V (k + 1) from (this n).1
  intro k; induction k with
  | zero => exact ⟨h0, h1⟩
  | succ m ih => exact ⟨ih.2, show W (m + 2) = V (m + 2) by
      have ha := hW m; have hb := hV m; rw [ih.1, ih.2] at ha; linarith⟩

private lemma leapfrog_int_unique {μ : ℝ} {W V : ℤ → ℝ}
    (hW : ∀ n : ℤ, W (n + 1) - (2 - μ) * W n + W (n - 1) = 0)
    (hV : ∀ n : ℤ, V (n + 1) - (2 - μ) * V n + V (n - 1) = 0)
    (h0 : W 0 = V 0) (h1 : W 1 = V 1) (n : ℤ) : W n = V n := by
  suffices W n = V n ∧ W (n + 1) = V (n + 1) from this.1
  refine Int.induction_on n ⟨h0, h1⟩
    (fun k ih ↦ ⟨ih.2, ?_⟩) (fun k ih ↦ ⟨?_, by simpa using ih.1⟩)
  · have a := hW (k + 1); have b := hV (k + 1)
    simp only [add_sub_cancel_right] at a b; rw [ih.1, ih.2] at a; linarith
  · have a := hW (-k); have b := hV (-k); rw [ih.1, ih.2] at a; linarith

private lemma leapfrog_unbounded_of_root {μ r : ℝ} (hr : 1 < |r|)
    (hroot : r ^ 2 - (2 - μ) * r + 1 = 0) :
    ¬ ∀ W : ℕ → ℝ, (∀ n, W (n + 2) - (2 - μ) * W (n + 1) + W n = 0) →
      ∃ M : ℝ, ∀ n, |W n| ≤ M := fun h ↦ by
  obtain ⟨M, hM⟩ := h (fun n ↦ r ^ n) (fun n ↦ by
    rw [show r ^ (n + 2) - (2 - μ) * r ^ (n + 1) + r ^ n =
      r ^ n * (r ^ 2 - (2 - μ) * r + 1) by ring, hroot, mul_zero])
  obtain ⟨n, hn⟩ := exists_gt_pow_of_gt_one hr M; have hMn := hM n; rw [abs_pow] at hMn; linarith

private lemma trig_leapfrog_rec (A B θ : ℝ) (n : ℤ) :
    (A * cos (((n + 1 : ℤ) : ℝ) * θ) + B * sin (((n + 1 : ℤ) : ℝ) * θ)) -
    (2 * cos θ) * (A * cos ((n : ℝ) * θ) + B * sin ((n : ℝ) * θ)) +
    (A * cos (((n - 1 : ℤ) : ℝ) * θ) + B * sin (((n - 1 : ℤ) : ℝ) * θ)) = 0 := by
  rw [show ((n + 1 : ℤ) : ℝ) * θ = (n : ℝ) * θ + θ by push_cast; ring,
    show ((n - 1 : ℤ) : ℝ) * θ = (n : ℝ) * θ - θ by push_cast; ring,
    cos_add, cos_sub, sin_add, sin_sub]; ring

/-- Von Neumann amplification-root stability for explicit leapfrog ($\mu \ge 0$):
all complex roots of $r^2 - (2 - \mu) r + 1 = 0$ satisfy $\|r\| \le 1$ iff $\mu \le 4$. -/
theorem leapfrog_charPoly_roots_norm_le_one_iff {μ : ℝ} (hμ : 0 ≤ μ) :
    (∀ r : ℂ, r ^ 2 - (2 - (μ : ℂ)) * r + 1 = 0 → ‖r‖ ≤ 1) ↔ μ ≤ 4 := by
  refine ⟨fun h ↦ by_contra fun hgt ↦ ?_, fun hμ4 r hroot ↦ ?_⟩
  · push Not at hgt; obtain ⟨r₁, _, hr₁_lt, _, hr₁_root, _⟩ := leapfrog_roots_of_gt_four hgt
    have hnorm := h (r₁ : ℂ) (by exact_mod_cast hr₁_root)
    rw [Complex.norm_real, norm_eq_abs, abs_of_neg (by linarith)] at hnorm; linarith
  · set θ : ℝ := arccos (1 - μ / 2); set z₁ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    set z₂ : ℂ := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
    have hsum : z₁ + z₂ = 2 - (μ : ℂ) := by
      rw [show z₁ + z₂ = 2 * Complex.cos (θ : ℂ) by simp [z₁, z₂, Complex.cos]; ring,
        ← Complex.ofReal_cos, cos_arccos (by linarith) (by linarith)]; push_cast; ring
    have hprod : z₁ * z₂ = 1 := by simp [z₁, z₂, ← Complex.exp_add]
    have hfac : (r - z₁) * (r - z₂) = 0 := by
      linear_combination hroot - r * hsum + hprod
    rcases mul_eq_zero.mp hfac with h | h <;> rw [sub_eq_zero.mp h, Complex.norm_exp_ofReal_mul_I]

/-- Symmetric ($W^1 = W^{-1}$) leapfrog solutions ($\mu \ge 0$) are bounded iff $\mu \le 4$. -/
theorem leapfrog_symmetric_bounded_iff {μ : ℝ} (hμ : 0 ≤ μ) :
    (∀ W : ℤ → ℝ, (∀ n : ℤ, W (n + 1) - (2 - μ) * W n + W (n - 1) = 0) →
      W 1 = W (-1) → ∃ M : ℝ, ∀ n : ℤ, |W n| ≤ M) ↔ μ ≤ 4 := by
  refine ⟨fun h ↦ by_contra fun hgt ↦ ?_, fun hμ4 W hrec hsym ↦ ?_⟩
  · push Not at hgt; obtain ⟨r₁, r₂, hr₁_lt, hprod, hr₁_root, hr₂_root⟩ :=
      leapfrog_roots_of_gt_four hgt
    let W : ℤ → ℝ := fun n ↦ (r₁ ^ n + r₂ ^ n) / 2
    have hrec_r : ∀ (r : ℝ) (n : ℤ), r ≠ 0 → r ^ 2 - (2 - μ) * r + 1 = 0 →
        r ^ (n + 1) - (2 - μ) * r ^ n + r ^ (n - 1) = 0 := fun r n hr hrt ↦ by
      rw [show r ^ (n + 1) = r ^ (n - 1) * r ^ (2 : ℤ) by rw [← zpow_add₀ hr]; congr 1; ring,
        show r ^ n = r ^ (n - 1) * r ^ (1 : ℤ) by rw [← zpow_add₀ hr]; congr 1; ring,
        zpow_two, zpow_one]; linear_combination r ^ (n - 1) * hrt
    obtain ⟨M, hM⟩ := h W (fun n ↦ by
      simp only [W]; linarith [hrec_r r₁ n (by linarith) hr₁_root,
        hrec_r r₂ n (right_ne_zero_of_mul (by linarith : r₁ * r₂ ≠ 0)) hr₂_root]) (by
      simp only [W, zpow_one, zpow_neg_one, inv_eq_of_mul_eq_one_right hprod,
        inv_eq_of_mul_eq_one_left hprod, add_comm])
    obtain ⟨k, hk⟩ := exists_gt_pow_of_gt_one (r := (-r₁) ^ 2) (by nlinarith) (2 * M)
    have hMk := hM ((2 * k : ℕ) : ℤ); simp only [W, zpow_natCast, pow_mul] at hMk
    rw [show r₁ ^ 2 = (-r₁) ^ 2 by ring, abs_of_nonneg (by positivity)] at hMk
    linarith [show 0 ≤ (r₂ ^ 2) ^ k by positivity]
  · set θ : ℝ := arccos (1 - μ / 2); let V : ℤ → ℝ := fun n ↦ W 0 * cos ((n : ℝ) * θ)
    have h2cos : 2 * cos θ = 2 - μ := by rw [cos_arccos (by linarith) (by linarith)]; ring
    have hW1 : W 1 = V 1 := by
      have h0 := hrec 0; simp only [zero_add, zero_sub, ← hsym, ← h2cos] at h0
      simp only [V, Int.cast_one, one_mul]; linarith
    refine ⟨|W 0|, fun n ↦ ?_⟩
    rw [leapfrog_int_unique hrec (fun m ↦ by simpa [V, h2cos] using trig_leapfrog_rec (W 0) 0 θ m)
      (by simp [V]) hW1 n]
    simp only [V, abs_mul]; nlinarith [abs_cos_le_one ((n : ℝ) * θ), abs_nonneg (W 0)]

/-- Arbitrary-initial-data leapfrog solutions are bounded iff $0 < \mu < 4$. -/
theorem leapfrog_all_solutions_bounded_iff {μ : ℝ} :
    (∀ W : ℕ → ℝ, (∀ n : ℕ, W (n + 2) - (2 - μ) * W (n + 1) + W n = 0) →
      ∃ M : ℝ, ∀ n : ℕ, |W n| ≤ M) ↔ 0 < μ ∧ μ < 4 := by
  refine ⟨fun h ↦ ⟨by_contra fun hle ↦ ?_, by_contra fun hge ↦ ?_⟩, fun ⟨hμ0, hμ4⟩ W hrec ↦ ?_⟩
  · push Not at hle; rcases eq_or_lt_of_le hle with rfl | hneg
    · obtain ⟨M, hM⟩ := h (fun n ↦ (n : ℝ)) (fun n ↦ by push_cast; ring)
      obtain ⟨n, hn⟩ := exists_nat_gt M
      linarith [hM n, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · set s := sqrt (μ * (μ - 4)); have hs0 : 0 < s := sqrt_pos.mpr (by nlinarith)
      have hsq : s ^ 2 = μ * (μ - 4) := sq_sqrt (by nlinarith)
      exact leapfrog_unbounded_of_root (r := ((2 - μ) + s) / 2)
        (by rw [abs_of_pos (by linarith)]; linarith) (by nlinarith only [hsq]) h
  · push Not at hge; rcases eq_or_lt_of_le hge with rfl | hgt
    · obtain ⟨M, hM⟩ := h (fun n ↦ (n : ℝ) * (-1) ^ n) (fun n ↦ by push_cast; ring)
      obtain ⟨n, hn⟩ := exists_nat_gt M; have hMn := hM n; simp [abs_mul] at hMn; linarith
    · obtain ⟨r, _, hr_lt, _, hroot, _⟩ := leapfrog_roots_of_gt_four hgt
      exact leapfrog_unbounded_of_root (by rw [abs_of_neg (by linarith)]; linarith) hroot h
  · set θ : ℝ := arccos (1 - μ / 2); set A := W 0; set B := (W 1 - W 0 * cos θ) / sin θ
    have h2cos : 2 * cos θ = 2 - μ := by rw [cos_arccos (by linarith) (by linarith)]; ring
    have hsin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi
      (by simp only [θ, arccos_pos]; linarith) (by simp only [θ, arccos_lt_pi]; linarith)
    let V : ℕ → ℝ := fun n ↦ A * cos ((n : ℝ) * θ) + B * sin ((n : ℝ) * θ)
    have hV_rec : ∀ n : ℕ, V (n + 2) - (2 - μ) * V (n + 1) + V n = 0 := fun n ↦ by
      have h := trig_leapfrog_rec A B θ (n + 1 : ℕ)
      rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by omega,
        show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, h2cos] at h; simpa [V] using h
    refine ⟨|A| + |B|, fun n ↦ ?_⟩
    rw [leapfrog_nat_unique hrec hV_rec (by simp [V, A])
      (by simp only [V, Nat.cast_one, one_mul, B]; rw [div_mul_cancel₀ _ hsin_pos.ne']; ring) n]
    nlinarith [abs_add_le (A * cos ((n : ℝ) * θ)) (B * sin ((n : ℝ) * θ)),
      abs_mul A (cos ((n : ℝ) * θ)), abs_mul B (sin ((n : ℝ) * θ)),
      abs_cos_le_one ((n : ℝ) * θ), abs_sin_le_one ((n : ℝ) * θ), abs_nonneg A, abs_nonneg B]

/-- Squared discrete Laplacian Fourier symbol $c^2 \sum_{j=1}^d P_m(\xi_j) / \Delta x_j^2$
on a $d$-dimensional Cartesian grid for order-$2m$ centered finite differences. -/
noncomputable def cartesianWaveSymbolSq (m : ℕ) {d : ℕ} (c : ℝ) (dx ξ : Fin d → ℝ) : ℝ :=
  c ^ 2 * ∑ j : Fin d, highOrderSecondDiffSymbol m (ξ j) / dx j ^ 2

theorem cartesianWaveSymbolSq_def : cartesianWaveSymbolSq = fun m {d} c dx ξ ↦
    c ^ 2 * ∑ j : Fin d, highOrderSecondDiffSymbol m (ξ j) / dx j ^ 2 := by rfl

@[simp] theorem cartesianWaveSymbolSq_apply (m : ℕ) {d : ℕ} (c : ℝ) (dx ξ : Fin d → ℝ) :
    cartesianWaveSymbolSq m c dx ξ =
      c ^ 2 * ∑ j : Fin d, highOrderSecondDiffSymbol m (ξ j) / dx j ^ 2 := by rfl

/-- Closed form of the second-order ($p = 2$, $m = 1$) centered second-derivative symbol. -/
theorem highOrderSecondDiffSymbol_one (θ : ℝ) :
    highOrderSecondDiffSymbol 1 θ = 4 * sin (θ / 2) ^ 2 := by
  rw [highOrderSecondDiffSymbol_apply, Finset.sum_range_one, secondDerivCoeff_apply]
  norm_num [Nat.centralBinom, Nat.choose]

/-- Closed form of the fourth-order ($p = 4$, $m = 2$) centered second-derivative symbol. -/
theorem highOrderSecondDiffSymbol_two (θ : ℝ) :
    highOrderSecondDiffSymbol 2 θ =
      4 * sin (θ / 2) ^ 2 + (1 / 12) * (4 * sin (θ / 2) ^ 2) ^ 2 := by
  rw [highOrderSecondDiffSymbol_apply, Finset.sum_range_succ, Finset.sum_range_one,
    secondDerivCoeff_apply, secondDerivCoeff_apply]; norm_num [Nat.centralBinom, Nat.choose]

private lemma cartesianCFL_iff_of_max {m d : ℕ} {M : ℝ} (hM : 0 < M)
    (hle : ∀ θ, highOrderSecondDiffSymbol m θ ≤ M) (hπ : highOrderSecondDiffSymbol m π = M)
    (c dt : ℝ) (dx : Fin d → ℝ) :
    (∀ ξ : Fin d → ℝ, dt ^ 2 * cartesianWaveSymbolSq m c dx ξ ≤ 4) ↔
      c ^ 2 * dt ^ 2 * ∑ j : Fin d, 1 / dx j ^ 2 ≤ 4 / M := by
  have heq : dt ^ 2 * (c ^ 2 * ∑ j : Fin d, M / dx j ^ 2) =
      M * (c ^ 2 * dt ^ 2 * ∑ j : Fin d, 1 / dx j ^ 2) := by
    simp_rw [div_eq_mul_inv, ← Finset.mul_sum]; ring
  refine ⟨fun h ↦ (le_div_iff₀ hM).mpr (by
    have h1 := h (fun _ ↦ π); simp only [cartesianWaveSymbolSq_apply, hπ] at h1; linarith),
    fun h ξ ↦ ?_⟩
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    div_le_div_of_nonneg_right (hle (ξ j)) (sq_nonneg (dx j))
  rw [cartesianWaveSymbolSq_apply]
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (sq_nonneg c))
    (sq_nonneg dt), (le_div_iff₀ hM).mp h]

/-- Sharp $p = 2$ Cartesian CFL bound: $\Delta t^2 \lambda^2(\xi) \le 4$ iff
$c^2 \Delta t^2 \sum_{j=1}^d \Delta x_j^{-2} \le 1$. -/
theorem cartesianCFL_order2_iff {d : ℕ} (c dt : ℝ) (dx : Fin d → ℝ) :
    (∀ ξ : Fin d → ℝ, dt ^ 2 * cartesianWaveSymbolSq 1 c dx ξ ≤ 4) ↔
      c ^ 2 * dt ^ 2 * ∑ j : Fin d, 1 / dx j ^ 2 ≤ 1 := by
  simpa using cartesianCFL_iff_of_max (m := 1) (M := 4) (by norm_num)
    (fun θ ↦ by rw [highOrderSecondDiffSymbol_one]; nlinarith [sin_sq_add_cos_sq (θ / 2)])
    (by rw [highOrderSecondDiffSymbol_one]; simp) c dt dx

/-- Sharp $p = 4$ Cartesian CFL bound: $\Delta t^2 \lambda^2(\xi) \le 4$ iff
$c^2 \Delta t^2 \sum_{j=1}^d \Delta x_j^{-2} \le 3 / 4$. -/
theorem cartesianCFL_order4_iff {d : ℕ} (c dt : ℝ) (dx : Fin d → ℝ) :
    (∀ ξ : Fin d → ℝ, dt ^ 2 * cartesianWaveSymbolSq 2 c dx ξ ≤ 4) ↔
      c ^ 2 * dt ^ 2 * ∑ j : Fin d, 1 / dx j ^ 2 ≤ 3 / 4 := by
  simpa [show (4 : ℝ) / (16 / 3) = 3 / 4 by norm_num] using
    cartesianCFL_iff_of_max (m := 2) (M := 16 / 3) (by norm_num)
      (fun θ ↦ by rw [highOrderSecondDiffSymbol_two]; nlinarith [sq_nonneg (sin (θ / 2)),
        sin_sq_add_cos_sq (θ / 2)]) (by rw [highOrderSecondDiffSymbol_two]; norm_num) c dt dx

end Papers.arxiv_2504_03074

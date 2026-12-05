module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew D Irving, Ebrahim L Patel, "A
   Kinematic and Geometric Analysis of Trochoidal Waves", arXiv:2512.05353 (v1),
   https://arxiv.org/abs/2512.05353v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_05353.Basic
public import Papers.arxiv_2512_05353.Curvature

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field

/-!
# Concavity, Cusps, Inflections, and Turning Direction (Section 5)

This module formalizes Section 5 (`Gerstnerarx.tex:7226-9604`) of Irving and Patel
(`arXiv:2512.05353v1`) under standard Lean axioms on `EuclideanSpace ℝ (Fin 2)`:
vanishing velocity at cycloidal peaks, one-sided vertical
cusp slope limits and divergent curvature, zero-curvature inflection
characterization, trochoidal slope derivative,
and continuous single-direction tangent rotation in the prolate regime `r * G > 1`.

## Main declarations

- `relVelocity_eq_zero_iff`, `relVelocity_eq_zero_iff_cycloid_peak`,
  `deriv_trochoidCurve_eq_zero_iff`, `cycloid_relVelocity_eq`, `cycloid_deriv_trochoidCurve_eq`:
  characterization of vanishing relative velocity exclusively at cycloidal peaks (`r * G = 1`).
- `cycloidSlope`, `tendsto_cycloidSlope_nhdsLT`, `tendsto_cycloidSlope_nhdsGT`,
  `curveTangent_cycloid_cusp_eq_zero`, `cycloid_cusp_altitude`, `frenetCurvature_cycloid_eq`,
  `tendsto_frenetCurvature_cycloid_cusp`: vertical cusp limits `±∞` and curvature blow-up.
- `frenetCurvature_trochoidFromOrbit_eq_abs`, `frenetCurvature_trochoidFromOrbit_eq_zero_iff`,
  `exists_zero_curvature_iff`, `inflection_altitude_eq`,
  `frenetCurvature_trochoidCurve_eq_zero_iff`:
  inflection criterion `sin θ = r * G`, existence iff `r * G < 1`, and altitude `z = r^2 G`.
- `trochoidSlope`, `hasDerivAt_trochoidSlope`, `deriv_trochoidSlope_eq_z`,
  `trochoidSlope_deriv_sign_curtate`, `relVelocity_signedTurnRate_eq`,
  `curtate_turning_reversal_signedTurnRate`, `prolate_turning_single_direction`:
  slope derivative, CCW-to-CW reversal across `z = r^2 G` for `r * G < 1` (both via slope
  derivative and global signed turning rate), and strictly positive turning rate everywhere for
  `r * G > 1`.
- `inner_deriv_curveTangent_principalNormal_pos`, `frenetFrame_trochoidCurve_peak_trough`:
  alignment of the unit tangent derivative with the principal normal and explicit peak/trough
  Frenet frames `(T, N)` in both curtate (`r * G < 1`) and prolate (`r * G > 1`) regimes.

## Source correspondence

- `\label{zerovel}` (`Gerstnerarx.tex:7954-8023`): `relVelocity_eq_zero_iff`,
  `relVelocity_eq_zero_iff_cycloid_peak`, `deriv_trochoidCurve_eq_zero_iff`.
- `\label{cycloid}` (`Gerstnerarx.tex:8078-8109`): `cycloid_relVelocity_eq`,
  `cycloid_deriv_trochoidCurve_eq`.
- `\label{limits}` (`Gerstnerarx.tex:8150-8279`): `cycloidSlope`,
  `tendsto_cycloidSlope_nhdsLT`, `tendsto_cycloidSlope_nhdsGT`,
  `frenetCurvature_cycloid_eq`, `tendsto_frenetCurvature_cycloid_cusp`.
- `\label{inflection}` (`Gerstnerarx.tex:8296-8597`):
  `frenetCurvature_trochoidFromOrbit_eq_zero_iff`, `exists_zero_curvature_iff`,
  `inflection_altitude_eq`, `cycloid_cusp_altitude`.
- `\label{changeinslope}` (`Gerstnerarx.tex:8719-8998`): `trochoidSlope`,
  `hasDerivAt_trochoidSlope`, `deriv_trochoidSlope_eq_z`, `trochoidSlope_deriv_sign_curtate`,
  `relVelocity_signedTurnRate_eq`, `curtate_turning_reversal_signedTurnRate`,
  `prolate_turning_single_direction`.
- Figure 7 (`\label{intrinsic}`, `Gerstnerarx.tex:9501-9604`):
  `inner_deriv_curveTangent_principalNormal_pos`, `curtate_turning_reversal_signedTurnRate`,
  `frenetFrame_trochoidCurve_peak_trough`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_05353

open Real InnerProductGeometry Filter
open scoped Topology InnerProductSpace

/-! ### Private Trigonometric and Filter Helpers -/

private lemma cos_add_peak_phase (q : ℤ) (u : ℝ) :
    Real.cos ((Real.pi / 2 + 2 * Real.pi * q) + u) = -Real.sin u := by
  have hper : Real.pi / 2 + 2 * Real.pi * q + u = (Real.pi / 2 + u) + q * (2 * Real.pi) := by
    ring
  rw [hper, Real.cos_add_int_mul_two_pi, add_comm (Real.pi / 2), Real.cos_add_pi_div_two]

private lemma sin_add_peak_phase (q : ℤ) (u : ℝ) :
    Real.sin ((Real.pi / 2 + 2 * Real.pi * q) + u) = Real.cos u := by
  have hper : Real.pi / 2 + 2 * Real.pi * q + u = (Real.pi / 2 + u) + q * (2 * Real.pi) := by
    ring
  rw [hper, Real.sin_add_int_mul_two_pi, add_comm (Real.pi / 2), Real.sin_add_pi_div_two]

private lemma cycloidSlope_shifted_neg {q : ℤ} {θ : ℝ}
    (h1 : Real.pi / 2 + 2 * Real.pi * q - Real.pi < θ)
    (h2 : θ < Real.pi / 2 + 2 * Real.pi * q) :
    Real.cos θ / (1 - Real.sin θ) =
      Real.cos ((θ - (Real.pi / 2 + 2 * Real.pi * q)) / 2) *
        (-Real.sin ((θ - (Real.pi / 2 + 2 * Real.pi * q)) / 2))⁻¹ := by
  set a := Real.pi / 2 + 2 * Real.pi * q
  set u := θ - a
  have hθ : θ = a + u := by ring
  have hsin_pos : 0 < -Real.sin (u / 2) := by
    have hneg : -(u / 2) ∈ Set.Ioo 0 Real.pi := by
      constructor <;> linarith [Real.pi_pos]
    have hs : 0 < Real.sin (-(u / 2)) := Real.sin_pos_of_pos_of_lt_pi hneg.1 hneg.2
    simpa [Real.sin_neg] using hs
  have hsin_ne : Real.sin (u / 2) ≠ 0 := by linarith
  have hcos_eq : Real.cos θ = -Real.sin u := by rw [hθ]; exact cos_add_peak_phase q u
  have hsin_eq : Real.sin θ = Real.cos u := by rw [hθ]; exact sin_add_peak_phase q u
  have hsin_dbl : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
    simpa [show (2 : ℝ) * (u / 2) = u by ring] using Real.sin_two_mul (u / 2)
  have hcos_dbl : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have hc : Real.cos u = 2 * Real.cos (u / 2) ^ 2 - 1 := by
      simpa [show (2 : ℝ) * (u / 2) = u by ring] using Real.cos_two_mul (u / 2)
    linarith [Real.sin_sq_add_cos_sq (u / 2)]
  rw [hcos_eq, hsin_eq, hsin_dbl, hcos_dbl]
  field_simp [hsin_ne]

private lemma cycloidSlope_shifted_pos {q : ℤ} {θ : ℝ}
    (h1 : Real.pi / 2 + 2 * Real.pi * q < θ)
    (h2 : θ < Real.pi / 2 + 2 * Real.pi * q + Real.pi) :
    Real.cos θ / (1 - Real.sin θ) =
      -(Real.cos ((θ - (Real.pi / 2 + 2 * Real.pi * q)) / 2) *
        (Real.sin ((θ - (Real.pi / 2 + 2 * Real.pi * q)) / 2))⁻¹) := by
  set a := Real.pi / 2 + 2 * Real.pi * q
  set u := θ - a
  have hθ : θ = a + u := by ring
  have hsin_pos : 0 < Real.sin (u / 2) := by
    have hmem : u / 2 ∈ Set.Ioo 0 Real.pi := by constructor <;> linarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
  have hsin_ne : Real.sin (u / 2) ≠ 0 := hsin_pos.ne'
  have hcos_eq : Real.cos θ = -Real.sin u := by rw [hθ]; exact cos_add_peak_phase q u
  have hsin_eq : Real.sin θ = Real.cos u := by rw [hθ]; exact sin_add_peak_phase q u
  have hsin_dbl : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
    simpa [show (2 : ℝ) * (u / 2) = u by ring] using Real.sin_two_mul (u / 2)
  have hcos_dbl : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have hc : Real.cos u = 2 * Real.cos (u / 2) ^ 2 - 1 := by
      simpa [show (2 : ℝ) * (u / 2) = u by ring] using Real.cos_two_mul (u / 2)
    linarith [Real.sin_sq_add_cos_sq (u / 2)]
  rw [hcos_eq, hsin_eq, hsin_dbl, hcos_dbl]
  field_simp [hsin_ne]

private lemma one_sub_r_sq_G_sq_pos {r G : ℝ} (hr : 0 < r) (hG : 0 < G) (hrG : r * G < 1) :
    0 < 1 / G - r * (r * G) := by
  have h1 : (r * G) ^ 2 < 1 := by
    have hpos : 0 < r * G := mul_pos hr hG
    nlinarith
  have heq : 1 / G - r * (r * G) = (1 - (r * G) ^ 2) / G := by
    field_simp [hG.ne']
  rw [heq]
  exact div_pos (sub_pos.mpr h1) hG

/-! ### Zero-Velocity Characterization and Cycloidal Form -/

/-- Relative velocity `relVelocity r G ω b t` vanishes iff `(cos θ, sin θ) = (0, 1/(r G))`. -/
theorem relVelocity_eq_zero_iff {r G ω b t : ℝ} (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) :
    relVelocity r G ω b t = 0 ↔
      Real.cos (ω * t + G * b) = 0 ∧ Real.sin (ω * t + G * b) = 1 / (r * G) := by
  constructor
  · intro h0
    have h0x : relVelocity r G ω b t 0 = 0 := by simp [h0]
    have h0z : relVelocity r G ω b t 1 = 0 := by simp [h0]
    rw [relVelocity_apply_zero] at h0x
    rw [relVelocity_apply_one] at h0z
    have hcos : Real.cos (ω * t + G * b) = 0 := by
      rcases mul_eq_zero.mp h0z with hω0 | hrcos
      · exact (hω hω0).elim
      · exact (mul_eq_zero.mp hrcos).resolve_left hr.ne'
    have hsin : Real.sin (ω * t + G * b) = 1 / (r * G) := by
      have hsub : 1 / G - r * Real.sin (ω * t + G * b) = 0 := (mul_eq_zero.mp h0x).resolve_left hω
      have hmul : r * Real.sin (ω * t + G * b) = 1 / G := by linarith
      field_simp [hr.ne', hG.ne']
      linarith [show r * G * Real.sin (ω * t + G * b) = 1 by
        calc r * G * Real.sin (ω * t + G * b) = G * (r * Real.sin (ω * t + G * b)) := by ring
          _ = G * (1 / G) := by rw [hmul]
          _ = 1 := by field_simp [hG.ne']]
    exact ⟨hcos, hsin⟩
  · rintro ⟨hcos, hsin⟩
    ext i
    fin_cases i
    · change relVelocity r G ω b t 0 = 0
      rw [relVelocity_apply_zero, hsin]
      have hsub : 1 / G - r * (1 / (r * G)) = 0 := by field_simp [hr.ne', hG.ne']; ring
      rw [hsub, mul_zero]
    · simp [relVelocity_apply_one, hcos]

/-- Relative velocity vanishes exclusively at cycloidal peaks:
`relVelocity r G ω b t = 0 ↔ r * G = 1 ∧ sin (ω * t + G * b) = 1` (`Gerstnerarx.tex:7963-8023`). -/
theorem relVelocity_eq_zero_iff_cycloid_peak {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) :
    relVelocity r G ω b t = 0 ↔ r * G = 1 ∧ Real.sin (ω * t + G * b) = 1 := by
  rw [relVelocity_eq_zero_iff hr hG hω]
  constructor
  · rintro ⟨hcos, hsin⟩
    have hsq : Real.sin (ω * t + G * b) ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq (ω * t + G * b), show Real.cos (ω * t + G * b) ^ 2 = 0 by
        rw [hcos, sq, mul_zero]]
    have hpos : 0 < Real.sin (ω * t + G * b) := by
      rw [hsin]
      positivity
    have hs1 : Real.sin (ω * t + G * b) = 1 := by
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact h1
      · linarith
    have hrG : r * G = 1 := by
      have hinv : (1 : ℝ) / (r * G) = 1 := by linarith
      field_simp [hr.ne', hG.ne'] at hinv
      linarith
    exact ⟨hrG, hs1⟩
  · rintro ⟨hrG, hsin⟩
    have hcos_sq : Real.cos (ω * t + G * b) ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq (ω * t + G * b), show Real.sin (ω * t + G * b) ^ 2 = 1 by
        rw [hsin, one_pow]]
    exact ⟨sq_eq_zero_iff.mp hcos_sq, by rw [hsin, hrG, div_one]⟩

/-- Derivative of the peak-centered trochoid `trochoidCurve r G ω b` vanishes if and only if
`r * G = 1` and `cos (ω * t) = 1` (at cycloidal peaks). -/
theorem deriv_trochoidCurve_eq_zero_iff {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) :
    deriv (trochoidCurve r G ω b) t = 0 ↔ r * G = 1 ∧ Real.cos (ω * t) = 1 := by
  rw [deriv_trochoidCurve]
  constructor
  · intro h0
    have hx : ω * (1 / G - r * Real.cos (ω * t)) = 0 := by simpa using congrArg (· 0) h0
    have hz : -r * ω * Real.sin (ω * t) = 0 := by simpa using congrArg (· 1) h0
    have hsin : Real.sin (ω * t) = 0 := by
      have : r * ω * Real.sin (ω * t) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hr.ne' hω)
    have hcsq : Real.cos (ω * t) ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq (ω * t), show Real.sin (ω * t) ^ 2 = 0 by rw [hsin]; ring]
    have hrcos : r * Real.cos (ω * t) = 1 / G := by
      have : 1 / G - r * Real.cos (ω * t) = 0 := (mul_eq_zero.mp hx).resolve_left hω
      linarith
    have hcos_pos : 0 < Real.cos (ω * t) := by
      have hmul_pos : 0 < r * Real.cos (ω * t) := by rw [hrcos]; positivity
      exact pos_of_mul_pos_right hmul_pos hr.le
    have hcos1 : Real.cos (ω * t) = 1 := by
      rcases sq_eq_one_iff.mp hcsq with h1 | hm1
      · exact h1
      · linarith
    have hrG : r * G = 1 := by
      have hr_eq : r = 1 / G := by simpa [hcos1] using hrcos
      rw [hr_eq]
      field_simp [hG.ne']
    exact ⟨hrG, hcos1⟩
  · rintro ⟨hrG, hcos⟩
    have hsin_sq : Real.sin (ω * t) ^ 2 = 0 := by
      linarith [Real.sin_sq_add_cos_sq (ω * t), show Real.cos (ω * t) ^ 2 = 1 by rw [hcos]; ring]
    have hsin : Real.sin (ω * t) = 0 := sq_eq_zero_iff.mp hsin_sq
    have hr_eq : 1 / G = r := (eq_one_div_of_mul_eq_one_left hrG).symm
    rw [hr_eq, hcos, hsin]
    ext i
    fin_cases i <;> simp

/-- Cycloidal relative velocity formula when `r * G = 1`:
$\mathbf{R} = r \omega (1 - \sin \theta)\,\mathbf{i} + r \omega \cos \theta\,\mathbf{k}$. -/
theorem cycloid_relVelocity_eq {r G ω b t : ℝ} (hrG : r * G = 1) :
    relVelocity r G ω b t =
      !₂[r * ω * (1 - Real.sin (ω * t + G * b)), r * ω * Real.cos (ω * t + G * b)] := by
  have hr_eq : 1 / G = r := (eq_one_div_of_mul_eq_one_left hrG).symm
  rw [relVelocity_eq]
  have h0 : ω * (1 / G - r * Real.sin (ω * t + G * b)) =
      r * ω * (1 - Real.sin (ω * t + G * b)) := by
    rw [hr_eq]; ring
  have h1 : ω * (r * Real.cos (ω * t + G * b)) = r * ω * Real.cos (ω * t + G * b) := by ring
  rw [h0, h1]

/-- Peak-centered cycloidal derivative formula when `r * G = 1`:
$\gamma'(t) = (r \omega (1 - \cos(\omega t)), -r \omega \sin(\omega t))$. -/
theorem cycloid_deriv_trochoidCurve_eq {r G ω b t : ℝ} (hrG : r * G = 1) :
    deriv (trochoidCurve r G ω b) t =
      !₂[r * ω * (1 - Real.cos (ω * t)), -r * ω * Real.sin (ω * t)] := by
  have hr_eq : 1 / G = r := (eq_one_div_of_mul_eq_one_left hrG).symm
  rw [deriv_trochoidCurve, hr_eq]
  have h0 : ω * (r - r * Real.cos (ω * t)) = r * ω * (1 - Real.cos (ω * t)) := by ring
  rw [h0]

/-! ### Vertical Cusps, One-Sided Slope Limits, and Curvature Blow-Up -/

/-- Cycloidal slope function $S(\theta) = \cos \theta / (1 - \sin \theta)$ (`Gerstnerarx.tex:8155`).
Totalized to `0` at cycloidal peaks $\sin \theta = 1$. -/
noncomputable def cycloidSlope (θ : ℝ) : ℝ := Real.cos θ / (1 - Real.sin θ)

/-- Definitional expansion of `cycloidSlope`. -/
theorem cycloidSlope_def (θ : ℝ) : cycloidSlope θ = Real.cos θ / (1 - Real.sin θ) := by rfl

/-- Evaluation of `cycloidSlope`. -/
@[simp, grind =]
theorem cycloidSlope_apply (θ : ℝ) : cycloidSlope θ = Real.cos θ / (1 - Real.sin θ) := by rfl

/-- Left one-sided limit at any cycloidal peak $a = \pi / 2 + 2 \pi q$:
$\lim_{\theta \to a^-} S(\theta) = +\infty$. -/
theorem tendsto_cycloidSlope_nhdsLT (q : ℤ) :
    Filter.Tendsto cycloidSlope (𝓝[<] (Real.pi / 2 + 2 * Real.pi * q)) Filter.atTop := by
  set a := Real.pi / 2 + 2 * Real.pi * q
  have hev : ∀ᶠ θ in 𝓝[<] a,
      cycloidSlope θ = Real.cos ((θ - a) / 2) * (-Real.sin ((θ - a) / 2))⁻¹ := by
    have hmem : Set.Ioo (a - Real.pi) a ∈ 𝓝[<] a := Ioo_mem_nhdsLT (by linarith [Real.pi_pos])
    filter_upwards [hmem] with θ hθ
    rw [cycloidSlope_apply]
    exact cycloidSlope_shifted_neg hθ.1 hθ.2
  rw [tendsto_congr' hev]
  have hhalf : Tendsto (fun θ : ℝ ↦ (θ - a) / 2) (𝓝[<] a) (𝓝[<] 0) := by
    have hlin : Tendsto (fun θ : ℝ ↦ (θ - a) / 2) (𝓝 a) (𝓝 0) := by
      have hc : Continuous (fun θ : ℝ ↦ (θ - a) / 2) := by continuity
      simpa using hc.tendsto a
    refine hlin.inf (tendsto_principal_principal.mpr fun θ (hθ : θ < a) ↦ ?_)
    change (θ - a) / 2 < 0
    linarith
  have hcos : Tendsto (fun θ : ℝ ↦ Real.cos ((θ - a) / 2)) (𝓝[<] a) (𝓝 1) := by
    have hc : Continuous (fun θ : ℝ ↦ Real.cos ((θ - a) / 2)) := by continuity
    simpa using (hc.tendsto a).mono_left nhdsWithin_le_nhds
  have hsin : Tendsto (fun θ : ℝ ↦ -Real.sin ((θ - a) / 2)) (𝓝[<] a) (𝓝[>] 0) := by
    have hcont : Tendsto (fun θ : ℝ ↦ -Real.sin ((θ - a) / 2)) (𝓝[<] a) (𝓝 0) := by
      have hc : Continuous (fun θ : ℝ ↦ -Real.sin ((θ - a) / 2)) := by continuity
      simpa using (hc.tendsto a).mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨hcont, ?_⟩
    have hmem : Set.Ioo (a - Real.pi) a ∈ 𝓝[<] a := Ioo_mem_nhdsLT (by linarith [Real.pi_pos])
    filter_upwards [hmem] with θ hθ
    have hneg : -((θ - a) / 2) ∈ Set.Ioo 0 Real.pi := by
      constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
    change 0 < -Real.sin ((θ - a) / 2)
    simpa [Real.sin_neg] using Real.sin_pos_of_pos_of_lt_pi hneg.1 hneg.2
  have hinv : Tendsto (fun θ : ℝ ↦ (-Real.sin ((θ - a) / 2))⁻¹) (𝓝[<] a) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsin
  exact hcos.pos_mul_atTop zero_lt_one hinv

/-- Right one-sided limit at any cycloidal peak $a = \pi / 2 + 2 \pi q$:
$\lim_{\theta \to a^+} S(\theta) = -\infty$. -/
theorem tendsto_cycloidSlope_nhdsGT (q : ℤ) :
    Filter.Tendsto cycloidSlope (𝓝[>] (Real.pi / 2 + 2 * Real.pi * q)) Filter.atBot := by
  set a := Real.pi / 2 + 2 * Real.pi * q
  have hev : ∀ᶠ θ in 𝓝[>] a,
      cycloidSlope θ = -(Real.cos ((θ - a) / 2) * (Real.sin ((θ - a) / 2))⁻¹) := by
    have hmem : Set.Ioo a (a + Real.pi) ∈ 𝓝[>] a := Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
    filter_upwards [hmem] with θ hθ
    rw [cycloidSlope_apply]
    exact cycloidSlope_shifted_pos hθ.1 hθ.2
  rw [tendsto_congr' hev]
  have hcos : Tendsto (fun θ : ℝ ↦ Real.cos ((θ - a) / 2)) (𝓝[>] a) (𝓝 1) := by
    have hc : Continuous (fun θ : ℝ ↦ Real.cos ((θ - a) / 2)) := by continuity
    simpa using (hc.tendsto a).mono_left nhdsWithin_le_nhds
  have hsin : Tendsto (fun θ : ℝ ↦ Real.sin ((θ - a) / 2)) (𝓝[>] a) (𝓝[>] 0) := by
    have hcont : Tendsto (fun θ : ℝ ↦ Real.sin ((θ - a) / 2)) (𝓝[>] a) (𝓝 0) := by
      have hc : Continuous (fun θ : ℝ ↦ Real.sin ((θ - a) / 2)) := by continuity
      simpa using (hc.tendsto a).mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨hcont, ?_⟩
    have hmem : Set.Ioo a (a + Real.pi) ∈ 𝓝[>] a := Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
    filter_upwards [hmem] with θ hθ
    have hpos : (θ - a) / 2 ∈ Set.Ioo 0 Real.pi := by
      constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi hpos.1 hpos.2
  have hinv : Tendsto (fun θ : ℝ ↦ (Real.sin ((θ - a) / 2))⁻¹) (𝓝[>] a) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsin
  exact tendsto_neg_atTop_atBot.comp (hcos.pos_mul_atTop zero_lt_one hinv)

/-- At a cycloidal cusp (`r * G = 1`, `sin θ = 1`), the velocity vanishes so `curveTangent` is the
totalized zero vector (no unit tangent exists). -/
theorem curveTangent_cycloid_cusp_eq_zero {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) (hrG : r * G = 1)
    (hsin : Real.sin (ω * t + G * b) = 1) :
    curveTangent (trochoidFromOrbit r G ω b) t = 0 := by
  have hv0 : deriv (trochoidFromOrbit r G ω b) t = 0 := by
    rw [deriv_trochoidFromOrbit]
    exact (relVelocity_eq_zero_iff_cycloid_peak hr hG hω).mpr ⟨hrG, hsin⟩
  rw [curveTangent_def, hv0, norm_zero, inv_zero, zero_smul]

/-- Peak-centered version: at a cycloidal cusp (`r * G = 1`, `cos (ω * t) = 1`),
`curveTangent (trochoidCurve r G ω b) t = 0`. -/
theorem curveTangent_trochoidCurve_cusp_eq_zero {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) (hrG : r * G = 1)
    (hcos : Real.cos (ω * t) = 1) :
    curveTangent (trochoidCurve r G ω b) t = 0 := by
  have hv0 : deriv (trochoidCurve r G ω b) t = 0 :=
    (deriv_trochoidCurve_eq_zero_iff hr hG hω).mpr ⟨hrG, hcos⟩
  rw [curveTangent_def, hv0, norm_zero, inv_zero, zero_smul]

/-- Altitude of a cycloidal cusp (`Gerstnerarx.tex:8588-8594`): $z = 1 / G = r$. -/
theorem cycloid_cusp_altitude {r G ω b t : ℝ} (hrG : r * G = 1)
    (hsin : Real.sin (ω * t + G * b) = 1) :
    trochoidFromOrbit r G ω b t 1 = 1 / G ∧ trochoidFromOrbit r G ω b t 1 = r := by
  have hr_eq : r = 1 / G := eq_one_div_of_mul_eq_one_left hrG
  rw [trochoidFromOrbit_apply_one, hsin, mul_one]
  exact ⟨hr_eq, rfl⟩

/-- Exact curvature of a cycloid (`r * G = 1`) away from its cusps (`sin θ ≠ 1`):
$\kappa = \frac{1}{2 r \sqrt{2 (1 - \sin \theta)}}$. -/
theorem frenetCurvature_cycloid_eq {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hrG : r * G = 1) (hω : ω ≠ 0)
    (hsin : Real.sin (ω * t + G * b) ≠ 1) :
    frenetCurvature (trochoidFromOrbit r G ω b) t =
      1 / (2 * r * Real.sqrt (2 * (1 - Real.sin (ω * t + G * b)))) := by
  set θ := ω * t + G * b
  have h1ms : 0 < 1 - Real.sin θ := sub_pos.mpr (lt_of_le_of_ne (Real.sin_le_one θ) hsin)
  have hreg : relVelocity r G ω b t ≠ 0 := by
    intro h0
    exact hsin ((relVelocity_eq_zero_iff_cycloid_peak hr hG hω).mp h0).2
  have hR_sq : ‖relVelocity r G ω b t‖ ^ 2 = 2 * r ^ 2 * ω ^ 2 * (1 - Real.sin θ) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, cycloid_relVelocity_eq hrG]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination r ^ 2 * ω ^ 2 * hsc
  have hsq : frenetCurvature (trochoidFromOrbit r G ω b) t ^ 2 =
      (1 / (2 * r * Real.sqrt (2 * (1 - Real.sin θ)))) ^ 2 := by
    rw [frenetCurvature_sq_trochoidFromOrbit hG.ne' hreg]
    change (ω ^ 4 / ‖relVelocity r G ω b t‖ ^ 4) *
        (r ^ 2 - r ^ 2 * ω ^ 2 * Real.cos θ ^ 2 / (G ^ 2 * ‖relVelocity r G ω b t‖ ^ 2)) = _
    have hR_pow4 : ‖relVelocity r G ω b t‖ ^ 4 =
        (2 * r ^ 2 * ω ^ 2 * (1 - Real.sin θ)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hR_sq]
    have hcos_sq : Real.cos θ ^ 2 = (1 - Real.sin θ) * (1 + Real.sin θ) := by
      linarith [Real.sin_sq_add_cos_sq θ]
    have hG_eq : G = 1 / r := eq_one_div_of_mul_eq_one_right hrG
    have hden_sq : (2 * r * Real.sqrt (2 * (1 - Real.sin θ))) ^ 2 =
        8 * r ^ 2 * (1 - Real.sin θ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hcos_sq, hR_pow4, hR_sq, hG_eq]
    conv_rhs => rw [div_pow, one_pow, hden_sq]
    rw [div_pow, one_pow]
    field_simp [hr.ne', hω, h1ms.ne']
    ring
  exact (sq_eq_sq₀ (frenetCurvature_nonneg _ _) (by positivity)).mp hsq

/-- Curvature blow-up at a cycloidal cusp (`Gerstnerarx.tex:8279, 8589`):
as $t \to t_0$ ($t \neq t_0$) with $\omega t_0 + G b = \pi / 2 + 2 \pi q$,
$\kappa(t) \to +\infty$. -/
theorem tendsto_frenetCurvature_cycloid_cusp {r G ω b t₀ : ℝ} {q : ℤ}
    (hr : 0 < r) (hG : 0 < G) (hrG : r * G = 1) (hω : ω ≠ 0)
    (ht₀ : ω * t₀ + G * b = Real.pi / 2 + 2 * Real.pi * q) :
    Filter.Tendsto (fun t ↦ frenetCurvature (trochoidFromOrbit r G ω b) t) (𝓝[≠] t₀)
      Filter.atTop := by
  set δ := Real.pi / |ω|
  have hδ : 0 < δ := div_pos Real.pi_pos (abs_pos.mpr hω)
  have hmem : Set.Ioo (t₀ - δ) (t₀ + δ) \ {t₀} ∈ 𝓝[≠] t₀ :=
    Filter.inter_mem_inf (Ioo_mem_nhds (sub_lt_self t₀ hδ) (lt_add_of_pos_right t₀ hδ))
      (mem_principal_self _)
  have hev : ∀ᶠ t in 𝓝[≠] t₀,
      frenetCurvature (trochoidFromOrbit r G ω b) t =
        (2 * r * Real.sqrt (2 * (1 - Real.sin (ω * t + G * b))))⁻¹ := by
    filter_upwards [hmem] with t ht
    have ht_ne : t ≠ t₀ := by simpa [Set.mem_singleton_iff] using ht.2
    have hdiff_lt : |ω * (t - t₀)| < Real.pi := by
      have hab : |t - t₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.1.2], by linarith [ht.1.1]⟩
      rw [abs_mul]
      calc |ω| * |t - t₀| < |ω| * δ := mul_lt_mul_of_pos_left hab (abs_pos.mpr hω)
        _ = Real.pi := by dsimp [δ]; field_simp [abs_ne_zero.mpr hω]
    have hsin_ne : Real.sin (ω * t + G * b) ≠ 1 := by
      have harg : ω * t + G * b = (Real.pi / 2 + 2 * Real.pi * q) + ω * (t - t₀) := by
        linarith [ht₀]
      rw [harg, sin_add_peak_phase q (ω * (t - t₀))]
      have hu0 : ω * (t - t₀) ≠ 0 := mul_ne_zero hω (sub_ne_zero.mpr ht_ne)
      have hcos_lt : Real.cos (ω * (t - t₀)) < 1 := by
        rcases lt_or_gt_of_ne hu0 with hneg | hpos
        · rw [← Real.cos_neg (ω * (t - t₀))]
          have hneg_pos : 0 < -(ω * (t - t₀)) := neg_pos.mpr hneg
          simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
            ⟨hneg_pos.le, by linarith [abs_lt.mp hdiff_lt]⟩ hneg_pos
        · simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
            ⟨hpos.le, by linarith [abs_lt.mp hdiff_lt]⟩ hpos
      exact hcos_lt.ne
    rw [frenetCurvature_cycloid_eq hr hG hrG hω hsin_ne, one_div]
  rw [tendsto_congr' hev]
  have hden_cont : Tendsto (fun t ↦ 2 * r * Real.sqrt (2 * (1 - Real.sin (ω * t + G * b))))
      (𝓝[≠] t₀) (𝓝 0) := by
    have hsin₀ : Real.sin (ω * t₀ + G * b) = 1 := by
      rw [ht₀]
      have hper : Real.pi / 2 + 2 * Real.pi * q = Real.pi / 2 + q * (2 * Real.pi) := by ring
      rw [hper, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
    have hc : Continuous (fun t ↦ 2 * r * Real.sqrt (2 * (1 - Real.sin (ω * t + G * b)))) := by
      continuity
    have htend : Tendsto (fun t ↦ 2 * r * Real.sqrt (2 * (1 - Real.sin (ω * t + G * b))))
        (𝓝[≠] t₀) (𝓝 (2 * r * Real.sqrt (2 * (1 - Real.sin (ω * t₀ + G * b))))) :=
      (hc.tendsto t₀).mono_left nhdsWithin_le_nhds
    simpa [hsin₀] using htend
  have hden_gt : Tendsto (fun t ↦ 2 * r * Real.sqrt (2 * (1 - Real.sin (ω * t + G * b))))
      (𝓝[≠] t₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hden_cont, ?_⟩
    filter_upwards [hmem] with t ht
    have ht_ne : t ≠ t₀ := by simpa [Set.mem_singleton_iff] using ht.2
    have hdiff_lt : |ω * (t - t₀)| < Real.pi := by
      have hab : |t - t₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.1.2], by linarith [ht.1.1]⟩
      rw [abs_mul]
      calc |ω| * |t - t₀| < |ω| * δ := mul_lt_mul_of_pos_left hab (abs_pos.mpr hω)
        _ = Real.pi := by dsimp [δ]; field_simp [abs_ne_zero.mpr hω]
    have harg : ω * t + G * b = (Real.pi / 2 + 2 * Real.pi * q) + ω * (t - t₀) := by linarith [ht₀]
    have hcos_lt : Real.cos (ω * (t - t₀)) < 1 := by
      have hu0 : ω * (t - t₀) ≠ 0 := mul_ne_zero hω (sub_ne_zero.mpr ht_ne)
      rcases lt_or_gt_of_ne hu0 with hneg | hpos
      · rw [← Real.cos_neg (ω * (t - t₀))]
        have hneg_pos : 0 < -(ω * (t - t₀)) := neg_pos.mpr hneg
        simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨hneg_pos.le, by linarith [abs_lt.mp hdiff_lt]⟩ hneg_pos
      · simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨hpos.le, by linarith [abs_lt.mp hdiff_lt]⟩ hpos
    have h1ms : 0 < 1 - Real.sin (ω * t + G * b) := by
      rw [harg, sin_add_peak_phase q (ω * (t - t₀))]
      exact sub_pos.mpr hcos_lt
    change 0 < 2 * r * Real.sqrt (2 * (1 - Real.sin (ω * t + G * b)))
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  exact tendsto_inv_nhdsGT_zero.comp hden_gt

/-! ### Inflections and Points of Zero Curvature -/

/-- Exact closed-form trochoidal curvature formula valid at every regular point:
$\kappa(t) = \frac{|r| |\omega|^3 |r G - \sin(\omega t + G b)|}{|G| \|\mathbf{R}(t)\|^3}$. -/
theorem frenetCurvature_trochoidFromOrbit_eq_abs {r G ω b t : ℝ}
    (hG : G ≠ 0) (hreg : relVelocity r G ω b t ≠ 0) :
    frenetCurvature (trochoidFromOrbit r G ω b) t =
      (|r| * |ω| ^ 3 * |r * G - Real.sin (ω * t + G * b)|) /
        (|G| * ‖relVelocity r G ω b t‖ ^ 3) := by
  have hn0 : ‖relVelocity r G ω b t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hnorm_sq : G ^ 2 * ‖relVelocity r G ω b t‖ ^ 2 =
      ω ^ 2 * (1 - 2 * r * G * Real.sin (ω * t + G * b) + r ^ 2 * G ^ 2) := by
    rw [norm_relVelocity, mul_pow, sq_abs]
    have hrad : 0 ≤ 1 / G ^ 2 - 2 / G * r * Real.sin (ω * t + G * b) + r ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (ω * t + G * b)
      have hsq : (1 / G - r * Real.sin (ω * t + G * b)) ^ 2 +
          (r * Real.cos (ω * t + G * b)) ^ 2 =
          1 / G ^ 2 - 2 / G * r * Real.sin (ω * t + G * b) + r ^ 2 := by
        linear_combination r ^ 2 * hsc
      rw [← hsq]
      positivity
    rw [Real.sq_sqrt hrad]
    field_simp [hG]
  have hsq : frenetCurvature (trochoidFromOrbit r G ω b) t ^ 2 =
      ((|r| * |ω| ^ 3 * |r * G - Real.sin (ω * t + G * b)|) /
        (|G| * ‖relVelocity r G ω b t‖ ^ 3)) ^ 2 := by
    rw [frenetCurvature_sq_trochoidFromOrbit hG hreg]
    have hdiff : r ^ 2 - r ^ 2 * ω ^ 2 * Real.cos (ω * t + G * b) ^ 2 /
        (G ^ 2 * ‖relVelocity r G ω b t‖ ^ 2) =
        r ^ 2 * ω ^ 2 * (r * G - Real.sin (ω * t + G * b)) ^ 2 /
          (G ^ 2 * ‖relVelocity r G ω b t‖ ^ 2) := by
      have hinner : G ^ 2 * ‖relVelocity r G ω b t‖ ^ 2 - ω ^ 2 * Real.cos (ω * t + G * b) ^ 2 =
          ω ^ 2 * (r * G - Real.sin (ω * t + G * b)) ^ 2 := by
        rw [hnorm_sq]
        have hsc := Real.sin_sq_add_cos_sq (ω * t + G * b)
        linear_combination -(ω ^ 2 * hsc)
      have hG2R : G ^ 2 * ‖relVelocity r G ω b t‖ ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hG) (pow_ne_zero 2 hn0)
      field_simp [hG2R]
      linear_combination r ^ 2 * hinner
    rw [hdiff, div_pow, mul_pow, mul_pow, mul_pow, pow_right_comm |ω| 3 2,
      sq_abs, sq_abs, sq_abs, sq_abs]
    ring
  exact (sq_eq_sq₀ (frenetCurvature_nonneg _ _) (by positivity)).mp hsq

/-- At a regular point (`relVelocity r G ω b t ≠ 0`), curvature vanishes if and only if the unit
tangent has zero time derivative (`Gerstnerarx.tex:8316-8342`). -/
theorem frenetCurvature_eq_zero_iff_deriv_curveTangent_eq_zero {r G ω b t : ℝ}
    (hreg : relVelocity r G ω b t ≠ 0) :
    frenetCurvature (trochoidFromOrbit r G ω b) t = 0 ↔
      deriv (curveTangent (trochoidFromOrbit r G ω b)) t = 0 := by
  have hγ : ContDiffAt ℝ 2 (trochoidFromOrbit r G ω b) t :=
    (contDiff_trochoidFromOrbit r G ω b).contDiffAt.of_le (by norm_num)
  have hreg' : deriv (trochoidFromOrbit r G ω b) t ≠ 0 := by rwa [deriv_trochoidFromOrbit]
  rw [frenetCurvature_eq_norm_deriv_curveTangent_div hγ hreg', div_eq_zero_iff]
  have hn0 : ‖deriv (trochoidFromOrbit r G ω b) t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg'
  simp [hn0]

/-- Zero-curvature characterization: at a regular point (`relVelocity ≠ 0`),
$\kappa = 0 \iff \sin(\omega t + G b) = r G$. -/
theorem frenetCurvature_trochoidFromOrbit_eq_zero_iff {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) (hreg : relVelocity r G ω b t ≠ 0) :
    frenetCurvature (trochoidFromOrbit r G ω b) t = 0 ↔
      Real.sin (ω * t + G * b) = r * G := by
  rw [frenetCurvature_trochoidFromOrbit_eq_abs hG.ne' hreg, div_eq_zero_iff]
  have hn0 : ‖relVelocity r G ω b t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hden0 : |G| * ‖relVelocity r G ω b t‖ ^ 3 ≠ 0 :=
    mul_ne_zero (abs_ne_zero.mpr hG.ne') (pow_ne_zero 3 hn0)
  have hpref0 : |r| * |ω| ^ 3 ≠ 0 :=
    mul_ne_zero (abs_ne_zero.mpr hr.ne') (pow_ne_zero 3 (abs_ne_zero.mpr hω))
  simp only [hden0, or_false, mul_eq_zero, hpref0, false_or, abs_eq_zero, sub_eq_zero]
  exact eq_comm

/-- Existence of inflection (zero-curvature regular) points characterizes the curtate regime
`r * G < 1` (`Gerstnerarx.tex:8422-8466`). -/
theorem exists_zero_curvature_iff {r G ω b : ℝ} (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) :
    (∃ t : ℝ, relVelocity r G ω b t ≠ 0 ∧ frenetCurvature (trochoidFromOrbit r G ω b) t = 0) ↔
      r * G < 1 := by
  constructor
  · rintro ⟨t, hreg, hk⟩
    have hsin : Real.sin (ω * t + G * b) = r * G :=
      (frenetCurvature_trochoidFromOrbit_eq_zero_iff hr hG hω hreg).mp hk
    have hle : r * G ≤ 1 := by rw [← hsin]; exact Real.sin_le_one _
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hsin1 : Real.sin (ω * t + G * b) = 1 := by linarith
    exact hreg ((relVelocity_eq_zero_iff_cycloid_peak hr hG hω).mpr ⟨heq, hsin1⟩)
  · intro hrG
    set t := (Real.arcsin (r * G) - G * b) / ω
    have ht_arg : ω * t + G * b = Real.arcsin (r * G) := by
      dsimp [t]
      field_simp [hω]
      ring
    have hmem : r * G ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [mul_pos hr hG], hrG.le⟩
    have hsin : Real.sin (ω * t + G * b) = r * G := by
      rw [ht_arg]
      exact Real.sin_arcsin hmem.1 hmem.2
    have hreg : relVelocity r G ω b t ≠ 0 := by
      intro h0
      have hx : relVelocity r G ω b t 0 = 0 := by simp [h0]
      rw [relVelocity_apply_zero, hsin] at hx
      have hpos : 0 < 1 / G - r * (r * G) := one_sub_r_sq_G_sq_pos hr hG hrG
      exact mul_ne_zero hω hpos.ne' hx
    exact ⟨t, hreg, (frenetCurvature_trochoidFromOrbit_eq_zero_iff hr hG hω hreg).mpr hsin⟩

/-- Altitude of an inflection point (`Gerstnerarx.tex:8595-8597, 8770-8779`):
$z = r^2 G$, which satisfies $0 < r^2 G < r$ whenever $0 < r$, $0 < G$, and $r G < 1$. -/
theorem inflection_altitude_eq {r G ω b t : ℝ}
    (hsin : Real.sin (ω * t + G * b) = r * G) :
    trochoidFromOrbit r G ω b t 1 = r ^ 2 * G := by
  simp only [trochoidFromOrbit_apply_one, hsin]
  ring

/-- Strictly interior altitude bounds $0 < r^2 G < r$ for curtate inflections. -/
theorem inflection_altitude_bounds {r G : ℝ} (hr : 0 < r) (hG : 0 < G) (hrG : r * G < 1) :
    0 < r ^ 2 * G ∧ r ^ 2 * G < r :=
  ⟨by positivity, by nlinarith⟩

/-- Peak-centered `trochoidCurve` zero-curvature criterion:
when `G * b = π / 2`, curvature vanishes at a regular point iff `cos (ω * t) = r * G`. -/
theorem frenetCurvature_trochoidCurve_eq_zero_iff {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : ω ≠ 0) (hb : G * b = Real.pi / 2)
    (hreg : deriv (trochoidCurve r G ω b) t ≠ 0) :
    frenetCurvature (trochoidCurve r G ω b) t = 0 ↔ Real.cos (ω * t) = r * G := by
  rw [frenetCurvature_trochoidCurve_eq_trochoidFromOrbit hb]
  have hreg' : relVelocity r G ω b t ≠ 0 := by
    rwa [← deriv_trochoidFromOrbit, ← funext (trochoidCurve_eq_trochoidFromOrbit hb)]
  rw [frenetCurvature_trochoidFromOrbit_eq_zero_iff hr hG hω hreg']
  have harg : ω * t + G * b = ω * t + Real.pi / 2 := by rw [hb]
  rw [harg, Real.sin_add_pi_div_two]

/-- Peak-centered `trochoidCurve` inflection altitude: if `cos (ω * t) = r * G`, then
`trochoidCurve r G ω b t 1 = r ^ 2 * G`. -/
theorem trochoidCurve_inflection_altitude_eq {r G ω b t : ℝ} (hcos : Real.cos (ω * t) = r * G) :
    trochoidCurve r G ω b t 1 = r ^ 2 * G := by
  simp only [trochoidCurve_apply_one, hcos]
  ring

/-! ### Slope Derivative, Concavity Reversal, and Prolate Turning -/

/-- Trochoidal slope $S_T(\theta) = r \cos \theta / (1 / G - r \sin \theta)$
(`Gerstnerarx.tex:8727-8754`). -/
noncomputable def trochoidSlope (r G θ : ℝ) : ℝ := r * Real.cos θ / (1 / G - r * Real.sin θ)

/-- Definitional expansion of `trochoidSlope`. -/
theorem trochoidSlope_def (r G θ : ℝ) :
    trochoidSlope r G θ = r * Real.cos θ / (1 / G - r * Real.sin θ) := by rfl

/-- Evaluation of `trochoidSlope`. -/
@[simp, grind =]
theorem trochoidSlope_apply (r G θ : ℝ) :
    trochoidSlope r G θ = r * Real.cos θ / (1 / G - r * Real.sin θ) := by rfl

/-- Ratio of vertical to horizontal relative velocity equals `trochoidSlope` when `ω ≠ 0`. -/
theorem relVelocity_ratio_eq_trochoidSlope {r G ω b t : ℝ} (hω : ω ≠ 0) :
    relVelocity r G ω b t 1 / relVelocity r G ω b t 0 = trochoidSlope r G (ω * t + G * b) := by
  simp only [relVelocity_apply_one, relVelocity_apply_zero, trochoidSlope_apply]
  field_simp [hω]

/-- Time derivative of the trochoidal slope:
$\frac{\mathrm{d}S_T}{\mathrm{d}t} =
\frac{r^2 \omega - \frac{r \omega}{G} \sin \theta}{(1/G - r \sin \theta)^2}$. -/
theorem hasDerivAt_trochoidSlope {r G ω b t : ℝ}
    (hden : 1 / G - r * Real.sin (ω * t + G * b) ≠ 0) :
    HasDerivAt (fun s ↦ trochoidSlope r G (ω * s + G * b))
      ((r ^ 2 * ω - (r * ω / G) * Real.sin (ω * t + G * b)) /
        (1 / G - r * Real.sin (ω * t + G * b)) ^ 2) t := by
  have heq : (fun s ↦ trochoidSlope r G (ω * s + G * b)) =
      fun s ↦ (r * Real.cos (ω * s + G * b)) / (1 / G - r * Real.sin (ω * s + G * b)) := by
    ext s; rfl
  rw [heq]
  have hθ : HasDerivAt (fun s ↦ ω * s + G * b) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).add_const (G * b)
  have hnum : HasDerivAt (fun s ↦ r * Real.cos (ω * s + G * b))
      (-r * ω * Real.sin (ω * t + G * b)) t := by
    have hc := ((Real.hasDerivAt_cos (ω * t + G * b)).comp t hθ).const_mul r
    exact hc.congr_deriv (by ring)
  have hdenD : HasDerivAt (fun s ↦ 1 / G - r * Real.sin (ω * s + G * b))
      (-r * ω * Real.cos (ω * t + G * b)) t := by
    have hs := ((Real.hasDerivAt_sin (ω * t + G * b)).comp t hθ).const_mul r
    exact ((hasDerivAt_const t (1 / G)).sub hs).congr_deriv (by ring)
  refine (hnum.div hdenD hden).congr_deriv ?_
  have hsc := Real.sin_sq_add_cos_sq (ω * t + G * b)
  have htop : (-r * ω * Real.sin (ω * t + G * b)) * (1 / G - r * Real.sin (ω * t + G * b)) -
      (r * Real.cos (ω * t + G * b)) * (-r * ω * Real.cos (ω * t + G * b)) =
      r ^ 2 * ω - (r * ω / G) * Real.sin (ω * t + G * b) := by
    linear_combination r ^ 2 * ω * hsc
  rw [htop]

/-- Altitude form of the slope derivative:
with $z = r \sin \theta$, $\frac{\mathrm{d}S_T}{\mathrm{d}t} =
\frac{\omega (r^2 - z / G)}{(1 / G - z)^2}$. -/
theorem deriv_trochoidSlope_eq_z {r G ω b t : ℝ}
    (hden : 1 / G - r * Real.sin (ω * t + G * b) ≠ 0) :
    let z := trochoidFromOrbit r G ω b t 1
    deriv (fun s ↦ trochoidSlope r G (ω * s + G * b)) t =
      ω * (r ^ 2 - (1 / G) * z) / (1 / G - z) ^ 2 := by
  intro z
  rw [(hasDerivAt_trochoidSlope hden).deriv]
  have hz : z = r * Real.sin (ω * t + G * b) := by simp [z]
  rw [hz]
  ring_nf

/-- Sign of `dS_T/dt` in the curtate regime `r * G < 1` (`Gerstnerarx.tex:8770-8833`):
positive (counterclockwise turning) for $z < r^2 G$ (including rest altitude $z = 0$),
zero at the inflection $z = r^2 G$, and negative (clockwise turning) for $r^2 G < z$ (including
peaks $z = r$). -/
theorem trochoidSlope_deriv_sign_curtate {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hrG : r * G < 1) (hω : 0 < ω) :
    let z := trochoidFromOrbit r G ω b t 1
    (z < r ^ 2 * G → 0 < deriv (fun s ↦ trochoidSlope r G (ω * s + G * b)) t) ∧
    (z = r ^ 2 * G → deriv (fun s ↦ trochoidSlope r G (ω * s + G * b)) t = 0) ∧
    (r ^ 2 * G < z → deriv (fun s ↦ trochoidSlope r G (ω * s + G * b)) t < 0) := by
  intro z
  have hz_le : z ≤ r := by
    simp only [z, trochoidFromOrbit_apply_one]
    exact mul_le_of_le_one_right hr.le (Real.sin_le_one _)
  have hden_pos : 0 < 1 / G - z := by
    have hr_lt : r < 1 / G := (lt_div_iff₀ hG).mpr hrG
    linarith
  have hden : 1 / G - r * Real.sin (ω * t + G * b) ≠ 0 := by
    simpa [z, trochoidFromOrbit_apply_one] using hden_pos.ne'
  have hform := deriv_trochoidSlope_eq_z (r := r) (G := G) (ω := ω) (b := b) (t := t) hden
  dsimp only at hform
  change (z < r ^ 2 * G → _) ∧ (z = r ^ 2 * G → _) ∧ (r ^ 2 * G < z → _)
  rw [hform]
  have hden2 : 0 < (1 / G - z) ^ 2 := sq_pos_of_pos hden_pos
  have hfactor : r ^ 2 - (1 / G) * z = (1 / G) * (r ^ 2 * G - z) := by
    field_simp [hG.ne']
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hnum : 0 < ω * (r ^ 2 - (1 / G) * z) := by
      rw [hfactor]
      exact mul_pos hω (mul_pos (one_div_pos.mpr hG) (sub_pos.mpr hlt))
    exact div_pos hnum hden2
  · have hnum : ω * (r ^ 2 - (1 / G) * z) = 0 := by
      rw [hfactor, heq, sub_self, mul_zero, mul_zero]
    rw [hnum, zero_div]
  · have hnum : ω * (r ^ 2 - (1 / G) * z) < 0 := by
      rw [hfactor]
      exact mul_neg_of_pos_of_neg hω (mul_neg_of_pos_of_neg (one_div_pos.mpr hG) (sub_neg.mpr hgt))
    exact div_neg_of_neg_of_pos hnum hden2

/-- Exact 2D signed turning determinant $R_x R'_z - R_z R'_x$ of the relative velocity vector:
$R_x R'_z - R_z R'_x = r \omega^3 (r - \frac{1}{G} \sin(\omega t + G b))$.
This measures the sign of $\mathbf{T} \times \mathbf{T}'$ globally, including at vertical
tangents. -/
theorem relVelocity_signedTurnRate_eq (r G ω b t : ℝ) :
    relVelocity r G ω b t 0 * deriv (relVelocity r G ω b) t 1 -
      relVelocity r G ω b t 1 * deriv (relVelocity r G ω b) t 0 =
      r * ω ^ 3 * (r - (1 / G) * Real.sin (ω * t + G * b)) := by
  rw [deriv_relVelocity]
  simp only [relVelocity_apply_zero, relVelocity_apply_one,
    particleAccel_apply_zero, particleAccel_apply_one]
  have hsc := Real.sin_sq_add_cos_sq (ω * t + G * b)
  linear_combination r ^ 2 * ω ^ 3 * hsc

/-- Global signed turning-rate reversal in the curtate regime (`r * G < 1`, `ω > 0`):
$R_x R'_z - R_z R'_x$ is strictly positive (counterclockwise) below the inflection altitude
$z < r^2 G$, vanishes at $z = r^2 G$, and is strictly negative (clockwise) above $z > r^2 G$. -/
theorem curtate_turning_reversal_signedTurnRate {r G ω b t : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hrG : r * G < 1) (hω : 0 < ω) :
    let z := trochoidFromOrbit r G ω b t 1
    let turn := relVelocity r G ω b t 0 * deriv (relVelocity r G ω b) t 1 -
      relVelocity r G ω b t 1 * deriv (relVelocity r G ω b) t 0
    (z < r ^ 2 * G → 0 < turn) ∧
    (z = r ^ 2 * G → turn = 0) ∧
    (r ^ 2 * G < z → turn < 0) := by
  intro z turn
  have hz_le : z ≤ r := by
    simp only [z, trochoidFromOrbit_apply_one]
    exact mul_le_of_le_one_right hr.le (Real.sin_le_one _)
  have hden_pos : 0 < 1 / G - z := by
    have hr_lt : r < 1 / G := (lt_div_iff₀ hG).mpr hrG
    linarith
  have hden : 1 / G - r * Real.sin (ω * t + G * b) ≠ 0 := by
    simpa [z, trochoidFromOrbit_apply_one] using hden_pos.ne'
  have hR0_pos : 0 < relVelocity r G ω b t 0 := by
    rw [relVelocity_apply_zero]
    exact mul_pos hω (by simpa [z, trochoidFromOrbit_apply_one] using hden_pos)
  have hslope_eq := deriv_trochoidSlope_eq_z (r := r) (G := G) (ω := ω) (b := b) (t := t) hden
  dsimp only at hslope_eq
  have hturn : turn =
      relVelocity r G ω b t 0 ^ 2 * deriv (fun s ↦ trochoidSlope r G (ω * s + G * b)) t := by
    rw [hslope_eq]
    dsimp only [turn, z]
    rw [relVelocity_signedTurnRate_eq, relVelocity_apply_zero, trochoidFromOrbit_apply_one,
      mul_pow]
    have hden2 : (1 / G - r * Real.sin (ω * t + G * b)) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    calc r * ω ^ 3 * (r - 1 / G * Real.sin (ω * t + G * b))
        = ω ^ 2 * (ω * (r ^ 2 - 1 / G * (r * Real.sin (ω * t + G * b)))) := by ring
      _ = ω ^ 2 * ((1 / G - r * Real.sin (ω * t + G * b)) ^ 2 *
            (ω * (r ^ 2 - 1 / G * (r * Real.sin (ω * t + G * b))) /
              (1 / G - r * Real.sin (ω * t + G * b)) ^ 2)) := by
          rw [mul_div_cancel₀ _ hden2]
      _ = ω ^ 2 * (1 / G - r * Real.sin (ω * t + G * b)) ^ 2 *
            (ω * (r ^ 2 - 1 / G * (r * Real.sin (ω * t + G * b))) /
              (1 / G - r * Real.sin (ω * t + G * b)) ^ 2) := by ring
  have hsign := trochoidSlope_deriv_sign_curtate (b := b) (t := t) hr hG hrG hω
  dsimp only at hsign
  have hR0_sq : 0 < relVelocity r G ω b t 0 ^ 2 := sq_pos_of_pos hR0_pos
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · rw [hturn]
    exact mul_pos hR0_sq (hsign.1 hlt)
  · rw [hturn, hsign.2.1 heq, mul_zero]
  · rw [hturn]
    exact mul_neg_of_pos_of_neg hR0_sq (hsign.2.2 hgt)

/-- Continuous single-direction rotation in the prolate regime (`r * G > 1`, `ω > 0`)
(`Gerstnerarx.tex:8949-8998, 9501-9602`): the signed turning rate
$R_x R'_z - R_z R'_x$ is strictly positive for all $t \in \mathbb{R}$ (so the unit tangent turns
continuously counterclockwise around the prolate loop without inflection pauses), while the
horizontal velocity changes sign between peaks (`sin θ = 1`) and troughs (`sin θ = -1`). -/
theorem prolate_turning_single_direction {r G ω b : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hrG : 1 < r * G) (hω : 0 < ω) :
    (∀ t : ℝ, 0 < relVelocity r G ω b t 0 * deriv (relVelocity r G ω b) t 1 -
      relVelocity r G ω b t 1 * deriv (relVelocity r G ω b) t 0) ∧
    (∀ t_peak : ℝ, Real.sin (ω * t_peak + G * b) = 1 → relVelocity r G ω b t_peak 0 < 0) ∧
    (∀ t_trough : ℝ, Real.sin (ω * t_trough + G * b) = -1 →
      0 < relVelocity r G ω b t_trough 0) := by
  refine ⟨fun t ↦ ?_, fun t_peak hp ↦ ?_, fun t_trough ht ↦ ?_⟩
  · rw [relVelocity_signedTurnRate_eq]
    have hinv_lt : 1 / G < r := (div_lt_iff₀ hG).mpr hrG
    have hsin_le : (1 / G) * Real.sin (ω * t + G * b) ≤ 1 / G :=
      mul_le_of_le_one_right (one_div_pos.mpr hG).le (Real.sin_le_one _)
    have hdiff : 0 < r - (1 / G) * Real.sin (ω * t + G * b) := by linarith
    exact mul_pos (mul_pos hr (pow_pos hω 3)) hdiff
  · rw [relVelocity_apply_zero, hp, mul_one]
    have hinv_lt : 1 / G < r := (div_lt_iff₀ hG).mpr hrG
    exact mul_neg_of_pos_of_neg hω (sub_neg.mpr hinv_lt)
  · rw [relVelocity_apply_zero, ht, mul_neg_one, sub_neg_eq_add]
    exact mul_pos hω (by positivity)

/-! ### Intrinsic Frenet Frame and Turning Geometry -/

/-- At any regular non-inflection point of a $C^2$ curve, the derivative of the unit tangent
vector points strictly in the direction of the principal normal:
$\langle T'_\gamma(t), N_\gamma(t)\rangle = \|T'_\gamma(t)\| > 0$. -/
theorem inner_deriv_curveTangent_principalNormal_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t)
    (hreg : deriv γ t ≠ 0) (hacc : curveNormalAccel γ t ≠ 0) :
    ⟪deriv (curveTangent γ) t, principalNormal γ t⟫_ℝ = ‖deriv (curveTangent γ) t‖ ∧
      0 < ⟪deriv (curveTangent γ) t, principalNormal γ t⟫_ℝ := by
  have hc_pos : 0 < ‖deriv γ t‖ * frenetCurvature γ t :=
    mul_pos (norm_pos_iff.mpr hreg) (frenetCurvature_pos_iff.mpr ⟨hreg, hacc⟩)
  have hN : ‖principalNormal γ t‖ = 1 := norm_principalNormal hacc
  have hinner : ⟪deriv (curveTangent γ) t, principalNormal γ t⟫_ℝ =
      ‖deriv γ t‖ * frenetCurvature γ t := by
    rw [deriv_curveTangent hγ hreg, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hN, one_pow, mul_one]
  have hnorm : ‖deriv (curveTangent γ) t‖ = ‖deriv γ t‖ * frenetCurvature γ t := by
    rw [deriv_curveTangent hγ hreg, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, hN, mul_one]
  exact ⟨hinner.trans hnorm.symm, hinner ▸ hc_pos⟩

private lemma norm_vec2_fst (a : ℝ) :
    ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
  have hsq : ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma norm_vec2_snd (b : ℝ) :
    ‖(!₂[0, b] : EuclideanSpace ℝ (Fin 2))‖ = |b| := by
  have hsq : ‖(!₂[0, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = |b| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma inner_vec2_snd_fst (a b : ℝ) :
    ⟪(!₂[0, b] : EuclideanSpace ℝ (Fin 2)), !₂[a, 0]⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp

private lemma normalize_vec2_fst_of_pos {a : ℝ} (ha : 0 < a) :
    ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) =
      !₂[1, 0] := by
  rw [norm_vec2_fst, abs_of_pos ha]
  ext i
  fin_cases i <;> simp [ha.ne']

private lemma normalize_vec2_fst_of_neg {a : ℝ} (ha : a < 0) :
    ‖(!₂[a, 0] : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) =
      !₂[-1, 0] := by
  rw [norm_vec2_fst, abs_of_neg ha]
  ext i
  fin_cases i
  · simp [inv_neg, ha.ne]
  · simp

private lemma normalize_vec2_snd_of_pos {b : ℝ} (hb : 0 < b) :
    ‖(!₂[0, b] : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (!₂[0, b] : EuclideanSpace ℝ (Fin 2)) =
      !₂[0, 1] := by
  rw [norm_vec2_snd, abs_of_pos hb]
  ext i
  fin_cases i <;> simp [hb.ne']

private lemma normalize_vec2_snd_of_neg {b : ℝ} (hb : b < 0) :
    ‖(!₂[0, b] : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (!₂[0, b] : EuclideanSpace ℝ (Fin 2)) =
      !₂[0, -1] := by
  rw [norm_vec2_snd, abs_of_neg hb]
  ext i
  fin_cases i
  · simp
  · simp [inv_neg, hb.ne]

/-- Explicit Frenet frame `(T, N)` at the peak `t = 0` and trough `t = π / ω` of the
peak-centered trochoid `trochoidCurve r G ω b`: at the peak `N = (0, -1)` in both regimes while
`T = (1, 0)` for curtate waves (`r * G < 1`) and `T = (-1, 0)` for prolate waves (`r * G > 1`);
at the trough `T = (1, 0)` and `N = (0, 1)` unconditionally. -/
theorem frenetFrame_trochoidCurve_peak_trough {r G ω b : ℝ}
    (hr : 0 < r) (hG : 0 < G) (hω : 0 < ω) :
    let γ := trochoidCurve r G ω b
    (r * G < 1 → curveTangent γ 0 = !₂[1, 0] ∧ principalNormal γ 0 = !₂[0, -1]) ∧
    (1 < r * G → curveTangent γ 0 = !₂[-1, 0] ∧ principalNormal γ 0 = !₂[0, -1]) ∧
    (curveTangent γ (Real.pi / ω) = !₂[1, 0] ∧ principalNormal γ (Real.pi / ω) = !₂[0, 1]) := by
  intro γ
  have hd0 : deriv γ 0 = !₂[ω * (1 / G - r), 0] := by
    simp [γ, deriv_trochoidCurve]
  have hdd0 : deriv (deriv γ) 0 = !₂[0, -(r * ω ^ 2)] := by
    simp [γ, deriv_deriv_trochoidCurve]
  have hN0 : principalNormal γ 0 = !₂[0, -1] := by
    have hna : curveNormalAccel γ 0 = !₂[0, -(r * ω ^ 2)] := by
      rw [curveNormalAccel_def, hd0, hdd0, inner_vec2_snd_fst, zero_smul, smul_zero, sub_zero]
    rw [principalNormal_def, hna]
    exact normalize_vec2_snd_of_neg (neg_lt_zero.mpr (mul_pos hr (sq_pos_of_pos hω)))
  have hωpi : ω * (Real.pi / ω) = Real.pi := mul_div_cancel₀ Real.pi hω.ne'
  have hdpi : deriv γ (Real.pi / ω) = !₂[ω * (1 / G + r), 0] := by
    rw [deriv_trochoidCurve, hωpi, Real.cos_pi, Real.sin_pi]
    ext i
    fin_cases i <;> simp
  have hddpi : deriv (deriv γ) (Real.pi / ω) = !₂[0, r * ω ^ 2] := by
    rw [deriv_deriv_trochoidCurve, hωpi, Real.sin_pi, Real.cos_pi]
    ext i
    fin_cases i <;> simp
  refine ⟨fun hrG ↦ ?_, fun hrG ↦ ?_, ?_⟩
  · refine ⟨?_, hN0⟩
    rw [curveTangent_def, hd0]
    have hpos : 0 < ω * (1 / G - r) :=
      mul_pos hω (sub_pos.mpr ((lt_div_iff₀ hG).mpr hrG))
    exact normalize_vec2_fst_of_pos hpos
  · refine ⟨?_, hN0⟩
    rw [curveTangent_def, hd0]
    have hneg : ω * (1 / G - r) < 0 :=
      mul_neg_of_pos_of_neg hω (sub_neg.mpr ((div_lt_iff₀ hG).mpr hrG))
    exact normalize_vec2_fst_of_neg hneg
  · refine ⟨?_, ?_⟩
    · rw [curveTangent_def, hdpi]
      exact normalize_vec2_fst_of_pos (mul_pos hω (by positivity))
    · have hna : curveNormalAccel γ (Real.pi / ω) = !₂[0, r * ω ^ 2] := by
        rw [curveNormalAccel_def, hdpi, hddpi, inner_vec2_snd_fst, zero_smul, smul_zero, sub_zero]
      rw [principalNormal_def, hna]
      exact normalize_vec2_snd_of_pos (mul_pos hr (sq_pos_of_pos hω))

end Papers.arxiv_2512_05353

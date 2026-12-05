module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Ruderman, Denis Efimov, "Modified global finite-time quasi-continuous second-order
robust feedback control", arXiv:2512.05727 (v1), https://arxiv.org/abs/2512.05727. Original
paper copyright (c) 2025 Michael Ruderman and Denis Efimov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_05727.PerturbedConvergence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Switched Homogeneous Lyapunov Stability and Main Theorem (`\label{eq:gamma_new}`)

Formalization of Section 4.2 and Section 4.3 of Ruderman and Efimov
(`arXiv:2512.05727v1`, lines 378–480):

1. **New gain threshold `\gamma_{new}` and Lyapunov function `V`** (`\label{eq:gamma_new}`,
   `\label{eq:V_new}`, lines 381–408):
   - `gammaNewThreshold D = 2 * Real.sqrt 2 * D ^ (3 / 2 : ℝ) + D + 1 / 2` satisfies
     `gammaOldThreshold D ≤ gammaNewThreshold D` for `0 ≤ D` (with strict inequality for `0 < D`),
     capturing the conservatism comparison on line 457.
   - `lyapunovVNew γ D η ε x = switchedLyapunovV (γ - D - η) η ε x` is continuous on `ℝ × ℝ`,
     equals `\frac{1}{2} \xi^\top(x) \begin{bmatrix} 2(\gamma - D - \eta) & \epsilon(x) \\
     \epsilon(x) & 1 \end{bmatrix} \xi(x)`, and is sandwiched between class `\mathcal{K}_\infty`
     radial comparison functions whenever `D + η < γ` and `0 ≤ ε < Real.sqrt (2 * (γ - D - η))`.
2. **Existence of admissible Lyapunov parameters `(η, ε)` and global monotonicity**
   (`exists_lyapunovVNew_params`, `antitoneOn_lyapunovVNew_of_isModifiedQCSol`, lines 413–454):
   for `0 ≤ D` and `gammaNewThreshold D < γ`, there exist `η > 0` and `ε > 0` making `V`
   decreasing in `quadrantC` (`3/2`-Young estimate) and in `interior quadrantU`
   (`\dot{V} ≤ -η |x₂|`), hence antitone on `[0, ∞)` across `switchingAxes`.
3. **Main Theorem (`main_theorem_uniform_global_asymp_stable`, `\label{eq:gamma_new}`)**:
   for `0 ≤ D` and `gammaNewThreshold D < γ`, the origin of the perturbed closed-loop inclusion
   family `d ↦ modifiedQCInclusion γ d.1` (`‖d‖_∞ ≤ D`) is both uniformly globally asymptotically
   stable (`ODE.IsUniformGlobalAsympStableFrom`) and uniformly globally finite-time attractive
   (`ODE.IsUniformGlobalFiniteTimeAttractiveFrom`) from `t₀ = 0`.
4. **Section 4.3 numerical illustration parameters** (`section4_numerical_gains_admissible`,
   `\label{sec:4:sub:3}`, lines 463–474): for `D = 100`, `γ = 2929` exceeds `gammaNewThreshold 100`,
   the intuitive gain `γ = 1.5 * D = 150` satisfies `100 < 150 < gammaOldThreshold 100`, and
   `d(t) = 100 * Real.sin (20 * Real.pi * t)` is an admissible bounded measurable disturbance.

## Main declarations

- `Papers.«arxiv-2512.05727».gammaNewThreshold`,
  `Papers.«arxiv-2512.05727».gammaOldThreshold_le_gammaNewThreshold`,
  `Papers.«arxiv-2512.05727».gammaOldThreshold_lt_gammaNewThreshold`.
- `Papers.«arxiv-2512.05727».lyapunovVNew`, `Papers.«arxiv-2512.05727».lyapunovVNew_eq_quadForm`,
  `Papers.«arxiv-2512.05727».continuous_lyapunovVNew`,
  `Papers.«arxiv-2512.05727».lyapunovVNew_sandwich_bounds`.
- `Papers.«arxiv-2512.05727».exists_lyapunovVNew_params`,
  `Papers.«arxiv-2512.05727».antitoneOn_lyapunovVNew_of_isModifiedQCSol`.
- `Papers.«arxiv-2512.05727».main_theorem_uniform_global_asymp_stable`,
  `Papers.«arxiv-2512.05727».section4_numerical_gains_admissible`.

## Source correspondence

- `IFACWC26_paperA_v1.tex` (`arXiv:2512.05727v1`):
  - `\label{eq:gamma_new}`, `\label{eq:V_new}` (lines 381–408): `gammaNewThreshold`,
    `lyapunovVNew`, `lyapunovVNew_eq_quadForm`, `continuous_lyapunovVNew`,
    `lyapunovVNew_sandwich_bounds`.
  - `\label{sec:4}` (Section 4.2, lines 413–457): `exists_lyapunovVNew_params`,
    `antitoneOn_lyapunovVNew_of_isModifiedQCSol`, `main_theorem_uniform_global_asymp_stable`,
    `gammaOldThreshold_le_gammaNewThreshold`, `gammaOldThreshold_lt_gammaNewThreshold`.
  - `\label{sec:4:sub:3}` (lines 463–474): `section4_numerical_gains_admissible`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2512_05727

/-! ## 1. New Gain Threshold `\gamma_{new}` and Lyapunov Function `V` -/

section LyapunovVNewDefs

/-- Gain threshold `2 \sqrt{2} D^{3/2} + D + 1/2` from `\label{eq:gamma_new}` (line 385). -/
noncomputable def gammaNewThreshold (D : ℝ) : ℝ :=
  2 * Real.sqrt 2 * D ^ (3 / 2 : ℝ) + D + 1 / 2

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».gammaNewThreshold`. -/
theorem gammaNewThreshold_def (D : ℝ) :
    gammaNewThreshold D = 2 * Real.sqrt 2 * D ^ (3 / 2 : ℝ) + D + 1 / 2 := rfl

/-- `gammaNewThreshold D ≥ 1 / 2` whenever `0 ≤ D`. -/
theorem half_le_gammaNewThreshold {D : ℝ} (hD : 0 ≤ D) : 1 / 2 ≤ gammaNewThreshold D := by
  rw [gammaNewThreshold_def]
  have h1 : 0 ≤ D ^ (3 / 2 : ℝ) := Real.rpow_nonneg hD _
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- Conservatism comparison (`\label{sec:4}`, line 457): `gammaOldThreshold D ≤ gammaNewThreshold D`
for all `0 ≤ D`. -/
theorem gammaOldThreshold_le_gammaNewThreshold {D : ℝ} (hD : 0 ≤ D) :
    gammaOldThreshold D ≤ gammaNewThreshold D := by
  rw [gammaOldThreshold_def, gammaNewThreshold_def]
  have h1 : 0 ≤ D ^ (3 / 2 : ℝ) := Real.rpow_nonneg hD _
  have h2 : (1 : ℝ) ≤ 2 * Real.sqrt 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt one_le_two
    linarith
  nlinarith

/-- Strict conservatism comparison (`\label{sec:4}`, line 457):
`gammaOldThreshold D < gammaNewThreshold D` whenever `0 < D`. -/
theorem gammaOldThreshold_lt_gammaNewThreshold {D : ℝ} (hD : 0 < D) :
    gammaOldThreshold D < gammaNewThreshold D := by
  rw [gammaOldThreshold_def, gammaNewThreshold_def]
  have h1 : 0 < D ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hD _
  have h2 : (1 : ℝ) < 2 * Real.sqrt 2 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  nlinarith

/-- Strict switched homogeneous Lyapunov function `V(x)` from `\label{eq:V_new}` (lines 391–403),
obtained by setting `a = \gamma - D - \eta` in `switchedLyapunovV`. -/
noncomputable def lyapunovVNew (γ D η ε : ℝ) (x : ℝ × ℝ) : ℝ :=
  switchedLyapunovV (γ - D - η) η ε x

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».lyapunovVNew`. -/
theorem lyapunovVNew_def (γ D η ε : ℝ) (x : ℝ × ℝ) :
    lyapunovVNew γ D η ε x = switchedLyapunovV (γ - D - η) η ε x := rfl

/-- `lyapunovVNew γ D η ε` vanishes at the origin. -/
@[simp]
theorem lyapunovVNew_zero (γ D η ε : ℝ) : lyapunovVNew γ D η ε 0 = 0 :=
  switchedLyapunovV_zero (γ - D - η) η ε

/-- Matrix quadratic-form identity `\frac{1}{2} \xi^\top(x) \begin{bmatrix} 2(\gamma - D - \eta) &
\epsilon(x) \\ \epsilon(x) & 1 \end{bmatrix} \xi(x)` (`\label{eq:V_new}`, lines 392–395). -/
theorem lyapunovVNew_eq_quadForm (γ D η ε : ℝ) (x : ℝ × ℝ) :
    let epsX := if x.1 * x.2 < 0 then ε else 0
    lyapunovVNew γ D η ε x =
      (1 / 2 : ℝ) * (xiVec x).1 * (2 * (γ - D - η) * (xiVec x).1 + epsX * (xiVec x).2) +
        (1 / 2 : ℝ) * (xiVec x).2 * (epsX * (xiVec x).1 + 1 * (xiVec x).2) :=
  switchedLyapunovV_eq_quadForm (γ - D - η) η ε x

/-- Continuity of `lyapunovVNew γ D η ε` on `ℝ × ℝ` (`\label{sec:4}`, lines 405–408). -/
theorem continuous_lyapunovVNew (γ D η ε : ℝ) : Continuous (lyapunovVNew γ D η ε) :=
  continuous_switchedLyapunovV (γ - D - η) η ε

/-- Radial `\mathcal{K}_\infty` sandwich bounds and positive definiteness for `lyapunovVNew`
(`\label{eq:V_new}`, line 404): whenever `D + η < γ`, `0 ≤ ε`, and
`ε < Real.sqrt (2 * (γ - D - η))`, there exist `α₁, α₂` of class `\mathcal{K}_\infty` such that
`α₁ ‖x‖ ≤ lyapunovVNew γ D η ε x ≤ α₂ ‖x‖` for all `x` and `0 < lyapunovVNew γ D η ε x` for
all `x ≠ 0`. -/
theorem lyapunovVNew_sandwich_bounds {γ D η ε : ℝ} (hγ : D + η < γ) (hε0 : 0 ≤ ε)
    (hε : ε < Real.sqrt (2 * (γ - D - η))) :
    ∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
      (∀ x : ℝ × ℝ, α₁ ‖x‖ ≤ lyapunovVNew γ D η ε x ∧
        lyapunovVNew γ D η ε x ≤ α₂ ‖x‖) ∧
      (∀ x : ℝ × ℝ, x ≠ 0 → 0 < lyapunovVNew γ D η ε x) :=
  switchedLyapunovV_sandwich_bounds (by linarith : 0 < γ - D - η) hε0 hε

end LyapunovVNewDefs

/-! ## 2. Parameter Selection, Monotonicity, and Main Stability Theorem -/

section MainTheorem

/-- **Existence of admissible Lyapunov parameters `(η, ε)`** (`\label{sec:4}`, lines 427–439):
for `0 ≤ D` and `gammaNewThreshold D < γ`, there exist `η > 0` and `ε > 0` satisfying
`η < 5 / 18`, `D + η < γ`, `ε < 2 / 3`, `ε < Real.sqrt (2 * (γ - D - η))`, and
`(2 / (3 * ε)) * ((2 * D + η) ^ (3 / 2 : ℝ)) ≤ γ - 1 / 2 - D`. -/
theorem exists_lyapunovVNew_params {D : ℝ} (hD : 0 ≤ D) {γ : ℝ}
    (hγ : gammaNewThreshold D < γ) :
    ∃ η ε : ℝ, 0 < η ∧ η < 5 / 18 ∧ D + η < γ ∧
      0 < ε ∧ ε < 2 / 3 ∧ ε < Real.sqrt (2 * (γ - D - η)) ∧
      (2 / (3 * ε)) * ((2 * D + η) ^ (3 / 2 : ℝ)) ≤ γ - 1 / 2 - D := by
  have hD_rpow : 0 ≤ D ^ (3 / 2 : ℝ) := Real.rpow_nonneg hD _
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hG_pos : 0 < γ - 1 / 2 - D := by
    rw [gammaNewThreshold_def] at hγ
    nlinarith
  let Δ : ℝ := γ - gammaNewThreshold D
  have hΔ_pos : 0 < Δ := sub_pos.mpr hγ
  have hcont : Continuous (fun s : ℝ ↦ (2 * D + s) ^ (3 / 2 : ℝ)) :=
    (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num)
  have hval0 : (2 * D + (0 : ℝ)) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 * D ^ (3 / 2 : ℝ) := by
    rw [add_zero, Real.mul_rpow zero_le_two hD, ODE.rpow_three_halves_eq_mul_sqrt zero_le_two]
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (hcont.tendsto 0) (Δ / 2) (half_pos hΔ_pos))
  let η : ℝ := min (1 / 6) (δ / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hδ)
  have hη_lt : η < 5 / 18 :=
    (min_le_left _ _).trans_lt (by norm_num : (1 / 6 : ℝ) < 5 / 18)
  have hDη_lt : D + η < γ := by linarith
  have hrpow_lt : (2 * D + η) ^ (3 / 2 : ℝ) < γ - 1 / 2 - D := by
    have hdist : dist η 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have h1 := hsub hdist
    rw [Real.dist_eq, hval0, abs_lt] at h1
    dsimp only [Δ] at h1
    rw [gammaNewThreshold_def] at h1
    linarith [h1.2]
  have hrpow_nn : 0 ≤ (2 * D + η) ^ (3 / 2 : ℝ) :=
    Real.rpow_nonneg (by linarith) _
  let r₀ : ℝ := (2 / 3 : ℝ) * ((2 * D + η) ^ (3 / 2 : ℝ)) / (γ - 1 / 2 - D)
  have hr₀_nn : 0 ≤ r₀ := div_nonneg (mul_nonneg (by norm_num) hrpow_nn) hG_pos.le
  have hr₀_lt : r₀ < 2 / 3 := by
    dsimp only [r₀]
    rw [div_lt_iff₀ hG_pos]
    nlinarith
  let ε : ℝ := (r₀ + 2 / 3) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_lt_two_thirds : ε < 2 / 3 := by dsimp only [ε]; linarith
  have hε_lt_sqrt : ε < Real.sqrt (2 * (γ - D - η)) := by
    have h1 : (2 / 3 : ℝ) < Real.sqrt (2 * (γ - D - η)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith
  have hcoeff : (2 / (3 * ε)) * ((2 * D + η) ^ (3 / 2 : ℝ)) ≤ γ - 1 / 2 - D := by
    have hmul : (2 / 3 : ℝ) * ((2 * D + η) ^ (3 / 2 : ℝ)) ≤ ε * (γ - 1 / 2 - D) :=
      ((div_lt_iff₀ hG_pos).mp (show r₀ < ε by dsimp only [ε]; linarith)).le
    rw [show (2 / (3 * ε)) * ((2 * D + η) ^ (3 / 2 : ℝ)) =
      ((2 / 3 : ℝ) * ((2 * D + η) ^ (3 / 2 : ℝ))) / ε by ring, div_le_iff₀ hε_pos]
    exact hmul.trans_eq (mul_comm _ _)
  exact ⟨η, ε, hη_pos, hη_lt, hDη_lt, hε_pos, hε_lt_two_thirds, hε_lt_sqrt, hcoeff⟩

/-- **Global nonincrease of `lyapunovVNew γ D η ε` along Filippov solutions** (`\label{sec:4}`,
lines 413–454): for admissible `(η, ε)` and any `IsBoundedMeasurableDisturbance D d` and
`IsModifiedQCSol γ d x`, the composite `t ↦ lyapunovVNew γ D η ε (x t)` is antitone on
`Set.Ici 0`. -/
theorem antitoneOn_lyapunovVNew_of_isModifiedQCSol {γ D η ε : ℝ} (hD : 0 ≤ D)
    (hη_pos : 0 < η) (hγ : D + η < γ) (hε_pos : 0 < ε) (hε_tt : ε < 2 / 3)
    (hε_sq : ε < Real.sqrt (2 * (γ - D - η)))
    (hcoeff : (2 / (3 * ε)) * ((2 * D + η) ^ (3 / 2 : ℝ)) ≤ γ - 1 / 2 - D)
    {d : ℝ → ℝ} (hd : IsBoundedMeasurableDisturbance D d) {x : ℝ → ℝ × ℝ}
    (hx : IsModifiedQCSol γ d x) :
    AntitoneOn (fun t ↦ lyapunovVNew γ D η ε (x t)) (Set.Ici 0) := by
  have ha_pos : 0 < γ - D - η := by linarith
  have hγ_D : D < γ := by linarith
  refine antitoneOn_switchedLyapunovV_of_ae_deriv_nonpos hγ_D ha_pos hε_pos.le hε_sq hd hx ?_
  intro T hT
  filter_upwards [hx.ae_hasDerivAt_mem hT.le, hd.ae_abs_le_Icc (T := T),
    ae_restrict_mem measurableSet_Icc] with t ⟨hdt, hmem⟩ hd_le _ hne_axes
  have hx1_ne : (x t).1 ≠ 0 := left_ne_zero_of_mul hne_axes
  rw [modifiedQCInclusion_of_fst_ne_zero (γ := γ) (d := d) (t := t) hx1_ne,
    Set.mem_singleton_iff] at hmem
  have hdt' : HasDerivAt x ((x t).2, controlLaw γ (x t) + d t) t := hmem ▸ hdt
  rcases lt_or_gt_of_ne hne_axes with hC | hU
  · have hdC := (hasDerivAt_switchedLyapunovV_le_on_C (a := γ - D - η) (η := η)
      hD (by linarith) hε_pos (mem_quadrantC_iff.mpr hC) hd_le hdt').2
    have hsimp : γ - (γ - D - η) + D = 2 * D + η := by ring
    rw [hsimp] at hdC
    have hrad_nn : 0 ≤ Real.sqrt |(x t).1| := Real.sqrt_nonneg _
    have hcub_nn : 0 ≤ |(x t).2| ^ 3 / |(x t).1| := by positivity
    have ht1 : -(γ - 1 / 2 - D - (2 / (3 * ε)) * ((2 * D + η) ^ (3 / 2 : ℝ))) * ε *
        Real.sqrt |(x t).1| ≤ 0 := by
      have : 0 ≤ (γ - 1 / 2 - D - (2 / (3 * ε)) * ((2 * D + η) ^ (3 / 2 : ℝ))) * ε *
          Real.sqrt |(x t).1| :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hcoeff) hε_pos.le) hrad_nn
      linarith
    have ht2 : -((2 / 3 - ε) * (|(x t).2| ^ 3 / |(x t).1|)) ≤ 0 := by
      have : 0 ≤ (2 / 3 - ε) * (|(x t).2| ^ 3 / |(x t).1|) :=
        mul_nonneg (sub_nonneg.mpr hε_tt.le) hcub_nn
      linarith
    linarith
  · have hdU :=
      (hasDerivAt_switchedLyapunovV_le_on_interior_U (η := η) (ε := ε) hU hd_le hdt').2
    have : 0 ≤ η * |(x t).2| := mul_nonneg hη_pos.le (abs_nonneg _)
    linarith

/-- **Main Theorem (`\label{eq:gamma_new}`, Theorem 1, lines 381–387)**: for every disturbance
bound `D ≥ 0` and every gain `γ > 2 \sqrt{2} D^{3/2} + D + 1/2`, the origin of the perturbed
closed-loop differential inclusion family `d ↦ modifiedQCInclusion γ d.1` (`‖d‖_∞ ≤ D`) is both:
1. **Uniformly globally asymptotically stable** (`ODE.IsUniformGlobalAsympStableFrom`) from
   `t₀ = 0`, established via the strict switched homogeneous Lyapunov function `lyapunovVNew`;
2. **Uniformly globally finite-time attractive** (`ODE.IsUniformGlobalFiniteTimeAttractiveFrom`)
   from `t₀ = 0`. -/
theorem main_theorem_uniform_global_asymp_stable {γ D : ℝ} (hD : 0 ≤ D)
    (hγ : gammaNewThreshold D < γ) :
    ODE.IsUniformGlobalAsympStableFrom
        (fun d : {d : ℝ → ℝ // IsBoundedMeasurableDisturbance D d} ↦
          modifiedQCInclusion γ d.1) 0 ∧
      ODE.IsUniformGlobalFiniteTimeAttractiveFrom
        (fun d : {d : ℝ → ℝ // IsBoundedMeasurableDisturbance D d} ↦
          modifiedQCInclusion γ d.1) 0 := by
  have hγ_old : gammaOldThreshold D < γ :=
    (gammaOldThreshold_le_gammaNewThreshold hD).trans_lt hγ
  have hft : ODE.IsUniformGlobalFiniteTimeAttractiveFrom
      (fun d : {d : ℝ → ℝ // IsBoundedMeasurableDisturbance D d} ↦ modifiedQCInclusion γ d.1) 0 :=
    perturbed_uniform_global_finite_time_attractive hD hγ_old
  obtain ⟨η, ε, hη_pos, _, hDη_lt, hε_pos, hε_tt, hε_sq, hcoeff⟩ :=
    exists_lyapunovVNew_params hD hγ
  obtain ⟨α₁, α₂, hα₁, hα₂, hsand, _⟩ :=
    lyapunovVNew_sandwich_bounds hDη_lt hε_pos.le hε_sq
  have hanti : ∀ d : {d : ℝ → ℝ // IsBoundedMeasurableDisturbance D d}, ∀ x : ℝ → ℝ × ℝ,
      ODE.IsNonautDiffInclusionSolFrom (modifiedQCInclusion γ d.1) 0 x →
      AntitoneOn (lyapunovVNew γ D η ε ∘ x) (Set.Ici 0) :=
    fun d x hx ↦ antitoneOn_lyapunovVNew_of_isModifiedQCSol hD hη_pos hDη_lt
      hε_pos hε_tt hε_sq hcoeff d.2 hx
  refine ⟨⟨ODE.isUniformLyapunovStableFrom_of_lyapunov hα₁ hα₂ hsand hanti,
    ODE.isUniformGlobalBoundedFrom_of_lyapunov hα₁ hα₂ hsand hanti,
    hft.isUniformGlobalAttractiveFrom⟩, hft⟩

end MainTheorem

/-! ## 3. Section 4.3 Numerical Illustration Gain & Disturbance Admissibility -/

section Section4Numerical

/-- **Section 4.3 numerical illustration admissibility** (`\label{sec:4:sub:3}`, lines 463–474):
for `D = 100`:
1. The conservative gain `γ_cons = 2929` satisfies `gammaNewThreshold 100 < 2929`
   (`2 \sqrt{2} \cdot 100^{1.5} + 100 + 0.5 \approx 2928.93 < 2929`), so
   `main_theorem_uniform_global_asymp_stable` applies unconditionally.
2. The intuitive gain `γ_int = 1.5 * D = 150` satisfies `D < γ_int` and
   `γ_int < gammaOldThreshold 100` (`1100.5`).
3. The 10 Hz sinusoidal disturbance `d(t) = 100 * Real.sin (20 * Real.pi * t)` is a valid
   `IsBoundedMeasurableDisturbance 100 d`. -/
theorem section4_numerical_gains_admissible :
    let D : ℝ := 100
    let γ_cons : ℝ := 2929
    let γ_int : ℝ := 150
    let d : ℝ → ℝ := fun t ↦ 100 * Real.sin (20 * Real.pi * t)
    gammaNewThreshold D < γ_cons ∧
      D < γ_int ∧ γ_int < gammaOldThreshold D ∧
      IsBoundedMeasurableDisturbance D d := by
  intro D γ_cons γ_int d
  have h100_rpow : (100 : ℝ) ^ (3 / 2 : ℝ) = 1000 := by
    rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  have hsq2_lt : Real.sqrt 2 < 141425 / 100000 := by
    rw [show (141425 / 100000 : ℝ) = Real.sqrt ((141425 / 100000 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcons : gammaNewThreshold D < γ_cons := by
    rw [gammaNewThreshold_def]
    dsimp only [D, γ_cons]
    rw [h100_rpow]
    linarith
  have hold : γ_int < gammaOldThreshold D := by
    rw [gammaOldThreshold_def]
    dsimp only [D, γ_int]
    rw [h100_rpow]
    norm_num
  have hd : IsBoundedMeasurableDisturbance D d := by
    rw [isBoundedMeasurableDisturbance_iff]
    refine ⟨?_, Eventually.of_forall fun t ↦ ?_⟩
    · dsimp only [d]
      fun_prop
    · dsimp only [D, d]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
      have hsin : |Real.sin (20 * Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
      linarith
  exact ⟨hcons, by norm_num [D, γ_int], hold, hd⟩

end Section4Numerical

end Papers.arxiv_2512_05727

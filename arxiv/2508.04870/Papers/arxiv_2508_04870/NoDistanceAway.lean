module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Jawhar, Evangelos Kranakis, "Linear
   Search for Capturing an Oblivious Mobile Target in the Sender/Receiver Model",
   arXiv:2508.04870, https://arxiv.org/abs/2508.04870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2508_04870.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The NoDistance Away Model (Section 2.2, Algorithm 4 & Theorem 4)

Formalization of Algorithm 4 (`NoDistanceAway S/R`, `main.tex:400-415`) and Theorem 4
(`\label{theorem1}`, `main.tex:417-468`) from Khaled Jawhar and Evangelos Kranakis,
*Linear Search for Capturing an Oblivious Mobile Target in the Sender/Receiver Model*
(`arXiv:2508.04870`).

## Main definitions

- `noDistanceAwayOptimalSpeed`: optimal sender speed `u = (v - 1) + √(v² - 2v + 2) ∈ (v, 1)`.
- `noDistanceAwayCR`: closed-form competitive ratio `(√(v² - 2v + 2) + 1) / (√(v² - 2v + 2) - 1)`.
- `noDistanceAwayTrajS`, `noDistanceAwayTrajR`: explicit `1`-Lipschitz S/R trajectories of
  Algorithm 4 parameterized by sender speed `u ∈ (v, 1)`.
- `noDistanceAwayCaptureTime`: exact capture time in both target-side cases.

## Main results

- `noDistanceAway_captures`: Algorithm 4 captures every away target (`0 ≤ v < 1`, `d > 0`)
  with valid `1`-Lipschitz trajectories respecting S/R communication asymmetry.
- `noDistanceAway_competitiveRatio`: Theorem 4 (`\label{theorem1}`, `main.tex:417-424`):
  with optimal speed `u = (v - 1) + √(v² - 2v + 2)`, Algorithm 4 achieves exact competitive ratio
  `(√(v² - 2v + 2) + 1) / (√(v² - 2v + 2) - 1)` on both sides.
- `noDistanceAwayOptimalSpeed_minimizes`: `noDistanceAwayOptimalSpeed v` uniquely minimizes the
  worst-case competitive ratio `max crS crR` over all `u ∈ (v, 1)`.
- `noDistanceAwayCR_zero`: at `v = 0`, the ratio equals `3 + 2√2` (Czyzowicz et al. 2021).
-/

namespace Papers.arxiv_2508_04870

public section

/-- Optimal sender speed `u = (v - 1) + √(v² - 2v + 2)` in Algorithm 4 (`main.tex:462`). -/
@[expose] noncomputable def noDistanceAwayOptimalSpeed (v : ℝ) : ℝ :=
  (v - 1) + Real.sqrt (v ^ 2 - 2 * v + 2)

/-- Closed-form competitive ratio `(√(v² - 2v + 2) + 1) / (√(v² - 2v + 2) - 1)`
from Theorem 4 (`\label{theorem1}`, `main.tex:422`). -/
@[expose] noncomputable def noDistanceAwayCR (v : ℝ) : ℝ :=
  (Real.sqrt (v ^ 2 - 2 * v + 2) + 1) / (Real.sqrt (v ^ 2 - 2 * v + 2) - 1)

/-- Competitive ratio in Case 1 (`S` finds target first) of Algorithm 4 (`main.tex:434`). -/
@[expose] noncomputable def noDistanceAwayCRS (v u : ℝ) : ℝ := (2 - v + u) / (u - v)

/-- Competitive ratio in Case 2 (`R` finds target first) of Algorithm 4 (`main.tex:455`). -/
@[expose] noncomputable def noDistanceAwayCRR (v u : ℝ) : ℝ :=
  (3 - v + u + v * u) / ((1 - v) * (1 - u))

private theorem rad_away_gt_one {v : ℝ} (hv : v < 1) : 1 < v ^ 2 - 2 * v + 2 := by
  nlinarith

private theorem sqrt_rad_away_gt_one {v : ℝ} (hv : v < 1) :
    1 < Real.sqrt (v ^ 2 - 2 * v + 2) := by
  have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
  rw [h1]
  exact Real.sqrt_lt_sqrt zero_le_one (rad_away_gt_one hv)

/-- For `v < 1`, the optimal sender speed satisfies `v < u`. -/
theorem noDistanceAwayOptimalSpeed_gt {v : ℝ} (hv : v < 1) :
    v < noDistanceAwayOptimalSpeed v := by
  have h := sqrt_rad_away_gt_one hv
  unfold noDistanceAwayOptimalSpeed
  linarith

/-- For `v < 1`, the optimal sender speed satisfies `u < 1`. -/
theorem noDistanceAwayOptimalSpeed_lt_one {v : ℝ} (hv : v < 1) :
    noDistanceAwayOptimalSpeed v < 1 := by
  unfold noDistanceAwayOptimalSpeed
  have hsq : v ^ 2 - 2 * v + 2 < (2 - v) ^ 2 := by nlinarith
  have h2v : 0 ≤ 2 - v := by linarith
  have hsqrt : Real.sqrt (v ^ 2 - 2 * v + 2) < 2 - v := by
    rw [← Real.sqrt_sq h2v]
    exact Real.sqrt_lt_sqrt (by linarith [rad_away_gt_one hv]) hsq
  linarith

/-- For `0 ≤ v < 1`, `noDistanceAwayOptimalSpeed v` lies in `(0, 1)`. -/
theorem noDistanceAwayOptimalSpeed_pos {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    0 < noDistanceAwayOptimalSpeed v :=
  lt_of_le_of_lt hv0 (noDistanceAwayOptimalSpeed_gt hv1)

/-- Sender trajectory of Algorithm 4 (`NoDistanceAway S/R`, `main.tex:400-415`) with sender
speed `u ∈ (v, 1)`. On a right target, `S` receives no wireless message and continues left
at speed `u` until `R` catches up F2F at `t₂ = 2 d / ((1 - v)(1 - u))`. -/
noncomputable def noDistanceAwayTrajS (I : AwayInstance) (u : ℝ)
    (huv : I.speed < u) (hu1 : u < 1) : RobotTrajectory :=
  have hu0 : 0 ≤ u := le_trans I.speed_nonneg huv.le
  have hvu : |(-u)| ≤ 1 := by rw [abs_neg, abs_of_nonneg hu0]; exact hu1.le
  have hvv : |(-I.speed)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg I.speed_nonneg]; exact I.speed_lt_one.le
  match I.dir with
  | .left =>
    let t₁ : ℝ := I.dist / (u - I.speed)
    let f : ℝ → ℝ := fun t ↦ if t ≤ t₁ then (-u) * t + 0 else (-I.speed) * t + (-I.dist)
    have ht₁ : 0 ≤ t₁ := div_nonneg I.dist_pos.le (sub_pos.mpr huv).le
    have hmatch : (-u) * t₁ + 0 = (-I.speed) * t₁ + (-I.dist) := by
      have hne : u - I.speed ≠ 0 := sub_ne_zero.mpr huv.ne'
      simp only [t₁]
      field_simp [hne]
      ring
    { pos := f
      lip := lipschitzWith_one_ite_le _ _ t₁
        (lipschitzWith_one_affine (-u) 0 hvu)
        (lipschitzWith_one_affine (-I.speed) (-I.dist) hvv) hmatch
      start_zero := by simp [f, ht₁] }
  | .right =>
    let t₂ : ℝ := 2 * I.dist / ((1 - I.speed) * (1 - u))
    let f : ℝ → ℝ := fun t ↦ if t ≤ t₂ then (-u) * t + 0 else 1 * t + (-(1 + u) * t₂)
    have hden : 0 < (1 - I.speed) * (1 - u) :=
      mul_pos (sub_pos.mpr I.speed_lt_one) (sub_pos.mpr hu1)
    have ht₂ : 0 ≤ t₂ := div_nonneg (by linarith [I.dist_pos]) hden.le
    have hmatch : (-u) * t₂ + 0 = 1 * t₂ + (-(1 + u) * t₂) := by ring
    { pos := f
      lip := lipschitzWith_one_ite_le _ _ t₂
        (lipschitzWith_one_affine (-u) 0 hvu)
        (lipschitzWith_one_affine 1 (-(1 + u) * t₂) (by norm_num)) hmatch
      start_zero := by simp [f, ht₂] }

/-- Receiver trajectory of Algorithm 4 (`NoDistanceAway S/R`, `main.tex:400-415`) with sender
speed `u ∈ (v, 1)`. -/
noncomputable def noDistanceAwayTrajR (I : AwayInstance) (u : ℝ)
    (huv : I.speed < u) (hu1 : u < 1) : RobotTrajectory :=
  match I.dir with
  | .left =>
    let t₁ : ℝ := I.dist / (u - I.speed)
    let f : ℝ → ℝ := fun t ↦ if t ≤ t₁ then 1 * t + 0 else (-1) * t + (2 * t₁)
    have ht₁ : 0 ≤ t₁ := div_nonneg I.dist_pos.le (sub_pos.mpr huv).le
    have hmatch : 1 * t₁ + 0 = (-1) * t₁ + (2 * t₁) := by ring
    { pos := f
      lip := lipschitzWith_one_ite_le _ _ t₁
        (lipschitzWith_one_affine 1 0 (by norm_num))
        (lipschitzWith_one_affine (-1) (2 * t₁) (by norm_num)) hmatch
      start_zero := by simp [f, ht₁] }
  | .right =>
    let t₁ : ℝ := I.dist / (1 - I.speed)
    let t₂ : ℝ := 2 * I.dist / ((1 - I.speed) * (1 - u))
    let g : ℝ → ℝ := fun t ↦ if t ≤ t₂ then (-1) * t + (2 * t₁) else 1 * t + (-(1 + u) * t₂)
    let f : ℝ → ℝ := fun t ↦ if t ≤ t₁ then 1 * t + 0 else g t
    have ht₁ : 0 ≤ t₁ := div_nonneg I.dist_pos.le (sub_pos.mpr I.speed_lt_one).le
    have ht₁₂ : t₁ ≤ t₂ := by
      have h1v : 0 < 1 - I.speed := sub_pos.mpr I.speed_lt_one
      have h1u : 0 < 1 - u := sub_pos.mpr hu1
      have hu0 : 0 ≤ u := le_trans I.speed_nonneg huv.le
      simp only [t₁, t₂]
      rw [div_le_div_iff₀ h1v (mul_pos h1v h1u)]
      have hdv : 0 < I.dist * (1 - I.speed) := mul_pos I.dist_pos h1v
      nlinarith
    have hmatch₂ : (-1) * t₂ + (2 * t₁) = 1 * t₂ + (-(1 + u) * t₂) := by
      have h1v : 1 - I.speed ≠ 0 := (sub_pos.mpr I.speed_lt_one).ne'
      have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
      simp only [t₁, t₂]
      field_simp [h1v, h1u]
      ring
    have hlip_g : LipschitzWith 1 g :=
      lipschitzWith_one_ite_le _ _ t₂
        (lipschitzWith_one_affine (-1) (2 * t₁) (by norm_num))
        (lipschitzWith_one_affine 1 (-(1 + u) * t₂) (by norm_num)) hmatch₂
    have hmatch₁ : 1 * t₁ + 0 = g t₁ := by
      simp only [g, ht₁₂, ↓reduceIte]
      ring
    { pos := f
      lip := lipschitzWith_one_ite_le _ _ t₁
        (lipschitzWith_one_affine 1 0 (by norm_num)) hlip_g hmatch₁
      start_zero := by simp [f, ht₁] }

/-- Exact capture time of Algorithm 4 (`NoDistanceAway S/R`, `main.tex:428-456`). -/
@[expose] noncomputable def noDistanceAwayCaptureTime (I : AwayInstance) (u : ℝ) : ℝ :=
  match I.dir with
  | .left => I.dist * (2 - I.speed + u) / ((1 - I.speed) * (u - I.speed))
  | .right => I.dist * (3 - I.speed + u + I.speed * u) / ((1 - I.speed) ^ 2 * (1 - u))

private theorem noDistanceAwayTrajS_pos_left (I : AwayInstance) {u : ℝ}
    (huv : I.speed < u) (hu1 : u < 1) (hdir : I.dir = .left) (t : ℝ) :
    (noDistanceAwayTrajS I u huv hu1).pos t =
      if t ≤ I.dist / (u - I.speed) then (-u) * t + 0 else (-I.speed) * t + (-I.dist) := by
  unfold noDistanceAwayTrajS
  rw [hdir]

private theorem noDistanceAwayTrajS_pos_right (I : AwayInstance) {u : ℝ}
    (huv : I.speed < u) (hu1 : u < 1) (hdir : I.dir = .right) (t : ℝ) :
    (noDistanceAwayTrajS I u huv hu1).pos t =
      if t ≤ 2 * I.dist / ((1 - I.speed) * (1 - u)) then (-u) * t + 0
      else 1 * t + (-(1 + u) * (2 * I.dist / ((1 - I.speed) * (1 - u)))) := by
  unfold noDistanceAwayTrajS
  rw [hdir]

private theorem noDistanceAwayTrajR_pos_left (I : AwayInstance) {u : ℝ}
    (huv : I.speed < u) (hu1 : u < 1) (hdir : I.dir = .left) (t : ℝ) :
    (noDistanceAwayTrajR I u huv hu1).pos t =
      if t ≤ I.dist / (u - I.speed) then 1 * t + 0
      else (-1) * t + 2 * (I.dist / (u - I.speed)) := by
  unfold noDistanceAwayTrajR
  rw [hdir]

private theorem noDistanceAwayTrajR_pos_right (I : AwayInstance) {u : ℝ}
    (huv : I.speed < u) (hu1 : u < 1) (hdir : I.dir = .right) (t : ℝ) :
    (noDistanceAwayTrajR I u huv hu1).pos t =
      if t ≤ I.dist / (1 - I.speed) then 1 * t + 0
      else if t ≤ 2 * I.dist / ((1 - I.speed) * (1 - u))
        then (-1) * t + 2 * (I.dist / (1 - I.speed))
      else 1 * t + (-(1 + u) * (2 * I.dist / ((1 - I.speed) * (1 - u)))) := by
  unfold noDistanceAwayTrajR
  rw [hdir]

/-- Algorithm 4 captures every away target (`0 ≤ v < 1`, `d > 0`) at
`noDistanceAwayCaptureTime I u` for any `u ∈ (v, 1)`. -/
theorem noDistanceAway_captures (I : AwayInstance) {u : ℝ}
    (huv : I.speed < u) (hu1 : u < 1) :
    CapturesAt (noDistanceAwayTrajS I u huv hu1) (noDistanceAwayTrajR I u huv hu1)
      (targetPosAway I) (noDistanceAwayCaptureTime I u) := by
  have h1v : 0 < 1 - I.speed := sub_pos.mpr I.speed_lt_one
  have huv_pos : 0 < u - I.speed := sub_pos.mpr huv
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hd : 0 < I.dist := I.dist_pos
  have hv0 : 0 ≤ I.speed := I.speed_nonneg
  have hu0 : 0 ≤ u := le_trans hv0 huv.le
  cases hdir : I.dir with
  | left =>
    have hT_gt : I.dist / (u - I.speed) < noDistanceAwayCaptureTime I u := by
      simp only [noDistanceAwayCaptureTime, hdir]
      rw [div_lt_div_iff₀ huv_pos (mul_pos h1v huv_pos)]
      have hduv : 0 < I.dist * (u - I.speed) := mul_pos hd huv_pos
      nlinarith
    have hT_nonneg : 0 ≤ noDistanceAwayCaptureTime I u :=
      le_trans (div_nonneg hd.le huv_pos.le) hT_gt.le
    refine ⟨hT_nonneg, ?_, ?_⟩
    · rw [noDistanceAwayTrajS_pos_left I huv hu1 hdir, targetPosAway_left I hdir]
      simp only [not_le.mpr hT_gt, ↓reduceIte]
      ring
    · rw [noDistanceAwayTrajR_pos_left I huv hu1 hdir, targetPosAway_left I hdir]
      simp only [not_le.mpr hT_gt, ↓reduceIte]
      simp only [noDistanceAwayCaptureTime, hdir]
      field_simp [h1v.ne', huv_pos.ne']
      ring
  | right =>
    have ht₂_lt : 2 * I.dist / ((1 - I.speed) * (1 - u)) < noDistanceAwayCaptureTime I u := by
      simp only [noDistanceAwayCaptureTime, hdir]
      rw [div_lt_div_iff₀ (mul_pos h1v h1u) (mul_pos (pow_pos h1v 2) h1u)]
      have hnum : 0 < I.dist * (1 + u) * (1 + I.speed) * (1 - I.speed) * (1 - u) := by
        positivity
      nlinarith
    have ht₁_lt_t₂ : I.dist / (1 - I.speed) < 2 * I.dist / ((1 - I.speed) * (1 - u)) := by
      rw [div_lt_div_iff₀ h1v (mul_pos h1v h1u)]
      have hdv : 0 < I.dist * (1 - I.speed) := mul_pos hd h1v
      nlinarith
    have ht₁_lt : I.dist / (1 - I.speed) < noDistanceAwayCaptureTime I u :=
      lt_trans ht₁_lt_t₂ ht₂_lt
    have hT_nonneg : 0 ≤ noDistanceAwayCaptureTime I u :=
      le_trans (div_nonneg hd.le h1v.le) ht₁_lt.le
    refine ⟨hT_nonneg, ?_, ?_⟩
    · rw [noDistanceAwayTrajS_pos_right I huv hu1 hdir, targetPosAway_right I hdir]
      simp only [not_le.mpr ht₂_lt, ↓reduceIte]
      simp only [noDistanceAwayCaptureTime, hdir]
      field_simp [h1v.ne', h1u.ne']
      ring
    · rw [noDistanceAwayTrajR_pos_right I huv hu1 hdir, targetPosAway_right I hdir]
      simp only [not_le.mpr ht₁_lt, not_le.mpr ht₂_lt, ↓reduceIte]
      simp only [noDistanceAwayCaptureTime, hdir]
      field_simp [h1v.ne', h1u.ne']
      ring

/-- Exact competitive ratio of Algorithm 4 as a function of `u ∈ (v, 1)` on each side
(Equations `(7)` and `(10)` of `main.tex:434,455`). -/
theorem noDistanceAway_competitiveRatio_of_speed (I : AwayInstance) {u : ℝ}
    (huv : I.speed < u) (hu1 : u < 1) :
    competitiveRatio (noDistanceAwayCaptureTime I u) (tOptAway I) =
      match I.dir with
      | .left => noDistanceAwayCRS I.speed u
      | .right => noDistanceAwayCRR I.speed u := by
  have h1v : 1 - I.speed ≠ 0 := (sub_pos.mpr I.speed_lt_one).ne'
  have huv_ne : u - I.speed ≠ 0 := (sub_pos.mpr huv).ne'
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
  have hd : I.dist ≠ 0 := I.dist_pos.ne'
  cases hdir : I.dir with
  | left =>
    rw [competitiveRatio_away_eq]
    simp only [noDistanceAwayCaptureTime, noDistanceAwayCRS, hdir]
    field_simp [h1v, huv_ne, hd]
  | right =>
    rw [competitiveRatio_away_eq]
    simp only [noDistanceAwayCaptureTime, noDistanceAwayCRR, hdir]
    field_simp [h1v, h1u, hd]

/-- At the optimal speed `u = (v - 1) + √(v² - 2v + 2)`, Case 1 equals `noDistanceAwayCR v`. -/
theorem noDistanceAwayCRS_opt (v : ℝ) :
    noDistanceAwayCRS v (noDistanceAwayOptimalSpeed v) = noDistanceAwayCR v := by
  simp only [noDistanceAwayCRS, noDistanceAwayOptimalSpeed, noDistanceAwayCR]
  congr 1 <;> ring

/-- At the optimal speed `u = (v - 1) + √(v² - 2v + 2)`, Case 2 equals `noDistanceAwayCR v`. -/
theorem noDistanceAwayCRR_opt {v : ℝ} (hv : v < 1) :
    noDistanceAwayCRR v (noDistanceAwayOptimalSpeed v) = noDistanceAwayCR v := by
  set r := Real.sqrt (v ^ 2 - 2 * v + 2)
  have hr1 : 1 < r := sqrt_rad_away_gt_one hv
  have hr2 : r ^ 2 = v ^ 2 - 2 * v + 2 :=
    Real.sq_sqrt (by linarith [rad_away_gt_one hv])
  have h1v : 1 - v ≠ 0 := (sub_pos.mpr hv).ne'
  have h1u : 1 - noDistanceAwayOptimalSpeed v ≠ 0 :=
    (sub_pos.mpr (noDistanceAwayOptimalSpeed_lt_one hv)).ne'
  have hrsub : r - 1 ≠ 0 := (sub_pos.mpr hr1).ne'
  simp only [noDistanceAwayCRR, noDistanceAwayCR]
  rw [div_eq_div_iff (mul_ne_zero h1v h1u) hrsub]
  simp only [noDistanceAwayOptimalSpeed]
  have hcalc :
      (3 - v + (v - 1 + r) + v * (v - 1 + r)) * (r - 1) -
      (r + 1) * ((1 - v) * (1 - (v - 1 + r))) =
      2 * (r ^ 2 - (v ^ 2 - 2 * v + 2)) := by ring
  linarith

/-- **Theorem 4 (`\label{theorem1}`, `main.tex:417-424`)**: For every away target (`0 ≤ v < 1`,
`d > 0`, arbitrary side), Algorithm 4 (`NoDistanceAway S/R`) with optimal sender speed
`u = (v - 1) + √(v² - 2v + 2)` achieves exact competitive ratio
`(√(v² - 2v + 2) + 1) / (√(v² - 2v + 2) - 1)`. -/
theorem noDistanceAway_competitiveRatio (I : AwayInstance) :
    competitiveRatio
      (noDistanceAwayCaptureTime I (noDistanceAwayOptimalSpeed I.speed)) (tOptAway I) =
    noDistanceAwayCR I.speed := by
  have huv := noDistanceAwayOptimalSpeed_gt I.speed_lt_one
  have hu1 := noDistanceAwayOptimalSpeed_lt_one I.speed_lt_one
  rw [noDistanceAway_competitiveRatio_of_speed I huv hu1]
  cases I.dir with
  | left => exact noDistanceAwayCRS_opt I.speed
  | right => exact noDistanceAwayCRR_opt I.speed_lt_one

/-- Optimality of `u = (v - 1) + √(v² - 2v + 2)`: for every `u ∈ (v, 1)`, the worst-case
competitive ratio `max (noDistanceAwayCRS v u) (noDistanceAwayCRR v u)` is at least
`noDistanceAwayCR v`. -/
theorem noDistanceAwayOptimalSpeed_minimizes {v u : ℝ} (hv1 : v < 1)
    (huv : v < u) (hu1 : u < 1) :
    noDistanceAwayCR v ≤ max (noDistanceAwayCRS v u) (noDistanceAwayCRR v u) := by
  set u₀ := noDistanceAwayOptimalSpeed v
  have hu₀v : v < u₀ := noDistanceAwayOptimalSpeed_gt hv1
  have hu₀1 : u₀ < 1 := noDistanceAwayOptimalSpeed_lt_one hv1
  rcases le_total u u₀ with hle | hge
  · refine le_trans ?_ (le_max_left _ _)
    rw [← noDistanceAwayCRS_opt v]
    simp only [noDistanceAwayCRS]
    rw [div_le_div_iff₀ (sub_pos.mpr hu₀v) (sub_pos.mpr huv)]
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    rw [← noDistanceAwayCRR_opt hv1]
    simp only [noDistanceAwayCRR]
    have h1v : 0 < 1 - v := sub_pos.mpr hv1
    rw [div_le_div_iff₀ (mul_pos h1v (sub_pos.mpr hu₀1)) (mul_pos h1v (sub_pos.mpr hu1))]
    nlinarith

/-- Static-target specialization (`main.tex:109`): at `v = 0`, Theorem 4 recovers the optimal
evacuation competitive ratio `3 + 2√2` of Czyzowicz et al. (2021). -/
theorem noDistanceAwayCR_zero : noDistanceAwayCR 0 = 3 + 2 * Real.sqrt 2 := by
  simp only [noDistanceAwayCR]
  have h2 : (0 : ℝ) ^ 2 - 2 * 0 + 2 = 2 := by norm_num
  rw [h2]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 - 1 ≠ 0 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  rw [div_eq_iff hne]
  nlinarith

end

end Papers.arxiv_2508_04870

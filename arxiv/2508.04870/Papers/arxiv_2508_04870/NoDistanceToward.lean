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
public import Papers.arxiv_2508_04870.ZigZag
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The NoDistance Toward Model: Opposite Direction & Waiting Algorithms (Section 2.1, Thms 1 & 3)

Formalization of Algorithm 1 (`NoDistanceTowardOppositeDirection`, `main.tex:182-266`),
Algorithm 3 (Waiting Algorithm, `main.tex:372-378`), and the comparison across all three
Section 2.1 algorithms (`main.tex:109, 394-396`) from Khaled Jawhar and Evangelos Kranakis,
*Linear Search for Capturing an Oblivious Mobile Target in the Sender/Receiver Model*
(`arXiv:2508.04870`). Algorithm 2 (`ZigZagTillMeeting`) and Theorem 2 live in `ZigZag.lean`.

## Main definitions

- `noDistanceTowardOptimalSpeed`, `noDistanceTowardCR`, `noDistanceTowardTrajS`,
  `noDistanceTowardTrajR`, `noDistanceTowardCaptureTime`: Algorithm 1.
- `waitingCaptureTime`: Waiting Algorithm.

## Main results

- `noDistanceTowardOppositeDirection_captures`,
  `noDistanceTowardOppositeDirection_competitiveRatio`,
  `noDistanceTowardOptimalSpeed_minimizes`: Theorem 1 (`0 ≤ v ≤ 1`).
- `noDistanceTowardOppositeDirection_fails_gt_one`: formalization-note counterexample for `v > 1`.
- `waiting_captures`, `waiting_competitiveRatio`: Theorem 3 (`1 + 1/v` for all `v > 0`).
- `noDistanceTowardCR_lt_waiting`, `waiting_lt_noDistanceTowardCR`,
  `all_three_algorithms_agree_at_one_third`: comparison and triple agreement at `v = 1/3`.
-/

namespace Papers.arxiv_2508_04870

public section

/-! ### Section 2.1.1: Opposite Direction Algorithm (Algorithm 1 & Theorem 1) -/

/-- Optimal sender speed `u = √(v² + 2v + 2) - v - 1` in Algorithm 1 (`main.tex:259`). -/
@[expose] noncomputable def noDistanceTowardOptimalSpeed (v : ℝ) : ℝ :=
  Real.sqrt (v ^ 2 + 2 * v + 2) - v - 1

/-- Closed-form competitive ratio `(√(v² + 2v + 2) + 1) / (√(v² + 2v + 2) - 1)` from
Theorem 1 (`\label{NoDistanceTowardOppositeDirectionTheorem}`, `main.tex:208`). -/
@[expose] noncomputable def noDistanceTowardCR (v : ℝ) : ℝ :=
  (Real.sqrt (v ^ 2 + 2 * v + 2) + 1) / (Real.sqrt (v ^ 2 + 2 * v + 2) - 1)

/-- Competitive ratio in Case 1 (`S` finds target first) of Algorithm 1 (`main.tex:220`). -/
@[expose] noncomputable def noDistanceTowardCRS (v u : ℝ) : ℝ := (2 + v + u) / (u + v)

/-- Competitive ratio in Case 2 (`R` finds target first) of Algorithm 1 (`main.tex:242`). -/
@[expose] noncomputable def noDistanceTowardCRR (v u : ℝ) : ℝ :=
  (u - u * v + 3 + v) / ((1 + v) * (1 - u))

private theorem rad_toward_gt_one {v : ℝ} (hv : 0 ≤ v) : 1 < v ^ 2 + 2 * v + 2 := by
  nlinarith

private theorem sqrt_rad_toward_gt_one {v : ℝ} (hv : 0 ≤ v) :
    1 < Real.sqrt (v ^ 2 + 2 * v + 2) := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (rad_toward_gt_one hv)

/-- For `v ≥ 0`, the optimal sender speed in Algorithm 1 is strictly positive. -/
theorem noDistanceTowardOptimalSpeed_pos {v : ℝ} (hv : 0 ≤ v) :
    0 < noDistanceTowardOptimalSpeed v := by
  unfold noDistanceTowardOptimalSpeed
  have hsq : (v + 1) ^ 2 < v ^ 2 + 2 * v + 2 := by nlinarith
  have hsqrt : v + 1 < Real.sqrt (v ^ 2 + 2 * v + 2) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ v + 1)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  linarith

/-- For `v ≥ 0`, the optimal sender speed in Algorithm 1 satisfies `u < 1`. -/
theorem noDistanceTowardOptimalSpeed_lt_one {v : ℝ} (hv : 0 ≤ v) :
    noDistanceTowardOptimalSpeed v < 1 := by
  unfold noDistanceTowardOptimalSpeed
  have hsq : v ^ 2 + 2 * v + 2 < (v + 2) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (v ^ 2 + 2 * v + 2) < v + 2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ v + 2)]
    exact Real.sqrt_lt_sqrt (by linarith [rad_toward_gt_one hv]) hsq
  linarith

/-- Sender trajectory of Algorithm 1 (`NoDistanceTowardOppositeDirection`, `main.tex:182-199`)
for `0 ≤ v ≤ 1` and sender speed `u ∈ (0, 1)`. On a right target, `S` receives no wireless
message and moves left at speed `u` until `R` catches up F2F at `t₂ = 2 d / ((1 + v)(1 - u))`. -/
noncomputable def noDistanceTowardTrajS (I : TargetInstance) (hv1 : I.speed ≤ 1)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : RobotTrajectory :=
  have hvu : |(-u)| ≤ 1 := by rw [abs_neg, abs_of_pos hu0]; exact hu1.le
  have hvv : |I.speed| ≤ 1 := by rw [abs_of_nonneg I.speed_nonneg]; exact hv1
  match I.dir with
  | .left =>
    let t₁ : ℝ := I.dist / (u + I.speed)
    let f : ℝ → ℝ := fun t ↦ if t ≤ t₁ then (-u) * t + 0 else I.speed * t + (-I.dist)
    have hden : 0 < u + I.speed := by linarith [I.speed_nonneg]
    have ht₁ : 0 ≤ t₁ := div_nonneg I.dist_pos.le hden.le
    have hmatch : (-u) * t₁ + 0 = I.speed * t₁ + (-I.dist) := by
      simp only [t₁]
      field_simp [hden.ne']
      ring
    { pos := f
      lip := lipschitzWith_one_ite_le _ _ t₁
        (lipschitzWith_one_affine (-u) 0 hvu)
        (lipschitzWith_one_affine I.speed (-I.dist) hvv) hmatch
      start_zero := by simp [f, ht₁] }
  | .right =>
    let t₂ : ℝ := 2 * I.dist / ((1 + I.speed) * (1 - u))
    let f : ℝ → ℝ := fun t ↦ if t ≤ t₂ then (-u) * t + 0 else 1 * t + (-(1 + u) * t₂)
    have hden : 0 < (1 + I.speed) * (1 - u) :=
      mul_pos (by linarith [I.speed_nonneg]) (sub_pos.mpr hu1)
    have ht₂ : 0 ≤ t₂ := div_nonneg (by linarith [I.dist_pos]) hden.le
    have hmatch : (-u) * t₂ + 0 = 1 * t₂ + (-(1 + u) * t₂) := by ring
    { pos := f
      lip := lipschitzWith_one_ite_le _ _ t₂
        (lipschitzWith_one_affine (-u) 0 hvu)
        (lipschitzWith_one_affine 1 (-(1 + u) * t₂) (by norm_num)) hmatch
      start_zero := by simp [f, ht₂] }

/-- Receiver trajectory of Algorithm 1 (`NoDistanceTowardOppositeDirection`, `main.tex:182-199`)
for `0 ≤ v ≤ 1` and sender speed `u ∈ (0, 1)`. -/
noncomputable def noDistanceTowardTrajR (I : TargetInstance)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : RobotTrajectory :=
  match I.dir with
  | .left =>
    let t₁ : ℝ := I.dist / (u + I.speed)
    let f : ℝ → ℝ := fun t ↦ if t ≤ t₁ then 1 * t + 0 else (-1) * t + (2 * t₁)
    have hden : 0 < u + I.speed := by linarith [I.speed_nonneg]
    have ht₁ : 0 ≤ t₁ := div_nonneg I.dist_pos.le hden.le
    have hmatch : 1 * t₁ + 0 = (-1) * t₁ + (2 * t₁) := by ring
    { pos := f
      lip := lipschitzWith_one_ite_le _ _ t₁
        (lipschitzWith_one_affine 1 0 (by norm_num))
        (lipschitzWith_one_affine (-1) (2 * t₁) (by norm_num)) hmatch
      start_zero := by simp [f, ht₁] }
  | .right =>
    let t₁ : ℝ := I.dist / (1 + I.speed)
    let t₂ : ℝ := 2 * I.dist / ((1 + I.speed) * (1 - u))
    let g : ℝ → ℝ := fun t ↦ if t ≤ t₂ then (-1) * t + (2 * t₁) else 1 * t + (-(1 + u) * t₂)
    let f : ℝ → ℝ := fun t ↦ if t ≤ t₁ then 1 * t + 0 else g t
    have h1v : 0 < 1 + I.speed := by linarith [I.speed_nonneg]
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    have ht₁ : 0 ≤ t₁ := div_nonneg I.dist_pos.le h1v.le
    have ht₁₂ : t₁ ≤ t₂ := by
      simp only [t₁, t₂]
      rw [div_le_div_iff₀ h1v (mul_pos h1v h1u)]
      have hdv : 0 < I.dist * (1 + I.speed) := mul_pos I.dist_pos h1v
      nlinarith
    have hmatch₂ : (-1) * t₂ + (2 * t₁) = 1 * t₂ + (-(1 + u) * t₂) := by
      simp only [t₁, t₂]
      field_simp [h1v.ne', h1u.ne']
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

/-- Exact capture time of Algorithm 1 (`main.tex:216-243`). -/
@[expose] noncomputable def noDistanceTowardCaptureTime (I : TargetInstance) (u : ℝ) : ℝ :=
  match I.dir with
  | .left => I.dist * (2 + I.speed + u) / ((1 + I.speed) * (u + I.speed))
  | .right => I.dist * (u - u * I.speed + 3 + I.speed) / ((1 + I.speed) ^ 2 * (1 - u))

private theorem noDistanceTowardTrajS_pos_left (I : TargetInstance) (hv1 : I.speed ≤ 1)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hdir : I.dir = .left) (t : ℝ) :
    (noDistanceTowardTrajS I hv1 u hu0 hu1).pos t =
      if t ≤ I.dist / (u + I.speed) then (-u) * t + 0 else I.speed * t + (-I.dist) := by
  unfold noDistanceTowardTrajS
  rw [hdir]

private theorem noDistanceTowardTrajS_pos_right (I : TargetInstance) (hv1 : I.speed ≤ 1)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hdir : I.dir = .right) (t : ℝ) :
    (noDistanceTowardTrajS I hv1 u hu0 hu1).pos t =
      if t ≤ 2 * I.dist / ((1 + I.speed) * (1 - u)) then (-u) * t + 0
      else 1 * t + (-(1 + u) * (2 * I.dist / ((1 + I.speed) * (1 - u)))) := by
  unfold noDistanceTowardTrajS
  rw [hdir]

private theorem noDistanceTowardTrajR_pos_left (I : TargetInstance)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hdir : I.dir = .left) (t : ℝ) :
    (noDistanceTowardTrajR I u hu0 hu1).pos t =
      if t ≤ I.dist / (u + I.speed) then 1 * t + 0
      else (-1) * t + 2 * (I.dist / (u + I.speed)) := by
  unfold noDistanceTowardTrajR
  rw [hdir]

private theorem noDistanceTowardTrajR_pos_right (I : TargetInstance)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hdir : I.dir = .right) (t : ℝ) :
    (noDistanceTowardTrajR I u hu0 hu1).pos t =
      if t ≤ I.dist / (1 + I.speed) then 1 * t + 0
      else if t ≤ 2 * I.dist / ((1 + I.speed) * (1 - u))
        then (-1) * t + 2 * (I.dist / (1 + I.speed))
      else 1 * t + (-(1 + u) * (2 * I.dist / ((1 + I.speed) * (1 - u)))) := by
  unfold noDistanceTowardTrajR
  rw [hdir]

/-- Algorithm 1 captures every toward target with `0 ≤ v ≤ 1` at
`noDistanceTowardCaptureTime I u` for any `u ∈ (0, 1)`. -/
theorem noDistanceTowardOppositeDirection_captures (I : TargetInstance) (hv1 : I.speed ≤ 1)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    CapturesAt (noDistanceTowardTrajS I hv1 u hu0 hu1) (noDistanceTowardTrajR I u hu0 hu1)
      (targetPosToward I) (noDistanceTowardCaptureTime I u) := by
  have hv0 : 0 ≤ I.speed := I.speed_nonneg
  have h1v : 0 < 1 + I.speed := by linarith
  have huv : 0 < u + I.speed := by linarith
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hd : 0 < I.dist := I.dist_pos
  cases hdir : I.dir with
  | left =>
    have hT_gt : I.dist / (u + I.speed) < noDistanceTowardCaptureTime I u := by
      simp only [noDistanceTowardCaptureTime, hdir]
      rw [div_lt_div_iff₀ huv (mul_pos h1v huv)]
      have hduv : 0 < I.dist * (u + I.speed) := mul_pos hd huv
      nlinarith
    have hT_nonneg : 0 ≤ noDistanceTowardCaptureTime I u :=
      le_trans (div_nonneg hd.le huv.le) hT_gt.le
    refine ⟨hT_nonneg, ?_, ?_⟩
    · rw [noDistanceTowardTrajS_pos_left I hv1 hu0 hu1 hdir, targetPosToward_left I hdir]
      simp only [not_le.mpr hT_gt, ↓reduceIte]
      ring
    · rw [noDistanceTowardTrajR_pos_left I hu0 hu1 hdir, targetPosToward_left I hdir]
      simp only [not_le.mpr hT_gt, ↓reduceIte]
      simp only [noDistanceTowardCaptureTime, hdir]
      field_simp [h1v.ne', huv.ne']
      ring
  | right =>
    have ht₂_le : 2 * I.dist / ((1 + I.speed) * (1 - u)) ≤ noDistanceTowardCaptureTime I u := by
      simp only [noDistanceTowardCaptureTime, hdir]
      rw [div_le_div_iff₀ (mul_pos h1v h1u) (mul_pos (pow_pos h1v 2) h1u)]
      have hnum : 0 ≤ I.dist * (1 + u) * (1 - I.speed) * (1 + I.speed) * (1 - u) := by
        have : 0 ≤ 1 - I.speed := sub_nonneg.mpr hv1
        positivity
      nlinarith
    have ht₁_lt_t₂ : I.dist / (1 + I.speed) < 2 * I.dist / ((1 + I.speed) * (1 - u)) := by
      rw [div_lt_div_iff₀ h1v (mul_pos h1v h1u)]
      have hdv : 0 < I.dist * (1 + I.speed) := mul_pos hd h1v
      nlinarith
    have ht₁_lt : I.dist / (1 + I.speed) < noDistanceTowardCaptureTime I u :=
      lt_of_lt_of_le ht₁_lt_t₂ ht₂_le
    have hT_nonneg : 0 ≤ noDistanceTowardCaptureTime I u :=
      le_trans (div_nonneg hd.le h1v.le) ht₁_lt.le
    refine ⟨hT_nonneg, ?_, ?_⟩
    · rw [noDistanceTowardTrajS_pos_right I hv1 hu0 hu1 hdir, targetPosToward_right I hdir]
      split_ifs with hle
      · have heq : noDistanceTowardCaptureTime I u = 2 * I.dist / ((1 + I.speed) * (1 - u)) :=
          le_antisymm hle ht₂_le
        have hv_eq : I.speed = 1 := by
          simp only [noDistanceTowardCaptureTime, hdir] at heq
          have hcross : I.dist * (u - u * I.speed + 3 + I.speed) * ((1 + I.speed) * (1 - u)) =
              2 * I.dist * ((1 + I.speed) ^ 2 * (1 - u)) :=
            (div_eq_div_iff (mul_pos (pow_pos h1v 2) h1u).ne' (mul_pos h1v h1u).ne').mp heq
          have hfac : I.dist * (1 + u) * (1 + I.speed) * (1 - u) * (1 - I.speed) = 0 := by
            linarith
          have hpos : 0 < I.dist * (1 + u) * (1 + I.speed) * (1 - u) := by positivity
          nlinarith
        rw [heq, hv_eq]
        field_simp [h1u.ne']
        ring
      · simp only [noDistanceTowardCaptureTime, hdir]
        field_simp [h1v.ne', h1u.ne']
        ring
    · rw [noDistanceTowardTrajR_pos_right I hu0 hu1 hdir, targetPosToward_right I hdir]
      simp only [not_le.mpr ht₁_lt, ↓reduceIte]
      split_ifs with hle
      · have heq : noDistanceTowardCaptureTime I u = 2 * I.dist / ((1 + I.speed) * (1 - u)) :=
          le_antisymm hle ht₂_le
        have hv_eq : I.speed = 1 := by
          simp only [noDistanceTowardCaptureTime, hdir] at heq
          have hcross : I.dist * (u - u * I.speed + 3 + I.speed) * ((1 + I.speed) * (1 - u)) =
              2 * I.dist * ((1 + I.speed) ^ 2 * (1 - u)) :=
            (div_eq_div_iff (mul_pos (pow_pos h1v 2) h1u).ne' (mul_pos h1v h1u).ne').mp heq
          have hfac : I.dist * (1 + u) * (1 + I.speed) * (1 - u) * (1 - I.speed) = 0 := by
            linarith
          have hpos : 0 < I.dist * (1 + u) * (1 + I.speed) * (1 - u) := by positivity
          nlinarith
        rw [heq, hv_eq]
        field_simp [h1u.ne']
        ring
      · simp only [noDistanceTowardCaptureTime, hdir]
        field_simp [h1v.ne', h1u.ne']
        ring

/-- Exact competitive ratio of Algorithm 1 as a function of `u ∈ (0, 1)` on each side
(Equations `(2)` and `(5)` of `main.tex:220,242`). -/
theorem noDistanceToward_competitiveRatio_of_speed (I : TargetInstance) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    competitiveRatio (noDistanceTowardCaptureTime I u) (tOptToward I) =
      match I.dir with
      | .left => noDistanceTowardCRS I.speed u
      | .right => noDistanceTowardCRR I.speed u := by
  have h1v : 1 + I.speed ≠ 0 := by linarith [I.speed_nonneg]
  have huv : u + I.speed ≠ 0 := by linarith [I.speed_nonneg]
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
  have hd : I.dist ≠ 0 := I.dist_pos.ne'
  cases hdir : I.dir with
  | left =>
    rw [competitiveRatio_toward_eq]
    simp only [noDistanceTowardCaptureTime, noDistanceTowardCRS, hdir]
    field_simp [h1v, huv, hd]
  | right =>
    rw [competitiveRatio_toward_eq]
    simp only [noDistanceTowardCaptureTime, noDistanceTowardCRR, hdir]
    field_simp [h1v, h1u, hd]

/-- At `u = √(v² + 2v + 2) - v - 1`, Case 1 equals `noDistanceTowardCR v`. -/
theorem noDistanceTowardCRS_opt (v : ℝ) :
    noDistanceTowardCRS v (noDistanceTowardOptimalSpeed v) = noDistanceTowardCR v := by
  simp only [noDistanceTowardCRS, noDistanceTowardOptimalSpeed, noDistanceTowardCR]
  congr 1 <;> ring

/-- At `u = √(v² + 2v + 2) - v - 1`, Case 2 equals `noDistanceTowardCR v`. -/
theorem noDistanceTowardCRR_opt {v : ℝ} (hv : 0 ≤ v) :
    noDistanceTowardCRR v (noDistanceTowardOptimalSpeed v) = noDistanceTowardCR v := by
  set r := Real.sqrt (v ^ 2 + 2 * v + 2)
  have hr1 : 1 < r := sqrt_rad_toward_gt_one hv
  have hr2 : r ^ 2 = v ^ 2 + 2 * v + 2 := Real.sq_sqrt (by linarith [rad_toward_gt_one hv])
  have h1v : 1 + v ≠ 0 := by linarith
  have h1u : 1 - noDistanceTowardOptimalSpeed v ≠ 0 :=
    (sub_pos.mpr (noDistanceTowardOptimalSpeed_lt_one hv)).ne'
  have hrsub : r - 1 ≠ 0 := (sub_pos.mpr hr1).ne'
  simp only [noDistanceTowardCRR, noDistanceTowardCR]
  rw [div_eq_div_iff (mul_ne_zero h1v h1u) hrsub]
  simp only [noDistanceTowardOptimalSpeed]
  have hcalc :
      (r - v - 1 - (r - v - 1) * v + 3 + v) * (r - 1) -
      (r + 1) * ((1 + v) * (1 - (r - v - 1))) =
      2 * (r ^ 2 - (v ^ 2 + 2 * v + 2)) := by ring
  linarith

/-- **Theorem 1 (`\label{NoDistanceTowardOppositeDirectionTheorem}`, `main.tex:203-210`)**:
For every toward target with `0 ≤ v ≤ 1` and `d > 0`, Algorithm 1 with optimal sender speed
`u = √(v² + 2v + 2) - v - 1` achieves exact competitive ratio
`(√(v² + 2v + 2) + 1) / (√(v² + 2v + 2) - 1)`. -/
theorem noDistanceTowardOppositeDirection_competitiveRatio (I : TargetInstance) :
    competitiveRatio
      (noDistanceTowardCaptureTime I (noDistanceTowardOptimalSpeed I.speed)) (tOptToward I) =
    noDistanceTowardCR I.speed := by
  have hu0 := noDistanceTowardOptimalSpeed_pos I.speed_nonneg
  have hu1 := noDistanceTowardOptimalSpeed_lt_one I.speed_nonneg
  rw [noDistanceToward_competitiveRatio_of_speed I hu0 hu1]
  cases I.dir with
  | left => exact noDistanceTowardCRS_opt I.speed
  | right => exact noDistanceTowardCRR_opt I.speed_nonneg

/-- Optimality of `u = √(v² + 2v + 2) - v - 1`: for every `u ∈ (0, 1)` and `v ≥ 0`,
`noDistanceTowardCR v ≤ max (noDistanceTowardCRS v u) (noDistanceTowardCRR v u)`. -/
theorem noDistanceTowardOptimalSpeed_minimizes {v u : ℝ} (hv : 0 ≤ v)
    (hu0 : 0 < u) (hu1 : u < 1) :
    noDistanceTowardCR v ≤ max (noDistanceTowardCRS v u) (noDistanceTowardCRR v u) := by
  set u₀ := noDistanceTowardOptimalSpeed v
  have hu₀0 : 0 < u₀ := noDistanceTowardOptimalSpeed_pos hv
  have hu₀1 : u₀ < 1 := noDistanceTowardOptimalSpeed_lt_one hv
  rcases le_total u u₀ with hle | hge
  · refine le_trans ?_ (le_max_left _ _)
    rw [← noDistanceTowardCRS_opt v]
    simp only [noDistanceTowardCRS]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    rw [← noDistanceTowardCRR_opt hv]
    simp only [noDistanceTowardCRR]
    have h1v : 0 < 1 + v := by linarith
    rw [div_le_div_iff₀ (mul_pos h1v (sub_pos.mpr hu₀1)) (mul_pos h1v (sub_pos.mpr hu1))]
    nlinarith

/-- **Formalization note for Theorem 1 (`main.tex:194,236`)**: for `v > 1`, Algorithm 1 fails
physically under unit maximum robot speed: (1) once `S` meets a left target at `t₁`, no
`1`-Lipschitz trajectory for `S` can stay co-located with the target at any later `t > t₁`;
(2) in Case 2 (`R` finds target first), the step-3 chase time in Equation `(4)` (`main.tex:236`)
is strictly negative. -/
theorem noDistanceTowardOppositeDirection_fails_gt_one {v d u : ℝ}
    (hv : 1 < v) (hd : 0 < d) (hu0 : 0 < u) (hu1 : u < 1) :
    let I : TargetInstance := ⟨.left, d, v, hd, by linarith⟩
    (∀ (pS : RobotTrajectory) (t₁ t : ℝ),
      pS.pos t₁ = targetPosToward I t₁ → t₁ < t → pS.pos t < targetPosToward I t) ∧
    (d * u - d * v - d * u * v + d) / ((1 + v) ^ 2 * (1 - u)) < 0 := by
  refine ⟨?_, ?_⟩
  · intro pS t₁ t hmeet hlt
    have hlip := pS.sub_le_sub hlt.le
    have hT : targetPosToward ⟨.left, d, v, hd, by linarith⟩ t -
        targetPosToward ⟨.left, d, v, hd, by linarith⟩ t₁ = v * (t - t₁) := by
      rw [targetPosToward_left _ rfl, targetPosToward_left _ rfl]
      ring
    nlinarith
  · have hden : 0 < (1 + v) ^ 2 * (1 - u) := mul_pos (by positivity) (sub_pos.mpr hu1)
    rw [div_neg_iff]
    right
    refine ⟨?_, hden⟩
    have hfac : d * u - d * v - d * u * v + d = d * (1 + u) * (1 - v) := by ring
    rw [hfac]
    have hpos : 0 < d * (1 + u) := by positivity
    nlinarith

/-! ### Section 2.1.3: Waiting Algorithm (Theorem 3) & Comparison -/

/-- Capture time `d / v` of the Waiting Algorithm (`main.tex:372-378`). -/
@[expose] noncomputable def waitingCaptureTime (I : TargetInstance) : ℝ :=
  I.dist / I.speed

/-- Both robots waiting at the origin capture every toward target with `v > 0` at time `d / v`. -/
theorem waiting_captures (I : TargetInstance) (hv : 0 < I.speed) :
    CapturesAt RobotTrajectory.constZero RobotTrajectory.constZero
      (targetPosToward I) (waitingCaptureTime I) := by
  refine ⟨div_nonneg I.dist_pos.le hv.le, ?_, ?_⟩ <;>
  · rw [RobotTrajectory.constZero_pos, waitingCaptureTime, targetPosToward_div_speed I hv]

/-- **Theorem 3 (`main.tex:375-378`)**: When the target moves toward the origin with speed
`v > 0`, the competitive ratio of the waiting algorithm is `1 + 1 / v`. -/
theorem waiting_competitiveRatio (I : TargetInstance) (hv : 0 < I.speed) :
    competitiveRatio (waitingCaptureTime I) (tOptToward I) = 1 + 1 / I.speed := by
  have h1v : 1 + I.speed ≠ 0 := by linarith
  rw [competitiveRatio_toward_eq, waitingCaptureTime]
  field_simp [hv.ne', h1v, I.dist_pos.ne']
  ring

/-- Comparison (`main.tex:109, 394-396`): Algorithm 1 outperforms the waiting algorithm
for `0 < v < 1 / 3`. -/
theorem noDistanceTowardCR_lt_waiting {v : ℝ} (hv0 : 0 < v) (hv3 : v < 1 / 3) :
    noDistanceTowardCR v < 1 + 1 / v := by
  set r := Real.sqrt (v ^ 2 + 2 * v + 2)
  have hr1 : 1 < r := sqrt_rad_toward_gt_one hv0.le
  have hr2 : r ^ 2 = v ^ 2 + 2 * v + 2 := Real.sq_sqrt (by linarith [rad_toward_gt_one hv0.le])
  simp only [noDistanceTowardCR]
  rw [show (1 : ℝ) + 1 / v = (v + 1) / v by field_simp [hv0.ne']]
  rw [div_lt_div_iff₀ (sub_pos.mpr hr1) hv0]
  have hsq : (2 * v + 1) ^ 2 < r ^ 2 := by nlinarith
  have h2v1 : 2 * v + 1 < r := by nlinarith
  nlinarith

/-- Comparison (`main.tex:109, 394-396`): the waiting algorithm outperforms Algorithm 1
for `1 / 3 < v`. -/
theorem waiting_lt_noDistanceTowardCR {v : ℝ} (hv3 : 1 / 3 < v) :
    1 + 1 / v < noDistanceTowardCR v := by
  have hv0 : 0 < v := by linarith
  set r := Real.sqrt (v ^ 2 + 2 * v + 2)
  have hr1 : 1 < r := sqrt_rad_toward_gt_one hv0.le
  have hr2 : r ^ 2 = v ^ 2 + 2 * v + 2 := Real.sq_sqrt (by linarith [rad_toward_gt_one hv0.le])
  simp only [noDistanceTowardCR]
  rw [show (1 : ℝ) + 1 / v = (v + 1) / v by field_simp [hv0.ne']]
  rw [div_lt_div_iff₀ hv0 (sub_pos.mpr hr1)]
  have hsq : r ^ 2 < (2 * v + 1) ^ 2 := by nlinarith
  have h2v1 : r < 2 * v + 1 := by nlinarith
  nlinarith

/-- Triple agreement at `v = 1 / 3` (`main.tex:395`): all three Section 2.1 competitive ratio
formulas equal `4` at `v = 1 / 3` (with `a = 1` solving `zigZagPoly (1 / 3) 1 = 0`). -/
theorem all_three_algorithms_agree_at_one_third :
    noDistanceTowardCR (1 / 3) = 4 ∧
    (1 : ℝ) + 1 / (1 / 3) = 4 ∧
    zigZagPoly (1 / 3) 1 = 0 ∧
    zigZagBound (1 / 3) 1 = 4 := by
  refine ⟨?_, by norm_num, zigZagPoly_one_third_one, zigZagBound_one_third_one⟩
  unfold noDistanceTowardCR
  have hrad : (1 / 3 : ℝ) ^ 2 + 2 * (1 / 3) + 2 = (5 / 3) ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
  norm_num

end

end Papers.arxiv_2508_04870

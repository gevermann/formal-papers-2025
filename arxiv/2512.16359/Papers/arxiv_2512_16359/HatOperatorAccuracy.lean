module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amelie Porfetye, Zhuyan Tang, Shaoshuai
   Chu, Christiane Helzel, Mária Lukáčová-Medvid’ová, "New Fully Discrete Active Flux Methods
   with Truly Multi-Dimensional Evolution Operators and WENO Reconstruction", arXiv:2512.16359,
   https://arxiv.org/abs/2512.16359v1, DOI: https://doi.org/10.1007/s10915-026-03446-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16359.ThirdOrderAccuracy

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Third-Order Consistency (`O(|Δt|³)`) of Fully Discrete 8-Point Trapezoidal Operators

Formalization of the local truncation accuracy theorems in Section 4 (line 710) and Appendix B
(line 1614) of Porfetye, Tang, Chu, Helzel, and Lukáčová-Medvid'ová (`arXiv:2512.16359v1`):

- `exists_eg2HatStep_sub_exact_le`: replacing all angular integrals in $\mathrm{EG2}$ with
  8-point periodic trapezoidal quadrature (`eg2HatStep`) preserves third-order $O(|\Delta t|^3)$
  local truncation accuracy on $C^3$ classical acoustic solutions.
- `exists_eg2DeltaHatStep_sub_exact_le`: the fully discrete 8-point trapezoidal stabilized operator
  `eg2DeltaHatStep` is third-order accurate ($O(|\Delta t|^3)$) for every $\delta \in \mathbb{R}$.
- `exists_eg2DeltaNuHatStep_sub_exact_le`: the fully discrete 8-point trapezoidal two-parameter
  stabilized operator `eg2DeltaNuHatStep` is third-order accurate ($O(|\Delta t|^3)$) for all
  $\delta, \nu \in \mathbb{R}$.

## Main declarations

- `exists_eg2HatStep_sub_exact_le`
- `exists_eg2DeltaHatStep_sub_exact_le`
- `exists_eg2DeltaNuHatStep_sub_exact_le`

## Source correspondence

- `Active_Flux.tex`:
  - Section 4 (line 710): `exists_eg2HatStep_sub_exact_le`.
  - Appendix B (line 1614): `exists_eg2DeltaHatStep_sub_exact_le`,
    `exists_eg2DeltaNuHatStep_sub_exact_le`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Quadrature Set
open scoped ContDiff Real

namespace Papers.arxiv_2512_16359

section HatOperatorAccuracy

private lemma spatial_slice_contDiff_hat {G : (ℝ × ℝ) × ℝ → ℝ} (hG : ContDiff ℝ 3 G) (t : ℝ) :
    ContDiff ℝ 3 (fun z : ℝ × ℝ ↦ G (z, t)) :=
  hG.comp (contDiff_id.prodMk contDiff_const)

private lemma exists_eg2HatStep_sub_eg2Step_le (c : ℝ) {p₀ u₀ v₀ : ℝ × ℝ → ℝ}
    (hp₀ : ContDiff ℝ 3 p₀) (hu₀ : ContDiff ℝ 3 u₀) (hv₀ : ContDiff ℝ 3 v₀)
    (q : ℝ × ℝ) (Δt₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δt : ℝ, |Δt| ≤ Δt₀ →
      |(eg2HatStep c Δt p₀ u₀ v₀ q).1 - (eg2Step c Δt p₀ u₀ v₀ q).1| ≤ C * |Δt| ^ 3 ∧
      |(eg2HatStep c Δt p₀ u₀ v₀ q).2.1 - (eg2Step c Δt p₀ u₀ v₀ q).2.1| ≤ C * |Δt| ^ 3 ∧
      |(eg2HatStep c Δt p₀ u₀ v₀ q).2.2 - (eg2Step c Δt p₀ u₀ v₀ q).2.2| ≤ C * |Δt| ^ 3 := by
  let R₀ : ℝ := |c| * max Δt₀ 0
  let w2c : ℝ → ℝ := fun θ ↦ 2 * Real.cos θ ^ 2 - 1 / 2
  let w2s : ℝ → ℝ := fun θ ↦ 2 * Real.sin θ ^ 2 - 1 / 2
  let wsc : ℝ → ℝ := fun θ ↦ 2 * Real.sin θ * Real.cos θ
  have hw2c_bd : ∀ θ : ℝ, |w2c θ| ≤ 3 / 2 := fun θ ↦ by
    have h0 : 0 ≤ Real.cos θ ^ 2 := sq_nonneg _
    have h1 : Real.cos θ ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
    dsimp [w2c]; rw [abs_le]; constructor <;> linarith
  have hw2s_bd : ∀ θ : ℝ, |w2s θ| ≤ 3 / 2 := fun θ ↦ by
    have h0 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    have h1 : Real.sin θ ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    dsimp [w2s]; rw [abs_le]; constructor <;> linarith
  have hwsc_bd : ∀ θ : ℝ, |wsc θ| ≤ 2 := fun θ ↦ by
    dsimp [wsc]
    calc |2 * Real.sin θ * Real.cos θ| = 2 * |Real.sin θ| * |Real.cos θ| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * 1 * 1 := by
          gcongr
          · exact Real.abs_sin_le_one θ
          · exact Real.abs_cos_le_one θ
      _ = 2 := by ring
  obtain ⟨Cp0, hCp0, hbp0⟩ := exists_norm_circleIntegral_sub_trapezoidalQuad_le
    (n := 8) (by omega) isOpen_univ hp₀.contDiffOn (subset_univ (closedDisk q R₀))
  obtain ⟨Cp_c, hCp_c, hbp_c⟩ := exists_norm_circleWeightedIntegral_sub_quad_le
    (n := 8) (d_w := 1) isTrigPolyDeg_cos (by omega) (W := 1) Real.abs_cos_le_one
    isOpen_univ hp₀.contDiffOn (subset_univ (closedDisk q R₀))
  obtain ⟨Cp_s, hCp_s, hbp_s⟩ := exists_norm_circleWeightedIntegral_sub_quad_le
    (n := 8) (d_w := 1) isTrigPolyDeg_sin (by omega) (W := 1) Real.abs_sin_le_one
    isOpen_univ hp₀.contDiffOn (subset_univ (closedDisk q R₀))
  obtain ⟨Cu_c, hCu_c, hbu_c⟩ := exists_norm_circleWeightedIntegral_sub_quad_le
    (n := 8) (d_w := 1) isTrigPolyDeg_cos (by omega) (W := 1) Real.abs_cos_le_one
    isOpen_univ hu₀.contDiffOn (subset_univ (closedDisk q R₀))
  obtain ⟨Cv_s, hCv_s, hbv_s⟩ := exists_norm_circleWeightedIntegral_sub_quad_le
    (n := 8) (d_w := 1) isTrigPolyDeg_sin (by omega) (W := 1) Real.abs_sin_le_one
    isOpen_univ hv₀.contDiffOn (subset_univ (closedDisk q R₀))
  obtain ⟨Cu_2c, hCu_2c, hbu_2c⟩ := exists_norm_circleWeightedIntegral_sub_quad_le
    (n := 8) (d_w := 2) isTrigPolyDeg_two_cos_sq_sub_half (by omega) (W := 3 / 2) hw2c_bd
    isOpen_univ hu₀.contDiffOn (subset_univ (closedDisk q R₀))
  obtain ⟨Cu_sc, hCu_sc, hbu_sc⟩ := exists_norm_circleWeightedIntegral_sub_quad_le
    (n := 8) (d_w := 2) isTrigPolyDeg_two_sin_mul_cos (by omega) (W := 2) hwsc_bd
    isOpen_univ hu₀.contDiffOn (subset_univ (closedDisk q R₀))
  obtain ⟨Cv_2s, hCv_2s, hbv_2s⟩ := exists_norm_circleWeightedIntegral_sub_quad_le
    (n := 8) (d_w := 2) isTrigPolyDeg_two_sin_sq_sub_half (by omega) (W := 3 / 2) hw2s_bd
    isOpen_univ hv₀.contDiffOn (subset_univ (closedDisk q R₀))
  obtain ⟨Cv_sc, hCv_sc, hbv_sc⟩ := exists_norm_circleWeightedIntegral_sub_quad_le
    (n := 8) (d_w := 2) isTrigPolyDeg_two_sin_mul_cos (by omega) (W := 2) hwsc_bd
    isOpen_univ hv₀.contDiffOn (subset_univ (closedDisk q R₀))
  let M : ℝ := Cp0 + Cu_c + Cv_s + Cp_c + Cp_s + Cu_2c + Cu_sc + Cv_2s + Cv_sc
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨(1 / Real.pi) * M * |c| ^ 3, by positivity, fun Δt hΔt ↦ ?_⟩
  set R : ℝ := c * Δt
  have hR_le : |R| ≤ R₀ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΔt.trans (le_max_left _ _)) (abs_nonneg _)
  have hR_cube : |R| ^ 3 = |c| ^ 3 * |Δt| ^ 3 := by rw [abs_mul, mul_pow]
  have hp_c : Continuous fun θ ↦ p₀ (circlePoint q R θ) :=
    hp₀.continuous.comp (continuous_circlePoint q R)
  have hu_c : Continuous fun θ ↦ u₀ (circlePoint q R θ) :=
    hu₀.continuous.comp (continuous_circlePoint q R)
  have hv_c : Continuous fun θ ↦ v₀ (circlePoint q R θ) :=
    hv₀.continuous.comp (continuous_circlePoint q R)
  have hM3 : 0 ≤ M * |R| ^ 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hint : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        p₀ (circlePoint q R θ) - u₀ (circlePoint q R θ) * Real.cos θ -
          v₀ (circlePoint q R θ) * Real.sin θ) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), p₀ (circlePoint q R θ)) -
          circleWeightedIntegral Real.cos u₀ q R -
          circleWeightedIntegral Real.sin v₀ q R := by
      have hi1 : IntervalIntegrable (fun θ ↦ p₀ (circlePoint q R θ)) volume 0 (2 * Real.pi) :=
        hp_c.intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ ↦ u₀ (circlePoint q R θ) * Real.cos θ) volume 0
          (2 * Real.pi) := (hu_c.mul Real.continuous_cos).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun θ ↦ v₀ (circlePoint q R θ) * Real.sin θ) volume 0
          (2 * Real.pi) := (hv_c.mul Real.continuous_sin).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2]
      simp only [circleWeightedIntegral_def, smul_eq_mul, mul_comm (Real.cos _) _,
        mul_comm (Real.sin _) _]
    have hdiff : (eg2HatStep c Δt p₀ u₀ v₀ q).1 - (eg2Step c Δt p₀ u₀ v₀ q).1 =
        (1 / Real.pi) *
          ((circleTrapezoidalQuad 8 p₀ q R -
              ∫ θ in (0 : ℝ)..(2 * Real.pi), p₀ (circlePoint q R θ)) -
           (circleWeightedQuad 8 Real.cos u₀ q R - circleWeightedIntegral Real.cos u₀ q R) -
           (circleWeightedQuad 8 Real.sin v₀ q R - circleWeightedIntegral Real.sin v₀ q R)) := by
      rw [eg2HatStep_def, eg2QuadNStep_def, eg2Step_def]
      dsimp only
      rw [hint]; field_simp [hpi]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
    have h1 := hbp0 R hR_le
    have h2 := hbu_c R hR_le
    have h3 := hbv_s R hR_le
    rw [Real.norm_eq_abs, abs_sub_comm] at h1 h2 h3
    calc (1 / Real.pi) * |_|
        ≤ (1 / Real.pi) * (Cp0 * |R| ^ 3 + Cu_c * |R| ^ 3 + Cv_s * |R| ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have htri := abs_sub ((circleTrapezoidalQuad 8 p₀ q R -
              ∫ θ in (0 : ℝ)..(2 * Real.pi), p₀ (circlePoint q R θ)) -
            (circleWeightedQuad 8 Real.cos u₀ q R - circleWeightedIntegral Real.cos u₀ q R))
            (circleWeightedQuad 8 Real.sin v₀ q R - circleWeightedIntegral Real.sin v₀ q R)
          have htri2 := abs_sub (circleTrapezoidalQuad 8 p₀ q R -
              ∫ θ in (0 : ℝ)..(2 * Real.pi), p₀ (circlePoint q R θ))
            (circleWeightedQuad 8 Real.cos u₀ q R - circleWeightedIntegral Real.cos u₀ q R)
          linarith
      _ ≤ (1 / Real.pi) * (M * |R| ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hR3 : 0 ≤ |R| ^ 3 := by positivity
          dsimp [M]; nlinarith
      _ = (1 / Real.pi) * M * |c| ^ 3 * |Δt| ^ 3 := by rw [hR_cube]; ring
  · have hint : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        -p₀ (circlePoint q R θ) * Real.cos θ +
          u₀ (circlePoint q R θ) * (2 * Real.cos θ ^ 2 - 1 / 2) +
          2 * v₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ) =
        -circleWeightedIntegral Real.cos p₀ q R +
          circleWeightedIntegral w2c u₀ q R +
          circleWeightedIntegral wsc v₀ q R := by
      have hi1 : IntervalIntegrable (fun θ ↦ -p₀ (circlePoint q R θ) * Real.cos θ) volume 0
          (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
      have hi2 : IntervalIntegrable (fun θ ↦ u₀ (circlePoint q R θ) * w2c θ) volume 0
          (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
      have hi3 : IntervalIntegrable (fun θ ↦ 2 * v₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ)
          volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
      change (∫ θ in (0 : ℝ)..(2 * Real.pi),
          -p₀ (circlePoint q R θ) * Real.cos θ + u₀ (circlePoint q R θ) * w2c θ +
            2 * v₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ) = _
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
      have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), -p₀ (circlePoint q R θ) * Real.cos θ) =
          -circleWeightedIntegral Real.cos p₀ q R := by
        rw [circleWeightedIntegral_def, ← intervalIntegral.integral_neg]
        congr 1; funext θ; simp [smul_eq_mul]; ring
      have h2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), u₀ (circlePoint q R θ) * w2c θ) =
          circleWeightedIntegral w2c u₀ q R := by
        rw [circleWeightedIntegral_def]; congr 1; funext θ; simp [smul_eq_mul, mul_comm]
      have h3 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          2 * v₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ) =
          circleWeightedIntegral wsc v₀ q R := by
        rw [circleWeightedIntegral_def]; congr 1; funext θ; simp [wsc, smul_eq_mul]; ring
      rw [h1, h2, h3]
    have hdiff : (eg2HatStep c Δt p₀ u₀ v₀ q).2.1 - (eg2Step c Δt p₀ u₀ v₀ q).2.1 =
        (1 / Real.pi) *
          (-(circleWeightedQuad 8 Real.cos p₀ q R - circleWeightedIntegral Real.cos p₀ q R) +
           (circleWeightedQuad 8 w2c u₀ q R - circleWeightedIntegral w2c u₀ q R) +
           (circleWeightedQuad 8 wsc v₀ q R - circleWeightedIntegral wsc v₀ q R)) := by
      rw [eg2HatStep_def, eg2QuadNStep_def, eg2Step_def]
      dsimp only
      rw [hint]
      dsimp [w2c, wsc]; field_simp [hpi]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
    have h1 := hbp_c R hR_le
    have h2 := hbu_2c R hR_le
    have h3 := hbv_sc R hR_le
    rw [Real.norm_eq_abs, abs_sub_comm] at h1 h2 h3
    calc (1 / Real.pi) * |_|
        ≤ (1 / Real.pi) * (Cp_c * |R| ^ 3 + Cu_2c * |R| ^ 3 + Cv_sc * |R| ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have htri := abs_add_le
            (-(circleWeightedQuad 8 Real.cos p₀ q R - circleWeightedIntegral Real.cos p₀ q R) +
             (circleWeightedQuad 8 w2c u₀ q R - circleWeightedIntegral w2c u₀ q R))
            (circleWeightedQuad 8 wsc v₀ q R - circleWeightedIntegral wsc v₀ q R)
          have htri2 := abs_add_le
            (-(circleWeightedQuad 8 Real.cos p₀ q R - circleWeightedIntegral Real.cos p₀ q R))
            (circleWeightedQuad 8 w2c u₀ q R - circleWeightedIntegral w2c u₀ q R)
          rw [abs_neg] at htri2
          dsimp only [w2c, wsc] at htri htri2
          linarith
      _ ≤ (1 / Real.pi) * (M * |R| ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hR3 : 0 ≤ |R| ^ 3 := by positivity
          dsimp [M]; nlinarith
      _ = (1 / Real.pi) * M * |c| ^ 3 * |Δt| ^ 3 := by rw [hR_cube]; ring
  · have hint : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        -p₀ (circlePoint q R θ) * Real.sin θ +
          2 * u₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ +
          v₀ (circlePoint q R θ) * (2 * Real.sin θ ^ 2 - 1 / 2)) =
        -circleWeightedIntegral Real.sin p₀ q R +
          circleWeightedIntegral wsc u₀ q R +
          circleWeightedIntegral w2s v₀ q R := by
      have hi1 : IntervalIntegrable (fun θ ↦ -p₀ (circlePoint q R θ) * Real.sin θ) volume 0
          (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
      have hi2 : IntervalIntegrable (fun θ ↦ 2 * u₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ)
          volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
      have hi3 : IntervalIntegrable (fun θ ↦ v₀ (circlePoint q R θ) * w2s θ) volume 0
          (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
      change (∫ θ in (0 : ℝ)..(2 * Real.pi),
          -p₀ (circlePoint q R θ) * Real.sin θ +
            2 * u₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ +
            v₀ (circlePoint q R θ) * w2s θ) = _
      rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
      have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), -p₀ (circlePoint q R θ) * Real.sin θ) =
          -circleWeightedIntegral Real.sin p₀ q R := by
        rw [circleWeightedIntegral_def, ← intervalIntegral.integral_neg]
        congr 1; funext θ; simp [smul_eq_mul]; ring
      have h2 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          2 * u₀ (circlePoint q R θ) * Real.sin θ * Real.cos θ) =
          circleWeightedIntegral wsc u₀ q R := by
        rw [circleWeightedIntegral_def]; congr 1; funext θ; simp [wsc, smul_eq_mul]; ring
      have h3 : (∫ θ in (0 : ℝ)..(2 * Real.pi), v₀ (circlePoint q R θ) * w2s θ) =
          circleWeightedIntegral w2s v₀ q R := by
        rw [circleWeightedIntegral_def]; congr 1; funext θ; simp [smul_eq_mul, mul_comm]
      rw [h1, h2, h3]
    have hdiff : (eg2HatStep c Δt p₀ u₀ v₀ q).2.2 - (eg2Step c Δt p₀ u₀ v₀ q).2.2 =
        (1 / Real.pi) *
          (-(circleWeightedQuad 8 Real.sin p₀ q R - circleWeightedIntegral Real.sin p₀ q R) +
           (circleWeightedQuad 8 wsc u₀ q R - circleWeightedIntegral wsc u₀ q R) +
           (circleWeightedQuad 8 w2s v₀ q R - circleWeightedIntegral w2s v₀ q R)) := by
      rw [eg2HatStep_def, eg2QuadNStep_def, eg2Step_def]
      dsimp only
      rw [hint]
      dsimp [w2s, wsc]; field_simp [hpi]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
    have h1 := hbp_s R hR_le
    have h2 := hbu_sc R hR_le
    have h3 := hbv_2s R hR_le
    rw [Real.norm_eq_abs, abs_sub_comm] at h1 h2 h3
    calc (1 / Real.pi) * |_|
        ≤ (1 / Real.pi) * (Cp_s * |R| ^ 3 + Cu_sc * |R| ^ 3 + Cv_2s * |R| ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have htri := abs_add_le
            (-(circleWeightedQuad 8 Real.sin p₀ q R - circleWeightedIntegral Real.sin p₀ q R) +
             (circleWeightedQuad 8 wsc u₀ q R - circleWeightedIntegral wsc u₀ q R))
            (circleWeightedQuad 8 w2s v₀ q R - circleWeightedIntegral w2s v₀ q R)
          have htri2 := abs_add_le
            (-(circleWeightedQuad 8 Real.sin p₀ q R - circleWeightedIntegral Real.sin p₀ q R))
            (circleWeightedQuad 8 wsc u₀ q R - circleWeightedIntegral wsc u₀ q R)
          rw [abs_neg] at htri2
          dsimp only [w2s, wsc] at htri htri2
          linarith
      _ ≤ (1 / Real.pi) * (M * |R| ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hR3 : 0 ≤ |R| ^ 3 := by positivity
          dsimp [M]; nlinarith
      _ = (1 / Real.pi) * M * |c| ^ 3 * |Δt| ^ 3 := by rw [hR_cube]; ring

/-- **Third-order accuracy (`O(|Δt|³)`) of $\widehat{\mathrm{EG2}}$ (Section 4, line 710)**:
replacing all angular integrals in $\mathrm{EG2}$ with 8-point periodic trapezoidal quadrature
preserves third-order accuracy on $C^3$ classical solutions. -/
theorem exists_eg2HatStep_sub_exact_le {c : ℝ} {p u v : ℝ × ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ p z.1 z.2))
    (hu : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ u z.1 z.2))
    (hv : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ v z.1 z.2))
    (hsol : IsClassicalAcousticSol c p u v) (q : ℝ × ℝ) (t Δt₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δt : ℝ, |Δt| ≤ Δt₀ →
      let step := eg2HatStep c Δt (fun z ↦ p z t) (fun z ↦ u z t) (fun z ↦ v z t) q
      |step.1 - p q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.1 - u q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.2 - v q (t + Δt)| ≤ C * |Δt| ^ 3 := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_eg2Step_sub_exact_le hp hu hv hsol q t Δt₀
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_eg2HatStep_sub_eg2Step_le c
    (spatial_slice_contDiff_hat hp t) (spatial_slice_contDiff_hat hu t)
    (spatial_slice_contDiff_hat hv t) q Δt₀
  refine ⟨C₀ + C₁, by positivity, fun Δt hΔt ↦ ?_⟩
  have h0 := hC₀ Δt hΔt
  have h1 := hC₁ Δt hΔt
  refine ⟨?_, ?_, ?_⟩
  · calc |(eg2HatStep c Δt _ _ _ q).1 - p q (t + Δt)|
        ≤ |(eg2HatStep c Δt _ _ _ q).1 - (eg2Step c Δt _ _ _ q).1| +
            |(eg2Step c Δt _ _ _ q).1 - p q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C₁ * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add h1.1 h0.1
      _ = (C₀ + C₁) * |Δt| ^ 3 := by ring
  · calc |(eg2HatStep c Δt _ _ _ q).2.1 - u q (t + Δt)|
        ≤ |(eg2HatStep c Δt _ _ _ q).2.1 - (eg2Step c Δt _ _ _ q).2.1| +
            |(eg2Step c Δt _ _ _ q).2.1 - u q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C₁ * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add h1.2.1 h0.2.1
      _ = (C₀ + C₁) * |Δt| ^ 3 := by ring
  · calc |(eg2HatStep c Δt _ _ _ q).2.2 - v q (t + Δt)|
        ≤ |(eg2HatStep c Δt _ _ _ q).2.2 - (eg2Step c Δt _ _ _ q).2.2| +
            |(eg2Step c Δt _ _ _ q).2.2 - v q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C₁ * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add h1.2.2 h0.2.2
      _ = (C₀ + C₁) * |Δt| ^ 3 := by ring

/-- **Third-order accuracy (`O(|Δt|³)`) of $\widehat{\mathrm{EG2}}_\delta$ (Section 4, line 710;
Appendix B, line 1614)**: the fully discrete 8-point trapezoidal stabilized operator
`eg2DeltaHatStep` is third-order accurate for every $\delta \in \mathbb{R}$. -/
theorem exists_eg2DeltaHatStep_sub_exact_le (δ : ℝ) {c : ℝ} {p u v : ℝ × ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ p z.1 z.2))
    (hu : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ u z.1 z.2))
    (hv : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ v z.1 z.2))
    (hsol : IsClassicalAcousticSol c p u v) (q : ℝ × ℝ) (t Δt₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δt : ℝ, |Δt| ≤ Δt₀ →
      let step := eg2DeltaHatStep δ c Δt (fun z ↦ p z t) (fun z ↦ u z t) (fun z ↦ v z t) q
      |step.1 - p q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.1 - u q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.2 - v q (t + Δt)| ≤ C * |Δt| ^ 3 := by
  let p₀ : ℝ × ℝ → ℝ := fun z ↦ p z t
  let Rδ₀ : ℝ := |δ * c| * max Δt₀ 0
  have hp₀_cd : ContDiff ℝ 3 p₀ := spatial_slice_contDiff_hat hp t
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_eg2HatStep_sub_exact_le hp hu hv hsol q t Δt₀
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedDisk q Rδ₀).exists_isMaxOn
    ⟨q, center_mem_closedDisk q Rδ₀⟩
    (continuous_norm.comp (hp₀_cd.continuous_iteratedFDeriv le_rfl)).continuousOn
  set Mp := ‖iteratedFDeriv ℝ 3 p₀ z₀‖
  let C_δ : ℝ := (1 / 4 : ℝ) * Mp * |δ * c| ^ 3
  have hCδ : 0 ≤ C_δ := by positivity
  refine ⟨C₀ + C_δ, by positivity, fun Δt hΔt ↦ ?_⟩
  intro step
  have h2 := hC₀ Δt hΔt
  have hRδ_le : |δ * c * Δt| ≤ Rδ₀ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΔt.trans (le_max_left _ _)) (abs_nonneg _)
  have hRδ_cube : |δ * c * Δt| ^ 3 = |δ * c| ^ 3 * |Δt| ^ 3 := by rw [abs_mul, mul_pow]
  have hd3 : 0 ≤ |Δt| ^ 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hb1 : |step.1 - (eg2HatStep c Δt p₀ (fun z ↦ u z t) (fun z ↦ v z t) q).1| ≤
        C_δ * |Δt| ^ 3 := by
      have hd : step.1 - (eg2HatStep c Δt p₀ (fun z ↦ u z t) (fun z ↦ v z t) q).1 =
          p₀ q - twoCircleTrapezoidalApprox 8 p₀ q (δ * c * Δt) := by
        dsimp [step, p₀]; rw [eg2DeltaHatStep_def]; ring
      rw [hd, ← Real.norm_eq_abs]
      exact (norm_sub_twoCircleTrapezoidalApprox_le (n := 8) (by omega) isOpen_univ
        hp₀_cd.contDiffOn (subset_univ (closedDisk q Rδ₀)) hRδ_le (fun z hz ↦ hz₀ hz)).trans_eq
        (by rw [hRδ_cube]; dsimp [C_δ]; ring)
    calc |step.1 - p q (t + Δt)|
        ≤ |step.1 - (eg2HatStep c Δt p₀ (fun z ↦ u z t) (fun z ↦ v z t) q).1| +
            |(eg2HatStep c Δt p₀ (fun z ↦ u z t) (fun z ↦ v z t) q).1 - p q (t + Δt)| :=
          abs_sub_le _ _ _
      _ ≤ C_δ * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add hb1 h2.1
      _ = (C₀ + C_δ) * |Δt| ^ 3 := by ring
  · exact h2.2.1.trans (by nlinarith)
  · exact h2.2.2.trans (by nlinarith)

/-- **Third-order accuracy (`O(|Δt|³)`) of $\widehat{\mathrm{EG2}}_{\delta,\nu}$ (Section 4,
line 710; Appendix B, line 1614)**: the fully discrete 8-point trapezoidal two-parameter stabilized
operator `eg2DeltaNuHatStep` is third-order accurate for all $\delta, \nu \in \mathbb{R}$. -/
theorem exists_eg2DeltaNuHatStep_sub_exact_le (δ ν : ℝ) {c : ℝ} {p u v : ℝ × ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ p z.1 z.2))
    (hu : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ u z.1 z.2))
    (hv : ContDiff ℝ 3 (fun z : (ℝ × ℝ) × ℝ ↦ v z.1 z.2))
    (hsol : IsClassicalAcousticSol c p u v) (q : ℝ × ℝ) (t Δt₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Δt : ℝ, |Δt| ≤ Δt₀ →
      let step := eg2DeltaNuHatStep δ ν c Δt (fun z ↦ p z t) (fun z ↦ u z t) (fun z ↦ v z t) q
      |step.1 - p q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.1 - u q (t + Δt)| ≤ C * |Δt| ^ 3 ∧
      |step.2.2 - v q (t + Δt)| ≤ C * |Δt| ^ 3 := by
  let p₀ : ℝ × ℝ → ℝ := fun z ↦ p z t
  let u₀ : ℝ × ℝ → ℝ := fun z ↦ u z t
  let v₀ : ℝ × ℝ → ℝ := fun z ↦ v z t
  let Rδ₀ : ℝ := |δ * c| * max Δt₀ 0
  let Rν₀ : ℝ := |ν * c| * max Δt₀ 0
  have hp₀_cd : ContDiff ℝ 3 p₀ := spatial_slice_contDiff_hat hp t
  have hu₀_cd : ContDiff ℝ 3 u₀ := spatial_slice_contDiff_hat hu t
  have hv₀_cd : ContDiff ℝ 3 v₀ := spatial_slice_contDiff_hat hv t
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_eg2HatStep_sub_exact_le hp hu hv hsol q t Δt₀
  obtain ⟨zp, _, hzp⟩ := (isCompact_closedDisk q Rδ₀).exists_isMaxOn
    ⟨q, center_mem_closedDisk q Rδ₀⟩
    (continuous_norm.comp (hp₀_cd.continuous_iteratedFDeriv le_rfl)).continuousOn
  obtain ⟨zu, _, hzu⟩ := (isCompact_closedDisk q Rν₀).exists_isMaxOn
    ⟨q, center_mem_closedDisk q Rν₀⟩
    (continuous_norm.comp (hu₀_cd.continuous_iteratedFDeriv le_rfl)).continuousOn
  obtain ⟨zv, _, hzv⟩ := (isCompact_closedDisk q Rν₀).exists_isMaxOn
    ⟨q, center_mem_closedDisk q Rν₀⟩
    (continuous_norm.comp (hv₀_cd.continuous_iteratedFDeriv le_rfl)).continuousOn
  let C_2c : ℝ := max ((1 / 4 : ℝ) * ‖iteratedFDeriv ℝ 3 p₀ zp‖ * |δ * c| ^ 3)
    (max ((1 / 4 : ℝ) * ‖iteratedFDeriv ℝ 3 u₀ zu‖ * |ν * c| ^ 3)
         ((1 / 4 : ℝ) * ‖iteratedFDeriv ℝ 3 v₀ zv‖ * |ν * c| ^ 3))
  refine ⟨C₀ + C_2c, by positivity, fun Δt hΔt ↦ ?_⟩
  intro step
  have h2 := hC₀ Δt hΔt
  have hRδ_le : |δ * c * Δt| ≤ Rδ₀ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΔt.trans (le_max_left _ _)) (abs_nonneg _)
  have hRν_le : |ν * c * Δt| ≤ Rν₀ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hΔt.trans (le_max_left _ _)) (abs_nonneg _)
  have hRδ_cube : |δ * c * Δt| ^ 3 = |δ * c| ^ 3 * |Δt| ^ 3 := by rw [abs_mul, mul_pow]
  have hRν_cube : |ν * c * Δt| ^ 3 = |ν * c| ^ 3 * |Δt| ^ 3 := by rw [abs_mul, mul_pow]
  have hd3 : 0 ≤ |Δt| ^ 3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hb1 : |step.1 - (eg2HatStep c Δt p₀ u₀ v₀ q).1| ≤ C_2c * |Δt| ^ 3 := by
      have hd : step.1 - (eg2HatStep c Δt p₀ u₀ v₀ q).1 =
          p₀ q - twoCircleTrapezoidalApprox 8 p₀ q (δ * c * Δt) := by
        dsimp [step, p₀]; rw [eg2DeltaNuHatStep_def]; ring
      rw [hd, ← Real.norm_eq_abs]
      refine (norm_sub_twoCircleTrapezoidalApprox_le (n := 8) (by omega) isOpen_univ
        hp₀_cd.contDiffOn (subset_univ (closedDisk q Rδ₀)) hRδ_le (fun z hz ↦ hzp hz)).trans ?_
      rw [hRδ_cube]
      have hle : (1 / 4 : ℝ) * ‖iteratedFDeriv ℝ 3 p₀ zp‖ * |δ * c| ^ 3 ≤ C_2c := le_max_left _ _
      dsimp only [Function.comp_apply]
      nlinarith
    calc |step.1 - p q (t + Δt)|
        ≤ |step.1 - (eg2HatStep c Δt p₀ u₀ v₀ q).1| +
            |(eg2HatStep c Δt p₀ u₀ v₀ q).1 - p q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C_2c * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add hb1 h2.1
      _ = (C₀ + C_2c) * |Δt| ^ 3 := by ring
  · have hb2 : |step.2.1 - (eg2HatStep c Δt p₀ u₀ v₀ q).2.1| ≤ C_2c * |Δt| ^ 3 := by
      have hd : step.2.1 - (eg2HatStep c Δt p₀ u₀ v₀ q).2.1 =
          -(u₀ q - twoCircleTrapezoidalApprox 8 u₀ q (ν * c * Δt)) := by
        dsimp [step, u₀]; rw [eg2DeltaNuHatStep_def]; ring
      rw [hd, abs_neg, ← Real.norm_eq_abs]
      refine (norm_sub_twoCircleTrapezoidalApprox_le (n := 8) (by omega) isOpen_univ
        hu₀_cd.contDiffOn (subset_univ (closedDisk q Rν₀)) hRν_le (fun z hz ↦ hzu hz)).trans ?_
      rw [hRν_cube]
      have hle : (1 / 4 : ℝ) * ‖iteratedFDeriv ℝ 3 u₀ zu‖ * |ν * c| ^ 3 ≤ C_2c :=
        (le_max_left _ _).trans (le_max_right _ _)
      dsimp only [Function.comp_apply]
      nlinarith
    calc |step.2.1 - u q (t + Δt)|
        ≤ |step.2.1 - (eg2HatStep c Δt p₀ u₀ v₀ q).2.1| +
            |(eg2HatStep c Δt p₀ u₀ v₀ q).2.1 - u q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C_2c * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add hb2 h2.2.1
      _ = (C₀ + C_2c) * |Δt| ^ 3 := by ring
  · have hb3 : |step.2.2 - (eg2HatStep c Δt p₀ u₀ v₀ q).2.2| ≤ C_2c * |Δt| ^ 3 := by
      have hd : step.2.2 - (eg2HatStep c Δt p₀ u₀ v₀ q).2.2 =
          -(v₀ q - twoCircleTrapezoidalApprox 8 v₀ q (ν * c * Δt)) := by
        dsimp [step, v₀]; rw [eg2DeltaNuHatStep_def]; ring
      rw [hd, abs_neg, ← Real.norm_eq_abs]
      refine (norm_sub_twoCircleTrapezoidalApprox_le (n := 8) (by omega) isOpen_univ
        hv₀_cd.contDiffOn (subset_univ (closedDisk q Rν₀)) hRν_le (fun z hz ↦ hzv hz)).trans ?_
      rw [hRν_cube]
      have hle : (1 / 4 : ℝ) * ‖iteratedFDeriv ℝ 3 v₀ zv‖ * |ν * c| ^ 3 ≤ C_2c :=
        (le_max_right _ _).trans (le_max_right _ _)
      dsimp only [Function.comp_apply]
      nlinarith
    calc |step.2.2 - v q (t + Δt)|
        ≤ |step.2.2 - (eg2HatStep c Δt p₀ u₀ v₀ q).2.2| +
            |(eg2HatStep c Δt p₀ u₀ v₀ q).2.2 - v q (t + Δt)| := abs_sub_le _ _ _
      _ ≤ C_2c * |Δt| ^ 3 + C₀ * |Δt| ^ 3 := add_le_add hb3 h2.2.2
      _ = (C₀ + C_2c) * |Δt| ^ 3 := by ring

end HatOperatorAccuracy

end Papers.arxiv_2512_16359

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baki Keskin, "Inverse nodal problems for Dirac differential operators with jump condition",
arXiv:2503.01403 (v1), https://arxiv.org/abs/2503.01403. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2503_01403.NodalReconstruction
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Counterexamples for Source Discrepancies
===

Constructive disproofs on genuine `DiscontinuousDiracProblem` instances satisfying all standing
assumptions of Baki Keskin, `arXiv:2503.01403v1`, exhibiting the exact discrepancies documented in
`README.md#formalization-notes`.

## Source correspondence

- `eq12_counterexample`: `main.tex`, line 248 (equation (12)).
- `eq14_counterexample`: `main.tex`, lines 457–461 (equation (14)).
- `eq15_o_inv_n_counterexample`: `main.tex`, lines 487–492 (unnumbered `μ_n = μ_n^0 + o(1)`
  display) and lines 648–649 (invalid `o(1/n^2)` remainder in `μ_n⁻¹`).
- `lemma1_opposite_quadrant_counterexample`:
  `main.tex`, lines 495–501.
- `lemma1_left_asymp_counterexample`: `main.tex`, lines 504–512,
  721–730.
- `lemma1_right_asymp_counterexample`: `main.tex`, lines 514–548,
  612–616, 723–746.
- `theorem3_theta_counterexample`: `main.tex`, line 773.
- `theorem3_m_counterexample`: `main.tex`, lines 761–784.
- `example1_paper_formula_counterexample`: `main.tex`, lines 794–830.
-/

open Complex MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2503_01403

public section

/-- Non-degenerate explicit discontinuous Dirac problem with `V = 0`, `θ = π/4`, `β = 3π/4`,
`σ = 1`, `m = 0`, demonstrating that the exact node count `n` of Lemma 1 fails without the
same-quadrant hypothesis `(θ, β ∈ (0, π/2)) ∨ (θ, β ∈ (π/2, π))`. -/
noncomputable def oppositeQuadrantProblem : DiscontinuousDiracProblem where
  θ := Real.pi / 4
  β := 3 * Real.pi / 4
  σ := 1
  m := 0
  V := fun _ ↦ 0
  hθ := ⟨by positivity, by linarith [Real.pi_pos]⟩
  hβ := ⟨by positivity, by linarith [Real.pi_pos]⟩
  hσ := zero_lt_one
  hV_cont := continuous_const
  hV_sobolev := ⟨fun _ ↦ 0, by simp [MemLp], fun _ _ ↦ by simp⟩
  hV_mean := by simp

/-- Non-degenerate explicit discontinuous Dirac problem with `V = 0`, `θ = π/2`, `β = π/2`,
`σ = 1`, `m = m₀`, demonstrating non-uniqueness of `m` from `Φ, Ψ` when `θ = π/2`. -/
noncomputable def halfPiMassProblem (m₀ : ℝ) : DiscontinuousDiracProblem where
  θ := Real.pi / 2
  β := Real.pi / 2
  σ := 1
  m := m₀
  V := fun _ ↦ 0
  hθ := ⟨by positivity, by linarith [Real.pi_pos]⟩
  hβ := ⟨by positivity, by linarith [Real.pi_pos]⟩
  hσ := zero_lt_one
  hV_cont := continuous_const
  hV_sobolev := ⟨fun _ ↦ 0, by simp [MemLp], fun _ _ ↦ by simp⟩
  hV_mean := by simp

private lemma one_half_lt_cos_one : (1 / 2 : ℝ) < Real.cos 1 := by
  have hftc : Real.cos 1 - Real.cos 0 = ∫ t in (0 : ℝ)..1, (-Real.sin t) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_cos t)
      (Real.continuous_sin.neg.intervalIntegrable 0 1)).symm
  have hgap : 0 < ∫ t in (0 : ℝ)..1, (t - Real.sin t) :=
    intervalIntegral.integral_pos zero_lt_one
      (continuous_id.sub Real.continuous_sin).continuousOn
      (fun t ht ↦ sub_nonneg.mpr (Real.sin_le ht.1.le))
      ⟨1, ⟨zero_le_one, le_rfl⟩, sub_pos.mpr (Real.sin_lt zero_lt_one)⟩
  have hid : ∫ t in (0 : ℝ)..1, (t : ℝ) = 1 / 2 := by rw [integral_id]; norm_num
  have hlin : ∫ t in (0 : ℝ)..1, (t - Real.sin t) =
      (∫ t in (0 : ℝ)..1, t) - (∫ t in (0 : ℝ)..1, Real.sin t) :=
    intervalIntegral.integral_sub (continuous_id.intervalIntegrable 0 1)
      (Real.continuous_sin.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_neg, Real.cos_zero] at hftc
  linarith

private lemma sin_lower_poly_bound {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t - t ^ 3 / 6 ≤ Real.sin t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · simp
  · exact (Real.sin_gt_sub_cube hpos).le

private lemma cos_upper_poly_bound {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Real.cos s ≤ 1 - s ^ 2 / 2 + s ^ 4 / 24 := by
  have hftc : Real.cos s - Real.cos 0 = ∫ t in (0 : ℝ)..s, (-Real.sin t) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_cos t)
      (Real.continuous_sin.neg.intervalIntegrable 0 s)).symm
  have hmono : ∫ t in (0 : ℝ)..s, (-Real.sin t) ≤ ∫ t in (0 : ℝ)..s, (-(t - t ^ 3 / 6)) := by
    refine intervalIntegral.integral_mono_on hs.1
      Real.continuous_sin.neg.continuousOn.intervalIntegrable
      ((continuous_id.sub (continuous_pow 3 |>.div_const 6)).neg.continuousOn.intervalIntegrable)
      fun t ht ↦ neg_le_neg (sin_lower_poly_bound ⟨ht.1, ht.2.trans hs.2⟩)
  have hpoly : ∫ t in (0 : ℝ)..s, (-(t - t ^ 3 / 6)) = -(s ^ 2 / 2 - s ^ 4 / 24) := by
    have hftc2 : ∫ t in (0 : ℝ)..s, (-(t - t ^ 3 / 6)) =
        -(s ^ 2 / 2 - s ^ 4 / 24) - -(0 ^ 2 / 2 - (0 : ℝ) ^ 4 / 24) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ -(t ^ 2 / 2 - t ^ 4 / 24)) (fun t _ ↦ ?_)
        ((continuous_id.sub (continuous_pow 3 |>.div_const 6)).neg.intervalIntegrable 0 s)
      have h2 := (hasDerivAt_pow 2 t).div_const 2
      have h4 := (hasDerivAt_pow 4 t).div_const 24
      convert (h2.sub h4).neg using 1
      ring
    simpa using hftc2
  rw [Real.cos_zero] at hftc
  linarith

private lemma sin_one_lt_six_sevenths : Real.sin 1 < 6 / 7 := by
  have hftc_sin : Real.sin 1 - Real.sin 0 = ∫ s in (0 : ℝ)..1, Real.cos s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ Real.hasDerivAt_sin s)
      (Real.continuous_cos.intervalIntegrable 0 1)).symm
  have hmono_sin : ∫ s in (0 : ℝ)..1, Real.cos s ≤
      ∫ s in (0 : ℝ)..1, (1 - s ^ 2 / 2 + s ^ 4 / 24) :=
    intervalIntegral.integral_mono_on zero_le_one
      Real.continuous_cos.continuousOn.intervalIntegrable
      ((continuous_const.sub (continuous_pow 2 |>.div_const 2)).add
        (continuous_pow 4 |>.div_const 24) |>.continuousOn.intervalIntegrable)
      fun s hs ↦ cos_upper_poly_bound hs
  have hpoly_sin : ∫ s in (0 : ℝ)..1, (1 - s ^ 2 / 2 + s ^ 4 / 24) = 101 / 120 := by
    have hftc2 : ∫ s in (0 : ℝ)..1, (1 - s ^ 2 / 2 + s ^ 4 / 24) =
        (1 - (1 : ℝ) ^ 3 / 6 + 1 ^ 5 / 120) - (0 - (0 : ℝ) ^ 3 / 6 + 0 ^ 5 / 120) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120) (fun s _ ↦ ?_)
        (((continuous_const.sub (continuous_pow 2 |>.div_const 2)).add
          (continuous_pow 4 |>.div_const 24)).intervalIntegrable 0 1)
      have hd : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120)
          (1 - s ^ 2 / 2 + s ^ 4 / 24) s := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
        have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (((3 : ℕ) : ℝ) * s ^ (3 - 1) / 6) s :=
          (hasDerivAt_pow 3 s).div_const 6
        have h5 : HasDerivAt (fun x : ℝ ↦ x ^ 5 / 120) (((5 : ℕ) : ℝ) * s ^ (5 - 1) / 120) s :=
          (hasDerivAt_pow 5 s).div_const 120
        have hc := ((h1.sub h3).add h5)
        exact hc.congr_deriv (by norm_num; ring)
      exact hd
    linarith
  rw [Real.sin_zero, sub_zero] at hftc_sin
  linarith

private lemma cos_one_le_thirteen_twentyfourths : Real.cos 1 ≤ 13 / 24 := by
  have h := cos_upper_poly_bound ⟨zero_le_one, le_rfl⟩
  linarith

private lemma exampleProblem_theta : exampleProblem.θ = 1 := rfl
private lemma exampleProblem_beta : exampleProblem.β = 1 := rfl
private lemma exampleProblem_sigma : exampleProblem.σ = 2 := rfl
private lemma exampleProblem_m : exampleProblem.m = 2 := rfl

private lemma exampleProblem_rho_half : rho exampleProblem.V (Real.pi / 2) = -1 := by
  have h1 := example1.2.2.1 (Real.pi / 2)
  simpa [Real.sin_pi_div_two] using h1

private lemma exampleProblem_gamma_zero : gammaParam exampleProblem = 0 := by
  rw [gammaParam_def, exampleProblem_rho_half, exampleProblem_theta, exampleProblem_beta]
  have harg : 2 * (-1 : ℝ) + 1 + 1 = 0 := by ring
  rw [harg, Real.sin_zero, mul_zero]

private lemma exampleProblem_shift_even : eigenvalueShiftLimit exampleProblem 0 ≠ 0 := by
  rw [eigenvalueShiftLimit_def, exampleProblem_gamma_zero, Real.arcsin_zero,
    exampleProblem_rho_half, exampleProblem_theta, exampleProblem_beta,
    exampleProblem_m, exampleProblem_sigma]
  have hsm : sigmaMinus (2 : ℝ) = 3 / 4 := by rw [sigmaMinus_def]; norm_num
  have hsp : sigmaPlus (2 : ℝ) = 5 / 4 := by rw [sigmaPlus_def]; norm_num
  rw [hsp, hsm, pow_zero, one_mul, sub_self, zero_add, Real.cos_zero, Real.sin_zero, mul_zero,
    zero_add, mul_one, mul_one, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, mul_one]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsin_le : Real.sin 2 ≤ 1 := Real.sin_le_one 2
  have hcos2_ge : -1 ≤ Real.cos 2 := Real.neg_one_le_cos 2
  have hpos_num : 0 < 1 * (3 / 4) * 2 * Real.sin (2 * -1) + 5 / 4 * 2 ^ 2 * Real.pi / 2 := by
    have hs : Real.sin (2 * (-1)) = -Real.sin 2 := by
      rw [show (2 : ℝ) * (-1) = -2 by ring, Real.sin_neg]
    rw [hs]
    linarith
  exact div_ne_zero hpos_num.ne' (by norm_num)

/-- Counterexample for equation (12) (`main.tex:248`):
Equation (12) prints `+(σ^- m sin θ / μ) sin[μx - ρ(x) - μπ + 2ρ(π/2)]`, whereas on the
genuine `exampleProblem` (with `θ = 1, β = 1, σ = 2, m = 2, V(x) = -cos x`) at `x = π` and
real `μ → +∞`, the discrepancy `|μ| ‖ψ₂_asymp(π, μ) - ψ₂_paper(π, μ)‖` equals
`|3/2 (cos 1 + sin 1) sin(-2)| > 0`, refuting the paper's `o(e^{|Im μ| x} / μ)` error bound. -/
theorem eq12_counterexample :
    let L := exampleProblem
    let paperPsi2Right (μ : ℂ) (x : ℝ) : ℂ :=
      let φ₁ : ℂ := μ * (x : ℂ) - (rho L.V x : ℂ) - (L.θ : ℂ)
      let φ₂ : ℂ := μ * (x : ℂ) - (rho L.V x : ℂ) - μ * (Real.pi : ℂ) +
        2 * (rho L.V (Real.pi / 2) : ℂ) + (L.θ : ℂ)
      (sigmaPlus L.σ : ℂ) * Complex.sin φ₁ +
        (sigmaMinus L.σ : ℂ) * Complex.sin φ₂ -
        ((sigmaPlus L.σ : ℂ) * (L.m : ℂ) * (Real.cos L.θ : ℂ) / μ) *
          Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ)) +
        ((sigmaMinus L.σ : ℂ) * (L.m : ℂ) * (Real.sin L.θ : ℂ) / μ) *
          Complex.sin (μ * (x : ℂ) - (rho L.V x : ℂ) - μ * (Real.pi : ℂ) +
            2 * (rho L.V (Real.pi / 2) : ℂ)) -
        ((sigmaPlus L.σ : ℂ) * (L.m : ℂ) ^ 2 * (x : ℂ) / (2 * μ)) * Complex.cos φ₁ +
        ((sigmaMinus L.σ : ℂ) * (L.m : ℂ) ^ 2 * ((Real.pi - x : ℝ) : ℂ) / (2 * μ)) *
          Complex.cos φ₂
    ¬ (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (μ : ℂ), R ≤ ‖μ‖ → ∀ x ∈ Icc (Real.pi / 2) Real.pi,
        ‖psi₂Right L μ x - paperPsi2Right μ x‖ ≤ ε * (Real.exp (|μ.im| * x) / ‖μ‖)) := by
  intro L paperPsi2Right hpaper
  have hdiff : ∀ μ : ℂ, μ ≠ 0 →
      psi₂RightAsymp L μ Real.pi - paperPsi2Right μ Real.pi =
        -((sigmaMinus L.σ : ℂ) * (L.m : ℂ) * ((Real.cos L.θ : ℂ) + (Real.sin L.θ : ℂ)) / μ) *
          Complex.sin (2 * (rho L.V (Real.pi / 2) : ℂ)) := by
    intro μ _
    dsimp only [psi₂RightAsymp, paperPsi2Right]
    rw [L.rho_pi]
    simp only [Complex.ofReal_zero, sub_zero]
    have hid : μ * (Real.pi : ℂ) - μ * (Real.pi : ℂ) + 2 * (rho L.V (Real.pi / 2) : ℂ) =
        2 * (rho L.V (Real.pi / 2) : ℂ) := by ring
    rw [hid]
    ring
  have hsc_pos : 0 < Real.cos 1 + Real.sin 1 := by
    have hc : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one
      (by linarith [Real.pi_gt_three])
    linarith
  have hsin2_pos : 0 < Real.sin 2 :=
    Real.sin_pos_of_pos_of_lt_pi two_pos (by linarith [Real.pi_gt_three])
  let c₀ : ℝ := |sigmaMinus L.σ * L.m * (Real.cos L.θ + Real.sin L.θ) *
      Real.sin (2 * rho L.V (Real.pi / 2))|
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀, L]
    rw [exampleProblem_rho_half, exampleProblem_theta, exampleProblem_m, exampleProblem_sigma]
    have hsm : sigmaMinus (2 : ℝ) = 3 / 4 := by rw [sigmaMinus_def]; norm_num
    have hs2 : Real.sin (2 * (-1)) = -Real.sin 2 := by
      rw [show (2 : ℝ) * (-1) = -2 by ring, Real.sin_neg]
    rw [hsm, hs2]
    exact abs_pos.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num))
      hsc_pos.ne') (neg_ne_zero.mpr hsin2_pos.ne'))
  obtain ⟨R₁, hR₁, hthm⟩ := theorem1_right L (c₀ / 4) (by positivity)
  obtain ⟨R₂, hpap⟩ := hpaper (c₀ / 4) (by positivity)
  let M : ℝ := max (max R₁ R₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpi_mem : Real.pi ∈ Icc (Real.pi / 2) Real.pi :=
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hnorm_M : ‖(M : ℂ)‖ = M := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
  have hb1 := (hthm (M : ℂ) (by rw [hnorm_M]; exact le_trans (le_max_left R₁ R₂) (le_max_left _ _))
    Real.pi hpi_mem).2
  have hb2 := hpap (M : ℂ) (by rw [hnorm_M]; exact le_trans (le_max_right R₁ R₂) (le_max_left _ _))
    Real.pi hpi_mem
  have htri := norm_sub_le (psi₂Right L (M : ℂ) Real.pi - psi₂RightAsymp L (M : ℂ) Real.pi)
    (psi₂Right L (M : ℂ) Real.pi - paperPsi2Right (M : ℂ) Real.pi)
  have hsub_eq : (psi₂Right L (M : ℂ) Real.pi - psi₂RightAsymp L (M : ℂ) Real.pi) -
      (psi₂Right L (M : ℂ) Real.pi - paperPsi2Right (M : ℂ) Real.pi) =
      -(psi₂RightAsymp L (M : ℂ) Real.pi - paperPsi2Right (M : ℂ) Real.pi) := by ring
  have hexp_eq : Real.exp (|(M : ℂ).im| * Real.pi) / ‖(M : ℂ)‖ = 1 / M := by
    simp [Complex.norm_real, abs_of_pos hM_pos]
  rw [hsub_eq, norm_neg, hdiff (M : ℂ) (Complex.ofReal_ne_zero.mpr hM_pos.ne')] at htri
  have hnorm_diff : ‖-((sigmaMinus L.σ : ℂ) * (L.m : ℂ) *
      ((Real.cos L.θ : ℂ) + (Real.sin L.θ : ℂ)) / (M : ℂ)) *
      Complex.sin (2 * (rho L.V (Real.pi / 2) : ℂ))‖ = c₀ / M := by
    have heq_sin : Complex.sin (2 * (rho L.V (Real.pi / 2) : ℂ)) =
        (Real.sin (2 * rho L.V (Real.pi / 2)) : ℂ) := by
      have h2 : (2 : ℂ) * (rho L.V (Real.pi / 2) : ℂ) =
          ((2 * rho L.V (Real.pi / 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h2, ← Complex.ofReal_sin]
    rw [heq_sin, norm_mul, norm_neg, norm_div]
    have heq_num : (sigmaMinus L.σ : ℂ) * (L.m : ℂ) *
        ((Real.cos L.θ : ℂ) + (Real.sin L.θ : ℂ)) =
        ((sigmaMinus L.σ * L.m * (Real.cos L.θ + Real.sin L.θ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq_num, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hM_pos, div_mul_eq_mul_div, ← abs_mul]
  rw [hnorm_diff] at htri
  rw [hexp_eq] at hb1 hb2
  have hle : c₀ / M ≤ (c₀ / 4) * (1 / M) + (c₀ / 4) * (1 / M) :=
    htri.trans (add_le_add hb1 hb2)
  have hcontra : c₀ ≤ c₀ / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hle hM_pos.le
    have h1 : c₀ / M * M = c₀ := div_mul_cancel₀ _ hM_pos.ne'
    have h2 : ((c₀ / 4) * (1 / M) + (c₀ / 4) * (1 / M)) * M = c₀ / 2 := by
      field_simp [hM_pos.ne']; ring
    linarith
  linarith

/-- Counterexample for equation (14) (`main.tex:457–461`):
Equation (14) writes `+(σ^- m / μ) (cos β - cos θ) sin θ sin(2ρ(π/2))`, which vanishes identically
whenever `θ = β`, whereas on `exampleProblem` (`θ = β = 1, σ = 2, m = 2, ρ(π/2) = -1`) the true
coefficient is `-(σ^- m / μ) cos(β - θ) sin(2ρ(π/2)) = (3/2) sin 2 / μ ≠ 0`. -/
theorem eq14_counterexample :
    let L := exampleProblem
    let paperDeltaAsymp (μ : ℂ) : ℂ :=
      (sigmaPlus L.σ : ℂ) * Complex.sin (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) +
        (sigmaMinus L.σ : ℂ) *
          Complex.sin ((2 * rho L.V (Real.pi / 2) + L.θ + L.β : ℝ) : ℂ) -
        ((sigmaPlus L.σ * L.m : ℝ) : ℂ) / μ *
          (Real.cos (L.θ + L.β) : ℂ) * Complex.sin (μ * (Real.pi : ℂ)) +
        ((sigmaMinus L.σ * L.m : ℝ) : ℂ) / μ *
          (((Real.cos L.β - Real.cos L.θ) * Real.sin L.θ *
            Real.sin (2 * rho L.V (Real.pi / 2)) : ℝ) : ℂ) -
        ((sigmaPlus L.σ * L.m ^ 2 * Real.pi : ℝ) : ℂ) / (2 * μ) *
          Complex.cos (μ * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ))
    ¬ (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (μ : ℂ), R ≤ ‖μ‖ →
        ‖characteristicFunction L μ - paperDeltaAsymp μ‖ ≤
          ε * (Real.exp (|μ.im| * Real.pi) / ‖μ‖)) := by
  intro L paperDeltaAsymp hpaper
  have hθβ : L.θ = L.β := by dsimp only [L]; rw [exampleProblem_theta, exampleProblem_beta]
  have hsm : sigmaMinus L.σ = 3 / 4 := by
    dsimp only [L]; rw [exampleProblem_sigma, sigmaMinus_def]; norm_num
  have hm2 : L.m = 2 := exampleProblem_m
  have hsin2_pos : 0 < Real.sin 2 :=
    Real.sin_pos_of_pos_of_lt_pi two_pos (by linarith [Real.pi_gt_three])
  let c₀ : ℝ := (3 / 2 : ℝ) * Real.sin 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hdiff : ∀ μ : ℂ, μ ≠ 0 →
      ‖characteristicFunctionAsymp L μ - paperDeltaAsymp μ‖ = c₀ / ‖μ‖ := by
    intro μ hμ
    have hid : characteristicFunctionAsymp L μ - paperDeltaAsymp μ =
        ((c₀ : ℝ) : ℂ) / μ := by
      rw [characteristicFunctionAsymp_def]
      dsimp only [paperDeltaAsymp, c₀]
      rw [hθβ, sub_self, Real.cos_zero, sub_self, zero_mul, zero_mul, Complex.ofReal_zero,
        mul_zero, exampleProblem_rho_half, hsm, hm2]
      have hs2 : Real.sin (2 * (-1)) = -Real.sin 2 := by
        rw [show (2 : ℝ) * (-1) = -2 by ring, Real.sin_neg]
      rw [hs2]
      push_cast; ring
    rw [hid, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀_pos]
  obtain ⟨R₁, hR₁, hthm⟩ := characteristicFunction_asymp L (c₀ / 4) (by positivity)
  obtain ⟨R₂, hpap⟩ := hpaper (c₀ / 4) (by positivity)
  let M : ℝ := max (max R₁ R₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnorm_M : ‖(M : ℂ)‖ = M := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
  have hb1 := hthm (M : ℂ) (by rw [hnorm_M]; exact le_trans (le_max_left R₁ R₂) (le_max_left _ _))
  have hb2 := hpap (M : ℂ) (by rw [hnorm_M]; exact le_trans (le_max_right R₁ R₂) (le_max_left _ _))
  have htri := norm_sub_le
    (characteristicFunction L (M : ℂ) - characteristicFunctionAsymp L (M : ℂ))
    (characteristicFunction L (M : ℂ) - paperDeltaAsymp (M : ℂ))
  have hsub_eq : (characteristicFunction L (M : ℂ) - characteristicFunctionAsymp L (M : ℂ)) -
      (characteristicFunction L (M : ℂ) - paperDeltaAsymp (M : ℂ)) =
      -(characteristicFunctionAsymp L (M : ℂ) - paperDeltaAsymp (M : ℂ)) := by ring
  rw [hsub_eq, norm_neg, hdiff (M : ℂ) (Complex.ofReal_ne_zero.mpr hM_pos.ne')] at htri
  have hexp_eq : Real.exp (|(M : ℂ).im| * Real.pi) / ‖(M : ℂ)‖ = 1 / M := by
    simp [Complex.norm_real, abs_of_pos hM_pos]
  rw [hnorm_M] at htri
  rw [hexp_eq] at hb1 hb2
  have hle : c₀ / M ≤ (c₀ / 4) * (1 / M) + (c₀ / 4) * (1 / M) := htri.trans (add_le_add hb1 hb2)
  have hcontra : c₀ ≤ c₀ / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hle hM_pos.le
    have h1 : c₀ / M * M = c₀ := div_mul_cancel₀ _ hM_pos.ne'
    have h2 : ((c₀ / 4) * (1 / M) + (c₀ / 4) * (1 / M)) * M = c₀ / 2 := by
      field_simp [hM_pos.ne']; ring
    linarith
  linarith

/-- Counterexample for the `o(1/n^2)` remainder in `μ_n⁻¹` (`main.tex:648–649`, following the
unnumbered `μ_n = μ_n^0 + o(1)` display at `main.tex:487–492`): on `exampleProblem`,
`eigenvalueShiftLimit exampleProblem 0 ≠ 0`, so every even-indexed eigenvalue branch `μ_{2k}`
satisfies `|2k · π (μ_{2k} - μ_{2k}^0) - E₀| → 0` and hence `n |μ_n - μ_n^0|` cannot converge
to `0` along even `n` (meaning `μ_n⁻¹` carries a nonzero `E_n / (n^2 π)` shift term). -/
theorem eq15_o_inv_n_counterexample :
    let L := exampleProblem
    ∃ (μ : ℕ → ℝ) (N₀ : ℕ) (C_eig : ℝ), 0 ≤ C_eig ∧
      (∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
        |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ)) ∧
      ¬ Tendsto (fun k : ℕ ↦ (2 * k : ℝ) * |μ (2 * k) - unperturbedEigenvalue L (2 * k)|)
        atTop (𝓝 0) := by
  intro L
  obtain ⟨N₀, _, C_eig, _, hC_pos, heig⟩ := eigenvalue_exists_unique_and_asymp L
  choose μ_int hμ_spec using fun (k : ℤ) hk ↦ (heig k hk).exists
  let μ : ℕ → ℝ := fun n ↦
    if hn : (N₀ : ℤ) ≤ |(n : ℤ)| then μ_int (n : ℤ) hn else 0
  have hμ_asymp : ∀ n ≥ N₀, IsEigenvalue L (μ n : ℂ) ∧
      |μ n - unperturbedEigenvalue L n| ≤ C_eig / (n : ℝ) := by
    intro n hn
    have hzn : (N₀ : ℤ) ≤ |(n : ℤ)| := by
      rw [abs_of_nonneg (Int.natCast_nonneg n)]; exact_mod_cast hn
    have hsp := hμ_spec (n : ℤ) hzn
    have hμeq : μ n = μ_int (n : ℤ) hzn := dite_eq_left hzn
    rw [hμeq]
    refine ⟨hsp.2.1, ?_⟩
    have hcast : |(↑(n : ℤ) : ℝ)| = (n : ℝ) := by simp
    rw [hcast] at hsp
    exact hsp.2.2
  refine ⟨μ, N₀, C_eig, hC_pos.le, hμ_asymp, fun hzero ↦ ?_⟩
  have hE0_ne : eigenvalueShiftLimit L 0 ≠ 0 := exampleProblem_shift_even
  have hE0_pos : 0 < |eigenvalueShiftLimit L 0| := abs_pos.mpr hE0_ne
  obtain ⟨N₁, _, hN₁⟩ := eigenvalue_second_order_asymp L hC_pos.le hμ_asymp
    (|eigenvalueShiftLimit L 0| / 4) (by positivity)
  have hmul_zero : Tendsto (fun k : ℕ ↦ ((2 * k : ℝ) * Real.pi) *
      |μ (2 * k) - unperturbedEigenvalue L (2 * k)|) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ ((2 * k : ℝ) * Real.pi) *
        |μ (2 * k) - unperturbedEigenvalue L (2 * k)|) =
        fun k : ℕ ↦ Real.pi * ((2 * (k : ℝ)) *
          |μ (2 * k) - unperturbedEigenvalue L (2 * k)|) := by
      ext k; ring
    rw [heq]
    simpa using (tendsto_const_nhds (x := Real.pi)).mul hzero
  rw [Metric.tendsto_atTop] at hmul_zero
  obtain ⟨K, hK⟩ := hmul_zero (|eigenvalueShiftLimit L 0| / 4) (by positivity)
  let k := max K (max N₁ 1)
  have hk_K : K ≤ k := le_max_left K _
  have hk_N1 : N₁ ≤ 2 * k := le_trans (le_trans (le_max_left N₁ 1) (le_max_right K _)) (by omega)
  have h2 := hN₁ (2 * k) hk_N1
  rw [(nodal_even_coeffs L k).2.2.1] at h2
  have h1 := hK k hk_K
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))] at h1
  have hrev := abs_sub_abs_le_abs_sub
    (eigenvalueShiftLimit L 0)
    ((2 * (k : ℝ)) * Real.pi * (μ (2 * k) - unperturbedEigenvalue L (2 * k)))
  rw [abs_sub_comm] at hrev
  have habs_eq : |(2 * (k : ℝ)) * Real.pi * (μ (2 * k) - unperturbedEigenvalue L (2 * k))| =
      (2 * (k : ℝ)) * Real.pi * |μ (2 * k) - unperturbedEigenvalue L (2 * k)| := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
  have hcast_n : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  have hcast_z : ((2 * k : ℕ) : ℤ) = (2 * (k : ℤ) : ℤ) := by push_cast; ring
  rw [hcast_n] at h2
  have h2' : |2 * (k : ℝ) * Real.pi * (μ (2 * k) - unperturbedEigenvalue L (2 * ↑k)) -
      eigenvalueShiftLimit L 0| ≤ |eigenvalueShiftLimit L 0| / 4 := by
    simpa [hcast_z] using h2
  linarith [hrev, habs_eq, h1, h2']

/-- Counterexample for Lemma 1 without the same-quadrant hypothesis (`main.tex:495–501`):
On `oppositeQuadrantProblem` (`V = 0, σ = 1, m = 0, θ = π/4, β = 3π/4`), the exact eigenfunctions
have eigenvalues `μ_n = n - 1/2` (`n ≥ 1`), and `ψ₁(x, μ_n) = cos((n - 1/2)x - π/4)` vanishes at
`x = (k + 3/4)π / (n - 1/2)` only for `k = 0, ..., n - 2`, giving `n - 1` nodes in `[0, π]`
instead of `n` (in particular, zero nodes when `n = 1`). -/
theorem lemma1_opposite_quadrant_counterexample :
    let L := oppositeQuadrantProblem
    (L.θ ∈ Ioo (0 : ℝ) Real.pi ∧ L.β ∈ Ioo (0 : ℝ) Real.pi) ∧
    (∀ n : ℕ, 1 ≤ n →
      let μₙ : ℝ := (n : ℝ) - 1 / 2
      IsEigenvalue L (μₙ : ℂ) ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi,
        psi₁ L (μₙ : ℂ) x = 0 ↔
          ∃ k : Fin (n - 1),
            x = ((k : ℝ) + 3 / 4) * Real.pi / ((n : ℝ) - 1 / 2))) ∧
    (∀ x ∈ Icc (0 : ℝ) Real.pi, psi₁ L ((1 - 1 / 2 : ℝ) : ℂ) x ≠ 0) := by
  intro L
  have hθ : L.θ ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨by dsimp only [L, oppositeQuadrantProblem]; positivity,
     by dsimp only [L, oppositeQuadrantProblem]; linarith [Real.pi_pos]⟩
  have hβ : L.β ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨by dsimp only [L, oppositeQuadrantProblem]; positivity,
     by dsimp only [L, oppositeQuadrantProblem]; linarith [Real.pi_pos]⟩
  have hpsi_trig : ∀ (μ : ℂ) (x : ℝ), x ∈ Icc (0 : ℝ) Real.pi →
      psi₁ L μ x = Complex.cos (μ * (x : ℂ) - (L.θ : ℂ)) ∧
      psi₂ L μ x = Complex.sin (μ * (x : ℂ) - (L.θ : ℂ)) := by
    intro μ x hx
    let cL : ℝ → ℂ := fun t ↦ Complex.cos (μ * (t : ℂ) - (L.θ : ℂ))
    let sL : ℝ → ℂ := fun t ↦ Complex.sin (μ * (t : ℂ) - (L.θ : ℂ))
    have hV0 : ∀ t, L.V t = 0 := fun _ ↦ rfl
    have hm0 : L.m = 0 := rfl
    have hσ1 : L.σ = 1 := rfl
    have hder : ∀ (s : Set ℝ) (t : ℝ),
        HasDerivWithinAt cL (((L.V t - L.m : ℝ) : ℂ) * sL t - μ * sL t) s t ∧
        HasDerivWithinAt sL (μ * cL t - ((L.V t + L.m : ℝ) : ℂ) * cL t) s t := by
      intro s t
      have ha : HasDerivAt (fun r : ℝ ↦ μ * (r : ℂ) - (L.θ : ℂ)) μ t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul μ).sub_const (L.θ : ℂ)
      have hc := (Complex.hasDerivAt_cos (μ * (t : ℂ) - (L.θ : ℂ))).scomp t ha
      have hs := (Complex.hasDerivAt_sin (μ * (t : ℂ) - (L.θ : ℂ))).scomp t ha
      rw [smul_eq_mul, mul_comm, neg_mul] at hc
      rw [smul_eq_mul, mul_comm] at hs
      simp only [hV0, hm0, sub_zero, add_zero, Complex.ofReal_zero, zero_mul, zero_sub]
      exact ⟨hc.hasDerivWithinAt.congr_deriv (by ring),
        hs.hasDerivWithinAt.congr_deriv (by ring)⟩
    have hsol : IsDiracSolution L μ cL sL cL sL := by
      refine ⟨?_, ?_, ?_, ?_, fun t _ ↦ hder _ t, fun t _ ↦ hder _ t, ?_, ?_⟩
      · exact (Complex.continuous_cos.comp ((continuous_const.mul Complex.continuous_ofReal).sub
          continuous_const)).continuousOn
      · exact (Complex.continuous_sin.comp ((continuous_const.mul Complex.continuous_ofReal).sub
          continuous_const)).continuousOn
      · exact (Complex.continuous_cos.comp ((continuous_const.mul Complex.continuous_ofReal).sub
          continuous_const)).continuousOn
      · exact (Complex.continuous_sin.comp ((continuous_const.mul Complex.continuous_ofReal).sub
          continuous_const)).continuousOn
      · simp [hσ1]
      · simp [hσ1]
    have hc0 : cL 0 = (Real.cos L.θ : ℂ) := by
      simp [cL, Complex.cos_neg, Complex.ofReal_cos]
    have hs0 : sL 0 = -(Real.sin L.θ : ℂ) := by
      simp [sL, Complex.sin_neg, Complex.ofReal_sin]
    obtain ⟨hL, hR⟩ := psi_unique L μ hsol hc0 hs0
    by_cases hlt : x < Real.pi / 2
    · rw [psi₁_of_lt_half_pi L μ hlt, psi₂_of_lt_half_pi L μ hlt]
      exact ⟨(hL x ⟨hx.1, hlt.le⟩).1.symm, (hL x ⟨hx.1, hlt.le⟩).2.symm⟩
    · have hge : Real.pi / 2 ≤ x := not_lt.mp hlt
      rw [psi₁_of_half_pi_le L μ hge, psi₂_of_half_pi_le L μ hge]
      exact ⟨(hR x ⟨hge, hx.2⟩).1.symm, (hR x ⟨hge, hx.2⟩).2.symm⟩
  have hmain : ∀ n : ℕ, 1 ≤ n →
      let μₙ : ℝ := (n : ℝ) - 1 / 2
      IsEigenvalue L (μₙ : ℂ) ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi,
        psi₁ L (μₙ : ℂ) x = 0 ↔
          ∃ k : Fin (n - 1),
            x = ((k : ℝ) + 3 / 4) * Real.pi / ((n : ℝ) - 1 / 2)) := by
    intro n hn μₙ
    have hμ_pos : 0 < μₙ := by
      dsimp only [μₙ]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    refine ⟨?_, ?_⟩
    · rw [← characteristicFunction_eq_zero_iff_isEigenvalue]
      change (Real.sin L.β : ℂ) * psi₁ L (μₙ : ℂ) Real.pi +
        (Real.cos L.β : ℂ) * psi₂ L (μₙ : ℂ) Real.pi = 0
      obtain ⟨h1, h2⟩ := hpsi_trig (μₙ : ℂ) Real.pi ⟨Real.pi_pos.le, le_rfl⟩
      rw [h1, h2]
      have harg : (Real.sin L.β : ℂ) * Complex.cos ((μₙ : ℂ) * (Real.pi : ℂ) - (L.θ : ℂ)) +
          (Real.cos L.β : ℂ) * Complex.sin ((μₙ : ℂ) * (Real.pi : ℂ) - (L.θ : ℂ)) =
          Complex.sin ((μₙ : ℂ) * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ)) := by
        rw [Complex.sin_add, Complex.ofReal_cos, Complex.ofReal_sin]; ring
      rw [harg]
      have hθβ : μₙ * Real.pi - L.θ + L.β = (n : ℝ) * Real.pi := by
        dsimp only [μₙ, L, oppositeQuadrantProblem]; ring
      have harg2 : (μₙ : ℂ) * (Real.pi : ℂ) - (L.θ : ℂ) + (L.β : ℂ) =
          (((n : ℝ) * Real.pi : ℝ) : ℂ) := by
        simpa [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul] using
          congrArg Complex.ofReal hθβ
      rw [harg2, ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero]
    · intro x hx
      rw [(hpsi_trig (μₙ : ℂ) x hx).1]
      have hθ4 : L.θ = Real.pi / 4 := rfl
      have hreal : Complex.cos ((μₙ : ℂ) * (x : ℂ) - (L.θ : ℂ)) =
          (Real.cos (μₙ * x - Real.pi / 4) : ℂ) := by
        rw [hθ4, Complex.ofReal_cos]; push_cast; ring
      rw [hreal, Complex.ofReal_eq_zero, Real.cos_eq_zero_iff]
      constructor
      · rintro ⟨m, hm⟩
        have hm_lo : 0 ≤ m := by
          have hx0 : 0 ≤ μₙ * x := mul_nonneg hμ_pos.le hx.1
          have hm1 : (-3 / 4 : ℝ) * Real.pi ≤ (m : ℝ) * Real.pi := by
            linarith [Real.pi_pos]
          have hm_neg1 : (-1 : ℝ) * Real.pi < (m : ℝ) * Real.pi := by
            linarith [Real.pi_pos]
          have h1 : (-1 : ℝ) < (m : ℝ) := by
            by_contra hle
            have : (m : ℝ) ≤ -1 := not_lt.mp hle
            have : (m : ℝ) * Real.pi ≤ (-1 : ℝ) * Real.pi :=
              mul_le_mul_of_nonneg_right this Real.pi_pos.le
            linarith
          have h2 : (-1 : ℤ) < m := Int.cast_lt.mp (by exact_mod_cast h1)
          omega
        have hm_hi : m < (n - 1 : ℤ) := by
          have hpi : μₙ * x - Real.pi / 4 ≤ ((n : ℝ) - 1 / 2) * Real.pi - Real.pi / 4 := by
            have := mul_le_mul_of_nonneg_left hx.2 hμ_pos.le
            dsimp only [μₙ] at this ⊢; linarith
          have h1 : (m : ℝ) < ((n : ℤ) - 1 : ℤ) := by
            push_cast
            nlinarith [Real.pi_pos, hm, hpi]
          exact Int.cast_lt.mp h1
        refine ⟨⟨m.toNat, by omega⟩, ?_⟩
        have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_lo
        rw [hcast]
        have heq_mul : μₙ * x = ((m : ℝ) + 3 / 4) * Real.pi := by linarith
        dsimp only [μₙ] at heq_mul ⊢
        rw [← heq_mul, mul_div_cancel_left₀ _ hμ_pos.ne']
      · rintro ⟨k, rfl⟩
        refine ⟨(k : ℤ), ?_⟩
        have hval : μₙ * (((k : ℝ) + 3 / 4) * Real.pi / ((n : ℝ) - 1 / 2)) - Real.pi / 4 =
            ((k : ℝ) + 3 / 4) * Real.pi - Real.pi / 4 := by
          dsimp only [μₙ]
          have hne : (n : ℝ) - 1 / 2 ≠ 0 := hμ_pos.ne'
          rw [mul_div_cancel₀ _ hne]
        rw [hval]
        push_cast
        ring
  refine ⟨⟨hθ, hβ⟩, hmain, fun x hx h0 ↦ ?_⟩
  have heq := (hmain 1 le_rfl).2 x hx
  have h1 : ((1 : ℕ) : ℝ) - 1 / 2 = (1 - 1 / 2 : ℝ) := by norm_num
  rw [h1] at heq
  rw [heq] at h0
  rcases h0 with ⟨k, _⟩
  exact Fin.elim0 k

/-- Counterexample for Lemma 1 left-branch asymptotic formula (`main.tex:504–512, 721–730`):
The paper prints `-cot θ / n`, `+m cot θ / n^2`, and `+m^2 x csc^2 θ / (2 n^2)` (and omits `E_n`),
whereas on `exampleProblem` (`θ = β = 1, σ = 2, m = 2`) the true left-branch shifts are
`θ - π/2 = 1 - π/2 ≠ -cot 1`, `m sin θ cos θ = 2 sin 1 cos 1 ≠ 2 cot 1`, and
`m^2 / 2 = 2 ≠ 2 csc^2 1`. -/
theorem lemma1_left_asymp_counterexample :
    let L := exampleProblem
    (L.θ - Real.pi / 2 ≠ -1 / Real.tan L.θ) ∧
    (L.m * Real.sin L.θ * Real.cos L.θ ≠ L.m / Real.tan L.θ) ∧
    (L.m ^ 2 / 2 ≠ L.m ^ 2 / (2 * Real.sin L.θ ^ 2)) := by
  intro L
  have hθ1 : L.θ = 1 := exampleProblem_theta
  have hm2 : L.m = 2 := exampleProblem_m
  have hsin_pos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one
    (by linarith [Real.pi_gt_three])
  have hcos_pos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsin_lt1 : Real.sin 1 < 1 := by
    have := (Real.sin_sq_add_cos_sq 1)
    nlinarith [sq_pos_of_pos hcos_pos, hsin_pos]
  refine ⟨?_, ?_, ?_⟩
  · rw [hθ1]
    have hsin_upper : Real.sin 1 < 6 / 7 := sin_one_lt_six_sevenths
    have hcos_gt_half : (1 / 2 : ℝ) < Real.cos 1 := one_half_lt_cos_one
    have hcot_upper : -1 / Real.tan 1 < -7 / 12 := by
      rw [Real.tan_eq_sin_div_cos, neg_div, div_div_eq_mul_div, one_mul,
        neg_div', div_lt_iff₀ hsin_pos]
      nlinarith
    have hpi_lt : Real.pi < 126 / 40 := by
      have := Real.pi_lt_d2
      linarith
    have hleft_gt : -7 / 12 < 1 - Real.pi / 2 := by linarith
    intro heq
    linarith
  · rw [hθ1, hm2, Real.tan_eq_sin_div_cos]
    intro heq
    have h1 : (2 : ℝ) * Real.sin 1 * Real.cos 1 = 2 / (Real.sin 1 / Real.cos 1) := heq
    have h2 : (2 : ℝ) * Real.sin 1 ^ 2 * Real.cos 1 = 2 * Real.cos 1 := by
      rw [div_div_eq_mul_div] at h1
      have := mul_right_cancel₀ hcos_pos.ne' (by field_simp [hsin_pos.ne'] at h1 ⊢; linarith :
        (2 * Real.sin 1 ^ 2) * Real.cos 1 = (2 : ℝ) * Real.cos 1)
      nlinarith
    have h3 : Real.sin 1 ^ 2 = 1 := by nlinarith [hcos_pos]
    nlinarith [sq_pos_of_pos hcos_pos, Real.sin_sq_add_cos_sq 1]
  · rw [hθ1, hm2]
    intro heq
    have h1 : Real.sin 1 ^ 2 = 1 := by
      field_simp [hsin_pos.ne'] at heq
      linarith
    nlinarith [sq_pos_of_pos hcos_pos, Real.sin_sq_add_cos_sq 1]

/-- Counterexample for Lemma 1 right-branch asymptotic formula (`main.tex:514–548, 612–616,
723–746`): the paper writes `+σ^- (-1)^n sin(...)` in `T₁*`, `-.../T₁*` instead of
`arctan(C₁*/T₁*)`, omits `E_n`, and corrupts `T₂*, M*`. On `exampleProblem`, the paper's
right-branch `T₁*_paper(0) = 1/2 sin 1` differs from true `T₁*(0) = 2 sin 1`, and the paper's
`1/n` shift `paperC1 / paperT1Star0 = -4 cot 1` differs from true `arctan(C₁*(0)/T₁*(0)) = 1 - π/2`,
which also differs from `C₁*(0)/T₁*(0)) = -cot 1`. -/
theorem lemma1_right_asymp_counterexample :
    let L := exampleProblem
    let paperT1Star0 : ℝ := sigmaPlus L.σ * Real.sin L.θ +
      sigmaMinus L.σ * Real.sin (L.β - Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2))
    let paperC1 : ℝ := -sigmaPlus L.σ * Real.cos L.θ -
      sigmaMinus L.σ * Real.cos (L.β - Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2))
    (nodalT1Star L 0 ≠ paperT1Star0) ∧
    (Real.arctan (nodalC1Star L 0 / nodalT1Star L 0) ≠ paperC1 / paperT1Star0) ∧
    (Real.arctan (nodalC1Star L 0 / nodalT1Star L 0) ≠ nodalC1Star L 0 / nodalT1Star L 0) := by
  intro L paperT1Star0 paperC1
  have hθ1 : L.θ = 1 := exampleProblem_theta
  have hβ1 : L.β = 1 := exampleProblem_beta
  have hsp : sigmaPlus L.σ = 5 / 4 := by
    dsimp only [L]; rw [exampleProblem_sigma, sigmaPlus_def]; norm_num
  have hsm : sigmaMinus L.σ = 3 / 4 := by
    dsimp only [L]; rw [exampleProblem_sigma, sigmaMinus_def]; norm_num
  have hsin_pos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one
    (by linarith [Real.pi_gt_three])
  have hcos_pos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsin_le : Real.sin 1 ≤ 1 := Real.sin_le_one 1
  have hT1_true : nodalT1Star L 0 = 2 * Real.sin 1 := by
    rw [nodalT1Star_def, exampleProblem_gamma_zero, Real.arcsin_zero, exampleProblem_rho_half,
      hθ1, hβ1, pow_zero, mul_one]
    have harg1 : (1 : ℝ) - 1 * 0 + 2 * (-1) = -1 := by ring
    rw [harg1, Real.sin_neg, hsp, hsm]; ring
  have hT1_pap : paperT1Star0 = 1 / 2 * Real.sin 1 := by
    dsimp only [paperT1Star0]
    rw [exampleProblem_gamma_zero, Real.arcsin_zero, exampleProblem_rho_half, hθ1, hβ1, sub_zero]
    have harg : (1 : ℝ) + 2 * (-1) = -1 := by ring
    rw [harg, Real.sin_neg, hsp, hsm]; ring
  have hC1_val : nodalC1Star L 0 = -2 * Real.cos 1 := by
    rw [nodalC1Star_def, exampleProblem_gamma_zero, Real.arcsin_zero, exampleProblem_rho_half,
      hθ1, hβ1, pow_zero, mul_one]
    have harg1 : (1 : ℝ) - 1 * 0 + 2 * (-1) = -1 := by ring
    rw [harg1, Real.cos_neg, hsp, hsm]; ring
  have hC1_pap : paperC1 = -2 * Real.cos 1 := by
    dsimp only [paperC1]
    rw [exampleProblem_gamma_zero, Real.arcsin_zero, exampleProblem_rho_half, hθ1, hβ1, sub_zero]
    have harg : (1 : ℝ) + 2 * (-1) = -1 := by ring
    rw [harg, Real.cos_neg, hsp, hsm]; ring
  have harc : Real.arctan (nodalC1Star L 0 / nodalT1Star L 0) = 1 - Real.pi / 2 := by
    rw [hC1_val, hT1_true]
    have hdiv : (-2 * Real.cos 1) / (2 * Real.sin 1) = Real.tan (1 - Real.pi / 2) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
      field_simp [hsin_pos.ne']
    rw [hdiv]
    exact Real.arctan_tan (by linarith [Real.pi_lt_four]) (by linarith [Real.pi_gt_three])
  have hcot_eq : nodalC1Star L 0 / nodalT1Star L 0 = -1 / Real.tan 1 := by
    rw [hC1_val, hT1_true, Real.tan_eq_sin_div_cos]
    field_simp [hsin_pos.ne', hcos_pos.ne']
  have h3 := lemma1_left_asymp_counterexample.1
  have h3' : 1 - Real.pi / 2 ≠ -1 / Real.tan 1 := by
    rwa [exampleProblem_theta] at h3
  refine ⟨?_, ?_, ?_⟩
  · rw [hT1_true, hT1_pap]
    intro h; linarith
  · rw [harc, hC1_pap, hT1_pap]
    have hcos_lower : 1 / 2 < Real.cos 1 := one_half_lt_cos_one
    have hbnd : (-2 * Real.cos 1) / (1 / 2 * Real.sin 1) < -2 := by
      rw [div_lt_iff₀ (mul_pos (by positivity) hsin_pos)]
      nlinarith
    have hright : -1 < 1 - Real.pi / 2 := by linarith [Real.pi_lt_four]
    intro heq
    linarith
  · rw [harc, hcot_eq]
    exact h3'

/-- Counterexample for Theorem 3's formula `θ = arccot(-Φ₁(0))` (`main.tex:773`):
On `exampleProblem` (`θ = 1`), true `Φ₁(0) = 1 - π/2`, so
`arccot(-(1 - π/2)) = π/2 - arctan(π/2 - 1) ≠ 1`. -/
theorem theorem3_theta_counterexample :
    let L := exampleProblem
    (Real.pi / 2 - Real.arctan (-(phi1 L 0)) ≠ L.θ) := by
  intro L
  have hphi : phi1 L 0 = 1 - Real.pi / 2 := by
    simpa [Real.sin_zero] using example1.2.2.2.2.1 0
  have hθ1 : L.θ = 1 := exampleProblem_theta
  rw [hphi, hθ1]
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have harg_pos : 0 < -(1 - Real.pi / 2) := by linarith
  have harc_lt : Real.arctan (-(1 - Real.pi / 2)) < -(1 - Real.pi / 2) := by
    have htan := Real.arctan_lt_pi_div_two (-(1 - Real.pi / 2))
    have hpos_arc : 0 < Real.arctan (-(1 - Real.pi / 2)) := Real.arctan_pos.mpr harg_pos
    have hder : ∀ u ∈ Icc (0 : ℝ) (Real.arctan (-(1 - Real.pi / 2))),
        HasDerivAt Real.tan (1 / Real.cos u ^ 2) u := fun u hu ↦ by
      have hcu : u < Real.pi / 2 := lt_of_le_of_lt hu.2 htan
      have hneg : -(Real.pi / 2) < u := by linarith [hu.1, Real.pi_pos]
      exact Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ⟨hneg, hcu⟩).ne'
    have hgap : 0 < ∫ u in (0 : ℝ)..Real.arctan (-(1 - Real.pi / 2)), (1 / Real.cos u ^ 2 - 1) := by
      refine intervalIntegral.integral_pos hpos_arc ?_ (fun u hu ↦ ?_) ?_
      · exact (continuousOn_const.div (Real.continuous_cos.continuousOn.pow 2)
          fun v (hv : v ∈ Icc (0 : ℝ) (Real.arctan (-(1 - Real.pi / 2)))) ↦
            pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [hv.1, Real.pi_pos],
              lt_of_le_of_lt hv.2 htan⟩).ne').sub continuousOn_const
      · have hcu_pos : 0 < Real.cos u :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], lt_of_le_of_lt hu.2 htan⟩
        have hcu_le : Real.cos u ≤ 1 := Real.cos_le_one u
        have hsq : Real.cos u ^ 2 ≤ 1 := by nlinarith
        rw [sub_nonneg, le_div_iff₀ (sq_pos_of_pos hcu_pos), one_mul]
        exact hsq
      · refine ⟨Real.arctan (-(1 - Real.pi / 2)), ⟨hpos_arc.le, le_rfl⟩, ?_⟩
        have hc_lt1 : Real.cos (Real.arctan (-(1 - Real.pi / 2))) < 1 := by
          have := Real.sin_sq_add_cos_sq (Real.arctan (-(1 - Real.pi / 2)))
          have hs_pos : 0 < Real.sin (Real.arctan (-(1 - Real.pi / 2))) :=
            Real.sin_pos_of_pos_of_lt_pi hpos_arc (by linarith [htan, Real.pi_pos])
          nlinarith [sq_pos_of_pos hs_pos]
        have hc_pos : 0 < Real.cos (Real.arctan (-(1 - Real.pi / 2))) := Real.cos_arctan_pos _
        have hsq : Real.cos (Real.arctan (-(1 - Real.pi / 2))) ^ 2 < 1 := by nlinarith
        rw [sub_pos, lt_div_iff₀ (sq_pos_of_pos hc_pos), one_mul]
        exact hsq
    have hftc : Real.tan (Real.arctan (-(1 - Real.pi / 2))) - Real.tan 0 =
        ∫ u in (0 : ℝ)..Real.arctan (-(1 - Real.pi / 2)), (1 / Real.cos u ^ 2) := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
        (a := 0) (b := Real.arctan (-(1 - Real.pi / 2))) hpos_arc
        (fun u hu ↦ hder u ⟨hu.1.le, hu.2.le⟩) ?_ ?_ ?_).symm
      · exact (continuousOn_const.div (Real.continuous_cos.continuousOn.pow 2) fun u hu ↦ by
          rw [uIcc_of_le hpos_arc.le] at hu
          exact pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos],
            lt_of_le_of_lt hu.2 htan⟩).ne').intervalIntegrable
      · exact (Real.continuousAt_tan.mpr (by rw [Real.cos_zero]; norm_num)).continuousWithinAt
      · exact (Real.continuousAt_tan.mpr (Real.cos_arctan_pos _).ne').continuousWithinAt
    have hlin : ∫ u in (0 : ℝ)..Real.arctan (-(1 - Real.pi / 2)), (1 / Real.cos u ^ 2 - 1) =
        (∫ u in (0 : ℝ)..Real.arctan (-(1 - Real.pi / 2)), (1 / Real.cos u ^ 2)) -
          (∫ u in (0 : ℝ)..Real.arctan (-(1 - Real.pi / 2)), (1 : ℝ)) := by
      refine intervalIntegral.integral_sub ?_ intervalIntegrable_const
      exact (continuousOn_const.div (Real.continuous_cos.continuousOn.pow 2) fun u hu ↦ by
        rw [uIcc_of_le hpos_arc.le] at hu
        exact pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos],
          lt_of_le_of_lt hu.2 htan⟩).ne').intervalIntegrable
    rw [Real.tan_zero, sub_zero, Real.tan_arctan] at hftc
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hlin
    linarith
  linarith

/-- Counterexample for Theorem 3's mass formula and `θ = π/2` uniqueness (`main.tex:761–784`):
1. On `exampleProblem` (`θ = 1, m = 2, γ₀ = 0`), the paper's formula yields
   `2 sin 1 cos 1 / (π/2 - 1) ≠ 2`;
2. Even with exact `Φ₁, Φ₂, Ψ₁`, `m` is NOT uniquely determined when `θ = π/2`:
   `halfPiMassProblem 1` and `halfPiMassProblem (-1)` have identical `Φ₁`, `Φ₂`, and `Ψ₁` on
   `(0, π/2)`, yet distinct masses `1 ≠ -1`. -/
theorem theorem3_m_counterexample :
    let L := exampleProblem
    let γ₀ := phi2 L Real.pi + phi1 L (Real.pi / 2) - phi2 L (Real.pi / 2) - phi1 L 0
    ((phi1 L 0 * γ₀ + Real.pi * psi1Limit L 0) / (-Real.pi * phi1 L 0) ≠ L.m) ∧
    (let L₁ := halfPiMassProblem 1
     let L₂ := halfPiMassProblem (-1)
     L₁.θ = Real.pi / 2 ∧ L₁.m ≠ L₂.m ∧
     (∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2), phi L₁ x = phi L₂ x) ∧
     (∀ x ∈ Ioo (Real.pi / 2) Real.pi, phi L₁ x = phi L₂ x) ∧
     (∀ x ∈ Ioo (0 : ℝ) (Real.pi / 2), psiLimit L₁ x = psiLimit L₂ x)) := by
  intro L γ₀
  refine ⟨?_, ?_⟩
  · have hγ : γ₀ = 0 := by
      dsimp only [γ₀]
      rw [← (theorem3 L).2.1]
      exact example1.2.2.2.1
    have hphi0 : phi1 L 0 = 1 - Real.pi / 2 := by
      simpa [Real.sin_zero] using example1.2.2.2.2.1 0
    have hpsi0 : psi1Limit L 0 = 2 * Real.sin 1 * Real.cos 1 := by
      rw [psi1Limit_def, example1.2.2.2.1, rho_zero, exampleProblem_theta, exampleProblem_m]
      ring
    have hm2 : L.m = 2 := exampleProblem_m
    have hden_ne : -Real.pi * (1 - Real.pi / 2) ≠ 0 := by
      have := Real.pi_gt_three
      nlinarith
    rw [hγ, hphi0, hpsi0, hm2, mul_zero, zero_add]
    intro heq
    have hmul : Real.pi * (2 * Real.sin 1 * Real.cos 1) = 2 * (-Real.pi * (1 - Real.pi / 2)) := by
      rw [div_eq_iff hden_ne] at heq; linarith
    have hsin_le : Real.sin 1 < 6 / 7 := sin_one_lt_six_sevenths
    have hcos_lt : Real.cos 1 ≤ 13 / 24 := cos_one_le_thirteen_twentyfourths
    have hsin_pos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one
      (by linarith [Real.pi_gt_three])
    have hcos_pos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hsc_lt : 2 * Real.sin 1 * Real.cos 1 < 1 := by nlinarith
    have hrhs_gt : Real.pi < 2 * (-Real.pi * (1 - Real.pi / 2)) := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      nlinarith
    have hlhs_lt : Real.pi * (2 * Real.sin 1 * Real.cos 1) < Real.pi := by nlinarith [Real.pi_pos]
    linarith
  · intro L₁ L₂
    have hθ1 : L₁.θ = Real.pi / 2 := rfl
    have hθ2 : L₂.θ = Real.pi / 2 := rfl
    have hβ1 : L₁.β = Real.pi / 2 := rfl
    have hβ2 : L₂.β = Real.pi / 2 := rfl
    have hσ1 : L₁.σ = 1 := rfl
    have hσ2 : L₂.σ = 1 := rfl
    have hm_ne : L₁.m ≠ L₂.m := by dsimp only [L₁, L₂, halfPiMassProblem]; norm_num
    have hρ1 : ∀ x, rho L₁.V x = 0 := fun x ↦ by dsimp only [L₁, halfPiMassProblem, rho]; simp
    have hρ2 : ∀ x, rho L₂.V x = 0 := fun x ↦ by dsimp only [L₂, halfPiMassProblem, rho]; simp
    have hγ1 : gammaParam L₁ = 0 := by
      rw [gammaParam_def, hσ1]; simp [sigmaMinus]
    have hγ2 : gammaParam L₂ = 0 := by
      rw [gammaParam_def, hσ2]; simp [sigmaMinus]
    have hγE1 : gammaShiftEven L₁ = 0 := by
      rw [gammaShiftEven_def, gammaShift_def, hγ1, hθ1, hβ1]; simp
    have hγE2 : gammaShiftEven L₂ = 0 := by
      rw [gammaShiftEven_def, gammaShift_def, hγ2, hθ2, hβ2]; simp
    have hT1_1 : nodalT1Star L₁ 0 = 1 := by
      rw [nodalT1Star_def, hσ1, hθ1]; simp [sigmaPlus, sigmaMinus]
    have hT1_2 : nodalT1Star L₂ 0 = 1 := by
      rw [nodalT1Star_def, hσ2, hθ2]; simp [sigmaPlus, sigmaMinus]
    have hC1_1 : nodalC1Star L₁ 0 = 0 := by
      rw [nodalC1Star_def, hσ1, hθ1]; simp [sigmaPlus, sigmaMinus]
    have hC1_2 : nodalC1Star L₂ 0 = 0 := by
      rw [nodalC1Star_def, hσ2, hθ2]; simp [sigmaPlus, sigmaMinus]
    have hE1 : eigenvalueShiftLimit L₁ 0 = L₁.m ^ 2 * Real.pi / 2 := by
      rw [eigenvalueShiftLimit_def, hγ1, hσ1, hθ1, hβ1]
      have hsp1 : sigmaPlus (1 : ℝ) = 1 := by simp [sigmaPlus]
      have hsm1 : sigmaMinus (1 : ℝ) = 0 := by simp [sigmaMinus]
      rw [hsp1, hsm1]
      simp
    have hE2 : eigenvalueShiftLimit L₂ 0 = L₂.m ^ 2 * Real.pi / 2 := by
      rw [eigenvalueShiftLimit_def, hγ2, hσ2, hθ2, hβ2]
      have hsp1 : sigmaPlus (1 : ℝ) = 1 := by simp [sigmaPlus]
      have hsm1 : sigmaMinus (1 : ℝ) = 0 := by simp [sigmaMinus]
      rw [hsp1, hsm1]
      simp
    have hphi1_L : ∀ x, phi1 L₁ x = 0 := fun x ↦ by
      rw [phi1_def, hρ1, hγE1, hθ1]; ring
    have hphi1_R : ∀ x, phi1 L₂ x = 0 := fun x ↦ by
      rw [phi1_def, hρ2, hγE2, hθ2]; ring
    have hphi2_L : ∀ x, phi2 L₁ x = 0 := fun x ↦ by
      rw [phi2_def, hρ1, hγE1, hC1_1, hT1_1]; simp
    have hphi2_R : ∀ x, phi2 L₂ x = 0 := fun x ↦ by
      rw [phi2_def, hρ2, hγE2, hC1_2, hT1_2]; simp
    have hpsi1_L : ∀ x, psi1Limit L₁ x = 0 := fun x ↦ by
      rw [psi1Limit_def, hγE1, hE1, hθ1, Real.cos_pi_div_two]
      field_simp [Real.pi_ne_zero]
      ring
    have hpsi1_R : ∀ x, psi1Limit L₂ x = 0 := fun x ↦ by
      rw [psi1Limit_def, hγE2, hE2, hθ2, Real.cos_pi_div_two]
      field_simp [Real.pi_ne_zero]
      ring
    refine ⟨hθ1, hm_ne, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [phi_of_lt_half_pi L₁ hx.2, phi_of_lt_half_pi L₂ hx.2, hphi1_L, hphi1_R]
    · rw [phi_of_half_pi_lt L₁ hx.1, phi_of_half_pi_lt L₂ hx.1, hphi2_L, hphi2_R]
    · have hp1 : psiLimit L₁ x = psi1Limit L₁ x := ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h
      have hp2 : psiLimit L₂ x = psi1Limit L₂ x := ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h
      rw [hp1, hp2, hpsi1_L, hpsi1_R]

/-- Counterexample for Example 1 (`main.tex:794–830`):
On `exampleProblem` (`V(x) = -cos x, θ = 1, β = 1, σ = 2, m = 2`), the paper claims
`Φ₂(x) = -sin x - 4 cot 1`, `Ψ₁(x) = 2 cot 1 + 2 x csc^2 1`, and
`Ψ₂(x) = 20 cot 1 + 12 cos 1 cot 1 + 12 π cot^2 1 - 3 sin 1 - 3 π + 8 x csc^2 1`, all of which
differ from the true limits `phi2 L x = -sin x + (1 - π/2)`, `psi1Limit`, and `psi2Limit`. -/
theorem example1_paper_formula_counterexample :
    let L := exampleProblem
    (phi2 L (Real.pi / 2) ≠ -Real.sin (Real.pi / 2) - 4 / Real.tan 1) ∧
    (psi1Limit L 0 ≠ 2 / Real.tan 1) ∧
    (nodalT1Star L 0 ≠
      (sigmaPlus L.σ * Real.sin L.θ + sigmaMinus L.σ * Real.sin (-1))) := by
  intro L
  have h1 : phi2 L (Real.pi / 2) = -Real.sin (Real.pi / 2) + (1 - Real.pi / 2) :=
    example1.2.2.2.2.2.1 (Real.pi / 2)
  have hT1 := lemma1_right_asymp_counterexample.1
  have hcos_pos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsin_pos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi zero_lt_one
    (by linarith [Real.pi_gt_three])
  have htan_pos : 0 < Real.tan 1 := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  have hpsi0 : psi1Limit L 0 = 2 * Real.sin 1 * Real.cos 1 := by
    rw [psi1Limit_def, example1.2.2.2.1, rho_zero, exampleProblem_theta, exampleProblem_m]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]
    have hlt_0 : -4 / Real.tan 1 < -2 := by
      have htan_lt2 : Real.tan 1 < 2 := by
        have hcos_gt : 1 / 2 < Real.cos 1 := one_half_lt_cos_one
        have hsin_lt : Real.sin 1 < 1 := by
          have := Real.sin_sq_add_cos_sq 1
          nlinarith [sq_pos_of_pos hcos_pos, hsin_pos]
        rw [Real.tan_eq_sin_div_cos, div_lt_iff₀ hcos_pos]
        linarith
      rw [div_lt_iff₀ htan_pos]
      linarith
    have hpi : Real.pi < 4 := Real.pi_lt_four
    intro heq
    have hcontra : 1 - Real.pi / 2 = -4 / Real.tan 1 := by
      have hneg4 : -(4 / Real.tan 1) = -4 / Real.tan 1 := by ring
      linarith [heq, hneg4]
    have hgt : -1 < 1 - Real.pi / 2 := by linarith [hpi]
    linarith [hcontra, hlt_0, hgt]
  · rw [hpsi0]
    have h2 := lemma1_left_asymp_counterexample.2.1
    rwa [exampleProblem_m, exampleProblem_theta] at h2
  · have hT1' : nodalT1Star L 0 ≠ sigmaPlus L.σ * Real.sin L.θ +
        sigmaMinus L.σ * Real.sin (L.β - Real.arcsin (gammaParam L) +
          2 * rho L.V (Real.pi / 2)) := hT1
    have harg : L.β - Real.arcsin (gammaParam L) + 2 * rho L.V (Real.pi / 2) = -1 := by
      rw [exampleProblem_gamma_zero, Real.arcsin_zero, exampleProblem_rho_half, exampleProblem_beta]
      ring
    rwa [harg] at hT1'

end

end Papers.arxiv_2503_01403

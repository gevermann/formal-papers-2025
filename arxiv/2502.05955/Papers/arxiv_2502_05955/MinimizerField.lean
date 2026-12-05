module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabiano Brito, Jackeline Conrado, João
   Lucas, Giovanni Nunes, "Area-minimizing unit vector fields on some spherical annuli",
   arXiv:2502.05955, https://arxiv.org/abs/2502.05955. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05955.AnnulusMinimization

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Explicit Area-Minimizing Unit Vector Field on Spherical Annuli

This module constructs the explicit area-minimizing unit vector field `V` with angle function
`θ(α) = arcsin(cot(α₀) tan(α)) + π / 2` from Theorem 1(ii) of Brito, Conrado, Lucas, and Nunes
(`arXiv:2502.05955`, Sections 1 and 3), proves that it satisfies all admissibility conditions of
Definition 1, and establishes exact equality `area(V) = 2 π² cos(α₀) + K_{α₀}`. In particular,
`theorem_one_minimizer_strictly_exceeds_uncorrected_bound` confirms that this minimum area
strictly exceeds the misprinted expression `2 π cos(α₀) + K_{α₀}` in Theorem 1(i)
(`main.tex:164`).

## Main declarations

* `Papers.arxiv_2502_05955.minimizerAngle`, `Papers.arxiv_2502_05955.minimizerField`:
  the optimal angle function `θ(α) = arcsin(cot(α₀) tan(α)) + π / 2` and corresponding unit
  vector field `V(α, β) = cos(θ(α)) e₁(β) + sin(θ(α)) e₂(α, β)` on `A_{α₀}`.
* `Papers.arxiv_2502_05955.minimizerAngle_neg_bound`,
  `Papers.arxiv_2502_05955.minimizerAngle_zero`,
  `Papers.arxiv_2502_05955.minimizerAngle_pos_bound`: boundary values `θ(-α₀) = 0`,
  `θ(0) = π / 2`, and `θ(α₀) = π`.
* `Papers.arxiv_2502_05955.hasDerivAt_minimizerAngle`: interior derivative
  `θ'(α) = cos(α₀) sec²(α) / √(1 - cos²(α₀) sec²(α))` on `(-α₀, α₀)`.
* `Papers.arxiv_2502_05955.isAdmissibleAnnulusField_minimizerField`,
  `Papers.arxiv_2502_05955.exists_isAdmissibleAnnulusField`: admissibility and joint
  intended-domain non-vacuity of Definition 1 on every spherical annulus `A_{α₀}`
  (`α₀ ∈ (0, π / 2)`).
* `Papers.arxiv_2502_05955.theorem_one_minimizer_area_eq`: Theorem 1(ii) equality
  `area(V) = 2 π² cos(α₀) + K_{α₀}`.
* `Papers.arxiv_2502_05955.theorem_one_minimizer_strictly_exceeds_uncorrected_bound`:
  witness showing `2 π cos(α₀) + K_{α₀} < area(V)` for every `α₀ ∈ (0, π / 2)` (confirming the
  missing `π²` exponent in `main.tex:164`).

## Source correspondence

* `main.tex` (`arXiv:2502.05955`, Sections 1 and 3):
  - Theorem 1(ii) (`main.tex:165-175`, proof `main.tex:411-443`): `minimizerAngle`,
    `minimizerField`, `hasDerivAt_minimizerAngle`, `isAdmissibleAnnulusField_minimizerField`,
    `theorem_one_minimizer_area_eq`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2502_05955

/-! ### 1. Optimal Angle Function `θ(α) = arcsin(cot(α₀) tan(α)) + π / 2` -/

/-- Optimal angle function `θ(α) = arcsin(cot(α₀) tan(α)) + π / 2` on `[-α₀, α₀]`
(`main.tex:167-168, 435`). -/
noncomputable def minimizerAngle (α₀ α : ℝ) : ℝ :=
  Real.arcsin ((Real.cos α₀ / Real.sin α₀) * Real.tan α) + Real.pi / 2

theorem minimizerAngle_def (α₀ α : ℝ) :
    minimizerAngle α₀ α =
      Real.arcsin ((Real.cos α₀ / Real.sin α₀) * Real.tan α) + Real.pi / 2 := rfl

/-- Explicit derivative `θ'(α) = cos(α₀) sec²(α) / √(1 - cos²(α₀) sec²(α))` on `(-α₀, α₀)`
(`main.tex:413`). -/
noncomputable def minimizerAngleDeriv (α₀ α : ℝ) : ℝ :=
  Real.cos α₀ * (Real.cos α)⁻¹ ^ 2 / Real.sqrt (annulusRadicand α₀ α)

theorem minimizerAngleDeriv_def (α₀ α : ℝ) :
    minimizerAngleDeriv α₀ α =
      Real.cos α₀ * (Real.cos α)⁻¹ ^ 2 / Real.sqrt (annulusRadicand α₀ α) := rfl

/-- Optimal unit vector field `V(α, β) = cos(θ(α)) e₁(β) + sin(θ(α)) e₂(α, β)` on `A_{α₀}`
(`main.tex:172`). -/
noncomputable def minimizerField (α₀ α β : ℝ) : Fin 3 → ℝ :=
  frameField (fun a _ ↦ minimizerAngle α₀ a) α β

theorem minimizerField_def (α₀ α β : ℝ) :
    minimizerField α₀ α β = frameField (fun a _ ↦ minimizerAngle α₀ a) α β := rfl

/-- Boundary value `θ(-α₀) = 0` (`main.tex:440`). -/
theorem minimizerAngle_neg_bound {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2)) :
    minimizerAngle α₀ (-α₀) = 0 := by
  have hcos_ne : Real.cos α₀ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.1, hα₀.2], hα₀.2⟩).ne'
  have hsin_ne : Real.sin α₀ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hα₀.1 (by linarith [hα₀.2, Real.pi_pos])).ne'
  rw [minimizerAngle_def, Real.tan_neg, Real.tan_eq_sin_div_cos]
  have harg : (Real.cos α₀ / Real.sin α₀) * -(Real.sin α₀ / Real.cos α₀) = -1 := by
    field_simp [hcos_ne, hsin_ne]
  rw [harg, Real.arcsin_neg_one]
  ring

/-- Equatorial value `θ(0) = π / 2` (`main.tex:427`). -/
theorem minimizerAngle_zero (α₀ : ℝ) :
    minimizerAngle α₀ 0 = Real.pi / 2 := by
  simp [minimizerAngle_def]

/-- Boundary value `θ(α₀) = π` (`main.tex:439`). -/
theorem minimizerAngle_pos_bound {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2)) :
    minimizerAngle α₀ α₀ = Real.pi := by
  have hcos_ne : Real.cos α₀ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.1, hα₀.2], hα₀.2⟩).ne'
  have hsin_ne : Real.sin α₀ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hα₀.1 (by linarith [hα₀.2, Real.pi_pos])).ne'
  rw [minimizerAngle_def, Real.tan_eq_sin_div_cos]
  have harg : (Real.cos α₀ / Real.sin α₀) * (Real.sin α₀ / Real.cos α₀) = 1 := by
    field_simp [hcos_ne, hsin_ne]
  rw [harg, Real.arcsin_one]
  ring

private theorem abs_cot_mul_tan_lt_one {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2))
    {α : ℝ} (hα : α ∈ Set.Ioo (-α₀) α₀) :
    |(Real.cos α₀ / Real.sin α₀) * Real.tan α| < 1 := by
  have hcosα₀_pos : 0 < Real.cos α₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.1, hα₀.2], hα₀.2⟩
  have hsinα₀_pos : 0 < Real.sin α₀ :=
    Real.sin_pos_of_pos_of_lt_pi hα₀.1 (by linarith [hα₀.2, Real.pi_pos])
  have hcot_pos : 0 < Real.cos α₀ / Real.sin α₀ := div_pos hcosα₀_pos hsinα₀_pos
  have hα_oo : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hα₀.2, hα.1], by linarith [hα₀.2, hα.2]⟩
  have hα₀_oo : α₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hα₀.1, hα₀.2], hα₀.2⟩
  have hnegα₀_oo : -α₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hα₀.2], by linarith [hα₀.1, hα₀.2]⟩
  have htan_hi : Real.tan α < Real.tan α₀ := Real.strictMonoOn_tan hα_oo hα₀_oo hα.2
  have htan_lo : -Real.tan α₀ < Real.tan α := by
    rw [← Real.tan_neg]
    exact Real.strictMonoOn_tan hnegα₀_oo hα_oo hα.1
  have htan_eq : (Real.cos α₀ / Real.sin α₀) * Real.tan α₀ = 1 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcosα₀_pos.ne', hsinα₀_pos.ne']
  have habs_tan : |Real.tan α| < Real.tan α₀ := abs_lt.mpr ⟨htan_lo, htan_hi⟩
  rw [abs_mul, abs_of_pos hcot_pos]
  calc (Real.cos α₀ / Real.sin α₀) * |Real.tan α|
      < (Real.cos α₀ / Real.sin α₀) * Real.tan α₀ :=
        mul_lt_mul_of_pos_left habs_tan hcot_pos
    _ = 1 := htan_eq

/-- Continuity of `minimizerAngle α₀` on `[-α₀, α₀]` for `α₀ ∈ (0, π / 2)`. -/
theorem continuousOn_minimizerAngle {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ContinuousOn (minimizerAngle α₀) (Set.Icc (-α₀) α₀) := by
  unfold minimizerAngle
  refine (Real.continuous_arcsin.comp_continuousOn
    (continuousOn_const.mul (Real.continuousOn_tan.mono ?_))).add continuousOn_const
  intro α hα
  simp only [Set.mem_ofPred_eq]
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.2, hα.1], by linarith [hα₀.2, hα.2]⟩).ne'

/-- Derivative of `minimizerAngle α₀` on `(-α₀, α₀)` (`main.tex:413-424`). -/
theorem hasDerivAt_minimizerAngle {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2))
    {α : ℝ} (hα : α ∈ Set.Ioo (-α₀) α₀) :
    HasDerivAt (minimizerAngle α₀) (minimizerAngleDeriv α₀ α) α := by
  have hcosα₀_pos : 0 < Real.cos α₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.1, hα₀.2], hα₀.2⟩
  have hsinα₀_pos : 0 < Real.sin α₀ :=
    Real.sin_pos_of_pos_of_lt_pi hα₀.1 (by linarith [hα₀.2, Real.pi_pos])
  have hcosα_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.2, hα.1], by linarith [hα₀.2, hα.2]⟩
  have hcosα_ne : Real.cos α ≠ 0 := hcosα_pos.ne'
  have hsinα₀_ne : Real.sin α₀ ≠ 0 := hsinα₀_pos.ne'
  have hu_abs := abs_cot_mul_tan_lt_one hα₀ hα
  have hu_bounds := abs_lt.mp hu_abs
  have hu_deriv : HasDerivAt (fun a ↦ (Real.cos α₀ / Real.sin α₀) * Real.tan a)
      ((Real.cos α₀ / Real.sin α₀) * (1 / Real.cos α ^ 2)) α :=
    (Real.hasDerivAt_tan hcosα_ne).const_mul (Real.cos α₀ / Real.sin α₀)
  have harcsin_deriv : HasDerivAt (minimizerAngle α₀)
      ((1 / Real.sqrt (1 - ((Real.cos α₀ / Real.sin α₀) * Real.tan α) ^ 2)) *
        ((Real.cos α₀ / Real.sin α₀) * (1 / Real.cos α ^ 2))) α :=
    ((Real.hasDerivAt_arcsin hu_bounds.1.ne' hu_bounds.2.ne).comp α hu_deriv).add_const _
  have hrad_pos : 0 < annulusRadicand α₀ α := annulusRadicand_pos hα₀ hα
  have hrad_id : 1 - ((Real.cos α₀ / Real.sin α₀) * Real.tan α) ^ 2 =
      annulusRadicand α₀ α / (Real.sin α₀) ^ 2 := by
    rw [annulusRadicand_def, Real.tan_eq_sin_div_cos]
    have htrig : (Real.sin α₀) ^ 2 * (Real.cos α) ^ 2 - (Real.cos α₀) ^ 2 * (Real.sin α) ^ 2 =
        (Real.cos α) ^ 2 - (Real.cos α₀) ^ 2 := by
      have hs1 := Real.cos_sq_add_sin_sq α₀
      have hs2 := Real.cos_sq_add_sin_sq α
      linear_combination (Real.cos α) ^ 2 * hs1 - (Real.cos α₀) ^ 2 * hs2
    field_simp [hsinα₀_ne, hcosα_ne]
    linarith
  have hsqrt_id : Real.sqrt (1 - ((Real.cos α₀ / Real.sin α₀) * Real.tan α) ^ 2) =
      Real.sqrt (annulusRadicand α₀ α) / Real.sin α₀ := by
    rw [hrad_id, Real.sqrt_div hrad_pos.le, Real.sqrt_sq hsinα₀_pos.le]
  have hval_eq :
      (1 / Real.sqrt (1 - ((Real.cos α₀ / Real.sin α₀) * Real.tan α) ^ 2)) *
        ((Real.cos α₀ / Real.sin α₀) * (1 / Real.cos α ^ 2)) =
      minimizerAngleDeriv α₀ α := by
    rw [hsqrt_id]
    dsimp only [minimizerAngleDeriv]
    have hsqrt_ne : Real.sqrt (annulusRadicand α₀ α) ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
    field_simp [hsinα₀_ne, hcosα_ne, hsqrt_ne]
  rwa [hval_eq] at harcsin_deriv

/-- `minimizerAngleDeriv α₀ α > 0` on `(-α₀, α₀)`. -/
theorem minimizerAngleDeriv_pos {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2))
    {α : ℝ} (hα : α ∈ Set.Ioo (-α₀) α₀) :
    0 < minimizerAngleDeriv α₀ α := by
  have hcosα₀_pos : 0 < Real.cos α₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.1, hα₀.2], hα₀.2⟩
  have hcosα_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.2, hα.1], by linarith [hα₀.2, hα.2]⟩
  have hrad_pos : 0 < annulusRadicand α₀ α := annulusRadicand_pos hα₀ hα
  dsimp only [minimizerAngleDeriv]
  exact div_pos (mul_pos hcosα₀_pos (sq_pos_of_pos (inv_pos.mpr hcosα_pos)))
    (Real.sqrt_pos.mpr hrad_pos)

/-- Vanishing of the quadratic error term `I` along `minimizerAngleDeriv α₀ α`
(`main.tex:411-414`). -/
theorem iTerm_minimizerAngleDeriv_eq_zero {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2))
    {α : ℝ} (hα : α ∈ Set.Ioo (-α₀) α₀) :
    iTerm α₀ α (minimizerAngleDeriv α₀ α) = 0 := by
  have hcosα_ne : Real.cos α ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.2, hα.1], by linarith [hα₀.2, hα.2]⟩).ne'
  have hsqrt_ne : Real.sqrt (annulusRadicand α₀ α) ≠ 0 :=
    (Real.sqrt_pos.mpr (annulusRadicand_pos hα₀ hα)).ne'
  rw [iTerm_def, minimizerAngleDeriv_def]
  have hzero : -Real.cos α₀ * (Real.cos α)⁻¹ +
      Real.sqrt (annulusRadicand α₀ α) * Real.cos α *
        (Real.cos α₀ * (Real.cos α)⁻¹ ^ 2 / Real.sqrt (annulusRadicand α₀ α)) = 0 := by
    field_simp [hcosα_ne, hsqrt_ne]
    ring
  rw [hzero, sq, mul_zero]

/-- Exact integrand identity along `minimizerAngle α₀` on `(-α₀, α₀)`:
`sasakiAreaIntegrand = √(1 - cos²(α₀) sec²(α)) + cos(α₀) θ'(α)`. -/
theorem sasakiAreaIntegrand_minimizerAngle_eq {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2))
    {α : ℝ} (hα : α ∈ Set.Ioo (-α₀) α₀) (β : ℝ) :
    sasakiAreaIntegrand (fun a _ ↦ minimizerAngle α₀ a) α β =
      Real.sqrt (annulusRadicand α₀ α) + Real.cos α₀ * minimizerAngleDeriv α₀ α := by
  have hcosα₀_pos : 0 < Real.cos α₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.1, hα₀.2], hα₀.2⟩
  have hcosα_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.2, hα.1], by linarith [hα₀.2, hα.2]⟩
  have hα_cc : α ∈ Set.Icc (-α₀) α₀ := ⟨hα.1.le, hα.2.le⟩
  have hd1 : angleDerivE1 (fun a _ ↦ minimizerAngle α₀ a) α β = 0 := by
    rw [angleDerivE1_def]; simp
  have hd2 : angleDerivE2 (fun a _ ↦ minimizerAngle α₀ a) α β = minimizerAngleDeriv α₀ α :=
    (hasDerivAt_minimizerAngle hα₀ hα).deriv
  rw [sasakiAreaIntegrand_def, hd1, hd2, add_zero]
  rw [← Real.sqrt_sq hcosα_pos.le, ← Real.sqrt_mul (sq_nonneg (Real.cos α))]
  have hcos_sq_tan : (Real.cos α) ^ 2 * (1 + (Real.tan α) ^ 2 + (minimizerAngleDeriv α₀ α) ^ 2) =
      1 + (Real.cos α) ^ 2 * (minimizerAngleDeriv α₀ α) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have h1 : (Real.cos α) ^ 2 *
        (1 + (Real.sin α / Real.cos α) ^ 2 + (minimizerAngleDeriv α₀ α) ^ 2) =
        (Real.cos α) ^ 2 + (Real.sin α) ^ 2 +
          (Real.cos α) ^ 2 * (minimizerAngleDeriv α₀ α) ^ 2 := by
      field_simp [hcosα_pos.ne']
    rw [h1]
    linear_combination Real.cos_sq_add_sin_sq α
  rw [hcos_sq_tan, one_add_cos_sq_mul_sq_eq_hTerm_add_iTerm hα₀ hα_cc,
    iTerm_minimizerAngleDeriv_eq_zero hα₀ hα, add_zero, hTerm_def]
  have hnonneg : 0 ≤ Real.sqrt (annulusRadicand α₀ α) +
      Real.cos α₀ * minimizerAngleDeriv α₀ α :=
    add_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg hcosα₀_pos.le (minimizerAngleDeriv_pos hα₀ hα).le)
  exact Real.sqrt_sq hnonneg

/-- `0 ≤ minimizerAngle α₀ α` for all `α ∈ ℝ` (so `minimizerAngle α₀` maps into `[0, +∞)` as
stated in Theorem 1(ii), `main.tex:165`). -/
theorem minimizerAngle_nonneg (α₀ α : ℝ) : 0 ≤ minimizerAngle α₀ α := by
  rw [minimizerAngle_def]
  linarith [Real.neg_pi_div_two_le_arcsin ((Real.cos α₀ / Real.sin α₀) * Real.tan α)]

/-- `minimizerAngle α₀ α ≤ π` for all `α ∈ ℝ`. -/
theorem minimizerAngle_le_pi (α₀ α : ℝ) : minimizerAngle α₀ α ≤ Real.pi := by
  rw [minimizerAngle_def]
  linarith [Real.arcsin_le_pi_div_two ((Real.cos α₀ / Real.sin α₀) * Real.tan α)]

/-! ### 2. Admissibility of `minimizerField` and Theorem 1(ii) -/

/-- The explicit vector field `minimizerField α₀` satisfies all admissibility conditions of
Definition 1 on `A_{α₀}` for every `α₀ ∈ (0, π / 2)`. -/
theorem isAdmissibleAnnulusField_minimizerField {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2)) :
    IsAdmissibleAnnulusField α₀ (minimizerField α₀) (fun α _ ↦ minimizerAngle α₀ α) := by
  have hleα : -α₀ ≤ α₀ := by linarith [hα₀.1]
  have hint_deriv : IntervalIntegrable (minimizerAngleDeriv α₀) MeasureTheory.volume (-α₀) α₀ := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := minimizerAngle α₀)
      (by rw [Set.uIcc_of_le hleα]; exact continuousOn_minimizerAngle hα₀)
      (fun α hα ↦ by
        rw [min_eq_left hleα, max_eq_right hleα] at hα
        exact hasDerivAt_minimizerAngle hα₀ hα)
      (fun α hα ↦ by
        rw [min_eq_left hleα, max_eq_right hleα] at hα
        exact (minimizerAngleDeriv_pos hα₀ hα).le)
  have hint_rad : IntervalIntegrable (fun α ↦ Real.sqrt (annulusRadicand α₀ α))
      MeasureTheory.volume (-α₀) α₀ :=
    (continuousOn_sqrt_annulusRadicand hα₀).intervalIntegrable_of_Icc hleα
  have hint_area_beta : ∀ β : ℝ,
      IntervalIntegrable (fun α ↦ sasakiAreaIntegrand (fun a _ ↦ minimizerAngle α₀ a) α β)
        MeasureTheory.volume (-α₀) α₀ := by
    intro β
    refine (hint_rad.add (hint_deriv.const_mul (Real.cos α₀))).congr_ae ?_
    have hae1 : ∀ᵐ α ∂MeasureTheory.volume, α ≠ -α₀ := by rw [MeasureTheory.ae_iff]; simp
    have hae2 : ∀ᵐ α ∂MeasureTheory.volume, α ≠ α₀ := by rw [MeasureTheory.ae_iff]; simp
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae1, hae2] with α _ hne2 hα_mem
    rw [Set.uIoc_of_le hleα] at hα_mem
    have hα_oo : α ∈ Set.Ioo (-α₀) α₀ := ⟨hα_mem.1, lt_of_le_of_ne hα_mem.2 hne2⟩
    exact (sasakiAreaIntegrand_minimizerAngle_eq hα₀ hα_oo β).symm
  refine
    { field_eq := fun _ _ _ ↦ rfl
      continuousOn_alpha := fun _ ↦ continuousOn_minimizerAngle hα₀
      differentiableAt_alpha := fun α hα _ ↦ (hasDerivAt_minimizerAngle hα₀ hα).differentiableAt
      differentiableAt_beta := fun _ _ _ ↦ differentiableAt_const _
      intervalIntegrable_alpha := fun β _ ↦ hint_area_beta β
      integrableOn_area := ?_
      boundary_tangent_and_opposite := fun β _ ↦ ?_
      equator_perp := fun β _ ↦ ?_
      angle_const_along_parallels := fun _ _ _ ↦ by rw [angleDerivE1_def]; simp }
  · have hα_int : MeasureTheory.IntegrableOn
        (fun α ↦ sasakiAreaIntegrand (fun a _ ↦ minimizerAngle α₀ a) α 0)
        (Set.uIoc (-α₀) α₀) := by
      rw [Set.uIoc_of_le hleα]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hleα).mp (hint_area_beta 0)
    have hβ_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (1 : ℝ))
        (Set.uIoc (0 : ℝ) (2 * Real.pi)) :=
      MeasureTheory.integrableOn_const (by simp [ENNReal.mul_eq_top])
    have hprod := hα_int.mul_prod hβ_int
    rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
      ← MeasureTheory.Measure.prod_restrict]
    refine hprod.congr (Filter.EventuallyEq.of_eq ?_)
    ext p
    simp only [Function.uncurry, sasakiAreaIntegrand_def, angleDerivE1_def, angleDerivE2_def]
    simp
  · refine ⟨?_, ?_, ?_⟩
    · rw [minimizerField_def, frameField_dot_meridianUnit, minimizerAngle_neg_bound hα₀,
        Real.sin_zero]
    · rw [minimizerField_def, frameField_dot_meridianUnit, minimizerAngle_pos_bound hα₀,
        Real.sin_pi]
    · ext i
      simp only [minimizerField_def, frameField_def, minimizerAngle_neg_bound hα₀,
        minimizerAngle_pos_bound hα₀, Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi,
        one_smul, zero_smul, add_zero, neg_smul, Pi.neg_apply, neg_neg]
  · rw [minimizerField_def, frameField_dot_parallelUnit, minimizerAngle_zero,
      Real.cos_pi_div_two]

/-- Joint intended-domain non-vacuity witness: for every spherical annulus `A_{α₀}` with
`α₀ ∈ (0, π / 2)`, there exists an admissible unit vector field `V` with angle function `θ`
satisfying Definition 1 and boundary angles `θ(-α₀, β) = 0`, `θ(α₀, β) = π`. -/
theorem exists_isAdmissibleAnnulusField {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ (V : ℝ → ℝ → Fin 3 → ℝ) (θ : ℝ → ℝ → ℝ),
      IsAdmissibleAnnulusField α₀ V θ ∧
      (∀ β ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), θ (-α₀) β = 0) ∧
      (∀ β ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), θ α₀ β = Real.pi) :=
  ⟨minimizerField α₀, fun α _ ↦ minimizerAngle α₀ α,
    isAdmissibleAnnulusField_minimizerField hα₀,
    fun _ _ ↦ minimizerAngle_neg_bound hα₀,
    fun _ _ ↦ minimizerAngle_pos_bound hα₀⟩

/-- **Theorem 1(ii) (Exact Attainment of the Sharp Lower Bound)** (`main.tex:165-175, 411-443`):
For every `α₀ ∈ (0, π / 2)`, the unit vector field
`V(α, β) = cos(θ(α)) e₁(β) + sin(θ(α)) e₂(α, β)` with
`θ(α) = arcsin(cot(α₀) tan(α)) + π / 2` achieves the sharp lower bound of Theorem 1(i):
`area(V) = 2 π² cos(α₀) + K_{α₀}`. -/
theorem theorem_one_minimizer_area_eq {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2)) :
    annulusArea α₀ (fun α _ ↦ minimizerAngle α₀ α) =
      2 * Real.pi ^ 2 * Real.cos α₀ + annulusAreaConst α₀ := by
  have hleα : -α₀ ≤ α₀ := by linarith [hα₀.1]
  have hint_deriv : IntervalIntegrable (minimizerAngleDeriv α₀) MeasureTheory.volume (-α₀) α₀ := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := minimizerAngle α₀)
      (by rw [Set.uIcc_of_le hleα]; exact continuousOn_minimizerAngle hα₀)
      (fun α hα ↦ by
        rw [min_eq_left hleα, max_eq_right hleα] at hα
        exact hasDerivAt_minimizerAngle hα₀ hα)
      (fun α hα ↦ by
        rw [min_eq_left hleα, max_eq_right hleα] at hα
        exact (minimizerAngleDeriv_pos hα₀ hα).le)
  have hint_rad : IntervalIntegrable (fun α ↦ Real.sqrt (annulusRadicand α₀ α))
      MeasureTheory.volume (-α₀) α₀ :=
    (continuousOn_sqrt_annulusRadicand hα₀).intervalIntegrable_of_Icc hleα
  have hftc : ∫ α in (-α₀)..α₀, minimizerAngleDeriv α₀ α = Real.pi := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hleα
      (continuousOn_minimizerAngle hα₀)
      (fun α hα ↦ hasDerivAt_minimizerAngle hα₀ hα) hint_deriv
    rw [h1, minimizerAngle_pos_bound hα₀, minimizerAngle_neg_bound hα₀, sub_zero]
  have hinner_eq : ∀ β : ℝ,
      (∫ α in (-α₀)..α₀, sasakiAreaIntegrand (fun a _ ↦ minimizerAngle α₀ a) α β) =
      (∫ α in (-α₀)..α₀, Real.sqrt (annulusRadicand α₀ α)) + Real.cos α₀ * Real.pi := by
    intro β
    have hcongr :
        (∫ α in (-α₀)..α₀, sasakiAreaIntegrand (fun a _ ↦ minimizerAngle α₀ a) α β) =
        ∫ α in (-α₀)..α₀,
          (Real.sqrt (annulusRadicand α₀ α) + Real.cos α₀ * minimizerAngleDeriv α₀ α) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae1 : ∀ᵐ α ∂MeasureTheory.volume, α ≠ -α₀ := by rw [MeasureTheory.ae_iff]; simp
      have hae2 : ∀ᵐ α ∂MeasureTheory.volume, α ≠ α₀ := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hae1, hae2] with α _ hne2 hα_mem
      rw [Set.uIoc_of_le hleα] at hα_mem
      have hα_oo : α ∈ Set.Ioo (-α₀) α₀ := ⟨hα_mem.1, lt_of_le_of_ne hα_mem.2 hne2⟩
      exact sasakiAreaIntegrand_minimizerAngle_eq hα₀ hα_oo β
    rw [hcongr, intervalIntegral.integral_add hint_rad (hint_deriv.const_mul (Real.cos α₀)),
      intervalIntegral.integral_const_mul, hftc]
  calc annulusArea α₀ (fun α _ ↦ minimizerAngle α₀ α)
      = ∫ β in (0 : ℝ)..(2 * Real.pi),
          ∫ α in (-α₀)..α₀, sasakiAreaIntegrand (fun a _ ↦ minimizerAngle α₀ a) α β := by
        rw [annulusArea_def]
        exact MeasureTheory.intervalIntegral_intervalIntegral_swap
          (isAdmissibleAnnulusField_minimizerField hα₀).integrableOn_area
    _ = ∫ β in (0 : ℝ)..(2 * Real.pi),
          ((∫ α in (-α₀)..α₀, Real.sqrt (annulusRadicand α₀ α)) + Real.cos α₀ * Real.pi) :=
        intervalIntegral.integral_congr fun β _ ↦ hinner_eq β
    _ = 2 * Real.pi ^ 2 * Real.cos α₀ + annulusAreaConst α₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, annulusAreaConst_def]
        ring

/-- Counterexample witness confirming the missing `π²` exponent in Theorem 1(i) (`main.tex:164`):
for every `α₀ ∈ (0, π / 2)`, the area-minimizing vector field `minimizerField α₀` has area
strictly greater than `2 π cos(α₀) + K_{α₀}`. -/
theorem theorem_one_minimizer_strictly_exceeds_uncorrected_bound {α₀ : ℝ}
    (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2)) :
    2 * Real.pi * Real.cos α₀ + annulusAreaConst α₀ <
      annulusArea α₀ (fun α _ ↦ minimizerAngle α₀ α) := by
  rw [theorem_one_minimizer_area_eq hα₀]
  have hcos_pos : 0 < Real.cos α₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.1, hα₀.2], hα₀.2⟩
  have hpi_lt : Real.pi < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [Real.pi_pos]

end Papers.arxiv_2502_05955

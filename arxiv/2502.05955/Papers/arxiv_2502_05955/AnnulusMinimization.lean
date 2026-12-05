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

public import Papers.arxiv_2502_05955.SasakiGeometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spherical Annuli, Admissible Unit Vector Fields, and Sharp Area Lower Bound

This module formalizes the spherical annulus `A_{α₀} ⊂ 𝕊²`, the class of admissible unit vector
fields of Definition 1, the algebraic sum-of-squares decomposition of the area integrand
(equation (10)), and the sharp lower bound `area(V) ≥ 2 π² cos(α₀) + K_{α₀}` of Theorem 1(i)
(equation (11)) from Brito, Conrado, Lucas, and Nunes (`arXiv:2502.05955`, Sections 1 and 3).

Note that the statement of Theorem 1(i) (`main.tex:164`) writes `2π cos(α₀) + K_{α₀}` with a
missing square on `π`, whereas the proof (`main.tex:407`, equation (11)) derives
`K_{α₀} + cos(α₀) · 2π²` and Theorem 1(ii) achieves `2π² cos(α₀) + K_{α₀}`. Both the sharp
bound and the weaker literal inequality are proved below.

## Main declarations

* `Papers.arxiv_2502_05955.sphericalAnnulusCartesian`,
  `Papers.arxiv_2502_05955.sphericalAnnulusParam`,
  `Papers.arxiv_2502_05955.sphericalAnnulusCartesian_eq_sphericalAnnulusParam`: equivalence
  between the Cartesian spherical annulus `{(x, y, z) ∈ 𝕊² | -α₀ ≤ arcsin(z) ≤ α₀}` and its
  geographic coordinate parameterization `A_{α₀} = [-α₀, α₀] × (0, 2π]`.
* `Papers.arxiv_2502_05955.IsAdmissibleAnnulusField`: admissibility conditions (i)–(iii) of
  Definition 1 for a unit tangent vector field `V` on `A_{α₀}` with angle function `θ`.
* `Papers.arxiv_2502_05955.annulusRadicand`, `Papers.arxiv_2502_05955.hTerm`,
  `Papers.arxiv_2502_05955.iTerm`,
  `Papers.arxiv_2502_05955.one_add_cos_sq_mul_sq_eq_hTerm_add_iTerm`,
  `Papers.arxiv_2502_05955.sqrt_annulusRadicand_add_cos_mul_le_sqrt`: algebraic decomposition
  `J = H + I` (equation (10)) and pointwise area integrand lower bound (equation (11)).
* `Papers.arxiv_2502_05955.annulusAreaConst`,
  `Papers.arxiv_2502_05955.theorem_one_sharp_lower_bound`,
  `Papers.arxiv_2502_05955.theorem_one_lower_bound_stated`: geometric annulus constant `K_{α₀}`,
  the sharp lower bound `area(V) ≥ 2 π² cos(α₀) + K_{α₀}`, and the weaker stated form
  `area(V) ≥ 2 π cos(α₀) + K_{α₀}`.

## Source correspondence

* `main.tex` (`arXiv:2502.05955`, Sections 1 and 3):
  - Equation (6): `sphericalAnnulusCartesian`, `sphericalAnnulusParam`,
    `sphericalAnnulusCartesian_eq_sphericalAnnulusParam`.
  - Definition 1 and equation (7): `IsAdmissibleAnnulusField`.
  - Equation (9): `annulusArea_eq_of_isAdmissible`.
  - Equation (10): `one_add_cos_sq_mul_sq_eq_hTerm_add_iTerm`.
  - Theorem 1(i) and equation (11): `theorem_one_sharp_lower_bound`,
    `theorem_one_lower_bound_stated`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2502_05955

/-! ### 1. Spherical Annulus `A(-α₀, α₀) = A_{α₀}` -/

/-- Cartesian spherical annulus `A(-α₀, α₀) = {(x, y, z) ∈ 𝕊² | -α₀ ≤ arcsin(z) ≤ α₀}`
(`main.tex:315`). -/
def sphericalAnnulusCartesian (α₀ : ℝ) : Set (Fin 3 → ℝ) :=
  {p | p ⬝ᵥ p = 1 ∧ -α₀ ≤ Real.arcsin (p 2) ∧ Real.arcsin (p 2) ≤ α₀}

/-- Geographic coordinate parameterization `A_{α₀} = {p(α, β) ∈ 𝕊² | -α₀ ≤ α ≤ α₀, 0 < β ≤ 2π}`
(equation (6)). -/
def sphericalAnnulusParam (α₀ : ℝ) : Set (Fin 3 → ℝ) :=
  {p | ∃ α ∈ Set.Icc (-α₀) α₀, ∃ β ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), p = spherePoint α β}

private theorem exists_angle_in_Ioc_of_sq_add_sq_eq_one {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ β ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), Real.cos β = x ∧ Real.sin β = y := by
  let z : ℂ := ⟨x, y⟩
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hmul : z.re * z.re + z.im * z.im = 1 := by dsimp [z]; linear_combination hxy
    rw [hmul, Real.sqrt_one]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  have hcos : Real.cos (Complex.arg z) = x := by
    have h := Complex.cos_arg hz0
    rw [hnorm, div_one] at h
    exact h
  have hsin : Real.sin (Complex.arg z) = y := by
    have h := Complex.sin_arg z
    rw [hnorm, div_one] at h
    exact h
  have harg_mem := Complex.arg_mem_Ioc z
  by_cases hpos : 0 < Complex.arg z
  · refine ⟨Complex.arg z, ⟨hpos, ?_⟩, hcos, hsin⟩
    linarith [harg_mem.2, Real.pi_pos]
  · push Not at hpos
    refine ⟨Complex.arg z + 2 * Real.pi, ⟨?_, ?_⟩, ?_, ?_⟩
    · linarith [harg_mem.1, Real.pi_pos]
    · linarith [hpos]
    · rw [Real.cos_add_two_pi]; exact hcos
    · rw [Real.sin_add_two_pi]; exact hsin

/-- Set equality `A(-α₀, α₀) = A_{α₀}` in `ℝ³` for every `α₀ ∈ (0, π / 2)`
(equation (6)). -/
theorem sphericalAnnulusCartesian_eq_sphericalAnnulusParam {α₀ : ℝ}
    (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2)) :
    sphericalAnnulusCartesian α₀ = sphericalAnnulusParam α₀ := by
  ext p
  constructor
  · rintro ⟨hp_unit, hp_lo, hp_hi⟩
    have hp_sq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
      rw [Matrix.vec3_dotProduct] at hp_unit
      linear_combination hp_unit
    have hp2_sq_le : p 2 ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hp2_abs : |p 2| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; exact hp2_sq_le
    rw [abs_le] at hp2_abs
    let α := Real.arcsin (p 2)
    have hα_mem : α ∈ Set.Icc (-α₀) α₀ := ⟨hp_lo, hp_hi⟩
    have hα_oo : α ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
      ⟨by linarith [hα₀.2, hp_lo], by linarith [hα₀.2, hp_hi]⟩
    have hsinα : Real.sin α = p 2 := Real.sin_arcsin hp2_abs.1 hp2_abs.2
    have hcosα_pos : 0 < Real.cos α :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_oo.1], hα_oo.2⟩
    have hcosα_ne : Real.cos α ≠ 0 := hcosα_pos.ne'
    have hxy : (p 0 / Real.cos α) ^ 2 + (p 1 / Real.cos α) ^ 2 = 1 := by
      have hcos_sq : Real.cos α ^ 2 = 1 - p 2 ^ 2 := by
        rw [← hsinα]; linear_combination Real.cos_sq_add_sin_sq α
      field_simp [hcosα_ne]
      rw [hcos_sq]
      linarith
    obtain ⟨β, hβ_mem, hcosβ, hsinβ⟩ := exists_angle_in_Ioc_of_sq_add_sq_eq_one hxy
    refine ⟨α, hα_mem, β, hβ_mem, ?_⟩
    ext i; fin_cases i
    · rw [spherePoint_def, Geometry.Sphere.unitNormal_def]
      simp only [Matrix.cons_val, Fin.mk_zero]
      rw [hcosβ, mul_div_cancel₀ _ hcosα_ne]
    · rw [spherePoint_def, Geometry.Sphere.unitNormal_def]
      simp only [Matrix.cons_val, Fin.mk_one]
      rw [hsinβ, mul_div_cancel₀ _ hcosα_ne]
    · rw [spherePoint_def, Geometry.Sphere.unitNormal_def]
      exact hsinα.symm
  · rintro ⟨α, hα_mem, β, _, rfl⟩
    have harcsin : Real.arcsin ((spherePoint α β) 2) = α := by
      rw [spherePoint_def, Geometry.Sphere.unitNormal_def]
      simp only [Matrix.cons_val]
      exact Real.arcsin_sin (by linarith [hα₀.2, hα_mem.1]) (by linarith [hα₀.2, hα_mem.2])
    exact ⟨spherePoint_dot_self α β, by rw [harcsin]; exact hα_mem.1,
      by rw [harcsin]; exact hα_mem.2⟩

/-! ### 2. Admissible Unit Vector Fields on `A_{α₀}` (Definition 1) -/

/-- Definition 1 (`main.tex:324-340`, equation (7)): a unit tangential
vector field `V` on `A_{α₀}` (`α₀ ∈ (0, π / 2)`) with angle function `θ` with respect to the
parallels satisfying:
* `(i)` `V` is tangent to the boundaries `S_{-α₀}` and `S_{α₀}` with `V(-α₀, β) = -V(α₀, β)` for
  all `β ∈ (0, 2π]`;
* `(ii)` `V(0, β)` is perpendicular to the equator `S₀` for all `β ∈ (0, 2π]`;
* `(iii)` the angle `θ` is constant along each parallel: `dθ_p(e₁) = θ₁(p) = 0`. -/
structure IsAdmissibleAnnulusField (α₀ : ℝ) (V : ℝ → ℝ → Fin 3 → ℝ) (θ : ℝ → ℝ → ℝ) : Prop where
  /-- `V` is the unit tangential vector field making angle `θ(α, β)` with the parallels. -/
  field_eq : ∀ α ∈ Set.Icc (-α₀) α₀, ∀ β : ℝ, V α β = frameField θ α β
  /-- `α ↦ θ(α, β)` is continuous on `[-α₀, α₀]` for every longitude `β`. -/
  continuousOn_alpha : ∀ β : ℝ, ContinuousOn (fun α ↦ θ α β) (Set.Icc (-α₀) α₀)
  /-- `α ↦ θ(α, β)` is differentiable on `(-α₀, α₀)` for every longitude `β`. -/
  differentiableAt_alpha :
    ∀ α ∈ Set.Ioo (-α₀) α₀, ∀ β : ℝ, DifferentiableAt ℝ (fun α' ↦ θ α' β) α
  /-- `β ↦ θ(α, β)` is differentiable on `ℝ` for every latitude `α ∈ (-α₀, α₀)`. -/
  differentiableAt_beta :
    ∀ α ∈ Set.Ioo (-α₀) α₀, ∀ β : ℝ, DifferentiableAt ℝ (fun β' ↦ θ α β') β
  /-- The Sasaki area integrand is interval-integrable in `α ∈ [-α₀, α₀]` for each `β`. -/
  intervalIntegrable_alpha :
    ∀ β ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      IntervalIntegrable (fun α ↦ sasakiAreaIntegrand θ α β) MeasureTheory.volume (-α₀) α₀
  /-- The Sasaki area integrand is jointly integrable on `A_{α₀} = [-α₀, α₀] × [0, 2π]`. -/
  integrableOn_area :
    MeasureTheory.IntegrableOn (Function.uncurry (sasakiAreaIntegrand θ))
      (Set.uIoc (-α₀) α₀ ×ˢ Set.uIoc (0 : ℝ) (2 * Real.pi))
  /-- Condition `(i)`: `V` is tangent to `S_{-α₀}` and `S_{α₀}` and satisfies
  `V(-α₀, β) = -V(α₀, β)` for all `β ∈ (0, 2π]`. -/
  boundary_tangent_and_opposite :
    ∀ β ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
      V (-α₀) β ⬝ᵥ meridianUnit (-α₀) β = 0 ∧
      V α₀ β ⬝ᵥ meridianUnit α₀ β = 0 ∧
      V (-α₀) β = -V α₀ β
  /-- Condition `(ii)`: `V(0, β)` is perpendicular to the equator `S₀` for all `β ∈ (0, 2π]`. -/
  equator_perp :
    ∀ β ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), V 0 β ⬝ᵥ parallelUnit β = 0
  /-- Condition `(iii)`: `dθ_p(e₁) = θ₁(p) = 0` along all parallels in `(-α₀, α₀)`. -/
  angle_const_along_parallels :
    ∀ α ∈ Set.Ioo (-α₀) α₀, ∀ β : ℝ, angleDerivE1 θ α β = 0

/-- The inner latitude integral `β ↦ ∫_{-α₀}^{α₀} sasakiAreaIntegrand θ α β dα` is
interval-integrable on `[0, 2π]`. -/
theorem IsAdmissibleAnnulusField.intervalIntegrable_beta {α₀ : ℝ}
    {V : ℝ → ℝ → Fin 3 → ℝ} {θ : ℝ → ℝ → ℝ} (hadm : IsAdmissibleAnnulusField α₀ V θ) :
    IntervalIntegrable (fun β ↦ ∫ α in (-α₀)..α₀, sasakiAreaIntegrand θ α β)
      MeasureTheory.volume 0 (2 * Real.pi) := by
  have hleβ : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hleβ]
  have hint := hadm.integrableOn_area
  rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
    ← MeasureTheory.Measure.prod_restrict] at hint
  have hproj := hint.integral_prod_right
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  rw [Set.uIoc_of_le hleβ] at hproj
  exact hproj.smul (_ : ℝ)

/-- Under Definition 1 `(iii)` (`θ₁ ≡ 0`), the Sasaki area integrand on `(-α₀, α₀)` reduces to
`√(1 + cos²(α) · θ₂(α, β)²)` (equation (9), `main.tex:380-386`). -/
theorem sasakiAreaIntegrand_eq_sqrt_one_add_cos_sq {α₀ : ℝ}
    (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2)) {V : ℝ → ℝ → Fin 3 → ℝ} {θ : ℝ → ℝ → ℝ}
    (hadm : IsAdmissibleAnnulusField α₀ V θ) {α : ℝ} (hα : α ∈ Set.Ioo (-α₀) α₀) (β : ℝ) :
    sasakiAreaIntegrand θ α β =
      Real.sqrt (1 + (Real.cos α) ^ 2 * (angleDerivE2 θ α β) ^ 2) := by
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.2, hα.1], by linarith [hα₀.2, hα.2]⟩
  have hcos_ne : Real.cos α ≠ 0 := hcos_pos.ne'
  rw [sasakiAreaIntegrand_def, hadm.angle_const_along_parallels α hα β, add_zero]
  calc Real.cos α * Real.sqrt (1 + (Real.tan α) ^ 2 + (angleDerivE2 θ α β) ^ 2)
      = Real.sqrt ((Real.cos α) ^ 2) *
          Real.sqrt (1 + (Real.tan α) ^ 2 + (angleDerivE2 θ α β) ^ 2) := by
        rw [Real.sqrt_sq hcos_pos.le]
    _ = Real.sqrt ((Real.cos α) ^ 2 * (1 + (Real.tan α) ^ 2 + (angleDerivE2 θ α β) ^ 2)) :=
        (Real.sqrt_mul (sq_nonneg (Real.cos α)) _).symm
    _ = Real.sqrt (1 + (Real.cos α) ^ 2 * (angleDerivE2 θ α β) ^ 2) := by
        congr 1
        rw [Real.tan_eq_sin_div_cos]
        have h1 : (Real.cos α) ^ 2 *
            (1 + (Real.sin α / Real.cos α) ^ 2 + (angleDerivE2 θ α β) ^ 2) =
            (Real.cos α) ^ 2 + (Real.sin α) ^ 2 + (Real.cos α) ^ 2 * (angleDerivE2 θ α β) ^ 2 := by
          field_simp [hcos_ne]
        rw [h1]
        linear_combination Real.cos_sq_add_sin_sq α

/-- Equation (9): for an admissible unit vector field `V` on `A_{α₀}`,
`area(V) = ∫_{-α₀}^{α₀} ∫_0^{2π} √(1 + cos²(α) · θ₂(α, β)²) dβ dα`. -/
theorem annulusArea_eq_of_isAdmissible {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2))
    {V : ℝ → ℝ → Fin 3 → ℝ} {θ : ℝ → ℝ → ℝ} (hadm : IsAdmissibleAnnulusField α₀ V θ) :
    annulusArea α₀ θ =
      ∫ α in (-α₀)..α₀, ∫ β in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt (1 + (Real.cos α) ^ 2 * (angleDerivE2 θ α β) ^ 2) := by
  have hle : -α₀ ≤ α₀ := by linarith [hα₀.1]
  rw [annulusArea_def]
  refine intervalIntegral.integral_congr_ae ?_
  have hae1 : ∀ᵐ α ∂MeasureTheory.volume, α ≠ -α₀ := by rw [MeasureTheory.ae_iff]; simp
  have hae2 : ∀ᵐ α ∂MeasureTheory.volume, α ≠ α₀ := by rw [MeasureTheory.ae_iff]; simp
  filter_upwards [hae1, hae2] with α hne1 hne2 hα_mem
  rw [Set.uIoc_of_le hle] at hα_mem
  have hα_oo : α ∈ Set.Ioo (-α₀) α₀ := ⟨hα_mem.1, lt_of_le_of_ne hα_mem.2 hne2⟩
  refine intervalIntegral.integral_congr fun β _ ↦ ?_
  exact sasakiAreaIntegrand_eq_sqrt_one_add_cos_sq hα₀ hadm hα_oo β

/-! ### 3. Algebraic Decomposition `J = H + I` and Pointwise Lower Bound -/

/-- The geometric radicand `1 - cos²(α₀) sec²(α)` appearing in the sharp area lower bound on
`A_{α₀}`. -/
noncomputable def annulusRadicand (α₀ α : ℝ) : ℝ :=
  1 - (Real.cos α₀) ^ 2 * (Real.cos α)⁻¹ ^ 2

theorem annulusRadicand_def (α₀ α : ℝ) :
    annulusRadicand α₀ α = 1 - (Real.cos α₀) ^ 2 * (Real.cos α)⁻¹ ^ 2 := rfl

/-- On `[-α₀, α₀]` for `α₀ ∈ (0, π / 2)`, `0 ≤ 1 - cos²(α₀) sec²(α)`. -/
theorem annulusRadicand_nonneg {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2))
    {α : ℝ} (hα : α ∈ Set.Icc (-α₀) α₀) :
    0 ≤ annulusRadicand α₀ α := by
  have hcosα₀_nonneg : 0 ≤ Real.cos α₀ :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.1, hα₀.2], hα₀.2⟩).le
  have hcosα_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.2, hα.1], by linarith [hα₀.2, hα.2]⟩
  have hcos_le : Real.cos α₀ ≤ Real.cos α := by
    have habs : |α| ≤ α₀ := abs_le.mpr hα
    rw [← Real.cos_abs α]
    exact Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg α) (by linarith [hα₀.2, Real.pi_pos]) habs
  have hratio : Real.cos α₀ * (Real.cos α)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hcosα_pos]
    exact hcos_le
  have hratio_nonneg : 0 ≤ Real.cos α₀ * (Real.cos α)⁻¹ :=
    mul_nonneg hcosα₀_nonneg (inv_nonneg.mpr hcosα_pos.le)
  have hsq : (Real.cos α₀) ^ 2 * (Real.cos α)⁻¹ ^ 2 ≤ 1 := by
    rw [← mul_pow]
    nlinarith
  rw [annulusRadicand_def]
  linarith

/-- On `(-α₀, α₀)` for `α₀ ∈ (0, π / 2)`, `0 < 1 - cos²(α₀) sec²(α)`. -/
theorem annulusRadicand_pos {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2))
    {α : ℝ} (hα : α ∈ Set.Ioo (-α₀) α₀) :
    0 < annulusRadicand α₀ α := by
  have hcosα₀_nonneg : 0 ≤ Real.cos α₀ :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.1, hα₀.2], hα₀.2⟩).le
  have hcosα_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.2, hα.1], by linarith [hα₀.2, hα.2]⟩
  have hcos_lt : Real.cos α₀ < Real.cos α := by
    have habs : |α| < α₀ := abs_lt.mpr hα
    rw [← Real.cos_abs α]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi
      (abs_nonneg α) (by linarith [hα₀.2, Real.pi_pos]) habs
  have hratio : Real.cos α₀ * (Real.cos α)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hcosα_pos]
    exact hcos_lt
  have hratio_nonneg : 0 ≤ Real.cos α₀ * (Real.cos α)⁻¹ :=
    mul_nonneg hcosα₀_nonneg (inv_nonneg.mpr hcosα_pos.le)
  have hsq : (Real.cos α₀) ^ 2 * (Real.cos α)⁻¹ ^ 2 < 1 := by
    rw [← mul_pow]
    nlinarith
  rw [annulusRadicand_def]
  linarith

/-- First square term `H = (√(1 - cos²(α₀) sec²(α)) + cos(α₀) t)²` (`main.tex:390`). -/
noncomputable def hTerm (α₀ α t : ℝ) : ℝ :=
  (Real.sqrt (annulusRadicand α₀ α) + Real.cos α₀ * t) ^ 2

theorem hTerm_def (α₀ α t : ℝ) :
    hTerm α₀ α t = (Real.sqrt (annulusRadicand α₀ α) + Real.cos α₀ * t) ^ 2 := rfl

/-- Second square term `I = (-cos(α₀) sec(α) + √(1 - cos²(α₀) sec²(α)) cos(α) t)²`
(equation (10), `main.tex:391`). -/
noncomputable def iTerm (α₀ α t : ℝ) : ℝ :=
  (-Real.cos α₀ * (Real.cos α)⁻¹ + Real.sqrt (annulusRadicand α₀ α) * Real.cos α * t) ^ 2

theorem iTerm_def (α₀ α t : ℝ) :
    iTerm α₀ α t =
      (-Real.cos α₀ * (Real.cos α)⁻¹ + Real.sqrt (annulusRadicand α₀ α) * Real.cos α * t) ^ 2 :=
  rfl

/-- Exact algebraic sum-of-squares decomposition (equation (10), `main.tex:388-402`):
`1 + cos²(α) t² = H + I`. -/
theorem one_add_cos_sq_mul_sq_eq_hTerm_add_iTerm {α₀ : ℝ}
    (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2)) {α : ℝ} (hα : α ∈ Set.Icc (-α₀) α₀) (t : ℝ) :
    1 + (Real.cos α) ^ 2 * t ^ 2 = hTerm α₀ α t + iTerm α₀ α t := by
  have hcos_ne : Real.cos α ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.2, hα.1], by linarith [hα₀.2, hα.2]⟩).ne'
  have hrad_nonneg := annulusRadicand_nonneg hα₀ hα
  have hR_sq : Real.sqrt (annulusRadicand α₀ α) ^ 2 =
      1 - (Real.cos α₀) ^ 2 * (Real.cos α)⁻¹ ^ 2 :=
    Real.sq_sqrt hrad_nonneg
  have hinv_cancel : (Real.cos α)⁻¹ * Real.cos α = 1 := inv_mul_cancel₀ hcos_ne
  have hinv_sq : (Real.cos α)⁻¹ ^ 2 * (Real.cos α) ^ 2 = 1 := by
    calc (Real.cos α)⁻¹ ^ 2 * (Real.cos α) ^ 2
        = ((Real.cos α)⁻¹ * Real.cos α) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hinv_cancel]
      _ = 1 := one_pow 2
  dsimp only [hTerm, iTerm]
  have hrhs :
      (Real.sqrt (annulusRadicand α₀ α) + Real.cos α₀ * t) ^ 2 +
        (-Real.cos α₀ * (Real.cos α)⁻¹ +
          Real.sqrt (annulusRadicand α₀ α) * Real.cos α * t) ^ 2 =
      Real.sqrt (annulusRadicand α₀ α) ^ 2 * (1 + (Real.cos α) ^ 2 * t ^ 2) +
        (Real.cos α₀) ^ 2 * (Real.cos α)⁻¹ ^ 2 + (Real.cos α₀) ^ 2 * t ^ 2 +
        2 * Real.sqrt (annulusRadicand α₀ α) * Real.cos α₀ * t *
          (1 - (Real.cos α)⁻¹ * Real.cos α) := by ring
  rw [hrhs, hR_sq, hinv_cancel]
  calc 1 + (Real.cos α) ^ 2 * t ^ 2
      = 1 + (Real.cos α) ^ 2 * t ^ 2 +
          (Real.cos α₀) ^ 2 * t ^ 2 * (1 - (Real.cos α)⁻¹ ^ 2 * (Real.cos α) ^ 2) := by
        rw [hinv_sq]; ring
    _ = (1 - (Real.cos α₀) ^ 2 * (Real.cos α)⁻¹ ^ 2) * (1 + (Real.cos α) ^ 2 * t ^ 2) +
          (Real.cos α₀) ^ 2 * (Real.cos α)⁻¹ ^ 2 + (Real.cos α₀) ^ 2 * t ^ 2 +
          2 * Real.sqrt (annulusRadicand α₀ α) * Real.cos α₀ * t * (1 - 1) := by
        ring

/-- Pointwise lower bound on the integrand (equation (11), `main.tex:404-406`):
`√(1 - cos²(α₀) sec²(α)) + cos(α₀) t ≤ √(1 + cos²(α) t²)`. -/
theorem sqrt_annulusRadicand_add_cos_mul_le_sqrt {α₀ : ℝ}
    (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2)) {α : ℝ} (hα : α ∈ Set.Icc (-α₀) α₀) (t : ℝ) :
    Real.sqrt (annulusRadicand α₀ α) + Real.cos α₀ * t ≤
      Real.sqrt (1 + (Real.cos α) ^ 2 * t ^ 2) := by
  have hdecomp := one_add_cos_sq_mul_sq_eq_hTerm_add_iTerm hα₀ hα t
  have hi_nonneg : 0 ≤ iTerm α₀ α t := sq_nonneg _
  have hle_sq : (Real.sqrt (annulusRadicand α₀ α) + Real.cos α₀ * t) ^ 2 ≤
      1 + (Real.cos α) ^ 2 * t ^ 2 := by
    rw [hdecomp]
    dsimp only [hTerm]
    linarith
  calc Real.sqrt (annulusRadicand α₀ α) + Real.cos α₀ * t
      ≤ |Real.sqrt (annulusRadicand α₀ α) + Real.cos α₀ * t| := le_abs_self _
    _ = Real.sqrt ((Real.sqrt (annulusRadicand α₀ α) + Real.cos α₀ * t) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (1 + (Real.cos α) ^ 2 * t ^ 2) := Real.sqrt_le_sqrt hle_sq

/-! ### 4. Geometric Constant `K_{α₀}` and Theorem 1(i) -/

/-- Geometric constant `K_{α₀} = 2π ∫_{-α₀}^{α₀} √(1 - cos²(α₀) sec²(α)) dα` depending only on
`α₀ ∈ (0, π / 2)` (`main.tex:164, 407`, equation (11)). -/
noncomputable def annulusAreaConst (α₀ : ℝ) : ℝ :=
  2 * Real.pi * ∫ α in (-α₀)..α₀, Real.sqrt (annulusRadicand α₀ α)

theorem annulusAreaConst_def (α₀ : ℝ) :
    annulusAreaConst α₀ = 2 * Real.pi * ∫ α in (-α₀)..α₀, Real.sqrt (annulusRadicand α₀ α) := rfl

/-- `K_{α₀} ≥ 0` for all `α₀ ∈ (0, π / 2)`. -/
theorem annulusAreaConst_nonneg {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 ≤ annulusAreaConst α₀ := by
  rw [annulusAreaConst_def]
  refine mul_nonneg (by linarith [Real.pi_pos]) ?_
  exact intervalIntegral.integral_nonneg (by linarith [hα₀.1]) fun _ _ ↦ Real.sqrt_nonneg _

/-- `α ↦ √(1 - cos²(α₀) sec²(α))` is continuous on `[-α₀, α₀]` for `α₀ ∈ (0, π / 2)`. -/
theorem continuousOn_sqrt_annulusRadicand {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ContinuousOn (fun α ↦ Real.sqrt (annulusRadicand α₀ α)) (Set.Icc (-α₀) α₀) := by
  refine ContinuousOn.sqrt ?_
  refine continuousOn_const.sub (continuousOn_const.mul ?_)
  refine ContinuousOn.pow ?_ 2
  refine ContinuousOn.inv₀ Real.continuous_cos.continuousOn fun α hα ↦ ?_
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.2, hα.1], by linarith [hα₀.2, hα.2]⟩).ne'

/-- Interval integrability of `θ₂(·, β)` on `[-α₀, α₀]` deduced from the integrability of the
Sasaki area integrand and the domination `|θ₂| ≤ (cos α₀)⁻¹ √(1 + cos² α · θ₂²)`. -/
theorem intervalIntegrable_angleDerivE2 {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2))
    {V : ℝ → ℝ → Fin 3 → ℝ} {θ : ℝ → ℝ → ℝ} (hadm : IsAdmissibleAnnulusField α₀ V θ)
    {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    IntervalIntegrable (fun α ↦ angleDerivE2 θ α β) MeasureTheory.volume (-α₀) α₀ := by
  have hle : -α₀ ≤ α₀ := by linarith [hα₀.1]
  have hcosα₀_pos : 0 < Real.cos α₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.1, hα₀.2], hα₀.2⟩
  have hint_area := hadm.intervalIntegrable_alpha β hβ
  have hdom : IntervalIntegrable (fun α ↦ (Real.cos α₀)⁻¹ * sasakiAreaIntegrand θ α β)
      MeasureTheory.volume (-α₀) α₀ :=
    hint_area.const_mul (Real.cos α₀)⁻¹
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hdom ⊢
  refine hdom.mono' (aestronglyMeasurable_deriv _ _) ?_
  have hae1 : ∀ᵐ α ∂MeasureTheory.volume, α ≠ -α₀ := by rw [MeasureTheory.ae_iff]; simp
  have hae2 : ∀ᵐ α ∂MeasureTheory.volume, α ≠ α₀ := by rw [MeasureTheory.ae_iff]; simp
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hae1, hae2] with α _ hne2 hα_mem
  have hα_oo : α ∈ Set.Ioo (-α₀) α₀ := ⟨hα_mem.1, lt_of_le_of_ne hα_mem.2 hne2⟩
  have hα_cc : α ∈ Set.Icc (-α₀) α₀ := ⟨hα_mem.1.le, hα_mem.2⟩
  rw [sasakiAreaIntegrand_eq_sqrt_one_add_cos_sq hα₀ hadm hα_oo β]
  have hcosα_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.2, hα_oo.1], by linarith [hα₀.2, hα_oo.2]⟩
  have hcos_le : Real.cos α₀ ≤ Real.cos α := by
    have habs : |α| ≤ α₀ := abs_le.mpr hα_cc
    rw [← Real.cos_abs α]
    exact Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg α) (by linarith [hα₀.2, Real.pi_pos]) habs
  have hsq_le : (Real.cos α₀ * |angleDerivE2 θ α β|) ^ 2 ≤
      1 + (Real.cos α) ^ 2 * (angleDerivE2 θ α β) ^ 2 := by
    have hmul : Real.cos α₀ * |angleDerivE2 θ α β| ≤ Real.cos α * |angleDerivE2 θ α β| :=
      mul_le_mul_of_nonneg_right hcos_le (abs_nonneg _)
    have hsq1 : (Real.cos α₀ * |angleDerivE2 θ α β|) ^ 2 ≤
        (Real.cos α * |angleDerivE2 θ α β|) ^ 2 := by
      nlinarith [mul_nonneg hcosα₀_pos.le (abs_nonneg (angleDerivE2 θ α β))]
    have hsq2 : (Real.cos α * |angleDerivE2 θ α β|) ^ 2 =
        (Real.cos α) ^ 2 * (angleDerivE2 θ α β) ^ 2 := by
      rw [mul_pow, sq_abs]
    linarith
  have habs_le : Real.cos α₀ * |angleDerivE2 θ α β| ≤
      Real.sqrt (1 + (Real.cos α) ^ 2 * (angleDerivE2 θ α β) ^ 2) := by
    calc Real.cos α₀ * |angleDerivE2 θ α β|
        = Real.sqrt ((Real.cos α₀ * |angleDerivE2 θ α β|) ^ 2) :=
          (Real.sqrt_sq (mul_nonneg hcosα₀_pos.le (abs_nonneg _))).symm
      _ ≤ Real.sqrt (1 + (Real.cos α) ^ 2 * (angleDerivE2 θ α β) ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
  rw [Real.norm_eq_abs]
  calc |angleDerivE2 θ α β|
      = (Real.cos α₀)⁻¹ * (Real.cos α₀ * |angleDerivE2 θ α β|) := by
        rw [← mul_assoc, inv_mul_cancel₀ hcosα₀_pos.ne', one_mul]
    _ ≤ (Real.cos α₀)⁻¹ * Real.sqrt (1 + (Real.cos α) ^ 2 * (angleDerivE2 θ α β) ^ 2) :=
        mul_le_mul_of_nonneg_left habs_le (inv_nonneg.mpr hcosα₀_pos.le)

/-- **Theorem 1(i) (Sharp Lower Bound)** (`main.tex:161-164, 404-409`, equation (11)):
For every admissible unit vector field `V` on `A_{α₀}` (`α₀ ∈ (0, π / 2)`) whose angle function
`θ` satisfies `θ(-α₀, β) = 0` and `θ(α₀, β) = π` for all `β ∈ (0, 2π]`,
`area(V) ≥ 2 π² cos(α₀) + K_{α₀}`. -/
theorem theorem_one_sharp_lower_bound {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2))
    {V : ℝ → ℝ → Fin 3 → ℝ} {θ : ℝ → ℝ → ℝ} (hadm : IsAdmissibleAnnulusField α₀ V θ)
    (hθ_neg : ∀ β ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), θ (-α₀) β = 0)
    (hθ_pos : ∀ β ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), θ α₀ β = Real.pi) :
    2 * Real.pi ^ 2 * Real.cos α₀ + annulusAreaConst α₀ ≤ annulusArea α₀ θ := by
  have hleα : -α₀ ≤ α₀ := by linarith [hα₀.1]
  have hleβ : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hint_rad : IntervalIntegrable (fun α ↦ Real.sqrt (annulusRadicand α₀ α))
      MeasureTheory.volume (-α₀) α₀ :=
    (continuousOn_sqrt_annulusRadicand hα₀).intervalIntegrable_of_Icc hleα
  let innerBnd : ℝ → ℝ := fun β ↦
    (∫ α in (-α₀)..α₀, Real.sqrt (annulusRadicand α₀ α)) +
      Real.cos α₀ * (∫ α in (-α₀)..α₀, angleDerivE2 θ α β)
  have hinner_le : ∀ β ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
      innerBnd β ≤ ∫ α in (-α₀)..α₀, sasakiAreaIntegrand θ α β := by
    intro β hβ_mem
    have hβ_cc : β ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hβ_mem.1.le, hβ_mem.2⟩
    have hint_dθ := intervalIntegrable_angleDerivE2 hα₀ hadm hβ_cc
    have hint_sum := hint_rad.add (hint_dθ.const_mul (Real.cos α₀))
    have hsum_eq : innerBnd β =
        ∫ α in (-α₀)..α₀,
          (Real.sqrt (annulusRadicand α₀ α) + Real.cos α₀ * angleDerivE2 θ α β) := by
      dsimp only [innerBnd]
      rw [intervalIntegral.integral_add hint_rad (hint_dθ.const_mul (Real.cos α₀)),
        intervalIntegral.integral_const_mul]
    rw [hsum_eq]
    refine intervalIntegral.integral_mono_ae_restrict
      hleα hint_sum (hadm.intervalIntegrable_alpha β hβ_cc) ?_
    have hae1 : ∀ᵐ α ∂MeasureTheory.volume, α ≠ -α₀ := by rw [MeasureTheory.ae_iff]; simp
    have hae2 : ∀ᵐ α ∂MeasureTheory.volume, α ≠ α₀ := by rw [MeasureTheory.ae_iff]; simp
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae1, hae2] with α hne1 hne2 hα_cc
    have hα_oo : α ∈ Set.Ioo (-α₀) α₀ :=
      ⟨lt_of_le_of_ne hα_cc.1 hne1.symm, lt_of_le_of_ne hα_cc.2 hne2⟩
    rw [sasakiAreaIntegrand_eq_sqrt_one_add_cos_sq hα₀ hadm hα_oo β]
    exact sqrt_annulusRadicand_add_cos_mul_le_sqrt hα₀ hα_cc (angleDerivE2 θ α β)
  have hinner_val : ∀ β ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
      innerBnd β = (∫ α in (-α₀)..α₀, Real.sqrt (annulusRadicand α₀ α)) +
        Real.cos α₀ * Real.pi := by
    intro β hβ_mem
    have hβ_cc : β ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hβ_mem.1.le, hβ_mem.2⟩
    have hint_dθ := intervalIntegrable_angleDerivE2 hα₀ hadm hβ_cc
    have hftc : ∫ α in (-α₀)..α₀, angleDerivE2 θ α β = θ α₀ β - θ (-α₀) β :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hleα
        (hadm.continuousOn_alpha β)
        (fun α hα ↦ (hadm.differentiableAt_alpha α hα β).hasDerivAt) hint_dθ
    dsimp only [innerBnd]
    rw [hftc, hθ_pos β hβ_mem, hθ_neg β hβ_mem, sub_zero]
  have hswap : annulusArea α₀ θ =
      ∫ β in (0 : ℝ)..(2 * Real.pi), ∫ α in (-α₀)..α₀, sasakiAreaIntegrand θ α β := by
    rw [annulusArea_def]
    exact MeasureTheory.intervalIntegral_intervalIntegral_swap hadm.integrableOn_area
  have houter_le :
      ∫ β in (0 : ℝ)..(2 * Real.pi),
        ((∫ α in (-α₀)..α₀, Real.sqrt (annulusRadicand α₀ α)) + Real.cos α₀ * Real.pi) ≤
      annulusArea α₀ θ := by
    rw [hswap]
    refine intervalIntegral.integral_mono_ae_restrict
      hleβ intervalIntegrable_const hadm.intervalIntegrable_beta ?_
    have hae0 : ∀ᵐ β ∂MeasureTheory.volume, β ≠ (0 : ℝ) := by rw [MeasureTheory.ae_iff]; simp
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae0] with β hne0 hβ_cc
    have hβ_mem : β ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) :=
      ⟨lt_of_le_of_ne hβ_cc.1 hne0.symm, hβ_cc.2⟩
    rw [← hinner_val β hβ_mem]
    exact hinner_le β hβ_mem
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at houter_le
  have hrearrange :
      2 * Real.pi * ((∫ α in (-α₀)..α₀, Real.sqrt (annulusRadicand α₀ α)) +
        Real.cos α₀ * Real.pi) =
      2 * Real.pi ^ 2 * Real.cos α₀ + annulusAreaConst α₀ := by
    rw [annulusAreaConst_def]
    ring
  linarith

/-- **Theorem 1(i) (Literal Stated Inequality)** (`main.tex:164`):
As an immediate corollary of `theorem_one_sharp_lower_bound` (since `2π ≤ 2π²` and
`0 < cos α₀`), `area(V) ≥ 2 π cos(α₀) + K_{α₀}`. -/
theorem theorem_one_lower_bound_stated {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo 0 (Real.pi / 2))
    {V : ℝ → ℝ → Fin 3 → ℝ} {θ : ℝ → ℝ → ℝ} (hadm : IsAdmissibleAnnulusField α₀ V θ)
    (hθ_neg : ∀ β ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), θ (-α₀) β = 0)
    (hθ_pos : ∀ β ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), θ α₀ β = Real.pi) :
    2 * Real.pi * Real.cos α₀ + annulusAreaConst α₀ ≤ annulusArea α₀ θ := by
  have hsharp := theorem_one_sharp_lower_bound hα₀ hadm hθ_neg hθ_pos
  have hcos_pos : 0 < Real.cos α₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα₀.1, hα₀.2], hα₀.2⟩
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have hpi_le : Real.pi ≤ Real.pi ^ 2 := by nlinarith
  nlinarith [Real.pi_pos]

end Papers.arxiv_2502_05955

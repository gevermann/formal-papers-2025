module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Guarino, Yannis Voet, Pablo
   Antolin, Annalisa Buffa, "Stabilization techniques for immersogeometric analysis of plate and
   shell problems in explicit dynamics", arXiv:2509.00522 (v1),
   https://arxiv.org/abs/2509.00522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Reissner–Mindlin Shell Geometry and 3D Volume Chart Extension

Formalizes Section 2.1 of Guarino–Voet–Antolin–Buffa (`arXiv:2509.00522v1`) on canonical
`ParametricSurface` carriers:

1. Contravariant metric tensor `[a^{αβ}] = [a_{αβ}]⁻¹` (`ParametricSurface.invFirstFundForm`),
   contravariant tangent basis `a^α`, duality `⟨a^α, a_β⟩ = δ_{αβ}`, Gram identity
   `⟨a^α, a^β⟩ = a^{αβ}`, tangent-plane reconstruction, fundamental forms `I, II`, normal curvature
   Rayleigh quotient bounds, minimum radius of curvature `R_min`, and thickness/slenderness
   admissibility `η > 1 / 2`.
2. Canonical 3D thickness extension `G(ξ₁, ξ₂, ξ₃) = F(ξ₁, ξ₂) + ξ₃ a₃(ξ₁, ξ₂)`, volume
   covariant basis `g_i`, and Fréchet Jacobian decomposition `∇G = A + ξ₃ X`.

## Source correspondence

* Section 2.1 (`Article.tex:140-215`, `\eqref{metric_tensor_relation}`,
  `\eqref{eq: vol_covariant_basis}`, `\eqref{eq: slenderness_ratio}`)

## Formalization Notes

None in Section 2.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00522

open Matrix ParametricSurface WithLp
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

/-! ### 1. Surface contravariant metric, contravariant basis, and fundamental forms -/

section SurfaceGeometry

/-- Explicit cofactor entries `[a^{αβ}]` for a regular `2 × 2` metric tensor
`[a_{αβ}]` with determinant `a = det(firstFundForm F ξ)`. -/
theorem invFirstFundForm_eq_div_det
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hnc : normalCross F ξ ≠ 0) :
    let I := firstFundForm F ξ
    let a := I.det
    invFirstFundForm F ξ 0 0 = I 1 1 / a ∧
      invFirstFundForm F ξ 0 1 = -I 0 1 / a ∧
      invFirstFundForm F ξ 1 0 = -I 1 0 / a ∧
      invFirstFundForm F ξ 1 1 = I 0 0 / a := by
  intro I a
  have ha : a ≠ 0 := ((firstFundForm_det_pos_iff F ξ).mpr hnc).ne'
  have hmul : I * invFirstFundForm F ξ = 1 := firstFundForm_mul_invFirstFundForm hnc
  have h00 := congrFun (congrFun hmul 0) 0
  have h01 := congrFun (congrFun hmul 0) 1
  have h10 := congrFun (congrFun hmul 1) 0
  have h11 := congrFun (congrFun hmul 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
    Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true] at h00 h01
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
    Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true] at h10 h11
  have ha_eq : a = I 0 0 * I 1 1 - I 0 1 * I 1 0 := Matrix.det_fin_two I
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [ha]
    rw [ha_eq]
    linear_combination I 1 1 * h00 - I 0 1 * h10
  · field_simp [ha]
    rw [ha_eq]
    linear_combination I 1 1 * h01 - I 0 1 * h11
  · field_simp [ha]
    rw [ha_eq]
    linear_combination -I 1 0 * h00 + I 0 0 * h10
  · field_simp [ha]
    rw [ha_eq]
    linear_combination -I 1 0 * h01 + I 0 0 * h11

/-- Contravariant surface basis vector `a^α = ∑ β, a^{αβ} a_β`. -/
def contravariantBasis (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  ∑ β : Fin 2, invFirstFundForm F ξ α β • paramTangent F ξ β

theorem contravariantBasis_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    contravariantBasis F ξ α =
      ∑ β : Fin 2, invFirstFundForm F ξ α β • paramTangent F ξ β := by rfl

/-- Duality between the contravariant and covariant surface bases: `⟨a^α, a_β⟩ = δ_{αβ}`. -/
theorem inner_contravariantBasis_paramTangent
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hnc : normalCross F ξ ≠ 0) (α β : Fin 2) :
    ⟪contravariantBasis F ξ α, paramTangent F ξ β⟫_ℝ = if α = β then 1 else 0 := by
  have hmul : invFirstFundForm F ξ * firstFundForm F ξ = 1 :=
    invFirstFundForm_mul_firstFundForm hnc
  calc
    ⟪contravariantBasis F ξ α, paramTangent F ξ β⟫_ℝ
      = ∑ γ : Fin 2, invFirstFundForm F ξ α γ * firstFundForm F ξ γ β := by
          simp only [contravariantBasis_def, Fin.sum_univ_two, inner_add_left,
            real_inner_smul_left, firstFundForm_apply]
    _ = (invFirstFundForm F ξ * firstFundForm F ξ) α β := rfl
    _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) α β := by rw [hmul]
    _ = if α = β then 1 else 0 := by simp [Matrix.one_apply]

/-- Symmetry `a^{αβ} = a^{βα}` entrywise. -/
theorem invFirstFundForm_symm (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    invFirstFundForm F ξ α β = invFirstFundForm F ξ β α :=
  (invFirstFundForm_isSymm F ξ).apply β α

/-- Gram identity for the contravariant surface basis: `⟨a^α, a^β⟩ = a^{αβ}`. -/
theorem inner_contravariantBasis_contravariantBasis
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hnc : normalCross F ξ ≠ 0) (α β : Fin 2) :
    ⟪contravariantBasis F ξ α, contravariantBasis F ξ β⟫_ℝ = invFirstFundForm F ξ α β := by
  calc
    ⟪contravariantBasis F ξ α, contravariantBasis F ξ β⟫_ℝ
      = ∑ γ : Fin 2, invFirstFundForm F ξ β γ *
          ⟪contravariantBasis F ξ α, paramTangent F ξ γ⟫_ℝ := by
          simp only [contravariantBasis_def, Fin.sum_univ_two, inner_add_right,
            real_inner_smul_right]
    _ = ∑ γ : Fin 2, (if α = γ then (1 : ℝ) else 0) * invFirstFundForm F ξ β γ := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [inner_contravariantBasis_paramTangent hnc α γ, mul_comm]
    _ = invFirstFundForm F ξ β α := by simp
    _ = invFirstFundForm F ξ α β := invFirstFundForm_symm F ξ β α

/-- Every contravariant basis vector is orthogonal to the surface unit normal `a₃`. -/
theorem inner_contravariantBasis_unitNormal
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    ⟪contravariantBasis F ξ α, unitNormal F ξ⟫_ℝ = 0 := by
  simp only [contravariantBasis_def, Fin.sum_univ_two, inner_add_left, real_inner_smul_left,
    inner_paramTangent_unitNormal, mul_zero, add_zero]

/-- Reconstruction of any tangent vector `v` (orthogonal to `a₃`) from its covariant
components `⟨a_α, v⟩` in the contravariant basis `a^α`. -/
theorem tangent_eq_sum_inner_paramTangent_smul_contravariantBasis
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hnc : normalCross F ξ ≠ 0) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : ⟪unitNormal F ξ, v⟫_ℝ = 0) :
    v = ∑ α : Fin 2, ⟪paramTangent F ξ α, v⟫_ℝ • contravariantBasis F ξ α := by
  let s : EuclideanSpace ℝ (Fin 3) :=
    ∑ α : Fin 2, ⟪paramTangent F ξ α, v⟫_ℝ • contravariantBasis F ξ α
  let d : EuclideanSpace ℝ (Fin 3) := v - s
  have hd_tan : ∀ β : Fin 2, ⟪d, paramTangent F ξ β⟫_ℝ = 0 := fun β ↦ by
    have h0 := inner_contravariantBasis_paramTangent hnc 0 β
    have h1 := inner_contravariantBasis_paramTangent hnc 1 β
    have hs : ⟪s, paramTangent F ξ β⟫_ℝ = ⟪v, paramTangent F ξ β⟫_ℝ := by
      simp only [s, Fin.sum_univ_two, inner_add_left, real_inner_smul_left]
      fin_cases β
      · rw [h0, h1]; simp [real_inner_comm]
      · rw [h0, h1]; simp [real_inner_comm]
    rw [inner_sub_left, hs, sub_self]
  have hd_orth : d ∈ (fderiv ℝ F ξ).rangeᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨w, rfl⟩
    rw [ContinuousLinearMap.coe_coe, fderiv_apply_fin_two, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, hd_tan 0, hd_tan 1, mul_zero, mul_zero,
      add_zero]
  have hd_unit := eq_smul_unitNormal_of_mem_orthogonal hnc hd_orth
  have hd_normal : ⟪unitNormal F ξ, d⟫_ℝ = 0 := by
    have hs_n : ⟪unitNormal F ξ, s⟫_ℝ = 0 := by
      simp only [s, Fin.sum_univ_two, inner_add_right, real_inner_smul_right]
      have h0 : ⟪unitNormal F ξ, contravariantBasis F ξ 0⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact inner_contravariantBasis_unitNormal F ξ 0
      have h1 : ⟪unitNormal F ξ, contravariantBasis F ξ 1⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact inner_contravariantBasis_unitNormal F ξ 1
      rw [h0, h1, mul_zero, mul_zero, add_zero]
    rw [inner_sub_right, hv, hs_n, sub_zero]
  rw [hd_normal, zero_smul] at hd_unit
  exact sub_eq_zero.mp hd_unit

/-- First fundamental bilinear form `I(u, v) = a_{αβ} u^α v^β` on contravariant coordinates. -/
def firstFundBilin (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (u v : Fin 2 → ℝ) : ℝ :=
  u ⬝ᵥ (firstFundForm F ξ *ᵥ v)

theorem firstFundBilin_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (u v : Fin 2 → ℝ) :
    firstFundBilin F ξ u v = u ⬝ᵥ (firstFundForm F ξ *ᵥ v) := by rfl

@[simp, grind =]
theorem firstFundBilin_apply (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (u v : Fin 2 → ℝ) :
    firstFundBilin F ξ u v = ∑ α : Fin 2, ∑ β : Fin 2, firstFundForm F ξ α β * u α * v β := by
  simp only [firstFundBilin_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  ring

/-- Second fundamental bilinear form `II(u, v) = b_{αβ} u^α v^β`. -/
def secondFundBilin (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (u v : Fin 2 → ℝ) : ℝ :=
  u ⬝ᵥ (secondFundFormMat F ξ *ᵥ v)

theorem secondFundBilin_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (u v : Fin 2 → ℝ) :
    secondFundBilin F ξ u v = u ⬝ᵥ (secondFundFormMat F ξ *ᵥ v) := by rfl

@[simp, grind =]
theorem secondFundBilin_apply (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (u v : Fin 2 → ℝ) :
    secondFundBilin F ξ u v =
      ∑ α : Fin 2, ∑ β : Fin 2, secondFundFormMat F ξ α β * u α * v β := by
  simp only [secondFundBilin_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  ring

/-- Symmetry of the first fundamental bilinear form `I(u, v) = I(v, u)`. -/
theorem firstFundBilin_comm (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (u v : Fin 2 → ℝ) :
    firstFundBilin F ξ u v = firstFundBilin F ξ v u := by
  simp only [firstFundBilin_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  have hsym : firstFundForm F ξ α β = firstFundForm F ξ β α := by
    have h := congrFun (congrFun (firstFundForm_isSymm F ξ) β) α
    simpa [Matrix.transpose_apply] using h
  rw [hsym]; ring

/-- Symmetry of the second fundamental bilinear form `II(u, v) = II(v, u)` at a `C²` point. -/
theorem secondFundBilin_comm {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {ξ : EuclideanSpace ℝ (Fin 2)} (hF : ContDiffAt ℝ 2 F ξ) (u v : Fin 2 → ℝ) :
    secondFundBilin F ξ u v = secondFundBilin F ξ v u := by
  simp only [secondFundBilin_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  have hsym : secondFundFormMat F ξ α β = secondFundFormMat F ξ β α := by
    have h := congrFun (congrFun (secondFundFormMat_isSymm hF) β) α
    simpa [Matrix.transpose_apply] using h
  rw [hsym]; ring

/-- Normal curvature Rayleigh quotient `κ(u) = II(u, u) / I(u, u)`. -/
def normalCurvature (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (u : Fin 2 → ℝ) : ℝ :=
  secondFundBilin F ξ u u / firstFundBilin F ξ u u

theorem normalCurvature_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (u : Fin 2 → ℝ) :
    normalCurvature F ξ u = secondFundBilin F ξ u u / firstFundBilin F ξ u u := by rfl

/-- Scale invariance of the normal curvature `κ(c u) = κ(u)` for `c ≠ 0`. -/
theorem normalCurvature_smul (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : c ≠ 0) (u : Fin 2 → ℝ) :
    normalCurvature F ξ (c • u) = normalCurvature F ξ u := by
  rw [normalCurvature_def, normalCurvature_def]
  have h1 : firstFundBilin F ξ (c • u) (c • u) = (c * c) * firstFundBilin F ξ u u := by
    simp only [firstFundBilin_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  have h2 : secondFundBilin F ξ (c • u) (c • u) = (c * c) * secondFundBilin F ξ u u := by
    simp only [secondFundBilin_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  rw [h1, h2, mul_div_mul_left _ _ (mul_ne_zero hc hc)]

/-- Existence of principal curvature extrema `κ_min ≤ κ(u) ≤ κ_max` on a regular surface. -/
theorem exists_principalCurvature_bounds
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hnc : normalCross F ξ ≠ 0) :
    ∃ κmin κmax : ℝ,
      (∃ u₁ : Fin 2 → ℝ, u₁ ≠ 0 ∧ normalCurvature F ξ u₁ = κmin) ∧
      (∃ u₂ : Fin 2 → ℝ, u₂ ≠ 0 ∧ normalCurvature F ξ u₂ = κmax) ∧
      ∀ u : Fin 2 → ℝ, u ≠ 0 → normalCurvature F ξ u ∈ Set.Icc κmin κmax := by
  let S : Set (Fin 2 → ℝ) := Metric.sphere (0 : Fin 2 → ℝ) 1
  have hS_compact : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := ⟨Pi.single 0 1, by simp [S, Pi.norm_single]⟩
  have hI_pos : ∀ u : Fin 2 → ℝ, u ≠ 0 → 0 < firstFundBilin F ξ u u := fun u hu ↦ by
    have hI : (firstFundForm F ξ).PosDef :=
      (firstFundForm_posDef_iff_normalCross_ne_zero F ξ).mpr hnc
    simpa only [firstFundBilin_def, star_trivial] using hI.dotProduct_mulVec_pos hu
  have hcont_I : Continuous (fun u : Fin 2 → ℝ ↦ firstFundBilin F ξ u u) := by
    simp only [firstFundBilin_apply]
    fun_prop
  have hcont_II : Continuous (fun u : Fin 2 → ℝ ↦ secondFundBilin F ξ u u) := by
    simp only [secondFundBilin_apply]
    fun_prop
  have hcont_κ : ContinuousOn (normalCurvature F ξ) S := by
    intro u hu
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [S, h0] at hu
    exact (hcont_II.continuousAt.div hcont_I.continuousAt
      (hI_pos u hu_ne).ne').continuousWithinAt
  obtain ⟨u₁, hu₁S, hu₁min⟩ := hS_compact.exists_isMinOn hS_ne hcont_κ
  obtain ⟨u₂, hu₂S, hu₂max⟩ := hS_compact.exists_isMaxOn hS_ne hcont_κ
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by simp [S, h0] at hu₁S
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ by simp [S, h0] at hu₂S
  refine ⟨normalCurvature F ξ u₁, normalCurvature F ξ u₂,
    ⟨u₁, hu₁_ne, rfl⟩, ⟨u₂, hu₂_ne, rfl⟩, fun u hu ↦ ?_⟩
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let v : Fin 2 → ℝ := ‖u‖⁻¹ • u
  have hvS : v ∈ S := by
    simp only [S, Metric.mem_sphere, dist_zero_right, v, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  have hv_eq : normalCurvature F ξ v = normalCurvature F ξ u :=
    normalCurvature_smul F ξ (inv_ne_zero hnorm_pos.ne') u
  rw [← hv_eq]
  exact ⟨hu₁min hvS, hu₂max hvS⟩

/-- Maximum absolute principal normal curvature `max_{u ≠ 0} |κ(u)|` at `ξ`, realized over the
unit sphere `Metric.sphere 0 1`. -/
def maxAbsNormalCurvature (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((fun u : Fin 2 → ℝ ↦ |normalCurvature F ξ u|) '' Metric.sphere 0 1)

/-- Minimum radius of curvature `R_min = 1 / max |κ(u)|` at a curved regular point. -/
def minRadiusOfCurvature (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (maxAbsNormalCurvature F ξ)⁻¹

theorem maxAbsNormalCurvature_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    maxAbsNormalCurvature F ξ =
      sSup ((fun u : Fin 2 → ℝ ↦ |normalCurvature F ξ u|) '' Metric.sphere 0 1) := by rfl

theorem minRadiusOfCurvature_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    minRadiusOfCurvature F ξ = (maxAbsNormalCurvature F ξ)⁻¹ := by rfl

/-- At a regular point, `|κ(u)| ≤ maxAbsNormalCurvature F ξ` for all `u ≠ 0`. -/
theorem abs_normalCurvature_le_maxAbs
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hnc : normalCross F ξ ≠ 0) {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    |normalCurvature F ξ u| ≤ maxAbsNormalCurvature F ξ := by
  obtain ⟨κmin, κmax, _, _, hmem⟩ := exists_principalCurvature_bounds hnc
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let v : Fin 2 → ℝ := ‖u‖⁻¹ • u
  have hvS : v ∈ Metric.sphere (0 : Fin 2 → ℝ) 1 := by
    simp only [Metric.mem_sphere, dist_zero_right, v, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  have hv_eq : normalCurvature F ξ v = normalCurvature F ξ u :=
    normalCurvature_smul F ξ (inv_ne_zero hnorm_pos.ne') u
  have hbdd : BddAbove ((fun w : Fin 2 → ℝ ↦ |normalCurvature F ξ w|) '' Metric.sphere 0 1) := by
    refine ⟨max |κmin| |κmax|, ?_⟩
    rintro _ ⟨w, hwS, rfl⟩
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hwS
    have hw_Icc := hmem w hw_ne
    exact abs_le.mpr ⟨by linarith [le_max_left |κmin| |κmax|, neg_abs_le κmin, hw_Icc.1],
      by linarith [le_max_right |κmin| |κmax|, le_abs_self κmax, hw_Icc.2]⟩
  rw [maxAbsNormalCurvature_def, ← hv_eq]
  exact le_csSup hbdd ⟨v, hvS, rfl⟩

/-- At a regular `C²` non-flat point (`secondFundFormMat F ξ ≠ 0`),
`0 < maxAbsNormalCurvature F ξ` and `0 < minRadiusOfCurvature F ξ`. -/
theorem minRadiusOfCurvature_pos
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffAt ℝ 2 F ξ) (hnc : normalCross F ξ ≠ 0)
    (hII : secondFundFormMat F ξ ≠ 0) :
    0 < minRadiusOfCurvature F ξ := by
  have hnonzero_dir : ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ secondFundBilin F ξ u u ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hdiag : ∀ u : Fin 2 → ℝ, secondFundBilin F ξ u u = 0 := fun u ↦ by
      by_cases hu : u = 0
      · simp [hu]
      · exact hnone u hu
    have hpol : ∀ u v : Fin 2 → ℝ, secondFundBilin F ξ u v = 0 := fun u v ↦ by
      have hadd := hdiag (u + v)
      have hu := hdiag u
      have hv := hdiag v
      have hcomm := secondFundBilin_comm hF u v
      have hexp : secondFundBilin F ξ (u + v) (u + v) =
          secondFundBilin F ξ u u + 2 * secondFundBilin F ξ u v + secondFundBilin F ξ v v := by
        simp only [secondFundBilin_apply, Pi.add_apply, Fin.sum_univ_two] at *
        have hsym : secondFundFormMat F ξ 0 1 = secondFundFormMat F ξ 1 0 := by
          have h := congrFun (congrFun (secondFundFormMat_isSymm hF) 1) 0
          simpa [Matrix.transpose_apply] using h
        rw [hsym]; ring
      linarith
    apply hII
    ext i j
    have hij := hpol (Pi.single i 1) (Pi.single j 1)
    simpa [secondFundBilin_apply, Pi.single_apply] using hij
  obtain ⟨u, hu, hIIu⟩ := hnonzero_dir
  have hI : (firstFundForm F ξ).PosDef :=
    (firstFundForm_posDef_iff_normalCross_ne_zero F ξ).mpr hnc
  have hIu : 0 < firstFundBilin F ξ u u := by
    simpa only [firstFundBilin_def, star_trivial] using hI.dotProduct_mulVec_pos hu
  have hκ_pos : 0 < |normalCurvature F ξ u| := by
    rw [normalCurvature_def, abs_div, abs_of_pos hIu]
    exact div_pos (abs_pos.mpr hIIu) hIu
  rw [minRadiusOfCurvature_def, inv_pos]
  exact hκ_pos.trans_le (abs_normalCurvature_le_maxAbs hnc hu)

/-- Thickness parameter interval `T = (-τ / 2, τ / 2)` (`Article.tex:192`). -/
def thicknessInterval (τ : ℝ) : Set ℝ := Set.Ioo (-τ / 2) (τ / 2)

/-- Curvature-based slenderness ratio `η = R_min / τ` (`\eqref{eq: slenderness_ratio}`). -/
def slendernessCurvatureRatio (Rmin τ : ℝ) : ℝ := Rmin / τ

/-- Length-based slenderness ratio `ζ = L / τ` (`\eqref{eq: slenderness_ratio}`). -/
def slendernessLengthRatio (L τ : ℝ) : ℝ := L / τ

theorem thicknessInterval_def (τ : ℝ) : thicknessInterval τ = Set.Ioo (-τ / 2) (τ / 2) := by rfl

theorem slendernessCurvatureRatio_def (Rmin τ : ℝ) :
    slendernessCurvatureRatio Rmin τ = Rmin / τ := by rfl

theorem slendernessLengthRatio_def (L τ : ℝ) :
    slendernessLengthRatio L τ = L / τ := by rfl

/-- Admissibility condition `η = R_min / τ > 1 / 2` (`Article.tex:213`). -/
def IsAdmissibleSlenderness (Rmin τ : ℝ) : Prop :=
  (1 / 2 : ℝ) < slendernessCurvatureRatio Rmin τ

theorem isAdmissibleSlenderness_iff (Rmin τ : ℝ) :
    IsAdmissibleSlenderness Rmin τ ↔ (1 / 2 : ℝ) < Rmin / τ := Iff.rfl

/-- Under `0 < τ` and admissibility `η = R_min / τ > 1 / 2`, every coordinate `ξ₃ ∈ (-τ/2, τ/2)`
satisfies `|ξ₃| < R_min`. -/
theorem abs_lt_of_mem_thicknessInterval {Rmin τ ξ₃ : ℝ} (hτ : 0 < τ)
    (hadm : IsAdmissibleSlenderness Rmin τ) (hξ : ξ₃ ∈ thicknessInterval τ) :
    |ξ₃| < Rmin := by
  have hR : τ / 2 < Rmin := by
    rw [isAdmissibleSlenderness_iff, lt_div_iff₀ hτ] at hadm
    linarith
  rw [thicknessInterval_def, Set.mem_Ioo] at hξ
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

end SurfaceGeometry

/-! ### 2. Canonical 3D extension chart, volume basis, and determinant identities -/

section VolumeGeometry

/-- Projection of 3D curvilinear coordinates `(ξ₁, ξ₂, ξ₃)` onto surface parameters `(ξ₁, ξ₂)`. -/
def surfCoordCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ toLp 2 ![ξ 0, ξ 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
    1
    fun ξ ↦ by
      rw [one_mul]
      dsimp
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (ξ 2)]

@[simp, grind =]
theorem surfCoordCLM_apply (ξ : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    surfCoordCLM ξ i = ξ ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
  fin_cases i <;> rfl

@[simp]
theorem surfCoordCLM_single_zero :
    surfCoordCLM (EuclideanSpace.single (0 : Fin 3) 1) = EuclideanSpace.single (0 : Fin 2) 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

@[simp]
theorem surfCoordCLM_single_one :
    surfCoordCLM (EuclideanSpace.single (1 : Fin 3) 1) = EuclideanSpace.single (1 : Fin 2) 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

@[simp]
theorem surfCoordCLM_single_two :
    surfCoordCLM (EuclideanSpace.single (2 : Fin 3) 1) = 0 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.single]

/-- Canonical 3D thickness extension chart `G(ξ₁, ξ₂, ξ₃) = F(ξ₁, ξ₂) + ξ₃ a₃(ξ₁, ξ₂)`. -/
def shellExtension (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  F (surfCoordCLM ξ) + ξ 2 • unitNormal F (surfCoordCLM ξ)

theorem shellExtension_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    shellExtension F ξ = F (surfCoordCLM ξ) + ξ 2 • unitNormal F (surfCoordCLM ξ) := by rfl

/-- Coordinate partial derivative `a_{3,α}` of the surface unit normal vector `a₃`. -/
def unitNormalDeriv (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (unitNormal F) ξ (EuclideanSpace.single α 1)

theorem unitNormalDeriv_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    unitNormalDeriv F ξ α = fderiv ℝ (unitNormal F) ξ (EuclideanSpace.single α 1) := by rfl

/-- Volume covariant basis vectors `g₁ = a₁ + ξ₃ a_{3,1}`, `g₂ = a₂ + ξ₃ a_{3,2}`, `g₃ = a₃`. -/
def volumeCovariantBasis (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  match i with
  | 0 => paramTangent F (surfCoordCLM ξ) 0 + ξ 2 • unitNormalDeriv F (surfCoordCLM ξ) 0
  | 1 => paramTangent F (surfCoordCLM ξ) 1 + ξ 2 • unitNormalDeriv F (surfCoordCLM ξ) 1
  | 2 => unitNormal F (surfCoordCLM ξ)

@[simp, grind =]
theorem volumeCovariantBasis_zero (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    volumeCovariantBasis F ξ 0 =
      paramTangent F (surfCoordCLM ξ) 0 + ξ 2 • unitNormalDeriv F (surfCoordCLM ξ) 0 := by rfl

@[simp, grind =]
theorem volumeCovariantBasis_one (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    volumeCovariantBasis F ξ 1 =
      paramTangent F (surfCoordCLM ξ) 1 + ξ 2 • unitNormalDeriv F (surfCoordCLM ξ) 1 := by rfl

@[simp, grind =]
theorem volumeCovariantBasis_two (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    volumeCovariantBasis F ξ 2 = unitNormal F (surfCoordCLM ξ) := by rfl

/-- Matrix whose columns are three vectors `v 0, v 1, v 2 : EuclideanSpace ℝ (Fin 3)`. -/
def colsMatrix (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun row col ↦ v col row

theorem colsMatrix_def (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    colsMatrix v = Matrix.of fun row col ↦ v col row := by rfl

@[simp, grind =]
theorem colsMatrix_apply (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (row col : Fin 3) :
    colsMatrix v row col = v col row := by rfl

/-- Action of `colsMatrix v` on the `j`-th standard basis vector `e_j` yields column `v j`. -/
theorem colsMatrix_mulVec_single (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    colsMatrix v *ᵥ Pi.single j (1 : ℝ) = ofLp (v j) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Matrix `A = [a₁, a₂, a₃]` formed by the surface covariant tangents and unit normal. -/
def surfaceFrameMatrix (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  colsMatrix ![paramTangent F ξ 0, paramTangent F ξ 1, unitNormal F ξ]

/-- Matrix `X = [a_{3,1}, a_{3,2}, 0]` of normal derivatives. -/
def normalDerivMatrix (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  colsMatrix ![unitNormalDeriv F ξ 0, unitNormalDeriv F ξ 1, 0]

/-- Volume Jacobian matrix `[g₁, g₂, g₃]` of the 3D shell chart `G`. -/
def volumeJacobian (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  colsMatrix (volumeCovariantBasis F ξ)

theorem surfaceFrameMatrix_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    surfaceFrameMatrix F ξ =
      colsMatrix ![paramTangent F ξ 0, paramTangent F ξ 1, unitNormal F ξ] := by rfl

theorem normalDerivMatrix_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    normalDerivMatrix F ξ =
      colsMatrix ![unitNormalDeriv F ξ 0, unitNormalDeriv F ξ 1, 0] := by rfl

theorem volumeJacobian_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    volumeJacobian F ξ = colsMatrix (volumeCovariantBasis F ξ) := by rfl

/-- Decomposition `∇G = A + ξ₃ X` (`Article.tex:1165`). -/
theorem volumeJacobian_eq_add_smul
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    volumeJacobian F ξ =
      surfaceFrameMatrix F (surfCoordCLM ξ) + ξ 2 • normalDerivMatrix F (surfCoordCLM ξ) := by
  ext row col
  fin_cases col <;> simp [volumeJacobian_def, surfaceFrameMatrix_def, normalDerivMatrix_def]

/-- Differentiability of `normalCross F` at a `C²` point of `F`. -/
private lemma differentiableAt_normalCross
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffAt ℝ 2 F p) :
    DifferentiableAt ℝ (normalCross F) p := by
  have hT : ∀ α : Fin 2, DifferentiableAt ℝ (fun q ↦ paramTangent F q α) p := fun α ↦ by
    simpa only [paramTangent_def] using
      (hF.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single α 1)).differentiableAt
  have hcoord : ∀ k : Fin 3,
      DifferentiableAt ℝ (fun q ↦ (paramTangent F q 0) k) p ∧
      DifferentiableAt ℝ (fun q ↦ (paramTangent F q 1) k) p := fun k ↦ by
    let pr : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k
    exact ⟨pr.differentiableAt.comp p (hT 0), pr.differentiableAt.comp p (hT 1)⟩
  have hcross : ∀ k : Fin 3, DifferentiableAt ℝ (fun q ↦ normalCross F q k) p := fun k ↦ by
    have h0 := hcoord 0
    have h1 := hcoord 1
    have h2 := hcoord 2
    fin_cases k
    · simp only [normalCross_def, PiLp.toLp_apply, cross_apply]
      exact (h1.1.fun_mul h2.2).fun_sub (h2.1.fun_mul h1.2)
    · simp only [normalCross_def, PiLp.toLp_apply, cross_apply]
      exact (h2.1.fun_mul h0.2).fun_sub (h0.1.fun_mul h2.2)
    · simp only [normalCross_def, PiLp.toLp_apply, cross_apply]
      exact (h0.1.fun_mul h1.2).fun_sub (h1.1.fun_mul h0.2)
  have hsum : normalCross F =
      fun q ↦ ∑ k : Fin 3, normalCross F q k • EuclideanSpace.single k (1 : ℝ) := by
    ext q i; simp [EuclideanSpace.single, Pi.single_apply]
  rw [hsum]
  exact DifferentiableAt.fun_sum fun k _ ↦ (hcross k).smul_const _

/-- Differentiability of `unitNormal F` at a `C²` regular point. -/
theorem differentiableAt_unitNormal
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiffAt ℝ 2 F p) (hnc : normalCross F p ≠ 0) :
    DifferentiableAt ℝ (unitNormal F) p := by
  have hnc_diff : DifferentiableAt ℝ (normalCross F) p := differentiableAt_normalCross hF
  have hnorm : DifferentiableAt ℝ (fun q ↦ ‖normalCross F q‖) p := hnc_diff.norm ℝ hnc
  have hinv : DifferentiableAt ℝ (fun q ↦ ‖normalCross F q‖⁻¹) p :=
    hnorm.inv (norm_ne_zero_iff.mpr hnc)
  have heq : unitNormal F = fun q ↦ ‖normalCross F q‖⁻¹ • normalCross F q :=
    funext (unitNormal_def F)
  rw [heq]
  exact hinv.fun_smul hnc_diff

/-- Partial derivatives of the 3D shell chart `G` equal the volume covariant basis `g_i`. -/
theorem fderiv_shellExtension_single
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {ξ : EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffAt ℝ 2 F (surfCoordCLM ξ)) (hnc : normalCross F (surfCoordCLM ξ) ≠ 0)
    (i : Fin 3) :
    fderiv ℝ (shellExtension F) ξ (EuclideanSpace.single i 1) =
      volumeCovariantBasis F ξ i := by
  have hF_diff : DifferentiableAt ℝ F (surfCoordCLM ξ) :=
    hF.differentiableAt (by simp)
  have hN_diff : DifferentiableAt ℝ (unitNormal F) (surfCoordCLM ξ) :=
    differentiableAt_unitNormal hF hnc
  have h1 : DifferentiableAt ℝ (fun ζ ↦ F (surfCoordCLM ζ)) ξ :=
    hF_diff.comp ξ surfCoordCLM.differentiableAt
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2
  have h2 : DifferentiableAt ℝ (fun ζ ↦ p2 ζ • unitNormal F (surfCoordCLM ζ)) ξ :=
    p2.differentiableAt.fun_smul (hN_diff.comp ξ surfCoordCLM.differentiableAt)
  have hf1 : fderiv ℝ (fun ζ ↦ F (surfCoordCLM ζ)) ξ =
      (fderiv ℝ F (surfCoordCLM ξ)).comp surfCoordCLM :=
    (hF_diff.hasFDerivAt.comp ξ surfCoordCLM.hasFDerivAt).fderiv
  have hf2 : fderiv ℝ (fun ζ ↦ p2 ζ • unitNormal F (surfCoordCLM ζ)) ξ =
      p2 ξ • ((fderiv ℝ (unitNormal F) (surfCoordCLM ξ)).comp surfCoordCLM) +
        p2.smulRight (unitNormal F (surfCoordCLM ξ)) := by
    have hcomp : HasFDerivAt (fun ζ ↦ unitNormal F (surfCoordCLM ζ))
        ((fderiv ℝ (unitNormal F) (surfCoordCLM ξ)).comp surfCoordCLM) ξ :=
      hN_diff.hasFDerivAt.comp ξ surfCoordCLM.hasFDerivAt
    exact (p2.hasFDerivAt.smul hcomp).fderiv
  change fderiv ℝ (fun ζ ↦ F (surfCoordCLM ζ) + p2 ζ • unitNormal F (surfCoordCLM ζ)) ξ
    (EuclideanSpace.single i 1) = volumeCovariantBasis F ξ i
  rw [fderiv_fun_add h1 h2, add_apply, hf1, hf2]
  fin_cases i
  · simp [p2, paramTangent_def, unitNormalDeriv_def]
  · simp [p2, paramTangent_def, unitNormalDeriv_def]
  · simp [p2, EuclideanSpace.single]

end VolumeGeometry

end Papers.arxiv_2509_00522

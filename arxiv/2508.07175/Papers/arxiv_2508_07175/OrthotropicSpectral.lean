module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dambaru Bhatta, Saugata Ghosh, S. M.
   Mallikarjunaiah, "Computational investigation of crack-tip fields in a compressed nonlinear
   strain-limiting material", arXiv:2508.07175, https://arxiv.org/abs/2508.07175. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dambaru Bhatta, Saugata Ghosh, and
S. M. Mallikarjunaiah, "Computational investigation of crack-tip fields in a compressed nonlinear
strain-limiting material", arXiv:2508.07175 (v1), https://arxiv.org/abs/2508.07175. Original paper
copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2508_07175/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Papers.arxiv_2508_07175.KinematicsAndTensors

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Fourth-Order Orthotropic Elasticity, Spectral Square Roots, and Compliance Operators

This module formalizes the fourth-order orthotropic linearized elasticity operator, sharp algebraic
positivity criteria for isotropic and fiber-aligned planar materials, orthogonal equivariance and
anisotropic symmetry breaking, spectral square-root and compliance operators with exact operator
norms, and planar isotropic compressive axial shrinkage and transverse Poisson expansion for
`arXiv:2508.07175v1`.

## Main declarations

- **Orthotropic linearized elasticity and positivity**:
  `Papers.arxiv_2508_07175.orthotropicElasticity`,
  `Papers.arxiv_2508_07175.isSymmetric_orthotropicElasticity`,
  `Papers.arxiv_2508_07175.IsSymmPosDefOp`,
  `Papers.arxiv_2508_07175.isSymmPosDefOp_orthotropicElasticity`,
  `Papers.arxiv_2508_07175.isSymmPosDefOp_orthotropicElasticity_isotropic_iff`,
  `Papers.arxiv_2508_07175.isSymmPosDefOp_orthotropicElasticity_fiberTensor1_iff`,
  `Papers.arxiv_2508_07175.isSymmPosDefOp_orthotropicElasticity_fiberTensor2_iff`,
  `Papers.arxiv_2508_07175.not_isSymmPosDefOp_orthotropicElasticity_neg_anisotropy_witness`,
  `Papers.arxiv_2508_07175.orthotropicElasticity_isotropic_conjSymm`,
  `Papers.arxiv_2508_07175.orthotropicElasticity_fiberTensor1_rot90_ne`.
- **Spectral eigenvalues, square roots, and compliance operators**:
  `Papers.arxiv_2508_07175.minEig`, `Papers.arxiv_2508_07175.maxEig`,
  `Papers.arxiv_2508_07175.minEig_mul_norm_sq_le_inner`,
  `Papers.arxiv_2508_07175.inner_le_maxEig_mul_norm_sq`,
  `Papers.arxiv_2508_07175.exists_unit_eigenvector_minEig`,
  `Papers.arxiv_2508_07175.sqrtOp`, `Papers.arxiv_2508_07175.complianceOp`,
  `Papers.arxiv_2508_07175.complianceSqrtOp`,
  `Papers.arxiv_2508_07175.opNorm_complianceSqrtOp`,
  `Papers.arxiv_2508_07175.opNorm_complianceOp`.
- **Planar isotropic compression and Poisson expansion**:
  `Papers.arxiv_2508_07175.pureShear2D`,
  `Papers.arxiv_2508_07175.minEig_orthotropicElasticity_isotropic_2D`,
  `Papers.arxiv_2508_07175.complianceOp_orthotropicElasticity_isotropic_apply`,
  `Papers.arxiv_2508_07175.uniaxialCompression2D`,
  `Papers.arxiv_2508_07175.complianceOp_isotropic_uniaxialCompression2D_vertical_neg`,
  `Papers.arxiv_2508_07175.complianceOp_isotropic_uniaxialCompression2D_horizontal_pos`.

## Source correspondence

- `compression_draft.tex` (`arXiv:2508.07175v1`):
  - Section 2.1, equation `\label{E-def}` (lines 262–268): fourth-order orthotropic linearized
    elasticity tensor `𝔼[ε] = 2μ ε + λ tr(ε) I + γ (ε : M) M`, inverse compliance tensor `𝕂 = 𝔼⁻¹`,
    and positive-definite self-adjoint square roots `𝔼^{1/2}` and `𝕂^{1/2}`.
  - Section 5.1 (line 486): isotropic compressive response exhibiting axial shrinkage along the
    applied compressive force and transverse Poisson expansion perpendicular to it.
  - Sections 5.2–5.3 (lines 584–586, 632–634): orthotropic fiber-reinforced elasticity along
    `M₁ = e₁ ⊗ e₁` and `M₂ = e₂ ⊗ e₂`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2508_07175

/-! ### Fourth-Order Orthotropic Elasticity Tensor, Positivity, and Symmetry Breaking -/

section OrthotropicElasticity

/-- Fourth-order orthotropic linearized elasticity operator
`𝔼[ε] = 2μ ε + λ tr(ε) I + γ ⟨ε, M⟩ M` on `SymmTensor d`. -/
noncomputable def orthotropicElasticity {d : ℕ} (μ lam γ : ℝ) (M : SymmTensor d) :
    SymmTensor d →ₗ[ℝ] SymmTensor d where
  toFun ε := (2 * μ) • ε + (lam * symmTrace ε) • oneSymm d + (γ * ⟪ε, M⟫_ℝ) • M
  map_add' _ _ := by simp only [smul_add, symmTrace_add, mul_add, add_smul, inner_add_left]; abel
  map_smul' _ _ := by
    simp only [RingHom.id_apply, smul_smul, symmTrace_smul, real_inner_smul_left]
    apply Subtype.ext; ext i j
    simp only [SetLike.val_smul, Submodule.coe_add, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring

theorem orthotropicElasticity_def {d : ℕ} (μ lam γ : ℝ) (M ε : SymmTensor d) :
    orthotropicElasticity μ lam γ M ε =
      (2 * μ) • ε + (lam * symmTrace ε) • oneSymm d + (γ * ⟪ε, M⟫_ℝ) • M := by rfl

@[simp, grind =] theorem orthotropicElasticity_apply {d : ℕ} (μ lam γ : ℝ) (M ε : SymmTensor d) :
    orthotropicElasticity μ lam γ M ε =
      (2 * μ) • ε + (lam * symmTrace ε) • oneSymm d + (γ * ⟪ε, M⟫_ℝ) • M := by rfl

@[simp] theorem orthotropicElasticity_zero_anisotropy {d : ℕ} (μ lam : ℝ) (M : SymmTensor d) :
    orthotropicElasticity μ lam 0 M = orthotropicElasticity μ lam 0 0 := by ext ε i j; simp

/-- Bilinear energy pairing of `orthotropicElasticity μ lam γ M`. -/
theorem inner_orthotropicElasticity_left {d : ℕ} (μ lam γ : ℝ) (M ε η : SymmTensor d) :
    ⟪orthotropicElasticity μ lam γ M ε, η⟫_ℝ =
      2 * μ * ⟪ε, η⟫_ℝ + lam * symmTrace ε * symmTrace η + γ * ⟪ε, M⟫_ℝ * ⟪η, M⟫_ℝ := by
  rw [orthotropicElasticity_apply, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, inner_oneSymm_left, real_inner_comm M η]

/-- Quadratic strain-energy form of `orthotropicElasticity μ lam γ M`. -/
theorem inner_orthotropicElasticity_self {d : ℕ} (μ lam γ : ℝ) (M ε : SymmTensor d) :
    ⟪orthotropicElasticity μ lam γ M ε, ε⟫_ℝ =
      2 * μ * ‖ε‖ ^ 2 + lam * symmTrace ε ^ 2 + γ * ⟪ε, M⟫_ℝ ^ 2 := by
  rw [inner_orthotropicElasticity_left, real_inner_self_eq_norm_sq]; ring

/-- Self-adjointness of `orthotropicElasticity μ lam γ M` for all `μ, lam, γ` and `M`. -/
theorem isSymmetric_orthotropicElasticity {d : ℕ} (μ lam γ : ℝ) (M : SymmTensor d) :
    (orthotropicElasticity μ lam γ M).IsSymmetric := by
  intro ε η
  rw [inner_orthotropicElasticity_left, real_inner_comm (orthotropicElasticity μ lam γ M η) ε,
    inner_orthotropicElasticity_left, real_inner_comm ε η]
  ring

/-- Predicate asserting that `EOp : SymmTensor d →ₗ[ℝ] SymmTensor d` is symmetric and strictly
positive definite on nonzero symmetric tensors. -/
def IsSymmPosDefOp {d : ℕ} (EOp : SymmTensor d →ₗ[ℝ] SymmTensor d) : Prop :=
  EOp.IsSymmetric ∧ ∀ ε : SymmTensor d, ε ≠ 0 → 0 < ⟪EOp ε, ε⟫_ℝ

theorem isSymmPosDefOp_def {d : ℕ} (EOp : SymmTensor d →ₗ[ℝ] SymmTensor d) :
    IsSymmPosDefOp EOp = (EOp.IsSymmetric ∧ ∀ ε : SymmTensor d, ε ≠ 0 → 0 < ⟪EOp ε, ε⟫_ℝ) := by rfl

@[simp, grind =] theorem isSymmPosDefOp_iff {d : ℕ} {EOp : SymmTensor d →ₗ[ℝ] SymmTensor d} :
    IsSymmPosDefOp EOp ↔ EOp.IsSymmetric ∧ ∀ ε : SymmTensor d, ε ≠ 0 → 0 < ⟪EOp ε, ε⟫_ℝ := by rfl

/-- Symmetry projection from `IsSymmPosDefOp EOp`. -/
theorem IsSymmPosDefOp.isSymmetric {d : ℕ} {EOp : SymmTensor d →ₗ[ℝ] SymmTensor d}
    (hPD : IsSymmPosDefOp EOp) : EOp.IsSymmetric := (isSymmPosDefOp_iff.mp hPD).1

/-- Strict positivity projection from `IsSymmPosDefOp EOp`. -/
theorem IsSymmPosDefOp.inner_pos {d : ℕ} {EOp : SymmTensor d →ₗ[ℝ] SymmTensor d}
    (hPD : IsSymmPosDefOp EOp) {ε : SymmTensor d} (hε : ε ≠ 0) : 0 < ⟪EOp ε, ε⟫_ℝ :=
  (isSymmPosDefOp_iff.mp hPD).2 ε hε

/-- Nonnegativity of `⟪EOp ε, ε⟫_ℝ` for any symmetric positive-definite `EOp`. -/
theorem IsSymmPosDefOp.inner_nonneg {d : ℕ} {EOp : SymmTensor d →ₗ[ℝ] SymmTensor d}
    (hPD : IsSymmPosDefOp EOp) (ε : SymmTensor d) : 0 ≤ ⟪EOp ε, ε⟫_ℝ := by
  by_cases hε : ε = 0
  · subst hε; simp
  · exact (hPD.inner_pos hε).le

/-- Positive definiteness of `orthotropicElasticity μ lam γ M` whenever `0 < μ`, `0 ≤ lam`, and
`0 ≤ γ`. -/
theorem isSymmPosDefOp_orthotropicElasticity {d : ℕ} {μ lam γ : ℝ} (M : SymmTensor d)
    (hμ : 0 < μ) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) :
    IsSymmPosDefOp (orthotropicElasticity μ lam γ M) := by
  rw [isSymmPosDefOp_iff]
  refine ⟨isSymmetric_orthotropicElasticity μ lam γ M, fun ε hε ↦ ?_⟩
  rw [inner_orthotropicElasticity_self]
  have hnorm : 0 < ‖ε‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hε)
  linarith [mul_pos (by positivity : (0 : ℝ) < 2 * μ) hnorm,
    mul_nonneg hlam (sq_nonneg (symmTrace ε)), mul_nonneg hγ (sq_nonneg ⟪ε, M⟫_ℝ)]

/-- Sharp necessary and sufficient condition for positive definiteness of isotropic linearized
elasticity (`γ = 0`) on `SymmTensor d` for `2 ≤ d`: `0 < μ ∧ 0 < 2 * μ + d * lam`. -/
theorem isSymmPosDefOp_orthotropicElasticity_isotropic_iff {d : ℕ} (hd : 2 ≤ d)
    {μ lam : ℝ} (M : SymmTensor d) :
    IsSymmPosDefOp (orthotropicElasticity μ lam 0 M) ↔
      0 < μ ∧ 0 < 2 * μ + (d : ℝ) * lam := by
  refine ⟨fun hPD ↦ ?_, fun ⟨hμ, hbulk⟩ ↦ ?_⟩
  · let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1]
    let S : SymmTensor d :=
      mkSymm (Matrix.isSymm_diagonal (Pi.single i0 (1 : ℝ) - Pi.single i1 (1 : ℝ)))
    have hS_ne : S ≠ 0 := fun hS0 ↦ by
      have h := congrFun (congrFun (congrArg Subtype.val hS0) i0) i0
      simp [S, Pi.single_eq_of_ne hi01] at h
    have hS_tr : symmTrace S = 0 := by
      rw [symmTrace_mkSymm, Matrix.trace]; simp [Pi.sub_apply, Finset.sum_sub_distrib]
    have hS_pos := hPD.inner_pos hS_ne
    rw [inner_orthotropicElasticity_self, hS_tr] at hS_pos
    have hμ : 0 < μ := by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hS_ne)]
    have hI_ne : (oneSymm d : SymmTensor d) ≠ 0 := fun hI0 ↦ by
      simpa using congrFun (congrFun (congrArg Subtype.val hI0) i0) i0
    have hI_pos := hPD.inner_pos hI_ne
    rw [inner_orthotropicElasticity_self, norm_sq_oneSymm, symmTrace_oneSymm] at hI_pos
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact ⟨hμ, by nlinarith⟩
  · rw [isSymmPosDefOp_iff]
    refine ⟨isSymmetric_orthotropicElasticity μ lam 0 M, fun ε hε ↦ ?_⟩
    rw [inner_orthotropicElasticity_self]
    have hnorm : 0 < ‖ε‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hε)
    have hcs : symmTrace ε ^ 2 ≤ (d : ℝ) * ‖ε‖ ^ 2 := by
      have h := real_inner_mul_inner_self_le ε (oneSymm d)
      rw [inner_oneSymm_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        norm_sq_oneSymm] at h
      linarith [sq (symmTrace ε)]
    by_cases hlam : 0 ≤ lam
    · linarith [mul_pos (by positivity : (0 : ℝ) < 2 * μ) hnorm,
        mul_nonneg hlam (sq_nonneg (symmTrace ε))]
    · push Not at hlam
      linarith [mul_le_mul_of_nonpos_left hcs hlam.le, mul_pos hbulk hnorm]

/-- Covariant transformation of `orthotropicElasticity` under `conjSymm Q`. -/
theorem conjSymm_orthotropicElasticity {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (μ lam γ : ℝ) (M ε : SymmTensor d) :
    conjSymm Q (orthotropicElasticity μ lam γ M ε) =
      orthotropicElasticity μ lam γ (conjSymm Q M) (conjSymm Q ε) := by
  simp only [orthotropicElasticity_apply, map_add, map_smul, conjSymm_oneSymm,
    symmTrace_conjSymm, (conjSymm Q).inner_map_map]

/-- Full `O(d)` orthogonal equivariance of isotropic linearized elasticity (`γ = 0`). -/
theorem orthotropicElasticity_isotropic_conjSymm {d : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (μ lam : ℝ) (M ε : SymmTensor d) :
    orthotropicElasticity μ lam 0 M (conjSymm Q ε) =
      conjSymm Q (orthotropicElasticity μ lam 0 M ε) := by
  rw [conjSymm_orthotropicElasticity]; simp

private lemma inner_orthotropic_fiber1_eq (μ lam γ : ℝ) (ε : Sym2Tensor) :
    ⟪orthotropicElasticity μ lam γ fiberTensor1 ε, ε⟫_ℝ =
      (2 * μ + lam + γ) * (ε : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
        2 * lam * (ε : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (ε : Matrix (Fin 2) (Fin 2) ℝ) 1 1 +
        (2 * μ + lam) * (ε : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 +
        4 * μ * (ε : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 := by
  rw [inner_orthotropicElasticity_self, norm_sq_symmTensor_eq_sum, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two, symmTrace_def, Matrix.trace, Fin.sum_univ_two,
    inner_fiberTensor1_right, symmTensor_coe_comm ε 1 0]
  simp only [Matrix.diag_apply]; ring

/-- Sharp necessary and sufficient condition for positive definiteness of planar fiber-aligned
orthotropic elasticity with `M = fiberTensor1`:
`0 < μ ∧ 0 < 2 * μ + lam ∧ 0 < 4 * μ * (μ + lam) + γ * (2 * μ + lam)`. -/
theorem isSymmPosDefOp_orthotropicElasticity_fiberTensor1_iff {μ lam γ : ℝ} :
    IsSymmPosDefOp (orthotropicElasticity μ lam γ fiberTensor1) ↔
      0 < μ ∧ 0 < 2 * μ + lam ∧ 0 < 4 * μ * (μ + lam) + γ * (2 * μ + lam) := by
  refine ⟨fun hPD ↦ ?_, fun ⟨hμ, hB, hD⟩ ↦ ?_⟩
  · let S : Sym2Tensor := mkSymm (isSymm_of_fin2 0 0 1)
    have hS_ne : S ≠ 0 := fun h0 ↦ by
      simpa [S] using congrFun (congrFun (congrArg Subtype.val h0) 0) 1
    have hS_pos := hPD.inner_pos hS_ne
    rw [inner_orthotropic_fiber1_eq] at hS_pos
    simp only [S, coe_mkSymm, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hS_pos
    have hμ : 0 < μ := by linarith
    have hM2_ne : (fiberTensor2 : Sym2Tensor) ≠ 0 := fun h0 ↦ by
      simpa using congrFun (congrFun (congrArg Subtype.val h0) 1) 1
    have hM2_pos := hPD.inner_pos hM2_ne
    rw [inner_orthotropic_fiber1_eq] at hM2_pos
    simp only [coe_fiberTensor2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hM2_pos
    have hB : 0 < 2 * μ + lam := by linarith
    let W : Sym2Tensor := mkSymm (isSymm_of_fin2 (2 * μ + lam) (-lam) 0)
    have hW_ne : W ≠ 0 := fun h0 ↦ by
      have h := congrFun (congrFun (congrArg Subtype.val h0) 0) 0
      simp only [W, coe_mkSymm, Submodule.coe_zero, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.zero_apply] at h
      linarith
    have hW_pos := hPD.inner_pos hW_ne
    rw [inner_orthotropic_fiber1_eq] at hW_pos
    simp only [W, coe_mkSymm, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hW_pos
    have hW_eq : (2 * μ + lam + γ) * (2 * μ + lam) ^ 2 + 2 * lam * (2 * μ + lam) * -lam +
        (2 * μ + lam) * (-lam) ^ 2 + 4 * μ * 0 ^ 2 =
        (2 * μ + lam) * (4 * μ * (μ + lam) + γ * (2 * μ + lam)) := by ring
    rw [hW_eq] at hW_pos
    exact ⟨hμ, hB, (mul_pos_iff_of_pos_left hB).mp hW_pos⟩
  · rw [isSymmPosDefOp_iff]
    refine ⟨isSymmetric_orthotropicElasticity μ lam γ fiberTensor1, fun ε hε ↦ ?_⟩
    let x := (ε : Matrix (Fin 2) (Fin 2) ℝ) 0 0
    let y := (ε : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    let z := (ε : Matrix (Fin 2) (Fin 2) ℝ) 0 1
    have hz_symm : (ε : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = z := symmTensor_coe_comm ε 1 0
    have hid : (2 * μ + lam) * ⟪orthotropicElasticity μ lam γ fiberTensor1 ε, ε⟫_ℝ =
        ((2 * μ + lam) * y + lam * x) ^ 2 +
          (4 * μ * (μ + lam) + γ * (2 * μ + lam)) * x ^ 2 + 4 * μ * (2 * μ + lam) * z ^ 2 := by
      rw [inner_orthotropic_fiber1_eq]; dsimp only [x, y, z]; ring
    suffices hpos : 0 < (2 * μ + lam) * ⟪orthotropicElasticity μ lam γ fiberTensor1 ε, ε⟫_ℝ from
      (mul_pos_iff_of_pos_left hB).mp hpos
    rw [hid]; by_contra! hle
    have hx : x = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ((2 * μ + lam) * y + lam * x), sq_nonneg x, sq_nonneg z, mul_pos hμ hB])
    have hz : z = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ((2 * μ + lam) * y + lam * x), sq_nonneg x, sq_nonneg z, mul_pos hμ hB])
    rw [hx, hz] at hle
    have hy0 : (2 * μ + lam) * y + lam * 0 = 0 := sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ((2 * μ + lam) * y + lam * 0)])
    rw [mul_zero, add_zero] at hy0
    have hy : y = 0 := (mul_eq_zero.mp hy0).resolve_left hB.ne'
    apply hε; apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j
    · exact hx
    · exact hz
    · exact hz_symm.trans hz
    · exact hy

/-- Sharp necessary and sufficient condition for positive definiteness of planar fiber-aligned
orthotropic elasticity with `M = fiberTensor2`. -/
theorem isSymmPosDefOp_orthotropicElasticity_fiberTensor2_iff {μ lam γ : ℝ} :
    IsSymmPosDefOp (orthotropicElasticity μ lam γ fiberTensor2) ↔
      0 < μ ∧ 0 < 2 * μ + lam ∧ 0 < 4 * μ * (μ + lam) + γ * (2 * μ + lam) := by
  rw [← isSymmPosDefOp_orthotropicElasticity_fiberTensor1_iff]
  refine ⟨fun hPD ↦ isSymmPosDefOp_iff.mpr ⟨isSymmetric_orthotropicElasticity _ _ _ _,
      fun ε hε ↦ ?_⟩,
    fun hPD ↦ isSymmPosDefOp_iff.mpr ⟨isSymmetric_orthotropicElasticity _ _ _ _,
      fun ε hε ↦ ?_⟩⟩
  · have hrot_ne : conjSymm rot90Orthogonal ε ≠ 0 :=
      (map_ne_zero_iff (conjSymm rot90Orthogonal) (conjSymm rot90Orthogonal).injective).mpr hε
    have h := hPD.inner_pos hrot_ne
    rwa [← conjSymm_rot90Orthogonal_fiberTensor1, ← conjSymm_orthotropicElasticity,
      (conjSymm rot90Orthogonal).inner_map_map] at h
  · have hrot_ne : conjSymm rot90Orthogonal ε ≠ 0 :=
      (map_ne_zero_iff (conjSymm rot90Orthogonal) (conjSymm rot90Orthogonal).injective).mpr hε
    have h := hPD.inner_pos hrot_ne
    have hconj : orthotropicElasticity μ lam γ fiberTensor1 (conjSymm rot90Orthogonal ε) =
        conjSymm rot90Orthogonal (orthotropicElasticity μ lam γ fiberTensor2 ε) := by
      rw [conjSymm_orthotropicElasticity, conjSymm_rot90Orthogonal_fiberTensor2]
    rwa [hconj, (conjSymm rot90Orthogonal).inner_map_map] at h

/-- Concrete loss-of-ellipticity witness for strongly negative fiber modulus `γ = -3` with
`μ = 1` and `lam = 1`. -/
theorem not_isSymmPosDefOp_orthotropicElasticity_neg_anisotropy_witness :
    ¬ IsSymmPosDefOp (orthotropicElasticity 1 1 (-3) fiberTensor1) := by
  rw [isSymmPosDefOp_orthotropicElasticity_fiberTensor1_iff]; norm_num

/-- Nonzero fiber modulus `γ ≠ 0` breaks `rot90Orthogonal` rotational equivariance of
`orthotropicElasticity μ lam γ fiberTensor1` on `fiberTensor1`. -/
theorem orthotropicElasticity_fiberTensor1_rot90_ne {μ lam γ : ℝ} (hγ : γ ≠ 0) :
    orthotropicElasticity μ lam γ fiberTensor1 (conjSymm rot90Orthogonal fiberTensor1) ≠
      conjSymm rot90Orthogonal (orthotropicElasticity μ lam γ fiberTensor1 fiberTensor1) := by
  intro heq
  rw [conjSymm_rot90Orthogonal_fiberTensor1, conjSymm_orthotropicElasticity,
    conjSymm_rot90Orthogonal_fiberTensor1] at heq
  have h11 := congrFun (congrFun (congrArg Subtype.val heq) 1) 1
  simp only [orthotropicElasticity_apply, inner_fiberTensor1_right, symmTrace_fiberTensor2,
    inner_fiberTensor2_left, Submodule.coe_add, SetLike.val_smul, coe_fiberTensor1,
    coe_fiberTensor2, coe_oneSymm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_eq] at h11
  exact hγ (by linarith)

end OrthotropicElasticity

/-! ### Spectral Square Root, Compliance Operator, and Sharp Operator Norms -/

section SpectralCalculus

private def diagEuclideanLin {m : ℕ} (w : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun v := WithLp.toLp 2 (fun i ↦ w i * v i)
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' _ _ := by ext i; simp [mul_left_comm]

@[simp] private lemma diagEuclideanLin_apply {m : ℕ} (w : Fin m → ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) : diagEuclideanLin w v i = w i * v i := rfl

private lemma inner_diagEuclideanLin_left {m : ℕ} (w : Fin m → ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪diagEuclideanLin w u, v⟫_ℝ = ⟪u, diagEuclideanLin w v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, diagEuclideanLin_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def spectralCLM {d : ℕ} {EOp : SymmTensor d →ₗ[ℝ] SymmTensor d}
    (hSymm : EOp.IsSymmetric) (f : ℝ → ℝ) : SymmTensor d →L[ℝ] SymmTensor d :=
  let b := LinearMap.IsSymmetric.eigenvectorBasis hSymm rfl
  LinearMap.toContinuousLinearMap
    (b.repr.symm.toLinearMap.comp
      ((diagEuclideanLin fun i ↦ f (LinearMap.IsSymmetric.eigenvalues hSymm rfl i)).comp
        b.repr.toLinearMap))

private lemma spectralCLM_repr_apply {d : ℕ} {EOp : SymmTensor d →ₗ[ℝ] SymmTensor d}
    (hSymm : EOp.IsSymmetric) (f : ℝ → ℝ) (A : SymmTensor d)
    (i : Fin (Module.finrank ℝ (SymmTensor d))) :
    (LinearMap.IsSymmetric.eigenvectorBasis hSymm rfl).repr (spectralCLM hSymm f A) i =
      f (LinearMap.IsSymmetric.eigenvalues hSymm rfl i) *
        (LinearMap.IsSymmetric.eigenvectorBasis hSymm rfl).repr A i := by simp [spectralCLM]

private lemma spectralCLM_comp_apply {d : ℕ} {EOp : SymmTensor d →ₗ[ℝ] SymmTensor d}
    (hSymm : EOp.IsSymmetric) (f g : ℝ → ℝ) (A : SymmTensor d) :
    spectralCLM hSymm f (spectralCLM hSymm g A) = spectralCLM hSymm (fun t ↦ f t * g t) A := by
  apply (LinearMap.IsSymmetric.eigenvectorBasis hSymm rfl).repr.injective
  ext i; simp [spectralCLM_repr_apply, mul_assoc]

private lemma spectralCLM_congr_eigenvalues {d : ℕ} {EOp : SymmTensor d →ₗ[ℝ] SymmTensor d}
    (hSymm : EOp.IsSymmetric) {f g : ℝ → ℝ}
    (hfg : ∀ i, f (LinearMap.IsSymmetric.eigenvalues hSymm rfl i) =
      g (LinearMap.IsSymmetric.eigenvalues hSymm rfl i)) (A : SymmTensor d) :
    spectralCLM hSymm f A = spectralCLM hSymm g A := by
  apply (LinearMap.IsSymmetric.eigenvectorBasis hSymm rfl).repr.injective
  ext i; simp [spectralCLM_repr_apply, hfg i]

private lemma spectralCLM_const_one_apply {d : ℕ} {EOp : SymmTensor d →ₗ[ℝ] SymmTensor d}
    (hSymm : EOp.IsSymmetric) (A : SymmTensor d) : spectralCLM hSymm (fun _ ↦ 1) A = A := by
  apply (LinearMap.IsSymmetric.eigenvectorBasis hSymm rfl).repr.injective
  ext i; simp [spectralCLM_repr_apply]

private lemma spectralCLM_id_apply {d : ℕ} {EOp : SymmTensor d →ₗ[ℝ] SymmTensor d}
    (hSymm : EOp.IsSymmetric) (A : SymmTensor d) : spectralCLM hSymm (fun t ↦ t) A = EOp A := by
  apply (LinearMap.IsSymmetric.eigenvectorBasis hSymm rfl).repr.injective
  ext i
  rw [spectralCLM_repr_apply, LinearMap.IsSymmetric.eigenvectorBasis_apply_self_apply hSymm rfl]
  simp

private lemma inner_spectralCLM_left {d : ℕ} {EOp : SymmTensor d →ₗ[ℝ] SymmTensor d}
    (hSymm : EOp.IsSymmetric) (f : ℝ → ℝ) (A B : SymmTensor d) :
    ⟪spectralCLM hSymm f A, B⟫_ℝ = ⟪A, spectralCLM hSymm f B⟫_ℝ := by
  let b := LinearMap.IsSymmetric.eigenvectorBasis hSymm rfl
  have hA : b.repr (spectralCLM hSymm f A) =
      diagEuclideanLin (fun i ↦ f (LinearMap.IsSymmetric.eigenvalues hSymm rfl i)) (b.repr A) := by
    ext i; exact spectralCLM_repr_apply hSymm f A i
  have hB : b.repr (spectralCLM hSymm f B) =
      diagEuclideanLin (fun i ↦ f (LinearMap.IsSymmetric.eigenvalues hSymm rfl i)) (b.repr B) := by
    ext i; exact spectralCLM_repr_apply hSymm f B i
  rw [← b.repr.inner_map_map (spectralCLM hSymm f A) B,
    ← b.repr.inner_map_map A (spectralCLM hSymm f B), hA, hB]
  exact inner_diagEuclideanLin_left _ _ _

private lemma spectralCLM_eigenvectorBasis {d : ℕ} {EOp : SymmTensor d →ₗ[ℝ] SymmTensor d}
    (hSymm : EOp.IsSymmetric) (f : ℝ → ℝ) (i : Fin (Module.finrank ℝ (SymmTensor d))) :
    spectralCLM hSymm f (LinearMap.IsSymmetric.eigenvectorBasis hSymm rfl i) =
      f (LinearMap.IsSymmetric.eigenvalues hSymm rfl i) •
        LinearMap.IsSymmetric.eigenvectorBasis hSymm rfl i := by
  let b := LinearMap.IsSymmetric.eigenvectorBasis hSymm rfl
  apply b.repr.injective; ext j
  rw [spectralCLM_repr_apply, map_smul, b.repr_self]
  by_cases hji : j = i <;> simp [PiLp.single_apply, hji]

private lemma eigenvalue_pos {d : ℕ} {EOp : SymmTensor d →ₗ[ℝ] SymmTensor d}
    (hPD : IsSymmPosDefOp EOp) (i : Fin (Module.finrank ℝ (SymmTensor d))) :
    0 < LinearMap.IsSymmetric.eigenvalues hPD.isSymmetric rfl i := by
  refine eigenvalue_pos_of_pos
    (LinearMap.IsSymmetric.hasEigenvalue_eigenvalues hPD.isSymmetric rfl i) fun x hx ↦ ?_
  rw [RCLike.re_to_real, real_inner_comm]; exact hPD.inner_pos hx

section SpectralOps

variable {d : ℕ} (EOp : SymmTensor d →ₗ[ℝ] SymmTensor d) (hPD : IsSymmPosDefOp EOp)

/-- Minimum eigenvalue of `EOp` on `SymmTensor d` (`1` when `d = 0`). -/
noncomputable def minEig : ℝ :=
  if hd : 0 < d then
    LinearMap.IsSymmetric.eigenvalues hPD.isSymmetric rfl
      ⟨Module.finrank ℝ (SymmTensor d) - 1, Nat.sub_lt (finrank_symmTensor_pos hd) zero_lt_one⟩
  else 1

theorem minEig_def :
    minEig EOp hPD =
      if hd : 0 < d then
        LinearMap.IsSymmetric.eigenvalues hPD.isSymmetric rfl
          ⟨Module.finrank ℝ (SymmTensor d) - 1,
            Nat.sub_lt (finrank_symmTensor_pos hd) zero_lt_one⟩
      else 1 := by rfl

/-- Maximum eigenvalue of `EOp` on `SymmTensor d` (`1` when `d = 0`). -/
noncomputable def maxEig : ℝ :=
  if hd : 0 < d then
    LinearMap.IsSymmetric.eigenvalues hPD.isSymmetric rfl ⟨0, finrank_symmTensor_pos hd⟩
  else 1

theorem maxEig_def :
    maxEig EOp hPD =
      if hd : 0 < d then
        LinearMap.IsSymmetric.eigenvalues hPD.isSymmetric rfl ⟨0, finrank_symmTensor_pos hd⟩
      else 1 := by rfl

/-- Strict positivity `0 < minEig EOp hPD`. -/
theorem minEig_pos : 0 < minEig EOp hPD := by
  rw [minEig_def]; split_ifs with hd; exacts [eigenvalue_pos hPD _, zero_lt_one]

/-- Strict positivity `0 < maxEig EOp hPD`. -/
theorem maxEig_pos : 0 < maxEig EOp hPD := by
  rw [maxEig_def]; split_ifs with hd; exacts [eigenvalue_pos hPD _, zero_lt_one]

private lemma minEig_le_eigenvalue (hd : 0 < d) (i : Fin (Module.finrank ℝ (SymmTensor d))) :
    minEig EOp hPD ≤ LinearMap.IsSymmetric.eigenvalues hPD.isSymmetric rfl i := by
  simp only [minEig_def, hd, ↓reduceDIte]
  refine LinearMap.IsSymmetric.eigenvalues_antitone hPD.isSymmetric rfl ?_
  change i.1 ≤ Module.finrank ℝ (SymmTensor d) - 1; omega

private lemma eigenvalue_le_maxEig (hd : 0 < d) (i : Fin (Module.finrank ℝ (SymmTensor d))) :
    LinearMap.IsSymmetric.eigenvalues hPD.isSymmetric rfl i ≤ maxEig EOp hPD := by
  simp only [maxEig_def, hd, ↓reduceDIte]
  refine LinearMap.IsSymmetric.eigenvalues_antitone hPD.isSymmetric rfl ?_
  change 0 ≤ i.1; exact Nat.zero_le i.1

/-- Ordering `minEig EOp hPD ≤ maxEig EOp hPD`. -/
theorem minEig_le_maxEig : minEig EOp hPD ≤ maxEig EOp hPD := by
  by_cases hd : 0 < d
  · let idx0 : Fin (Module.finrank ℝ (SymmTensor d)) := ⟨0, finrank_symmTensor_pos hd⟩
    exact (minEig_le_eigenvalue EOp hPD hd idx0).trans (eigenvalue_le_maxEig EOp hPD hd idx0)
  · simp [minEig_def, maxEig_def, hd]

/-- Lower Rayleigh–Ritz energy bound `minEig EOp hPD * ‖ε‖² ≤ ⟨EOp ε, ε⟩`. -/
theorem minEig_mul_norm_sq_le_inner (ε : SymmTensor d) :
    minEig EOp hPD * ‖ε‖ ^ 2 ≤ ⟪EOp ε, ε⟫_ℝ := by
  by_cases hd : 0 < d
  · rw [← (LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl).repr.norm_map ε,
      EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
      ← (LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl).repr.inner_map_map (EOp ε) ε]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heig := LinearMap.IsSymmetric.eigenvectorBasis_apply_self_apply hPD.isSymmetric rfl ε i
    simp only [RCLike.ofReal_real_eq_id, id_eq] at heig
    change minEig EOp hPD *
        ((LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl).repr ε i) ^ 2 ≤
      ((LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl).repr ε i) *
        ((LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl).repr (EOp ε) i)
    rw [heig]
    nlinarith [minEig_le_eigenvalue EOp hPD hd i,
      sq_nonneg ((LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl).repr ε i)]
  · obtain rfl : d = 0 := by omega
    simp [Subsingleton.elim ε 0]

/-- Upper Rayleigh–Ritz energy bound `⟨EOp ε, ε⟩ ≤ maxEig EOp hPD * ‖ε‖²`. -/
theorem inner_le_maxEig_mul_norm_sq (ε : SymmTensor d) :
    ⟪EOp ε, ε⟫_ℝ ≤ maxEig EOp hPD * ‖ε‖ ^ 2 := by
  by_cases hd : 0 < d
  · rw [← (LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl).repr.norm_map ε,
      EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
      ← (LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl).repr.inner_map_map (EOp ε) ε]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heig := LinearMap.IsSymmetric.eigenvectorBasis_apply_self_apply hPD.isSymmetric rfl ε i
    simp only [RCLike.ofReal_real_eq_id, id_eq] at heig
    change ((LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl).repr ε i) *
        ((LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl).repr (EOp ε) i) ≤
      maxEig EOp hPD *
        ((LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl).repr ε i) ^ 2
    rw [heig]
    nlinarith [eigenvalue_le_maxEig EOp hPD hd i,
      sq_nonneg ((LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl).repr ε i)]
  · obtain rfl : d = 0 := by omega
    simp [Subsingleton.elim ε 0]

/-- Attainment of `minEig EOp hPD` on a unit eigenvector of `EOp` when `0 < d`. -/
theorem exists_unit_eigenvector_minEig (hd : 0 < d) :
    ∃ e : SymmTensor d, ‖e‖ = 1 ∧ EOp e = minEig EOp hPD • e := by
  let idx : Fin (Module.finrank ℝ (SymmTensor d)) :=
    ⟨Module.finrank ℝ (SymmTensor d) - 1, Nat.sub_lt (finrank_symmTensor_pos hd) zero_lt_one⟩
  let b := LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl
  refine ⟨b idx, b.norm_eq_one idx, ?_⟩
  simp only [minEig_def, hd, ↓reduceDIte]
  exact LinearMap.IsSymmetric.apply_eigenvectorBasis hPD.isSymmetric rfl idx

/-- Positive-definite self-adjoint spectral square root `𝔼^{1/2}` of `EOp`. -/
noncomputable def sqrtOp : SymmTensor d →L[ℝ] SymmTensor d :=
  spectralCLM hPD.isSymmetric Real.sqrt

/-- Compliance operator `𝕂 = 𝔼⁻¹` of `EOp`. -/
noncomputable def complianceOp : SymmTensor d →L[ℝ] SymmTensor d :=
  spectralCLM hPD.isSymmetric Inv.inv

/-- Positive-definite self-adjoint compliance square root `𝕂^{1/2} = 𝔼^{-1/2}` of `EOp`. -/
noncomputable def complianceSqrtOp : SymmTensor d →L[ℝ] SymmTensor d :=
  spectralCLM hPD.isSymmetric fun t ↦ (Real.sqrt t)⁻¹

/-- Symmetry of `sqrtOp EOp hPD`. -/
theorem inner_sqrtOp_left (A B : SymmTensor d) :
    ⟪sqrtOp EOp hPD A, B⟫_ℝ = ⟪A, sqrtOp EOp hPD B⟫_ℝ :=
  inner_spectralCLM_left hPD.isSymmetric _ A B

/-- Symmetry of `complianceOp EOp hPD`. -/
theorem inner_complianceOp_left (A B : SymmTensor d) :
    ⟪complianceOp EOp hPD A, B⟫_ℝ = ⟪A, complianceOp EOp hPD B⟫_ℝ :=
  inner_spectralCLM_left hPD.isSymmetric _ A B

/-- Symmetry of `complianceSqrtOp EOp hPD`. -/
theorem inner_complianceSqrtOp_left (A B : SymmTensor d) :
    ⟪complianceSqrtOp EOp hPD A, B⟫_ℝ = ⟪A, complianceSqrtOp EOp hPD B⟫_ℝ :=
  inner_spectralCLM_left hPD.isSymmetric _ A B

@[simp, grind =] theorem sqrtOp_sqrtOp_apply (ε : SymmTensor d) :
    sqrtOp EOp hPD (sqrtOp EOp hPD ε) = EOp ε := by
  rw [sqrtOp, spectralCLM_comp_apply, ← spectralCLM_id_apply hPD.isSymmetric]
  exact spectralCLM_congr_eigenvalues hPD.isSymmetric
    (fun i ↦ Real.mul_self_sqrt (eigenvalue_pos hPD i).le) ε

@[simp, grind =] theorem complianceSqrtOp_complianceSqrtOp_apply (σ : SymmTensor d) :
    complianceSqrtOp EOp hPD (complianceSqrtOp EOp hPD σ) = complianceOp EOp hPD σ := by
  rw [complianceSqrtOp, complianceOp, spectralCLM_comp_apply]
  refine spectralCLM_congr_eigenvalues hPD.isSymmetric (fun i ↦ ?_) σ
  rw [← mul_inv, Real.mul_self_sqrt (eigenvalue_pos hPD i).le]

@[simp, grind =] theorem complianceOp_apply_self (ε : SymmTensor d) :
    complianceOp EOp hPD (EOp ε) = ε := by
  rw [complianceOp, ← spectralCLM_id_apply hPD.isSymmetric, spectralCLM_comp_apply]
  refine (spectralCLM_congr_eigenvalues hPD.isSymmetric (g := fun _ ↦ 1) (fun i ↦ ?_) ε).trans
    (spectralCLM_const_one_apply hPD.isSymmetric ε)
  exact inv_mul_cancel₀ (eigenvalue_pos hPD i).ne'

@[simp, grind =] theorem apply_complianceOp (σ : SymmTensor d) :
    EOp (complianceOp EOp hPD σ) = σ := by
  rw [complianceOp, ← spectralCLM_id_apply hPD.isSymmetric, spectralCLM_comp_apply]
  refine (spectralCLM_congr_eigenvalues hPD.isSymmetric (g := fun _ ↦ 1) (fun i ↦ ?_) σ).trans
    (spectralCLM_const_one_apply hPD.isSymmetric σ)
  exact mul_inv_cancel₀ (eigenvalue_pos hPD i).ne'

@[simp, grind =] theorem sqrtOp_complianceOp_apply (σ : SymmTensor d) :
    sqrtOp EOp hPD (complianceOp EOp hPD σ) = complianceSqrtOp EOp hPD σ := by
  rw [sqrtOp, complianceOp, complianceSqrtOp, spectralCLM_comp_apply]
  refine spectralCLM_congr_eigenvalues hPD.isSymmetric (fun i ↦ ?_) σ
  have hpos := eigenvalue_pos hPD i
  have hne : LinearMap.IsSymmetric.eigenvalues hPD.isSymmetric rfl i ≠ 0 := hpos.ne'
  have hsq : Real.sqrt (LinearMap.IsSymmetric.eigenvalues hPD.isSymmetric rfl i) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  field_simp; exact Real.sq_sqrt hpos.le

@[simp, grind =] theorem complianceSqrtOp_apply_self (ε : SymmTensor d) :
    complianceSqrtOp EOp hPD (EOp ε) = sqrtOp EOp hPD ε := by
  rw [complianceSqrtOp, sqrtOp, ← spectralCLM_id_apply hPD.isSymmetric, spectralCLM_comp_apply]
  refine spectralCLM_congr_eigenvalues hPD.isSymmetric (fun i ↦ ?_) ε
  have hpos := eigenvalue_pos hPD i
  have hsq : Real.sqrt (LinearMap.IsSymmetric.eigenvalues hPD.isSymmetric rfl i) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  field_simp; exact (Real.sq_sqrt hpos.le).symm

@[simp, grind =] theorem sqrtOp_complianceSqrtOp_apply (σ : SymmTensor d) :
    sqrtOp EOp hPD (complianceSqrtOp EOp hPD σ) = σ := by
  rw [sqrtOp, complianceSqrtOp, spectralCLM_comp_apply]
  refine (spectralCLM_congr_eigenvalues hPD.isSymmetric (g := fun _ ↦ 1) (fun i ↦ ?_) σ).trans
    (spectralCLM_const_one_apply hPD.isSymmetric σ)
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (eigenvalue_pos hPD i)).ne'

@[simp, grind =] theorem complianceSqrtOp_sqrtOp_apply (ε : SymmTensor d) :
    complianceSqrtOp EOp hPD (sqrtOp EOp hPD ε) = ε := by
  rw [complianceSqrtOp, sqrtOp, spectralCLM_comp_apply]
  refine (spectralCLM_congr_eigenvalues hPD.isSymmetric (g := fun _ ↦ 1) (fun i ↦ ?_) ε).trans
    (spectralCLM_const_one_apply hPD.isSymmetric ε)
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (eigenvalue_pos hPD i)).ne'

/-- Strain-energy norm identity `‖𝔼^{1/2} ε‖² = ⟨𝔼 ε, ε⟩`. -/
theorem norm_sq_sqrtOp (ε : SymmTensor d) :
    ‖sqrtOp EOp hPD ε‖ ^ 2 = ⟪EOp ε, ε⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_sqrtOp_left, sqrtOp_sqrtOp_apply, real_inner_comm]

/-- Complementary-energy norm identity `‖𝕂^{1/2} σ‖² = ⟨𝕂 σ, σ⟩`. -/
theorem norm_sq_complianceSqrtOp (σ : SymmTensor d) :
    ‖complianceSqrtOp EOp hPD σ‖ ^ 2 = ⟪complianceOp EOp hPD σ, σ⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_complianceSqrtOp_left,
    complianceSqrtOp_complianceSqrtOp_apply, real_inner_comm]

/-- Pointwise norm bound `‖𝕂^{1/2} σ‖ ≤ (√(minEig EOp hPD))⁻¹ * ‖σ‖`. -/
theorem norm_complianceSqrtOp_le (σ : SymmTensor d) :
    ‖complianceSqrtOp EOp hPD σ‖ ≤ (Real.sqrt (minEig EOp hPD))⁻¹ * ‖σ‖ := by
  have hmin_pos : 0 < minEig EOp hPD := minEig_pos EOp hPD
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt hmin_pos.le, norm_sq_complianceSqrtOp]
  have h := minEig_mul_norm_sq_le_inner EOp hPD (complianceOp EOp hPD σ)
  rw [apply_complianceOp, real_inner_comm] at h
  have h2 : minEig EOp hPD * ⟪complianceOp EOp hPD σ, σ⟫_ℝ ≤ ‖σ‖ ^ 2 := by
    have hcs := real_inner_le_norm (complianceOp EOp hPD σ) σ
    by_cases hc0 : complianceOp EOp hPD σ = 0
    · rw [hc0, inner_zero_left, mul_zero]; exact sq_nonneg ‖σ‖
    · have hcpos : 0 < ‖complianceOp EOp hPD σ‖ := norm_pos_iff.mpr hc0
      have hdiv : minEig EOp hPD * ‖complianceOp EOp hPD σ‖ ≤ ‖σ‖ := by nlinarith
      calc minEig EOp hPD * ⟪complianceOp EOp hPD σ, σ⟫_ℝ
          ≤ minEig EOp hPD * (‖complianceOp EOp hPD σ‖ * ‖σ‖) :=
            mul_le_mul_of_nonneg_left hcs hmin_pos.le
        _ = (minEig EOp hPD * ‖complianceOp EOp hPD σ‖) * ‖σ‖ := by ring
        _ ≤ ‖σ‖ * ‖σ‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg σ)
        _ = ‖σ‖ ^ 2 := (sq ‖σ‖).symm
  exact (le_inv_mul_iff₀ hmin_pos).mpr h2

/-- Pointwise norm bound `‖𝕂 σ‖ ≤ (minEig EOp hPD)⁻¹ * ‖σ‖`. -/
theorem norm_complianceOp_le (σ : SymmTensor d) :
    ‖complianceOp EOp hPD σ‖ ≤ (minEig EOp hPD)⁻¹ * ‖σ‖ := by
  have hmin_pos : 0 < minEig EOp hPD := minEig_pos EOp hPD
  rw [← complianceSqrtOp_complianceSqrtOp_apply EOp hPD σ]
  calc ‖complianceSqrtOp EOp hPD (complianceSqrtOp EOp hPD σ)‖
      ≤ (Real.sqrt (minEig EOp hPD))⁻¹ * ‖complianceSqrtOp EOp hPD σ‖ :=
        norm_complianceSqrtOp_le EOp hPD _
    _ ≤ (Real.sqrt (minEig EOp hPD))⁻¹ * ((Real.sqrt (minEig EOp hPD))⁻¹ * ‖σ‖) :=
        mul_le_mul_of_nonneg_left (norm_complianceSqrtOp_le EOp hPD σ) (by positivity)
    _ = (minEig EOp hPD)⁻¹ * ‖σ‖ := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hmin_pos.le]

/-- Exact operator norm `‖𝕂^{1/2}‖ = (√(minEig EOp hPD))⁻¹` whenever `0 < d`. -/
theorem opNorm_complianceSqrtOp (hd : 0 < d) :
    ‖complianceSqrtOp EOp hPD‖ = (Real.sqrt (minEig EOp hPD))⁻¹ := by
  have hmin_pos : 0 < minEig EOp hPD := minEig_pos EOp hPD
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_complianceSqrtOp_le EOp hPD)) ?_
  let idx : Fin (Module.finrank ℝ (SymmTensor d)) :=
    ⟨Module.finrank ℝ (SymmTensor d) - 1, Nat.sub_lt (finrank_symmTensor_pos hd) zero_lt_one⟩
  let b := LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl
  let e := b idx
  have he_norm : ‖e‖ = 1 := b.norm_eq_one idx
  have he_apply : complianceSqrtOp EOp hPD e = (Real.sqrt (minEig EOp hPD))⁻¹ • e := by
    rw [complianceSqrtOp, spectralCLM_eigenvectorBasis]
    simp only [minEig_def, hd, ↓reduceDIte, idx, e, b]
  have hle : ‖complianceSqrtOp EOp hPD e‖ ≤ ‖complianceSqrtOp EOp hPD‖ * ‖e‖ :=
    (complianceSqrtOp EOp hPD).le_opNorm e
  rw [he_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he_norm] at hle
  linarith

/-- Exact operator norm `‖𝕂‖ = (minEig EOp hPD)⁻¹` whenever `0 < d`. -/
theorem opNorm_complianceOp (hd : 0 < d) :
    ‖complianceOp EOp hPD‖ = (minEig EOp hPD)⁻¹ := by
  have hmin_pos : 0 < minEig EOp hPD := minEig_pos EOp hPD
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_complianceOp_le EOp hPD)) ?_
  let idx : Fin (Module.finrank ℝ (SymmTensor d)) :=
    ⟨Module.finrank ℝ (SymmTensor d) - 1, Nat.sub_lt (finrank_symmTensor_pos hd) zero_lt_one⟩
  let b := LinearMap.IsSymmetric.eigenvectorBasis hPD.isSymmetric rfl
  let e := b idx
  have he_norm : ‖e‖ = 1 := b.norm_eq_one idx
  have he_apply : complianceOp EOp hPD e = (minEig EOp hPD)⁻¹ • e := by
    rw [complianceOp, spectralCLM_eigenvectorBasis]
    simp only [minEig_def, hd, ↓reduceDIte, idx, e, b]
  have hle : ‖complianceOp EOp hPD e‖ ≤ ‖complianceOp EOp hPD‖ * ‖e‖ :=
    (complianceOp EOp hPD).le_opNorm e
  rw [he_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he_norm] at hle
  linarith

end SpectralOps

/-- Variational characterization of `minEig EOp hPD` when `0 < d`: if `c * ‖ε‖² ≤ ⟨EOp ε, ε⟩`
for all `ε` and `EOp e = c • e` for some nonzero `e`, then `minEig EOp hPD = c`. -/
theorem minEig_eq_of_le_of_eigenvector {d : ℕ} {EOp : SymmTensor d →ₗ[ℝ] SymmTensor d}
    (hPD : IsSymmPosDefOp EOp) (hd : 0 < d) {c : ℝ}
    (hle : ∀ ε : SymmTensor d, c * ‖ε‖ ^ 2 ≤ ⟪EOp ε, ε⟫_ℝ)
    {e : SymmTensor d} (he : e ≠ 0) (heig : EOp e = c • e) :
    minEig EOp hPD = c := by
  obtain ⟨u, hu_norm, hu_eig⟩ := exists_unit_eigenvector_minEig EOp hPD hd
  have hc_le : c ≤ minEig EOp hPD := by
    have h := hle u
    rw [hu_eig, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm] at h; linarith
  have hmin_le : minEig EOp hPD ≤ c := by
    have h := minEig_mul_norm_sq_le_inner EOp hPD e
    rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    exact le_of_mul_le_mul_right h (sq_pos_of_pos (norm_pos_iff.mpr he))
  exact le_antisymm hmin_le hc_le

end SpectralCalculus

/-! ### Planar Isotropic Minimum Eigenvalue and Uniaxial Compressive Response -/

section PlanarIsotropicCompression

/-- Normalized planar pure-shear tensor `(1 / √2) diag(1, -1) ∈ Sym2Tensor`. -/
noncomputable def pureShear2D : Sym2Tensor :=
  (1 / Real.sqrt 2) • mkSymm (isSymm_of_fin2 1 (-1) 0)

theorem pureShear2D_def :
    pureShear2D = (1 / Real.sqrt 2) • mkSymm (isSymm_of_fin2 1 (-1) 0) := by rfl

@[simp, grind =] theorem coe_pureShear2D :
    (pureShear2D : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / Real.sqrt 2) • Matrix.of ![![1, 0], ![0, -1]] := by
  rw [pureShear2D_def, SetLike.val_smul, coe_mkSymm]

@[simp, grind =] theorem norm_pureShear2D : ‖pureShear2D‖ = 1 := by
  rw [norm_symmTensor_eq_sqrt_inner, inner_symmTensor_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [coe_pureShear2D, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
    zero_add]
  have h2 : (1 / Real.sqrt 2 * 1) * (1 / Real.sqrt 2 * 1) +
      (1 / Real.sqrt 2 * -1) * (1 / Real.sqrt 2 * -1) = 2 / (Real.sqrt 2 ^ 2) := by ring
  rw [h2, Real.sq_sqrt (by norm_num), div_self two_ne_zero, Real.sqrt_one]

@[simp, grind =] theorem symmTrace_pureShear2D : symmTrace pureShear2D = 0 := by
  simp [symmTrace_def, Matrix.trace, Fin.sum_univ_two]

/-- Isotropic planar elasticity scales `pureShear2D` by the eigenvalue `2 * μ`. -/
@[grind =] theorem orthotropicElasticity_isotropic_pureShear2D (μ lam : ℝ) :
    orthotropicElasticity μ lam 0 0 pureShear2D = (2 * μ) • pureShear2D := by simp

/-- For planar isotropic elasticity with `0 ≤ lam`, the minimum eigenvalue of any positive-definite
`orthotropicElasticity μ lam 0 0` is `2 * μ`, attained on `pureShear2D`. -/
theorem minEig_orthotropicElasticity_isotropic_2D {μ lam : ℝ} (hlam : 0 ≤ lam)
    (hPD : IsSymmPosDefOp (orthotropicElasticity μ lam 0 (0 : Sym2Tensor))) :
    minEig (orthotropicElasticity μ lam 0 (0 : Sym2Tensor)) hPD = 2 * μ := by
  refine minEig_eq_of_le_of_eigenvector hPD (by norm_num) (fun ε ↦ ?_) ?_
    (orthotropicElasticity_isotropic_pureShear2D μ lam)
  · rw [inner_orthotropicElasticity_self, inner_zero_right]
    linarith [mul_nonneg hlam (sq_nonneg (symmTrace ε))]
  · intro h0; have h := norm_pureShear2D; rw [h0, norm_zero] at h; norm_num at h

/-- Closed-form isotropic compliance formula on `SymmTensor d`:
`𝕂(σ) = (2μ)⁻¹ σ - (λ tr(σ) / (2μ(2μ + dλ))) I`. -/
theorem complianceOp_orthotropicElasticity_isotropic_apply {d : ℕ} {μ lam : ℝ}
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    (hPD : IsSymmPosDefOp (orthotropicElasticity μ lam 0 (0 : SymmTensor d)))
    (σ : SymmTensor d) :
    complianceOp (orthotropicElasticity μ lam 0 (0 : SymmTensor d)) hPD σ =
      (2 * μ)⁻¹ • σ - (lam * symmTrace σ / (2 * μ * (2 * μ + (d : ℝ) * lam))) • oneSymm d := by
  let B : ℝ := 2 * μ + (d : ℝ) * lam
  let rhs : SymmTensor d := (2 * μ)⁻¹ • σ - (lam * symmTrace σ / (2 * μ * B)) • oneSymm d
  have h2μ : 2 * μ ≠ 0 := by positivity
  have hB : B ≠ 0 := hbulk.ne'
  have h2μB : 2 * μ * B ≠ 0 := mul_ne_zero h2μ hB
  have htr : symmTrace rhs = symmTrace σ / B := by
    simp only [rhs, symmTrace_sub, symmTrace_smul, symmTrace_oneSymm]
    apply mul_right_cancel₀ h2μB
    have h1 : (2 * μ)⁻¹ * (2 * μ) = 1 := inv_mul_cancel₀ h2μ
    have h2 : lam * symmTrace σ / (2 * μ * B) * (2 * μ * B) = lam * symmTrace σ :=
      div_mul_cancel₀ _ h2μB
    have h3 : symmTrace σ / B * B = symmTrace σ := div_mul_cancel₀ _ hB
    calc ((2 * μ)⁻¹ * symmTrace σ - lam * symmTrace σ / (2 * μ * B) * ↑d) * (2 * μ * B)
        = ((2 * μ)⁻¹ * (2 * μ)) * (symmTrace σ * B) -
            (lam * symmTrace σ / (2 * μ * B) * (2 * μ * B)) * ↑d := by ring
      _ = 1 * (symmTrace σ * B) - lam * symmTrace σ * ↑d := by rw [h1, h2]
      _ = symmTrace σ * (2 * μ) := by simp only [B]; ring
      _ = (symmTrace σ / B * B) * (2 * μ) := by rw [h3]
      _ = symmTrace σ / B * (2 * μ * B) := by ring
  have hE : orthotropicElasticity μ lam 0 (0 : SymmTensor d) rhs = σ := by
    rw [orthotropicElasticity_apply, htr]
    apply Subtype.ext; ext i j
    simp only [rhs, inner_zero_right, mul_zero, zero_smul, add_zero, Submodule.coe_add,
      Submodule.coe_sub, SetLike.val_smul, coe_oneSymm, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    apply mul_right_cancel₀ h2μB
    have h1 : (2 * μ)⁻¹ * (2 * μ) = 1 := inv_mul_cancel₀ h2μ
    have h2 : lam * symmTrace σ / (2 * μ * B) * (2 * μ * B) = lam * symmTrace σ :=
      div_mul_cancel₀ _ h2μB
    have h3 : symmTrace σ / B * B = symmTrace σ := div_mul_cancel₀ _ hB
    set u : ℝ := (1 : Matrix (Fin d) (Fin d) ℝ) i j
    calc (2 * μ * ((2 * μ)⁻¹ * σ.1 i j - lam * symmTrace σ / (2 * μ * B) * u) +
            lam * (symmTrace σ / B) * u) * (2 * μ * B)
        = 2 * μ * B * ((2 * μ)⁻¹ * (2 * μ)) * σ.1 i j -
            2 * μ * u * (lam * symmTrace σ / (2 * μ * B) * (2 * μ * B)) +
            2 * μ * lam * u * (symmTrace σ / B * B) := by ring
      _ = 2 * μ * B * 1 * σ.1 i j - 2 * μ * u * (lam * symmTrace σ) +
            2 * μ * lam * u * symmTrace σ := by rw [h1, h2, h3]
      _ = σ.1 i j * (2 * μ * B) := by ring
  change complianceOp (orthotropicElasticity μ lam 0 (0 : SymmTensor d)) hPD σ = rhs
  rw [← hE, complianceOp_apply_self]

/-- Planar uniaxial vertical compressive stress tensor `diag(0, -P) ∈ Sym2Tensor`. -/
def uniaxialCompression2D (P : ℝ) : Sym2Tensor := mkSymm (isSymm_of_fin2 0 (-P) 0)

theorem uniaxialCompression2D_def (P : ℝ) :
    uniaxialCompression2D P = mkSymm (isSymm_of_fin2 0 (-P) 0) := by rfl

@[simp, grind =] theorem coe_uniaxialCompression2D (P : ℝ) :
    (uniaxialCompression2D P : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, 0], ![0, -P]] := by
  rw [uniaxialCompression2D_def, coe_mkSymm]

@[simp, grind =] theorem symmTrace_uniaxialCompression2D (P : ℝ) :
    symmTrace (uniaxialCompression2D P) = -P := by
  simp [symmTrace_def, Matrix.trace, Fin.sum_univ_two]

/-- Under a vertical compressive stress `uniaxialCompression2D P` (`0 < P`) on an isotropic planar
solid (`0 < μ`, `0 < lam`), the vertical axial strain component `ε₁₁` is strictly negative. -/
theorem complianceOp_isotropic_uniaxialCompression2D_vertical_neg {μ lam P : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hP : 0 < P)
    (hPD : IsSymmPosDefOp (orthotropicElasticity μ lam 0 (0 : Sym2Tensor))) :
    ((complianceOp (orthotropicElasticity μ lam 0 (0 : Sym2Tensor)) hPD
        (uniaxialCompression2D P) : Sym2Tensor) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 < 0 := by
  have hbulk : 0 < 2 * μ + (2 : ℝ) * lam := by positivity
  rw [complianceOp_orthotropicElasticity_isotropic_apply hμ hbulk hPD]
  simp only [Submodule.coe_sub, SetLike.val_smul, coe_uniaxialCompression2D,
    symmTrace_uniaxialCompression2D, coe_oneSymm, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.one_apply_eq, mul_one, Nat.cast_ofNat]
  have h2μ : 2 * μ ≠ 0 := by positivity
  have hden : 2 * μ * (2 * μ + 2 * lam) ≠ 0 := by positivity
  have hval : (2 * μ)⁻¹ * -P - lam * -P / (2 * μ * (2 * μ + 2 * lam)) =
      -((2 * μ + lam) * P) / (2 * μ * (2 * μ + 2 * lam)) := by
    apply mul_right_cancel₀ hden
    have h1 : (2 * μ)⁻¹ * (2 * μ) = 1 := inv_mul_cancel₀ h2μ
    have h2 : lam * -P / (2 * μ * (2 * μ + 2 * lam)) * (2 * μ * (2 * μ + 2 * lam)) = lam * -P :=
      div_mul_cancel₀ _ hden
    have h3 : -((2 * μ + lam) * P) / (2 * μ * (2 * μ + 2 * lam)) *
        (2 * μ * (2 * μ + 2 * lam)) = -((2 * μ + lam) * P) := div_mul_cancel₀ _ hden
    calc ((2 * μ)⁻¹ * -P - lam * -P / (2 * μ * (2 * μ + 2 * lam))) * (2 * μ * (2 * μ + 2 * lam))
        = ((2 * μ)⁻¹ * (2 * μ)) * (-P * (2 * μ + 2 * lam)) -
            (lam * -P / (2 * μ * (2 * μ + 2 * lam)) * (2 * μ * (2 * μ + 2 * lam))) := by ring
      _ = 1 * (-P * (2 * μ + 2 * lam)) - lam * -P := by rw [h1, h2]
      _ = -((2 * μ + lam) * P) := by ring
      _ = -((2 * μ + lam) * P) / (2 * μ * (2 * μ + 2 * lam)) *
            (2 * μ * (2 * μ + 2 * lam)) := h3.symm
  rw [hval]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

/-- Under a vertical compressive stress `uniaxialCompression2D P` (`0 < P`) on an isotropic planar
solid (`0 < μ`, `0 < lam`), the horizontal transverse strain component `ε₀₀` is strictly positive
(Poisson expansion). -/
theorem complianceOp_isotropic_uniaxialCompression2D_horizontal_pos {μ lam P : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) (hP : 0 < P)
    (hPD : IsSymmPosDefOp (orthotropicElasticity μ lam 0 (0 : Sym2Tensor))) :
    0 < ((complianceOp (orthotropicElasticity μ lam 0 (0 : Sym2Tensor)) hPD
        (uniaxialCompression2D P) : Sym2Tensor) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
  have hbulk : 0 < 2 * μ + (2 : ℝ) * lam := by positivity
  rw [complianceOp_orthotropicElasticity_isotropic_apply hμ hbulk hPD]
  simp only [Submodule.coe_sub, SetLike.val_smul, coe_uniaxialCompression2D,
    symmTrace_uniaxialCompression2D, coe_oneSymm, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, mul_zero, zero_sub,
    Matrix.one_apply_eq, mul_one, Nat.cast_ofNat]
  have hval : -(lam * -P / (2 * μ * (2 * μ + 2 * lam))) =
      lam * P / (2 * μ * (2 * μ + 2 * lam)) := by ring
  rw [hval]; positivity

end PlanarIsotropicCompression

end Papers.arxiv_2508_07175

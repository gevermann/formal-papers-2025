module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunghyun Lee, "Multispecies totally
   asymmetric simple exclusion process with long-range swap", arXiv:2509.00830 (v1),
   https://arxiv.org/abs/2509.00830v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00830.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Two-Particle Scattering Matrices $\mathbf{R}_{\beta\alpha}$ and $\mathbf{T}_{i,\beta\alpha}$

This module formalizes the two-particle scattering matrices $\mathbf{R}_{\beta\alpha}$ and
$\mathbf{T}_{i,\beta\alpha}$ of Eunghyun Lee, *Multispecies totally asymmetric simple exclusion
process with long-range swap* (`arXiv:2509.00830v1`), including their closed-form rational
expressions, the invertibility characterization of the scattering denominator, equivalence with the
matrix-inverse definitions, and ket basis actions, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00830.scatterFactor`, `Papers.arxiv_2509_00830.matR`,
  `Papers.arxiv_2509_00830.scatteringDenom`, `Papers.arxiv_2509_00830.matRInv`: scalar
  two-particle scattering factor, closed-form $N^2 \times N^2$ scattering matrix
  $\mathbf{R}_{\beta\alpha}$, denominator
  $\mathbf{I} \otimes \mathbf{I} - \xi_\beta^{-1} \mathbf{B} - \xi_\alpha \mathbf{B}'$,
  and literal matrix-inverse definition.
* `Papers.arxiv_2509_00830.not_isUnit_scatteringDenom_at_one`,
  `Papers.arxiv_2509_00830.not_isUnit_scatteringDenom_at_eq`,
  `Papers.arxiv_2509_00830.isUnit_scatteringDenom_iff`,
  `Papers.arxiv_2509_00830.matRInv_eq_matR`: singularity witnesses, exact invertibility
  characterization, and equality of the inverse and closed-form definitions.
* `Papers.arxiv_2509_00830.matT`, `Papers.arxiv_2509_00830.matTInv`,
  `Papers.arxiv_2509_00830.scatteringDenomOp`, `Papers.arxiv_2509_00830.matTInv_eq_matT`,
  `Papers.arxiv_2509_00830.matTInv_eq_inv_mul`, `Papers.arxiv_2509_00830.matT_mulVec_ket`:
  $n$-particle two-site scattering operators $\mathbf{T}_{i,\beta\alpha}$ and their ket actions.

## Source correspondence

* Definition `\label{1204am730}` and equations `\eqref{623pm723}`, `\eqref{803pm68}`
  (`Multispecies_totally_asymmetric_exclusion_process_with_long_range_swap.tex:1729-1760`):
  `matR`, `matRInv`, `matR_fin2_entries`, `isUnit_scatteringDenom_iff`, `matRInv_eq_matR`,
  `matT`, `matTInv`, `matTInv_eq_matT`, `matTInv_eq_inv_mul`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_00830

open Matrix BigOperators Finset TauCeti.BraidGroup

/-! ### Two-particle scattering matrices $\mathbf{R}_{\beta\alpha}$ and $\mathbf{T}_i$ -/

/-- Scalar two-particle scattering amplitude associated with spectral parameters $(\xi_\beta,
\xi_\alpha)$ and incoming adjacent species `(a, b)`: equals
$-((1 - \xi_\alpha) \xi_\beta) / ((1 - \xi_\beta) \xi_\alpha)$ for `a = b`, $\xi_\beta$ for
`b < a`, and $\xi_\alpha^{-1}$ for `a < b`. -/
noncomputable def scatterFactor (ξβ ξα : ℂ) {N : ℕ} (a b : Fin N) : ℂ :=
  if a = b then -((1 - ξα) * ξβ) / ((1 - ξβ) * ξα)
  else if b < a then ξβ
  else ξα⁻¹

theorem scatterFactor_def (ξβ ξα : ℂ) {N : ℕ} (a b : Fin N) :
    scatterFactor ξβ ξα a b =
      if a = b then -((1 - ξα) * ξβ) / ((1 - ξβ) * ξα)
      else if b < a then ξβ
      else ξα⁻¹ := by
  rfl

@[simp]
theorem scatterFactor_same (ξβ ξα : ℂ) {N : ℕ} (a : Fin N) :
    scatterFactor ξβ ξα a a = -((1 - ξα) * ξβ) / ((1 - ξβ) * ξα) := by
  simp [scatterFactor]

theorem scatterFactor_of_gt (ξβ ξα : ℂ) {N : ℕ} {a b : Fin N} (h : b < a) :
    scatterFactor ξβ ξα a b = ξβ := by
  have hne : a ≠ b := ne_of_gt h
  simp [scatterFactor, hne, h]

theorem scatterFactor_of_lt (ξβ ξα : ℂ) {N : ℕ} {a b : Fin N} (h : a < b) :
    scatterFactor ξβ ξα a b = ξα⁻¹ := by
  have hne : a ≠ b := ne_of_lt h
  have hngt : ¬ b < a := not_lt_of_gt h
  simp [scatterFactor, hne, hngt]

/-- Unitarity of the scalar scattering factor under swapping both spectral parameters and species
labels. -/
theorem scatterFactor_mul_swap {ξβ ξα : ℂ} {N : ℕ} (hα0 : ξα ≠ 0) (hβ0 : ξβ ≠ 0)
    (hα1 : ξα ≠ 1) (hβ1 : ξβ ≠ 1) (a b : Fin N) :
    scatterFactor ξα ξβ b a * scatterFactor ξβ ξα a b = 1 := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [scatterFactor_of_gt ξα ξβ hlt, scatterFactor_of_lt ξβ ξα hlt, mul_inv_cancel₀ hα0]
  · rw [scatterFactor_same, scatterFactor_same]
    have h1α : 1 - ξα ≠ 0 := sub_ne_zero.mpr hα1.symm
    have h1β : 1 - ξβ ≠ 0 := sub_ne_zero.mpr hβ1.symm
    field_simp
  · rw [scatterFactor_of_lt ξα ξβ hgt, scatterFactor_of_gt ξβ ξα hgt, inv_mul_cancel₀ hβ0]

/-- Explicit closed-form $N^2 \times N^2$ two-particle scattering matrix $\mathbf{R}_{\beta\alpha}$
from Definition `\label{1204am730}`. -/
noncomputable def matR (N : ℕ) (ξβ ξα : ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun π ν ↦
    if π.1 = ν.2 ∧ π.2 = ν.1 then scatterFactor ξβ ξα ν.1 ν.2 else 0

theorem matR_def (N : ℕ) (ξβ ξα : ℂ) :
    matR N ξβ ξα = Matrix.of fun π ν ↦
      if π.1 = ν.2 ∧ π.2 = ν.1 then scatterFactor ξβ ξα ν.1 ν.2 else 0 := by
  rfl

@[simp]
theorem matR_apply {N : ℕ} (ξβ ξα : ℂ) (π ν : Fin N × Fin N) :
    matR N ξβ ξα π ν =
      if π.1 = ν.2 ∧ π.2 = ν.1 then scatterFactor ξβ ξα ν.1 ν.2 else 0 := by
  rfl

/-- Verification that for $N = 2$, `matR 2 ξ₂ ξ₁` matches the explicit $4 \times 4$ matrix for
$\mathbf{R}_{21}$ in the two-species Bethe ansatz derivation. -/
theorem matR_fin2_entries (ξ₂ ξ₁ : ℂ) :
    matR 2 ξ₂ ξ₁ (0, 0) (0, 0) = -((1 - ξ₁) * ξ₂) / ((1 - ξ₂) * ξ₁) ∧
      matR 2 ξ₂ ξ₁ (0, 1) (1, 0) = ξ₂ ∧
      matR 2 ξ₂ ξ₁ (1, 0) (0, 1) = ξ₁⁻¹ ∧
      matR 2 ξ₂ ξ₁ (1, 1) (1, 1) = -((1 - ξ₁) * ξ₂) / ((1 - ξ₂) * ξ₁) ∧
      matR 2 ξ₂ ξ₁ (0, 1) (0, 1) = 0 ∧
      matR 2 ξ₂ ξ₁ (1, 0) (1, 0) = 0 := by
  simp [scatterFactor]

/-- The denominator matrix $\mathbf{I} \otimes \mathbf{I} - \xi_\beta^{-1} \mathbf{B} -
\xi_\alpha \mathbf{B}'$ appearing in `\eqref{623pm723}`. -/
noncomputable def scatteringDenom (N : ℕ) (ξβ ξα : ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  1 - ξβ⁻¹ • matB N ℂ - ξα • matB' N ℂ

theorem scatteringDenom_def (N : ℕ) (ξβ ξα : ℂ) :
    scatteringDenom N ξβ ξα = 1 - ξβ⁻¹ • matB N ℂ - ξα • matB' N ℂ := by
  rfl

@[simp]
theorem scatteringDenom_apply {N : ℕ} (ξβ ξα : ℂ) (π ν : Fin N × Fin N) :
    scatteringDenom N ξβ ξα π ν =
      (if π = ν then (1 : ℂ) else 0) -
        ξβ⁻¹ * (if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.1 ≤ ν.2 then 1 else 0) -
        ξα * (if π.1 = ν.2 ∧ π.2 = ν.1 ∧ ν.2 < ν.1 then 1 else 0) := by
  simp [scatteringDenom, Matrix.one_apply, matB_apply, matB'_apply]

/-- Literal matrix-inverse definition of the two-particle scattering matrix `\eqref{623pm723}`:
$-(\mathbf{I} \otimes \mathbf{I} - \xi_\beta^{-1} \mathbf{B} - \xi_\alpha \mathbf{B}')^{-1}
(\mathbf{I} \otimes \mathbf{I} - \xi_\alpha^{-1} \mathbf{B} - \xi_\beta \mathbf{B}')$. -/
noncomputable def matRInv (N : ℕ) (ξβ ξα : ℂ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  -(scatteringDenom N ξβ ξα)⁻¹ * scatteringDenom N ξα ξβ

theorem matRInv_def (N : ℕ) (ξβ ξα : ℂ) :
    matRInv N ξβ ξα = -(scatteringDenom N ξβ ξα)⁻¹ * scatteringDenom N ξα ξβ := by
  rfl

/-- Fundamental linear relation for `matR`: holds for all nonzero $\xi_\alpha, \xi_\beta$ with
$\xi_\beta \neq 1$, including the coincident case $\xi_\alpha = \xi_\beta$. -/
theorem scatteringDenom_mul_matR (N : ℕ) {ξβ ξα : ℂ} (hα0 : ξα ≠ 0) (hβ0 : ξβ ≠ 0)
    (hβ1 : ξβ ≠ 1) :
    scatteringDenom N ξβ ξα * matR N ξβ ξα = -scatteringDenom N ξα ξβ := by
  ext π ν
  rw [Matrix.mul_apply, Finset.sum_eq_single (ν.2, ν.1)]
  · rcases π with ⟨π₁, π₂⟩
    rcases ν with ⟨ν₁, ν₂⟩
    simp only [matR_apply, true_and, ↓reduceIte, Matrix.neg_apply, scatteringDenom_apply,
      Prod.mk.injEq]
    rcases lt_trichotomy ν₁ ν₂ with hlt | rfl | hgt
    · rw [scatterFactor_of_lt ξβ ξα hlt]
      have hle : ν₁ ≤ ν₂ := le_of_lt hlt
      have hngt : ¬ ν₂ < ν₁ := not_lt_of_gt hlt
      have hnsle : ¬ ν₂ ≤ ν₁ := not_le_of_gt hlt
      by_cases h1 : π₁ = ν₂ ∧ π₂ = ν₁
      · rw [h1.1, h1.2]
        simp [hlt, hle, hngt, hnsle, hlt.ne, hlt.ne']
      · by_cases h2 : π₁ = ν₁ ∧ π₂ = ν₂
        · rw [h2.1, h2.2]
          simp [hlt, hle, hngt, hnsle, hlt.ne, hlt.ne', mul_inv_cancel₀ hα0]
        · have h1' : ∀ {P : Prop}, ¬ (π₁ = ν₂ ∧ π₂ = ν₁ ∧ P) := fun h ↦ h1 ⟨h.1, h.2.1⟩
          have h2' : ∀ {P : Prop}, ¬ (π₁ = ν₁ ∧ π₂ = ν₂ ∧ P) := fun h ↦ h2 ⟨h.1, h.2.1⟩
          simp [h1, h2, h1', h2']
    · rw [scatterFactor_same]
      have h1β : 1 - ξβ ≠ 0 := sub_ne_zero.mpr hβ1.symm
      by_cases h : π₁ = ν₁ ∧ π₂ = ν₁
      · rw [h.1, h.2]
        simp only [and_self, le_refl, lt_self_iff_false, and_false, ↓reduceIte, mul_one, mul_zero,
          sub_zero]
        field_simp
        ring
      · simp [h]
    · rw [scatterFactor_of_gt ξβ ξα hgt]
      have hle : ν₂ ≤ ν₁ := le_of_lt hgt
      have hnle : ¬ ν₁ ≤ ν₂ := not_le_of_gt hgt
      have hngt : ¬ ν₁ < ν₂ := not_lt_of_gt hgt
      by_cases h1 : π₁ = ν₂ ∧ π₂ = ν₁
      · rw [h1.1, h1.2]
        simp [hgt, hle, hnle, hngt, hgt.ne, hgt.ne']
      · by_cases h2 : π₁ = ν₁ ∧ π₂ = ν₂
        · rw [h2.1, h2.2]
          simp [hgt, hle, hnle, hngt, hgt.ne, hgt.ne', inv_mul_cancel₀ hβ0]
        · have h1' : ∀ {P : Prop}, ¬ (π₁ = ν₂ ∧ π₂ = ν₁ ∧ P) := fun h ↦ h1 ⟨h.1, h.2.1⟩
          have h2' : ∀ {P : Prop}, ¬ (π₁ = ν₁ ∧ π₂ = ν₂ ∧ P) := fun h ↦ h2 ⟨h.1, h.2.1⟩
          simp [h1, h2, h1', h2']
  · intro μ _ hμ
    have hneq : ¬ (μ.1 = ν.2 ∧ μ.2 = ν.1) := fun h ↦ hμ (Prod.ext h.1 h.2)
    simp [matR_apply, hneq]
  · intro h; exact absurd (Finset.mem_univ (ν.2, ν.1)) h

private noncomputable def scatteringDenomInv (N : ℕ) (ξβ ξα : ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun π ν ↦
    if ν.1 = ν.2 then
      if π = ν then (1 - ξβ⁻¹)⁻¹ else 0
    else if π = ν then
      (1 - ξα * ξβ⁻¹)⁻¹
    else if π.1 = ν.2 ∧ π.2 = ν.1 then
      (1 - ξα * ξβ⁻¹)⁻¹ * (if ν.1 < ν.2 then ξβ⁻¹ else ξα)
    else 0

private theorem scatteringDenom_mul_inv (N : ℕ) {ξβ ξα : ℂ} (hβ0 : ξβ ≠ 0) (hβ1 : ξβ ≠ 1)
    (hneq : 2 ≤ N → ξα ≠ ξβ) :
    scatteringDenom N ξβ ξα * scatteringDenomInv N ξβ ξα = 1 := by
  ext π ν
  have h1β : 1 - ξβ⁻¹ ≠ 0 := by
    intro h
    have : ξβ⁻¹ = 1 := (sub_eq_zero.mp h).symm
    exact hβ1 (by simpa using congrArg Inv.inv this)
  by_cases hdiag : ν.1 = ν.2
  · rw [Matrix.mul_apply, Finset.sum_eq_single ν]
    · rcases π with ⟨π₁, π₂⟩
      rcases ν with ⟨ν₁, ν₂⟩
      dsimp at hdiag
      subst hdiag
      by_cases h : π₁ = ν₁ ∧ π₂ = ν₁
      · rw [h.1, h.2]
        simp [scatteringDenomInv, scatteringDenom_apply, mul_inv_cancel₀ h1β]
      · simp [scatteringDenomInv, scatteringDenom_apply, h]
    · intro μ _ hμ
      simp [scatteringDenomInv, hdiag, hμ]
    · intro h; exact absurd (Finset.mem_univ ν) h
  · have h2N : 2 ≤ N := by
      have h1 : ν.1.1 < N := ν.1.2
      have h2 : ν.2.1 < N := ν.2.2
      have h3 : ν.1.1 ≠ ν.2.1 := fun h ↦ hdiag (Fin.ext h)
      omega
    have hαβ : ξα ≠ ξβ := hneq h2N
    have hdet : 1 - ξα * ξβ⁻¹ ≠ 0 := by
      intro h
      have h1 : ξα * ξβ⁻¹ = 1 := (sub_eq_zero.mp h).symm
      have h2 : ξα = ξβ := by
        calc ξα = ξα * ξβ⁻¹ * ξβ := by rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
          _ = 1 * ξβ := by rw [h1]
          _ = ξβ := one_mul ξβ
      exact hαβ h2
    let ν' : Fin N × Fin N := (ν.2, ν.1)
    have hν' : ν' ≠ ν := fun h ↦ hdiag (congrArg Prod.fst h).symm
    rw [Matrix.mul_apply, Finset.sum_eq_add ν ν' hν'.symm]
    · rcases π with ⟨π₁, π₂⟩
      rcases ν with ⟨ν₁, ν₂⟩
      dsimp [ν'] at hdiag ⊢
      rcases lt_or_gt_of_ne hdiag with hlt | hgt
      · have hle : ν₁ ≤ ν₂ := le_of_lt hlt
        have hngt : ¬ ν₂ < ν₁ := not_lt_of_gt hlt
        have hnle : ¬ ν₂ ≤ ν₁ := not_le_of_gt hlt
        by_cases h1 : π₁ = ν₁ ∧ π₂ = ν₂
        · rw [h1.1, h1.2]
          simp [scatteringDenom_apply, scatteringDenomInv, hdiag, hlt, hle, hngt, hnle, hlt.ne']
          field_simp
          ring
        · by_cases h2 : π₁ = ν₂ ∧ π₂ = ν₁
          · rw [h2.1, h2.2]
            simp [scatteringDenom_apply, scatteringDenomInv, hdiag, hlt, hle, hngt, hnle, hlt.ne']
            ring
          · have h1' : ∀ {P : Prop}, ¬ (π₁ = ν₁ ∧ π₂ = ν₂ ∧ P) := fun h ↦ h1 ⟨h.1, h.2.1⟩
            have h2' : ∀ {P : Prop}, ¬ (π₁ = ν₂ ∧ π₂ = ν₁ ∧ P) := fun h ↦ h2 ⟨h.1, h.2.1⟩
            simp [scatteringDenom_apply, scatteringDenomInv, hdiag, h1, h2, h1', h2']
      · have hle : ν₂ ≤ ν₁ := le_of_lt hgt
        have hngt : ¬ ν₁ < ν₂ := not_lt_of_gt hgt
        have hnle : ¬ ν₁ ≤ ν₂ := not_le_of_gt hgt
        by_cases h1 : π₁ = ν₁ ∧ π₂ = ν₂
        · rw [h1.1, h1.2]
          simp [scatteringDenom_apply, scatteringDenomInv, hdiag, hgt, hle, hngt, hnle, hgt.ne]
          field_simp
          ring
        · by_cases h2 : π₁ = ν₂ ∧ π₂ = ν₁
          · rw [h2.1, h2.2]
            simp [scatteringDenom_apply, scatteringDenomInv, hdiag, hgt, hle, hngt, hnle, hgt.ne]
            ring
          · have h1' : ∀ {P : Prop}, ¬ (π₁ = ν₁ ∧ π₂ = ν₂ ∧ P) := fun h ↦ h1 ⟨h.1, h.2.1⟩
            have h2' : ∀ {P : Prop}, ¬ (π₁ = ν₂ ∧ π₂ = ν₁ ∧ P) := fun h ↦ h2 ⟨h.1, h.2.1⟩
            simp [scatteringDenom_apply, scatteringDenomInv, hdiag, h1, h2, h1', h2']
    · intro μ _ hμ2
      have hμ3 : ¬ (μ.1 = ν.2 ∧ μ.2 = ν.1) := fun h ↦ hμ2.2 (Prod.ext h.1 h.2)
      simp [scatteringDenomInv, hdiag, hμ2.1, hμ3]
    · intro h; exact absurd (Finset.mem_univ ν) h
    · intro h; exact absurd (Finset.mem_univ ν') h

/-- Singularity witness at $\xi_\beta = 1$: `scatteringDenom N 1 ξα` is not invertible for
$N \ge 1$. -/
theorem not_isUnit_scatteringDenom_at_one {N : ℕ} (hN : 1 ≤ N) (ξα : ℂ) :
    ¬ IsUnit (scatteringDenom N 1 ξα) := by
  intro hu
  let z : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
  let v : Fin N × Fin N → ℂ := Pi.single z 1
  have hzero : scatteringDenom N 1 ξα *ᵥ v = 0 := by
    funext π
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z]
    · rcases π with ⟨π₁, π₂⟩
      by_cases h : π₁ = ⟨0, hN⟩ ∧ π₂ = ⟨0, hN⟩
      · rw [h.1, h.2]
        simp [v, z, scatteringDenom_apply]
      · simp [v, z, scatteringDenom_apply, h]
    · intro μ _ hμ
      simp [v, Pi.single_eq_of_ne hμ]
    · intro h; exact absurd (Finset.mem_univ z) h
  rcases hu with ⟨u, hu⟩
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (u⁻¹.1 * u.1) *ᵥ v := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = u⁻¹.1 *ᵥ (scatteringDenom N 1 ξα *ᵥ v) := by rw [hu, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  have h1 : v z = 1 := by simp [v]
  have h0 : v z = 0 := congrFun hv0 z
  exact one_ne_zero (h1.symm.trans h0)

/-- Singularity witness at $\xi_\alpha = \xi_\beta \neq 0$: `scatteringDenom N ξβ ξβ` is not
invertible for $N \ge 2$. -/
theorem not_isUnit_scatteringDenom_at_eq {N : ℕ} (hN : 2 ≤ N) {ξβ : ℂ} (hβ0 : ξβ ≠ 0) :
    ¬ IsUnit (scatteringDenom N ξβ ξβ) := by
  intro hu
  let e₀ : Fin N := ⟨0, by omega⟩
  let e₁ : Fin N := ⟨1, by omega⟩
  have h01 : e₀ < e₁ := by simp [e₀, e₁]
  have h01_ne : (e₀, e₁) ≠ (e₁, e₀) := by intro h; exact ne_of_lt h01 (congrArg Prod.fst h)
  let v : Fin N × Fin N → ℂ := fun μ ↦ if μ = (e₀, e₁) then ξβ else if μ = (e₁, e₀) then 1 else 0
  have hzero : scatteringDenom N ξβ ξβ *ᵥ v = 0 := by
    funext π
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_add (e₀, e₁) (e₁, e₀) h01_ne]
    · rcases π with ⟨π₁, π₂⟩
      by_cases h1 : π₁ = e₀ ∧ π₂ = e₁
      · rw [h1.1, h1.2]
        simp [v, scatteringDenom_apply, h01, h01.ne, h01.ne', le_of_lt h01, not_lt_of_gt h01]
      · by_cases h2 : π₁ = e₁ ∧ π₂ = e₀
        · rw [h2.1, h2.2]
          simp only [scatteringDenom_apply, Prod.mk.injEq, h01.ne', h01.ne, and_self, ↓reduceIte,
            le_of_lt h01, mul_one, zero_sub, not_lt_of_gt h01, and_false, mul_zero, sub_zero,
            neg_mul, not_le_of_gt h01, h01, and_true, Pi.zero_apply, v]
          rw [inv_mul_cancel₀ hβ0]
          ring
        · have h1' : ∀ {P : Prop}, ¬ (π₁ = e₀ ∧ π₂ = e₁ ∧ P) := fun h ↦ h1 ⟨h.1, h.2.1⟩
          have h2' : ∀ {P : Prop}, ¬ (π₁ = e₁ ∧ π₂ = e₀ ∧ P) := fun h ↦ h2 ⟨h.1, h.2.1⟩
          simp [v, scatteringDenom_apply, h1, h2, h1', h2']
    · intro μ _ hμ2
      simp [v, hμ2.1, hμ2.2]
    · intro h; exact absurd (Finset.mem_univ (e₀, e₁)) h
    · intro h; exact absurd (Finset.mem_univ (e₁, e₀)) h
  rcases hu with ⟨u, hu⟩
  have hv0 : v = 0 := by
    calc v = (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (u⁻¹.1 * u.1) *ᵥ v := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = u⁻¹.1 *ᵥ (scatteringDenom N ξβ ξβ *ᵥ v) := by rw [hu, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  have h1 : v (e₁, e₀) = 1 := by simp [v, h01_ne.symm]
  have h0 : v (e₁, e₀) = 0 := congrFun hv0 (e₁, e₀)
  exact one_ne_zero (h1.symm.trans h0)

/-- Complete invertibility characterization of the scattering denominator `\eqref{623pm723}` for
$N \ge 1$ and nonzero $\xi_\beta$: invertible if and only if $\xi_\beta \neq 1$ and (for $N \ge 2$)
$\xi_\alpha \neq \xi_\beta$. -/
theorem isUnit_scatteringDenom_iff {N : ℕ} (hN : 1 ≤ N) {ξβ ξα : ℂ} (hβ0 : ξβ ≠ 0) :
    IsUnit (scatteringDenom N ξβ ξα) ↔ ξβ ≠ 1 ∧ (2 ≤ N → ξα ≠ ξβ) := by
  constructor
  · intro hu
    refine ⟨?_, ?_⟩
    · rintro rfl; exact not_isUnit_scatteringDenom_at_one hN ξα hu
    · intro h2N heq; subst heq; exact not_isUnit_scatteringDenom_at_eq h2N hβ0 hu
  · rintro ⟨hβ1, hneq⟩
    have hmul := scatteringDenom_mul_inv N hβ0 hβ1 hneq
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hmul)

private theorem isUnit_scatteringDenom_all (N : ℕ) {ξβ ξα : ℂ} (hβ0 : ξβ ≠ 0) (hβ1 : ξβ ≠ 1)
    (hneq : 2 ≤ N → ξα ≠ ξβ) : IsUnit (scatteringDenom N ξβ ξα) := by
  by_cases hN : 1 ≤ N
  · exact (isUnit_scatteringDenom_iff hN hβ0).mpr ⟨hβ1, hneq⟩
  · have hN0 : N = 0 := by omega
    subst hN0
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [Subsingleton.elim (scatteringDenom 0 ξβ ξα) 1, Matrix.det_one]; exact isUnit_one)

/-- Equivalence of the literal matrix-inverse definition `\eqref{623pm723}` and the closed-form
rational scattering matrix `matR`. -/
theorem matRInv_eq_matR (N : ℕ) {ξβ ξα : ℂ} (hα0 : ξα ≠ 0) (hβ0 : ξβ ≠ 0) (hβ1 : ξβ ≠ 1)
    (hneq : 2 ≤ N → ξα ≠ ξβ) :
    matRInv N ξβ ξα = matR N ξβ ξα := by
  have hu := isUnit_scatteringDenom_all N hβ0 hβ1 hneq
  have hdet : IsUnit (scatteringDenom N ξβ ξα).det :=
    (Matrix.isUnit_iff_isUnit_det (scatteringDenom N ξβ ξα)).mp hu
  calc matRInv N ξβ ξα
      = (scatteringDenom N ξβ ξα)⁻¹ * (-scatteringDenom N ξα ξβ) := by
          rw [matRInv_def, neg_mul, mul_neg]
    _ = (scatteringDenom N ξβ ξα)⁻¹ * (scatteringDenom N ξβ ξα * matR N ξβ ξα) := by
          rw [scatteringDenom_mul_matR N hα0 hβ0 hβ1]
    _ = ((scatteringDenom N ξβ ξα)⁻¹ * scatteringDenom N ξβ ξα) * matR N ξβ ξα := by
          rw [Matrix.mul_assoc]
    _ = 1 * matR N ξβ ξα := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = matR N ξβ ξα := Matrix.one_mul _

/-- Two-particle scattering operator $\mathbf{T}_{i,\beta\alpha}$ embedded at adjacent positions
`(strand i, strandSucc i)` in the $n$-particle space (`\eqref{803pm68}`). -/
noncomputable def matT (n N : ℕ) (i : Fin (n - 1)) (ξβ ξα : ℂ) :
    Matrix (Word n N) (Word n N) ℂ :=
  twoSiteOp n i (matR N ξβ ξα)

/-- Literal inverse-based two-particle scattering operator embedded at `(strand i, strandSucc i)`
from `\eqref{803pm68}`. -/
noncomputable def matTInv (n N : ℕ) (i : Fin (n - 1)) (ξβ ξα : ℂ) :
    Matrix (Word n N) (Word n N) ℂ :=
  twoSiteOp n i (matRInv N ξβ ξα)

/-- The $n$-particle denominator operator $\mathbb{I} - \xi_\beta^{-1} \mathbf{B}_i - \xi_\alpha
\mathbf{B}'_i$ appearing in `\eqref{803pm68}` and `\eqref{eq:BC-linear}`. -/
noncomputable def scatteringDenomOp (n N : ℕ) (i : Fin (n - 1)) (ξβ ξα : ℂ) :
    Matrix (Word n N) (Word n N) ℂ :=
  1 - ξβ⁻¹ • matBOp n N ℂ i - ξα • matB'Op n N ℂ i

theorem matT_def (n N : ℕ) (i : Fin (n - 1)) (ξβ ξα : ℂ) :
    matT n N i ξβ ξα = twoSiteOp n i (matR N ξβ ξα) := by
  rfl

theorem matTInv_def (n N : ℕ) (i : Fin (n - 1)) (ξβ ξα : ℂ) :
    matTInv n N i ξβ ξα = twoSiteOp n i (matRInv N ξβ ξα) := by
  rfl

theorem scatteringDenomOp_def (n N : ℕ) (i : Fin (n - 1)) (ξβ ξα : ℂ) :
    scatteringDenomOp n N i ξβ ξα = 1 - ξβ⁻¹ • matBOp n N ℂ i - ξα • matB'Op n N ℂ i := by
  rfl

theorem scatteringDenomOp_eq_twoSiteOp (n N : ℕ) (i : Fin (n - 1)) (ξβ ξα : ℂ) :
    scatteringDenomOp n N i ξβ ξα = twoSiteOp n i (scatteringDenom N ξβ ξα) := by
  rw [scatteringDenomOp_def, scatteringDenom_def, twoSiteOp_sub, twoSiteOp_sub, twoSiteOp_one,
    twoSiteOp_smul, twoSiteOp_smul, matBOp_def, matB'Op_def]

theorem scatteringDenomOp_mul_matT (n N : ℕ) (i : Fin (n - 1)) {ξβ ξα : ℂ}
    (hα0 : ξα ≠ 0) (hβ0 : ξβ ≠ 0) (hβ1 : ξβ ≠ 1) :
    scatteringDenomOp n N i ξβ ξα * matT n N i ξβ ξα = -scatteringDenomOp n N i ξα ξβ := by
  rw [scatteringDenomOp_eq_twoSiteOp, matT_def, ← twoSiteOp_mul,
    scatteringDenom_mul_matR N hα0 hβ0 hβ1, twoSiteOp_neg, scatteringDenomOp_eq_twoSiteOp]

theorem matTInv_eq_matT (n N : ℕ) (i : Fin (n - 1)) {ξβ ξα : ℂ}
    (hα0 : ξα ≠ 0) (hβ0 : ξβ ≠ 0) (hβ1 : ξβ ≠ 1) (hneq : 2 ≤ N → ξα ≠ ξβ) :
    matTInv n N i ξβ ξα = matT n N i ξβ ξα := by
  rw [matTInv_def, matT_def, matRInv_eq_matR N hα0 hβ0 hβ1 hneq]

/-- Exact equality between the two expressions for $\mathbf{T}_{i,\beta\alpha}$ in
`\eqref{803pm68}`. -/
theorem matTInv_eq_inv_mul (n N : ℕ) (i : Fin (n - 1)) {ξβ ξα : ℂ}
    (hβ0 : ξβ ≠ 0) (hβ1 : ξβ ≠ 1) (hneq : 2 ≤ N → ξα ≠ ξβ) :
    matTInv n N i ξβ ξα =
      -(scatteringDenomOp n N i ξβ ξα)⁻¹ * scatteringDenomOp n N i ξα ξβ := by
  have hu := isUnit_scatteringDenom_all N hβ0 hβ1 hneq
  have hdet : IsUnit (scatteringDenom N ξβ ξα).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hmul : twoSiteOp n i (scatteringDenom N ξβ ξα) *
      twoSiteOp n i (scatteringDenom N ξβ ξα)⁻¹ = 1 := by
    rw [← twoSiteOp_mul, Matrix.mul_nonsing_inv _ hdet, twoSiteOp_one]
  have hinv : (scatteringDenomOp n N i ξβ ξα)⁻¹ = twoSiteOp n i (scatteringDenom N ξβ ξα)⁻¹ := by
    rw [scatteringDenomOp_eq_twoSiteOp]
    exact Matrix.inv_eq_right_inv hmul
  rw [matTInv_def, matRInv_def, twoSiteOp_mul, twoSiteOp_neg, ← hinv,
    ← scatteringDenomOp_eq_twoSiteOp]

private theorem word_eq_comp_transposition_iff' {n N : ℕ} (i : Fin (n - 1)) (π ν : Word n N) :
    ((∀ k : Fin n, k ≠ strand i → k ≠ strandSucc i → π k = ν k) ∧
      (π (strand i) = ν (strandSucc i) ∧ π (strandSucc i) = ν (strand i))) ↔
      π = ν ∘ transposition i := by
  constructor
  · rintro ⟨hout, h1, h2⟩
    funext k
    by_cases hk1 : k = strand i
    · subst hk1; simp [transposition_apply_strand, h1]
    · by_cases hk2 : k = strandSucc i
      · subst hk2; simp [transposition_apply_strandSucc, h2]
      · simp [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hk1 hk2, hout k hk1 hk2]
  · rintro rfl
    refine ⟨fun k hk1 hk2 ↦ ?_, ?_, ?_⟩
    · simp [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
    · simp [transposition_apply_strand]
    · simp [transposition_apply_strandSucc]

/-- Ket basis action of the two-particle scattering operator $\mathbf{T}_{i,\beta\alpha}$: swaps
positions `strand i` and `strandSucc i` in the species word and multiplies by `scatterFactor`. -/
@[simp]
theorem matT_mulVec_ket {n N : ℕ} (i : Fin (n - 1)) (ξβ ξα : ℂ) (ν : Word n N) :
    matT n N i ξβ ξα *ᵥ ket ℂ ν =
      scatterFactor ξβ ξα (ν (strand i)) (ν (strandSucc i)) •
        ket ℂ (ν ∘ transposition i) := by
  funext π
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ν]
  · simp only [matT, twoSiteOp_apply, matR_apply, ket_apply, Pi.smul_apply, smul_eq_mul,
      ↓reduceIte, mul_one]
    have hiff := word_eq_comp_transposition_iff' i π ν
    by_cases h : π = ν ∘ transposition i
    · have h' := hiff.mpr h
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd h'.1 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd h'.2 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd h hn, mul_one]
    · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn h, mul_zero]
      split_ifs with h1 h2
      · exact absurd (hiff.mp ⟨h1, h2⟩) h
      · rfl
      · rfl
  · intro μ _ hμ
    simp [ket_apply, hμ]
  · intro h; exact absurd (Finset.mem_univ ν) h

end Papers.arxiv_2509_00830

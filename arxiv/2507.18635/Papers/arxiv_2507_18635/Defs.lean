module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Equiangular Lines: van Lint-Seidel Relative and Gerzon Universal Bounds", arXiv:2507.18635,
   https://arxiv.org/abs/2507.18635. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Noncommutative Equiangular Lines: Core Definitions and Module Inner Product

Core definitions for classical `γ`-equiangular lines in `EuclideanSpace 𝕜 (Fin d)` and modular
equiangular line families in the standard left Hilbert `C*`-module `C⋆ᵐᵒᵈ(A, Fin d → A)` over a
unital `C*`-algebra `A`.

Mathlib's `WithCStarModule` endows `C⋆ᵐᵒᵈ(A, Fin d → A)` with the right-linear inner product
`⟪x, y⟫_A = ∑ i, y i * star (x i)`. Defining `modInner x y := ⟪y, x⟫_A` recovers the paper's
left-linear inner product `∑ i, x i * star (y i)` while preserving the canonical `CStarModule`
norm `‖x‖ = √‖∑ i, x i * star (x i)‖`.

## Main declarations

- `Papers.arxiv_2507_18635.IsEquiangularLines`: classical `γ`-equiangular unit-vector lines in
  `EuclideanSpace 𝕜 (Fin d)`, plus `toFrameMatrix` bridging to `Matrix.IsEquiangular`.
- `Papers.arxiv_2507_18635.modInner`: left-linear `A`-valued inner product on
  `C⋆ᵐᵒᵈ(A, Fin d → A)`.
- `Papers.arxiv_2507_18635.IsModularEquiangular`: modular `a`-equiangular lines.
- `Papers.arxiv_2507_18635.IsModularNormEquiangular`: modular `γ`-norm-equiangular lines.
- `Papers.arxiv_2507_18635.IsSpecialModularNormEquiangular`: special modular
  `γ`-norm-equiangular lines.
- `Papers.arxiv_2507_18635.IsModularABEquiangular`: modular `(a, b)`-equiangular lines.

## Source correspondence

From `MODEQU.tex` (`arXiv:2507.18635`):

- `MODEQU.tex:96-99`: `IsEquiangularLines`.
- `MODEQU.tex:150-158`: `modInner` on `C⋆ᵐᵒᵈ(A, Fin d → A)`.
- `MODEQU.tex:160-166`: `IsModularEquiangular`.
- `MODEQU.tex:167-173`: `IsModularNormEquiangular`.
- `MODEQU.tex:230-240`: `IsSpecialModularNormEquiangular`.
- `MODEQU.tex:301-307`: `IsModularABEquiangular`.

## Formalization Notes

None in this definitions module (see `README.md#formalization-notes` for theorem-level notes).
-/

public section

open scoped InnerProductSpace WithCStarModule

namespace Papers.arxiv_2507_18635

/-! ### Classical `γ`-equiangular lines -/

section ClassicalDefs

variable {𝕜 : Type*} {d n : ℕ}

/-- Arrange the vectors `τ : Fin n → EuclideanSpace 𝕜 (Fin d)` as columns of a `d × n` matrix. -/
def toFrameMatrix (τ : Fin n → EuclideanSpace 𝕜 (Fin d)) : Matrix (Fin d) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ τ j i

theorem toFrameMatrix_def (τ : Fin n → EuclideanSpace 𝕜 (Fin d)) :
    toFrameMatrix τ = Matrix.of fun i j ↦ τ j i := by
  rfl

@[simp]
theorem toFrameMatrix_apply (τ : Fin n → EuclideanSpace 𝕜 (Fin d)) (i : Fin d) (j : Fin n) :
    toFrameMatrix τ i j = τ j i := by
  rfl

@[simp]
theorem frameCol_toFrameMatrix (τ : Fin n → EuclideanSpace 𝕜 (Fin d)) (j : Fin n) :
    Matrix.frameCol (toFrameMatrix τ) j = τ j := by
  ext i
  rfl

variable [RCLike 𝕜]

/-- A collection `τ : Fin n → EuclideanSpace 𝕜 (Fin d)` of unit vectors is `γ`-equiangular
lines (`γ ∈ [0, 1]`) if `‖⟪τ j, τ k⟫_𝕜‖ = γ` for all `j ≠ k`. -/
def IsEquiangularLines (τ : Fin n → EuclideanSpace 𝕜 (Fin d)) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧ (∀ j, ‖τ j‖ = 1) ∧ (∀ j k, j ≠ k → ‖⟪τ j, τ k⟫_𝕜‖ = γ)

theorem isEquiangularLines_def (τ : Fin n → EuclideanSpace 𝕜 (Fin d)) (γ : ℝ) :
    IsEquiangularLines τ γ =
      (0 ≤ γ ∧ γ ≤ 1 ∧ (∀ j, ‖τ j‖ = 1) ∧ (∀ j k, j ≠ k → ‖⟪τ j, τ k⟫_𝕜‖ = γ)) := by
  rfl

@[simp]
theorem isEquiangularLines_iff {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} {γ : ℝ} :
    IsEquiangularLines τ γ ↔
      0 ≤ γ ∧ γ ≤ 1 ∧ (∀ j, ‖τ j‖ = 1) ∧ (∀ j k, j ≠ k → ‖⟪τ j, τ k⟫_𝕜‖ = γ) := by
  rfl

namespace IsEquiangularLines

theorem gamma_nonneg {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} {γ : ℝ}
    (h : IsEquiangularLines τ γ) : 0 ≤ γ := by
  rw [isEquiangularLines_iff] at h
  exact h.1

theorem gamma_le_one {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} {γ : ℝ}
    (h : IsEquiangularLines τ γ) : γ ≤ 1 := by
  rw [isEquiangularLines_iff] at h
  exact h.2.1

theorem norm_eq_one {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} {γ : ℝ}
    (h : IsEquiangularLines τ γ) (j : Fin n) : ‖τ j‖ = 1 := by
  rw [isEquiangularLines_iff] at h
  exact h.2.2.1 j

theorem norm_inner_of_ne {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} {γ : ℝ}
    (h : IsEquiangularLines τ γ) {j k : Fin n} (hjk : j ≠ k) :
    ‖⟪τ j, τ k⟫_𝕜‖ = γ := by
  rw [isEquiangularLines_iff] at h
  exact h.2.2.2 j k hjk

end IsEquiangularLines

/-- Bridge from `IsEquiangularLines` to `Matrix.IsEquiangular` with `b = 1` and `a = γ`. -/
theorem IsEquiangularLines.isEquiangular {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} {γ : ℝ}
    (h : IsEquiangularLines τ γ) : Matrix.IsEquiangular (toFrameMatrix τ) 1 γ := by
  refine ⟨one_pos, h.gamma_nonneg, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [frameCol_toFrameMatrix, h.norm_eq_one j, one_pow]
  · rw [frameCol_toFrameMatrix, frameCol_toFrameMatrix]
    exact h.norm_inner_of_ne hjk

end ClassicalDefs

/-! ### Standard left Hilbert `C*`-module inner product -/

section ModInner

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {d : ℕ}

/-- The standard left-linear `A`-valued inner product on `C⋆ᵐᵒᵈ(A, Fin d → A)`, defined as
`⟪y, x⟫_A` so that `modInner x y = ∑ i : Fin d, x i * star (y i)`. -/
noncomputable def modInner (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) : A := ⟪y, x⟫_A

theorem modInner_def (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) : modInner x y = ⟪y, x⟫_A := by
  rfl

theorem modInner_eq_inner (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) : modInner x y = ⟪y, x⟫_A := by
  rfl

theorem modInner_apply (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modInner x y = ∑ i : Fin d, x i * star (y i) := by
  rw [modInner_def, WithCStarModule.pi_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithCStarModule.inner_def]

@[simp]
theorem modInner_zero_left (y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modInner (0 : C⋆ᵐᵒᵈ(A, Fin d → A)) y = 0 := by
  rw [modInner_def, CStarModule.inner_zero_right]

@[simp]
theorem modInner_zero_right (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modInner x (0 : C⋆ᵐᵒᵈ(A, Fin d → A)) = 0 := by
  rw [modInner_def, CStarModule.inner_zero_left]

@[simp]
theorem modInner_add_left (x y z : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modInner (x + y) z = modInner x z + modInner y z := by
  simp only [modInner_def, CStarModule.inner_add_right]

@[simp]
theorem modInner_add_right (x y z : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modInner x (y + z) = modInner x y + modInner x z := by
  simp only [modInner_def, CStarModule.inner_add_left]

@[simp]
theorem modInner_neg_left (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modInner (-x) y = -modInner x y := by
  simp only [modInner_def, CStarModule.inner_neg_right]

@[simp]
theorem modInner_neg_right (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modInner x (-y) = -modInner x y := by
  simp only [modInner_def, CStarModule.inner_neg_left]

@[simp]
theorem modInner_sub_left (x y z : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modInner (x - y) z = modInner x z - modInner y z := by
  simp only [modInner_def, CStarModule.inner_sub_right]

@[simp]
theorem modInner_sub_right (x y z : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modInner x (y - z) = modInner x y - modInner x z := by
  simp only [modInner_def, CStarModule.inner_sub_left]

@[simp]
theorem modInner_smul_left (a : A) (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modInner (a • x) y = a * modInner x y := by
  simp only [modInner_def, CStarModule.inner_op_smul_right]

@[simp]
theorem modInner_smul_right (a : A) (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modInner x (a • y) = modInner x y * star a := by
  simp only [modInner_def, CStarModule.inner_op_smul_left]

@[simp]
theorem star_modInner (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    star (modInner x y) = modInner y x := by
  simp only [modInner_def, CStarModule.star_inner]

@[simp]
theorem modInner_sum_left {ι : Type*} (s : Finset ι) (x : ι → C⋆ᵐᵒᵈ(A, Fin d → A))
    (y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modInner (∑ i ∈ s, x i) y = ∑ i ∈ s, modInner (x i) y := by
  simp only [modInner_def, CStarModule.inner_sum_right]

@[simp]
theorem modInner_sum_right {ι : Type*} (s : Finset ι) (x : C⋆ᵐᵒᵈ(A, Fin d → A))
    (y : ι → C⋆ᵐᵒᵈ(A, Fin d → A)) :
    modInner x (∑ i ∈ s, y i) = ∑ i ∈ s, modInner x (y i) := by
  simp only [modInner_def, CStarModule.inner_sum_left]

theorem modInner_self_nonneg (x : C⋆ᵐᵒᵈ(A, Fin d → A)) : 0 ≤ modInner x x := by
  rw [modInner_def]
  exact CStarModule.inner_self_nonneg

theorem norm_sq_eq_norm_modInner_self (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    ‖x‖ ^ 2 = ‖modInner x x‖ := by
  rw [modInner_def]
  exact CStarModule.norm_sq_eq A

theorem norm_modInner_le (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    ‖modInner x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [modInner_def, mul_comm]
  exact CStarModule.norm_inner_le (A := A) C⋆ᵐᵒᵈ(A, Fin d → A)

end ModInner

/-! ### Modular equiangular line definitions -/

section ModularDefs

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {d n : ℕ}

/-- A collection `τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)` is modular `a`-equiangular lines
(`0 ≤ a`) if `modInner (τ j) (τ j) = 1` for all `j` and
`modInner (τ j) (τ k) * modInner (τ k) (τ j) = a` for all `j ≠ k`. -/
def IsModularEquiangular (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)) (a : A) : Prop :=
  0 ≤ a ∧ (∀ j, modInner (τ j) (τ j) = 1) ∧
    (∀ j k, j ≠ k → modInner (τ j) (τ k) * modInner (τ k) (τ j) = a)

theorem isModularEquiangular_def (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)) (a : A) :
    IsModularEquiangular τ a =
      (0 ≤ a ∧ (∀ j, modInner (τ j) (τ j) = 1) ∧
        (∀ j k, j ≠ k → modInner (τ j) (τ k) * modInner (τ k) (τ j) = a)) := by
  rfl

@[simp]
theorem isModularEquiangular_iff {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a : A} :
    IsModularEquiangular τ a ↔
      0 ≤ a ∧ (∀ j, modInner (τ j) (τ j) = 1) ∧
        (∀ j k, j ≠ k → modInner (τ j) (τ k) * modInner (τ k) (τ j) = a) := by
  rfl

namespace IsModularEquiangular

theorem nonneg {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a : A}
    (h : IsModularEquiangular τ a) : 0 ≤ a := by
  rw [isModularEquiangular_iff] at h
  exact h.1

theorem inner_self {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a : A}
    (h : IsModularEquiangular τ a) (j : Fin n) : modInner (τ j) (τ j) = 1 := by
  rw [isModularEquiangular_iff] at h
  exact h.2.1 j

theorem inner_mul_swap_of_ne {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a : A}
    (h : IsModularEquiangular τ a) {j k : Fin n} (hjk : j ≠ k) :
    modInner (τ j) (τ k) * modInner (τ k) (τ j) = a := by
  rw [isModularEquiangular_iff] at h
  exact h.2.2 j k hjk

end IsModularEquiangular

/-- A collection `τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)` is modular `γ`-norm-equiangular lines
(`γ ∈ [0, 1]`) if `modInner (τ j) (τ j) = 1` for all `j` and `‖modInner (τ j) (τ k)‖ = γ` for
all `j ≠ k`. -/
def IsModularNormEquiangular (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ γ ≤ 1 ∧ (∀ j, modInner (τ j) (τ j) = 1) ∧
    (∀ j k, j ≠ k → ‖modInner (τ j) (τ k)‖ = γ)

theorem isModularNormEquiangular_def (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)) (γ : ℝ) :
    IsModularNormEquiangular τ γ =
      (0 ≤ γ ∧ γ ≤ 1 ∧ (∀ j, modInner (τ j) (τ j) = 1) ∧
        (∀ j k, j ≠ k → ‖modInner (τ j) (τ k)‖ = γ)) := by
  rfl

@[simp]
theorem isModularNormEquiangular_iff {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {γ : ℝ} :
    IsModularNormEquiangular τ γ ↔
      0 ≤ γ ∧ γ ≤ 1 ∧ (∀ j, modInner (τ j) (τ j) = 1) ∧
        (∀ j k, j ≠ k → ‖modInner (τ j) (τ k)‖ = γ) := by
  rfl

namespace IsModularNormEquiangular

theorem gamma_nonneg {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {γ : ℝ}
    (h : IsModularNormEquiangular τ γ) : 0 ≤ γ := by
  rw [isModularNormEquiangular_iff] at h
  exact h.1

theorem gamma_le_one {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {γ : ℝ}
    (h : IsModularNormEquiangular τ γ) : γ ≤ 1 := by
  rw [isModularNormEquiangular_iff] at h
  exact h.2.1

theorem inner_self {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {γ : ℝ}
    (h : IsModularNormEquiangular τ γ) (j : Fin n) : modInner (τ j) (τ j) = 1 := by
  rw [isModularNormEquiangular_iff] at h
  exact h.2.2.1 j

theorem norm_inner_of_ne {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {γ : ℝ}
    (h : IsModularNormEquiangular τ γ) {j k : Fin n} (hjk : j ≠ k) :
    ‖modInner (τ j) (τ k)‖ = γ := by
  rw [isModularNormEquiangular_iff] at h
  exact h.2.2.2 j k hjk

end IsModularNormEquiangular

/-- A collection `τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)` is special modular `γ`-norm-equiangular
lines if it is modular `γ`-norm-equiangular and satisfies
`(n ^ 2 : ℕ) • (1 : A) ≤ d • ∑ j, ∑ k, modInner (τ j) (τ k) * modInner (τ k) (τ j)`. -/
def IsSpecialModularNormEquiangular (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)) (γ : ℝ) : Prop :=
  IsModularNormEquiangular τ γ ∧
    (n ^ 2 : ℕ) • (1 : A) ≤
      d • ∑ j : Fin n, ∑ k : Fin n, modInner (τ j) (τ k) * modInner (τ k) (τ j)

theorem isSpecialModularNormEquiangular_def (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)) (γ : ℝ) :
    IsSpecialModularNormEquiangular τ γ =
      (IsModularNormEquiangular τ γ ∧
        (n ^ 2 : ℕ) • (1 : A) ≤
          d • ∑ j : Fin n, ∑ k : Fin n, modInner (τ j) (τ k) * modInner (τ k) (τ j)) := by
  rfl

@[simp]
theorem isSpecialModularNormEquiangular_iff {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {γ : ℝ} :
    IsSpecialModularNormEquiangular τ γ ↔
      IsModularNormEquiangular τ γ ∧
        (n ^ 2 : ℕ) • (1 : A) ≤
          d • ∑ j : Fin n, ∑ k : Fin n, modInner (τ j) (τ k) * modInner (τ k) (τ j) := by
  rfl

namespace IsSpecialModularNormEquiangular

theorem isModularNormEquiangular {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {γ : ℝ}
    (h : IsSpecialModularNormEquiangular τ γ) : IsModularNormEquiangular τ γ := by
  rw [isSpecialModularNormEquiangular_iff] at h
  exact h.1

theorem trace_ineq {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {γ : ℝ}
    (h : IsSpecialModularNormEquiangular τ γ) :
    (n ^ 2 : ℕ) • (1 : A) ≤
      d • ∑ j : Fin n, ∑ k : Fin n, modInner (τ j) (τ k) * modInner (τ k) (τ j) := by
  rw [isSpecialModularNormEquiangular_iff] at h
  exact h.2

end IsSpecialModularNormEquiangular

/-- A collection `τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)` is modular `(a, b)`-equiangular lines
(`0 ≤ a`, `0 ≤ b`) if `modInner (τ j) (τ j) = b` for all `j` and
`modInner (τ j) (τ k) * modInner (τ k) (τ j) = a` for all `j ≠ k`. -/
def IsModularABEquiangular (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)) (a b : A) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ (∀ j, modInner (τ j) (τ j) = b) ∧
    (∀ j k, j ≠ k → modInner (τ j) (τ k) * modInner (τ k) (τ j) = a)

theorem isModularABEquiangular_def (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)) (a b : A) :
    IsModularABEquiangular τ a b =
      (0 ≤ a ∧ 0 ≤ b ∧ (∀ j, modInner (τ j) (τ j) = b) ∧
        (∀ j k, j ≠ k → modInner (τ j) (τ k) * modInner (τ k) (τ j) = a)) := by
  rfl

@[simp]
theorem isModularABEquiangular_iff {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a b : A} :
    IsModularABEquiangular τ a b ↔
      0 ≤ a ∧ 0 ≤ b ∧ (∀ j, modInner (τ j) (τ j) = b) ∧
        (∀ j k, j ≠ k → modInner (τ j) (τ k) * modInner (τ k) (τ j) = a) := by
  rfl

namespace IsModularABEquiangular

theorem a_nonneg {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a b : A}
    (h : IsModularABEquiangular τ a b) : 0 ≤ a := by
  rw [isModularABEquiangular_iff] at h
  exact h.1

theorem b_nonneg {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a b : A}
    (h : IsModularABEquiangular τ a b) : 0 ≤ b := by
  rw [isModularABEquiangular_iff] at h
  exact h.2.1

theorem inner_self {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a b : A}
    (h : IsModularABEquiangular τ a b) (j : Fin n) : modInner (τ j) (τ j) = b := by
  rw [isModularABEquiangular_iff] at h
  exact h.2.2.1 j

theorem inner_mul_swap_of_ne {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a b : A}
    (h : IsModularABEquiangular τ a b) {j k : Fin n} (hjk : j ≠ k) :
    modInner (τ j) (τ k) * modInner (τ k) (τ j) = a := by
  rw [isModularABEquiangular_iff] at h
  exact h.2.2.2 j k hjk

end IsModularABEquiangular

/-- Every modular `a`-equiangular family is modular `(a, 1)`-equiangular. -/
theorem IsModularEquiangular.isModularABEquiangular {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} {a : A}
    (h : IsModularEquiangular τ a) : IsModularABEquiangular τ a 1 :=
  ⟨h.nonneg, zero_le_one, h.inner_self, fun _ _ hjk ↦ h.inner_mul_swap_of_ne hjk⟩

end ModularDefs

end Papers.arxiv_2507_18635

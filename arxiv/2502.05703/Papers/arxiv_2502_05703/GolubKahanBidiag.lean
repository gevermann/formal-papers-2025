module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear Inverse
   Problems", arXiv:2502.05703, https://arxiv.org/abs/2502.05703. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Golub–Kahan Bidiagonalization and Parametric Normal–Adjoint Systems

Foundational algebraic results for Section 2.2 ("Matrix-free sampling") of Daniela Calvetti and
Erkki Somersalo, *"Subspace Splitting Fast Sampling from Gaussian Posterior Distributions of Linear
Inverse Problems"* (`arXiv:2502.05703v1`):

1. **Parametric normal and adjoint equations**: positive definiteness, unique solvability, and
   primal–adjoint correspondence `x = Aᵀ *ᵥ z` for `(Aᵀ * A + μ • 1) *ᵥ x = Aᵀ *ᵥ b` and
   `(A * Aᵀ + μ • 1) *ᵥ z = b` (`0 < μ`).
2. **Rectangular `(l + 1) × l` lower bidiagonal matrix (`rectLowerBidiag`)**: entry lemmas,
   `Matrix.IsLowerBidiagonal`, `Matrix.fromRows` block form, and `mulVec` actions.
3. **Paper Golub–Kahan relations (`IsPaperGolubKahan`)**: coupled recurrences for `A * V` and
   `Aᵀ * Uplus` with orthonormal `Uplus, V` (including `αNext = 0` breakdown) and projection to
   `Matrix.IsGolubKahanBidiag`.

## Main declarations

* `Papers.«arxiv-2502.05703».{posDef_transpose_mul_self_add_smul_one,
  posDef_self_mul_transpose_add_smul_one, isUnit_transpose_mul_self_add_smul_one,
  isUnit_self_mul_transpose_add_smul_one, normal_eq_iff_eq_inv_mulVec,
  adjoint_eq_iff_eq_inv_mulVec, existsUnique_normal_eq, existsUnique_adjoint_eq,
  normal_sol_eq_transpose_mulVec_adjoint_sol, inv_normal_mulVec_eq_transpose_mulVec_inv_adjoint}`
* `Papers.«arxiv-2502.05703».{rectLowerBidiag, isLowerBidiagonal_rectLowerBidiag,
  rectLowerBidiag_submatrix_castSucc, rectLowerBidiag_submatrix_finSumFinEquiv,
  rectLowerBidiag_eq_fromRows, rectLowerBidiag_mulVec_castSucc, rectLowerBidiag_mulVec_last}`
* `Papers.«arxiv-2502.05703».{IsPaperGolubKahan, IsPaperGolubKahan.isGolubKahanBidiag}`

## Source correspondence

Corresponds to `FastGaussianSampler.tex` (`arXiv:2502.05703v1`),
Section 2.2 ("Matrix-free sampling"):
* `\label{normal}`, `\label{adjoint}`: `posDef_*`, `existsUnique_normal_eq`,
  `existsUnique_adjoint_eq`, `normal_sol_eq_transpose_mulVec_adjoint_sol`,
  `inv_normal_mulVec_eq_transpose_mulVec_inv_adjoint`.
* `\label{AV}`, `\label{ATU}`, bidiagonal `B_l`: `rectLowerBidiag`, `IsPaperGolubKahan`,
  `IsPaperGolubKahan.isGolubKahanBidiag`.
-/

@[expose] public section

namespace Papers.arxiv_2502_05703

open Finset Matrix

/-! ### 1. Parametric normal and adjoint equations -/

section NormalAdjoint

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)

/-- For `0 < μ`, the regularized normal-equation matrix `Aᵀ * A + μ • 1` is positive definite. -/
theorem posDef_transpose_mul_self_add_smul_one {μ : ℝ} (hμ : 0 < μ) :
    (Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    Matrix.posDef_conjTranspose_mul_self_add_smul_one A hμ

/-- For `0 < μ`, the regularized adjoint-equation matrix `A * Aᵀ + μ • 1` is positive definite. -/
theorem posDef_self_mul_transpose_add_smul_one {μ : ℝ} (hμ : 0 < μ) :
    (A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    Matrix.posDef_self_mul_conjTranspose_add_smul_one A hμ

/-- For `0 < μ`, `Aᵀ * A + μ • 1` is invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_self_add_smul_one {μ : ℝ} (hμ : 0 < μ) :
    IsUnit (Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  (posDef_transpose_mul_self_add_smul_one A hμ).isUnit

/-- For `0 < μ`, `A * Aᵀ + μ • 1` is invertible (`IsUnit`). -/
theorem isUnit_self_mul_transpose_add_smul_one {μ : ℝ} (hμ : 0 < μ) :
    IsUnit (A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ)) :=
  (posDef_self_mul_transpose_add_smul_one A hμ).isUnit

private lemma posDef_mulVec_eq_iff {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef)
    (y x : Fin k → ℝ) : M *ᵥ x = y ↔ x = M⁻¹ *ᵥ y := by
  have hdet := (isUnit_iff_isUnit_det _).mp hM.isUnit
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc x = (M⁻¹ * M) *ᵥ x := by rw [nonsing_inv_mul _ hdet, one_mulVec]
      _ = M⁻¹ *ᵥ y := by rw [← mulVec_mulVec, h]
  · rw [h, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- For `0 < μ`, `(Aᵀ * A + μ • 1) *ᵥ x = Aᵀ *ᵥ b` iff `x = (Aᵀ * A + μ • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b)`. -/
theorem normal_eq_iff_eq_inv_mulVec (b : Fin m → ℝ) {μ : ℝ} (hμ : 0 < μ) (x : Fin n → ℝ) :
    (Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x = Aᵀ *ᵥ b ↔
      x = (Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Aᵀ *ᵥ b) :=
  posDef_mulVec_eq_iff (posDef_transpose_mul_self_add_smul_one A hμ) (Aᵀ *ᵥ b) x

/-- For `0 < μ`, `(A * Aᵀ + μ • 1) *ᵥ z = b` iff `z = (A * Aᵀ + μ • 1)⁻¹ *ᵥ b`. -/
theorem adjoint_eq_iff_eq_inv_mulVec (b : Fin m → ℝ) {μ : ℝ} (hμ : 0 < μ) (z : Fin m → ℝ) :
    (A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ z = b ↔
      z = (A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ b :=
  posDef_mulVec_eq_iff (posDef_self_mul_transpose_add_smul_one A hμ) b z

/-- When `0 < μ`, the parametric normal equations `(Aᵀ * A + μ • 1) *ᵥ x = Aᵀ *ᵥ b` have a
unique solution `x : Fin n → ℝ`. -/
theorem existsUnique_normal_eq (b : Fin m → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃! x : Fin n → ℝ, (Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x = Aᵀ *ᵥ b :=
  ⟨_, (normal_eq_iff_eq_inv_mulVec A b hμ _).mpr rfl,
    fun _ hx ↦ (normal_eq_iff_eq_inv_mulVec A b hμ _).mp hx⟩

/-- When `0 < μ`, the parametric adjoint equations `(A * Aᵀ + μ • 1) *ᵥ z = b` have a unique
solution `z : Fin m → ℝ`. -/
theorem existsUnique_adjoint_eq (b : Fin m → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∃! z : Fin m → ℝ, (A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ z = b :=
  ⟨_, (adjoint_eq_iff_eq_inv_mulVec A b hμ _).mpr rfl,
    fun _ hz ↦ (adjoint_eq_iff_eq_inv_mulVec A b hμ _).mp hz⟩

/-- Primal–adjoint solution correspondence: when `0 < μ`, any solution `x` to
`(Aᵀ * A + μ • 1) *ᵥ x = Aᵀ *ᵥ b` and solution `z` to `(A * Aᵀ + μ • 1) *ᵥ z = b` satisfy
`x = Aᵀ *ᵥ z`. -/
theorem normal_sol_eq_transpose_mulVec_adjoint_sol {b : Fin m → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {x : Fin n → ℝ} {z : Fin m → ℝ}
    (hx : (Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x = Aᵀ *ᵥ b)
    (hz : (A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ z = b) :
    x = Aᵀ *ᵥ z := by
  have hinter : (Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (Aᵀ *ᵥ z) = Aᵀ *ᵥ b := by
    calc (Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ (Aᵀ *ᵥ z)
        = ((Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Aᵀ) *ᵥ z := mulVec_mulVec z _ _
      _ = (Aᵀ * (A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ))) *ᵥ z := by
          congr 1
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = Aᵀ *ᵥ b := by rw [← mulVec_mulVec, hz]
  exact (existsUnique_normal_eq A b hμ).unique hx hinter

/-- Explicit inverse primal–adjoint identity for `0 < μ`:
`(Aᵀ * A + μ • 1)⁻¹ *ᵥ (Aᵀ *ᵥ b) = Aᵀ *ᵥ ((A * Aᵀ + μ • 1)⁻¹ *ᵥ b)`. -/
theorem inv_normal_mulVec_eq_transpose_mulVec_inv_adjoint (b : Fin m → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    (Aᵀ * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ (Aᵀ *ᵥ b) =
      Aᵀ *ᵥ ((A * Aᵀ + μ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *ᵥ b) := by
  have hpush := Matrix.tikhonovMatrix_eq_conjTranspose_mul_inv A hμ
  simp only [Matrix.tikhonovMatrix_def, conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq] at hpush
  rw [mulVec_mulVec, hpush, ← mulVec_mulVec]

end NormalAdjoint

/-! ### 2. Rectangular `(l + 1) × l` lower bidiagonal matrix -/

section RectLowerBidiagZero

variable {R : Type*} [Zero R] {l : ℕ} (α : Fin l → R) (β : Fin (l - 1) → R) (βNext : R)

/-- Rectangular `(l + 1) × l` lower bidiagonal matrix `B_l` whose top `l × l` block is
`Matrix.lowerBidiag α β` and whose bottom row `Fin.last l` has `βNext` in column `⟨l - 1, _⟩`
(when `0 < l`) and `0` elsewhere. -/
def rectLowerBidiag : Matrix (Fin (l + 1)) (Fin l) R :=
  Matrix.of fun (i : Fin (l + 1)) (j : Fin l) ↦
    if (i : ℕ) = (j : ℕ) then α j
    else if (i : ℕ) = (j : ℕ) + 1 then
      if _ : (j : ℕ) + 1 < l then β ⟨(j : ℕ), by omega⟩ else βNext
    else 0

/-- Definitional expansion of `rectLowerBidiag`. -/
theorem rectLowerBidiag_def :
    rectLowerBidiag α β βNext = Matrix.of fun (i : Fin (l + 1)) (j : Fin l) ↦
      if (i : ℕ) = (j : ℕ) then α j
      else if (i : ℕ) = (j : ℕ) + 1 then
        if _ : (j : ℕ) + 1 < l then β ⟨(j : ℕ), by omega⟩ else βNext
      else 0 := rfl

@[simp, grind =] theorem rectLowerBidiag_apply_castSucc (j : Fin l) :
    rectLowerBidiag α β βNext j.castSucc j = α j := by simp [rectLowerBidiag]

@[simp, grind =] theorem rectLowerBidiag_apply_subdiag (j : Fin (l - 1)) :
    rectLowerBidiag α β βNext ⟨(j : ℕ) + 1, by omega⟩ ⟨(j : ℕ), by omega⟩ = β j := by
  have hlt : (j : ℕ) + 1 < l := by omega
  simp [rectLowerBidiag, hlt]

@[simp, grind =] theorem rectLowerBidiag_apply_last (hl : 0 < l) :
    rectLowerBidiag α β βNext (Fin.last l) ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ = βNext := by
  have hne : l ≠ l - 1 := by omega
  have heq : l = (l - 1) + 1 := by omega
  have hnot : ¬ (l - 1) + 1 < l := by omega
  simp only [rectLowerBidiag, Matrix.of_apply, Fin.val_last, hne, ↓reduceIte]
  rw [ite_eq_left heq, dite_eq_right hnot]

/-- Entry `(i, j)` of `rectLowerBidiag α β βNext` on the subdiagonal inside the top `l × l`
block (`(i : ℕ) = (j : ℕ) + 1 < l`). -/
theorem rectLowerBidiag_apply_of_eq_add_one_lt {i : Fin (l + 1)} {j : Fin l}
    (hij : (i : ℕ) = (j : ℕ) + 1) (hj : (j : ℕ) + 1 < l) :
    rectLowerBidiag α β βNext i j = β ⟨(j : ℕ), by omega⟩ := by
  simp [rectLowerBidiag, hij, hj]

/-- Bottom-row off-band entries of `rectLowerBidiag α β βNext` vanish when `(j : ℕ) + 1 ≠ l`. -/
theorem rectLowerBidiag_apply_last_of_ne {j : Fin l} (hj : (j : ℕ) + 1 ≠ l) :
    rectLowerBidiag α β βNext (Fin.last l) j = 0 := by
  have h1 : l ≠ (j : ℕ) := by omega
  simp [rectLowerBidiag, h1, hj.symm]

/-- Off-band entries of `rectLowerBidiag α β βNext` vanish. -/
theorem rectLowerBidiag_apply_ne {i : Fin (l + 1)} {j : Fin l}
    (hij : (i : ℕ) ≠ (j : ℕ) ∧ (i : ℕ) ≠ (j : ℕ) + 1) :
    rectLowerBidiag α β βNext i j = 0 := by simp [rectLowerBidiag, hij.1, hij.2]

/-- Every `rectLowerBidiag α β βNext` is lower bidiagonal (`Matrix.IsLowerBidiagonal`). -/
theorem isLowerBidiagonal_rectLowerBidiag : (rectLowerBidiag α β βNext).IsLowerBidiagonal :=
  fun _ _ hij ↦ rectLowerBidiag_apply_ne α β βNext hij

/-- The top `l × l` block of `rectLowerBidiag α β βNext` is `Matrix.lowerBidiag α β`. -/
@[simp, grind =] theorem rectLowerBidiag_submatrix_castSucc :
    (rectLowerBidiag α β βNext).submatrix Fin.castSucc id = Matrix.lowerBidiag α β := by
  ext i j
  rw [Matrix.submatrix_apply, id_eq]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rcases Fin.ext hij with rfl; simp
  · by_cases hsub : (i : ℕ) = (j : ℕ) + 1
    · rw [rectLowerBidiag_apply_of_eq_add_one_lt α β βNext (by simpa using hsub) (by omega),
        Matrix.lowerBidiag_apply_of_eq_add_one α β hsub]
    · rw [rectLowerBidiag_apply_ne α β βNext ⟨by simpa using hij, by simpa using hsub⟩,
        Matrix.lowerBidiag_apply_ne α β ⟨hij, hsub⟩]

/-- Block decomposition of `rectLowerBidiag` reindexed by `finSumFinEquiv : Fin l ⊕ Fin 1 ≃
Fin (l + 1)`. -/
theorem rectLowerBidiag_submatrix_finSumFinEquiv :
    (rectLowerBidiag α β βNext).submatrix finSumFinEquiv id =
      Matrix.fromRows (Matrix.lowerBidiag α β)
        (Matrix.of fun (_ : Fin 1) (j : Fin l) ↦ if (j : ℕ) + 1 = l then βNext else 0) := by
  ext i j
  rcases i with i | i
  · change rectLowerBidiag α β βNext i.castSucc j = Matrix.lowerBidiag α β i j
    rw [← rectLowerBidiag_submatrix_castSucc α β βNext, Matrix.submatrix_apply, id_eq]
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    change rectLowerBidiag α β βNext (Fin.last l) j = if (j : ℕ) + 1 = l then βNext else 0
    split_ifs with hj
    · have hl : 0 < l := by omega
      have hjeq : j = ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ := Fin.ext (by dsimp; omega)
      subst hjeq; exact rectLowerBidiag_apply_last α β βNext hl
    · exact rectLowerBidiag_apply_last_of_ne α β βNext hj

/-- Block decomposition `rectLowerBidiag = (fromRows (lowerBidiag α β) ...).submatrix ...`. -/
theorem rectLowerBidiag_eq_fromRows :
    rectLowerBidiag α β βNext =
      (Matrix.fromRows (Matrix.lowerBidiag α β)
        (Matrix.of fun (_ : Fin 1) (j : Fin l) ↦ if (j : ℕ) + 1 = l then βNext else 0)).submatrix
        finSumFinEquiv.symm id := by
  rw [← rectLowerBidiag_submatrix_finSumFinEquiv]; ext i j; simp

end RectLowerBidiagZero

section RectLowerBidiagAlg

variable {R : Type*} [Semiring R]

/-- Top `l` coordinates of `rectLowerBidiag α β βNext *ᵥ ξ` equal `lowerBidiag α β *ᵥ ξ`. -/
theorem rectLowerBidiag_mulVec_castSucc {l : ℕ} (α : Fin l → R) (β : Fin (l - 1) → R)
    (βNext : R) (ξ : Fin l → R) (r : Fin l) :
    (rectLowerBidiag α β βNext *ᵥ ξ) r.castSucc = (Matrix.lowerBidiag α β *ᵥ ξ) r := by
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← rectLowerBidiag_submatrix_castSucc α β βNext, Matrix.submatrix_apply, id_eq]

/-- Bottom coordinate of `rectLowerBidiag α β βNext *ᵥ ξ` when `0 < l` equals
`βNext * ξ ⟨l - 1, _⟩`. -/
theorem rectLowerBidiag_mulVec_last {l : ℕ} (hl : 0 < l) (α : Fin l → R) (β : Fin (l - 1) → R)
    (βNext : R) (ξ : Fin l → R) :
    (rectLowerBidiag α β βNext *ᵥ ξ) (Fin.last l) =
      βNext * ξ ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩ := by
  let idx : Fin l := ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩
  rw [mulVec, dotProduct, Finset.sum_eq_single idx]
  · rw [rectLowerBidiag_apply_last α β βNext hl]
  · intro j _ hj
    rw [rectLowerBidiag_apply_last_of_ne α β βNext
      (fun h ↦ hj (Fin.ext (by dsimp [idx]; omega))), zero_mul]
  · intro h; exact absurd (Finset.mem_univ idx) h

end RectLowerBidiagAlg

/-! ### 3. Full `l`-step paper Golub–Kahan relations and projection -/

section PaperGolubKahan

/-- Full `l`-step paper Golub–Kahan bidiagonalization relations (coupled forward and adjoint
equations) for `A : Matrix (Fin m) (Fin n) ℝ` and right-hand side `b : Fin m → ℝ`. Includes
`(αNext = 0 ∨ vNext ⬝ᵥ vNext = 1)` so both regular steps and exact invariant-subspace breakdown
(`αNext = 0`) are covered uniformly. -/
def IsPaperGolubKahan {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Uplus : Matrix (Fin m) (Fin (l + 1)) ℝ) (V : Matrix (Fin n) (Fin l) ℝ)
    (α : Fin l → ℝ) (β₁ : ℝ) (β : Fin (l - 1) → ℝ)
    (βNext αNext : ℝ) (vNext : Fin n → ℝ) : Prop :=
  Uplusᵀ * Uplus = 1 ∧ Vᵀ * V = 1 ∧
  β₁ • Uplus.col 0 = b ∧
  (∀ h : 0 < l, α ⟨0, h⟩ • V.col ⟨0, h⟩ = Aᵀ *ᵥ Uplus.col 0) ∧
  Vᵀ *ᵥ vNext = 0 ∧ (αNext = 0 ∨ vNext ⬝ᵥ vNext = 1) ∧
  A * V = Uplus * rectLowerBidiag α β βNext ∧
  Aᵀ * Uplus = V * (rectLowerBidiag α β βNext)ᵀ +
    αNext • vecMulVec vNext (Pi.single (Fin.last l) 1)

/-- Definitional expansion of `IsPaperGolubKahan`. -/
theorem isPaperGolubKahan_def {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (Uplus : Matrix (Fin m) (Fin (l + 1)) ℝ) (V : Matrix (Fin n) (Fin l) ℝ)
    (α : Fin l → ℝ) (β₁ : ℝ) (β : Fin (l - 1) → ℝ)
    (βNext αNext : ℝ) (vNext : Fin n → ℝ) :
    IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext ↔
      Uplusᵀ * Uplus = 1 ∧ Vᵀ * V = 1 ∧
      β₁ • Uplus.col 0 = b ∧
      (∀ h : 0 < l, α ⟨0, h⟩ • V.col ⟨0, h⟩ = Aᵀ *ᵥ Uplus.col 0) ∧
      Vᵀ *ᵥ vNext = 0 ∧ (αNext = 0 ∨ vNext ⬝ᵥ vNext = 1) ∧
      A * V = Uplus * rectLowerBidiag α β βNext ∧
      Aᵀ * Uplus = V * (rectLowerBidiag α β βNext)ᵀ +
        αNext • vecMulVec vNext (Pi.single (Fin.last l) 1) := Iff.rfl

@[simp, grind =] theorem isPaperGolubKahan_iff {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {Uplus : Matrix (Fin m) (Fin (l + 1)) ℝ} {V : Matrix (Fin n) (Fin l) ℝ}
    {α : Fin l → ℝ} {β₁ : ℝ} {β : Fin (l - 1) → ℝ}
    {βNext αNext : ℝ} {vNext : Fin n → ℝ} :
    IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext ↔
      Uplusᵀ * Uplus = 1 ∧ Vᵀ * V = 1 ∧
      β₁ • Uplus.col 0 = b ∧
      (∀ h : 0 < l, α ⟨0, h⟩ • V.col ⟨0, h⟩ = Aᵀ *ᵥ Uplus.col 0) ∧
      Vᵀ *ᵥ vNext = 0 ∧ (αNext = 0 ∨ vNext ⬝ᵥ vNext = 1) ∧
      A * V = Uplus * rectLowerBidiag α β βNext ∧
      Aᵀ * Uplus = V * (rectLowerBidiag α β βNext)ᵀ +
        αNext • vecMulVec vNext (Pi.single (Fin.last l) 1) := Iff.rfl

namespace IsPaperGolubKahan

variable {m n l : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
  {Uplus : Matrix (Fin m) (Fin (l + 1)) ℝ} {V : Matrix (Fin n) (Fin l) ℝ}
  {α : Fin l → ℝ} {β₁ : ℝ} {β : Fin (l - 1) → ℝ}
  {βNext αNext : ℝ} {vNext : Fin n → ℝ}

/-- Left basis orthonormality `Uplusᵀ * Uplus = 1`. -/
theorem transpose_Uplus_mul_self (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) :
    Uplusᵀ * Uplus = 1 := h.1

/-- Right basis orthonormality `Vᵀ * V = 1`. -/
theorem transpose_V_mul_self (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) :
    Vᵀ * V = 1 := h.2.1

/-- Initial vector scaling `β₁ • Uplus.col 0 = b`. -/
theorem smul_col_zero (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) :
    β₁ • Uplus.col 0 = b := h.2.2.1

/-- First right-vector alignment `α ⟨0, hl⟩ • V.col ⟨0, hl⟩ = Aᵀ *ᵥ Uplus.col 0`. -/
theorem alpha_zero_smul_col_zero (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext)
    (hl : 0 < l) : α ⟨0, hl⟩ • V.col ⟨0, hl⟩ = Aᵀ *ᵥ Uplus.col 0 := h.2.2.2.1 hl

/-- Orthogonality of the continuation vector `vNext` to `V`. -/
theorem transpose_V_mulVec_vNext (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) :
    Vᵀ *ᵥ vNext = 0 := h.2.2.2.2.1

/-- Either breakdown occurs (`αNext = 0`) or `vNext` has unit Euclidean norm. -/
theorem alphaNext_eq_zero_or_dotProduct_vNext
    (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) :
    αNext = 0 ∨ vNext ⬝ᵥ vNext = 1 := h.2.2.2.2.2.1

/-- Forward recurrence `A * V = Uplus * rectLowerBidiag α β βNext`. -/
theorem mul_V_eq (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) :
    A * V = Uplus * rectLowerBidiag α β βNext := h.2.2.2.2.2.2.1

/-- Adjoint recurrence `Aᵀ * Uplus = V * B_lᵀ + αNext • vecMulVec vNext e_{l+1}`. -/
theorem transpose_A_mul_Uplus_eq (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) :
    Aᵀ * Uplus = V * (rectLowerBidiag α β βNext)ᵀ +
      αNext • vecMulVec vNext (Pi.single (Fin.last l) 1) := h.2.2.2.2.2.2.2

/-- Leading `l` columns `U = Uplus.submatrix id Fin.castSucc` are orthonormal (`Uᵀ * U = 1`). -/
theorem transpose_U_mul_self (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) :
    (Uplus.submatrix id Fin.castSucc)ᵀ * (Uplus.submatrix id Fin.castSucc) = 1 := by
  ext r s
  have hEntry := Matrix.ext_iff.mpr h.transpose_Uplus_mul_self r.castSucc s.castSucc
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hEntry

/-- The final column `Uplus.col (Fin.last l)` is orthogonal to the leading `l` columns. -/
theorem transpose_U_mulVec_col_last (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) :
    (Uplus.submatrix id Fin.castSucc)ᵀ *ᵥ Uplus.col (Fin.last l) = 0 := by
  ext r
  have hne : r.castSucc ≠ Fin.last l := Fin.ne_of_lt r.castSucc_lt_last
  have hEntry := Matrix.ext_iff.mpr h.transpose_Uplus_mul_self r.castSucc (Fin.last l)
  simpa [mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, hne] using hEntry

/-- Projection of `IsPaperGolubKahan` onto `Matrix.IsGolubKahanBidiag` for the leading `l`
columns `U = Uplus.submatrix id Fin.castSucc` and continuation column
`uNext = Uplus.col (Fin.last l)`. -/
theorem isGolubKahanBidiag (h : IsPaperGolubKahan A b Uplus V α β₁ β βNext αNext vNext) :
    Matrix.IsGolubKahanBidiag A b (Uplus.submatrix id Fin.castSucc) V α β₁ β βNext
      (Uplus.col (Fin.last l)) := by
  rw [Matrix.isGolubKahanBidiag_iff]
  refine ⟨h.transpose_U_mul_self, h.transpose_V_mul_self, ?_, h.transpose_U_mulVec_col_last,
    ?_, ?_⟩
  · intro hl
    have hcol : (Uplus.submatrix id Fin.castSucc).col ⟨0, hl⟩ = Uplus.col 0 := by ext i; rfl
    rw [hcol, h.smul_col_zero]
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [dite_eq_right (by omega)]; ext i j; exact Fin.elim0 j
    · rw [dite_eq_left hl, h.mul_V_eq]; ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mul_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.col_apply]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← rectLowerBidiag_submatrix_castSucc α β βNext]
        simp only [Matrix.submatrix_apply, id_eq]
      · by_cases hj : j = ⟨l - 1, Nat.sub_one_lt_of_lt hl⟩
        · subst hj
          rw [rectLowerBidiag_apply_last α β βNext hl, Pi.single_eq_same, mul_one, mul_comm]
        · have hjne : (j : ℕ) + 1 ≠ l := fun e ↦ hj (Fin.ext (by dsimp; omega))
          rw [rectLowerBidiag_apply_last_of_ne α β βNext hjne, Pi.single_eq_of_ne hj,
            mul_zero, mul_zero]
  · ext i j
    have hAt := Matrix.ext_iff.mpr h.transpose_A_mul_Uplus_eq i j.castSucc
    have hlhs : (Aᵀ * Uplus.submatrix id Fin.castSucc) i j = (Aᵀ * Uplus) i j.castSucc := by
      simp [Matrix.mul_apply]
    have hne : j.castSucc ≠ Fin.last l := Fin.ne_of_lt j.castSucc_lt_last
    rw [hlhs, hAt, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.single_eq_of_ne hne, mul_zero, smul_zero, add_zero, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply,
      ← rectLowerBidiag_submatrix_castSucc α β βNext]
    simp only [Matrix.submatrix_apply, id_eq]

end IsPaperGolubKahan

end PaperGolubKahan

end Papers.arxiv_2502_05703

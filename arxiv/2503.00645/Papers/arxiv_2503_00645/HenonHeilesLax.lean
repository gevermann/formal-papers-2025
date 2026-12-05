module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jimmie Adriazola, Wei Zhu, Panayotis
   Kevrekidis, Alejandro Aceves, "Computer Assisted Discovery of Integrability via SILO: Sparse
   Identification of Lax Operators", arXiv:2503.00645 (v1), https://arxiv.org/abs/2503.00645v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00645.SILOObjective
public import PaperLib.Analysis.ODE.LaxPair
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Hénon–Heiles System, Transpose Symmetry, and 18-Parameter Block Ansatz

Formalization of Section 3 of Adriazola, Zhu, Kevrekidis, and Aceves (`arXiv:2503.00645v1`),
carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Hénon–Heiles Hamiltonian and conservation laws (`eq:HHHam`)**: `henonHeilesHamiltonian`,
   `IsHHSolution`, `hasDerivAt_henonHeilesHamiltonian`, and interval conservation
   `henonHeilesHamiltonian_eq_of_isHHSolutionOn`.
2. **Matrix Lax-pair symmetries (`Section 3`)**: transpose-negation symmetry
   `isLaxPairAt_transpose_neg` and block-diagonal composition `isLaxPairAt_fromBlocks`.
3. **Integrable Hénon–Heiles Lax pair (`B = A, ε = 1 / 3`)**: `hhQuadraticEntry`, `2×2` blocks
   `(hhBlockL₁, hhBlockP₁)` and `(hhBlockL₂, hhBlockP₂)` (with `(p_y ∓ p_x) / 2` diagonal
   normalization), `4×4` block Lax pair `(hhBlockL, hhBlockP)` and its transpose, determinant
   and trace identities, energy conservation `henonHeilesHamiltonian_eq_of_isLaxPairOn`,
   pointwise compatibility `hhBlock_pointwiseRelation`, and trajectory witnesses.
4. **18-parameter quadratic block ansatz (`main.tex:365-376, 390, 395-398`)**: `hhAnsatzL`,
   `hhAnsatzP`, `hhAnsatz_paramCount`, and embeddings `hhBlock₁EmbedL`, `hhBlock₁EmbedP`,
   `hhBlock₁TransposeEmbedL`, `hhBlock₁TransposeEmbedP` (with `hhBlock₁EmbedL_def`,
   `hhBlock₁EmbedL_apply`, `hhBlock₁EmbedP_def`, `hhBlock₁EmbedP_apply`,
   `hhBlock₁TransposeEmbedL_def`, `hhBlock₁TransposeEmbedL_apply`,
   `hhBlock₁TransposeEmbedP_def`, `hhBlock₁TransposeEmbedP_apply`), `ℓ⁰` sparsity `13` for
   `A ≠ 0` and `10` for `A = 0`, and `isLaxPairAt_hhBlock₁TransposeEmbed`.

## Source correspondence

- `main.tex`, Section 3 (lines 321–399).

## Formalization Notes

- In the Hénon–Heiles Lax pair (Section 3), the diagonal entries of `L₁` and `L₂` require the
  factor `1 / 2`, i.e., `(p_y ∓ p_x) / 2`, so that `L_i' = [L_i, P_i]` holds identically with the
  exact `P₁, P₂` matrices from Section 3.
-/

public section

namespace Papers.arxiv_2503_00645

open scoped Matrix

/-! ### Hénon–Heiles Hamiltonian and General Matrix Lax Symmetries -/

/-- Hénon–Heiles two-degree-of-freedom Hamiltonian
`H = (px^2 + py^2) / 2 + (A x^2 + B y^2) / 2 + x^2 y + ε y^3` (`eq:HHHam`). -/
noncomputable def henonHeilesHamiltonian (A B eps x y px py : ℝ) : ℝ :=
  (px ^ 2 + py ^ 2) / 2 + (A * x ^ 2 + B * y ^ 2) / 2 + x ^ 2 * y + eps * y ^ 3

/-- Function-level definitional equation for `henonHeilesHamiltonian`. -/
theorem henonHeilesHamiltonian_def :
    henonHeilesHamiltonian = fun A B eps x y px py ↦
      (px ^ 2 + py ^ 2) / 2 + (A * x ^ 2 + B * y ^ 2) / 2 + x ^ 2 * y + eps * y ^ 3 := by
  rfl

/-- Pointwise expansion of `henonHeilesHamiltonian`. -/
@[simp, grind =]
theorem henonHeilesHamiltonian_apply (A B eps x y px py : ℝ) :
    henonHeilesHamiltonian A B eps x y px py =
      (px ^ 2 + py ^ 2) / 2 + (A * x ^ 2 + B * y ^ 2) / 2 + x ^ 2 * y + eps * y ^ 3 := by
  rfl

/-- Hamilton's equations for the Hénon–Heiles system (`eq:HHHam`). -/
def IsHHSolution (A B eps : ℝ) (x y px py : ℝ → ℝ) (t : ℝ) : Prop :=
  HasDerivAt x (px t) t ∧ HasDerivAt y (py t) t ∧
    HasDerivAt px (-(A * x t + 2 * x t * y t)) t ∧
    HasDerivAt py (-(B * y t + x t ^ 2 + 3 * eps * y t ^ 2)) t

/-- Function-level definitional equation for `IsHHSolution`. -/
theorem isHHSolution_def :
    IsHHSolution = fun A B eps x y px py t ↦
      HasDerivAt x (px t) t ∧ HasDerivAt y (py t) t ∧
        HasDerivAt px (-(A * x t + 2 * x t * y t)) t ∧
        HasDerivAt py (-(B * y t + x t ^ 2 + 3 * eps * y t ^ 2)) t := by
  rfl

/-- Equivalence expanding `IsHHSolution` into derivative assertions. -/
@[simp, grind =]
theorem isHHSolution_iff {A B eps : ℝ} {x y px py : ℝ → ℝ} {t : ℝ} :
    IsHHSolution A B eps x y px py t ↔
      HasDerivAt x (px t) t ∧ HasDerivAt y (py t) t ∧
        HasDerivAt px (-(A * x t + 2 * x t * y t)) t ∧
        HasDerivAt py (-(B * y t + x t ^ 2 + 3 * eps * y t ^ 2)) t :=
  Iff.rfl

/-- Zero time derivative of the Hénon–Heiles Hamiltonian along solutions. -/
theorem hasDerivAt_henonHeilesHamiltonian {A B eps : ℝ} {x y px py : ℝ → ℝ} {t : ℝ}
    (hsol : IsHHSolution A B eps x y px py t) :
    HasDerivAt (fun s ↦ henonHeilesHamiltonian A B eps (x s) (y s) (px s) (py s)) 0 t := by
  rcases hsol with ⟨hx, hy, hpx, hpy⟩
  have h1 : HasDerivAt (fun s ↦ (px s ^ 2 + py s ^ 2) / 2)
      ((2 * px t ^ 1 * (-(A * x t + 2 * x t * y t)) +
        2 * py t ^ 1 * (-(B * y t + x t ^ 2 + 3 * eps * y t ^ 2))) / 2) t :=
    ((hpx.pow 2).add (hpy.pow 2)).div_const 2
  have h2 : HasDerivAt (fun s ↦ (A * x s ^ 2 + B * y s ^ 2) / 2)
      ((A * (2 * x t ^ 1 * px t) + B * (2 * y t ^ 1 * py t)) / 2) t :=
    (((hx.pow 2).const_mul A).add ((hy.pow 2).const_mul B)).div_const 2
  have h3 : HasDerivAt (fun s ↦ x s ^ 2 * y s)
      (2 * x t ^ 1 * px t * y t + x t ^ 2 * py t) t :=
    (hx.pow 2).mul hy
  have h4 : HasDerivAt (fun s ↦ eps * y s ^ 3)
      (eps * (3 * y t ^ 2 * py t)) t :=
    (hy.pow 3).const_mul eps
  refine (((h1.add h2).add h3).add h4).congr_deriv ?_
  ring

/-- Conservation of the Hénon–Heiles Hamiltonian along a convex time interval. -/
theorem henonHeilesHamiltonian_eq_of_isHHSolutionOn {A B eps : ℝ}
    {x y px py : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hsol : ∀ t ∈ s, IsHHSolution A B eps x y px py t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    henonHeilesHamiltonian A B eps (x t₁) (y t₁) (px t₁) (py t₁) =
      henonHeilesHamiltonian A B eps (x t₂) (y t₂) (px t₂) (py t₂) := by
  have hfd : ∀ t ∈ s,
      HasFDerivWithinAt
        (fun r ↦ henonHeilesHamiltonian A B eps (x r) (y r) (px r) (py r))
        (0 : ℝ →L[ℝ] ℝ) s t := fun t ht ↦ by
    simpa using (hasDerivAt_henonHeilesHamiltonian (hsol t ht)).hasFDerivAt.hasFDerivWithinAt
  have hle :
      ‖henonHeilesHamiltonian A B eps (x t₂) (y t₂) (px t₂) (py t₂) -
          henonHeilesHamiltonian A B eps (x t₁) (y t₁) (px t₁) (py t₁)‖ ≤
        0 * ‖t₂ - t₁‖ :=
    hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd (fun _ _ ↦ by simp) ht₁ ht₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm

/-- Transpose-negation symmetry of matrix Lax pairs: if `(L, P)` satisfies `L' = [L, P]` at
`t`, then `(Lᵀ, -Pᵀ)` also satisfies `(Lᵀ)' = [Lᵀ, -Pᵀ]` at `t` (`Section 3`). -/
theorem isLaxPairAt_transpose_neg {𝕜 𝕜' ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
    [NormedCommRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] {L P : 𝕜 → Matrix ι ι 𝕜'} {t : 𝕜}
    (hLP : Matrix.IsLaxPairAt L P t) :
    Matrix.IsLaxPairAt (fun s ↦ (L s)ᵀ) (fun s ↦ -(P s)ᵀ) t := by
  rw [Matrix.isLaxPairAt_iff] at hLP ⊢
  refine hLP.transpose.congr_deriv ?_
  ext i j
  simp only [Matrix.adCommutator_apply, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_apply, Matrix.neg_apply]
  ring

/-- Block-diagonal composition of matrix Lax pairs: if `(L₁, P₁)` and `(L₂, P₂)` satisfy the
Lax equation at `t`, so does `(fromBlocks L₁ 0 0 L₂, fromBlocks P₁ 0 0 P₂)`. -/
theorem isLaxPairAt_fromBlocks {𝕜 𝕜' ι₁ ι₂ : Type*} [NontriviallyNormedField 𝕜]
    [Fintype ι₁] [Fintype ι₂] [NormedCommRing 𝕜'] [NormedAlgebra 𝕜 𝕜']
    {L₁ P₁ : 𝕜 → Matrix ι₁ ι₁ 𝕜'} {L₂ P₂ : 𝕜 → Matrix ι₂ ι₂ 𝕜'} {t : 𝕜}
    (h₁ : Matrix.IsLaxPairAt L₁ P₁ t) (h₂ : Matrix.IsLaxPairAt L₂ P₂ t) :
    Matrix.IsLaxPairAt (fun s ↦ Matrix.fromBlocks (L₁ s) 0 0 (L₂ s))
      (fun s ↦ Matrix.fromBlocks (P₁ s) 0 0 (P₂ s)) t := by
  rw [Matrix.isLaxPairAt_iff, Matrix.hasEntryDerivAt_iff] at h₁ h₂ ⊢
  intro i j
  have hcomm : Matrix.adCommutator (Matrix.fromBlocks (L₁ t) 0 0 (L₂ t))
      (Matrix.fromBlocks (P₁ t) 0 0 (P₂ t)) =
      Matrix.fromBlocks (Matrix.adCommutator (L₁ t) (P₁ t)) 0 0
        (Matrix.adCommutator (L₂ t) (P₂ t)) := by
    ext a b
    simp only [Matrix.adCommutator_apply, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rcases a with a | a <;> rcases b with b | b <;> simp
  rw [hcomm]
  rcases i with i | i <;> rcases j with j | j
  · simpa only [Matrix.fromBlocks_apply₁₁] using h₁ i j
  · simpa only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply] using hasDerivAt_const t (0 : 𝕜')
  · simpa only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply] using hasDerivAt_const t (0 : 𝕜')
  · simpa only [Matrix.fromBlocks_apply₂₂] using h₂ i j

/-! ### Integrable Hénon–Heiles Block-Diagonal Lax Pair (`B = A, ε = 1/3`) -/

/-- Quadratic polynomial entry `(2 k^2 + k (3 A + 2 u) + 3 A u + 2 u^2) / 12` appearing in
the integrable Hénon–Heiles Lax blocks (`Section 3`). -/
noncomputable def hhQuadraticEntry (A k u : ℝ) : ℝ :=
  (2 * k ^ 2 + k * (3 * A + 2 * u) + 3 * A * u + 2 * u ^ 2) / 12

/-- Function-level definitional equation for `hhQuadraticEntry`. -/
theorem hhQuadraticEntry_def :
    hhQuadraticEntry = fun A k u ↦
      (2 * k ^ 2 + k * (3 * A + 2 * u) + 3 * A * u + 2 * u ^ 2) / 12 := by
  rfl

/-- Pointwise expansion of `hhQuadraticEntry`. -/
@[simp, grind =]
theorem hhQuadraticEntry_apply (A k u : ℝ) :
    hhQuadraticEntry A k u =
      (2 * k ^ 2 + k * (3 * A + 2 * u) + 3 * A * u + 2 * u ^ 2) / 12 := by
  rfl

/-- First `2×2` Lax block `L₁` for the integrable Hénon–Heiles case `B = A, ε = 1 / 3`
(`Section 3`, with the `(p_y - p_x) / 2` diagonal normalization). -/
noncomputable def hhBlockL₁ (A k x y px py : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(py - px) / 2, y - x - k; hhQuadraticEntry A k (y - x), (px - py) / 2]

/-- Function-level definitional equation for `hhBlockL₁`. -/
theorem hhBlockL₁_def :
    hhBlockL₁ = fun A k x y px py ↦
      !![(py - px) / 2, y - x - k; hhQuadraticEntry A k (y - x), (px - py) / 2] := by
  rfl

/-- `(0, 0)` entry of `hhBlockL₁`. -/
@[simp, grind =]
theorem hhBlockL₁_zero_zero (A k x y px py : ℝ) :
    hhBlockL₁ A k x y px py 0 0 = (py - px) / 2 := by rfl

/-- `(0, 1)` entry of `hhBlockL₁`. -/
@[simp, grind =]
theorem hhBlockL₁_zero_one (A k x y px py : ℝ) :
    hhBlockL₁ A k x y px py 0 1 = y - x - k := by rfl

/-- `(1, 0)` entry of `hhBlockL₁`. -/
@[simp, grind =]
theorem hhBlockL₁_one_zero (A k x y px py : ℝ) :
    hhBlockL₁ A k x y px py 1 0 = hhQuadraticEntry A k (y - x) := by rfl

/-- `(1, 1)` entry of `hhBlockL₁`. -/
@[simp, grind =]
theorem hhBlockL₁_one_one (A k x y px py : ℝ) :
    hhBlockL₁ A k x y px py 1 1 = (px - py) / 2 := by rfl

/-- Companion block `P₁` for `hhBlockL₁` (`Section 3`). -/
noncomputable def hhBlockP₁ (A k x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -(y - x) / 3 - (3 * A + 2 * k) / 12, 0]

/-- Function-level definitional equation for `hhBlockP₁`. -/
theorem hhBlockP₁_def :
    hhBlockP₁ = fun A k x y ↦ !![0, 1; -(y - x) / 3 - (3 * A + 2 * k) / 12, 0] := by rfl

/-- `(0, 0)` entry of `hhBlockP₁`. -/
@[simp, grind =]
theorem hhBlockP₁_zero_zero (A k x y : ℝ) : hhBlockP₁ A k x y 0 0 = 0 := by rfl

/-- `(0, 1)` entry of `hhBlockP₁`. -/
@[simp, grind =]
theorem hhBlockP₁_zero_one (A k x y : ℝ) : hhBlockP₁ A k x y 0 1 = 1 := by rfl

/-- `(1, 0)` entry of `hhBlockP₁`. -/
@[simp, grind =]
theorem hhBlockP₁_one_zero (A k x y : ℝ) :
    hhBlockP₁ A k x y 1 0 = -(y - x) / 3 - (3 * A + 2 * k) / 12 := by rfl

/-- `(1, 1)` entry of `hhBlockP₁`. -/
@[simp, grind =]
theorem hhBlockP₁_one_one (A k x y : ℝ) : hhBlockP₁ A k x y 1 1 = 0 := by rfl

/-- Second `2×2` Lax block `L₂` for the integrable Hénon–Heiles case `B = A, ε = 1 / 3`
(`Section 3`, with the `(p_y + p_x) / 2` diagonal normalization). -/
noncomputable def hhBlockL₂ (A k x y px py : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(py + px) / 2, y + x - k; hhQuadraticEntry A k (y + x), -(px + py) / 2]

/-- Function-level definitional equation for `hhBlockL₂`. -/
theorem hhBlockL₂_def :
    hhBlockL₂ = fun A k x y px py ↦
      !![(py + px) / 2, y + x - k; hhQuadraticEntry A k (y + x), -(px + py) / 2] := by rfl

/-- `(0, 0)` entry of `hhBlockL₂`. -/
@[simp, grind =]
theorem hhBlockL₂_zero_zero (A k x y px py : ℝ) :
    hhBlockL₂ A k x y px py 0 0 = (py + px) / 2 := by rfl

/-- `(0, 1)` entry of `hhBlockL₂`. -/
@[simp, grind =]
theorem hhBlockL₂_zero_one (A k x y px py : ℝ) :
    hhBlockL₂ A k x y px py 0 1 = y + x - k := by rfl

/-- `(1, 0)` entry of `hhBlockL₂`. -/
@[simp, grind =]
theorem hhBlockL₂_one_zero (A k x y px py : ℝ) :
    hhBlockL₂ A k x y px py 1 0 = hhQuadraticEntry A k (y + x) := by rfl

/-- `(1, 1)` entry of `hhBlockL₂`. -/
@[simp, grind =]
theorem hhBlockL₂_one_one (A k x y px py : ℝ) :
    hhBlockL₂ A k x y px py 1 1 = -(px + py) / 2 := by rfl

/-- Companion block `P₂` for `hhBlockL₂` (`Section 3`). -/
noncomputable def hhBlockP₂ (A k x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -(y + x) / 3 - (3 * A + 2 * k) / 12, 0]

/-- Function-level definitional equation for `hhBlockP₂`. -/
theorem hhBlockP₂_def :
    hhBlockP₂ = fun A k x y ↦ !![0, 1; -(y + x) / 3 - (3 * A + 2 * k) / 12, 0] := by
  rfl

/-- `(0, 0)` entry of `hhBlockP₂`. -/
@[simp, grind =]
theorem hhBlockP₂_zero_zero (A k x y : ℝ) : hhBlockP₂ A k x y 0 0 = 0 := by rfl

/-- `(0, 1)` entry of `hhBlockP₂`. -/
@[simp, grind =]
theorem hhBlockP₂_zero_one (A k x y : ℝ) : hhBlockP₂ A k x y 0 1 = 1 := by rfl

/-- `(1, 0)` entry of `hhBlockP₂`. -/
@[simp, grind =]
theorem hhBlockP₂_one_zero (A k x y : ℝ) :
    hhBlockP₂ A k x y 1 0 = -(y + x) / 3 - (3 * A + 2 * k) / 12 := by
  rfl

/-- `(1, 1)` entry of `hhBlockP₂`. -/
@[simp, grind =]
theorem hhBlockP₂_one_one (A k x y : ℝ) : hhBlockP₂ A k x y 1 1 = 0 := by rfl

/-- Full `4×4` block-diagonal Lax operator `L = diag(L₁, L₂)` for the integrable
Hénon–Heiles system (`Section 3`). -/
noncomputable def hhBlockL (A k x y px py : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (hhBlockL₁ A k x y px py) 0 0 (hhBlockL₂ A k x y px py)

/-- Function-level definitional equation for `hhBlockL`. -/
theorem hhBlockL_def :
    hhBlockL = fun A k x y px py ↦
      Matrix.fromBlocks (hhBlockL₁ A k x y px py) 0 0 (hhBlockL₂ A k x y px py) := by
  rfl

/-- Pointwise expansion of `hhBlockL`. -/
@[simp, grind =]
theorem hhBlockL_apply (A k x y px py : ℝ) :
    hhBlockL A k x y px py =
      Matrix.fromBlocks (hhBlockL₁ A k x y px py) 0 0 (hhBlockL₂ A k x y px py) := by
  rfl

/-- Full `4×4` block-diagonal companion operator `P = diag(P₁, P₂)` for the integrable
Hénon–Heiles system (`Section 3`). -/
noncomputable def hhBlockP (A k x y : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (hhBlockP₁ A k x y) 0 0 (hhBlockP₂ A k x y)

/-- Function-level definitional equation for `hhBlockP`. -/
theorem hhBlockP_def :
    hhBlockP = fun A k x y ↦
      Matrix.fromBlocks (hhBlockP₁ A k x y) 0 0 (hhBlockP₂ A k x y) := by
  rfl

/-- Pointwise expansion of `hhBlockP`. -/
@[simp, grind =]
theorem hhBlockP_apply (A k x y : ℝ) :
    hhBlockP A k x y =
      Matrix.fromBlocks (hhBlockP₁ A k x y) 0 0 (hhBlockP₂ A k x y) := by
  rfl

private theorem hasDerivAt_hhQuadraticEntry {A k : ℝ} {u : ℝ → ℝ} {u' t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ hhQuadraticEntry A k (u s))
      ((2 * k + 3 * A + 4 * u t) * u' / 12) t := by
  have hp : HasDerivAt
      (fun s ↦ 2 * k ^ 2 + k * (3 * A + 2 * u s) + 3 * A * u s + 2 * u s ^ 2)
      (0 + k * (0 + 2 * u') + 3 * A * u' + 2 * (2 * u t ^ 1 * u')) t :=
    ((((hasDerivAt_const t (2 * k ^ 2)).add
      (((hasDerivAt_const t (3 * A)).add (hu.const_mul 2)).const_mul k)).add
      (hu.const_mul (3 * A))).add ((hu.pow 2).const_mul 2))
  refine (hp.div_const 12).congr_deriv ?_
  ring

/-- First block `(hhBlockL₁, hhBlockP₁)` satisfies the Lax equation along any Hénon–Heiles
solution with `B = A` and `ε = 1 / 3` (`Section 3`). -/
theorem isLaxPairAt_hhBlock₁ (A k : ℝ) {x y px py : ℝ → ℝ} {t : ℝ}
    (hsol : IsHHSolution A A (1 / 3) x y px py t) :
    Matrix.IsLaxPairAt (fun s ↦ hhBlockL₁ A k (x s) (y s) (px s) (py s))
      (fun s ↦ hhBlockP₁ A k (x s) (y s)) t := by
  rcases hsol with ⟨hx, hy, hpx, hpy⟩
  rw [Matrix.isLaxPairAt_iff, hasEntryDerivAt_fin_two_iff]
  refine ⟨((hpy.sub hpx).div_const 2).congr_deriv ?_,
    ((hy.sub hx).sub_const k).congr_deriv ?_,
    (hasDerivAt_hhQuadraticEntry (hy.sub hx)).congr_deriv ?_,
    ((hpx.sub hpy).div_const 2).congr_deriv ?_⟩
  · rw [adCommutator_two_zero_zero, hhBlockL₁_zero_zero, hhBlockL₁_zero_one, hhBlockL₁_one_zero,
      hhBlockP₁_zero_zero, hhBlockP₁_zero_one, hhBlockP₁_one_zero, hhQuadraticEntry_apply]
    ring
  · rw [adCommutator_two_zero_one, hhBlockL₁_zero_zero, hhBlockL₁_zero_one, hhBlockL₁_one_one,
      hhBlockP₁_zero_zero, hhBlockP₁_zero_one, hhBlockP₁_one_one]
    ring
  · rw [adCommutator_two_one_zero, hhBlockL₁_zero_zero, hhBlockL₁_one_zero, hhBlockL₁_one_one,
      hhBlockP₁_zero_zero, hhBlockP₁_one_zero, hhBlockP₁_one_one]
    simp only [Pi.sub_apply]
    ring
  · rw [adCommutator_two_one_one, hhBlockL₁_zero_one, hhBlockL₁_one_zero, hhBlockL₁_one_one,
      hhBlockP₁_zero_one, hhBlockP₁_one_zero, hhBlockP₁_one_one, hhQuadraticEntry_apply]
    ring

/-- Second block `(hhBlockL₂, hhBlockP₂)` satisfies the Lax equation along any Hénon–Heiles
solution with `B = A` and `ε = 1 / 3` (`Section 3`). -/
theorem isLaxPairAt_hhBlock₂ (A k : ℝ) {x y px py : ℝ → ℝ} {t : ℝ}
    (hsol : IsHHSolution A A (1 / 3) x y px py t) :
    Matrix.IsLaxPairAt (fun s ↦ hhBlockL₂ A k (x s) (y s) (px s) (py s))
      (fun s ↦ hhBlockP₂ A k (x s) (y s)) t := by
  rcases hsol with ⟨hx, hy, hpx, hpy⟩
  rw [Matrix.isLaxPairAt_iff, hasEntryDerivAt_fin_two_iff]
  refine ⟨((hpy.add hpx).div_const 2).congr_deriv ?_,
    ((hy.add hx).sub_const k).congr_deriv ?_,
    (hasDerivAt_hhQuadraticEntry (hy.add hx)).congr_deriv ?_,
    ((hpx.add hpy).neg.div_const 2).congr_deriv ?_⟩
  · rw [adCommutator_two_zero_zero, hhBlockL₂_zero_zero, hhBlockL₂_zero_one, hhBlockL₂_one_zero,
      hhBlockP₂_zero_zero, hhBlockP₂_zero_one, hhBlockP₂_one_zero, hhQuadraticEntry_apply]
    ring
  · rw [adCommutator_two_zero_one, hhBlockL₂_zero_zero, hhBlockL₂_zero_one, hhBlockL₂_one_one,
      hhBlockP₂_zero_zero, hhBlockP₂_zero_one, hhBlockP₂_one_one]
    ring
  · rw [adCommutator_two_one_zero, hhBlockL₂_zero_zero, hhBlockL₂_one_zero, hhBlockL₂_one_one,
      hhBlockP₂_zero_zero, hhBlockP₂_one_zero, hhBlockP₂_one_one]
    simp only [Pi.add_apply]
    ring
  · rw [adCommutator_two_one_one, hhBlockL₂_zero_one, hhBlockL₂_one_zero, hhBlockL₂_one_one,
      hhBlockP₂_zero_one, hhBlockP₂_one_zero, hhBlockP₂_one_one, hhQuadraticEntry_apply]
    ring

/-- The negative block determinant sum `-(det L₁ + det L₂)` recovers the integrable
Hénon–Heiles Hamiltonian `H(A, A, 1/3)` up to the spectral-parameter constant
`(2 k^3 + 3 A k^2) / 6`. -/
theorem neg_det_hhBlock_sum (A k x y px py : ℝ) :
    -(hhBlockL₁ A k x y px py).det - (hhBlockL₂ A k x y px py).det =
      henonHeilesHamiltonian A A (1 / 3) x y px py - (2 * k ^ 3 + 3 * A * k ^ 2) / 6 := by
  simp only [Matrix.det_fin_two, hhBlockL₁_zero_zero, hhBlockL₁_zero_one, hhBlockL₁_one_zero,
    hhBlockL₁_one_one, hhBlockL₂_zero_zero, hhBlockL₂_zero_one, hhBlockL₂_one_zero,
    hhBlockL₂_one_one, hhQuadraticEntry_apply, henonHeilesHamiltonian_apply]
  ring

/-- The quadratic trace `tr(L^2)` of the `4×4` Hénon–Heiles Lax operator equals
`2 H(A, A, 1/3) - (2 k^3 + 3 A k^2) / 3`. -/
theorem trace_hhBlock_sq (A k x y px py : ℝ) :
    (hhBlockL A k x y px py ^ 2).trace =
      2 * henonHeilesHamiltonian A A (1 / 3) x y px py - (2 * k ^ 3 + 3 * A * k ^ 2) / 3 := by
  simp only [hhBlockL_apply, sq, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Fin.sum_univ_two,
    hhBlockL₁_zero_zero, hhBlockL₁_zero_one, hhBlockL₁_one_zero, hhBlockL₁_one_one,
    hhBlockL₂_zero_zero, hhBlockL₂_zero_one, hhBlockL₂_one_zero, hhBlockL₂_one_one,
    hhQuadraticEntry_apply, henonHeilesHamiltonian_apply]
  ring

/-- Full `4×4` block-diagonal Lax pair `(hhBlockL, hhBlockP)` for the integrable
Hénon–Heiles system with `B = A` and `ε = 1 / 3` (`Section 3`). -/
theorem isLaxPairAt_hhBlock (A k : ℝ) {x y px py : ℝ → ℝ} {t : ℝ}
    (hsol : IsHHSolution A A (1 / 3) x y px py t) :
    Matrix.IsLaxPairAt (fun s ↦ hhBlockL A k (x s) (y s) (px s) (py s))
      (fun s ↦ hhBlockP A k (x s) (y s)) t :=
  isLaxPairAt_fromBlocks (isLaxPairAt_hhBlock₁ A k hsol) (isLaxPairAt_hhBlock₂ A k hsol)

/-- Energy conservation for `henonHeilesHamiltonian A A (1 / 3)` deduced from `trace_hhBlock_sq`
and `Matrix.trace_pow_eq_of_isLaxPairOn`. -/
theorem henonHeilesHamiltonian_eq_of_isLaxPairOn (A : ℝ) {x y px py : ℝ → ℝ}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hsol : ∀ t ∈ s, IsHHSolution A A (1 / 3) x y px py t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    henonHeilesHamiltonian A A (1 / 3) (x t₁) (y t₁) (px t₁) (py t₁) =
      henonHeilesHamiltonian A A (1 / 3) (x t₂) (y t₂) (px t₂) (py t₂) := by
  have hLP : ∀ t ∈ s,
      Matrix.IsLaxPairAt (fun r ↦ hhBlockL A 0 (x r) (y r) (px r) (py r))
        (fun r ↦ hhBlockP A 0 (x r) (y r)) t :=
    fun t ht ↦ isLaxPairAt_hhBlock A 0 (hsol t ht)
  have htr := Matrix.trace_pow_eq_of_isLaxPairOn hs hLP 2 ht₁ ht₂
  rw [trace_hhBlock_sq, trace_hhBlock_sq] at htr
  linarith

/-- Transposed `4×4` Hénon–Heiles Lax pair `((hhBlockL)ᵀ, -(hhBlockP)ᵀ)` discovered via
SILO (`Section 3`). -/
theorem isLaxPairAt_hhBlock_transpose (A k : ℝ) {x y px py : ℝ → ℝ} {t : ℝ}
    (hsol : IsHHSolution A A (1 / 3) x y px py t) :
    Matrix.IsLaxPairAt (fun s ↦ (hhBlockL A k (x s) (y s) (px s) (py s))ᵀ)
      (fun s ↦ -(hhBlockP A k (x s) (y s))ᵀ) t :=
  isLaxPairAt_transpose_neg (isLaxPairAt_hhBlock A k hsol)

/-- Non-vacuity witness: `(x, y, px, py) = (0, -A, 0, 0)` is an equilibrium solution of the
integrable Hénon–Heiles system `B = A, ε = 1 / 3`. -/
theorem isHHSolution_equilibrium_neg_A (A t : ℝ) :
    IsHHSolution A A (1 / 3) (fun _ ↦ 0) (fun _ ↦ -A) (fun _ ↦ 0) (fun _ ↦ 0) t := by
  refine ⟨hasDerivAt_const t (0 : ℝ), hasDerivAt_const t (-A), ?_, ?_⟩
  · simpa [mul_zero, add_zero, neg_zero] using hasDerivAt_const t (0 : ℝ)
  · convert hasDerivAt_const t (0 : ℝ) using 2
    ring

/-- Non-vacuity witness for `isLaxPairAt_hhBlock` at the equilibrium `(0, -A, 0, 0)`. -/
theorem isLaxPairAt_hhBlock_equilibrium_neg_A (A k t : ℝ) :
    Matrix.IsLaxPairAt (fun _ ↦ hhBlockL A k 0 (-A) 0 0)
      (fun _ ↦ hhBlockP A k 0 (-A)) t :=
  isLaxPairAt_hhBlock A k (isHHSolution_equilibrium_neg_A A t)

/-- Non-vacuity witness: for `A = B = 0, ε = 1/3`, the non-stationary rational trajectory
`(x(t), y(t), px(t), py(t)) = (0, -6/(t+2)^2, 0, 12/(t+2)^3)` solves `IsHHSolution` for
every `t` with `t + 2 ≠ 0` (note `py(0) = 3/2 ≠ 0`). -/
theorem isHHSolution_nonEq_rational {t : ℝ} (ht : t + 2 ≠ 0) :
    IsHHSolution 0 0 (1 / 3) (fun _ ↦ 0) (fun s ↦ -6 / (s + 2) ^ 2)
      (fun _ ↦ 0) (fun s ↦ 12 / (s + 2) ^ 3) t := by
  have ht2 : (t + 2) ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have ht3 : (t + 2) ^ 3 ≠ 0 := pow_ne_zero 3 ht
  have hbase : HasDerivAt (fun s : ℝ ↦ s + 2) 1 t := (hasDerivAt_id t).add_const 2
  refine ⟨hasDerivAt_const t (0 : ℝ), ?_, ?_, ?_⟩
  · have hinv : HasDerivAt (fun s : ℝ ↦ ((s + 2) ^ 2)⁻¹)
        (-(2 * (t + 2) ^ 1 * 1) / ((t + 2) ^ 2) ^ 2) t :=
      (hbase.pow 2).inv ht2
    have hmul : HasDerivAt (fun s : ℝ ↦ -6 / (s + 2) ^ 2)
        (-6 * (-(2 * (t + 2) ^ 1 * 1) / ((t + 2) ^ 2) ^ 2)) t := by
      simpa only [div_eq_mul_inv] using hinv.const_mul (-6 : ℝ)
    refine hmul.congr_deriv ?_
    field_simp [ht]
    ring
  · simpa [mul_zero, add_zero, neg_zero] using hasDerivAt_const t (0 : ℝ)
  · have hinv : HasDerivAt (fun s : ℝ ↦ ((s + 2) ^ 3)⁻¹)
        (-(3 * (t + 2) ^ 2 * 1) / ((t + 2) ^ 3) ^ 2) t :=
      (hbase.pow 3).inv ht3
    have hmul : HasDerivAt (fun s : ℝ ↦ 12 / (s + 2) ^ 3)
        (12 * (-(3 * (t + 2) ^ 2 * 1) / ((t + 2) ^ 3) ^ 2)) t := by
      simpa only [div_eq_mul_inv] using hinv.const_mul (12 : ℝ)
    refine hmul.congr_deriv ?_
    field_simp [ht]
    ring

/-- Non-stationary rational witness for `isLaxPairAt_hhBlock` and its transpose
`isLaxPairAt_hhBlock_transpose` (`A = B = 0, ε = 1/3`, `t + 2 ≠ 0`). -/
theorem isLaxPairAt_hhBlock_nonEq_rational (k : ℝ) {t : ℝ} (ht : t + 2 ≠ 0) :
    Matrix.IsLaxPairAt
        (fun s ↦ hhBlockL 0 k 0 (-6 / (s + 2) ^ 2) 0 (12 / (s + 2) ^ 3))
        (fun s ↦ hhBlockP 0 k 0 (-6 / (s + 2) ^ 2)) t ∧
      Matrix.IsLaxPairAt
        (fun s ↦ (hhBlockL 0 k 0 (-6 / (s + 2) ^ 2) 0 (12 / (s + 2) ^ 3))ᵀ)
        (fun s ↦ -(hhBlockP 0 k 0 (-6 / (s + 2) ^ 2))ᵀ) t :=
  ⟨isLaxPairAt_hhBlock 0 k (isHHSolution_nonEq_rational ht),
    isLaxPairAt_hhBlock_transpose 0 k (isHHSolution_nonEq_rational ht)⟩

/-- Pointwise phase-space identity `{hhBlockL, H(A, A, 1/3)} - [hhBlockL, hhBlockP] = 0` on
all of `ℝ^4` (`main.tex:381-387`). -/
theorem hhBlock_pointwiseRelation (A k x y px py : ℝ) :
    let dLdx : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks
        !![0, (-1 : ℝ); -(2 * k + 3 * A + 4 * (y - x)) / 12, 0] 0 0
        !![0, (1 : ℝ); (2 * k + 3 * A + 4 * (y + x)) / 12, 0]
    let dLdy : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks
        !![0, (1 : ℝ); (2 * k + 3 * A + 4 * (y - x)) / 12, 0] 0 0
        !![0, (1 : ℝ); (2 * k + 3 * A + 4 * (y + x)) / 12, 0]
    let dLdpx : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks
        !![(-1 / 2 : ℝ), 0; 0, 1 / 2] 0 0 !![(1 / 2 : ℝ), 0; 0, -1 / 2]
    let dLdpy : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks
        !![(1 / 2 : ℝ), 0; 0, -1 / 2] 0 0 !![(1 / 2 : ℝ), 0; 0, -1 / 2]
    matrixPoissonBracket2D dLdx dLdy dLdpx dLdpy
        (A * x + 2 * x * y) (A * y + x ^ 2 + y ^ 2) px py -
      Matrix.adCommutator (hhBlockL A k x y px py) (hhBlockP A k x y) = 0 := by
  intro dLdx dLdy dLdpx dLdpy
  ext i j
  simp only [Matrix.sub_apply, Matrix.zero_apply, matrixPoissonBracket2D_apply,
    Matrix.adCommutator_apply, hhBlockL_apply, hhBlockP_apply,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [dLdx, dLdy, dLdpx, dLdpy, Matrix.mul_apply, Fin.sum_univ_two,
      hhBlockL₁_zero_zero, hhBlockL₁_zero_one, hhBlockL₁_one_zero, hhBlockL₁_one_one,
      hhBlockP₁_zero_zero, hhBlockP₁_zero_one, hhBlockP₁_one_zero, hhBlockP₁_one_one,
      hhBlockL₂_zero_zero, hhBlockL₂_zero_one, hhBlockL₂_one_zero, hhBlockL₂_one_one,
      hhBlockP₂_zero_zero, hhBlockP₂_zero_one, hhBlockP₂_one_zero, hhBlockP₂_one_one,
      hhQuadraticEntry_apply] <;> ring

/-! ### 18-Parameter Quadratic Block Ansatz for Hénon–Heiles -/

/-- 12-parameter quadratic traceless `2×2` block ansatz `L̃` for the Hénon–Heiles system
(`main.tex:365-369`). -/
def hhAnsatzL (ξ : Fin 12 → ℝ) (x y px py : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ξ 0 * px + ξ 1 * py,
     ξ 7 * x + ξ 8 * y + ξ 9 * x * y + ξ 10 * x ^ 2 + ξ 11 * y ^ 2;
     ξ 2 * x + ξ 3 * y + ξ 4 * x * y + ξ 5 * x ^ 2 + ξ 6 * y ^ 2,
     -ξ 0 * px - ξ 1 * py]

/-- Function-level definitional equation for `hhAnsatzL`. -/
theorem hhAnsatzL_def :
    hhAnsatzL = fun ξ x y px py ↦
      !![ξ 0 * px + ξ 1 * py,
         ξ 7 * x + ξ 8 * y + ξ 9 * x * y + ξ 10 * x ^ 2 + ξ 11 * y ^ 2;
         ξ 2 * x + ξ 3 * y + ξ 4 * x * y + ξ 5 * x ^ 2 + ξ 6 * y ^ 2,
         -ξ 0 * px - ξ 1 * py] := by
  rfl

/-- `(0, 0)` entry of `hhAnsatzL`. -/
@[simp, grind =]
theorem hhAnsatzL_zero_zero (ξ : Fin 12 → ℝ) (x y px py : ℝ) :
    hhAnsatzL ξ x y px py 0 0 = ξ 0 * px + ξ 1 * py := by
  rfl

/-- `(0, 1)` entry of `hhAnsatzL`. -/
@[simp, grind =]
theorem hhAnsatzL_zero_one (ξ : Fin 12 → ℝ) (x y px py : ℝ) :
    hhAnsatzL ξ x y px py 0 1 =
      ξ 7 * x + ξ 8 * y + ξ 9 * x * y + ξ 10 * x ^ 2 + ξ 11 * y ^ 2 := by
  rfl

/-- `(1, 0)` entry of `hhAnsatzL`. -/
@[simp, grind =]
theorem hhAnsatzL_one_zero (ξ : Fin 12 → ℝ) (x y px py : ℝ) :
    hhAnsatzL ξ x y px py 1 0 =
      ξ 2 * x + ξ 3 * y + ξ 4 * x * y + ξ 5 * x ^ 2 + ξ 6 * y ^ 2 := by
  rfl

/-- `(1, 1)` entry of `hhAnsatzL`. -/
@[simp, grind =]
theorem hhAnsatzL_one_one (ξ : Fin 12 → ℝ) (x y px py : ℝ) :
    hhAnsatzL ξ x y px py 1 1 = -ξ 0 * px - ξ 1 * py := by
  rfl

/-- 6-parameter linear off-diagonal companion block ansatz `P̃` for the Hénon–Heiles system
(`main.tex:372-376`). -/
def hhAnsatzP (ζ : Fin 6 → ℝ) (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, ζ 3 + ζ 4 * x + ζ 5 * y; ζ 0 + ζ 1 * x + ζ 2 * y, 0]

/-- Function-level definitional equation for `hhAnsatzP`. -/
theorem hhAnsatzP_def :
    hhAnsatzP = fun ζ x y ↦
      !![0, ζ 3 + ζ 4 * x + ζ 5 * y; ζ 0 + ζ 1 * x + ζ 2 * y, 0] := by
  rfl

/-- `(0, 0)` entry of `hhAnsatzP`. -/
@[simp, grind =]
theorem hhAnsatzP_zero_zero (ζ : Fin 6 → ℝ) (x y : ℝ) : hhAnsatzP ζ x y 0 0 = 0 := by rfl

/-- `(0, 1)` entry of `hhAnsatzP`. -/
@[simp, grind =]
theorem hhAnsatzP_zero_one (ζ : Fin 6 → ℝ) (x y : ℝ) :
    hhAnsatzP ζ x y 0 1 = ζ 3 + ζ 4 * x + ζ 5 * y := by
  rfl

/-- `(1, 0)` entry of `hhAnsatzP`. -/
@[simp, grind =]
theorem hhAnsatzP_one_zero (ζ : Fin 6 → ℝ) (x y : ℝ) :
    hhAnsatzP ζ x y 1 0 = ζ 0 + ζ 1 * x + ζ 2 * y := by
  rfl

/-- `(1, 1)` entry of `hhAnsatzP`. -/
@[simp, grind =]
theorem hhAnsatzP_one_one (ζ : Fin 6 → ℝ) (x y : ℝ) : hhAnsatzP ζ x y 1 1 = 0 := by rfl

/-- Total parameter dimension `12 + 6 = 18` of the Hénon–Heiles block ansatz (`main.tex:378`). -/
theorem hhAnsatz_paramCount : Fintype.card (Fin 12) + Fintype.card (Fin 6) = 18 := by
  norm_num

/-- Embedding of `hhBlockL₁ A 0` into the 12-parameter `hhAnsatzL` parameter vector. -/
noncomputable def hhBlock₁EmbedL (A : ℝ) : Fin 12 → ℝ :=
  ![-1 / 2, 1 / 2, -A / 4, A / 4, -1 / 3, 1 / 6, 1 / 6, -1, 1, 0, 0, 0]

/-- Function-level definitional equation for `hhBlock₁EmbedL`. -/
theorem hhBlock₁EmbedL_def :
    hhBlock₁EmbedL = fun A ↦
      ![-1 / 2, 1 / 2, -A / 4, A / 4, -1 / 3, 1 / 6, 1 / 6, -1, 1, 0, 0, 0] := by
  rfl

/-- Pointwise evaluation of `hhBlock₁EmbedL`. -/
theorem hhBlock₁EmbedL_apply (A : ℝ) (i : Fin 12) :
    hhBlock₁EmbedL A i =
      ![-1 / 2, 1 / 2, -A / 4, A / 4, -1 / 3, 1 / 6, 1 / 6, -1, 1, 0, 0, 0] i := by
  rfl

/-- Embedding of `hhBlockP₁ A 0` into the 6-parameter `hhAnsatzP` parameter vector. -/
noncomputable def hhBlock₁EmbedP (A : ℝ) : Fin 6 → ℝ :=
  ![-A / 4, 1 / 3, -1 / 3, 1, 0, 0]

/-- Function-level definitional equation for `hhBlock₁EmbedP`. -/
theorem hhBlock₁EmbedP_def :
    hhBlock₁EmbedP = fun A ↦ ![-A / 4, 1 / 3, -1 / 3, 1, 0, 0] := by
  rfl

/-- Pointwise evaluation of `hhBlock₁EmbedP`. -/
theorem hhBlock₁EmbedP_apply (A : ℝ) (i : Fin 6) :
    hhBlock₁EmbedP A i = ![-A / 4, 1 / 3, -1 / 3, 1, 0, 0] i := by
  rfl

/-- `hhAnsatzL` evaluated at `hhBlock₁EmbedL A` recovers `hhBlockL₁ A 0`. -/
theorem hhAnsatzL_hhBlock₁Embed (A x y px py : ℝ) :
    hhAnsatzL (hhBlock₁EmbedL A) x y px py = hhBlockL₁ A 0 x y px py := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hhBlock₁EmbedL_apply, hhQuadraticEntry_apply] <;> ring

/-- `hhAnsatzP` evaluated at `hhBlock₁EmbedP A` recovers `hhBlockP₁ A 0`. -/
theorem hhAnsatzP_hhBlock₁Embed (A x y : ℝ) :
    hhAnsatzP (hhBlock₁EmbedP A) x y = hhBlockP₁ A 0 x y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hhBlock₁EmbedP_apply]; ring

private theorem sum_fin_twelve_hh (f : Fin 12 → ℕ) :
    (∑ i : Fin 12, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp [Fin.sum_univ_succ]
  ring

private theorem sum_fin_six_hh (f : Fin 6 → ℕ) :
    (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]
  ring

/-- When `A ≠ 0`, the embedded Hénon–Heiles block `(hhBlock₁EmbedL A, hhBlock₁EmbedP A)` has
exactly `13` nonzero parameters out of `18` (`main.tex:390`). -/
theorem siloL0Norm_hhBlock₁Embed_ne_zero {A : ℝ} (hA : A ≠ 0) :
    siloL0Norm (Fin.append (hhBlock₁EmbedL A) (hhBlock₁EmbedP A)) = 13 := by
  rw [siloL0Norm_append, siloL0Norm_eq_sum, siloL0Norm_eq_sum,
    sum_fin_twelve_hh, sum_fin_six_hh]
  have hA4 : -A / 4 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hA) (by norm_num)
  have hA4p : A / 4 ≠ 0 := div_ne_zero hA (by norm_num)
  simp [hhBlock₁EmbedL_apply, hhBlock₁EmbedP_apply, hA4, hA4p]

/-- When `A = 0`, the embedded Hénon–Heiles block `(hhBlock₁EmbedL 0, hhBlock₁EmbedP 0)` has
exactly `10` nonzero parameters out of `18`. -/
theorem siloL0Norm_hhBlock₁Embed_zero :
    siloL0Norm (Fin.append (hhBlock₁EmbedL 0) (hhBlock₁EmbedP 0)) = 10 := by
  rw [siloL0Norm_append, siloL0Norm_eq_sum, siloL0Norm_eq_sum,
    sum_fin_twelve_hh, sum_fin_six_hh]
  simp [hhBlock₁EmbedL_apply, hhBlock₁EmbedP_apply]

/-- Embedding of the transposed block `(hhBlockL₁ A 0)ᵀ` into `hhAnsatzL`
(`main.tex:395-398`). -/
noncomputable def hhBlock₁TransposeEmbedL (A : ℝ) : Fin 12 → ℝ :=
  ![-1 / 2, 1 / 2, -1, 1, 0, 0, 0, -A / 4, A / 4, -1 / 3, 1 / 6, 1 / 6]

/-- Function-level definitional equation for `hhBlock₁TransposeEmbedL`. -/
theorem hhBlock₁TransposeEmbedL_def :
    hhBlock₁TransposeEmbedL = fun A ↦
      ![-1 / 2, 1 / 2, -1, 1, 0, 0, 0, -A / 4, A / 4, -1 / 3, 1 / 6, 1 / 6] := by
  rfl

/-- Pointwise evaluation of `hhBlock₁TransposeEmbedL`. -/
theorem hhBlock₁TransposeEmbedL_apply (A : ℝ) (i : Fin 12) :
    hhBlock₁TransposeEmbedL A i =
      ![-1 / 2, 1 / 2, -1, 1, 0, 0, 0, -A / 4, A / 4, -1 / 3, 1 / 6, 1 / 6] i := by
  rfl

/-- Embedding of the negated transposed block `-(hhBlockP₁ A 0)ᵀ` into `hhAnsatzP`
(`main.tex:395-398`). -/
noncomputable def hhBlock₁TransposeEmbedP (A : ℝ) : Fin 6 → ℝ :=
  ![-1, 0, 0, A / 4, -1 / 3, 1 / 3]

/-- Function-level definitional equation for `hhBlock₁TransposeEmbedP`. -/
theorem hhBlock₁TransposeEmbedP_def :
    hhBlock₁TransposeEmbedP = fun A ↦ ![-1, 0, 0, A / 4, -1 / 3, 1 / 3] := by
  rfl

/-- Pointwise evaluation of `hhBlock₁TransposeEmbedP`. -/
theorem hhBlock₁TransposeEmbedP_apply (A : ℝ) (i : Fin 6) :
    hhBlock₁TransposeEmbedP A i = ![-1, 0, 0, A / 4, -1 / 3, 1 / 3] i := by
  rfl

/-- `hhAnsatzL` evaluated at `hhBlock₁TransposeEmbedL A` equals `(hhBlockL₁ A 0)ᵀ`
(`main.tex:395-398`). -/
theorem hhAnsatzL_hhBlock₁TransposeEmbed (A x y px py : ℝ) :
    hhAnsatzL (hhBlock₁TransposeEmbedL A) x y px py = (hhBlockL₁ A 0 x y px py)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hhBlock₁TransposeEmbedL_apply, hhQuadraticEntry_apply] <;> ring

/-- `hhAnsatzP` evaluated at `hhBlock₁TransposeEmbedP A` equals `-(hhBlockP₁ A 0)ᵀ`
(`main.tex:395-398`). -/
theorem hhAnsatzP_hhBlock₁TransposeEmbed (A x y : ℝ) :
    hhAnsatzP (hhBlock₁TransposeEmbedP A) x y = -(hhBlockP₁ A 0 x y)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hhBlock₁TransposeEmbedP_apply]; ring

/-- When `A ≠ 0`, the transposed Hénon–Heiles embedding uses `13` nonzero parameters out of
`18` (`main.tex:390, 395-398`). -/
theorem siloL0Norm_hhBlock₁TransposeEmbed_ne_zero {A : ℝ} (hA : A ≠ 0) :
    siloL0Norm (Fin.append (hhBlock₁TransposeEmbedL A) (hhBlock₁TransposeEmbedP A)) = 13 := by
  rw [siloL0Norm_append, siloL0Norm_eq_sum, siloL0Norm_eq_sum,
    sum_fin_twelve_hh, sum_fin_six_hh]
  have hA4 : -A / 4 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hA) (by norm_num)
  have hA4p : A / 4 ≠ 0 := div_ne_zero hA (by norm_num)
  simp [hhBlock₁TransposeEmbedL_apply, hhBlock₁TransposeEmbedP_apply, hA4, hA4p]

/-- When `A = 0`, the transposed Hénon–Heiles embedding uses `10` nonzero parameters out of
`18`. -/
theorem siloL0Norm_hhBlock₁TransposeEmbed_zero :
    siloL0Norm (Fin.append (hhBlock₁TransposeEmbedL 0) (hhBlock₁TransposeEmbedP 0)) = 10 := by
  rw [siloL0Norm_append, siloL0Norm_eq_sum, siloL0Norm_eq_sum,
    sum_fin_twelve_hh, sum_fin_six_hh]
  simp [hhBlock₁TransposeEmbedL_apply, hhBlock₁TransposeEmbedP_apply]

/-- The transposed Hénon–Heiles embedding satisfies `Matrix.IsLaxPairAt` along any integrable
Hénon–Heiles solution (`main.tex:395-398`). -/
theorem isLaxPairAt_hhBlock₁TransposeEmbed (A : ℝ) {x y px py : ℝ → ℝ} {t : ℝ}
    (hsol : IsHHSolution A A (1 / 3) x y px py t) :
    Matrix.IsLaxPairAt
      (fun s ↦ hhAnsatzL (hhBlock₁TransposeEmbedL A) (x s) (y s) (px s) (py s))
      (fun s ↦ hhAnsatzP (hhBlock₁TransposeEmbedP A) (x s) (y s)) t := by
  simp_rw [hhAnsatzL_hhBlock₁TransposeEmbed, hhAnsatzP_hhBlock₁TransposeEmbed]
  exact isLaxPairAt_transpose_neg (isLaxPairAt_hhBlock₁ A 0 hsol)

end Papers.arxiv_2503_00645

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Thuillier, "Meshing method to build a
   centrosymmetric matrix to solve partial differential equations on an irreducible domain
   including a planar symmetry", arXiv:2503.08227 (v1), https://arxiv.org/abs/2503.08227v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CentrosymmetricInverse
public import Papers.arxiv_2503_08227.PoissonBoxExample

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Appendix A Block Inversion, Complexity Reduction, and Section 3 Invertibility

This module formalizes Appendix A of T. Thuillier
(`arXiv:2503.08227v1`) and connects it end-to-end with the Section 3 `36 × 36` centrosymmetric
3D Poisson discretization matrix from `Papers.arxiv_2503_08227.PoissonBoxExample`.

## Main declarations

* `Papers.arxiv_2503_08227.centrosym_block_representation`,
  `Papers.arxiv_2503_08227.centrosym_inv_good_formula`,
  `Papers.arxiv_2503_08227.centrosym_inv_of_isCentrosymmetric`:
  Good's (1970) block decomposition `A = [B, CJ; JC, JBJ]` and explicit inverse
  `A⁻¹ = [D, EJ; JE, JDJ]` with `D = (1/2) ((B+C)⁻¹ + (B-C)⁻¹)` and
  `E = (1/2) ((B+C)⁻¹ - (B-C)⁻¹)`.
* `Papers.arxiv_2503_08227.centrosym_linear_system_decoupling`,
  `Papers.arxiv_2503_08227.centrosym_decoupled_solve_formula`,
  `Papers.arxiv_2503_08227.centrosym_storage_complexity_reduction`,
  `Papers.arxiv_2503_08227.centrosym_dense_cubic_complexity_reduction`:
  half-size linear-system decoupling `A X = b` into two `N × N` systems in `B + C` and `B - C`,
  explicit decoupled solution formula for `(goodBlockMatrix B C)⁻¹ *ᵥ b`, matrix-entry count
  reduction from `N'² = 4N²` down to `2N²`, and dense cubic inversion scaling from `(2N)³ = 8N³`
  down to `2N³`.
* `Papers.arxiv_2503_08227.poissonBoxCentrosymMatrix`,
  `Papers.arxiv_2503_08227.isUnit_poissonBoxCentrosymMatrix`,
  `Papers.arxiv_2503_08227.poissonBoxCentrosymMatrix_goodBlock_inv`,
  `Papers.arxiv_2503_08227.poissonBoxCentrosymMatrix_unique_solution_decoupled`:
  strict diagonal-dominance proof that the `36 × 36` Section 3 centrosymmetric Poisson matrix
  is invertible, its explicit `18 × 18` Good block inverse factorization, centrosymmetry of its
  inverse, and unique decoupled solvability of `A X = b` for arbitrary `(ρ, c, q, q')`.

## Source correspondence

* `elsarticle-num-names.tex`, Section 2, line 193, and Appendix A
  (`Properties of centrosymmetric matrices`, lines 260–291):
  Good's symmetric-pair block decomposition, inverse formula, half-size linear-system reduction,
  and storage/complexity halving `N'^2 = 4N^2` to `2N^2`.
* `elsarticle-num-names.tex`, Section 3 (lines 243–244): end-to-end inversion and linear-system
  decoupling of the `36 × 36` centrosymmetric 3D Poisson matrix (`N' = 36`, `N = 18`).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2503_08227

open scoped Matrix

/-! ### 1. Appendix A: Good's Block Representation, Inversion, Decoupling, and Scaling -/

section AppendixACentrosym

/-- **Appendix A Theorem (Good's block decomposition)**:
Any `2N × 2N` centrosymmetric matrix `A` decomposes as
`evenBlockMatrix B (C * J_N) (J_N * C) (J_N * B * J_N)` with `B = centrosymBlockB A`,
`C = centrosymBlockC A`, and `J_N * J_N = 1`. -/
theorem centrosym_block_representation {N : ℕ} {R : Type*} [Semiring R]
    {A : Matrix (Fin (2 * N)) (Fin (2 * N)) R} (hA : A.IsCentrosymmetric) :
    A = Matrix.goodBlockMatrix (centrosymBlockB A) (centrosymBlockC A) ∧
      Matrix.reversal N R * Matrix.reversal N R = 1 :=
  ⟨Matrix.goodBlockMatrix_toBlocks hA, PaperLib.Matrix.reversal_mul_self N R⟩

/-- **Appendix A Theorem (Good's centrosymmetric inverse formula for `(B, C)`)**:
Over any field `K` of characteristic `≠ 2`, if `B + C` and `B - C` are invertible `N × N` matrices,
then `A = goodBlockMatrix B C` is invertible and centrosymmetric, its inverse `A⁻¹` is
centrosymmetric, and `A⁻¹ = goodBlockMatrix D E` with `D = (1/2) ((B+C)⁻¹ + (B-C)⁻¹)` and
`E = (1/2) ((B+C)⁻¹ - (B-C)⁻¹)`. -/
theorem centrosym_inv_good_formula {N : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (B C : Matrix (Fin N) (Fin N) K) (hAdd : IsUnit (B + C)) (hSub : IsUnit (B - C)) :
    let A := Matrix.goodBlockMatrix B C
    IsUnit A ∧ A.IsCentrosymmetric ∧ A⁻¹.IsCentrosymmetric ∧
      A⁻¹ = Matrix.goodBlockMatrix ((1 / 2 : K) • ((B + C)⁻¹ + (B - C)⁻¹))
        ((1 / 2 : K) • ((B + C)⁻¹ - (B - C)⁻¹)) := by
  intro A
  have hA : A.IsCentrosymmetric := Matrix.isCentrosymmetric_goodBlockMatrix B C
  exact ⟨(Matrix.isUnit_goodBlockMatrix_iff B C).mpr ⟨hAdd, hSub⟩, hA,
    Matrix.isCentrosymmetric_inv hA, Matrix.inv_goodBlockMatrix_field h2 hAdd hSub⟩

/-- **Appendix A Theorem (Inversion of an arbitrary invertible `2N × 2N` centrosymmetric matrix)**:
Over any field `K` of characteristic `≠ 2`, for any invertible `2N × 2N` centrosymmetric matrix `A`,
the half-size matrices `B + C` and `B - C` (where `B = centrosymBlockB A`, `C = centrosymBlockC A`)
are both invertible, `A⁻¹` is centrosymmetric, and `A⁻¹` satisfies Good's block formula. -/
theorem centrosym_inv_of_isCentrosymmetric {N : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {A : Matrix (Fin (2 * N)) (Fin (2 * N)) K} (hA : A.IsCentrosymmetric)
    (hUnit : IsUnit A) :
    let B := centrosymBlockB A
    let C := centrosymBlockC A
    IsUnit (B + C) ∧ IsUnit (B - C) ∧ A⁻¹.IsCentrosymmetric ∧
      A⁻¹ = Matrix.goodBlockMatrix ((1 / 2 : K) • ((B + C)⁻¹ + (B - C)⁻¹))
        ((1 / 2 : K) • ((B + C)⁻¹ - (B - C)⁻¹)) := by
  intro B C
  have hEq : A = Matrix.goodBlockMatrix B C := Matrix.goodBlockMatrix_toBlocks hA
  have hGoodUnit : IsUnit (Matrix.goodBlockMatrix B C) := hEq ▸ hUnit
  obtain ⟨hAdd, hSub⟩ := (Matrix.isUnit_goodBlockMatrix_iff B C).mp hGoodUnit
  refine ⟨hAdd, hSub, Matrix.isCentrosymmetric_inv hA, ?_⟩
  rw [hEq]
  exact Matrix.inv_goodBlockMatrix_field h2 hAdd hSub

/-- **Appendix A / Section 2 Theorem (Half-size linear-system decoupling)**:
Over any field `K` of characteristic `≠ 2`, solving `goodBlockMatrix B C *ᵥ x = b` of size `2N`
is equivalent to solving the two independent `N × N` systems
`(B + C) *ᵥ (x₁ + x₂) = b₁ + b₂` and `(B - C) *ᵥ (x₁ - x₂) = b₁ - b₂`. -/
theorem centrosym_linear_system_decoupling {N : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (B C : Matrix (Fin N) (Fin N) K) (x b : Fin (2 * N) → K) :
    Matrix.goodBlockMatrix B C *ᵥ x = b ↔
      (B + C) *ᵥ (Matrix.evenVecTop x + Matrix.evenVecBotRev x) =
          Matrix.evenVecTop b + Matrix.evenVecBotRev b ∧
        (B - C) *ᵥ (Matrix.evenVecTop x - Matrix.evenVecBotRev x) =
          Matrix.evenVecTop b - Matrix.evenVecBotRev b :=
  @Matrix.goodBlockMatrix_mulVec_iff N K _ (invertibleOfNonzero h2) B C x b

/-- **Appendix A / Section 2 Explicit Decoupled Solution Formula**:
Over any field `K` of characteristic `≠ 2`, if `B + C` and `B - C` are invertible `N × N`
matrices, then the solution `x = (goodBlockMatrix B C)⁻¹ *ᵥ b` has symmetric-pair halves
`evenVecTop x = (1 / 2) • (y + z)` and `evenVecBotRev x = (1 / 2) • (y - z)`, where
`y = (B + C)⁻¹ *ᵥ (evenVecTop b + evenVecBotRev b)` and
`z = (B - C)⁻¹ *ᵥ (evenVecTop b - evenVecBotRev b)`. -/
theorem centrosym_decoupled_solve_formula {N : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {B C : Matrix (Fin N) (Fin N) K} (hAdd : IsUnit (B + C)) (hSub : IsUnit (B - C))
    (b : Fin (2 * N) → K) :
    Matrix.evenVecTop ((Matrix.goodBlockMatrix B C)⁻¹ *ᵥ b) =
        (1 / 2 : K) • ((B + C)⁻¹ *ᵥ (Matrix.evenVecTop b + Matrix.evenVecBotRev b) +
          (B - C)⁻¹ *ᵥ (Matrix.evenVecTop b - Matrix.evenVecBotRev b)) ∧
      Matrix.evenVecBotRev ((Matrix.goodBlockMatrix B C)⁻¹ *ᵥ b) =
        (1 / 2 : K) • ((B + C)⁻¹ *ᵥ (Matrix.evenVecTop b + Matrix.evenVecBotRev b) -
          (B - C)⁻¹ *ᵥ (Matrix.evenVecTop b - Matrix.evenVecBotRev b)) := by
  set x : Fin (2 * N) → K := (Matrix.goodBlockMatrix B C)⁻¹ *ᵥ b
  have hUnitA : IsUnit (Matrix.goodBlockMatrix B C) :=
    (Matrix.isUnit_goodBlockMatrix_iff B C).mpr ⟨hAdd, hSub⟩
  have hDetA : IsUnit (Matrix.goodBlockMatrix B C).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hUnitA
  have hAx : Matrix.goodBlockMatrix B C *ᵥ x = b := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDetA, Matrix.one_mulVec]
  obtain ⟨hsum, hdiff⟩ := (centrosym_linear_system_decoupling h2 B C x b).mp hAx
  have hDetAdd : IsUnit (B + C).det := (Matrix.isUnit_iff_isUnit_det _).mp hAdd
  have hDetSub : IsUnit (B - C).det := (Matrix.isUnit_iff_isUnit_det _).mp hSub
  have hxsum : Matrix.evenVecTop x + Matrix.evenVecBotRev x =
      (B + C)⁻¹ *ᵥ (Matrix.evenVecTop b + Matrix.evenVecBotRev b) := by
    calc Matrix.evenVecTop x + Matrix.evenVecBotRev x
        = (1 : Matrix (Fin N) (Fin N) K) *ᵥ (Matrix.evenVecTop x + Matrix.evenVecBotRev x) :=
          (Matrix.one_mulVec _).symm
      _ = ((B + C)⁻¹ * (B + C)) *ᵥ (Matrix.evenVecTop x + Matrix.evenVecBotRev x) := by
          rw [Matrix.nonsing_inv_mul _ hDetAdd]
      _ = (B + C)⁻¹ *ᵥ ((B + C) *ᵥ (Matrix.evenVecTop x + Matrix.evenVecBotRev x)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (B + C)⁻¹ *ᵥ (Matrix.evenVecTop b + Matrix.evenVecBotRev b) := by rw [hsum]
  have hxdiff : Matrix.evenVecTop x - Matrix.evenVecBotRev x =
      (B - C)⁻¹ *ᵥ (Matrix.evenVecTop b - Matrix.evenVecBotRev b) := by
    calc Matrix.evenVecTop x - Matrix.evenVecBotRev x
        = (1 : Matrix (Fin N) (Fin N) K) *ᵥ (Matrix.evenVecTop x - Matrix.evenVecBotRev x) :=
          (Matrix.one_mulVec _).symm
      _ = ((B - C)⁻¹ * (B - C)) *ᵥ (Matrix.evenVecTop x - Matrix.evenVecBotRev x) := by
          rw [Matrix.nonsing_inv_mul _ hDetSub]
      _ = (B - C)⁻¹ *ᵥ ((B - C) *ᵥ (Matrix.evenVecTop x - Matrix.evenVecBotRev x)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (B - C)⁻¹ *ᵥ (Matrix.evenVecTop b - Matrix.evenVecBotRev b) := by rw [hdiff]
  have htop : (Matrix.evenVecTop x + Matrix.evenVecBotRev x) +
      (Matrix.evenVecTop x - Matrix.evenVecBotRev x) = (2 : K) • Matrix.evenVecTop x := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hbot : (Matrix.evenVecTop x + Matrix.evenVecBotRev x) -
      (Matrix.evenVecTop x - Matrix.evenVecBotRev x) = (2 : K) • Matrix.evenVecBotRev x := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hhalf : (1 / 2 : K) * 2 = 1 := one_div_mul_cancel h2
  refine ⟨?_, ?_⟩
  · rw [← hxsum, ← hxdiff, htop, smul_smul, hhalf, one_smul]
  · rw [← hxsum, ← hxdiff, hbot, smul_smul, hhalf, one_smul]

/-- **Section 2 / Appendix A Scaling Theorem**:
Storing or inverting the pair of `N × N` decoupled blocks `(B + C, B - C)` (respectively `(D, E)`)
halves the matrix entry count from `(2N)² = 4N²` down to `2N²`. -/
theorem centrosym_storage_complexity_reduction (N : ℕ) :
    Fintype.card (Fin (2 * N) × Fin (2 * N)) = 4 * N ^ 2 ∧
      Fintype.card ((Fin N × Fin N) ⊕ (Fin N × Fin N)) = 2 * N ^ 2 ∧
      (2 * N) ^ 2 = 2 * (2 * N ^ 2) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  refine ⟨by ring, by ring, by ring⟩

/-- **Appendix A Dense Cubic Inversion Scaling Theorem**:
Inverting two half-size `N × N` dense blocks `(B + C, B - C)` costs `2 N³` operations rather
than `(2N)³ = 8 N³`, yielding a factor-of-4 reduction (`(2N)³ = 4 * (2 N³)` and
`2 N³ + 2 N³ ≤ (2N)³`) alongside `centrosym_storage_complexity_reduction`'s `4N²` to `2N²`
matrix-entry reduction. -/
theorem centrosym_dense_cubic_complexity_reduction (N : ℕ) :
    (2 * N) ^ 3 = 8 * N ^ 3 ∧
      2 * N ^ 3 + 2 * N ^ 3 ≤ (2 * N) ^ 3 ∧
      (2 * N) ^ 3 = 4 * (2 * N ^ 3) := by
  refine ⟨by ring, ?_, by ring⟩
  rw [show (2 * N) ^ 3 = 8 * N ^ 3 by ring]
  omega

end AppendixACentrosym

/-! ### 2. End-to-End Invertibility and Good Block Inverse of the 36 × 36 Poisson Box Matrix -/

section PoissonBoxInvertibility

/-- The `36 × 36` real finite-difference Poisson matrix from Section 3 under the centrosymmetric
node numbering `centrosymGridEquiv` (`N' = 36 = 2 * 18`). -/
@[expose] noncomputable def poissonBoxCentrosymMatrix : Matrix (Fin 36) (Fin 36) ℝ :=
  poissonBoxMatrix (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2) centrosymGridEquiv

/-- Definitional expansion of `poissonBoxCentrosymMatrix`. -/
theorem poissonBoxCentrosymMatrix_def :
    poissonBoxCentrosymMatrix =
      poissonBoxMatrix (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2) centrosymGridEquiv :=
  rfl

/-- Homogeneous injectivity of `poissonBoxCentrosymMatrix`: every vector `x : Fin 36 → ℝ` solving
`poissonBoxCentrosymMatrix *ᵥ x = 0` vanishes identically, proved via Dirichlet elimination and
strict diagonal dominance on the `8` non-Dirichlet nodes `(i < 2, j < 2, k ∈ {1, 2})`. -/
theorem poissonBoxCentrosymMatrix_mulVec_eq_zero (x : Fin 36 → ℝ)
    (hx : poissonBoxCentrosymMatrix *ᵥ x = 0) : x = 0 := by
  let f : GridIdx → ℝ := fun p ↦ x (centrosymGridEquiv p)
  have hf_eq : (fun s ↦ f (centrosymGridEquiv.symm s)) = x := by
    ext s
    simp [f]
  have hDir : ∀ p : GridIdx, isDirichletBox p = true → f p = 0 := fun p hp ↦ by
    have hrow := congrFun hx (centrosymGridEquiv p)
    rw [poissonBoxCentrosymMatrix_def, ← hf_eq,
      poissonBox_mulVec_dirichlet _ _ _ centrosymGridEquiv f hp] at hrow
    simpa [f] using hrow
  obtain ⟨p₀, -, hp₀_max⟩ :=
    Finset.univ.exists_max_image (fun p : GridIdx ↦ |f p|) Finset.univ_nonempty
  have hp₀_zero : f p₀ = 0 := by
    cases hp₀ : isDirichletBox p₀
    · have hrow := congrFun hx (centrosymGridEquiv p₀)
      rw [poissonBoxCentrosymMatrix_def, ← hf_eq,
        poissonBox_mulVec_nonDirichlet _ _ _ centrosymGridEquiv f hp₀] at hrow
      have hax : hxBox⁻¹ ^ 2 = (4 : ℝ) := hxBox_inv_sq
      have hay : hyBox⁻¹ ^ 2 = (9 : ℝ) := hyBox_inv_sq
      have haz : hzBox⁻¹ ^ 2 = (16 : ℝ) := hzBox_inv_sq
      simp only [hax, hay, haz, Pi.zero_apply] at hrow
      set x1 := if p₀.1.1 = 0 then f (1, p₀.2.1, p₀.2.2) else f (0, p₀.2.1, p₀.2.2)
      set x2 := if p₀.1.1 = 0 then f (1, p₀.2.1, p₀.2.2) else f (2, p₀.2.1, p₀.2.2)
      set y1 := if p₀.2.1.1 = 0 then f (p₀.1, 1, p₀.2.2) else f (p₀.1, 0, p₀.2.2)
      set y2 := if p₀.2.1.1 = 0 then f (p₀.1, 1, p₀.2.2) else f (p₀.1, 2, p₀.2.2)
      set z1 := if p₀.2.2.1 = 1 then f (p₀.1, p₀.2.1, 0) else f (p₀.1, p₀.2.1, 1)
      set z2 := if p₀.2.2.1 = 1 then f (p₀.1, p₀.2.1, 2) else f (p₀.1, p₀.2.1, 3)
      have hx1 : |x1| ≤ |f p₀| := by
        by_cases h : p₀.1.1 = 0 <;> simp only [x1, h, ↓reduceIte] <;>
          exact hp₀_max _ (Finset.mem_univ _)
      have hx2 : |x2| ≤ |f p₀| := by
        by_cases h : p₀.1.1 = 0 <;> simp only [x2, h, ↓reduceIte] <;>
          exact hp₀_max _ (Finset.mem_univ _)
      have hy1 : |y1| ≤ |f p₀| := by
        by_cases h : p₀.2.1.1 = 0 <;> simp only [y1, h, ↓reduceIte] <;>
          exact hp₀_max _ (Finset.mem_univ _)
      have hy2 : |y2| ≤ |f p₀| := by
        by_cases h : p₀.2.1.1 = 0 <;> simp only [y2, h, ↓reduceIte] <;>
          exact hp₀_max _ (Finset.mem_univ _)
      have hz_sum : |z1 + z2| ≤ |f p₀| := by
        by_cases hk1 : p₀.2.2.1 = 1
        · have hz1_zero : z1 = 0 := by
            simp only [z1, hk1, ↓reduceIte]
            exact hDir (p₀.1, p₀.2.1, 0) (isDirichletBox_z_zero p₀.1 p₀.2.1)
          rw [hz1_zero, zero_add]
          simp only [z2, hk1, ↓reduceIte]
          exact hp₀_max _ (Finset.mem_univ _)
        · have hz2_zero : z2 = 0 := by
            simp only [z2, hk1, ↓reduceIte]
            exact hDir (p₀.1, p₀.2.1, 3) (isDirichletBox_z_three p₀.1 p₀.2.1)
          rw [hz2_zero, add_zero]
          simp only [z1, hk1, ↓reduceIte]
          exact hp₀_max _ (Finset.mem_univ _)
      have h58 : 58 * f p₀ = 4 * (x1 + x2) + 9 * (y1 + y2) + 16 * (z1 + z2) := by
        linarith
      have h58_abs : 58 * |f p₀| ≤
          4 * (|x1| + |x2|) + 9 * (|y1| + |y2|) + 16 * |z1 + z2| := by
        calc 58 * |f p₀|
            = |(58 : ℝ)| * |f p₀| := by rw [show |(58 : ℝ)| = 58 by norm_num]
          _ = |58 * f p₀| := (abs_mul (58 : ℝ) (f p₀)).symm
          _ = |4 * (x1 + x2) + 9 * (y1 + y2) + 16 * (z1 + z2)| := by rw [h58]
          _ ≤ |4 * (x1 + x2) + 9 * (y1 + y2)| + |16 * (z1 + z2)| := abs_add_le _ _
          _ ≤ |4 * (x1 + x2)| + |9 * (y1 + y2)| + |16 * (z1 + z2)| := by
              gcongr
              exact abs_add_le _ _
          _ = 4 * |x1 + x2| + 9 * |y1 + y2| + 16 * |z1 + z2| := by
              rw [abs_mul, abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num,
                show |(9 : ℝ)| = 9 by norm_num, show |(16 : ℝ)| = 16 by norm_num]
          _ ≤ 4 * (|x1| + |x2|) + 9 * (|y1| + |y2|) + 16 * |z1 + z2| := by
              gcongr <;> exact abs_add_le _ _
      have habs0 : |f p₀| = 0 := by linarith [abs_nonneg (f p₀)]
      exact abs_eq_zero.mp habs0
    · exact hDir p₀ hp₀
  ext s
  have hle : |f (centrosymGridEquiv.symm s)| ≤ |f p₀| :=
    hp₀_max _ (Finset.mem_univ _)
  rw [hp₀_zero, abs_zero] at hle
  have hs0 : f (centrosymGridEquiv.symm s) = 0 := abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  simpa [f] using hs0

/-- **Section 3 + Appendix A Invertibility Theorem**:
The `36 × 36` centrosymmetric Poisson finite-difference matrix `poissonBoxCentrosymMatrix` is
invertible (`IsUnit poissonBoxCentrosymMatrix`). -/
theorem isUnit_poissonBoxCentrosymMatrix : IsUnit poissonBoxCentrosymMatrix := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hsub : poissonBoxCentrosymMatrix *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  exact sub_eq_zero.mp (poissonBoxCentrosymMatrix_mulVec_eq_zero (u - v) hsub)

/-- **End-to-End Good Block Inverse of the Section 3 `36 × 36` Matrix**:
Decomposing `poissonBoxCentrosymMatrix` (`36 = 2 * 18`) via `B = centrosymBlockB` and
`C = centrosymBlockC`, both `18 × 18` combinations `B + C` and `B - C` are invertible,
`poissonBoxCentrosymMatrix⁻¹` is centrosymmetric, and `poissonBoxCentrosymMatrix⁻¹` equals Good's
explicit `18 × 18` block formula. -/
theorem poissonBoxCentrosymMatrix_goodBlock_inv :
    let B := centrosymBlockB (N := 18) poissonBoxCentrosymMatrix
    let C := centrosymBlockC (N := 18) poissonBoxCentrosymMatrix
    poissonBoxCentrosymMatrix = Matrix.goodBlockMatrix (m := 18) B C ∧
      IsUnit (B + C) ∧
      IsUnit (B - C) ∧
      poissonBoxCentrosymMatrix⁻¹.IsCentrosymmetric ∧
      poissonBoxCentrosymMatrix⁻¹ =
        Matrix.goodBlockMatrix (m := 18) ((1 / 2 : ℝ) • ((B + C)⁻¹ + (B - C)⁻¹))
          ((1 / 2 : ℝ) • ((B + C)⁻¹ - (B - C)⁻¹)) := by
  have hCent : poissonBoxCentrosymMatrix.IsCentrosymmetric :=
    poissonBoxCentrosymMatrix_isCentrosymmetric (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2)
  have hRep := Matrix.goodBlockMatrix_toBlocks (m := 18) hCent
  have hInv := centrosym_inv_of_isCentrosymmetric (N := 18) (by norm_num : (2 : ℝ) ≠ 0) hCent
    isUnit_poissonBoxCentrosymMatrix
  exact ⟨hRep, hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2⟩

/-- **End-to-End Unique Decoupled Solvability of the Section 3 System**:
For arbitrary Poisson RHS `ρ`, Dirichlet boundary data `c`, and Neumann boundary fluxes `q, q'`,
`poissonBoxCentrosymMatrix *ᵥ x = poissonBoxRHS hxBox hyBox centrosymGridEquiv ρ c q q'` admits
a unique solution `x = poissonBoxCentrosymMatrix⁻¹ *ᵥ b`, which is equivalent to the two
decoupled `18 × 18` linear systems in `B + C` and `B - C`. -/
theorem poissonBoxCentrosymMatrix_unique_solution_decoupled (ρ c q q' : GridIdx → ℝ) :
    let A := poissonBoxCentrosymMatrix
    let B := centrosymBlockB (N := 18) A
    let C := centrosymBlockC (N := 18) A
    let b := poissonBoxRHS hxBox hyBox centrosymGridEquiv ρ c q q'
    (∃! x : Fin 36 → ℝ, A *ᵥ x = b) ∧
      (∀ x : Fin 36 → ℝ, A *ᵥ x = b ↔
        (B + C) *ᵥ (Matrix.evenVecTop (m := 18) x + Matrix.evenVecBotRev (m := 18) x) =
            Matrix.evenVecTop (m := 18) b + Matrix.evenVecBotRev (m := 18) b ∧
          (B - C) *ᵥ (Matrix.evenVecTop (m := 18) x - Matrix.evenVecBotRev (m := 18) x) =
            Matrix.evenVecTop (m := 18) b - Matrix.evenVecBotRev (m := 18) b) := by
  intro A B C b
  have hCent : A.IsCentrosymmetric :=
    poissonBoxCentrosymMatrix_isCentrosymmetric (hxBox⁻¹ ^ 2) (hyBox⁻¹ ^ 2) (hzBox⁻¹ ^ 2)
  have hRep : A = Matrix.goodBlockMatrix (m := 18) B C :=
    Matrix.goodBlockMatrix_toBlocks (m := 18) hCent
  have hUnitDet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp isUnit_poissonBoxCentrosymMatrix
  refine ⟨⟨A⁻¹ *ᵥ b, ?_, fun y hy ↦ ?_⟩, fun x ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hUnitDet, Matrix.one_mulVec]
  · calc y = (1 : Matrix (Fin 36) (Fin 36) ℝ) *ᵥ y := (Matrix.one_mulVec y).symm
      _ = (A⁻¹ * A) *ᵥ y := by rw [Matrix.nonsing_inv_mul A hUnitDet]
      _ = A⁻¹ *ᵥ (A *ᵥ y) := (Matrix.mulVec_mulVec y A⁻¹ A).symm
      _ = A⁻¹ *ᵥ b := by rw [hy]
  · conv_lhs => rw [hRep]
    exact centrosym_linear_system_decoupling (N := 18) (by norm_num : (2 : ℝ) ≠ 0) B C x b

end PoissonBoxInvertibility

end Papers.arxiv_2503_08227

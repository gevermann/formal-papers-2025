module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cláudia Mendes Araújo, Faustino A. Maciala,
   and Pedro Patrício, "On generalized inverses of matrices associated with certain graph
   classes", arXiv:2510.23529 (arXiv:2510.23529v1), https://arxiv.org/abs/2510.23529v1, DOI:
   https://doi.org/10.1007/s00009-026-03059-6. Original paper copyright (c) 2025 Cláudia Mendes
   Araújo, Faustino A. Maciala, and Pedro Patrício, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC
   BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
   affiliation with the original authors or copyright holders is implied. See
   Papers/arxiv_2510_23529/README.md.
-/

public import Papers.arxiv_2510_23529.Preliminaries

import Mathlib.Algebra.Field.ZMod

/-!
# Moore–Penrose Inverses for $D$-Linked Stars Digraphs

Formalization of Section 4.2 of `arXiv:2510.23529v1` (*On generalized
inverses of matrices associated with certain graph classes*, Cláudia Mendes Araújo, Faustino A.
Maciala, and Pedro Patrício), together with the Discrepancy 2 compiling disproof and non-vacuity
benchmark witnesses.

## Main declarations

- **Formula & API**: `linkedStarsMoorePenroseInv`, `linkedStarsMoorePenroseInv_def`,
  `toBlocks₁₁_linkedStarsMoorePenroseInv`, `toBlocks₁₂_linkedStarsMoorePenroseInv`,
  `toBlocks₂₁_linkedStarsMoorePenroseInv`, `toBlocks₂₂_linkedStarsMoorePenroseInv`.
- **Existence & uniqueness**:
  `isMoorePenroseInverse_linkedStarsBlockMatrix`,
  `isMoorePenroseInverse_linkedStarsBlockMatrix_iff`,
  `exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff`,
  `exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff_star_dotProduct`.
- **Discrepancy 2 disproof**: `erratum_thmLinkedMP_outerProduct_counterexample`.
- **Benchmark witnesses**: `linkedStars_moorePenrose_complex_witness`,
  `linkedStars_moorePenrose_zmod_five_witness`.

## Source correspondence

-  (`generalized_inverses.tex`,
  `arXiv:2510.23529v1`, lines 743–770):
  `linkedStarsMoorePenroseInv`, `exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff`,
  `exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff_star_dotProduct`,
  `isMoorePenroseInverse_linkedStarsBlockMatrix`,
  `isMoorePenroseInverse_linkedStarsBlockMatrix_iff`.

## Formalization Notes

- **Discrepancy 2**: Section 4.2 prints the existence criterion as
  `$x_i^* x_i, y_i y_i^* \in \mathbb{F} \setminus \{0\}$`. Because each $y_i$ is a column vector of
  length $r_i$, $y_i y_i^*$ is an $r_i \times r_i$ outer-product matrix of rank at most $1$ rather
  than a scalar; the genuine Gram entry in $C^* C$ is $y_i^* y_i$ (`star (y i) ⬝ᵥ y i ≠ 0`). Both
  directions of failure are proved in `erratum_thmLinkedMP_outerProduct_counterexample`: over `ℝ`
  with $r_0 = 2$ and $y_0 = (1, 1)^T$, $M^\dagger$ exists while $\det(y_0 y_0^*) = 0$ and
  $y_0 y_0^*$ is non-invertible; over `ZMod 5` with $r_0 = 2$ and $y_0 = (1, 2)^T$,
  $y_0 y_0^* \neq 0$ while $y_0^* y_0 = 0$ and $M^\dagger$ fails to exist.
-/

@[expose] public section

namespace Papers.arxiv_2510_23529

open Matrix

/-! ### Explicit Moore–Penrose inverse block formula -/

section InvDef

variable {ι : Type*} {ρ : ι → Type*} {K : Type*} [CommRing K] [Star K]
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (ρ i)]

/-- Explicit candidate Moore–Penrose inverse of `linkedStarsBlockMatrix A x y`:
`fromBlocks 0 Cd Bd (-(Bd * A * Cd))` with `B = linkedDiagRow x`, `C = linkedDiagCol y`,
`Bd = Bᴴ * (B * Bᴴ)⁻¹`, and `Cd = (Cᴴ * C)⁻¹ * Cᴴ`. -/
noncomputable def linkedStarsMoorePenroseInv (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K) :
    Matrix (ι ⊕ Σ i : ι, ρ i) (ι ⊕ Σ i : ι, ρ i) K :=
  let B := linkedDiagRow x
  let C := linkedDiagCol y
  let Bd := Bᴴ * (B * Bᴴ)⁻¹
  let Cd := (Cᴴ * C)⁻¹ * Cᴴ
  fromBlocks 0 Cd Bd (-(Bd * A * Cd))

/-- Definitional expansion of `linkedStarsMoorePenroseInv`. -/
theorem linkedStarsMoorePenroseInv_def (A : Matrix ι ι K) (x y : ∀ i : ι, ρ i → K) :
    linkedStarsMoorePenroseInv A x y =
      let B := linkedDiagRow x
      let C := linkedDiagCol y
      let Bd := Bᴴ * (B * Bᴴ)⁻¹
      let Cd := (Cᴴ * C)⁻¹ * Cᴴ
      fromBlocks 0 Cd Bd (-(Bd * A * Cd)) := rfl

@[simp, grind =] theorem toBlocks₁₁_linkedStarsMoorePenroseInv (A : Matrix ι ι K)
    (x y : ∀ i : ι, ρ i → K) :
    (linkedStarsMoorePenroseInv A x y).toBlocks₁₁ = 0 := rfl

@[simp] theorem toBlocks₁₂_linkedStarsMoorePenroseInv (A : Matrix ι ι K)
    (x y : ∀ i : ι, ρ i → K) :
    (linkedStarsMoorePenroseInv A x y).toBlocks₁₂ =
      ((linkedDiagCol y)ᴴ * linkedDiagCol y)⁻¹ * (linkedDiagCol y)ᴴ := rfl

@[simp] theorem toBlocks₂₁_linkedStarsMoorePenroseInv (A : Matrix ι ι K)
    (x y : ∀ i : ι, ρ i → K) :
    (linkedStarsMoorePenroseInv A x y).toBlocks₂₁ =
      (linkedDiagRow x)ᴴ * (linkedDiagRow x * (linkedDiagRow x)ᴴ)⁻¹ := rfl

@[simp] theorem toBlocks₂₂_linkedStarsMoorePenroseInv (A : Matrix ι ι K)
    (x y : ∀ i : ι, ρ i → K) :
    (linkedStarsMoorePenroseInv A x y).toBlocks₂₂ =
      -((linkedDiagRow x)ᴴ * (linkedDiagRow x * (linkedDiagRow x)ᴴ)⁻¹ * A *
        (((linkedDiagCol y)ᴴ * linkedDiagCol y)⁻¹ * (linkedDiagCol y)ᴴ)) := rfl

end InvDef

/-! ### Existence, explicit formula, and uniqueness -/

section Helpers

private lemma isUnit_diagonal_field {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (d : ι → K) : IsUnit (Matrix.diagonal d) ↔ ∀ i, d i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp

private lemma isUnit_fromBlocks_one_zero_zero_iff {m n R : Type*} [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (D : Matrix n n R) :
    IsUnit (fromBlocks (1 : Matrix m m R) 0 0 D) ↔ IsUnit D := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    ← Matrix.isUnit_iff_isUnit_det]

end Helpers

section MainTheorems

variable {ι : Type*} {ρ : ι → Type*} {K : Type*}
  [Field K] [StarRing K] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (ρ i)]

/-- Explicit Moore–Penrose inverse formula for a `D`-linked stars block matrix: over any
`*`-field `K`, when `x i ⬝ᵥ star (x i) ≠ 0` and `star (y i) ⬝ᵥ y i ≠ 0` for all `i`,
`linkedStarsMoorePenroseInv A x y` is a Moore–Penrose inverse of `linkedStarsBlockMatrix A x y`.
Strict nonzeroness of every coordinate is not required for this direction, as nonvanishing of the
Gram scalars already ensures invertibility of `B * Bᴴ` and `Cᴴ * C`. -/
theorem isMoorePenroseInverse_linkedStarsBlockMatrix
    {A : Matrix ι ι K} {x y : ∀ i : ι, ρ i → K}
    (hxStar : ∀ i, x i ⬝ᵥ star (x i) ≠ 0) (hyStar : ∀ i, star (y i) ⬝ᵥ y i ≠ 0) :
    IsMoorePenroseInverse (linkedStarsBlockMatrix A x y) (linkedStarsMoorePenroseInv A x y) := by
  let B := linkedDiagRow x
  let C := linkedDiagCol y
  let Bd := Bᴴ * (B * Bᴴ)⁻¹
  let Cd := (Cᴴ * C)⁻¹ * Cᴴ
  have hBunit : IsUnit (B * Bᴴ) := by
    rw [linkedDiagRow_mul_conjTranspose_linkedDiagRow]
    exact (isUnit_diagonal_field _).mpr hxStar
  have hCunit : IsUnit (Cᴴ * C) := by
    rw [conjTranspose_linkedDiagCol_mul_linkedDiagCol]
    exact (isUnit_diagonal_field _).mpr hyStar
  have hBmp : IsMoorePenroseInverse B Bd := hBunit.isMoorePenroseInverse_conjTranspose_mul_inv
  have hCmp : IsMoorePenroseInverse C Cd := hCunit.isMoorePenroseInverse_inv_mul_conjTranspose
  have hBBd : B * Bd = 1 := by
    dsimp [Bd]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hBunit)]
  have hCdC : Cd * C = 1 := by
    dsimp [Cd]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hCunit)]
  have hMH : linkedStarsBlockMatrix A x y * linkedStarsMoorePenroseInv A x y =
      fromBlocks 1 0 0 (C * Cd) := by
    rw [linkedStarsBlockMatrix_def, linkedStarsMoorePenroseInv_def, Matrix.fromBlocks_multiply]
    change fromBlocks (A * 0 + B * Bd) (A * Cd + B * -(Bd * A * Cd))
        (C * 0 + 0 * Bd) (C * Cd + 0 * -(Bd * A * Cd)) =
      fromBlocks 1 0 0 (C * Cd)
    have h12 : A * Cd + B * -(Bd * A * Cd) = 0 := by
      calc A * Cd + B * -(Bd * A * Cd)
          = A * Cd - (B * Bd) * (A * Cd) := by
            rw [Matrix.mul_neg, sub_eq_add_neg]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hBBd, Matrix.one_mul, sub_self]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, hBBd, h12]
  have hHM : linkedStarsMoorePenroseInv A x y * linkedStarsBlockMatrix A x y =
      fromBlocks 1 0 0 (Bd * B) := by
    rw [linkedStarsMoorePenroseInv_def, linkedStarsBlockMatrix_def, Matrix.fromBlocks_multiply]
    change fromBlocks (0 * A + Cd * C) (0 * B + Cd * 0)
        (Bd * A + -(Bd * A * Cd) * C) (Bd * B + -(Bd * A * Cd) * 0) =
      fromBlocks 1 0 0 (Bd * B)
    have h21 : Bd * A + -(Bd * A * Cd) * C = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_assoc (Bd * A) Cd C, hCdC, Matrix.mul_one, add_neg_cancel]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, hCdC, h21]
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMH, linkedStarsBlockMatrix_def, Matrix.fromBlocks_multiply]
    change fromBlocks (1 * A + 0 * C) (1 * B + 0 * 0) (0 * A + (C * Cd) * C)
        (0 * B + (C * Cd) * 0) = fromBlocks A B C 0
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_assoc, hCdC, Matrix.mul_one]
  · rw [hHM, linkedStarsMoorePenroseInv_def, Matrix.fromBlocks_multiply]
    change fromBlocks (1 * 0 + 0 * Bd) (1 * Cd + 0 * -(Bd * A * Cd))
        (0 * 0 + (Bd * B) * Bd) (0 * Cd + (Bd * B) * -(Bd * A * Cd)) =
      fromBlocks 0 Cd Bd (-(Bd * A * Cd))
    have h22 : (Bd * B) * -(Bd * A * Cd) = -(Bd * A * Cd) := by
      calc (Bd * B) * -(Bd * A * Cd)
          = -((Bd * B * Bd) * A * Cd) := by
            rw [Matrix.mul_neg]; simp only [Matrix.mul_assoc]
        _ = -(Bd * A * Cd) := by rw [hBmp.isOuterInverse.mul_mul_eq_right]
    simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      hBmp.isOuterInverse.mul_mul_eq_right, h22]
  · rw [hMH, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
    simp only [conjTranspose_one, conjTranspose_zero, hCmp.isHermitian_mul_left.eq]
  · rw [hHM, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
    simp only [conjTranspose_one, conjTranspose_zero, hBmp.isHermitian_mul_right.eq]

/-- Uniqueness characterization for `D`-linked stars Moore–Penrose inverses: when
`x i ⬝ᵥ star (x i) ≠ 0` and `star (y i) ⬝ᵥ y i ≠ 0` for all `i`, `H` is a Moore–Penrose inverse of
`linkedStarsBlockMatrix A x y` if and only if `H = linkedStarsMoorePenroseInv A x y`. -/
theorem isMoorePenroseInverse_linkedStarsBlockMatrix_iff
    {A : Matrix ι ι K} {x y : ∀ i : ι, ρ i → K}
    {H : Matrix (ι ⊕ Σ i : ι, ρ i) (ι ⊕ Σ i : ι, ρ i) K}
    (hxStar : ∀ i, x i ⬝ᵥ star (x i) ≠ 0) (hyStar : ∀ i, star (y i) ⬝ᵥ y i ≠ 0) :
    IsMoorePenroseInverse (linkedStarsBlockMatrix A x y) H ↔
      H = linkedStarsMoorePenroseInv A x y :=
  let hMP := isMoorePenroseInverse_linkedStarsBlockMatrix hxStar hyStar
  ⟨fun h ↦ h.unique hMP, fun h ↦ h ▸ hMP⟩

/-- Repaired Moore–Penrose existence criterion for `D`-linked stars block matrices: over any
`*`-field `K`, when all `x i` and `y i` are strictly nonzero, `linkedStarsBlockMatrix A x y`
admits a Moore–Penrose inverse if and only if `x i ⬝ᵥ star (x i) ≠ 0` and
`star (y i) ⬝ᵥ y i ≠ 0` for all `i`. -/
theorem exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff
    (A : Matrix ι ι K) {x y : ∀ i : ι, ρ i → K}
    (hx : ∀ i, IsStrictlyNonzero (x i)) (hy : ∀ i, IsStrictlyNonzero (y i)) :
    (∃ H, IsMoorePenroseInverse (linkedStarsBlockMatrix A x y) H) ↔
      (∀ i, x i ⬝ᵥ star (x i) ≠ 0) ∧ (∀ i, star (y i) ⬝ᵥ y i ≠ 0) := by
  let B := linkedDiagRow x
  let C := linkedDiagCol y
  let L : Matrix ((Σ i : ι, ρ i) ⊕ ι) (ι ⊕ Σ i : ι, ρ i) K := fromBlocks C 0 A B
  let F : Matrix ((Σ i : ι, ρ i) ⊕ ι) (ι ⊕ ι) K := fromBlocks C 0 A 1
  let G : Matrix (ι ⊕ ι) (ι ⊕ Σ i : ι, ρ i) K := linkedStarsFactorR x
  have hswap : (linkedStarsBlockMatrix A x y).submatrix (Equiv.sumComm (Σ i : ι, ρ i) ι)
      (Equiv.refl _) = L := by
    ext u v
    rcases u with p | i <;> rcases v with j | q <;>
      simp [linkedStarsBlockMatrix_def, L, B, C]
  have hLF : L = F * G := by
    dsimp [L, F, G]
    rw [linkedStarsFactorR_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero,
      zero_add, B]
  have hFrank : F.rank = Fintype.card (ι ⊕ ι) := by
    obtain ⟨L₀, hL₀⟩ := exists_left_inv_linkedDiagCol fun i ↦ (hy i).ne_zero
    let P : Matrix (ι ⊕ ι) ((Σ i : ι, ρ i) ⊕ ι) K := fromBlocks L₀ 0 (-(A * L₀)) 1
    have hPF : P * F = 1 := by
      dsimp [P, F]
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      have hC : L₀ * C = 1 := hL₀
      simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc,
        hC, Matrix.mul_one, add_zero, zero_add, neg_add_cancel]
    refine le_antisymm F.rank_le_card_width ?_
    simpa only [hPF, Matrix.rank_one] using Matrix.rank_mul_le_right P F
  have hGrank : G.rank = Fintype.card (ι ⊕ ι) :=
    rank_linkedStarsFactorR fun i ↦ (hx i).ne_zero
  have hFF : Fᴴ * F = fromBlocks (Cᴴ * C + Aᴴ * A) Aᴴ A 1 := by
    dsimp [F]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [conjTranspose_zero, conjTranspose_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, Matrix.one_mul, zero_add]
  have hGG : G * Gᴴ = fromBlocks 1 0 0 (B * Bᴴ) := by
    dsimp [G]
    rw [linkedStarsFactorR_def, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [conjTranspose_zero, conjTranspose_one, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, B]
  rw [← exists_isMoorePenroseInverse_submatrix_iff (Equiv.sumComm (Σ i : ι, ρ i) ι)
      (Equiv.refl _) (linkedStarsBlockMatrix A x y), hswap,
    exists_isMoorePenroseInverse_iff_isUnit_gram_of_full_rank_mul hLF hFrank hGrank,
    hFF, hGG, isUnit_fromBlocks_one_iff, add_sub_cancel_right,
    isUnit_fromBlocks_one_zero_zero_iff, conjTranspose_linkedDiagCol_mul_linkedDiagCol,
    linkedDiagRow_mul_conjTranspose_linkedDiagRow, isUnit_diagonal_field,
    isUnit_diagonal_field, and_comm]

/-- Left-Hermitian Gram-scalar phrasing $x_i^* x_i \ne 0$ and $y_i^* y_i \ne 0$ of
`exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff`. -/
theorem exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff_star_dotProduct
    (A : Matrix ι ι K) {x y : ∀ i : ι, ρ i → K}
    (hx : ∀ i, IsStrictlyNonzero (x i)) (hy : ∀ i, IsStrictlyNonzero (y i)) :
    (∃ H, IsMoorePenroseInverse (linkedStarsBlockMatrix A x y) H) ↔
      (∀ i, star (x i) ⬝ᵥ x i ≠ 0) ∧ (∀ i, star (y i) ⬝ᵥ y i ≠ 0) := by
  rw [exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff A hx hy]
  simp only [dotProduct_comm (star _)]

end MainTheorems

/-! ### Discrepancy 2 compiling disproof and benchmark witnesses -/

section ErratumAndWitnesses

private lemma erratumRealHalf :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let x : ∀ _ : Fin 1, Fin 2 → ℝ := fun _ ↦ ![1, 1]
    let y : ∀ _ : Fin 1, Fin 2 → ℝ := fun _ ↦ ![1, 1]
    IsStrictlyNonzero (x 0) ∧ IsStrictlyNonzero (y 0) ∧
      (∃ H, IsMoorePenroseInverse (linkedStarsBlockMatrix A x y) H) ∧
      (Matrix.vecMulVec (y 0) (star (y 0))).det = 0 ∧
      ¬ IsUnit (Matrix.vecMulVec (y 0) (star (y 0))) := by
  intro A x y
  have hx0 : IsStrictlyNonzero (x 0) := isStrictlyNonzero_of_forall_ne_zero fun i ↦ by
    fin_cases i <;> norm_num [x]
  have hy0 : IsStrictlyNonzero (y 0) := isStrictlyNonzero_of_forall_ne_zero fun i ↦ by
    fin_cases i <;> norm_num [y]
  have hx : ∀ i : Fin 1, IsStrictlyNonzero (x i) := fun i ↦ by fin_cases i; exact hx0
  have hy : ∀ i : Fin 1, IsStrictlyNonzero (y i) := fun i ↦ by fin_cases i; exact hy0
  have hMP : ∃ H, IsMoorePenroseInverse (linkedStarsBlockMatrix A x y) H := by
    rw [exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff A hx hy]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      fin_cases i <;> norm_num [x, y, dotProduct, Fin.sum_univ_two]
  have hdet : (Matrix.vecMulVec (y 0) (star (y 0))).det = 0 := by
    rw [Matrix.det_fin_two]
    norm_num [y]
  have hnotUnit : ¬ IsUnit (Matrix.vecMulVec (y 0) (star (y 0))) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  exact ⟨hx0, hy0, hMP, hdet, hnotUnit⟩

private lemma erratumZModFiveHalf {k : ℕ} [StarRing (ZMod k)] (hk : k = 5) :
    let A : Matrix (Fin 1) (Fin 1) (ZMod k) := 0
    let x : ∀ _ : Fin 1, Fin 2 → ZMod k := fun _ ↦ ![1, 1]
    let y : ∀ _ : Fin 1, Fin 2 → ZMod k := fun _ ↦ ![1, 2]
    IsStrictlyNonzero (x 0) ∧ IsStrictlyNonzero (y 0) ∧
      Matrix.vecMulVec (y 0) (star (y 0)) ≠ 0 ∧
      star (y 0) ⬝ᵥ y 0 = 0 ∧
      ¬ ∃ H, IsMoorePenroseInverse (linkedStarsBlockMatrix A x y) H := by
  subst hk
  intro A x y
  have hx0 : IsStrictlyNonzero (x 0) := isStrictlyNonzero_of_forall_ne_zero fun i ↦ by
    fin_cases i <;> decide
  have hy0 : IsStrictlyNonzero (y 0) := isStrictlyNonzero_of_forall_ne_zero fun i ↦ by
    fin_cases i <;> decide
  have houter : Matrix.vecMulVec (y 0) (star (y 0)) ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 5) ↦ M 0 0) h
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, y, Matrix.cons_val_zero,
      zmod_star_eq_id, mul_one, Matrix.zero_apply] at h00
    exact absurd h00 (by decide)
  have hinner : star (y 0) ⬝ᵥ y 0 = 0 := by
    simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, y, Matrix.cons_val_zero,
      Matrix.cons_val_one, zmod_star_eq_id]
    decide
  have hnotMP : ¬ ∃ H, IsMoorePenroseInverse (linkedStarsBlockMatrix A x y) H := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hx : ∀ i : Fin 1, IsStrictlyNonzero (x i) := fun i ↦ by fin_cases i; exact hx0
    have hy : ∀ i : Fin 1, IsStrictlyNonzero (y i) := fun i ↦ by fin_cases i; exact hy0
    rw [exists_isMoorePenroseInverse_linkedStarsBlockMatrix_iff A hx hy]
    rintro ⟨_, hys⟩
    exact absurd hinner (hys 0)
  exact ⟨hx0, hy0, houter, hinner, hnotMP⟩

/-- **Discrepancy 2 compiling disproof:** the printed outer-product condition
`y_i y_i^* ∈ F \ {0}` fails in both directions.
1. Over `ℝ` with `r_0 = 2`, `x_0 = y_0 = ![1, 1]`, `linkedStarsBlockMatrix A x y` admits a
   Moore–Penrose inverse (`x_0 ⬝ᵥ star x_0 = 2 ≠ 0`, `star y_0 ⬝ᵥ y_0 = 2 ≠ 0`), yet the
   `2 × 2` outer product `Matrix.vecMulVec (y 0) (star (y 0))` has determinant `0` and is not a
   unit.
2. Over `ZMod 5` (for any `StarRing (ZMod 5)`) with `r_0 = 2`, `x_0 = ![1, 1]`, `y_0 = ![1, 2]`,
   the outer product `Matrix.vecMulVec (y 0) (star (y 0))` is nonzero, yet
   `star (y 0) ⬝ᵥ y 0 = 0` and no Moore–Penrose inverse exists. -/
theorem erratum_thmLinkedMP_outerProduct_counterexample :
    (let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let x : ∀ _ : Fin 1, Fin 2 → ℝ := fun _ ↦ ![1, 1]
    let y : ∀ _ : Fin 1, Fin 2 → ℝ := fun _ ↦ ![1, 1]
    IsStrictlyNonzero (x 0) ∧ IsStrictlyNonzero (y 0) ∧
      (∃ H, IsMoorePenroseInverse (linkedStarsBlockMatrix A x y) H) ∧
      (Matrix.vecMulVec (y 0) (star (y 0))).det = 0 ∧
      ¬ IsUnit (Matrix.vecMulVec (y 0) (star (y 0)))) ∧
    (∀ (inst : StarRing (ZMod 5)),
      let A : Matrix (Fin 1) (Fin 1) (ZMod 5) := 0
      let x : ∀ _ : Fin 1, Fin 2 → ZMod 5 := fun _ ↦ ![1, 1]
      let y : ∀ _ : Fin 1, Fin 2 → ZMod 5 := fun _ ↦ ![1, 2]
      IsStrictlyNonzero (x 0) ∧ IsStrictlyNonzero (y 0) ∧
        Matrix.vecMulVec (y 0) (fun r ↦ @star (ZMod 5) inst.toStar (y 0 r)) ≠ 0 ∧
        (fun r ↦ @star (ZMod 5) inst.toStar (y 0 r)) ⬝ᵥ y 0 = 0 ∧
        ¬ ∃ H, @IsMoorePenroseInverse _ _ (ZMod 5) _ inst _ _
          (linkedStarsBlockMatrix A x y) H) :=
  ⟨erratumRealHalf, fun inst ↦ @erratumZModFiveHalf 5 inst rfl⟩

/-- Finite index instances for the dependent leaf-size family `Fin.cases (Fin 2) fun _ ↦ Fin 1`. -/
local instance instFintypeFinCasesTwoOne :
    ∀ i : Fin 2, Fintype ((Fin.cases (Fin 2) fun _ ↦ Fin 1 : Fin 2 → Type) i) :=
  @Fin.cases 1 (fun i ↦ Fintype ((Fin.cases (Fin 2) fun _ ↦ Fin 1 : Fin 2 → Type) i))
    (inferInstanceAs (Fintype (Fin 2))) fun _ ↦ inferInstanceAs (Fintype (Fin 1))

/-- **Positive non-vacuity benchmark witness over `ℂ`**: non-diagonal `2 × 2` matrix `A` with
non-real complex vectors `x, y` on `ρ = Fin.cases (Fin 2) fun _ ↦ Fin 1`, verifying all
hypotheses jointly and `IsMoorePenroseInverse M (linkedStarsMoorePenroseInv A x y)`. -/
theorem linkedStars_moorePenrose_complex_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![ ![1, Complex.I], ![1 - Complex.I, 2] ]
    let x : ∀ i : Fin 2, (Fin.cases (Fin 2) fun _ ↦ Fin 1 : Fin 2 → Type) i → ℂ :=
      @Fin.cases 1 (fun i ↦ (Fin.cases (Fin 2) fun _ ↦ Fin 1 : Fin 2 → Type) i → ℂ)
        ![1 + Complex.I, 2] fun _ ↦ ![3 - Complex.I]
    let y : ∀ i : Fin 2, (Fin.cases (Fin 2) fun _ ↦ Fin 1 : Fin 2 → Type) i → ℂ :=
      @Fin.cases 1 (fun i ↦ (Fin.cases (Fin 2) fun _ ↦ Fin 1 : Fin 2 → Type) i → ℂ)
        ![2, 1 + Complex.I] fun _ ↦ ![1 + 2 * Complex.I]
    A 0 1 ≠ 0 ∧ (∀ i, IsStrictlyNonzero (x i)) ∧ (∀ i, IsStrictlyNonzero (y i)) ∧
      (∀ i, x i ⬝ᵥ star (x i) ≠ 0) ∧ (∀ i, star (y i) ⬝ᵥ y i ≠ 0) ∧
      IsMoorePenroseInverse (linkedStarsBlockMatrix A x y)
        (linkedStarsMoorePenroseInv A x y) := by
  intro A x y
  have hA01 : A 0 1 ≠ 0 := by simp [A]
  have hx0 : IsStrictlyNonzero (x 0) := by
    change IsStrictlyNonzero (![1 + Complex.I, 2] : Fin 2 → ℂ)
    refine isStrictlyNonzero_of_forall_ne_zero fun r ↦ ?_
    fin_cases r <;> intro h <;> have hre := congrArg Complex.re h <;> norm_num at hre
  have hx1 : IsStrictlyNonzero (x 1) := by
    change IsStrictlyNonzero (![3 - Complex.I] : Fin 1 → ℂ)
    refine isStrictlyNonzero_of_forall_ne_zero fun r ↦ ?_
    fin_cases r; intro h; have hre := congrArg Complex.re h; norm_num at hre
  have hy0 : IsStrictlyNonzero (y 0) := by
    change IsStrictlyNonzero (![2, 1 + Complex.I] : Fin 2 → ℂ)
    refine isStrictlyNonzero_of_forall_ne_zero fun r ↦ ?_
    fin_cases r <;> intro h <;> have hre := congrArg Complex.re h <;> norm_num at hre
  have hy1 : IsStrictlyNonzero (y 1) := by
    change IsStrictlyNonzero (![1 + 2 * Complex.I] : Fin 1 → ℂ)
    refine isStrictlyNonzero_of_forall_ne_zero fun r ↦ ?_
    fin_cases r; intro h; have hre := congrArg Complex.re h; norm_num at hre
  have hxStar0 : x 0 ⬝ᵥ star (x 0) ≠ 0 := by
    change (![1 + Complex.I, 2] : Fin 2 → ℂ) ⬝ᵥ star ![1 + Complex.I, 2] ≠ 0
    intro h; have hre := congrArg Complex.re h
    simp [dotProduct, Fin.sum_univ_two] at hre; norm_num at hre
  have hxStar1 : x 1 ⬝ᵥ star (x 1) ≠ 0 := by
    change (![3 - Complex.I] : Fin 1 → ℂ) ⬝ᵥ star ![3 - Complex.I] ≠ 0
    intro h; have hre := congrArg Complex.re h
    simp [dotProduct] at hre; norm_num at hre
  have hyStar0 : star (y 0) ⬝ᵥ y 0 ≠ 0 := by
    change star (![2, 1 + Complex.I] : Fin 2 → ℂ) ⬝ᵥ ![2, 1 + Complex.I] ≠ 0
    intro h; have hre := congrArg Complex.re h
    simp [dotProduct, Fin.sum_univ_two] at hre; norm_num at hre
  have hyStar1 : star (y 1) ⬝ᵥ y 1 ≠ 0 := by
    change star (![1 + 2 * Complex.I] : Fin 1 → ℂ) ⬝ᵥ ![1 + 2 * Complex.I] ≠ 0
    intro h; have hre := congrArg Complex.re h
    simp [dotProduct] at hre; norm_num at hre
  have hxStar : ∀ i : Fin 2, x i ⬝ᵥ star (x i) ≠ 0 := Fin.forall_fin_two.mpr ⟨hxStar0, hxStar1⟩
  have hyStar : ∀ i : Fin 2, star (y i) ⬝ᵥ y i ≠ 0 := Fin.forall_fin_two.mpr ⟨hyStar0, hyStar1⟩
  exact ⟨hA01, Fin.forall_fin_two.mpr ⟨hx0, hx1⟩, Fin.forall_fin_two.mpr ⟨hy0, hy1⟩,
    hxStar, hyStar, isMoorePenroseInverse_linkedStarsBlockMatrix hxStar hyStar⟩

/-- **Negative benchmark witness over `ZMod 5`**: exhibits an explicit `StarRing (ZMod 5)`
instance for which strictly nonzero vectors `x 0 = ![1, 1]` and `y 0 = ![1, 2]` yield a
`linkedStarsBlockMatrix` with no Moore–Penrose inverse. -/
theorem linkedStars_moorePenrose_zmod_five_witness :
    ∃ (inst : StarRing (ZMod 5)),
      let A : Matrix (Fin 1) (Fin 1) (ZMod 5) := 0
      let x : ∀ _ : Fin 1, Fin 2 → ZMod 5 := fun _ ↦ ![1, 1]
      let y : ∀ _ : Fin 1, Fin 2 → ZMod 5 := fun _ ↦ ![1, 2]
      IsStrictlyNonzero (x 0) ∧ IsStrictlyNonzero (y 0) ∧
        (fun r ↦ @star (ZMod 5) inst.toStar (y 0 r)) ⬝ᵥ y 0 = 0 ∧
        ¬ ∃ H, @IsMoorePenroseInverse _ _ (ZMod 5) _ inst _ _
          (linkedStarsBlockMatrix A x y) H := by
  let inst : StarRing (ZMod 5) :=
    { star := id
      star_involutive := fun _ ↦ rfl
      star_mul := fun _ _ ↦ mul_comm _ _
      star_add := fun _ _ ↦ rfl }
  obtain ⟨hx0, hy0, _, hinner, hnot⟩ := @erratumZModFiveHalf 5 inst rfl
  exact ⟨inst, hx0, hy0, hinner, hnot⟩

end ErratumAndWitnesses

end Papers.arxiv_2510_23529

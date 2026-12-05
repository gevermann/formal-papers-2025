module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imed Basdouri, Bouzid Mosbahi, "Matrix
   Representations of Derivations for Low-Dimensional Mock-Lie Algebras", arXiv:2504.15064,
   https://arxiv.org/abs/2504.15064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15064.Models

/-!
# Matrix Representations of Derivations in Dimensions 2 and 3

Characterizes the matrix Lie subalgebras `NonAssocAlg.derivationMatrixSubalgebra` and submodules
`NonAssocAlg.derivationMatrixSubmodule` relative to the standard ordered bases of the non-abelian
2-dimensional Mock-Lie algebra `AlgA12` (`e₁ * e₁ = e₂`) and the two non-abelian 3-dimensional
Mock-Lie algebras `AlgA12AddA01` (`e₁ * e₁ = e₂`) and `AlgA13` (`e₁ * e₁ = e₂, e₃ * e₃ = e₂`),
together with exact `Module.finrank` formulas for `TauCeti.derivationLieAlgebra`.

## Main declarations

- `Papers.arxiv_2504_15064.matA12`, `mem_derivationMatrixSubmodule_algA12_iff`,
  `mem_derivationMatrixSubmodule_algA12_iff_exists`, `finrank_derivationLieAlgebra_algA12`
- `Papers.arxiv_2504_15064.matA12AddA01`, `mem_derivationMatrixSubmodule_algA12AddA01_iff`,
  `mem_derivationMatrixSubmodule_algA12AddA01_iff_exists`,
  `finrank_derivationLieAlgebra_algA12AddA01`
- `Papers.arxiv_2504_15064.matA13`, `mem_derivationMatrixSubmodule_algA13_iff_ring`,
  `mem_derivationMatrixSubmodule_algA13_iff`, `mem_derivationMatrixSubmodule_algA13_iff_exists`,
  `finrank_derivationLieAlgebra_algA13`

## Source correspondence

- `main.tex`:
  - Theorem (`main.tex:268-277`) — `matA12`, `mem_derivationMatrixSubmodule_algA12_iff_exists`
  - Theorem (`main.tex:303-323`) — cases (A) (`matA12AddA01`,
    `mem_derivationMatrixSubmodule_algA12AddA01_iff_exists`) and (B) (`matA13`,
    `mem_derivationMatrixSubmodule_algA13_iff_exists`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_15064

section Dim2

/-- Derivation matrix template for `AlgA12 R`: `[[d11, 0], [d21, 2 * d11]]`. -/
def matA12 {R : Type*} [CommRing R] (d11 d21 : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => d11 | 0, 1 => 0
    | 1, 0 => d21 | 1, 1 => 2 * d11

@[simp] theorem matA12_apply {R : Type*} [CommRing R] (d11 d21 : R) (i j : Fin 2) :
    matA12 d11 d21 i j = match i, j with
      | 0, 0 => d11 | 0, 1 => 0
      | 1, 0 => d21 | 1, 1 => 2 * d11 := (rfl)

/-- Over any commutative ring `R`, `M : Matrix (Fin 2) (Fin 2) R` represents a derivation of
`AlgA12 R` in `stdBasis R (a12Mul R)` iff `M 0 1 = 0` and `M 1 1 = 2 * M 0 0`. -/
theorem mem_derivationMatrixSubmodule_algA12_iff {R : Type*} [CommRing R]
    {M : Matrix (Fin 2) (Fin 2) R} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis R (a12Mul R)) ↔
      M 0 1 = 0 ∧ M 1 1 = 2 * M 0 0 := by
  rw [mem_derivationMatrixSubmodule_stdBasis_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h01, h11⟩ i j k ↦ ?_⟩
  · simpa [Fin.sum_univ_two] using h 0 0 0
  · have h1 : M 1 1 = M 0 0 + M 0 0 := by simpa [Fin.sum_univ_two] using h 0 0 1
    rw [h1]; ring
  · fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, h01, h11]; ring

/-- Parametric matrix characterization of derivations of `AlgA12 R`. -/
theorem mem_derivationMatrixSubmodule_algA12_iff_exists {R : Type*} [CommRing R]
    {M : Matrix (Fin 2) (Fin 2) R} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis R (a12Mul R)) ↔
      ∃ d11 d21 : R, M = matA12 d11 d21 := by
  rw [mem_derivationMatrixSubmodule_algA12_iff]
  refine ⟨fun ⟨h01, h11⟩ ↦ ⟨M 0 0, M 1 0, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h11]
  · rintro ⟨d11, d21, rfl⟩; simp

/-- Every matrix `matA12 d11 d21` belongs to the Lie subalgebra
`NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a12Mul R))`. -/
theorem matA12_mem_derivationMatrixSubalgebra {R : Type*} [CommRing R] (d11 d21 : R) :
    matA12 d11 d21 ∈ NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a12Mul R)) := by
  rw [NonAssocAlg.mem_derivationMatrixSubalgebra_iff,
    ← NonAssocAlg.mem_derivationMatrixSubmodule_iff]
  exact mem_derivationMatrixSubmodule_algA12_iff_exists.mpr ⟨d11, d21, rfl⟩

/-- Over any field `F`, `dim_F Der(AlgA12 F) = 2`. -/
theorem finrank_derivationLieAlgebra_algA12 (F : Type*) [Field F] :
    Module.finrank F (TauCeti.derivationLieAlgebra F (AlgA12 F)) = 2 := by
  rw [NonAssocAlg.finrank_derivationLieAlgebra_eq_finrank_matrixSubmodule
    (stdBasis F (a12Mul F))]
  let e : NonAssocAlg.derivationMatrixSubmodule (stdBasis F (a12Mul F)) ≃ₗ[F] (Fin 2 → F) :=
    { toFun := fun M i ↦ match i with | 0 => M.1 0 0 | 1 => M.1 1 0
      invFun := fun v ↦ ⟨matA12 (v 0) (v 1),
        mem_derivationMatrixSubmodule_algA12_iff_exists.mpr ⟨v 0, v 1, rfl⟩⟩
      left_inv := fun M ↦ Subtype.ext <| by
        obtain ⟨h01, h11⟩ := mem_derivationMatrixSubmodule_algA12_iff.mp M.2
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h11]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun M N ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r M ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

end Dim2

section Dim3A12AddA01

/-- Derivation matrix template for `AlgA12AddA01 R`:
`[[d11, 0, 0], [d21, 2 * d11, d23], [d31, 0, d33]]`. -/
def matA12AddA01 {R : Type*} [CommRing R] (d11 d21 d23 d31 d33 : R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => d11 | 0, 1 => 0       | 0, 2 => 0
    | 1, 0 => d21 | 1, 1 => 2 * d11 | 1, 2 => d23
    | 2, 0 => d31 | 2, 1 => 0       | 2, 2 => d33

@[simp] theorem matA12AddA01_apply {R : Type*} [CommRing R]
    (d11 d21 d23 d31 d33 : R) (i j : Fin 3) :
    matA12AddA01 d11 d21 d23 d31 d33 i j = match i, j with
      | 0, 0 => d11 | 0, 1 => 0       | 0, 2 => 0
      | 1, 0 => d21 | 1, 1 => 2 * d11 | 1, 2 => d23
      | 2, 0 => d31 | 2, 1 => 0       | 2, 2 => d33 := (rfl)

/-- Over any commutative ring `R`, `M : Matrix (Fin 3) (Fin 3) R` represents a derivation of
`AlgA12AddA01 R` in `stdBasis R (a12AddA01Mul R)` iff
`M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = 2 * M 0 0`. -/
theorem mem_derivationMatrixSubmodule_algA12AddA01_iff {R : Type*} [CommRing R]
    {M : Matrix (Fin 3) (Fin 3) R} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis R (a12AddA01Mul R)) ↔
      M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = 2 * M 0 0 := by
  rw [mem_derivationMatrixSubmodule_stdBasis_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h01, h02, h21, h11⟩ i j k ↦ ?_⟩
  · simpa [Fin.sum_univ_three] using h 0 0 0
  · simpa [Fin.sum_univ_three] using (h 0 2 1).symm
  · simpa [Fin.sum_univ_three] using h 0 0 2
  · have h1 : M 1 1 = M 0 0 + M 0 0 := by simpa [Fin.sum_univ_three] using h 0 0 1
    rw [h1]; ring
  · fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, h01, h02, h21, h11]; ring

/-- Parametric matrix characterization of derivations of `AlgA12AddA01 R`. -/
theorem mem_derivationMatrixSubmodule_algA12AddA01_iff_exists {R : Type*} [CommRing R]
    {M : Matrix (Fin 3) (Fin 3) R} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis R (a12AddA01Mul R)) ↔
      ∃ d11 d21 d23 d31 d33 : R, M = matA12AddA01 d11 d21 d23 d31 d33 := by
  rw [mem_derivationMatrixSubmodule_algA12AddA01_iff]
  refine ⟨fun ⟨h01, h02, h21, h11⟩ ↦ ⟨M 0 0, M 1 0, M 1 2, M 2 0, M 2 2, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h21, h11]
  · rintro ⟨d11, d21, d23, d31, d33, rfl⟩; simp

/-- Every matrix `matA12AddA01 d11 d21 d23 d31 d33` belongs to the Lie subalgebra
`NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a12AddA01Mul R))`. -/
theorem matA12AddA01_mem_derivationMatrixSubalgebra {R : Type*} [CommRing R]
    (d11 d21 d23 d31 d33 : R) :
    matA12AddA01 d11 d21 d23 d31 d33 ∈
      NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a12AddA01Mul R)) := by
  rw [NonAssocAlg.mem_derivationMatrixSubalgebra_iff,
    ← NonAssocAlg.mem_derivationMatrixSubmodule_iff]
  exact mem_derivationMatrixSubmodule_algA12AddA01_iff_exists.mpr
    ⟨d11, d21, d23, d31, d33, rfl⟩

/-- Over any field `F`, `dim_F Der(AlgA12AddA01 F) = 5`. -/
theorem finrank_derivationLieAlgebra_algA12AddA01 (F : Type*) [Field F] :
    Module.finrank F (TauCeti.derivationLieAlgebra F (AlgA12AddA01 F)) = 5 := by
  rw [NonAssocAlg.finrank_derivationLieAlgebra_eq_finrank_matrixSubmodule
    (stdBasis F (a12AddA01Mul F))]
  let e : NonAssocAlg.derivationMatrixSubmodule (stdBasis F (a12AddA01Mul F)) ≃ₗ[F]
      (Fin 5 → F) :=
    { toFun := fun M i ↦ match i with
        | 0 => M.1 0 0 | 1 => M.1 1 0 | 2 => M.1 1 2 | 3 => M.1 2 0 | 4 => M.1 2 2
      invFun := fun v ↦ ⟨matA12AddA01 (v 0) (v 1) (v 2) (v 3) (v 4),
        mem_derivationMatrixSubmodule_algA12AddA01_iff_exists.mpr
          ⟨v 0, v 1, v 2, v 3, v 4, rfl⟩⟩
      left_inv := fun M ↦ Subtype.ext <| by
        obtain ⟨h01, h02, h21, h11⟩ := mem_derivationMatrixSubmodule_algA12AddA01_iff.mp M.2
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h21, h11]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun M N ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r M ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

end Dim3A12AddA01

section Dim3A13

/-- Derivation matrix template for `AlgA13 R`:
`[[d33, 0, -d31], [d21, 2 * d33, d23], [d31, 0, d33]]`. -/
def matA13 {R : Type*} [CommRing R] (d33 d31 d21 d23 : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => d33 | 0, 1 => 0       | 0, 2 => -d31
    | 1, 0 => d21 | 1, 1 => 2 * d33 | 1, 2 => d23
    | 2, 0 => d31 | 2, 1 => 0       | 2, 2 => d33

@[simp] theorem matA13_apply {R : Type*} [CommRing R] (d33 d31 d21 d23 : R) (i j : Fin 3) :
    matA13 d33 d31 d21 d23 i j = match i, j with
      | 0, 0 => d33 | 0, 1 => 0       | 0, 2 => -d31
      | 1, 0 => d21 | 1, 1 => 2 * d33 | 1, 2 => d23
      | 2, 0 => d31 | 2, 1 => 0       | 2, 2 => d33 := (rfl)

/-- Characteristic-free coordinate criterion for `NonAssocAlg.derivationMatrixSubmodule` of
`AlgA13 R`. -/
theorem mem_derivationMatrixSubmodule_algA13_iff_ring {R : Type*} [CommRing R]
    {M : Matrix (Fin 3) (Fin 3) R} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis R (a13Mul R)) ↔
      M 0 1 = 0 ∧ M 2 1 = 0 ∧ M 1 1 = 2 * M 0 0 ∧ M 1 1 = 2 * M 2 2 ∧ M 0 2 = -M 2 0 := by
  rw [mem_derivationMatrixSubmodule_stdBasis_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, fun ⟨h01, h21, h11a, h11b, h02⟩ i j k ↦ ?_⟩
  · simpa [Fin.sum_univ_three] using h 0 0 0
  · simpa [Fin.sum_univ_three] using h 0 0 2
  · have h1 : M 1 1 = M 0 0 + M 0 0 := by simpa [Fin.sum_univ_three] using h 0 0 1
    rw [h1]; ring
  · have h3 : M 1 1 = M 2 2 + M 2 2 := by simpa [Fin.sum_univ_three] using h 2 2 1
    rw [h3]; ring
  · have h4 : 0 = M 2 0 + M 0 2 := by simpa [Fin.sum_univ_three] using h 0 2 1
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h4.symm)
  · have h2eq : 2 * M 0 0 = M 2 2 + M 2 2 := by rw [← h11a, h11b]; ring
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        a13Mul_apply, Pi.single_eq_same, Pi.single_eq_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add,
        h01, h21, h11a, h02] <;>
      { first | ring1 | exact h2eq }

/-- Over a field `F` with `(2 : F) ≠ 0`, `M : Matrix (Fin 3) (Fin 3) F` represents a derivation of
`AlgA13 F` in `stdBasis F (a13Mul F)` iff
`M 0 1 = 0 ∧ M 2 1 = 0 ∧ M 0 0 = M 2 2 ∧ M 1 1 = 2 * M 2 2 ∧ M 0 2 = -M 2 0`. -/
theorem mem_derivationMatrixSubmodule_algA13_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) F} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis F (a13Mul F)) ↔
      M 0 1 = 0 ∧ M 2 1 = 0 ∧ M 0 0 = M 2 2 ∧ M 1 1 = 2 * M 2 2 ∧ M 0 2 = -M 2 0 := by
  rw [mem_derivationMatrixSubmodule_algA13_iff_ring]
  refine ⟨fun ⟨h01, h21, h11a, h11b, h02⟩ ↦ ⟨h01, h21, ?_, h11b, h02⟩,
    fun ⟨h01, h21, h00, h11b, h02⟩ ↦ ⟨h01, h21, by rw [h00, h11b], h11b, h02⟩⟩
  exact mul_left_cancel₀ h2 (h11a.symm.trans h11b)

/-- Parametric matrix characterization of derivations of `AlgA13 F` when `(2 : F) ≠ 0`. -/
theorem mem_derivationMatrixSubmodule_algA13_iff_exists {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) F} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis F (a13Mul F)) ↔
      ∃ d33 d31 d21 d23 : F, M = matA13 d33 d31 d21 d23 := by
  rw [mem_derivationMatrixSubmodule_algA13_iff h2]
  refine ⟨fun ⟨h01, h21, h00, h11, h02⟩ ↦ ⟨M 2 2, M 2 0, M 1 0, M 1 2, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h21, h00, h11, h02]
  · rintro ⟨d33, d31, d21, d23, rfl⟩; simp

/-- Every matrix `matA13 d33 d31 d21 d23` belongs to the Lie subalgebra
`NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a13Mul R))` (valid over any commutative
ring `R`). -/
theorem matA13_mem_derivationMatrixSubalgebra {R : Type*} [CommRing R] (d33 d31 d21 d23 : R) :
    matA13 d33 d31 d21 d23 ∈ NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a13Mul R)) := by
  rw [NonAssocAlg.mem_derivationMatrixSubalgebra_iff,
    ← NonAssocAlg.mem_derivationMatrixSubmodule_iff,
    mem_derivationMatrixSubmodule_algA13_iff_ring]
  simp

/-- Over any field `F` with `(2 : F) ≠ 0`, `dim_F Der(AlgA13 F) = 4`. -/
theorem finrank_derivationLieAlgebra_algA13 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    Module.finrank F (TauCeti.derivationLieAlgebra F (AlgA13 F)) = 4 := by
  rw [NonAssocAlg.finrank_derivationLieAlgebra_eq_finrank_matrixSubmodule
    (stdBasis F (a13Mul F))]
  let e : NonAssocAlg.derivationMatrixSubmodule (stdBasis F (a13Mul F)) ≃ₗ[F] (Fin 4 → F) :=
    { toFun := fun M i ↦ match i with
        | 0 => M.1 2 2 | 1 => M.1 2 0 | 2 => M.1 1 0 | 3 => M.1 1 2
      invFun := fun v ↦ ⟨matA13 (v 0) (v 1) (v 2) (v 3), by
        rw [mem_derivationMatrixSubmodule_algA13_iff_ring]; simp⟩
      left_inv := fun M ↦ Subtype.ext <| by
        obtain ⟨h01, h21, h00, h11, h02⟩ :=
          (mem_derivationMatrixSubmodule_algA13_iff h2).mp M.2
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h21, h00, h11, h02]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun M N ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r M ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

end Dim3A13

end Papers.arxiv_2504_15064

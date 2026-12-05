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
# Matrix Representations of Derivations in Dimension 4

Characterizes the matrix Lie subalgebras `NonAssocAlg.derivationMatrixSubalgebra` and submodules
`NonAssocAlg.derivationMatrixSubmodule` relative to the standard ordered bases of the five
non-abelian 4-dimensional Mock-Lie algebras `AlgA12AddA01Sq`, `AlgA13AddA01`, `AlgA12AddA12`,
`AlgA14`, and `AlgA24`, together with exact `Module.finrank` formulas for
`TauCeti.derivationLieAlgebra`.

## Main declarations

- `Papers.arxiv_2504_15064.matA12AddA01Sq`,
  `mem_derivationMatrixSubmodule_algA12AddA01Sq_iff`,
  `mem_derivationMatrixSubmodule_algA12AddA01Sq_iff_exists`,
  `finrank_derivationLieAlgebra_algA12AddA01Sq`
- `Papers.arxiv_2504_15064.matA13AddA01`, `mem_derivationMatrixSubmodule_algA13AddA01_iff`,
  `mem_derivationMatrixSubmodule_algA13AddA01_iff_exists`,
  `finrank_derivationLieAlgebra_algA13AddA01`
- `Papers.arxiv_2504_15064.matA12AddA12`, `mem_derivationMatrixSubmodule_algA12AddA12_iff`,
  `mem_derivationMatrixSubmodule_algA12AddA12_iff_exists`,
  `finrank_derivationLieAlgebra_algA12AddA12`
- `Papers.arxiv_2504_15064.matA14`, `mem_derivationMatrixSubmodule_algA14_iff`,
  `mem_derivationMatrixSubmodule_algA14_iff_exists`, `finrank_derivationLieAlgebra_algA14`
- `Papers.arxiv_2504_15064.matA24`, `mem_derivationMatrixSubmodule_algA24_iff`,
  `mem_derivationMatrixSubmodule_algA24_iff_exists`, `finrank_derivationLieAlgebra_algA24`

## Source correspondence

- `main.tex`:
  - Theorem (`main.tex:395-453`) — cases (A)–(E).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_15064

private lemma finrank_derivation_of_matrix_equiv {F : Type*} [Field F] {k : ℕ}
    {mul : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] (Fin 4 → F)}
    (toVec : Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin k → F))
    (ofVec : (Fin k → F) → Matrix (Fin 4) (Fin 4) F)
    (hof_mem : ∀ v : Fin k → F,
      ofVec v ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis F mul))
    (hleft : ∀ M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis F mul),
      ofVec (toVec M) = M)
    (hright : ∀ v : Fin k → F, toVec (ofVec v) = v) :
    Module.finrank F (TauCeti.derivationLieAlgebra F (LinearMap.BilinAlg mul)) = k := by
  rw [NonAssocAlg.finrank_derivationLieAlgebra_eq_finrank_matrixSubmodule (stdBasis F mul)]
  let e : NonAssocAlg.derivationMatrixSubmodule (stdBasis F mul) ≃ₗ[F] (Fin k → F) :=
    { toFun := fun M ↦ toVec M.1
      invFun := fun v ↦ ⟨ofVec v, hof_mem v⟩
      left_inv := fun M ↦ Subtype.ext (hleft M.1 M.2)
      right_inv := hright
      map_add' := fun M N ↦ toVec.map_add M.1 N.1
      map_smul' := fun r M ↦ toVec.map_smul r M.1 }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp

section Dim4A12AddA01Sq

/-- Derivation matrix template for `AlgA12AddA01Sq R` (Theorem 3.3 (A)). -/
def matA12AddA01Sq {R : Type*} [CommRing R]
    (d11 d21 d23 d24 d31 d33 d34 d41 d43 d44 : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => d11 | 0, 1 => 0       | 0, 2 => 0   | 0, 3 => 0
    | 1, 0 => d21 | 1, 1 => 2 * d11 | 1, 2 => d23 | 1, 3 => d24
    | 2, 0 => d31 | 2, 1 => 0       | 2, 2 => d33 | 2, 3 => d34
    | 3, 0 => d41 | 3, 1 => 0       | 3, 2 => d43 | 3, 3 => d44

@[simp] theorem matA12AddA01Sq_apply {R : Type*} [CommRing R]
    (d11 d21 d23 d24 d31 d33 d34 d41 d43 d44 : R) (i j : Fin 4) :
    matA12AddA01Sq d11 d21 d23 d24 d31 d33 d34 d41 d43 d44 i j = match i, j with
      | 0, 0 => d11 | 0, 1 => 0       | 0, 2 => 0   | 0, 3 => 0
      | 1, 0 => d21 | 1, 1 => 2 * d11 | 1, 2 => d23 | 1, 3 => d24
      | 2, 0 => d31 | 2, 1 => 0       | 2, 2 => d33 | 2, 3 => d34
      | 3, 0 => d41 | 3, 1 => 0       | 3, 2 => d43 | 3, 3 => d44 := (rfl)

/-- Over any commutative ring `R`, `M : Matrix (Fin 4) (Fin 4) R` represents a derivation of
`AlgA12AddA01Sq R` in `stdBasis R (a12AddA01SqMul R)` iff
`M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 2 1 = 0 ∧ M 3 1 = 0 ∧ M 1 1 = 2 * M 0 0`. -/
theorem mem_derivationMatrixSubmodule_algA12AddA01Sq_iff {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis R (a12AddA01SqMul R)) ↔
      M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 2 1 = 0 ∧ M 3 1 = 0 ∧ M 1 1 = 2 * M 0 0 := by
  rw [mem_derivationMatrixSubmodule_stdBasis_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun ⟨h01, h02, h03, h21, h31, h11⟩ i j k ↦ ?_⟩
  · simpa [Fin.sum_univ_four] using h 0 0 0
  · simpa [Fin.sum_univ_four] using (h 0 2 1).symm
  · simpa [Fin.sum_univ_four] using (h 0 3 1).symm
  · simpa [Fin.sum_univ_four] using h 0 0 2
  · simpa [Fin.sum_univ_four] using h 0 0 3
  · have h0 : M 1 1 = M 0 0 + M 0 0 := by simpa [Fin.sum_univ_four] using h 0 0 1
    rw [h0]; ring
  · fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, h01, h02, h03, h21, h31, h11]; ring

/-- Parametric matrix characterization of derivations of `AlgA12AddA01Sq R`. -/
theorem mem_derivationMatrixSubmodule_algA12AddA01Sq_iff_exists {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis R (a12AddA01SqMul R)) ↔
      ∃ d11 d21 d23 d24 d31 d33 d34 d41 d43 d44 : R,
        M = matA12AddA01Sq d11 d21 d23 d24 d31 d33 d34 d41 d43 d44 := by
  rw [mem_derivationMatrixSubmodule_algA12AddA01Sq_iff]
  refine ⟨fun ⟨h01, h02, h03, h21, h31, h11⟩ ↦
      ⟨M 0 0, M 1 0, M 1 2, M 1 3, M 2 0, M 2 2, M 2 3, M 3 0, M 3 2, M 3 3, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h03, h21, h31, h11]
  · rintro ⟨d11, d21, d23, d24, d31, d33, d34, d41, d43, d44, rfl⟩; simp

/-- Every matrix `matA12AddA01Sq ...` belongs to the Lie subalgebra
`NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a12AddA01SqMul R))`. -/
theorem matA12AddA01Sq_mem_derivationMatrixSubalgebra {R : Type*} [CommRing R]
    (d11 d21 d23 d24 d31 d33 d34 d41 d43 d44 : R) :
    matA12AddA01Sq d11 d21 d23 d24 d31 d33 d34 d41 d43 d44 ∈
      NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a12AddA01SqMul R)) := by
  rw [NonAssocAlg.mem_derivationMatrixSubalgebra_iff,
    ← NonAssocAlg.mem_derivationMatrixSubmodule_iff]
  exact mem_derivationMatrixSubmodule_algA12AddA01Sq_iff_exists.mpr
    ⟨d11, d21, d23, d24, d31, d33, d34, d41, d43, d44, rfl⟩

/-- Over any field `F`, `dim_F Der(AlgA12AddA01Sq F) = 10`. -/
theorem finrank_derivationLieAlgebra_algA12AddA01Sq (F : Type*) [Field F] :
    Module.finrank F (TauCeti.derivationLieAlgebra F (AlgA12AddA01Sq F)) = 10 := by
  rw [NonAssocAlg.finrank_derivationLieAlgebra_eq_finrank_matrixSubmodule
    (stdBasis F (a12AddA01SqMul F))]
  let e : NonAssocAlg.derivationMatrixSubmodule (stdBasis F (a12AddA01SqMul F)) ≃ₗ[F]
      ((Fin 5 → F) × (Fin 5 → F)) :=
    { toFun := fun M ↦
        (fun i ↦ match i with
          | 0 => M.1 0 0 | 1 => M.1 1 0 | 2 => M.1 1 2 | 3 => M.1 1 3 | 4 => M.1 2 0,
         fun i ↦ match i with
          | 0 => M.1 2 2 | 1 => M.1 2 3 | 2 => M.1 3 0 | 3 => M.1 3 2 | 4 => M.1 3 3)
      invFun := fun v ↦ ⟨matA12AddA01Sq (v.1 0) (v.1 1) (v.1 2) (v.1 3) (v.1 4)
        (v.2 0) (v.2 1) (v.2 2) (v.2 3) (v.2 4),
        mem_derivationMatrixSubmodule_algA12AddA01Sq_iff_exists.mpr
          ⟨v.1 0, v.1 1, v.1 2, v.1 3, v.1 4, v.2 0, v.2 1, v.2 2, v.2 3, v.2 4, rfl⟩⟩
      left_inv := fun M ↦ Subtype.ext <| by
        obtain ⟨h01, h02, h03, h21, h31, h11⟩ :=
          mem_derivationMatrixSubmodule_algA12AddA01Sq_iff.mp M.2
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h03, h21, h31, h11]
      right_inv := fun v ↦ by
        ext i <;> fin_cases i <;> rfl
      map_add' := fun M N ↦ by ext i <;> fin_cases i <;> rfl
      map_smul' := fun r M ↦ by ext i <;> fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype]
  simp

end Dim4A12AddA01Sq

section Dim4A13AddA01

/-- Derivation matrix template for `AlgA13AddA01 R` (Theorem 3.3 (B)). -/
def matA13AddA01 {R : Type*} [CommRing R] (d33 d31 d21 d23 d24 d41 d43 d44 : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => d33 | 0, 1 => 0       | 0, 2 => -d31 | 0, 3 => 0
    | 1, 0 => d21 | 1, 1 => 2 * d33 | 1, 2 => d23  | 1, 3 => d24
    | 2, 0 => d31 | 2, 1 => 0       | 2, 2 => d33  | 2, 3 => 0
    | 3, 0 => d41 | 3, 1 => 0       | 3, 2 => d43  | 3, 3 => d44

@[simp] theorem matA13AddA01_apply {R : Type*} [CommRing R]
    (d33 d31 d21 d23 d24 d41 d43 d44 : R) (i j : Fin 4) :
    matA13AddA01 d33 d31 d21 d23 d24 d41 d43 d44 i j = match i, j with
      | 0, 0 => d33 | 0, 1 => 0       | 0, 2 => -d31 | 0, 3 => 0
      | 1, 0 => d21 | 1, 1 => 2 * d33 | 1, 2 => d23  | 1, 3 => d24
      | 2, 0 => d31 | 2, 1 => 0       | 2, 2 => d33  | 2, 3 => 0
      | 3, 0 => d41 | 3, 1 => 0       | 3, 2 => d43  | 3, 3 => d44 := (rfl)

/-- Characteristic-free coordinate criterion for `NonAssocAlg.derivationMatrixSubmodule` of
`AlgA13AddA01 R`. -/
theorem mem_derivationMatrixSubmodule_algA13AddA01_iff_ring {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis R (a13AddA01Mul R)) ↔
      M 0 1 = 0 ∧ M 0 3 = 0 ∧ M 2 1 = 0 ∧ M 2 3 = 0 ∧ M 3 1 = 0 ∧
        M 1 1 = 2 * M 0 0 ∧ M 1 1 = 2 * M 2 2 ∧ M 0 2 = -M 2 0 := by
  rw [mem_derivationMatrixSubmodule_stdBasis_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun ⟨h01, h03, h21, h23, h31, h11a, h11b, h02⟩ i j k ↦ ?_⟩
  · simpa [Fin.sum_univ_four] using h 0 0 0
  · simpa [Fin.sum_univ_four] using (h 0 3 1).symm
  · simpa [Fin.sum_univ_four] using h 0 0 2
  · simpa [Fin.sum_univ_four] using (h 2 3 1).symm
  · simpa [Fin.sum_univ_four] using h 0 0 3
  · have h0 : M 1 1 = M 0 0 + M 0 0 := by simpa [Fin.sum_univ_four] using h 0 0 1
    rw [h0]; ring
  · have h0 : M 1 1 = M 2 2 + M 2 2 := by simpa [Fin.sum_univ_four] using h 2 2 1
    rw [h0]; ring
  · have h0 : 0 = M 2 0 + M 0 2 := by simpa [Fin.sum_univ_four] using h 0 2 1
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h0.symm)
  · have h2eq : 2 * M 0 0 = M 2 2 + M 2 2 := by rw [← h11a, h11b]; ring
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        a13AddA01Mul_apply, Pi.single_eq_same, Pi.single_eq_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add,
        h01, h03, h21, h23, h31, h11a, h02] <;>
      { first | ring1 | exact h2eq }

/-- Over a field `F` with `(2 : F) ≠ 0`, `M : Matrix (Fin 4) (Fin 4) F` represents a derivation of
`AlgA13AddA01 F` in `stdBasis F (a13AddA01Mul F)` iff
`M 0 1 = 0 ∧ M 0 3 = 0 ∧ M 2 1 = 0 ∧ M 2 3 = 0 ∧ M 3 1 = 0 ∧
M 0 0 = M 2 2 ∧ M 1 1 = 2 * M 2 2 ∧ M 0 2 = -M 2 0`. -/
theorem mem_derivationMatrixSubmodule_algA13AddA01_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin 4) (Fin 4) F} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis F (a13AddA01Mul F)) ↔
      M 0 1 = 0 ∧ M 0 3 = 0 ∧ M 2 1 = 0 ∧ M 2 3 = 0 ∧ M 3 1 = 0 ∧
        M 0 0 = M 2 2 ∧ M 1 1 = 2 * M 2 2 ∧ M 0 2 = -M 2 0 := by
  rw [mem_derivationMatrixSubmodule_algA13AddA01_iff_ring]
  refine ⟨fun ⟨h01, h03, h21, h23, h31, h11a, h11b, h02⟩ ↦
      ⟨h01, h03, h21, h23, h31, mul_left_cancel₀ h2 (h11a.symm.trans h11b), h11b, h02⟩,
    fun ⟨h01, h03, h21, h23, h31, h00, h11b, h02⟩ ↦
      ⟨h01, h03, h21, h23, h31, by rw [h00, h11b], h11b, h02⟩⟩

/-- Parametric matrix characterization of derivations of `AlgA13AddA01 F` when `(2 : F) ≠ 0`. -/
theorem mem_derivationMatrixSubmodule_algA13AddA01_iff_exists {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) {M : Matrix (Fin 4) (Fin 4) F} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis F (a13AddA01Mul F)) ↔
      ∃ d33 d31 d21 d23 d24 d41 d43 d44 : F,
        M = matA13AddA01 d33 d31 d21 d23 d24 d41 d43 d44 := by
  rw [mem_derivationMatrixSubmodule_algA13AddA01_iff h2]
  refine ⟨fun ⟨h01, h03, h21, h23, h31, h00, h11, h02⟩ ↦
      ⟨M 2 2, M 2 0, M 1 0, M 1 2, M 1 3, M 3 0, M 3 2, M 3 3, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h03, h21, h23, h31, h00, h11, h02]
  · rintro ⟨d33, d31, d21, d23, d24, d41, d43, d44, rfl⟩; simp

/-- Every matrix `matA13AddA01 ...` belongs to the Lie subalgebra
`NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a13AddA01Mul R))`. -/
theorem matA13AddA01_mem_derivationMatrixSubalgebra {R : Type*} [CommRing R]
    (d33 d31 d21 d23 d24 d41 d43 d44 : R) :
    matA13AddA01 d33 d31 d21 d23 d24 d41 d43 d44 ∈
      NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a13AddA01Mul R)) := by
  rw [NonAssocAlg.mem_derivationMatrixSubalgebra_iff,
    ← NonAssocAlg.mem_derivationMatrixSubmodule_iff,
    mem_derivationMatrixSubmodule_algA13AddA01_iff_ring]
  simp

/-- Over any field `F` with `(2 : F) ≠ 0`, `dim_F Der(AlgA13AddA01 F) = 8`. -/
theorem finrank_derivationLieAlgebra_algA13AddA01 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    Module.finrank F (TauCeti.derivationLieAlgebra F (AlgA13AddA01 F)) = 8 := by
  let toVec : Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin 8 → F) :=
    { toFun := fun M i ↦ match i with
        | 0 => M 2 2 | 1 => M 2 0 | 2 => M 1 0 | 3 => M 1 2
        | 4 => M 1 3 | 5 => M 3 0 | 6 => M 3 2 | 7 => M 3 3
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let ofVec : (Fin 8 → F) → Matrix (Fin 4) (Fin 4) F := fun v ↦
    matA13AddA01 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
  refine finrank_derivation_of_matrix_equiv toVec ofVec
    (fun v ↦ by rw [mem_derivationMatrixSubmodule_algA13AddA01_iff_ring]; simp [ofVec])
    (fun M hM ↦ ?_) (fun v ↦ by ext i; fin_cases i <;> rfl)
  obtain ⟨h01, h03, h21, h23, h31, h00, h11, h02⟩ :=
    (mem_derivationMatrixSubmodule_algA13AddA01_iff h2).mp hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ofVec, toVec, h01, h03, h21, h23, h31, h00, h11, h02]

end Dim4A13AddA01

section Dim4A12AddA12

/-- Derivation matrix template for `AlgA12AddA12 R` (Theorem 3.3 (C)). -/
def matA12AddA12 {R : Type*} [CommRing R] (d11 d21 d23 d33 d41 d43 : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => d11 | 0, 1 => 0       | 0, 2 => 0   | 0, 3 => 0
    | 1, 0 => d21 | 1, 1 => 2 * d11 | 1, 2 => d23 | 1, 3 => 0
    | 2, 0 => 0   | 2, 1 => 0       | 2, 2 => d33 | 2, 3 => 0
    | 3, 0 => d41 | 3, 1 => 0       | 3, 2 => d43 | 3, 3 => 2 * d33

@[simp] theorem matA12AddA12_apply {R : Type*} [CommRing R]
    (d11 d21 d23 d33 d41 d43 : R) (i j : Fin 4) :
    matA12AddA12 d11 d21 d23 d33 d41 d43 i j = match i, j with
      | 0, 0 => d11 | 0, 1 => 0       | 0, 2 => 0   | 0, 3 => 0
      | 1, 0 => d21 | 1, 1 => 2 * d11 | 1, 2 => d23 | 1, 3 => 0
      | 2, 0 => 0   | 2, 1 => 0       | 2, 2 => d33 | 2, 3 => 0
      | 3, 0 => d41 | 3, 1 => 0       | 3, 2 => d43 | 3, 3 => 2 * d33 := (rfl)

/-- Over any commutative ring `R`, `M : Matrix (Fin 4) (Fin 4) R` represents a derivation of
`AlgA12AddA12 R` in `stdBasis R (a12AddA12Mul R)` iff
`M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 1 3 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧
M 2 3 = 0 ∧ M 3 1 = 0 ∧ M 1 1 = 2 * M 0 0 ∧ M 3 3 = 2 * M 2 2`. -/
theorem mem_derivationMatrixSubmodule_algA12AddA12_iff {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis R (a12AddA12Mul R)) ↔
      M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 1 3 = 0 ∧ M 2 0 = 0 ∧
        M 2 1 = 0 ∧ M 2 3 = 0 ∧ M 3 1 = 0 ∧ M 1 1 = 2 * M 0 0 ∧ M 3 3 = 2 * M 2 2 := by
  rw [mem_derivationMatrixSubmodule_stdBasis_iff]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      fun ⟨h01, h02, h03, h13, h20, h21, h23, h31, h11, h33⟩ i j k ↦ ?_⟩
  · simpa [Fin.sum_univ_four] using h 0 0 0
  · simpa [Fin.sum_univ_four] using (h 0 2 1).symm
  · simpa [Fin.sum_univ_four] using h 2 2 0
  · simpa [Fin.sum_univ_four] using h 2 2 1
  · simpa [Fin.sum_univ_four] using (h 0 2 3).symm
  · simpa [Fin.sum_univ_four] using h 0 0 2
  · simpa [Fin.sum_univ_four] using h 2 2 2
  · simpa [Fin.sum_univ_four] using h 0 0 3
  · have h0 : M 1 1 = M 0 0 + M 0 0 := by simpa [Fin.sum_univ_four] using h 0 0 1
    rw [h0]; ring
  · have h0 : M 3 3 = M 2 2 + M 2 2 := by simpa [Fin.sum_univ_four] using h 2 2 3
    rw [h0]; ring
  · fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, h01, h02, h03, h13, h20, h21, h23, h31, h11, h33] <;> ring

/-- Parametric matrix characterization of derivations of `AlgA12AddA12 R`. -/
theorem mem_derivationMatrixSubmodule_algA12AddA12_iff_exists {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis R (a12AddA12Mul R)) ↔
      ∃ d11 d21 d23 d33 d41 d43 : R, M = matA12AddA12 d11 d21 d23 d33 d41 d43 := by
  rw [mem_derivationMatrixSubmodule_algA12AddA12_iff]
  refine ⟨fun ⟨h01, h02, h03, h13, h20, h21, h23, h31, h11, h33⟩ ↦
      ⟨M 0 0, M 1 0, M 1 2, M 2 2, M 3 0, M 3 2, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h01, h02, h03, h13, h20, h21, h23, h31, h11, h33]
  · rintro ⟨d11, d21, d23, d33, d41, d43, rfl⟩; simp

/-- Every matrix `matA12AddA12 ...` belongs to the Lie subalgebra
`NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a12AddA12Mul R))`. -/
theorem matA12AddA12_mem_derivationMatrixSubalgebra {R : Type*} [CommRing R]
    (d11 d21 d23 d33 d41 d43 : R) :
    matA12AddA12 d11 d21 d23 d33 d41 d43 ∈
      NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a12AddA12Mul R)) := by
  rw [NonAssocAlg.mem_derivationMatrixSubalgebra_iff,
    ← NonAssocAlg.mem_derivationMatrixSubmodule_iff]
  exact mem_derivationMatrixSubmodule_algA12AddA12_iff_exists.mpr
    ⟨d11, d21, d23, d33, d41, d43, rfl⟩

/-- Over any field `F`, `dim_F Der(AlgA12AddA12 F) = 6`. -/
theorem finrank_derivationLieAlgebra_algA12AddA12 (F : Type*) [Field F] :
    Module.finrank F (TauCeti.derivationLieAlgebra F (AlgA12AddA12 F)) = 6 := by
  let toVec : Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin 6 → F) :=
    { toFun := fun M i ↦ match i with
        | 0 => M 0 0 | 1 => M 1 0 | 2 => M 1 2 | 3 => M 2 2 | 4 => M 3 0 | 5 => M 3 2
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let ofVec : (Fin 6 → F) → Matrix (Fin 4) (Fin 4) F := fun v ↦
    matA12AddA12 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  refine finrank_derivation_of_matrix_equiv toVec ofVec
    (fun v ↦ mem_derivationMatrixSubmodule_algA12AddA12_iff_exists.mpr
      ⟨v 0, v 1, v 2, v 3, v 4, v 5, rfl⟩)
    (fun M hM ↦ ?_) (fun v ↦ by ext i; fin_cases i <;> rfl)
  obtain ⟨h01, h02, h03, h13, h20, h21, h23, h31, h11, h33⟩ :=
    mem_derivationMatrixSubmodule_algA12AddA12_iff.mp hM
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ofVec, toVec, h01, h02, h03, h13, h20, h21, h23, h31, h11, h33]

end Dim4A12AddA12

section Dim4A14

/-- Derivation matrix template for `AlgA14 R` (Theorem 3.3 (D)). -/
def matA14 {R : Type*} [CommRing R] (d33 d44 d31 d21 d23 d41 d43 : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => d44 - d33       | 0, 1 => 0       | 0, 2 => 0   | 0, 3 => 0
    | 1, 0 => d21             | 1, 1 => 2 * d44 - 2 * d33 | 1, 2 => d23 | 1, 3 => 0
    | 2, 0 => d31             | 2, 1 => 0       | 2, 2 => d33 | 2, 3 => 0
    | 3, 0 => d41             | 3, 1 => 2 * d31 | 3, 2 => d43 | 3, 3 => d44

@[simp] theorem matA14_apply {R : Type*} [CommRing R]
    (d33 d44 d31 d21 d23 d41 d43 : R) (i j : Fin 4) :
    matA14 d33 d44 d31 d21 d23 d41 d43 i j = match i, j with
      | 0, 0 => d44 - d33       | 0, 1 => 0       | 0, 2 => 0   | 0, 3 => 0
      | 1, 0 => d21             | 1, 1 => 2 * d44 - 2 * d33 | 1, 2 => d23 | 1, 3 => 0
      | 2, 0 => d31             | 2, 1 => 0       | 2, 2 => d33 | 2, 3 => 0
      | 3, 0 => d41             | 3, 1 => 2 * d31 | 3, 2 => d43 | 3, 3 => d44 := (rfl)

/-- Characteristic-free coordinate criterion for `NonAssocAlg.derivationMatrixSubmodule` of
`AlgA14 R`. -/
theorem mem_derivationMatrixSubmodule_algA14_iff_ring {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis R (a14Mul R)) ↔
      M 0 1 = 0 ∧ M 0 3 = 0 ∧ M 2 1 = 0 ∧ M 2 3 = 0 ∧ M 1 3 = M 0 2 ∧ 2 * M 0 2 = 0 ∧
        M 0 0 = M 3 3 - M 2 2 ∧ M 1 1 = 2 * M 3 3 - 2 * M 2 2 ∧ M 3 1 = 2 * M 2 0 := by
  rw [mem_derivationMatrixSubmodule_stdBasis_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h01, h03, h21, h23, h13, h2m, h00, h11, h31⟩ i j k ↦ ?_⟩
  · have ha1 : M 1 1 = M 0 0 + M 0 0 := by simpa [Fin.sum_univ_four] using h 0 0 1
    have ha3 : M 3 1 = M 2 0 + M 2 0 := by simpa [Fin.sum_univ_four] using h 0 0 3
    have hb3 : M 3 3 = M 0 0 + M 2 2 := by simpa [Fin.sum_univ_four] using h 0 2 3
    have hc3 : 0 = M 0 2 + M 0 2 := by simpa [Fin.sum_univ_four] using h 2 2 3
    have h00' : M 0 0 = M 3 3 - M 2 2 := eq_sub_of_add_eq hb3.symm
    have h11' : M 1 1 = 2 * M 3 3 - 2 * M 2 2 := by rw [ha1, h00']; ring
    have h31' : M 3 1 = 2 * M 2 0 := by rw [ha3]; ring
    have h2m' : 2 * M 0 2 = 0 := by
      rw [show (2 : R) * M 0 2 = M 0 2 + M 0 2 by ring]; exact hc3.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, h2m', h00', h11', h31'⟩
    · simpa [Fin.sum_univ_four] using h 0 0 0
    · simpa [Fin.sum_univ_four] using h 0 2 0
    · simpa [Fin.sum_univ_four] using h 0 0 2
    · simpa [Fin.sum_univ_four] using h 0 2 2
    · simpa [Fin.sum_univ_four] using h 0 2 1
  · have h2m' : 0 = M 0 2 + M 0 2 := by rw [← h2m]; ring
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        a14Mul_apply, Pi.single_eq_same, Pi.single_eq_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add,
        h01, h03, h21, h23, h13, h00, h11, h31] <;>
      { first | ring1 | exact h2m' }

/-- Over a field `F` with `(2 : F) ≠ 0`, `M : Matrix (Fin 4) (Fin 4) F` represents a derivation of
`AlgA14 F` in `stdBasis F (a14Mul F)` iff
`M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 1 3 = 0 ∧ M 2 1 = 0 ∧ M 2 3 = 0 ∧
M 0 0 = M 3 3 - M 2 2 ∧ M 1 1 = 2 * M 3 3 - 2 * M 2 2 ∧ M 3 1 = 2 * M 2 0`. -/
theorem mem_derivationMatrixSubmodule_algA14_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin 4) (Fin 4) F} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis F (a14Mul F)) ↔
      M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 1 3 = 0 ∧ M 2 1 = 0 ∧ M 2 3 = 0 ∧
        M 0 0 = M 3 3 - M 2 2 ∧ M 1 1 = 2 * M 3 3 - 2 * M 2 2 ∧ M 3 1 = 2 * M 2 0 := by
  rw [mem_derivationMatrixSubmodule_algA14_iff_ring]
  refine ⟨fun ⟨h01, h03, h21, h23, h13, h2m, h00, h11, h31⟩ ↦ ?_,
      fun ⟨h01, h02, h03, h13, h21, h23, h00, h11, h31⟩ ↦
        ⟨h01, h03, h21, h23, by rw [h13, h02], by rw [h02, mul_zero], h00, h11, h31⟩⟩
  have h02 : M 0 2 = 0 := (mul_eq_zero.mp h2m).resolve_left h2
  exact ⟨h01, h02, h03, by rw [h13, h02], h21, h23, h00, h11, h31⟩

/-- Parametric matrix characterization of derivations of `AlgA14 F` when `(2 : F) ≠ 0`. -/
theorem mem_derivationMatrixSubmodule_algA14_iff_exists {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin 4) (Fin 4) F} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis F (a14Mul F)) ↔
      ∃ d33 d44 d31 d21 d23 d41 d43 : F, M = matA14 d33 d44 d31 d21 d23 d41 d43 := by
  rw [mem_derivationMatrixSubmodule_algA14_iff h2]
  refine ⟨fun ⟨h01, h02, h03, h13, h21, h23, h00, h11, h31⟩ ↦
      ⟨M 2 2, M 3 3, M 2 0, M 1 0, M 1 2, M 3 0, M 3 2, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h01, h02, h03, h13, h21, h23, h00, h11, h31]
  · rintro ⟨d33, d44, d31, d21, d23, d41, d43, rfl⟩; simp

/-- Every matrix `matA14 ...` belongs to the Lie subalgebra
`NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a14Mul R))`. -/
theorem matA14_mem_derivationMatrixSubalgebra {R : Type*} [CommRing R]
    (d33 d44 d31 d21 d23 d41 d43 : R) :
    matA14 d33 d44 d31 d21 d23 d41 d43 ∈
      NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a14Mul R)) := by
  rw [NonAssocAlg.mem_derivationMatrixSubalgebra_iff,
    ← NonAssocAlg.mem_derivationMatrixSubmodule_iff,
    mem_derivationMatrixSubmodule_algA14_iff_ring]
  simp

/-- Over any field `F` with `(2 : F) ≠ 0`, `dim_F Der(AlgA14 F) = 7`. -/
theorem finrank_derivationLieAlgebra_algA14 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    Module.finrank F (TauCeti.derivationLieAlgebra F (AlgA14 F)) = 7 := by
  let toVec : Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin 7 → F) :=
    { toFun := fun M i ↦ match i with
        | 0 => M 2 2 | 1 => M 3 3 | 2 => M 2 0 | 3 => M 1 0
        | 4 => M 1 2 | 5 => M 3 0 | 6 => M 3 2
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let ofVec : (Fin 7 → F) → Matrix (Fin 4) (Fin 4) F := fun v ↦
    matA14 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  refine finrank_derivation_of_matrix_equiv toVec ofVec
    (fun v ↦ by rw [mem_derivationMatrixSubmodule_algA14_iff_ring]; simp [ofVec])
    (fun M hM ↦ ?_) (fun v ↦ by ext i; fin_cases i <;> rfl)
  obtain ⟨h01, h02, h03, h13, h21, h23, h00, h11, h31⟩ :=
    (mem_derivationMatrixSubmodule_algA14_iff h2).mp hM
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ofVec, toVec, h01, h02, h03, h13, h21, h23, h00, h11, h31]

end Dim4A14

section Dim4A24

/-- Derivation matrix template for `AlgA24 R` (Theorem 3.3 (E)). -/
def matA24 {R : Type*} [CommRing R] (d11 d21 d31 d41 d23 d24 d44 : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => d11 | 0, 1 => 0       | 0, 2 => -d41          | 0, 3 => -d31
    | 1, 0 => d21 | 1, 1 => 2 * d11 | 1, 2 => d23           | 1, 3 => d24
    | 2, 0 => d31 | 2, 1 => 0       | 2, 2 => 2 * d11 - d44 | 2, 3 => 0
    | 3, 0 => d41 | 3, 1 => 0       | 3, 2 => 0             | 3, 3 => d44

@[simp] theorem matA24_apply {R : Type*} [CommRing R]
    (d11 d21 d31 d41 d23 d24 d44 : R) (i j : Fin 4) :
    matA24 d11 d21 d31 d41 d23 d24 d44 i j = match i, j with
      | 0, 0 => d11 | 0, 1 => 0       | 0, 2 => -d41          | 0, 3 => -d31
      | 1, 0 => d21 | 1, 1 => 2 * d11 | 1, 2 => d23           | 1, 3 => d24
      | 2, 0 => d31 | 2, 1 => 0       | 2, 2 => 2 * d11 - d44 | 2, 3 => 0
      | 3, 0 => d41 | 3, 1 => 0       | 3, 2 => 0             | 3, 3 => d44 := (rfl)

/-- Characteristic-free coordinate criterion for `NonAssocAlg.derivationMatrixSubmodule` of
`AlgA24 R`. -/
theorem mem_derivationMatrixSubmodule_algA24_iff_ring {R : Type*} [CommRing R]
    {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis R (a24Mul R)) ↔
      M 0 1 = 0 ∧ M 2 1 = 0 ∧ M 3 1 = 0 ∧ M 1 1 = 2 * M 0 0 ∧
        M 2 2 = 2 * M 0 0 - M 3 3 ∧ M 0 2 = -M 3 0 ∧ M 0 3 = -M 2 0 ∧
        2 * M 3 2 = 0 ∧ 2 * M 2 3 = 0 := by
  rw [mem_derivationMatrixSubmodule_stdBasis_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h01, h21, h31, h11, h22, h02, h03, h32, h23⟩ i j k ↦ ?_⟩
  · have ha1 : M 1 1 = M 0 0 + M 0 0 := by simpa [Fin.sum_univ_four] using h 0 0 1
    have hb1 : 0 = M 3 0 + M 0 2 := by simpa [Fin.sum_univ_four] using h 0 2 1
    have hc1 : 0 = M 2 0 + M 0 3 := by simpa [Fin.sum_univ_four] using h 0 3 1
    have hd1 : 0 = M 3 2 + M 3 2 := by simpa [Fin.sum_univ_four] using h 2 2 1
    have he1 : 0 = M 2 3 + M 2 3 := by simpa [Fin.sum_univ_four] using h 3 3 1
    have hf1 : M 1 1 = M 2 2 + M 3 3 := by simpa [Fin.sum_univ_four] using h 2 3 1
    have h11' : M 1 1 = 2 * M 0 0 := by rw [ha1]; ring
    have h22' : M 2 2 = 2 * M 0 0 - M 3 3 := eq_sub_of_add_eq (by rw [← h11']; exact hf1.symm)
    have h02' : M 0 2 = -M 3 0 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hb1.symm)
    have h03' : M 0 3 = -M 2 0 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hc1.symm)
    have h32' : 2 * M 3 2 = 0 := by
      rw [show (2 : R) * M 3 2 = M 3 2 + M 3 2 by ring]; exact hd1.symm
    have h23' : 2 * M 2 3 = 0 := by
      rw [show (2 : R) * M 2 3 = M 2 3 + M 2 3 by ring]; exact he1.symm
    refine ⟨?_, ?_, ?_, h11', h22', h02', h03', h32', h23'⟩
    · simpa [Fin.sum_univ_four] using h 0 0 0
    · simpa [Fin.sum_univ_four] using h 0 0 2
    · simpa [Fin.sum_univ_four] using h 0 0 3
  · have h32' : 0 = M 3 2 + M 3 2 := by rw [← h32]; ring
    have h23' : 0 = M 2 3 + M 2 3 := by rw [← h23]; ring
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        a24Mul_apply, Pi.single_eq_same, Pi.single_eq_of_ne, ne_eq, Fin.reduceEq,
        not_false_eq_true, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add,
        h01, h21, h31, h11, h22, h02, h03] <;>
      { first | ring1 | exact h32' | exact h23' }

/-- Over a field `F` with `(2 : F) ≠ 0`, `M : Matrix (Fin 4) (Fin 4) F` represents a derivation of
`AlgA24 F` in `stdBasis F (a24Mul F)` iff
`M 0 1 = 0 ∧ M 2 1 = 0 ∧ M 3 1 = 0 ∧ M 2 3 = 0 ∧ M 3 2 = 0 ∧
M 1 1 = 2 * M 0 0 ∧ M 2 2 = 2 * M 0 0 - M 3 3 ∧ M 0 2 = -M 3 0 ∧ M 0 3 = -M 2 0`. -/
theorem mem_derivationMatrixSubmodule_algA24_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin 4) (Fin 4) F} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis F (a24Mul F)) ↔
      M 0 1 = 0 ∧ M 2 1 = 0 ∧ M 3 1 = 0 ∧ M 2 3 = 0 ∧ M 3 2 = 0 ∧
        M 1 1 = 2 * M 0 0 ∧ M 2 2 = 2 * M 0 0 - M 3 3 ∧ M 0 2 = -M 3 0 ∧ M 0 3 = -M 2 0 := by
  rw [mem_derivationMatrixSubmodule_algA24_iff_ring]
  refine ⟨fun ⟨h01, h21, h31, h11, h22, h02, h03, h32, h23⟩ ↦ ?_,
      fun ⟨h01, h21, h31, h23, h32, h11, h22, h02, h03⟩ ↦
        ⟨h01, h21, h31, h11, h22, h02, h03, by rw [h32, mul_zero], by rw [h23, mul_zero]⟩⟩
  exact ⟨h01, h21, h31, (mul_eq_zero.mp h23).resolve_left h2,
    (mul_eq_zero.mp h32).resolve_left h2, h11, h22, h02, h03⟩

/-- Parametric matrix characterization of derivations of `AlgA24 F` when `(2 : F) ≠ 0`. -/
theorem mem_derivationMatrixSubmodule_algA24_iff_exists {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {M : Matrix (Fin 4) (Fin 4) F} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule (stdBasis F (a24Mul F)) ↔
      ∃ d11 d21 d31 d41 d23 d24 d44 : F, M = matA24 d11 d21 d31 d41 d23 d24 d44 := by
  rw [mem_derivationMatrixSubmodule_algA24_iff h2]
  refine ⟨fun ⟨h01, h21, h31, h23, h32, h11, h22, h02, h03⟩ ↦
      ⟨M 0 0, M 1 0, M 2 0, M 3 0, M 1 2, M 1 3, M 3 3, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h01, h21, h31, h23, h32, h11, h22, h02, h03]
  · rintro ⟨d11, d21, d31, d41, d23, d24, d44, rfl⟩; simp

/-- Every matrix `matA24 ...` belongs to the Lie subalgebra
`NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a24Mul R))`. -/
theorem matA24_mem_derivationMatrixSubalgebra {R : Type*} [CommRing R]
    (d11 d21 d31 d41 d23 d24 d44 : R) :
    matA24 d11 d21 d31 d41 d23 d24 d44 ∈
      NonAssocAlg.derivationMatrixSubalgebra (stdBasis R (a24Mul R)) := by
  rw [NonAssocAlg.mem_derivationMatrixSubalgebra_iff,
    ← NonAssocAlg.mem_derivationMatrixSubmodule_iff,
    mem_derivationMatrixSubmodule_algA24_iff_ring]
  simp

/-- Over any field `F` with `(2 : F) ≠ 0`, `dim_F Der(AlgA24 F) = 7`. -/
theorem finrank_derivationLieAlgebra_algA24 {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    Module.finrank F (TauCeti.derivationLieAlgebra F (AlgA24 F)) = 7 := by
  let toVec : Matrix (Fin 4) (Fin 4) F →ₗ[F] (Fin 7 → F) :=
    { toFun := fun M i ↦ match i with
        | 0 => M 0 0 | 1 => M 1 0 | 2 => M 2 0 | 3 => M 3 0
        | 4 => M 1 2 | 5 => M 1 3 | 6 => M 3 3
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let ofVec : (Fin 7 → F) → Matrix (Fin 4) (Fin 4) F := fun v ↦
    matA24 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  refine finrank_derivation_of_matrix_equiv toVec ofVec
    (fun v ↦ by rw [mem_derivationMatrixSubmodule_algA24_iff_ring]; simp [ofVec])
    (fun M hM ↦ ?_) (fun v ↦ by ext i; fin_cases i <;> rfl)
  obtain ⟨h01, h21, h31, h23, h32, h11, h22, h02, h03⟩ :=
    (mem_derivationMatrixSubmodule_algA24_iff h2).mp hM
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ofVec, toVec, h01, h21, h31, h23, h32, h11, h22, h02, h03]

end Dim4A24

end Papers.arxiv_2504_15064

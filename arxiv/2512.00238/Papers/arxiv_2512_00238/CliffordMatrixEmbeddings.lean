module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. T. Cavalcanti, J. M. Hoff da Silva, "A
   unified approach to spinor duals via Clifford algebras and $G_Ω$ groups", arXiv:2512.00238
   (v1), https://arxiv.org/abs/2512.00238v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.CliffordAlgebra.BottPeriodicity
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Neg
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.ThreeOne
public import Papers.arxiv_2512_00238.DualMappingGroups
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Section 4 Matrix Embeddings, Isomorphisms, and `tikzcd` Analysis

Formalization of the Clifford algebra matrix isomorphisms, matrix group embeddings (Equations (9)
and (10)), and complete analysis of the `tikzcd` diagram from Section 4 of
Cavalcanti and Hoff da Silva (`arXiv:2512.00238v1`).

## Main declarations

* `Papers.arxiv_2512_00238.cliffordOneThreeEquivQuaternionMatrix` and
  `Papers.arxiv_2512_00238.cliffordOneThreeUnitsEquivGL2H`: the `ℝ`-algebra isomorphism
  `Cl(1,3) ≃ₐ[ℝ] M_2(ℍ)` and unit group isomorphism `Cl(1,3)ˣ ≃* GL(2, ℍ)` (Theorem 4.1).
* `Papers.arxiv_2512_00238.quaternionToMatrixTwoC`,
  `Papers.arxiv_2512_00238.matrixTwoHToMatrixFourC`, and
  `Papers.arxiv_2512_00238.gl2HToGL4C`: the canonical embeddings `ℍ →ₐ[ℝ] M_2(ℂ)`,
  `M_2(ℍ) →ₐ[ℝ] M_4(ℂ)`, and `GL(2, ℍ) →* GL(4, ℂ)` (Equation (9)).
* `Papers.arxiv_2512_00238.cliffordOneThreeEvenEquivMatrixTwoC` and
  `Papers.arxiv_2512_00238.cliffordOneThreeEvenUnitsEquivGL2C`: the `ℝ`-algebra isomorphism
  `Cl⁺(1,3) ≃ₐ[ℝ] M_2(ℂ)` and unit group isomorphism `(Cl⁺(1,3))ˣ ≃* GL(2, ℂ)` (Corollary 4.1).
* `Papers.arxiv_2512_00238.complexToQuaternion`, `matrixTwoCToMatrixTwoH`, `gl2CToGL2H`,
  `blockDiagEmbed`, `gl2CToGL4C`, `sl2CToGL2C`, `spinOneThreeEquivSL2C`,
  `spinToEvenUnitsOneThree`, `evenUnitsToCliffordUnitsOneThree`,
  `cliffordEvenMatrixTwoCToMatrixTwoH`, and `cliffordEvenGL2CToGL2H`: the Section 4 `tikzcd` maps,
  commutation of the lower square, bottom triangle, and compatible upper-left square, and universal
  non-commutativity results for entrywise `f : ℂ →ₐ[ℝ] ℍ[ℝ]` on both the upper-left square and
  the right-hand triangle.

## Source correspondence

* Section 4, Theorem 4.1 isomorphism content (`dual_TCAM_arxiv.tex:543`):
  `cliffordOneThreeEquivQuaternionMatrix`, `cliffordOneThreeUnitsEquivGL2H`,
  `cliffordOneThreeUnits_subgroup_injective`.
* Equation (9) (`dual_TCAM_arxiv.tex:547–557`): `quaternionToMatrixTwoC`,
  `matrixTwoHToMatrixFourC`, `gl2HToGL4C`.
* Corollary 4.1 isomorphism content (`dual_TCAM_arxiv.tex:562–568`):
  `cliffordOneThreeEvenEquivMatrixTwoC`, `cliffordOneThreeEvenUnitsEquivGL2C`.
* Section 4 `tikzcd` & Equation (10) (`dual_TCAM_arxiv.tex:570–586`):
  `complexToQuaternion`, `matrixTwoCToMatrixTwoH`, `gl2CToGL2H`, `blockDiagEmbed`, `gl2CToGL4C`,
  `sl2CToGL2C`, `spinOneThreeEquivSL2C`, `cliffordEvenMatrixTwoCToMatrixTwoH`,
  `cliffordEvenGL2CToGL2H`, `tikzcd_upper_left_square_commutes`,
  `tikzcd_upper_left_square_not_commute_forall_algHom`, `tikzcd_upper_left_square_not_commute`,
  `tikzcd_triangle_not_commute_forall_algHom`, `tikzcd_triangle_not_commute`,
  `tikzcd_compatible_right_triangle_not_commute`, `tikzcd_bottom_square_commutes`,
  `tikzcd_bottom_triangle_commutes`.

## Formalization notes

See `Papers/arxiv_2512_00238/README.md` (`## Formalization Notes`) regarding:
1. Non-commutativity of the right-hand triangle `GL(2, ℂ) ↪ GL(2, ℍ) ↪ GL(4, ℂ)` vs `gl2CToGL4C`
   (`tikzcd_triangle_not_commute_forall_algHom`, `tikzcd_compatible_right_triangle_not_commute`).
2. Non-commutativity of the upper-left `tikzcd` square under any entrywise `f : ℂ →ₐ[ℝ] ℍ[ℝ]`
   (`tikzcd_upper_left_square_not_commute_forall_algHom`) versus the compatible embedding
   `cliffordEvenGL2CToGL2H` (`tikzcd_upper_left_square_commutes`).
-/

public section

namespace Papers.arxiv_2512_00238

open CliffordAlgebra Complex Matrix TauCeti
open scoped Matrix Quaternion TensorProduct

/-! ### `Cl(1,3) ≃ₐ[ℝ] M_2(ℍ)` and `Cl(1,3)ˣ ≃* GL(2, ℍ)` (Theorem 4.1) -/

/-- `Cl(1,3)` is isomorphic as an `ℝ`-algebra to `M_2(ℍ)`, constructed via hyperbolic Bott
periodicity `Cl(1,3) ≃ₐ[ℝ] Cl(0,2) ⊗ M_2(ℝ)` and `Cl(0,2) ≃ₐ[ℝ] ℍ`. -/
noncomputable def cliffordOneThreeEquivQuaternionMatrix :
    CliffordAlgebra (realCliffordForm 1 3) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  (realCliffordBottEquiv 0 2).trans <|
    (Algebra.TensorProduct.congr realCliffordZeroTwoEquivQuaternion
      (AlgEquiv.refl : Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ] _)).trans <|
      (matrixEquivTensor (Fin 2) ℝ ℍ[ℝ]).symm

/-- Definition of `cliffordOneThreeEquivQuaternionMatrix`. -/
theorem cliffordOneThreeEquivQuaternionMatrix_def :
    cliffordOneThreeEquivQuaternionMatrix =
      (realCliffordBottEquiv 0 2).trans
        ((Algebra.TensorProduct.congr realCliffordZeroTwoEquivQuaternion
          (AlgEquiv.refl : Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ] _)).trans
          (matrixEquivTensor (Fin 2) ℝ ℍ[ℝ]).symm) := by rfl

/-- The group of units `Cl(1,3)ˣ` is isomorphic to `GL(2, ℍ)`. -/
noncomputable def cliffordOneThreeUnitsEquivGL2H :
    (CliffordAlgebra (realCliffordForm 1 3))ˣ ≃* Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ] :=
  Units.mapEquiv cliffordOneThreeEquivQuaternionMatrix.toRingEquiv

/-- Definition of `cliffordOneThreeUnitsEquivGL2H`. -/
theorem cliffordOneThreeUnitsEquivGL2H_def :
    cliffordOneThreeUnitsEquivGL2H =
      Units.mapEquiv cliffordOneThreeEquivQuaternionMatrix.toRingEquiv := by rfl

/-- Every subgroup `G ≤ Cl(1,3)ˣ` embeds injectively into `GL(2, ℍ)`. -/
theorem cliffordOneThreeUnits_subgroup_injective
    (G : Subgroup (CliffordAlgebra (realCliffordForm 1 3))ˣ) :
    Function.Injective
      (cliffordOneThreeUnitsEquivGL2H.toMonoidHom.comp G.subtype) :=
  cliffordOneThreeUnitsEquivGL2H.injective.comp (Subgroup.subtype_injective G)

/-! ### Equation (9): Embeddings `ℍ ↪ M_2(ℂ)`, `M_2(ℍ) ↪ M_4(ℂ)`, and `GL(2, ℍ) ↪ GL(4, ℂ)` -/

/-- The standard `ℝ`-algebra embedding `ℍ →ₐ[ℝ] M_2(ℂ)` sending
`q = a + b i + c j + d k` to `[[a + i b, c + i d], [-c + i d, a - i b]]` (Equation (9)). -/
noncomputable def quaternionToMatrixTwoC : ℍ[ℝ] →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q :=
    matTwo ((q.re : ℂ) + (q.imI : ℂ) * I) ((q.imJ : ℂ) + (q.imK : ℂ) * I)
      (-(q.imJ : ℂ) + (q.imK : ℂ) * I) ((q.re : ℂ) - (q.imI : ℂ) * I)
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;>
      simp <;> ring
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one]

/-- Definition of `quaternionToMatrixTwoC`. -/
theorem quaternionToMatrixTwoC_def :
    (quaternionToMatrixTwoC : ℍ[ℝ] → Matrix (Fin 2) (Fin 2) ℂ) = fun q =>
      matTwo ((q.re : ℂ) + (q.imI : ℂ) * I) ((q.imJ : ℂ) + (q.imK : ℂ) * I)
        (-(q.imJ : ℂ) + (q.imK : ℂ) * I) ((q.re : ℂ) - (q.imI : ℂ) * I) := by rfl

/-- Formula for `quaternionToMatrixTwoC` on `q : ℍ[ℝ]`. -/
@[simp]
theorem quaternionToMatrixTwoC_apply (q : ℍ[ℝ]) :
    quaternionToMatrixTwoC q =
      matTwo ((q.re : ℂ) + (q.imI : ℂ) * I) ((q.imJ : ℂ) + (q.imK : ℂ) * I)
        (-(q.imJ : ℂ) + (q.imK : ℂ) * I) ((q.re : ℂ) - (q.imI : ℂ) * I) := by rfl

/-- `quaternionToMatrixTwoC` is injective. -/
theorem quaternionToMatrixTwoC_injective : Function.Injective quaternionToMatrixTwoC := by
  intro p q h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp only [quaternionToMatrixTwoC_apply, matTwo_apply_zero_zero,
    matTwo_apply_zero_one] at h00 h01
  have hre := congrArg Complex.re h00
  have himI := congrArg Complex.im h00
  have himJ := congrArg Complex.re h01
  have himK := congrArg Complex.im h01
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre himI himJ himK
  exact QuaternionAlgebra.ext hre himI himJ himK

/-- The induced `ℝ`-algebra embedding `M_2(ℍ) →ₐ[ℝ] M_4(ℂ)` of Equation (9). -/
noncomputable def matrixTwoHToMatrixFourC :
    Matrix (Fin 2) (Fin 2) ℍ[ℝ] →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun A :=
    blockFour (quaternionToMatrixTwoC (A 0 0)) (quaternionToMatrixTwoC (A 0 1))
      (quaternionToMatrixTwoC (A 1 0)) (quaternionToMatrixTwoC (A 1 1))
  map_one' := by
    rw [blockFour_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    rw [blockFour_mul]
    have h00 : quaternionToMatrixTwoC ((A * B) 0 0) =
        quaternionToMatrixTwoC (A 0 0) * quaternionToMatrixTwoC (B 0 0) +
          quaternionToMatrixTwoC (A 0 1) * quaternionToMatrixTwoC (B 1 0) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul]
    have h01 : quaternionToMatrixTwoC ((A * B) 0 1) =
        quaternionToMatrixTwoC (A 0 0) * quaternionToMatrixTwoC (B 0 1) +
          quaternionToMatrixTwoC (A 0 1) * quaternionToMatrixTwoC (B 1 1) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul]
    have h10 : quaternionToMatrixTwoC ((A * B) 1 0) =
        quaternionToMatrixTwoC (A 1 0) * quaternionToMatrixTwoC (B 0 0) +
          quaternionToMatrixTwoC (A 1 1) * quaternionToMatrixTwoC (B 1 0) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul]
    have h11 : quaternionToMatrixTwoC ((A * B) 1 1) =
        quaternionToMatrixTwoC (A 1 0) * quaternionToMatrixTwoC (B 0 1) +
          quaternionToMatrixTwoC (A 1 1) * quaternionToMatrixTwoC (B 1 1) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_mul]
    rw [h00, h01, h10, h11]
  map_zero' := by
    rw [blockFour_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' A B := by
    rw [blockFour_add]
    simp only [Matrix.add_apply, map_add]
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one]

/-- Definition of `matrixTwoHToMatrixFourC`. -/
theorem matrixTwoHToMatrixFourC_def :
    (matrixTwoHToMatrixFourC : Matrix (Fin 2) (Fin 2) ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℂ) =
      fun A =>
        blockFour (quaternionToMatrixTwoC (A 0 0)) (quaternionToMatrixTwoC (A 0 1))
          (quaternionToMatrixTwoC (A 1 0)) (quaternionToMatrixTwoC (A 1 1)) := by rfl

/-- Formula for `matrixTwoHToMatrixFourC` on `A : M_2(ℍ)`. -/
@[simp]
theorem matrixTwoHToMatrixFourC_apply (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    matrixTwoHToMatrixFourC A =
      blockFour (quaternionToMatrixTwoC (A 0 0)) (quaternionToMatrixTwoC (A 0 1))
        (quaternionToMatrixTwoC (A 1 0)) (quaternionToMatrixTwoC (A 1 1)) := by rfl

/-- `matrixTwoHToMatrixFourC` is injective. -/
theorem matrixTwoHToMatrixFourC_injective : Function.Injective matrixTwoHToMatrixFourC := by
  intro A B h
  ext1 r c
  apply quaternionToMatrixTwoC_injective
  ext i j
  fin_cases r <;> fin_cases c <;> fin_cases i <;> fin_cases j
  · simpa using congrFun (congrFun h 0) 0
  · simpa using congrFun (congrFun h 0) 1
  · simpa using congrFun (congrFun h 1) 0
  · simpa using congrFun (congrFun h 1) 1
  · simpa using congrFun (congrFun h 0) 2
  · simpa using congrFun (congrFun h 0) 3
  · simpa using congrFun (congrFun h 1) 2
  · simpa using congrFun (congrFun h 1) 3
  · simpa using congrFun (congrFun h 2) 0
  · simpa using congrFun (congrFun h 2) 1
  · simpa using congrFun (congrFun h 3) 0
  · simpa using congrFun (congrFun h 3) 1
  · simpa using congrFun (congrFun h 2) 2
  · simpa using congrFun (congrFun h 2) 3
  · simpa using congrFun (congrFun h 3) 2
  · simpa using congrFun (congrFun h 3) 3

/-- Every matrix in the image of `matrixTwoHToMatrixFourC : M_2(ℍ) →ₐ[ℝ] M_4(ℂ)` has real
trace (`trace.im = 0`). -/
theorem matrixTwoHToMatrixFourC_trace_im (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    (matrixTwoHToMatrixFourC M).trace.im = 0 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four]

/-- The induced injective group homomorphism `GL(2, ℍ) →* GL(4, ℂ)` (Equation (9)). -/
noncomputable def gl2HToGL4C :
    Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ] →* Matrix.GeneralLinearGroup (Fin 4) ℂ :=
  Units.map matrixTwoHToMatrixFourC.toMonoidHom

/-- Definition of `gl2HToGL4C`. -/
theorem gl2HToGL4C_def :
    gl2HToGL4C = Units.map matrixTwoHToMatrixFourC.toMonoidHom := by rfl

/-- Underlying `M_4(ℂ)` matrix of `gl2HToGL4C A`. -/
@[simp]
theorem coe_gl2HToGL4C_apply (A : Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ]) :
    ((gl2HToGL4C A : Matrix.GeneralLinearGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) =
      matrixTwoHToMatrixFourC (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by rfl

/-- `gl2HToGL4C` is injective. -/
theorem gl2HToGL4C_injective : Function.Injective gl2HToGL4C := by
  intro A B h
  ext1
  exact matrixTwoHToMatrixFourC_injective (congrArg Units.val h)

/-! ### `Cl⁺(1,3) ≃ₐ[ℝ] M_2(ℂ)` and `(Cl⁺(1,3))ˣ ≃* GL(2, ℂ)` (Corollary 4.1) -/

/-- Negating the metric identifies the even subalgebras `Cl⁺(1,3) ≃ₐ[ℝ] Cl⁺(3,1)`. -/
noncomputable def cliffordOneThreeEvenEquivThreeOneEven :
    CliffordAlgebra.even (realCliffordForm 1 3) ≃ₐ[ℝ]
      CliffordAlgebra.even (realCliffordForm 3 1) :=
  (CliffordAlgebra.evenEquivEvenNeg (realCliffordForm 1 3)).trans
    (CliffordAlgebra.evenEquivOfIsometry (realCliffordFormNegIsometry 1 3))

/-- Definition of `cliffordOneThreeEvenEquivThreeOneEven`. -/
theorem cliffordOneThreeEvenEquivThreeOneEven_def :
    cliffordOneThreeEvenEquivThreeOneEven =
      (CliffordAlgebra.evenEquivEvenNeg (realCliffordForm 1 3)).trans
        (CliffordAlgebra.evenEquivOfIsometry (realCliffordFormNegIsometry 1 3)) := by rfl

/-- The even subalgebra `Cl⁺(1,3)` is isomorphic as an `ℝ`-algebra to `M_2(ℂ)`. -/
noncomputable def cliffordOneThreeEvenEquivMatrixTwoC :
    CliffordAlgebra.even (realCliffordForm 1 3) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  cliffordOneThreeEvenEquivThreeOneEven.trans realCliffordThreeOneEvenEquivComplexMatrix

/-- Definition of `cliffordOneThreeEvenEquivMatrixTwoC`. -/
theorem cliffordOneThreeEvenEquivMatrixTwoC_def :
    cliffordOneThreeEvenEquivMatrixTwoC =
      cliffordOneThreeEvenEquivThreeOneEven.trans
        realCliffordThreeOneEvenEquivComplexMatrix := by rfl

/-- The group of units `(Cl⁺(1,3))ˣ` is isomorphic to `GL(2, ℂ)`. -/
noncomputable def cliffordOneThreeEvenUnitsEquivGL2C :
    (CliffordAlgebra.even (realCliffordForm 1 3))ˣ ≃* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Units.mapEquiv cliffordOneThreeEvenEquivMatrixTwoC.toRingEquiv

/-- Definition of `cliffordOneThreeEvenUnitsEquivGL2C`. -/
theorem cliffordOneThreeEvenUnitsEquivGL2C_def :
    cliffordOneThreeEvenUnitsEquivGL2C =
      Units.mapEquiv cliffordOneThreeEvenEquivMatrixTwoC.toRingEquiv := by rfl

/-! ### `tikzcd` Maps, Equation (10), `Spin⁺(1,3) ≃* SL(2, ℂ)`, and Commutation Relations -/

/-- The standard `ℝ`-algebra embedding `ℂ →ₐ[ℝ] ℍ[ℝ]` sending `a + b i` to `⟨a, b, 0, 0⟩`. -/
noncomputable def complexToQuaternion : ℂ →ₐ[ℝ] ℍ[ℝ] where
  toFun z := ⟨z.re, z.im, 0, 0⟩
  map_one' := by ext <;> simp
  map_mul' z w := by (ext <;> simp); ring
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp
  commutes' r := by ext <;> simp

/-- Definition of `complexToQuaternion`. -/
theorem complexToQuaternion_def :
    (complexToQuaternion : ℂ → ℍ[ℝ]) = fun z => ⟨z.re, z.im, 0, 0⟩ := by rfl

/-- Formula for `complexToQuaternion` on `z : ℂ`. -/
@[simp]
theorem complexToQuaternion_apply (z : ℂ) :
    complexToQuaternion z = ⟨z.re, z.im, 0, 0⟩ := by rfl

/-- `complexToQuaternion` is injective. -/
theorem complexToQuaternion_injective : Function.Injective complexToQuaternion := by
  intro z w h
  apply Complex.ext
  · exact congrArg QuaternionAlgebra.re h
  · exact congrArg QuaternionAlgebra.imI h

/-- The induced `ℝ`-algebra embedding `M_2(ℂ) →ₐ[ℝ] M_2(ℍ)`. -/
noncomputable def matrixTwoCToMatrixTwoH :
    Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  complexToQuaternion.mapMatrix

/-- Definition of `matrixTwoCToMatrixTwoH`. -/
theorem matrixTwoCToMatrixTwoH_def :
    matrixTwoCToMatrixTwoH = complexToQuaternion.mapMatrix := by rfl

/-- Entrywise action of `matrixTwoCToMatrixTwoH`. -/
@[simp]
theorem matrixTwoCToMatrixTwoH_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    matrixTwoCToMatrixTwoH A i j = complexToQuaternion (A i j) := by rfl

/-- `matrixTwoCToMatrixTwoH` is injective. -/
theorem matrixTwoCToMatrixTwoH_injective : Function.Injective matrixTwoCToMatrixTwoH := by
  intro A B h
  ext i j
  exact complexToQuaternion_injective (congrFun (congrFun h i) j)

/-- The vertical embedding `GL(2, ℂ) →* GL(2, ℍ)` in the Section 4 `tikzcd` diagram. -/
noncomputable def gl2CToGL2H :
    Matrix.GeneralLinearGroup (Fin 2) ℂ →* Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ] :=
  Units.map matrixTwoCToMatrixTwoH.toMonoidHom

/-- Definition of `gl2CToGL2H`. -/
theorem gl2CToGL2H_def :
    gl2CToGL2H = Units.map matrixTwoCToMatrixTwoH.toMonoidHom := by rfl

/-- Underlying `M_2(ℍ)` matrix of `gl2CToGL2H A`. -/
@[simp]
theorem coe_gl2CToGL2H_apply (A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    ((gl2CToGL2H A : Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) =
      matrixTwoCToMatrixTwoH (A : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- `gl2CToGL2H` is injective. -/
theorem gl2CToGL2H_injective : Function.Injective gl2CToGL2H := by
  intro A B h
  ext1
  exact matrixTwoCToMatrixTwoH_injective (congrArg Units.val h)

/-- Block-diagonal embedding `ι : M_2(ℂ) →ₐ[ℂ] M_4(ℂ)`, `A ↦ diag(A, A)` (Equation (10)). -/
def blockDiagEmbed : Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun A := blockFour A 0 0 A
  map_one' := by
    rw [blockFour_one]
  map_mul' A B := by
    rw [blockFour_mul]
    simp
  map_zero' := by
    rw [blockFour_zero]
  map_add' A B := by
    rw [blockFour_add]
    simp
  commutes' z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one]

/-- Definition of `blockDiagEmbed`. -/
theorem blockDiagEmbed_def :
    (blockDiagEmbed : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 4) (Fin 4) ℂ) =
      fun A => blockFour A 0 0 A := by rfl

/-- Formula for `blockDiagEmbed` on `A : M_2(ℂ)`. -/
@[simp]
theorem blockDiagEmbed_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagEmbed A = blockFour A 0 0 A := by rfl

/-- `blockDiagEmbed` is injective. -/
theorem blockDiagEmbed_injective : Function.Injective blockDiagEmbed := by
  intro A B h
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using congrFun (congrFun h 0) 0
  · simpa using congrFun (congrFun h 0) 1
  · simpa using congrFun (congrFun h 1) 0
  · simpa using congrFun (congrFun h 1) 1

/-- The induced injective group homomorphism `GL(2, ℂ) →* GL(4, ℂ)` (Equation (10)). -/
def gl2CToGL4C :
    Matrix.GeneralLinearGroup (Fin 2) ℂ →* Matrix.GeneralLinearGroup (Fin 4) ℂ :=
  Units.map blockDiagEmbed.toMonoidHom

/-- Definition of `gl2CToGL4C`. -/
theorem gl2CToGL4C_def :
    gl2CToGL4C = Units.map blockDiagEmbed.toMonoidHom := by rfl

/-- Underlying `M_4(ℂ)` matrix of `gl2CToGL4C A`. -/
@[simp]
theorem coe_gl2CToGL4C_apply (A : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    ((gl2CToGL4C A : Matrix.GeneralLinearGroup (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ) =
      blockDiagEmbed (A : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- `gl2CToGL4C` is injective. -/
theorem gl2CToGL4C_injective : Function.Injective gl2CToGL4C := by
  intro A B h
  ext1
  exact blockDiagEmbed_injective (congrArg Units.val h)

/-- The canonical embedding `SL(2, ℂ) →* GL(2, ℂ)`. -/
def sl2CToGL2C :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →* Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Matrix.SpecialLinearGroup.toGL

/-- Definition of `sl2CToGL2C`. -/
theorem sl2CToGL2C_def :
    sl2CToGL2C = Matrix.SpecialLinearGroup.toGL := by rfl

/-- `sl2CToGL2C` is injective. -/
theorem sl2CToGL2C_injective : Function.Injective sl2CToGL2C :=
  Matrix.SpecialLinearGroup.toGL_injective

/-- `Spin⁺(1,3) ≃* SL(2, ℂ)` obtained by combining `CliffordAlgebra.realCliffordSpinGroupEquivNeg`
and `TauCeti.realSpinThreeOneEquivSpecialLinear`. -/
noncomputable def spinOneThreeEquivSL2C :
    spinGroup (realCliffordForm 1 3) ≃* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  (CliffordAlgebra.realCliffordSpinGroupEquivNeg 1 3).trans realSpinThreeOneEquivSpecialLinear

/-- Definition of `spinOneThreeEquivSL2C`. -/
theorem spinOneThreeEquivSL2C_def :
    spinOneThreeEquivSL2C =
      (CliffordAlgebra.realCliffordSpinGroupEquivNeg 1 3).trans
        realSpinThreeOneEquivSpecialLinear := by rfl

/-- Canonical embedding of `Spin⁺(1,3)` into `(Cl⁺(1,3))ˣ`. -/
def spinToEvenUnitsOneThree :
    spinGroup (realCliffordForm 1 3) →* (CliffordAlgebra.even (realCliffordForm 1 3))ˣ :=
  (CliffordAlgebra.spinGroupToEven (realCliffordForm 1 3)).toHomUnits

/-- Definition of `spinToEvenUnitsOneThree`. -/
theorem spinToEvenUnitsOneThree_def :
    spinToEvenUnitsOneThree =
      (CliffordAlgebra.spinGroupToEven (realCliffordForm 1 3)).toHomUnits := by rfl

/-- Canonical embedding of `(Cl⁺(1,3))ˣ` into `Cl(1,3)ˣ`. -/
def evenUnitsToCliffordUnitsOneThree :
    (CliffordAlgebra.even (realCliffordForm 1 3))ˣ →*
      (CliffordAlgebra (realCliffordForm 1 3))ˣ :=
  Units.map (CliffordAlgebra.even (realCliffordForm 1 3)).val.toMonoidHom

/-- Definition of `evenUnitsToCliffordUnitsOneThree`. -/
theorem evenUnitsToCliffordUnitsOneThree_def :
    evenUnitsToCliffordUnitsOneThree =
      Units.map (CliffordAlgebra.even (realCliffordForm 1 3)).val.toMonoidHom := by rfl

/-- The Clifford-compatible `ℝ`-algebra embedding `M_2(ℂ) →ₐ[ℝ] M_2(ℍ)` induced by
`M_2(ℂ) ≃ Cl⁺(1,3) ↪ Cl(1,3) ≃ M_2(ℍ)`. -/
noncomputable def cliffordEvenMatrixTwoCToMatrixTwoH :
    Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  cliffordOneThreeEquivQuaternionMatrix.toAlgHom.comp
    ((CliffordAlgebra.even (realCliffordForm 1 3)).val.comp
      cliffordOneThreeEvenEquivMatrixTwoC.symm.toAlgHom)

/-- Definition of `cliffordEvenMatrixTwoCToMatrixTwoH`. -/
theorem cliffordEvenMatrixTwoCToMatrixTwoH_def :
    cliffordEvenMatrixTwoCToMatrixTwoH =
      cliffordOneThreeEquivQuaternionMatrix.toAlgHom.comp
        ((CliffordAlgebra.even (realCliffordForm 1 3)).val.comp
          cliffordOneThreeEvenEquivMatrixTwoC.symm.toAlgHom) := by rfl

/-- `cliffordEvenMatrixTwoCToMatrixTwoH` is injective. -/
theorem cliffordEvenMatrixTwoCToMatrixTwoH_injective :
    Function.Injective cliffordEvenMatrixTwoCToMatrixTwoH :=
  cliffordOneThreeEquivQuaternionMatrix.injective.comp
    (Subtype.val_injective.comp cliffordOneThreeEvenEquivMatrixTwoC.symm.injective)

/-- The Clifford-compatible injective homomorphism `GL(2, ℂ) →* GL(2, ℍ)` making the upper-left
square of the Section 4 `tikzcd` diagram commute. -/
noncomputable def cliffordEvenGL2CToGL2H :
    Matrix.GeneralLinearGroup (Fin 2) ℂ →* Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ] :=
  Units.map cliffordEvenMatrixTwoCToMatrixTwoH.toMonoidHom

/-- Definition of `cliffordEvenGL2CToGL2H`. -/
theorem cliffordEvenGL2CToGL2H_def :
    cliffordEvenGL2CToGL2H = Units.map cliffordEvenMatrixTwoCToMatrixTwoH.toMonoidHom := by rfl

/-- `cliffordEvenGL2CToGL2H` is injective. -/
theorem cliffordEvenGL2CToGL2H_injective : Function.Injective cliffordEvenGL2CToGL2H := by
  intro A B h
  ext1
  exact cliffordEvenMatrixTwoCToMatrixTwoH_injective (congrArg Units.val h)

/-- With the Clifford-compatible embedding `cliffordEvenGL2CToGL2H`, the upper-left square of the
Section 4 `tikzcd` diagram commutes. -/
theorem tikzcd_upper_left_square_commutes
    (u : (CliffordAlgebra.even (realCliffordForm 1 3))ˣ) :
    cliffordEvenGL2CToGL2H (cliffordOneThreeEvenUnitsEquivGL2C u) =
      cliffordOneThreeUnitsEquivGL2H (evenUnitsToCliffordUnitsOneThree u) := by
  apply Units.ext
  change cliffordEvenMatrixTwoCToMatrixTwoH (cliffordOneThreeEvenEquivMatrixTwoC u.1) =
    cliffordOneThreeEquivQuaternionMatrix (u.1 : CliffordOneThree)
  rw [cliffordEvenMatrixTwoCToMatrixTwoH_def]
  change cliffordOneThreeEquivQuaternionMatrix
      ((CliffordAlgebra.even (realCliffordForm 1 3)).val
        (cliffordOneThreeEvenEquivMatrixTwoC.symm
          (cliffordOneThreeEvenEquivMatrixTwoC u.1))) =
    cliffordOneThreeEquivQuaternionMatrix (u.1 : CliffordOneThree)
  rw [AlgEquiv.symm_apply_apply, Subalgebra.coe_val]

private lemma basis_sq_zero :
    CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 0 1) *
      CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single 0 1) = 1 := by
  rw [CliffordAlgebra.ι_sq_scalar, realCliffordForm_apply_single,
    TauCeti.realCliffordWeight_of_lt (by decide), one_pow, mul_one, map_one]

private lemma basis_sq_neg {μ : Fin (1 + 3)} (hμ : 1 ≤ (μ : ℕ)) :
    CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single μ 1) *
      CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single μ 1) = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar, realCliffordForm_apply_single,
    TauCeti.realCliffordWeight_of_le hμ, one_pow, mul_one, map_neg, map_one]

private lemma basis_anticomm {μ ν : Fin (1 + 3)} (h : μ ≠ ν) :
    CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single μ 1) *
        CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single ν 1) =
      -(CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single ν 1) *
        CliffordAlgebra.ι (realCliffordForm 1 3) (Pi.single μ 1)) := by
  have hc := clifford_anticomm 1 3 (Pi.single μ 1) (Pi.single ν 1)
  have hpol : QuadraticMap.polar (realCliffordForm 1 3) (Pi.single μ 1) (Pi.single ν 1) = 0 := by
    rw [polar_realCliffordForm_single]
    simp [h]
  rw [hpol, map_zero] at hc
  exact eq_neg_of_add_eq_zero_left hc

private lemma cliffordOneThreeEquivQuaternionMatrix_ι (v : Fin (1 + 3) → ℝ) :
    cliffordOneThreeEquivQuaternionMatrix (CliffordAlgebra.ι (realCliffordForm 1 3) v) =
      (⟨0, v 1, v 2, 0⟩ : ℍ[ℝ]) •
          (matTwo (0 : ℍ[ℝ]) 1 1 0) +
        matTwo ((v 0 : ℝ) : ℍ[ℝ]) ((v 3 : ℝ) : ℍ[ℝ])
          (-(v 3 : ℝ) : ℍ[ℝ]) (-(v 0 : ℝ) : ℍ[ℝ]) := by
  rw [cliffordOneThreeEquivQuaternionMatrix_def, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    TauCeti.realCliffordBottEquiv_ι, map_add, map_add,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    matrixEquivTensor_apply_symm, matrixEquivTensor_apply_symm]
  have hone : (realCliffordZeroTwoEquivQuaternion.toAlgHom : _ → ℍ[ℝ]) 1 = 1 :=
    map_one realCliffordZeroTwoEquivQuaternion
  change (realCliffordZeroTwoEquivQuaternion
        (CliffordAlgebra.ι (realCliffordForm 0 2) (TauCeti.realBottSplitIsometry 0 2 v).1)) •
          (Matrix.map !![0, 1; 1, 0] (algebraMap ℝ ℍ[ℝ])) +
      ((realCliffordZeroTwoEquivQuaternion.toAlgHom : _ → ℍ[ℝ]) 1) •
        (Matrix.map
          !![(TauCeti.realBottSplitIsometry 0 2 v).2 0,
            (TauCeti.realBottSplitIsometry 0 2 v).2 1;
            -(TauCeti.realBottSplitIsometry 0 2 v).2 1,
            -(TauCeti.realBottSplitIsometry 0 2 v).2 0] (algebraMap ℝ ℍ[ℝ])) = _
  rw [hone, one_smul, TauCeti.realCliffordZeroTwoEquivQuaternion_ι]
  have hf0 : (TauCeti.realBottSplitIsometry 0 2 v).1 0 = v 1 := by
    change (TauCeti.realBottSplitIsometry 0 2 v).1 (Fin.natAdd 0 0) = v 1
    rw [TauCeti.realBottSplitIsometry_fst_neg]
    rfl
  have hf1 : (TauCeti.realBottSplitIsometry 0 2 v).1 1 = v 2 := by
    change (TauCeti.realBottSplitIsometry 0 2 v).1 (Fin.natAdd 0 1) = v 2
    rw [TauCeti.realBottSplitIsometry_fst_neg]
    rfl
  have hs0 : (TauCeti.realBottSplitIsometry 0 2 v).2 0 = v 0 :=
    TauCeti.realBottSplitIsometry_snd_zero 0 2 v
  have hs1 : (TauCeti.realBottSplitIsometry 0 2 v).2 1 = v 3 :=
    TauCeti.realBottSplitIsometry_snd_one 0 2 v
  rw [hf0, hf1, hs0, hs1]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- No entrywise `ℝ`-algebra embedding `f : ℂ →ₐ[ℝ] ℍ[ℝ]` (including `complexToQuaternion` /
`gl2CToGL2H`) makes the upper-left square of the Section 4 `tikzcd` diagram commute under
the canonical `TauCeti` Bott/even isomorphisms: the central volume unit
`ω = e₀ e₁ e₂ e₃ ∈ (Cl⁺(1,3))ˣ` maps to a scalar matrix `± i I_2` in `GL(2, ℂ)` (so any
entrywise `f` sends it to a diagonal quaternion matrix), whereas `cliffordOneThreeUnitsEquivGL2H`
maps `ω` to an off-diagonal quaternion matrix with `(0, 0)` entry `0`. -/
theorem tikzcd_upper_left_square_not_commute_forall_algHom :
    ∃ u : (CliffordAlgebra.even (realCliffordForm 1 3))ˣ,
      ∀ f : ℂ →ₐ[ℝ] ℍ[ℝ],
        Units.map f.mapMatrix.toMonoidHom (cliffordOneThreeEvenUnitsEquivGL2C u) ≠
          cliffordOneThreeUnitsEquivGL2H (evenUnitsToCliffordUnitsOneThree u) := by
  let v₀ : Fin (1 + 3) → ℝ := Pi.single 0 1
  let v₁ : Fin (1 + 3) → ℝ := Pi.single 1 1
  let v₂ : Fin (1 + 3) → ℝ := Pi.single 2 1
  let v₃ : Fin (1 + 3) → ℝ := Pi.single 3 1
  let e₀ : CliffordOneThree := CliffordAlgebra.ι (realCliffordForm 1 3) v₀
  let e₁ : CliffordOneThree := CliffordAlgebra.ι (realCliffordForm 1 3) v₁
  let e₂ : CliffordOneThree := CliffordAlgebra.ι (realCliffordForm 1 3) v₂
  let e₃ : CliffordOneThree := CliffordAlgebra.ι (realCliffordForm 1 3) v₃
  let ω01 : CliffordAlgebra.even (realCliffordForm 1 3) :=
    (CliffordAlgebra.even.ι (realCliffordForm 1 3)).bilin v₀ v₁
  let ω23 : CliffordAlgebra.even (realCliffordForm 1 3) :=
    (CliffordAlgebra.even.ι (realCliffordForm 1 3)).bilin v₂ v₃
  let ω : CliffordAlgebra.even (realCliffordForm 1 3) := ω01 * ω23
  have hω_coe : (ω : CliffordOneThree) = e₀ * e₁ * e₂ * e₃ := by
    simp [ω, ω01, ω23, e₀, e₁, e₂, e₃, mul_assoc]
  have hω_sq : ω * ω = -1 := by
    apply Subtype.ext
    have he₀ : e₀ * e₀ = 1 := basis_sq_zero
    have he₁ : e₁ * e₁ = -1 := basis_sq_neg (by decide)
    have he₂ : e₂ * e₂ = -1 := basis_sq_neg (by decide)
    have he₃ : e₃ * e₃ = -1 := basis_sq_neg (by decide)
    have hac01 : e₁ * e₀ = -(e₀ * e₁) := basis_anticomm (by decide)
    have hac02 : e₂ * e₀ = -(e₀ * e₂) := basis_anticomm (by decide)
    have hac03 : e₃ * e₀ = -(e₀ * e₃) := basis_anticomm (by decide)
    have hac12 : e₂ * e₁ = -(e₁ * e₂) := basis_anticomm (by decide)
    have hac13 : e₃ * e₁ = -(e₁ * e₃) := basis_anticomm (by decide)
    have hac23 : e₃ * e₂ = -(e₂ * e₃) := basis_anticomm (by decide)
    change (ω : CliffordOneThree) * (ω : CliffordOneThree) = -1
    rw [hω_coe]
    calc
      (e₀ * e₁ * e₂ * e₃) * (e₀ * e₁ * e₂ * e₃)
          = e₀ * e₁ * e₂ * (e₃ * e₀) * e₁ * e₂ * e₃ := by simp only [mul_assoc]
      _ = -(e₀ * e₁ * (e₂ * e₀) * e₃ * e₁ * e₂ * e₃) := by
            rw [hac03]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = e₀ * (e₁ * e₀) * e₂ * e₃ * e₁ * e₂ * e₃ := by
            rw [hac02]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -((e₀ * e₀) * e₁ * e₂ * e₃ * e₁ * e₂ * e₃) := by
            rw [hac01]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -(e₁ * e₂ * (e₃ * e₁) * e₂ * e₃) := by
            rw [he₀, one_mul]; simp only [mul_assoc]
      _ = e₁ * (e₂ * e₁) * e₃ * e₂ * e₃ := by
            rw [hac13]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -((e₁ * e₁) * e₂ * e₃ * e₂ * e₃) := by
            rw [hac12]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = e₂ * (e₃ * e₂) * e₃ := by
            rw [he₁]; simp only [neg_mul, one_mul, neg_neg, mul_assoc]
      _ = -((e₂ * e₂) * (e₃ * e₃)) := by
            rw [hac23]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((-1) * (-1)) := by rw [he₂, he₃]
      _ = -1 := by simp
  let uω : (CliffordAlgebra.even (realCliffordForm 1 3))ˣ :=
    ⟨ω, -ω, by rw [mul_neg, hω_sq, neg_neg], by rw [neg_mul, hω_sq, neg_neg]⟩
  have hM2C_off : ∀ {a b : Fin (1 + 3) → ℝ},
      cliffordOneThreeEvenEquivMatrixTwoC
          ((CliffordAlgebra.even.ι (realCliffordForm 1 3)).bilin a b) =
        -((TauCeti.realCliffordThreeOneEvenEquivComplexMatrix
            ((CliffordAlgebra.even.ι (realCliffordForm 3 1)).bilin
              (TauCeti.realCliffordFormNegIsometry 1 3 a)
              (TauCeti.realCliffordFormNegIsometry 1 3 b)))) := by
    intro a b
    rw [cliffordOneThreeEvenEquivMatrixTwoC_def, AlgEquiv.trans_apply, ← map_neg]
    congr 1
    apply Subtype.ext
    rw [cliffordOneThreeEvenEquivThreeOneEven_def, AlgEquiv.trans_apply,
      CliffordAlgebra.coe_evenEquivOfIsometry_apply, CliffordAlgebra.equivOfIsometry_apply,
      ← TauCeti.CliffordAlgebra.realCliffordEvenToNeg_apply,
      TauCeti.CliffordAlgebra.realCliffordEvenToNeg_ι]
    simp [CliffordAlgebra.coe_even_ι_bilin]
  have hnegIso : ∀ v : Fin (1 + 3) → ℝ,
      TauCeti.realCliffordFormNegIsometry 1 3 v 0 = v 1 ∧
      TauCeti.realCliffordFormNegIsometry 1 3 v 1 = v 2 ∧
      TauCeti.realCliffordFormNegIsometry 1 3 v 2 = v 3 ∧
      TauCeti.realCliffordFormNegIsometry 1 3 v 3 = v 0 := fun v =>
    ⟨by simpa using TauCeti.realCliffordFormNegIsometry_apply_castAdd 1 3 v 0,
     by simpa using TauCeti.realCliffordFormNegIsometry_apply_castAdd 1 3 v 1,
     by simpa using TauCeti.realCliffordFormNegIsometry_apply_castAdd 1 3 v 2,
     by simpa using TauCeti.realCliffordFormNegIsometry_apply_natAdd 1 3 v 0⟩
  have hM2C_ω :
      cliffordOneThreeEvenEquivMatrixTwoC ω = I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h01 : cliffordOneThreeEvenEquivMatrixTwoC ω01 = matTwo 0 I (-I) 0 := by
      rw [show ω01 = (CliffordAlgebra.even.ι (realCliffordForm 1 3)).bilin v₀ v₁ from rfl,
        hM2C_off, TauCeti.realCliffordThreeOneEvenEquivComplexMatrix_ι,
        (hnegIso v₀).1, (hnegIso v₀).2.1, (hnegIso v₀).2.2.1, (hnegIso v₀).2.2.2,
        (hnegIso v₁).1, (hnegIso v₁).2.1, (hnegIso v₁).2.2.1, (hnegIso v₁).2.2.2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [v₀, v₁]
    have h23 : cliffordOneThreeEvenEquivMatrixTwoC ω23 = matTwo 0 (-1) 1 0 := by
      rw [show ω23 = (CliffordAlgebra.even.ι (realCliffordForm 1 3)).bilin v₂ v₃ from rfl,
        hM2C_off, TauCeti.realCliffordThreeOneEvenEquivComplexMatrix_ι,
        (hnegIso v₂).1, (hnegIso v₂).2.1, (hnegIso v₂).2.2.1, (hnegIso v₂).2.2.2,
        (hnegIso v₃).1, (hnegIso v₃).2.1, (hnegIso v₃).2.2.1, (hnegIso v₃).2.2.2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [v₂, v₃]
    rw [show ω = ω01 * ω23 from rfl, map_mul, h01, h23]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hM2H_00 :
      (cliffordOneThreeEquivQuaternionMatrix (ω : CliffordOneThree)) 0 0 = 0 := by
    rw [hω_coe, map_mul, map_mul, map_mul]
    have he0 : cliffordOneThreeEquivQuaternionMatrix e₀ = matTwo 1 0 0 (-1) := by
      rw [show e₀ = CliffordAlgebra.ι (realCliffordForm 1 3) v₀ from rfl,
        cliffordOneThreeEquivQuaternionMatrix_ι]
      ext1 i j
      fin_cases i <;> fin_cases j <;> ext <;> simp [v₀]
    have he1 : cliffordOneThreeEquivQuaternionMatrix e₁ =
        matTwo 0 ⟨0, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩ 0 := by
      rw [show e₁ = CliffordAlgebra.ι (realCliffordForm 1 3) v₁ from rfl,
        cliffordOneThreeEquivQuaternionMatrix_ι]
      ext1 i j
      fin_cases i <;> fin_cases j <;> ext <;> simp [v₁]
    have he2 : cliffordOneThreeEquivQuaternionMatrix e₂ =
        matTwo 0 ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ 0 := by
      rw [show e₂ = CliffordAlgebra.ι (realCliffordForm 1 3) v₂ from rfl,
        cliffordOneThreeEquivQuaternionMatrix_ι]
      ext1 i j
      fin_cases i <;> fin_cases j <;> ext <;> simp [v₂]
    have he3 : cliffordOneThreeEquivQuaternionMatrix e₃ = matTwo 0 1 (-1) 0 := by
      rw [show e₃ = CliffordAlgebra.ι (realCliffordForm 1 3) v₃ from rfl,
        cliffordOneThreeEquivQuaternionMatrix_ι]
      ext1 i j
      fin_cases i <;> fin_cases j <;> ext <;> simp [v₃]
    rw [he0, he1, he2, he3]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨uω, fun f h => ?_⟩
  have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℍ[ℝ] => g 0 0) h
  have hfI : f I = 0 := by
    have hlhs :
        (Units.map f.mapMatrix.toMonoidHom (cliffordOneThreeEvenUnitsEquivGL2C uω)) 0 0 = f I := by
      change f ((cliffordOneThreeEvenEquivMatrixTwoC ω) 0 0) = f I
      rw [hM2C_ω]
      simp
    have hrhs :
        (cliffordOneThreeUnitsEquivGL2H (evenUnitsToCliffordUnitsOneThree uω)) 0 0 = 0 := by
      change (cliffordOneThreeEquivQuaternionMatrix (ω : CliffordOneThree)) 0 0 = 0
      exact hM2H_00
    rw [hlhs, hrhs] at h00
    exact h00
  have h10 : (1 : ℍ[ℝ]) = 0 := by
    calc
      (1 : ℍ[ℝ]) = f 1 := (map_one f).symm
      _ = f (I * (-I)) := by simp
      _ = f I * f (-I) := map_mul f _ _
      _ = 0 * f (-I) := by rw [hfI]
      _ = 0 := zero_mul _
  exact one_ne_zero h10

/-- With `gl2CToGL2H` (`complexToQuaternion`), the upper-left square of the Section 4 `tikzcd`
diagram fails to commute. -/
theorem tikzcd_upper_left_square_not_commute :
    ∃ u : (CliffordAlgebra.even (realCliffordForm 1 3))ˣ,
      gl2CToGL2H (cliffordOneThreeEvenUnitsEquivGL2C u) ≠
        cliffordOneThreeUnitsEquivGL2H (evenUnitsToCliffordUnitsOneThree u) := by
  obtain ⟨u, hu⟩ := tikzcd_upper_left_square_not_commute_forall_algHom
  exact ⟨u, hu complexToQuaternion⟩

/-- No `ℝ`-algebra embedding `f : ℂ →ₐ[ℝ] ℍ[ℝ]` makes the right-hand triangle
`GL(2, ℂ) → GL(2, ℍ) → GL(4, ℂ)` commute with `gl2CToGL4C`, witnessed at `i I_2`:
`matrixTwoHToMatrixFourC M` always has real trace (`.im = 0`), whereas `blockDiagEmbed (i I_2)`
has trace `4 i`. -/
theorem tikzcd_triangle_not_commute_forall_algHom :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      ∀ f : ℂ →ₐ[ℝ] ℍ[ℝ],
        gl2HToGL4C (Units.map f.mapMatrix.toMonoidHom A) ≠ gl2CToGL4C A := by
  let uI : ℂˣ := ⟨I, -I, by simp, by simp⟩
  let A : Matrix.GeneralLinearGroup (Fin 2) ℂ := Matrix.GeneralLinearGroup.scalar (Fin 2) uI
  refine ⟨A, fun f h => ?_⟩
  have hm := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 4) ℂ => (g : Matrix (Fin 4) (Fin 4) ℂ)) h
  have htr := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M.trace.im) hm
  have hlhs :
      ((gl2HToGL4C (Units.map f.mapMatrix.toMonoidHom A) :
          Matrix (Fin 4) (Fin 4) ℂ)).trace.im = 0 :=
    matrixTwoHToMatrixFourC_trace_im _
  have hrhs :
      ((gl2CToGL4C A : Matrix (Fin 4) (Fin 4) ℂ)).trace.im = 4 := by
    simp [A, uI, Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace, Matrix.diag,
      Fin.sum_univ_four, Matrix.scalar_apply]
    norm_num
  rw [hlhs, hrhs] at htr
  norm_num at htr

/-- The right-hand triangle of the Section 4 `tikzcd` diagram (lines 573–586) does not commute
under the standard embedding `gl2CToGL2H`. -/
theorem tikzcd_triangle_not_commute :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      gl2HToGL4C (gl2CToGL2H A) ≠ gl2CToGL4C A := by
  obtain ⟨A, hA⟩ := tikzcd_triangle_not_commute_forall_algHom
  exact ⟨A, hA complexToQuaternion⟩

/-- Even with the Clifford-compatible embedding `cliffordEvenGL2CToGL2H`, composing with
`gl2HToGL4C` still disagrees with `gl2CToGL4C` at `i I_2` by the real-trace obstruction. -/
theorem tikzcd_compatible_right_triangle_not_commute :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) ℂ,
      gl2HToGL4C (cliffordEvenGL2CToGL2H A) ≠ gl2CToGL4C A := by
  let uI : ℂˣ := ⟨I, -I, by simp, by simp⟩
  let A : Matrix.GeneralLinearGroup (Fin 2) ℂ := Matrix.GeneralLinearGroup.scalar (Fin 2) uI
  refine ⟨A, fun h => ?_⟩
  have hm := congrArg
    (fun g : Matrix.GeneralLinearGroup (Fin 4) ℂ => (g : Matrix (Fin 4) (Fin 4) ℂ)) h
  have htr := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M.trace.im) hm
  have hlhs : ((gl2HToGL4C (cliffordEvenGL2CToGL2H A) : Matrix (Fin 4) (Fin 4) ℂ)).trace.im =
      0 :=
    matrixTwoHToMatrixFourC_trace_im _
  have hrhs : ((gl2CToGL4C A : Matrix (Fin 4) (Fin 4) ℂ)).trace.im = 4 := by
    simp [A, uI, Matrix.GeneralLinearGroup.coe_scalar, Matrix.trace, Matrix.diag,
      Fin.sum_univ_four, Matrix.scalar_apply]
    norm_num
  rw [hlhs, hrhs] at htr
  norm_num at htr

/-- The lower square of the Section 4 `tikzcd` diagram commutes: identifying `Spin⁺(1,3)` with
`SL(2, ℂ)` and embedding into `GL(2, ℂ)` agrees with `(Cl⁺(1,3))ˣ ≃* GL(2, ℂ)`. -/
theorem tikzcd_bottom_square_commutes (s : spinGroup (realCliffordForm 1 3)) :
    sl2CToGL2C (spinOneThreeEquivSL2C s) =
      cliffordOneThreeEvenUnitsEquivGL2C (spinToEvenUnitsOneThree s) := by
  apply Units.ext
  have hlhs :
      ((sl2CToGL2C (spinOneThreeEquivSL2C s) :
          Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        realCliffordThreeOneEvenEquivComplexMatrix
          (CliffordAlgebra.spinGroupToEven (realCliffordForm 3 1)
            (CliffordAlgebra.realCliffordSpinGroupEquivNeg 1 3 s)) := by
    rw [sl2CToGL2C_def, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, spinOneThreeEquivSL2C_def,
      MulEquiv.trans_apply, coe_realSpinThreeOneEquivSpecialLinear_apply,
      CliffordAlgebra.evenUnitaryGroupEvenPart_spinGroupToEvenUnitary_apply]
  have hrhs :
      ((cliffordOneThreeEvenUnitsEquivGL2C (spinToEvenUnitsOneThree s) :
          Matrix.GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        realCliffordThreeOneEvenEquivComplexMatrix
          (cliffordOneThreeEvenEquivThreeOneEven
            (CliffordAlgebra.spinGroupToEven (realCliffordForm 1 3) s)) := by
    rw [cliffordOneThreeEvenUnitsEquivGL2C_def, spinToEvenUnitsOneThree_def]
    simp only [Units.coe_mapEquiv, RingEquiv.coe_toMulEquiv, AlgEquiv.coe_toRingEquiv,
      MonoidHom.coe_toHomUnits, cliffordOneThreeEvenEquivMatrixTwoC_def, AlgEquiv.trans_apply]
  rw [hlhs, hrhs]
  congr 1
  apply Subtype.ext
  rw [CliffordAlgebra.coe_spinGroupToEven_apply,
    CliffordAlgebra.coe_realCliffordSpinGroupEquivNeg_apply,
    TauCeti.CliffordAlgebra.realCliffordEvenToNeg_apply,
    cliffordOneThreeEvenEquivThreeOneEven_def, AlgEquiv.trans_apply,
    CliffordAlgebra.coe_evenEquivOfIsometry_apply, CliffordAlgebra.equivOfIsometry_apply]

/-- The bottom triangle of the Section 4 `tikzcd` diagram commutes. -/
theorem tikzcd_bottom_triangle_commutes (s : spinGroup (realCliffordForm 1 3)) :
    gl2CToGL4C (sl2CToGL2C (spinOneThreeEquivSL2C s)) =
      (gl2CToGL4C.comp cliffordOneThreeEvenUnitsEquivGL2C.toMonoidHom)
        (spinToEvenUnitsOneThree s) :=
  congrArg gl2CToGL4C (tikzcd_bottom_square_commutes s)

end Papers.arxiv_2512_00238

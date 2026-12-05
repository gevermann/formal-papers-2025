module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anjali, Akhil Prakash, Amita, and
Neeraj Kumar Tomar, "Idempotent & Nilpotent Operators and Matrices in Bicomplex Space",
arXiv:2509.00784 (v1, 2025-08-31), The Mathematics Education, Vol. LIX, No. 2, June 2025,
doi:10.5281/zenodo.17051736, https://arxiv.org/abs/2509.00784.
Original paper copyright (c) 2025 Anjali, Akhil Prakash, Amita, and Neeraj Kumar Tomar,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensor is implied. See README.md. -/

public import PaperLib.Algebra.Multicomplex.Idempotent
public import Mathlib.LinearAlgebra.Determinant

/-!
# Shared Definitions for Bicomplex Operators and Matrices (`arXiv:2509.00784v1`)

Core definitions, coordinate projections, idempotent decompositions, operator subspaces,
and singularity predicate for `Papers.arxiv_2509_00784`.

## Main declarations

- Principal imaginary units and basic identities: `unit₁`, `unit₂`, `unit₁_def`, `unit₂_def`,
  `unit₁_sq`, `unit₂_sq`, `unit₁_mul_unit₁`, `unit₂_mul_unit₂`, `unit₁_mul_unit₂_comm`,
  `algebraMap_complex_I`, `complex_I_smul_one`.
- Complex and real coordinate projections: `complexPart₁`, `complexPart₂`, `complexPart₁_def`,
  `complexPart₂_def`, `realPart₁`, `realPart₂`, `realPart₃`, `realPart₄`, `realPart₁_def`,
  `realPart₂_def`, `realPart₃_def`, `realPart₄_def`.
- Canonical nontrivial bicomplex idempotents and idempotent projections: `idem₁`, `idem₂`,
  `idem₁_def`, `idem₂_def`, `idemMinus`, `idemPlus`, `idemMinus_def`, `idemPlus_def`.
- Bicomplex matrix and operator constructions: `matrixMinus`, `matrixPlus`, `embedComplexMatrix`,
  `idemMatrix`, `idemMatrix_def`, `vecMinus`, `vecPlus`, `idemMap`, `idemMapLinear`,
  `idemProdSubspace`, `idemProdSubspace_def`, `idemMapToMatrix`, `idemMapToMatrix_def`,
  `IsSingularEnd`, `isSingularEnd_def`.
-/

public section

namespace Papers.arxiv_2509_00784

/-! ### Bicomplex units, coordinates, and idempotent projections -/

/-- First principal imaginary unit $i_1$ of bicomplex space `Multicomplex ℝ 2`. -/
@[expose] def unit₁ : Multicomplex ℝ 2 := Multicomplex.unit ℝ 2 0

/-- Second principal imaginary unit $i_2$ of bicomplex space `Multicomplex ℝ 2`. -/
@[expose] def unit₂ : Multicomplex ℝ 2 := Multicomplex.unit ℝ 2 1

theorem unit₁_def : unit₁ = Multicomplex.unit ℝ 2 0 := rfl
theorem unit₂_def : unit₂ = Multicomplex.unit ℝ 2 1 := rfl
@[simp] theorem unit₁_sq : unit₁ ^ 2 = -1 := Multicomplex.unit_sq 2 0
@[simp] theorem unit₂_sq : unit₂ ^ 2 = -1 := Multicomplex.unit_sq 2 1
@[simp] theorem unit₁_mul_unit₁ : unit₁ * unit₁ = -1 := Multicomplex.unit_mul_unit 2 0
@[simp] theorem unit₂_mul_unit₂ : unit₂ * unit₂ = -1 := Multicomplex.unit_mul_unit 2 1

/-- Commutativity of the principal bicomplex units: $i_1 i_2 = i_2 i_1$. -/
theorem unit₁_mul_unit₂_comm : unit₁ * unit₂ = unit₂ * unit₁ := mul_comm _ _

/-- The canonical `ℂ`-algebra structure map sends `Complex.I` to `unit₁`. -/
theorem algebraMap_complex_I : algebraMap ℂ (Multicomplex ℝ 2) Complex.I = unit₁ :=
  Multicomplex.complexToMulticomplex_I 1

/-- Complex scalar action of `Complex.I` on `1 : Multicomplex ℝ 2` yields `unit₁`. -/
theorem complex_I_smul_one : (Complex.I : ℂ) • (1 : Multicomplex ℝ 2) = unit₁ := by
  rw [← Algebra.algebraMap_eq_smul_one, algebraMap_complex_I]

/-- First complex coordinate $z_1 \in \mathbb{C}$ in $\xi = z_1 + i_2 z_2$. -/
noncomputable def complexPart₁ (ξ : Multicomplex ℝ 2) : ℂ := Multicomplex.equivComplex ξ.reSucc

/-- Second complex coordinate $z_2 \in \mathbb{C}$ in $\xi = z_1 + i_2 z_2$. -/
noncomputable def complexPart₂ (ξ : Multicomplex ℝ 2) : ℂ := Multicomplex.equivComplex ξ.imSucc

theorem complexPart₁_def (ξ : Multicomplex ℝ 2) :
    complexPart₁ ξ = Multicomplex.equivComplex ξ.reSucc := by rfl
theorem complexPart₂_def (ξ : Multicomplex ℝ 2) :
    complexPart₂ ξ = Multicomplex.equivComplex ξ.imSucc := by rfl

/-- First real coordinate $u_1 \in \mathbb{R}$ in $\xi = u_1 + i_1 u_2 + i_2 u_3 + i_1 i_2 u_4$. -/
noncomputable def realPart₁ (ξ : Multicomplex ℝ 2) : ℝ := (complexPart₁ ξ).re
/-- Second real coordinate $u_2 \in \mathbb{R}$ in $\xi = u_1 + i_1 u_2 + i_2 u_3 + i_1 i_2 u_4$. -/
noncomputable def realPart₂ (ξ : Multicomplex ℝ 2) : ℝ := (complexPart₁ ξ).im
/-- Third real coordinate $u_3 \in \mathbb{R}$ in $\xi = u_1 + i_1 u_2 + i_2 u_3 + i_1 i_2 u_4$. -/
noncomputable def realPart₃ (ξ : Multicomplex ℝ 2) : ℝ := (complexPart₂ ξ).re
/-- Fourth real coordinate $u_4 \in \mathbb{R}$ in $\xi = u_1 + i_1 u_2 + i_2 u_3 + i_1 i_2 u_4$. -/
noncomputable def realPart₄ (ξ : Multicomplex ℝ 2) : ℝ := (complexPart₂ ξ).im

theorem realPart₁_def (ξ : Multicomplex ℝ 2) : realPart₁ ξ = (complexPart₁ ξ).re := by rfl
theorem realPart₂_def (ξ : Multicomplex ℝ 2) : realPart₂ ξ = (complexPart₁ ξ).im := by rfl
theorem realPart₃_def (ξ : Multicomplex ℝ 2) : realPart₃ ξ = (complexPart₂ ξ).re := by rfl
theorem realPart₄_def (ξ : Multicomplex ℝ 2) : realPart₄ ξ = (complexPart₂ ξ).im := by rfl

/-- First nontrivial bicomplex idempotent $e_1 = \frac{1}{2}(1 + i_1 i_2)$. -/
noncomputable def idem₁ : Multicomplex ℝ 2 := Multicomplex.canonIdem ℝ 1 0

/-- Second nontrivial bicomplex idempotent $e_2 = \frac{1}{2}(1 - i_1 i_2)$. -/
noncomputable def idem₂ : Multicomplex ℝ 2 := Multicomplex.canonIdem ℝ 1 1

theorem idem₁_def : idem₁ = Multicomplex.canonIdem ℝ 1 0 := by rfl
theorem idem₂_def : idem₂ = Multicomplex.canonIdem ℝ 1 1 := by rfl
@[simp] theorem isIdempotentElem_idem₁ : IsIdempotentElem idem₁ := by
  rw [idem₁_def]; exact Multicomplex.isIdempotentElem_canonIdem 1 0
@[simp] theorem isIdempotentElem_idem₂ : IsIdempotentElem idem₂ := by
  rw [idem₂_def]; exact Multicomplex.isIdempotentElem_canonIdem 1 1
@[simp] theorem idem₁_mul_self : idem₁ * idem₁ = idem₁ := isIdempotentElem_idem₁.eq
@[simp] theorem idem₂_mul_self : idem₂ * idem₂ = idem₂ := isIdempotentElem_idem₂.eq
@[simp] theorem idem₁_sq : idem₁ ^ 2 = idem₁ := by rw [sq, idem₁_mul_self]
@[simp] theorem idem₂_sq : idem₂ ^ 2 = idem₂ := by rw [sq, idem₂_mul_self]
@[simp] theorem idem₁_mul_idem₂ : idem₁ * idem₂ = 0 := by
  rw [idem₁_def, idem₂_def]; exact Multicomplex.canonIdem_mul_of_ne 1 (by decide)
@[simp] theorem idem₂_mul_idem₁ : idem₂ * idem₁ = 0 := by
  rw [idem₁_def, idem₂_def]; exact Multicomplex.canonIdem_mul_of_ne 1 (by decide)
@[simp] theorem idem₁_add_idem₂ : idem₁ + idem₂ = 1 := by
  simpa [Fin.sum_univ_two, idem₁_def, idem₂_def] using Multicomplex.sum_canonIdem (R := ℝ) 1
@[simp] theorem idem₂_add_idem₁ : idem₂ + idem₁ = 1 := by rw [add_comm, idem₁_add_idem₂]
@[simp] theorem one_sub_idem₁ : 1 - idem₁ = idem₂ := sub_eq_of_eq_add idem₂_add_idem₁.symm
@[simp] theorem one_sub_idem₂ : 1 - idem₂ = idem₁ := sub_eq_of_eq_add idem₁_add_idem₂.symm

/-- First idempotent component projection $\xi \mapsto \xi^- = z_1 - i_1 z_2$. -/
noncomputable def idemMinus : Multicomplex ℝ 2 →ₐ[ℂ] ℂ := Multicomplex.projℂ 1 0

/-- Second idempotent component projection $\xi \mapsto \xi^+ = z_1 + i_1 z_2$. -/
noncomputable def idemPlus : Multicomplex ℝ 2 →ₐ[ℂ] ℂ := Multicomplex.projℂ 1 1

theorem idemMinus_def : idemMinus = Multicomplex.projℂ 1 0 := by rfl
theorem idemPlus_def : idemPlus = Multicomplex.projℂ 1 1 := by rfl
@[simp] theorem idemMinus_idem₁ : idemMinus idem₁ = 1 := by simp [idemMinus_def, idem₁_def]
@[simp] theorem idemMinus_idem₂ : idemMinus idem₂ = 0 := by simp [idemMinus_def, idem₂_def]
@[simp] theorem idemPlus_idem₁ : idemPlus idem₁ = 0 := by simp [idemPlus_def, idem₁_def]
@[simp] theorem idemPlus_idem₂ : idemPlus idem₂ = 1 := by simp [idemPlus_def, idem₂_def]

/-- Scoped finite-dimensionality instance for `Multicomplex ℝ 2` over `ℂ`. -/
scoped instance instModuleFiniteComplex : Module.Finite ℂ (Multicomplex ℝ 2) :=
  Module.Finite.of_basis (Multicomplex.canonBasis 1)

/-! ### Bicomplex matrices and idempotent decompositions -/

section MatrixDefs

variable {m n : ℕ}

/-- First idempotent component map $A \mapsto A^-$ on $m \times n$ bicomplex matrices. -/
noncomputable def matrixMinus :
    Matrix (Fin m) (Fin n) (Multicomplex ℝ 2) →ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ where
  toFun A := A.map idemMinus
  map_add' A B := Matrix.ext fun i j ↦ by simp
  map_smul' c A := Matrix.ext fun i j ↦ by simp

/-- Second idempotent component map $A \mapsto A^+$ on $m \times n$ bicomplex matrices. -/
noncomputable def matrixPlus :
    Matrix (Fin m) (Fin n) (Multicomplex ℝ 2) →ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ where
  toFun A := A.map idemPlus
  map_add' A B := Matrix.ext fun i j ↦ by simp
  map_smul' c A := Matrix.ext fun i j ↦ by simp

/-- Canonical `ℂ`-linear inclusion of $m \times n$ complex matrices into bicomplex matrices. -/
noncomputable def embedComplexMatrix :
    Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin n) (Multicomplex ℝ 2) where
  toFun A := A.map (algebraMap ℂ (Multicomplex ℝ 2))
  map_add' A B := Matrix.ext fun i j ↦ by simp
  map_smul' c A := Matrix.ext fun i j ↦ by simp [Algebra.smul_def]

/-- Bicomplex matrix $e_1 A_1 + e_2 A_2$ assembled from complex matrices $A_1, A_2$. -/
noncomputable def idemMatrix (A₁ A₂ : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin m) (Fin n) (Multicomplex ℝ 2) :=
  idem₁ • embedComplexMatrix A₁ + idem₂ • embedComplexMatrix A₂

@[simp] theorem matrixMinus_apply (A : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2))
    (i : Fin m) (j : Fin n) : matrixMinus A i j = idemMinus (A i j) := by rfl
@[simp] theorem matrixPlus_apply (A : Matrix (Fin m) (Fin n) (Multicomplex ℝ 2))
    (i : Fin m) (j : Fin n) : matrixPlus A i j = idemPlus (A i j) := by rfl
@[simp] theorem embedComplexMatrix_apply (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    embedComplexMatrix A i j = algebraMap ℂ (Multicomplex ℝ 2) (A i j) := by rfl
theorem idemMatrix_def (A₁ A₂ : Matrix (Fin m) (Fin n) ℂ) :
    idemMatrix A₁ A₂ = idem₁ • embedComplexMatrix A₁ + idem₂ • embedComplexMatrix A₂ := by rfl

end MatrixDefs

/-! ### Idempotent product operators and singularity -/

/-- Coordinatewise first idempotent projection from $\mathbb{C}_2^n$ to $\mathbb{C}^n$. -/
noncomputable def vecMinus (n : ℕ) : (Fin n → Multicomplex ℝ 2) →ₗ[ℂ] (Fin n → ℂ) where
  toFun ξ i := idemMinus (ξ i)
  map_add' ξ η := funext fun i ↦ by simp
  map_smul' c ξ := funext fun i ↦ by simp

/-- Coordinatewise second idempotent projection from $\mathbb{C}_2^n$ to $\mathbb{C}^n$. -/
noncomputable def vecPlus (n : ℕ) : (Fin n → Multicomplex ℝ 2) →ₗ[ℂ] (Fin n → ℂ) where
  toFun ξ i := idemPlus (ξ i)
  map_add' ξ η := funext fun i ↦ by simp
  map_smul' c ξ := funext fun i ↦ by simp

@[simp] theorem vecMinus_apply (n : ℕ) (ξ : Fin n → Multicomplex ℝ 2) (i : Fin n) :
    vecMinus n ξ i = idemMinus (ξ i) := by rfl
@[simp] theorem vecPlus_apply (n : ℕ) (ξ : Fin n → Multicomplex ℝ 2) (i : Fin n) :
    vecPlus n ξ i = idemPlus (ξ i) := by rfl

/-- The `ℂ`-linear map $T = e_1 T_1 + e_2 T_2 : \mathbb{C}_2^n \to \mathbb{C}_2^m$ induced by
$T_1, T_2 : \mathbb{C}^n \to \mathbb{C}^m$ via $T(\xi)_i = T_1(\xi^-)_i e_1 + T_2(\xi^+)_i e_2$. -/
noncomputable def idemMap {n m : ℕ} (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    (Fin n → Multicomplex ℝ 2) →ₗ[ℂ] (Fin m → Multicomplex ℝ 2) where
  toFun ξ i := T₁ (vecMinus n ξ) i • idem₁ + T₂ (vecPlus n ξ) i • idem₂
  map_add' ξ η := funext fun i ↦ by simp only [Pi.add_apply, map_add, add_smul]; abel
  map_smul' c ξ := funext fun i ↦ by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_eq_mul, smul_add, mul_smul]

@[simp] theorem idemMap_apply {n m : ℕ} (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (ξ : Fin n → Multicomplex ℝ 2) (i : Fin m) :
    idemMap T₁ T₂ ξ i = T₁ (vecMinus n ξ) i • idem₁ + T₂ (vecPlus n ξ) i • idem₂ := by rfl

/-- Bundled `ℂ`-linear embedding $L_1^{nm} \times L_1^{nm} \to L_2^{nm}$ for `idemMap`. -/
noncomputable def idemMapLinear (m n : ℕ) :
    (((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) × ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))) →ₗ[ℂ]
      ((Fin n → Multicomplex ℝ 2) →ₗ[ℂ] (Fin m → Multicomplex ℝ 2)) where
  toFun p := idemMap p.1 p.2
  map_add' p q := LinearMap.ext fun ξ ↦ funext fun i ↦ by
    simp only [LinearMap.add_apply, Pi.add_apply, Prod.fst_add, Prod.snd_add, idemMap_apply,
      add_smul]
    abel
  map_smul' c p := LinearMap.ext fun ξ ↦ funext fun i ↦ by
    simp only [LinearMap.smul_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, idemMap_apply,
      RingHom.id_apply, smul_eq_mul, smul_add, mul_smul]

@[simp] theorem idemMapLinear_apply (m n : ℕ)
    (p : ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) × ((Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))) :
    idemMapLinear m n p = idemMap p.1 p.2 := by rfl

/-- The idempotent product subspace $L_1^{nm} \times_e L_1^{nm} \le L_2^{nm}$. -/
noncomputable def idemProdSubspace (m n : ℕ) :
    Submodule ℂ ((Fin n → Multicomplex ℝ 2) →ₗ[ℂ] (Fin m → Multicomplex ℝ 2)) :=
  LinearMap.range (idemMapLinear m n)

theorem idemProdSubspace_def (m n : ℕ) :
    idemProdSubspace m n = LinearMap.range (idemMapLinear m n) := by rfl

/-- Matrix representation $[e_1 T_1 + e_2 T_2]_{\mathcal{B}_2}^{\mathcal{B}_1} =
e_1 [T_1]_{\mathcal{B}_2}^{\mathcal{B}_1} + e_2 [T_2]_{\mathcal{B}_2}^{\mathcal{B}_1}$. -/
noncomputable def idemMapToMatrix {n m : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    Matrix (Fin m) (Fin n) (Multicomplex ℝ 2) :=
  idemMatrix (LinearMap.toMatrix b₁ b₂ T₁) (LinearMap.toMatrix b₁ b₂ T₂)

theorem idemMapToMatrix_def {n m : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (T₁ T₂ : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    idemMapToMatrix b₁ b₂ T₁ T₂ =
      idemMatrix (LinearMap.toMatrix b₁ b₂ T₁) (LinearMap.toMatrix b₁ b₂ T₂) := by rfl

/-- An endomorphism $f \in \mathrm{End}_K(V)$ is singular if it is not bijective. -/
def IsSingularEnd {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) : Prop :=
  ¬ Function.Bijective f

theorem isSingularEnd_def {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Module.End K V) : IsSingularEnd f ↔ ¬ Function.Bijective f := by rfl

end Papers.arxiv_2509_00784

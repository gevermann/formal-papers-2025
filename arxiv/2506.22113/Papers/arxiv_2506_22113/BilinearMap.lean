module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Wood, "Exploring Commutative Matrix
   Multiplication Schemes via Flip Graphs", arXiv:2506.22113, https://arxiv.org/abs/2506.22113.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22113.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Bilinear Isomorphism, Strassen's Scheme, Extension, and Commutative Evaluation

This module formalizes Section 2's algebraic correspondences and explicit constructions from
`arXiv:2506.22113`:

* Remark 2.2 (`main.tex:103-120`): the linear equivalence
  `tensorToBilinEquiv : MatMulTensorSpace F l m n ≃ₗ[F] (A →ₗ[F] B →ₗ[F] C)` sending
  `matMulTensor F l m n` to matrix multiplication.
* Strassen's `2 × 2` rank-7 algorithm (`main.tex:68-91, 110-119`): both as a `MatMulScheme F 2 2 2`
  of rank 7 (`strassenScheme`, `tensorRank_matMulTensor_two_le`) and as a direct identity over any
  associative `F`-algebra `R` (`strassen_eval_eq_mul`).
* The `(l, m, n) → (l + 1, m, n)` scheme extension (`main.tex:233-237`):
  `extendMatMulScheme` and `tensorRank_matMulTensor_succ_left_le`.
* Evaluation of commutative schemes (`main.tex:306-314`): `evalCommTensor` maps
  `commMatMulTensor F l m n` to `A * B` over every commutative `F`-algebra `R`, turning any
  rank-`r` commutative scheme into an `r`-multiplication commutative algorithm.
-/

public section

open scoped TensorProduct Matrix

namespace Papers.arxiv_2506_22113

/-! ### Matrix unit expansion and Remark 2.2 bilinear isomorphism -/

section BilinearEquiv

variable (F : Type*) [Field F]

/-- Frobenius pairing `∑ i j, X i j * Y i j` as an `F`-bilinear map on `p × q` matrices. -/
def matPairingBilin (p q : ℕ) :
    Matrix (Fin p) (Fin q) F →ₗ[F] Matrix (Fin p) (Fin q) F →ₗ[F] F :=
  LinearMap.mk₂ F (fun X Y ↦ ∑ i : Fin p, ∑ j : Fin q, X i j * Y i j)
    (fun X₁ X₂ Y ↦ by simp [Matrix.add_apply, add_mul, Finset.sum_add_distrib])
    (fun r X Y ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum])
    (fun X Y₁ Y₂ ↦ by simp [Matrix.add_apply, mul_add, Finset.sum_add_distrib])
    (fun r X Y ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Pairing a standard matrix unit `matUnit F i j` with `X` extracts `X i j`. -/
@[simp]
theorem matPairingBilin_matUnit_left {p q : ℕ} (i : Fin p) (j : Fin q)
    (X : Matrix (Fin p) (Fin q) F) :
    matPairingBilin F p q (matUnit F i j) X = X i j := by
  classical
  simp only [matPairingBilin, LinearMap.mk₂_apply, matUnit_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    simp [Ne.symm hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Every matrix decomposes as a linear combination of `matUnit F i j`. -/
theorem matrix_eq_sum_matUnit {p q : ℕ} (X : Matrix (Fin p) (Fin q) F) :
    X = ∑ i : Fin p, ∑ j : Fin q, X i j • matUnit F i j := by
  classical
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Trilinear map sending `(X, Y, Z)` to the bilinear map
`(α, β) ↦ (matPairingBilin F l m X α * matPairingBilin F m n Y β) • Zᵀ`. -/
def tensorToBilinTrilin (l m n : ℕ) :
    Matrix (Fin l) (Fin m) F →ₗ[F]
      Matrix (Fin m) (Fin n) F →ₗ[F]
        Matrix (Fin n) (Fin l) F →ₗ[F]
          (Matrix (Fin l) (Fin m) F →ₗ[F]
            Matrix (Fin m) (Fin n) F →ₗ[F] Matrix (Fin l) (Fin n) F) :=
  LinearMap.mk₂' F F
    (fun X Y ↦ LinearMap.mk₂' F F
      (fun Z α ↦
        { toFun := fun β ↦ (matPairingBilin F l m X α * matPairingBilin F m n Y β) • Zᵀ
          map_add' := fun β₁ β₂ ↦ by simp [mul_add, add_smul]
          map_smul' := fun r β ↦ by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply]
            rw [← mul_assoc, mul_comm (matPairingBilin F l m X α) r, mul_assoc, mul_smul] })
      (fun Z₁ Z₂ α ↦ by ext β i k; simp)
      (fun r Z α ↦ by
        ext β i k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_smul, Matrix.smul_apply,
          smul_eq_mul, LinearMap.smul_apply]
        ring)
      (fun Z α₁ α₂ ↦ by
        ext β i k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, add_mul, Matrix.smul_apply,
          smul_eq_mul, LinearMap.add_apply, Matrix.add_apply, Matrix.transpose_apply])
      (fun r Z α ↦ by
        ext β i k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, LinearMap.smul_apply,
          Matrix.smul_apply, Matrix.transpose_apply]
        ring))
    (fun X₁ X₂ Y ↦ by
      ext Z α β i k
      simp only [LinearMap.mk₂'_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        LinearMap.add_apply, add_mul, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
        Matrix.transpose_apply])
    (fun r X Y ↦ by
      ext Z α β i k
      simp only [LinearMap.mk₂'_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
        LinearMap.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.transpose_apply]
      ring)
    (fun X Y₁ Y₂ ↦ by
      ext Z α β i k
      simp only [LinearMap.mk₂'_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        LinearMap.add_apply, mul_add, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
        Matrix.transpose_apply]
      ring)
    (fun r X Y ↦ by
      ext Z α β i k
      simp only [LinearMap.mk₂'_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
        LinearMap.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.transpose_apply]
      ring)

/-- The linear map $\Phi : V_{1,l,m} \otimes V_{2,m,n} \otimes V_{3,n,l} \to \mathrm{Bil}(A, B; C)$
of Remark 2.2 (`main.tex:103-108`). -/
noncomputable def tensorToBilin (l m n : ℕ) :
    MatMulTensorSpace F l m n →ₗ[F]
      (Matrix (Fin l) (Fin m) F →ₗ[F]
        Matrix (Fin m) (Fin n) F →ₗ[F] Matrix (Fin l) (Fin n) F) :=
  liftTensor3 F (tensorToBilinTrilin F l m n)

/-- Formula for `tensorToBilin` on a pure tensor. -/
theorem tensorToBilin_pureTensor (l m n : ℕ)
    (X : Matrix (Fin l) (Fin m) F) (Y : Matrix (Fin m) (Fin n) F)
    (Z : Matrix (Fin n) (Fin l) F)
    (α : Matrix (Fin l) (Fin m) F) (β : Matrix (Fin m) (Fin n) F) :
    tensorToBilin F l m n (pureTensor F X Y Z) α β =
      (matPairingBilin F l m X α * matPairingBilin F m n Y β) • Zᵀ := by
  simp [tensorToBilin, tensorToBilinTrilin]

/-- Formula for `tensorToBilin` on basis units matching Remark 2.2 (`main.tex:105-108`):
$\Phi(a_{i_1 j_1} \otimes b_{j_2 k_1} \otimes c_{k_2 i_2})(\alpha, \beta) =
\alpha_{i_1 j_1} \beta_{j_2 k_1} \Gamma_{i_2 k_2}$. -/
theorem tensorToBilin_matUnit (l m n : ℕ)
    (i₁ i₂ : Fin l) (j₁ j₂ : Fin m) (k₁ k₂ : Fin n)
    (α : Matrix (Fin l) (Fin m) F) (β : Matrix (Fin m) (Fin n) F) :
    tensorToBilin F l m n
        (pureTensor F (matUnit F i₁ j₁) (matUnit F j₂ k₁) (matUnit F k₂ i₂)) α β =
      (α i₁ j₁ * β j₂ k₁) • matUnit F i₂ k₂ := by
  rw [tensorToBilin_pureTensor, matPairingBilin_matUnit_left, matPairingBilin_matUnit_left]
  congr 1
  ext i k
  simp [matUnit_apply, and_comm]

/-- Inverse linear map sending a bilinear map `φ : A →ₗ B →ₗ C` back to its tensor in
`MatMulTensorSpace F l m n`. -/
noncomputable def bilinToTensor (l m n : ℕ) :
    (Matrix (Fin l) (Fin m) F →ₗ[F]
      Matrix (Fin m) (Fin n) F →ₗ[F] Matrix (Fin l) (Fin n) F) →ₗ[F]
        MatMulTensorSpace F l m n where
  toFun φ :=
    ∑ i₁ : Fin l, ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ k₁ : Fin n, ∑ k₂ : Fin n, ∑ i₂ : Fin l,
      (φ (matUnit F i₁ j₁) (matUnit F j₂ k₁) i₂ k₂) •
        pureTensor F (matUnit F i₁ j₁) (matUnit F j₂ k₁) (matUnit F k₂ i₂)
  map_add' φ₁ φ₂ := by
    simp only [LinearMap.add_apply, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r φ := by
    simp only [LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_smul, Finset.smul_sum]

private lemma tensorToBilin_bilinToTensor_matUnit (l m n : ℕ)
    (φ : Matrix (Fin l) (Fin m) F →ₗ[F]
      Matrix (Fin m) (Fin n) F →ₗ[F] Matrix (Fin l) (Fin n) F)
    (a₁ : Fin l) (b₁ b₂ : Fin m) (c₁ : Fin n) :
    tensorToBilin F l m n (bilinToTensor F l m n φ) (matUnit F a₁ b₁) (matUnit F b₂ c₁) =
      φ (matUnit F a₁ b₁) (matUnit F b₂ c₁) := by
  classical
  ext a b
  simp only [bilinToTensor, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, tensorToBilin_matUnit]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single b₂]
      · rw [Finset.sum_eq_single c₁]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]
            · simp
            · intro i₂ _ hi₂; simp [hi₂]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · intro k₂ _ hk₂
            refine Finset.sum_eq_zero fun i₂ _ ↦ by simp [hk₂]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro k₁ _ hk₁
          refine Finset.sum_eq_zero fun k₂ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
          simp [matUnit_apply, Ne.symm hk₁]
        · intro hc₁; exact absurd (Finset.mem_univ c₁) hc₁
      · intro j₂ _ hj₂
        refine Finset.sum_eq_zero fun k₁ _ ↦
          Finset.sum_eq_zero fun k₂ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
        simp [matUnit_apply, Ne.symm hj₂]
      · intro hb₂; exact absurd (Finset.mem_univ b₂) hb₂
    · intro j₁ _ hj₁
      refine Finset.sum_eq_zero fun j₂ _ ↦ Finset.sum_eq_zero fun k₁ _ ↦
        Finset.sum_eq_zero fun k₂ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
      simp [matUnit_apply, Ne.symm hj₁]
    · intro hb₁; exact absurd (Finset.mem_univ b₁) hb₁
  · intro i₁ _ hi₁
    refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦
      Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦
        Finset.sum_eq_zero fun i₂ _ ↦ ?_
    simp [matUnit_apply, Ne.symm hi₁]
  · intro ha₁; exact absurd (Finset.mem_univ a₁) ha₁

private lemma bilinToTensor_tensorToBilin_matUnit (l m n : ℕ)
    (a₁ a₂ : Fin l) (b₁ b₂ : Fin m) (c₁ c₂ : Fin n) :
    bilinToTensor F l m n (tensorToBilin F l m n
        (pureTensor F (matUnit F a₁ b₁) (matUnit F b₂ c₁) (matUnit F c₂ a₂))) =
      pureTensor F (matUnit F a₁ b₁) (matUnit F b₂ c₁) (matUnit F c₂ a₂) := by
  classical
  simp only [bilinToTensor, LinearMap.coe_mk, AddHom.coe_mk]
  have hterm : ∀ (i₁ i₂ : Fin l) (j₁ j₂ : Fin m) (k₁ k₂ : Fin n),
      tensorToBilin F l m n
        (pureTensor F (matUnit F a₁ b₁) (matUnit F b₂ c₁) (matUnit F c₂ a₂))
        (matUnit F i₁ j₁) (matUnit F j₂ k₁) i₂ k₂ =
      ((matUnit F i₁ j₁) a₁ b₁ * (matUnit F j₂ k₁) b₂ c₁) * (matUnit F a₂ c₂) i₂ k₂ := by
    intro i₁ i₂ j₁ j₂ k₁ k₂
    rw [tensorToBilin_matUnit]
    rfl
  simp only [hterm]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single b₂]
      · rw [Finset.sum_eq_single c₁]
        · rw [Finset.sum_eq_single c₂]
          · rw [Finset.sum_eq_single a₂]
            · simp
            · intro i₂ _ hi₂; simp [Ne.symm hi₂]
            · intro ha₂; exact absurd (Finset.mem_univ a₂) ha₂
          · intro k₂ _ hk₂
            refine Finset.sum_eq_zero fun i₂ _ ↦ by simp [Ne.symm hk₂]
          · intro hc₂; exact absurd (Finset.mem_univ c₂) hc₂
        · intro k₁ _ hk₁
          refine Finset.sum_eq_zero fun k₂ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
          simp [matUnit_apply, hk₁]
        · intro hc₁; exact absurd (Finset.mem_univ c₁) hc₁
      · intro j₂ _ hj₂
        refine Finset.sum_eq_zero fun k₁ _ ↦
          Finset.sum_eq_zero fun k₂ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
        simp [matUnit_apply, hj₂]
      · intro hb₂; exact absurd (Finset.mem_univ b₂) hb₂
    · intro j₁ _ hj₁
      refine Finset.sum_eq_zero fun j₂ _ ↦ Finset.sum_eq_zero fun k₁ _ ↦
        Finset.sum_eq_zero fun k₂ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦ ?_
      simp [matUnit_apply, hj₁]
    · intro hb₁; exact absurd (Finset.mem_univ b₁) hb₁
  · intro i₁ _ hi₁
    refine Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦
      Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦
        Finset.sum_eq_zero fun i₂ _ ↦ ?_
    simp [matUnit_apply, hi₁]
  · intro ha₁; exact absurd (Finset.mem_univ a₁) ha₁

/-- The linear isomorphism $\Phi : V_{1,l,m} \otimes V_{2,m,n} \otimes V_{3,n,l} \xrightarrow{\sim}
\mathrm{Bil}(A, B; C)$ (Remark 2.2, `main.tex:103-108`). -/
noncomputable def tensorToBilinEquiv (l m n : ℕ) :
    MatMulTensorSpace F l m n ≃ₗ[F]
      (Matrix (Fin l) (Fin m) F →ₗ[F]
        Matrix (Fin m) (Fin n) F →ₗ[F] Matrix (Fin l) (Fin n) F) :=
  LinearEquiv.ofLinearMap (tensorToBilin F l m n) (bilinToTensor F l m n)
    (by
      ext φ α β a b
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      conv_lhs => rw [matrix_eq_sum_matUnit F α, matrix_eq_sum_matUnit F β]
      conv_rhs => rw [matrix_eq_sum_matUnit F α, matrix_eq_sum_matUnit F β]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        tensorToBilin_bilinToTensor_matUnit])
    (by
      have hpure : ∀ (X : Matrix (Fin l) (Fin m) F) (Y : Matrix (Fin m) (Fin n) F)
          (Z : Matrix (Fin n) (Fin l) F),
          bilinToTensor F l m n (tensorToBilin F l m n (pureTensor F X Y Z)) =
            pureTensor F X Y Z := by
        intro X Y Z
        conv_lhs =>
          rw [matrix_eq_sum_matUnit F X, matrix_eq_sum_matUnit F Y, matrix_eq_sum_matUnit F Z]
        conv_rhs =>
          rw [matrix_eq_sum_matUnit F X, matrix_eq_sum_matUnit F Y, matrix_eq_sum_matUnit F Z]
        simp only [pureTensor_sum_left, pureTensor_sum_mid, pureTensor_sum_right,
          pureTensor_smul_left, pureTensor_smul_mid, pureTensor_smul_right,
          map_sum, map_smul, bilinToTensor_tensorToBilin_matUnit]
      apply LinearMap.ext
      intro T
      rcases exists_rankOne_sum F T with ⟨r, t, ht, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases (isRankOne_iff F).1 (ht p) with ⟨X, Y, Z, htp⟩
      rw [htp]
      exact hpure X Y Z)

/-- Under $\Phi$, the matrix multiplication tensor $\mathcal{M}_{l,m,n}$ corresponds exactly to
matrix multiplication $(\alpha, \beta) \mapsto \alpha \beta$ (Remark 2.2, `main.tex:103-110`). -/
theorem tensorToBilinEquiv_matMulTensor (l m n : ℕ)
    (α : Matrix (Fin l) (Fin m) F) (β : Matrix (Fin m) (Fin n) F) :
    tensorToBilinEquiv F l m n (matMulTensor F l m n) α β = α * β := by
  classical
  change tensorToBilin F l m n (matMulTensor F l m n) α β = α * β
  rw [matMulTensor_eq_sum]
  simp only [map_sum, LinearMap.sum_apply, tensorToBilin_matUnit]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matUnit_apply,
    Matrix.mul_apply]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb; simp [hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

end BilinearEquiv

/-! ### Strassen's `2 × 2` scheme of rank `7` (`main.tex:68-91, 110-119`) -/

section Strassen

variable (F : Type*) [Field F]

/-- The seven rank-one summands of Strassen's `2 × 2` matrix multiplication tensor
(`main.tex:111-119`). -/
noncomputable def strassenTerms : Fin 7 → MatMulTensorSpace F 2 2 2
  | ⟨0, _⟩ => pureTensor F (matUnit F 0 0 + matUnit F 1 1)
      (matUnit F 0 0 + matUnit F 1 1) (matUnit F 0 0 + matUnit F 1 1)
  | ⟨1, _⟩ => pureTensor F (matUnit F 1 0 + matUnit F 1 1)
      (matUnit F 0 0) (matUnit F 0 1 - matUnit F 1 1)
  | ⟨2, _⟩ => pureTensor F (matUnit F 0 0)
      (matUnit F 0 1 - matUnit F 1 1) (matUnit F 1 0 + matUnit F 1 1)
  | ⟨3, _⟩ => pureTensor F (matUnit F 0 1 - matUnit F 1 1)
      (matUnit F 1 0 + matUnit F 1 1) (matUnit F 0 0)
  | ⟨4, _⟩ => pureTensor F (matUnit F 0 1 + matUnit F 0 0)
      (matUnit F 1 1) (matUnit F 1 0 - matUnit F 0 0)
  | ⟨5, _⟩ => pureTensor F (matUnit F 1 1)
      (matUnit F 1 0 - matUnit F 0 0) (matUnit F 0 1 + matUnit F 0 0)
  | ⟨6, _⟩ => pureTensor F (matUnit F 1 0 - matUnit F 0 0)
      (matUnit F 0 1 + matUnit F 0 0) (matUnit F 1 1)

/-- Strassen's `(2, 2, 2)` scheme of rank `7` over any field `F`
(Remark 2.2, `main.tex:110-119`). -/
noncomputable def strassenScheme : MatMulScheme F 2 2 2 :=
  TensorScheme.ofFin F (strassenTerms F)
    (fun p ↦ by fin_cases p <;> exact isRankOne_pureTensor F _ _ _)
    (by
      rw [matMulTensor_eq_sum]
      simp only [Fin.sum_univ_two, Fin.isValue]
      rw [Fin.sum_univ_seven]
      simp only [strassenTerms, Fin.isValue]
      simp only [pureTensor_add_left, pureTensor_add_mid, pureTensor_add_right,
        pureTensor_sub_left, pureTensor_sub_mid, pureTensor_sub_right]
      abel)

/-- Strassen's scheme has rank `7`. -/
@[simp]
theorem strassenScheme_rank : (strassenScheme F).rank = 7 :=
  TensorScheme.rank_ofFin F _ _ _

/-- The `(2, 2, 2)` matrix multiplication tensor has rank at most `7` over every field `F`. -/
theorem tensorRank_matMulTensor_two_le :
    tensorRank F (matMulTensor F 2 2 2) ≤ 7 :=
  (strassenScheme F).tensorRank_le_rank.trans (strassenScheme_rank F).le

/-- Direct verification of Strassen's 7-multiplication equations (`main.tex:80-89`) over an
arbitrary (possibly noncommutative) ring `R`. -/
theorem strassen_eval_eq_mul {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    let m₁ := (A 0 0 + A 1 1) * (B 0 0 + B 1 1)
    let m₂ := (A 1 0 + A 1 1) * B 0 0
    let m₃ := A 0 0 * (B 0 1 - B 1 1)
    let m₄ := (A 0 1 + A 0 0) * B 1 1
    let m₅ := A 1 1 * (B 1 0 - B 0 0)
    let m₆ := (A 1 0 - A 0 0) * (B 0 0 + B 0 1)
    let m₇ := (A 0 1 - A 1 1) * (B 1 1 + B 1 0)
    (A * B) 0 0 = m₁ - m₄ + m₅ + m₇ ∧
    (A * B) 0 1 = m₃ + m₄ ∧
    (A * B) 1 0 = m₂ + m₅ ∧
    (A * B) 1 1 = m₁ - m₂ + m₃ + m₆ := by
  dsimp only
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [add_mul, mul_add, sub_mul, mul_sub]; abel)

end Strassen

/-! ### Extending an `(l, m, n)` scheme to an `(l + 1, m, n)` scheme (`main.tex:233-237`) -/

section SchemeExtension

variable (F : Type*) [Field F]

/-- Linear inclusion `Matrix (Fin l) (Fin m) F →ₗ[F] Matrix (Fin (l + 1)) (Fin m) F` padding the
last row with zeros. -/
def embedLeftMatrix (l m : ℕ) :
    Matrix (Fin l) (Fin m) F →ₗ[F] Matrix (Fin (l + 1)) (Fin m) F where
  toFun A := Matrix.of fun i j ↦
    if h : i.val < l then A ⟨i.val, h⟩ j else 0
  map_add' A₁ A₂ := by ext i j; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' r A := by ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    RingHom.id_apply]; split_ifs <;> simp

/-- Linear inclusion `Matrix (Fin n) (Fin l) F →ₗ[F] Matrix (Fin n) (Fin (l + 1)) F` padding the
last column with zeros. -/
def embedOutMatrix (n l : ℕ) :
    Matrix (Fin n) (Fin l) F →ₗ[F] Matrix (Fin n) (Fin (l + 1)) F where
  toFun C := Matrix.of fun k i ↦
    if h : i.val < l then C k ⟨i.val, h⟩ else 0
  map_add' C₁ C₂ := by ext k i; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' r C := by ext k i; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    RingHom.id_apply]; split_ifs <;> simp

private lemma embedLeftMatrix_matUnit (l m : ℕ) (i : Fin l) (j : Fin m) :
    embedLeftMatrix F l m (matUnit F i j) = matUnit F i.castSucc j := by
  ext a b
  simp only [embedLeftMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    matUnit_apply]
  by_cases ha : a.val < l
  · simp only [ha, ↓reduceDIte]
    have hiff : (i = ⟨a.val, ha⟩ ∧ j = b) ↔ (i.castSucc = a ∧ j = b) := by
      simp [Fin.ext_iff]
    simp [hiff]
  · simp only [ha, ↓reduceDIte]
    have hne : i.castSucc ≠ a := fun h ↦ ha (h ▸ i.2)
    simp [hne]

private lemma embedOutMatrix_matUnit (n l : ℕ) (k : Fin n) (i : Fin l) :
    embedOutMatrix F n l (matUnit F k i) = matUnit F k i.castSucc := by
  ext a b
  simp only [embedOutMatrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    matUnit_apply]
  by_cases hb : b.val < l
  · simp only [hb, ↓reduceDIte]
    have hiff : (k = a ∧ i = ⟨b.val, hb⟩) ↔ (k = a ∧ i.castSucc = b) := by
      simp [Fin.ext_iff]
    simp [hiff]
  · simp only [hb, ↓reduceDIte]
    have hne : i.castSucc ≠ b := fun h ↦ hb (h ▸ i.2)
    simp [hne]

/-- Linear inclusion of `(l, m, n)` tensor space into `(l + 1, m, n)` tensor space
(`main.tex:233`). -/
noncomputable def embedMatMulTensor (l m n : ℕ) :
    MatMulTensorSpace F l m n →ₗ[F] MatMulTensorSpace F (l + 1) m n :=
  liftTensor3 F
    (LinearMap.mk₂' F F
      (fun A B ↦
        { toFun := fun C ↦ pureTensor F (embedLeftMatrix F l m A) B (embedOutMatrix F n l C)
          map_add' := fun C₁ C₂ ↦ by rw [map_add, pureTensor_add_right]
          map_smul' := fun r C ↦ by
            simp only [map_smul, RingHom.id_apply, pureTensor_smul_right] })
      (fun A₁ A₂ B ↦ by ext C; simp [map_add, pureTensor_add_left])
      (fun r A B ↦ by ext C; simp [map_smul, pureTensor_smul_left])
      (fun A B₁ B₂ ↦ by ext C; simp [pureTensor_add_mid])
      (fun r A B ↦ by ext C; simp [pureTensor_smul_mid]))

/-- Action of `embedMatMulTensor` on a pure tensor. -/
@[simp]
theorem embedMatMulTensor_pureTensor (l m n : ℕ)
    (A : Matrix (Fin l) (Fin m) F) (B : Matrix (Fin m) (Fin n) F)
    (C : Matrix (Fin n) (Fin l) F) :
    embedMatMulTensor F l m n (pureTensor F A B C) =
      pureTensor F (embedLeftMatrix F l m A) B (embedOutMatrix F n l C) := by
  simp [embedMatMulTensor]

/-- Extending an `(l, m, n)` scheme `S` by the `m * n` standard terms for the last row produces an
`(l + 1, m, n)` scheme (`main.tex:233-237`). -/
noncomputable def extendMatMulScheme {l m n : ℕ} (S : MatMulScheme F l m n) :
    MatMulScheme F (l + 1) m n where
  terms := S.terms.map (embedMatMulTensor F l m n) +
    (Finset.univ : Finset (Fin m × Fin n)).val.map fun p ↦
      pureTensor F (matUnit F (Fin.last l) p.1) (matUnit F p.1 p.2)
        (matUnit F p.2 (Fin.last l))
  isRankOne := by
    intro x hx
    rcases Multiset.mem_add.1 hx with h1 | h2
    · rcases Multiset.mem_map.1 h1 with ⟨t, ht, rfl⟩
      rcases (isRankOne_iff F).1 (S.isRankOne t ht) with ⟨A, B, C, rfl⟩
      rw [embedMatMulTensor_pureTensor]
      exact isRankOne_pureTensor F _ _ _
    · rcases Multiset.mem_map.1 h2 with ⟨p, _, rfl⟩
      exact isRankOne_pureTensor F _ _ _
  sum_eq := by
    rw [Multiset.sum_add, ← map_multiset_sum, S.sum_eq]
    rw [matMulTensor_eq_sum, matMulTensor_eq_sum, Fin.sum_univ_castSucc]
    congr 1
    · simp only [map_sum, embedMatMulTensor_pureTensor, embedLeftMatrix_matUnit,
        embedOutMatrix_matUnit]
    · change ∑ p : Fin m × Fin n,
        pureTensor F (matUnit F (Fin.last l) p.1) (matUnit F p.1 p.2)
          (matUnit F p.2 (Fin.last l)) = _
      rw [Fintype.sum_prod_type]

/-- Rank of the extended `(l + 1, m, n)` scheme equals `S.rank + m * n` (`main.tex:235`). -/
@[simp]
theorem extendMatMulScheme_rank {l m n : ℕ} (S : MatMulScheme F l m n) :
    (extendMatMulScheme F S).rank = S.rank + m * n := by
  simp [TensorScheme.rank_eq_card, extendMatMulScheme]

/-- Tensor-rank recurrence $\mathrm{rk}(\mathcal{M}_{l+1,m,n}) \le \mathrm{rk}(\mathcal{M}_{l,m,n})
+ mn$ (`main.tex:233-237`). -/
theorem tensorRank_matMulTensor_succ_left_le (l m n : ℕ) :
    tensorRank F (matMulTensor F (l + 1) m n) ≤ tensorRank F (matMulTensor F l m n) + m * n := by
  rcases exists_tensorScheme_rank_eq F (matMulTensor F l m n) with ⟨S, hS⟩
  calc tensorRank F (matMulTensor F (l + 1) m n)
      ≤ (extendMatMulScheme F S).rank := (extendMatMulScheme F S).tensorRank_le_rank
    _ = S.rank + m * n := extendMatMulScheme_rank F S
    _ = tensorRank F (matMulTensor F l m n) + m * n := by rw [hS]

end SchemeExtension

/-! ### Commutative evaluation over an arbitrary commutative `F`-algebra `R` -/

section CommutativeEval

variable (F : Type*) [Field F]

/-- Linear evaluation of `u = (X, Y) ∈ CommInputSpace F l m n` on matrices `(A, B)` over an
`F`-algebra `R`. -/
def evalCommInput {R : Type*} [CommRing R] [Algebra F R] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    CommInputSpace F l m n →ₗ[F] R where
  toFun u := (∑ i : Fin l, ∑ j : Fin m, u.1 i j • A i j) +
    (∑ j : Fin m, ∑ k : Fin n, u.2 j k • B j k)
  map_add' u₁ u₂ := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r u := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_smul, ← Finset.smul_sum, ← smul_add]

/-- Evaluation of `commMatUnitA F l m n i j` picks out `A i j`. -/
@[simp]
theorem evalCommInput_commMatUnitA {R : Type*} [CommRing R] [Algebra F R] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) (i : Fin l) (j : Fin m) :
    evalCommInput F A B (commMatUnitA F l m n i j) = A i j := by
  classical
  simp only [evalCommInput, LinearMap.coe_mk, AddHom.coe_mk, Matrix.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero, matUnit_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ ↦ by simp [Ne.symm hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Evaluation of `commMatUnitB F l m n j k` picks out `B j k`. -/
@[simp]
theorem evalCommInput_commMatUnitB {R : Type*} [CommRing R] [Algebra F R] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) (j : Fin m) (k : Fin n) :
    evalCommInput F A B (commMatUnitB F l m n j k) = B j k := by
  classical
  simp only [evalCommInput, LinearMap.coe_mk, AddHom.coe_mk, Matrix.zero_apply, zero_smul,
    Finset.sum_const_zero, zero_add, matUnit_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [Ne.symm hk']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro j' _ hj'; refine Finset.sum_eq_zero fun k' _ ↦ by simp [Ne.symm hj']
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Evaluation map `CommMatMulTensorSpace F l m n →ₗ[F] Matrix (Fin l) (Fin n) R` associated to
matrices `A, B` over a commutative `F`-algebra `R`. Because `R` is commutative, the symmetry
relation `u₁ ⊗ u₂ ⊗ w - u₂ ⊗ u₁ ⊗ w` lies in the kernel. -/
noncomputable def evalCommTensor {R : Type*} [CommRing R] [Algebra F R] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    CommMatMulTensorSpace F l m n →ₗ[F] Matrix (Fin l) (Fin n) R :=
  liftCommTensor F
    (LinearMap.mk₂' F F
      (fun u₁ u₂ ↦
        { toFun := fun w ↦
            Matrix.of fun i k ↦ w k i • (evalCommInput F A B u₁ * evalCommInput F A B u₂)
          map_add' := fun w₁ w₂ ↦ by ext i k; simp [add_smul]
          map_smul' := fun r w ↦ by
            ext i k
            simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
              mul_smul] })
      (fun u₁ u₁' u₂ ↦ by ext w i k; simp [add_mul, smul_add])
      (fun r u₁ u₂ ↦ by
        ext w i k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, map_smul, smul_mul_assoc,
          LinearMap.smul_apply, Matrix.smul_apply]
        rw [smul_comm])
      (fun u₁ u₂ u₂' ↦ by ext w i k; simp [mul_add, smul_add])
      (fun r u₁ u₂ ↦ by
        ext w i k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, map_smul, mul_smul_comm,
          LinearMap.smul_apply, Matrix.smul_apply]
        rw [smul_comm]))
    (fun u₁ u₂ w ↦ by
      ext i k
      simp only [LinearMap.mk₂'_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      rw [mul_comm])

/-- Evaluation of `evalCommTensor` on a rank-one commutative tensor `commPure F u₁ u₂ w` uses a
single multiplication in `R` (`evalCommInput F A B u₁ * evalCommInput F A B u₂`). -/
theorem evalCommTensor_commPure {R : Type*} [CommRing R] [Algebra F R] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R)
    (u₁ u₂ : CommInputSpace F l m n) (w : CommOutputSpace F n l) (i : Fin l) (k : Fin n) :
    evalCommTensor F A B (commPure F u₁ u₂ w) i k =
      w k i • (evalCommInput F A B u₁ * evalCommInput F A B u₂) := by
  simp [evalCommTensor]

/-- Evaluating `commMatMulTensor F l m n` on `(A, B)` over any commutative `F`-algebra `R`
computes the matrix product `A * B`. -/
theorem evalCommTensor_commMatMulTensor {R : Type*} [CommRing R] [Algebra F R] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    evalCommTensor F A B (commMatMulTensor F l m n) = A * B := by
  classical
  rw [commMatMulTensor_eq_sum]
  ext a b
  simp only [map_sum, Matrix.sum_apply, evalCommTensor_commPure, evalCommInput_commMatUnitA,
    evalCommInput_commMatUnitB, matUnit_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb; simp [hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Every `(l, m, n)` commutative scheme `S` evaluates to exact matrix multiplication `A * B`
over every commutative `F`-algebra `R` using `S.rank` multiplications in `R`. -/
theorem CommMatMulScheme.eval_eq_mul {R : Type*} [CommRing R] [Algebra F R] {l m n : ℕ}
    (S : CommMatMulScheme F l m n) (A : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) :
    (S.terms.map (evalCommTensor F A B)).sum = A * B := by
  rw [← map_multiset_sum, S.sum_eq, evalCommTensor_commMatMulTensor]

end CommutativeEval

/-! ### Non-commutative evaluation over an arbitrary associative `F`-algebra `R` (Remark 2.6) -/

section NonCommEval

variable (F : Type*) [Field F]

/-- Linear pairing `∑ i j, X i j • A i j` of a scalar coefficient matrix with a matrix over an
associative `F`-algebra `R`. -/
def evalMatLinear {R : Type*} [Ring R] [Algebra F R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) : Matrix (Fin p) (Fin q) F →ₗ[F] R where
  toFun X := ∑ i : Fin p, ∑ j : Fin q, X i j • A i j
  map_add' X₁ X₂ := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r X := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum]

/-- Evaluation of `matUnit F i j` under `evalMatLinear` extracts `A i j`. -/
@[simp]
theorem evalMatLinear_matUnit {R : Type*} [Ring R] [Algebra F R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R) (i : Fin p) (j : Fin q) :
    evalMatLinear F A (matUnit F i j) = A i j := by
  classical
  simp only [evalMatLinear, LinearMap.coe_mk, AddHom.coe_mk, matUnit_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ ↦ by simp [Ne.symm hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Evaluation map `MatMulTensorSpace F l m n →ₗ[F] Matrix (Fin l) (Fin n) R` associated to
matrices `A, B` over any associative (not necessarily commutative) `F`-algebra `R`
(Remark 2.6, `main.tex:136-138`). -/
noncomputable def evalMatMulTensor {R : Type*} [Ring R] [Algebra F R] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    MatMulTensorSpace F l m n →ₗ[F] Matrix (Fin l) (Fin n) R :=
  liftTensor3 F
    (LinearMap.mk₂' F F
      (fun X Y ↦
        { toFun := fun W ↦
            Matrix.of fun i k ↦ W k i • (evalMatLinear F A X * evalMatLinear F B Y)
          map_add' := fun W₁ W₂ ↦ by ext i k; simp [add_smul]
          map_smul' := fun r W ↦ by
            ext i k
            simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
              mul_smul] })
      (fun X₁ X₂ Y ↦ by ext W i k; simp [map_add, add_mul, smul_add])
      (fun r X Y ↦ by
        ext W i k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, map_smul, smul_mul_assoc,
          LinearMap.smul_apply, Matrix.smul_apply]
        rw [smul_comm])
      (fun X Y₁ Y₂ ↦ by ext W i k; simp [map_add, mul_add, smul_add])
      (fun r X Y ↦ by
        ext W i k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, map_smul, mul_smul_comm,
          LinearMap.smul_apply, Matrix.smul_apply]
        rw [smul_comm]))

/-- Evaluation of `evalMatMulTensor` on a pure tensor. -/
@[simp]
theorem evalMatMulTensor_pureTensor {R : Type*} [Ring R] [Algebra F R] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R)
    (X : Matrix (Fin l) (Fin m) F) (Y : Matrix (Fin m) (Fin n) F)
    (W : Matrix (Fin n) (Fin l) F) :
    evalMatMulTensor F A B (pureTensor F X Y W) =
      Matrix.of fun i k ↦ W k i • (evalMatLinear F A X * evalMatLinear F B Y) := by
  simp [evalMatMulTensor]

/-- Evaluating `matMulTensor F l m n` on `(A, B)` over any associative `F`-algebra `R` computes
exact matrix multiplication `A * B`. -/
theorem evalMatMulTensor_matMulTensor {R : Type*} [Ring R] [Algebra F R] {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) :
    evalMatMulTensor F A B (matMulTensor F l m n) = A * B := by
  classical
  rw [matMulTensor_eq_sum]
  ext a b
  simp only [map_sum, Matrix.sum_apply, evalMatMulTensor_pureTensor, evalMatLinear_matUnit,
    Matrix.mul_apply]
  simp only [matUnit_apply]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hkb; simp [hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- **Remark 2.6** (`main.tex:136-138`): every `(l, m, n)` matrix multiplication scheme `S`
evaluates to exact matrix multiplication `A * B` over every associative `F`-algebra `R` using
`S.rank` multiplications in `R`. -/
theorem MatMulScheme.eval_eq_mul {R : Type*} [Ring R] [Algebra F R] {l m n : ℕ}
    (S : MatMulScheme F l m n) (A : Matrix (Fin l) (Fin m) R)
    (B : Matrix (Fin m) (Fin n) R) :
    (S.terms.map (evalMatMulTensor F A B)).sum = A * B := by
  rw [← map_multiset_sum, S.sum_eq, evalMatMulTensor_matMulTensor]

end NonCommEval

end Papers.arxiv_2506_22113

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alex Dunbar, Elizabeth Newman, "Tensor-Tensor Products, Group Representations, and Semidefinite
Programming", arXiv:2507.12729 (2025-07-17), https://arxiv.org/abs/2507.12729. Original paper
copyright (c) 2025 Alex Dunbar and Elizabeth Newman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2507.12729/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2507_12729.Notation

/-!
# The $\star_M$-Product, Matrix Mimetic Algebra, and Tensor Inner Products

Formalization of the $\star_M$-product of order-3 tensors, tensor matricization, the matrix
mimetic algebra ($\star_M$-identity, $\star_M$-conjugate transpose, $\star_M$-Hermitian/symmetric
and $\star_M$-unitary/orthogonal tensors), and Frobenius tensor inner product identities.

## Main declarations

* **Tensor $\star_M$-Product**: `starMProd`, `starMProd_eq_mode3Prod_faceProd`,
  `mode3Prod_starMProd`, `bdiag_mode3Prod_starMProd`, `starMProd_assoc`.
* **Tensor Matricization**: `matM`, `matM_starMProd`, `stackVec`, `stackVec_starMProd`,
  `kronMatRep`.
* **Matrix Mimetic Algebra**: `starMId`, `starMConjTranspose`, `IsStarMHermitian`,
  `IsStarMUnitary`, together with transform-domain characterizations.
* **Tensor Inner Product**: `tensorInner`, `tensorInner_eq_sum_frontalSlice`,
  `tensorInner_eq_sum_tube`, `tensorInner_mode3Prod_orthogonal`,
  `tensorInner_starMProd_left`, `tensorInner_starMProd_right_eq_outer`.

## Source correspondence

* `main.tex` (`arXiv:2507.12729v1`, Sections
  `\label{sec:notation}` and `\label{sec:Appendix_Proof}`):
  * $\star_M$-product (`\label{def:mprod}`, `\label{alg:Mprod}`): `starMProd`,
    `starMProd_eq_mode3Prod_faceProd`, `bdiag_mode3Prod_starMProd`.
  * Tensor matricization (`\label{eq:tensor_mat}`, `\label{eq:tensor_mat_full}`): `matM`,
    `stackVec`, `stackVec_starMProd`.
  * Matrix mimetic algebra (`\label{def:StarM_Transpose}`, `\label{def:starm_symmetric}`):
    `starMId`, `starMConjTranspose`, `IsStarMHermitian`, `IsStarMUnitary`.
  * Tensor inner product (`\label{eq:inner_prod}`, `\label{eq:inner_prod_facewise}`,
    `\label{eq:inner_prod_tube}`): `tensorInner`, `tensorInner_eq_sum_frontalSlice`,
    `tensorInner_eq_sum_tube`.
  * Inner-product identities (`\label{lem:Trace_transpose}`): `tensorInner_starMProd_left`,
    `tensorInner_starMProd_right_eq_outer`, `tensorInner_mode3Prod_orthogonal`.

## Formalization notes

* In `\label{eq:tensor_mat_full}`, the vector of ones multiplying $\mathrm{mat}_I(\mathcal{X})$
  for $\mathcal{X} \in \mathbb{F}^{n_2 \times 1 \times n_3}$ is written $\mathbb{1}_{n_2 n_3}$
  rather than $\mathbb{1}_{n_3}$; since $\mathrm{mat}_I(\mathcal{X})$ has dimensions
  $n_2 n_3 \times n_3$, we multiply by $\mathbb{1}_{n_3}$ in `stackVec_eq_matM_one_mulVec`.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2507_12729

/-! ### 1. Tensor $\star_M$-Product and Algorithm 1 -/

section TensorStarM

/-- The $\star_M$-product $\mathcal{A} \star_M \mathcal{B}$ of order-3 tensors
$\mathcal{A} \in \mathbb{k}^{n_1 \times m \times n_3}$ and
$\mathcal{B} \in \mathbb{k}^{m \times n_2 \times n_3}$, defined entrywise by summing tubal
$\star_M$-products. -/
noncomputable def starMProd {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    Fin n₁ → Fin n₂ → Fin n₃ → 𝕜 :=
  fun i j ↦ ∑ l : Fin m, vec (tubeStarM M (tubeOf A i l) (tubeOf B l j))

theorem starMProd_def {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    starMProd M A B =
      fun i j ↦ ∑ l : Fin m, vec (tubeStarM M (tubeOf A i l) (tubeOf B l j)) := rfl

@[simp, grind =]
theorem tubeOf_starMProd {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜)
    (i : Fin n₁) (j : Fin n₂) :
    tubeOf (starMProd M A B) i j =
      ∑ l : Fin m, tubeStarM M (tubeOf A i l) (tubeOf B l j) := by
  ext a b k
  rw [tubeOf_apply, Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp [starMProd_def]

@[simp, grind =]
theorem starMProd_apply_tube {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜)
    (i : Fin n₁) (j : Fin n₂) (k : Fin n₃) :
    starMProd M A B i j k = ∑ l : Fin m, tubeStarM M (tubeOf A i l) (tubeOf B l j) 0 0 k := by
  simp [starMProd_def, vec_apply]

private lemma mode3Prod_tubeOf_vec_mul {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜)
    (i : Fin n₁) (j : Fin n₂) (s : Fin n₃) :
    (M *ᵥ (starMProd M A B i j)) s =
      ∑ l : Fin m,
        ((M * M⁻¹) *ᵥ (fun r ↦ (M *ᵥ A i l) r * (M *ᵥ B l j) r)) s := by
  have h1 : ∀ l : Fin m,
      vec (tubeStarM M (tubeOf A i l) (tubeOf B l j)) =
        M⁻¹ *ᵥ (fun r ↦ (M *ᵥ A i l) r * (M *ᵥ B l j) r) := by
    intro l
    rw [tubeStarM_def, vec_mode3Prod]
    congr 1
  simp only [starMProd_def]
  rw [Matrix.mulVec_sum]
  simp_rw [h1, Matrix.mulVec_mulVec, Finset.sum_apply]

/-- In the transform domain, the $\star_M$-product reduces to the facewise product when $M$ is
invertible. -/
theorem mode3Prod_starMProd {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    mode3Prod (starMProd M A B) M = faceProd (mode3Prod A M) (mode3Prod B M) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  ext i j s
  have h := mode3Prod_tubeOf_vec_mul M A B i j s
  rw [hMM] at h
  simp_rw [Matrix.one_mulVec] at h
  exact h

/-- Equivalence between `starMProd` and Algorithm 1: transforming via $M$, multiplying facewise,
and transforming back via $M^{-1}$. -/
theorem starMProd_eq_mode3Prod_faceProd {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    starMProd M A B = mode3Prod (faceProd (mode3Prod A M) (mode3Prod B M)) M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [← mode3Prod_starMProd hM A B, mode3Prod_inv_cancel _ (Matrix.nonsing_inv_mul M hdet)]

/-- Frontal slices of $\mathcal{A} \star_M \mathcal{B}$ in the transform domain equal the
products of corresponding frontal slices. -/
@[simp]
theorem frontalSlice_mode3Prod_starMProd {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) (k : Fin n₃) :
    frontalSlice (mode3Prod (starMProd M A B) M) k =
      frontalSlice (mode3Prod A M) k * frontalSlice (mode3Prod B M) k := by
  rw [mode3Prod_starMProd hM, frontalSlice_faceProd]

/-- Block diagonalization turns the transformed $\star_M$-product into matrix multiplication. -/
theorem bdiag_mode3Prod_starMProd {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    bdiag (mode3Prod (starMProd M A B) M) =
      bdiag (mode3Prod A M) * bdiag (mode3Prod B M) := by
  rw [mode3Prod_starMProd hM, bdiag_faceProd]

/-- Associativity of the tensor $\star_M$-product when $M$ is invertible. -/
theorem starMProd_assoc {𝕜 : Type*} [CommRing 𝕜] {n₁ m₁ m₂ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (A : Fin n₁ → Fin m₁ → Fin n₃ → 𝕜) (B : Fin m₁ → Fin m₂ → Fin n₃ → 𝕜)
    (C : Fin m₂ → Fin n₂ → Fin n₃ → 𝕜) :
    starMProd M (starMProd M A B) C = starMProd M A (starMProd M B C) := by
  rw [starMProd_eq_mode3Prod_faceProd hM, starMProd_eq_mode3Prod_faceProd hM A (starMProd M B C),
    mode3Prod_starMProd hM A B, mode3Prod_starMProd hM B C, faceProd_assoc]

@[simp]
theorem starMProd_zero_left {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    starMProd M (0 : Fin n₁ → Fin m → Fin n₃ → 𝕜) B = 0 := by
  ext i j k
  have h0 : ∀ l : Fin m, tubeOf (0 : Fin n₁ → Fin m → Fin n₃ → 𝕜) i l = 0 := fun _ ↦ rfl
  simp [starMProd_apply_tube, h0]

@[simp]
theorem starMProd_zero_right {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) :
    starMProd M A (0 : Fin m → Fin n₂ → Fin n₃ → 𝕜) = 0 := by
  ext i j k
  have h0 : ∀ l : Fin m, tubeOf (0 : Fin m → Fin n₂ → Fin n₃ → 𝕜) l j = 0 := fun _ ↦ rfl
  simp [starMProd_apply_tube, h0]

theorem starMProd_add_left {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (A₁ A₂ : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    starMProd M (A₁ + A₂) B = starMProd M A₁ B + starMProd M A₂ B := by
  ext i j k
  have hadd : ∀ l : Fin m, tubeOf (A₁ + A₂) i l = tubeOf A₁ i l + tubeOf A₂ i l := fun _ ↦ rfl
  simp only [starMProd_apply_tube, hadd, tubeStarM_add_left, Pi.add_apply,
    Finset.sum_add_distrib]

theorem starMProd_add_right {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B₁ B₂ : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    starMProd M A (B₁ + B₂) = starMProd M A B₁ + starMProd M A B₂ := by
  ext i j k
  have hadd : ∀ l : Fin m, tubeOf (B₁ + B₂) l j = tubeOf B₁ l j + tubeOf B₂ l j := fun _ ↦ rfl
  simp only [starMProd_apply_tube, hadd, tubeStarM_add_right, Pi.add_apply,
    Finset.sum_add_distrib]

theorem starMProd_smul_left {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (c : 𝕜)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    starMProd M (c • A) B = c • starMProd M A B := by
  ext i j k
  have hsm : ∀ l : Fin m, tubeOf (c • A) i l = c • tubeOf A i l := fun _ ↦ rfl
  simp only [starMProd_apply_tube, hsm, tubeStarM_smul_left, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]

theorem starMProd_smul_right {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (c : 𝕜)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    starMProd M A (c • B) = c • starMProd M A B := by
  ext i j k
  have hsm : ∀ l : Fin m, tubeOf (c • B) l j = c • tubeOf B l j := fun _ ↦ rfl
  simp only [starMProd_apply_tube, hsm, tubeStarM_smul_right, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]

end TensorStarM

/-! ### 2. Tensor Matricization and Kronecker Matrix Representative -/

section Matricization

/-- The $M$-matricization $\mathrm{mat}_M(\mathcal{A}) \in \mathbb{k}^{n_1 n_3 \times n_2 n_3}$
whose $(i,j)$-th $n_3 \times n_3$ block is $\mathrm{diag}(M\,\mathrm{vec}(\mathcal{A}_{i,j,:}))$.
-/
def matM {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    Matrix (Fin n₁ × Fin n₃) (Fin n₂ × Fin n₃) 𝕜 :=
  Matrix.of fun ⟨i, k⟩ ⟨j, l⟩ ↦ if k = l then (M *ᵥ fun s ↦ A i j s) k else 0

theorem matM_def {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    matM M A = Matrix.of fun ⟨i, k⟩ ⟨j, l⟩ ↦ if k = l then (M *ᵥ fun s ↦ A i j s) k else 0 :=
  rfl

@[simp, grind =]
theorem matM_apply {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (p : Fin n₁ × Fin n₃) (q : Fin n₂ × Fin n₃) :
    matM M A p q = if p.2 = q.2 then (M *ᵥ fun s ↦ A p.1 q.1 s) p.2 else 0 := rfl

@[simp]
theorem matM_zero {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) :
    matM M (0 : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) = 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  change (if k = l then (M *ᵥ 0) k else 0) = 0
  simp [Matrix.mulVec_zero]

theorem matM_add {𝕜 : Type*} [Semiring 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    matM M (A + B) = matM M A + matM M B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  change (if k = l then (M *ᵥ (A i j + B i j)) k else 0) =
    (if k = l then (M *ᵥ A i j) k else 0) + (if k = l then (M *ᵥ B i j) k else 0)
  by_cases h : k = l <;> simp [h, Matrix.mulVec_add]

theorem matM_smul {𝕜 : Type*} [CommSemiring 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (c : 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    matM M (c • A) = c • matM M A := by
  ext ⟨i, k⟩ ⟨j, l⟩
  change (if k = l then (M *ᵥ (c • A i j)) k else 0) =
    c * (if k = l then (M *ᵥ A i j) k else 0)
  by_cases h : k = l <;> simp [h, Matrix.mulVec_smul]

/-- $M$-matricization converts the $\star_M$-product into matrix multiplication when $M$ is
invertible. -/
theorem matM_starMProd {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    matM M (starMProd M A B) = matM M A * matM M B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [matM_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hkl : k = l
  · subst hkl
    simp only [ite_true]
    have hmul : (M *ᵥ fun s ↦ starMProd M A B i j s) k = mode3Prod (starMProd M A B) M i j k :=
      rfl
    rw [hmul, mode3Prod_starMProd hM, faceProd_apply]
    symm
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp [mode3Prod_apply]
    · intro t _ htk; simp [htk.symm]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  · simp only [ite_eq_right hkl]
    symm
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases hkt : k = t
    · subst hkt; simp [hkl]
    · simp [hkt]

/-- Vertically stacks the tubes of a lateral slice
$\mathcal{X} \in \mathbb{k}^{n \times 1 \times n_3}$ into a vector in $\mathbb{k}^{n \times n_3}$.
-/
def stackVec {𝕜 : Type*} {n n₃ : ℕ} (X : Fin n → Fin 1 → Fin n₃ → 𝕜) :
    (Fin n × Fin n₃) → 𝕜 :=
  fun ⟨i, k⟩ ↦ X i 0 k

theorem stackVec_def {𝕜 : Type*} {n n₃ : ℕ} (X : Fin n → Fin 1 → Fin n₃ → 𝕜) :
    stackVec X = fun ⟨i, k⟩ ↦ X i 0 k := rfl

@[simp, grind =]
theorem stackVec_apply {𝕜 : Type*} {n n₃ : ℕ} (X : Fin n → Fin 1 → Fin n₃ → 𝕜)
    (i : Fin n) (k : Fin n₃) : stackVec X (i, k) = X i 0 k := rfl

/-- Linear isomorphism between lateral slices $\mathbb{k}^{n \times 1 \times n_3}$ and stacked
vectors $\mathbb{k}^{n \times n_3}$. -/
def stackVecLinearEquiv (𝕜 : Type*) [Semiring 𝕜] (n n₃ : ℕ) :
    (Fin n → Fin 1 → Fin n₃ → 𝕜) ≃ₗ[𝕜] (Fin n × Fin n₃ → 𝕜) where
  toFun := stackVec
  invFun x i _ k := x (i, k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by ext i j k; rw [Subsingleton.elim j 0]; rfl
  right_inv _ := rfl

@[simp, grind =]
theorem stackVecLinearEquiv_apply (𝕜 : Type*) [Semiring 𝕜] (n n₃ : ℕ)
    (X : Fin n → Fin 1 → Fin n₃ → 𝕜) : stackVecLinearEquiv 𝕜 n n₃ X = stackVec X := rfl

@[simp, grind =]
theorem stackVecLinearEquiv_symm_apply (𝕜 : Type*) [Semiring 𝕜] (n n₃ : ℕ)
    (x : Fin n × Fin n₃ → 𝕜) (i : Fin n) (j : Fin 1) (k : Fin n₃) :
    (stackVecLinearEquiv 𝕜 n n₃).symm x i j k = x (i, k) := rfl

/-- Vectorization identity $x = \mathrm{mat}_I(\mathcal{X})\mathbb{1}_{n_3}$. -/
theorem stackVec_eq_matM_one_mulVec {𝕜 : Type*} [Semiring 𝕜] {n n₃ : ℕ}
    (X : Fin n → Fin 1 → Fin n₃ → 𝕜) :
    stackVec X = matM (1 : Matrix (Fin n₃) (Fin n₃) 𝕜) X *ᵥ (fun _ ↦ 1) := by
  ext ⟨i, k⟩
  simp only [stackVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_one, matM_apply, mul_one]
  rw [Finset.sum_eq_single k]
  · simp [Matrix.one_apply]
  · intro l _ hlk; simp [hlk.symm]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- The matrix representative $(I_{n_1} \otimes M^{-1})\,\mathrm{mat}_M(\mathcal{A})\,(I_{n_2}
\otimes M)$ of left $\star_M$-multiplication by $\mathcal{A}$. -/
noncomputable def kronMatRep {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    Matrix (Fin n₁ × Fin n₃) (Fin n₂ × Fin n₃) 𝕜 :=
  ((1 : Matrix (Fin n₁) (Fin n₁) 𝕜) ⊗ₖ M⁻¹) * matM M A *
    ((1 : Matrix (Fin n₂) (Fin n₂) 𝕜) ⊗ₖ M)

theorem kronMatRep_def {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    kronMatRep M A =
      ((1 : Matrix (Fin n₁) (Fin n₁) 𝕜) ⊗ₖ M⁻¹) * matM M A *
        ((1 : Matrix (Fin n₂) (Fin n₂) 𝕜) ⊗ₖ M) := rfl

theorem kronMatRep_zero {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) :
    kronMatRep M (0 : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) = 0 := by
  simp [kronMatRep_def]

theorem kronMatRep_add {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    kronMatRep M (A + B) = kronMatRep M A + kronMatRep M B := by
  simp [kronMatRep_def, matM_add, Matrix.mul_add, Matrix.add_mul]

theorem kronMatRep_smul {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (c : 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    kronMatRep M (c • A) = c • kronMatRep M A := by
  simp [kronMatRep_def, matM_smul]

/-- Explicit $(i,j)$-block formula for `kronMatRep`. -/
theorem kronMatRep_apply {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜)
    (i : Fin n₁) (k : Fin n₃) (j : Fin n₂) (l : Fin n₃) :
    kronMatRep M A (i, k) (j, l) =
      (M⁻¹ * Matrix.diagonal (M *ᵥ fun s ↦ A i j s) * M) k l := by
  rw [kronMatRep_def, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, matM_apply]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true, one_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, one_mul]
      rw [Finset.sum_eq_single r]
      · simp only [ite_true]
        symm
        rw [Finset.sum_eq_single r]
        · simp [Matrix.diagonal_apply_eq]
        · intro s _ hsr; simp [Matrix.diagonal_apply_ne _ hsr]
        · intro hr; exact False.elim (hr (Finset.mem_univ r))
      · intro s _ hsr; simp [hsr]
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    · intro i' _ hi'
      simp [hi'.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [hj']
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Multiplicativity of the Kronecker matrix representative when $M$ is invertible. -/
theorem kronMatRep_starMProd {𝕜 : Type*} [CommRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    kronMatRep M (starMProd M A B) = kronMatRep M A * kronMatRep M B := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hKM : ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ M) *
      ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ M⁻¹) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_nonsing_inv M hdet,
      Matrix.one_kronecker_one]
  rw [kronMatRep_def, matM_starMProd hM]
  calc ((1 : Matrix (Fin n₁) (Fin n₁) 𝕜) ⊗ₖ M⁻¹) * (matM M A * matM M B) *
        ((1 : Matrix (Fin n₂) (Fin n₂) 𝕜) ⊗ₖ M)
      = ((1 : Matrix (Fin n₁) (Fin n₁) 𝕜) ⊗ₖ M⁻¹) * matM M A *
          (1 : Matrix (Fin m × Fin n₃) (Fin m × Fin n₃) 𝕜) * matM M B *
          ((1 : Matrix (Fin n₂) (Fin n₂) 𝕜) ⊗ₖ M) := by simp [Matrix.mul_assoc]
    _ = ((1 : Matrix (Fin n₁) (Fin n₁) 𝕜) ⊗ₖ M⁻¹) * matM M A *
          (((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ M) *
            ((1 : Matrix (Fin m) (Fin m) 𝕜) ⊗ₖ M⁻¹)) *
          matM M B * ((1 : Matrix (Fin n₂) (Fin n₂) 𝕜) ⊗ₖ M) := by rw [hKM]
    _ = kronMatRep M A * kronMatRep M B := by simp only [kronMatRep_def, Matrix.mul_assoc]

/-- Action of left $\star_M$-multiplication on stacked vectors via `kronMatRep`. -/
theorem stackVec_starMProd {𝕜 : Type*} [CommRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (X : Fin n₂ → Fin 1 → Fin n₃ → 𝕜) :
    stackVec (starMProd M A X) = kronMatRep M A *ᵥ stackVec X := by
  ext ⟨i, k⟩
  simp only [stackVec_apply, starMProd_def, Finset.sum_apply, vec_apply,
    tubeStarM_eq_tube_tubalRep_mulVec, tube_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [tubalRep_def, vec_def, tubeOf_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [kronMatRep_apply]

end Matricization

/-! ### 3. Matrix Mimetic Algebra -/

section MatrixMimetic

/-- The $\star_M$-identity tensor $\mathcal{I}_M \in \mathbb{k}^{n \times n \times n_3}$ with
diagonal tubes $\mathbf{e}_M$ and off-diagonal zero tubes. -/
noncomputable def starMId {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (n : ℕ) : Fin n → Fin n → Fin n₃ → 𝕜 :=
  fun i j ↦ if i = j then vec (tubeId M) else 0

theorem starMId_def {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (n : ℕ) : starMId M n = fun i j ↦ if i = j then vec (tubeId M) else 0 := rfl

@[simp, grind =]
theorem starMId_apply {𝕜 : Type*} [CommRing 𝕜] {n₃ : ℕ} (M : Matrix (Fin n₃) (Fin n₃) 𝕜)
    (n : ℕ) (i j : Fin n) : starMId M n i j = if i = j then vec (tubeId M) else 0 := rfl

@[simp]
theorem mode3Prod_starMId {𝕜 : Type*} [CommRing 𝕜] {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) :
    mode3Prod (starMId M n) M = faceId n n₃ 𝕜 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  ext i j k
  rw [mode3Prod_apply, starMId_def, faceId_apply]
  dsimp only
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    change (M *ᵥ vec (tubeId M)) k = 1
    rw [vec_tubeId, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · simp only [hij, ite_false]
    exact congrFun (Matrix.mulVec_zero M) k

theorem frontalSlice_mode3Prod_starMId {𝕜 : Type*} [CommRing 𝕜] {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) (k : Fin n₃) :
    frontalSlice (mode3Prod (starMId M n) M) k = 1 := by
  rw [mode3Prod_starMId hM, frontalSlice_faceId]

@[simp]
theorem matM_starMId {𝕜 : Type*} [CommRing 𝕜] {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) :
    matM M (starMId M n) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  have h : (M *ᵥ fun s ↦ starMId M n i j s) k = mode3Prod (starMId M n) M i j k := rfl
  rw [matM_apply, h, mode3Prod_starMId hM, faceId_apply, Matrix.one_apply]
  by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]

@[simp]
theorem starMProd_starMId_left {𝕜 : Type*} [CommRing 𝕜] {n m n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (A : Fin n → Fin m → Fin n₃ → 𝕜) : starMProd M (starMId M n) A = A := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [starMProd_eq_mode3Prod_faceProd hM, mode3Prod_starMId hM, faceProd_faceId_left,
    mode3Prod_inv_cancel _ (Matrix.nonsing_inv_mul M hdet)]

@[simp]
theorem starMProd_starMId_right {𝕜 : Type*} [CommRing 𝕜] {n m n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (A : Fin n → Fin m → Fin n₃ → 𝕜) : starMProd M A (starMId M m) = A := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [starMProd_eq_mode3Prod_faceProd hM, mode3Prod_starMId hM, faceProd_faceId_right,
    mode3Prod_inv_cancel _ (Matrix.nonsing_inv_mul M hdet)]

/-- The $\star_M$-conjugate transpose $\mathcal{A}^H$, defined in the transform domain by taking
the matrix conjugate transpose of every transformed frontal slice. -/
noncomputable def starMConjTranspose {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    Fin n₂ → Fin n₁ → Fin n₃ → 𝕜 :=
  mode3Prod (fun i j k ↦ star (mode3Prod A M j i k)) M⁻¹

theorem starMConjTranspose_def {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    starMConjTranspose M A = mode3Prod (fun i j k ↦ star (mode3Prod A M j i k)) M⁻¹ := rfl

@[simp]
theorem mode3Prod_starMConjTranspose {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    mode3Prod (starMConjTranspose M A) M = fun i j k ↦ star (mode3Prod A M j i k) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [starMConjTranspose_def, mode3Prod_inv_cancel _ (Matrix.mul_nonsing_inv M hdet)]

theorem frontalSlice_mode3Prod_starMConjTranspose {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {n₁ n₂ n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) (k : Fin n₃) :
    frontalSlice (mode3Prod (starMConjTranspose M A) M) k =
      (frontalSlice (mode3Prod A M) k)ᴴ := by
  ext i j; simp [mode3Prod_starMConjTranspose hM]

/-- Over $\mathbb{R}$, the $\star_M$-transpose reduces to swapping the first two indices (or
equivalently transposing each frontal slice). -/
@[simp]
theorem starMConjTranspose_real_eq {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : IsUnit M) (A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    starMConjTranspose M A = fun i j k ↦ A j i k := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have htr : (fun i j k ↦ star (mode3Prod A M j i k)) = mode3Prod (fun i j k ↦ A j i k) M := by
    ext i j k; simp [mode3Prod_apply]
  rw [starMConjTranspose_def, htr, mode3Prod_inv_cancel _ (Matrix.nonsing_inv_mul M hdet)]

@[simp]
theorem starMConjTranspose_starMConjTranspose {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {n₁ n₂ n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    starMConjTranspose M (starMConjTranspose M A) = A := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [starMConjTranspose_def, mode3Prod_starMConjTranspose hM]
  have hid : (fun i j k ↦ star (star (mode3Prod A M i j k))) = mode3Prod A M := by
    ext i j k; simp
  rw [hid, mode3Prod_inv_cancel _ (Matrix.nonsing_inv_mul M hdet)]

/-- Reversal of order under $\star_M$-conjugate transpose:
$(\mathcal{A} \star_M \mathcal{B})^H = \mathcal{B}^H \star_M \mathcal{A}^H$. -/
theorem starMConjTranspose_starMProd {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n₁ m n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M)
    (A : Fin n₁ → Fin m → Fin n₃ → 𝕜) (B : Fin m → Fin n₂ → Fin n₃ → 𝕜) :
    starMConjTranspose M (starMProd M A B) =
      starMProd M (starMConjTranspose M B) (starMConjTranspose M A) := by
  rw [starMConjTranspose_def, mode3Prod_starMProd hM, starMProd_eq_mode3Prod_faceProd hM,
    mode3Prod_starMConjTranspose hM, mode3Prod_starMConjTranspose hM]
  congr 1
  ext i j k
  rw [faceProd_apply, faceProd_apply, star_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact star_mul _ _

@[simp]
theorem matM_starMConjTranspose {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    matM M (starMConjTranspose M A) = (matM M A)ᴴ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  have h1 : (M *ᵥ fun s ↦ starMConjTranspose M A i j s) k =
      mode3Prod (starMConjTranspose M A) M i j k := rfl
  simp only [matM_apply, Matrix.conjTranspose_apply, h1, mode3Prod_starMConjTranspose hM]
  by_cases hkl : k = l
  · subst hkl; simp [mode3Prod_apply]
  · have hlk : l ≠ k := Ne.symm hkl
    simp [hkl, hlk]

theorem kronMatRep_starMConjTranspose_real {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    kronMatRep M (starMConjTranspose M A) = (kronMatRep M A)ᵀ := by
  have hMMT : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM
  have hMTM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM
  have hunit : IsUnit M := ⟨⟨M, Mᵀ, hMMT, hMTM⟩, rfl⟩
  have hinv : M⁻¹ = Mᵀ := Matrix.inv_eq_left_inv hMTM
  have htrK : ∀ {p : ℕ} (X : Matrix (Fin n₃) (Fin n₃) ℝ),
      ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ X)ᵀ = (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ Xᵀ := by
    intro p X; ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
  rw [kronMatRep_def, matM_starMConjTranspose hunit]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [kronMatRep_def, hinv, Matrix.transpose_mul, Matrix.transpose_mul, htrK M, htrK Mᵀ,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- A square tensor $\mathcal{A} \in \mathbb{k}_M^{n \times n}$ is $\star_M$-Hermitian
(respectively $\star_M$-symmetric over $\mathbb{R}$) if $\mathcal{A}^H = \mathcal{A}$. -/
def IsStarMHermitian {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n → Fin n → Fin n₃ → 𝕜) : Prop :=
  starMConjTranspose M A = A

theorem isStarMHermitian_def {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n → Fin n → Fin n₃ → 𝕜) :
    IsStarMHermitian M A = (starMConjTranspose M A = A) := rfl

@[simp, grind =]
theorem isStarMHermitian_iff {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Fin n → Fin n → Fin n₃ → 𝕜) :
    IsStarMHermitian M A ↔ starMConjTranspose M A = A := Iff.rfl

theorem isStarMHermitian_iff_frontalSlice {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) (A : Fin n → Fin n → Fin n₃ → 𝕜) :
    IsStarMHermitian M A ↔ ∀ k : Fin n₃, (frontalSlice (mode3Prod A M) k).IsHermitian := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [isStarMHermitian_iff]
  constructor
  · intro h k
    change (frontalSlice (mode3Prod A M) k)ᴴ = frontalSlice (mode3Prod A M) k
    rw [← frontalSlice_mode3Prod_starMConjTranspose hM A k, h]
  · intro h
    have heq : mode3Prod (starMConjTranspose M A) M = mode3Prod A M := by
      ext i j k
      rw [mode3Prod_starMConjTranspose hM]
      exact congrFun (congrFun (h k).eq i) j
    have hinv := congrArg (fun T ↦ mode3Prod T M⁻¹) heq
    simpa only [mode3Prod_inv_cancel _ (Matrix.nonsing_inv_mul M hdet)] using hinv

theorem isStarMHermitian_real_iff {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : IsUnit M) (A : Fin n → Fin n → Fin n₃ → ℝ) :
    IsStarMHermitian M A ↔ ∀ i j k, A j i k = A i j k := by
  rw [isStarMHermitian_iff, starMConjTranspose_real_eq hM]
  exact ⟨fun h i j k ↦ congrFun (congrFun (congrFun h i) j) k,
    fun h ↦ funext fun i ↦ funext fun j ↦ funext fun k ↦ h i j k⟩

theorem isStarMHermitian_iff_matM {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) (A : Fin n → Fin n → Fin n₃ → 𝕜) :
    IsStarMHermitian M A ↔ (matM M A).IsHermitian := by
  rw [isStarMHermitian_iff_frontalSlice hM]
  constructor
  · intro h
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hkl : k = l
    · subst hkl
      have hk := congrFun (congrFun (h k).eq i) j
      simpa [matM_apply, mode3Prod_apply] using hk
    · have hlk : l ≠ k := Ne.symm hkl
      simp [matM_apply, hkl, hlk]
  · intro h k
    ext i j
    have hij := congrFun (congrFun h.eq (i, k)) (j, k)
    simpa [matM_apply, mode3Prod_apply] using hij

/-- A square tensor $\mathcal{Q} \in \mathbb{k}_M^{n \times n}$ is $\star_M$-unitary
(respectively $\star_M$-orthogonal over $\mathbb{R}$) if
$\mathcal{Q}^H \star_M \mathcal{Q} = \mathcal{Q} \star_M \mathcal{Q}^H = \mathcal{I}_M$. -/
def IsStarMUnitary {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (Q : Fin n → Fin n → Fin n₃ → 𝕜) : Prop :=
  starMProd M (starMConjTranspose M Q) Q = starMId M n ∧
    starMProd M Q (starMConjTranspose M Q) = starMId M n

theorem isStarMUnitary_def {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (Q : Fin n → Fin n → Fin n₃ → 𝕜) :
    IsStarMUnitary M Q =
      (starMProd M (starMConjTranspose M Q) Q = starMId M n ∧
        starMProd M Q (starMConjTranspose M Q) = starMId M n) := rfl

@[simp, grind =]
theorem isStarMUnitary_iff {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n n₃ : ℕ}
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (Q : Fin n → Fin n → Fin n₃ → 𝕜) :
    IsStarMUnitary M Q ↔
      starMProd M (starMConjTranspose M Q) Q = starMId M n ∧
        starMProd M Q (starMConjTranspose M Q) = starMId M n := Iff.rfl

theorem isStarMUnitary_iff_frontalSlice {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) 𝕜} (hM : IsUnit M) (Q : Fin n → Fin n → Fin n₃ → 𝕜) :
    IsStarMUnitary M Q ↔
      ∀ k : Fin n₃, frontalSlice (mode3Prod Q M) k ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [isStarMUnitary_iff]
  constructor
  · rintro ⟨_, h2⟩ k
    rw [Matrix.mem_unitaryGroup_iff]
    have hk := congrArg (fun T ↦ frontalSlice (mode3Prod T M) k) h2
    rw [frontalSlice_mode3Prod_starMProd hM, frontalSlice_mode3Prod_starMConjTranspose hM,
      frontalSlice_mode3Prod_starMId hM] at hk
    exact hk
  · intro h
    have hsl : ∀ k : Fin n₃,
        (frontalSlice (mode3Prod Q M) k)ᴴ * frontalSlice (mode3Prod Q M) k = 1 ∧
        frontalSlice (mode3Prod Q M) k * (frontalSlice (mode3Prod Q M) k)ᴴ = 1 :=
      fun k ↦ ⟨Matrix.mem_unitaryGroup_iff'.mp (h k), Matrix.mem_unitaryGroup_iff.mp (h k)⟩
    constructor
    · rw [← mode3Prod_inv_cancel (starMProd M (starMConjTranspose M Q) Q)
        (Matrix.nonsing_inv_mul M hdet),
        ← mode3Prod_inv_cancel (starMId M n) (Matrix.nonsing_inv_mul M hdet)]
      congr 1
      ext i j k
      have hk := congrFun (congrFun (hsl k).1 i) j
      simpa [← frontalSlice_apply, frontalSlice_mode3Prod_starMProd hM,
        frontalSlice_mode3Prod_starMConjTranspose hM, frontalSlice_mode3Prod_starMId hM] using hk
    · rw [← mode3Prod_inv_cancel (starMProd M Q (starMConjTranspose M Q))
        (Matrix.nonsing_inv_mul M hdet),
        ← mode3Prod_inv_cancel (starMId M n) (Matrix.nonsing_inv_mul M hdet)]
      congr 1
      ext i j k
      have hk := congrFun (congrFun (hsl k).2 i) j
      simpa [← frontalSlice_apply, frontalSlice_mode3Prod_starMProd hM,
        frontalSlice_mode3Prod_starMConjTranspose hM, frontalSlice_mode3Prod_starMId hM] using hk

end MatrixMimetic

/-! ### 4. Tensor Inner Product and Orthogonality Identities -/

section InnerProduct

/-- The Frobenius inner product $\langle \mathcal{A}, \mathcal{B} \rangle =
\sum_{i,j,k} \overline{\mathcal{A}_{i,j,k}} \mathcal{B}_{i,j,k}$ on order-3 tensors. -/
def tensorInner {𝕜 : Type*} [CommSemiring 𝕜] [Star 𝕜] {n₁ n₂ n₃ : ℕ}
    (A B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) : 𝕜 :=
  ∑ i : Fin n₁, ∑ j : Fin n₂, ∑ k : Fin n₃, star (A i j k) * B i j k

theorem tensorInner_def {𝕜 : Type*} [CommSemiring 𝕜] [Star 𝕜] {n₁ n₂ n₃ : ℕ}
    (A B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    tensorInner A B = ∑ i : Fin n₁, ∑ j : Fin n₂, ∑ k : Fin n₃, star (A i j k) * B i j k := rfl

@[simp]
theorem tensorInner_zero_left {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    tensorInner (0 : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) B = 0 := by
  simp [tensorInner_def]

@[simp]
theorem tensorInner_zero_right {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    tensorInner A (0 : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) = 0 := by
  simp [tensorInner_def]

theorem tensorInner_add_left {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (A₁ A₂ B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    tensorInner (A₁ + A₂) B = tensorInner A₁ B + tensorInner A₂ B := by
  simp [tensorInner_def, add_mul, Finset.sum_add_distrib]

theorem tensorInner_add_right {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (A B₁ B₂ : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    tensorInner A (B₁ + B₂) = tensorInner A B₁ + tensorInner A B₂ := by
  simp [tensorInner_def, mul_add, Finset.sum_add_distrib]

theorem tensorInner_smul_right {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (c : 𝕜) (A B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    tensorInner A (c • B) = c * tensorInner A B := by
  simp only [tensorInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

theorem tensorInner_smul_left {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (c : 𝕜) (A B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    tensorInner (c • A) B = star c * tensorInner A B := by
  simp only [tensorInner_def, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

theorem tensorInner_comm_real {n₁ n₂ n₃ : ℕ}
    (A B : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    tensorInner A B = tensorInner B A := by
  simp only [tensorInner_def, star_trivial]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem tensorInner_self_nonneg_real {n₁ n₂ n₃ : ℕ}
    (A : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) : 0 ≤ tensorInner A A := by
  simp only [tensorInner_def, star_trivial]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Facewise expansion of the tensor inner product:
$\langle \mathcal{A}, \mathcal{B} \rangle =
\sum_k \mathrm{tr}(\mathcal{A}_{:,:,k}^H \mathcal{B}_{:,:,k})$. -/
theorem tensorInner_eq_sum_frontalSlice {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {n₁ n₂ n₃ : ℕ}
    (A B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    tensorInner A B =
      ∑ k : Fin n₃, ((frontalSlice A k)ᴴ * frontalSlice B k).trace := by
  simp only [tensorInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, frontalSlice_apply]
  calc ∑ i : Fin n₁, ∑ j : Fin n₂, ∑ k : Fin n₃, star (A i j k) * B i j k
      = ∑ i : Fin n₁, ∑ k : Fin n₃, ∑ j : Fin n₂, star (A i j k) * B i j k :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂, star (A i j k) * B i j k := Finset.sum_comm
    _ = ∑ k : Fin n₃, ∑ j : Fin n₂, ∑ i : Fin n₁, star (A i j k) * B i j k :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Tubal expansion of the tensor inner product:
$\langle \mathcal{A}, \mathcal{B} \rangle = \sum_{i,j} \mathrm{vec}(\mathcal{A}_{i,j,:})^* \cdot
\mathrm{vec}(\mathcal{B}_{i,j,:})$. -/
theorem tensorInner_eq_sum_tube {𝕜 : Type*} [CommSemiring 𝕜] [Star 𝕜] {n₁ n₂ n₃ : ℕ}
    (A B : Fin n₁ → Fin n₂ → Fin n₃ → 𝕜) :
    tensorInner A B =
      ∑ i : Fin n₁, ∑ j : Fin n₂, star (vec (tubeOf A i j)) ⬝ᵥ vec (tubeOf B i j) := rfl

theorem tensorInner_eq_dotProduct_stackVec {𝕜 : Type*} [CommSemiring 𝕜] [Star 𝕜] {n n₃ : ℕ}
    (X Y : Fin n → Fin 1 → Fin n₃ → 𝕜) :
    tensorInner X Y = star (stackVec X) ⬝ᵥ stackVec Y := by
  simp [tensorInner_def, dotProduct, Fintype.sum_prod_type]

/-- Part 3 of Lemma `lem:Trace_transpose`: mode-3 transformation by an orthogonal matrix $M$
preserves the real tensor inner product. -/
theorem tensorInner_mode3Prod_orthogonal {n₁ n₂ n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (A B : Fin n₁ → Fin n₂ → Fin n₃ → ℝ) :
    tensorInner (mode3Prod A M) (mode3Prod B M) = tensorInner A B := by
  have hMTM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM
  simp only [tensorInner_eq_sum_tube, star_trivial, vec_def, tubeOf_apply, mode3Prod_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hMTM,
    Matrix.one_mulVec]

/-- Real inner product equals the trace of the product of Kronecker matrix representatives for
$\star_M$-symmetric first argument. -/
theorem tensorInner_eq_trace_kronMatRep {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (B X : Fin n → Fin n → Fin n₃ → ℝ) (hB : IsStarMHermitian M B) :
    tensorInner B X = (kronMatRep M B * kronMatRep M X).trace := by
  have hMM : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM
  have hMTM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM
  have hunit : IsUnit M := ⟨⟨M, Mᵀ, hMM, hMTM⟩, rfl⟩
  have hBsym : ∀ i j k, B j i k = B i j k := (isStarMHermitian_real_iff hunit B).mp hB
  have hinv : M⁻¹ = Mᵀ := Matrix.inv_eq_left_inv hMTM
  rw [← tensorInner_mode3Prod_orthogonal hM B X, tensorInner_eq_sum_frontalSlice]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply, frontalSlice_apply,
    mode3Prod_apply]
  calc ∑ k : Fin n₃, ∑ i : Fin n, ∑ j : Fin n,
        (M *ᵥ fun s ↦ B j i s) k * (M *ᵥ fun s ↦ X j i s) k
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n₃,
          (M *ᵥ fun s ↦ B i j s) k * (M *ᵥ fun s ↦ X j i s) k := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hij : (fun s ↦ B j i s) = fun s ↦ B i j s := funext fun s ↦ hBsym i j s
        rw [hij]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          (Matrix.diagonal (M *ᵥ fun s ↦ B i j s) *
            Matrix.diagonal (M *ᵥ fun s ↦ X j i s)).trace := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Matrix.trace, Matrix.diag]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          ((Mᵀ * Matrix.diagonal (M *ᵥ fun s ↦ B i j s) * M) *
            (Mᵀ * Matrix.diagonal (M *ᵥ fun s ↦ X j i s) * M)).trace := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : Mᵀ * Matrix.diagonal (M *ᵥ fun s ↦ B i j s) * M *
            (Mᵀ * Matrix.diagonal (M *ᵥ fun s ↦ X j i s) * M) =
            Mᵀ * (Matrix.diagonal (M *ᵥ fun s ↦ B i j s) *
              Matrix.diagonal (M *ᵥ fun s ↦ X j i s)) * M := by
          calc Mᵀ * Matrix.diagonal (M *ᵥ fun s ↦ B i j s) * M *
                (Mᵀ * Matrix.diagonal (M *ᵥ fun s ↦ X j i s) * M)
              = Mᵀ * Matrix.diagonal (M *ᵥ fun s ↦ B i j s) * (M * Mᵀ) *
                  Matrix.diagonal (M *ᵥ fun s ↦ X j i s) * M := by simp [Matrix.mul_assoc]
            _ = Mᵀ * (Matrix.diagonal (M *ᵥ fun s ↦ B i j s) *
                  Matrix.diagonal (M *ᵥ fun s ↦ X j i s)) * M := by
                rw [hMM]; simp [Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_cycle, hMM, Matrix.one_mul]
    _ = ∑ i : Fin n, ∑ k : Fin n₃, ∑ j : Fin n, ∑ l : Fin n₃,
          kronMatRep M B (i, k) (j, l) * kronMatRep M X (j, l) (i, k) := by
        simp_rw [kronMatRep_apply, hinv]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.diag, Matrix.mul_apply]

/-- Part 1 of Lemma `lem:Trace_transpose`:
$\langle \mathcal{A} \star_M \mathcal{X}, \mathcal{B} \star_M \mathcal{X} \rangle =
\langle \mathcal{X}, (\mathcal{A}^\top \star_M \mathcal{B}) \star_M \mathcal{X} \rangle$. -/
theorem tensorInner_starMProd_left {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (A B : Fin 1 → Fin n → Fin n₃ → ℝ) (X : Fin n → Fin 1 → Fin n₃ → ℝ) :
    tensorInner (starMProd M A X) (starMProd M B X) =
      tensorInner X (starMProd M (starMProd M (starMConjTranspose M A) B) X) := by
  have hMM : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM
  have hMTM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM
  have hunit : IsUnit M := ⟨⟨M, Mᵀ, hMM, hMTM⟩, rfl⟩
  rw [← tensorInner_mode3Prod_orthogonal hM (starMProd M A X) (starMProd M B X),
    ← tensorInner_mode3Prod_orthogonal hM X]
  rw [mode3Prod_starMProd hunit A X, mode3Prod_starMProd hunit B X,
    mode3Prod_starMProd hunit (starMProd M (starMConjTranspose M A) B) X,
    mode3Prod_starMProd hunit (starMConjTranspose M A) B,
    mode3Prod_starMConjTranspose hunit A]
  simp only [tensorInner_eq_sum_frontalSlice, frontalSlice_faceProd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconj : frontalSlice (fun i j k' ↦ star (mode3Prod A M j i k')) k =
      (frontalSlice (mode3Prod A M) k)ᴴ := by ext i j; simp
  rw [hconj, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Part 2 of Lemma `lem:Trace_transpose`:
$\langle \mathcal{X}, \mathcal{A} \star_M \mathcal{X} \rangle =
\langle \mathcal{A}, \mathcal{X} \star_M \mathcal{X}^\top \rangle$. -/
theorem tensorInner_starMProd_right_eq_outer {n n₃ : ℕ}
    {M : Matrix (Fin n₃) (Fin n₃) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ)
    (A : Fin n → Fin n → Fin n₃ → ℝ) (X : Fin n → Fin 1 → Fin n₃ → ℝ) :
    tensorInner X (starMProd M A X) =
      tensorInner A (starMProd M X (starMConjTranspose M X)) := by
  have hMM : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM
  have hMTM : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM
  have hunit : IsUnit M := ⟨⟨M, Mᵀ, hMM, hMTM⟩, rfl⟩
  rw [← tensorInner_mode3Prod_orthogonal hM X (starMProd M A X),
    ← tensorInner_mode3Prod_orthogonal hM A (starMProd M X (starMConjTranspose M X))]
  rw [mode3Prod_starMProd hunit A X, mode3Prod_starMProd hunit X (starMConjTranspose M X),
    mode3Prod_starMConjTranspose hunit X]
  simp only [tensorInner_eq_sum_frontalSlice, frontalSlice_faceProd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconj : frontalSlice (fun i j k' ↦ star (mode3Prod X M j i k')) k =
      (frontalSlice (mode3Prod X M) k)ᴴ := by ext i j; simp
  rw [hconj, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [← Matrix.trace_transpose]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

end InnerProduct

end Papers.arxiv_2507_12729

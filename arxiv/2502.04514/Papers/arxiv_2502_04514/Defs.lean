module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Moosbauer, Michael Poole, "Flip
   Graphs with Symmetry and New Matrix Multiplication Schemes", arXiv:2502.04514,
   https://arxiv.org/abs/2502.04514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Matrix Multiplication Tensors, Schemes, and the Symmetry Group

This module formalizes the tensor-space foundations and symmetry-group action from Section 2 of
Jakob Moosbauer and Michael Poole, *Flip Graphs with Symmetry and
New Matrix Multiplication Schemes* (`arXiv:2502.04514`):

* Definition 1 (`main.tex:188-203`): the `n × n` matrix multiplication tensor
  `matMulTensor n K` in `(K^{n × n})^{⊗ 3}`, rank-one (elementary) tensors, tensor rank, and
  matrix multiplication schemes, together with the canonical `K`-linear equivalence
  `toCslibTensor` linking `MatTensor n K` to `Cslib.Tensor` and `Cslib.Tensor.mm`.
* The symmetry group `SymmetryGroup n K ≃* GL(n, K)³ ⋊ S₃` (`main.tex:235-252`), its `K`-linear
  action on `MatTensor n K` preserving rank-one tensors and `matMulTensor n K`, and its
  factorization into sandwiching and permutation-transpose components (`main.tex:379-382`).
-/

public section

namespace Papers.arxiv_2502_04514

open scoped TensorProduct Matrix

section TensorSpace

/-- The ambient third-order tensor space `(K^{n × n})^{⊗ 3}` over a commutative ring `K`. -/
abbrev MatTensor (n : ℕ) (K : Type*) [CommRing K] : Type _ :=
  (Matrix (Fin n) (Fin n) K ⊗[K] Matrix (Fin n) (Fin n) K) ⊗[K] Matrix (Fin n) (Fin n) K

/-- An elementary (pure / rank-one) tensor `A ⊗ B ⊗ C` in `(K^{n × n})^{⊗ 3}`. -/
@[expose]
def pureTensor {n : ℕ} {K : Type*} [CommRing K]
    (A B C : Matrix (Fin n) (Fin n) K) : MatTensor n K :=
  (A ⊗ₜ[K] B) ⊗ₜ[K] C

/-- A tensor `T ∈ (K^{n × n})^{⊗ 3}` has rank one (in the sense of Definition 1,
`main.tex:196-197`, allowing zero factors) if `T = A ⊗ B ⊗ C` for some `A, B, C ∈ K^{n × n}`. -/
def IsRankOne {n : ℕ} {K : Type*} [CommRing K] (T : MatTensor n K) : Prop :=
  ∃ A B C : Matrix (Fin n) (Fin n) K, T = pureTensor A B C

/-- The matrix unit `E_{i,j} ∈ K^{n × n}` with `1` at `(i, j)` and `0` elsewhere. -/
@[expose]
def matUnit {n : ℕ} {K : Type*} [CommRing K] (i j : Fin n) : Matrix (Fin n) (Fin n) K :=
  Matrix.single i j 1

/-- The `n × n` matrix multiplication tensor
`ℳ_n = ∑_{i,j,k} E_{i,j} ⊗ E_{j,k} ⊗ E_{k,i} ∈ (K^{n × n})^{⊗ 3}`
(Definition 1, `main.tex:188-194`). -/
def matMulTensor (n : ℕ) (K : Type*) [CommRing K] : MatTensor n K :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    pureTensor (matUnit (K := K) i j) (matUnit j k) (matUnit k i)

end TensorSpace

section CoordinateEquivalence

/-- The canonical evaluation map sending `A ⊗ B ⊗ C` to its coordinate tensor
`(a, b, c) ↦ A a.1 a.2 * B b.1 b.2 * C c.1 c.2` in `Cslib.Tensor`. -/
private def toCslibTensorLin (n : ℕ) (K : Type*) [CommRing K] :
    MatTensor n K →ₗ[K] Cslib.Tensor K (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n) :=
  TensorProduct.lift <|
    TensorProduct.lift
      { toFun := fun A ↦
          { toFun := fun B ↦
              { toFun := fun C a b c ↦ A a.1 a.2 * B b.1 b.2 * C c.1 c.2
                map_add' := fun C₁ C₂ ↦ by
                  funext a b c; simp [mul_add]
                map_smul' := fun r C ↦ by
                  funext a b c; simp [smul_eq_mul, mul_left_comm, mul_assoc] }
            map_add' := fun B₁ B₂ ↦ by
              ext C a b c; simp [mul_add, add_mul]
            map_smul' := fun r B ↦ by
              ext C a b c; simp [smul_eq_mul, mul_left_comm, mul_assoc] }
        map_add' := fun A₁ A₂ ↦ by
          ext B C a b c; simp [add_mul]
        map_smul' := fun r A ↦ by
          ext B C a b c; simp [smul_eq_mul, mul_assoc] }

/-- Inverse of `toCslibTensorLin`, expanding a coordinate tensor in the standard basis
`E_{a₁,a₂} ⊗ E_{b₁,b₂} ⊗ E_{c₁,c₂}`. -/
private def ofCslibTensorLin (n : ℕ) (K : Type*) [CommRing K] :
    Cslib.Tensor K (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n) →ₗ[K] MatTensor n K where
  toFun T :=
    ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, ∑ c : Fin n × Fin n,
      T a b c • pureTensor (matUnit (K := K) a.1 a.2) (matUnit b.1 b.2) (matUnit c.1 c.2)
  map_add' T₁ T₂ := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r T := by
    simp [smul_smul, Finset.smul_sum]

section
variable {n : ℕ} {K : Type*} [CommRing K]

private lemma mat_eq_sum_matUnit (A : Matrix (Fin n) (Fin n) K) :
    A = ∑ p : Fin n × Fin n, A p.1 p.2 • matUnit (K := K) p.1 p.2 := by
  ext i j
  simp only [matUnit, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
  rw [Fintype.sum_eq_single (i, j)]
  · simp
  · intro p hp
    have hne : ¬ (p.1 = i ∧ p.2 = j) := by
      intro h; apply hp; exact Prod.ext h.1 h.2
    simp [Matrix.of_apply, hne]

private lemma toCslibTensorLin_pureTensor (A B C : Matrix (Fin n) (Fin n) K)
    (a b c : Fin n × Fin n) :
    toCslibTensorLin n K (pureTensor A B C) a b c = A a.1 a.2 * B b.1 b.2 * C c.1 c.2 :=
  rfl

private lemma ofCslibTensorLin_toCslibTensorLin (T : MatTensor n K) :
    ofCslibTensorLin n K (toCslibTensorLin n K T) = T := by
  induction T using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul xy C =>
    induction xy using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
    | tmul A B =>
      change ofCslibTensorLin n K (toCslibTensorLin n K (pureTensor A B C)) = pureTensor A B C
      have hR : pureTensor A B C =
          ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, ∑ c : Fin n × Fin n,
            (A a.1 a.2 * B b.1 b.2 * C c.1 c.2) •
              pureTensor (matUnit (K := K) a.1 a.2) (matUnit b.1 b.2) (matUnit c.1 c.2) := by
        calc
          pureTensor A B C
              = ((∑ a : Fin n × Fin n, A a.1 a.2 • matUnit (K := K) a.1 a.2) ⊗ₜ[K] B) ⊗ₜ[K] C := by
                conv_lhs => rw [pureTensor, mat_eq_sum_matUnit A]
          _ = ∑ a : Fin n × Fin n,
                ((A a.1 a.2 • matUnit (K := K) a.1 a.2) ⊗ₜ[K] B) ⊗ₜ[K] C := by
                rw [TensorProduct.sum_tmul, TensorProduct.sum_tmul]
          _ = ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n,
                ((A a.1 a.2 • matUnit (K := K) a.1 a.2) ⊗ₜ[K]
                  (B b.1 b.2 • matUnit (K := K) b.1 b.2)) ⊗ₜ[K] C := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                conv_lhs => rw [mat_eq_sum_matUnit B]
                rw [TensorProduct.tmul_sum, TensorProduct.sum_tmul]
          _ = ∑ a : Fin n × Fin n, ∑ b : Fin n × Fin n, ∑ c : Fin n × Fin n,
                (A a.1 a.2 * B b.1 b.2 * C c.1 c.2) •
                  pureTensor (matUnit (K := K) a.1 a.2) (matUnit b.1 b.2) (matUnit c.1 c.2) := by
                refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
                conv_lhs => rw [mat_eq_sum_matUnit C]
                rw [TensorProduct.tmul_sum]
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                have hs1 : ∀ (r : K) (X Y Z : Matrix (Fin n) (Fin n) K),
                    ((r • X) ⊗ₜ[K] Y) ⊗ₜ[K] Z = r • ((X ⊗ₜ[K] Y) ⊗ₜ[K] Z) := fun r X Y Z ↦ by
                  simp [TensorProduct.smul_tmul']
                have hs2 : ∀ (r : K) (X Y Z : Matrix (Fin n) (Fin n) K),
                    (X ⊗ₜ[K] (r • Y)) ⊗ₜ[K] Z = r • ((X ⊗ₜ[K] Y) ⊗ₜ[K] Z) := fun r X Y Z ↦ by
                  simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
                have hs3 : ∀ (r : K) (X Y Z : Matrix (Fin n) (Fin n) K),
                    (X ⊗ₜ[K] Y) ⊗ₜ[K] (r • Z) = r • ((X ⊗ₜ[K] Y) ⊗ₜ[K] Z) := fun r X Y Z ↦ by
                  simp [TensorProduct.tmul_smul]
                rw [hs3, hs2, hs1, smul_smul, smul_smul]
                change (C c.1 c.2 * B b.1 b.2 * A a.1 a.2) •
                    pureTensor (matUnit (K := K) a.1 a.2) (matUnit b.1 b.2) (matUnit c.1 c.2) = _
                congr 1
                ring
      conv_rhs => rw [hR]
      rfl

private lemma toCslibTensorLin_ofCslibTensorLin
    (T : Cslib.Tensor K (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)) :
    toCslibTensorLin n K (ofCslibTensorLin n K T) = T := by
  funext a b c
  simp only [ofCslibTensorLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toCslibTensorLin_pureTensor, matUnit,
    Matrix.single, Matrix.of_apply]
  rw [Fintype.sum_eq_single a]
  · rw [Fintype.sum_eq_single b]
    · rw [Fintype.sum_eq_single c]
      · simp
      · intro c' hc'
        have hne : ¬ (c'.1 = c.1 ∧ c'.2 = c.2) := fun h ↦ hc' (Prod.ext h.1 h.2)
        simp [hne]
    · intro b' hb'
      have hne : ¬ (b'.1 = b.1 ∧ b'.2 = b.2) := fun h ↦ hb' (Prod.ext h.1 h.2)
      simp [hne]
  · intro a' ha'
    have hne : ¬ (a'.1 = a.1 ∧ a'.2 = a.2) := fun h ↦ ha' (Prod.ext h.1 h.2)
    simp [hne]

end

/-- The canonical `K`-linear equivalence between `(K^{n × n})^{⊗ 3}` and coordinate tensors
`Cslib.Tensor K (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n)`. -/
def toCslibTensor (n : ℕ) (K : Type*) [CommRing K] :
    MatTensor n K ≃ₗ[K] Cslib.Tensor K (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n) :=
  LinearEquiv.ofLinearMap (toCslibTensorLin n K) (ofCslibTensorLin n K)
    (LinearMap.ext toCslibTensorLin_ofCslibTensorLin)
    (LinearMap.ext ofCslibTensorLin_toCslibTensorLin)

section
variable {n : ℕ} {K : Type*} [CommRing K]

@[simp]
theorem toCslibTensor_pureTensor (A B C : Matrix (Fin n) (Fin n) K)
    (a b c : Fin n × Fin n) :
    toCslibTensor n K (pureTensor A B C) a b c = A a.1 a.2 * B b.1 b.2 * C c.1 c.2 := by
  rfl

/-- Extensionality for `MatTensor n K` via coordinates in `Cslib.Tensor`. -/
theorem ext_toCslibTensor {T₁ T₂ : MatTensor n K}
    (h : ∀ a b c, toCslibTensor n K T₁ a b c = toCslibTensor n K T₂ a b c) : T₁ = T₂ :=
  (toCslibTensor n K).injective (by funext a b c; exact h a b c)

@[simp]
theorem matUnit_apply (i j r c : Fin n) :
    matUnit (K := K) i j r c = if i = r ∧ j = c then 1 else 0 := by
  rfl

@[simp]
theorem toCslibTensor_matMulTensor_apply (a b c : Fin n × Fin n) :
    toCslibTensor n K (matMulTensor n K) a b c =
      if a.1 = c.2 ∧ a.2 = b.1 ∧ b.2 = c.1 then 1 else 0 := by
  simp only [matMulTensor, map_sum, Finset.sum_apply, toCslibTensor_pureTensor, matUnit_apply]
  rw [Fintype.sum_eq_single a.1]
  · rw [Fintype.sum_eq_single a.2]
    · rw [Fintype.sum_eq_single b.2]
      · by_cases h1 : a.1 = c.2 <;> by_cases h2 : a.2 = b.1 <;> by_cases h3 : b.2 = c.1 <;>
          simp [h1, h2, h3]
      · intro k hk
        simp [hk]
    · intro j hj
      simp [hj]
  · intro i hi
    simp [hi]

end

/-- Under `toCslibTensor`, `matMulTensor n K` agrees with `Cslib.Tensor.mm n n n` with the third
factor's matrix indices transposed (`main.tex:225-226`). -/
theorem toCslibTensor_matMulTensor (n : ℕ) (K : Type*) [CommRing K] :
    toCslibTensor n K (matMulTensor n K) =
      Cslib.Tensor.reindex (Equiv.refl _) (Equiv.refl _) (Equiv.prodComm (Fin n) (Fin n))
        (Cslib.Tensor.mm n n n : Cslib.Tensor K _ _ _) := by
  funext a b c
  simp [Cslib.Tensor.reindex_apply, Cslib.Tensor.mm_apply]

variable {n : ℕ} {K : Type*} [CommRing K]

@[simp]
theorem pureTensor_zero_left (B C : Matrix (Fin n) (Fin n) K) :
    pureTensor (0 : Matrix (Fin n) (Fin n) K) B C = 0 := by
  simp [pureTensor]

@[simp]
theorem pureTensor_zero_mid (A C : Matrix (Fin n) (Fin n) K) :
    pureTensor A (0 : Matrix (Fin n) (Fin n) K) C = 0 := by
  simp [pureTensor]

@[simp]
theorem pureTensor_zero_right (A B : Matrix (Fin n) (Fin n) K) :
    pureTensor A B (0 : Matrix (Fin n) (Fin n) K) = 0 := by
  simp [pureTensor]

theorem pureTensor_add_left (A₁ A₂ B C : Matrix (Fin n) (Fin n) K) :
    pureTensor (A₁ + A₂) B C = pureTensor A₁ B C + pureTensor A₂ B C := by
  simp [pureTensor, TensorProduct.add_tmul]

theorem pureTensor_add_mid (A B₁ B₂ C : Matrix (Fin n) (Fin n) K) :
    pureTensor A (B₁ + B₂) C = pureTensor A B₁ C + pureTensor A B₂ C := by
  simp [pureTensor, TensorProduct.tmul_add, TensorProduct.add_tmul]

theorem pureTensor_add_right (A B C₁ C₂ : Matrix (Fin n) (Fin n) K) :
    pureTensor A B (C₁ + C₂) = pureTensor A B C₁ + pureTensor A B C₂ := by
  simp [pureTensor, TensorProduct.tmul_add]

theorem pureTensor_sub_left (A₁ A₂ B C : Matrix (Fin n) (Fin n) K) :
    pureTensor (A₁ - A₂) B C = pureTensor A₁ B C - pureTensor A₂ B C := by
  simp [pureTensor, TensorProduct.sub_tmul]

theorem pureTensor_sub_mid (A B₁ B₂ C : Matrix (Fin n) (Fin n) K) :
    pureTensor A (B₁ - B₂) C = pureTensor A B₁ C - pureTensor A B₂ C := by
  simp [pureTensor, TensorProduct.tmul_sub, TensorProduct.sub_tmul]

theorem pureTensor_sub_right (A B C₁ C₂ : Matrix (Fin n) (Fin n) K) :
    pureTensor A B (C₁ - C₂) = pureTensor A B C₁ - pureTensor A B C₂ := by
  simp [pureTensor, TensorProduct.tmul_sub]

theorem pureTensor_smul_left (r : K) (A B C : Matrix (Fin n) (Fin n) K) :
    pureTensor (r • A) B C = r • pureTensor A B C := by
  simp [pureTensor, TensorProduct.smul_tmul']

theorem pureTensor_smul_mid (r : K) (A B C : Matrix (Fin n) (Fin n) K) :
    pureTensor A (r • B) C = r • pureTensor A B C := by
  simp [pureTensor, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

theorem pureTensor_smul_right (r : K) (A B C : Matrix (Fin n) (Fin n) K) :
    pureTensor A B (r • C) = r • pureTensor A B C := by
  simp [pureTensor, TensorProduct.tmul_smul]

theorem isRankOne_pureTensor (A B C : Matrix (Fin n) (Fin n) K) :
    IsRankOne (pureTensor A B C) :=
  ⟨A, B, C, rfl⟩

theorem isRankOne_zero : IsRankOne (0 : MatTensor n K) :=
  ⟨0, 0, 0, by simp⟩

theorem isRankOne_smul {T : MatTensor n K} (r : K) (hT : IsRankOne T) :
    IsRankOne (r • T) := by
  rcases hT with ⟨A, B, C, rfl⟩
  exact ⟨r • A, B, C, by rw [pureTensor_smul_left]⟩

theorem isRankOne_zsmul {T : MatTensor n K} (k : ℤ) (hT : IsRankOne T) :
    IsRankOne (k • T) := by
  rw [← Int.cast_smul_eq_zsmul K]
  exact isRankOne_smul (k : K) hT

end CoordinateEquivalence

section SchemesAndRank

variable {n : ℕ} {K : Type*} [CommRing K]

/-- `T` can be written as a sum of `r` rank-one tensors (Definition 1, `main.tex:197-199`). -/
def HasTensorRankLe (T : MatTensor n K) (r : ℕ) : Prop :=
  ∃ f : Fin r → MatTensor n K, (∀ i, IsRankOne (f i)) ∧ ∑ i, f i = T

/-- The tensor rank of `T ∈ (K^{n × n})^{⊗ 3}`: the smallest `r` such that `T` is a sum of `r`
rank-one tensors (Definition 1, `main.tex:197-199`). -/
noncomputable def tensorRank (T : MatTensor n K) : ℕ :=
  sInf {r : ℕ | HasTensorRankLe T r}

/-- An `n × n` matrix multiplication scheme is a finite set of rank-one tensors summing to
`ℳ_n` (Definition 1, `main.tex:201-202`). Its rank is `S.card`. -/
def IsMatMulScheme (S : Finset (MatTensor n K)) : Prop :=
  (∀ t ∈ S, IsRankOne t) ∧ ∑ t ∈ S, t = matMulTensor n K

theorem isRankOne_iff (T : MatTensor n K) :
    IsRankOne T ↔ ∃ A B C : Matrix (Fin n) (Fin n) K, T = pureTensor A B C :=
  Iff.rfl

theorem isMatMulScheme_iff (S : Finset (MatTensor n K)) :
    IsMatMulScheme S ↔ (∀ t ∈ S, IsRankOne t) ∧ ∑ t ∈ S, t = matMulTensor n K :=
  Iff.rfl

theorem IsMatMulScheme.mem_isRankOne {S : Finset (MatTensor n K)} (hS : IsMatMulScheme S)
    {t : MatTensor n K} (ht : t ∈ S) : IsRankOne t :=
  hS.1 t ht

theorem IsMatMulScheme.sum_eq {S : Finset (MatTensor n K)} (hS : IsMatMulScheme S) :
    ∑ t ∈ S, t = matMulTensor n K :=
  hS.2

theorem hasTensorRankLe_iff_cslibRank (T : MatTensor n K) (r : ℕ) :
    HasTensorRankLe T r ↔ Cslib.Tensor.Rank r (toCslibTensor n K T) := by
  constructor
  · rintro ⟨f, hf, hsum⟩
    choose A B C hABC using hf
    refine ⟨Matrix.of fun l a ↦ A l a.1 a.2,
      Matrix.of fun l b ↦ B l b.1 b.2,
      Matrix.of fun c l ↦ C l c.1 c.2, ?_⟩
    funext a b c
    rw [Cslib.Tensor.restrict_unit, ← hsum, map_sum, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hABC l, toCslibTensor_pureTensor]
    rfl
  · rintro ⟨α, β, γ, hγ⟩
    refine ⟨fun l ↦ pureTensor
        (Matrix.of fun i j ↦ α l (i, j))
        (Matrix.of fun i j ↦ β l (i, j))
        (Matrix.of fun i j ↦ γ (i, j) l),
      fun l ↦ isRankOne_pureTensor _ _ _, ?_⟩
    apply ext_toCslibTensor
    intro a b c
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, ← hγ,
      Cslib.Tensor.restrict_unit]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [toCslibTensor_pureTensor]
    rfl

theorem IsMatMulScheme.hasTensorRankLe {S : Finset (MatTensor n K)} (hS : IsMatMulScheme S) :
    HasTensorRankLe (matMulTensor n K) S.card := by
  classical
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun i ↦ (e i : MatTensor n K), fun i ↦ hS.1 _ (e i).2, ?_⟩
  rw [← hS.2]
  calc
    ∑ i : Fin S.card, (e i : MatTensor n K)
        = ∑ x : S, (x : MatTensor n K) := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    _ = ∑ t ∈ S, t := Finset.sum_coe_sort S id

/-- Every `n × n` matrix multiplication scheme of cardinality `r` witnesses
`Cslib.Tensor.Rank r (Cslib.Tensor.mm n n n)` in `CslibFrontier`. -/
theorem IsMatMulScheme.cslibTensorRank {S : Finset (MatTensor n K)} (hS : IsMatMulScheme S) :
    Cslib.Tensor.Rank S.card (Cslib.Tensor.mm n n n : Cslib.Tensor K _ _ _) := by
  have h1 : Cslib.Tensor.Rank S.card (toCslibTensor n K (matMulTensor n K)) :=
    (hasTensorRankLe_iff_cslibRank (matMulTensor n K) S.card).mp hS.hasTensorRankLe
  rw [toCslibTensor_matMulTensor] at h1
  have h2 := h1.reindex (Equiv.refl _).symm (Equiv.refl _).symm
    (Equiv.prodComm (Fin n) (Fin n)).symm
  rwa [Cslib.Tensor.reindex_symm_reindex] at h2

theorem tensorRank_le_of_isMatMulScheme {S : Finset (MatTensor n K)} (hS : IsMatMulScheme S) :
    tensorRank (matMulTensor n K) ≤ S.card :=
  Nat.sInf_le hS.hasTensorRankLe

end SchemesAndRank

section PermFin3Helpers

private lemma perm_fin3_even_add_one :
    ∀ (π : Equiv.Perm (Fin 3)), Equiv.Perm.sign π = 1 → ∀ r : Fin 3, π (r + 1) = π r + 1 := by
  decide

private lemma perm_fin3_odd_add_one :
    ∀ (π : Equiv.Perm (Fin 3)), Equiv.Perm.sign π ≠ 1 → ∀ r : Fin 3, π (r + 1) + 1 = π r := by
  decide

private lemma perm_fin3_mem (π : Equiv.Perm (Fin 3)) :
    π = 1 ∨ π = Equiv.swap 0 1 ∨ π = Equiv.swap 1 2 ∨ π = Equiv.swap 0 2 ∨
      π = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ π = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  revert π
  decide

private lemma sign_swap01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
private lemma sign_swap12 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
private lemma sign_swap02 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
private lemma sign_c1 :
    Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by decide
private lemma sign_c2 :
    Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = 1 := by decide

end PermFin3Helpers

section SymmetryGroupDef

variable (n : ℕ) (K : Type*) [CommRing K]

/-- The triple of general linear groups `GL(n, K) × GL(n, K) × GL(n, K)`. -/
abbrev GLTriple : Type _ :=
  GL (Fin n) K × GL (Fin n) K × GL (Fin n) K

/-- The inverse-transpose automorphism `A ↦ (A⁻¹)ᵀ` on `GL(n, K)`. -/
def glInvTranspose : MulAut (GL (Fin n) K) where
  toFun A :=
    { val := A.invᵀ
      inv := A.valᵀ
      val_inv := by
        rw [← Matrix.transpose_mul, A.val_inv, Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, A.inv_val, Matrix.transpose_one] }
  invFun A :=
    { val := A.invᵀ
      inv := A.valᵀ
      val_inv := by
        rw [← Matrix.transpose_mul, A.val_inv, Matrix.transpose_one]
      inv_val := by
        rw [← Matrix.transpose_mul, A.inv_val, Matrix.transpose_one] }
  left_inv A := by
    ext i j
    change ((A.valᵀ)ᵀ) i j = A.val i j
    simp
  right_inv A := by
    ext i j
    change ((A.valᵀ)ᵀ) i j = A.val i j
    simp
  map_mul' A B := by
    ext i j
    change (B.inv * A.inv)ᵀ i j = (A.invᵀ * B.invᵀ) i j
    rw [Matrix.transpose_mul]

@[simp]
theorem glInvTranspose_val (A : GL (Fin n) K) :
    (glInvTranspose n K A).val = A.invᵀ := by
  rfl

theorem glInvTranspose_inv (A : GL (Fin n) K) :
    (glInvTranspose n K A).inv = A.valᵀ := by
  rfl

@[simp]
theorem glInvTranspose_involutive (A : GL (Fin n) K) :
    glInvTranspose n K (glInvTranspose n K A) = A := by
  ext i j
  change ((A.valᵀ)ᵀ) i j = A.val i j
  simp

private def glTripleToFun (g : GLTriple n K) : Fin 3 → GL (Fin n) K
  | 0 => g.1
  | 1 => g.2.1
  | 2 => g.2.2

private def funToGLTriple (f : Fin 3 → GL (Fin n) K) : GLTriple n K :=
  (f 0, f 1, f 2)

private lemma glTripleToFun_funToGLTriple (f : Fin 3 → GL (Fin n) K) (r : Fin 3) :
    glTripleToFun n K (funToGLTriple n K f) r = f r := by
  fin_cases r <;> rfl

private lemma funToGLTriple_glTripleToFun (g : GLTriple n K) :
    funToGLTriple n K (glTripleToFun n K g) = g :=
  rfl

private def symConjFun (π : Equiv.Perm (Fin 3)) (f : Fin 3 → GL (Fin n) K) :
    Fin 3 → GL (Fin n) K :=
  if Equiv.Perm.sign π = 1 then
    fun r ↦ f (π⁻¹ r)
  else
    fun r ↦ glInvTranspose n K (f (π⁻¹ r + 1))

private lemma symConjFun_one (f : Fin 3 → GL (Fin n) K) :
    symConjFun n K 1 f = f := by
  funext r
  simp [symConjFun]

private lemma symConjFun_mul (π₁ π₂ : Equiv.Perm (Fin 3)) (f : Fin 3 → GL (Fin n) K) :
    symConjFun n K (π₁ * π₂) f = symConjFun n K π₁ (symConjFun n K π₂ f) := by
  funext r
  have hs : Equiv.Perm.sign (π₁ * π₂) = Equiv.Perm.sign π₁ * Equiv.Perm.sign π₂ := map_mul _ _ _
  have h1 : Equiv.Perm.sign π₁ = 1 ∨ Equiv.Perm.sign π₁ = -1 := Int.units_eq_one_or _
  have h2 : Equiv.Perm.sign π₂ = 1 ∨ Equiv.Perm.sign π₂ = -1 := Int.units_eq_one_or _
  have hinv2_even : Equiv.Perm.sign π₂ = 1 → Equiv.Perm.sign π₂⁻¹ = 1 := by
    intro h; simp [h]
  have hinv2_odd : Equiv.Perm.sign π₂ = -1 → Equiv.Perm.sign π₂⁻¹ ≠ 1 := by
    intro h; simp [h]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · simp [symConjFun, hs, h1, h2]
  · have h2ne : Equiv.Perm.sign π₂ ≠ 1 := by rw [h2]; decide
    simp [symConjFun, hs, h1, h2ne]
  · have h12 : Equiv.Perm.sign (π₁ * π₂) ≠ 1 := by rw [hs, h1, h2]; decide
    have h1ne : Equiv.Perm.sign π₁ ≠ 1 := by rw [h1]; decide
    simp only [symConjFun, h12, h1ne, h2, ↓reduceIte, mul_inv_rev, Equiv.Perm.coe_mul,
      Function.comp_apply]
    rw [perm_fin3_even_add_one π₂⁻¹ (hinv2_even h2)]
  · have h12 : Equiv.Perm.sign (π₁ * π₂) = 1 := by rw [hs, h1, h2]; decide
    have h1ne : Equiv.Perm.sign π₁ ≠ 1 := by rw [h1]; decide
    have h2ne : Equiv.Perm.sign π₂ ≠ 1 := by rw [h2]; decide
    simp only [symConjFun, h12, h1ne, h2ne, ↓reduceIte, glInvTranspose_involutive, mul_inv_rev,
      Equiv.Perm.coe_mul, Function.comp_apply]
    rw [perm_fin3_odd_add_one π₂⁻¹ (hinv2_odd h2)]

/-- The conjugation action of `S₃` on `GL(n, K)³`: even permutations cyclically permute the
three components, while odd permutations reverse the cyclic orientation and apply
inverse-transpose to each component. -/
def symConjHom : Equiv.Perm (Fin 3) →* MulAut (GLTriple n K) where
  toFun π :=
    { toFun := fun g ↦ funToGLTriple n K (symConjFun n K π (glTripleToFun n K g))
      invFun := fun g ↦ funToGLTriple n K (symConjFun n K π⁻¹ (glTripleToFun n K g))
      left_inv := fun g ↦ by
        dsimp only
        have h : symConjFun n K π⁻¹ (glTripleToFun n K
            (funToGLTriple n K (symConjFun n K π (glTripleToFun n K g)))) =
            glTripleToFun n K g := by
          have : glTripleToFun n K (funToGLTriple n K (symConjFun n K π (glTripleToFun n K g))) =
              symConjFun n K π (glTripleToFun n K g) :=
            funext (glTripleToFun_funToGLTriple n K _)
          rw [this, ← symConjFun_mul, inv_mul_cancel, symConjFun_one]
        rw [h, funToGLTriple_glTripleToFun]
      right_inv := fun g ↦ by
        dsimp only
        have h : symConjFun n K π (glTripleToFun n K
            (funToGLTriple n K (symConjFun n K π⁻¹ (glTripleToFun n K g)))) =
            glTripleToFun n K g := by
          have : glTripleToFun n K
                (funToGLTriple n K (symConjFun n K π⁻¹ (glTripleToFun n K g))) =
              symConjFun n K π⁻¹ (glTripleToFun n K g) :=
            funext (glTripleToFun_funToGLTriple n K _)
          rw [this, ← symConjFun_mul, mul_inv_cancel, symConjFun_one]
        rw [h, funToGLTriple_glTripleToFun]
      map_mul' := fun g₁ g₂ ↦ by
        have hmul : ∀ r, glTripleToFun n K (g₁ * g₂) r =
            glTripleToFun n K g₁ r * glTripleToFun n K g₂ r := fun r ↦ by
          fin_cases r <;> rfl
        have hstep : ∀ r, symConjFun n K π (glTripleToFun n K (g₁ * g₂)) r =
            symConjFun n K π (glTripleToFun n K g₁) r *
              symConjFun n K π (glTripleToFun n K g₂) r := by
          intro r
          unfold symConjFun
          split_ifs <;> simp [hmul, map_mul]
        exact Prod.ext (hstep 0) (Prod.ext (hstep 1) (hstep 2)) }
  map_one' := by
    ext g : 1
    change funToGLTriple n K (symConjFun n K 1 (glTripleToFun n K g)) = g
    rw [symConjFun_one, funToGLTriple_glTripleToFun]
  map_mul' π₁ π₂ := by
    ext g : 1
    change funToGLTriple n K (symConjFun n K (π₁ * π₂) (glTripleToFun n K g)) =
      funToGLTriple n K (symConjFun n K π₁
        (glTripleToFun n K (funToGLTriple n K (symConjFun n K π₂ (glTripleToFun n K g)))))
    have hfun : glTripleToFun n K (funToGLTriple n K (symConjFun n K π₂ (glTripleToFun n K g))) =
        symConjFun n K π₂ (glTripleToFun n K g) :=
      funext (glTripleToFun_funToGLTriple n K _)
    rw [hfun, symConjFun_mul]

/-- If `U = V = W` and `U⁻¹ᵀ = U`, then `(U, U, U)` is fixed by `symConjHom n K π`. -/
theorem symConjHom_fixed_diag (π : Equiv.Perm (Fin 3)) (U : GL (Fin n) K)
    (hU : glInvTranspose n K U = U) :
    symConjHom n K π (U, U, U) = (U, U, U) := by
  have hconst : ∀ r : Fin 3, glTripleToFun n K (U, U, U) r = U := by
    intro r; fin_cases r <;> rfl
  have hfix : symConjFun n K π (glTripleToFun n K (U, U, U)) = fun _ ↦ U := by
    funext r
    unfold symConjFun
    split_ifs <;> simp [hconst, hU]
  change funToGLTriple n K (symConjFun n K π (glTripleToFun n K (U, U, U))) = (U, U, U)
  rw [hfix]
  rfl

/-- The symmetry group `GL(n, K)³ ⋊ S₃` of `n × n` matrix multiplication
(`main.tex:235-252`), bundled as an `@[ext]` wrapper around Mathlib's `SemidirectProduct`. -/
@[ext]
structure SymmetryGroup where
  /-- Underlying element of `GL(n, K)³ ⋊[symConjHom] S₃`. -/
  toSemidirect : GLTriple n K ⋊[symConjHom n K] Equiv.Perm (Fin 3)

end SymmetryGroupDef

namespace SymmetryGroup

variable {n : ℕ} {K : Type*} [CommRing K]

instance : Group (SymmetryGroup n K) where
  mul g h := ⟨g.toSemidirect * h.toSemidirect⟩
  one := ⟨1⟩
  inv g := ⟨g.toSemidirect⁻¹⟩
  mul_assoc a b c := by ext : 1; exact mul_assoc _ _ _
  one_mul a := by ext : 1; exact one_mul _
  mul_one a := by ext : 1; exact mul_one _
  inv_mul_cancel a := by ext : 1; exact inv_mul_cancel _

/-- Canonical group isomorphism `SymmetryGroup n K ≃* GL(n, K)³ ⋊ S₃`. -/
def equivSemidirect :
    SymmetryGroup n K ≃* (GLTriple n K ⋊[symConjHom n K] Equiv.Perm (Fin 3)) where
  toFun := SymmetryGroup.toSemidirect
  invFun := SymmetryGroup.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Embed `(U, V, W) ∈ GL(n, K)³` into `SymmetryGroup n K`. -/
def ofGL : GLTriple n K →* SymmetryGroup n K :=
  equivSemidirect.symm.toMonoidHom.comp SemidirectProduct.inl

/-- Embed `π ∈ S₃` into `SymmetryGroup n K`. -/
def ofPerm : Equiv.Perm (Fin 3) →* SymmetryGroup n K :=
  equivSemidirect.symm.toMonoidHom.comp SemidirectProduct.inr

/-- Every element of `SymmetryGroup n K` decomposes uniquely as a sandwiching element times a
permutation (`main.tex:381`). -/
theorem eq_ofGL_mul_ofPerm (g : SymmetryGroup n K) :
    g = ofGL g.toSemidirect.left * ofPerm g.toSemidirect.right := by
  ext : 1
  exact (SemidirectProduct.inl_left_mul_inr_right g.toSemidirect).symm

@[simp]
theorem toSemidirect_ofGL (x : GLTriple n K) :
    (ofGL x).toSemidirect = SemidirectProduct.inl x := by
  rfl

@[simp]
theorem toSemidirect_ofPerm (π : Equiv.Perm (Fin 3)) :
    (ofPerm (n := n) (K := K) π).toSemidirect = SemidirectProduct.inr π := by
  rfl

theorem toSemidirect_mul (g h : SymmetryGroup n K) :
    (g * h).toSemidirect = g.toSemidirect * h.toSemidirect := by
  rfl

theorem toSemidirect_one : (1 : SymmetryGroup n K).toSemidirect = 1 := by
  rfl

theorem ofGL_injective : Function.Injective (ofGL (n := n) (K := K)) :=
  equivSemidirect.symm.injective.comp SemidirectProduct.inl_injective

theorem ofPerm_injective : Function.Injective (ofPerm (n := n) (K := K)) :=
  equivSemidirect.symm.injective.comp SemidirectProduct.inr_injective

end SymmetryGroup

section SymmetryAction

variable {n : ℕ} {K : Type*} [CommRing K]

/-- Linear map on `MatTensor n K` implementing the sandwiching action
`(U, V, W) · (A ⊗ B ⊗ C) = U A V⁻¹ ⊗ V B W⁻¹ ⊗ W C U⁻¹` (`main.tex:241-243`). -/
private def sandwichLin (g : GLTriple n K) : MatTensor n K →ₗ[K] MatTensor n K :=
  let m0 : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun A ↦ g.1.val * A * g.2.1.inv
      map_add' := fun A₁ A₂ ↦ by simp [mul_add, add_mul]
      map_smul' := fun r A ↦ by simp }
  let m1 : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun B ↦ g.2.1.val * B * g.2.2.inv
      map_add' := fun B₁ B₂ ↦ by simp [mul_add, add_mul]
      map_smul' := fun r B ↦ by simp }
  let m2 : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun C ↦ g.2.2.val * C * g.1.inv
      map_add' := fun C₁ C₂ ↦ by simp [mul_add, add_mul]
      map_smul' := fun r C ↦ by simp }
  TensorProduct.map (TensorProduct.map m0 m1) m2

private lemma sandwichLin_pureTensor (U V W : GL (Fin n) K) (A B C : Matrix (Fin n) (Fin n) K) :
    sandwichLin (U, V, W) (pureTensor A B C) =
      pureTensor (U.val * A * V.inv) (V.val * B * W.inv) (W.val * C * U.inv) :=
  rfl

/-- Helper implementing the `S₃` action on a pure tensor `(A, B, C)`: permute the three factors
by `π` and transpose each factor when `π` is odd (`main.tex:239-240`). -/
private def permPure (π : Equiv.Perm (Fin 3)) (A B C : Matrix (Fin n) (Fin n) K) :
    MatTensor n K :=
  let f : Fin 3 → Matrix (Fin n) (Fin n) K := ![A, B, C]
  let tr : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K :=
    if Equiv.Perm.sign π = 1 then id else Matrix.transpose
  pureTensor (tr (f (π⁻¹ 0))) (tr (f (π⁻¹ 1))) (tr (f (π⁻¹ 2)))

private lemma permPure_one (A B C : Matrix (Fin n) (Fin n) K) :
    permPure 1 A B C = pureTensor A B C := by
  simp [permPure]

private lemma permPure_swap01 (A B C : Matrix (Fin n) (Fin n) K) :
    permPure (Equiv.swap 0 1) A B C = pureTensor Bᵀ Aᵀ Cᵀ := by
  have h2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  simp [permPure, h2]

private lemma permPure_swap12 (A B C : Matrix (Fin n) (Fin n) K) :
    permPure (Equiv.swap 1 2) A B C = pureTensor Aᵀ Cᵀ Bᵀ := by
  have h0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  simp [permPure, h0]

private lemma permPure_swap02 (A B C : Matrix (Fin n) (Fin n) K) :
    permPure (Equiv.swap 0 2) A B C = pureTensor Cᵀ Bᵀ Aᵀ := by
  have h1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  simp [permPure, h1]

private lemma permPure_c1 (A B C : Matrix (Fin n) (Fin n) K) :
    permPure (Equiv.swap 0 1 * Equiv.swap 1 2) A B C = pureTensor C A B := by
  have h0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ 0 = 2 := by decide
  have h1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ 1 = 0 := by decide
  have h2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ 2 = 1 := by decide
  dsimp only [permPure]
  simp only [sign_c1, ↓reduceIte, h0, h1, h2]
  rfl

private lemma permPure_c2 (A B C : Matrix (Fin n) (Fin n) K) :
    permPure (Equiv.swap 1 2 * Equiv.swap 0 1) A B C = pureTensor B C A := by
  have h0 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ 0 = 1 := by decide
  have h1 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ 1 = 2 := by decide
  have h2 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ 2 = 0 := by decide
  dsimp only [permPure]
  simp only [sign_c2, ↓reduceIte, h0, h1, h2]
  rfl

private lemma permPure_add_0 (π : Equiv.Perm (Fin 3)) (A₁ A₂ B C : Matrix (Fin n) (Fin n) K) :
    permPure π (A₁ + A₂) B C = permPure π A₁ B C + permPure π A₂ B C := by
  rcases perm_fin3_mem π with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [permPure_one, pureTensor_add_left]
  · simp [permPure_swap01, pureTensor_add_mid]
  · simp [permPure_swap12, pureTensor_add_left]
  · simp [permPure_swap02, pureTensor_add_right]
  · simp [permPure_c1, pureTensor_add_mid]
  · simp [permPure_c2, pureTensor_add_right]

private lemma permPure_smul_0 (π : Equiv.Perm (Fin 3)) (r : K)
    (A B C : Matrix (Fin n) (Fin n) K) :
    permPure π (r • A) B C = r • permPure π A B C := by
  rcases perm_fin3_mem π with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [permPure_one, pureTensor_smul_left]
  · simp [permPure_swap01, pureTensor_smul_mid]
  · simp [permPure_swap12, pureTensor_smul_left]
  · simp [permPure_swap02, pureTensor_smul_right]
  · simp [permPure_c1, pureTensor_smul_mid]
  · simp [permPure_c2, pureTensor_smul_right]

private lemma permPure_add_1 (π : Equiv.Perm (Fin 3)) (A B₁ B₂ C : Matrix (Fin n) (Fin n) K) :
    permPure π A (B₁ + B₂) C = permPure π A B₁ C + permPure π A B₂ C := by
  rcases perm_fin3_mem π with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [permPure_one, pureTensor_add_mid]
  · simp [permPure_swap01, pureTensor_add_left]
  · simp [permPure_swap12, pureTensor_add_right]
  · simp [permPure_swap02, pureTensor_add_mid]
  · simp [permPure_c1, pureTensor_add_right]
  · simp [permPure_c2, pureTensor_add_left]

private lemma permPure_smul_1 (π : Equiv.Perm (Fin 3)) (r : K)
    (A B C : Matrix (Fin n) (Fin n) K) :
    permPure π A (r • B) C = r • permPure π A B C := by
  rcases perm_fin3_mem π with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [permPure_one, pureTensor_smul_mid]
  · simp [permPure_swap01, pureTensor_smul_left]
  · simp [permPure_swap12, pureTensor_smul_right]
  · simp [permPure_swap02, pureTensor_smul_mid]
  · simp [permPure_c1, pureTensor_smul_right]
  · simp [permPure_c2, pureTensor_smul_left]

private lemma permPure_add_2 (π : Equiv.Perm (Fin 3)) (A B C₁ C₂ : Matrix (Fin n) (Fin n) K) :
    permPure π A B (C₁ + C₂) = permPure π A B C₁ + permPure π A B C₂ := by
  rcases perm_fin3_mem π with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [permPure_one, pureTensor_add_right]
  · simp [permPure_swap01, pureTensor_add_right]
  · simp [permPure_swap12, pureTensor_add_mid]
  · simp [permPure_swap02, pureTensor_add_left]
  · simp [permPure_c1, pureTensor_add_left]
  · simp [permPure_c2, pureTensor_add_mid]

private lemma permPure_smul_2 (π : Equiv.Perm (Fin 3)) (r : K)
    (A B C : Matrix (Fin n) (Fin n) K) :
    permPure π A B (r • C) = r • permPure π A B C := by
  rcases perm_fin3_mem π with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [permPure_one, pureTensor_smul_right]
  · simp [permPure_swap01, pureTensor_smul_right]
  · simp [permPure_swap12, pureTensor_smul_mid]
  · simp [permPure_swap02, pureTensor_smul_left]
  · simp [permPure_c1, pureTensor_smul_left]
  · simp [permPure_c2, pureTensor_smul_mid]

/-- The `K`-linear map on `MatTensor n K` induced by `π ∈ S₃` (`main.tex:239-240`). -/
private def permLin (π : Equiv.Perm (Fin 3)) : MatTensor n K →ₗ[K] MatTensor n K :=
  TensorProduct.lift <|
    TensorProduct.lift
      { toFun := fun A ↦
          { toFun := fun B ↦
              { toFun := fun C ↦ permPure π A B C
                map_add' := permPure_add_2 π A B
                map_smul' := fun r C ↦ permPure_smul_2 π r A B C }
            map_add' := fun B₁ B₂ ↦ LinearMap.ext (permPure_add_1 π A B₁ B₂)
            map_smul' := fun r B ↦ LinearMap.ext (permPure_smul_1 π r A B) }
        map_add' := fun A₁ A₂ ↦ LinearMap.ext fun B ↦ LinearMap.ext (permPure_add_0 π A₁ A₂ B)
        map_smul' := fun r A ↦ LinearMap.ext fun B ↦ LinearMap.ext (permPure_smul_0 π r A B) }

private lemma permLin_pureTensor (π : Equiv.Perm (Fin 3)) (A B C : Matrix (Fin n) (Fin n) K) :
    permLin π (pureTensor A B C) = permPure π A B C :=
  rfl

private lemma sandwichLin_one : sandwichLin (n := n) (K := K) 1 = LinearMap.id := by
  apply TensorProduct.ext'
  intro xy C
  induction xy using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  | tmul A B =>
    change sandwichLin (1, 1, 1) (pureTensor A B C) = pureTensor A B C
    simp [sandwichLin_pureTensor]

private lemma sandwichLin_mul (g₁ g₂ : GLTriple n K) :
    sandwichLin (g₁ * g₂) = (sandwichLin g₁).comp (sandwichLin g₂) := by
  rcases g₁ with ⟨U₁, V₁, W₁⟩
  rcases g₂ with ⟨U₂, V₂, W₂⟩
  apply TensorProduct.ext'
  intro xy C
  induction xy using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  | tmul A B =>
    change sandwichLin (U₁ * U₂, V₁ * V₂, W₁ * W₂) (pureTensor A B C) =
      sandwichLin (U₁, V₁, W₁) (sandwichLin (U₂, V₂, W₂) (pureTensor A B C))
    simp [sandwichLin_pureTensor, Matrix.mul_assoc]

private lemma permLin_one : permLin (n := n) (K := K) 1 = LinearMap.id := by
  apply TensorProduct.ext'
  intro xy C
  induction xy using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  | tmul A B =>
    exact permPure_one A B C

private lemma permLin_mul (π₁ π₂ : Equiv.Perm (Fin 3)) :
    permLin (n := n) (K := K) (π₁ * π₂) = (permLin π₁).comp (permLin π₂) := by
  apply TensorProduct.ext'
  intro xy C
  induction xy using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  | tmul A B =>
    change permPure (π₁ * π₂) A B C = permLin π₁ (permPure π₂ A B C)
    unfold permPure
    rw [permLin_pureTensor]
    unfold permPure
    have htr : ∀ (σ₁ σ₂ : Equiv.Perm (Fin 3)) (M : Matrix (Fin n) (Fin n) K),
        (if Equiv.Perm.sign (σ₁ * σ₂) = 1 then id else Matrix.transpose) M =
          (if Equiv.Perm.sign σ₁ = 1 then id else Matrix.transpose)
            ((if Equiv.Perm.sign σ₂ = 1 then id else Matrix.transpose) M) := by
      intro σ₁ σ₂ M
      have hs : Equiv.Perm.sign (σ₁ * σ₂) = Equiv.Perm.sign σ₁ * Equiv.Perm.sign σ₂ :=
        map_mul _ _ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₁) with h1 | h1 <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ₂) with h2 | h2 <;>
        simp [hs, h1, h2]
    have hvec : ∀ (g : Fin 3 → Matrix (Fin n) (Fin n) K) (r : Fin 3),
        (![g 0, g 1, g 2] : Fin 3 → Matrix (Fin n) (Fin n) K) r = g r := by
      intro g r; fin_cases r <;> rfl
    have hstep : ∀ r : Fin 3,
        (if Equiv.Perm.sign (π₁ * π₂) = 1 then id else Matrix.transpose)
            ((![A, B, C] : Fin 3 → Matrix (Fin n) (Fin n) K) ((π₁ * π₂)⁻¹ r)) =
          (if Equiv.Perm.sign π₁ = 1 then id else Matrix.transpose)
            ((![(if Equiv.Perm.sign π₂ = 1 then id else Matrix.transpose) (![A, B, C] (π₂⁻¹ 0)),
                (if Equiv.Perm.sign π₂ = 1 then id else Matrix.transpose) (![A, B, C] (π₂⁻¹ 1)),
                (if Equiv.Perm.sign π₂ = 1 then id else Matrix.transpose) (![A, B, C] (π₂⁻¹ 2))] :
              Fin 3 → Matrix (Fin n) (Fin n) K) (π₁⁻¹ r)) := by
      intro r
      rw [hvec (fun s ↦ (if Equiv.Perm.sign π₂ = 1 then id else Matrix.transpose)
          (![A, B, C] (π₂⁻¹ s))) (π₁⁻¹ r), mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply,
        htr]
    dsimp only
    rw [hstep 0, hstep 1, hstep 2]

private lemma permLin_sandwichLin (π : Equiv.Perm (Fin 3)) (g : GLTriple n K) :
    (permLin π).comp (sandwichLin g) = (sandwichLin (symConjHom n K π g)).comp (permLin π) := by
  rcases g with ⟨U, V, W⟩
  apply TensorProduct.ext'
  intro xy C
  induction xy using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  | tmul A B =>
    change permLin π (sandwichLin (U, V, W) (pureTensor A B C)) =
      sandwichLin (symConjHom n K π (U, V, W)) (permLin π (pureTensor A B C))
    rcases perm_fin3_mem π with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [permLin_pureTensor, sandwichLin_pureTensor, permPure_one]
    · have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) ≠ 1 := by rw [sign_swap01]; decide
      have h0 : (Equiv.swap (0 : Fin 3) 1)⁻¹ 0 + 1 = 2 := by decide
      have h1 : (Equiv.swap (0 : Fin 3) 1)⁻¹ 1 + 1 = 1 := by decide
      have h2 : (Equiv.swap (0 : Fin 3) 1)⁻¹ 2 + 1 = 0 := by decide
      rw [permLin_pureTensor, sandwichLin_pureTensor, permPure_swap01, permLin_pureTensor,
        permPure_swap01]
      change pureTensor _ _ _ = sandwichLin (funToGLTriple n K
        (symConjFun n K (Equiv.swap 0 1) (glTripleToFun n K (U, V, W)))) _
      dsimp only [funToGLTriple, symConjFun]
      simp only [hs, ↓reduceIte, h0, h1, h2, glTripleToFun, sandwichLin_pureTensor,
        glInvTranspose_val, glInvTranspose_inv, Matrix.transpose_mul, Matrix.mul_assoc]
    · have hs : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) ≠ 1 := by rw [sign_swap12]; decide
      have h0 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 0 + 1 = 1 := by decide
      have h1 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 1 + 1 = 0 := by decide
      have h2 : (Equiv.swap (1 : Fin 3) 2)⁻¹ 2 + 1 = 2 := by decide
      rw [permLin_pureTensor, sandwichLin_pureTensor, permPure_swap12, permLin_pureTensor,
        permPure_swap12]
      change pureTensor _ _ _ = sandwichLin (funToGLTriple n K
        (symConjFun n K (Equiv.swap 1 2) (glTripleToFun n K (U, V, W)))) _
      dsimp only [funToGLTriple, symConjFun]
      simp only [hs, ↓reduceIte, h0, h1, h2, glTripleToFun, sandwichLin_pureTensor,
        glInvTranspose_val, glInvTranspose_inv, Matrix.transpose_mul, Matrix.mul_assoc]
    · have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) ≠ 1 := by rw [sign_swap02]; decide
      have h0 : (Equiv.swap (0 : Fin 3) 2)⁻¹ 0 + 1 = 0 := by decide
      have h1 : (Equiv.swap (0 : Fin 3) 2)⁻¹ 1 + 1 = 2 := by decide
      have h2 : (Equiv.swap (0 : Fin 3) 2)⁻¹ 2 + 1 = 1 := by decide
      rw [permLin_pureTensor, sandwichLin_pureTensor, permPure_swap02, permLin_pureTensor,
        permPure_swap02]
      change pureTensor _ _ _ = sandwichLin (funToGLTriple n K
        (symConjFun n K (Equiv.swap 0 2) (glTripleToFun n K (U, V, W)))) _
      dsimp only [funToGLTriple, symConjFun]
      simp only [hs, ↓reduceIte, h0, h1, h2, glTripleToFun, sandwichLin_pureTensor,
        glInvTranspose_val, glInvTranspose_inv, Matrix.transpose_mul, Matrix.mul_assoc]
    · have h0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ 0 = 2 := by
        decide
      have h1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ 1 = 0 := by
        decide
      have h2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ 2 = 1 := by
        decide
      rw [permLin_pureTensor, sandwichLin_pureTensor, permPure_c1, permLin_pureTensor, permPure_c1]
      change pureTensor _ _ _ = sandwichLin (funToGLTriple n K
        (symConjFun n K (Equiv.swap 0 1 * Equiv.swap 1 2) (glTripleToFun n K (U, V, W)))) _
      dsimp only [funToGLTriple, symConjFun]
      simp only [sign_c1, ↓reduceIte, h0, h1, h2, glTripleToFun, sandwichLin_pureTensor]
    · have h0 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ 0 = 1 := by
        decide
      have h1 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ 1 = 2 := by
        decide
      have h2 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))⁻¹ 2 = 0 := by
        decide
      rw [permLin_pureTensor, sandwichLin_pureTensor, permPure_c2, permLin_pureTensor, permPure_c2]
      change pureTensor _ _ _ = sandwichLin (funToGLTriple n K
        (symConjFun n K (Equiv.swap 1 2 * Equiv.swap 0 1) (glTripleToFun n K (U, V, W)))) _
      dsimp only [funToGLTriple, symConjFun]
      simp only [sign_c2, ↓reduceIte, h0, h1, h2, glTripleToFun, sandwichLin_pureTensor]

/-- The `K`-linear action map of `g ∈ SymmetryGroup n K` on `MatTensor n K`. -/
def symLinearMap (g : SymmetryGroup n K) : MatTensor n K →ₗ[K] MatTensor n K :=
  (sandwichLin g.toSemidirect.left).comp (permLin g.toSemidirect.right)

theorem symLinearMap_one : symLinearMap (n := n) (K := K) 1 = LinearMap.id := by
  unfold symLinearMap
  have hL : (1 : SymmetryGroup n K).toSemidirect.left = 1 := rfl
  have hR : (1 : SymmetryGroup n K).toSemidirect.right = 1 := rfl
  rw [hL, hR, sandwichLin_one, permLin_one]
  exact LinearMap.id_comp LinearMap.id

theorem symLinearMap_mul (g₁ g₂ : SymmetryGroup n K) :
    symLinearMap (g₁ * g₂) = (symLinearMap g₁).comp (symLinearMap g₂) := by
  apply LinearMap.ext
  intro T
  unfold symLinearMap
  simp only [SymmetryGroup.toSemidirect_mul,
    SemidirectProduct.mul_left, SemidirectProduct.mul_right]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    sandwichLin_mul, permLin_mul, LinearMap.comp_apply, LinearMap.comp_apply]
  have hcomm :=
    LinearMap.congr_fun (permLin_sandwichLin g₁.toSemidirect.right g₂.toSemidirect.left)
      (permLin g₂.toSemidirect.right T)
  simp only [LinearMap.comp_apply] at hcomm
  rw [← hcomm]

instance instSymmetryDistribMulAction : DistribMulAction (SymmetryGroup n K) (MatTensor n K) where
  smul g T := symLinearMap g T
  one_smul T := by
    change symLinearMap 1 T = T
    rw [symLinearMap_one, LinearMap.id_apply]
  mul_smul g₁ g₂ T := by
    change symLinearMap (g₁ * g₂) T = symLinearMap g₁ (symLinearMap g₂ T)
    rw [symLinearMap_mul, LinearMap.comp_apply]
  smul_zero g := map_zero (symLinearMap g)
  smul_add g T₁ T₂ := map_add (symLinearMap g) T₁ T₂

instance instSymmetrySMulCommClass : SMulCommClass (SymmetryGroup n K) K (MatTensor n K) where
  smul_comm g r T := (symLinearMap g).map_smul r T

instance instSymmetrySMulCommClassSymm :
    SMulCommClass K (SymmetryGroup n K) (MatTensor n K) :=
  SMulCommClass.symm (SymmetryGroup n K) K (MatTensor n K)

theorem smul_def_symLinearMap (g : SymmetryGroup n K) (T : MatTensor n K) :
    g • T = symLinearMap g T := by
  rfl

theorem ofGL_smul_pureTensor (U V W : GL (Fin n) K) (A B C : Matrix (Fin n) (Fin n) K) :
    SymmetryGroup.ofGL (U, V, W) • pureTensor A B C =
      pureTensor (U.val * A * V.inv) (V.val * B * W.inv) (W.val * C * U.inv) := by
  rw [smul_def_symLinearMap, symLinearMap, LinearMap.comp_apply]
  have hL : (SymmetryGroup.ofGL (U, V, W)).toSemidirect.left = (U, V, W) := rfl
  have hR : (SymmetryGroup.ofGL (U, V, W)).toSemidirect.right = 1 := rfl
  rw [hL, hR, permLin_one, LinearMap.id_apply, sandwichLin_pureTensor]

theorem ofPerm_smul_pureTensor (π : Equiv.Perm (Fin 3)) (A B C : Matrix (Fin n) (Fin n) K) :
    SymmetryGroup.ofPerm (n := n) (K := K) π • pureTensor A B C =
      let f : Fin 3 → Matrix (Fin n) (Fin n) K := ![A, B, C]
      let tr : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K :=
        if Equiv.Perm.sign π = 1 then id else Matrix.transpose
      pureTensor (tr (f (π⁻¹ 0))) (tr (f (π⁻¹ 1))) (tr (f (π⁻¹ 2))) := by
  rw [smul_def_symLinearMap, symLinearMap, LinearMap.comp_apply]
  have hL : (SymmetryGroup.ofPerm (n := n) (K := K) π).toSemidirect.left = 1 := rfl
  have hR : (SymmetryGroup.ofPerm (n := n) (K := K) π).toSemidirect.right = π := rfl
  rw [hL, hR, sandwichLin_one, LinearMap.id_apply, permLin_pureTensor]
  rfl

theorem smul_isRankOne (g : SymmetryGroup n K) {T : MatTensor n K} (hT : IsRankOne T) :
    IsRankOne (g • T) := by
  rcases hT with ⟨A, B, C, rfl⟩
  rw [SymmetryGroup.eq_ofGL_mul_ofPerm g, mul_smul]
  rcases g.toSemidirect.left with ⟨U, V, W⟩
  rw [ofPerm_smul_pureTensor]
  dsimp only
  rw [ofGL_smul_pureTensor]
  exact isRankOne_pureTensor _ _ _

private lemma ofGL_smul_matMulTensor (U V W : GL (Fin n) K) :
    SymmetryGroup.ofGL (U, V, W) • matMulTensor n K = matMulTensor n K := by
  apply ext_toCslibTensor
  intro a b c
  conv_lhs => rw [matMulTensor]
  simp only [Finset.smul_sum, ofGL_smul_pureTensor, map_sum, Finset.sum_apply,
    toCslibTensor_pureTensor, toCslibTensor_matMulTensor_apply]
  have hmul : ∀ (M : Matrix (Fin n) (Fin n) K) (N : Matrix (Fin n) (Fin n) K)
      (i j r s : Fin n),
      (M * matUnit (K := K) i j * N) r s = M r i * N j s := by
    intro M N i j r s
    simp only [Matrix.mul_apply, matUnit_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro x _ hx
      simp [Ne.symm hx]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp only [hmul]
  have hfact :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (U.val a.1 i * V.inv j a.2) *
        (V.val b.1 j * W.inv k b.2) *
        (W.val c.1 k * U.inv i c.2)) =
      (∑ i : Fin n, U.val a.1 i * U.inv i c.2) *
      (∑ j : Fin n, V.val b.1 j * V.inv j a.2) *
      (∑ k : Fin n, W.val c.1 k * W.inv k b.2) := by
    symm
    calc
      (∑ i : Fin n, U.val a.1 i * U.inv i c.2) *
          (∑ j : Fin n, V.val b.1 j * V.inv j a.2) *
          (∑ k : Fin n, W.val c.1 k * W.inv k b.2)
          = ∑ k : Fin n, ∑ j : Fin n, ∑ i : Fin n,
              (U.val a.1 i * U.inv i c.2) * (V.val b.1 j * V.inv j a.2) *
                (W.val c.1 k * W.inv k b.2) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (U.val a.1 i * U.inv i c.2) * (V.val b.1 j * V.inv j a.2) *
              (W.val c.1 k * W.inv k b.2) := by
            calc
              _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
                    (U.val a.1 i * U.inv i c.2) * (V.val b.1 j * V.inv j a.2) *
                      (W.val c.1 k * W.inv k b.2) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
                    (U.val a.1 i * U.inv i c.2) * (V.val b.1 j * V.inv j a.2) *
                      (W.val c.1 k * W.inv k b.2) := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            (U.val a.1 i * V.inv j a.2) * (V.val b.1 j * W.inv k b.2) *
              (W.val c.1 k * U.inv i c.2) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfact]
  have hU : (∑ i : Fin n, U.val a.1 i * U.inv i c.2) = if a.1 = c.2 then 1 else 0 := by
    have := congrFun (congrFun U.val_inv a.1) c.2
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hV : (∑ j : Fin n, V.val b.1 j * V.inv j a.2) = if b.1 = a.2 then 1 else 0 := by
    have := congrFun (congrFun V.val_inv b.1) a.2
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hW : (∑ k : Fin n, W.val c.1 k * W.inv k b.2) = if c.1 = b.2 then 1 else 0 := by
    have := congrFun (congrFun W.val_inv c.1) b.2
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  rw [hU, hV, hW]
  grind

private lemma ofPerm_smul_matMulTensor (π : Equiv.Perm (Fin 3)) :
    SymmetryGroup.ofPerm (n := n) (K := K) π • matMulTensor n K = matMulTensor n K := by
  apply ext_toCslibTensor
  intro a b c
  conv_lhs => rw [matMulTensor]
  simp only [Finset.smul_sum, map_sum, Finset.sum_apply, toCslibTensor_matMulTensor_apply]
  have hact : ∀ i j k : Fin n,
      SymmetryGroup.ofPerm (n := n) (K := K) π •
          pureTensor (matUnit (K := K) i j) (matUnit j k) (matUnit k i) =
        permPure π (matUnit i j) (matUnit j k) (matUnit k i) := by
    intro i j k
    exact ofPerm_smul_pureTensor π (matUnit i j) (matUnit j k) (matUnit k i)
  simp only [hact]
  rcases perm_fin3_mem π with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [permPure_one, toCslibTensor_pureTensor, matUnit_apply]
    rw [Fintype.sum_eq_single a.1]
    · rw [Fintype.sum_eq_single a.2]
      · rw [Fintype.sum_eq_single b.2]
        · grind
        · intro k hk; simp [hk]
      · intro j hj; simp [hj]
    · intro i hi; simp [hi]
  · simp only [permPure_swap01, toCslibTensor_pureTensor, Matrix.transpose_apply, matUnit_apply]
    rw [Fintype.sum_eq_single b.2]
    · rw [Fintype.sum_eq_single b.1]
      · rw [Fintype.sum_eq_single a.1]
        · grind
        · intro k hk; simp [hk]
      · intro j hj; simp [hj]
    · intro i hi; simp [hi]
  · simp only [permPure_swap12, toCslibTensor_pureTensor, Matrix.transpose_apply, matUnit_apply]
    rw [Fintype.sum_eq_single a.2]
    · rw [Fintype.sum_eq_single a.1]
      · rw [Fintype.sum_eq_single b.2]
        · grind
        · intro k hk; simp [hk]
      · intro j hj; simp [hj]
    · intro i hi; simp [hi]
  · simp only [permPure_swap02, toCslibTensor_pureTensor, Matrix.transpose_apply, matUnit_apply]
    rw [Fintype.sum_eq_single c.2]
    · rw [Fintype.sum_eq_single c.1]
      · rw [Fintype.sum_eq_single a.2]
        · grind
        · intro k hk; simp [hk]
      · intro j hj; simp [hj]
    · intro i hi; simp [hi]
  · simp only [permPure_c1, toCslibTensor_pureTensor, matUnit_apply]
    rw [Fintype.sum_eq_single b.1]
    · rw [Fintype.sum_eq_single b.2]
      · rw [Fintype.sum_eq_single a.1]
        · grind
        · intro k hk; simp [hk]
      · intro j hj; simp [hj]
    · intro i hi; simp [hi]
  · simp only [permPure_c2, toCslibTensor_pureTensor, matUnit_apply]
    rw [Fintype.sum_eq_single c.1]
    · rw [Fintype.sum_eq_single a.1]
      · rw [Fintype.sum_eq_single a.2]
        · grind
        · intro k hk; simp [hk]
      · intro j hj; simp [hj]
    · intro i hi; simp [hi]

/-- Every element of `SymmetryGroup n K` fixes the matrix multiplication tensor `ℳ_n`
(`main.tex:235-252`). -/
@[simp]
theorem smul_matMulTensor (g : SymmetryGroup n K) :
    g • matMulTensor n K = matMulTensor n K := by
  rw [SymmetryGroup.eq_ofGL_mul_ofPerm g, mul_smul, ofPerm_smul_matMulTensor]
  rcases g.toSemidirect.left with ⟨U, V, W⟩
  exact ofGL_smul_matMulTensor U V W

end SymmetryAction

end Papers.arxiv_2502_04514

end

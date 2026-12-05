module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuolin Du, Yisheng Song, "A Nonparallel
   Support Tensor Machine for Binary Classification based Large Margin Distribution and
   Iterative Optimization", arXiv:2507.13012 (v1), https://arxiv.org/abs/2507.13012. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import PaperLib.LinearAlgebra.TensorProduct.RealTensor
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Multilinear Tensor Algebra, Matricization, and Khatri–Rao Products

This module formalizes Section 2.1 (Notation and Basic Definitions) and the multilinear
matricization identities (Equations (3.4)–(3.6)) of Zhuolin Du and Yisheng Song,
*A Nonparallel Support Tensor Machine for Binary Classification based Large Margin Distribution
and Iterative Optimization* (`arXiv:2507.13012v1`), stated on the canonical multiway tensor,
Frobenius geometry, CP decomposition (`Matrix.IsCPDecomp`), vectorization, Kronecker
(`Matrix.kronecker`), and Khatri–Rao (`Matrix.khatriRao`, `Matrix.piKhatriRao`) carriers from
`Mathlib` and `PaperLib`.

## Main declarations

* `Papers.arxiv_2507_13012.Tensor`: canonical carrier `((k : Fin M) → Fin (I k)) → ℝ` for an
  order-`M` real tensor of shape `I : Fin M → ℕ`, inheriting `Matrix.frobeniusInner`,
  `Matrix.frobeniusNorm`, and `Matrix.IsCPDecomp`.
* `Papers.arxiv_2507_13012.frobeniusNorm_sub_eq_norm_colMajorVec`: tensor Frobenius distance
  equals the Euclidean distance of vectorized representations.
* `Papers.arxiv_2507_13012.tensorOuterProd`, `Papers.arxiv_2507_13012.vecOuterPow`:
  binary tensor outer product `𝒜 ⊗ ℬ` and `k`-fold outer power `x^{⊗ k}`.
* `Papers.arxiv_2507_13012.cpTensor`, `Papers.arxiv_2507_13012.isCPDecomp_iff_exists_cpTensor`:
  CANDECOMP/PARAFAC (CP) tensor reconstruction from mode factor matrices, bridging directly to
  `Matrix.IsCPDecomp`.
* `Papers.arxiv_2507_13012.skipMode`, `Papers.arxiv_2507_13012.modeSplitEquiv`,
  `Papers.arxiv_2507_13012.modeColEquiv`, `Papers.arxiv_2507_13012.modeMatricize`,
  `Papers.arxiv_2507_13012.val_modeColEquiv_add_one`: mode-`j` matricization `𝒳_{(j)}` with
  its exact one-based column index formula, trace/vectorization inner-product identities, and
  bridges to `Matrix.modeUnfold` and `RealTensor.modeUnfold`.
* `Papers.arxiv_2507_13012.kroneckerFin`, `Papers.arxiv_2507_13012.khatriRaoFin`,
  `Papers.arxiv_2507_13012.khatriRaoFin_eq_kroneckerFin_colVec`,
  `Papers.arxiv_2507_13012.iteratedKhatriRao`,
  `Papers.arxiv_2507_13012.otherModesKhatriRao`: `Fin`-flattened matrix Kronecker and
  Khatri–Rao products built directly on `Matrix.kronecker` and `Matrix.khatriRao`, with bridge
  to `Matrix.piKhatriRao`.
* `Papers.arxiv_2507_13012.modeMatricize_cpTensor`: mode-`j` matricization of a CP tensor
  factors as `U^{(j)} (U^{(-j)})ᵀ`.

## Source correspondence

Compiled source `STM1.tex` (`arXiv:2507.13012v1`):
* Definition `\label{2.1}` (L165–170): `Matrix.frobeniusInner` on `Tensor I`.
* Definition `\label{2.2}` (L171–176): `Matrix.frobeniusNorm` on `Tensor I`.
* Remark (L178–180): `frobeniusNorm_sub_eq_norm_colMajorVec`.
* Definition `\label{2.3}` (L182–189): `tensorOuterProd`, `vecOuterPow`.
* Definition `\label{2.4}` (L192–199): `cpTensor`, `Matrix.IsCPDecomp`,
  `isCPDecomp_iff_exists_cpTensor`.
* Definition `\label{3.5}` (L201–208): `modeMatricize`, `val_modeColEquiv_add_one`.
* Definition `\label{3.6}` (L212–224): `Matrix.kronecker`, `kroneckerFin`.
* Definition `\label{def3.7}` (L226–233): `Matrix.khatriRao`, `khatriRaoFin`.
* Remark (L235–237): `khatriRaoFin_eq_kroneckerFin_colVec`.
* Equations `\label{3.4}`, `\label{3.6}` (L399–419): `modeMatricize_cpTensor`,
  `frobeniusInner_eq_trace_modeMatricize_mul_transpose`,
  `frobeniusInner_eq_dotProduct_vec_modeMatricize`,
  `sq_frobeniusNorm_eq_trace_modeMatricize_mul_transpose`.

## Formalization Notes

None in this module (routine index-letter reuse in Definition `\label{2.3}` is disambiguated by
distinct multi-indices on `Fin m` and `Fin p`).
-/

public section

namespace Papers.arxiv_2507_13012

open PaperLib (RealTensor)
open scoped Kronecker Matrix

/-! ### 1. Tensor Carrier, Frobenius Geometry, and Vectorized Distance -/

/-- Canonical carrier for an order-`M` real tensor of shape `I : Fin M → ℕ`, matching the
coordinate multiway array convention of `Matrix.frobeniusInner`, `Matrix.frobeniusNorm`, and
`Matrix.outerProd`. -/
abbrev Tensor {M : ℕ} (I : Fin M → ℕ) : Type :=
  ((k : Fin M) → Fin (I k)) → ℝ

/-- The Frobenius distance `‖𝒜 - ℬ‖_F` between two same-sized tensors equals the Euclidean norm
of the difference of their column-major vectorizations. -/
theorem frobeniusNorm_sub_eq_norm_colMajorVec {M : ℕ} {I : Fin M → ℕ}
    (𝒜 ℬ : Tensor I) :
    Matrix.frobeniusNorm (𝒜 - ℬ) =
      ‖(WithLp.toLp 2 (Matrix.colMajorVecEquiv ℝ I 𝒜) :
          EuclideanSpace ℝ (Fin (∏ k, I k))) -
        WithLp.toLp 2 (Matrix.colMajorVecEquiv ℝ I ℬ)‖ := by
  have hsq : Matrix.frobeniusNorm (𝒜 - ℬ) ^ 2 =
      ‖(WithLp.toLp 2 (Matrix.colMajorVecEquiv ℝ I 𝒜) :
          EuclideanSpace ℝ (Fin (∏ k, I k))) -
        WithLp.toLp 2 (Matrix.colMajorVecEquiv ℝ I ℬ)‖ ^ 2 := by
    rw [Matrix.sq_frobeniusNorm, ← Matrix.dotProduct_colMajorVecEquiv_eq_frobeniusInner,
      EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, dotProduct, map_sub, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  exact (sq_eq_sq₀ (Matrix.frobeniusNorm_nonneg _) (norm_nonneg _)).mp hsq

/-- Trace-vectorization inner product identity `vec A ⬝ᵥ vec B = Tr(A Bᵀ)` over any commutative
semiring. -/
theorem dotProduct_vec_eq_trace_mul_transpose {R m n : Type*} [CommSemiring R] [Fintype m]
    [Fintype n] (A B : Matrix m n R) :
    A.vec ⬝ᵥ B.vec = (A * Bᵀ).trace := by
  rw [Matrix.vec_dotProduct_vec, ← Matrix.trace_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.trace_mul_comm]

/-! ### 2. Tensor Outer Product and CP Decomposition -/

/-- Binary outer product `𝒜 ⊗ ℬ` of an order-`m` tensor `𝒜` of shape `I` and an order-`p`
tensor `ℬ` of shape `J`, producing an order-`(m + p)` tensor of shape `Fin.append I J`. -/
def tensorOuterProd {m p : ℕ} {I : Fin m → ℕ} {J : Fin p → ℕ}
    (𝒜 : Tensor I) (ℬ : Tensor J) : Tensor (Fin.append I J) :=
  fun idx ↦
    𝒜 (fun k ↦ Fin.cast (Fin.append_left I J k) (idx (Fin.castAdd p k))) *
      ℬ (fun k ↦ Fin.cast (Fin.append_right I J k) (idx (Fin.natAdd m k)))

/-- Definitional expansion of `tensorOuterProd`. -/
theorem tensorOuterProd_def {m p : ℕ} {I : Fin m → ℕ} {J : Fin p → ℕ}
    (𝒜 : Tensor I) (ℬ : Tensor J) :
    tensorOuterProd 𝒜 ℬ = fun idx ↦
      𝒜 (fun k ↦ Fin.cast (Fin.append_left I J k) (idx (Fin.castAdd p k))) *
        ℬ (fun k ↦ Fin.cast (Fin.append_right I J k) (idx (Fin.natAdd m k))) := by rfl

/-- Entrywise evaluation of `tensorOuterProd`. -/
@[simp, grind =]
theorem tensorOuterProd_apply {m p : ℕ} {I : Fin m → ℕ} {J : Fin p → ℕ}
    (𝒜 : Tensor I) (ℬ : Tensor J) (idx : (k : Fin (m + p)) → Fin (Fin.append I J k)) :
    tensorOuterProd 𝒜 ℬ idx =
      𝒜 (fun k ↦ Fin.cast (Fin.append_left I J k) (idx (Fin.castAdd p k))) *
        ℬ (fun k ↦ Fin.cast (Fin.append_right I J k) (idx (Fin.natAdd m k))) := by rfl

/-- The `k`-fold tensor outer power `x^{⊗ k}` of a vector `x : Fin n → ℝ`. -/
def vecOuterPow (k : ℕ) {n : ℕ} (x : Fin n → ℝ) : Tensor (fun _ : Fin k ↦ n) :=
  Matrix.outerProd (fun _ : Fin k ↦ x)

/-- Definitional expansion of `vecOuterPow`. -/
theorem vecOuterPow_def (k : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    vecOuterPow k x = Matrix.outerProd (fun _ : Fin k ↦ x) := by rfl

/-- Entrywise evaluation of `vecOuterPow`: `(x^{⊗ k})_{i₁ … i_k} = ∏ t, x (i t)`. -/
@[simp, grind =]
theorem vecOuterPow_apply (k : ℕ) {n : ℕ} (x : Fin n → ℝ) (i : Fin k → Fin n) :
    vecOuterPow k x i = ∏ t : Fin k, x (i t) := by
  rw [vecOuterPow_def, Matrix.outerProd_apply]

/-- Tensor outer product of two outer powers `x^{⊗ m} ⊗ x^{⊗ p}` equals `x^{⊗ (m + p)}` after
casting the appended constant shape `Fin.append (fun _ ↦ n) (fun _ ↦ n)` to `fun _ ↦ n`. -/
theorem tensorOuterProd_vecOuterPow {m p n : ℕ} (x : Fin n → ℝ)
    (idx : (k : Fin (m + p)) → Fin (Fin.append (fun _ : Fin m ↦ n) (fun _ : Fin p ↦ n) k)) :
    tensorOuterProd (vecOuterPow m x) (vecOuterPow p x) idx =
      vecOuterPow (m + p) x
        (fun k ↦ Fin.cast (by
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
          · exact Fin.append_left (fun _ : Fin m ↦ n) (fun _ : Fin p ↦ n) i
          · exact Fin.append_right (fun _ : Fin m ↦ n) (fun _ : Fin p ↦ n) j) (idx k)) := by
  simp only [tensorOuterProd_apply, vecOuterPow_apply, Fin.prod_univ_add]

/-- Tensor reconstructed from a CANDECOMP/PARAFAC (CP) decomposition with `R` rank-one terms
given by mode factor matrices `U k : Matrix (Fin (I k)) (Fin R) ℝ`. -/
def cpTensor {M R : ℕ} {I : Fin M → ℕ}
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) : Tensor I :=
  ∑ r : Fin R, Matrix.outerProd (fun k i ↦ U k i r)

/-- Definitional expansion of `cpTensor`. -/
theorem cpTensor_def {M R : ℕ} {I : Fin M → ℕ}
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) :
    cpTensor U = ∑ r : Fin R, Matrix.outerProd (fun k i ↦ U k i r) := by rfl

/-- Coordinate evaluation of `cpTensor U` at multi-index `idx`. -/
@[simp, grind =]
theorem cpTensor_apply {M R : ℕ} {I : Fin M → ℕ}
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ)
    (idx : (k : Fin M) → Fin (I k)) :
    cpTensor U idx = ∑ r : Fin R, ∏ k : Fin M, U k (idx k) r := by
  simp [cpTensor_def, Finset.sum_apply, Matrix.outerProd_apply]

/-- Updating mode `j` of a CP factor family is additive in that mode factor matrix. -/
theorem cpTensor_update_add {M R : ℕ} {I : Fin M → ℕ}
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin M)
    (A B : Matrix (Fin (I j)) (Fin R) ℝ) :
    cpTensor (Function.update U j (A + B)) =
      cpTensor (Function.update U j A) + cpTensor (Function.update U j B) := by
  ext idx
  simp only [cpTensor_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have herase : ∀ C : Matrix (Fin (I j)) (Fin R) ℝ,
      (∏ k ∈ Finset.univ.erase j, Function.update U j C k (idx k) r) =
        ∏ k ∈ Finset.univ.erase j, U k (idx k) r := fun C ↦
    Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [herase, herase, herase, Function.update_self, Function.update_self, Function.update_self,
    Matrix.add_apply, add_mul]

/-- Updating mode `j` of a CP factor family commutes with scalar multiplication. -/
theorem cpTensor_update_smul {M R : ℕ} {I : Fin M → ℕ}
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin M)
    (c : ℝ) (A : Matrix (Fin (I j)) (Fin R) ℝ) :
    cpTensor (Function.update U j (c • A)) = c • cpTensor (Function.update U j A) := by
  ext idx
  simp only [cpTensor_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have herase : ∀ C : Matrix (Fin (I j)) (Fin R) ℝ,
      (∏ k ∈ Finset.univ.erase j, Function.update U j C k (idx k) r) =
        ∏ k ∈ Finset.univ.erase j, U k (idx k) r := fun C ↦
    Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [herase, herase, Function.update_self, Function.update_self, Matrix.smul_apply,
    smul_eq_mul, mul_assoc]

/-- Every `cpTensor U` satisfies `Matrix.IsCPDecomp (cpTensor U) R`. -/
theorem isCPDecomp_cpTensor {M R : ℕ} {I : Fin M → ℕ}
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) :
    Matrix.IsCPDecomp (cpTensor U) R := by
  rw [Matrix.isCPDecomp_def]
  refine ⟨fun _ ↦ 1, fun r k i ↦ U k i r, ?_⟩
  simp [cpTensor_def]

/-- For positive tensor order `0 < M`, canonical `Matrix.IsCPDecomp 𝒳 R` holds if and only if
`𝒳 = cpTensor U` for some family of mode factor matrices `U`. -/
theorem isCPDecomp_iff_exists_cpTensor {M R : ℕ} {I : Fin M → ℕ} (hM : 0 < M) (𝒳 : Tensor I) :
    Matrix.IsCPDecomp 𝒳 R ↔
      ∃ U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ, 𝒳 = cpTensor U := by
  rw [Matrix.isCPDecomp_iff_unweighted hM]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨fun k ↦ Matrix.of fun i r ↦ u r k i, by rw [cpTensor_def]; rfl⟩
  · rintro ⟨U, rfl⟩
    exact ⟨fun r k i ↦ U k i r, by rw [cpTensor_def]⟩

/-! ### 3. Mode-`j` Matricization and Trace/Vectorization Identities -/

/-- Order-preserving enumeration of all modes in `Fin M` other than `j`, indexed by
`Fin (M - 1)`. -/
def skipMode {M : ℕ} (j : Fin M) : Fin (M - 1) ↪o Fin M :=
  have hM : M - 1 + 1 = M := Nat.sub_add_cancel j.pos
  (Fin.succAboveOrderEmb (j.cast hM.symm)).trans (Fin.castOrderIso hM).toOrderEmbedding

/-- Definitional expansion of `skipMode`. -/
theorem skipMode_def {M : ℕ} (j : Fin M) (s : Fin (M - 1)) :
    skipMode j s = ((j.cast (Nat.sub_add_cancel j.pos).symm).succAbove s).cast
      (Nat.sub_add_cancel j.pos) := by rfl

/-- `skipMode j s` is never equal to `j`. -/
theorem skipMode_ne {M : ℕ} (j : Fin M) (s : Fin (M - 1)) : skipMode j s ≠ j := by
  intro h
  have hM : M - 1 + 1 = M := Nat.sub_add_cancel j.pos
  have h' : (j.cast hM.symm).succAbove s = j.cast hM.symm := by
    apply Fin.ext
    simpa [skipMode_def] using congrArg Fin.val h
  exact Fin.succAbove_ne (j.cast hM.symm) s h'

/-- `skipMode j` is strictly monotone. -/
theorem skipMode_strictMono {M : ℕ} (j : Fin M) : StrictMono (skipMode j) :=
  (skipMode j).strictMono

/-- The mode dimensions on all modes other than `j`, ordered increasingly. -/
abbrev otherDim {M : ℕ} (I : Fin M → ℕ) (j : Fin M) : Fin (M - 1) → ℕ :=
  fun s ↦ I (skipMode j s)

/-- Bijection between `Fin (M - 1)` and `{k : Fin M // k ≠ j}` induced by `skipMode j`. -/
noncomputable def skipModeEquiv {M : ℕ} (j : Fin M) : Fin (M - 1) ≃ {k : Fin M // k ≠ j} :=
  Equiv.ofBijective (fun s ↦ ⟨skipMode j s, skipMode_ne j s⟩) <| by
    have hM : M - 1 + 1 = M := Nat.sub_add_cancel j.pos
    constructor
    · intro s₁ s₂ h
      exact (skipMode j).injective (congrArg Subtype.val h)
    · rintro ⟨k, hk⟩
      have hk' : k.cast hM.symm ≠ j.cast hM.symm := by
        intro heq
        apply hk
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hk'
      refine ⟨s, Subtype.ext ?_⟩
      apply Fin.ext
      simpa [skipMode_def] using congrArg Fin.val hs

/-- Evaluation of `skipModeEquiv`. -/
@[simp, grind =]
theorem skipModeEquiv_apply {M : ℕ} (j : Fin M) (s : Fin (M - 1)) :
    (skipModeEquiv j s).1 = skipMode j s := by rfl

/-- Evaluation of `skipModeEquiv.symm` on `skipMode j s`. -/
@[simp]
theorem skipModeEquiv_symm_skipMode {M : ℕ} (j : Fin M) (s : Fin (M - 1)) :
    (skipModeEquiv j).symm ⟨skipMode j s, skipMode_ne j s⟩ = s :=
  (skipModeEquiv j).symm_apply_apply s

/-- Applying `skipMode j` after `(skipModeEquiv j).symm` recovers the mode index. -/
@[simp]
theorem skipMode_skipModeEquiv_symm {M : ℕ} (j : Fin M) (k : {k : Fin M // k ≠ j}) :
    skipMode j ((skipModeEquiv j).symm k) = k.1 := by
  simpa only [skipModeEquiv_apply] using congrArg Subtype.val ((skipModeEquiv j).apply_symm_apply k)

/-- Splitting a multi-index `idx : (k : Fin M) → Fin (I k)` into its `j`-th coordinate and the
tuple of remaining coordinates `(s : Fin (M - 1)) → Fin (otherDim I j s)`. -/
noncomputable def modeSplitEquiv {M : ℕ} (I : Fin M → ℕ) (j : Fin M) :
    ((k : Fin M) → Fin (I k)) ≃ Fin (I j) × ((s : Fin (M - 1)) → Fin (otherDim I j s)) where
  toFun idx := (idx j, fun s ↦ idx (skipMode j s))
  invFun p k :=
    if h : k = j then Fin.cast (congrArg I h.symm) p.1
    else
      Fin.cast (congrArg I (skipMode_skipModeEquiv_symm j ⟨k, h⟩))
        (p.2 ((skipModeEquiv j).symm ⟨k, h⟩))
  left_inv idx := by
    funext k
    by_cases h : k = j
    · subst h; simp
    · simp only [dite_eq_right h]
      have hsub : skipMode j ((skipModeEquiv j).symm ⟨k, h⟩) = k :=
        skipMode_skipModeEquiv_symm j ⟨k, h⟩
      apply Fin.ext
      rw [Fin.val_cast]
      exact congrArg (fun t ↦ (idx t : ℕ)) hsub
  right_inv p := by
    rcases p with ⟨r, rest⟩
    refine Prod.ext (by simp) ?_
    funext s
    have hne : skipMode j s ≠ j := skipMode_ne j s
    simp only [dite_eq_right hne]
    apply Fin.ext
    rw [Fin.val_cast, skipModeEquiv_symm_skipMode]

/-- First component of `modeSplitEquiv`. -/
@[simp, grind =]
theorem modeSplitEquiv_fst {M : ℕ} (I : Fin M → ℕ) (j : Fin M)
    (idx : (k : Fin M) → Fin (I k)) :
    (modeSplitEquiv I j idx).1 = idx j := by rfl

/-- Second component of `modeSplitEquiv`. -/
@[simp, grind =]
theorem modeSplitEquiv_snd {M : ℕ} (I : Fin M → ℕ) (j : Fin M)
    (idx : (k : Fin M) → Fin (I k)) (s : Fin (M - 1)) :
    (modeSplitEquiv I j idx).2 s = idx (skipMode j s) := by rfl

/-- Evaluating `(modeSplitEquiv I j).symm (r, rest)` at mode `j` returns `r`. -/
@[simp, grind =]
theorem modeSplitEquiv_symm_self {M : ℕ} (I : Fin M → ℕ) (j : Fin M)
    (r : Fin (I j)) (rest : (s : Fin (M - 1)) → Fin (otherDim I j s)) :
    (modeSplitEquiv I j).symm (r, rest) j = r := by
  simp [modeSplitEquiv]

/-- Evaluating `(modeSplitEquiv I j).symm (r, rest)` at `skipMode j s` returns `rest s`. -/
@[simp, grind =]
theorem modeSplitEquiv_symm_skipMode {M : ℕ} (I : Fin M → ℕ) (j : Fin M)
    (r : Fin (I j)) (rest : (s : Fin (M - 1)) → Fin (otherDim I j s)) (s : Fin (M - 1)) :
    (modeSplitEquiv I j).symm (r, rest) (skipMode j s) = rest s := by
  have h := (modeSplitEquiv I j).apply_symm_apply (r, rest)
  exact congrFun (congrArg Prod.snd h) s

/-- Column-major linearization of remaining mode indices `(s : Fin (M - 1)) → Fin (otherDim I j s)`
into `Fin (∏ s, otherDim I j s)`, matching the Kolda–Bader stride formula. -/
def modeColEquiv {M : ℕ} (I : Fin M → ℕ) (j : Fin M) :
    ((s : Fin (M - 1)) → Fin (otherDim I j s)) ≃ Fin (∏ s : Fin (M - 1), otherDim I j s) :=
  Matrix.colMajorEquiv (otherDim I j)

/-- Definitional expansion of `modeColEquiv`. -/
theorem modeColEquiv_def {M : ℕ} (I : Fin M → ℕ) (j : Fin M) :
    modeColEquiv I j = Matrix.colMajorEquiv (otherDim I j) := by rfl

/-- Exact one-based Kolda–Bader column index formula for mode-`j` matricization:
`j_col = 1 + ∑_{k ≠ n} (i_k - 1) * ∏_{l < k, l ≠ n} I_l` (with zero-based `idx k = i_k - 1`). -/
theorem val_modeColEquiv_add_one {M : ℕ} (I : Fin M → ℕ) (j : Fin M)
    (idx : (k : Fin M) → Fin (I k)) :
    (modeColEquiv I j (fun s ↦ idx (skipMode j s)) : ℕ) + 1 =
      1 + ∑ s : Fin (M - 1), (idx (skipMode j s) : ℕ) *
        ∏ t : Fin s.val, I (skipMode j (Fin.castLE s.isLt.le t)) := by
  rw [add_comm, modeColEquiv_def, Matrix.val_colMajorEquiv]

/-- Combined equivalence between multi-indices of `Tensor I` and matrix entry pairs
`Fin (I j) × Fin (∏ s, otherDim I j s)` for mode-`j` matricization. -/
noncomputable def modeEntryEquiv {M : ℕ} (I : Fin M → ℕ) (j : Fin M) :
    ((k : Fin M) → Fin (I k)) ≃ Fin (I j) × Fin (∏ s : Fin (M - 1), otherDim I j s) :=
  (modeSplitEquiv I j).trans (Equiv.prodCongr (Equiv.refl _) (modeColEquiv I j))

/-- Definitional expansion of `modeEntryEquiv`. -/
theorem modeEntryEquiv_def {M : ℕ} (I : Fin M → ℕ) (j : Fin M) :
    modeEntryEquiv I j =
      (modeSplitEquiv I j).trans (Equiv.prodCongr (Equiv.refl _) (modeColEquiv I j)) := by rfl

/-- The mode-`j` matricization (unfolding) `𝒳_{(j)} ∈ ℝ^{I_j × ∏_{k ≠ j} I_k}` of an order-`M`
real tensor `𝒳`. -/
noncomputable def modeMatricize {M : ℕ} {I : Fin M → ℕ} (j : Fin M) (𝒳 : Tensor I) :
    Matrix (Fin (I j)) (Fin (∏ s : Fin (M - 1), otherDim I j s)) ℝ :=
  Matrix.of fun r c ↦ 𝒳 ((modeEntryEquiv I j).symm (r, c))

/-- Definitional expansion of `modeMatricize`. -/
theorem modeMatricize_def {M : ℕ} {I : Fin M → ℕ} (j : Fin M) (𝒳 : Tensor I) :
    modeMatricize j 𝒳 = Matrix.of fun r c ↦ 𝒳 ((modeEntryEquiv I j).symm (r, c)) := by rfl

/-- Entrywise evaluation of `modeMatricize`. -/
@[simp, grind =]
theorem modeMatricize_apply {M : ℕ} {I : Fin M → ℕ} (j : Fin M) (𝒳 : Tensor I)
    (r : Fin (I j)) (c : Fin (∏ s : Fin (M - 1), otherDim I j s)) :
    modeMatricize j 𝒳 r c = 𝒳 ((modeEntryEquiv I j).symm (r, c)) := by rfl

/-- Evaluating `modeMatricize j 𝒳` at the image of a multi-index `idx` recovers `𝒳 idx`. -/
theorem modeMatricize_apply_idx {M : ℕ} {I : Fin M → ℕ} (j : Fin M) (𝒳 : Tensor I)
    (idx : (k : Fin M) → Fin (I k)) :
    modeMatricize j 𝒳 (idx j) (modeColEquiv I j (fun s ↦ idx (skipMode j s))) = 𝒳 idx := by
  have hpair : (idx j, modeColEquiv I j (fun s ↦ idx (skipMode j s))) = modeEntryEquiv I j idx := by
    rfl
  rw [modeMatricize_apply, hpair, (modeEntryEquiv I j).symm_apply_apply]

/-- Mode-`j` matricization is additive. -/
@[simp]
theorem modeMatricize_add {M : ℕ} {I : Fin M → ℕ} (j : Fin M) (𝒳 𝒴 : Tensor I) :
    modeMatricize j (𝒳 + 𝒴) = modeMatricize j 𝒳 + modeMatricize j 𝒴 := by rfl

/-- Mode-`j` matricization commutes with scalar multiplication. -/
@[simp]
theorem modeMatricize_smul {M : ℕ} {I : Fin M → ℕ} (j : Fin M) (c : ℝ) (𝒳 : Tensor I) :
    modeMatricize j (c • 𝒳) = c • modeMatricize j 𝒳 := by rfl

/-- Mode-`j` matricization of zero is zero. -/
@[simp]
theorem modeMatricize_zero {M : ℕ} {I : Fin M → ℕ} (j : Fin M) :
    modeMatricize j (0 : Tensor I) = 0 := by rfl

/-- Mode-`j` matricization bundled as an `ℝ`-linear equivalence. -/
noncomputable def modeMatricizeEquiv {M : ℕ} (I : Fin M → ℕ) (j : Fin M) :
    Tensor I ≃ₗ[ℝ] Matrix (Fin (I j)) (Fin (∏ s : Fin (M - 1), otherDim I j s)) ℝ where
  toFun := modeMatricize j
  invFun A idx := A (idx j) (modeColEquiv I j (fun s ↦ idx (skipMode j s)))
  map_add' := modeMatricize_add j
  map_smul' := modeMatricize_smul j
  left_inv 𝒳 := by ext idx; exact modeMatricize_apply_idx j 𝒳 idx
  right_inv A := by
    ext r c
    have h := (modeEntryEquiv I j).apply_symm_apply (r, c)
    change A (modeEntryEquiv I j ((modeEntryEquiv I j).symm (r, c))).1
      (modeEntryEquiv I j ((modeEntryEquiv I j).symm (r, c))).2 = A r c
    rw [h]

/-- Evaluation of `modeMatricizeEquiv`. -/
@[simp]
theorem modeMatricizeEquiv_apply {M : ℕ} (I : Fin M → ℕ) (j : Fin M) (𝒳 : Tensor I) :
    modeMatricizeEquiv I j 𝒳 = modeMatricize j 𝒳 := by rfl

/-- Bridge between `modeMatricize` and `Matrix.modeUnfold`: the two matricizations agree up to
column reindexing by `modeColEquiv` and `skipModeEquiv`. -/
theorem modeMatricize_eq_matrix_modeUnfold {M : ℕ} {I : Fin M → ℕ} (j : Fin M)
    (𝒳 : Tensor I) (r : Fin (I j)) (c : Fin (∏ s : Fin (M - 1), otherDim I j s)) :
    modeMatricize j 𝒳 r c =
      Matrix.modeUnfold j 𝒳 r
        (fun k ↦
          Fin.cast (congrArg I (skipMode_skipModeEquiv_symm j k))
            ((modeColEquiv I j).symm c ((skipModeEquiv j).symm k))) := by
  rw [modeMatricize_apply, Matrix.modeUnfold_apply]
  congr 1
  funext k
  change (modeSplitEquiv I j).symm (r, (modeColEquiv I j).symm c) k = _
  by_cases hk : k = j
  · subst hk
    rw [modeSplitEquiv_symm_self, dite_eq_left rfl]
  · rw [dite_eq_right hk]
    have hsub := skipMode_skipModeEquiv_symm j ⟨k, hk⟩
    have hval := congrArg Fin.val (modeSplitEquiv_symm_skipMode I j r
      ((modeColEquiv I j).symm c) ((skipModeEquiv j).symm ⟨k, hk⟩))
    apply Fin.ext
    rw [Fin.val_cast, ← hval]
    exact congrArg (fun t ↦ ((modeSplitEquiv I j).symm (r, (modeColEquiv I j).symm c) t : ℕ))
      hsub.symm

/-- Bridge between `modeMatricize` and `RealTensor.modeUnfold`: the two matricizations agree up
to column reindexing by `modeColEquiv` and `skipModeEquiv`. -/
theorem modeMatricize_eq_realTensor_modeUnfold {M : ℕ} {I : Fin M → ℕ} (j : Fin M)
    (𝒳 : Tensor I) (r : Fin (I j)) (c : Fin (∏ s : Fin (M - 1), otherDim I j s)) :
    modeMatricize j 𝒳 r c =
      RealTensor.modeUnfold (WithLp.toLp 2 𝒳) j r
        (fun k ↦
          Fin.cast (congrArg I (skipMode_skipModeEquiv_symm j k))
            ((modeColEquiv I j).symm c ((skipModeEquiv j).symm k))) := by
  rw [modeMatricize_apply, RealTensor.modeUnfold_apply, PiLp.toLp_apply]
  congr 1
  apply (RealTensor.modeEquivSplit I j).injective
  rw [(RealTensor.modeEquivSplit I j).apply_symm_apply]
  refine Prod.ext ?_ ?_
  · exact modeSplitEquiv_symm_self I j r ((modeColEquiv I j).symm c)
  · funext k
    change (modeSplitEquiv I j).symm (r, (modeColEquiv I j).symm c) k.1 = _
    have hk := skipMode_skipModeEquiv_symm j k
    have hval := congrArg Fin.val (modeSplitEquiv_symm_skipMode I j r
      ((modeColEquiv I j).symm c) ((skipModeEquiv j).symm k))
    apply Fin.ext
    rw [Fin.val_cast, ← hval]
    exact congrArg (fun t ↦ ((modeSplitEquiv I j).symm (r, (modeColEquiv I j).symm c) t : ℕ))
      hk.symm

/-- Tensor inner product equals the matrix Frobenius trace inner product of any mode-`j`
matricizations, `⟨𝒲, 𝒳⟩ = Tr(W^{(j)} (X^{(j)})ᵀ)`. -/
theorem frobeniusInner_eq_trace_modeMatricize_mul_transpose {M : ℕ} {I : Fin M → ℕ}
    (j : Fin M) (𝒲 𝒳 : Tensor I) :
    Matrix.frobeniusInner 𝒲 𝒳 = (modeMatricize j 𝒲 * (modeMatricize j 𝒳)ᵀ).trace := by
  rw [Matrix.frobeniusInner_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, modeMatricize_apply]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (modeEntryEquiv I j) _ _ fun idx ↦ by
    simp [(modeEntryEquiv I j).symm_apply_apply]

/-- Tensor inner product equals the dot product of vectorized mode-`j` matricizations,
`⟨𝒲, 𝒳⟩ = vec(W^{(j)})ᵀ vec(X^{(j)})`. -/
theorem frobeniusInner_eq_dotProduct_vec_modeMatricize {M : ℕ} {I : Fin M → ℕ}
    (j : Fin M) (𝒲 𝒳 : Tensor I) :
    Matrix.frobeniusInner 𝒲 𝒳 = (modeMatricize j 𝒲).vec ⬝ᵥ (modeMatricize j 𝒳).vec := by
  rw [dotProduct_vec_eq_trace_mul_transpose,
    frobeniusInner_eq_trace_modeMatricize_mul_transpose]

/-- Squared Frobenius norm of a tensor equals `Tr(W^{(j)} (W^{(j)})ᵀ)` for every mode `j`. -/
theorem sq_frobeniusNorm_eq_trace_modeMatricize_mul_transpose {M : ℕ} {I : Fin M → ℕ}
    (j : Fin M) (𝒲 : Tensor I) :
    Matrix.frobeniusNorm 𝒲 ^ 2 = (modeMatricize j 𝒲 * (modeMatricize j 𝒲)ᵀ).trace := by
  rw [Matrix.sq_frobeniusNorm, frobeniusInner_eq_trace_modeMatricize_mul_transpose]

/-! ### 4. Kronecker Product, Khatri–Rao Product, and CP Matricization Formula -/

/-- `Fin`-indexed matrix Kronecker product `A ⊗ B ∈ R^{(IK) × (JL)}`, flattening Mathlib's
canonical `Matrix.kronecker` (`A ⊗ₖ B`) via `finProdFinEquiv`. -/
def kroneckerFin {R : Type*} [Mul R] {I J K L : ℕ}
    (A : Matrix (Fin I) (Fin J) R) (B : Matrix (Fin K) (Fin L) R) :
    Matrix (Fin (I * K)) (Fin (J * L)) R :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- Definitional expansion of `kroneckerFin`. -/
theorem kroneckerFin_def {R : Type*} [Mul R] {I J K L : ℕ}
    (A : Matrix (Fin I) (Fin J) R) (B : Matrix (Fin K) (Fin L) R) :
    kroneckerFin A B = (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by rfl

/-- Entrywise evaluation of `kroneckerFin` at flattened row/column pairs. -/
@[simp, grind =]
theorem kroneckerFin_apply {R : Type*} [Mul R] {I J K L : ℕ}
    (A : Matrix (Fin I) (Fin J) R) (B : Matrix (Fin K) (Fin L) R)
    (r : Fin (I * K)) (c : Fin (J * L)) :
    kroneckerFin A B r c =
      A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1 *
        B (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 := by rfl

/-- `Fin`-indexed Khatri–Rao product `A ⊙ B ∈ R^{(IJ) × K}`, flattening `Matrix.khatriRao` via
`finProdFinEquiv`. -/
def khatriRaoFin {R : Type*} [Mul R] {I J K : ℕ}
    (A : Matrix (Fin I) (Fin K) R) (B : Matrix (Fin J) (Fin K) R) :
    Matrix (Fin (I * J)) (Fin K) R :=
  (A.khatriRao B).submatrix finProdFinEquiv.symm id

/-- Definitional expansion of `khatriRaoFin`. -/
theorem khatriRaoFin_def {R : Type*} [Mul R] {I J K : ℕ}
    (A : Matrix (Fin I) (Fin K) R) (B : Matrix (Fin J) (Fin K) R) :
    khatriRaoFin A B = (A.khatriRao B).submatrix finProdFinEquiv.symm id := by rfl

/-- Entrywise evaluation of `khatriRaoFin`. -/
@[simp, grind =]
theorem khatriRaoFin_apply {R : Type*} [Mul R] {I J K : ℕ}
    (A : Matrix (Fin I) (Fin K) R) (B : Matrix (Fin J) (Fin K) R)
    (p : Fin (I * J)) (k : Fin K) :
    khatriRaoFin A B p k =
      A (finProdFinEquiv.symm p).1 k * B (finProdFinEquiv.symm p).2 k := by
  simp [khatriRaoFin_def, Matrix.khatriRao_apply]

/-- For column vectors `a ∈ R^{I × 1}` and `b ∈ R^{J × 1}`, the Khatri–Rao product coincides with
the Kronecker product `a ⊙ b = a ⊗ b`. -/
theorem khatriRaoFin_eq_kroneckerFin_colVec {R : Type*} [Mul R] {I J : ℕ}
    (a : Matrix (Fin I) (Fin 1) R) (b : Matrix (Fin J) (Fin 1) R) :
    khatriRaoFin a b = kroneckerFin a b := by
  ext p k
  simp only [khatriRaoFin_apply, kroneckerFin_apply]
  have h1 : ((finProdFinEquiv (m := 1) (n := 1)).symm k).1 = k := Subsingleton.elim _ _
  have h2 : ((finProdFinEquiv (m := 1) (n := 1)).symm k).2 = k := Subsingleton.elim _ _
  rw [h1, h2]

/-- Iterated Khatri–Rao product `F (d-1) ⊙ ⋯ ⊙ F 1 ⊙ F 0` in reverse mode order, matching
column-major (`Matrix.colMajorEquiv`) unfolding. -/
def iteratedKhatriRao {R : Type*} [Semiring R] :
    {d K : ℕ} → {n : Fin d → ℕ} →
    ((s : Fin d) → Matrix (Fin (n s)) (Fin K) R) →
    Matrix (Fin (∏ s, n s)) (Fin K) R
  | 0, _, _, _ => Matrix.of fun _ _ ↦ 1
  | _ + 1, _, _, F =>
      (khatriRaoFin (F (Fin.last _))
        (iteratedKhatriRao (fun s ↦ F s.castSucc))).submatrix
        (finCongr (by rw [Fin.prod_univ_castSucc, mul_comm])) id

/-- Base case (`d = 0`) of `iteratedKhatriRao`. -/
@[simp]
theorem iteratedKhatriRao_zero {R : Type*} [Semiring R] {K : ℕ} {n : Fin 0 → ℕ}
    (F : (s : Fin 0) → Matrix (Fin (n s)) (Fin K) R) (p : Fin (∏ s, n s)) (r : Fin K) :
    iteratedKhatriRao F p r = 1 := by rfl

/-- Column `r` of `iteratedKhatriRao F` equals `Matrix.iteratedKroneckerVec` of the `r`-th columns
of `F`. -/
theorem iteratedKhatriRao_eq_iteratedKroneckerVec {R : Type*} [Semiring R] :
    ∀ {d K : ℕ} {n : Fin d → ℕ} (F : (s : Fin d) → Matrix (Fin (n s)) (Fin K) R)
      (p : Fin (∏ s, n s)) (r : Fin K),
      iteratedKhatriRao F p r = Matrix.iteratedKroneckerVec (fun s i ↦ F s i r) p
  | 0, _, _, _, _, _ => by
      simp [Matrix.iteratedKroneckerVec_zero]
  | d + 1, K, n, F, p, r => by
      simp only [iteratedKhatriRao, Matrix.submatrix_apply, id_eq, khatriRaoFin_apply,
        Matrix.iteratedKroneckerVec_succ, Matrix.vecKronecker_apply, finCongr_apply]
      rw [iteratedKhatriRao_eq_iteratedKroneckerVec (fun s ↦ F s.castSucc)]

/-- Entry of `iteratedKhatriRao F` at the column-major linearization `Matrix.colMajorEquiv n i`. -/
theorem iteratedKhatriRao_colMajorEquiv {R : Type*} [CommSemiring R] {d K : ℕ} {n : Fin d → ℕ}
    (F : (s : Fin d) → Matrix (Fin (n s)) (Fin K) R)
    (i : (s : Fin d) → Fin (n s)) (r : Fin K) :
    iteratedKhatriRao F (Matrix.colMajorEquiv n i) r = ∏ s : Fin d, F s (i s) r := by
  rw [iteratedKhatriRao_eq_iteratedKroneckerVec, Matrix.iteratedKroneckerVec_colMajorEquiv]

/-- Bridge to canonical `Matrix.piKhatriRao`: `iteratedKhatriRao F` is the row-flattened version
of `Matrix.piKhatriRao F` under `Matrix.colMajorEquiv n`. -/
theorem iteratedKhatriRao_eq_piKhatriRao {R : Type*} [CommSemiring R] {d K : ℕ} {n : Fin d → ℕ}
    (F : (s : Fin d) → Matrix (Fin (n s)) (Fin K) R) :
    iteratedKhatriRao F = (Matrix.piKhatriRao F).submatrix (Matrix.colMajorEquiv n).symm id := by
  ext p r
  have hp : Matrix.colMajorEquiv n ((Matrix.colMajorEquiv n).symm p) = p :=
    (Matrix.colMajorEquiv n).apply_symm_apply p
  conv_lhs => rw [← hp]
  rw [iteratedKhatriRao_colMajorEquiv, Matrix.submatrix_apply, id_eq, Matrix.piKhatriRao_apply]

/-- The Khatri–Rao product `U^{(-j)} = U^{(M)} ⊙ ⋯ ⊙ U^{(j+1)} ⊙ U^{(j-1)} ⊙ ⋯ ⊙ U^{(1)}` of
all CP factor matrices except mode `j`. -/
def otherModesKhatriRao {M R : ℕ} {I : Fin M → ℕ}
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin M) :
    Matrix (Fin (∏ s : Fin (M - 1), otherDim I j s)) (Fin R) ℝ :=
  iteratedKhatriRao (fun s : Fin (M - 1) ↦ U (skipMode j s))

/-- Definitional expansion of `otherModesKhatriRao`. -/
theorem otherModesKhatriRao_def {M R : ℕ} {I : Fin M → ℕ}
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin M) :
    otherModesKhatriRao U j =
      iteratedKhatriRao (fun s : Fin (M - 1) ↦ U (skipMode j s)) := by rfl

/-- Entry evaluation of `otherModesKhatriRao U j` at `modeColEquiv I j rest`. -/
theorem otherModesKhatriRao_apply_modeColEquiv {M R : ℕ} {I : Fin M → ℕ}
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin M)
    (rest : (s : Fin (M - 1)) → Fin (otherDim I j s)) (r : Fin R) :
    otherModesKhatriRao U j (modeColEquiv I j rest) r =
      ∏ s : Fin (M - 1), U (skipMode j s) (rest s) r :=
  iteratedKhatriRao_colMajorEquiv (fun s ↦ U (skipMode j s)) rest r

/-- Updating mode `j` of a CP factor family leaves `otherModesKhatriRao U j` unchanged. -/
theorem otherModesKhatriRao_update_self {M R : ℕ} {I : Fin M → ℕ}
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin M)
    (A : Matrix (Fin (I j)) (Fin R) ℝ) :
    otherModesKhatriRao (Function.update U j A) j = otherModesKhatriRao U j := by
  rw [otherModesKhatriRao_def, otherModesKhatriRao_def]
  congr 1
  funext s
  exact Function.update_of_ne (skipMode_ne j s) A U

/-- The mode-`j` matricization of a CP-decomposed tensor `cpTensor U` equals
`U^{(j)} (U^{(-j)})ᵀ`. -/
theorem modeMatricize_cpTensor {M R : ℕ} {I : Fin M → ℕ}
    (U : (k : Fin M) → Matrix (Fin (I k)) (Fin R) ℝ) (j : Fin M) :
    modeMatricize j (cpTensor U) = U j * (otherModesKhatriRao U j)ᵀ := by
  ext row col
  set rest := (modeColEquiv I j).symm col
  have hcol : modeColEquiv I j rest = col := (modeColEquiv I j).apply_symm_apply col
  rw [← hcol, Matrix.mul_apply, modeMatricize_apply, cpTensor_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.transpose_apply, otherModesKhatriRao_apply_modeColEquiv]
  set idx := (modeEntryEquiv I j).symm (row, modeColEquiv I j rest)
  have hidx_j : idx j = row := by
    change (modeSplitEquiv I j).symm (row, (modeColEquiv I j).symm (modeColEquiv I j rest)) j =
      row
    rw [(modeColEquiv I j).symm_apply_apply, modeSplitEquiv_symm_self]
  have hidx_skip : ∀ s : Fin (M - 1), idx (skipMode j s) = rest s := fun s ↦ by
    change (modeSplitEquiv I j).symm
      (row, (modeColEquiv I j).symm (modeColEquiv I j rest)) (skipMode j s) = rest s
    rw [(modeColEquiv I j).symm_apply_apply, modeSplitEquiv_symm_skipMode]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hidx_j]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase j)]
  refine (Fintype.prod_equiv (Equiv.subtypeEquivRight fun k ↦ by simp)
    (fun k : ↥(Finset.univ.erase j) ↦ U k.1 (idx k.1) r)
    (fun k : {k : Fin M // k ≠ j} ↦ U k.1 (idx k.1) r) fun _ ↦ rfl).trans ?_
  exact (Fintype.prod_equiv (skipModeEquiv j)
    (fun s : Fin (M - 1) ↦ U (skipMode j s) (rest s) r)
    (fun k : {k : Fin M // k ≠ j} ↦ U k.1 (idx k.1) r) fun s ↦ by
      change U (skipMode j s) (rest s) r = U (skipMode j s) (idx (skipMode j s)) r
      rw [hidx_skip s]).symm

end Papers.arxiv_2507_13012

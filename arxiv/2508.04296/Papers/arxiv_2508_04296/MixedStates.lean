module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Daniela Cojocaru, Renaud
   Vilmart, "The decohered ZX-calculus", arXiv:2508.04296, https://arxiv.org/abs/2508.04296.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Linear
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Mixed-State Quantum Mechanics: Density Matrices, CP Maps, Pure Maps, and Discard

Formalization of Section 2.1 (`sec:mixed`, Definitions 1–4) of Titouan Carette, Daniela Cojocaru,
and Renaud Vilmart, *"The decohered ZX-calculus"* (`arXiv:2508.04296`).

## Main definitions

- `QubitBasis`: Computational basis `Fin n → ZMod 2` for `n` qubits, with register splitting
  `splitBasis` and matrix Kronecker product `tensorMat`.
- `IsDensityMatrix`: Re-export of `Cslib.Quantum.IsDensityMatrix` on `QubitBasis n`.
- `IsPositiveMap`, `IsCompletelyPositive`, `IsTracePreserving`, `IsCPTP`, `CPMap`: Linear maps
  between `2^n × 2^n` complex matrix algebras, completely positive (CP) maps, and CPTP maps
  (Definition `def:CP`, `main.tex:86-88`).
- `pureMap`, `discardMap`, `partialTraceCP`: Pure maps `A ↦ (ρ ↦ A ρ Aᴴ)`, discard map
  `ρ ↦ tr(ρ)`, and partial trace `d_k ⊗ id_m` (`main.tex:92-102`).

## Main results

- `isDensityMatrix_iff_hermitian_factor_trace` (`main.tex:80-82`): Equivalence with Hermitian,
  `M * Mᴴ` factorization, and trace `1`.
- `pureMap_isCPTP_iff_isometry` and `pureMap_eq_iff` (`main.tex:92-96`): Characterization of CPTP
  pure maps as isometries and equality up to global phase.
- `discardMap_isCPTP` and `discardMap_tensor_id_apply` (`main.tex:98-102`).
-/

public section

namespace Papers.arxiv_2508_04296

open scoped Matrix ComplexOrder NNReal Kronecker

/-! ### Computational basis and register splitting -/

/-- Computational basis states for `n` qubits, represented as vectors in `𝔽₂ⁿ`. -/
public abbrev QubitBasis (n : ℕ) : Type := Fin n → ZMod 2

/-- Equivalence splitting an `(n + m)`-qubit basis word into an `n`-qubit and an `m`-qubit word. -/
def splitBasis (n m : ℕ) : QubitBasis (n + m) ≃ QubitBasis n × QubitBasis m where
  toFun x := (fun i ↦ x (Fin.castAdd m i), fun j ↦ x (Fin.natAdd n j))
  invFun p i := (finSumFinEquiv.symm i).elim p.1 p.2
  left_inv x := by
    funext i
    cases h : finSumFinEquiv.symm i with
    | inl a =>
      have hi : i = Fin.castAdd m a := by
        simpa [finSumFinEquiv_apply_left] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
      subst hi
      simp [finSumFinEquiv_symm_apply_castAdd]
    | inr b =>
      have hi : i = Fin.natAdd n b := by
        simpa [finSumFinEquiv_apply_right] using (Equiv.symm_apply_eq finSumFinEquiv).mp h
      subst hi
      simp [finSumFinEquiv_symm_apply_natAdd]
  right_inv p := by
    ext i <;> simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

@[simp]
theorem splitBasis_apply_fst (n m : ℕ) (x : QubitBasis (n + m)) (i : Fin n) :
    (splitBasis n m x).1 i = x (Fin.castAdd m i) := by rfl

@[simp]
theorem splitBasis_apply_snd (n m : ℕ) (x : QubitBasis (n + m)) (j : Fin m) :
    (splitBasis n m x).2 j = x (Fin.natAdd n j) := by rfl

@[simp]
theorem splitBasis_symm_castAdd (n m : ℕ) (x : QubitBasis n) (y : QubitBasis m) (i : Fin n) :
    (splitBasis n m).symm (x, y) (Fin.castAdd m i) = x i := by
  simp [splitBasis, finSumFinEquiv_symm_apply_castAdd]

@[simp]
theorem splitBasis_symm_natAdd (n m : ℕ) (x : QubitBasis n) (y : QubitBasis m) (j : Fin m) :
    (splitBasis n m).symm (x, y) (Fin.natAdd n j) = y j := by
  simp [splitBasis, finSumFinEquiv_symm_apply_natAdd]

/-- Cast a basis word along an equality of qubit counts. -/
def castBasis {n n' : ℕ} (h : n = n') : QubitBasis n ≃ QubitBasis n' :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl (ZMod 2))

@[simp]
theorem castBasis_rfl (n : ℕ) : castBasis (rfl : n = n) = Equiv.refl (QubitBasis n) := by
  ext x i
  rfl

@[simp]
theorem castBasis_apply {n n' : ℕ} (h : n = n') (x : QubitBasis n) (i : Fin n') :
    castBasis h x i = x (finCongr h.symm i) := by rfl

@[simp]
theorem castBasis_symm_apply {n n' : ℕ} (h : n = n') (x : QubitBasis n') (i : Fin n) :
    (castBasis h).symm x i = x (finCongr h i) := by rfl

/-- Tensor (Kronecker) product of matrices indexed by qubit computational bases. -/
def tensorMat {R : Type*} [Mul R] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (QubitBasis m₁) (QubitBasis n₁) R)
    (B : Matrix (QubitBasis m₂) (QubitBasis n₂) R) :
    Matrix (QubitBasis (m₁ + m₂)) (QubitBasis (n₁ + n₂)) R :=
  Matrix.reindex (splitBasis m₁ m₂).symm (splitBasis n₁ n₂).symm (A ⊗ₖ B)

@[simp]
theorem tensorMat_apply {R : Type*} [Mul R] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (QubitBasis m₁) (QubitBasis n₁) R)
    (B : Matrix (QubitBasis m₂) (QubitBasis n₂) R)
    (x : QubitBasis (m₁ + m₂)) (y : QubitBasis (n₁ + n₂)) :
    tensorMat A B x y =
      A (splitBasis m₁ m₂ x).1 (splitBasis n₁ n₂ y).1 *
      B (splitBasis m₁ m₂ x).2 (splitBasis n₁ n₂ y).2 := by rfl

theorem tensorMat_apply_symm {R : Type*} [Mul R] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (QubitBasis m₁) (QubitBasis n₁) R)
    (B : Matrix (QubitBasis m₂) (QubitBasis n₂) R)
    (x₁ : QubitBasis m₁) (x₂ : QubitBasis m₂)
    (y₁ : QubitBasis n₁) (y₂ : QubitBasis n₂) :
    tensorMat A B ((splitBasis m₁ m₂).symm (x₁, x₂)) ((splitBasis n₁ n₂).symm (y₁, y₂)) =
      A x₁ y₁ * B x₂ y₂ := by
  simp [tensorMat]

theorem tensorMat_one {R : Type*} [CommSemiring R] (n m : ℕ) :
    tensorMat (1 : Matrix (QubitBasis n) (QubitBasis n) R)
      (1 : Matrix (QubitBasis m) (QubitBasis m) R) = 1 := by
  ext x y
  simp only [tensorMat_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · have h' : (splitBasis n m x).1 ≠ (splitBasis n m y).1 ∨
        (splitBasis n m x).2 ≠ (splitBasis n m y).2 := by
      by_contra hcontra
      push Not at hcontra
      exact h ((splitBasis n m).injective (Prod.ext hcontra.1 hcontra.2))
    rcases h' with h1 | h2
    · simp [h, h1]
    · simp [h, h2]

theorem tensorMat_mul {R : Type*} [CommSemiring R] {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (A₁ : Matrix (QubitBasis m₁) (QubitBasis k₁) R)
    (B₁ : Matrix (QubitBasis k₁) (QubitBasis n₁) R)
    (A₂ : Matrix (QubitBasis m₂) (QubitBasis k₂) R)
    (B₂ : Matrix (QubitBasis k₂) (QubitBasis n₂) R) :
    tensorMat A₁ A₂ * tensorMat B₁ B₂ = tensorMat (A₁ * B₁) (A₂ * B₂) := by
  ext x y
  simp only [Matrix.mul_apply, tensorMat_apply]
  have hsum := Equiv.sum_comp (M := R) (splitBasis k₁ k₂).symm
    (fun z : QubitBasis (k₁ + k₂) ↦
      A₁ (splitBasis m₁ m₂ x).1 (splitBasis k₁ k₂ z).1 *
        A₂ (splitBasis m₁ m₂ x).2 (splitBasis k₁ k₂ z).2 *
      (B₁ (splitBasis k₁ k₂ z).1 (splitBasis n₁ n₂ y).1 *
        B₂ (splitBasis k₁ k₂ z).2 (splitBasis n₁ n₂ y).2))
  rw [← hsum, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

theorem tensorMat_conjTranspose {R : Type*} [CommSemiring R] [StarRing R] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (QubitBasis m₁) (QubitBasis n₁) R)
    (B : Matrix (QubitBasis m₂) (QubitBasis n₂) R) :
    (tensorMat A B)ᴴ = tensorMat Aᴴ Bᴴ := by
  ext x y
  simp [tensorMat_apply, Matrix.conjTranspose_apply]

theorem tensorMat_posSemidef {n m : ℕ}
    {A : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    {B : Matrix (QubitBasis m) (QubitBasis m) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (tensorMat A B).PosSemidef := by
  unfold tensorMat
  exact (hA.kronecker hB).submatrix _

theorem tensorMat_trace {R : Type*} [CommSemiring R] {n m : ℕ}
    (A : Matrix (QubitBasis n) (QubitBasis n) R)
    (B : Matrix (QubitBasis m) (QubitBasis m) R) :
    (tensorMat A B).trace = A.trace * B.trace := by
  rw [Matrix.trace, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, tensorMat_apply]
  rw [← (splitBasis n m).symm.sum_comp (fun x ↦
    A (splitBasis n m x).1 (splitBasis n m x).1 * B (splitBasis n m x).2 (splitBasis n m x).2)]
  simp only [Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]

/-- Transport a matrix across equalities of qubit counts. -/
def castMat {R : Type*} {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : Matrix (QubitBasis m₁) (QubitBasis n₁) R) : Matrix (QubitBasis m₂) (QubitBasis n₂) R :=
  Matrix.reindex (castBasis hm) (castBasis hn) A

@[simp]
theorem castMat_rfl {R : Type*} {m n : ℕ} (A : Matrix (QubitBasis m) (QubitBasis n) R) :
    castMat rfl rfl A = A := by
  ext x y
  rfl

@[simp]
theorem castMat_apply {R : Type*} {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : Matrix (QubitBasis m₁) (QubitBasis n₁) R) (x : QubitBasis m₂) (y : QubitBasis n₂) :
    castMat hm hn A x y = A ((castBasis hm).symm x) ((castBasis hn).symm y) := by rfl

/-! ### Density matrices (Definition 1, `main.tex:80-82`) -/

/-- A density matrix on `n` qubits: positive semidefinite with trace `1`
(reusing `Cslib.Quantum.IsDensityMatrix`). -/
public abbrev IsDensityMatrix {n : ℕ} (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) : Prop :=
  Cslib.Quantum.IsDensityMatrix ρ

/-- A complex square matrix is positive semidefinite iff it is of the form `M * Mᴴ`. -/
theorem posSemidef_iff_exists_mul_conjTranspose {ι : Type*} [Fintype ι]
    (ρ : Matrix ι ι ℂ) :
    ρ.PosSemidef ↔ ∃ M : Matrix ι ι ℂ, ρ = M * Mᴴ := by
  classical
  constructor
  · intro hρ
    let U : Matrix ι ι ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
    let D : Matrix ι ι ℂ :=
      Matrix.diagonal fun i ↦ ((Real.sqrt (hρ.isHermitian.eigenvalues i) : ℝ) : ℂ)
    refine ⟨U * D, ?_⟩
    have hspec := hρ.isHermitian.spectral_theorem
    have hD : D * Dᴴ = Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) := by
      ext i j
      simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (hρ.eigenvalues_nonneg i)]
        · intro k _ hki
          simp [Ne.symm hki]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · simp only [hij, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro k _
        by_cases hik : i = k
        · have hjk : j ≠ k := fun h ↦ hij (hik.trans h.symm)
          simp [hjk]
        · simp [hik]
    have hspec' : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
    calc ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hρ.isHermitian.eigenvalues) * Uᴴ := hspec'
      _ = U * (D * Dᴴ) * Uᴴ := by rw [hD]
      _ = (U * D) * (U * D)ᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  · rintro ⟨M, rfl⟩
    exact Matrix.posSemidef_self_mul_conjTranspose M

/-- Equivalence with the paper's explicit formulation of density matrices
(`main.tex:80-82`): Hermitian, of the form `M * Mᴴ`, and trace `1`. -/
theorem isDensityMatrix_iff_hermitian_factor_trace {n : ℕ}
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    IsDensityMatrix ρ ↔ ρᴴ = ρ ∧ (∃ M : Matrix (QubitBasis n) (QubitBasis n) ℂ, ρ = M * Mᴴ) ∧
      ρ.trace = 1 := by
  constructor
  · intro h
    refine ⟨h.posSemidef.isHermitian, (posSemidef_iff_exists_mul_conjTranspose ρ).mp h.posSemidef,
      h.trace_eq_one⟩
  · rintro ⟨_, hfac, htr⟩
    exact ⟨(posSemidef_iff_exists_mul_conjTranspose ρ).mpr hfac, htr⟩

/-! ### Linear maps on qubit matrix algebras and tensor products -/

/-- A `ℂ`-linear map from `2^n × 2^n` matrices to `2^m × 2^m` matrices. -/
public abbrev QubitLinMap (n m : ℕ) : Type :=
  Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ] Matrix (QubitBasis m) (QubitBasis m) ℂ

/-- Matrix decomposition in the standard basis `Matrix.single x y 1`. -/
theorem matrix_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) :
    ρ = ∑ x : ι, ∑ y : ι, ρ x y • Matrix.single x y (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy; simp [hy]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    simp [hx]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- Tensor product of two `ℂ`-linear maps on qubit matrix algebras. -/
def tensorLinMap {n₁ m₁ n₂ m₂ : ℕ} (f : QubitLinMap n₁ m₁) (g : QubitLinMap n₂ m₂) :
    QubitLinMap (n₁ + n₂) (m₁ + m₂) where
  toFun ρ :=
    ∑ x₁ : QubitBasis n₁, ∑ y₁ : QubitBasis n₁,
      ∑ x₂ : QubitBasis n₂, ∑ y₂ : QubitBasis n₂,
        ρ ((splitBasis n₁ n₂).symm (x₁, x₂)) ((splitBasis n₁ n₂).symm (y₁, y₂)) •
          tensorMat (f (Matrix.single x₁ y₁ 1)) (g (Matrix.single x₂ y₂ 1))
  map_add' ρ σ := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, ← Finset.smul_sum]

theorem tensorLinMap_tensorMat {n₁ m₁ n₂ m₂ : ℕ}
    (f : QubitLinMap n₁ m₁) (g : QubitLinMap n₂ m₂)
    (ρ : Matrix (QubitBasis n₁) (QubitBasis n₁) ℂ)
    (σ : Matrix (QubitBasis n₂) (QubitBasis n₂) ℂ) :
    tensorLinMap f g (tensorMat ρ σ) = tensorMat (f ρ) (g σ) := by
  have h1 : f ρ = ∑ x₁, ∑ y₁, ρ x₁ y₁ • f (Matrix.single x₁ y₁ 1) := by
    conv_lhs => rw [matrix_eq_sum_single ρ]
    simp only [map_sum, LinearMap.map_smul]
  have h2 : g σ = ∑ x₂, ∑ y₂, σ x₂ y₂ • g (Matrix.single x₂ y₂ 1) := by
    conv_lhs => rw [matrix_eq_sum_single σ]
    simp only [map_sum, LinearMap.map_smul]
  ext a b
  simp only [tensorLinMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, tensorMat_apply]
  rw [h1, h2]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
  simp only [Equiv.apply_symm_apply]
  ring

theorem tensorLinMap_ext {n₁ m₁ n₂ m₂ : ℕ}
    {F G : QubitLinMap (n₁ + n₂) (m₁ + m₂)}
    (h : ∀ (ρ : Matrix (QubitBasis n₁) (QubitBasis n₁) ℂ)
           (σ : Matrix (QubitBasis n₂) (QubitBasis n₂) ℂ),
           F (tensorMat ρ σ) = G (tensorMat ρ σ)) :
    F = G := by
  ext ρ a b
  have hdecomp : ρ = ∑ x₁ : QubitBasis n₁, ∑ y₁ : QubitBasis n₁,
      ∑ x₂ : QubitBasis n₂, ∑ y₂ : QubitBasis n₂,
        ρ ((splitBasis n₁ n₂).symm (x₁, x₂)) ((splitBasis n₁ n₂).symm (y₁, y₂)) •
          tensorMat (Matrix.single x₁ y₁ (1 : ℂ)) (Matrix.single x₂ y₂ (1 : ℂ)) := by
    ext u v
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorMat_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single (splitBasis n₁ n₂ u).1]
    · rw [Finset.sum_eq_single (splitBasis n₁ n₂ v).1]
      · rw [Finset.sum_eq_single (splitBasis n₁ n₂ u).2]
        · rw [Finset.sum_eq_single (splitBasis n₁ n₂ v).2]
          · simp
          · intro y₂ _ hy₂; simp [hy₂]
          · intro h0; exact (h0 (Finset.mem_univ _)).elim
        · intro x₂ _ hx₂
          apply Finset.sum_eq_zero; intro y₂ _; simp [hx₂]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · intro y₁ _ hy₁
        apply Finset.sum_eq_zero; intro x₂ _
        apply Finset.sum_eq_zero; intro y₂ _; simp [hy₁]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · intro x₁ _ hx₁
      apply Finset.sum_eq_zero; intro y₁ _
      apply Finset.sum_eq_zero; intro x₂ _
      apply Finset.sum_eq_zero; intro y₂ _; simp [hx₁]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  simp only [map_sum, LinearMap.map_smul, h]

theorem tensorLinMap_id (n m : ℕ) :
    tensorLinMap (LinearMap.id : QubitLinMap n n) (LinearMap.id : QubitLinMap m m) =
      LinearMap.id := by
  apply tensorLinMap_ext
  intro ρ σ
  simp [tensorLinMap_tensorMat]

theorem tensorLinMap_comp {n₁ k₁ m₁ n₂ k₂ m₂ : ℕ}
    (f₁ : QubitLinMap k₁ m₁) (f₂ : QubitLinMap n₁ k₁)
    (g₁ : QubitLinMap k₂ m₂) (g₂ : QubitLinMap n₂ k₂) :
    (tensorLinMap f₁ g₁).comp (tensorLinMap f₂ g₂) =
      tensorLinMap (f₁.comp f₂) (g₁.comp g₂) := by
  apply tensorLinMap_ext
  intro ρ σ
  simp [tensorLinMap_tensorMat]

/-- Block-wise formula for `tensorLinMap f id`: applies `f` to each `(a, b)` block. -/
theorem tensorLinMap_id_right_apply {n m k : ℕ} (f : QubitLinMap n m)
    (ρ : Matrix (QubitBasis (n + k)) (QubitBasis (n + k)) ℂ)
    (y₁ y₂ : QubitBasis m) (a b : QubitBasis k) :
    tensorLinMap f (LinearMap.id : QubitLinMap k k) ρ
      ((splitBasis m k).symm (y₁, a)) ((splitBasis m k).symm (y₂, b)) =
      f (Matrix.of fun x₁ x₂ ↦
        ρ ((splitBasis n k).symm (x₁, a)) ((splitBasis n k).symm (x₂, b))) y₁ y₂ := by
  simp only [tensorLinMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorMat_apply_symm, Matrix.single_apply]
  have hinner : ∀ x₁ y₁',
      ∑ x₂ : QubitBasis k, ∑ y₂' : QubitBasis k,
        ρ ((splitBasis n k).symm (x₁, x₂)) ((splitBasis n k).symm (y₁', y₂')) *
          (f (Matrix.single x₁ y₁' 1) y₁ y₂ * (if x₂ = a ∧ y₂' = b then 1 else 0)) =
      ρ ((splitBasis n k).symm (x₁, a)) ((splitBasis n k).symm (y₁', b)) *
        f (Matrix.single x₁ y₁' 1) y₁ y₂ := by
    intro x₁ y₁'
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro y₂' _ hy; simp [hy]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · intro x₂ _ hx
      apply Finset.sum_eq_zero; intro y₂' _; simp [hx]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  simp_rw [hinner]
  let block : Matrix (QubitBasis n) (QubitBasis n) ℂ :=
    Matrix.of fun x₁ x₂ ↦ ρ ((splitBasis n k).symm (x₁, a)) ((splitBasis n k).symm (x₂, b))
  have hb : f block = ∑ x₁, ∑ y₁', block x₁ y₁' • f (Matrix.single x₁ y₁' 1) := by
    conv_lhs => rw [matrix_eq_sum_single block]
    simp only [map_sum, LinearMap.map_smul]
  rw [hb]
  simp [block, Matrix.sum_apply]

/-- Block-wise formula for `tensorLinMap id f`: applies `f` to each `(u, v)` block. -/
theorem tensorLinMap_id_left_apply {a n m : ℕ} (f : QubitLinMap n m)
    (ρ : Matrix (QubitBasis (a + n)) (QubitBasis (a + n)) ℂ)
    (u v : QubitBasis a) (y₁ y₂ : QubitBasis m) :
    tensorLinMap (LinearMap.id : QubitLinMap a a) f ρ
      ((splitBasis a m).symm (u, y₁)) ((splitBasis a m).symm (v, y₂)) =
      f (Matrix.of fun x₁ x₂ ↦
        ρ ((splitBasis a n).symm (u, x₁)) ((splitBasis a n).symm (v, x₂))) y₁ y₂ := by
  simp only [tensorLinMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorMat_apply_symm, Matrix.single_apply]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · let block : Matrix (QubitBasis n) (QubitBasis n) ℂ :=
        Matrix.of fun x₁ x₂ ↦ ρ ((splitBasis a n).symm (u, x₁)) ((splitBasis a n).symm (v, x₂))
      have hb : f block = ∑ x₂, ∑ y₂', block x₂ y₂' • f (Matrix.single x₂ y₂' 1) := by
        conv_lhs => rw [matrix_eq_sum_single block]
        simp only [map_sum, LinearMap.map_smul]
      rw [hb]
      simp [block, Matrix.sum_apply]
    · intro y₁' _ hy
      apply Finset.sum_eq_zero; intro x₂ _
      apply Finset.sum_eq_zero; intro y₂' _; simp [hy]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · intro x₁ _ hx
    apply Finset.sum_eq_zero; intro y₁' _
    apply Finset.sum_eq_zero; intro x₂ _
    apply Finset.sum_eq_zero; intro y₂' _; simp [hx]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-! ### Completely positive and CPTP maps (Definition `def:CP`, `main.tex:86-88`) -/

/-- A linear map between qubit matrix algebras is positive if it maps positive semidefinite
matrices to positive semidefinite matrices. -/
def IsPositiveMap {n m : ℕ} (f : QubitLinMap n m) : Prop :=
  ∀ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ, ρ.PosSemidef → (f ρ).PosSemidef

/-- A linear map `f : M_{2^n}(ℂ) → M_{2^m}(ℂ)` is completely positive (CP) if `f ⊗ id_k` is
positive for every `k : ℕ` (Definition `def:CP`, `main.tex:86-88`). -/
def IsCompletelyPositive {n m : ℕ} (f : QubitLinMap n m) : Prop :=
  ∀ k : ℕ, IsPositiveMap (tensorLinMap f (LinearMap.id : QubitLinMap k k))

/-- A linear map is trace preserving if `tr(f(ρ)) = tr(ρ)` for all `ρ`. -/
def IsTracePreserving {n m : ℕ} (f : QubitLinMap n m) : Prop :=
  ∀ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ, (f ρ).trace = ρ.trace

/-- A linear map is CPTP if it is completely positive and trace preserving. -/
def IsCPTP {n m : ℕ} (f : QubitLinMap n m) : Prop :=
  IsCompletelyPositive f ∧ IsTracePreserving f

theorem isPositiveMap_iff {n m : ℕ} (f : QubitLinMap n m) :
    IsPositiveMap f ↔ ∀ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ,
      ρ.PosSemidef → (f ρ).PosSemidef := by rfl

theorem isCompletelyPositive_iff {n m : ℕ} (f : QubitLinMap n m) :
    IsCompletelyPositive f ↔
      ∀ k : ℕ, IsPositiveMap (tensorLinMap f (LinearMap.id : QubitLinMap k k)) := by rfl

theorem isTracePreserving_iff {n m : ℕ} (f : QubitLinMap n m) :
    IsTracePreserving f ↔
      ∀ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ, (f ρ).trace = ρ.trace := by rfl

theorem isCPTP_iff {n m : ℕ} (f : QubitLinMap n m) :
    IsCPTP f ↔ IsCompletelyPositive f ∧ IsTracePreserving f := by rfl

/-- Reindexing a square matrix along an equivalence preserves positive semidefiniteness. -/
theorem posSemidef_reindex_iff {ι κ : Type*} (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    (Matrix.reindex e e M).PosSemidef ↔ M.PosSemidef := by
  constructor
  · intro h
    simpa [Matrix.reindex_apply] using h.submatrix e
  · intro h
    exact h.submatrix e.symm

/-- Every completely positive map is positive (taking `k = 0`). -/
theorem IsCompletelyPositive.isPositive {n m : ℕ} {f : QubitLinMap n m}
    (hf : IsCompletelyPositive f) : IsPositiveMap f := by
  intro ρ hρ
  let em : QubitBasis m ≃ QubitBasis (m + 0) :=
    (Equiv.prodUnique (QubitBasis m) (QubitBasis 0)).symm.trans (splitBasis m 0).symm
  have h1 : (tensorMat ρ (1 : Matrix (QubitBasis 0) (QubitBasis 0) ℂ)).PosSemidef :=
    tensorMat_posSemidef hρ Matrix.PosSemidef.one
  have h2 := hf 0 _ h1
  rw [tensorLinMap_tensorMat, LinearMap.id_apply] at h2
  have hsub : f ρ =
      (tensorMat (f ρ) (1 : Matrix (QubitBasis 0) (QubitBasis 0) ℂ)).submatrix em em := by
    ext x y
    simp only [em, Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodUnique_symm_apply,
      tensorMat_apply_symm, Matrix.one_apply_eq, mul_one]
  rw [hsub]
  exact h2.submatrix em

/-- A bundled completely positive (CP) map from `n` qubits to `m` qubits. -/
@[ext]
structure CPMap (n m : ℕ) where
  /-- Underlying `ℂ`-linear map on matrix algebras. -/
  toLinearMap : QubitLinMap n m
  /-- Proof of complete positivity. -/
  isCP : IsCompletelyPositive toLinearMap

instance {n m : ℕ} : CoeFun (CPMap n m)
    (fun _ ↦ Matrix (QubitBasis n) (QubitBasis n) ℂ → Matrix (QubitBasis m) (QubitBasis m) ℂ) where
  coe f := f.toLinearMap

/-- Identity CP map on `n` qubits. -/
def CPMap.id (n : ℕ) : CPMap n n where
  toLinearMap := LinearMap.id
  isCP k ρ hρ := by
    rw [tensorLinMap_id]
    exact hρ

@[simp]
theorem CPMap.id_apply (n : ℕ) (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    CPMap.id n ρ = ρ := by rfl

/-- Sequential composition of CP maps. -/
def CPMap.comp {n k m : ℕ} (g : CPMap k m) (f : CPMap n k) : CPMap n m where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  isCP l ρ hρ := by
    have hcomp :
        tensorLinMap (g.toLinearMap.comp f.toLinearMap) (LinearMap.id : QubitLinMap l l) =
        (tensorLinMap g.toLinearMap LinearMap.id).comp
          (tensorLinMap f.toLinearMap LinearMap.id) := by
      rw [tensorLinMap_comp, LinearMap.id_comp]
    rw [hcomp, LinearMap.comp_apply]
    exact g.isCP l _ (f.isCP l ρ hρ)

@[simp]
theorem CPMap.comp_apply {n k m : ℕ} (g : CPMap k m) (f : CPMap n k)
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    (g.comp f) ρ = g (f ρ) := by rfl

theorem CPMap.comp_assoc {a b c d : ℕ} (h : CPMap c d) (g : CPMap b c) (f : CPMap a b) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext ρ x y; rfl

theorem CPMap.id_comp {n m : ℕ} (f : CPMap n m) : (CPMap.id m).comp f = f := by
  ext ρ x y; rfl

theorem CPMap.comp_id {n m : ℕ} (f : CPMap n m) : f.comp (CPMap.id n) = f := by
  ext ρ x y; rfl

/-- Helper equivalence reassociating `(a + b) + c` to `a + (b + c)` on qubit bases. -/
private def assocBasis (a b c : ℕ) : QubitBasis ((a + b) + c) ≃ QubitBasis (a + (b + c)) :=
  ((splitBasis (a + b) c).trans (Equiv.prodCongr (splitBasis a b) (Equiv.refl _))).trans
    ((Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) (splitBasis b c).symm).trans (splitBasis a (b + c)).symm))

/-- Helper equivalence moving the middle block out: `(a + b) + c ≃ b + (a + c)`. -/
private def midFirstBasis (a b c : ℕ) : QubitBasis ((a + b) + c) ≃ QubitBasis (b + (a + c)) where
  toFun x :=
    let p := splitBasis (a + b) c x
    let q := splitBasis a b p.1
    (splitBasis b (a + c)).symm (q.2, (splitBasis a c).symm (q.1, p.2))
  invFun y :=
    let p := splitBasis b (a + c) y
    let q := splitBasis a c p.2
    (splitBasis (a + b) c).symm ((splitBasis a b).symm (q.1, p.1), q.2)
  left_inv x := by simp
  right_inv y := by simp

private theorem tensorLinMap_id_left_isCP {n m a : ℕ} (f : CPMap n m) :
    IsCompletelyPositive (tensorLinMap (LinearMap.id : QubitLinMap a a) f.toLinearMap) := by
  intro k ρ hρ
  let eIn := midFirstBasis a n k
  let eOut := midFirstBasis a m k
  have hEq :
      Matrix.reindex eOut eOut
        (tensorLinMap (tensorLinMap (LinearMap.id : QubitLinMap a a) f.toLinearMap)
          (LinearMap.id : QubitLinMap k k) ρ) =
      tensorLinMap f.toLinearMap (LinearMap.id : QubitLinMap (a + k) (a + k))
        (Matrix.reindex eIn eIn ρ) := by
    ext u v
    have hu : u = (splitBasis m (a + k)).symm ((splitBasis m (a + k) u).1,
        (splitBasis m (a + k) u).2) := by simp
    have hv : v = (splitBasis m (a + k)).symm ((splitBasis m (a + k) v).1,
        (splitBasis m (a + k) v).2) := by simp
    conv_lhs => rw [hu, hv]
    conv_rhs => rw [hu, hv]
    rw [tensorLinMap_id_right_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eOut, midFirstBasis,
      Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
    rw [tensorLinMap_id_right_apply, tensorLinMap_id_left_apply]
    have hmat :
        (Matrix.of fun x₁ x₂ ↦
          (Matrix.of fun y₁ y₂ ↦
            ρ ((splitBasis (a + n) k).symm (y₁, (splitBasis a k (splitBasis m (a + k) u).2).2))
              ((splitBasis (a + n) k).symm (y₂, (splitBasis a k (splitBasis m (a + k) v).2).2)))
            ((splitBasis a n).symm ((splitBasis a k (splitBasis m (a + k) u).2).1, x₁))
            ((splitBasis a n).symm ((splitBasis a k (splitBasis m (a + k) v).2).1, x₂))) =
        Matrix.of fun x₁ x₂ ↦
          ρ (eIn.symm ((splitBasis n (a + k)).symm (x₁, (splitBasis m (a + k) u).2)))
            (eIn.symm ((splitBasis n (a + k)).symm (x₂, (splitBasis m (a + k) v).2))) := by
      ext x₁ x₂
      simp [eIn, midFirstBasis]
    rw [hmat]
  rw [← posSemidef_reindex_iff eOut, hEq]
  exact f.isCP (a + k) _ ((posSemidef_reindex_iff eIn ρ).mpr hρ)

private theorem tensorLinMap_id_right_isCP {n m b : ℕ} (f : CPMap n m) :
    IsCompletelyPositive (tensorLinMap f.toLinearMap (LinearMap.id : QubitLinMap b b)) := by
  intro k ρ hρ
  let eIn := assocBasis n b k
  let eOut := assocBasis m b k
  have hEq :
      Matrix.reindex eOut eOut
        (tensorLinMap (tensorLinMap f.toLinearMap (LinearMap.id : QubitLinMap b b))
          (LinearMap.id : QubitLinMap k k) ρ) =
      tensorLinMap f.toLinearMap (LinearMap.id : QubitLinMap (b + k) (b + k))
        (Matrix.reindex eIn eIn ρ) := by
    ext u v
    have hu : u = (splitBasis m (b + k)).symm ((splitBasis m (b + k) u).1,
        (splitBasis m (b + k) u).2) := by simp
    have hv : v = (splitBasis m (b + k)).symm ((splitBasis m (b + k) v).1,
        (splitBasis m (b + k) v).2) := by simp
    conv_lhs => rw [hu, hv]
    conv_rhs => rw [hu, hv]
    rw [tensorLinMap_id_right_apply]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eOut, assocBasis,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
      Prod.map_apply, Equiv.prodAssoc_symm_apply]
    rw [tensorLinMap_id_right_apply, tensorLinMap_id_right_apply]
    have hmat :
        (Matrix.of fun x₁ x₂ ↦
          (Matrix.of fun y₁ y₂ ↦
            ρ ((splitBasis (n + b) k).symm (y₁, (splitBasis b k (splitBasis m (b + k) u).2).2))
              ((splitBasis (n + b) k).symm (y₂, (splitBasis b k (splitBasis m (b + k) v).2).2)))
            ((splitBasis n b).symm (x₁, (splitBasis b k (splitBasis m (b + k) u).2).1))
            ((splitBasis n b).symm (x₂, (splitBasis b k (splitBasis m (b + k) v).2).1))) =
        Matrix.of fun x₁ x₂ ↦
          ρ (eIn.symm ((splitBasis n (b + k)).symm (x₁, (splitBasis m (b + k) u).2)))
            (eIn.symm ((splitBasis n (b + k)).symm (x₂, (splitBasis m (b + k) v).2))) := by
      ext x₁ x₂
      simp [eIn, assocBasis]
    rw [hmat]
  rw [← posSemidef_reindex_iff eOut, hEq]
  exact f.isCP (b + k) _ ((posSemidef_reindex_iff eIn ρ).mpr hρ)

/-- Parallel (tensor) composition of CP maps. -/
def CPMap.tensor {n₁ m₁ n₂ m₂ : ℕ} (f : CPMap n₁ m₁) (g : CPMap n₂ m₂) :
    CPMap (n₁ + n₂) (m₁ + m₂) where
  toLinearMap := tensorLinMap f.toLinearMap g.toLinearMap
  isCP := by
    have hfac : tensorLinMap f.toLinearMap g.toLinearMap =
        (tensorLinMap f.toLinearMap (LinearMap.id : QubitLinMap m₂ m₂)).comp
          (tensorLinMap (LinearMap.id : QubitLinMap n₁ n₁) g.toLinearMap) := by
      rw [tensorLinMap_comp, LinearMap.comp_id, LinearMap.id_comp]
    let f' : CPMap (n₁ + m₂) (m₁ + m₂) := ⟨_, tensorLinMap_id_right_isCP f⟩
    let g' : CPMap (n₁ + n₂) (n₁ + m₂) := ⟨_, tensorLinMap_id_left_isCP g⟩
    rw [hfac]
    exact (f'.comp g').isCP

theorem CPMap.tensor_toLinearMap {n₁ m₁ n₂ m₂ : ℕ} (f : CPMap n₁ m₁) (g : CPMap n₂ m₂) :
    (f.tensor g).toLinearMap = tensorLinMap f.toLinearMap g.toLinearMap := by rfl

theorem CPMap.tensor_tensorMat {n₁ m₁ n₂ m₂ : ℕ} (f : CPMap n₁ m₁) (g : CPMap n₂ m₂)
    (ρ : Matrix (QubitBasis n₁) (QubitBasis n₁) ℂ)
    (σ : Matrix (QubitBasis n₂) (QubitBasis n₂) ℂ) :
    f.tensor g (tensorMat ρ σ) = tensorMat (f ρ) (g σ) :=
  tensorLinMap_tensorMat f.toLinearMap g.toLinearMap ρ σ

theorem CPMap.tensor_comp {n₁ k₁ m₁ n₂ k₂ m₂ : ℕ}
    (f₁ : CPMap k₁ m₁) (f₂ : CPMap n₁ k₁) (g₁ : CPMap k₂ m₂) (g₂ : CPMap n₂ k₂) :
    (f₁.tensor g₁).comp (f₂.tensor g₂) = (f₁.comp f₂).tensor (g₁.comp g₂) := by
  apply CPMap.ext
  exact tensorLinMap_comp f₁.toLinearMap f₂.toLinearMap g₁.toLinearMap g₂.toLinearMap

theorem CPMap.tensor_id (n m : ℕ) :
    (CPMap.id n).tensor (CPMap.id m) = CPMap.id (n + m) := by
  apply CPMap.ext
  exact tensorLinMap_id n m

/-- Nonnegative real scalar multiplication of a CP map. -/
def CPMap.smulNNReal {n m : ℕ} (c : ℝ≥0) (f : CPMap n m) : CPMap n m where
  toLinearMap := ((c : ℝ) : ℂ) • f.toLinearMap
  isCP k ρ hρ := by
    have hsm : tensorLinMap (((c : ℝ) : ℂ) • f.toLinearMap) (LinearMap.id : QubitLinMap k k) =
        ((c : ℝ) : ℂ) • tensorLinMap f.toLinearMap (LinearMap.id : QubitLinMap k k) := by
      apply tensorLinMap_ext
      intro ρ₁ ρ₂
      rw [tensorLinMap_tensorMat, LinearMap.smul_apply, LinearMap.smul_apply,
        tensorLinMap_tensorMat]
      ext u v
      simp [tensorMat_apply, mul_assoc]
    rw [hsm, LinearMap.smul_apply]
    have hc : (0 : ℂ) ≤ ((c : ℝ) : ℂ) := by
      rw [Complex.le_def]
      exact ⟨c.coe_nonneg, rfl⟩
    exact (f.isCP k ρ hρ).smul hc

theorem CPMap.smulNNReal_toLinearMap {n m : ℕ} (c : ℝ≥0) (f : CPMap n m) :
    (CPMap.smulNNReal c f).toLinearMap = ((c : ℝ) : ℂ) • f.toLinearMap := by rfl

@[simp]
theorem CPMap.smulNNReal_apply {n m : ℕ} (c : ℝ≥0) (f : CPMap n m)
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    f.smulNNReal c ρ = ((c : ℝ) : ℂ) • f ρ := by rfl

/-- Addition of CP maps. -/
def CPMap.add {n m : ℕ} (f g : CPMap n m) : CPMap n m where
  toLinearMap := f.toLinearMap + g.toLinearMap
  isCP k ρ hρ := by
    have hadd : tensorLinMap (f.toLinearMap + g.toLinearMap) (LinearMap.id : QubitLinMap k k) =
        tensorLinMap f.toLinearMap (LinearMap.id : QubitLinMap k k) +
        tensorLinMap g.toLinearMap (LinearMap.id : QubitLinMap k k) := by
      apply tensorLinMap_ext
      intro ρ₁ ρ₂
      rw [tensorLinMap_tensorMat, LinearMap.add_apply, LinearMap.add_apply,
        tensorLinMap_tensorMat, tensorLinMap_tensorMat]
      ext u v
      simp [tensorMat_apply, add_mul]
    rw [hadd, LinearMap.add_apply]
    exact (f.isCP k ρ hρ).add (g.isCP k ρ hρ)

@[simp]
theorem CPMap.add_apply {n m : ℕ} (f g : CPMap n m)
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    (f.add g) ρ = f ρ + g ρ := by rfl

/-! ### Pure maps (Definition `Pure map`, `main.tex:92-96`) -/

/-- The pure CP map `ρ ↦ A ρ Aᴴ` associated with a matrix `A ∈ M_{2^m × 2^n}(ℂ)`
(built on `Cslib.Quantum.densityConj`, `main.tex:92-94`). -/
noncomputable def pureMap {n m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis n) ℂ) : CPMap n m where
  toLinearMap := Cslib.Quantum.densityConj A
  isCP k ρ hρ := by
    have hconj : tensorLinMap (Cslib.Quantum.densityConj A) (LinearMap.id : QubitLinMap k k) =
        Cslib.Quantum.densityConj (tensorMat A (1 : Matrix (QubitBasis k) (QubitBasis k) ℂ)) := by
      apply tensorLinMap_ext
      intro ρ₁ ρ₂
      rw [tensorLinMap_tensorMat, LinearMap.id_apply, Cslib.Quantum.densityConj_apply,
        Cslib.Quantum.densityConj_apply, tensorMat_conjTranspose, tensorMat_mul, tensorMat_mul]
      simp
    rw [hconj, Cslib.Quantum.densityConj_apply]
    exact hρ.mul_mul_conjTranspose_same _

@[simp]
theorem pureMap_apply {n m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis n) ℂ)
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    pureMap A ρ = A * ρ * Aᴴ :=
  Cslib.Quantum.densityConj_apply A ρ

theorem pureMap_one (n : ℕ) :
    pureMap (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) = CPMap.id n := by
  ext ρ x y
  simp

theorem pureMap_mul {n k m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis k) ℂ)
    (B : Matrix (QubitBasis k) (QubitBasis n) ℂ) :
    pureMap (A * B) = (pureMap A).comp (pureMap B) := by
  ext ρ x y
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem pureMap_tensor {n₁ m₁ n₂ m₂ : ℕ}
    (A : Matrix (QubitBasis m₁) (QubitBasis n₁) ℂ)
    (B : Matrix (QubitBasis m₂) (QubitBasis n₂) ℂ) :
    pureMap (tensorMat A B) = (pureMap A).tensor (pureMap B) := by
  apply CPMap.ext
  apply tensorLinMap_ext
  intro ρ σ
  change pureMap (tensorMat A B) (tensorMat ρ σ) =
    tensorLinMap (pureMap A).toLinearMap (pureMap B).toLinearMap (tensorMat ρ σ)
  rw [tensorLinMap_tensorMat, pureMap_apply,
    pureMap_apply, pureMap_apply, tensorMat_conjTranspose, tensorMat_mul, tensorMat_mul]

/-- A pure map `pureMap A` is CPTP iff `A` is an isometry (`Aᴴ * A = 1`, `main.tex:93`). -/
theorem pureMap_isCPTP_iff_isometry {n m : ℕ} (A : Matrix (QubitBasis m) (QubitBasis n) ℂ) :
    IsCPTP (pureMap A).toLinearMap ↔ Aᴴ * A = 1 := by
  constructor
  · intro ⟨_, htr⟩
    ext x y
    have h := htr (Matrix.single y x (1 : ℂ))
    simp only [pureMap_apply] at h
    rw [Matrix.trace_mul_cycle] at h
    have hL : (Aᴴ * A * Matrix.single y x 1).trace = (Aᴴ * A) x y := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · intro i _ hi
        apply Finset.sum_eq_zero
        intro j _; simp [Ne.symm hi]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    have hR : (Matrix.single y x (1 : ℂ)).trace =
        (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) x y := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single x]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      · simp only [hxy, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro i _
        by_cases hiy : y = i
        · have hix : x ≠ i := fun h ↦ hxy (h.trans hiy.symm)
          simp [hix]
        · simp [hiy]
    rw [← hL, ← hR]
    exact h
  · intro hA
    refine ⟨(pureMap A).isCP, fun ρ ↦ ?_⟩
    simp only [pureMap_apply]
    rw [Matrix.trace_mul_cycle, hA, Matrix.one_mul]

/-- Helper: `(A * single j l 1 * Aᴴ) i k = A i j * star (A k l)`. -/
private theorem mul_single_mul_conjTranspose_apply {m n : ℕ}
    (A : Matrix (QubitBasis m) (QubitBasis n) ℂ)
    (i k : QubitBasis m) (j l : QubitBasis n) :
    (A * Matrix.single j l (1 : ℂ) * Aᴴ) i k = A i j * star (A k l) := by
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · intro y _ hy
    rw [Finset.sum_eq_zero]
    · simp
    · intro x _; simp [Ne.symm hy]
  · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- Two matrices induce the same pure map iff they agree up to a unit-modulus global phase
(`main.tex:96`). -/
theorem pureMap_eq_iff {n m : ℕ} (A B : Matrix (QubitBasis m) (QubitBasis n) ℂ) :
    pureMap A = pureMap B ↔ ∃ w : ℂ, ‖w‖ = 1 ∧ A = w • B := by
  constructor
  · intro h
    have hentry : ∀ i j k l, A i j * star (A k l) = B i j * star (B k l) := by
      intro i j k l
      have hij := congr_arg (fun f : CPMap n m ↦ f (Matrix.single j l 1) i k) h
      simpa only [pureMap_apply, mul_single_mul_conjTranspose_apply] using hij
    by_cases hB : B = 0
    · subst hB
      have hA : A = 0 := by
        ext i j
        have hsq : A i j * star (A i j) = 0 := by
          simpa using hentry i j i j
        have hre : ‖A i j‖ ^ 2 = 0 := by
          have := congr_arg Complex.re hsq
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re, Complex.zero_re] at this
          exact this
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hre)
      exact ⟨1, by simp, by simp [hA]⟩
    · have hex : ∃ i₀ j₀, B i₀ j₀ ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hB (Matrix.ext h0)
      rcases hex with ⟨i₀, j₀, hB0⟩
      let w : ℂ := A i₀ j₀ / B i₀ j₀
      have hw_norm : ‖w‖ = 1 := by
        have h00 := hentry i₀ j₀ i₀ j₀
        have hnorm_eq : ‖A i₀ j₀‖ = ‖B i₀ j₀‖ := by
          have hA_sq : (A i₀ j₀ * star (A i₀ j₀)).re = ‖A i₀ j₀‖ ^ 2 := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          have hB_sq : (B i₀ j₀ * star (B i₀ j₀)).re = ‖B i₀ j₀‖ ^ 2 := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          have hsq : ‖A i₀ j₀‖ ^ 2 = ‖B i₀ j₀‖ ^ 2 := by
            rw [← hA_sq, ← hB_sq, h00]
          nlinarith [norm_nonneg (A i₀ j₀), norm_nonneg (B i₀ j₀)]
        rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hB0)]
      have hw_star : star (A i₀ j₀) = star w * star (B i₀ j₀) := by
        simp only [w, star_div₀]
        rw [div_mul_cancel₀ _ (star_ne_zero.mpr hB0)]
      have hww : w * star w = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm]
        simp
      refine ⟨w, hw_norm, ?_⟩
      ext i j
      have h1 := hentry i j i₀ j₀
      have h2 : A i j * (star w * star (B i₀ j₀)) = B i j * star (B i₀ j₀) := by
        rwa [← hw_star]
      have h3 : A i j * star w = B i j := by
        apply mul_right_cancel₀ (star_ne_zero.mpr hB0)
        simpa [mul_assoc] using h2
      calc A i j = A i j * (star w * w) := by rw [mul_comm (star w), hww, mul_one]
        _ = (A i j * star w) * w := by rw [mul_assoc]
        _ = B i j * w := by rw [h3]
        _ = w * B i j := mul_comm _ _
  · rintro ⟨w, hw, rfl⟩
    have hww : w * star w = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
      simp
    ext ρ i j
    simp only [pureMap_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul,
      Matrix.smul_apply, smul_eq_mul]
    calc star w * (w * (B * ρ * Bᴴ) i j) = (w * star w) * (B * ρ * Bᴴ) i j := by ring
      _ = (B * ρ * Bᴴ) i j := by rw [hww, one_mul]

/-! ### Discard map and partial trace (Definition `Discard map`, `main.tex:98-102`) -/

/-- Underlying linear map of the discard map `ρ ↦ tr(ρ)` (`1 × 1` matrix). -/
private def discardLinMap (n : ℕ) : QubitLinMap n 0 where
  toFun ρ _ _ := ρ.trace
  map_add' ρ σ := by ext _ _; exact Matrix.trace_add ρ σ
  map_smul' c ρ := by ext _ _; exact Matrix.trace_smul c ρ

/-- The discard map `d_n : n → 0` taking a density matrix to its trace (`main.tex:98-100`). -/
def discardMap (n : ℕ) : CPMap n 0 where
  toLinearMap := discardLinMap n
  isCP k ρ hρ := by
    let e0 : QubitBasis k ≃ QubitBasis (0 + k) :=
      (Equiv.uniqueProd (QubitBasis k) (QubitBasis 0)).symm.trans (splitBasis 0 k).symm
    have hEq :
        tensorLinMap (discardLinMap n) (LinearMap.id : QubitLinMap k k) ρ =
        Matrix.reindex e0 e0
          (Cslib.Quantum.partialTraceLeft
            (Matrix.reindex (splitBasis n k) (splitBasis n k) ρ)) := by
      ext a b
      have ha : a = (splitBasis 0 k).symm (Fin.elim0, (splitBasis 0 k a).2) := by
        apply (splitBasis 0 k).injective
        ext i
        · exact Fin.elim0 i
        · simp
      have hb : b = (splitBasis 0 k).symm (Fin.elim0, (splitBasis 0 k b).2) := by
        apply (splitBasis 0 k).injective
        ext i
        · exact Fin.elim0 i
        · simp
      rw [ha, hb]
      rw [tensorLinMap_id_right_apply]
      simp only [discardLinMap, LinearMap.coe_mk, Matrix.trace, Matrix.diag_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Cslib.Quantum.partialTraceLeft_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [e0]
    rw [hEq, posSemidef_reindex_iff]
    exact Cslib.Quantum.posSemidef_partialTraceLeft ((posSemidef_reindex_iff _ _).mpr hρ)

@[simp]
theorem discardMap_apply (n : ℕ) (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (a b : QubitBasis 0) :
    discardMap n ρ a b = ρ.trace := by rfl

theorem discardMap_isCPTP (n : ℕ) : IsCPTP (discardMap n).toLinearMap := by
  refine ⟨(discardMap n).isCP, fun ρ ↦ ?_⟩
  simp [Matrix.trace]

/-- Partial trace formula for `(discardMap k).tensor (CPMap.id m)` in terms of
`Cslib.Quantum.partialTraceLeft`. -/
theorem discardMap_tensor_id_apply (k m : ℕ)
    (ρ : Matrix (QubitBasis (k + m)) (QubitBasis (k + m)) ℂ)
    (y₁ y₂ : QubitBasis m) :
    ((discardMap k).tensor (CPMap.id m) ρ)
      ((splitBasis 0 m).symm (Fin.elim0, y₁))
      ((splitBasis 0 m).symm (Fin.elim0, y₂)) =
    Cslib.Quantum.partialTraceLeft (Matrix.reindex (splitBasis k m) (splitBasis k m) ρ) y₁ y₂ := by
  change tensorLinMap (discardMap k).toLinearMap (LinearMap.id : QubitLinMap m m) ρ _ _ = _
  rw [tensorLinMap_id_right_apply, discardMap_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
    Cslib.Quantum.partialTraceLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Canonical identification `0 + m = m` on CP maps: `discardMap k ⊗ id_m` with codomain `m`. -/
noncomputable def partialTraceCP (k m : ℕ) : CPMap (k + m) m where
  toLinearMap :=
    (Cslib.Quantum.partialTraceLeftLinearMap (QubitBasis k) (QubitBasis m)).comp
      (Matrix.reindexLinearEquiv ℂ ℂ (splitBasis k m) (splitBasis k m)).toLinearMap
  isCP l ρ hρ := by
    let e0 : QubitBasis m ≃ QubitBasis (0 + m) :=
      (Equiv.uniqueProd (QubitBasis m) (QubitBasis 0)).symm.trans (splitBasis 0 m).symm
    let eOut : QubitBasis (m + l) ≃ QubitBasis ((0 + m) + l) :=
      ((splitBasis m l).trans (Equiv.prodCongr e0 (Equiv.refl _))).trans (splitBasis (0 + m) l).symm
    have hEq :
        Matrix.reindex eOut eOut
          (tensorLinMap
            ((Cslib.Quantum.partialTraceLeftLinearMap (QubitBasis k) (QubitBasis m)).comp
              (Matrix.reindexLinearEquiv ℂ ℂ (splitBasis k m) (splitBasis k m)).toLinearMap)
            (LinearMap.id : QubitLinMap l l) ρ) =
        tensorLinMap ((discardMap k).tensor (CPMap.id m)).toLinearMap
          (LinearMap.id : QubitLinMap l l) ρ := by
      ext u v
      have hu : u = (splitBasis (0 + m) l).symm
          ((splitBasis 0 m).symm (Fin.elim0, (splitBasis 0 m (splitBasis (0 + m) l u).1).2),
           (splitBasis (0 + m) l u).2) := by
        apply (splitBasis (0 + m) l).injective
        ext i
        · have h1 : (splitBasis (0 + m) l u).1 =
              (splitBasis 0 m).symm (Fin.elim0, (splitBasis 0 m (splitBasis (0 + m) l u).1).2) := by
            apply (splitBasis 0 m).injective
            ext j
            · exact Fin.elim0 j
            · simp
          simpa using congr_fun h1 i
        · simp
      have hv : v = (splitBasis (0 + m) l).symm
          ((splitBasis 0 m).symm (Fin.elim0, (splitBasis 0 m (splitBasis (0 + m) l v).1).2),
           (splitBasis (0 + m) l v).2) := by
        apply (splitBasis (0 + m) l).injective
        ext i
        · have h1 : (splitBasis (0 + m) l v).1 =
              (splitBasis 0 m).symm (Fin.elim0, (splitBasis 0 m (splitBasis (0 + m) l v).1).2) := by
            apply (splitBasis 0 m).injective
            ext j
            · exact Fin.elim0 j
            · simp
          simpa using congr_fun h1 i
        · simp
      conv_lhs => rw [hu, hv]
      conv_rhs => rw [hu, hv]
      rw [tensorLinMap_id_right_apply]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eOut, e0, Equiv.symm_trans_apply,
        Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
        Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, Equiv.uniqueProd_apply]
      rw [tensorLinMap_id_right_apply]
      change (Cslib.Quantum.partialTraceLeftLinearMap (QubitBasis k) (QubitBasis m)
          (Matrix.reindex (splitBasis k m) (splitBasis k m) _)) _ _ =
        ((discardMap k).tensor (CPMap.id m) _) _ _
      rw [discardMap_tensor_id_apply, Cslib.Quantum.partialTraceLeftLinearMap_apply]
    rw [← posSemidef_reindex_iff eOut, hEq]
    exact ((discardMap k).tensor (CPMap.id m)).isCP l ρ hρ

@[simp]
theorem partialTraceCP_apply (k m : ℕ)
    (ρ : Matrix (QubitBasis (k + m)) (QubitBasis (k + m)) ℂ) (y₁ y₂ : QubitBasis m) :
    partialTraceCP k m ρ y₁ y₂ =
      ∑ a : QubitBasis k,
        ρ ((splitBasis k m).symm (a, y₁)) ((splitBasis k m).symm (a, y₂)) := by
  simp [partialTraceCP, Matrix.coe_reindexLinearEquiv,
    Cslib.Quantum.partialTraceLeftLinearMap_apply, Cslib.Quantum.partialTraceLeft_apply]

end Papers.arxiv_2508_04296

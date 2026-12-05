module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Labriet, Lucia Morey, Luc Vinet,
   "Algebraic interpretation of discrete families of matrix valued orthogonal polynomials",
   arXiv:2510.25948 (v2), https://arxiv.org/abs/2510.25948. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.RingTheory.Morita.Matrix

import Mathlib.Analysis.Matrix.Order

/-!
# Hermitian $M_n(\mathbb{C})$-Modules and Unitary Morita Equivalence

Formalization of Section 2.1 (*Morita equivalence*) and the Section 3 representation-transfer
diagram (`lines 368–370`) of Labriet–Morey–Vinet, *Algebraic interpretation of discrete families
of matrix valued orthogonal polynomials* (`arXiv:2510.25948v2`):

1. Matrix-valued inner products `MatrixInner` and Hermitian $M_n(\mathbb{C})$-modules
   `IsHermitianMatrixModule` satisfying left $M_n(\mathbb{C})$-linearity, conjugate-transpose
   symmetry, positive semidefiniteness, and nondegeneracy, together with right-$A^*$ linearity.
2. Extension of the Morita functors $G(V) = V^n$ (`Fin n → V` under `Matrix.Module.matrixModule`)
   and $F(M) = e_{00} M$ (`MatrixModCat.toModuleCatObj ℂ M 0`) to Hermitian inner products:
   `instMatrixInnerFun` / `instIsHermitianMatrixModuleFun` for $G(\langle \cdot, \cdot \rangle)$,
   and `cornerInnerCore` / `inducedInnerCore` for $F((\cdot, \cdot))$, together with the exact
   round-trip identities `G ∘ F = id` and `F ∘ G = id`.
3. Matrix-module adjoints `IsMatAdjoint`, self-adjointness `IsMatSelfAdjoint`, and unitarity
   `IsMatUnitary`, uniqueness and Morita existence of adjoints, and preservation of adjoints,
   self-adjointness, and unitarity under $G$ (`LinearMap.mapMatrixModule`) and $F$
   (`MatrixModCat.fromMatrixLinear`, `cornerOp`, and `matInner_single_zero`).
4. Functoriality of $G$ (`LinearMap.mapMatrixModule (Fin n)`) and $F$ (`cornerOp n`) for
   composition, Lie brackets, and $q$-deformed brackets, giving the commutative diagram
   `τ = G ∘ ρ` and `F ∘ τ = ρ` (`moritaRep_diagram`, `moritaRep_unitary_diagram`).
-/

@[expose] public section

namespace Papers.arxiv_2510_25948

open CategoryTheory Matrix ComplexOrder
open scoped ComplexConjugate InnerProductSpace Matrix.Module

/-! ### 1. Hermitian $M_n(\mathbb{C})$-Modules -/

section HermitianDefs

/-- Matrix-valued pairing `matInner m₁ m₂ : Matrix (Fin n) (Fin n) ℂ` on a module `M`. -/
class MatrixInner (n : ℕ) (M : Type*) where
  /-- The $n \times n$ matrix-valued inner product `(m₁, m₂)`. -/
  matInner : M → M → Matrix (Fin n) (Fin n) ℂ

/-- A Hermitian $M_n(\mathbb{C})$-module is a left $M_n(\mathbb{C})$-module equipped with a
nondegenerate positive-semidefinite matrix-valued inner product $M_n(\mathbb{C})$-linear in its
first argument and Hermitian symmetric. -/
class IsHermitianMatrixModule (n : ℕ) (M : Type*) [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] : Prop where
  /-- Left additivity: `(m₁ + m₂, m₃) = (m₁, m₃) + (m₂, m₃)`. -/
  add_matInner (m₁ m₂ m₃ : M) :
    MatrixInner.matInner (n := n) (m₁ + m₂) m₃ =
      MatrixInner.matInner (n := n) m₁ m₃ + MatrixInner.matInner (n := n) m₂ m₃
  /-- Left $M_n(\mathbb{C})$-linearity: `(A • m₁, m₂) = A * (m₁, m₂)`. -/
  smul_matInner (A : Matrix (Fin n) (Fin n) ℂ) (m₁ m₂ : M) :
    MatrixInner.matInner (n := n) (A • m₁) m₂ = A * MatrixInner.matInner (n := n) m₁ m₂
  /-- Hermitian symmetry: `(m₁, m₂) = (m₂, m₁)ᴴ`. -/
  matInner_conjTranspose (m₁ m₂ : M) :
    MatrixInner.matInner (n := n) m₁ m₂ = (MatrixInner.matInner (n := n) m₂ m₁)ᴴ
  /-- Positive semidefiniteness: `(m, m) ≥ 0`. -/
  matInner_self_posSemidef (m : M) : (MatrixInner.matInner (n := n) m m).PosSemidef
  /-- Nondegeneracy: `(m, m) = 0 → m = 0`. -/
  eq_zero_of_matInner_self_eq_zero {m : M} : MatrixInner.matInner (n := n) m m = 0 → m = 0

export MatrixInner (matInner)

section BasicProperties

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module (Matrix (Fin n) (Fin n) ℂ) M]
  [MatrixInner n M] [IsHermitianMatrixModule n M]

/-- Left additivity of `matInner`. -/
@[simp]
theorem add_matInner (m₁ m₂ m₃ : M) :
    matInner (n := n) (m₁ + m₂) m₃ = matInner (n := n) m₁ m₃ + matInner (n := n) m₂ m₃ :=
  IsHermitianMatrixModule.add_matInner m₁ m₂ m₃

/-- Left $M_n(\mathbb{C})$-linearity of `matInner`. -/
@[simp]
theorem smul_matInner (A : Matrix (Fin n) (Fin n) ℂ) (m₁ m₂ : M) :
    matInner (n := n) (A • m₁) m₂ = A * matInner (n := n) m₁ m₂ :=
  IsHermitianMatrixModule.smul_matInner A m₁ m₂

/-- Hermitian symmetry of `matInner`. -/
theorem matInner_conjTranspose (m₁ m₂ : M) :
    matInner (n := n) m₁ m₂ = (matInner (n := n) m₂ m₁)ᴴ :=
  IsHermitianMatrixModule.matInner_conjTranspose m₁ m₂

/-- Positive semidefiniteness of `(m, m)`. -/
theorem matInner_self_posSemidef (m : M) : (matInner (n := n) m m).PosSemidef :=
  IsHermitianMatrixModule.matInner_self_posSemidef m

/-- Nondegeneracy of `matInner`: `(m, m) = 0 → m = 0`. -/
theorem eq_zero_of_matInner_self_eq_zero {m : M} (hm : matInner (n := n) m m = 0) : m = 0 :=
  IsHermitianMatrixModule.eq_zero_of_matInner_self_eq_zero hm

/-- `(m, m) = 0 ↔ m = 0`. -/
@[simp]
theorem matInner_self_eq_zero_iff {m : M} : matInner (n := n) m m = 0 ↔ m = 0 := by
  constructor
  · exact eq_zero_of_matInner_self_eq_zero
  · rintro rfl
    simpa using smul_matInner (0 : Matrix (Fin n) (Fin n) ℂ) (0 : M) 0

/-- Right additivity of `matInner`. -/
@[simp]
theorem matInner_add_right (m₁ m₂ m₃ : M) :
    matInner (n := n) m₁ (m₂ + m₃) = matInner (n := n) m₁ m₂ + matInner (n := n) m₁ m₃ := by
  calc
    matInner (n := n) m₁ (m₂ + m₃) = (matInner (n := n) (m₂ + m₃) m₁)ᴴ :=
      matInner_conjTranspose _ _
    _ = (matInner (n := n) m₂ m₁ + matInner (n := n) m₃ m₁)ᴴ := by rw [add_matInner]
    _ = (matInner (n := n) m₂ m₁)ᴴ + (matInner (n := n) m₃ m₁)ᴴ := conjTranspose_add _ _
    _ = matInner (n := n) m₁ m₂ + matInner (n := n) m₁ m₃ := by
      rw [← matInner_conjTranspose, ← matInner_conjTranspose]

/-- Right $M_n(\mathbb{C})$-linearity: `(m₁, A • m₂) = (m₁, m₂) * Aᴴ`. -/
@[simp]
theorem matInner_smul_right (m₁ : M) (A : Matrix (Fin n) (Fin n) ℂ) (m₂ : M) :
    matInner (n := n) m₁ (A • m₂) = matInner (n := n) m₁ m₂ * Aᴴ := by
  calc
    matInner (n := n) m₁ (A • m₂) = (matInner (n := n) (A • m₂) m₁)ᴴ :=
      matInner_conjTranspose _ _
    _ = (A * matInner (n := n) m₂ m₁)ᴴ := by rw [smul_matInner]
    _ = (matInner (n := n) m₂ m₁)ᴴ * Aᴴ := conjTranspose_mul _ _
    _ = matInner (n := n) m₁ m₂ * Aᴴ := by rw [← matInner_conjTranspose]

@[simp]
theorem matInner_zero_left (m : M) : matInner (n := n) 0 m = 0 := by
  simpa using smul_matInner (0 : Matrix (Fin n) (Fin n) ℂ) (0 : M) m

@[simp]
theorem matInner_zero_right (m : M) : matInner (n := n) m 0 = 0 := by
  simpa using matInner_smul_right m (0 : Matrix (Fin n) (Fin n) ℂ) 0

@[simp]
theorem matInner_neg_left (m₁ m₂ : M) :
    matInner (n := n) (-m₁) m₂ = -matInner (n := n) m₁ m₂ := by
  have h : (-1 : Matrix (Fin n) (Fin n) ℂ) • m₁ = -m₁ := by simp
  rw [← h, smul_matInner]
  simp

@[simp]
theorem matInner_neg_right (m₁ m₂ : M) :
    matInner (n := n) m₁ (-m₂) = -matInner (n := n) m₁ m₂ := by
  have h : (-1 : Matrix (Fin n) (Fin n) ℂ) • m₂ = -m₂ := by simp
  rw [← h, matInner_smul_right]
  simp

@[simp]
theorem matInner_sub_left (m₁ m₂ m₃ : M) :
    matInner (n := n) (m₁ - m₂) m₃ = matInner (n := n) m₁ m₃ - matInner (n := n) m₂ m₃ := by
  rw [sub_eq_add_neg, add_matInner, matInner_neg_left, ← sub_eq_add_neg]

@[simp]
theorem matInner_sub_right (m₁ m₂ m₃ : M) :
    matInner (n := n) m₁ (m₂ - m₃) = matInner (n := n) m₁ m₂ - matInner (n := n) m₁ m₃ := by
  rw [sub_eq_add_neg, matInner_add_right, matInner_neg_right, ← sub_eq_add_neg]

/-- Left finite-sum additivity of `matInner`. -/
theorem matInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → M) (m : M) :
    matInner (n := n) (∑ i ∈ s, f i) m = ∑ i ∈ s, matInner (n := n) (f i) m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

/-- Right finite-sum additivity of `matInner`. -/
theorem matInner_sum_right {ι : Type*} (s : Finset ι) (m : M) (f : ι → M) :
    matInner (n := n) m (∑ i ∈ s, f i) = ∑ i ∈ s, matInner (n := n) m (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

end BasicProperties

end HermitianDefs

/-! ### 2. Unitary Morita Equivalence: $G(V) = V^n$ and $F(M) = e_{00} M$ -/

section MoritaExtension

/-- Matrix-valued inner product on $G(V) = \mathrm{Fin}\, n \to V$ induced by a complex inner
product space `V`: `((v₁, …, vₙ), (w₁, …, wₙ))_G = (⟪w_j, v_i⟫_ℂ)_{i,j}`, matching left
$M_n(\mathbb{C})$-linearity `(A • v, w)_G = A (v, w)_G`. -/
instance instMatrixInnerFun {n : ℕ} {V : Type*} [Inner ℂ V] :
    MatrixInner n (Fin n → V) where
  matInner v w := Matrix.of fun i j ↦ ⟪w j, v i⟫_ℂ

@[simp]
theorem matInner_fun_apply {n : ℕ} {V : Type*} [Inner ℂ V] (v w : Fin n → V) (i j : Fin n) :
    matInner (n := n) v w i j = ⟪w j, v i⟫_ℂ :=
  rfl

/-- `G(V) = Fin n → V` is a Hermitian $M_n(\mathbb{C})$-module for any complex inner product
space `V`. -/
instance instIsHermitianMatrixModuleFun {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    IsHermitianMatrixModule n (Fin n → V) where
  add_matInner v₁ v₂ w := by
    ext i j
    simp [matInner_fun_apply, inner_add_right]
  smul_matInner A v w := by
    ext i j
    simp [matInner_fun_apply, Matrix.mul_apply, inner_sum, inner_smul_right]
  matInner_conjTranspose v w := by
    ext i j
    simp [matInner_fun_apply, Matrix.conjTranspose_apply, inner_conj_symm]
  matInner_self_posSemidef v := by
    have hgram : (matInner (n := n) v v) = (Matrix.gram ℂ v)ᵀ := by
      ext i j
      simp [matInner_fun_apply, Matrix.gram_apply, Matrix.transpose_apply]
    rw [hgram]
    exact Matrix.posSemidef_transpose_iff.mpr (Matrix.posSemidef_gram ℂ v)
  eq_zero_of_matInner_self_eq_zero {v} hv := by
    ext i
    have hii : (matInner (n := n) v v) i i = 0 := congr_fun (congr_fun hv i) i
    rw [matInner_fun_apply, inner_self_eq_zero] at hii
    exact hii

/-- The corner $F(M) = e_{00} M$ of a left $M_n(\mathbb{C})$-module `M` as a `ℂ`-submodule. -/
abbrev MoritaCorner (n : ℕ) (M : Type*) [NeZero n] [AddCommGroup M]
    [Module ℂ M] [Module (Matrix (Fin n) (Fin n) ℂ) M]
    [IsScalarTower ℂ (Matrix (Fin n) (Fin n) ℂ) M] : Submodule ℂ M :=
  MatrixModCat.toModuleCatObj ℂ M (0 : Fin n)

/-- Canonical `ℂ`-linear equivalence between the corner `MoritaCorner n (Fin n → V)` and `V`. -/
noncomputable def cornerFunEquiv (n : ℕ) (V : Type*) [NeZero n]
    [AddCommGroup V] [Module ℂ V] :
    MoritaCorner n (Fin n → V) ≃ₗ[ℂ] V :=
  fromModuleCatToModuleCatLinearEquiv ℂ V (0 : Fin n)

@[simp]
theorem cornerFunEquiv_apply {n : ℕ} {V : Type*} [NeZero n] [AddCommGroup V] [Module ℂ V]
    (x : MoritaCorner n (Fin n → V)) :
    cornerFunEquiv n V x = x.1 0 := by
  obtain ⟨y, hy⟩ := (MatrixModCat.mem_toModuleCatObj (0 : Fin n)).mp x.2
  rw [Matrix.Module.single_smul] at hy
  have hsingle : ∀ i : Fin n, i ≠ 0 → x.1 i = 0 := by
    intro i hi
    have hEntry := congr_fun hy i
    simp only [Pi.single_apply, hi, ↓reduceIte] at hEntry
    exact hEntry.symm
  calc
    cornerFunEquiv n V x = ∑ i : Fin n, x.1 i := rfl
    _ = x.1 0 := Finset.sum_eq_single 0 (fun i _ hi ↦ hsingle i hi) (by simp)

@[simp]
theorem cornerFunEquiv_symm_apply {n : ℕ} {V : Type*} [NeZero n] [AddCommGroup V] [Module ℂ V]
    (v : V) :
    ((cornerFunEquiv n V).symm v : Fin n → V) = Pi.single (M := fun _ : Fin n ↦ V) 0 v :=
  rfl

/-- Induced `ℂ`-valued inner product on the Morita corner $F(M) = e_{00} M$, oriented in Mathlib's
convention (conjugate-linear in the first argument, linear in the second). -/
def cornerInner {n : ℕ} {M : Type*} [NeZero n] [AddCommGroup M] [Module ℂ M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [IsScalarTower ℂ (Matrix (Fin n) (Fin n) ℂ) M]
    [MatrixInner n M] (x y : MoritaCorner n M) : ℂ :=
  matInner (n := n) y.1 x.1 0 0

@[simp]
theorem cornerInner_def {n : ℕ} {M : Type*} [NeZero n] [AddCommGroup M] [Module ℂ M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [IsScalarTower ℂ (Matrix (Fin n) (Fin n) ℂ) M]
    [MatrixInner n M] (x y : MoritaCorner n M) :
    cornerInner x y = matInner (n := n) y.1 x.1 0 0 :=
  rfl

/-- Helper: in any `ℂ`-module `M` over $M_n(\mathbb{C})$ satisfying the scalar tower law,
scalar multiplication agrees with multiplication by `Matrix.scalar (Fin n) c`. -/
private theorem smul_eq_scalar_smul {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [IsScalarTower ℂ (Matrix (Fin n) (Fin n) ℂ) M]
    (c : ℂ) (m : M) :
    c • m = Matrix.scalar (Fin n) c • m := by
  have h : (Matrix.scalar (Fin n) c : Matrix (Fin n) (Fin n) ℂ) =
      c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [h, smul_assoc, one_smul]

/-- For a Hermitian $M_n(\mathbb{C})$-module `M`, the Morita corner $F(M) = e_{00} M$ carries a
genuine `InnerProductSpace.Core ℂ` structure (`F((·, ·))`). -/
@[instance_reducible]
def cornerInnerCore (n : ℕ) (M : Type*) [NeZero n] [AddCommGroup M] [Module ℂ M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [IsScalarTower ℂ (Matrix (Fin n) (Fin n) ℂ) M]
    [MatrixInner n M] [IsHermitianMatrixModule n M] :
    InnerProductSpace.Core ℂ (MoritaCorner n M) where
  inner := cornerInner
  conj_inner_symm x y := by
    simp only [cornerInner_def]
    have h := congr_fun (congr_fun (matInner_conjTranspose (n := n) y.1 x.1) 0) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  re_inner_nonneg x := by
    simp only [cornerInner_def]
    have hdiag : (0 : ℂ) ≤ matInner (n := n) x.1 x.1 0 0 :=
      (matInner_self_posSemidef (n := n) x.1).diag_nonneg
    exact (Complex.nonneg_iff.mp hdiag).1
  add_left x y z := by
    simp [cornerInner_def, matInner_add_right]
  smul_left x y c := by
    rw [cornerInner_def]
    change matInner (n := n) y.1 (c • x.1) 0 0 =
      starRingEnd ℂ c * matInner (n := n) y.1 x.1 0 0
    rw [smul_eq_scalar_smul (n := n), matInner_smul_right]
    simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]
  definite x hx := by
    obtain ⟨y, hy⟩ := (MatrixModCat.mem_toModuleCatObj (0 : Fin n)).mp x.2
    have hfull : matInner (n := n) x.1 x.1 = 0 := by
      have hmat : matInner (n := n) x.1 x.1 =
          Matrix.single (0 : Fin n) (0 : Fin n) (1 : ℂ) * matInner (n := n) y y *
            (Matrix.single (0 : Fin n) (0 : Fin n) (1 : ℂ))ᴴ := by
        rw [← hy, smul_matInner, matInner_smul_right, Matrix.mul_assoc]
      ext i j
      have hentry := congr_fun (congr_fun hmat i) j
      by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi; subst hj; simpa [cornerInner_def] using hx
      · rw [hentry]
        simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hj]
      · rw [hentry]
        simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hi]
      · rw [hentry]
        simp [Matrix.mul_apply, Matrix.single_apply, Ne.symm hi]
    exact Subtype.ext (eq_zero_of_matInner_self_eq_zero hfull)

/-- Induced inner product on `V` obtained via `F` from an arbitrary Hermitian
$M_n(\mathbb{C})$-module structure on `Fin n → V` (in Mathlib orientation `⟪v, w⟫ =
((w, 0, …, 0), (v, 0, …, 0))_{0,0}`). -/
def inducedInner {n : ℕ} {V : Type*} [NeZero n] [Zero V] [MatrixInner n (Fin n → V)]
    (v w : V) : ℂ :=
  matInner (n := n) (Pi.single (M := fun _ : Fin n ↦ V) 0 w)
    (Pi.single (M := fun _ : Fin n ↦ V) 0 v) 0 0

@[simp]
theorem inducedInner_def {n : ℕ} {V : Type*} [NeZero n] [Zero V] [MatrixInner n (Fin n → V)]
    (v w : V) :
    inducedInner (n := n) v w =
      matInner (n := n) (Pi.single (M := fun _ : Fin n ↦ V) 0 w)
        (Pi.single (M := fun _ : Fin n ↦ V) 0 v) 0 0 :=
  rfl

/-- The induced inner product `inducedInner` makes `V` an `InnerProductSpace.Core ℂ V`. -/
@[instance_reducible]
def inducedInnerCore (n : ℕ) (V : Type*) [NeZero n] [AddCommGroup V] [Module ℂ V]
    [MatrixInner n (Fin n → V)] [IsHermitianMatrixModule n (Fin n → V)] :
    InnerProductSpace.Core ℂ V where
  inner := inducedInner (n := n)
  conj_inner_symm x y := by
    simp only [inducedInner_def]
    have h := congr_fun (congr_fun (matInner_conjTranspose (n := n)
      (Pi.single (M := fun _ : Fin n ↦ V) 0 y)
      (Pi.single (M := fun _ : Fin n ↦ V) 0 x)) 0) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  re_inner_nonneg x := by
    simp only [inducedInner_def]
    have hdiag : (0 : ℂ) ≤ matInner (n := n) (Pi.single (M := fun _ : Fin n ↦ V) 0 x)
        (Pi.single (M := fun _ : Fin n ↦ V) 0 x) 0 0 :=
      (matInner_self_posSemidef (n := n)
        (Pi.single (M := fun _ : Fin n ↦ V) 0 x)).diag_nonneg
    exact (Complex.nonneg_iff.mp hdiag).1
  add_left x y z := by
    simp [inducedInner_def, Pi.single_add, matInner_add_right]
  smul_left x y c := by
    simp only [inducedInner_def, Pi.single_smul]
    have hs : c • (Pi.single (M := fun _ : Fin n ↦ V) 0 x) =
        Matrix.scalar (Fin n) c • (Pi.single (M := fun _ : Fin n ↦ V) 0 x) := by
      rw [Matrix.Module.scalar_smul]
    rw [hs, matInner_smul_right]
    simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]
  definite x hx := by
    let x' : MoritaCorner n (Fin n → V) := (cornerFunEquiv n V).symm x
    have hx' : cornerInner x' x' = 0 := by
      simpa [x', cornerInner_def, inducedInner_def] using hx
    have hz : x' = 0 :=
      @InnerProductSpace.Core.definite ℂ _ _ _ _ (cornerInnerCore n (Fin n → V)) x' hx'
    have h0 := congrArg (cornerFunEquiv n V) hz
    simpa [x'] using h0

/-- Round-trip identity `F(G(⟨·,·⟩)) = ⟨·,·⟩`: extracting the `(0, 0)` corner of `G(⟨·,·⟩)`
recovers the original Hermitian inner product on `V`. -/
theorem inducedInner_of_fun {n : ℕ} {V : Type*} [NeZero n]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (v w : V) :
    inducedInner (n := n) v w = ⟪v, w⟫_ℂ := by
  simp [inducedInner_def, matInner_fun_apply]

/-- Paper-oriented form of `F(G(⟨·,·⟩)) = ⟨·,·⟩`:
`((v, 0, …, 0), (w, 0, …, 0))_{0,0} = ⟪w, v⟫_ℂ`. -/
theorem matInner_single_zero {n : ℕ} {V : Type*} [NeZero n]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (v w : V) :
    matInner (n := n) (Pi.single (M := fun _ : Fin n ↦ V) 0 v)
      (Pi.single (M := fun _ : Fin n ↦ V) 0 w) 0 0 = ⟪w, v⟫_ℂ := by
  change inducedInner (n := n) w v = ⟪w, v⟫_ℂ
  exact inducedInner_of_fun (n := n) w v

/-- Round-trip identity `G(F((·,·))) = (·,·)`: for any Hermitian $M_n(\mathbb{C})$-module
structure on `Fin n → V`, `(v, w)_{i,j} = ((vᵢ, 0, …, 0), (wⱼ, 0, …, 0))_{0,0}`. -/
theorem matInner_eq_inducedInner {n : ℕ} {V : Type*} [NeZero n]
    [AddCommGroup V] [Module ℂ V] [MatrixInner n (Fin n → V)]
    [IsHermitianMatrixModule n (Fin n → V)] (v w : Fin n → V) (i j : Fin n) :
    matInner (n := n) v w i j = inducedInner (n := n) (w j) (v i) := by
  have hvi : (Matrix.single (0 : Fin n) i (1 : ℂ)) • v =
      Pi.single (M := fun _ : Fin n ↦ V) 0 (v i) := by
    simp [Matrix.Module.single_smul]
  have hwj : (Matrix.single (0 : Fin n) j (1 : ℂ)) • w =
      Pi.single (M := fun _ : Fin n ↦ V) 0 (w j) := by
    simp [Matrix.Module.single_smul]
  rw [inducedInner_def, ← hvi, ← hwj, smul_matInner, matInner_smul_right]
  simp [Matrix.mul_apply, Matrix.single_apply]

end MoritaExtension

/-! ### 3. Adjoints, Self-Adjoint Operators, and Morita Preservation -/

section Adjoints

variable {n : ℕ}

/-- `T'` is an adjoint of `T ∈ End_{M_n(ℂ)}(M)` with respect to `matInner` when
`(T m₁, m₂) = (m₁, T' m₂)` for all `m₁, m₂ ∈ M`. -/
def IsMatAdjoint {M : Type*} [AddCommGroup M] [Module (Matrix (Fin n) (Fin n) ℂ) M]
    [MatrixInner n M] (T T' : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M) : Prop :=
  ∀ m₁ m₂ : M, matInner (n := n) (T m₁) m₂ = matInner (n := n) m₁ (T' m₂)

/-- `T ∈ End_{M_n(ℂ)}(M)` is self-adjoint with respect to `matInner` when
`(T m₁, m₂) = (m₁, T m₂)` for all `m₁, m₂ ∈ M`. -/
def IsMatSelfAdjoint {M : Type*} [AddCommGroup M] [Module (Matrix (Fin n) (Fin n) ℂ) M]
    [MatrixInner n M] (T : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M) : Prop :=
  IsMatAdjoint (n := n) T T

/-- `T ∈ End_{M_n(ℂ)}(M)` is unitary when it admits a two-sided inverse `T'` that is also its
adjoint (`T' ∘ T = id`, `T ∘ T' = id`). -/
def IsMatUnitary {M : Type*} [AddCommGroup M] [Module (Matrix (Fin n) (Fin n) ℂ) M]
    [MatrixInner n M] (T : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M) : Prop :=
  ∃ T' : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M,
    IsMatAdjoint (n := n) T T' ∧ T' ∘ₗ T = LinearMap.id ∧ T ∘ₗ T' = LinearMap.id

/-- Uniqueness of the adjoint on a Hermitian $M_n(\mathbb{C})$-module. -/
theorem isMatAdjoint_unique {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] [IsHermitianMatrixModule n M]
    {T S₁ S₂ : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M}
    (h₁ : IsMatAdjoint (n := n) T S₁) (h₂ : IsMatAdjoint (n := n) T S₂) : S₁ = S₂ := by
  ext m
  have hdiff : ∀ x : M, matInner (n := n) x ((S₁ - S₂) m) = 0 := fun x ↦ by
    simp only [LinearMap.sub_apply, matInner_sub_right, ← h₁ x m, ← h₂ x m, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_matInner_self_eq_zero (hdiff ((S₁ - S₂) m)))

/-- Symmetry of `IsMatAdjoint`: `(T, T')` is an adjoint pair iff `(T', T)` is. -/
theorem isMatAdjoint_symm {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M] [IsHermitianMatrixModule n M]
    {T T' : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M}
    (h : IsMatAdjoint (n := n) T T') : IsMatAdjoint (n := n) T' T := by
  intro m₁ m₂
  calc
    matInner (n := n) (T' m₁) m₂ = (matInner (n := n) m₂ (T' m₁))ᴴ := matInner_conjTranspose _ _
    _ = (matInner (n := n) (T m₂) m₁)ᴴ := by rw [← h m₂ m₁]
    _ = matInner (n := n) m₁ (T m₂) := (matInner_conjTranspose _ _).symm

/-- Bijective isometry characterization of unitarity on a Hermitian $M_n(\mathbb{C})$-module. -/
theorem isMatUnitary_iff_bijective_isometry {M : Type*} [AddCommGroup M]
    [Module (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M]
    (T : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M) :
    IsMatUnitary (n := n) T ↔
      Function.Bijective T ∧
        ∀ m₁ m₂ : M, matInner (n := n) (T m₁) (T m₂) = matInner (n := n) m₁ m₂ := by
  constructor
  · rintro ⟨T', hAdj, hL, hR⟩
    have hbij : Function.Bijective T := by
      refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨T' y, ?_⟩⟩
      · calc
          x = (T' ∘ₗ T) x := by rw [hL]; rfl
          _ = T' (T x) := rfl
          _ = T' (T y) := congrArg T' hxy
          _ = (T' ∘ₗ T) y := rfl
          _ = y := by rw [hL]; rfl
      · change (T ∘ₗ T') y = y
        rw [hR]; rfl
    refine ⟨hbij, fun m₁ m₂ ↦ ?_⟩
    rw [hAdj m₁ (T m₂)]
    have hcomp : T' (T m₂) = m₂ := by
      change (T' ∘ₗ T) m₂ = m₂
      rw [hL]; rfl
    rw [hcomp]
  · rintro ⟨hbij, hisom⟩
    let e : M ≃ₗ[Matrix (Fin n) (Fin n) ℂ] M := LinearEquiv.ofBijective T hbij
    refine ⟨e.symm.toLinearMap, ?_, ?_, ?_⟩
    · intro m₁ m₂
      simpa [e] using hisom m₁ (e.symm m₂)
    · ext m; simp [e]
    · ext m; simp [e]

/-- Lemma (Section 2.1): the functor $G$ preserves adjoint pairs: if
$T, T' \in \mathrm{End}_{\mathbb{C}}(V)$ satisfy $\langle T v, w \rangle = \langle v, T' w \rangle$,
then $(G(T) x, y) = (x, G(T') y)$. -/
theorem isMatAdjoint_mapMatrixModule {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {T T' : V →ₗ[ℂ] V}
    (hAdj : ∀ v w : V, ⟪T v, w⟫_ℂ = ⟪v, T' w⟫_ℂ) :
    IsMatAdjoint (n := n) (T.mapMatrixModule (Fin n)) (T'.mapMatrixModule (Fin n)) := by
  intro v w
  ext i j
  simp only [matInner_fun_apply, LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply,
    Function.comp_apply]
  calc
    ⟪w j, T (v i)⟫_ℂ = starRingEnd ℂ ⟪T (v i), w j⟫_ℂ := (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪v i, T' (w j)⟫_ℂ := congrArg (starRingEnd ℂ) (hAdj (v i) (w j))
    _ = ⟪T' (w j), v i⟫_ℂ := inner_conj_symm _ _

/-- Lemma (Section 2.1): $G(T)$ is self-adjoint on $V^n$ if and only if $T$ is symmetric on $V$
(assuming $n \ge 1$). -/
@[simp]
theorem isMatSelfAdjoint_mapMatrixModule_iff {V : Type*} [NeZero n]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (T : V →ₗ[ℂ] V) :
    IsMatSelfAdjoint (n := n) (T.mapMatrixModule (Fin n)) ↔ T.IsSymmetric := by
  constructor
  · intro h v w
    have hentry := congr_fun (congr_fun (h (fun _ ↦ v) (fun _ ↦ w)) 0) 0
    simp only [matInner_fun_apply, LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply,
      Function.comp_apply] at hentry
    calc
      ⟪T v, w⟫_ℂ = starRingEnd ℂ ⟪w, T v⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪T w, v⟫_ℂ := congrArg (starRingEnd ℂ) hentry
      _ = ⟪v, T w⟫_ℂ := inner_conj_symm _ _
  · intro h
    exact isMatAdjoint_mapMatrixModule (fun v w ↦ h v w)

/-- Lemma (Section 2.1): the functor $F$ preserves adjoint pairs: if
$T, T' \in \mathrm{End}_{M_n(\mathbb{C})}(M)$ satisfy $(T m_1, m_2) = (m_1, T' m_2)$, then
$F(T)$ and $F(T')$ are adjoint with respect to `cornerInner`. -/
theorem cornerInner_fromMatrixLinear_left {M : Type*} [NeZero n] [AddCommGroup M]
    [Module ℂ M] [Module (Matrix (Fin n) (Fin n) ℂ) M]
    [IsScalarTower ℂ (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M]
    [IsHermitianMatrixModule n M]
    {T T' : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M} (hAdj : IsMatAdjoint (n := n) T T')
    (x y : MoritaCorner n M) :
    cornerInner (MatrixModCat.fromMatrixLinear (0 : Fin n) T x) y =
      cornerInner x (MatrixModCat.fromMatrixLinear (0 : Fin n) T' y) := by
  change matInner (n := n) y.1 (T x.1) 0 0 = matInner (n := n) (T' y.1) x.1 0 0
  exact congr_fun (congr_fun (isMatAdjoint_symm hAdj y.1 x.1).symm 0) 0

/-- $F(T)$ is symmetric with respect to `cornerInner` whenever $T$ is self-adjoint on `M`. -/
theorem cornerInner_fromMatrixLinear_self {M : Type*} [NeZero n] [AddCommGroup M]
    [Module ℂ M] [Module (Matrix (Fin n) (Fin n) ℂ) M]
    [IsScalarTower ℂ (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M]
    [IsHermitianMatrixModule n M]
    {T : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M} (hT : IsMatSelfAdjoint (n := n) T)
    (x y : MoritaCorner n M) :
    cornerInner (MatrixModCat.fromMatrixLinear (0 : Fin n) T x) y =
      cornerInner x (MatrixModCat.fromMatrixLinear (0 : Fin n) T y) :=
  cornerInner_fromMatrixLinear_left hT x y

/-- Transfer of an operator `T ∈ End_{M_n(ℂ)}(Vⁿ)` to `V →ₗ[ℂ] V` via the Morita functor $F$
and `cornerFunEquiv`: `cornerOp n T v = T (Pi.single 0 v) 0`. -/
noncomputable def cornerOp (n : ℕ) {V : Type*} [NeZero n] [AddCommGroup V] [Module ℂ V]
    (T : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) : V →ₗ[ℂ] V :=
  (cornerFunEquiv n V).toLinearMap ∘ₗ MatrixModCat.fromMatrixLinear (0 : Fin n) T ∘ₗ
    (cornerFunEquiv n V).symm.toLinearMap

@[simp]
theorem cornerOp_apply {V : Type*} [NeZero n] [AddCommGroup V] [Module ℂ V]
    (T : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) (v : V) :
    cornerOp n T v = T (Pi.single (M := fun _ : Fin n ↦ V) 0 v) 0 := by
  simp [cornerOp]

/-- Morita counit on endomorphisms: every $M_n(\mathbb{C})$-linear endomorphism of `Fin n → V`
equals $G(F(T)) = (\mathrm{cornerOp}\ n\ T).\mathrm{mapMatrixModule}\ (\mathrm{Fin}\ n)$. -/
@[simp]
theorem mapMatrixModule_cornerOp {V : Type*} [NeZero n] [AddCommGroup V] [Module ℂ V]
    (T : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) :
    (cornerOp n T).mapMatrixModule (Fin n) = T := by
  ext v i
  have hvi : (Matrix.single (0 : Fin n) i (1 : ℂ)) • v =
      Pi.single (M := fun _ : Fin n ↦ V) 0 (v i) := by
    simp [Matrix.Module.single_smul]
  calc
    ((cornerOp n T).mapMatrixModule (Fin n) v) i =
        T (Pi.single (M := fun _ : Fin n ↦ V) 0 (v i)) 0 := by
      rw [LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply, Function.comp_apply,
        cornerOp_apply]
    _ = T ((Matrix.single (0 : Fin n) i (1 : ℂ)) • v) 0 := by rw [← hvi]
    _ = ((Matrix.single (0 : Fin n) i (1 : ℂ)) • T v) 0 := by rw [T.map_smul]
    _ = T v i := by rw [Matrix.Module.single_smul, Pi.single_eq_same, one_smul]

/-- Morita unit on endomorphisms: `cornerOp n (T.mapMatrixModule (Fin n)) = T`. -/
@[simp]
theorem cornerOp_mapMatrixModule {V : Type*} [NeZero n] [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] V) :
    cornerOp n (T.mapMatrixModule (Fin n)) = T := by
  ext v
  simp

/-- Any `T ∈ End_{M_n(ℂ)}(Vⁿ)` preserves `IsMatAdjoint` under `cornerOp`:
`IsMatAdjoint T T' ↔ ∀ v w, ⟪cornerOp n T v, w⟫_ℂ = ⟪v, cornerOp n T' w⟫_ℂ`. -/
theorem isMatAdjoint_iff_cornerOp {V : Type*} [NeZero n]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T T' : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) :
    IsMatAdjoint (n := n) T T' ↔
      ∀ v w : V, ⟪cornerOp n T v, w⟫_ℂ = ⟪v, cornerOp n T' w⟫_ℂ := by
  constructor
  · intro h v w
    have h0 := congr_fun (congr_fun (h (Pi.single (M := fun _ : Fin n ↦ V) 0 v)
      (Pi.single (M := fun _ : Fin n ↦ V) 0 w)) 0) 0
    simp only [matInner_fun_apply, Pi.single_eq_same] at h0
    calc
      ⟪cornerOp n T v, w⟫_ℂ =
          starRingEnd ℂ ⟪w, T (Pi.single (M := fun _ : Fin n ↦ V) 0 v) 0⟫_ℂ := by
        rw [cornerOp_apply, inner_conj_symm]
      _ = starRingEnd ℂ ⟪T' (Pi.single (M := fun _ : Fin n ↦ V) 0 w) 0, v⟫_ℂ :=
        congrArg (starRingEnd ℂ) h0
      _ = ⟪v, cornerOp n T' w⟫_ℂ := by rw [cornerOp_apply, inner_conj_symm]
  · intro h
    simpa [mapMatrixModule_cornerOp] using isMatAdjoint_mapMatrixModule (n := n) h

/-- Equivalence between `IsMatSelfAdjoint T` on $V^n$ and `LinearMap.IsSymmetric (cornerOp n T)`. -/
theorem isMatSelfAdjoint_iff_isSymmetric_cornerOp {V : Type*} [NeZero n]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) :
    IsMatSelfAdjoint (n := n) T ↔ (cornerOp n T).IsSymmetric := by
  simpa [IsMatSelfAdjoint, LinearMap.IsSymmetric] using isMatAdjoint_iff_cornerOp T T

/-- Existence and formula for the adjoint on `Fin n → V` when `V` is finite-dimensional:
`T† = G((F T)†) = (LinearMap.adjoint (cornerOp n T)).mapMatrixModule (Fin n)`. -/
theorem isMatAdjoint_adjoint_cornerOp {V : Type*} [NeZero n]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) :
    IsMatAdjoint (n := n) T ((LinearMap.adjoint (cornerOp n T)).mapMatrixModule (Fin n)) := by
  rw [isMatAdjoint_iff_cornerOp, cornerOp_mapMatrixModule]
  intro v w
  exact (LinearMap.adjoint_inner_right (cornerOp n T) v w).symm

/-- Preservation of unitarity under $G$: for $U \in \mathrm{End}_{\mathbb{C}}(V)$ unitary
(represented as a linear isometry equivalence `V ≃ₗᵢ[ℂ] V`), $G(U)$ is unitary on $V^n$. -/
theorem isMatUnitary_mapMatrixModule_of_linearIsometryEquiv {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (U : V ≃ₗᵢ[ℂ] V) :
    IsMatUnitary (n := n) (U.toLinearEquiv.toLinearMap.mapMatrixModule (Fin n)) := by
  refine ⟨U.symm.toLinearEquiv.toLinearMap.mapMatrixModule (Fin n), ?_, ?_, ?_⟩
  · apply isMatAdjoint_mapMatrixModule
    intro v w
    simpa using U.inner_map_eq_flip v w
  · ext v i; simp
  · ext v i; simp

/-- Characterization of unitarity via $F$: `T ∈ End_{M_n(ℂ)}(Vⁿ)` is unitary if and only if
`cornerOp n T : V →ₗ[ℂ] V` is a bijective `ℂ`-linear isometry. -/
theorem isMatUnitary_iff_cornerOp {V : Type*} [NeZero n]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) :
    IsMatUnitary (n := n) T ↔
      Function.Bijective (cornerOp n T) ∧
        ∀ v w : V, ⟪cornerOp n T v, cornerOp n T w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have hMap (x : Fin n → V) (i : Fin n) : T x i = cornerOp n T (x i) := by
    have hcomp := congr_fun (congrArg (fun f ↦ f x) (mapMatrixModule_cornerOp T)) i
    rw [LinearMap.mapMatrixModule_apply, LinearMap.compLeft_apply, Function.comp_apply] at hcomp
    exact hcomp.symm
  rw [isMatUnitary_iff_bijective_isometry]
  constructor
  · rintro ⟨hbij, hisom⟩
    refine ⟨⟨fun v w hvw ↦ ?_, fun v ↦ ?_⟩, fun v w ↦ ?_⟩
    · have hfull : T (fun _ ↦ v) = T (fun _ ↦ w) := by
        ext i
        rw [hMap, hMap, hvw]
      exact congr_fun (hbij.1 hfull) 0
    · obtain ⟨y, hy⟩ := hbij.2 (fun _ ↦ v)
      refine ⟨y 0, ?_⟩
      rw [← hMap y 0, hy]
    · have h00 := congr_fun (congr_fun (hisom (fun _ ↦ w) (fun _ ↦ v)) 0) 0
      rw [matInner_fun_apply, matInner_fun_apply, hMap, hMap] at h00
      exact h00
  · rintro ⟨hbij, hisom⟩
    refine ⟨⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩, fun x y ↦ ?_⟩
    · ext i
      apply hbij.1
      rw [← hMap x i, ← hMap y i, hxy]
    · refine ⟨fun i ↦ Classical.choose (hbij.2 (y i)), ?_⟩
      ext i
      rw [hMap]
      exact Classical.choose_spec (hbij.2 (y i))
    · ext i j
      rw [matInner_fun_apply, matInner_fun_apply, hMap, hMap, hisom]

/-- Preservation of unitarity under $F$ on an arbitrary Hermitian $M_n(\mathbb{C})$-module `M`:
if `T` is unitary on `M`, then `MatrixModCat.fromMatrixLinear 0 T` is a bijective `cornerInner`-
isometry on `MoritaCorner n M`. -/
theorem fromMatrixLinear_bijective_and_isometry_of_isMatUnitary {M : Type*} [NeZero n]
    [AddCommGroup M] [Module ℂ M] [Module (Matrix (Fin n) (Fin n) ℂ) M]
    [IsScalarTower ℂ (Matrix (Fin n) (Fin n) ℂ) M] [MatrixInner n M]
    [IsHermitianMatrixModule n M]
    {T : M →ₗ[Matrix (Fin n) (Fin n) ℂ] M} (hT : IsMatUnitary (n := n) T) :
    Function.Bijective (MatrixModCat.fromMatrixLinear (0 : Fin n) T) ∧
      ∀ x y : MoritaCorner n M,
        cornerInner (MatrixModCat.fromMatrixLinear (0 : Fin n) T x)
          (MatrixModCat.fromMatrixLinear (0 : Fin n) T y) = cornerInner x y := by
  obtain ⟨T', hAdj, hL, hR⟩ := hT
  have hInvL : MatrixModCat.fromMatrixLinear (0 : Fin n) T' ∘ₗ
      MatrixModCat.fromMatrixLinear (0 : Fin n) T = LinearMap.id := by
    ext x
    have hx : (T' ∘ₗ T) x.1 = x.1 := by rw [hL]; rfl
    exact hx
  have hInvR : MatrixModCat.fromMatrixLinear (0 : Fin n) T ∘ₗ
      MatrixModCat.fromMatrixLinear (0 : Fin n) T' = LinearMap.id := by
    ext x
    have hx : (T ∘ₗ T') x.1 = x.1 := by rw [hR]; rfl
    exact hx
  refine ⟨⟨fun x y hxy ↦ ?_, fun y ↦ ⟨MatrixModCat.fromMatrixLinear (0 : Fin n) T' y, ?_⟩⟩,
    fun x y ↦ ?_⟩
  · calc
      x = (MatrixModCat.fromMatrixLinear (0 : Fin n) T' ∘ₗ
          MatrixModCat.fromMatrixLinear (0 : Fin n) T) x := by rw [hInvL]; rfl
      _ = (MatrixModCat.fromMatrixLinear (0 : Fin n) T' ∘ₗ
          MatrixModCat.fromMatrixLinear (0 : Fin n) T) y := by
        change MatrixModCat.fromMatrixLinear (0 : Fin n) T'
            (MatrixModCat.fromMatrixLinear (0 : Fin n) T x) =
          MatrixModCat.fromMatrixLinear (0 : Fin n) T'
            (MatrixModCat.fromMatrixLinear (0 : Fin n) T y)
        rw [hxy]
      _ = y := by rw [hInvL]; rfl
  · change (MatrixModCat.fromMatrixLinear (0 : Fin n) T ∘ₗ
      MatrixModCat.fromMatrixLinear (0 : Fin n) T') y = y
    rw [hInvR]; rfl
  · rw [cornerInner_fromMatrixLinear_left hAdj]
    have hcomp : MatrixModCat.fromMatrixLinear (0 : Fin n) T'
        (MatrixModCat.fromMatrixLinear (0 : Fin n) T y) = y := by
      change (MatrixModCat.fromMatrixLinear (0 : Fin n) T' ∘ₗ
        MatrixModCat.fromMatrixLinear (0 : Fin n) T) y = y
      rw [hInvL]; rfl
    rw [hcomp]

end Adjoints

/-! ### 4. Representation Diagram Functoriality (§3, `lines 368–370`) -/

section RepresentationDiagram

variable {n : ℕ}

/-- `G = LinearMap.mapMatrixModule (Fin n)` preserves addition of `ℂ`-linear operators. -/
private theorem mapMatrixModule_add {V : Type*} [AddCommGroup V] [Module ℂ V] (S T : V →ₗ[ℂ] V) :
    (S + T).mapMatrixModule (Fin n) =
      S.mapMatrixModule (Fin n) + T.mapMatrixModule (Fin n) := by
  ext v i; simp

/-- `G = LinearMap.mapMatrixModule (Fin n)` preserves subtraction of `ℂ`-linear operators. -/
private theorem mapMatrixModule_sub {V : Type*} [AddCommGroup V] [Module ℂ V] (S T : V →ₗ[ℂ] V) :
    (S - T).mapMatrixModule (Fin n) =
      S.mapMatrixModule (Fin n) - T.mapMatrixModule (Fin n) := by
  ext v i; simp

/-- `G = LinearMap.mapMatrixModule (Fin n)` preserves complex scalar multiplication. -/
private theorem mapMatrixModule_smul {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ)
    (S : V →ₗ[ℂ] V) :
    (c • S).mapMatrixModule (Fin n) = c • S.mapMatrixModule (Fin n) := by
  ext v i; simp

/-- `G` preserves `q`-deformed brackets `c₁ • (S ∘ₗ T) - c₂ • (T ∘ₗ S)` (and in particular
the symmetric `q`-commutator with `c₁ = exp(iω/2), c₂ = exp(-iω/2)`). -/
private theorem mapMatrixModule_deformedBracket {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c₁ c₂ : ℂ) (S T : V →ₗ[ℂ] V) :
    (c₁ • (S ∘ₗ T) - c₂ • (T ∘ₗ S)).mapMatrixModule (Fin n) =
      c₁ • (S.mapMatrixModule (Fin n) ∘ₗ T.mapMatrixModule (Fin n)) -
        c₂ • (T.mapMatrixModule (Fin n) ∘ₗ S.mapMatrixModule (Fin n)) := by
  rw [mapMatrixModule_sub, mapMatrixModule_smul, mapMatrixModule_smul,
    LinearMap.mapMatrixModule_comp, LinearMap.mapMatrixModule_comp]

/-- `G` preserves Lie brackets `S ∘ₗ T - T ∘ₗ S`. -/
private theorem mapMatrixModule_lieBracket {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S T : V →ₗ[ℂ] V) :
    (S ∘ₗ T - T ∘ₗ S).mapMatrixModule (Fin n) =
      S.mapMatrixModule (Fin n) ∘ₗ T.mapMatrixModule (Fin n) -
        T.mapMatrixModule (Fin n) ∘ₗ S.mapMatrixModule (Fin n) := by
  simpa using mapMatrixModule_deformedBracket (n := n) 1 1 S T

/-- `F = cornerOp n` preserves the identity operator. -/
@[simp]
theorem cornerOp_id {V : Type*} [NeZero n] [AddCommGroup V] [Module ℂ V] :
    cornerOp n (LinearMap.id : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) =
      LinearMap.id := by
  ext v; simp

/-- `F = cornerOp n` preserves operator composition. -/
theorem cornerOp_comp {V : Type*} [NeZero n] [AddCommGroup V] [Module ℂ V]
    (S T : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) :
    cornerOp n (S ∘ₗ T) = cornerOp n S ∘ₗ cornerOp n T := by
  conv_lhs => rw [← mapMatrixModule_cornerOp S, ← mapMatrixModule_cornerOp T,
    ← LinearMap.mapMatrixModule_comp, cornerOp_mapMatrixModule]

/-- `F = cornerOp n` preserves addition. -/
theorem cornerOp_add {V : Type*} [NeZero n] [AddCommGroup V] [Module ℂ V]
    (S T : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) :
    cornerOp n (S + T) = cornerOp n S + cornerOp n T := by
  ext v; simp

/-- `F = cornerOp n` preserves subtraction. -/
theorem cornerOp_sub {V : Type*} [NeZero n] [AddCommGroup V] [Module ℂ V]
    (S T : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) :
    cornerOp n (S - T) = cornerOp n S - cornerOp n T := by
  ext v; simp

/-- `F = cornerOp n` preserves complex scalar multiplication. -/
theorem cornerOp_smul {V : Type*} [NeZero n] [AddCommGroup V] [Module ℂ V]
    (c : ℂ) (S : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) :
    cornerOp n (c • S) = c • cornerOp n S := by
  ext v; simp

/-- `F = cornerOp n` preserves `q`-deformed brackets `c₁ • (S ∘ₗ T) - c₂ • (T ∘ₗ S)`. -/
theorem cornerOp_deformedBracket {V : Type*} [NeZero n] [AddCommGroup V] [Module ℂ V]
    (c₁ c₂ : ℂ) (S T : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) :
    cornerOp n (c₁ • (S ∘ₗ T) - c₂ • (T ∘ₗ S)) =
      c₁ • (cornerOp n S ∘ₗ cornerOp n T) - c₂ • (cornerOp n T ∘ₗ cornerOp n S) := by
  rw [cornerOp_sub, cornerOp_smul, cornerOp_smul, cornerOp_comp, cornerOp_comp]

/-- `F = cornerOp n` preserves Lie brackets `S ∘ₗ T - T ∘ₗ S`. -/
theorem cornerOp_lieBracket {V : Type*} [NeZero n] [AddCommGroup V] [Module ℂ V]
    (S T : (Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) :
    cornerOp n (S ∘ₗ T - T ∘ₗ S) =
      cornerOp n S ∘ₗ cornerOp n T - cornerOp n T ∘ₗ cornerOp n S := by
  simpa using cornerOp_deformedBracket (n := n) 1 1 S T

/-- Commutative representation diagram (`lines 368–370`): for any family `ρ : 𝔤 → End_ℂ(V)`,
defining `τ := G ∘ ρ` satisfies `F ∘ τ = ρ` and preserves compositions, Lie brackets, and
`q`-deformed brackets (including the symmetric `q`-commutator). -/
theorem moritaRep_diagram {𝔤 V : Type*} [NeZero n] [AddCommGroup V] [Module ℂ V]
    (ρ : 𝔤 → (V →ₗ[ℂ] V)) :
    let τ : 𝔤 → ((Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) :=
      fun x ↦ (ρ x).mapMatrixModule (Fin n)
    (∀ x : 𝔤, cornerOp n (τ x) = ρ x) ∧
    (∀ x y : 𝔤, τ x ∘ₗ τ y = (ρ x ∘ₗ ρ y).mapMatrixModule (Fin n)) ∧
    (∀ x y : 𝔤, τ x ∘ₗ τ y - τ y ∘ₗ τ x = (ρ x ∘ₗ ρ y - ρ y ∘ₗ ρ x).mapMatrixModule (Fin n)) ∧
    (∀ (ω : ℝ) (x y : 𝔤),
      Complex.exp (Complex.I * (ω : ℂ) / 2) • (τ x ∘ₗ τ y) -
        Complex.exp (-(Complex.I * (ω : ℂ) / 2)) • (τ y ∘ₗ τ x) =
      (Complex.exp (Complex.I * (ω : ℂ) / 2) • (ρ x ∘ₗ ρ y) -
        Complex.exp (-(Complex.I * (ω : ℂ) / 2)) • (ρ y ∘ₗ ρ x)).mapMatrixModule (Fin n)) := by
  intro τ
  refine ⟨fun x ↦ cornerOp_mapMatrixModule (ρ x),
    fun x y ↦ (LinearMap.mapMatrixModule_comp (ρ y) (ρ x)).symm,
    fun x y ↦ (mapMatrixModule_lieBracket (ρ x) (ρ y)).symm,
    fun ω x y ↦ (mapMatrixModule_deformedBracket
      (Complex.exp (Complex.I * (ω : ℂ) / 2))
      (Complex.exp (-(Complex.I * (ω : ℂ) / 2))) (ρ x) (ρ y)).symm⟩

/-- Unitary/self-adjoint compatibility on the representation diagram (`lines 368–370`):
`τ = G ∘ ρ` maps symmetric operators to self-adjoint $M_n(\mathbb{C})$-operators and unitary
operators (`V ≃ₗᵢ[ℂ] V`) to unitary $M_n(\mathbb{C})$-operators inverting under `F`. -/
theorem moritaRep_unitary_diagram {𝔤 V : Type*} [NeZero n]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : 𝔤 → (V →ₗ[ℂ] V)) :
    let τ : 𝔤 → ((Fin n → V) →ₗ[Matrix (Fin n) (Fin n) ℂ] (Fin n → V)) :=
      fun x ↦ (ρ x).mapMatrixModule (Fin n)
    (∀ x : 𝔤, (ρ x).IsSymmetric → IsMatSelfAdjoint (n := n) (τ x)) ∧
    (∀ U : V ≃ₗᵢ[ℂ] V,
      IsMatUnitary (n := n) (U.toLinearEquiv.toLinearMap.mapMatrixModule (Fin n)) ∧
      cornerOp n (U.toLinearEquiv.toLinearMap.mapMatrixModule (Fin n)) =
        U.toLinearEquiv.toLinearMap) := by
  intro τ
  exact ⟨fun x hx ↦ (isMatSelfAdjoint_mapMatrixModule_iff (ρ x)).mpr hx,
    fun U ↦ ⟨isMatUnitary_mapMatrixModule_of_linearIsometryEquiv U,
      cornerOp_mapMatrixModule U.toLinearEquiv.toLinearMap⟩⟩

end RepresentationDiagram

end Papers.arxiv_2510_25948

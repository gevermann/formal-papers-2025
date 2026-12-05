module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdenacer Makhlouf, Andrés
   Pérez-Rodríguez, "On formal deformations and degenerations of evolution algebras",
   arXiv:2512.07002, https://arxiv.org/abs/2512.07002v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Polynomial

/-!
# Core Carriers for Formal Degenerations and Low-Dimensional Classifications

Core definitions and structure-matrix families from Sections 2, 4.1, and 5 of Makhlouf and
Pérez-Rodríguez (`arXiv:2512.07002v1`) formalized under standard Lean axioms:

- **Natural basis changes and structure-matrix action**: `entrySq`, `basisChangeMatrix`,
  `IsNaturalBasisChange`, `basisOfGL`, `structureMatrix_basisOfGL`, and `basisChangeAlgEquiv`.
- **Formal and transitive evolution degenerations**: `MatrixDegeneratesTo`, `continuousOn_gl_iff`,
  `FormalDegeneration` ($\mu \to \lambda$), `IsNilpotentEvoAlg` ($\mathcal{N}_n(\mathbb{K})$),
  `TransitiveDegeneration`, `TransitiveDegenerationNilpotent` ($\mu \rightsquigarrow \lambda$),
  and `IsRigidInNilpotent`.
- **Laurent basis-change families**: `LaurentBasisChange`, `LaurentBasisChange.matrixDegeneratesTo`,
  `diagGL`, `diagMonomialGL`, `diagLaurent`, `rowLowerGL`, `rowLowerMonomialGL`, and
  `rowLowerLaurent`.
- **Table 1 and Table 2 canonical matrices**: `mu1_1`, `mu2_1`, `mu2_2`, `mu3` (`Fin 4`), `mu4`
  (`Fin 12`), and `matE1`–`matE6`.

## Main declarations

- `Papers.arxiv_2512_07002.entrySq`,
  `Papers.arxiv_2512_07002.basisChangeMatrix`,
  `Papers.arxiv_2512_07002.IsNaturalBasisChange`,
  `Papers.arxiv_2512_07002.structureMatrix_basisOfGL`,
  `Papers.arxiv_2512_07002.basisChangeAlgEquiv`
- `Papers.arxiv_2512_07002.MatrixDegeneratesTo`,
  `Papers.arxiv_2512_07002.continuousOn_gl_iff`,
  `Papers.arxiv_2512_07002.FormalDegeneration`,
  `Papers.arxiv_2512_07002.IsNilpotentEvoAlg`,
  `Papers.arxiv_2512_07002.TransitiveDegeneration`,
  `Papers.arxiv_2512_07002.TransitiveDegenerationNilpotent`,
  `Papers.arxiv_2512_07002.transitiveDegenerationNilpotent_iff_transitiveDegeneration`,
  `Papers.arxiv_2512_07002.IsRigidInNilpotent`
- `Papers.arxiv_2512_07002.LaurentBasisChange`,
  `Papers.arxiv_2512_07002.LaurentBasisChange.matrixDegeneratesTo`,
  `Papers.arxiv_2512_07002.diagLaurent`,
  `Papers.arxiv_2512_07002.rowLowerLaurent`
- `Papers.arxiv_2512_07002.mu1_1`,
  `Papers.arxiv_2512_07002.mu2_1`,
  `Papers.arxiv_2512_07002.mu2_2`,
  `Papers.arxiv_2512_07002.mu3`,
  `Papers.arxiv_2512_07002.mu4`,
  `Papers.arxiv_2512_07002.matE1`–`Papers.arxiv_2512_07002.matE6`

## Source correspondence

- `deformation_evolution.tex` (`arXiv:2512.07002v1`):
  - Table 1 (`\label{table:clas_nilp}`, lines 226–260): `mu1_1`, `mu2_1`, `mu2_2`, `mu3`, `mu4`.
  - Table 2 (`\label{table:inf_def}`, lines 524–604): `matE1`–`matE6`.
  - Definition 5.1 & Remark 5.2 (lines 649–659): `IsNaturalBasisChange`, `entrySq`,
    `basisChangeMatrix`, `structureMatrix_basisOfGL`, `basisChangeAlgEquiv`.
  - Definition 5.3 & Remark 5.4 (`\label{rem:(2)}`, lines 661–674): `MatrixDegeneratesTo`,
    `continuousOn_gl_iff`, `FormalDegeneration`, `LaurentBasisChange`.
  - Definition 5.10, Corollary 5.13, & Corollary 5.17 (lines 794–797, 836, 918):
    `TransitiveDegeneration`, `TransitiveDegenerationNilpotent`, `IsRigidInNilpotent`.
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2512_07002

open EvolutionAlgebra

/-! ### 1. Natural basis changes and structure-matrix transformation -/

section BasisChange

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Hadamard entrywise square $A^{(2)} = (a_{ij}^2)$ of a matrix (Remark 5.2). -/
def entrySq {ι κ S : Type*} [Mul S] (A : Matrix ι κ S) : Matrix ι κ S :=
  Matrix.of fun i j ↦ A i j * A i j

@[simp, grind =] theorem entrySq_apply {ι κ S : Type*} [Mul S] (A : Matrix ι κ S) (i : ι)
    (j : κ) : entrySq A i j = A i j * A i j := by
  simp [entrySq]

/-- Structure matrix $(g M^T (g^{-1})^{(2)})^T$ of $g \cdot \mu$ relative to a natural basis
change $g \in \mathrm{GL}_n(R)$ (Definition 5.1 and Remark 5.2). -/
noncomputable def basisChangeMatrix (M : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  ((g : Matrix (Fin n) (Fin n) R) * M.transpose *
    entrySq (↑(g⁻¹) : Matrix (Fin n) (Fin n) R)).transpose

@[simp] theorem basisChangeMatrix_transpose (M : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R) :
    (basisChangeMatrix M g).transpose =
      (g : Matrix (Fin n) (Fin n) R) * M.transpose *
        entrySq (↑(g⁻¹) : Matrix (Fin n) (Fin n) R) := by
  simp [basisChangeMatrix]

@[simp] theorem basisChangeMatrix_apply (M : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R)
    (i j : Fin n) :
    basisChangeMatrix M g i j =
      ∑ k : Fin n, ∑ m : Fin n,
        (g : Matrix (Fin n) (Fin n) R) j m * M k m *
          ((↑(g⁻¹) : Matrix (Fin n) (Fin n) R) k i *
            (↑(g⁻¹) : Matrix (Fin n) (Fin n) R) k i) := by
  simp only [basisChangeMatrix, Matrix.transpose_apply, Matrix.mul_apply, entrySq_apply,
    Finset.sum_mul]

/-- A nonsingular matrix $g \in \mathrm{GL}_n(R)$ defines a natural basis change of `OfMatrix M`
if the transformed basis vectors $f_i = g^{-1} e_i$ satisfy $\mu(f_i, f_j) = 0$ for all $i \ne j$
(Definition 5.1). -/
def IsNaturalBasisChange (M : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ m : Fin n,
    ∑ k : Fin n, M k m *
      ((↑(g⁻¹) : Matrix (Fin n) (Fin n) R) k i *
        (↑(g⁻¹) : Matrix (Fin n) (Fin n) R) k j) = 0

theorem isNaturalBasisChange_iff (M : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R) :
    IsNaturalBasisChange M g ↔
      ∀ i j : Fin n, i ≠ j → ∀ m : Fin n,
        ∑ k : Fin n, M k m *
          ((↑(g⁻¹) : Matrix (Fin n) (Fin n) R) k i *
            (↑(g⁻¹) : Matrix (Fin n) (Fin n) R) k j) = 0 := Iff.rfl

/-- Identity matrix $1 \in \mathrm{GL}_n(R)$ is always a natural basis change. -/
theorem isNaturalBasisChange_one (M : Matrix (Fin n) (Fin n) R) :
    IsNaturalBasisChange M 1 := fun i j hij m ↦ by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; simp [hij]
  · simp [Matrix.one_apply, hki]

@[simp] theorem basisChangeMatrix_one (M : Matrix (Fin n) (Fin n) R) :
    basisChangeMatrix M 1 = M := by
  ext i j
  have hsq : entrySq (1 : Matrix (Fin n) (Fin n) R) = 1 := by
    ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
  simp [basisChangeMatrix, hsq]

private noncomputable def glLinearMap (M A : Matrix (Fin n) (Fin n) R) :
    OfMatrix M →ₗ[R] OfMatrix M :=
  (ofMatrixEquiv M).symm.toLinearMap.comp ((Matrix.toLin' A).comp (ofMatrixEquiv M).toLinearMap)

private theorem glLinearMap_comp (M A B : Matrix (Fin n) (Fin n) R) :
    (glLinearMap M A).comp (glLinearMap M B) = glLinearMap M (A * B) := by
  ext v
  rw [glLinearMap, glLinearMap, glLinearMap, Matrix.toLin'_mul]
  rfl

private theorem glLinearMap_one (M : Matrix (Fin n) (Fin n) R) :
    glLinearMap M 1 = LinearMap.id := by
  ext v
  rw [glLinearMap, Matrix.toLin'_one]
  rfl

private noncomputable def glLinearEquiv (M : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R) :
    OfMatrix M ≃ₗ[R] OfMatrix M :=
  LinearEquiv.ofLinearMap
    (glLinearMap M (↑(g⁻¹) : Matrix (Fin n) (Fin n) R))
    (glLinearMap M (g : Matrix (Fin n) (Fin n) R))
    (by rw [glLinearMap_comp, Units.inv_mul, glLinearMap_one])
    (by rw [glLinearMap_comp, Units.mul_inv, glLinearMap_one])

@[simp] private theorem glLinearEquiv_apply (M : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R)
    (v : OfMatrix M) (k : Fin n) :
    glLinearEquiv M g v k = ∑ m : Fin n, (↑(g⁻¹) : Matrix (Fin n) (Fin n) R) k m * v m :=
  rfl

@[simp] private theorem glLinearEquiv_symm_apply (M : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R)
    (v : OfMatrix M) (k : Fin n) :
    (glLinearEquiv M g).symm v k = ∑ m : Fin n, (g : Matrix (Fin n) (Fin n) R) k m * v m :=
  rfl

@[simp] theorem stdBasis_repr_apply (M : Matrix (Fin n) (Fin n) R) (x : OfMatrix M)
    (j : Fin n) : (stdBasis M).repr x j = x j := by
  have hx := congrArg (fun y : OfMatrix M ↦ y j) ((stdBasis M).sum_repr x)
  rw [ofMatrix_sum_apply] at hx
  simp only [ofMatrix_smul_apply, stdBasis_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hx
  exact hx

/-- Basis $B' = \{f_1, \dots, f_n\}$ of `OfMatrix M` whose coordinates in `stdBasis M` are the
columns of $g^{-1}$. -/
noncomputable def basisOfGL (M : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R) :
    Module.Basis (Fin n) R (OfMatrix M) :=
  (stdBasis M).map (glLinearEquiv M g)

@[simp] theorem basisOfGL_apply_coord (M : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R)
    (i k : Fin n) :
    basisOfGL M g i k = (↑(g⁻¹) : Matrix (Fin n) (Fin n) R) k i := by
  rw [basisOfGL, Module.Basis.map_apply, glLinearEquiv_apply, Finset.sum_eq_single i]
  · simp
  · intro m _ hmi; simp [hmi]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp] theorem basisOfGL_repr_apply (M : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R)
    (x : OfMatrix M) (j : Fin n) :
    (basisOfGL M g).repr x j = ∑ m : Fin n, (g : Matrix (Fin n) (Fin n) R) j m * x m := by
  simp [basisOfGL]

/-- `basisOfGL M g` is a natural basis of `OfMatrix M` if and only if `IsNaturalBasisChange M g`
holds (Definition 5.1). -/
theorem isNaturalBasis_basisOfGL_iff (M : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R) :
    IsNaturalBasis (basisOfGL M g) ↔ IsNaturalBasisChange M g := by
  constructor
  · intro hb i j hij m
    have h0 : (basisOfGL M g i * basisOfGL M g j) m = 0 := by
      rw [hb i j hij, ofMatrix_zero_apply]
    rwa [ofMatrix_mul_apply,
      show (∑ k, M k m * (basisOfGL M g i k * basisOfGL M g j k)) =
        ∑ k, M k m * ((↑(g⁻¹) : Matrix (Fin n) (Fin n) R) k i *
          (↑(g⁻¹) : Matrix (Fin n) (Fin n) R) k j) by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [basisOfGL_apply_coord, basisOfGL_apply_coord]] at h0
  · intro hg i j hij
    refine funext fun m ↦ ?_
    rw [ofMatrix_mul_apply, ofMatrix_zero_apply]
    simpa [basisOfGL_apply_coord] using hg i j hij m

/-- Structure matrix of `OfMatrix M` relative to `basisOfGL M g` equals `basisChangeMatrix M g`
(Remark 5.2). -/
@[simp] theorem structureMatrix_basisOfGL (M : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R) :
    structureMatrix (basisOfGL M g) = basisChangeMatrix M g := by
  ext i j
  simp only [structureMatrix_apply, basisOfGL_repr_apply, ofMatrix_mul_apply,
    basisOfGL_apply_coord, basisChangeMatrix_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Every natural basis change $g \in \mathrm{GL}_n(R)$ induces a non-unital $R$-algebra
isomorphism `OfMatrix M ≃ₙₐ[R] OfMatrix (basisChangeMatrix M g)` (Remark 5.4(1)). -/
noncomputable def basisChangeAlgEquiv (M : Matrix (Fin n) (Fin n) R) (g : GL (Fin n) R)
    (hg : IsNaturalBasisChange M g) :
    OfMatrix M ≃ₙₐ[R] OfMatrix (basisChangeMatrix M g) :=
  structureMatrix_basisOfGL M g ▸
    equivOfMatrix (basisOfGL M g) ((isNaturalBasis_basisOfGL_iff M g).mpr hg)

end BasisChange

section CongruenceHelpers

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Isomorphic non-associative $K$-algebras have equal square dimensions. -/
theorem finrank_squareSubmodule_congr {K C D : Type*} [Field K]
    [NonUnitalNonAssocRing C] [Module K C] [NonUnitalNonAssocRing D] [Module K D]
    (e : C ≃ₙₐ[K] D) :
    Module.finrank K (NonAssocAlgebra.squareSubmodule K C) =
      Module.finrank K (NonAssocAlgebra.squareSubmodule K D) := by
  rw [← NonAssocAlgebra.squareSubmodule_map e]
  exact (LinearEquiv.finrank_map_eq (NonAssocAlgebra.toLinearEquiv e) _).symm

/-- Isomorphic non-associative $K$-algebras have equal derivation Lie algebra dimensions. -/
theorem finrank_derivation_congr {K C D : Type*} [Field K]
    [NonUnitalNonAssocRing C] [Module K C] [IsScalarTower K C C] [SMulCommClass K C C]
    [NonUnitalNonAssocRing D] [Module K D] [IsScalarTower K D D] [SMulCommClass K D D]
    (e : C ≃ₙₐ[K] D) :
    Module.finrank K (TauCeti.derivationLieAlgebra K C) =
      Module.finrank K (TauCeti.derivationLieAlgebra K D) :=
  (TauCeti.derivationLieAlgebraCongr (NonAssocAlgebra.toLinearEquiv e)
    (fun x y ↦ map_mul e x y)).toLinearEquiv.finrank_eq

end CongruenceHelpers

/-! ### 2. Formal evolution degenerations and transitive degenerations -/

section Degenerations

/-- Concrete matrix-level degeneration: $M$ degenerates to $L$ via a family $g \colon \mathbb{R}
\to \mathrm{GL}_n(K)$ that is continuous on $(0, 1]$, defines a natural basis change of $M$ on
$(0, 1]$, and satisfies $\lim_{t \to 0^+} (g_t \cdot M) = L$ (Definition 5.3). -/
def MatrixDegeneratesTo {n : ℕ} {K : Type*} [RCLike K]
    (M L : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ g : ℝ → GL (Fin n) K,
    ContinuousOn (fun t ↦ (g t : Matrix (Fin n) (Fin n) K)) (Set.Ioc 0 1) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) 1, IsNaturalBasisChange M (g t)) ∧
    Filter.Tendsto (fun t ↦ basisChangeMatrix M (g t))
      (nhdsWithin 0 (Set.Ioc 0 1)) (nhds L)

theorem matrixDegeneratesTo_iff {n : ℕ} {K : Type*} [RCLike K]
    (M L : Matrix (Fin n) (Fin n) K) :
    MatrixDegeneratesTo M L ↔
      ∃ g : ℝ → GL (Fin n) K,
        ContinuousOn (fun t ↦ (g t : Matrix (Fin n) (Fin n) K)) (Set.Ioc 0 1) ∧
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, IsNaturalBasisChange M (g t)) ∧
        Filter.Tendsto (fun t ↦ basisChangeMatrix M (g t))
          (nhdsWithin 0 (Set.Ioc 0 1)) (nhds L) := Iff.rfl

theorem MatrixDegeneratesTo.refl {n : ℕ} {K : Type*} [RCLike K]
    (M : Matrix (Fin n) (Fin n) K) : MatrixDegeneratesTo M M :=
  ⟨fun _ ↦ 1, continuousOn_const, fun _ _ ↦ isNaturalBasisChange_one M, by
    simp only [basisChangeMatrix_one]
    exact tendsto_const_nhds⟩

/-- The natural coercion `GL (Fin n) K → Matrix (Fin n) (Fin n) K` is a topological embedding,
confirming `MatrixDegeneratesTo` matches continuous maps `g : ℝ → GL (Fin n) K` on `(0, 1]`. -/
theorem continuousOn_gl_iff {n : ℕ} {K : Type*} [RCLike K]
    (g : ℝ → GL (Fin n) K) (s : Set ℝ) :
    ContinuousOn (fun t ↦ (g t : Matrix (Fin n) (Fin n) K)) s ↔ ContinuousOn g s := by
  have hemb : Topology.IsEmbedding
      (Units.val : GL (Fin n) K → Matrix (Fin n) (Fin n) K) := by
    refine Units.isEmbedding_val_mk'
      (f := fun A : Matrix (Fin n) (Fin n) K ↦ A.det⁻¹ • A.adjugate) ?_ fun u ↦ ?_
    · refine (continuous_id.matrix_det.continuousOn.inv₀ fun A hA ↦ ?_).smul
        continuous_id.matrix_adjugate.continuousOn
      rcases hA with ⟨v, rfl⟩
      exact Matrix.det_ne_zero_of_right_inverse (Units.mul_inv v)
    · set A : Matrix (Fin n) (Fin n) K := ↑u
      have hdet : A.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse (Units.mul_inv u)
      have hmul : A * (A.det⁻¹ • A.adjugate) = 1 := by
        rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
      have h := congrArg ((↑u⁻¹ : Matrix (Fin n) (Fin n) K) * ·) hmul
      rwa [← mul_assoc, Units.inv_mul, one_mul, mul_one] at h
  exact (hemb.continuousOn_iff (f := g) (s := s)).symm

/-- Basis-independent formal evolution degeneration $\mu \to \lambda$ between finite-dimensional
evolution $K$-algebras $A$ and $B$ (Definition 5.3 and Remark 5.4(3)). -/
def FormalDegeneration (K A B : Type*) [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] : Prop :=
  ∃ (n : ℕ) (bA : Module.Basis (Fin n) K A) (bB : Module.Basis (Fin n) K B),
    IsNaturalBasis bA ∧ IsNaturalBasis bB ∧
      MatrixDegeneratesTo (structureMatrix bA) (structureMatrix bB)

theorem formalDegeneration_iff (K A B : Type*) [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] :
    FormalDegeneration K A B ↔
      ∃ (n : ℕ) (bA : Module.Basis (Fin n) K A) (bB : Module.Basis (Fin n) K B),
        IsNaturalBasis bA ∧ IsNaturalBasis bB ∧
          MatrixDegeneratesTo (structureMatrix bA) (structureMatrix bB) := Iff.rfl

theorem MatrixDegeneratesTo.formalDegeneration {n : ℕ} {K : Type*} [RCLike K]
    {M L : Matrix (Fin n) (Fin n) K} (h : MatrixDegeneratesTo M L) :
    FormalDegeneration K (OfMatrix M) (OfMatrix L) :=
  ⟨n, stdBasis M, stdBasis L, isNaturalBasis_stdBasis M, isNaturalBasis_stdBasis L, by
    simpa [structureMatrix_stdBasis] using h⟩

theorem FormalDegeneration.refl_of_basis {n : ℕ} {K A : Type*} [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A]
    (b : Module.Basis (Fin n) K A) (hb : IsNaturalBasis b) :
    FormalDegeneration K A A :=
  ⟨n, b, b, hb, hb, MatrixDegeneratesTo.refl (structureMatrix b)⟩

private theorem structureMatrix_map_algEquiv {n : ℕ} {K C C' : Type*} [Field K]
    [NonUnitalNonAssocRing C] [Module K C] [NonUnitalNonAssocRing C'] [Module K C']
    (b : Module.Basis (Fin n) K C) (e : C ≃ₙₐ[K] C') :
    structureMatrix (b.map (NonAssocAlgebra.toLinearEquiv e)) = structureMatrix b := by
  ext i j
  rw [structureMatrix_apply, structureMatrix_apply, Module.Basis.map_apply, Module.Basis.map_repr,
    LinearEquiv.trans_apply, NonAssocAlgebra.toLinearEquiv_apply, ← map_mul e]
  congr 2
  exact e.symm_apply_apply (b i * b i)

theorem FormalDegeneration.congr {K A A' B B' : Type*} [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing A'] [Module K A']
    [NonUnitalNonAssocRing B] [Module K B]
    [NonUnitalNonAssocRing B'] [Module K B']
    (eA : A ≃ₙₐ[K] A') (eB : B ≃ₙₐ[K] B') :
    FormalDegeneration K A B ↔ FormalDegeneration K A' B' := by
  constructor
  · rintro ⟨n, bA, bB, hbA, hbB, hdeg⟩
    refine ⟨n, bA.map (NonAssocAlgebra.toLinearEquiv eA),
      bB.map (NonAssocAlgebra.toLinearEquiv eB), hbA.map eA, hbB.map eB, ?_⟩
    rwa [structureMatrix_map_algEquiv, structureMatrix_map_algEquiv]
  · rintro ⟨n, bA', bB', hbA', hbB', hdeg⟩
    refine ⟨n, bA'.map (NonAssocAlgebra.toLinearEquiv eA.symm),
      bB'.map (NonAssocAlgebra.toLinearEquiv eB.symm), hbA'.map eA.symm, hbB'.map eB.symm, ?_⟩
    rwa [structureMatrix_map_algEquiv, structureMatrix_map_algEquiv]

/-- Membership in the family $\mathcal{N}_n(K)$ of $n$-dimensional nilpotent evolution algebras
over $K$ (Section 2, line 223). -/
def IsNilpotentEvoAlg (K : Type*) (n : ℕ) (A : Type*) [Field K]
    [NonUnitalNonAssocRing A] [Module K A] : Prop :=
  IsEvolutionAlgebra K A ∧ FiniteDimensional K A ∧ Module.finrank K A = n ∧
    NonAssocAlgebra.IsNilpotent K A

theorem isNilpotentEvoAlg_iff (K : Type*) (n : ℕ) (A : Type*) [Field K]
    [NonUnitalNonAssocRing A] [Module K A] :
    IsNilpotentEvoAlg K n A ↔
      IsEvolutionAlgebra K A ∧ FiniteDimensional K A ∧ Module.finrank K A = n ∧
        NonAssocAlgebra.IsNilpotent K A := Iff.rfl

theorem isNilpotentEvoAlg_ofMatrix_iff {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    IsNilpotentEvoAlg K n (OfMatrix M) ↔ NonAssocAlgebra.IsNilpotent K (OfMatrix M) := by
  refine ⟨fun h ↦ h.2.2.2, fun hnil ↦ ⟨isEvolutionAlgebra_ofMatrix M,
    Module.Finite.of_basis (stdBasis M), finrank_ofMatrix M |>.trans (Fintype.card_fin n),
    hnil⟩⟩

/-- General transitive degeneration $\mu \rightsquigarrow \lambda$ among an arbitrary family
$\mathcal{F}$ of $n$-dimensional evolution algebras over $K$ (Definition 5.10): existence of a
finite chain $\mu \cong \mu_0 \to \mu_1 \to \dots \to \mu_k \cong \lambda$ with every
intermediate evolution algebra $\mu_i$ belonging to $\mathcal{F}$. -/
def TransitiveDegeneration (K : Type*) {n : ℕ} (F : Matrix (Fin n) (Fin n) K → Prop)
    (A B : Type*) [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] : Prop :=
  IsEvolutionAlgebra K A ∧ FiniteDimensional K A ∧ Module.finrank K A = n ∧
    IsEvolutionAlgebra K B ∧ FiniteDimensional K B ∧ Module.finrank K B = n ∧
    ∃ (k : ℕ) (seq : Fin (k + 1) → Matrix (Fin n) (Fin n) K),
      (∀ i, F (seq i)) ∧
      Nonempty (A ≃ₙₐ[K] OfMatrix (seq 0)) ∧
      Nonempty (B ≃ₙₐ[K] OfMatrix (seq (Fin.last k))) ∧
      ∀ i : Fin k,
        FormalDegeneration K (OfMatrix (seq i.castSucc)) (OfMatrix (seq i.succ))

theorem transitiveDegeneration_iff (K : Type*) {n : ℕ} (F : Matrix (Fin n) (Fin n) K → Prop)
    (A B : Type*) [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] :
    TransitiveDegeneration K F A B ↔
      IsEvolutionAlgebra K A ∧ FiniteDimensional K A ∧ Module.finrank K A = n ∧
        IsEvolutionAlgebra K B ∧ FiniteDimensional K B ∧ Module.finrank K B = n ∧
        ∃ (k : ℕ) (seq : Fin (k + 1) → Matrix (Fin n) (Fin n) K),
          (∀ i, F (seq i)) ∧
          Nonempty (A ≃ₙₐ[K] OfMatrix (seq 0)) ∧
          Nonempty (B ≃ₙₐ[K] OfMatrix (seq (Fin.last k))) ∧
          ∀ i : Fin k,
            FormalDegeneration K (OfMatrix (seq i.castSucc)) (OfMatrix (seq i.succ)) :=
  Iff.rfl

/-- Transitive degeneration $\mu \rightsquigarrow \lambda$ among $\mathcal{N}_n(K)$
(Definition 5.10): existence of a finite chain $\mu \cong \mu_0 \to \mu_1 \to \dots \to \mu_k
\cong \lambda$ with every intermediate evolution algebra $\mu_i$ in $\mathcal{N}_n(K)$. -/
def TransitiveDegenerationNilpotent (K : Type*) (n : ℕ) (A B : Type*) [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] : Prop :=
  IsNilpotentEvoAlg K n A ∧ IsNilpotentEvoAlg K n B ∧
    ∃ (k : ℕ) (seq : Fin (k + 1) → Matrix (Fin n) (Fin n) K),
      (∀ i : Fin (k + 1), NonAssocAlgebra.IsNilpotent K (OfMatrix (seq i))) ∧
      Nonempty (A ≃ₙₐ[K] OfMatrix (seq 0)) ∧
      Nonempty (B ≃ₙₐ[K] OfMatrix (seq (Fin.last k))) ∧
      ∀ i : Fin k,
        FormalDegeneration K (OfMatrix (seq i.castSucc)) (OfMatrix (seq i.succ))

theorem transitiveDegenerationNilpotent_iff (K : Type*) (n : ℕ) (A B : Type*) [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] :
    TransitiveDegenerationNilpotent K n A B ↔
      IsNilpotentEvoAlg K n A ∧ IsNilpotentEvoAlg K n B ∧
        ∃ (k : ℕ) (seq : Fin (k + 1) → Matrix (Fin n) (Fin n) K),
          (∀ i : Fin (k + 1), NonAssocAlgebra.IsNilpotent K (OfMatrix (seq i))) ∧
          Nonempty (A ≃ₙₐ[K] OfMatrix (seq 0)) ∧
          Nonempty (B ≃ₙₐ[K] OfMatrix (seq (Fin.last k))) ∧
          ∀ i : Fin k,
            FormalDegeneration K (OfMatrix (seq i.castSucc)) (OfMatrix (seq i.succ)) := Iff.rfl

/-- `TransitiveDegenerationNilpotent` coincides with `TransitiveDegeneration` specialized to the
nilpotent family `fun M ↦ NonAssocAlgebra.IsNilpotent K (OfMatrix M)`. -/
theorem transitiveDegenerationNilpotent_iff_transitiveDegeneration
    (K : Type*) (n : ℕ) (A B : Type*) [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] :
    TransitiveDegenerationNilpotent K n A B ↔
      TransitiveDegeneration K
        (fun M : Matrix (Fin n) (Fin n) K ↦ NonAssocAlgebra.IsNilpotent K (OfMatrix M))
        A B := by
  constructor
  · rintro ⟨⟨hAevo, hAfin, hArank, _⟩, ⟨hBevo, hBfin, hBrank, _⟩,
      k, seq, hnil, h0, hlast, hsteps⟩
    exact ⟨hAevo, hAfin, hArank, hBevo, hBfin, hBrank, k, seq, hnil, h0, hlast, hsteps⟩
  · rintro ⟨hAevo, hAfin, hArank, hBevo, hBfin, hBrank,
      k, seq, hnil, ⟨eA⟩, ⟨eB⟩, hsteps⟩
    exact ⟨⟨hAevo, hAfin, hArank, (NonAssocAlgebra.isNilpotent_congr eA).mpr (hnil 0)⟩,
      ⟨hBevo, hBfin, hBrank, (NonAssocAlgebra.isNilpotent_congr eB).mpr (hnil (Fin.last k))⟩,
      k, seq, hnil, ⟨eA⟩, ⟨eB⟩, hsteps⟩

/-- Every direct degeneration $\mu \to \lambda$ inside $\mathcal{N}_n(K)$ is a transitive
degeneration $\mu \rightsquigarrow \lambda$. -/
theorem FormalDegeneration.transitiveDegenerationNilpotent {K A B : Type*} {n : ℕ} [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (hA : IsNilpotentEvoAlg K n A) (hB : IsNilpotentEvoAlg K n B)
    (hdeg : FormalDegeneration K A B) :
    TransitiveDegenerationNilpotent K n A B := by
  obtain ⟨m, bA, bB, hbA, hbB, hmdeg⟩ := hdeg
  have hm : m = n := by
    have := Module.finrank_eq_card_basis bA
    rw [hA.2.2.1, Fintype.card_fin] at this
    exact this.symm
  subst hm
  refine ⟨hA, hB, 1, ![structureMatrix bA, structureMatrix bB], ?_, ⟨equivOfMatrix bA hbA⟩,
    ⟨equivOfMatrix bB hbB⟩, ?_⟩
  · intro i
    fin_cases i
    · exact (NonAssocAlgebra.isNilpotent_congr (equivOfMatrix bA hbA)).mp hA.2.2.2
    · exact (NonAssocAlgebra.isNilpotent_congr (equivOfMatrix bB hbB)).mp hB.2.2.2
  · intro i
    fin_cases i
    exact hmdeg.formalDegeneration

private theorem formalDegeneration_ofMatrix_of_eq {n : ℕ} {K : Type*} [RCLike K]
    {M₁ M₂ L₁ L₂ : Matrix (Fin n) (Fin n) K} (hM : M₁ = M₂) (hL : L₁ = L₂)
    (h : FormalDegeneration K (OfMatrix M₂) (OfMatrix L₂)) :
    FormalDegeneration K (OfMatrix M₁) (OfMatrix L₁) := by
  subst hM; subst hL; exact h

private theorem isNilpotent_ofMatrix_of_eq {n : ℕ} {K : Type*} [Field K]
    {M₁ M₂ : Matrix (Fin n) (Fin n) K} (hM : M₁ = M₂)
    (h : NonAssocAlgebra.IsNilpotent K (OfMatrix M₂)) :
    NonAssocAlgebra.IsNilpotent K (OfMatrix M₁) := by
  subst hM; exact h

private def algEquivOfMatrixOfEq {n : ℕ} {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] {M₁ M₂ : Matrix (Fin n) (Fin n) K} (hM : M₁ = M₂)
    (e : A ≃ₙₐ[K] OfMatrix M₂) : A ≃ₙₐ[K] OfMatrix M₁ :=
  hM ▸ e

/-- Transitivity of `TransitiveDegenerationNilpotent`. -/
theorem TransitiveDegenerationNilpotent.trans {K A B C : Type*} {n : ℕ} [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B]
    [NonUnitalNonAssocRing C] [Module K C]
    (hAB : TransitiveDegenerationNilpotent K n A B)
    (hBC : TransitiveDegenerationNilpotent K n B C) :
    TransitiveDegenerationNilpotent K n A C := by
  obtain ⟨hA, _, k₁, s₁, hnil₁, ⟨eA⟩, ⟨eB₁⟩, hstep₁⟩ := hAB
  obtain ⟨_, hC, k₂, s₂, hnil₂, ⟨eB₂⟩, ⟨eC⟩, hstep₂⟩ := hBC
  let seq : Fin (k₁ + k₂ + 2) → Matrix (Fin n) (Fin n) K := fun i ↦
    if h : i.val ≤ k₁ then s₁ ⟨i.val, by omega⟩
    else s₂ ⟨i.val - (k₁ + 1), by omega⟩
  have h0 : seq 0 = s₁ 0 := by simp [seq]
  have hlast : seq (Fin.last (k₁ + k₂ + 1)) = s₂ (Fin.last k₂) := by
    have hnle : ¬ (Fin.last (k₁ + k₂ + 1)).val ≤ k₁ := by simp
    simp only [seq, hnle, ↓reduceDIte]
    congr 1; ext; simp
  refine ⟨hA, hC, k₁ + k₂ + 1, seq, fun i ↦ ?_, ⟨algEquivOfMatrixOfEq h0 eA⟩,
    ⟨algEquivOfMatrixOfEq hlast eC⟩, fun i ↦ ?_⟩
  · by_cases hi : i.val ≤ k₁
    · exact isNilpotent_ofMatrix_of_eq (by simp [seq, hi]) (hnil₁ ⟨i.val, by omega⟩)
    · exact isNilpotent_ofMatrix_of_eq (by simp [seq, hi]) (hnil₂ ⟨i.val - (k₁ + 1), by omega⟩)
  · by_cases hi : i.val < k₁
    · exact formalDegeneration_ofMatrix_of_eq
        (by simp only [seq, Fin.val_castSucc]; split_ifs <;> [rfl; omega])
        (by simp only [seq, Fin.val_succ]; split_ifs <;> [rfl; omega])
        (hstep₁ ⟨i.val, hi⟩)
    · by_cases heq : i.val = k₁
      · have h1 : seq i.castSucc = s₁ (Fin.last k₁) := by
          simp only [seq, Fin.val_castSucc, heq, le_refl, ↓reduceDIte]; rfl
        have h2 : seq i.succ = s₂ 0 := by
          simp only [seq, Fin.val_succ, heq]
          split_ifs
          · omega
          · congr 1; ext; simp
        refine formalDegeneration_ofMatrix_of_eq h1 h2 ?_
        exact (FormalDegeneration.congr (NonUnitalAlgEquiv.refl K _) (eB₁.symm.trans eB₂)).mp
          (MatrixDegeneratesTo.refl (s₁ (Fin.last k₁))).formalDegeneration
      · let j : Fin k₂ := ⟨i.val - (k₁ + 1), by omega⟩
        have h1 : seq i.castSucc = s₂ j.castSucc := by
          simp only [seq, Fin.val_castSucc]; split_ifs <;> [omega; rfl]
        have h2 : seq i.succ = s₂ j.succ := by
          simp only [seq, Fin.val_succ]
          split_ifs
          · omega
          · congr 1; ext; simp [j]; omega
        exact formalDegeneration_ofMatrix_of_eq h1 h2 (hstep₂ j)

/-- An algebra $B \in \mathcal{N}_n(K)$ is degeneration-rigid in $\mathcal{N}_n(K)$ (Corollaries
5.13 and 5.17) if it belongs to $\mathcal{N}_n(K)$ and no non-isomorphic member $A$ of
$\mathcal{N}_n(K)$ degenerates to $B$. -/
def IsRigidInNilpotent (K : Type*) (n : ℕ) (B : Type*) [RCLike K]
    [NonUnitalNonAssocRing B] [Module K B] : Prop :=
  IsNilpotentEvoAlg K n B ∧
    ∀ (M : Matrix (Fin n) (Fin n) K),
      NonAssocAlgebra.IsNilpotent K (OfMatrix M) →
      FormalDegeneration K (OfMatrix M) B →
      Nonempty (OfMatrix M ≃ₙₐ[K] B)

theorem isRigidInNilpotent_iff (K : Type*) (n : ℕ) (B : Type*) [RCLike K]
    [NonUnitalNonAssocRing B] [Module K B] :
    IsRigidInNilpotent K n B ↔
      IsNilpotentEvoAlg K n B ∧
        ∀ (M : Matrix (Fin n) (Fin n) K),
          NonAssocAlgebra.IsNilpotent K (OfMatrix M) →
          FormalDegeneration K (OfMatrix M) B →
          Nonempty (OfMatrix M ≃ₙₐ[K] B) := Iff.rfl

/-- Rigidity against single-step degenerations implies rigidity against arbitrary transitive
degeneration chains $\mu \rightsquigarrow B$ across independent universes. -/
theorem IsRigidInNilpotent.nonempty_algEquiv_of_transitive {K A B : Type*} {n : ℕ} [RCLike K]
    [NonUnitalNonAssocRing A] [Module K A] [NonUnitalNonAssocRing B] [Module K B]
    (hB : IsRigidInNilpotent K n B) (htrans : TransitiveDegenerationNilpotent K n A B) :
    Nonempty (A ≃ₙₐ[K] B) := by
  obtain ⟨_, hrig⟩ := hB
  obtain ⟨_, _, k, seq, hnil, ⟨eA⟩, ⟨eB⟩, hsteps⟩ := htrans
  suffices hchain : ∀ m : ℕ, (hm : m ≤ k) →
      Nonempty (OfMatrix (seq ⟨k - m, by omega⟩) ≃ₙₐ[K] B) by
    obtain ⟨e0⟩ := hchain k le_rfl
    have hseq0 : seq 0 = seq ⟨k - k, by omega⟩ := by congr 1; ext; simp
    exact ⟨eA.trans (algEquivOfMatrixOfEq hseq0 e0.symm).symm⟩
  intro m hm
  induction m with
  | zero =>
    exact ⟨(algEquivOfMatrixOfEq (by congr 1 : seq ⟨k - 0, by omega⟩ = _) eB).symm⟩
  | succ m ih =>
    obtain ⟨em⟩ := ih (by omega)
    exact hrig _ (hnil _) ((FormalDegeneration.congr (NonUnitalAlgEquiv.refl K _) em).mp
      (formalDegeneration_ofMatrix_of_eq rfl (by congr 1; ext; simp; omega)
        (hsteps ⟨k - (m + 1), by omega⟩)))

universe u in
/-- Rigidity in $\mathcal{N}_n(K)$ against single-step degenerations is equivalent to rigidity
against arbitrary transitive degeneration chains $\mu \rightsquigarrow \lambda$ in
$\mathcal{N}_n(K)$. -/
theorem isRigidInNilpotent_iff_transitive {K : Type u} {B : Type*} {n : ℕ} [RCLike K]
    [NonUnitalNonAssocRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B] :
    IsRigidInNilpotent K n B ↔
      IsNilpotentEvoAlg K n B ∧
        ∀ (A : Type u) [NonUnitalNonAssocRing A] [Module K A],
          TransitiveDegenerationNilpotent K n A B → Nonempty (A ≃ₙₐ[K] B) := by
  constructor
  · intro hB
    exact ⟨hB.1, fun A _ _ htrans ↦ hB.nonempty_algEquiv_of_transitive htrans⟩
  · rintro ⟨hB, htrans⟩
    refine ⟨hB, fun M hnil hdeg ↦ htrans (OfMatrix M) ?_⟩
    exact hdeg.transitiveDegenerationNilpotent
      ((isNilpotentEvoAlg_ofMatrix_iff M).mpr hnil) hB

end Degenerations

/-! ### 3. Laurent basis changes and diagonal / lower-row constructors -/

section LaurentDegenerations

/-- Invertible diagonal matrix $\mathrm{diag}(d_1, \dots, d_n) \in \mathrm{GL}_n(R)$. -/
def diagGL {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ) : GL (Fin n) R where
  val := Matrix.diagonal fun i ↦ (d i : R)
  inv := Matrix.diagonal fun i ↦ (((d i)⁻¹ : Rˣ) : R)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp] theorem coe_diagGL {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ) :
    (diagGL d : Matrix (Fin n) (Fin n) R) = Matrix.diagonal fun i ↦ (d i : R) := by
  simp [diagGL]
theorem coe_diagGL_inv {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ) :
    (↑((diagGL d)⁻¹) : Matrix (Fin n) (Fin n) R) =
      Matrix.diagonal fun i ↦ (((d i)⁻¹ : Rˣ) : R) := by
  simp [diagGL]
theorem diagGL_mul {n : ℕ} {R : Type*} [CommRing R] (d₁ d₂ : Fin n → Rˣ) :
    diagGL d₁ * diagGL d₂ = diagGL fun i ↦ d₁ i * d₂ i :=
  Units.ext (Matrix.diagonal_mul_diagonal _ _)

/-- Every invertible diagonal matrix defines a natural basis change of any evolution algebra. -/
theorem isNaturalBasisChange_diagGL {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (d : Fin n → Rˣ) : IsNaturalBasisChange M (diagGL d) := by
  rw [isNaturalBasisChange_iff]
  intro i j hij m
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [coe_diagGL_inv]
  by_cases hki : k = i
  · subst hki; rw [Matrix.diagonal_apply_ne _ hij, mul_zero, mul_zero]
  · rw [Matrix.diagonal_apply_ne _ hki, zero_mul, mul_zero]

/-- Structure constants of `OfMatrix M` after a diagonal basis change `diagGL d`. -/
theorem basisChangeMatrix_diagGL {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (d : Fin n → Rˣ) (i j : Fin n) :
    basisChangeMatrix M (diagGL d) i j = (d j : R) * (((d i)⁻¹ : Rˣ) : R) ^ 2 * M i j := by
  rw [basisChangeMatrix_apply, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · rw [coe_diagGL, coe_diagGL_inv, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]; ring
    · intro m _ hmj; rw [coe_diagGL, Matrix.diagonal_apply_ne _ hmj.symm, zero_mul, zero_mul]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro k _ hki
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [coe_diagGL_inv, Matrix.diagonal_apply_ne _ hki]; ring
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- The filter `nhdsWithin 0 (Set.Ioc 0 1)` on `ℝ` is nontrivial. -/
theorem nhdsWithin_Ioc_zero_neBot : (nhdsWithin (0 : ℝ) (Set.Ioc 0 1)).NeBot :=
  have := left_nhdsWithin_Ioo_neBot (zero_lt_one : (0 : ℝ) < 1)
  Filter.neBot_of_le (nhdsWithin_mono 0 Set.Ioo_subset_Ioc_self)

/-- Continuity of the canonical real embedding `algebraMap ℝ K` for `[RCLike K]`. -/
theorem continuous_algebraMap_rclike (K : Type*) [RCLike K] :
    Continuous (algebraMap ℝ K) := (RCLike.ofRealCLM (K := K)).continuous

/-- Nonzero real scalar `t ≠ 0` viewed as a unit in `Kˣ`. -/
noncomputable def unitOfReal (K : Type*) [RCLike K] (t : ℝ) (ht : t ≠ 0) : Kˣ :=
  Units.mk0 (algebraMap ℝ K t) ((map_ne_zero (algebraMap ℝ K)).mpr ht)

@[simp] theorem unitOfReal_coe (K : Type*) [RCLike K] (t : ℝ) (ht : t ≠ 0) :
    (unitOfReal K t ht : K) = algebraMap ℝ K t := by
  simp [unitOfReal]

/-- Diagonal monomial family $t \mapsto \mathrm{diag}(t^{e_1}, \dots, t^{e_n})$ in
$\mathrm{GL}_n(K)$ (extended by $1$ at $t = 0$). -/
noncomputable def diagMonomialGL {n : ℕ} (K : Type*) [RCLike K] (e : Fin n → ℤ)
    (t : ℝ) : GL (Fin n) K :=
  if ht : t = 0 then 1 else diagGL fun i ↦ unitOfReal K t ht ^ e i

@[simp] theorem diagMonomialGL_zero {n : ℕ} (K : Type*) [RCLike K] (e : Fin n → ℤ) :
    diagMonomialGL K e 0 = 1 := by
  simp [diagMonomialGL]
@[simp] theorem diagMonomialGL_of_ne_zero {n : ℕ} {K : Type*} [RCLike K] {e : Fin n → ℤ}
    {t : ℝ} (ht : t ≠ 0) :
    diagMonomialGL K e t = diagGL fun i ↦ unitOfReal K t ht ^ e i := by
  simp [diagMonomialGL, ht]

theorem diagMonomialGL_mul {n : ℕ} (K : Type*) [RCLike K] (e₁ e₂ : Fin n → ℤ) (t : ℝ) :
    diagMonomialGL K e₁ t * diagMonomialGL K e₂ t = diagMonomialGL K (fun i ↦ e₁ i + e₂ i) t := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [diagMonomialGL_of_ne_zero ht, diagMonomialGL_of_ne_zero ht,
      diagMonomialGL_of_ne_zero ht, diagGL_mul]
    congr 1; ext i
    exact congrArg Units.val (zpow_add (unitOfReal K t ht) (e₁ i) (e₂ i)).symm

/-- Monomial natural basis change $g_t = (\alpha_{ij} t^{m_{ij}})$ from $M$ to $L$ (Remark 5.4(2))
whose structure constants $(g_t \cdot M)_{ij}$ are polynomials $P_{ij}(t)$ with
$P_{ij}(0) = L_{ij}$. -/
@[ext]
structure LaurentBasisChange {n : ℕ} {K : Type*} [RCLike K] (M L : Matrix (Fin n) (Fin n) K) where
  /-- Invertible basis-change family on $(0, 1]$. -/
  g : ℝ → GL (Fin n) K
  /-- Scalar coefficients $\alpha_{ij} \in K$ of $g_t$. -/
  coeff : Matrix (Fin n) (Fin n) K
  /-- Integer exponents $m_{ij} \in \mathbb{Z}$ of $t$ in $g_t$. -/
  exp : Matrix (Fin n) (Fin n) ℤ
  /-- Monomial form $g_t(i, j) = \alpha_{ij} t^{m_{ij}}$ on $(0, 1]$. -/
  entry_eq : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ i j : Fin n,
    (g t : Matrix (Fin n) (Fin n) K) i j = coeff i j * (algebraMap ℝ K t) ^ (exp i j)
  /-- Naturalness of $g_t$ for $M$ on $(0, 1]$. -/
  natural : ∀ t ∈ Set.Ioc (0 : ℝ) 1, IsNaturalBasisChange M (g t)
  /-- Polynomial structure constants $P_{ij}(t) \in K[t]$ of $g_t \cdot M$. -/
  poly : Matrix (Fin n) (Fin n) (Polynomial K)
  /-- Identity $(g_t \cdot M)_{ij} = P_{ij}(t)$ on $(0, 1]$. -/
  basisChange_eq_eval : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ i j : Fin n,
    basisChangeMatrix M (g t) i j = (poly i j).eval (algebraMap ℝ K t)
  /-- Constant term $P_{ij}(0) = L_{ij}$. -/
  coeff_zero : ∀ i j : Fin n, (poly i j).coeff 0 = L i j

/-- Construct a `LaurentBasisChange M L` from diagonal exponents `e : Fin n → ℤ` satisfying
$e_j - 2 e_i \ge 0$ whenever $M_{ij} \ne 0$. -/
noncomputable def diagLaurent {n : ℕ} {K : Type*} [RCLike K]
    (M L : Matrix (Fin n) (Fin n) K) (e : Fin n → ℤ)
    (hnonneg : ∀ i j : Fin n, M i j ≠ 0 → 0 ≤ e j - 2 * e i)
    (hL : ∀ i j : Fin n, L i j = if e j - 2 * e i = 0 then M i j else 0) :
    LaurentBasisChange M L where
  g := diagMonomialGL K e
  coeff := 1
  exp := Matrix.of fun i j ↦ if i = j then e i else 0
  entry_eq t ht i j := by
    rw [diagMonomialGL_of_ne_zero ht.1.ne', coe_diagGL, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  natural t ht := by rw [diagMonomialGL_of_ne_zero ht.1.ne']; exact isNaturalBasisChange_diagGL _ _
  poly := Matrix.of fun i j ↦ Polynomial.C (M i j) * Polynomial.X ^ (e j - 2 * e i).toNat
  basisChange_eq_eval t ht i j := by
    rw [diagMonomialGL_of_ne_zero ht.1.ne', basisChangeMatrix_diagGL]
    simp only [Matrix.of_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    by_cases hM : M i j = 0
    · simp [hM]
    · have hd := hnonneg i j hM
      let u : Kˣ := unitOfReal K t ht.1.ne'
      have hu : (u ^ e j : Kˣ) * ((u ^ e i)⁻¹) ^ 2 = u ^ (e j - 2 * e i).toNat := by
        rw [sq, ← zpow_neg, ← zpow_add, ← zpow_add, ← zpow_natCast, Int.toNat_of_nonneg hd]
        congr 1; omega
      have hval := congrArg (fun x : Kˣ ↦ (x : K)) hu
      simp only [Units.val_mul, Units.val_pow_eq_pow_val] at hval
      change (u ^ e j : Kˣ).val * ((u ^ e i)⁻¹ : Kˣ).val ^ 2 * M i j =
        M i j * (u.val) ^ (e j - 2 * e i).toNat
      rw [hval, mul_comm]
  coeff_zero i j := by
    rw [Matrix.of_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hL i j]
    by_cases hM : M i j = 0
    · simp [hM]
    · have hd := hnonneg i j hM
      have hiff : (0 = (e j - 2 * e i).toNat) ↔ e j - 2 * e i = 0 := by omega
      by_cases h0 : e j - 2 * e i = 0 <;> simp [hiff, h0]

/-- Every `LaurentBasisChange M L` witnesses `MatrixDegeneratesTo M L` (Remark 5.4(2)). -/
theorem LaurentBasisChange.matrixDegeneratesTo {n : ℕ} {K : Type*} [RCLike K]
    {M L : Matrix (Fin n) (Fin n) K} (d : LaurentBasisChange M L) : MatrixDegeneratesTo M L := by
  rw [matrixDegeneratesTo_iff]
  refine ⟨d.g, continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_, d.natural, ?_⟩
  · refine ContinuousOn.congr (continuousOn_const.mul ?_) fun t ht ↦ d.entry_eq t ht i j
    cases h : d.exp i j with
    | ofNat k =>
      exact (((continuous_algebraMap_rclike K).pow k).continuousOn).congr fun t _ ↦ by simp
    | negSucc k =>
      simp only [zpow_negSucc]
      exact (((continuous_algebraMap_rclike K).pow (k + 1)).continuousOn).inv₀ fun t ht ↦
        pow_ne_zero (k + 1) ((map_ne_zero (algebraMap ℝ K)).mpr ht.1.ne')
  · refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hev : (fun t ↦ basisChangeMatrix M (d.g t) i j) =ᶠ[nhdsWithin 0 (Set.Ioc 0 1)]
        fun t ↦ (d.poly i j).eval (algebraMap ℝ K t) :=
      eventually_mem_nhdsWithin.mono fun t ht ↦ d.basisChange_eq_eval t ht i j
    have h0 : (d.poly i j).eval (algebraMap ℝ K 0) = L i j := by
      rw [map_zero, ← Polynomial.coeff_zero_eq_eval_zero, d.coeff_zero]
    exact Filter.Tendsto.congr' hev.symm <|
      h0 ▸ (((d.poly i j).continuous.comp (continuous_algebraMap_rclike K)).tendsto 0).mono_left
        nhdsWithin_le_nhds

/-- Invertible matrix obtained by adding a row perturbation `row` (with `row r = 0`) to a
diagonal matrix `diag(d)` in $\mathrm{GL}_n(R)$. -/
def rowLowerGL {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ) (r : Fin n)
    (row : Fin n → R) (hrow : row r = 0) : GL (Fin n) R where
  val := Matrix.of fun i j ↦ (if i = j then (d i : R) else 0) + (if i = r then row j else 0)
  inv := Matrix.of fun i j ↦
    (if i = j then (((d i)⁻¹ : Rˣ) : R) else 0) -
      (if i = r then (((d r)⁻¹ : Rˣ) : R) * row j * (((d j)⁻¹ : Rˣ) : R) else 0)
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, add_mul, mul_sub, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rcases eq_or_ne i j with rfl | hij <;> rcases eq_or_ne i r with rfl | hir <;>
      simp [*, ← mul_assoc]
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, sub_mul, mul_add, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rcases eq_or_ne i j with rfl | hij <;> rcases eq_or_ne i r with rfl | hir <;>
      simp [*, mul_assoc]

@[simp] theorem coe_rowLowerGL {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ)
    (r : Fin n) (row : Fin n → R) (hrow : row r = 0) :
    (rowLowerGL d r row hrow : Matrix (Fin n) (Fin n) R) =
      Matrix.of fun i j ↦ (if i = j then (d i : R) else 0) + (if i = r then row j else 0) := by
  simp [rowLowerGL]
theorem coe_rowLowerGL_inv {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ)
    (r : Fin n) (row : Fin n → R) (hrow : row r = 0) :
    (↑((rowLowerGL d r row hrow)⁻¹) : Matrix (Fin n) (Fin n) R) =
      Matrix.of fun i j ↦
        (if i = j then (((d i)⁻¹ : Rˣ) : R) else 0) -
          (if i = r then (((d r)⁻¹ : Rˣ) : R) * row j * (((d j)⁻¹ : Rˣ) : R) else 0) := by
  simp [rowLowerGL]

/-- When row `r` of `M` is identically zero, `rowLowerGL d r row hrow` defines a natural basis
change of `OfMatrix M`. -/
theorem isNaturalBasisChange_rowLowerGL {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (d : Fin n → Rˣ) (r : Fin n) (row : Fin n → R)
    (hrow : row r = 0) (hMr : ∀ m : Fin n, M r m = 0) :
    IsNaturalBasisChange M (rowLowerGL d r row hrow) := by
  rw [isNaturalBasisChange_iff]
  intro i j hij m
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [coe_rowLowerGL_inv]
  by_cases hkr : k = r
  · subst hkr; simp [hMr m]
  · simp only [Matrix.of_apply]
    by_cases hki : k = i
    · subst hki; simp [hkr, hij]
    · simp [hkr, hki]

/-- Structure constants of `OfMatrix M` after a lower-row basis change `rowLowerGL d r row hrow`
when row `r` of `M` vanishes. -/
theorem basisChangeMatrix_rowLowerGL {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (d : Fin n → Rˣ) (r : Fin n) (row : Fin n → R)
    (hrow : row r = 0) (hMr : ∀ m : Fin n, M r m = 0) (i j : Fin n) :
    basisChangeMatrix M (rowLowerGL d r row hrow) i j =
      ((if j = r then ∑ m : Fin n, row m * M i m else 0) + (d j : R) * M i j) *
        (((d i)⁻¹ : Rˣ) : R) ^ 2 := by
  rw [basisChangeMatrix_apply]
  by_cases hir : i = r
  · subst hir
    trans 0
    · exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun m _ ↦ by
        rw [coe_rowLowerGL_inv]; by_cases hki : k = i <;> simp [hki, hMr m]
    · simp [hMr]
  · rw [Finset.sum_eq_single i]
    · have hinv : (↑((rowLowerGL d r row hrow)⁻¹) : Matrix (Fin n) (Fin n) R) i i =
          (((d i)⁻¹ : Rˣ) : R) := by rw [coe_rowLowerGL_inv]; simp [hir]
      simp_rw [hinv, ← Finset.sum_mul]
      have hrowsum : (∑ m : Fin n,
          (rowLowerGL d r row hrow : Matrix (Fin n) (Fin n) R) j m * M i m) =
          (if j = r then ∑ m : Fin n, row m * M i m else 0) + (d j : R) * M i j := by
        rw [coe_rowLowerGL]
        simp only [Matrix.of_apply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [add_comm]; congr 1; by_cases hjr : j = r <;> simp [hjr]
      rw [hrowsum]; ring
    · intro k _ hki
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [coe_rowLowerGL_inv]; by_cases hkr : k = r <;> simp [hki, hkr, hMr m]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Monomial lower-row basis-change family in $\mathrm{GL}_n(K)$ (extended by $1$ at $t = 0$). -/
noncomputable def rowLowerMonomialGL {n : ℕ} {K : Type*} [RCLike K] (r : Fin n)
    (dc : Fin n → K) (hdc : ∀ i, dc i ≠ 0) (de : Fin n → ℤ)
    (rc : Fin n → K) (re : Fin n → ℤ) (hrc : rc r = 0) (t : ℝ) : GL (Fin n) K :=
  if ht : t = 0 then 1
  else
    let c : K := algebraMap ℝ K t
    let hc : c ≠ 0 := (map_ne_zero (algebraMap ℝ K)).mpr ht
    rowLowerGL
      (fun i ↦ Units.mk0 (dc i * c ^ de i) (mul_ne_zero (hdc i) (zpow_ne_zero _ hc)))
      r (fun j ↦ rc j * c ^ re j) (by simp [hrc])

@[simp] theorem rowLowerMonomialGL_of_ne_zero {n : ℕ} {K : Type*} [RCLike K] {r : Fin n}
    {dc : Fin n → K} {hdc : ∀ i, dc i ≠ 0} {de : Fin n → ℤ}
    {rc : Fin n → K} {re : Fin n → ℤ} {hrc : rc r = 0} {t : ℝ} (ht : t ≠ 0) :
    rowLowerMonomialGL r dc hdc de rc re hrc t =
      rowLowerGL
        (fun i ↦ Units.mk0 (dc i * algebraMap ℝ K t ^ de i)
          (mul_ne_zero (hdc i) (zpow_ne_zero _ ((map_ne_zero (algebraMap ℝ K)).mpr ht))))
        r (fun j ↦ rc j * algebraMap ℝ K t ^ re j) (by simp [hrc]) := by
  simp [rowLowerMonomialGL, ht]

/-- Construct a `LaurentBasisChange M L` from a monomial diagonal-plus-single-row family
`rowLowerMonomialGL` when row `r` of `M` vanishes. -/
noncomputable def rowLowerLaurent {n : ℕ} {K : Type*} [RCLike K]
    (M L : Matrix (Fin n) (Fin n) K) (r : Fin n)
    (hMr : ∀ m : Fin n, M r m = 0)
    (dc : Fin n → K) (hdc : ∀ i, dc i ≠ 0) (de : Fin n → ℤ)
    (rc : Fin n → K) (re : Fin n → ℤ) (hrc : rc r = 0)
    (poly : Matrix (Fin n) (Fin n) (Polynomial K))
    (heval : ∀ c : K, c ≠ 0 → ∀ i j : Fin n,
      ((if j = r then ∑ m : Fin n, (rc m * c ^ re m) * M i m else 0) +
        (dc j * c ^ de j) * M i j) * ((dc i)⁻¹ * c ^ (-de i)) ^ 2 = (poly i j).eval c)
    (hcoeff0 : ∀ i j : Fin n, (poly i j).coeff 0 = L i j) :
    LaurentBasisChange M L where
  g := rowLowerMonomialGL r dc hdc de rc re hrc
  coeff := Matrix.of fun i j ↦ if i = j then dc i else if i = r then rc j else 0
  exp := Matrix.of fun i j ↦ if i = j then de i else if i = r then re j else 0
  entry_eq t ht i j := by
    rw [rowLowerMonomialGL_of_ne_zero ht.1.ne', coe_rowLowerGL]
    simp only [Matrix.of_apply, Units.val_mk0]
    by_cases hij : i = j
    · subst hij; by_cases hir : i = r <;> simp [hir, hrc]
    · by_cases hir : i = r
      · subst hir; simp [hij]
      · simp [hij, hir]
  natural t ht := by
    rw [rowLowerMonomialGL_of_ne_zero ht.1.ne']; exact isNaturalBasisChange_rowLowerGL M _ r _ _ hMr
  poly := poly
  basisChange_eq_eval t ht i j := by
    rw [rowLowerMonomialGL_of_ne_zero ht.1.ne', basisChangeMatrix_rowLowerGL _ _ _ _ _ hMr]
    have hc : algebraMap ℝ K t ≠ 0 := (map_ne_zero (algebraMap ℝ K)).mpr ht.1.ne'
    have hinv : (((Units.mk0 (dc i * (algebraMap ℝ K t) ^ de i)
        (mul_ne_zero (hdc i) (zpow_ne_zero _ hc)))⁻¹ : Kˣ) : K) =
        (dc i)⁻¹ * (algebraMap ℝ K t) ^ (-de i) := by simp [mul_inv_rev, zpow_neg, mul_comm]
    simpa only [Units.val_mk0, hinv] using heval (algebraMap ℝ K t) hc i j
  coeff_zero := hcoeff0

end LaurentDegenerations

/-! ### 4. Canonical structure matrices from Table 1 and Table 2 -/

section CanonicalMatrices

/-- $\mu_{1,1}$ ($e_1^2 = 0$, Table 1). -/
@[expose] def mu1_1 (R : Type*) [Zero R] : Matrix (Fin 1) (Fin 1) R := 0
@[simp] theorem mu1_1_apply (R : Type*) [Zero R] (i j : Fin 1) : mu1_1 R i j = 0 := rfl

/-- $\mu_{2,1}$ ($e_1^2 = e_2^2 = 0$, Table 1). -/
@[expose] def mu2_1 (R : Type*) [Zero R] : Matrix (Fin 2) (Fin 2) R := 0
@[simp] theorem mu2_1_apply (R : Type*) [Zero R] (i j : Fin 2) : mu2_1 R i j = 0 := rfl

/-- $\mu_{2,2}$ ($e_1^2 = e_2,\; e_2^2 = 0$, Table 1). -/
@[expose] def mu2_2 (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
@[simp] theorem mu2_2_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    mu2_2 R i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- The four 3-dimensional nilpotent evolution algebra matrices $\mu_{3,1}, \dots, \mu_{3,4}$
indexed by `Fin 4` (`0 ↦ \mu_{3,1}, 1 ↦ \mu_{3,2}, 2 ↦ \mu_{3,3}, 3 ↦ \mu_{3,4}`, Table 1). -/
@[expose] def mu3 (R : Type*) [Zero R] [One R] : Fin 4 → Matrix (Fin 3) (Fin 3) R
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  | ⟨2, _⟩ => Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ j = 2 then 1 else 0
  | ⟨3, _⟩ => Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0

@[simp] theorem mu3_apply_0 (i j : Fin 3) : mu3 ℂ 0 i j = 0 := rfl
@[simp] theorem mu3_apply_1 (i j : Fin 3) :
    mu3 ℂ 1 i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl
@[simp] theorem mu3_apply_2 (i j : Fin 3) :
    mu3 ℂ 2 i j = if (i = 0 ∨ i = 1) ∧ j = 2 then 1 else 0 := rfl
@[simp] theorem mu3_apply_3 (i j : Fin 3) :
    mu3 ℂ 3 i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0 := rfl

/-- The twelve 4-dimensional complex nilpotent evolution algebra matrices
$\mu_{4,1}, \dots, \mu_{4,12}$ indexed by `Fin 12` (`0 ↦ \mu_{4,1}, ..., 11 ↦ \mu_{4,12}`,
Table 1). -/
@[expose] noncomputable def mu4 : Fin 12 → Matrix (Fin 4) (Fin 4) ℂ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  | ⟨2, _⟩ => Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ j = 2 then 1 else 0
  | ⟨3, _⟩ => Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1 else 0
  | ⟨4, _⟩ => Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) then 1 else 0
  | ⟨5, _⟩ => Matrix.of fun i j ↦ if (i = 0 ∨ i = 1 ∨ i = 2) ∧ j = 3 then 1 else 0
  | ⟨6, _⟩ => Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ ((i = 1 ∨ i = 2) ∧ j = 3) then 1 else 0
  | ⟨7, _⟩ => Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1
      else if i = 0 ∧ j = 2 then Complex.I
      else if (i = 1 ∨ i = 2) ∧ j = 3 then 1 else 0
  | ⟨8, _⟩ => Matrix.of fun i j ↦
      if ((i = 0 ∨ i = 1) ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 1 else 0
  | ⟨9, _⟩ => Matrix.of fun i j ↦
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ (j = 2 ∨ j = 3)) ∨ (i = 2 ∧ j = 3) then 1 else 0
  | ⟨10, _⟩ => Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 1 else 0
  | ⟨11, _⟩ => Matrix.of fun i j ↦
      if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 1 else 0

@[simp] theorem mu4_apply_0 (i j : Fin 4) : mu4 0 i j = 0 := rfl
@[simp] theorem mu4_apply_1 (i j : Fin 4) :
    mu4 1 i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl
@[simp] theorem mu4_apply_2 (i j : Fin 4) :
    mu4 2 i j = if (i = 0 ∨ i = 1) ∧ j = 2 then 1 else 0 := rfl
@[simp] theorem mu4_apply_3 (i j : Fin 4) :
    mu4 3 i j = if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1 else 0 := rfl
@[simp] theorem mu4_apply_4 (i j : Fin 4) :
    mu4 4 i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 3) then 1 else 0 := rfl
@[simp] theorem mu4_apply_5 (i j : Fin 4) :
    mu4 5 i j = if (i = 0 ∨ i = 1 ∨ i = 2) ∧ j = 3 then 1 else 0 := rfl
@[simp] theorem mu4_apply_6 (i j : Fin 4) :
    mu4 6 i j = if (i = 0 ∧ j = 1) ∨ ((i = 1 ∨ i = 2) ∧ j = 3) then 1 else 0 := rfl
@[simp] theorem mu4_apply_7 (i j : Fin 4) :
    mu4 7 i j =
      if i = 0 ∧ j = 1 then 1
      else if i = 0 ∧ j = 2 then Complex.I
      else if (i = 1 ∨ i = 2) ∧ j = 3 then 1 else 0 := rfl
@[simp] theorem mu4_apply_8 (i j : Fin 4) :
    mu4 8 i j = if ((i = 0 ∨ i = 1) ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 1 else 0 := rfl
@[simp] theorem mu4_apply_9 (i j : Fin 4) :
    mu4 9 i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ (j = 2 ∨ j = 3)) ∨ (i = 2 ∧ j = 3) then 1 else 0 := rfl
@[simp] theorem mu4_apply_10 (i j : Fin 4) :
    mu4 10 i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 1 else 0 := rfl
@[simp] theorem mu4_apply_11 (i j : Fin 4) :
    mu4 11 i j =
      if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) then 1 else 0 := rfl

/-- $\mathcal{E}_1$: $e_1^2 = e_1,\; e_2^2 = 0$ (Table 2). -/
@[expose] def matE1 (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
@[simp] theorem matE1_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    matE1 R i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl

/-- $\mathcal{E}_2$: $e_1^2 = e_2^2 = e_1$ (Table 2). -/
@[expose] def matE2 (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0
@[simp] theorem matE2_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    matE2 R i j = if j = 0 then 1 else 0 := rfl

/-- $\mathcal{E}_3$: $e_1^2 = -e_2^2 = e_1 + e_2$ (Table 2). -/
@[expose] def matE3 (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else -1
@[simp] theorem matE3_apply (R : Type*) [Ring R] (i j : Fin 2) :
    matE3 R i j = if i = 0 then 1 else -1 := rfl

/-- $\mathcal{E}_4$: $e_1^2 = e_2,\; e_2^2 = 0$ (Table 2; coincides with `mu2_2 R`). -/
@[expose] def matE4 (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  mu2_2 R
@[simp] theorem matE4_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    matE4 R i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- $\mathcal{E}_5(a_2, a_3)$: $e_1^2 = e_1 + a_2 e_2,\; e_2^2 = a_3 e_1 + e_2$ (Table 2). -/
@[expose] def matE5 {R : Type*} [One R] (a₂ a₃ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else a₂)
    else (if j = 0 then a₃ else 1)
@[simp] theorem matE5_apply {R : Type*} [One R] (a₂ a₃ : R) (i j : Fin 2) :
    matE5 a₂ a₃ i j =
      if i = 0 then (if j = 0 then 1 else a₂)
      else (if j = 0 then a₃ else 1) := rfl

/-- $\mathcal{E}_6(a_4)$: $e_1^2 = e_2,\; e_2^2 = e_1 + a_4 e_2$ (Table 2). -/
@[expose] def matE6 {R : Type*} [Zero R] [One R] (a₄ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else 1)
    else (if j = 0 then 1 else a₄)
@[simp] theorem matE6_apply {R : Type*} [Zero R] [One R] (a₄ : R) (i j : Fin 2) :
    matE6 a₄ i j =
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then 1 else a₄) := rfl

end CanonicalMatrices

end Papers.arxiv_2512_07002

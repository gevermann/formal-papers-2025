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

public import PaperLib.Algebra.NonAssoc.MockLie
public import PaperLib.Topology.ContinuousMap.Ideals.Basic

open scoped NonUnitalAlgEquiv

/-!
# Preliminaries on Mock-Lie Algebras and Matrix Derivation Representations

Bridges Section 2 (`Preliminaries`) of `arXiv:2504.15064` onto canonical carriers from
`PaperLib.Algebra.NonAssoc.MockLie` and `TauCeti.derivationLieAlgebra`: non-associative
algebras, Mock-Lie (Jacobi–Jordan) algebras, derivations and the derivation Lie algebra `Der(L)`,
the basis criterion for derivations (both for Lie algebras and arbitrary non-associative algebras),
ordered-basis matrix representations via `NonAssocAlg.derivationMatrixSubmodule` and
`NonAssocAlg.derivationMatrixSubalgebra`, and transport along non-unital algebra equivalences
`A ≃ₙₐ[R] B`.

## Main declarations

- `Papers.arxiv_2504_15064.nonUnitalAlgEquivOfLinearEquiv`: constructor for `A ≃ₙₐ[R] B` from a
  multiplicative `R`-linear equivalence.
- `Papers.arxiv_2504_15064.algebra_bilinear_left`,
  `Papers.arxiv_2504_15064.algebra_bilinear_right`: bilinear multiplication identities.
- `Papers.arxiv_2504_15064.isMockLieAlg_iff_comm_jacobi`,
  `Papers.arxiv_2504_15064.isMockLieAlg_of_isTwoStepNilpotent`,
  `Papers.arxiv_2504_15064.isMockLieAlg_iff_basis`,
  `Papers.arxiv_2504_15064.isTwoStepNilpotentAlg_iff_basis`: Mock-Lie and two-step nilpotency
  characterizations.
- `Papers.arxiv_2504_15064.IsDerivation`, `Papers.arxiv_2504_15064.isDerivation_iff`,
  `Papers.arxiv_2504_15064.derivationLieAlgebra_bracket_apply`,
  `Papers.arxiv_2504_15064.mem_derivationLieAlgebra_iff_basis`,
  `Papers.arxiv_2504_15064.lieDerivation_iff_basis`: derivation criteria.
- `Papers.arxiv_2504_15064.derivation_basis_apply_eq_sum`,
  `Papers.arxiv_2504_15064.mem_derivationMatrixSubmodule_iff_basis_coords`,
  `Papers.arxiv_2504_15064.derivationMatrixSubmodule_map_equiv`,
  `Papers.arxiv_2504_15064.derivationMatrixSubalgebra_map_equiv`: matrix representation and
  equivalence transport.

## Source correspondence

- `main.tex` (`\section{Preliminaries}`):
  - Definition (`main.tex:150-157`) — `algebra_bilinear_left`, `algebra_bilinear_right`
  - Definition (`main.tex:159-165`) — `NonAssocAlg.IsMockLieAlg`, `isMockLieAlg_iff_comm_jacobi`
  - Definition `\label{df1}` (`main.tex:167-173`) — `IsDerivation`, `TauCeti.derivationLieAlgebra`,
    `derivationLieAlgebra_bracket_apply`
  - Lemma (`main.tex:176-181`) — `mem_derivationLieAlgebra_iff_basis`, `lieDerivation_iff_basis`
  - Proposition (`main.tex:221-236`) — `derivation_basis_apply_eq_sum`,
    `NonAssocAlg.derivationMatrixSubmodule`, `NonAssocAlg.derivationMatrixSubalgebra`,
    `NonAssocAlg.derivationLieAlgebraEquivMatrix`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_15064

section AlgebraEquiv

variable {R A B : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [NonUnitalNonAssocSemiring B] [Module R B]

/-- Bundle a multiplicative `R`-linear equivalence `e : A ≃ₗ[R] B` into a canonical non-unital
algebra equivalence `A ≃ₙₐ[R] B`. -/
def nonUnitalAlgEquivOfLinearEquiv (e : A ≃ₗ[R] B) (he : ∀ x y : A, e (x * y) = e x * e y) :
    A ≃ₙₐ[R] B where
  toEquiv := e.toEquiv
  map_mul' := he
  map_add' := e.map_add
  map_smul' := e.map_smul

@[simp] theorem nonUnitalAlgEquivOfLinearEquiv_apply (e : A ≃ₗ[R] B)
    (he : ∀ x y : A, e (x * y) = e x * e y) (x : A) :
    nonUnitalAlgEquivOfLinearEquiv e he x = e x := (rfl)

@[simp] theorem nonUnitalAlgEquivOfLinearEquiv_symm_apply (e : A ≃ₗ[R] B)
    (he : ∀ x y : A, e (x * y) = e x * e y) (y : B) :
    (nonUnitalAlgEquivOfLinearEquiv e he).symm y = e.symm y := (rfl)

end AlgebraEquiv

section AlgebrasAndMockLie

section Bilinear

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Left `R`-linearity of multiplication in a non-unital non-associative `R`-algebra. -/
theorem algebra_bilinear_left [IsScalarTower R A A] (α β : R) (x y z : A) :
    (α • x + β • y) * z = α • (x * z) + β • (y * z) := by
  rw [add_mul, smul_mul_assoc, smul_mul_assoc]

/-- Right `R`-linearity of multiplication in a non-unital non-associative `R`-algebra. -/
theorem algebra_bilinear_right [SMulCommClass R A A] (α β : R) (x y z : A) :
    z * (α • x + β • y) = α • (z * x) + β • (z * y) := by
  rw [mul_add, mul_smul_comm, mul_smul_comm]

end Bilinear

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- A non-unital non-associative `R`-algebra `A` is a Mock-Lie algebra iff multiplication is
commutative and satisfies the Jacobi identity `(x * y) * z + (z * x) * y + (y * z) * x = 0`. -/
theorem isMockLieAlg_iff_comm_jacobi :
    NonAssocAlg.IsMockLieAlg A ↔
      (∀ x y : A, x * y = y * x) ∧
        (∀ x y z : A, (x * y) * z + (z * x) * y + (y * z) * x = 0) := by
  rw [NonAssocAlg.isMockLieAlg_iff, NonAssocAlg.isCommutativeMul_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun x y z ↦ ?_
  rw [NonAssocAlg.algJacobian_apply, add_right_comm ((x * y) * z)]

/-- Every commutative two-step nilpotent algebra is a Mock-Lie algebra. -/
theorem isMockLieAlg_of_isTwoStepNilpotent (hc : ∀ x y : A, x * y = y * x)
    (hn : ∀ x y z : A, (x * y) * z = 0) : NonAssocAlg.IsMockLieAlg A :=
  NonAssocAlg.IsTwoStepNilpotentAlg.isMockLieAlg hc fun x y z ↦
    ⟨hn x y z, by rw [hc x (y * z)]; exact hn y z x⟩

/-- Basis criterion for `NonAssocAlg.IsMockLieAlg`: commutativity and the Jacobi identity on an
`R`-basis `b` imply `IsMockLieAlg A`. -/
theorem isMockLieAlg_iff_basis {ι : Type*} (b : Module.Basis ι R A) :
    NonAssocAlg.IsMockLieAlg A ↔
      (∀ i j : ι, b i * b j = b j * b i) ∧
        (∀ i j k : ι, (b i * b j) * b k + (b k * b i) * b j + (b j * b k) * b i = 0) := by
  rw [isMockLieAlg_iff_comm_jacobi]
  refine ⟨fun ⟨hc, hj⟩ ↦ ⟨fun i j ↦ hc (b i) (b j), fun i j k ↦ hj (b i) (b j) (b k)⟩,
    fun ⟨hc, hj⟩ ↦ ⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩⟩
  · have h1 : LinearMap.mul R A x = (LinearMap.mul R A).flip x := by
      refine LinearMap.ext fun y ↦ ?_
      change x * y = y * x
      have hx : LinearMap.mul R A = (LinearMap.mul R A).flip := by
        refine b.ext fun i ↦ b.ext fun j ↦ ?_
        exact hc i j
      exact congrArg (fun f : A →ₗ[R] A →ₗ[R] A ↦ f x y) hx
    exact congrArg (fun f : A →ₗ[R] A ↦ f y) h1
  · let J : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
      { toFun := fun x ↦
          { toFun := fun y ↦
              { toFun := fun z ↦ (x * y) * z + (z * x) * y + (y * z) * x
                map_add' := fun z₁ z₂ ↦ by simp only [mul_add, add_mul]; abel
                map_smul' := fun r z ↦ by
                  simp only [mul_smul_comm, smul_mul_assoc, smul_add, RingHom.id_apply] }
            map_add' := fun y₁ y₂ ↦ by
              ext z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, mul_add,
                add_mul]; abel
            map_smul' := fun r y ↦ by
              ext z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
                mul_smul_comm, smul_mul_assoc, smul_add, RingHom.id_apply] }
        map_add' := fun x₁ x₂ ↦ by
          ext y z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul,
            mul_add]; abel
        map_smul' := fun r x ↦ by
          ext y z; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            smul_mul_assoc, mul_smul_comm, smul_add, RingHom.id_apply] }
    have hJ : J = 0 := b.ext fun i ↦ b.ext fun j ↦ b.ext fun k ↦ hj i j k
    exact congrArg (fun f : A →ₗ[R] A →ₗ[R] A →ₗ[R] A ↦ f x y z) hJ

/-- Basis criterion for `NonAssocAlg.IsTwoStepNilpotentAlg`. -/
theorem isTwoStepNilpotentAlg_iff_basis {ι : Type*} (b : Module.Basis ι R A) :
    NonAssocAlg.IsTwoStepNilpotentAlg A ↔
      ∀ i j k : ι, (b i * b j) * b k = 0 ∧ b i * (b j * b k) = 0 := by
  rw [NonAssocAlg.isTwoStepNilpotentAlg_iff]
  refine ⟨fun h i j k ↦ h (b i) (b j) (b k), fun h x y z ↦ ?_⟩
  let L : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun z ↦ (x * y) * z
              map_add' := fun _ _ ↦ mul_add _ _ _
              map_smul' := fun _ _ ↦ mul_smul_comm _ _ _ }
          map_add' := fun _ _ ↦ by ext _; simp [mul_add, add_mul]
          map_smul' := fun _ _ ↦ by ext _; simp [mul_smul_comm, smul_mul_assoc] }
      map_add' := fun _ _ ↦ by ext _ _; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext _ _; simp [smul_mul_assoc] }
  let P : A →ₗ[R] A →ₗ[R] A →ₗ[R] A :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun z ↦ x * (y * z)
              map_add' := fun _ _ ↦ by simp [mul_add]
              map_smul' := fun _ _ ↦ by simp [mul_smul_comm] }
          map_add' := fun _ _ ↦ by ext _; simp [add_mul, mul_add]
          map_smul' := fun _ _ ↦ by ext _; simp [smul_mul_assoc, mul_smul_comm] }
      map_add' := fun _ _ ↦ by ext _ _; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext _ _; simp [smul_mul_assoc] }
  have hL : L = 0 := b.ext fun i ↦ b.ext fun j ↦ b.ext fun k ↦ (h i j k).1
  have hP : P = 0 := b.ext fun i ↦ b.ext fun j ↦ b.ext fun k ↦ (h i j k).2
  exact ⟨congrArg (fun f : A →ₗ[R] A →ₗ[R] A →ₗ[R] A ↦ f x y z) hL,
    congrArg (fun f : A →ₗ[R] A →ₗ[R] A →ₗ[R] A ↦ f x y z) hP⟩

end AlgebrasAndMockLie

section DerivationsAndMatrices

attribute [local instance 100] LieRing.ofAssociativeRing

section IsDerivationDef

variable (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Predicate asserting that an `R`-linear endomorphism `d : Module.End R A` is a derivation of
`A`, i.e., `d ∈ TauCeti.derivationLieAlgebra R A`. -/
def IsDerivation (d : Module.End R A) : Prop :=
  d ∈ TauCeti.derivationLieAlgebra R A

/-- Definitional unfolding of `IsDerivation`. -/
theorem isDerivation_def (d : Module.End R A) :
    IsDerivation R A d = (d ∈ TauCeti.derivationLieAlgebra R A) := (rfl)

@[simp] theorem isDerivation_iff (d : Module.End R A) :
    IsDerivation R A d ↔ ∀ x y : A, d (x * y) = d x * y + x * d y := by
  rw [isDerivation_def, TauCeti.mem_derivationLieAlgebra]

end IsDerivationDef

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- The Lie bracket in `TauCeti.derivationLieAlgebra R A` acts as the endomorphism commutator
`d₁ ∘ d₂ - d₂ ∘ d₁`. -/
theorem derivationLieAlgebra_bracket_apply (d₁ d₂ : TauCeti.derivationLieAlgebra R A) (x : A) :
    (⁅d₁, d₂⁆ : TauCeti.derivationLieAlgebra R A).1 x = d₁.1 (d₂.1 x) - d₂.1 (d₁.1 x) := by
  rw [LieSubalgebra.coe_bracket]
  rfl

/-- Basis criterion for derivations of an arbitrary non-unital non-associative `R`-algebra. -/
theorem mem_derivationLieAlgebra_iff_basis {ι : Type*} (b : Module.Basis ι R A)
    {d : Module.End R A} :
    d ∈ TauCeti.derivationLieAlgebra R A ↔
      ∀ i j : ι, d (b i * b j) = d (b i) * b j + b i * d (b j) :=
  NonAssocAlg.mem_derivationLieAlgebra_iff_basis b

/-- Basis criterion for derivations of a Lie algebra `L` (matching the Lie algebra statement in
Section 2 of the source paper). -/
theorem lieDerivation_iff_basis {L ι : Type*} [LieRing L] [LieAlgebra R L]
    (b : Module.Basis ι R L) (d : Module.End R L) :
    (∀ x y : L, d ⁅x, y⁆ = ⁅d x, y⁆ + ⁅x, d y⁆) ↔
      ∀ i j : ι, d ⁅b i, b j⁆ = ⁅d (b i), b j⁆ + ⁅b i, d (b j)⁆ := by
  let bC : Module.Basis ι R (CommutatorRing L) := b
  let dC : Module.End R (CommutatorRing L) := d
  have h1 := (TauCeti.mem_derivationLieAlgebra (R := R) (A := CommutatorRing L) (D := dC)).symm
  have h2 := NonAssocAlg.mem_derivationLieAlgebra_iff_basis
    (R := R) (A := CommutatorRing L) bC (D := dC)
  exact h1.trans h2

/-- Expansion of `d (b j)` in terms of the matrix `M = LinearMap.toMatrix b b d` relative to an
ordered basis `b`. -/
theorem derivation_basis_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (d : TauCeti.derivationLieAlgebra R A) (j : ι) :
    d.1 (b j) = ∑ i : ι, (LinearMap.toMatrix b b d.1 i j) • b i := by
  conv_lhs => rw [← Matrix.toLin_toMatrix b b d.1]
  exact Matrix.toLin_self b b (LinearMap.toMatrix b b d.1) j

/-- Coordinate characterization of membership in `NonAssocAlg.derivationMatrixSubmodule b` via the
Leibniz rule on basis elements `(b i, b j)`. -/
theorem mem_derivationMatrixSubmodule_iff_basis_coords {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) {M : Matrix ι ι R} :
    M ∈ NonAssocAlg.derivationMatrixSubmodule b ↔
      ∀ i j : ι, Matrix.toLin b b M (b i * b j) =
        (∑ k : ι, M k i • b k) * b j + b i * (∑ k : ι, M k j • b k) := by
  rw [NonAssocAlg.mem_derivationMatrixSubmodule_iff_basis]
  refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.toLin_self b b M i, Matrix.toLin_self b b M j]

/-- Transport of `NonAssocAlg.derivationMatrixSubmodule` along a non-unital algebra equivalence
`e : A ≃ₙₐ[R] B`: matrices of derivations relative to `b` and
`b.map (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv e)` coincide identically. -/
theorem derivationMatrixSubmodule_map_equiv {B ι : Type*} [NonUnitalNonAssocRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (e : A ≃ₙₐ[R] B) :
    NonAssocAlg.derivationMatrixSubmodule
      (b.map (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := R) e)) =
      NonAssocAlg.derivationMatrixSubmodule b := by
  ext M
  set f : A ≃ₗ[R] B := NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := R) e
  have hf : ∀ x y : A, f (x * y) = f x * f y := map_mul e
  rw [NonAssocAlg.mem_derivationMatrixSubmodule_iff_basis,
    NonAssocAlg.mem_derivationMatrixSubmodule_iff_basis]
  have hcomp :
      (Matrix.toLin (b.map f) (b.map f) M).comp f.toLinearMap =
        f.toLinearMap.comp (Matrix.toLin b b M) := by
    refine b.ext fun i ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hmap : f (b i) = (b.map f) i := (Module.Basis.map_apply b f i).symm
    rw [hmap, Matrix.toLin_self, Matrix.toLin_self, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, Module.Basis.map_apply]
  have hconj : ∀ x : A, Matrix.toLin (b.map f) (b.map f) M (f x) = f (Matrix.toLin b b M x) :=
    fun x ↦ congrArg (fun g : A →ₗ[R] B ↦ g x) hcomp
  refine forall₂_congr fun i j ↦ ?_
  rw [Module.Basis.map_apply, Module.Basis.map_apply, ← hf, hconj, hconj, hconj, ← hf, ← hf,
    ← map_add]
  exact f.injective.eq_iff

/-- Transport of `NonAssocAlg.derivationMatrixSubalgebra` along a non-unital algebra equivalence
`e : A ≃ₙₐ[R] B`. -/
theorem derivationMatrixSubalgebra_map_equiv {B ι : Type*} [NonUnitalNonAssocRing B] [Module R B]
    [IsScalarTower R B B] [SMulCommClass R B B] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R A) (e : A ≃ₙₐ[R] B) :
    (NonAssocAlg.derivationMatrixSubalgebra
      (b.map (NonAssocAlg.linearEquivOfNonUnitalAlgEquiv (R := R) e)) :
        Submodule R (Matrix ι ι R)) =
      (NonAssocAlg.derivationMatrixSubalgebra b : Submodule R (Matrix ι ι R)) := by
  simp only [NonAssocAlg.derivationMatrixSubalgebra_toSubmodule]
  exact derivationMatrixSubmodule_map_equiv b e

end DerivationsAndMatrices

end Papers.arxiv_2504_15064

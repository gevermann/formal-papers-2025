module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alex Dunbar, Elizabeth Newman, "Tensor-Tensor Products, Group Representations, and Semidefinite
Programming", arXiv:2507.12729 (2025-07-17), https://arxiv.org/abs/2507.12729. Original paper
copyright (c) 2025 Alex Dunbar and Elizabeth Newman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2507.12729/README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.RepresentationTheory.Irreducible
public import PaperLib.RepresentationTheory.Rep.EquivariantEndomorphism

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.Isotypic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Schur's Lemma, Totally Real Representations, and Symmetry-Adapted Bases

Formalization of the representation-theoretic foundations for symmetry-adapted tensor products
under standard Lean axioms: Schur's lemma over algebraically closed fields and for representations
of real (scalar-endomorphism) type, totally real representations and their complexification
characterization over $\mathbb{R}$, symmetry-adapted direct-sum bases via Maschke's theorem and
isotypic decomposition, and matrix block-diagonal symmetry-adapted decompositions.

## Main declarations

* **Schur's Lemma**: `schur_intertwining_self_isAlgClosed`,
  `schur_intertwining_self_of_isOfRealType`, `schur_intertwining_eq_zero_of_nonIso`.
* **Totally Real & Symmetry-Adapted Bases**: `IsTotallyReal`, `isTotallyReal_of_isAlgClosed`,
  `isOfRealType_iff_baseChange_isIrreducible_real`,
  `isTotallyReal_real_iff_forall_baseChange_isIrreducible`, `SymmetryAdaptedBasis`,
  `SymmetryAdaptedBasis.exists_of_isTotallyReal`, `SymmetryAdaptedBasis.exists_of_isAlgClosed`.
* **Block Partitions & Symmetry-Adapted Matrices**: `blockEquiv`, `auxBlockOnesMatrix`,
  `auxBlockOnesMatrix_mulVec`, `diagonal_auxBlockOnesMatrix_mulVec_submatrix`, `IsBlockDiagBy`,
  `matrixGLRep`, `adaptedBlockMatrix`, `adaptedBlockRep`, `IsSymmetryAdaptedMatrix`,
  `IsSymmetryAdaptedMatrix.exists_of_isTotallyReal`,
  `IsSymmetryAdaptedMatrix.exists_of_isAlgClosed`.

## Source correspondence

* `main.tex` (`arXiv:2507.12729v1`, Section
  `\label{sec:RepTheoryBackground}`):
  * Schur's lemma (`\label{lem:Schur}`): `schur_intertwining_self_isAlgClosed`,
    `schur_intertwining_self_of_isOfRealType`, `schur_intertwining_eq_zero_of_nonIso`.
  * Totally real representations and symmetry-adapted bases (`\label{def:SymmetryAdaptedBasis}`,
    `\label{eq:SymmetryAdaptedBasis}`): `IsTotallyReal`,
    `isTotallyReal_real_iff_forall_baseChange_isIrreducible`, `SymmetryAdaptedBasis`,
    `SymmetryAdaptedBasis.exists_of_isTotallyReal`, `SymmetryAdaptedBasis.exists_of_isAlgClosed`,
    `IsSymmetryAdaptedMatrix`, `IsSymmetryAdaptedMatrix.exists_of_isTotallyReal`,
    `IsSymmetryAdaptedMatrix.exists_of_isAlgClosed`.
-/

public section

namespace Papers.arxiv_2507_12729

open DirectSum
open scoped Matrix MonoidAlgebra

/-! ### 1. Schur's Lemma -/

section SchurLemma

/-- **Schur's lemma (scalar endomorphism part over an algebraically closed field)**: every
equivariant endomorphism of a finite-dimensional irreducible representation over an algebraically
closed field is a scalar multiple of the identity. -/
theorem schur_intertwining_self_isAlgClosed {𝕜 G V : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [Monoid G]
    [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] (ρ : Representation 𝕜 G V)
    [ρ.IsIrreducible] (T : ρ.IntertwiningMap ρ) :
    ∃ c : 𝕜, T.toLinearMap = c • LinearMap.id := by
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).surjective T
  refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
  simpa [Representation.IntertwiningMap.algebraMap_apply] using (DFunLike.congr_fun hc v).symm

/-- **Schur's lemma (scalar endomorphism part for real-type representations)**: every
equivariant endomorphism of a representation of real/scalar-endomorphism type is a scalar
multiple of the identity. -/
theorem schur_intertwining_self_of_isOfRealType {𝕜 G V : Type*} [Field 𝕜] [Monoid G]
    [AddCommGroup V] [Module 𝕜 V] {ρ : Representation 𝕜 G V} (hρ : ρ.IsOfRealType)
    (T : ρ.IntertwiningMap ρ) :
    ∃ c : 𝕜, T.toLinearMap = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := hρ.exists_smul_eq (ρ.intertwiningAlgEquivEndSubalgebra T)
  exact ⟨c, LinearMap.ext fun v ↦ by simpa using hc v⟩

/-- **Schur's lemma (vanishing between non-isomorphic irreducibles)**: every intertwining map
between two non-isomorphic irreducible representations is zero. -/
theorem schur_intertwining_eq_zero_of_nonIso {𝕜 G V W : Type*} [Field 𝕜] [Monoid G]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W}
    [ρ.IsIrreducible] [σ.IsIrreducible] (hnon : IsEmpty (ρ.Equiv σ))
    (T : ρ.IntertwiningMap σ) : T = 0 :=
  Subsingleton.elim T 0

end SchurLemma

/-! ### 2. Totally Real Representations and Symmetry-Adapted Bases -/

section SymmetryAdapted

/-- A representation `ρ` over a field `𝕜` is *totally real* (scalar-endomorphism type on all
irreducible constituents) if every irreducible subrepresentation of `ρ` is of real type. Over
`ℝ` and for finite groups, this is equivalent to every irreducible constituent remaining
irreducible upon complexification. -/
def IsTotallyReal {𝕜 G V : Type*} [Field 𝕜] [Monoid G] [AddCommGroup V] [Module 𝕜 V]
    (ρ : Representation 𝕜 G V) : Prop :=
  ∀ σ : Subrepresentation ρ, σ.toRepresentation.IsIrreducible → σ.toRepresentation.IsOfRealType

theorem isTotallyReal_def {𝕜 G V : Type*} [Field 𝕜] [Monoid G] [AddCommGroup V] [Module 𝕜 V]
    (ρ : Representation 𝕜 G V) :
    IsTotallyReal ρ = ∀ σ : Subrepresentation ρ,
      σ.toRepresentation.IsIrreducible → σ.toRepresentation.IsOfRealType :=
  (rfl)

@[simp, grind =]
theorem isTotallyReal_iff {𝕜 G V : Type*} [Field 𝕜] [Monoid G] [AddCommGroup V] [Module 𝕜 V]
    (ρ : Representation 𝕜 G V) :
    IsTotallyReal ρ ↔ ∀ σ : Subrepresentation ρ,
      σ.toRepresentation.IsIrreducible → σ.toRepresentation.IsOfRealType :=
  Iff.rfl

/-- Every finite-dimensional representation over an algebraically closed field satisfies
`IsTotallyReal`. -/
theorem isTotallyReal_of_isAlgClosed {𝕜 G V : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [Monoid G]
    [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] (ρ : Representation 𝕜 G V) :
    IsTotallyReal ρ := fun σ hσ ↦
  let _ : σ.toRepresentation.IsIrreducible := hσ
  Representation.IsIrreducible.isOfRealType_of_isAlgClosed σ.toRepresentation

/-- Over `ℝ` for a finite group, an irreducible subrepresentation `σ` is of real type iff its
complexification `σ.baseChange ℂ` is irreducible over `ℂ`. -/
theorem isOfRealType_iff_baseChange_isIrreducible_real {G W : Type*} [Group G] [Finite G]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (σ : Representation ℝ G W) :
    σ.IsOfRealType ↔ (σ.baseChange ℂ).IsIrreducible := by
  refine ⟨fun hreal ↦ ?_, fun hC ↦
    Representation.isOfRealType_of_baseChange_isIrreducible ℂ hC⟩
  have hfin : Module.finrank ℂ ((σ.baseChange ℂ).IntertwiningMap (σ.baseChange ℂ)) = 1 := by
    rw [(σ.baseChange ℂ).intertwiningLinearEquivEndSubalgebra.finrank_eq,
      Representation.finrank_endSubalgebra_baseChange ℂ σ]
    exact (Representation.isOfRealType_iff_finrank_eq_one σ).mp hreal
  exact Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one hfin

/-- Over `ℝ` for a finite group, `IsTotallyReal ρ` holds iff the complexification of every
irreducible subrepresentation of `ρ` remains irreducible over `ℂ`. -/
theorem isTotallyReal_real_iff_forall_baseChange_isIrreducible {G V : Type*} [Group G]
    [Finite G] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ρ : Representation ℝ G V) :
    IsTotallyReal ρ ↔ ∀ σ : Subrepresentation ρ, σ.toRepresentation.IsIrreducible →
      (σ.toRepresentation.baseChange ℂ).IsIrreducible :=
  ⟨fun h σ hσ ↦ (isOfRealType_iff_baseChange_isIrreducible_real σ.toRepresentation).mp (h σ hσ),
    fun h σ hσ ↦ Representation.isOfRealType_of_baseChange_isIrreducible ℂ (h σ hσ)⟩

/-- A *symmetry-adapted basis* for a representation `ρ : Representation 𝕜 G V` is an internal
direct sum decomposition `V = ⨁ i, V_sub i` into irreducible subrepresentations together with
ordered block bases `blockBasis i` of `V_sub i` such that every `ρ`-equivariant endomorphism
`T ∈ ρ.endSubalgebra` has matrix blocks that are either zero or scalar multiples of the
identity. -/
structure SymmetryAdaptedBasis {𝕜 G V : Type*} [Field 𝕜] [Monoid G] [AddCommGroup V]
    [Module 𝕜 V] (ρ : Representation 𝕜 G V) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Irreducible subrepresentation summands of `V`. -/
  V_sub : ι → Subrepresentation ρ
  /-- Each summand carries an irreducible representation. -/
  irred : ∀ i : ι, (V_sub i).toRepresentation.IsIrreducible
  /-- The summands form an internal direct sum decomposition of `V`. -/
  isInternal : DirectSum.IsInternal fun i : ι ↦ (V_sub i).toSubmodule
  /-- Dimension of each irreducible summand. -/
  dim : ι → ℕ
  /-- Ordered basis for each irreducible summand. -/
  blockBasis : ∀ i : ι, Module.Basis (Fin (dim i)) 𝕜 (V_sub i).toSubmodule
  /-- Every equivariant endomorphism has zero or scalar-identity blocks in the collected basis. -/
  equivariant_block_scalar :
    ∀ (T : ρ.endSubalgebra) (i j : ι),
      (∀ (r : Fin (dim i)) (s : Fin (dim j)),
        LinearMap.toMatrix (isInternal.collectedBasis blockBasis)
          (isInternal.collectedBasis blockBasis) T.1 ⟨i, r⟩ ⟨j, s⟩ = 0) ∨
      (dim i = dim j ∧ ∃ c : 𝕜,
        ∀ (r : Fin (dim i)) (s : Fin (dim j)),
          LinearMap.toMatrix (isInternal.collectedBasis blockBasis)
            (isInternal.collectedBasis blockBasis) T.1 ⟨i, r⟩ ⟨j, s⟩ =
            if (r : ℕ) = (s : ℕ) then c else 0)

private lemma basis_repr_eq_of_eq_sum {𝕜 α V : Type*} [Semiring 𝕜] [AddCommMonoid V]
    [Module 𝕜 V] [Fintype α] (b : Module.Basis α 𝕜 V)
    (y : V) (f : α → 𝕜) (hy : y = ∑ q : α, f q • b q) (p : α) :
    b.repr y p = f p := by
  classical
  change Finsupp.lapply (R := 𝕜) p (b.repr y) = f p
  rw [hy, map_sum, map_sum]
  simp [Module.Basis.repr_self, Finsupp.single_apply]

namespace SymmetryAdaptedBasis

/-- The collected ordered basis of `V` associated to a symmetry-adapted basis. -/
noncomputable def collectedBasis {𝕜 G V ι : Type*} [Field 𝕜] [Monoid G] [AddCommGroup V]
    [Module 𝕜 V] {ρ : Representation 𝕜 G V} [Fintype ι] [DecidableEq ι]
    (B : SymmetryAdaptedBasis ρ ι) : Module.Basis (Σ i : ι, Fin (B.dim i)) 𝕜 V :=
  B.isInternal.collectedBasis B.blockBasis

theorem collectedBasis_def {𝕜 G V ι : Type*} [Field 𝕜] [Monoid G] [AddCommGroup V]
    [Module 𝕜 V] {ρ : Representation 𝕜 G V} [Fintype ι] [DecidableEq ι]
    (B : SymmetryAdaptedBasis ρ ι) :
    B.collectedBasis = B.isInternal.collectedBasis B.blockBasis :=
  (rfl)

/-- Every summand in a symmetry-adapted basis has positive dimension. -/
theorem dim_pos {𝕜 G V ι : Type*} [Field 𝕜] [Monoid G] [AddCommGroup V] [Module 𝕜 V]
    {ρ : Representation 𝕜 G V} [Fintype ι] [DecidableEq ι]
    (B : SymmetryAdaptedBasis ρ ι) (i : ι) : 0 < B.dim i := by
  have _ : Nontrivial (B.V_sub i).toSubmodule := (B.irred i).nontrivial
  have _ : Module.Finite 𝕜 (B.V_sub i).toSubmodule := Module.Finite.of_basis (B.blockBasis i)
  rw [← Fintype.card_fin (B.dim i), ← Module.finrank_eq_card_basis (B.blockBasis i)]
  exact Module.finrank_pos

/-- In the collected symmetry-adapted basis, every `ρ g` is block diagonal. -/
theorem toMatrix_rho_blockDiagonal {𝕜 G V ι : Type*} [Field 𝕜] [Monoid G] [AddCommGroup V]
    [Module 𝕜 V] {ρ : Representation 𝕜 G V} [Fintype ι] [DecidableEq ι]
    (B : SymmetryAdaptedBasis ρ ι) (g : G) {i j : ι} (hij : i ≠ j)
    (r : Fin (B.dim i)) (s : Fin (B.dim j)) :
    LinearMap.toMatrix B.collectedBasis B.collectedBasis (ρ g) ⟨i, r⟩ ⟨j, s⟩ = 0 := by
  rw [collectedBasis_def, LinearMap.toMatrix_apply, DirectSum.IsInternal.collectedBasis_coe]
  have hmem : ρ g ((B.blockBasis j s : (B.V_sub j).toSubmodule) : V) ∈
      (B.V_sub j).toSubmodule :=
    (B.V_sub j).apply_mem_toSubmodule g (B.blockBasis j s).2
  exact B.isInternal.collectedBasis_repr_of_mem_ne B.blockBasis hij.symm hmem

/-- Every diagonal block `(i, i)` of an equivariant endomorphism in a symmetry-adapted basis is
a scalar multiple of the identity. -/
theorem diagBlock_eq_smul_one {𝕜 G V ι : Type*} [Field 𝕜] [Monoid G] [AddCommGroup V]
    [Module 𝕜 V] {ρ : Representation 𝕜 G V} [Fintype ι] [DecidableEq ι]
    (B : SymmetryAdaptedBasis ρ ι) (T : ρ.endSubalgebra) (i : ι) :
    ∃ c : 𝕜, ∀ r s : Fin (B.dim i),
      LinearMap.toMatrix B.collectedBasis B.collectedBasis T.1 ⟨i, r⟩ ⟨i, s⟩ =
        if r = s then c else 0 := by
  rw [collectedBasis_def]
  rcases B.equivariant_block_scalar T i i with h0 | ⟨_, c, hc⟩
  · exact ⟨0, fun r s ↦ by simp [h0 r s]⟩
  · exact ⟨c, fun r s ↦ by simp [hc r s, Fin.ext_iff]⟩

private lemma coeLinearMap_lequivCongrLeft {𝕜 ι ι' V : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [DecidableEq ι] [DecidableEq ι'] (S : ι → Submodule 𝕜 V) (e : ι' ≃ ι) :
    DirectSum.coeLinearMap (fun i' : ι' ↦ S (e.symm.symm i')) =
      DirectSum.coeLinearMap S ∘ₗ (DirectSum.lequivCongrLeft 𝕜 e.symm).symm.toLinearMap := by
  refine DirectSum.linearMap_ext 𝕜 fun i' ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [DirectSum.lequivCongrLeft_symm_lof, DirectSum.coeLinearMap_lof, DirectSum.coeLinearMap_lof]

private lemma isInternal_reindex {𝕜 ι ι' V : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [DecidableEq ι] [DecidableEq ι'] {S : ι → Submodule 𝕜 V}
    (hInt : DirectSum.IsInternal S) (e : ι' ≃ ι) :
    DirectSum.IsInternal (fun i' : ι' ↦ S (e i')) := by
  have h : DirectSum.IsInternal (fun i' : ι' ↦ S (e.symm.symm i')) := by
    change Function.Bijective (DirectSum.coeLinearMap _)
    rw [coeLinearMap_lequivCongrLeft]
    exact hInt.comp (DirectSum.lequivCongrLeft 𝕜 e.symm).symm.bijective
  simpa only [Equiv.symm_symm] using h

private lemma collectedBasis_reindex_toMatrix {𝕜 ι ι' V : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {S : ι → Submodule 𝕜 V} {dim : ι → ℕ} (hInt : DirectSum.IsInternal S)
    (b : ∀ i : ι, Module.Basis (Fin (dim i)) 𝕜 (S i)) (e : ι' ≃ ι)
    (hInt' : DirectSum.IsInternal (fun k' : ι' ↦ S (e k')))
    (f : V →ₗ[𝕜] V) (i' j' : ι') (r : Fin (dim (e i'))) (s : Fin (dim (e j'))) :
    LinearMap.toMatrix (hInt'.collectedBasis fun k' ↦ b (e k'))
        (hInt'.collectedBasis fun k' ↦ b (e k')) f ⟨i', r⟩ ⟨j', s⟩ =
      LinearMap.toMatrix (hInt.collectedBasis b) (hInt.collectedBasis b) f
        ⟨e i', r⟩ ⟨e j', s⟩ := by
  have hB : ∀ (B₀ : Module.Basis (Σ i : ι, Fin (dim i)) 𝕜 V)
      (B₁ : Module.Basis (Σ k' : ι', Fin (dim (e k'))) 𝕜 V),
      (∀ i t, B₀ ⟨i, t⟩ = (b i t : V)) →
      (∀ k' t, B₁ ⟨k', t⟩ = (b (e k') t : V)) →
      LinearMap.toMatrix B₁ B₁ f ⟨i', r⟩ ⟨j', s⟩ =
        LinearMap.toMatrix B₀ B₀ f ⟨e i', r⟩ ⟨e j', s⟩ := by
    intro B₀ B₁ hB₀ hB₁
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hB₁ j' s, ← hB₀ (e j') s]
    set y : V := f (B₀ ⟨e j', s⟩)
    refine basis_repr_eq_of_eq_sum B₁ y (fun q ↦ B₀.repr y ⟨e q.1, q.2⟩) ?_ ⟨i', r⟩
    calc y
        = ∑ p : Σ i : ι, Fin (dim i), B₀.repr y p • B₀ p := (B₀.sum_repr y).symm
      _ = ∑ i : ι, ∑ t : Fin (dim i), B₀.repr y ⟨i, t⟩ • B₀ ⟨i, t⟩ := Fintype.sum_sigma _
      _ = ∑ k' : ι', ∑ t : Fin (dim (e k')), B₀.repr y ⟨e k', t⟩ • B₁ ⟨k', t⟩ := by
          refine (e.sum_comp _).symm.trans (Finset.sum_congr rfl fun k' _ ↦
            Finset.sum_congr rfl fun t _ ↦ ?_)
          rw [hB₀ (e k') t, hB₁ k' t]
      _ = ∑ q : Σ k' : ι', Fin (dim (e k')), B₀.repr y ⟨e q.1, q.2⟩ • B₁ q :=
          (Fintype.sum_sigma fun q : Σ k' : ι', Fin (dim (e k')) ↦
            B₀.repr y ⟨e q.1, q.2⟩ • B₁ q).symm
  exact hB (hInt.collectedBasis b) (hInt'.collectedBasis fun k' ↦ b (e k'))
    (fun i t ↦ congrFun (DirectSum.IsInternal.collectedBasis_coe hInt b) ⟨i, t⟩)
    (fun k' t ↦ congrFun (DirectSum.IsInternal.collectedBasis_coe hInt' (fun k' ↦ b (e k')))
      ⟨k', t⟩)

/-- Reindex a symmetry-adapted basis along an equivalence `e : ι' ≃ ι`. -/
noncomputable def reindex {𝕜 G V ι ι' : Type*} [Field 𝕜] [Monoid G] [AddCommGroup V]
    [Module 𝕜 V] {ρ : Representation 𝕜 G V} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (B : SymmetryAdaptedBasis ρ ι) (e : ι' ≃ ι) :
    SymmetryAdaptedBasis ρ ι' where
  V_sub i' := B.V_sub (e i')
  irred i' := B.irred (e i')
  isInternal := isInternal_reindex B.isInternal e
  dim i' := B.dim (e i')
  blockBasis i' := B.blockBasis (e i')
  equivariant_block_scalar T i' j' := by
    have hcomp := collectedBasis_reindex_toMatrix B.isInternal B.blockBasis e
      (isInternal_reindex B.isInternal e) T.1 i' j'
    rcases B.equivariant_block_scalar T (e i') (e j') with h0 | ⟨hdim, c, hc⟩
    · exact Or.inl fun r s ↦ (hcomp r s).trans (h0 r s)
    · exact Or.inr ⟨hdim, c, fun r s ↦ (hcomp r s).trans (hc r s)⟩

/-- Existence of a symmetry-adapted basis for any finite-dimensional totally real
representation of a finite group (when `|G|` is invertible in `𝕜`), constructed via Maschke's
theorem, the isotypic decomposition of `ρ.asModule`, and
`Representation.isotypicEndSubalgebraEquiv`. -/
theorem exists_of_isTotallyReal {𝕜 G V : Type*} [Field 𝕜] [Group G] [Finite G]
    [NeZero (Nat.card G : 𝕜)] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 G V) (hTR : IsTotallyReal ρ) :
    ∃ m : ℕ, Nonempty (SymmetryAdaptedBasis ρ (Fin m)) := by
  classical
  let M := ρ.asModule
  have hss_rep : ρ.IsSemisimpleRepresentation := inferInstance
  have _ : IsSemisimpleModule 𝕜[G] M :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hss_rep
  have _ : Module.Finite 𝕜 M := Module.Finite.equiv ρ.asModuleEquiv.symm
  have _ : Module.Finite 𝕜[G] M := Module.Finite.of_restrictScalars_finite 𝕜 𝕜[G] M
  have _ : IsNoetherian 𝕜[G] M := inferInstance
  let C := isotypicComponents 𝕜[G] M
  have _ : Finite C := inferInstance
  have _ : Fintype C := Fintype.ofFinite C
  have hcomp_data :
      ∀ c : C, ∃ (n : ℕ) (_ : NeZero n) (S : Submodule 𝕜[G] M),
        S ≤ c.1 ∧ IsSimpleModule 𝕜[G] S ∧ Nonempty (c.1 ≃ₗ[𝕜[G]] Fin n → S) := fun c ↦ by
    have _ : Nontrivial c.1 := inferInstance
    have _ : Module.Finite 𝕜[G] c.1 := Module.IsNoetherian.finite 𝕜[G] c.1
    exact (IsIsotypic.isotypicComponents c.2).submodule_linearEquiv_fun
  choose mult _ S hS_le hS_simple hφ_nonempty using hcomp_data
  let φ : ∀ c : C, c.1 ≃ₗ[𝕜[G]] (Fin (mult c) → S c) := fun c ↦ (hφ_nonempty c).some
  let σ : ∀ c : C, Representation 𝕜 G (S c) :=
    fun c ↦ (Subrepresentation.ofSubmodule' (S c)).toRepresentation
  have hσ_irred : ∀ c : C, (σ c).IsIrreducible := fun c ↦
    Representation.isIrreducible_toRepresentation_of_isAtom
      (Subrepresentation.isSimpleModule_asSubmodule_iff.mp (hS_simple c))
  have hσ_real : ∀ c : C, (σ c).IsOfRealType := fun c ↦
    hTR (Subrepresentation.ofSubmodule' (S c)) (hσ_irred c)
  have hpair : Pairwise fun c₁ c₂ : C ↦ IsEmpty ((σ c₁).Equiv (σ c₂)) := fun c₁ c₂ hne ↦
    ⟨fun e ↦ hne <| Subtype.ext <| by
      have hS_e : (S c₁) ≃ₗ[𝕜[G]] (S c₂) :=
        (Subrepresentation.ofSubmodule' (S c₁)).asModuleEquivAsSubmodule.symm.trans
          ((TauCeti.Representation.asModuleLinearEquivOfEquiv e).trans
            (Subrepresentation.ofSubmodule' (S c₂)).asModuleEquivAsSubmodule)
      rw [eq_isotypicComponent_of_le c₁.2 (hS_le c₁),
        eq_isotypicComponent_of_le c₂.2 (hS_le c₂)]
      exact hS_e.isotypicComponent_eq⟩
  let ι := Σ c : C, Fin (mult c)
  let inj : ∀ p : ι, S p.1 →ₗ[𝕜[G]] M := fun ⟨c, a⟩ ↦
    c.1.subtype ∘ₗ (φ c).symm.toLinearMap ∘ₗ
      LinearMap.single 𝕜[G] (fun _ : Fin (mult c) ↦ S c) a
  have hinj : ∀ p : ι, Function.Injective (inj p) := fun ⟨c, a⟩ x y hxy ↦ by
    simpa using congrFun ((φ c).symm.injective (c.1.injective_subtype hxy)) a
  let V_sub : ι → Subrepresentation ρ :=
    fun p ↦ Subrepresentation.ofSubmodule' (LinearMap.range (inj p))
  have hV_irred : ∀ p : ι, (V_sub p).toRepresentation.IsIrreducible := fun p ↦
    Representation.isIrreducible_toRepresentation_of_isAtom <|
      Subrepresentation.isSimpleModule_asSubmodule_iff.mp <|
        (LinearEquiv.ofInjective (inj p) (hinj p)).isSimpleModule_iff.mp (hS_simple p.1)
  let isC : DirectSum.IsInternal (fun c : C ↦ c.1) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents 𝕜[G] M))
      ((sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents 𝕜[G] M))
  let e_M_ds : M ≃ₗ[𝕜[G]] ⨁ c : C, c.1 :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun c : C ↦ c.1) isC).symm
  let e_ds_pi : (⨁ c : C, c.1) ≃ₗ[𝕜[G]] ⨁ c : C, (Fin (mult c) → S c) :=
    DirectSum.congrLinearEquiv φ
  let e_mod : M ≃ₗ[𝕜[G]] ⨁ c : C, (Fin (mult c) → S c) := e_M_ds.trans e_ds_pi
  let e_iso : ρ.Equiv (Representation.directSum fun c : C ↦
      Representation.pi fun _ : Fin (mult c) ↦ σ c) :=
    { toLinearEquiv := (ρ.asModuleEquiv.symm.restrictScalars 𝕜) ≪≫ₗ (e_mod.restrictScalars 𝕜)
      isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ by
        let x : M := ρ.asModuleEquiv.symm v
        change e_mod (ρ.asModuleEquiv.symm (ρ g v)) = _
        rw [Representation.asModuleEquiv_symm_map_rho, e_mod.map_smul (MonoidAlgebra.of 𝕜 G g) x]
        refine DFinsupp.ext fun c ↦ funext fun a ↦ ?_
        change ((MonoidAlgebra.of 𝕜 G g • e_mod x) c) a =
          ((DirectSum.lmap fun c' ↦ (Representation.pi fun _ : Fin (mult c') ↦ σ c') g)
            (e_mod x)) c a
        rw [DirectSum.smul_apply, DirectSum.lmap_apply, Pi.smul_apply, Representation.pi_apply]
        exact Subtype.ext (Representation.asModuleEquiv_symm_map_rho ρ g
          (ρ.asModuleEquiv ((e_mod x c a : S c) : M))).symm }
  have hInternal : DirectSum.IsInternal (fun p : ι ↦ (V_sub p).toSubmodule) := by
    let equiv_p : ∀ p : ι, (V_sub p).toSubmodule ≃ₗ[𝕜] S p.1 :=
      fun p ↦ ((LinearEquiv.ofInjective (inj p) (hinj p)).restrictScalars 𝕜).symm
    let e_curry : (⨁ p : ι, S p.1) ≃ₗ[𝕜] ⨁ c : C, ⨁ _ : Fin (mult c), S c :=
      DirectSum.sigmaLcurryEquiv 𝕜 (δ := fun c _ ↦ S c)
    let from_sum_a : ∀ c : C, (⨁ _ : Fin (mult c), S c) ≃ₗ[𝕜] c.1 := fun c ↦
      (DirectSum.linearEquivFunOnFintype 𝕜 (Fin (mult c)) (fun _ ↦ S c)).trans
        ((φ c).symm.restrictScalars 𝕜)
    let to_M : (⨁ c : C, c.1) ≃ₗ[𝕜] V :=
      ((LinearEquiv.ofBijective (DirectSum.coeLinearMap fun c : C ↦ c.1) isC).restrictScalars 𝕜
        ).trans ρ.asModuleEquiv
    let full_equiv := ((DirectSum.congrLinearEquiv equiv_p).trans e_curry).trans
      ((DirectSum.congrLinearEquiv from_sum_a).trans to_M)
    have hfull : DirectSum.coeLinearMap (fun p : ι ↦ (V_sub p).toSubmodule) =
        full_equiv.toLinearMap := by
      refine DirectSum.linearMap_ext 𝕜 fun ⟨c, a⟩ ↦ LinearMap.ext fun y ↦ ?_
      obtain ⟨s, hs⟩ := y.2
      have hsy : y = (equiv_p ⟨c, a⟩).symm s := Subtype.ext hs.symm
      subst hsy
      rw [LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
      change (ρ.asModuleEquiv (inj ⟨c, a⟩ s) : V) =
        full_equiv (DirectSum.lof 𝕜 ι _ ⟨c, a⟩ ((equiv_p ⟨c, a⟩).symm s))
      simp only [full_equiv, LinearEquiv.trans_apply]
      rw [DirectSum.coe_congrLinearEquiv equiv_p, DirectSum.lmap_lof, LinearEquiv.coe_coe,
        (equiv_p ⟨c, a⟩).apply_symm_apply s]
      have h2 : e_curry (DirectSum.lof 𝕜 ι (fun p ↦ S p.1) ⟨c, a⟩ s) =
          DirectSum.lof 𝕜 C (fun c ↦ ⨁ _ : Fin (mult c), S c) c
            (DirectSum.lof 𝕜 (Fin (mult c)) (fun _ ↦ S c) a s) := by
        rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
        exact DFinsupp.sigmaCurry_single (α := fun c ↦ Fin (mult c)) (δ := fun c _ ↦ S c) ⟨c, a⟩ s
      rw [h2, DirectSum.coe_congrLinearEquiv from_sum_a, DirectSum.lmap_lof]
      change (ρ.asModuleEquiv (inj ⟨c, a⟩ s) : V) = ρ.asModuleEquiv
        (DirectSum.coeLinearMap (fun c : C ↦ c.1) (DirectSum.lof 𝕜 C _ c ((φ c).symm _)))
      rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]; rfl
    change Function.Bijective (DirectSum.coeLinearMap _)
    rw [hfull]; exact full_equiv.bijective
  let dim_c : C → ℕ := fun c ↦ Module.finrank 𝕜 (S c)
  have _ (c : C) : FiniteDimensional 𝕜 (S c) :=
    Submodule.finiteDimensional_of_le (show ((S c).restrictScalars 𝕜 : Submodule 𝕜 M) ≤ ⊤ from
      le_top)
  let b_c (c : C) : Module.Basis (Fin (dim_c c)) 𝕜 (S c) := Module.finBasis 𝕜 (S c)
  let block_equiv (p : ι) : S p.1 ≃ₗ[𝕜] (V_sub p).toSubmodule :=
    (LinearEquiv.ofInjective (inj p) (hinj p)).restrictScalars 𝕜
  let blockBasis (p : ι) : Module.Basis (Fin (dim_c p.1)) 𝕜 (V_sub p).toSubmodule :=
    (b_c p.1).map (block_equiv p)
  let B_coll := hInternal.collectedBasis blockBasis
  have he_inj (c₂ : C) (a₂ : Fin (mult c₂)) (w : S c₂) :
      e_iso (ρ.asModuleEquiv (inj ⟨c₂, a₂⟩ w)) =
        DirectSum.of (fun c : C ↦ Fin (mult c) → S c) c₂ (Pi.single a₂ w) := by
    have h_em : e_M_ds (inj ⟨c₂, a₂⟩ w) =
        DirectSum.lof 𝕜[G] C (fun c ↦ c.1) c₂ ((φ c₂).symm (Pi.single a₂ w)) := by
      apply e_M_ds.symm.injective; rw [e_M_ds.symm_apply_apply]
      change inj ⟨c₂, a₂⟩ w = DirectSum.coeLinearMap (fun c : C ↦ c.1)
        (DirectSum.lof 𝕜[G] C (fun c ↦ c.1) c₂ ((φ c₂).symm (Pi.single a₂ w)))
      rw [DirectSum.coeLinearMap_lof]; rfl
    change e_ds_pi (e_M_ds (ρ.asModuleEquiv.symm (ρ.asModuleEquiv (inj ⟨c₂, a₂⟩ w)))) = _
    rw [LinearEquiv.symm_apply_apply, h_em]
    dsimp [e_ds_pi]
    rw [DirectSum.coe_congrLinearEquiv φ, DirectSum.lmap_lof, LinearEquiv.coe_coe,
      (φ c₂).apply_symm_apply, DirectSum.lof_eq_of]
  have hdsum_eval (dsum : ⨁ p : ι, (V_sub p).toSubmodule) (c₁ : C) (a₁ : Fin (mult c₁)) :
      e_iso (DirectSum.coeLinearMap (fun p : ι ↦ (V_sub p).toSubmodule) dsum) c₁ a₁ =
        (block_equiv ⟨c₁, a₁⟩).symm (dsum ⟨c₁, a₁⟩) := by
    induction dsum using DirectSum.induction_on with
    | zero => simp
    | of p z =>
      rcases p with ⟨c, a⟩
      let w : S c := (block_equiv ⟨c, a⟩).symm z
      have hz : z = block_equiv ⟨c, a⟩ w := ((block_equiv ⟨c, a⟩).apply_symm_apply z).symm
      have hcoe_z : DirectSum.coeLinearMap (fun p : ι ↦ (V_sub p).toSubmodule)
          (DirectSum.of (fun p ↦ (V_sub p).toSubmodule) ⟨c, a⟩ z) =
          ρ.asModuleEquiv (inj ⟨c, a⟩ w) := by
        rw [← DirectSum.lof_eq_of 𝕜, DirectSum.coeLinearMap_lof, hz]; rfl
      rw [hcoe_z, he_inj]
      by_cases hc : c = c₁
      · subst hc; by_cases ha : a = a₁
        · subst ha; simp [DirectSum.of_eq_same]; rfl
        · have hne : (⟨c, a⟩ : ι) ≠ ⟨c, a₁⟩ := fun h ↦ ha (by simpa using h)
          simp [DirectSum.of_eq_same, Pi.single_eq_of_ne (Ne.symm ha),
            DirectSum.of_eq_of_ne (h := hne.symm)]
      · have hne : (⟨c, a⟩ : ι) ≠ ⟨c₁, a₁⟩ := fun h ↦ hc (congrArg Sigma.fst h)
        simp [DirectSum.of_eq_of_ne c c₁ _ (Ne.symm hc), DirectSum.of_eq_of_ne (h := hne.symm)]
    | add x y hx hy => simp [map_add, DirectSum.add_apply, hx, hy]
  let W_iso := Representation.isotypicEndSubalgebraEquiv hpair e_iso
  have hcomp_eval (T : ρ.endSubalgebra) (c₁ : C) (a₁ : Fin (mult c₁))
      (c₂ : C) (a₂ : Fin (mult c₂)) (r : Fin (dim_c c₁)) (s : Fin (dim_c c₂)) :
      LinearMap.toMatrix B_coll B_coll T.1 ⟨⟨c₁, a₁⟩, r⟩ ⟨⟨c₂, a₂⟩, s⟩ =
        (b_c c₁).repr (e_iso (T.1 (e_iso.symm (DirectSum.of _ c₂
          (Pi.single a₂ (b_c c₂ s))))) c₁ a₁) r := by
    rw [LinearMap.toMatrix_apply]; dsimp only [B_coll]
    rw [DirectSum.IsInternal.collectedBasis_coe]
    have h_in : (blockBasis ⟨c₂, a₂⟩ s : V) =
        e_iso.symm (DirectSum.of (fun c : C ↦ Fin (mult c) → S c) c₂
          (Pi.single a₂ (b_c c₂ s))) := by
      apply e_iso.toLinearEquiv.injective
      change e_iso (blockBasis ⟨c₂, a₂⟩ s : V) = e_iso.toLinearEquiv (e_iso.toLinearEquiv.symm _)
      rw [LinearEquiv.apply_symm_apply]; exact he_inj c₂ a₂ (b_c c₂ s)
    dsimp only; rw [h_in]
    set y : V := T.1 (e_iso.symm (DirectSum.of _ c₂ (Pi.single a₂ (b_c c₂ s))))
    let φ_int := LinearEquiv.ofBijective (DirectSum.coeLinearMap
      (fun p : ι ↦ (V_sub p).toSubmodule)) hInternal
    have hrepr_y : (hInternal.collectedBasis blockBasis).repr y ⟨⟨c₁, a₁⟩, r⟩ =
        (blockBasis ⟨c₁, a₁⟩).repr (φ_int.symm y ⟨c₁, a₁⟩) r := by
      change (sigmaFinsuppLequivDFinsupp 𝕜).symm
        (DFinsupp.mapRange (fun p ↦ (blockBasis p).repr) (fun _ ↦ map_zero _) (φ_int.symm y))
        ⟨⟨c₁, a₁⟩, r⟩ = _
      simp
    rw [hrepr_y]
    change ((b_c c₁).map (block_equiv ⟨c₁, a₁⟩)).repr (φ_int.symm y ⟨c₁, a₁⟩) r = _
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply, ← hdsum_eval (φ_int.symm y) c₁ a₁,
      show DirectSum.coeLinearMap _ (φ_int.symm y) = y from φ_int.apply_symm_apply y]
  have hblocks :
      ∀ (T : ρ.endSubalgebra) (p₁ p₂ : ι),
        (∀ r s, LinearMap.toMatrix B_coll B_coll T.1 ⟨p₁, r⟩ ⟨p₂, s⟩ = 0) ∨
        (dim_c p₁.1 = dim_c p₂.1 ∧ ∃ α : 𝕜,
          ∀ r s, LinearMap.toMatrix B_coll B_coll T.1 ⟨p₁, r⟩ ⟨p₂, s⟩ =
            if (r : ℕ) = (s : ℕ) then α else 0) := by
    intro T ⟨c₁, a₁⟩ ⟨c₂, a₂⟩
    by_cases hc : c₁ = c₂
    · subst hc
      obtain ⟨α, hα⟩ := (hσ_real c₁).exists_smul_eq (W_iso T c₁ a₁ a₂)
      refine Or.inr ⟨rfl, α, fun r s ↦ ?_⟩
      rw [hcomp_eval T c₁ a₁ c₁ a₂ r s,
        ← Representation.coe_isotypicEndSubalgebraEquiv_apply hpair e_iso T c₁ a₁ a₂ (b_c c₁ s),
        hα (b_c c₁ s), map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul]
      by_cases hrs : r = s
      · subst hrs; simp
      · simp [Ne.symm hrs, Fin.ext_iff.not.mp hrs]
    · refine Or.inl fun r s ↦ ?_
      rw [hcomp_eval T c₁ a₁ c₂ a₂ r s]
      let T_map : (σ c₂).IntertwiningMap (σ c₁) :=
        { toFun := fun w ↦ e_iso (T.1 (e_iso.symm (DirectSum.of _ c₂ (Pi.single a₂ w)))) c₁ a₁
          map_add' := fun x y ↦ by
            rw [Pi.single_add, map_add, map_add, map_add, map_add,
              DirectSum.add_apply, Pi.add_apply]
          map_smul' := fun r x ↦ by
            rw [Pi.single_smul, ← DirectSum.lof_eq_of 𝕜 C (fun c ↦ Fin (mult c) → S c) c₂,
              map_smul, DirectSum.lof_eq_of, map_smul, map_smul, map_smul,
              DirectSum.smul_apply, Pi.smul_apply, RingHom.id_apply]
          isIntertwining' := fun g ↦ LinearMap.ext fun w ↦ by
            have hof_g : DirectSum.of (fun c : C ↦ Fin (mult c) → S c) c₂
                (Pi.single a₂ (σ c₂ g w)) =
                (Representation.directSum fun c : C ↦
                  Representation.pi fun _ : Fin (mult c) ↦ σ c) g
                  (DirectSum.of (fun c : C ↦ Fin (mult c) → S c) c₂ (Pi.single a₂ w)) := by
              refine DFinsupp.ext fun c' ↦ ?_
              rw [Representation.directSum_apply, DirectSum.lmap_apply]
              by_cases hc' : c₂ = c'
              · subst hc'; simp only [DirectSum.of_eq_same]; ext a'
                by_cases ha' : a₂ = a' <;> simp [ha']
              · simp [DirectSum.of_eq_of_ne c₂ c' _ (Ne.symm hc')]
            have h1 := Representation.IntertwiningMap.isIntertwining _ _
              e_iso.symm.toIntertwiningMap g (DirectSum.of _ c₂ (Pi.single a₂ w))
            have h2 := LinearMap.congr_fun ((Representation.mem_endSubalgebra_iff.mp T.2) g)
              (e_iso.symm (DirectSum.of _ c₂ (Pi.single a₂ w)))
            have h3 := Representation.IntertwiningMap.isIntertwining _ _
              e_iso.toIntertwiningMap g
              (T.1 (e_iso.symm (DirectSum.of _ c₂ (Pi.single a₂ w))))
            have h_eq := hof_g ▸ (congrArg e_iso ((congrArg T.1 h1).trans h2)).trans h3
            simpa [Representation.directSum_apply, DirectSum.lmap_apply] using
              congrFun (congrArg (fun z ↦ z c₁) h_eq) a₁ }
      have : (σ c₂).IsIrreducible := hσ_irred c₂
      have : (σ c₁).IsIrreducible := hσ_irred c₁
      have hw : T_map (b_c c₂ s) = 0 := by
        rw [schur_intertwining_eq_zero_of_nonIso (hpair (Ne.symm hc)) T_map]; rfl
      change (b_c c₁).repr (T_map (b_c c₂ s)) r = 0
      rw [hw, map_zero, Finsupp.zero_apply]
  let B_raw : SymmetryAdaptedBasis ρ ι :=
    { V_sub := V_sub, irred := hV_irred, isInternal := hInternal,
      dim := fun p ↦ dim_c p.1, blockBasis := blockBasis, equivariant_block_scalar := hblocks }
  exact ⟨Fintype.card ι, ⟨B_raw.reindex (Fintype.equivFin ι).symm⟩⟩

/-- Existence of a symmetry-adapted basis for any finite-dimensional representation of a finite
group over an algebraically closed field (when `|G|` is invertible in `𝕜`). -/
theorem exists_of_isAlgClosed {𝕜 G V : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [Group G] [Finite G]
    [NeZero (Nat.card G : 𝕜)] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 G V) :
    ∃ m : ℕ, Nonempty (SymmetryAdaptedBasis ρ (Fin m)) :=
  exists_of_isTotallyReal ρ (isTotallyReal_of_isAlgClosed ρ)

end SymmetryAdaptedBasis

end SymmetryAdapted

/-! ### 3. Block Partitions and Matrix Symmetry-Adapted Decompositions -/

section MatrixBlocks

/-- Right inverse identity `(M : Matrix) * (M : Matrix)⁻¹ = 1` for `M ∈ GL_n(𝕜)`. -/
theorem gl_mul_inv {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) 𝕜) :
    (M : Matrix (Fin n) (Fin n) 𝕜) * (M : Matrix (Fin n) (Fin n) 𝕜)⁻¹ = 1 := by
  rw [← Matrix.GeneralLinearGroup.coe_inv, ← Matrix.GeneralLinearGroup.coe_mul,
    mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]

/-- Left inverse identity `(M : Matrix)⁻¹ * (M : Matrix) = 1` for `M ∈ GL_n(𝕜)`. -/
theorem gl_inv_mul {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) 𝕜) :
    (M : Matrix (Fin n) (Fin n) 𝕜)⁻¹ * (M : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
  rw [← Matrix.GeneralLinearGroup.coe_inv, ← Matrix.GeneralLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]

/-- Multiplicativity of conjugation `(M * A * M⁻¹) * (M * B * M⁻¹) = M * (A * B) * M⁻¹` for
`M ∈ GL_n(𝕜)`. -/
theorem gl_conj_mul {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) 𝕜) (A B : Matrix (Fin n) (Fin n) 𝕜) :
    ((M : Matrix (Fin n) (Fin n) 𝕜) * A * (M : Matrix (Fin n) (Fin n) 𝕜)⁻¹) *
      ((M : Matrix (Fin n) (Fin n) 𝕜) * B * (M : Matrix (Fin n) (Fin n) 𝕜)⁻¹) =
      (M : Matrix (Fin n) (Fin n) 𝕜) * (A * B) * (M : Matrix (Fin n) (Fin n) 𝕜)⁻¹ := by
  let Mmat : Matrix (Fin n) (Fin n) 𝕜 := M
  calc Mmat * A * Mmat⁻¹ * (Mmat * B * Mmat⁻¹)
      = Mmat * A * (Mmat⁻¹ * Mmat) * B * Mmat⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Mmat * (A * B) * Mmat⁻¹ := by rw [gl_inv_mul M, Matrix.mul_one, Matrix.mul_assoc Mmat A B]

/-- Injectivity of matrix conjugation by `M ∈ GL_n(𝕜)`. -/
theorem gl_conj_eq_iff {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) 𝕜) (A B : Matrix (Fin n) (Fin n) 𝕜) :
    (M : Matrix (Fin n) (Fin n) 𝕜) * A * (M : Matrix (Fin n) (Fin n) 𝕜)⁻¹ =
      (M : Matrix (Fin n) (Fin n) 𝕜) * B * (M : Matrix (Fin n) (Fin n) 𝕜)⁻¹ ↔ A = B := by
  let Mmat : Matrix (Fin n) (Fin n) 𝕜 := M
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h' := congrArg (fun X : Matrix (Fin n) (Fin n) 𝕜 ↦ Mmat⁻¹ * X * Mmat) h
  have un (C : Matrix (Fin n) (Fin n) 𝕜) : Mmat⁻¹ * (Mmat * C * Mmat⁻¹) * Mmat = C := by
    calc Mmat⁻¹ * (Mmat * C * Mmat⁻¹) * Mmat
        = (Mmat⁻¹ * Mmat) * C * (Mmat⁻¹ * Mmat) := by simp only [Matrix.mul_assoc]
      _ = C := by rw [gl_inv_mul M, Matrix.one_mul, Matrix.mul_one]
  rwa [un A, un B] at h'

/-- Reindexing rows and columns along equivalences is injective on matrices. -/
theorem submatrix_equiv_injective {α β 𝕜 : Type*} (e₁ e₂ : α ≃ β) :
    Function.Injective fun A : Matrix β β 𝕜 ↦ A.submatrix e₁ e₂ := fun _ _ h ↦
  Matrix.ext fun i j ↦ by simpa using congrFun (congrFun h (e₁.symm i)) (e₂.symm j)

/-- Split off the `0`-th fiber of a dependent `Fin (m + 1)` sigma type. -/
@[expose] def sigmaSuccEquiv {m : ℕ} (α : Fin (m + 1) → Type*) :
    (Σ j : Fin (m + 1), α j) ≃ α 0 ⊕ (Σ j : Fin m, α j.succ) where
  toFun p := match p with
    | ⟨⟨0, _⟩, r⟩ => Sum.inl r
    | ⟨⟨k + 1, hk⟩, r⟩ => Sum.inr ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, r⟩
  invFun s := match s with
    | Sum.inl r => ⟨0, r⟩
    | Sum.inr ⟨j, r⟩ => ⟨j.succ, r⟩
  left_inv p := by rcases p with ⟨⟨_ | k, hk⟩, r⟩ <;> rfl
  right_inv s := by rcases s with r | ⟨⟨k, hk⟩, r⟩ <;> rfl

/-- Flatten `(Σ j : Fin m, Fin (d j))` onto `Fin (∑ j, d j)` in block order. -/
@[expose] def sigmaFinEquivSum :
    ∀ {m : ℕ} (d : Fin m → ℕ), (Σ j : Fin m, Fin (d j)) ≃ Fin (∑ j : Fin m, d j)
  | 0, d => (Equiv.equivOfIsEmpty (Σ j : Fin 0, Fin (d j)) (Fin 0)).trans
      (finCongr (Fin.sum_univ_zero d).symm)
  | _ + 1, d =>
    ((sigmaSuccEquiv fun j ↦ Fin (d j)).trans
      (Equiv.sumCongr (Equiv.refl _) (sigmaFinEquivSum (fun j ↦ d j.succ)))).trans
      (finSumFinEquiv.trans (finCongr (Fin.sum_univ_succ d).symm))

/-- Canonical bijection flattening a dependent block index `(j, r)` with `j : Fin m` and
`r : Fin (d j)` onto `Fin n₃` when `∑ j, d j = n₃`. -/
@[expose] def blockEquiv {m n₃ : ℕ} (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃) :
    (Σ j : Fin m, Fin (d j)) ≃ Fin n₃ :=
  (sigmaFinEquivSum d).trans (finCongr hd)

/-- Auxiliary $n_3 \times m$ block-indicator matrix $V$ whose $j$-th column has ones on block
$j$ of size $d_j$ and zeros elsewhere. -/
def auxBlockOnesMatrix (𝕜 : Type*) [Zero 𝕜] [One 𝕜] {m n₃ : ℕ} (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) : Matrix (Fin n₃) (Fin m) 𝕜 :=
  Matrix.of fun k j ↦ if ((blockEquiv d hd).symm k).1 = j then 1 else 0

theorem auxBlockOnesMatrix_def (𝕜 : Type*) [Zero 𝕜] [One 𝕜] {m n₃ : ℕ} (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) :
    auxBlockOnesMatrix 𝕜 d hd =
      Matrix.of fun k j ↦ if ((blockEquiv d hd).symm k).1 = j then 1 else 0 := (rfl)

@[simp, grind =]
theorem auxBlockOnesMatrix_apply (𝕜 : Type*) [Zero 𝕜] [One 𝕜] {m n₃ : ℕ} (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) (k : Fin n₃) (j : Fin m) :
    auxBlockOnesMatrix 𝕜 d hd k j = if ((blockEquiv d hd).symm k).1 = j then 1 else 0 := (rfl)

/-- Multiplying the block-indicator matrix $V$ by $c \in \mathbb{k}^m$ replicates $c_j$ across
every index in block $j$. -/
theorem auxBlockOnesMatrix_mulVec {𝕜 : Type*} [Semiring 𝕜] {m n₃ : ℕ} (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) (c : Fin m → 𝕜) (k : Fin n₃) :
    (auxBlockOnesMatrix 𝕜 d hd *ᵥ c) k = c ((blockEquiv d hd).symm k).1 := by
  simp only [Matrix.mulVec, dotProduct, auxBlockOnesMatrix_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Evaluating `V *ᵥ c` at `blockEquiv d hd ⟨j, r⟩` recovers `c j`. -/
theorem auxBlockOnesMatrix_mulVec_blockEquiv {𝕜 : Type*} [Semiring 𝕜] {m n₃ : ℕ}
    (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃) (c : Fin m → 𝕜) (j : Fin m) (r : Fin (d j)) :
    (auxBlockOnesMatrix 𝕜 d hd *ᵥ c) (blockEquiv d hd ⟨j, r⟩) = c j := by
  rw [auxBlockOnesMatrix_mulVec, Equiv.symm_apply_apply]

/-- Conjugating `Matrix.diagonal (V *ᵥ c)` by `blockEquiv` yields the block-scalar matrix
$\mathrm{bdiag}(c_1 I_{d_1}, \dots, c_m I_{d_m})$. -/
theorem diagonal_auxBlockOnesMatrix_mulVec_submatrix {𝕜 : Type*} [Semiring 𝕜] {m n₃ : ℕ}
    (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃) (c : Fin m → 𝕜) :
    (Matrix.diagonal (auxBlockOnesMatrix 𝕜 d hd *ᵥ c)).submatrix
        (blockEquiv d hd) (blockEquiv d hd) =
      Matrix.blockDiagonal' fun j : Fin m ↦ c j • (1 : Matrix (Fin (d j)) (Fin (d j)) 𝕜) := by
  ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Equiv.apply_eq_iff_eq,
    Matrix.blockDiagonal'_apply]
  by_cases hj : j₁ = j₂
  · subst hj; simp [auxBlockOnesMatrix_mulVec_blockEquiv, Matrix.one_apply]
  · have hne : (⟨j₁, r₁⟩ : Σ j, Fin (d j)) ≠ ⟨j₂, r₂⟩ := fun h ↦ hj (congrArg Sigma.fst h)
    simp [hj, hne]

/-- A matrix $A \in \mathbb{k}^{n_3 \times n_3}$ is *block diagonal with respect to the
partition `d`* if all entries connecting distinct blocks vanish. -/
def IsBlockDiagBy {𝕜 : Type*} [Zero 𝕜] {m n₃ : ℕ} (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) (A : Matrix (Fin n₃) (Fin n₃) 𝕜) : Prop :=
  ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ∀ (r₁ : Fin (d j₁)) (r₂ : Fin (d j₂)),
    A (blockEquiv d hd ⟨j₁, r₁⟩) (blockEquiv d hd ⟨j₂, r₂⟩) = 0

theorem isBlockDiagBy_def {𝕜 : Type*} [Zero 𝕜] {m n₃ : ℕ} (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) (A : Matrix (Fin n₃) (Fin n₃) 𝕜) :
    IsBlockDiagBy d hd A = (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ∀ (r₁ : Fin (d j₁)) (r₂ : Fin (d j₂)),
      A (blockEquiv d hd ⟨j₁, r₁⟩) (blockEquiv d hd ⟨j₂, r₂⟩) = 0) := (rfl)

@[simp, grind =]
theorem isBlockDiagBy_iff {𝕜 : Type*} [Zero 𝕜] {m n₃ : ℕ} (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) (A : Matrix (Fin n₃) (Fin n₃) 𝕜) :
    IsBlockDiagBy d hd A ↔ ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ∀ (r₁ : Fin (d j₁)) (r₂ : Fin (d j₂)),
      A (blockEquiv d hd ⟨j₁, r₁⟩) (blockEquiv d hd ⟨j₂, r₂⟩) = 0 := Iff.rfl

/-- Reindexing a `d`-block-diagonal matrix along `blockEquiv d hd` exhibits it as a
`Matrix.blockDiagonal'` of its diagonal blocks. -/
theorem eq_submatrix_blockDiagonal'_of_isBlockDiagBy {𝕜 : Type*} [Zero 𝕜] {m n₃ : ℕ}
    {d : Fin m → ℕ} {hd : ∑ j : Fin m, d j = n₃} {A : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hA : IsBlockDiagBy d hd A) :
    A.submatrix (blockEquiv d hd) (blockEquiv d hd) =
      Matrix.blockDiagonal' fun j : Fin m ↦
        A.submatrix (fun r : Fin (d j) ↦ blockEquiv d hd ⟨j, r⟩)
          (fun r : Fin (d j) ↦ blockEquiv d hd ⟨j, r⟩) := by
  ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
  by_cases hj : j₁ = j₂
  · subst hj; simp [Matrix.blockDiagonal'_apply_eq]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hj, hA j₁ j₂ hj r₁ r₂]

/-- Every diagonal matrix is block diagonal with respect to any partition `d`. -/
theorem isBlockDiagBy_diagonal {𝕜 : Type*} [Zero 𝕜] {m n₃ : ℕ} (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) (v : Fin n₃ → 𝕜) :
    IsBlockDiagBy d hd (Matrix.diagonal v) := fun _ _ hj _ _ ↦
  Matrix.diagonal_apply_ne _ fun h ↦ hj (congrArg Sigma.fst ((blockEquiv d hd).injective h))

/-- The linear representation on `Fin n → 𝕜` induced by a matrix group homomorphism
`ρ : G →* Matrix.GeneralLinearGroup (Fin n) 𝕜`. -/
def matrixGLRep {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) 𝕜) : Representation 𝕜 G (Fin n → 𝕜) where
  toFun g := Matrix.mulVecLin (ρ g : Matrix (Fin n) (Fin n) 𝕜)
  map_one' := by ext v i; simp
  map_mul' g₁ g₂ := by ext v i; simp

theorem matrixGLRep_def {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) 𝕜) (g : G) :
    matrixGLRep ρ g = Matrix.mulVecLin (ρ g : Matrix (Fin n) (Fin n) 𝕜) := (rfl)

@[simp, grind =]
theorem matrixGLRep_apply {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) 𝕜) (g : G) (v : Fin n → 𝕜) :
    matrixGLRep ρ g v = (ρ g : Matrix (Fin n) (Fin n) 𝕜) *ᵥ v := (rfl)

/-- The $j$-th diagonal block of $M \rho(g) M^{-1}$ under the block partition `d`. -/
noncomputable def adaptedBlockMatrix {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {m n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (g : G) (j : Fin m) : Matrix (Fin (d j)) (Fin (d j)) 𝕜 :=
  ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *
      (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹).submatrix
    (fun r : Fin (d j) ↦ blockEquiv d hd ⟨j, r⟩)
    (fun r : Fin (d j) ↦ blockEquiv d hd ⟨j, r⟩)

theorem adaptedBlockMatrix_def {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {m n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (g : G) (j : Fin m) :
    adaptedBlockMatrix M d hd ρ g j =
      ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *
          (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹).submatrix
        (fun r : Fin (d j) ↦ blockEquiv d hd ⟨j, r⟩)
        (fun r : Fin (d j) ↦ blockEquiv d hd ⟨j, r⟩) := (rfl)

private lemma adaptedBlockMatrix_one {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {m n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (j : Fin m) : adaptedBlockMatrix M d hd ρ 1 j = 1 := by
  ext r s; simp [adaptedBlockMatrix_def, gl_mul_inv M, Matrix.one_apply]

private lemma adaptedBlockMatrix_mul {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {m n₃ : ℕ}
    {M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜} {d : Fin m → ℕ}
    {hd : ∑ j : Fin m, d j = n₃} {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜}
    (hblock : ∀ g : G, IsBlockDiagBy d hd
      ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *
        (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹))
    (g₁ g₂ : G) (j : Fin m) :
    adaptedBlockMatrix M d hd ρ (g₁ * g₂) j =
      adaptedBlockMatrix M d hd ρ g₁ j * adaptedBlockMatrix M d hd ρ g₂ j := by
  let e := blockEquiv d hd
  let Rhat (g : G) : Matrix (Fin n₃) (Fin n₃) 𝕜 :=
    (M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *
      (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹
  have hconj : Rhat (g₁ * g₂) = Rhat g₁ * Rhat g₂ := by
    simp only [Rhat, map_mul, Matrix.GeneralLinearGroup.coe_mul, gl_conj_mul]
  have hbd := congrArg (fun X : Matrix (Fin n₃) (Fin n₃) 𝕜 ↦ X.submatrix e e) hconj
  rw [← Matrix.submatrix_mul_equiv (Rhat g₁) (Rhat g₂) e e e,
    eq_submatrix_blockDiagonal'_of_isBlockDiagBy (hblock (g₁ * g₂)),
    eq_submatrix_blockDiagonal'_of_isBlockDiagBy (hblock g₁),
    eq_submatrix_blockDiagonal'_of_isBlockDiagBy (hblock g₂), ← Matrix.blockDiagonal'_mul] at hbd
  exact congrFun (Matrix.blockDiagonal'_injective hbd) j

/-- The subrepresentation of $g \mapsto M \rho(g) M^{-1}$ on the $j$-th diagonal block
$\mathbb{k}^{d_j}$ when $M \rho(g) M^{-1}$ is block diagonal with respect to `d`. -/
noncomputable def adaptedBlockRep {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {m n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃) (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (hblock : ∀ g : G, IsBlockDiagBy d hd
      ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *
        (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹))
    (j : Fin m) : Representation 𝕜 G (Fin (d j) → 𝕜) where
  toFun g := Matrix.mulVecLin (adaptedBlockMatrix M d hd ρ g j)
  map_one' := by ext v r; simp [adaptedBlockMatrix_one]
  map_mul' g₁ g₂ := by ext v r; simp [adaptedBlockMatrix_mul hblock]

theorem adaptedBlockRep_def {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {m n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (hblock : ∀ g : G, IsBlockDiagBy d hd ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *
      (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) * (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹))
    (j : Fin m) (g : G) :
    adaptedBlockRep M d hd ρ hblock j g = Matrix.mulVecLin (adaptedBlockMatrix M d hd ρ g j) :=
  (rfl)

@[simp, grind =]
theorem adaptedBlockRep_apply {𝕜 G : Type*} [CommRing 𝕜] [Monoid G] {m n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜)
    (hblock : ∀ g : G, IsBlockDiagBy d hd ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *
      (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) * (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹))
    (j : Fin m) (g : G) (v : Fin (d j) → 𝕜) :
    adaptedBlockRep M d hd ρ hblock j g v = adaptedBlockMatrix M d hd ρ g j *ᵥ v := (rfl)

/-- A matrix $M \in \mathrm{GL}_{n_3}(\mathbb{k})$ gives a *symmetry-adapted block decomposition*
for $\rho : G \to \mathrm{GL}_{n_3}(\mathbb{k})$ with block sizes `d` if every
$M \rho(g) M^{-1}$ is block diagonal with respect to `d` and each diagonal block carries an
irreducible representation of real (scalar-endomorphism) type. -/
structure IsSymmetryAdaptedMatrix {𝕜 G : Type*} [Field 𝕜] [Monoid G] {m n₃ : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (d : Fin m → ℕ)
    (hd : ∑ j : Fin m, d j = n₃)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) : Prop where
  /-- Each conjugated group element is block diagonal with respect to the partition `d`. -/
  blockDiag : ∀ g : G, IsBlockDiagBy d hd
    ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *
      (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹)
  /-- Each diagonal block carries an irreducible representation. -/
  blockIrred : ∀ j : Fin m, (adaptedBlockRep M d hd ρ blockDiag j).IsIrreducible
  /-- Each diagonal block representation is of real (scalar-endomorphism) type. -/
  blockReal : ∀ j : Fin m, (adaptedBlockRep M d hd ρ blockDiag j).IsOfRealType

/-- Over an algebraically closed field, irreducibility of each block automatically implies
real (scalar-endomorphism) type. -/
theorem IsSymmetryAdaptedMatrix.of_isAlgClosed {𝕜 G : Type*} [Field 𝕜] [IsAlgClosed 𝕜]
    [Monoid G] {m n₃ : ℕ} {M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜} {d : Fin m → ℕ}
    {hd : ∑ j : Fin m, d j = n₃} {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜}
    (hblock : ∀ g : G, IsBlockDiagBy d hd ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) *
      (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) * (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹))
    (hirred : ∀ j : Fin m, (adaptedBlockRep M d hd ρ hblock j).IsIrreducible) :
    IsSymmetryAdaptedMatrix M d hd ρ where
  blockDiag := hblock
  blockIrred := hirred
  blockReal j :=
    let _ := hirred j
    Representation.IsIrreducible.isOfRealType_of_isAlgClosed _

/-- Extract a symmetry-adapted matrix $M \in \mathrm{GL}_{n_3}(\mathbb{k})$ from any
`SymmetryAdaptedBasis` whose irreducible constituents are of real type. -/
theorem SymmetryAdaptedBasis.toIsSymmetryAdaptedMatrix {𝕜 G : Type*} [Field 𝕜] [Monoid G]
    {m n₃ : ℕ} {ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜}
    (B : SymmetryAdaptedBasis (matrixGLRep ρ) (Fin m))
    (hTR : ∀ j : Fin m, (B.V_sub j).toRepresentation.IsOfRealType) :
    ∃ (hd : ∑ j : Fin m, B.dim j = n₃) (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜),
      IsSymmetryAdaptedMatrix M B.dim hd ρ := by
  have hd : ∑ j : Fin m, B.dim j = n₃ := by
    have hcard := Module.finrank_eq_card_basis B.collectedBasis
    rw [Module.finrank_fin_fun, Fintype.card_sigma] at hcard
    simpa using hcard.symm
  let e := blockEquiv B.dim hd
  let B_fin : Module.Basis (Fin n₃) 𝕜 (Fin n₃ → 𝕜) := B.collectedBasis.reindex e
  let std := Pi.basisFun 𝕜 (Fin n₃)
  let M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜 :=
    ⟨B_fin.toMatrix std, std.toMatrix B_fin, Module.Basis.toMatrix_mul_toMatrix_flip B_fin std,
      Module.Basis.toMatrix_mul_toMatrix_flip std B_fin⟩
  have hstd (g : G) :
      LinearMap.toMatrix std std (matrixGLRep ρ g) = (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) := by
    rw [LinearMap.toMatrix_eq_toMatrix']
    exact LinearMap.toMatrix'_toLin' (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜)
  have hconj (g : G) :
      (M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *
          (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹ =
        LinearMap.toMatrix B_fin B_fin (matrixGLRep ρ g) := by
    rw [← Matrix.GeneralLinearGroup.coe_inv, ← hstd g]
    exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix B_fin std B_fin std
      (matrixGLRep ρ g)
  have hmat (g : G) (p q : Σ j : Fin m, Fin (B.dim j)) :
      ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *
          (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹) (e p) (e q) =
        LinearMap.toMatrix B.collectedBasis B.collectedBasis (matrixGLRep ρ g) p q := by
    rw [hconj g, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp only [B_fin, Module.Basis.reindex_apply, Equiv.symm_apply_apply,
      Module.Basis.repr_reindex_apply]
  have hblock : ∀ g : G, IsBlockDiagBy B.dim hd
      ((M : Matrix (Fin n₃) (Fin n₃) 𝕜) * (ρ g : Matrix (Fin n₃) (Fin n₃) 𝕜) *
        (M : Matrix (Fin n₃) (Fin n₃) 𝕜)⁻¹) := fun g _ _ hj r₁ r₂ ↦
    (hmat g _ _).trans (B.toMatrix_rho_blockDiagonal g hj r₁ r₂)
  have hrepr_sub (j : Fin m) (w : (B.V_sub j).toSubmodule) (r : Fin (B.dim j)) :
      B.collectedBasis.repr (w : Fin n₃ → 𝕜) ⟨j, r⟩ = (B.blockBasis j).repr w r := by
    have hw : (w : Fin n₃ → 𝕜) =
        ∑ s : Fin (B.dim j), (B.blockBasis j).repr w s • B.collectedBasis ⟨j, s⟩ := by
      calc (w : Fin n₃ → 𝕜)
          = ((∑ s : Fin (B.dim j), (B.blockBasis j).repr w s • B.blockBasis j s :
              (B.V_sub j).toSubmodule) : Fin n₃ → 𝕜) :=
            congrArg Subtype.val ((B.blockBasis j).sum_repr w).symm
        _ = ∑ s : Fin (B.dim j), (B.blockBasis j).repr w s • B.collectedBasis ⟨j, s⟩ := by
            rw [Submodule.coe_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Submodule.coe_smul_of_tower, collectedBasis_def,
              DirectSum.IsInternal.collectedBasis_coe]
    change Finsupp.lapply (R := 𝕜) ⟨j, r⟩ (B.collectedBasis.repr (w : Fin n₃ → 𝕜)) = _
    rw [hw, map_sum, map_sum]
    simp [Module.Basis.repr_self, Finsupp.single_apply]
  have heq (j : Fin m) :
      (B.V_sub j).toRepresentation.Equiv (adaptedBlockRep M B.dim hd ρ hblock j) :=
    { toLinearEquiv := (B.blockBasis j).equivFun
      isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ funext fun r ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          Module.Basis.equivFun_apply, adaptedBlockRep_apply, Matrix.mulVec, dotProduct]
        have hsum :
            (B.blockBasis j).repr ((B.V_sub j).toRepresentation g v) r =
              ∑ s : Fin (B.dim j),
                (B.blockBasis j).repr ((B.V_sub j).toRepresentation g (B.blockBasis j s)) r *
                  (B.blockBasis j).repr v s := by
          change Finsupp.lapply (R := 𝕜) r
            ((B.blockBasis j).repr ((B.V_sub j).toRepresentation g v)) = _
          conv_lhs => rw [← (B.blockBasis j).sum_repr v]
          rw [map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [map_smul, map_smul, Finsupp.lapply_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]
        rw [hsum]
        refine Finset.sum_congr rfl fun s _ ↦ congrArg (· * _) ?_
        rw [adaptedBlockMatrix_def, Matrix.submatrix_apply, hmat g ⟨j, r⟩ ⟨j, s⟩,
          LinearMap.toMatrix_apply, B.collectedBasis_def, DirectSum.IsInternal.collectedBasis_coe]
        exact (hrepr_sub j ((B.V_sub j).toRepresentation g (B.blockBasis j s)) r).symm }
  refine ⟨hd, M, ⟨hblock, fun j ↦ ?_, fun j ↦ ?_⟩⟩
  · have : (B.V_sub j).toRepresentation.IsIrreducible := B.irred j
    exact Representation.isIrreducible_of_linearEquiv (heq j).toLinearEquiv
      (fun g v ↦ LinearMap.congr_fun ((heq j).isIntertwining' g) v) this
  · exact (Representation.Equiv.isOfRealType_iff (heq j)).mp (hTR j)

/-- Existence of a symmetry-adapted change-of-basis matrix for any finite-dimensional totally
real matrix representation of a finite group (when `|G|` is invertible in `𝕜`). -/
theorem IsSymmetryAdaptedMatrix.exists_of_isTotallyReal {𝕜 G : Type*} [Field 𝕜] [Group G]
    [Finite G] [NeZero (Nat.card G : 𝕜)] {n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) (hTR : IsTotallyReal (matrixGLRep ρ)) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃)
      (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜), IsSymmetryAdaptedMatrix M d hd ρ := by
  obtain ⟨m, ⟨B⟩⟩ := SymmetryAdaptedBasis.exists_of_isTotallyReal (matrixGLRep ρ) hTR
  obtain ⟨hd, M, hM⟩ := B.toIsSymmetryAdaptedMatrix fun j ↦ hTR (B.V_sub j) (B.irred j)
  exact ⟨m, B.dim, hd, M, hM⟩

/-- Existence of a symmetry-adapted change-of-basis matrix over an algebraically closed field
(when `|G|` is invertible in `𝕜`). -/
theorem IsSymmetryAdaptedMatrix.exists_of_isAlgClosed {𝕜 G : Type*} [Field 𝕜] [IsAlgClosed 𝕜]
    [Group G] [Finite G] [NeZero (Nat.card G : 𝕜)] {n₃ : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n₃) 𝕜) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (hd : ∑ j : Fin m, d j = n₃)
      (M : Matrix.GeneralLinearGroup (Fin n₃) 𝕜), IsSymmetryAdaptedMatrix M d hd ρ :=
  IsSymmetryAdaptedMatrix.exists_of_isTotallyReal ρ (isTotallyReal_of_isAlgClosed _)

end MatrixBlocks

end Papers.arxiv_2507_12729

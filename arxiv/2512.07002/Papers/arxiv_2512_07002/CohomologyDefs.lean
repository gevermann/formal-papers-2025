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
public import PaperLib.Algebra.EvolutionAlgebra.Support
public import PaperLib.Algebra.EvolutionAlgebra.UpperAnnihilating
public import PaperLib.Algebra.Lie.Frobenius.Deformation
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Cohomology and Formal Power Series Module Carriers for Evolution Algebras

Core cohomology and formal power series module definitions from Sections 2, 3, and 4 of Makhlouf
and Pérez-Rodríguez (`arXiv:2512.07002`) formalized under standard Lean axioms:

- **2-cocycles, 2-coboundaries, and second cohomology**: `cocycleSubmodule` ($\mathcal{Z}^2(V)$),
  `cocycleMatrixEquiv`, `coboundaryMap` ($\delta_\mu$), `coboundaryCocycleDomain`,
  `coboundarySubmodule` ($\mathcal{B}^2(\mathcal{E})$), and `SecondCohomology`
  ($\mathcal{H}^2(\mathcal{E}) = \mathcal{Z}^2(V) / \mathcal{B}^2(\mathcal{E})$).
- **Formal power series module**: `FormalSeriesModule` ($V[[t]]$ as an $R[[t]]$-module),
  `formalBasis`, and `tensorPowerSeriesEquiv` ($R[[t]] \otimes_R V \simeq_{R[[t]]} V[[t]]$).

## Main declarations

- `Papers.arxiv_2512_07002.cocycleSubmodule`,
  `Papers.arxiv_2512_07002.cocycleMatrixEquiv`,
  `Papers.arxiv_2512_07002.finrank_cocycleSubmodule`
- `Papers.arxiv_2512_07002.coboundaryMap`,
  `Papers.arxiv_2512_07002.coboundarySubmodule`,
  `Papers.arxiv_2512_07002.SecondCohomology`,
  `Papers.arxiv_2512_07002.finrank_secondCohomology`
- `Papers.arxiv_2512_07002.formalBasis`,
  `Papers.arxiv_2512_07002.tensorPowerSeriesEquiv`

## Source correspondence

- `deformation_evolution.tex` (`arXiv:2512.07002`):
  - Notation 2.1 (lines 203–209): `cocycleSubmodule`, `cocycleMatrixEquiv`,
    `finrank_cocycleSubmodule`.
  - Section 3 opening & Remark 3.2 (lines 269–293): `FormalSeriesModule`, `formalBasis`,
    `tensorPowerSeriesEquiv`.
  - Definition 4.1 (`\label{def:cohom}`, lines 501–506): `coboundaryMap`, `coboundarySubmodule`,
    `SecondCohomology`, `finrank_secondCohomology`.
-/

public section

namespace Papers.arxiv_2512_07002

open EvolutionAlgebra
open scoped TensorProduct

private theorem repr_finset_sum {ι R V α : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : Module.Basis ι R V) (s : Finset α) (f : α → V) (j : ι) :
    b.repr (∑ x ∈ s, f x) j = ∑ x ∈ s, b.repr (f x) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, map_add, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-! ### 1. Space of 2-cocycles, 2-coboundaries, and second cohomology -/

section CohomologyCarriers

variable {ι R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- The space $\mathcal{Z}^2(V)$ of $R$-bilinear maps on $A$ that vanish on distinct elements of a
fixed basis `b`. -/
def cocycleSubmodule (b : Module.Basis ι R A) : Submodule R (A →ₗ[R] A →ₗ[R] A) where
  carrier := {θ | ∀ i j : ι, i ≠ j → θ (b i) (b j) = 0}
  add_mem' {θ₁ θ₂} h₁ h₂ i j hij := by simp [h₁ i j hij, h₂ i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' r {θ} hθ i j hij := by simp [hθ i j hij]

@[simp, grind =] theorem mem_cocycleSubmodule_iff {b : Module.Basis ι R A}
    {θ : A →ₗ[R] A →ₗ[R] A} :
    θ ∈ cocycleSubmodule b ↔ ∀ i j : ι, i ≠ j → θ (b i) (b j) = 0 := by
  simp [cocycleSubmodule]

/-- Construct a 2-cocycle relative to `b` from its values `f i = θ(b i, b i)` on the basis
diagonal. -/
noncomputable def cocycleOfDiag (b : Module.Basis ι R A) (f : ι → A) :
    A →ₗ[R] A →ₗ[R] A :=
  b.constr R fun i ↦ b.constr R fun j ↦ by
    classical
    exact if i = j then f i else 0

@[simp] theorem cocycleOfDiag_basis_same (b : Module.Basis ι R A) (f : ι → A)
    (i : ι) : cocycleOfDiag b f (b i) (b i) = f i := by
  rw [cocycleOfDiag, Module.Basis.constr_basis, Module.Basis.constr_basis]
  simp

@[simp] theorem cocycleOfDiag_basis_ne (b : Module.Basis ι R A) (f : ι → A)
    {i j : ι} (hij : i ≠ j) : cocycleOfDiag b f (b i) (b j) = 0 := by
  rw [cocycleOfDiag, Module.Basis.constr_basis, Module.Basis.constr_basis]
  simp [hij]

/-- `cocycleOfDiag b f` always lies in `cocycleSubmodule b`. -/
theorem cocycleOfDiag_mem_cocycleSubmodule (b : Module.Basis ι R A) (f : ι → A) :
    cocycleOfDiag b f ∈ cocycleSubmodule b := by
  rw [mem_cocycleSubmodule_iff]
  exact fun _ _ hij ↦ cocycleOfDiag_basis_ne b f hij

/-- Two 2-cocycles relative to `b` coincide as soon as they agree on every `(b i, b i)`. -/
theorem cocycle_ext_basis {b : Module.Basis ι R A} {θ₁ θ₂ : A →ₗ[R] A →ₗ[R] A}
    (h₁ : θ₁ ∈ cocycleSubmodule b) (h₂ : θ₂ ∈ cocycleSubmodule b)
    (hdiag : ∀ i : ι, θ₁ (b i) (b i) = θ₂ (b i) (b i)) : θ₁ = θ₂ := by
  rw [mem_cocycleSubmodule_iff] at h₁ h₂
  refine b.ext fun i ↦ b.ext fun j ↦ ?_
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · rw [h₁ i j hij, h₂ i j hij]

/-- Canonical $R$-linear isomorphism identifying $\mathcal{Z}^2(V)$ with $M_\iota(R)$ by sending
each $\theta \in \mathcal{Z}^2(V)$ to its structure matrix
$M_b(\theta)_{ij} = b_j^*(\theta(b_i, b_i))$. -/
noncomputable def cocycleMatrixEquiv [Fintype ι] (b : Module.Basis ι R A) :
    cocycleSubmodule b ≃ₗ[R] Matrix ι ι R where
  toFun θ := Matrix.of fun i j ↦ b.repr (θ.1 (b i) (b i)) j
  invFun M := ⟨cocycleOfDiag b (fun i ↦ ∑ j : ι, M i j • b j),
    cocycleOfDiag_mem_cocycleSubmodule b _⟩
  map_add' θ₁ θ₂ := by ext i j; simp
  map_smul' r θ := by ext i j; simp
  left_inv θ := Subtype.ext <| cocycle_ext_basis
    (cocycleOfDiag_mem_cocycleSubmodule b _) θ.2 fun i ↦ by
      rw [cocycleOfDiag_basis_same]
      exact b.sum_repr (θ.1 (b i) (b i))
  right_inv M := by
    ext i j
    simp only [Matrix.of_apply, cocycleOfDiag_basis_same]
    rw [repr_finset_sum]
    classical
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [b.repr_self, Finsupp.single_eq_of_ne hkj.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim

@[simp, grind =] theorem cocycleMatrixEquiv_apply [Fintype ι] (b : Module.Basis ι R A)
    (θ : cocycleSubmodule b) (i j : ι) :
    cocycleMatrixEquiv b θ i j = b.repr (θ.1 (b i) (b i)) j := by
  simp [cocycleMatrixEquiv]

@[simp] theorem cocycleMatrixEquiv_symm_apply_same [Fintype ι] (b : Module.Basis ι R A)
    (M : Matrix ι ι R) (i : ι) :
    ((cocycleMatrixEquiv b).symm M).1 (b i) (b i) = ∑ j : ι, M i j • b j := by
  simp [cocycleMatrixEquiv]

@[simp] theorem cocycleMatrixEquiv_symm_apply_ne [Fintype ι] (b : Module.Basis ι R A)
    (M : Matrix ι ι R) {i j : ι} (hij : i ≠ j) :
    ((cocycleMatrixEquiv b).symm M).1 (b i) (b j) = 0 := by
  simp [cocycleMatrixEquiv, hij]

/-- Dimension of the 2-cocycle space $\mathcal{Z}^2(V)$ over a field $K$ is $(\dim_K V)^2$. -/
theorem finrank_cocycleSubmodule {K B : Type*} [Field K] [NonUnitalNonAssocRing B] [Module K B]
    [Fintype ι] (b : Module.Basis ι K B) :
    Module.finrank K (cocycleSubmodule b) = Fintype.card ι ^ 2 := by
  rw [(cocycleMatrixEquiv b).finrank_eq, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

section Coboundary

variable [IsScalarTower R A A] [SMulCommClass R A A]

variable (R A) in
/-- The differential operator $\delta_\mu \colon \mathrm{End}_R(A) \to \mathrm{Bil}_R(A, A; A)$
given by $(\delta_\mu \varphi)(u, v) = \varphi(uv) - u\varphi(v) - \varphi(u)v$. -/
def coboundaryMap :
    Module.End R A →ₗ[R] (A →ₗ[R] A →ₗ[R] A) where
  toFun φ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ φ (u * v) - u * φ v - φ u * v
          map_add' := fun v₁ v₂ ↦ by
            simp only [mul_add, map_add]
            abel
          map_smul' := fun r v ↦ by
            simp only [mul_smul_comm, map_smul, RingHom.id_apply, smul_sub] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
        simp only [add_mul, map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        abel
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by
        simp only [smul_mul_assoc, map_smul, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
          LinearMap.smul_apply, smul_sub] }
  map_add' φ₁ φ₂ := LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_add, add_mul]
    abel
  map_smul' r φ := LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      mul_smul_comm, smul_mul_assoc, smul_sub]

@[simp, grind =] theorem coboundaryMap_apply (φ : Module.End R A) (u v : A) :
    coboundaryMap R A φ u v = φ (u * v) - u * φ v - φ u * v := by
  simp [coboundaryMap]

/-- An endomorphism lies in $\ker(\delta_\mu)$ if and only if it is a derivation of $A$. -/
theorem mem_ker_coboundaryMap_iff (φ : Module.End R A) :
    φ ∈ LinearMap.ker (coboundaryMap R A) ↔ φ ∈ TauCeti.derivationLieAlgebra R A := by
  rw [LinearMap.mem_ker, TauCeti.mem_derivationLieAlgebra]
  constructor
  · intro h x y
    have hxy : φ (x * y) - x * φ y - φ x * y = 0 := by
      simpa using congrArg (fun f : A →ₗ[R] A ↦ f y) (congrArg (fun g ↦ g x) h)
    calc φ (x * y) = (φ (x * y) - x * φ y - φ x * y) + (φ x * y + x * φ y) := by abel
      _ = φ x * y + x * φ y := by rw [hxy, zero_add]
  · intro h
    ext x y
    simp only [coboundaryMap_apply, LinearMap.zero_apply, h x y]
    abel

/-- The subspace $\{\varphi \in \mathrm{End}_R(A) \mid \delta_\mu \varphi \in \mathcal{Z}^2(V)\}$
of endomorphisms whose coboundary vanishes on distinct elements of `b`. -/
def coboundaryCocycleDomain (b : Module.Basis ι R A) : Submodule R (Module.End R A) :=
  (cocycleSubmodule b).comap (coboundaryMap R A)

@[simp, grind =] theorem mem_coboundaryCocycleDomain_iff {b : Module.Basis ι R A}
    {φ : Module.End R A} :
    φ ∈ coboundaryCocycleDomain b ↔ coboundaryMap R A φ ∈ cocycleSubmodule b := by
  simp [coboundaryCocycleDomain]

/-- The space $\mathcal{B}^2(\mathcal{E})$ of 2-coboundaries inside $\mathcal{Z}^2(V)$, consisting
of those $\theta \in \mathcal{Z}^2(V)$ of the form $\theta = \delta_\mu \varphi$ for some
$\varphi \in \mathrm{End}_R(A)$. -/
def coboundarySubmodule (b : Module.Basis ι R A) : Submodule R (cocycleSubmodule b) :=
  (LinearMap.range (coboundaryMap R A)).comap (cocycleSubmodule b).subtype

@[simp, grind =] theorem mem_coboundarySubmodule_iff {b : Module.Basis ι R A}
    {θ : cocycleSubmodule b} :
    θ ∈ coboundarySubmodule b ↔ ∃ φ : Module.End R A, coboundaryMap R A φ = θ.1 := by
  simp [coboundarySubmodule, eq_comm]

/-- Image of $\mathcal{B}^2(\mathcal{E})$ in $M_\iota(R)$ under `cocycleMatrixEquiv b`. -/
noncomputable def coboundaryMatrixSubmodule [Fintype ι] (b : Module.Basis ι R A) :
    Submodule R (Matrix ι ι R) :=
  (coboundarySubmodule b).map (cocycleMatrixEquiv b).toLinearMap

@[simp] theorem mem_coboundaryMatrixSubmodule_iff [Fintype ι] {b : Module.Basis ι R A}
    {M : Matrix ι ι R} :
    M ∈ coboundaryMatrixSubmodule b ↔
      ∃ φ : Module.End R A, coboundaryMap R A φ ∈ cocycleSubmodule b ∧
        ∀ i j : ι, b.repr (coboundaryMap R A φ (b i) (b i)) j = M i j := by
  simp only [coboundaryMatrixSubmodule, Submodule.mem_map, LinearEquiv.coe_coe,
    mem_coboundarySubmodule_iff]
  constructor
  · rintro ⟨⟨θ, hθ⟩, ⟨φ, rfl⟩, rfl⟩
    exact ⟨φ, hθ, fun i j ↦ (cocycleMatrixEquiv_apply b ⟨coboundaryMap R A φ, hθ⟩ i j).symm⟩
  · rintro ⟨φ, hφ, hM⟩
    refine ⟨⟨coboundaryMap R A φ, hφ⟩, ⟨φ, rfl⟩, ?_⟩
    ext i j
    rw [cocycleMatrixEquiv_apply]
    exact hM i j

/-- The second cohomology space
$\mathcal{H}^2(\mathcal{E}) := \mathcal{Z}^2(V) / \mathcal{B}^2(\mathcal{E})$ of an evolution
algebra relative to a natural basis `b`. -/
@[expose] def SecondCohomology (b : Module.Basis ι R A) : Type _ :=
  cocycleSubmodule b ⧸ coboundarySubmodule b

/-- Additive group structure on `SecondCohomology b`. -/
instance instAddCommGroupSecondCohomology (b : Module.Basis ι R A) :
    AddCommGroup (SecondCohomology b) :=
  Submodule.Quotient.addCommGroup (coboundarySubmodule b)

/-- $R$-module structure on `SecondCohomology b`. -/
instance instModuleSecondCohomology (b : Module.Basis ι R A) :
    Module R (SecondCohomology b) :=
  Submodule.Quotient.module (coboundarySubmodule b)

/-- Quotient projection $\mathcal{Z}^2(V) \to \mathcal{H}^2(\mathcal{E})$. -/
@[expose] def mkSecondCohomology (b : Module.Basis ι R A) :
    cocycleSubmodule b →ₗ[R] SecondCohomology b :=
  Submodule.mkQ (coboundarySubmodule b)

@[simp] theorem mkSecondCohomology_eq_zero_iff {b : Module.Basis ι R A}
    {θ : cocycleSubmodule b} :
    mkSecondCohomology b θ = 0 ↔ θ ∈ coboundarySubmodule b :=
  Submodule.Quotient.mk_eq_zero (coboundarySubmodule b)

/-- Surjectivity of `mkSecondCohomology b`. -/
theorem surjective_mkSecondCohomology (b : Module.Basis ι R A) :
    Function.Surjective (mkSecondCohomology b) :=
  Submodule.mkQ_surjective (coboundarySubmodule b)

/-- Dimension identity $\dim_K \mathcal{H}^2(\mathcal{E}) = n^2 - \dim_K \mathcal{B}^2(\mathcal{E})$
for a finite-dimensional evolution algebra over a field $K$. -/
theorem finrank_secondCohomology {K B : Type*} [Field K] [NonUnitalNonAssocRing B] [Module K B]
    [IsScalarTower K B B] [SMulCommClass K B B] [Fintype ι] (b : Module.Basis ι K B) :
    Module.finrank K (SecondCohomology b) =
      Fintype.card ι ^ 2 - Module.finrank K (coboundarySubmodule b) := by
  have : Module.Finite K (cocycleSubmodule b) :=
    Module.Finite.equiv (cocycleMatrixEquiv b).symm
  have hsum := Submodule.finrank_quotient_add_finrank (coboundarySubmodule b)
  rw [finrank_cocycleSubmodule b] at hsum
  have hsum' :
      Module.finrank K (SecondCohomology b) + Module.finrank K (coboundarySubmodule b) =
        Fintype.card ι ^ 2 := hsum
  omega

end Coboundary

end CohomologyCarriers

/-! ### 2. Formal power series module $V[[t]]$ -/

section FormalPowerSeriesModule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- When $V$ admits a finite $R$-basis $b$, the constant inclusions `FormalSeriesModule.inl (b i)`
form an $R[[t]]$-basis of $V[[t]]$. -/
noncomputable def formalBasis {ι : Type*} [Fintype ι] (b : Module.Basis ι R V) :
    Module.Basis ι (PowerSeries R) (FormalSeriesModule R V) := by
  classical
  exact FormalSeriesModule.basis b

@[simp] theorem formalBasis_apply {ι : Type*} [Fintype ι] (b : Module.Basis ι R V) (i : ι) :
    formalBasis b i = FormalSeriesModule.inl (b i) := by
  classical
  rw [formalBasis]
  exact FormalSeriesModule.basis_apply b i

/-- Canonical $R[[t]]$-linear isomorphism $R[[t]] \otimes_R V \simeq_{R[[t]]} V[[t]]$ for any
finite-dimensional $R$-module $V$ with basis `b`. -/
noncomputable def tensorPowerSeriesEquiv {ι : Type*} [Fintype ι] (b : Module.Basis ι R V) :
    (PowerSeries R ⊗[R] V) ≃ₗ[PowerSeries R] FormalSeriesModule R V :=
  (b.baseChange (PowerSeries R)).equiv (formalBasis b) (Equiv.refl ι)

end FormalPowerSeriesModule

end Papers.arxiv_2512_07002

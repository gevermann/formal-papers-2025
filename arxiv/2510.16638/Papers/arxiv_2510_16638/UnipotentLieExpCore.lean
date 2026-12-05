module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Nistiuk, Yulia Zaitseva, "Root
   monoids and active algebraic groups", arXiv:2510.16638, https://arxiv.org/abs/2510.16638.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Basic
public import TauCeti.Algebra.HopfAlgebra.SymmetricAlgebra.Basic

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Representation.UpperUnitriangular
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Embedding
import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Coordinate.HopfAlgebra
import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Exponential
import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Unipotent
import TauCeti.RingTheory.Derivation.LocallyNilpotent
import TauCeti.RingTheory.Derivation.TaylorExp
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Characteristic-Zero Unipotent Exponential and Abelian Lie Algebra Criterion

Canonical characteristic-zero exponential isomorphism $K[U] \simeq_K \mathrm{Sym}_K(\mathfrak{u}^*)$
for finite-type unipotent algebraic groups $U$ over an algebraically closed field $K$ of
characteristic zero, together with the abelian Lie algebra criterion $U \cong \mathbb{G}_a^k$, on
canonical `TauCeti.Algebra.AlgebraicGroup` carriers under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2510_16638.univLeftDeriv`, `unipotentExpAlgHom`, `unipotentExpAlgEquiv`
* `Papers.arxiv_2510_16638.unipotentExpBialgEquivOfIsLieAbelian`

## Main results

* `Papers.arxiv_2510_16638.isDomain_of_unipotent_charZero`, `unipotentExpAlgHom_comp`,
  `isCocomm_of_isLieAbelian`, `convMul_comm_of_isLieAbelian`,
  `exists_bialgEquiv_ga_of_isLieAbelian`
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2510_16638

universe u

section DomainAndDimension

/-- The coordinate ring of a finite-type unipotent algebraic group over an algebraically closed
field of characteristic zero is an integral domain. -/
theorem isDomain_of_unipotent_charZero {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U) : IsDomain U := by
  have hred : IsReduced U := TauCeti.HopfAlgebra.isReduced_of_charZero K U
  have hconn : ConnectedSpace (PrimeSpectrum U) :=
    TauCeti.FiniteTypeCommHopfAlgCat.connectedSpace_of_forall_isUnipotentPoint
      (TauCeti.FiniteTypeCommHopfAlgCat.of K U) hU.forall_isUnipotentPoint
  have hirr : IrreducibleSpace (PrimeSpectrum U) :=
    CommHopfAlgCat.irreducibleSpace_primeSpectrum_of_connectedSpace K U
  have hnt : Nontrivial U := by
    obtain ⟨p⟩ := hirr.toNonempty
    refine ⟨⟨0, 1, fun h01 => p.isPrime.ne_top ?_⟩⟩
    exact Ideal.eq_top_of_isUnit_mem p.asIdeal (h01 ▸ p.asIdeal.zero_mem) isUnit_one
  refine @NoZeroDivisors.to_isDomain U _ hnt ⟨fun {a b} hab => ?_⟩
  have huniv :
      PrimeSpectrum.zeroLocus ({a} : Set U) ∪ PrimeSpectrum.zeroLocus ({b} : Set U) = Set.univ := by
    ext p
    simp only [Set.mem_union, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff,
      SetLike.mem_coe, Set.mem_univ, iff_true]
    exact p.isPrime.mem_or_mem (hab.symm ▸ p.asIdeal.zero_mem)
  have hor : Set.univ ⊆ PrimeSpectrum.zeroLocus ({a} : Set U) ∨
      Set.univ ⊆ PrimeSpectrum.zeroLocus ({b} : Set U) := by
    by_contra hnot
    rw [not_or, Set.not_subset, Set.not_subset] at hnot
    rcases hnot with ⟨⟨p, -, hp⟩, ⟨q, -, hq⟩⟩
    obtain ⟨r, -, hra, hrb⟩ := hirr.isPreirreducible_univ _ _
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
      (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl ⟨p, trivial, hp⟩ ⟨q, trivial, hq⟩
    have hr : r ∈ PrimeSpectrum.zeroLocus ({a} : Set U) ∪ PrimeSpectrum.zeroLocus ({b} : Set U) :=
      by rw [huniv]; trivial
    exact hr.elim hra hrb
  have hmem0 : ∀ x : U, Set.univ ⊆ PrimeSpectrum.zeroLocus ({x} : Set U) → x = 0 := by
    intro x hx
    have hnil : x ∈ nilradical U := by
      rw [nilradical_eq_sInf]
      exact Ideal.mem_sInf.mpr fun P hP => by
        simpa [PrimeSpectrum.mem_zeroLocus] using hx (Set.mem_univ (⟨P, hP⟩ : PrimeSpectrum U))
    exact hred.eq_zero x hnil
  exact hor.imp (hmem0 a) (hmem0 b)

/-- The cotangent space of a finite-type commutative bialgebra over a field is
finite-dimensional. -/
theorem finiteDimensional_cotangentSpace_of_finiteType {K : Type u} [Field K]
    (U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K U] :
    FiniteDimensional K (TauCeti.Bialgebra.CotangentSpace K U) :=
  TauCeti.Bialgebra.instModuleFiniteCotangentSpace K U

/-- A basis of a module `V` induces a `K`-algebra isomorphism between `SymmetricAlgebra K V` and
the multivariate polynomial ring `MvPolynomial ι K`. -/
noncomputable def symmetricAlgebraEquivMvPolynomial {K : Type*} [CommRing K]
    {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*} (b : Module.Basis ι K V) :
    SymmetricAlgebra K V ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom
    (SymmetricAlgebra.lift (b.constr K (MvPolynomial.X : ι → MvPolynomial ι K)))
    (MvPolynomial.aeval (fun i => SymmetricAlgebra.ι K V (b i)))
    (by apply MvPolynomial.algHom_ext; intro i; simp)
    (by apply SymmetricAlgebra.algHom_ext; apply b.ext; intro i; simp)

@[simp]
theorem symmetricAlgebraEquivMvPolynomial_ι {K : Type*} [CommRing K]
    {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*} (b : Module.Basis ι K V) (i : ι) :
    symmetricAlgebraEquivMvPolynomial b (SymmetricAlgebra.ι K V (b i)) = MvPolynomial.X i := by
  simp [symmetricAlgebraEquivMvPolynomial]

@[simp]
theorem symmetricAlgebraEquivMvPolynomial_symm_X {K : Type*} [CommRing K]
    {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*} (b : Module.Basis ι K V) (i : ι) :
    (symmetricAlgebraEquivMvPolynomial b).symm (MvPolynomial.X i) =
      SymmetricAlgebra.ι K V (b i) := by
  simp [symmetricAlgebraEquivMvPolynomial]

/-- The Krull dimension of the symmetric algebra of a finite-dimensional vector space equals its
vector-space dimension. -/
theorem ringKrullDim_symmetricAlgebra_eq_finrank {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    ringKrullDim (SymmetricAlgebra K V) = (Module.finrank K V : WithBot ℕ∞) := by
  rw [ringKrullDim_eq_of_ringEquiv
    (symmetricAlgebraEquivMvPolynomial (Module.finBasis K V)).toRingEquiv]
  have h := TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
    (RingHom.id (MvPolynomial (Fin (Module.finrank K V)) K))
    Function.injective_id (RingHom.isIntegral_of_surjective _ Function.surjective_id)
  simp [h]

/-- A surjective ring homomorphism between integral domains of the same finite natural-number Krull
dimension is injective. -/
theorem injective_of_surjective_of_ringKrullDim_eq_nat {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] {d : ℕ} (f : R →+* S) (hsurj : Function.Surjective f)
    (hR : ringKrullDim R = (d : WithBot ℕ∞)) (hS : ringKrullDim S = (d : WithBot ℕ∞)) :
    Function.Injective f := by
  have hfin : FiniteRingKrullDim R := finiteRingKrullDim_iff_ne_bot_and_top.mpr
    ⟨by rw [hR]; exact WithBot.coe_ne_bot,
     by rw [hR]; intro h; exact ENat.natCast_ne_top d (WithBot.coe_inj.mp h)⟩
  exact RingHom.injective_of_isIntegral_of_ringKrullDim_le f
    (RingHom.isIntegral_of_surjective f hsurj) (by rw [hR, hS])

end DomainAndDimension

section UniversalExponential

/-- The induced algebra homomorphism on symmetric algebras of cotangent spaces associated to a
bialgebra homomorphism `φ : H₁ →ₐc[K] H₂`. -/
noncomputable def symCotangentMap {K : Type*} [CommRing K]
    {H₁ H₂ : Type*} [CommRing H₁] [Bialgebra K H₁] [CommRing H₂] [Bialgebra K H₂]
    (φ : H₁ →ₐc[K] H₂) :
    SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K H₁) →ₐ[K]
      SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K H₂) :=
  SymmetricAlgebra.lift
    ((SymmetricAlgebra.ι K _).comp (TauCeti.Bialgebra.cotangentSpaceMap φ))

@[simp]
theorem symCotangentMap_ι {K : Type*} [CommRing K]
    {H₁ H₂ : Type*} [CommRing H₁] [Bialgebra K H₁] [CommRing H₂] [Bialgebra K H₂]
    (φ : H₁ →ₐc[K] H₂) (v : TauCeti.Bialgebra.CotangentSpace K H₁) :
    symCotangentMap φ (SymmetricAlgebra.ι K _ v) =
      SymmetricAlgebra.ι K _ (TauCeti.Bialgebra.cotangentSpaceMap φ v) := by
  simp [symCotangentMap]

theorem symCotangentMap_surjective {K : Type*} [CommRing K]
    {H₁ H₂ : Type*} [CommRing H₁] [Bialgebra K H₁] [CommRing H₂] [Bialgebra K H₂]
    (φ : H₁ →ₐc[K] H₂) (hφ : Function.Surjective φ) : Function.Surjective (symCotangentMap φ) := by
  have hcot : Function.Surjective (TauCeti.Bialgebra.cotangentSpaceMap φ) := fun w => by
    obtain ⟨b, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective K H₂ w
    obtain ⟨a, rfl⟩ := hφ b
    exact ⟨TauCeti.Bialgebra.cotangentMap K H₁ a,
      TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap φ a⟩
  intro y
  induction y using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨algebraMap K _ r, AlgHom.commutes _ r⟩
  | ι w => obtain ⟨v, rfl⟩ := hcot w; exact ⟨SymmetricAlgebra.ι K _ v, symCotangentMap_ι φ v⟩
  | mul a b ha hb => obtain ⟨x, rfl⟩ := ha; obtain ⟨z, rfl⟩ := hb; exact ⟨x * z, map_mul _ x z⟩
  | add a b ha hb => obtain ⟨x, rfl⟩ := ha; obtain ⟨z, rfl⟩ := hb; exact ⟨x + z, map_add _ x z⟩

private theorem tensor_smul_tmul {K : Type*} [CommRing K]
    {S H : Type*} [CommRing S] [Algebra K S] [CommRing H] [Algebra K H] (s s' : S) (h : H) :
    s • (s' ⊗ₜ[K] h) = (s * s') ⊗ₜ[K] h := by
  simp [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

private noncomputable def cotangentLeftDeriv (K : Type*) [CommRing K]
    (H R : Type*) [CommRing H] [Bialgebra K H] [CommRing R] [Algebra K R]
    (f : TauCeti.Bialgebra.CotangentSpace K H →ₗ[K] R) : Derivation R (R ⊗[K] H) (R ⊗[K] H) :=
  let ω : H →ₗ[K] R := f.comp (TauCeti.Bialgebra.cotangentMap K H)
  let base : (R ⊗[K] H) →ₗ[K] (R ⊗[K] H) :=
    TensorProduct.lift
      { toFun := fun r => (LinearMap.rTensor H (LinearMap.mul K R r)).comp
          ((TensorProduct.comm K H R).toLinearMap.comp
            ((LinearMap.lTensor H ω).comp CoalgebraStruct.comul))
        map_add' := fun _ _ => by ext; simp [map_add, LinearMap.rTensor_add]
        map_smul' := fun _ _ => by ext; simp [map_smul, LinearMap.rTensor_smul] }
  let L : (R ⊗[K] H) →ₗ[R] (R ⊗[K] H) :=
    { toFun := base, map_add' := map_add base
      map_smul' := fun s x => by
        induction x using TensorProduct.inductionOn with
        | tmul s' h =>
          have hsmul : ∀ (a b : R) (z : R ⊗[K] H),
              LinearMap.rTensor H (LinearMap.mul K R (a * b)) z =
                a • LinearMap.rTensor H (LinearMap.mul K R b) z := fun a b z => by
            induction z using TensorProduct.inductionOn with
            | tmul c d =>
              simp only [LinearMap.rTensor_tmul, LinearMap.mul_apply', tensor_smul_tmul, mul_assoc]
            | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂, smul_add]
          rw [tensor_smul_tmul]; exact hsmul s s' _
        | add x y hx hy => simp [smul_add, map_add, hx, hy] }
  Derivation.mk' L fun x y => by
    let Φ : (H ⊗[K] H) →ₗ[K] (R ⊗[K] H) :=
      (TensorProduct.comm K H R).toLinearMap.comp (LinearMap.lTensor H ω)
    have hΦ_mul : ∀ u v : H ⊗[K] H, Φ (u * v) =
        (1 ⊗ₜ[K] (TensorProduct.rid K H ((LinearMap.lTensor H CoalgebraStruct.counit) u))) * Φ v +
        (1 ⊗ₜ[K] (TensorProduct.rid K H ((LinearMap.lTensor H CoalgebraStruct.counit) v))) * Φ u :=
      fun u v => by
        induction u using TensorProduct.inductionOn with
        | tmul a₁ a₂ =>
          induction v using TensorProduct.inductionOn with
          | tmul b₁ b₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            change ω (a₂ * b₂) ⊗ₜ[K] (a₁ * b₁) =
              (1 ⊗ₜ[K] (CoalgebraStruct.counit (R := K) a₂ • a₁)) * (ω b₂ ⊗ₜ[K] b₁) +
              (1 ⊗ₜ[K] (CoalgebraStruct.counit (R := K) b₂ • b₁)) * (ω a₂ ⊗ₜ[K] a₁)
            rw [show ω (a₂ * b₂) = CoalgebraStruct.counit (R := K) a₂ • ω b₂ +
                CoalgebraStruct.counit (R := K) b₂ • ω a₂ by
              simp only [ω, LinearMap.comp_apply, TauCeti.Bialgebra.cotangentMap_mul, map_add,
                map_smul], TensorProduct.add_tmul]
            simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul]
            rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, mul_comm b₁ a₁]
          | add v₁ v₂ hv₁ hv₂ =>
            simp only [mul_add, map_add, hv₁, hv₂, TensorProduct.tmul_add, add_mul]; abel
        | add u₁ u₂ hu₁ hu₂ =>
          simp only [add_mul, map_add, hu₁, hu₂, TensorProduct.tmul_add, mul_add]; abel
    have hrTensor_mul : ∀ (s : R) (z₁ z₂ : R ⊗[K] H),
        LinearMap.rTensor H (LinearMap.mul K R s) (z₁ * z₂) = (s • z₁) * z₂ := fun s z₁ z₂ => by
      induction z₁ using TensorProduct.inductionOn with
      | tmul c d =>
        induction z₂ using TensorProduct.inductionOn with
        | tmul e f' =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
            LinearMap.mul_apply', tensor_smul_tmul, mul_assoc]
        | add w₁ w₂ hw₁ hw₂ => simp [mul_add, map_add, hw₁, hw₂]
      | add w₁ w₂ hw₁ hw₂ => simp [add_mul, map_add, smul_add, hw₁, hw₂]
    have h1 : ∀ (c d : R) (h : H) (z : R ⊗[K] H),
        ((c * d) • (1 ⊗ₜ[K] h)) * z =
          (c ⊗ₜ[K] h) * (LinearMap.rTensor H (LinearMap.mul K R d) z) := fun c d h z => by
      induction z using TensorProduct.inductionOn with
      | tmul s' h' =>
        simp only [tensor_smul_tmul, mul_one, Algebra.TensorProduct.tmul_mul_tmul,
          LinearMap.rTensor_tmul, LinearMap.mul_apply', mul_assoc]
      | add z₁ z₂ hz₁ hz₂ => simp [mul_add, map_add, hz₁, hz₂]
    induction x using TensorProduct.inductionOn with
    | tmul s₁ a =>
      induction y using TensorProduct.inductionOn with
      | tmul s₂ b =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        change LinearMap.rTensor H (LinearMap.mul K R (s₁ * s₂))
            (Φ (CoalgebraStruct.comul (a * b))) = _
        rw [Bialgebra.comul_mul, hΦ_mul, show TensorProduct.rid K H
            ((LinearMap.lTensor H CoalgebraStruct.counit) (CoalgebraStruct.comul a)) = a by simp,
          show TensorProduct.rid K H
            ((LinearMap.lTensor H CoalgebraStruct.counit) (CoalgebraStruct.comul b)) = b by simp,
          map_add, hrTensor_mul, hrTensor_mul, h1 s₁ s₂ a, mul_comm s₁ s₂, h1 s₂ s₁ b]; rfl
      | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, smul_add, add_smul, hy₁, hy₂]; abel
    | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, add_smul, smul_add, hx₁, hx₂]; abel

private theorem cotangentLeftDeriv_tmul {K : Type*} [CommRing K]
    {H R : Type*} [CommRing H] [Bialgebra K H] [CommRing R] [Algebra K R]
    (f : TauCeti.Bialgebra.CotangentSpace K H →ₗ[K] R) (r : R) (h : H) :
    cotangentLeftDeriv K H R f (r ⊗ₜ[K] h) =
      (LinearMap.rTensor H (LinearMap.mul K R r)) ((TensorProduct.comm K H R)
        ((LinearMap.lTensor H (f.comp (TauCeti.Bialgebra.cotangentMap K H)))
          (CoalgebraStruct.comul h))) := rfl

private theorem cotangentSpaceMap_id {K H : Type*} [CommRing K] [CommRing H] [Bialgebra K H] :
    TauCeti.Bialgebra.cotangentSpaceMap (BialgHom.id K H) = LinearMap.id := by
  ext w; obtain ⟨h, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective K H w
  exact TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap (BialgHom.id K H) h

private theorem cotangentLeftDeriv_add {K : Type*} [CommRing K]
    {H R : Type*} [CommRing H] [Bialgebra K H] [CommRing R] [Algebra K R]
    (f g : TauCeti.Bialgebra.CotangentSpace K H →ₗ[K] R) :
    cotangentLeftDeriv K H R (f + g) = cotangentLeftDeriv K H R f + cotangentLeftDeriv K H R g := by
  ext x
  induction x using TensorProduct.inductionOn with
  | tmul r h =>
    simp only [add_apply, cotangentLeftDeriv_tmul]
    generalize CoalgebraStruct.comul (R := K) h = z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.add_apply,
        TensorProduct.tmul_add, map_add]
    | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]; abel
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, add_apply, hx₁, hx₂]

private theorem map_cotangentLeftDeriv {K : Type*} [CommRing K]
    {H₁ H₂ R₁ R₂ : Type*} [CommRing H₁] [Bialgebra K H₁] [CommRing H₂] [Bialgebra K H₂]
    [CommRing R₁] [Algebra K R₁] [CommRing R₂] [Algebra K R₂]
    (g : R₁ →ₐ[K] R₂) (φ : H₁ →ₐc[K] H₂)
    (f₁ : TauCeti.Bialgebra.CotangentSpace K H₁ →ₗ[K] R₁)
    (f₂ : TauCeti.Bialgebra.CotangentSpace K H₂ →ₗ[K] R₂)
    (hcompat : g.toLinearMap.comp f₁ = f₂.comp (TauCeti.Bialgebra.cotangentSpaceMap φ))
    (x : R₁ ⊗[K] H₁) :
    Algebra.TensorProduct.map g φ.toAlgHom (cotangentLeftDeriv K H₁ R₁ f₁ x) =
      cotangentLeftDeriv K H₂ R₂ f₂ (Algebra.TensorProduct.map g φ.toAlgHom x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r h =>
    simp only [Algebra.TensorProduct.map_tmul, cotangentLeftDeriv_tmul]
    rw [show CoalgebraStruct.comul (R := K) (φ.toAlgHom h) =
        TensorProduct.map φ.toLinearMap φ.toLinearMap (CoalgebraStruct.comul (R := K) h) from
      (LinearMap.congr_fun φ.map_comp_comul h).symm]
    generalize CoalgebraStruct.comul (R := K) h = z
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.comm_tmul,
        LinearMap.rTensor_tmul, LinearMap.mul_apply', Algebra.TensorProduct.map_tmul, map_mul,
        TensorProduct.map_tmul]
      have h1 := LinearMap.congr_fun hcompat (TauCeti.Bialgebra.cotangentMap K H₁ b)
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap] at h1
      rw [h1]; rfl
    | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]

private theorem cotangentLeftDeriv_eq_sum_basis {K : Type*} [Field K]
    {H R : Type*} [CommRing H] [Bialgebra K H] [CommRing R] [Algebra K R]
    {ι : Type*} [Fintype ι] (v : Module.Basis ι K (TauCeti.Bialgebra.CotangentSpace K H))
    (f : TauCeti.Bialgebra.CotangentSpace K H →ₗ[K] R) (r : R) (h : H) :
    cotangentLeftDeriv K H R f (r ⊗ₜ[K] h) =
      ∑ i : ι, (r * f (v i)) ⊗ₜ[K]
        TauCeti.Bialgebra.leftInvariantDerivation
          (Derivation.cotangentLinearEquiv (v.coord i)) h := by
  rw [cotangentLeftDeriv_tmul]
  have hrepr : ∀ x : H, f (TauCeti.Bialgebra.cotangentMap K H x) =
      ∑ i : ι, (v.coord i (TauCeti.Bialgebra.cotangentMap K H x)) • f (v i) := fun x => by
    conv_lhs => rw [← v.sum_repr (TauCeti.Bialgebra.cotangentMap K H x)]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Module.Basis.coord_apply]
  have hform : ∀ z : H ⊗[K] H,
      (LinearMap.rTensor H (LinearMap.mul K R r)) ((TensorProduct.comm K H R)
        ((LinearMap.lTensor H (f.comp (TauCeti.Bialgebra.cotangentMap K H))) z)) =
      ∑ i : ι, (r * f (v i)) ⊗ₜ[K]
        (LinearMap.tensorComponent
          ((TauCeti.Bialgebra.CounitAlgebra.algEquivSelf K H K).toLinearMap ∘ₗ
            (Derivation.cotangentLinearEquiv (v.coord i)).toLinearMap)) z := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.comm_tmul,
        LinearMap.rTensor_tmul, LinearMap.mul_apply', LinearMap.tensorComponent_tmul]
      rw [hrepr b, Finset.mul_sum, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, TensorProduct.smul_tmul]
      congr 2; exact (Derivation.algEquivSelf_cotangentLinearEquiv_apply (v.coord i) b).symm
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, hz₁, hz₂, TensorProduct.tmul_add, Finset.sum_add_distrib]
  rw [hform (CoalgebraStruct.comul h)]
  exact Finset.sum_congr rfl fun i _ => by rw [TauCeti.Bialgebra.leftInvariantDerivation_apply]

/-- The basis-free canonical universal left-invariant $S$-derivation on $S \otimes_K H$. -/
noncomputable def univLeftDeriv (K : Type*) [CommRing K]
    (H : Type*) [CommRing H] [Bialgebra K H] :
    Derivation (SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K H))
      (SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K H) ⊗[K] H)
      (SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K H) ⊗[K] H) :=
  cotangentLeftDeriv K H _ (SymmetricAlgebra.ι K _)

theorem univLeftDeriv_tmul {K : Type*} [CommRing K]
    {H : Type*} [CommRing H] [Bialgebra K H]
    (s : SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K H)) (h : H) :
    univLeftDeriv K H (s ⊗ₜ[K] h) =
      (LinearMap.rTensor H (LinearMap.mul K _ s)) ((TensorProduct.comm K H _)
        ((LinearMap.lTensor H
          ((SymmetricAlgebra.ι K _).comp (TauCeti.Bialgebra.cotangentMap K H)))
          (CoalgebraStruct.comul h))) := by rfl

/-- Basis expansion (and hence basis independence) of `univLeftDeriv`. -/
theorem univLeftDeriv_eq_sum_basis {K : Type*} [Field K]
    {H : Type*} [CommRing H] [Bialgebra K H] {ι : Type*} [Fintype ι]
    (v : Module.Basis ι K (TauCeti.Bialgebra.CotangentSpace K H))
    (s : SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K H)) (h : H) :
    univLeftDeriv K H (s ⊗ₜ[K] h) =
      ∑ i : ι, (s * SymmetricAlgebra.ι K _ (v i)) ⊗ₜ[K]
        TauCeti.Bialgebra.leftInvariantDerivation
          (Derivation.cotangentLinearEquiv (v.coord i)) h :=
  cotangentLeftDeriv_eq_sum_basis v (SymmetricAlgebra.ι K _) s h

/-- Naturality of `univLeftDeriv` with respect to any bialgebra homomorphism `φ : H₁ →ₐc[K] H₂`. -/
theorem map_univLeftDeriv {K : Type*} [CommRing K]
    {H₁ H₂ : Type*} [CommRing H₁] [Bialgebra K H₁] [CommRing H₂] [Bialgebra K H₂]
    (φ : H₁ →ₐc[K] H₂)
    (x : SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K H₁) ⊗[K] H₁) :
    Algebra.TensorProduct.map (symCotangentMap φ) φ.toAlgHom (univLeftDeriv K H₁ x) =
      univLeftDeriv K H₂ (Algebra.TensorProduct.map (symCotangentMap φ) φ.toAlgHom x) :=
  map_cotangentLeftDeriv (symCotangentMap φ) φ (SymmetricAlgebra.ι K _) (SymmetricAlgebra.ι K _)
    (by ext w; simp) x

private theorem strictlyUpperTriangular_pow_card_eq_zero {R : Type*} [CommSemiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : ∀ i j : Fin n, j ≤ i → A i j = 0) : A ^ n = 0 := by
  have hpow : ∀ (m : ℕ) (i j : Fin n), (j : ℕ) < (i : ℕ) + m → (A ^ m) i j = 0 := by
    intro m
    induction m with
    | zero => intro i j hij; have hne : i ≠ j := fun h => by subst h; omega
              simp [hne]
    | succ m ih =>
      intro i j hij; rw [pow_succ', Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : k ≤ i
      · rw [hA i k hik, zero_mul]
      · have hlt : (i : ℕ) < (k : ℕ) := Fin.lt_def.mp (not_le.mp hik)
        rw [ih k j (by omega), mul_zero]
  ext i j; exact hpow n i j (by omega)

open TauCeti.UpperUnitriangular in
private noncomputable def upperUnitriangularDerivMatrix (K : Type u) [CommRing K] (n : ℕ) :
    Matrix (Fin n) (Fin n)
      (SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K
        (coordinateHopfAlgebra K (Fin n)))) :=
  fun i j => SymmetricAlgebra.ι K _ (TauCeti.Bialgebra.cotangentMap K _
    (coordinateHopfAlgebraAlgEquiv K (Fin n) (genericMatrix K (Fin n) i j)))

open TauCeti.UpperUnitriangular in
private theorem upperUnitriangularDerivMatrix_eq_zero_of_le (K : Type u) [CommRing K] (n : ℕ)
    (i j : Fin n) (hij : j ≤ i) : upperUnitriangularDerivMatrix K n i j = 0 := by
  unfold upperUnitriangularDerivMatrix
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [genericMatrix_apply_diag, map_one, TauCeti.Bialgebra.cotangentMap_one, map_zero]
  · rw [genericMatrix_apply_eq_zero_of_gt _ _ hlt, map_zero, map_zero, map_zero]

open TauCeti.UpperUnitriangular in
private theorem iterate_univLeftDeriv_upperUnitriangular (K : Type u) [CommRing K] (n : ℕ) :
    ∀ (m : ℕ) (a b : Fin n),
      (univLeftDeriv K (coordinateHopfAlgebra K (Fin n)))^[m]
        ((1 : SymmetricAlgebra K _) ⊗ₜ[K]
          coordinateHopfAlgebraAlgEquiv K (Fin n) (genericMatrix K (Fin n) a b)) =
      ∑ c : Fin n, ((upperUnitriangularDerivMatrix K n ^ m) c b) ⊗ₜ[K]
        coordinateHopfAlgebraAlgEquiv K (Fin n) (genericMatrix K (Fin n) a c) := by
  intro m
  induction m with
  | zero =>
    intro a b; simp only [Function.iterate_zero, id_eq, pow_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [hcb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  | succ m ih =>
    intro a b; rw [Function.iterate_succ_apply', ih a b, map_sum]
    have hstep : ∀ c : Fin n, univLeftDeriv K (coordinateHopfAlgebra K (Fin n))
        (((upperUnitriangularDerivMatrix K n ^ m) c b) ⊗ₜ[K]
          coordinateHopfAlgebraAlgEquiv K (Fin n) (genericMatrix K (Fin n) a c)) =
        ∑ d : Fin n, (upperUnitriangularDerivMatrix K n d c *
          (upperUnitriangularDerivMatrix K n ^ m) c b) ⊗ₜ[K]
            coordinateHopfAlgebraAlgEquiv K (Fin n) (genericMatrix K (Fin n) a d) := fun c => by
      rw [univLeftDeriv_tmul, coordinateHopfAlgebra_comul_genericMatrix_apply, map_sum, map_sum,
        map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.comm_tmul,
        LinearMap.rTensor_tmul, LinearMap.mul_apply']; rw [mul_comm]; rfl
    simp_rw [hstep]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← TensorProduct.sum_tmul, pow_succ', Matrix.mul_apply]

open TauCeti.UpperUnitriangular in
private theorem exists_iterate_univLeftDeriv_upperUnitriangular_eq_zero (K : Type u) [CommRing K]
    (n : ℕ)
    (x : SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K (coordinateHopfAlgebra K (Fin n)))
      ⊗[K] coordinateHopfAlgebra K (Fin n)) :
    ∃ m, (univLeftDeriv K (coordinateHopfAlgebra K (Fin n)))^[m] x = 0 := by
  let H := coordinateHopfAlgebra K (Fin n)
  let S := SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K H)
  let e := coordinateHopfAlgebraAlgEquiv K (Fin n)
  let s : Set (S ⊗[K] H) := Set.range fun ij : Index (Fin n) => (1 : S) ⊗ₜ[K] e (MvPolynomial.X ij)
  have hadj : Algebra.adjoin S s = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hp : ∀ p : CoordinateRing K (Fin n),
        ((1 : S) ⊗ₜ[K] e p : S ⊗[K] H) ∈ Algebra.adjoin S s := fun p => by
      induction p using MvPolynomial.induction_on with
      | C r =>
        rw [show ((1 : S) ⊗ₜ[K] e (MvPolynomial.C r) : S ⊗[K] H) =
            algebraMap S (S ⊗[K] H) (algebraMap K S r) by
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one,
            TensorProduct.tmul_smul, Algebra.TensorProduct.algebraMap_apply,
            Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
          simp [Algebra.algebraMap_eq_smul_one]]
        exact Subalgebra.algebraMap_mem _ _
      | add p q hp hq => rw [map_add, TensorProduct.tmul_add]; exact add_mem hp hq
      | mul_X p ij hp =>
        rw [map_mul, show ((1 : S) ⊗ₜ[K] (e p * e (MvPolynomial.X ij)) : S ⊗[K] H) =
          ((1 : S) ⊗ₜ[K] e p) * ((1 : S) ⊗ₜ[K] e (MvPolynomial.X ij)) by
            simp [Algebra.TensorProduct.tmul_mul_tmul]]
        exact mul_mem hp (Algebra.subset_adjoin ⟨ij, rfl⟩)
    have hmem : ∀ z : S ⊗[K] H, z ∈ Algebra.adjoin S s := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul c h =>
        rw [show (c ⊗ₜ[K] h : S ⊗[K] H) = c • ((1 : S) ⊗ₜ[K] h) by rw [tensor_smul_tmul, mul_one]]
        obtain ⟨p, rfl⟩ := e.surjective h; exact Subalgebra.smul_mem _ (hp p) c
      | add z₁ z₂ hz₁ hz₂ => exact add_mem hz₁ hz₂
    exact hmem z
  refine Derivation.exists_iterate_eq_zero_of_adjoin_eq_top (univLeftDeriv K H) hadj ?_ x
  rintro _ ⟨ij, rfl⟩; refine ⟨n, ?_⟩; dsimp only
  rw [← genericMatrix_apply_of_lt K (Fin n) ij.2, iterate_univLeftDeriv_upperUnitriangular,
    strictlyUpperTriangular_pow_card_eq_zero (upperUnitriangularDerivMatrix_eq_zero_of_le K n)]
  simp

private theorem tensorProduct_map_surjective {K A₁ A₂ B₁ B₂ : Type*} [CommRing K]
    [CommRing A₁] [Algebra K A₁] [CommRing A₂] [Algebra K A₂]
    [CommRing B₁] [Algebra K B₁] [CommRing B₂] [Algebra K B₂]
    {f : A₁ →ₐ[K] A₂} {g : B₁ →ₐ[K] B₂}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (Algebra.TensorProduct.map f g) := fun y => by
  induction y using TensorProduct.inductionOn with
  | tmul a b => obtain ⟨a₀, rfl⟩ := hf a; obtain ⟨b₀, rfl⟩ := hg b; exact ⟨a₀ ⊗ₜ[K] b₀, rfl⟩
  | add y₁ y₂ hy₁ hy₂ =>
    obtain ⟨x₁, rfl⟩ := hy₁; obtain ⟨x₂, rfl⟩ := hy₂; exact ⟨x₁ + x₂, map_add _ x₁ x₂⟩

/-- The algebra homomorphism $S \otimes_K H \to S$ applying the counit of $H$ on the right
factor. -/
noncomputable def counitLeftAlgHom (K : Type*) [CommRing K]
    (S H : Type*) [CommRing S] [Algebra K S] [CommRing H] [Bialgebra K H] : (S ⊗[K] H) →ₐ[K] S :=
  ((Algebra.TensorProduct.rid K S S).toAlgHom.restrictScalars K).comp
    (Algebra.TensorProduct.map (AlgHom.id K S) (Bialgebra.counitAlgHom K H))

@[simp]
theorem counitLeftAlgHom_tmul {K : Type*} [CommRing K]
    {S H : Type*} [CommRing S] [Algebra K S] [CommRing H] [Bialgebra K H] (s : S) (h : H) :
    counitLeftAlgHom K S H (s ⊗ₜ[K] h) = CoalgebraStruct.counit (R := K) h • s := by
  simp [counitLeftAlgHom, Algebra.smul_def, mul_comm]

section CharZeroUnipotent

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]

/-- Local nilpotency of `univLeftDeriv` for any finite-type unipotent algebraic group over an
algebraically closed field of characteristic zero. -/
theorem exists_iterate_univLeftDeriv_eq_zero (U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (x : SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U) ⊗[K] U) :
    ∃ m, (univLeftDeriv K U)^[m] x = 0 := by
  have : IsReduced U := TauCeti.HopfAlgebra.isReduced_of_charZero K U
  obtain ⟨M, n, b, hb, hcl⟩ :=
    hU.exists_isClosedImmersion_upperUnitriangularCoordinateGroupSchemeHom
  have hsurj : Function.Surjective (TauCeti.Comodule.upperUnitriangularCoordinateBialgHom b hb) :=
    (TauCeti.Comodule.isClosedImmersion_upperUnitriangularCoordinateGroupSchemeHom_iff b hb).mp hcl
  let π := TauCeti.Comodule.upperUnitriangularCoordinateBialgHom b hb
  have hπa : Function.Surjective π.toAlgHom := hsurj
  obtain ⟨z, rfl⟩ := tensorProduct_map_surjective (symCotangentMap_surjective π hsurj) hπa x
  obtain ⟨m, hm⟩ := exists_iterate_univLeftDeriv_upperUnitriangular_eq_zero K n z
  refine ⟨m, ?_⟩
  have hiter : ∀ k y,
      Algebra.TensorProduct.map (symCotangentMap π) π.toAlgHom ((univLeftDeriv K _)^[k] y) =
      (univLeftDeriv K U)^[k] (Algebra.TensorProduct.map (symCotangentMap π) π.toAlgHom y) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_univLeftDeriv,
        ih]
  rw [← hiter m z, hm, map_zero]

/-- The canonical universal exponential `K`-algebra homomorphism
$K[U] \to \mathrm{Sym}_K(\mathfrak{u}^*)$. -/
noncomputable def unipotentExpAlgHom (U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U) :
    U →ₐ[K] SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U) :=
  let S := SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U)
  let _ : Algebra ℚ (S ⊗[K] U) := Algebra.compHom (S ⊗[K] U) (algebraMap ℚ K)
  (counitLeftAlgHom K S U).comp ((((univLeftDeriv K U).taylorExp
    (exists_iterate_univLeftDeriv_eq_zero U hU)).restrictScalars K).comp
      Algebra.TensorProduct.includeRight)

/-- Explicit finite-sum formula for `unipotentExpAlgHom`. -/
theorem unipotentExpAlgHom_apply_eq_sum (U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U) {h : U} {N : ℕ}
    (hN : (univLeftDeriv K U)^[N]
      ((1 : SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U)) ⊗ₜ[K] h) = 0) :
    unipotentExpAlgHom U hU h =
      ∑ m ∈ Finset.range N, ((m.factorial : K)⁻¹) •
        counitLeftAlgHom K _ U ((univLeftDeriv K U)^[m] ((1 : SymmetricAlgebra K _) ⊗ₜ[K] h)) := by
  let S := SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U)
  let _ : Algebra ℚ (S ⊗[K] U) := Algebra.compHom (S ⊗[K] U) (algebraMap ℚ K)
  unfold unipotentExpAlgHom
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply]
  rw [Derivation.taylorExp_apply_eq_sum (univLeftDeriv K U)
      (exists_iterate_univLeftDeriv_eq_zero U hU) hN, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change counitLeftAlgHom K S U ((algebraMap ℚ K (m.factorial : ℚ)⁻¹) • _) = _
  rw [map_smul]; simp only [map_inv₀, map_natCast]; rfl

/-- `unipotentExpAlgHom` preserves the counit. -/
theorem counit_unipotentExpAlgHom (U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U) (h : U) :
    CoalgebraStruct.counit (R := K) (unipotentExpAlgHom U hU h) =
      CoalgebraStruct.counit (R := K) h := by
  let S := SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U)
  obtain ⟨N, hN⟩ := exists_iterate_univLeftDeriv_eq_zero U hU ((1 : S) ⊗ₜ[K] h)
  have hN' : (univLeftDeriv K U)^[N + 1] ((1 : S) ⊗ₜ[K] h) = 0 := by
    rw [Function.iterate_succ_apply', hN, map_zero]
  rw [unipotentExpAlgHom_apply_eq_sum U hU hN', map_sum, Finset.sum_range_succ']
  have hzero : ∀ m : ℕ, CoalgebraStruct.counit (R := K)
      (counitLeftAlgHom K S U ((univLeftDeriv K U)^[m + 1] ((1 : S) ⊗ₜ[K] h))) = 0 := fun m => by
    rw [Function.iterate_succ_apply']
    generalize (univLeftDeriv K U)^[m] ((1 : S) ⊗ₜ[K] h) = z
    induction z using TensorProduct.inductionOn with
    | tmul s a =>
      rw [univLeftDeriv_tmul]; generalize CoalgebraStruct.comul (R := K) a = w
      induction w using TensorProduct.inductionOn with
      | tmul a₁ a₂ =>
        simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.comm_tmul,
          LinearMap.rTensor_tmul, LinearMap.mul_apply', counitLeftAlgHom_tmul, map_smul,
          Bialgebra.counit_mul]
        rw [SymmetricAlgebra.counit_ι, mul_zero, smul_zero]
      | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
    | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
  rw [Finset.sum_eq_zero fun k _ => by rw [map_smul, hzero k, smul_zero], zero_add]; simp

/-- Naturality of `unipotentExpAlgHom`. -/
theorem unipotentExpAlgHom_comp (H₁ H₂ : CommHopfAlgCat.{u} K)
    [Algebra.FiniteType K H₁] [Algebra.FiniteType K H₂]
    (hH₁ : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K H₁)
    (hH₂ : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K H₂) (φ : H₁ →ₐc[K] H₂) :
    (symCotangentMap φ).comp (unipotentExpAlgHom H₁ hH₁) =
      (unipotentExpAlgHom H₂ hH₂).comp φ.toAlgHom := by
  ext h
  let S₁ := SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K H₁)
  let S₂ := SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K H₂)
  obtain ⟨N₁, hN₁⟩ := exists_iterate_univLeftDeriv_eq_zero H₁ hH₁ ((1 : S₁) ⊗ₜ[K] h)
  have hiter : ∀ k z,
      Algebra.TensorProduct.map (symCotangentMap φ) φ.toAlgHom ((univLeftDeriv K H₁)^[k] z) =
      (univLeftDeriv K H₂)^[k] (Algebra.TensorProduct.map (symCotangentMap φ) φ.toAlgHom z) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_univLeftDeriv,
        ih]
  have hN₂ : (univLeftDeriv K H₂)^[N₁] ((1 : S₂) ⊗ₜ[K] φ h) = 0 := by
    have h1 := hiter N₁ ((1 : S₁) ⊗ₜ[K] h); rw [hN₁, map_zero] at h1
    simpa [Algebra.TensorProduct.map_tmul] using h1.symm
  change symCotangentMap φ (unipotentExpAlgHom H₁ hH₁ h) = unipotentExpAlgHom H₂ hH₂ (φ h)
  rw [unipotentExpAlgHom_apply_eq_sum H₁ hH₁ hN₁,
    unipotentExpAlgHom_apply_eq_sum H₂ hH₂ hN₂, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul]; congr 1
  have hcounit : ∀ z : S₁ ⊗[K] H₁, symCotangentMap φ (counitLeftAlgHom K S₁ H₁ z) =
      counitLeftAlgHom K S₂ H₂ (Algebra.TensorProduct.map (symCotangentMap φ) φ.toAlgHom z) :=
    fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul s a =>
        simp only [counitLeftAlgHom_tmul, map_smul, Algebra.TensorProduct.map_tmul]
        congr 1; exact (LinearMap.congr_fun φ.counit_comp a).symm
      | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
  rw [hcounit, hiter]; simp only [Algebra.TensorProduct.map_tmul, map_one]; rfl

open TauCeti.UpperUnitriangular in
private theorem unipotentExpAlgHom_upperUnitriangular_surjective (n : ℕ)
    [Algebra.FiniteType K (coordinateHopfAlgebra K (Fin n))] :
    Function.Surjective
      (unipotentExpAlgHom (coordinateHopfAlgebra K (Fin n))
        (geometricallyUnipotentPointsCommHopfAlgProperty_coordinateHopfAlgebra n K)) := by
  let H := coordinateHopfAlgebra K (Fin n)
  let hH := geometricallyUnipotentPointsCommHopfAlgProperty_coordinateHopfAlgebra n K
  let S := SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K H)
  let e := coordinateHopfAlgebraAlgEquiv K (Fin n)
  let ψ : CoordinateRing K (Fin n) →ₐ[K] S :=
    MvPolynomial.aeval fun ij =>
      SymmetricAlgebra.ι K _ (TauCeti.Bialgebra.cotangentMap K H (e (MvPolynomial.X ij)))
  have hmap_A : (genericMatrix K (Fin n) - 1).map ψ = upperUnitriangularDerivMatrix K n := by
    ext i j; simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, map_sub]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hne : i ≠ j := ne_of_lt hlt
      simp only [hne, ↓reduceIte, map_zero, sub_zero, genericMatrix_apply_of_lt K (Fin n) hlt]
      simp [ψ, upperUnitriangularDerivMatrix, genericMatrix_apply_of_lt K (Fin n) hlt]; rfl
    · simp only [↓reduceIte, genericMatrix_apply_diag, sub_self,
        upperUnitriangularDerivMatrix_eq_zero_of_le K n i i le_rfl]
    · have hne : i ≠ j := ne_of_gt hgt
      simp only [hne, ↓reduceIte, map_zero, sub_zero,
        genericMatrix_apply_eq_zero_of_gt K (Fin n) hgt,
        upperUnitriangularDerivMatrix_eq_zero_of_le K n i j (le_of_lt hgt)]
  have hcomp : (unipotentExpAlgHom H hH).comp e.toAlgHom = ψ.comp (expPullback K (Fin n)) := by
    apply MvPolynomial.algHom_ext; intro ij
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, expPullback_X]
    have hX : e (MvPolynomial.X ij) = e (genericMatrix K (Fin n) ij.1.1 ij.1.2) := by
      rw [genericMatrix_apply_of_lt K (Fin n) ij.2]
    have hAn : upperUnitriangularDerivMatrix K n ^ n = 0 :=
      strictlyUpperTriangular_pow_card_eq_zero (upperUnitriangularDerivMatrix_eq_zero_of_le K n)
    have hGn : (genericMatrix K (Fin n) - 1) ^ n = 0 :=
      strictlyUpperTriangular_pow_card_eq_zero fun i j hij => by
        simp only [Matrix.sub_apply, Matrix.one_apply]
        rcases eq_or_lt_of_le hij with rfl | hlt
        · simp [genericMatrix_apply_diag]
        · have hne : i ≠ j := ne_of_gt hlt
          simp [hne, genericMatrix_apply_eq_zero_of_gt K (Fin n) hlt]
    have hN : (univLeftDeriv K H)^[n] ((1 : S) ⊗ₜ[K] e (MvPolynomial.X ij)) = 0 := by
      rw [hX, iterate_univLeftDeriv_upperUnitriangular, hAn]; simp
    rw [unipotentExpAlgHom_apply_eq_sum H hH hN, IsNilpotent.exp_eq_sum hGn, Matrix.sum_apply,
      map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hX, iterate_univLeftDeriv_upperUnitriangular, map_sum]
    have hterm : ∑ c : Fin n, counitLeftAlgHom K _ H
        (((upperUnitriangularDerivMatrix K n ^ m) c ij.1.2) ⊗ₜ[K]
          e (genericMatrix K (Fin n) ij.1.1 c)) =
        (upperUnitriangularDerivMatrix K n ^ m) ij.1.1 ij.1.2 := by
      trans ∑ c : Fin n,
          (if ij.1.1 = c then (1 : K) else 0) • (upperUnitriangularDerivMatrix K n ^ m) c ij.1.2
      · exact Finset.sum_congr rfl fun c _ => by
          rw [counitLeftAlgHom_tmul, coordinateHopfAlgebra_counit_genericMatrix_apply]
      · rw [Finset.sum_eq_single ij.1.1]
        · rw [ite_eq_left_iff.mpr fun h => absurd rfl h, one_smul]
        · intro c _ hne; rw [ite_eq_right_iff.mpr fun h => absurd h.symm hne, zero_smul]
        · intro hmem; exact absurd (Finset.mem_univ ij.1.1) hmem
    rw [hterm]
    have hm : ((genericMatrix K (Fin n) - 1) ^ m).map ψ =
        upperUnitriangularDerivMatrix K n ^ m := by
      rw [← hmap_A]; exact map_pow (ψ.mapMatrix (m := Fin n)) _ m
    rw [Matrix.smul_apply, ← congrFun (congrFun hm ij.1.1) ij.1.2]
    have hq : ∀ (q : ℚ) (x : CoordinateRing K (Fin n)), ψ (q • x) = (algebraMap ℚ K q) • ψ x :=
      fun q x => by rw [← IsScalarTower.algebraMap_smul K q x, map_smul]
    rw [hq]; simp
  have hψ_surj : Function.Surjective ψ := fun y => by
    induction y using SymmetricAlgebra.induction with
    | algebraMap r => exact ⟨algebraMap K _ r, AlgHom.commutes _ r⟩
    | ι w =>
      obtain ⟨h, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective K H w
      obtain ⟨p, rfl⟩ := e.surjective h
      induction p using MvPolynomial.induction_on with
      | C r =>
        exact ⟨0, by rw [map_zero, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
          Algebra.algebraMap_eq_smul_one, map_smul, TauCeti.Bialgebra.cotangentMap_one, smul_zero,
          map_zero]⟩
      | add p q hp hq =>
        obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
        exact ⟨a + b, by rw [map_add, ha, hb, map_add, map_add, map_add]⟩
      | mul_X p ij _ =>
        refine ⟨(CoalgebraStruct.counit (R := K) (e p)) • MvPolynomial.X ij, ?_⟩
        rw [map_smul, map_mul, TauCeti.Bialgebra.cotangentMap_mul, coordinateHopfAlgebra_counit_X,
          zero_smul, add_zero, map_smul]; simp [ψ]
    | mul a b ha hb => obtain ⟨x, rfl⟩ := ha; obtain ⟨z, rfl⟩ := hb; exact ⟨x * z, map_mul _ x z⟩
    | add a b ha hb => obtain ⟨x, rfl⟩ := ha; obtain ⟨z, rfl⟩ := hb; exact ⟨x + z, map_add _ x z⟩
  have hexp_surj : Function.Surjective (expPullback K (Fin n)) := fun y =>
    ⟨(expCoordinateEquiv K (Fin n)).symm y, by
      rw [← expCoordinateEquiv_apply, AlgEquiv.apply_symm_apply]⟩
  have hcomp_surj : Function.Surjective ((unipotentExpAlgHom H hH).comp e.toAlgHom) := by
    rw [hcomp]; exact hψ_surj.comp hexp_surj
  intro y; obtain ⟨p, hp⟩ := hcomp_surj y; exact ⟨e p, hp⟩

/-- `unipotentExpAlgHom` is surjective for every finite-type unipotent algebraic group over an
algebraically closed field of characteristic zero. -/
theorem unipotentExpAlgHom_surjective (U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U) :
    Function.Surjective (unipotentExpAlgHom U hU) := by
  have : IsReduced U := TauCeti.HopfAlgebra.isReduced_of_charZero K U
  obtain ⟨M, n, b, hb, hcl⟩ :=
    hU.exists_isClosedImmersion_upperUnitriangularCoordinateGroupSchemeHom
  have hsurj := (TauCeti.Comodule.isClosedImmersion_upperUnitriangularCoordinateGroupSchemeHom_iff
    b hb).mp hcl
  let π := TauCeti.Comodule.upperUnitriangularCoordinateBialgHom b hb
  have : Algebra.FiniteType K (TauCeti.UpperUnitriangular.coordinateHopfAlgebra K (Fin n)) := by
    have h := (TauCeti.UpperUnitriangular.finiteTypeCoordinateHopfAlgebra K (Fin n)).property
    rwa [TauCeti.UpperUnitriangular.finiteTypeCoordinateHopfAlgebra_obj] at h
  let H := TauCeti.UpperUnitriangular.coordinateHopfAlgebra K (Fin n)
  let hH :=
    TauCeti.UpperUnitriangular.geometricallyUnipotentPointsCommHopfAlgProperty_coordinateHopfAlgebra
      n K
  have hLHS : Function.Surjective ((symCotangentMap π).comp (unipotentExpAlgHom H hH)) :=
    (symCotangentMap_surjective π hsurj).comp
      (unipotentExpAlgHom_upperUnitriangular_surjective (K := K) n)
  rw [unipotentExpAlgHom_comp H U hH hU π] at hLHS
  intro y; obtain ⟨x, hx⟩ := hLHS y; exact ⟨π x, hx⟩

/-- `unipotentExpAlgHom` is bijective for every finite-type unipotent algebraic group over an
algebraically closed field of characteristic zero. -/
theorem unipotentExpAlgHom_bijective (U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U) :
    Function.Bijective (unipotentExpAlgHom U hU) := by
  have : IsDomain U := isDomain_of_unipotent_charZero U hU
  have : FiniteDimensional K (TauCeti.Bialgebra.CotangentSpace K U) :=
    finiteDimensional_cotangentSpace_of_finiteType U
  have hsurj := unipotentExpAlgHom_surjective U hU
  have hdimU : ringKrullDim U =
      (Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U) : WithBot ℕ∞) := by
    rw [← TauCeti.HopfAlgebra.finrank_lie_eq_ringKrullDim_of_charZero K U,
      Derivation.finrank_eq_finrank_cotangentSpace]
  exact ⟨injective_of_surjective_of_ringKrullDim_eq_nat
    (unipotentExpAlgHom U hU).toRingHom hsurj hdimU ringKrullDim_symmetricAlgebra_eq_finrank, hsurj⟩

/-- The canonical characteristic-zero exponential coordinate-ring isomorphism
$K[U] \simeq_K \mathrm{Sym}_K(\mathfrak{u}^*)$ for a finite-type unipotent algebraic group $U$. -/
noncomputable def unipotentExpAlgEquiv (U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U) :
    U ≃ₐ[K] SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U) :=
  AlgEquiv.ofBijective (unipotentExpAlgHom U hU) (unipotentExpAlgHom_bijective U hU)

@[simp]
theorem unipotentExpAlgEquiv_apply (U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U) (h : U) :
    unipotentExpAlgEquiv U hU h = unipotentExpAlgHom U hU h := by rfl

end CharZeroUnipotent

end UniversalExponential

section AbelianLieCriterion

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]

private theorem exists_iterate_cotangentLeftDeriv_eq_zero (U : CommHopfAlgCat.{u} K)
    [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    {R : Type*} [CommRing R] [Algebra K R]
    (g : SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U) →ₐ[K] R) (x : R ⊗[K] U) :
    ∃ m, (cotangentLeftDeriv K U R (g.toLinearMap.comp (SymmetricAlgebra.ι K _)))^[m] x = 0 := by
  let S := SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U)
  let D := cotangentLeftDeriv K U R (g.toLinearMap.comp (SymmetricAlgebra.ι K _))
  have hgen : Algebra.adjoin R (Set.range fun h : U => (1 : R) ⊗ₜ[K] h) = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hmem : ∀ z : R ⊗[K] U, z ∈ Algebra.adjoin R (Set.range fun h : U => (1 : R) ⊗ₜ[K] h) :=
      fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul r h =>
          rw [show (r ⊗ₜ[K] h : R ⊗[K] U) = r • ((1 : R) ⊗ₜ[K] h) by rw [tensor_smul_tmul, mul_one]]
          exact Subalgebra.smul_mem _
            (Algebra.subset_adjoin (show (1 : R) ⊗ₜ[K] h ∈ Set.range _ from ⟨h, rfl⟩)) r
        | add z₁ z₂ hz₁ hz₂ => exact add_mem hz₁ hz₂
    exact hmem z
  refine Derivation.exists_iterate_eq_zero_of_adjoin_eq_top D hgen ?_ x
  rintro _ ⟨h, rfl⟩
  obtain ⟨m, hm⟩ := exists_iterate_univLeftDeriv_eq_zero U hU ((1 : S) ⊗ₜ[K] h)
  refine ⟨m, ?_⟩
  have hstep : ∀ z, Algebra.TensorProduct.map g (AlgHom.id K U) (univLeftDeriv K U z) =
      D (Algebra.TensorProduct.map g (AlgHom.id K U) z) :=
    map_cotangentLeftDeriv g (BialgHom.id K U) (SymmetricAlgebra.ι K _)
      (g.toLinearMap.comp (SymmetricAlgebra.ι K _))
      (by rw [cotangentSpaceMap_id, LinearMap.comp_id])
  have hiter : ∀ k z, Algebra.TensorProduct.map g (AlgHom.id K U) ((univLeftDeriv K U)^[k] z) =
      D^[k] (Algebra.TensorProduct.map g (AlgHom.id K U) z) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep,
      ih]
  have h1 := hiter m ((1 : S) ⊗ₜ[K] h); rw [hm, map_zero] at h1
  simpa [Algebra.TensorProduct.map_tmul] using h1.symm

private theorem counitLeft_taylorExp_cotangentLeftDeriv (U : CommHopfAlgCat.{u} K)
    [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    {R : Type*} [CommRing R] [Algebra K R]
    (g : SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U) →ₐ[K] R)
    (hD : ∀ x, ∃ m, (cotangentLeftDeriv K U R (g.toLinearMap.comp (SymmetricAlgebra.ι K _)))^[m]
      x = 0) (r : R) (h : U) :
    let _ : Algebra ℚ (R ⊗[K] U) := Algebra.compHom (R ⊗[K] U) (algebraMap ℚ K)
    counitLeftAlgHom K R U
      (((cotangentLeftDeriv K U R (g.toLinearMap.comp (SymmetricAlgebra.ι K _))).taylorExp hD)
        (r ⊗ₜ[K] h)) = r * g (unipotentExpAlgHom U hU h) := by
  dsimp only
  let S := SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U)
  let _ : Algebra ℚ (S ⊗[K] U) := Algebra.compHom (S ⊗[K] U) (algebraMap ℚ K)
  let _ : Algebra ℚ (R ⊗[K] U) := Algebra.compHom (R ⊗[K] U) (algebraMap ℚ K)
  let D := cotangentLeftDeriv K U R (g.toLinearMap.comp (SymmetricAlgebra.ι K _))
  rw [show (r ⊗ₜ[K] h : R ⊗[K] U) = r • ((1 : R) ⊗ₜ[K] h) by rw [tensor_smul_tmul, mul_one],
    map_smul]
  have hcl_smul : ∀ (z : R ⊗[K] U), counitLeftAlgHom K R U (r • z) = r * counitLeftAlgHom K R U z :=
    fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul r' a => simp [tensor_smul_tmul, Algebra.mul_smul_comm]
      | add z₁ z₂ hz₁ hz₂ => simp [smul_add, map_add, mul_add, hz₁, hz₂]
  rw [hcl_smul]; congr 1
  have hmap := Derivation.map_taylorExp (univLeftDeriv K U)
    (exists_iterate_univLeftDeriv_eq_zero U hU) D hD
    (Algebra.TensorProduct.map g (AlgHom.id K U))
    (map_cotangentLeftDeriv g (BialgHom.id K U) (SymmetricAlgebra.ι K _)
      (g.toLinearMap.comp (SymmetricAlgebra.ι K _))
      (by rw [cotangentSpaceMap_id, LinearMap.comp_id])) ((1 : S) ⊗ₜ[K] h)
  rw [show ((1 : R) ⊗ₜ[K] h) = Algebra.TensorProduct.map g (AlgHom.id K U) ((1 : S) ⊗ₜ[K] h) by
    simp [Algebra.TensorProduct.map_tmul], ← hmap]
  have hcounit : ∀ z : S ⊗[K] U,
      counitLeftAlgHom K R U (Algebra.TensorProduct.map g (AlgHom.id K U) z) =
        g (counitLeftAlgHom K S U z) := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul s a => simp [Algebra.TensorProduct.map_tmul]
    | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
  rw [hcounit]; rfl

private theorem taylorExp_univLeftDeriv_one_tmul (U : CommHopfAlgCat.{u} K)
    [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U) (h : U) :
    let S := SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U)
    let _ : Algebra ℚ (S ⊗[K] U) := Algebra.compHom (S ⊗[K] U) (algebraMap ℚ K)
    ((univLeftDeriv K U).taylorExp (exists_iterate_univLeftDeriv_eq_zero U hU)) ((1 : S) ⊗ₜ[K] h) =
      (TensorProduct.comm K U S) ((LinearMap.lTensor U (unipotentExpAlgHom U hU).toLinearMap)
        (CoalgebraStruct.comul (R := K) h)) := by
  let S := SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U)
  let R := S ⊗[K] U
  let _ : Algebra ℚ (S ⊗[K] U) := Algebra.compHom (S ⊗[K] U) (algebraMap ℚ K)
  let _ : Algebra ℚ (R ⊗[K] U) := Algebra.compHom (R ⊗[K] U) (algebraMap ℚ K)
  let gR : S →ₐ[K] R := Algebra.TensorProduct.includeLeft
  let D_R := cotangentLeftDeriv K U R (gR.toLinearMap.comp (SymmetricAlgebra.ι K _))
  have hD_R := exists_iterate_cotangentLeftDeriv_eq_zero U hU gR
  let Ψ : (S ⊗[K] U) →ₐ[K] (R ⊗[K] U) :=
    ((Algebra.TensorProduct.assoc K K K S U U).symm.toAlgHom).comp
      (Algebra.TensorProduct.map (AlgHom.id K S) (Bialgebra.comulAlgHom K U))
  have hΨ_counit : ∀ z : S ⊗[K] U, counitLeftAlgHom K R U (Ψ z) = z := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul s a =>
      have hsub : ∀ w : U ⊗[K] U,
          counitLeftAlgHom K R U ((Algebra.TensorProduct.assoc K K K S U U).symm (s ⊗ₜ[K] w)) =
          s ⊗ₜ[K] (TensorProduct.rid K U ((LinearMap.lTensor U CoalgebraStruct.counit) w)) :=
        fun w => by
          induction w using TensorProduct.inductionOn with
          | tmul a₁ a₂ => simp [TensorProduct.tmul_smul]
          | add w₁ w₂ hw₁ hw₂ => simp [TensorProduct.tmul_add, map_add, hw₁, hw₂]
      change counitLeftAlgHom K R U
        ((Algebra.TensorProduct.assoc K K K S U U).symm
          (s ⊗ₜ[K] CoalgebraStruct.comul (R := K) a)) = s ⊗ₜ[K] a
      rw [hsub (CoalgebraStruct.comul (R := K) a)]; simp
    | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
  have hΨ_deriv : ∀ z : S ⊗[K] U, Ψ (univLeftDeriv K U z) = D_R (Ψ z) := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul s a =>
      let ω := (SymmetricAlgebra.ι K _).comp (TauCeti.Bialgebra.cotangentMap K U)
      let F : (U ⊗[K] U) ⊗[K] U →ₗ[K] R ⊗[K] U :=
        TensorProduct.lift
          { toFun := fun w =>
              { toFun := fun c => (Algebra.TensorProduct.assoc K K K S U U).symm ((s * ω c) ⊗ₜ[K] w)
                map_add' := fun _ _ => by simp [map_add, mul_add, TensorProduct.add_tmul]
                map_smul' := fun r c => by
                  rw [map_smul, mul_smul_comm, ← TensorProduct.smul_tmul', map_smul]; rfl }
            map_add' := fun _ _ => by ext; simp [TensorProduct.tmul_add, map_add]
            map_smul' := fun _ _ => by ext; simp [TensorProduct.tmul_smul, map_smul] }
      have hLHS : Ψ (univLeftDeriv K U (s ⊗ₜ[K] a)) =
          F ((LinearMap.rTensor U (CoalgebraStruct.comul (R := K)))
            (CoalgebraStruct.comul (R := K) a)) := by
        rw [univLeftDeriv_tmul]; generalize CoalgebraStruct.comul (R := K) a = w
        induction w using TensorProduct.inductionOn with
        | tmul a₁ a₂ =>
          simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.comm_tmul,
            LinearMap.rTensor_tmul, LinearMap.mul_apply', Ψ, AlgHom.comp_apply,
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply]; rfl
        | add w₁ w₂ hw₁ hw₂ => simp [map_add, hw₁, hw₂]
      have hRHS : D_R (Ψ (s ⊗ₜ[K] a)) = F ((TensorProduct.assoc K U U U).symm
            ((LinearMap.lTensor U (CoalgebraStruct.comul (R := K)))
              (CoalgebraStruct.comul (R := K) a))) := by
        change D_R ((Algebra.TensorProduct.assoc K K K S U U).symm
            (s ⊗ₜ[K] CoalgebraStruct.comul (R := K) a)) = _
        generalize CoalgebraStruct.comul (R := K) a = w
        induction w using TensorProduct.inductionOn with
        | tmul a₁ a₂ =>
          change D_R ((s ⊗ₜ[K] a₁) ⊗ₜ[K] a₂) = _
          rw [cotangentLeftDeriv_tmul, LinearMap.lTensor_tmul]
          generalize CoalgebraStruct.comul (R := K) a₂ = w'
          induction w' using TensorProduct.inductionOn with
          | tmul b₁ b₂ =>
            simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.comm_tmul,
              LinearMap.rTensor_tmul, LinearMap.mul_apply', AlgHom.toLinearMap_apply, gR,
              TensorProduct.assoc_symm_tmul]
            rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
              mul_one]; rfl
          | add u₁ u₂ hu₁ hu₂ => simp [map_add, TensorProduct.tmul_add, hu₁, hu₂]
        | add w₁ w₂ hw₁ hw₂ => simp [TensorProduct.tmul_add, map_add, hw₁, hw₂]
      rw [hLHS, hRHS]; congr 1
      have hca := congrArg (TensorProduct.assoc K U U U).symm
        (LinearMap.congr_fun (Coalgebra.coassoc (R := K) (A := U)) a)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hca
      exact hca
    | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
  dsimp only
  rw [← hΨ_counit (((univLeftDeriv K U).taylorExp (exists_iterate_univLeftDeriv_eq_zero U hU))
        ((1 : S) ⊗ₜ[K] h)),
    Derivation.map_taylorExp (univLeftDeriv K U)
      (exists_iterate_univLeftDeriv_eq_zero U hU) D_R hD_R Ψ hΨ_deriv ((1 : S) ⊗ₜ[K] h)]
  change counitLeftAlgHom K R U ((D_R.taylorExp hD_R)
      ((Algebra.TensorProduct.assoc K K K S U U).symm
        ((1 : S) ⊗ₜ[K] CoalgebraStruct.comul (R := K) h))) = _
  generalize CoalgebraStruct.comul (R := K) h = z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    change counitLeftAlgHom K R U ((D_R.taylorExp hD_R) (((1 : S) ⊗ₜ[K] a) ⊗ₜ[K] b)) = _
    simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.comm_tmul]
    rw [counitLeft_taylorExp_cotangentLeftDeriv U hU gR hD_R ((1 : S) ⊗ₜ[K] a) b]
    change ((1 : S) ⊗ₜ[K] a) * (unipotentExpAlgHom U hU b ⊗ₜ[K] (1 : U)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  | add z₁ z₂ hz₁ hz₂ => simp [TensorProduct.tmul_add, map_add, hz₁, hz₂]

private theorem taylorExp_add_of_commute {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra ℚ R] [Algebra ℚ A] [IsScalarTower ℚ R A] (D₁ D₂ : Derivation R A A)
    (hD₁ : ∀ a, ∃ n, D₁^[n] a = 0) (hD₂ : ∀ a, ∃ n, D₂^[n] a = 0)
    (hD₁₂ : ∀ a, ∃ n, (D₁ + D₂)^[n] a = 0) (hcomm : ∀ a, D₁ (D₂ a) = D₂ (D₁ a)) (a : A) :
    ((D₁ + D₂).taylorExp hD₁₂) a = (D₁.taylorExp hD₁) ((D₂.taylorExp hD₂) a) := by
  have hEnd : Commute D₁.toLinearMap D₂.toLinearMap := by ext x; exact hcomm x
  have hpow : ∀ (D : Derivation R A A) k x, (D.toLinearMap ^ k) x = D^[k] x := fun D k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro x; rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ih]; rfl
  have hq_smul : ∀ (f : A →ₗ[R] A) (q : ℚ) (x : A), f (q • x) = q • f x := fun f q x => by
    rw [← IsScalarTower.algebraMap_smul R q x, map_smul, IsScalarTower.algebraMap_smul]
  obtain ⟨m₁, hm₁⟩ := hD₁ a; obtain ⟨m₂, hm₂⟩ := hD₂ a; let M := max m₁ m₂
  have hzero_ge : ∀ (D : Derivation R A A) {n k : ℕ}, D^[n] a = 0 → n ≤ k → D^[k] a = 0 := by
    intro D n k hn hnk; rw [show k = (k - n) + n by omega, Function.iterate_add_apply, hn]
    clear hn hnk; induction (k - n) with
    | zero => rfl | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have h1M : ∀ k, M ≤ k → (D₁.toLinearMap ^ k) a = 0 := fun k hk => by
    rw [hpow]; exact hzero_ge D₁ hm₁ (le_trans (le_max_left _ _) hk)
  have h2M : ∀ k, M ≤ k → (D₂.toLinearMap ^ k) a = 0 := fun k hk => by
    rw [hpow]; exact hzero_ge D₂ hm₂ (le_trans (le_max_right _ _) hk)
  have hcomm_apply : ∀ p q, (D₁.toLinearMap ^ p) ((D₂.toLinearMap ^ q) a) =
      (D₂.toLinearMap ^ q) ((D₁.toLinearMap ^ p) a) := fun p q =>
    LinearMap.congr_fun (hEnd.pow_pow p q) a
  have hnat_mul : ∀ (i j n : ℕ),
      ((D₁.toLinearMap ^ i * D₂.toLinearMap ^ j * (n : Module.End R A)) a) =
        n • ((D₁.toLinearMap ^ i) ((D₂.toLinearMap ^ j) a)) := fun i j n => by
    have hna : ((n : Module.End R A) a) = n • a := by
      induction n with | zero => simp | succ n ih => simp [Nat.cast_succ, add_smul, ih]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hna, map_nsmul, map_nsmul]
  have h12 : (D₁ + D₂)^[2 * M] a = 0 := by
    rw [← hpow, show (D₁ + D₂).toLinearMap = D₁.toLinearMap + D₂.toLinearMap from rfl,
      hEnd.add_pow, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ 2 * M := Nat.le_of_lt_succ (Finset.mem_range.mp hi); rw [hnat_mul]
    by_cases hM : M ≤ i
    · rw [hcomm_apply, h1M i hM, map_zero, smul_zero]
    · rw [h2M (2 * M - i) (by omega), map_zero, smul_zero]
  rw [Derivation.taylorExp_apply_eq_sum _ hD₁₂ h12,
    Derivation.taylorExp_apply_eq_sum D₂ hD₂ (by rw [← hpow]; exact h2M M le_rfl), map_sum]
  have hterm_rhs : ∀ j ∈ Finset.range M, (D₁.taylorExp hD₁) ((j.factorial : ℚ)⁻¹ • D₂^[j] a) =
      ∑ i ∈ Finset.range M, ((i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹) •
        ((D₁.toLinearMap ^ i) ((D₂.toLinearMap ^ j) a)) := fun j _ => by
    have hD₁_j : D₁^[M] ((j.factorial : ℚ)⁻¹ • D₂^[j] a) = 0 := by
      rw [← hpow, ← hpow, hq_smul, hcomm_apply, h1M M le_rfl, map_zero, smul_zero]
    rw [Derivation.taylorExp_apply_eq_sum D₁ hD₁ hD₁_j]
    exact Finset.sum_congr rfl fun i _ => by rw [← hpow, ← hpow, hq_smul, smul_smul]
  rw [Finset.sum_congr rfl hterm_rhs, Finset.sum_comm, ← Finset.sum_product']
  have hterm_lhs : ∀ k, (k.factorial : ℚ)⁻¹ • (D₁ + D₂)^[k] a =
      ∑ p ∈ Finset.antidiagonal k, ((p.1.factorial : ℚ)⁻¹ * (p.2.factorial : ℚ)⁻¹) •
        ((D₁.toLinearMap ^ p.1) ((D₂.toLinearMap ^ p.2) a)) := fun k => by
    rw [← hpow, show (D₁ + D₂).toLinearMap = D₁.toLinearMap + D₂.toLinearMap from rfl,
      hEnd.add_pow, LinearMap.sum_apply, Finset.smul_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [hnat_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; congr 1
    have hch : (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) = (k.factorial : ℚ) :=
      by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
    have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have h3 : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    field_simp [h1, h2, h3]; linarith [hch]
  simp_rw [hterm_lhs]
  let f : (Σ _ : ℕ, ℕ × ℕ) → A := fun s =>
    ((s.2.1.factorial : ℚ)⁻¹ * (s.2.2.factorial : ℚ)⁻¹) •
      ((D₁.toLinearMap ^ s.2.1) ((D₂.toLinearMap ^ s.2.2) a))
  rw [← Finset.sum_sigma (s := Finset.range (2 * M)) (t := Finset.antidiagonal) (f := f)]
  let embed : ℕ × ℕ → Σ _ : ℕ, ℕ × ℕ := fun p => ⟨p.1 + p.2, p⟩
  have hembed : Set.InjOn embed (Finset.range M ×ˢ Finset.range M : Finset (ℕ × ℕ)) :=
    fun _ _ _ _ h => congrArg Sigma.snd h
  rw [← Finset.sum_image (f := f) hembed]; symm
  refine Finset.sum_subset ?_ ?_
  · intro s hs; rcases Finset.mem_image.mp hs with ⟨⟨i, j⟩, hij, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hij
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (show i + j < 2 * M by omega), Finset.mem_antidiagonal.mpr rfl⟩
  · intro s hs hnot
    by_cases hlt : s.2.1 < M ∧ s.2.2 < M
    · exfalso; apply hnot
      refine Finset.mem_image.mpr ⟨s.2, Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hlt.1, Finset.mem_range.mpr hlt.2⟩, ?_⟩
      rcases s with ⟨k, p⟩; simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hs
      simp [embed, hs.2]
    · simp only [not_and_or, not_lt] at hlt
      rcases hlt with hi | hj
      · simp only [f]; rw [hcomm_apply, h1M s.2.1 hi, map_zero, smul_zero]
      · simp only [f]; rw [h2M s.2.2 hj, map_zero, smul_zero]

omit [IsAlgClosed K] [CharZero K] in
private theorem cotangentLeftDeriv_comm_of_isLieAbelian (U : CommHopfAlgCat.{u} K)
    [Algebra.FiniteType K U]
    (hab : IsLieAbelian (Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K)))
    {R : Type*} [CommRing R] [Algebra K R]
    (f₁ f₂ : TauCeti.Bialgebra.CotangentSpace K U →ₗ[K] R) (x : R ⊗[K] U) :
    cotangentLeftDeriv K U R f₁ (cotangentLeftDeriv K U R f₂ x) =
      cotangentLeftDeriv K U R f₂ (cotangentLeftDeriv K U R f₁ x) := by
  have : FiniteDimensional K (TauCeti.Bialgebra.CotangentSpace K U) :=
    finiteDimensional_cotangentSpace_of_finiteType U
  let v := Module.finBasis K (TauCeti.Bialgebra.CotangentSpace K U)
  have hLcomm : ∀ i j (a : U),
      TauCeti.Bialgebra.leftInvariantDerivation (Derivation.cotangentLinearEquiv (v.coord i))
        (TauCeti.Bialgebra.leftInvariantDerivation
          (Derivation.cotangentLinearEquiv (v.coord j)) a) =
      TauCeti.Bialgebra.leftInvariantDerivation (Derivation.cotangentLinearEquiv (v.coord j))
        (TauCeti.Bialgebra.leftInvariantDerivation
          (Derivation.cotangentLinearEquiv (v.coord i)) a) := fun i j a => by
    have hbr : ⁅TauCeti.Bialgebra.leftInvariantDerivation
          (Derivation.cotangentLinearEquiv (v.coord i)),
        TauCeti.Bialgebra.leftInvariantDerivation
          (Derivation.cotangentLinearEquiv (v.coord j))⁆ = 0 := by
      rw [← LieHom.map_lie, hab.trivial, map_zero]
    exact sub_eq_zero.mp (Derivation.congr_fun hbr a)
  induction x using TensorProduct.inductionOn with
  | tmul t a =>
    rw [cotangentLeftDeriv_eq_sum_basis v _ t a, cotangentLeftDeriv_eq_sum_basis v _ t a,
      map_sum, map_sum]
    simp_rw [cotangentLeftDeriv_eq_sum_basis v]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hLcomm i j a, mul_right_comm]
  | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, map_add, map_add, hx₁, hx₂]

private theorem map_comul_unipotentExpAlgHom_of_isLieAbelian (U : CommHopfAlgCat.{u} K)
    [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (hab : IsLieAbelian (Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K))) (h : U) :
    CoalgebraStruct.comul (R := K) (unipotentExpAlgHom U hU h) =
      TensorProduct.map (unipotentExpAlgHom U hU).toLinearMap
        (unipotentExpAlgHom U hU).toLinearMap (CoalgebraStruct.comul (R := K) h) := by
  let S := SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U)
  let T := S ⊗[K] S
  let _ : Algebra ℚ T := Algebra.compHom T (algebraMap ℚ K)
  let _ : Algebra ℚ (S ⊗[K] U) := Algebra.compHom (S ⊗[K] U) (algebraMap ℚ K)
  let _ : Algebra ℚ (T ⊗[K] U) := Algebra.compHom (T ⊗[K] U) (algebraMap ℚ K)
  have hst : IsScalarTower ℚ T (T ⊗[K] U) := IsScalarTower.of_algebraMap_eq fun q => by
    change algebraMap K (T ⊗[K] U) (algebraMap ℚ K q) =
      algebraMap T (T ⊗[K] U) (algebraMap K T (algebraMap ℚ K q))
    rw [← IsScalarTower.algebraMap_apply K T (T ⊗[K] U)]
  let g₁ : S →ₐ[K] T := Algebra.TensorProduct.includeLeft
  let g₂ : S →ₐ[K] T := Algebra.TensorProduct.includeRight
  let gΔ : S →ₐ[K] T := Bialgebra.comulAlgHom K S
  let D₁ := cotangentLeftDeriv K U T (g₁.toLinearMap.comp (SymmetricAlgebra.ι K _))
  let D₂ := cotangentLeftDeriv K U T (g₂.toLinearMap.comp (SymmetricAlgebra.ι K _))
  have hsumD : D₁ + D₂ =
      cotangentLeftDeriv K U T (gΔ.toLinearMap.comp (SymmetricAlgebra.ι K _)) := by
    rw [← cotangentLeftDeriv_add]; congr 1; ext w
    change (SymmetricAlgebra.ι K _ w ⊗ₜ[K] (1 : S)) + ((1 : S) ⊗ₜ[K] SymmetricAlgebra.ι K _ w) =
      CoalgebraStruct.comul (R := K) (SymmetricAlgebra.ι K _ w)
    rw [SymmetricAlgebra.comul_ι]
  have hD₁ := exists_iterate_cotangentLeftDeriv_eq_zero U hU g₁
  have hD₂ := exists_iterate_cotangentLeftDeriv_eq_zero U hU g₂
  have hD₁₂ : ∀ x, ∃ m, (D₁ + D₂)^[m] x = 0 := by
    rw [hsumD]; exact exists_iterate_cotangentLeftDeriv_eq_zero U hU gΔ
  change (Bialgebra.comulAlgHom K S) (unipotentExpAlgHom U hU h) = _
  have hLHS : (Bialgebra.comulAlgHom K S) (unipotentExpAlgHom U hU h) =
      counitLeftAlgHom K T U (((D₁ + D₂).taylorExp hD₁₂) ((1 : T) ⊗ₜ[K] h)) := by
    have h1 := counitLeft_taylorExp_cotangentLeftDeriv U hU gΔ
      (exists_iterate_cotangentLeftDeriv_eq_zero U hU gΔ) (1 : T) h
    simp only [one_mul, gΔ] at h1; rw [← h1]; congr 1
    exact congrFun (congrArg (fun f : (T ⊗[K] U) →ₐ[T] (T ⊗[K] U) => (f : _ → _))
      (Derivation.taylorExp.congr_simp _ _ hsumD.symm _)) ((1 : T) ⊗ₜ[K] h)
  rw [hLHS, @taylorExp_add_of_commute T (T ⊗[K] U) _ _ _ _ _ hst D₁ D₂ hD₁ hD₂ hD₁₂
    (cotangentLeftDeriv_comm_of_isLieAbelian U hab _ _) ((1 : T) ⊗ₜ[K] h)]
  have hD₂_val : (D₂.taylorExp hD₂) ((1 : T) ⊗ₜ[K] h) =
      (Algebra.TensorProduct.map g₂ (AlgHom.id K U)) ((TensorProduct.comm K U S)
        ((LinearMap.lTensor U (unipotentExpAlgHom U hU).toLinearMap)
          (CoalgebraStruct.comul (R := K) h))) := by
    rw [← taylorExp_univLeftDeriv_one_tmul U hU h]
    have hm := Derivation.map_taylorExp (univLeftDeriv K U)
      (exists_iterate_univLeftDeriv_eq_zero U hU) D₂ hD₂
      (Algebra.TensorProduct.map g₂ (AlgHom.id K U))
      (map_cotangentLeftDeriv g₂ (BialgHom.id K U) (SymmetricAlgebra.ι K _)
        (g₂.toLinearMap.comp (SymmetricAlgebra.ι K _))
        (by rw [cotangentSpaceMap_id, LinearMap.comp_id])) ((1 : S) ⊗ₜ[K] h)
    simpa [Algebra.TensorProduct.map_tmul] using hm.symm
  rw [hD₂_val]; generalize CoalgebraStruct.comul (R := K) h = z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.comm_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.map_tmul]
    rw [counitLeft_taylorExp_cotangentLeftDeriv U hU g₁ hD₁ (g₂ (unipotentExpAlgHom U hU b)) a]
    change ((1 : S) ⊗ₜ[K] unipotentExpAlgHom U hU b) *
      (unipotentExpAlgHom U hU a ⊗ₜ[K] (1 : S)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]

/-- When the Lie algebra of a characteristic-zero unipotent algebraic group $U$ is abelian, the
canonical exponential is a bialgebra isomorphism
$K[U] \simeq_{\mathrm{bialg}} \mathrm{Sym}_K(\mathfrak{u}^*)$. -/
noncomputable def unipotentExpBialgEquivOfIsLieAbelian (U : CommHopfAlgCat.{u} K)
    [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (hab : IsLieAbelian (Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K))) :
    U ≃ₐc[K] SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U) :=
  { toLinearEquiv := (unipotentExpAlgEquiv U hU).toLinearEquiv
    counit_comp := by ext h; exact counit_unipotentExpAlgHom U hU h
    map_comp_comul := by ext h; exact (map_comul_unipotentExpAlgHom_of_isLieAbelian U hU hab h).symm
    map_mul' := map_mul (unipotentExpAlgEquiv U hU) }

/-- A characteristic-zero unipotent algebraic group with abelian Lie algebra is cocommutative. -/
theorem isCocomm_of_isLieAbelian (U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (hab : IsLieAbelian (Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K))) :
    Coalgebra.IsCocomm K U := by
  let e := unipotentExpBialgEquivOfIsLieAbelian U hU hab
  refine ⟨?_⟩; ext h
  apply (TensorProduct.congr e.toLinearEquiv e.toLinearEquiv).injective
  have h1 := LinearMap.congr_fun e.map_comp_comul h
  have h2 := LinearMap.congr_fun (Coalgebra.IsCocomm.comm_comp_comul (R := K)
    (A := SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U))) (e h)
  have hcomm_map : ∀ z : U ⊗[K] U, (TensorProduct.congr e.toLinearEquiv e.toLinearEquiv)
      ((TensorProduct.comm K U U).toLinearMap z) =
    (TensorProduct.comm K _ _).toLinearMap
      ((TensorProduct.congr e.toLinearEquiv e.toLinearEquiv) z) := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rfl | add z₁ z₂ hz₁ hz₂ => simp only [map_add]; rw [hz₁, hz₂]
  simp only [LinearMap.comp_apply] at h1 h2 ⊢; rw [hcomm_map]
  change (TensorProduct.comm K _ _).toLinearMap
      ((TensorProduct.map e.toLinearMap e.toLinearMap) (CoalgebraStruct.comul (R := K) h)) =
    (TensorProduct.map e.toLinearMap e.toLinearMap) (CoalgebraStruct.comul (R := K) h)
  rw [h1]; exact h2

/-- A characteristic-zero unipotent algebraic group with abelian Lie algebra has commutative
$B$-points for every commutative $K$-algebra $B$. -/
theorem convMul_comm_of_isLieAbelian (U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (hab : IsLieAbelian (Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K)))
    (B : Type u) [CommRing B] [Algebra K B] (x y : WithConv (U →ₐ[K] B)) : x * y = y * x := by
  have : Coalgebra.IsCocomm K U := isCocomm_of_isLieAbelian U hU hab
  exact mul_comm x y

/-- A characteristic-zero unipotent algebraic group with abelian Lie algebra is isomorphic as an
algebraic group (bialgebra) to $\mathbb{G}_a^k$ with $k = \dim \mathfrak{u}^*$. -/
theorem exists_bialgEquiv_ga_of_isLieAbelian (U : CommHopfAlgCat.{u} K) [Algebra.FiniteType K U]
    (hU : TauCeti.geometricallyUnipotentPointsCommHopfAlgProperty K U)
    (hab : IsLieAbelian (Derivation K U (TauCeti.Bialgebra.CounitAlgebra K U K))) :
    Nonempty (U ≃ₐc[K]
      SymmetricAlgebra K (Fin (Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U)) → K)) := by
  have : FiniteDimensional K (TauCeti.Bialgebra.CotangentSpace K U) :=
    finiteDimensional_cotangentSpace_of_finiteType U
  let f := (Module.finBasis K (TauCeti.Bialgebra.CotangentSpace K U)).equivFun
  let eSym : SymmetricAlgebra K (TauCeti.Bialgebra.CotangentSpace K U) ≃ₐ[K]
      SymmetricAlgebra K (Fin (Module.finrank K (TauCeti.Bialgebra.CotangentSpace K U)) → K) :=
    AlgEquiv.ofAlgHom
      (SymmetricAlgebra.lift ((SymmetricAlgebra.ι K _).comp f.toLinearMap))
      (SymmetricAlgebra.lift ((SymmetricAlgebra.ι K _).comp f.symm.toLinearMap))
      (by apply SymmetricAlgebra.algHom_ext; ext x; simp)
      (by apply SymmetricAlgebra.algHom_ext; ext x; simp)
  exact ⟨(unipotentExpBialgEquivOfIsLieAbelian U hU hab).trans
    { toLinearEquiv := eSym.toLinearEquiv
      counit_comp := by
        have h : (Bialgebra.counitAlgHom K _).comp eSym.toAlgHom = Bialgebra.counitAlgHom K _ := by
          apply SymmetricAlgebra.algHom_ext; ext x
          change CoalgebraStruct.counit (R := K) (eSym (SymmetricAlgebra.ι K _ x)) =
            CoalgebraStruct.counit (R := K) (SymmetricAlgebra.ι K _ x)
          rw [show eSym (SymmetricAlgebra.ι K _ x) = SymmetricAlgebra.ι K _ (f x) by simp [eSym],
            SymmetricAlgebra.counit_ι, SymmetricAlgebra.counit_ι]
        ext z; exact AlgHom.congr_fun h z
      map_comp_comul := by
        have h : (Algebra.TensorProduct.map eSym.toAlgHom eSym.toAlgHom).comp
            (Bialgebra.comulAlgHom K _) = (Bialgebra.comulAlgHom K _).comp eSym.toAlgHom := by
          apply SymmetricAlgebra.algHom_ext; ext x
          simp [eSym, Bialgebra.comulAlgHom_apply, SymmetricAlgebra.comul_ι]
        ext z; exact AlgHom.congr_fun h z
      map_mul' := map_mul eSym }⟩

end AbelianLieCriterion

end Papers.arxiv_2510_16638

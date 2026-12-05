module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Petukhov, "Countable separation
   property for associative algebras", arXiv:2510.25455, https://arxiv.org/abs/2510.25455.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.RingTheory.Ideal.Primitive

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# Countable Separation Property, E-CSP, Stabilization, and Endomorphism Condition

This module formalizes the core definitions and introductory equivalences from Section 1 of
Alexey Petukhov, *Countable separation property for associative algebras* (`TStabArx.tex`,
lines 25–86), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Separating lists and CSP** (`Definition 1`): `IsSeparating`, `HasCSP`,
  `hasCSP_iff_exists_countable_ideals`, `hasCSP_of_countable`, and `hasCSP_of_divisionRing`.
* **Extension-stable CSP (E-CSP)** (`Definition 1`): `IsESeparating`, `HasECSP`,
  `IsESeparating.isSeparating`, `HasECSP.hasCSP`, universe-polymorphic lifting
  `IsESeparating.forall_universe`, and isomorphism transfer `IsESeparating.of_algEquiv` /
  `HasECSP.of_algEquiv`.
* **Polynomial ring CSP/E-CSP analysis** (`TStabArx.tex:70`): `polynomial_infinite_irreducible`,
  `polynomial_infinite_irreducible_monic`, `hasCSP_polynomial_iff_countable`,
  `not_hasCSP_polynomial_of_uncountable`, `not_hasECSP_polynomial`, and the counterexample
  `polynomial_rat_hasCSP_and_infinite_irreducibles` over `ℚ[X]`.
* **Stabilization and E-stabilization** (`Definition 2`): `IsStabilizing`, `Stabilizes`,
  `IsEStabilizing`, `EStabilizes`, eventual membership `IsStabilizing.eventually_mem` and
  `IsEStabilizing.eventually_mem`, sharp domain repairs `hasCSP_iff_stabilizes_of_isDomain` and
  `hasECSP_iff_eStabilizes_of_isDomain`, and the counterexample
  `complex_over_real_isDomain_hasCSP_not_eStabilizes` to the literal domain claim in the source.
* **Scalar endomorphism condition and primitivity**: `HasScalarEnd`,
  `hasScalarEnd_iff_surjective_algebraMap`, and equivalences with `TauCeti`'s canonical
  `(⊥ : Ideal A).IsPrimitive`.
-/

public section

namespace Papers.arxiv_2510_25455

open scoped Polynomial TensorProduct

universe u v w

private lemma exists_ne_zero_mem_of_ne_bot {R : Type*} [NonUnitalNonAssocRing R]
    {I : TwoSidedIdeal R} (hI : I ≠ ⊥) : ∃ x ∈ I, x ≠ 0 := by
  by_contra! h
  apply hI
  ext x
  simpa only [TwoSidedIdeal.mem_bot] using ⟨h x, fun hx ↦ hx ▸ I.zero_mem⟩

private lemma ne_bot_of_mem_ne_zero {R : Type*} [NonUnitalNonAssocRing R]
    {I : TwoSidedIdeal R} {x : R} (hxI : x ∈ I) (hx0 : x ≠ 0) : I ≠ ⊥ := by
  intro h
  rw [h, TwoSidedIdeal.mem_bot] at hxI
  exact hx0 hxI

/-! ### 1. Separating Sequences and the Countable Separation Property (CSP) -/

section CSP

/-- A sequence `a : ℕ → A` is *separating* for an associative ring `A` if every `a i` is nonzero
and every nonzero two-sided ideal of `A` contains some `a i`. -/
def IsSeparating (A : Type u) [Ring A] (a : ℕ → A) : Prop :=
  (∀ i, a i ≠ 0) ∧ ∀ I : TwoSidedIdeal A, I ≠ ⊥ → ∃ i, a i ∈ I

/-- Definitional expansion of `IsSeparating`. -/
theorem isSeparating_def {A : Type u} [Ring A] {a : ℕ → A} :
    IsSeparating A a ↔ (∀ i, a i ≠ 0) ∧ ∀ I : TwoSidedIdeal A, I ≠ ⊥ → ∃ i, a i ∈ I :=
  Iff.rfl

/-- Simp characterization of `IsSeparating`. -/
@[simp]
theorem isSeparating_iff {A : Type u} [Ring A] {a : ℕ → A} :
    IsSeparating A a ↔ (∀ i, a i ≠ 0) ∧ ∀ I : TwoSidedIdeal A, I ≠ ⊥ → ∃ i, a i ∈ I :=
  Iff.rfl

/-- An associative ring `A` satisfies the *countable separation property* (CSP) if it admits a
separating sequence `a : ℕ → A`. -/
def HasCSP (A : Type u) [Ring A] : Prop :=
  ∃ a : ℕ → A, IsSeparating A a

/-- Definitional expansion of `HasCSP`. -/
theorem hasCSP_def {A : Type u} [Ring A] :
    HasCSP A ↔ ∃ a : ℕ → A, IsSeparating A a :=
  Iff.rfl

/-- Simp characterization of `HasCSP`. -/
@[simp]
theorem hasCSP_iff {A : Type u} [Ring A] :
    HasCSP A ↔
      ∃ a : ℕ → A, (∀ i, a i ≠ 0) ∧ ∀ I : TwoSidedIdeal A, I ≠ ⊥ → ∃ i, a i ∈ I :=
  Iff.rfl

/-- `A` satisfies CSP if and only if there exists a sequence of nonzero two-sided ideals `J i`
such that every nonzero two-sided ideal `I` contains some `J i`. -/
theorem hasCSP_iff_exists_countable_ideals {A : Type u} [Ring A] :
    HasCSP A ↔
      ∃ J : ℕ → TwoSidedIdeal A,
        (∀ i, J i ≠ ⊥) ∧ ∀ I : TwoSidedIdeal A, I ≠ ⊥ → ∃ i, J i ≤ I := by
  rw [hasCSP_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha0, haI⟩
    refine ⟨fun i ↦ TwoSidedIdeal.span {a i}, fun i ↦ ?_, fun I hI ↦ ?_⟩
    · exact ne_bot_of_mem_ne_zero (TwoSidedIdeal.subset_span rfl) (ha0 i)
    · obtain ⟨i, hi⟩ := haI I hI
      exact ⟨i, TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr hi)⟩
  · rintro ⟨J, hJ0, hJI⟩
    have hmem : ∀ i, ∃ x ∈ J i, x ≠ 0 := fun i ↦ exists_ne_zero_mem_of_ne_bot (hJ0 i)
    choose a haJ ha0 using hmem
    refine ⟨a, ha0, fun I hI ↦ ?_⟩
    obtain ⟨i, hi⟩ := hJI I hI
    exact ⟨i, hi (haJ i)⟩

/-- Any nontrivial countable ring satisfies CSP. -/
theorem hasCSP_of_countable {A : Type u} [Ring A] [Nontrivial A] [Countable A] : HasCSP A := by
  have : Nonempty {x : A // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat {x : A // x ≠ 0}
  refine ⟨fun i ↦ (f i).1, fun i ↦ (f i).2, fun I hI ↦ ?_⟩
  obtain ⟨x, hxI, hx0⟩ := exists_ne_zero_mem_of_ne_bot hI
  obtain ⟨i, hi⟩ := hf ⟨x, hx0⟩
  exact ⟨i, by simpa [hi] using hxI⟩

/-- Any division ring satisfies CSP (witnessed by the constant sequence `1`). -/
theorem hasCSP_of_divisionRing {D : Type u} [DivisionRing D] : HasCSP D := by
  refine ⟨fun _ ↦ (1 : D), fun _ ↦ one_ne_zero, fun I hI ↦ ⟨0, ?_⟩⟩
  obtain ⟨x, hxI, hx0⟩ := exists_ne_zero_mem_of_ne_bot hI
  simpa [inv_mul_cancel₀ hx0] using I.mul_mem_left x⁻¹ x hxI

/-- Transfer `HasCSP` along a ring equivalence. -/
theorem HasCSP.of_ringEquiv {A : Type u} {B : Type w} [Ring A] [Ring B]
    (e : A ≃+* B) (hA : HasCSP A) : HasCSP B := by
  obtain ⟨a, ha0, haI⟩ := (hasCSP_def.mp hA)
  refine hasCSP_def.mpr ⟨fun i ↦ e (a i), fun i h ↦ ha0 i (e.injective (by simpa using h)), ?_⟩
  intro I hI
  obtain ⟨x, hxI, hx0⟩ := exists_ne_zero_mem_of_ne_bot hI
  let J : TwoSidedIdeal A := I.comap e.toRingHom
  have hxJ : e.symm x ∈ J := by simpa [J, TwoSidedIdeal.mem_comap] using hxI
  have hxsym : e.symm x ≠ 0 := fun h ↦ hx0 (by simpa using congrArg e h)
  have hJ : J ≠ ⊥ := ne_bot_of_mem_ne_zero hxJ hxsym
  obtain ⟨i, hi⟩ := haI J hJ
  exact ⟨i, by simpa [J, TwoSidedIdeal.mem_comap] using hi⟩

/-- `HasCSP` is invariant under ring equivalence. -/
theorem hasCSP_congr {A : Type u} {B : Type w} [Ring A] [Ring B] (e : A ≃+* B) :
    HasCSP A ↔ HasCSP B :=
  ⟨HasCSP.of_ringEquiv e, HasCSP.of_ringEquiv e.symm⟩

end CSP

/-! ### 2. Extension-Stable Countable Separation Property (E-CSP) -/

section ECSP

/-- A sequence `a : ℕ → A` is *E-separating* over `K` if every `a i` is nonzero and for every
field extension `Ktilde : Type v` of `K`, every nonzero two-sided ideal of `A ⊗[K] Ktilde`
contains some `a i ⊗ₜ 1`. -/
def IsESeparating (K : Type v) [Field K] (A : Type u) [Ring A] [Algebra K A]
    (a : ℕ → A) : Prop :=
  (∀ i, a i ≠ 0) ∧
    ∀ (Ktilde : Type v) [Field Ktilde] [Algebra K Ktilde]
      (I : TwoSidedIdeal (A ⊗[K] Ktilde)), I ≠ ⊥ → ∃ i, (a i) ⊗ₜ[K] (1 : Ktilde) ∈ I

/-- Definitional expansion of `IsESeparating`. -/
theorem isESeparating_def {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A]
    {a : ℕ → A} :
    IsESeparating K A a ↔
      (∀ i, a i ≠ 0) ∧
        ∀ (Ktilde : Type v) [Field Ktilde] [Algebra K Ktilde]
          (I : TwoSidedIdeal (A ⊗[K] Ktilde)), I ≠ ⊥ → ∃ i, (a i) ⊗ₜ[K] (1 : Ktilde) ∈ I :=
  Iff.rfl

/-- Simp characterization of `IsESeparating`. -/
@[simp]
theorem isESeparating_iff {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A]
    {a : ℕ → A} :
    IsESeparating K A a ↔
      (∀ i, a i ≠ 0) ∧
        ∀ (Ktilde : Type v) [Field Ktilde] [Algebra K Ktilde]
          (I : TwoSidedIdeal (A ⊗[K] Ktilde)), I ≠ ⊥ → ∃ i, (a i) ⊗ₜ[K] (1 : Ktilde) ∈ I :=
  Iff.rfl

/-- A `K`-algebra `A` satisfies *extension-stable CSP* (E-CSP) if it admits an E-separating
sequence `a : ℕ → A`. -/
def HasECSP (K : Type v) [Field K] (A : Type u) [Ring A] [Algebra K A] : Prop :=
  ∃ a : ℕ → A, IsESeparating K A a

/-- Definitional expansion of `HasECSP`. -/
theorem hasECSP_def {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A] :
    HasECSP K A ↔ ∃ a : ℕ → A, IsESeparating K A a :=
  Iff.rfl

/-- Simp characterization of `HasECSP`. -/
@[simp]
theorem hasECSP_iff {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A] :
    HasECSP K A ↔
      ∃ a : ℕ → A, (∀ i, a i ≠ 0) ∧
        ∀ (Ktilde : Type v) [Field Ktilde] [Algebra K Ktilde]
          (I : TwoSidedIdeal (A ⊗[K] Ktilde)), I ≠ ⊥ → ∃ i, (a i) ⊗ₜ[K] (1 : Ktilde) ∈ I :=
  Iff.rfl

/-- Every E-separating sequence is separating. -/
theorem IsESeparating.isSeparating {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A]
    {a : ℕ → A} (ha : IsESeparating K A a) : IsSeparating A a := by
  refine ⟨ha.1, fun I hI ↦ ?_⟩
  obtain ⟨x, hxI, hx0⟩ := exists_ne_zero_mem_of_ne_bot hI
  let e : A ⊗[K] K ≃ₐ[K] A := Algebra.TensorProduct.rid K K A
  let J : TwoSidedIdeal (A ⊗[K] K) := I.comap e.toRingHom
  have hxJ : e.symm x ∈ J := by simpa [J, TwoSidedIdeal.mem_comap] using hxI
  have hxsym : e.symm x ≠ 0 := fun h ↦ hx0 (by simpa using congrArg e h)
  have hJ : J ≠ ⊥ := ne_bot_of_mem_ne_zero hxJ hxsym
  obtain ⟨i, hi⟩ := ha.2 K J hJ
  refine ⟨i, ?_⟩
  simpa [J, TwoSidedIdeal.mem_comap, e] using hi

/-- E-CSP implies CSP. -/
theorem HasECSP.hasCSP {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A]
    (h : HasECSP K A) : HasCSP A :=
  let ⟨a, ha⟩ := hasECSP_def.mp h
  hasCSP_def.mpr ⟨a, ha.isSeparating⟩

/-- **Universe-polymorphic lifting for E-separating sequences**: checking field extensions in
the universe `v` of `K` implies separation for every field extension `Ktilde : Type w` in any
universe `w`. -/
theorem IsESeparating.forall_universe {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A]
    {a : ℕ → A} (ha : IsESeparating K A a) (Ktilde : Type w) [Field Ktilde] [Algebra K Ktilde]
    (I : TwoSidedIdeal (A ⊗[K] Ktilde)) (hI : I ≠ ⊥) :
    ∃ i, (a i) ⊗ₜ[K] (1 : Ktilde) ∈ I := by
  obtain ⟨z, hzI, hz0⟩ := exists_ne_zero_mem_of_ne_bot hI
  obtain ⟨m, b, c, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  let ev : MvPolynomial (Fin m) K →ₐ[K] Ktilde := MvPolynomial.aeval c
  let P : Ideal (MvPolynomial (Fin m) K) := RingHom.ker ev
  have : P.IsPrime := RingHom.ker_isPrime ev
  let R₀ := MvPolynomial (Fin m) K ⧸ P
  let F := FractionRing R₀
  let φ₀ : R₀ →ₐ[K] Ktilde := Ideal.kerLiftAlg ev
  have hφ₀ : Function.Injective φ₀ := Ideal.kerLiftAlg_injective ev
  let φ : F →ₐ[K] Ktilde := IsFractionRing.liftAlgHom hφ₀
  have hφ_inj : Function.Injective φ := φ.toRingHom.injective
  let lφ : A ⊗[K] F →ₐ[K] A ⊗[K] Ktilde := Algebra.TensorProduct.lTensor A φ
  have hlφ_inj : Function.Injective lφ := by
    let : Module.Free K A := Module.Free.of_divisionRing K A
    let : Module.Flat K A := Module.Flat.of_free
    have hlin : (lφ : A ⊗[K] F → A ⊗[K] Ktilde) = (φ.toLinearMap.lTensor A : _ → _) := by
      ext x
      rfl
    change Function.Injective (lφ : A ⊗[K] F → A ⊗[K] Ktilde)
    rw [hlin]
    exact Module.Flat.lTensor_preserves_injective_linearMap φ.toLinearMap hφ_inj
  let x : Fin m → F := fun j ↦ algebraMap R₀ F (Ideal.Quotient.mk P (MvPolynomial.X j))
  let w : A ⊗[K] F := ∑ j : Fin m, b j ⊗ₜ[K] x j
  have hlw : lφ w = ∑ j : Fin m, b j ⊗ₜ[K] c j := by
    simp only [w, map_sum, lφ, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hxj : φ (x j) = c j := by
      change IsFractionRing.lift hφ₀ (algebraMap R₀ F (Ideal.Quotient.mk P (MvPolynomial.X j))) =
        c j
      rw [IsFractionRing.lift_algebraMap]
      change Ideal.kerLiftAlg ev (Ideal.Quotient.mk (RingHom.ker ev) (MvPolynomial.X j)) = c j
      rw [Ideal.kerLiftAlg_mk]
      simp [ev]
    rw [hxj]
  let J : TwoSidedIdeal (A ⊗[K] F) := I.comap lφ.toRingHom
  have hwJ : w ∈ J := by
    rw [TwoSidedIdeal.mem_comap]
    change lφ w ∈ I
    rwa [hlw]
  have hw0 : w ≠ 0 := by
    intro h0
    apply hz0
    rw [← hlw, h0, map_zero]
  have hJ : J ≠ ⊥ := ne_bot_of_mem_ne_zero hwJ hw0
  obtain ⟨i, hi⟩ := ha.2 F J hJ
  refine ⟨i, ?_⟩
  rw [TwoSidedIdeal.mem_comap] at hi
  simpa [lφ] using hi

/-- Transfer an E-separating sequence along a `K`-algebra equivalence. -/
theorem IsESeparating.of_algEquiv {K : Type v} [Field K] {A : Type u} {B : Type w}
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (e : A ≃ₐ[K] B) {a : ℕ → A} (ha : IsESeparating K A a) :
    IsESeparating K B (fun i ↦ e (a i)) := by
  refine ⟨fun i h ↦ ha.1 i (e.injective (by simpa using h)), fun Ktilde _ _ I hI ↦ ?_⟩
  obtain ⟨x, hxI, hx0⟩ := exists_ne_zero_mem_of_ne_bot hI
  let φ : A ⊗[K] Ktilde ≃ₐ[K] B ⊗[K] Ktilde := Algebra.TensorProduct.congr e (.refl)
  let J : TwoSidedIdeal (A ⊗[K] Ktilde) := I.comap φ.toRingHom
  have hxJ : φ.symm x ∈ J := by simpa [J, TwoSidedIdeal.mem_comap] using hxI
  have hxsym : φ.symm x ≠ 0 := fun h ↦ hx0 (by simpa using congrArg φ h)
  have hJ : J ≠ ⊥ := ne_bot_of_mem_ne_zero hxJ hxsym
  obtain ⟨i, hi⟩ := ha.2 Ktilde J hJ
  refine ⟨i, ?_⟩
  rw [TwoSidedIdeal.mem_comap] at hi
  simpa [φ] using hi

/-- Transfer `HasECSP` along a `K`-algebra equivalence. -/
theorem HasECSP.of_algEquiv {K : Type v} [Field K] {A : Type u} {B : Type w}
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (e : A ≃ₐ[K] B) (hA : HasECSP K A) : HasECSP K B :=
  let ⟨a, ha⟩ := hasECSP_def.mp hA
  hasECSP_def.mpr ⟨fun i ↦ e (a i), ha.of_algEquiv e⟩

/-- `HasECSP` is invariant under `K`-algebra equivalence. -/
theorem hasECSP_congr {K : Type v} [Field K] {A : Type u} {B : Type w}
    [Ring A] [Algebra K A] [Ring B] [Algebra K B] (e : A ≃ₐ[K] B) :
    HasECSP K A ↔ HasECSP K B :=
  ⟨HasECSP.of_algEquiv e, HasECSP.of_algEquiv e.symm⟩

end ECSP

/-! ### 3. Stabilization, E-Stabilization, Repairs, and the `ℂ` over `ℝ` Counterexample -/

section Stabilization

/-- A sequence `a : ℕ → A` is *stabilizing* if it is separating and `a (i + 1)` lies in the
two-sided ideal generated by `a i` for every `i`. -/
def IsStabilizing (A : Type u) [Ring A] (a : ℕ → A) : Prop :=
  IsSeparating A a ∧ ∀ i, a (i + 1) ∈ TwoSidedIdeal.span {a i}

/-- Definitional expansion of `IsStabilizing`. -/
theorem isStabilizing_def {A : Type u} [Ring A] {a : ℕ → A} :
    IsStabilizing A a ↔ IsSeparating A a ∧ ∀ i, a (i + 1) ∈ TwoSidedIdeal.span {a i} :=
  Iff.rfl

/-- Simp characterization of `IsStabilizing`. -/
@[simp]
theorem isStabilizing_iff {A : Type u} [Ring A] {a : ℕ → A} :
    IsStabilizing A a ↔
      ((∀ i, a i ≠ 0) ∧ ∀ I : TwoSidedIdeal A, I ≠ ⊥ → ∃ i, a i ∈ I) ∧
        ∀ i, a (i + 1) ∈ TwoSidedIdeal.span {a i} :=
  Iff.rfl

/-- A ring `A` *stabilizes* if it admits a stabilizing sequence `a : ℕ → A`. -/
def Stabilizes (A : Type u) [Ring A] : Prop :=
  ∃ a : ℕ → A, IsStabilizing A a

/-- Definitional expansion of `Stabilizes`. -/
theorem stabilizes_def {A : Type u} [Ring A] :
    Stabilizes A ↔ ∃ a : ℕ → A, IsStabilizing A a :=
  Iff.rfl

/-- Simp characterization of `Stabilizes`. -/
@[simp]
theorem stabilizes_iff {A : Type u} [Ring A] :
    Stabilizes A ↔
      ∃ a : ℕ → A, ((∀ i, a i ≠ 0) ∧ ∀ I : TwoSidedIdeal A, I ≠ ⊥ → ∃ i, a i ∈ I) ∧
        ∀ i, a (i + 1) ∈ TwoSidedIdeal.span {a i} :=
  Iff.rfl

/-- A sequence `a : ℕ → A` is *E-stabilizing* over `K` if it is E-separating and
`a (i + 1) ∈ TwoSidedIdeal.span {a i}` for every `i`. -/
def IsEStabilizing (K : Type v) [Field K] (A : Type u) [Ring A] [Algebra K A]
    (a : ℕ → A) : Prop :=
  IsESeparating K A a ∧ ∀ i, a (i + 1) ∈ TwoSidedIdeal.span {a i}

/-- Definitional expansion of `IsEStabilizing`. -/
theorem isEStabilizing_def {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A]
    {a : ℕ → A} :
    IsEStabilizing K A a ↔
      IsESeparating K A a ∧ ∀ i, a (i + 1) ∈ TwoSidedIdeal.span {a i} :=
  Iff.rfl

/-- Simp characterization of `IsEStabilizing`. -/
@[simp]
theorem isEStabilizing_iff {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A]
    {a : ℕ → A} :
    IsEStabilizing K A a ↔
      ((∀ i, a i ≠ 0) ∧
        ∀ (Ktilde : Type v) [Field Ktilde] [Algebra K Ktilde]
          (I : TwoSidedIdeal (A ⊗[K] Ktilde)), I ≠ ⊥ → ∃ i, (a i) ⊗ₜ[K] (1 : Ktilde) ∈ I) ∧
        ∀ i, a (i + 1) ∈ TwoSidedIdeal.span {a i} :=
  Iff.rfl

/-- A `K`-algebra `A` *E-stabilizes* if it admits an E-stabilizing sequence `a : ℕ → A`. -/
def EStabilizes (K : Type v) [Field K] (A : Type u) [Ring A] [Algebra K A] : Prop :=
  ∃ a : ℕ → A, IsEStabilizing K A a

/-- Definitional expansion of `EStabilizes`. -/
theorem eStabilizes_def {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A] :
    EStabilizes K A ↔ ∃ a : ℕ → A, IsEStabilizing K A a :=
  Iff.rfl

/-- Simp characterization of `EStabilizes`. -/
@[simp]
theorem eStabilizes_iff {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A] :
    EStabilizes K A ↔
      ∃ a : ℕ → A,
        ((∀ i, a i ≠ 0) ∧
          ∀ (Ktilde : Type v) [Field Ktilde] [Algebra K Ktilde]
            (I : TwoSidedIdeal (A ⊗[K] Ktilde)), I ≠ ⊥ → ∃ i, (a i) ⊗ₜ[K] (1 : Ktilde) ∈ I) ∧
          ∀ i, a (i + 1) ∈ TwoSidedIdeal.span {a i} :=
  Iff.rfl

/-- Every stabilizing sequence is separating. -/
theorem IsStabilizing.isSeparating {A : Type u} [Ring A] {a : ℕ → A}
    (ha : IsStabilizing A a) : IsSeparating A a :=
  ha.1

/-- Every stabilizing algebra satisfies CSP. -/
theorem Stabilizes.hasCSP {A : Type u} [Ring A] (h : Stabilizes A) : HasCSP A :=
  let ⟨a, ha⟩ := stabilizes_def.mp h
  hasCSP_def.mpr ⟨a, ha.isSeparating⟩

/-- Every E-stabilizing sequence is E-separating. -/
theorem IsEStabilizing.isESeparating {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A]
    {a : ℕ → A} (ha : IsEStabilizing K A a) : IsESeparating K A a :=
  ha.1

/-- Every E-stabilizing sequence is stabilizing. -/
theorem IsEStabilizing.isStabilizing {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A]
    {a : ℕ → A} (ha : IsEStabilizing K A a) : IsStabilizing A a :=
  isStabilizing_def.mpr ⟨ha.1.isSeparating, ha.2⟩

/-- Every E-stabilizing algebra satisfies E-CSP. -/
theorem EStabilizes.hasECSP {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A]
    (h : EStabilizes K A) : HasECSP K A :=
  let ⟨a, ha⟩ := eStabilizes_def.mp h
  hasECSP_def.mpr ⟨a, ha.isESeparating⟩

/-- Every E-stabilizing algebra stabilizes. -/
theorem EStabilizes.stabilizes {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A]
    (h : EStabilizes K A) : Stabilizes A :=
  let ⟨a, ha⟩ := eStabilizes_def.mp h
  stabilizes_def.mpr ⟨a, ha.isStabilizing⟩

/-- If `a` stabilizes `A`, then every nonzero two-sided ideal `I` of `A` contains `a i` for all
sufficiently large `i`. -/
theorem IsStabilizing.eventually_mem {A : Type u} [Ring A] {a : ℕ → A}
    (ha : IsStabilizing A a) (I : TwoSidedIdeal A) (hI : I ≠ ⊥) :
    ∃ N, ∀ i ≥ N, a i ∈ I := by
  obtain ⟨N, hN⟩ := ha.1.2 I hI
  refine ⟨N, fun i hi ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction k with
  | zero => simpa using hN
  | succ k ih =>
    have hk : TwoSidedIdeal.span {a (N + k)} ≤ I :=
      TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr (ih (Nat.le_add_right N k)))
    simpa [Nat.add_assoc] using hk (ha.2 (N + k))

/-- If `a` E-stabilizes `A` over `K`, then for every field extension `Ktilde : Type w` and every
nonzero two-sided ideal `I` of `A ⊗[K] Ktilde`, `I` contains `(a i) ⊗ₜ 1` for all sufficiently
large `i`. -/
theorem IsEStabilizing.eventually_mem {K : Type v} [Field K] {A : Type u} [Ring A] [Algebra K A]
    {a : ℕ → A} (ha : IsEStabilizing K A a) (Ktilde : Type w) [Field Ktilde] [Algebra K Ktilde]
    (I : TwoSidedIdeal (A ⊗[K] Ktilde)) (hI : I ≠ ⊥) :
    ∃ N, ∀ i ≥ N, (a i) ⊗ₜ[K] (1 : Ktilde) ∈ I := by
  obtain ⟨N, hN⟩ := ha.1.forall_universe Ktilde I hI
  let J : TwoSidedIdeal A := I.comap Algebra.TensorProduct.includeLeftRingHom
  have hJN : a N ∈ J := by simpa [J, TwoSidedIdeal.mem_comap] using hN
  refine ⟨N, fun i hi ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hmem : a (N + k) ∈ J := by
    induction k with
    | zero => simpa using hJN
    | succ k ih =>
      have hk : TwoSidedIdeal.span {a (N + k)} ≤ J :=
        TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr (ih (Nat.le_add_right N k)))
      simpa [Nat.add_assoc] using hk (ha.2 (N + k))
  simpa [J, TwoSidedIdeal.mem_comap] using hmem

private def cumProd {A : Type u} [Mul A] (b : ℕ → A) : ℕ → A
  | 0 => b 0
  | n + 1 => cumProd b n * b (n + 1)

private lemma cumProd_ne_zero {A : Type u} [Ring A] [IsDomain A] {b : ℕ → A}
    (hb : ∀ i, b i ≠ 0) : ∀ n, cumProd b n ≠ 0
  | 0 => hb 0
  | n + 1 => mul_ne_zero (cumProd_ne_zero hb n) (hb (n + 1))

private lemma cumProd_succ_mem_span {A : Type u} [Ring A] (b : ℕ → A) (n : ℕ) :
    cumProd b (n + 1) ∈ TwoSidedIdeal.span {cumProd b n} :=
  TwoSidedIdeal.mul_mem_right _ _ _
    (TwoSidedIdeal.subset_span (Set.mem_singleton (cumProd b n)))

/-- Sharp repair of line 80 for CSP: a domain `A` satisfies CSP if and only if `A`
stabilizes. -/
theorem hasCSP_iff_stabilizes_of_isDomain {A : Type u} [Ring A] [IsDomain A] :
    HasCSP A ↔ Stabilizes A := by
  refine ⟨fun h ↦ ?_, Stabilizes.hasCSP⟩
  obtain ⟨b, hb0, hbI⟩ := (hasCSP_def.mp h)
  refine stabilizes_def.mpr ⟨cumProd b, ⟨cumProd_ne_zero hb0, fun I hI ↦ ?_⟩,
    cumProd_succ_mem_span b⟩
  obtain ⟨i, hi⟩ := hbI I hI
  refine ⟨i, ?_⟩
  cases i with
  | zero => exact hi
  | succ k => exact I.mul_mem_left (cumProd b k) (b (k + 1)) hi

/-- Sharp repair of line 81 for E-CSP: a domain `K`-algebra `A` satisfies E-CSP if and only if
`A` E-stabilizes. -/
theorem hasECSP_iff_eStabilizes_of_isDomain {K : Type v} [Field K] {A : Type u}
    [Ring A] [Algebra K A] [IsDomain A] :
    HasECSP K A ↔ EStabilizes K A := by
  refine ⟨fun h ↦ ?_, EStabilizes.hasECSP⟩
  obtain ⟨b, hb0, hbI⟩ := (hasECSP_def.mp h)
  refine eStabilizes_def.mpr ⟨cumProd b, ⟨cumProd_ne_zero hb0, fun Ktilde _ _ I hI ↦ ?_⟩,
    cumProd_succ_mem_span b⟩
  obtain ⟨i, hi⟩ := hbI Ktilde I hI
  refine ⟨i, ?_⟩
  cases i with
  | zero => exact hi
  | succ k =>
    have hmul : (cumProd b (k + 1)) ⊗ₜ[K] (1 : Ktilde) =
        ((cumProd b k) ⊗ₜ[K] (1 : Ktilde)) * ((b (k + 1)) ⊗ₜ[K] (1 : Ktilde)) := by
      simp [cumProd, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hmul]
    exact I.mul_mem_left _ _ hi

/-- Counterexample to the literal statement at line 80 ("if `A` is a domain then `A` is CSP iff
`A` E-stabilizes"): `ℂ` is a domain (indeed a field) and satisfies CSP, yet over `ℝ` it does not
satisfy E-CSP and hence does not E-stabilize. -/
theorem complex_over_real_isDomain_hasCSP_not_eStabilizes :
    IsDomain ℂ ∧ HasCSP ℂ ∧ ¬ HasECSP ℝ ℂ ∧ ¬ EStabilizes ℝ ℂ := by
  have hDomain : IsDomain ℂ := inferInstance
  have hCSP : HasCSP ℂ := hasCSP_of_divisionRing
  have hNotECSP : ¬ HasECSP ℝ ℂ := by
    intro hECSP
    obtain ⟨a, ha0, haI⟩ := (hasECSP_def.mp hECSP)
    let φ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lmul' ℝ
    let I : TwoSidedIdeal (ℂ ⊗[ℝ] ℂ) := TwoSidedIdeal.ker φ.toRingHom
    let z : ℂ ⊗[ℝ] ℂ := Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I
    have hzI : z ∈ I := by
      rw [TwoSidedIdeal.mem_ker]
      change φ z = 0
      simp [z, φ]
    let ψ : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ :=
      Algebra.TensorProduct.lift (AlgHom.id ℝ ℂ) (Complex.conjAe : ℂ →ₐ[ℝ] ℂ)
        (fun _ _ ↦ Commute.all _ _)
    have hz0 : z ≠ 0 := by
      intro hz
      have hψz : ψ z = 0 := by rw [hz, map_zero]
      have hval : ψ z = 2 * Complex.I := by
        have h1 : (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) 1 = 1 := map_one _
        have hI : (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) Complex.I = -Complex.I := Complex.conj_I
        simp only [z, ψ, map_sub, Algebra.TensorProduct.lift_tmul, AlgHom.coe_id, id_eq, h1, hI,
          mul_one, one_mul, sub_neg_eq_add, two_mul]
      rw [hval] at hψz
      exact mul_ne_zero two_ne_zero Complex.I_ne_zero hψz
    have hI : I ≠ ⊥ := ne_bot_of_mem_ne_zero hzI hz0
    obtain ⟨i, hi⟩ := haI ℂ I hI
    rw [TwoSidedIdeal.mem_ker] at hi
    change φ ((a i) ⊗ₜ[ℝ] (1 : ℂ)) = 0 at hi
    simp only [φ, Algebra.TensorProduct.lmul'_apply_tmul, mul_one] at hi
    exact ha0 i hi
  exact ⟨hDomain, hCSP, hNotECSP, fun hEStab ↦ hNotECSP hEStab.hasECSP⟩

end Stabilization

/-! ### 4. Scalar Endomorphism Condition and Primitivity -/

section EndomorphismAndPrimitivity

/-- An `A`-module `M` satisfies `HasScalarEnd K A M` if every `A`-linear endomorphism of `M`
acts by scalar multiplication by an element of `K` via `algebraMap K A`. This corresponds to
`Hom_A(M, M) = K` without requiring a pre-existing `[Module K M]` instance. -/
def HasScalarEnd (K : Type v) (A : Type u) (M : Type w) [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module A M] : Prop :=
  ∀ f : Module.End A M, ∃ c : K, ∀ m : M, f m = algebraMap K A c • m

/-- Definitional expansion of `HasScalarEnd`. -/
theorem hasScalarEnd_def {K : Type v} {A : Type u} {M : Type w} [Field K] [Ring A]
    [Algebra K A] [AddCommGroup M] [Module A M] :
    HasScalarEnd K A M ↔ ∀ f : Module.End A M, ∃ c : K, ∀ m : M, f m = algebraMap K A c • m :=
  Iff.rfl

/-- Simp characterization of `HasScalarEnd`. -/
@[simp]
theorem hasScalarEnd_iff {K : Type v} {A : Type u} {M : Type w} [Field K] [Ring A]
    [Algebra K A] [AddCommGroup M] [Module A M] :
    HasScalarEnd K A M ↔ ∀ f : Module.End A M, ∃ c : K, ∀ m : M, f m = algebraMap K A c • m :=
  Iff.rfl

/-- When `M` carries a compatible `[Module K M]` structure (`IsScalarTower K A M`),
`HasScalarEnd K A M` is equivalent to surjectivity of `algebraMap K (Module.End A M)`. -/
theorem hasScalarEnd_iff_surjective_algebraMap (K : Type v) (A : Type u) (M : Type w)
    [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module A M] [Module K M]
    [IsScalarTower K A M] :
    HasScalarEnd K A M ↔ Function.Surjective (algebraMap K (Module.End A M)) := by
  rw [hasScalarEnd_iff]
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h f
    refine ⟨c, LinearMap.ext fun m ↦ ?_⟩
    rw [Module.algebraMap_end_apply, ← IsScalarTower.algebraMap_smul A c m, hc m]
  · obtain ⟨c, rfl⟩ := h f
    exact ⟨c, fun m ↦ by rw [Module.algebraMap_end_apply, IsScalarTower.algebraMap_smul]⟩

/-- Any simple `A`-module in any universe `w` with trivial annihilator witnesses that `A` is
primitive in `TauCeti`'s canonical sense (`(⊥ : Ideal A).IsPrimitive`). -/
theorem isPrimitive_bot_of_simple_module {A : Type u} [Ring A] (M : Type w) [AddCommGroup M]
    [Module A M] [IsSimpleModule A M] (hAnn : Module.annihilator A M = ⊥) :
    (⊥ : Ideal A).IsPrimitive := by
  simpa [hAnn] using Ideal.isPrimitive_annihilator (R := A) M

/-- A ring `A` is primitive in `TauCeti`'s canonical sense (`(⊥ : Ideal A).IsPrimitive`) if
and only if `A` admits a simple module `M : Type u` with trivial annihilator. -/
theorem isPrimitive_bot_iff_exists_simple_module (A : Type u) [Ring A] :
    (⊥ : Ideal A).IsPrimitive ↔
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module A M),
        IsSimpleModule A M ∧ Module.annihilator A M = ⊥ :=
  ⟨Ideal.IsPrimitive.exists_annihilator,
    fun ⟨M, _, _, _, hAnn⟩ ↦ isPrimitive_bot_of_simple_module M hAnn⟩

end EndomorphismAndPrimitivity

/-! ### 5. Polynomial Ring CSP/E-CSP and `TStabArx.tex:70` Counterexample -/

section PolynomialCSP

/-- Over every field `K`, there are infinitely many monic irreducible polynomials in `K[X]`. -/
theorem polynomial_infinite_irreducible_monic (K : Type u) [Field K] :
    {p : K[X] | Irreducible p ∧ p.Monic}.Infinite := by
  classical
  intro hfin
  let s : Finset K[X] := hfin.toFinset
  let Q : K[X] := ∏ q ∈ s, q
  have hQMonic : Q.Monic :=
    Polynomial.monic_prod_of_monic s id fun q hq ↦ (hfin.mem_toFinset.mp hq).2
  have hQ0 : Q ≠ 0 := hQMonic.ne_zero
  let P : K[X] := Polynomial.X * Q + 1
  have hXdeg : 0 < (Polynomial.X * Q).natDegree := by
    rw [Polynomial.natDegree_X_mul hQ0]
    exact Nat.succ_pos _
  have hPdeg : P.natDegree = (Polynomial.X * Q).natDegree := by
    refine Polynomial.natDegree_add_eq_left_of_natDegree_lt ?_
    simpa only [Polynomial.natDegree_one] using hXdeg
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hPdeg
    omega
  have hPnu : ¬ IsUnit P := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hPdeg] at h0
    omega
  obtain ⟨r, hr, hrP⟩ := WfDvdMonoid.exists_irreducible_factor hPnu hP0
  have hrlc : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr.ne_zero
  let u₀ : K[X]ˣ :=
    ⟨Polynomial.C r.leadingCoeff⁻¹, Polynomial.C r.leadingCoeff,
      by rw [← map_mul, inv_mul_cancel₀ hrlc, map_one],
      by rw [← map_mul, mul_inv_cancel₀ hrlc, map_one]⟩
  let q₀ : K[X] := ↑u₀ * r
  have hq₀_irr : Irreducible q₀ := (Associated.irreducible ⟨u₀, mul_comm r ↑u₀⟩ hr)
  have hq₀_monic : q₀.Monic := by
    change (Polynomial.C r.leadingCoeff⁻¹ * r).Monic
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ hrlc
  have hq₀_mem : q₀ ∈ s := hfin.mem_toFinset.mpr ⟨hq₀_irr, hq₀_monic⟩
  have hq₀_dvd_XQ : q₀ ∣ Polynomial.X * Q :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hq₀_mem) Polynomial.X
  have hq₀_dvd_r : q₀ ∣ r :=
    ⟨↑u₀⁻¹, by simp only [q₀]; rw [mul_right_comm, Units.mul_inv, one_mul]⟩
  have hq₀_dvd_P : q₀ ∣ P := dvd_trans hq₀_dvd_r hrP
  have hq₀_dvd_one : q₀ ∣ (1 : K[X]) := by
    have hsub := dvd_sub hq₀_dvd_P hq₀_dvd_XQ
    dsimp only [P] at hsub
    rwa [add_sub_cancel_left] at hsub
  exact hq₀_irr.not_isUnit (isUnit_of_dvd_one hq₀_dvd_one)

/-- Over every field `K`, there are infinitely many irreducible polynomials in `K[X]`. -/
theorem polynomial_infinite_irreducible (K : Type u) [Field K] :
    {p : K[X] | Irreducible p}.Infinite :=
  Set.Infinite.mono (s := {p : K[X] | Irreducible p ∧ p.Monic}) (fun _ h ↦ h.1)
    (polynomial_infinite_irreducible_monic K)

/-- Over any uncountable field `K`, `K[X]` fails CSP (witnessed by evaluation kernels avoiding
the countably many roots of any sequence). -/
theorem not_hasCSP_polynomial_of_uncountable (K : Type u) [Field K] [Uncountable K] :
    ¬ HasCSP K[X] := by
  classical
  intro hCSP
  obtain ⟨a, ha0, haI⟩ := hasCSP_iff.mp hCSP
  let S : Set K := ⋃ i : ℕ, ((a i).roots.toFinset : Set K)
  have hS : S.Countable := Set.countable_iUnion fun i ↦ Finset.countable_toSet _
  obtain ⟨c, hc⟩ : ∃ c : K, c ∉ S := by
    by_contra! hAll
    have huniv : (Set.univ : Set K).Countable := hS.mono fun x _ ↦ hAll x
    exact not_countable (Set.countable_univ_iff.mp huniv)
  let I : TwoSidedIdeal K[X] := TwoSidedIdeal.ker (Polynomial.evalRingHom c)
  have hzI : Polynomial.X - Polynomial.C c ∈ I := by
    rw [TwoSidedIdeal.mem_ker]
    simp
  have hI : I ≠ ⊥ := ne_bot_of_mem_ne_zero hzI (Polynomial.X_sub_C_ne_zero c)
  obtain ⟨i, hi⟩ := haI I hI
  rw [TwoSidedIdeal.mem_ker] at hi
  have hroot : c ∈ (a i).roots := (Polynomial.mem_roots (ha0 i)).mpr hi
  exact hc (Set.mem_iUnion.mpr ⟨i, Multiset.mem_toFinset.mpr hroot⟩)

/-- **Sharp CSP criterion for `K[X]`**: over a field `K`, `K[X]` satisfies CSP if and only if
`K` is countable. -/
theorem hasCSP_polynomial_iff_countable (K : Type u) [Field K] :
    HasCSP K[X] ↔ Countable K := by
  refine ⟨fun hCSP ↦ ?_, fun hCnt ↦ ?_⟩
  · by_contra hnc
    have : Uncountable K := not_countable_iff.mp hnc
    exact not_hasCSP_polynomial_of_uncountable K hCSP
  · have : Countable (ℕ →₀ K) := inferInstance
    have : Countable K[X] :=
      Function.Injective.countable (Polynomial.basisMonomials K).repr.injective
    exact hasCSP_of_countable

/-- For every field `K`, `K[X]` fails E-CSP over `K` (extending to `RatFunc K`). -/
theorem not_hasECSP_polynomial (K : Type v) [Field K] : ¬ HasECSP K K[X] := by
  intro hECSP
  obtain ⟨a, ha0, haI⟩ := hasECSP_iff.mp hECSP
  let Ktilde := RatFunc K
  let φ : K[X] ⊗[K] Ktilde →ₐ[K] Ktilde :=
    Algebra.TensorProduct.lift (Polynomial.aeval (RatFunc.X : Ktilde))
      (AlgHom.id K Ktilde) (fun _ _ ↦ Commute.all _ _)
  let I : TwoSidedIdeal (K[X] ⊗[K] Ktilde) := TwoSidedIdeal.ker φ.toRingHom
  let z : K[X] ⊗[K] Ktilde :=
    Polynomial.X ⊗ₜ[K] (1 : Ktilde) - (1 : K[X]) ⊗ₜ[K] RatFunc.X
  have hzI : z ∈ I := by
    rw [TwoSidedIdeal.mem_ker]
    change φ z = 0
    simp [φ, z]
  let ψ : K[X] ⊗[K] Ktilde →ₐ[K] Ktilde :=
    Algebra.TensorProduct.lift (Polynomial.aeval (0 : Ktilde))
      (AlgHom.id K Ktilde) (fun _ _ ↦ Commute.all _ _)
  have hz0 : z ≠ 0 := by
    intro hz
    have hψz : ψ z = 0 := by rw [hz, map_zero]
    have hval : ψ z = -RatFunc.X := by
      simp [ψ, z]
    rw [hval, neg_eq_zero] at hψz
    exact RatFunc.X_ne_zero hψz
  obtain ⟨i, hi⟩ := haI Ktilde I (ne_bot_of_mem_ne_zero hzI hz0)
  rw [TwoSidedIdeal.mem_ker] at hi
  change φ ((a i) ⊗ₜ[K] (1 : Ktilde)) = 0 at hi
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one] at hi
  exact RatFunc.transcendental_X (K := K) ⟨a i, ha0 i, hi⟩

/-- Counterexample to `TStabArx.tex:70`: `ℚ[X]` satisfies CSP and stabilizes (even though `ℚ[X]`
does not satisfy E-CSP over `ℚ`), while still admitting infinitely many irreducible and monic
irreducible polynomials. -/
theorem polynomial_rat_hasCSP_and_infinite_irreducibles :
    HasCSP ℚ[X] ∧ Stabilizes ℚ[X] ∧ ¬ HasECSP ℚ ℚ[X] ∧
      {p : ℚ[X] | Irreducible p}.Infinite ∧
      {p : ℚ[X] | Irreducible p ∧ p.Monic}.Infinite :=
  let hCSP : HasCSP ℚ[X] := (hasCSP_polynomial_iff_countable ℚ).mpr inferInstance
  ⟨hCSP, hasCSP_iff_stabilizes_of_isDomain.mp hCSP, not_hasECSP_polynomial ℚ,
    polynomial_infinite_irreducible ℚ, polynomial_infinite_irreducible_monic ℚ⟩

end PolynomialCSP

end Papers.arxiv_2510_25455

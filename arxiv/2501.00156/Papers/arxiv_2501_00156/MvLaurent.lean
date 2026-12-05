module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Daisey, Yue Ren, Yuvraj Singh,
   "Embedding polynomial systems into vertically parametrised families: A case study on
   ODEbase", arXiv:2501.00156 (v1), https://arxiv.org/abs/2501.00156. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Multivariate Laurent Polynomial Rings

Multivariate Laurent polynomial rings `R[x₁±, ..., xₙ±]` built on Mathlib's `AddMonoidAlgebra`,
together with unit-point evaluation, the localization isomorphism away from `∏ i, X i`, finite
type, Noetherianity, integral-domain structure, and Krull dimension `n` over a field.

## Main declarations

- `Papers.«arxiv-2501.00156».MvLaurent`: multivariate Laurent polynomial ring
  `AddMonoidAlgebra R (Fin n → ℤ)`.
- `Papers.«arxiv-2501.00156».MvLaurent.monomial`, `X`, `XInv`, `eval`: Laurent monomials,
  coordinate variables, inverses, and torus evaluation.
- `Papers.«arxiv-2501.00156».MvLaurent.toLaurentHom`, `isLocalizationAway`,
  `algEquivLocalizationAway`, `finiteType`, `isNoetherianRing`, `isDomain`, `ringKrullDim_eq`.

## Source correspondence

References to `arXiv:2501.00156v1`:
- Section 2.1, Convention 2.1 (`\label{con:parametrisedPolynomials}`):
  ambient Laurent polynomial ring `K[x₁±, ..., xₙ±]`.
-/

public section

namespace Papers.arxiv_2501_00156

open AddMonoidAlgebra Finset

/-- The multivariate Laurent polynomial ring `R[x₁±, ..., xₙ±]` in `n` variables over `R`. -/
abbrev MvLaurent (n : ℕ) (R : Type*) [CommSemiring R] :=
  AddMonoidAlgebra R (Fin n → ℤ)

namespace MvLaurent

section CommSemiring

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- A Laurent monomial `r * x^α` in `MvLaurent n R`. -/
noncomputable def monomial (α : Fin n → ℤ) (r : R) : MvLaurent n R :=
  AddMonoidAlgebra.single α r

theorem monomial_def (α : Fin n → ℤ) (r : R) :
    monomial α r = AddMonoidAlgebra.single α r := by rfl

/-- The `i`-th Laurent variable `xᵢ` in `MvLaurent n R`. -/
noncomputable def X (i : Fin n) : MvLaurent n R :=
  AddMonoidAlgebra.single (Pi.single i 1) 1

theorem X_def (i : Fin n) :
    (X i : MvLaurent n R) = AddMonoidAlgebra.single (Pi.single i 1) 1 := by rfl

/-- The inverse `xᵢ⁻¹` of the `i`-th Laurent variable in `MvLaurent n R`. -/
noncomputable def XInv (i : Fin n) : MvLaurent n R :=
  AddMonoidAlgebra.single (Pi.single i (-1)) 1

theorem XInv_def (i : Fin n) :
    (XInv i : MvLaurent n R) = AddMonoidAlgebra.single (Pi.single i (-1)) 1 := by rfl

@[simp]
theorem coeff_monomial (α β : Fin n → ℤ) (r : R) :
    (monomial α r).coeff β = if α = β then r else 0 := by
  simp [monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

@[simp]
theorem monomial_zero (α : Fin n → ℤ) : (monomial α 0 : MvLaurent n R) = 0 := by
  simp [monomial, AddMonoidAlgebra.single_zero]

@[simp]
theorem monomial_add (α : Fin n → ℤ) (r₁ r₂ : R) :
    monomial α (r₁ + r₂) = monomial α r₁ + monomial α r₂ := by
  simp [monomial, AddMonoidAlgebra.single_add]

@[simp]
theorem monomial_mul_monomial (α β : Fin n → ℤ) (r₁ r₂ : R) :
    monomial α r₁ * monomial β r₂ = monomial (α + β) (r₁ * r₂) := by
  simp [monomial, AddMonoidAlgebra.single_mul_single]

@[simp]
theorem monomial_zero_one : (monomial (0 : Fin n → ℤ) (1 : R)) = 1 := by rfl

@[simp]
theorem smul_monomial (c : R) (α : Fin n → ℤ) (r : R) :
    c • monomial α r = monomial α (c * r) := by
  rw [monomial_def, monomial_def, AddMonoidAlgebra.smul_single']

theorem algebraMap_eq_monomial_zero (r : R) :
    algebraMap R (MvLaurent n R) r = monomial 0 r := by rfl

@[simp]
theorem X_mul_XInv (i : Fin n) : (X i : MvLaurent n R) * XInv i = 1 := by
  simp [X, XInv, AddMonoidAlgebra.single_mul_single, ← Pi.single_add, ← one_def]

@[simp]
theorem XInv_mul_X (i : Fin n) : (XInv i : MvLaurent n R) * X i = 1 := by
  rw [mul_comm, X_mul_XInv]

@[simp]
theorem isUnit_X (i : Fin n) : IsUnit (X i : MvLaurent n R) :=
  isUnit_iff_exists_inv.mpr ⟨XInv i, X_mul_XInv i⟩

@[simp]
theorem isUnit_XInv (i : Fin n) : IsUnit (XInv i : MvLaurent n R) :=
  isUnit_iff_exists_inv.mpr ⟨X i, XInv_mul_X i⟩

@[simp]
theorem isUnit_monomial_one (α : Fin n → ℤ) : IsUnit (monomial α (1 : R)) :=
  isUnit_iff_exists_inv.mpr ⟨monomial (-α) 1, by simp [← monomial_zero_one]⟩

/-- The `R`-algebra evaluation homomorphism `MvLaurent n R →ₐ[R] R` at a unit point
`x : Fin n → Rˣ`. -/
noncomputable def eval (x : Fin n → Rˣ) : MvLaurent n R →ₐ[R] R :=
  AddMonoidAlgebra.lift R R (Fin n → ℤ)
    { toFun := fun α ↦ ∏ i : Fin n, ((x i ^ α.toAdd i : Rˣ) : R)
      map_one' := by simp
      map_mul' := fun α β ↦ by simp [toAdd_mul, zpow_add, Finset.prod_mul_distrib] }

@[simp]
theorem eval_monomial (x : Fin n → Rˣ) (α : Fin n → ℤ) (r : R) :
    eval x (monomial α r) = r * ∏ i : Fin n, ((x i ^ α i : Rˣ) : R) := by
  simp [eval, monomial, AddMonoidAlgebra.lift_single]

@[simp]
theorem eval_X (x : Fin n → Rˣ) (i : Fin n) : eval x (X i) = (x i : R) := by
  rw [X_def, ← monomial_def, eval_monomial, one_mul, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp]
theorem eval_XInv (x : Fin n → Rˣ) (i : Fin n) : eval x (XInv i) = (((x i)⁻¹ : Rˣ) : R) := by
  rw [XInv_def, ← monomial_def, eval_monomial, one_mul, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

@[simp] theorem eval_zero (x : Fin n → Rˣ) : eval x 0 = 0 := map_zero (eval x)
@[simp] theorem eval_one (x : Fin n → Rˣ) : eval x 1 = 1 := map_one (eval x)
@[simp] theorem eval_add (x : Fin n → Rˣ) (f g : MvLaurent n R) :
    eval x (f + g) = eval x f + eval x g := map_add (eval x) f g
@[simp] theorem eval_mul (x : Fin n → Rˣ) (f g : MvLaurent n R) :
    eval x (f * g) = eval x f * eval x g := map_mul (eval x) f g

end CommSemiring

/-! ### Localization equivalence, finite type, Noetherianity, domain, and Krull dimension -/

section AlgebraStructure

/-- The canonical `K`-algebra homomorphism `K[x₁, ..., xₙ] →ₐ[K] K[x₁±, ..., xₙ±]`. -/
noncomputable def toLaurentHom (K : Type*) [CommSemiring K] (n : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] MvLaurent n K :=
  MvPolynomial.aeval (X (R := K))

@[simp]
theorem toLaurentHom_X (K : Type*) [CommSemiring K] (n : ℕ) (i : Fin n) :
    toLaurentHom K n (MvPolynomial.X i) = X i := by
  simp [toLaurentHom]

theorem toLaurentHom_C (K : Type*) [CommSemiring K] (n : ℕ) (c : K) :
    toLaurentHom K n (MvPolynomial.C c) = algebraMap K (MvLaurent n K) c := by
  simp [toLaurentHom]

/-- The product of the images of the polynomial variables in `MvLaurent n K` is a unit. -/
theorem isUnit_toLaurentHom_prod_X (K : Type*) [CommSemiring K] (n : ℕ) :
    IsUnit (toLaurentHom K n (∏ i : Fin n, MvPolynomial.X i)) := by
  rw [map_prod]
  exact IsUnit.prod_iff.mpr fun i _ ↦ by simp

private lemma prod_X_pow_eq_single {K : Type*} [CommSemiring K] {n : ℕ} (d : Fin n →₀ ℕ) :
    (∏ i ∈ d.support, (X i : MvLaurent n K) ^ d i) =
      AddMonoidAlgebra.single (fun i ↦ (d i : ℤ)) (1 : K) := by
  have hpow : ∀ i : Fin n, (X i : MvLaurent n K) ^ d i =
      AddMonoidAlgebra.single (Pi.single i (d i : ℤ)) (1 : K) := fun i ↦ by
    rw [X, AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul]
    congr 1; ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  simp_rw [hpow, AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  congr 1; ext j
  simp only [Finset.sum_apply, Pi.single_apply]
  by_cases hj : j ∈ d.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj.symm]
    · intro h; exact (h hj).elim
  · rw [Finsupp.notMem_support_iff.mp hj, Nat.cast_zero, Finset.sum_eq_zero]
    intro b hb; simp [(ne_of_mem_of_not_mem hb hj).symm]

private lemma toLaurentHom_monomial {K : Type*} [CommSemiring K] {n : ℕ}
    (d : Fin n →₀ ℕ) (r : K) :
    toLaurentHom K n (MvPolynomial.monomial d r) =
      AddMonoidAlgebra.single (fun i ↦ (d i : ℤ)) r := by
  rw [MvPolynomial.monomial_eq, map_mul, toLaurentHom_C, Finsupp.prod, map_prod]
  simp_rw [map_pow, toLaurentHom_X]
  rw [prod_X_pow_eq_single, algebraMap_eq_monomial_zero, monomial_def,
    single_mul_single, zero_add, mul_one]

private lemma toLaurentHom_apply_coeff {K : Type*} [CommSemiring K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (α : Fin n → ℤ) :
    (toLaurentHom K n p).coeff α =
      if _ : ∀ i, 0 ≤ α i then p.coeff (Finsupp.ofSupportFinite (fun i ↦ (α i).toNat)
        (Set.toFinite _)) else 0 := by
  classical
  induction p using MvPolynomial.induction_on' generalizing α with
  | monomial d r =>
    rw [toLaurentHom_monomial, coeff_single, Finsupp.single_apply, MvPolynomial.coeff_monomial]
    by_cases h1 : (fun i ↦ (d i : ℤ)) = α
    · have h2 : ∀ i, 0 ≤ α i := fun i ↦ h1 ▸ Int.natCast_nonneg (d i)
      have hd : d = Finsupp.ofSupportFinite (fun i ↦ (α i).toNat) (Set.toFinite _) := by
        ext i; simp [← h1]
      rw [ite_eq_left h1, dite_eq_left h2, ite_eq_left hd]
    · rw [ite_eq_right h1]
      by_cases h2 : ∀ i, 0 ≤ α i
      · have hd : d ≠ Finsupp.ofSupportFinite (fun i ↦ (α i).toNat) (Set.toFinite _) := by
          intro heq; apply h1; ext i
          have hdi : d i = (α i).toNat := by simpa using DFunLike.congr_fun heq i
          rw [hdi, Int.toNat_of_nonneg (h2 i)]
        rw [dite_eq_left h2, ite_eq_right hd]
      · rw [dite_eq_right h2]
  | add p q hp hq =>
    simp only [map_add, coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp

private lemma toLaurentHom_injective {K : Type*} [CommSemiring K] (n : ℕ) :
    Function.Injective (toLaurentHom K n) := by
  intro p q hpq
  ext d
  have hcoeff := congrArg (fun f : MvLaurent n K ↦ f.coeff (fun i ↦ (d i : ℤ))) hpq
  rw [toLaurentHom_apply_coeff, toLaurentHom_apply_coeff] at hcoeff
  have hnonneg : ∀ i, (0 : ℤ) ≤ (d i : ℤ) := fun i ↦ Int.natCast_nonneg (d i)
  rw [dite_eq_left hnonneg, dite_eq_left hnonneg] at hcoeff
  have hd : Finsupp.ofSupportFinite (fun i ↦ ((d i : ℤ)).toNat) (Set.toFinite _) = d := by
    ext i; simp
  rwa [hd] at hcoeff

private noncomputable def shiftExpo {n : ℕ} (α : Fin n → ℤ) : ℕ × (Fin n →₀ ℕ) :=
  let k : ℕ := Finset.univ.sup fun i ↦ (-α i).toNat
  (k, Finsupp.ofSupportFinite (fun i ↦ (α i + (k : ℤ)).toNat) (Set.toFinite _))

private lemma shiftExpo_spec {n : ℕ} (α : Fin n → ℤ) :
    (fun i ↦ ((shiftExpo α).2 i : ℤ)) = α + fun _ ↦ ((shiftExpo α).1 : ℤ) := by
  ext i
  dsimp only [shiftExpo]
  have hk : -α i ≤ ((Finset.univ.sup fun j : Fin n ↦ (-α j).toNat : ℕ) : ℤ) :=
    (Int.self_le_toNat (-α i)).trans
      (Int.ofNat_le.mpr (Finset.le_sup (f := fun j : Fin n ↦ (-α j).toNat) (Finset.mem_univ i)))
  have hnonneg : 0 ≤ α i + ((Finset.univ.sup fun j : Fin n ↦ (-α j).toNat : ℕ) : ℤ) := by omega
  simp [Int.toNat_of_nonneg hnonneg]

private lemma toLaurentHom_prod_X_pow (K : Type*) [CommSemiring K] (n : ℕ) (k : ℕ) :
    toLaurentHom K n ((∏ i : Fin n, MvPolynomial.X i) ^ k) =
      AddMonoidAlgebra.single (fun _ ↦ (k : ℤ)) (1 : K) := by
  have h1 : (∏ i : Fin n, (X i : MvLaurent n K)) =
      AddMonoidAlgebra.single (fun _ ↦ (1 : ℤ)) (1 : K) := by
    simp_rw [X_def]
    rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one]
    congr 1; ext j; simp [Finset.sum_apply]
  rw [map_pow, map_prod]
  simp_rw [toLaurentHom_X]
  rw [h1, AddMonoidAlgebra.single_pow, one_pow]
  congr 1; ext j; simp

/-- `MvLaurent n K` is the localization of `MvPolynomial (Fin n) K` away from `∏ i, X i`. -/
theorem isLocalizationAway (K : Type*) [CommRing K] (n : ℕ) :
    @IsLocalization.Away (MvPolynomial (Fin n) K) _ (∏ i : Fin n, MvPolynomial.X i)
      (MvLaurent n K) _ (toLaurentHom K n).toRingHom.toAlgebra := by
  let _ : Algebra (MvPolynomial (Fin n) K) (MvLaurent n K) :=
    (toLaurentHom K n).toRingHom.toAlgebra
  refine IsLocalization.Away.mk (∏ i : Fin n, MvPolynomial.X i)
    (isUnit_toLaurentHom_prod_X K n) ?_ ?_
  · intro f
    have halg : ∀ q : MvPolynomial (Fin n) K,
        algebraMap (MvPolynomial (Fin n) K) (MvLaurent n K) q = toLaurentHom K n q := fun _ ↦ rfl
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add f g hf hg =>
      rcases hf with ⟨k₁, a₁, ha₁⟩; rcases hg with ⟨k₂, a₂, ha₂⟩
      refine ⟨k₁ + k₂, a₁ * (∏ i, MvPolynomial.X i) ^ k₂ +
          a₂ * (∏ i, MvPolynomial.X i) ^ k₁, ?_⟩
      rw [halg, halg] at ha₁ ha₂ ⊢
      calc (f + g) * (toLaurentHom K n (∏ i, MvPolynomial.X i)) ^ (k₁ + k₂)
        _ = (f * (toLaurentHom K n (∏ i, MvPolynomial.X i)) ^ k₁) *
              (toLaurentHom K n (∏ i, MvPolynomial.X i)) ^ k₂ +
            (g * (toLaurentHom K n (∏ i, MvPolynomial.X i)) ^ k₂) *
              (toLaurentHom K n (∏ i, MvPolynomial.X i)) ^ k₁ := by rw [pow_add]; ring
        _ = _ := by rw [ha₁, ha₂, map_add, map_mul, map_mul, map_pow, map_pow]
    | single α r =>
      refine ⟨(shiftExpo α).1, MvPolynomial.monomial (shiftExpo α).2 r, ?_⟩
      rw [halg, halg, ← map_pow, toLaurentHom_prod_X_pow, single_mul_single, mul_one,
        toLaurentHom_monomial, shiftExpo_spec]
  · intro a b hab
    exact ⟨0, by rw [pow_zero, one_mul, one_mul]; exact toLaurentHom_injective n hab⟩

/-- `K`-algebra equivalence between `Localization.Away (∏ i : Fin n, MvPolynomial.X i)` and
`MvLaurent n K`. -/
noncomputable def algEquivLocalizationAway (K : Type*) [CommRing K] (n : ℕ) :
    Localization.Away (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K)) ≃ₐ[K]
      MvLaurent n K := by
  let _ : Algebra (MvPolynomial (Fin n) K) (MvLaurent n K) :=
    (toLaurentHom K n).toRingHom.toAlgebra
  have _ : IsScalarTower K (MvPolynomial (Fin n) K) (MvLaurent n K) :=
    IsScalarTower.of_algebraMap_eq' (toLaurentHom K n).comp_algebraMap.symm
  have _ : IsLocalization.Away (∏ i : Fin n, MvPolynomial.X i) (MvLaurent n K) :=
    isLocalizationAway K n
  exact ((IsLocalization.algEquiv (Submonoid.powers (∏ i : Fin n, (MvPolynomial.X i :
      MvPolynomial (Fin n) K)))
    (Localization.Away (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K)))
    (MvLaurent n K)).restrictScalars K)

@[simp]
theorem algEquivLocalizationAway_algebraMap (K : Type*) [CommRing K] (n : ℕ)
    (p : MvPolynomial (Fin n) K) :
    algEquivLocalizationAway K n (algebraMap (MvPolynomial (Fin n) K) _ p) =
      toLaurentHom K n p := by
  let _ : Algebra (MvPolynomial (Fin n) K) (MvLaurent n K) :=
    (toLaurentHom K n).toRingHom.toAlgebra
  let _ : IsScalarTower K (MvPolynomial (Fin n) K) (MvLaurent n K) :=
    IsScalarTower.of_algebraMap_eq' (toLaurentHom K n).comp_algebraMap.symm
  let _ : IsLocalization.Away (∏ i : Fin n, MvPolynomial.X i) (MvLaurent n K) :=
    isLocalizationAway K n
  exact (IsLocalization.algEquiv (Submonoid.powers (∏ i : Fin n, (MvPolynomial.X i :
      MvPolynomial (Fin n) K)))
    (Localization.Away (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K)))
    (MvLaurent n K)).commutes p

/-- `MvLaurent n K` is a finitely generated `K`-algebra. -/
theorem finiteType (K : Type*) [CommRing K] (n : ℕ) :
    Algebra.FiniteType K (MvLaurent n K) :=
  Algebra.FiniteType.equiv inferInstance (algEquivLocalizationAway K n)

/-- `MvLaurent n K` is Noetherian whenever `K` is Noetherian. -/
theorem isNoetherianRing (K : Type*) [CommRing K] [IsNoetherianRing K] (n : ℕ) :
    IsNoetherianRing (MvLaurent n K) :=
  let _ : Algebra.FiniteType K (MvLaurent n K) := finiteType K n
  Algebra.FiniteType.isNoetherianRing K (MvLaurent n K)

/-- `MvLaurent n K` is an integral domain whenever `K` is an integral domain. -/
theorem isDomain (K : Type*) [CommRing K] [IsDomain K] (n : ℕ) :
    IsDomain (MvLaurent n K) :=
  inferInstance

/-- Over any field `K`, the Krull dimension of `K[x₁±, ..., xₙ±]` equals `n`. -/
theorem ringKrullDim_eq (K : Type*) [Field K] (n : ℕ) :
    ringKrullDim (MvLaurent n K) = n := by
  have hprod_ne : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ MvPolynomial.X_ne_zero i
  have heq : ringKrullDim (MvLaurent n K) =
      ringKrullDim (Localization.Away (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K))) :=
    ringKrullDim_eq_of_ringEquiv (algEquivLocalizationAway K n).symm.toRingEquiv
  rw [heq, TauCeti.ringKrullDim_localization_away K hprod_ne _,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add]
  simp

end AlgebraStructure

end MvLaurent

end Papers.arxiv_2501_00156

module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Angelo Bianchi, Adriana Freitas, and Marcelo
Veloso, "On the tame isotropy group of a derivation", arXiv:2501.10520v2 (2025-12-16 revision),
https://arxiv.org/abs/2501.10520v2. Original paper copyright (c) 2025 Angelo Bianchi, Adriana
Freitas, and Marcelo Veloso, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2501.10520/README.md. -/

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.Triangular
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2501_10520.TameIsotropy

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Rat.Cast.CharZero
import Papers.arxiv_2501_10520.PolynomialLemmas
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Tame Isotropy Groups of One- and Two-Variable Triangular Derivations

This module formalizes Sections 2.1 and 2.2 of Angelo Bianchi, Adriana Freitas, and Marcelo
Veloso, *On the tame isotropy group of a derivation* (`arXiv:2501.10520`), computing the tame
isotropy subgroup $\mathrm{Tame}_D(K[X_1,\dots,X_n])$ for triangular derivations in one and two
variables under standard Lean axioms, together with a genuine-carrier counterexample and sharp
repaired formulation for the missing maximality hypothesis in Theorem 2.3 (`\label{tigt0}`).

## Main declarations

- `triangularDeriv1`, `triangularDeriv2`, `isTriangular_triangularDeriv1`,
  `isTriangular_triangularDeriv2`: explicit triangular derivations in one and two variables and
  proofs of `Derivation.IsTriangular`.
- `elemY2`, `scaleX2`: two-variable elementary automorphism generators with `_def` and `_apply`
  APIs.
- `isElementaryAut_fin_one`, `tameIsotropySubgroup_eq_isotropySubgroup_fin_one`,
  `mem_tameIsotropySubgroup_triangularDeriv1_iff`, `tameIsotropySubgroup_triangularDeriv1`,
  `tameIsotropySubgroup_triangularDeriv1_rat`: one-variable elementary characterization,
  Proposition 2.1, and a concrete rational instantiation.
- `tameIsotropySubgroup_triangularDeriv2_ne_zero`,
  `tameIsotropySubgroup_triangularDeriv2_ne_zero_rat`: Theorem 2.2 (`c ≠ 0`, `1 ≤ f.natDegree`)
  and a concrete rational instantiation.
- `exists_shift_coeff_natDegree_sub_one_eq_zero`: coordinate-shift elimination of the
  degree-`(n - 1)` term for polynomials of degree `n ≥ 2`.
- `counterexample_thm_tigt0_nonmaximal_s`, `tameIsotropySubgroup_triangularDeriv2_zero`,
  `tameIsotropySubgroup_triangularDeriv2_zero_X_sq_rat`: counterexample to the unsharpened
  statement of Theorem 2.3 without maximality of `s`, the sharp repaired Theorem 2.3 with
  `(h.erase 0).support.gcd id = 1`, and a concrete rational instantiation.

## Source correspondence

- Section 2 (`\label{triangular}`): `triangularDeriv1`, `triangularDeriv2`,
  `isTriangular_triangularDeriv1`, `isTriangular_triangularDeriv2`.
- Section 2.1 (One variable case, Proposition 2.1): `isElementaryAut_fin_one`,
  `tameIsotropySubgroup_eq_isotropySubgroup_fin_one`,
  `mem_tameIsotropySubgroup_triangularDeriv1_iff`, `tameIsotropySubgroup_triangularDeriv1`.
- Section 2.2 (Two variables case): `tameIsotropySubgroup_triangularDeriv2_ne_zero`
  (Theorem `\label{tigtc}`), `exists_shift_coeff_natDegree_sub_one_eq_zero` (Remark),
  `tameIsotropySubgroup_triangularDeriv2_zero` (repaired Theorem `\label{tigt0}`).

## Formalization notes

- Theorem `\label{tigt0}`: requires maximality of the monomial exponent `s` (`0 < s`),
  formalized as `(h.erase 0).support.gcd id = 1`; without it,
  `counterexample_thm_tigt0_nonmaximal_s` exhibits `f = X^2 = h(X^1)` (`s = 1`) where
  `scaleX2 (-1)` lies in the tame isotropy subgroup but outside the claimed generator set.
- `tameIsotropySubgroup_eq_isotropySubgroup_fin_one` identifies `tameIsotropySubgroup D` with
  `D.isotropySubgroup` (`Derivation.isotropySubgroup`).
-/

public section

namespace Papers.arxiv_2501_10520

open MvPolynomial

/-! ### 1. Private algebraic helpers -/

section PrivateHelpers

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma aeval_X_mem_adjoin {R ι : Type*} [CommSemiring R] {S : Set ι} {i : ι} (hi : i ∈ S)
    (p : Polynomial R) :
    Polynomial.aeval (X i : MvPolynomial ι R) p ∈ Algebra.adjoin R (X '' S) :=
  Algebra.adjoin_mono (s := ({X i} : Set (MvPolynomial ι R)))
    (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem X hi))
    (by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩)

private lemma aeval_X_injective {R ι : Type*} [CommSemiring R] (i : ι) :
    Function.Injective (Polynomial.aeval (R := R) (X i : MvPolynomial ι R)) :=
  MvPolynomial.aeval_injective_of_isCoordinate (R := R) (ι := ι) (MvPolynomial.isCoordinate_X i)

private lemma aeval_comp_linear {R ι : Type*} [CommSemiring R] (i : ι) (a b : R)
    (f : Polynomial R) :
    Polynomial.aeval (C a * X i + C b : MvPolynomial ι R) f =
      Polynomial.aeval (X i : MvPolynomial ι R)
        (f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) := by
  rw [Polynomial.aeval_comp]; simp

private lemma pderiv_X_of_ne {R ι : Type*} [CommSemiring R] {i j : ι} (hij : i ≠ j) :
    pderiv i (X j : MvPolynomial ι R) = 0 := by
  classical
  rw [pderiv_X, Pi.single_eq_of_ne' hij]

private lemma pderiv_aeval_X_self {R ι : Type*} [CommSemiring R] (i : ι) (p : Polynomial R) :
    pderiv i (Polynomial.aeval (X i : MvPolynomial ι R) p) =
      Polynomial.aeval (X i) p.derivative := by
  have h := MvPolynomial.iterate_pderiv_aeval_X_self (R := R) i 1 p
  simpa only [Function.iterate_one] using h

private lemma pderiv_eq_zero_of_mem_adjoin_compl {R ι : Type*} [CommSemiring R] {i : ι}
    {p : MvPolynomial ι R} (hp : p ∈ Algebra.adjoin R (X '' ({i}ᶜ : Set ι))) :
    pderiv i p = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hv ↦ ?_
  rw [mem_vars_iff_mem_support] at hv
  obtain ⟨d, hd, hdi⟩ := hv
  exact (MvPolynomial.mem_adjoin_image_X_iff _ _).mp hp d hd i hdi rfl

private lemma pderiv_aeval_X_of_ne {R ι : Type*} [CommSemiring R] {i j : ι} (hij : i ≠ j)
    (p : Polynomial R) :
    pderiv i (Polynomial.aeval (X j : MvPolynomial ι R) p) = 0 :=
  pderiv_eq_zero_of_mem_adjoin_compl (aeval_X_mem_adjoin hij.symm p)

private lemma eq_C_of_derivative_eq_zero {K : Type*} [Field K] [CharZero K] {p : Polynomial K}
    (hderiv : p.derivative = 0) : p = Polynomial.C (p.coeff 0) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    have hk := congrArg (fun q : Polynomial K ↦ q.coeff k) hderiv
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hk
    have hne : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [Polynomial.coeff_C_succ]
    exact (mul_eq_zero.mp hk).resolve_right hne

private lemma mem_adjoin_compl_fin2 {R : Type*} [CommSemiring R] {i : Fin 2} (j : Fin 2)
    (hij : i ≠ j) {h : MvPolynomial (Fin 2) R} :
    h ∈ Algebra.adjoin R (X '' ({i}ᶜ : Set (Fin 2))) ↔
      ∃ g : Polynomial R, Polynomial.aeval (X j : MvPolynomial (Fin 2) R) g = h := by
  have hset : X '' ({i}ᶜ : Set (Fin 2)) = ({X j} : Set (MvPolynomial (Fin 2) R)) := by
    ext p
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨j, hij.symm, h.symm⟩⟩
    rintro ⟨k, hk, rfl⟩
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      rcases fin2_cases k with rfl | rfl <;>
        first | rfl | exact absurd rfl hij | exact absurd rfl hk
  rw [hset, Algebra.adjoin_singleton_eq_range_aeval]
  rfl

private lemma degreeOf_eq_zero_iff_support {R ι : Type*} [CommSemiring R] (i : ι)
    (p : MvPolynomial ι R) :
    p.degreeOf i = 0 ↔ ∀ d ∈ p.support, d i = 0 := by
  rw [degreeOf_eq_sup, ← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]

private lemma degreeOf_aeval_X_self {R ι : Type*} [CommRing R] (i : ι)
    (f : Polynomial R) :
    (Polynomial.aeval (X i : MvPolynomial ι R) f).degreeOf i = f.natDegree := by
  classical
  let e : MvPolynomial ι R ≃ₐ[R] Polynomial (MvPolynomial {j : ι // j ≠ i} R) :=
    (renameEquiv R (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft R {j : ι // j ≠ i})
  have he : e (Polynomial.aeval (X i : MvPolynomial ι R) f) =
      f.map (C : R →+* MvPolynomial {j : ι // j ≠ i} R) := by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, algebraMap_eq, map_mul, map_pow, Polynomial.map_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial]
      simp [e]
  rw [degreeOf_eq_natDegree i, show optionEquivLeft R _
      (rename (Equiv.optionSubtypeNe i).symm (Polynomial.aeval (X i) f)) =
      e (Polynomial.aeval (X i) f) from rfl, he,
    Polynomial.natDegree_map_eq_of_injective (C_injective _ R)]

private lemma degreeOf_aeval_X_of_ne {R ι : Type*} [CommSemiring R] {i j : ι} (hij : i ≠ j)
    (f : Polynomial R) :
    (Polynomial.aeval (X j : MvPolynomial ι R) f).degreeOf i = 0 := by
  rw [degreeOf_eq_zero_iff_support]
  intro d hd
  have hmem := aeval_X_mem_adjoin (S := ({i}ᶜ : Set ι)) hij.symm f
  by_contra hne
  exact (MvPolynomial.mem_adjoin_image_X_iff _ _).mp hmem d hd i
    (Finsupp.mem_support_iff.mpr hne) rfl

private lemma coeff_natDegree_sub_one_comp_X_add_C {R : Type*} [CommSemiring R] {f : Polynomial R}
    (hf : 1 ≤ f.natDegree) (c : R) :
    (f.comp (Polynomial.X + Polynomial.C c)).coeff (f.natDegree - 1) =
      f.coeff (f.natDegree - 1) + (f.natDegree : R) * f.leadingCoeff * c := by
  set n := f.natDegree
  have hdeg : (Polynomial.hasseDeriv (n - 1) f).natDegree < 2 := by
    have := Polynomial.natDegree_hasseDeriv_le f (n - 1); omega
  have hchoose : n.choose (n - 1) = n := by
    rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hf, Nat.choose_one_right]
  rw [← Polynomial.taylor_apply, Polynomial.taylor_coeff, Polynomial.eval_eq_sum_range' hdeg c,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one,
    Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
    Polynomial.hasseDeriv_coeff, show 1 + (n - 1) = n by omega, hchoose,
    Polynomial.coeff_natDegree]

private def fixVarSubgroup {R ι : Type*} [CommSemiring R] (j : ι) :
    Subgroup (MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) where
  carrier := {φ | φ (X j) = X j}
  mul_mem' {σ τ} hσ hτ := by change σ (τ (X j)) = X j; rw [hτ, hσ]
  one_mem' := rfl
  inv_mem' {φ} hφ := φ.injective (by
    change φ (φ.symm (X j)) = φ (X j); rw [φ.apply_symm_apply, hφ])

end PrivateHelpers

/-! ### 2. Triangular derivations and two-variable elementary generators -/

section TriangularDefinitions

/-- One-variable triangular derivation $D = a \frac{\partial}{\partial X}$ on
`MvPolynomial (Fin 1) R`. -/
noncomputable def triangularDeriv1 {R : Type*} [CommSemiring R] (a : R) :
    Derivation R (MvPolynomial (Fin 1) R) (MvPolynomial (Fin 1) R) :=
  (C a : MvPolynomial (Fin 1) R) • pderiv (R := R) (0 : Fin 1)

/-- Definitional unfolding of `triangularDeriv1`. -/
theorem triangularDeriv1_def {R : Type*} [CommSemiring R] (a : R) :
    triangularDeriv1 a = (C a : MvPolynomial (Fin 1) R) • pderiv (R := R) (0 : Fin 1) := by
  rfl

@[simp, grind =]
theorem triangularDeriv1_apply_X_zero {R : Type*} [CommSemiring R] (a : R) :
    triangularDeriv1 a (X 0) = C a := by
  simp [triangularDeriv1_def]

/-- Every one-variable derivation `triangularDeriv1 a` is triangular. -/
theorem isTriangular_triangularDeriv1 {R : Type*} [CommSemiring R] (a : R) :
    (triangularDeriv1 a).IsTriangular := fun i ↦ by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [triangularDeriv1_apply_X_zero, ← algebraMap_eq]
  exact Subalgebra.algebraMap_mem _ a

/-- Two-variable triangular derivation
$D = c \frac{\partial}{\partial X} + f(X) \frac{\partial}{\partial Y}$ on
`MvPolynomial (Fin 2) R`. -/
noncomputable def triangularDeriv2 {R : Type*} [CommSemiring R] (c : R) (f : Polynomial R) :
    Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) :=
  (C c : MvPolynomial (Fin 2) R) • pderiv (R := R) (0 : Fin 2) +
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) f • pderiv (R := R) (1 : Fin 2)

/-- Definitional unfolding of `triangularDeriv2`. -/
theorem triangularDeriv2_def {R : Type*} [CommSemiring R] (c : R) (f : Polynomial R) :
    triangularDeriv2 c f =
      (C c : MvPolynomial (Fin 2) R) • pderiv (R := R) (0 : Fin 2) +
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) R) f • pderiv (R := R) (1 : Fin 2) := by
  rfl

@[simp, grind =]
theorem triangularDeriv2_apply_X_zero {R : Type*} [CommSemiring R] (c : R) (f : Polynomial R) :
    triangularDeriv2 c f (X 0) = C c := by
  simp [triangularDeriv2_def]

@[simp, grind =]
theorem triangularDeriv2_apply_X_one {R : Type*} [CommSemiring R] (c : R) (f : Polynomial R) :
    triangularDeriv2 c f (X 1) = Polynomial.aeval (X 0) f := by
  simp [triangularDeriv2_def]

/-- Every two-variable derivation `triangularDeriv2 c f` is triangular. -/
theorem isTriangular_triangularDeriv2 {R : Type*} [CommSemiring R] (c : R) (f : Polynomial R) :
    (triangularDeriv2 c f).IsTriangular := fun i ↦ by
  rcases fin2_cases i with rfl | rfl
  · rw [triangularDeriv2_apply_X_zero, ← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ c
  · rw [triangularDeriv2_apply_X_one]; exact aeval_X_mem_adjoin (by decide : (0 : Fin 2) < 1) f

/-- Two-variable elementary automorphism `(X, β Y + h(X))`. -/
noncomputable def elemY2 {R : Type*} [CommRing R] (β : Rˣ) (h : Polynomial R) :
    MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  elementaryAut 1 β (Polynomial.aeval (X 0) h)
    (Algebra.adjoin_mono (s := ({X 0} : Set (MvPolynomial (Fin 2) R)))
      (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem X (by decide)))
      (by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨h, rfl⟩))

/-- Definitional unfolding of `elemY2`. -/
theorem elemY2_def {R : Type*} [CommRing R] (β : Rˣ) (h : Polynomial R) :
    elemY2 β h =
      elementaryAut 1 β (Polynomial.aeval (X 0) h)
        (Algebra.adjoin_mono (s := ({X 0} : Set (MvPolynomial (Fin 2) R)))
          (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem X (by decide)))
          (by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨h, rfl⟩)) := by
  rfl

@[simp, grind =]
theorem elemY2_apply_X_zero {R : Type*} [CommRing R] (β : Rˣ) (h : Polynomial R) :
    elemY2 β h (X 0) = X 0 := by
  rw [elemY2_def, elementaryAut_apply_X_of_ne _ _ _ (by decide)]

@[simp, grind =]
theorem elemY2_apply_X_one {R : Type*} [CommRing R] (β : Rˣ) (h : Polynomial R) :
    elemY2 β h (X 1) = C (β : R) * X 1 + Polynomial.aeval (X 0) h := by
  rw [elemY2_def, elementaryAut_apply_X_self]

/-- Every `elemY2 β h` is an elementary automorphism. -/
theorem isElementaryAut_elemY2 {R : Type*} [CommRing R] (β : Rˣ) (h : Polynomial R) :
    IsElementaryAut (elemY2 β h) :=
  isElementaryAut_elementaryAut 1 β (Polynomial.aeval (X 0) h) _

/-- Two-variable elementary scaling automorphism `(λ X, Y)`. -/
noncomputable def scaleX2 {R : Type*} [CommRing R] (lam : Rˣ) :
    MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2) R :=
  elementaryAut 0 lam 0 (Subalgebra.zero_mem _)

/-- Definitional unfolding of `scaleX2`. -/
theorem scaleX2_def {R : Type*} [CommRing R] (lam : Rˣ) :
    scaleX2 lam = elementaryAut 0 lam 0 (Subalgebra.zero_mem _) := by
  rfl

@[simp, grind =]
theorem scaleX2_apply_X_zero {R : Type*} [CommRing R] (lam : Rˣ) :
    scaleX2 lam (X 0) = C (lam : R) * X 0 := by
  rw [scaleX2_def, elementaryAut_apply_X_self, add_zero]

@[simp, grind =]
theorem scaleX2_apply_X_one {R : Type*} [CommRing R] (lam : Rˣ) :
    scaleX2 lam (X 1) = X 1 := by
  rw [scaleX2_def, elementaryAut_apply_X_of_ne _ _ _ (by decide)]

/-- Every `scaleX2 lam` is an elementary automorphism. -/
theorem isElementaryAut_scaleX2 {R : Type*} [CommRing R] (lam : Rˣ) :
    IsElementaryAut (scaleX2 lam) :=
  isElementaryAut_elementaryAut 0 lam 0 _

end TriangularDefinitions

/-! ### 3. One-variable case -/

section OneVariable

/-- Over any field `K`, every `K`-algebra automorphism of `MvPolynomial (Fin 1) K` is an
elementary automorphism. -/
theorem isElementaryAut_fin_one {K : Type*} [Field K]
    (ρ : MvPolynomial (Fin 1) K ≃ₐ[K] MvPolynomial (Fin 1) K) :
    IsElementaryAut ρ := by
  let e : MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K := uniqueAlgEquiv K (Fin 1)
  let p : Polynomial K := e (ρ (X 0))
  let q : Polynomial K := e (ρ.symm (X 0))
  have heX : e (X (0 : Fin 1)) = Polynomial.X := by
    change uniqueAlgEquiv K (Fin 1) (X (default : Fin 1)) = Polynomial.X
    simp [uniqueAlgEquiv]
  have heX_symm : e.symm Polynomial.X = X (0 : Fin 1) :=
    e.injective (by rw [AlgEquiv.apply_symm_apply, heX])
  have hcomp_eq : ∀ f : Polynomial K, e (ρ (e.symm f)) = f.comp p := fun f ↦ by
    have hhom : e.toAlgHom.comp (ρ.toAlgHom.comp e.symm.toAlgHom) = Polynomial.aeval p := by
      refine Polynomial.algHom_ext ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
        AlgEquiv.coe_toAlgHom, heX_symm, Polynomial.aeval_X]
    simpa [Polynomial.comp_eq_aeval] using
      congrArg (fun φ : Polynomial K →ₐ[K] Polynomial K ↦ φ f) hhom
  have hqp : q.comp p = Polynomial.X := by
    rw [← hcomp_eq q, AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply, heX]
  have hp_deg : p.natDegree = 1 :=
    (mul_eq_one.mp (by rw [← Polynomial.natDegree_comp, hqp, Polynomial.natDegree_X])).2
  have hc1_ne : p.coeff 1 ≠ 0 := by
    have hp0 : p ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hp_deg; exact zero_ne_one hp_deg
    have hlead := Polynomial.leadingCoeff_ne_zero.mpr hp0
    rwa [Polynomial.leadingCoeff, hp_deg] at hlead
  have hp_lin : p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
    ext k
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 2)]
      simp
  have hρX : ρ (X 0) = C (p.coeff 1) * X 0 + C (p.coeff 0) := by
    apply e.injective
    have heC : ∀ c : K, e (C c) = Polynomial.C c := fun c ↦ by
      rw [← algebraMap_eq, AlgEquiv.commutes]; rfl
    change p = e (C (p.coeff 1) * X 0 + C (p.coeff 0))
    rw [map_add, map_mul, heC, heC, heX]
    exact hp_lin
  rw [isElementaryAut_iff_exists_apply_X]
  exact ⟨0, Units.mk0 (p.coeff 1) hc1_ne, C (p.coeff 0),
    by rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _, by simpa using hρX,
    fun j hj ↦ absurd (Subsingleton.elim j 0) hj⟩

/-- Over any field `K`, the tame isotropy subgroup of every derivation on `MvPolynomial (Fin 1) K`
coincides with its full isotropy subgroup. -/
theorem tameIsotropySubgroup_eq_isotropySubgroup_fin_one {K : Type*} [Field K]
    (D : Derivation K (MvPolynomial (Fin 1) K) (MvPolynomial (Fin 1) K)) :
    tameIsotropySubgroup D = D.isotropySubgroup :=
  le_antisymm (tameIsotropySubgroup_le_isotropySubgroup D)
    fun ρ hρ ↦ mem_tameIsotropySubgroup_of_isElementaryAut (isElementaryAut_fin_one ρ) hρ

/-- Elementwise characterization of the tame isotropy subgroup of a nonzero triangular derivation
$a \frac{\partial}{\partial X}$ on `MvPolynomial (Fin 1) K`. -/
theorem mem_tameIsotropySubgroup_triangularDeriv1_iff {K : Type*} [Field K] {a : K} (ha : a ≠ 0)
    {φ : MvPolynomial (Fin 1) K ≃ₐ[K] MvPolynomial (Fin 1) K} :
    φ ∈ tameIsotropySubgroup (triangularDeriv1 a) ↔ ∃ b : K, φ = coordShift (0 : Fin 1) b := by
  rw [tameIsotropySubgroup_eq_isotropySubgroup_fin_one, mem_isotropySubgroup_mvPolynomial_iff]
  constructor
  · intro hφ
    obtain ⟨i, u, h, hh, hXi, _⟩ :=
      isElementaryAut_iff_exists_apply_X.mp (isElementaryAut_fin_one φ)
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hconst : h = C (h.coeff 0) := by
      ext d
      by_cases hd : d = 0
      · subst hd; simp
      · rw [coeff_C, ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hd]
        by_contra hne
        obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hd
        obtain rfl : j = 0 := Subsingleton.elim j 0
        exact (MvPolynomial.mem_adjoin_image_X_iff _ h).mp hh d (mem_support_iff.mpr hne) 0 hj rfl
    set b : K := h.coeff 0
    have hcomm := hφ 0
    rw [triangularDeriv1_apply_X_zero, ← algebraMap_eq, φ.commutes, algebraMap_eq, hXi, hconst,
      triangularDeriv1_def, smul_apply, smul_eq_mul, map_add, pderiv_C_mul, pderiv_X_self,
      mul_one, pderiv_C, add_zero, ← C_mul] at hcomm
    have hu1 : (u : K) = 1 :=
      mul_left_cancel₀ ha (by simpa [mul_one] using (C_injective (Fin 1) K hcomm).symm)
    refine ⟨b, AlgEquiv.coe_toAlgHom_injective (algHom_ext fun j ↦ ?_)⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    change φ (X 0) = coordShift (0 : Fin 1) b (X 0)
    rw [hXi, hconst, hu1, C_1, one_mul, coordShift_apply_X_self]
  · rintro ⟨b, rfl⟩ i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [triangularDeriv1_apply_X_zero, coordShift_apply_X_self, ← algebraMap_eq,
      (coordShift 0 b).commutes, map_add, Derivation.map_algebraMap, add_zero, algebraMap_eq,
      triangularDeriv1_apply_X_zero]

/-- For a nonzero scalar `a`, the tame isotropy subgroup of `triangularDeriv1 a` is generated by
the coordinate shifts `X ↦ X + b`. -/
theorem tameIsotropySubgroup_triangularDeriv1 {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    tameIsotropySubgroup (triangularDeriv1 a) =
      Subgroup.closure {φ | ∃ b : K, φ = coordShift (0 : Fin 1) b} := by
  apply le_antisymm
  · exact fun _ hφ ↦
      Subgroup.subset_closure ((mem_tameIsotropySubgroup_triangularDeriv1_iff ha).mp hφ)
  · rw [Subgroup.closure_le]
    exact fun _ ⟨b, hb⟩ ↦ (mem_tameIsotropySubgroup_triangularDeriv1_iff ha).mpr ⟨b, hb⟩

/-- Concrete instantiation of the univariate classification on `ℚ` for `a = 1`, witnessing
non-vacuity of the nonzero-scalar hypothesis. -/
theorem tameIsotropySubgroup_triangularDeriv1_rat :
    tameIsotropySubgroup (triangularDeriv1 (1 : ℚ)) =
      Subgroup.closure {φ | ∃ b : ℚ, φ = coordShift (0 : Fin 1) b} :=
  tameIsotropySubgroup_triangularDeriv1 one_ne_zero

end OneVariable

/-! ### 4. Two-variable case -/

section TwoVariables

/-- For `c ≠ 0` and `f ∈ K[X]` of degree at least `1` over a field of characteristic zero, the
tame isotropy subgroup of
$D = c \frac{\partial}{\partial X} + f(X) \frac{\partial}{\partial Y}$ is generated by the
elementary automorphisms `(X, β Y + h(X))` with `β ∈ Kˣ` and `h' = ((1 - β) / c) f`. -/
theorem tameIsotropySubgroup_triangularDeriv2_ne_zero {K : Type*} [Field K] [CharZero K]
    {c : K} (hc : c ≠ 0) {f : Polynomial K} (hf : 1 ≤ f.natDegree) :
    tameIsotropySubgroup (triangularDeriv2 c f) =
      Subgroup.closure
        {φ | ∃ (β : Kˣ) (h : Polynomial K),
          h.derivative = Polynomial.C ((1 - (β : K)) / c) * f ∧ φ = elemY2 β h} := by
  apply le_antisymm
  · rw [tameIsotropySubgroup_def, Subgroup.closure_le]
    rintro φ ⟨hφ, hiso⟩
    rw [mem_isotropySubgroup_mvPolynomial_iff] at hiso
    obtain ⟨i, u, h, hh, hXi, hXj⟩ := isElementaryAut_iff_exists_apply_X.mp hφ
    rcases fin2_cases i with rfl | rfl
    · obtain ⟨g, rfl⟩ := (mem_adjoin_compl_fin2 1 (by decide)).mp hh
      have hX1 : φ (X 1) = X 1 := hXj 1 (by decide)
      have hcomm0 := hiso 0
      rw [triangularDeriv2_apply_X_zero, ← algebraMap_eq, φ.commutes, algebraMap_eq, hXi,
        triangularDeriv2_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        map_add, pderiv_C_mul, pderiv_X_self, mul_one, pderiv_aeval_X_of_ne (by decide), add_zero,
        map_add, pderiv_C_mul, pderiv_X_of_ne (by decide), mul_zero, zero_add,
        pderiv_aeval_X_self] at hcomm0
      have hrel : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) f *
          Polynomial.aeval (X 1) g.derivative = C (c * (1 - (u : K))) := by
        have hsub : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) f *
            Polynomial.aeval (X 1) g.derivative = C c - C c * C (u : K) :=
          eq_sub_of_add_eq' hcomm0.symm
        rw [hsub, ← C_mul, ← C_sub]; congr 1; ring
      have hg' : g.derivative = 0 := by
        by_contra hgne
        have hf0_ne : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) f ≠ 0 := fun h0 ↦ by
          have hf0 : f = 0 := aeval_X_injective (0 : Fin 2) (by simpa using h0); simp [hf0] at hf
        have hg1_ne : Polynomial.aeval (X 1 : MvPolynomial (Fin 2) K) g.derivative ≠ 0 := fun h0 ↦
          hgne (aeval_X_injective (1 : Fin 2) (by simpa using h0))
        have hdeg := congrArg (degreeOf (0 : Fin 2)) hrel
        rw [degreeOf_mul_eq hf0_ne hg1_ne, degreeOf_aeval_X_self,
          degreeOf_aeval_X_of_ne (by decide), degreeOf_C, add_zero] at hdeg
        omega
      have hu1 : (u : K) = 1 := by
        rw [hg', map_zero, mul_zero] at hrel
        have h0 : c * (1 - (u : K)) = 0 := C_injective (Fin 2) K (by simpa using hrel.symm)
        exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc)).symm
      have hgC := eq_C_of_derivative_eq_zero hg'
      set γ : K := g.coeff 0
      have hX0 : φ (X 0) = X 0 + C γ := by
        rw [hXi, hu1, C_1, one_mul, hgC, Polynomial.aeval_C, algebraMap_eq]
      have hcomm1 := hiso 1
      rw [triangularDeriv2_apply_X_one, hX1, triangularDeriv2_apply_X_one,
        ← Polynomial.aeval_algHom_apply, hX0] at hcomm1
      have hcomp_eq : Polynomial.aeval (X 0 + C γ : MvPolynomial (Fin 2) K) f =
          Polynomial.aeval (X 0) (f.comp (Polynomial.X + Polynomial.C γ)) := by
        rw [Polynomial.aeval_comp]; simp
      rw [hcomp_eq] at hcomm1
      have hγ0 : γ = 0 :=
        eq_zero_of_natDegree_pos_of_comp_X_add_C hf (aeval_X_injective (0 : Fin 2) hcomm1.symm)
      have hφ1 : φ = 1 := AlgEquiv.coe_toAlgHom_injective (algHom_ext fun j ↦ by
        rcases fin2_cases j with rfl | rfl
        · change φ (X 0) = X 0; rw [hX0, hγ0, map_zero, add_zero]
        · exact hX1)
      rw [hφ1]; exact Subgroup.one_mem _
    · obtain ⟨p, rfl⟩ := (mem_adjoin_compl_fin2 0 (by decide)).mp hh
      have hX0 : φ (X 0) = X 0 := hXj 0 (by decide)
      have hcomm1 := hiso 1
      rw [triangularDeriv2_apply_X_one, ← Polynomial.aeval_algHom_apply, hX0, hXi,
        triangularDeriv2_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        map_add, pderiv_C_mul, pderiv_X_of_ne (by decide), mul_zero, zero_add,
        pderiv_aeval_X_self, map_add, pderiv_C_mul, pderiv_X_self, mul_one,
        pderiv_aeval_X_of_ne (by decide), add_zero] at hcomm1
      have hpoly_eq : Polynomial.C c * p.derivative = Polynomial.C (1 - (u : K)) * f := by
        refine aeval_X_injective (0 : Fin 2) ?_
        rw [map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, algebraMap_eq]
        have hsub : C c * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) p.derivative =
            Polynomial.aeval (X 0) f - Polynomial.aeval (X 0) f * C (u : K) :=
          eq_sub_of_add_eq hcomm1.symm
        rw [hsub, C_sub, C_1]; ring
      have hp' : p.derivative = Polynomial.C ((1 - (u : K)) / c) * f := by
        have hmul := congrArg (fun q ↦ Polynomial.C c⁻¹ * q) hpoly_eq
        simp only [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc, map_one, one_mul] at hmul
        simpa only [div_eq_inv_mul] using hmul
      have hφ_eq : φ = elemY2 u p := AlgEquiv.coe_toAlgHom_injective (algHom_ext fun j ↦ by
        rcases fin2_cases j with rfl | rfl
        · exact hX0.trans (elemY2_apply_X_zero u p).symm
        · exact hXi.trans (elemY2_apply_X_one u p).symm)
      exact Subgroup.subset_closure ⟨u, p, hp', hφ_eq⟩
  · rw [Subgroup.closure_le]
    rintro φ ⟨β, h, hh, rfl⟩
    refine mem_tameIsotropySubgroup_of_isElementaryAut (isElementaryAut_elemY2 β h) ?_
    rw [mem_isotropySubgroup_mvPolynomial_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [triangularDeriv2_apply_X_zero, elemY2_apply_X_zero, ← algebraMap_eq,
        (elemY2 β h).commutes, algebraMap_eq, triangularDeriv2_apply_X_zero]
    · rw [triangularDeriv2_apply_X_one, ← Polynomial.aeval_algHom_apply, elemY2_apply_X_zero,
        elemY2_apply_X_one, triangularDeriv2_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, map_add, pderiv_C_mul, pderiv_X_of_ne (by decide), mul_zero, zero_add,
        pderiv_aeval_X_self, hh, map_mul, Polynomial.aeval_C, algebraMap_eq, map_add, pderiv_C_mul,
        pderiv_X_self, mul_one, pderiv_aeval_X_of_ne (by decide), add_zero]
      have hlin : C c * (C ((1 - (β : K)) / c) * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) f)
          + Polynomial.aeval (X 0) f * C (β : K) =
          C (c * ((1 - (β : K)) / c) + (β : K)) * Polynomial.aeval (X 0) f := by
        rw [C_add, C_mul]; ring
      rw [hlin, mul_div_cancel₀ _ hc, sub_add_cancel, C_1, one_mul]

/-- For any polynomial `f ∈ K[X]` of degree `n ≥ 2` over a field of characteristic zero, replacing
`X` by `X - a_{n-1} / (n a_n)` preserves the degree and eliminates the coefficient of `X^{n-1}`. -/
theorem exists_shift_coeff_natDegree_sub_one_eq_zero {K : Type*} [Field K] [CharZero K]
    {f : Polynomial K} (hf : 2 ≤ f.natDegree) :
    ∃ a : K,
      (f.comp (Polynomial.X - Polynomial.C a)).natDegree = f.natDegree ∧
      (f.comp (Polynomial.X - Polynomial.C a)).coeff (f.natDegree - 1) = 0 := by
  refine ⟨f.coeff (f.natDegree - 1) / ((f.natDegree : K) * f.leadingCoeff),
    by rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one], ?_⟩
  rw [sub_eq_add_neg, ← map_neg, coeff_natDegree_sub_one_comp_X_add_C (by omega)]
  have hn : (f.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlead : f.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hf)
  rw [mul_neg, mul_div_cancel₀ _ (mul_ne_zero hn hlead), add_neg_cancel]

/-- Counterexample showing that the zero-drift bivariate classification requires maximality of the
monomial exponent `s`: without `(h.erase 0).support.gcd id = 1`, taking `f = X ^ 2`, `h = X ^ 2`,
and `s = 1` (`0 < s`) satisfies the remaining hypotheses, yet `scaleX2 (-1)` lies in
`tameIsotropySubgroup (triangularDeriv2 0 f)` and outside the subgroup generated by `{elemY2 1 r}`
and `{scaleX2 lam | lam ^ 1 = 1}`. -/
theorem counterexample_thm_tigt0_nonmaximal_s {K : Type*} [Field K] [CharZero K] :
    ∃ (f h : Polynomial K) (s : ℕ),
      0 < s ∧
      2 ≤ f.natDegree ∧
      f.coeff (f.natDegree - 1) = 0 ∧
      f = h.comp (Polynomial.X ^ s) ∧
      triangularDeriv2 (0 : K) f ≠ 0 ∧
      scaleX2 (-1 : Kˣ) ∈ tameIsotropySubgroup (triangularDeriv2 (0 : K) f) ∧
      scaleX2 (-1 : Kˣ) ∉
        Subgroup.closure
          ({φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K |
              ∃ r : Polynomial K, φ = elemY2 1 r} ∪
           {φ | ∃ lam : Kˣ, (lam : K) ^ s = 1 ∧ φ = scaleX2 lam}) := by
  refine ⟨Polynomial.X ^ 2, Polynomial.X ^ 2, 1, Nat.zero_lt_one, by simp,
    by simp [Polynomial.coeff_X_pow], by simp, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) ↦
      D (X 1)) h0
    simp only [triangularDeriv2_apply_X_one, zero_apply, map_pow, Polynomial.aeval_X] at h1
    exact pow_ne_zero 2 (X_ne_zero (0 : Fin 2)) h1
  · refine mem_tameIsotropySubgroup_of_isElementaryAut (isElementaryAut_scaleX2 (-1)) ?_
    rw [mem_isotropySubgroup_mvPolynomial_iff, Fin.forall_fin_two]
    exact ⟨by simp [triangularDeriv2_def], by simp⟩
  · intro hmem
    have hle : Subgroup.closure
        ({φ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K |
            ∃ r : Polynomial K, φ = elemY2 1 r} ∪
         {φ | ∃ lam : Kˣ, (lam : K) ^ 1 = 1 ∧ φ = scaleX2 lam}) ≤ fixVarSubgroup (0 : Fin 2) := by
      rw [Subgroup.closure_le]
      rintro φ (⟨r, rfl⟩ | ⟨lam, hlam, rfl⟩)
      · exact elemY2_apply_X_zero 1 r
      · change scaleX2 lam (X 0) = X 0
        rw [scaleX2_apply_X_zero, show (lam : K) = 1 by rwa [pow_one] at hlam, C_1, one_mul]
    have hfix : scaleX2 (-1 : Kˣ) (X 0) = X 0 := hle hmem
    rw [scaleX2_apply_X_zero, Units.val_neg, Units.val_one, map_neg, C_1, neg_mul, one_mul] at hfix
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (Finsupp.single 0 1)) hfix
    simp only [coeff_neg, coeff_X, ite_true] at hcoeff
    exact two_ne_zero (show (2 : K) = 0 by linear_combination -hcoeff)

/-- For `f ∈ K[X]` of degree `n ≥ 2` over a field of characteristic zero with vanishing
degree-`(n - 1)` coefficient and maximal monomial-power representation `f = h(X^s)` (meaning
`(h.erase 0).support.gcd id = 1`), the tame isotropy subgroup of
$D = f(X) \frac{\partial}{\partial Y}$ is generated by `(X, Y + r(X))` (`r ∈ K[X]`) and
`(λ X, Y)` (`λ^s = 1`). -/
theorem tameIsotropySubgroup_triangularDeriv2_zero {K : Type*} [Field K] [CharZero K]
    {f h : Polynomial K} {s : ℕ} (hf : 2 ≤ f.natDegree)
    (hsub : f.coeff (f.natDegree - 1) = 0) (hfeq : f = h.comp (Polynomial.X ^ s))
    (hh_gcd : (h.support.erase 0).gcd id = 1) :
    tameIsotropySubgroup (triangularDeriv2 (0 : K) f) =
      Subgroup.closure
        ({φ | ∃ r : Polynomial K, φ = elemY2 1 r} ∪
         {φ | ∃ lam : Kˣ, (lam : K) ^ s = 1 ∧ φ = scaleX2 lam}) := by
  have hf0_ne : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) f ≠ 0 := fun h0 ↦ by
    have hf0 : f = 0 := aeval_X_injective (0 : Fin 2) (by simpa using h0); simp [hf0] at hf
  apply le_antisymm
  · rw [tameIsotropySubgroup_def, Subgroup.closure_le]
    rintro φ ⟨hφ, hiso⟩
    rw [mem_isotropySubgroup_mvPolynomial_iff] at hiso
    obtain ⟨i, u, p, hp, hXi, hXj⟩ := isElementaryAut_iff_exists_apply_X.mp hφ
    rcases fin2_cases i with rfl | rfl
    · obtain ⟨g, rfl⟩ := (mem_adjoin_compl_fin2 1 (by decide)).mp hp
      have hX1 : φ (X 1) = X 1 := hXj 1 (by decide)
      have hcomm0 := hiso 0
      rw [triangularDeriv2_apply_X_zero, C_0, map_zero, hXi, triangularDeriv2_def, add_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, C_0, zero_mul, zero_add, map_add,
        pderiv_C_mul, pderiv_X_of_ne (by decide), mul_zero, zero_add,
        pderiv_aeval_X_self] at hcomm0
      have hg' : g.derivative = 0 := aeval_X_injective (1 : Fin 2)
        (by simpa using (mul_eq_zero.mp hcomm0.symm).resolve_left hf0_ne)
      have hgC := eq_C_of_derivative_eq_zero hg'
      set β : K := g.coeff 0
      have hX0 : φ (X 0) = C (u : K) * X 0 + C β := by
        rw [hXi, hgC, Polynomial.aeval_C, algebraMap_eq]
      have hcomm1 := hiso 1
      rw [triangularDeriv2_apply_X_one, hX1, triangularDeriv2_apply_X_one,
        ← Polynomial.aeval_algHom_apply, hX0, aeval_comp_linear] at hcomm1
      obtain ⟨hβ0, hu_pow⟩ := (eq_comp_C_mul_X_add_C_iff_pow_eq_one hf hsub hfeq hh_gcd
        u.ne_zero).mp (aeval_X_injective (0 : Fin 2) hcomm1.symm)
      have hφ_eq : φ = scaleX2 u := AlgEquiv.coe_toAlgHom_injective (algHom_ext fun j ↦ by
        rcases fin2_cases j with rfl | rfl
        · change φ (X 0) = scaleX2 u (X 0)
          rw [hX0, hβ0, map_zero, add_zero, scaleX2_apply_X_zero]
        · exact hX1.trans (scaleX2_apply_X_one u).symm)
      exact Subgroup.subset_closure (Or.inr ⟨u, hu_pow, hφ_eq⟩)
    · obtain ⟨r, rfl⟩ := (mem_adjoin_compl_fin2 0 (by decide)).mp hp
      have hX0 : φ (X 0) = X 0 := hXj 0 (by decide)
      have hcomm1 := hiso 1
      rw [triangularDeriv2_apply_X_one, ← Polynomial.aeval_algHom_apply, hX0, hXi,
        triangularDeriv2_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, C_0,
        zero_mul, zero_add, map_add, pderiv_C_mul, pderiv_X_self, mul_one,
        pderiv_aeval_X_of_ne (by decide), add_zero] at hcomm1
      have hu1 : u = 1 := Units.ext (C_injective (Fin 2) K
        (by simpa using (mul_left_cancel₀ hf0_ne (by simpa [mul_one] using hcomm1)).symm))
      have hφ_eq : φ = elemY2 1 r := AlgEquiv.coe_toAlgHom_injective (algHom_ext fun j ↦ by
        rcases fin2_cases j with rfl | rfl
        · exact hX0.trans (elemY2_apply_X_zero 1 r).symm
        · change φ (X 1) = elemY2 1 r (X 1); rw [hXi, hu1, elemY2_apply_X_one])
      exact Subgroup.subset_closure (Or.inl ⟨r, hφ_eq⟩)
  · rw [Subgroup.closure_le]
    rintro φ (⟨r, rfl⟩ | ⟨lam, hlam, rfl⟩)
    · refine mem_tameIsotropySubgroup_of_isElementaryAut (isElementaryAut_elemY2 1 r) ?_
      rw [mem_isotropySubgroup_mvPolynomial_iff, Fin.forall_fin_two]
      refine ⟨by simp [triangularDeriv2_def], ?_⟩
      rw [triangularDeriv2_apply_X_one, ← Polynomial.aeval_algHom_apply, elemY2_apply_X_zero,
        elemY2_apply_X_one, triangularDeriv2_def, add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, C_0, zero_mul, zero_add, map_add, Units.val_one, C_1, one_mul, pderiv_X_self,
        pderiv_aeval_X_of_ne (by decide), add_zero, mul_one]
    · refine mem_tameIsotropySubgroup_of_isElementaryAut (isElementaryAut_scaleX2 lam) ?_
      rw [mem_isotropySubgroup_mvPolynomial_iff, Fin.forall_fin_two]
      refine ⟨by simp [triangularDeriv2_def], ?_⟩
      rw [triangularDeriv2_apply_X_one, scaleX2_apply_X_one, triangularDeriv2_apply_X_one,
        ← Polynomial.aeval_algHom_apply, scaleX2_apply_X_zero]
      have hfcomp :=
        (eq_comp_C_mul_X_add_C_iff_pow_eq_one hf hsub hfeq hh_gcd lam.ne_zero).mpr ⟨rfl, hlam⟩
      have h0 : C (lam : K) * (X 0 : MvPolynomial (Fin 2) K) = C (lam : K) * X 0 + C 0 := by simp
      rw [h0, aeval_comp_linear, ← hfcomp]

/-- Concrete instantiation of the zero-drift bivariate classification on `ℚ` for
`f = X ^ 2 = h(X ^ 2)` (`h = X`, `s = 2`), witnessing joint satisfiability of all hypotheses. -/
theorem tameIsotropySubgroup_triangularDeriv2_zero_X_sq_rat :
    tameIsotropySubgroup (triangularDeriv2 (0 : ℚ) (Polynomial.X ^ 2)) =
      Subgroup.closure
        ({φ | ∃ r : Polynomial ℚ, φ = elemY2 1 r} ∪
         {φ | ∃ lam : ℚˣ, (lam : ℚ) ^ 2 = 1 ∧ φ = scaleX2 lam}) := by
  exact tameIsotropySubgroup_triangularDeriv2_zero (h := Polynomial.X) (s := 2)
    (by simp) (by simp [Polynomial.coeff_X_pow]) (by simp) (by simp)

/-- Concrete instantiation of the nonzero-drift bivariate classification on `ℚ` for `c = 1` and
`f = X`, witnessing joint satisfiability of all hypotheses. -/
theorem tameIsotropySubgroup_triangularDeriv2_ne_zero_rat :
    tameIsotropySubgroup (triangularDeriv2 (1 : ℚ) Polynomial.X) =
      Subgroup.closure
        {φ | ∃ (β : ℚˣ) (h : Polynomial ℚ),
          h.derivative = Polynomial.C ((1 - (β : ℚ)) / (1 : ℚ)) * Polynomial.X ∧
            φ = elemY2 β h} :=
  tameIsotropySubgroup_triangularDeriv2_ne_zero (c := (1 : ℚ)) one_ne_zero
    (f := (Polynomial.X : Polynomial ℚ)) (by simp)

end TwoVariables

end Papers.arxiv_2501_10520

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
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2501_10520.TameIsotropy

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Papers.arxiv_2501_10520.PolynomialLemmas
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Tame Isotropy Groups of Three-Variable Triangular Derivations

This module formalizes Section 2.3 of Angelo Bianchi, Adriana Freitas, and Marcelo Veloso, *On the
tame isotropy group of a derivation* (`arXiv:2501.10520`), computing $\mathrm{Tame}_D(K[X,Y,Z])$
for $D = f(X)\frac{\partial}{\partial Y} + g(X,Y)\frac{\partial}{\partial Z}$ under standard Lean
axioms, together with five genuine-carrier counterexamples documenting the coordinate typo and
sharpened hypotheses in Theorem 2.4 (`\label{Taut}`).

## Main declarations

- `triangularDeriv3`, `isTriangular_triangularDeriv3`: three-variable triangular derivation and
  proof of `Derivation.IsTriangular`.
- `shiftZ3`, `scaleX3`, `scaleY3`: three-variable elementary generators with `_def`/`_apply` APIs.
- `counterexample_thm_Taut_wrong_variable`, `counterexample_thm_Taut_degY_zero`,
  `counterexample_thm_Taut_const_f`, `counterexample_thm_Taut_nonvanishing_subleading`,
  `counterexample_thm_Taut_existential_root_inv`: counterexamples to the literal statement of
  Theorem 2.4 (`\label{Taut}`); the first also witnesses joint satisfiability of all hypotheses.
- `tameIsotropySubgroup_triangularDeriv3`: sharp repaired Theorem 2.4 (`\label{Taut}`).
- `tameIsotropySubgroup_triangularDeriv3_rat`: concrete rational witness instantiating
  `tameIsotropySubgroup_triangularDeriv3` on `ℚ`.

## Source correspondence

- Section 2 (`\label{triangular}`): `triangularDeriv3`, `isTriangular_triangularDeriv3`.
- Section 2.3 (Three variables case): `tameIsotropySubgroup_triangularDeriv3` (repaired Theorem
  `\label{Taut}`) and `tameIsotropySubgroup_triangularDeriv3_rat`.

## Formalization notes

- Theorem `\label{Taut}`: prints `(X, λ Y, Z)` instead of `(λ X, Y, Z)`
  (`counterexample_thm_Taut_wrong_variable`), omits `1 ≤ g.degreeOf 1`
  (`counterexample_thm_Taut_degY_zero`), omits `2 ≤ f.natDegree`
  (`counterexample_thm_Taut_const_f`), omits `f.coeff (f.natDegree - 1) = 0` and maximal `s`
  (`counterexample_thm_Taut_nonvanishing_subleading`), and phrases root-of-unity invariance
  existentially instead of for all `s`-th roots of unity
  (`counterexample_thm_Taut_existential_root_inv`).
-/

public section

namespace Papers.arxiv_2501_10520

open MvPolynomial

/-! ### 1. Private algebraic helpers -/

section PrivateHelpers

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]; rfl
private lemma aeval_X_mem_adjoin {R ι : Type*} [CommSemiring R] {S : Set ι} {i : ι} (hi : i ∈ S)
    (p : Polynomial R) : Polynomial.aeval (X i : MvPolynomial ι R) p ∈ Algebra.adjoin R (X '' S) :=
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
    pderiv i (X j : MvPolynomial ι R) = 0 := by classical rw [pderiv_X, Pi.single_eq_of_ne' hij]
private lemma pderiv_eq_zero_of_mem_adjoin_compl {R ι : Type*} [CommSemiring R] {i : ι}
    {p : MvPolynomial ι R} (hp : p ∈ Algebra.adjoin R (X '' ({i}ᶜ : Set ι))) : pderiv i p = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hv ↦ ?_
  rw [mem_vars_iff_mem_support] at hv; obtain ⟨d, hd, hdi⟩ := hv
  exact (MvPolynomial.mem_adjoin_image_X_iff _ _).mp hp d hd i hdi rfl
private lemma pderiv_aeval_X_of_ne {R ι : Type*} [CommSemiring R] {i j : ι} (hij : i ≠ j)
    (p : Polynomial R) : pderiv i (Polynomial.aeval (X j : MvPolynomial ι R) p) = 0 :=
  pderiv_eq_zero_of_mem_adjoin_compl (aeval_X_mem_adjoin hij.symm p)

private lemma mem_adjoin_compl_iff_pderiv_eq_zero {K ι : Type*} [Field K] [CharZero K] (i : ι)
    (p : MvPolynomial ι K) : p ∈ Algebra.adjoin K (X '' ({i}ᶜ : Set ι)) ↔ pderiv i p = 0 := by
  classical
  refine ⟨pderiv_eq_zero_of_mem_adjoin_compl, fun hp ↦ ?_⟩
  rw [MvPolynomial.mem_adjoin_image_X_iff]; intro d hd j hj hji; subst hji
  have hdi : 1 ≤ d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  let m : ι →₀ ℕ := d - Finsupp.single j 1
  have hmd : m + Finsupp.single j 1 = d := by
    ext k; simp only [Finsupp.coe_add, Finsupp.tsub_apply, Pi.add_apply, m]
    by_cases hkj : k = j
    · subst hkj; simp; omega
    · simp [hkj]
  have hcoeff := congrArg (fun q : MvPolynomial ι K ↦ q.coeff m) hp
  rw [coeff_pderiv, hmd, show ((0 : MvPolynomial ι K).coeff m) = 0 by simp] at hcoeff
  have hne : ((m j : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m j)
  exact (mem_support_iff.mp hd) ((mul_eq_zero.mp hcoeff).resolve_right hne)
private lemma eq_C_of_pderiv_eq_zero_fin2 {K : Type*} [Field K] [CharZero K]
    {p : MvPolynomial (Fin 2) K} (h0 : pderiv 0 p = 0) (h1 : pderiv 1 p = 0) :
    ∃ c : K, p = C c := by
  have hm0 := (mem_adjoin_compl_iff_pderiv_eq_zero 0 p).mpr h0
  have hm1 := (mem_adjoin_compl_iff_pderiv_eq_zero 1 p).mpr h1
  refine ⟨p.coeff 0, ?_⟩; ext d; by_cases hd : d = 0
  · subst hd; simp
  · rw [coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd]; by_contra hne
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hd
    rcases fin2_cases j with rfl | rfl
    · exact (MvPolynomial.mem_adjoin_image_X_iff _ p).mp hm0 d (mem_support_iff.mpr hne) 0 hj rfl
    · exact (MvPolynomial.mem_adjoin_image_X_iff _ p).mp hm1 d (mem_support_iff.mpr hne) 1 hj rfl
private lemma exists_aeval_X_zero_of_pderiv_one_fin2 {K : Type*} [Field K] [CharZero K]
    {h : MvPolynomial (Fin 2) K} (h1 : pderiv 1 h = 0) :
    ∃ r : Polynomial K, Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) r = h := by
  have hm := (mem_adjoin_compl_iff_pderiv_eq_zero 1 h).mpr h1
  have hset : ({1}ᶜ : Set (Fin 2)) = {0} := by ext x; fin_cases x <;> simp
  rwa [hset, Set.image_singleton, Algebra.adjoin_singleton_eq_range_aeval] at hm
private lemma exists_rename_castSucc_of_mem_adjoin_compl_two {R : Type*} [CommSemiring R]
    {h : MvPolynomial (Fin 3) R} (hh : h ∈ Algebra.adjoin R (X '' ({2}ᶜ : Set (Fin 3)))) :
    ∃ q : MvPolynomial (Fin 2) R, rename Fin.castSucc q = h :=
  (Algebra.adjoin_le_iff (S := (rename (Fin.castSucc : Fin 2 → Fin 3) :
      MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 3) R).range)).mpr (by
    rintro _ ⟨j, hj, rfl⟩; rcases fin3_cases j with rfl | rfl | rfl
    · exact ⟨X 0, by simp⟩
    · exact ⟨X 1, by simp⟩
    · exact absurd rfl hj) hh
private lemma exists_aeval_X_zero_of_pderiv_one_two_eq_zero {K : Type*} [Field K] [CharZero K]
    {p : MvPolynomial (Fin 3) K} (h1 : pderiv 1 p = 0) (h2 : pderiv 2 p = 0) :
    ∃ r : Polynomial K, Polynomial.aeval (X 0 : MvPolynomial (Fin 3) K) r = p := by
  obtain ⟨q, rfl⟩ := exists_rename_castSucc_of_mem_adjoin_compl_two
    ((mem_adjoin_compl_iff_pderiv_eq_zero 2 p).mpr h2)
  have hq1 : pderiv (1 : Fin 2) q = 0 := rename_injective Fin.castSucc (Fin.castSucc_injective 2)
    (by rw [← pderiv_rename (Fin.castSucc_injective 2) 1 q, map_zero]; exact h1)
  obtain ⟨r, rfl⟩ := exists_aeval_X_zero_of_pderiv_one_fin2 hq1
  exact ⟨r, by rw [← Polynomial.aeval_algHom_apply]; simp⟩
private lemma map_rename_castSucc_eq {R : Type*} [CommSemiring R]
    (φ : MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R)
    (v : Fin 2 → MvPolynomial (Fin 2) R) (h0 : φ (X 0) = rename Fin.castSucc (v 0))
    (h1 : φ (X 1) = rename Fin.castSucc (v 1)) (g : MvPolynomial (Fin 2) R) :
    φ (rename Fin.castSucc g) = rename Fin.castSucc (aeval v g) :=
  congrArg (fun ψ : MvPolynomial (Fin 2) R →ₐ[R] _ ↦ ψ g)
    (MvPolynomial.algHom_ext (f := φ.toAlgHom.comp (rename Fin.castSucc))
      (g := (rename Fin.castSucc).comp (aeval v)) fun j ↦ by
        rcases fin2_cases j with rfl | rfl <;> simp [h0, h1])
private lemma map_rename_castSucc_self {R : Type*} [CommSemiring R]
    (φ : MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R)
    (h0 : φ (X 0) = X 0) (h1 : φ (X 1) = X 1) (g : MvPolynomial (Fin 2) R) :
    φ (rename Fin.castSucc g) = rename Fin.castSucc g := by
  rw [map_rename_castSucc_eq φ X (by simp [h0]) (by simp [h1]), aeval_X_left_apply]

private noncomputable def finLastPolyEquiv (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  (renameEquiv R finSuccEquivLast).trans (optionEquivLeft R (Fin n))
private lemma finLastPolyEquiv_X_last {R : Type*} [CommSemiring R] (n : ℕ) :
    finLastPolyEquiv R n (X (Fin.last n)) = Polynomial.X := by
  simp [finLastPolyEquiv, finSuccEquivLast_last]
private lemma finLastPolyEquiv_X_castSucc {R : Type*} [CommSemiring R] (n : ℕ) (i : Fin n) :
    finLastPolyEquiv R n (X (Fin.castSucc i)) = Polynomial.C (X i) := by
  simp [finLastPolyEquiv, finSuccEquivLast_castSucc]
private lemma finLastPolyEquiv_C {R : Type*} [CommSemiring R] (n : ℕ) (r : R) :
    finLastPolyEquiv R n (C r) = Polynomial.C (C r) := by simp [finLastPolyEquiv]
private lemma finLastPolyEquiv_rename_castSucc {R : Type*} [CommSemiring R] (n : ℕ)
    (q : MvPolynomial (Fin n) R) :
    finLastPolyEquiv R n (rename Fin.castSucc q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [finLastPolyEquiv_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, rename_X, map_mul, hp, finLastPolyEquiv_X_castSucc, ← map_mul]
private lemma finLastPolyEquiv_symm_monomial {R : Type*} [CommSemiring R] (n k : ℕ)
    (q : MvPolynomial (Fin n) R) :
    (finLastPolyEquiv R n).symm (Polynomial.monomial k q) =
      rename Fin.castSucc q * X (Fin.last n) ^ k :=
  (finLastPolyEquiv R n).injective (by
    rw [AlgEquiv.apply_symm_apply, map_mul, map_pow, finLastPolyEquiv_rename_castSucc,
      finLastPolyEquiv_X_last, Polynomial.C_mul_X_pow_eq_monomial])

private lemma finLastPolyEquiv_pderiv_last {R : Type*} [CommSemiring R] (n : ℕ)
    (p : MvPolynomial (Fin (n + 1)) R) :
    finLastPolyEquiv R n (pderiv (Fin.last n) p) = (finLastPolyEquiv R n p).derivative := by
  classical
  set P := finLastPolyEquiv R n p
  rw [show p = (finLastPolyEquiv R n).symm P from ((finLastPolyEquiv R n).symm_apply_apply p).symm]
  induction P using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, Polynomial.derivative_add]
  | monomial k a =>
    have hpd : pderiv (Fin.last n) (rename (Fin.castSucc : Fin n → Fin (n + 1)) a) = 0 :=
      pderiv_eq_zero_of_notMem_vars fun hv ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
        exact Fin.castSucc_ne_last i hi
    rw [finLastPolyEquiv_symm_monomial, Derivation.leibniz, hpd, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero, Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, mul_one,
      nsmul_eq_mul, map_mul, map_mul, map_natCast, map_pow, finLastPolyEquiv_rename_castSucc,
      finLastPolyEquiv_X_last, Polynomial.derivative_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_natCast]; ring
private lemma finLastPolyEquiv_pderiv_castSucc_coeff {R : Type*} [CommSemiring R] (n : ℕ)
    (i : Fin n) (p : MvPolynomial (Fin (n + 1)) R) (k : ℕ) :
    (finLastPolyEquiv R n (pderiv (Fin.castSucc i) p)).coeff k =
      pderiv i ((finLastPolyEquiv R n p).coeff k) := by
  set P := finLastPolyEquiv R n p
  rw [show p = (finLastPolyEquiv R n).symm P from ((finLastPolyEquiv R n).symm_apply_apply p).symm]
  induction P using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add, map_add, h₁, h₂]
  | monomial m a =>
    rw [finLastPolyEquiv_symm_monomial, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      Derivation.leibniz_pow, pderiv_X_of_ne (Fin.castSucc_ne_last i), smul_zero, smul_zero,
      mul_zero, zero_add, pderiv_rename (Fin.castSucc_injective n) i a, map_mul, map_pow,
      finLastPolyEquiv_rename_castSucc, finLastPolyEquiv_X_last, mul_comm (Polynomial.X ^ m),
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hmk : m = k <;> simp [hmk]
private lemma one_le_natDegree_finLastPolyEquiv {R : Type*} [CommSemiring R] {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) R} (h : 1 ≤ p.degreeOf (Fin.last n)) :
    1 ≤ (finLastPolyEquiv R n p).natDegree := by
  classical
  by_contra h0
  have hp : p = rename Fin.castSucc ((finLastPolyEquiv R n p).coeff 0) :=
    (finLastPolyEquiv R n).injective (by
      rw [finLastPolyEquiv_rename_castSucc, ← Polynomial.eq_C_of_natDegree_eq_zero (by omega)])
  have hdeg : p.degreeOf (Fin.last n) = 0 := by
    rw [hp, degreeOf_eq_sup, ← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]
    intro d hd; by_contra hne
    have hv : Fin.last n ∈ (rename Fin.castSucc ((finLastPolyEquiv R n p).coeff 0)).vars := by
      rw [mem_vars_iff_mem_support]; exact ⟨d, hd, Finsupp.mem_support_iff.mpr hne⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
    exact Fin.castSucc_ne_last i hi
  omega
private lemma finLastPolyEquiv_shiftY {K : Type*} [Field K] (sPoly : Polynomial K)
    (q : MvPolynomial (Fin 2) K) :
    finLastPolyEquiv K 1 (aeval ![X 0, X 1 + Polynomial.aeval (X 0) sPoly] q) =
      (finLastPolyEquiv K 1 q).comp
        (Polynomial.X + Polynomial.C (Polynomial.aeval (X 0) sPoly)) := by
  induction q using MvPolynomial.induction_on with
  | C r => rw [aeval_C, algebraMap_eq, finLastPolyEquiv_C, Polynomial.C_comp]
  | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, Polynomial.add_comp, h₁, h₂]
  | mul_X p₁ j h₁ =>
    rw [map_mul, map_mul, map_mul, Polynomial.mul_comp, h₁]; congr 1
    rcases fin2_cases j with rfl | rfl
    · simp only [aeval_X, Matrix.cons_val_zero]
      rw [show (0 : Fin 2) = Fin.castSucc 0 from rfl, finLastPolyEquiv_X_castSucc,
        Polynomial.C_comp]
    · simp only [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_add]
      rw [show Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) sPoly =
        rename Fin.castSucc (Polynomial.aeval (X 0 : MvPolynomial (Fin 1) K) sPoly) by
          rw [← Polynomial.aeval_algHom_apply]; simp, finLastPolyEquiv_rename_castSucc,
        show (1 : Fin 2) = Fin.last 1 from rfl, finLastPolyEquiv_X_last, Polynomial.X_comp]
private lemma degreeOf_aeval_X_of_ne {R ι : Type*} [CommSemiring R] {i j : ι} (hij : i ≠ j)
    (f : Polynomial R) : (Polynomial.aeval (X j : MvPolynomial ι R) f).degreeOf i = 0 := by
  rw [degreeOf_eq_sup, ← Nat.bot_eq_zero, Finset.sup_eq_bot_iff]
  intro d hd; by_contra hne
  exact (MvPolynomial.mem_adjoin_image_X_iff _ _).mp
    (aeval_X_mem_adjoin (S := ({i}ᶜ : Set ι)) hij.symm f) d hd i
    (Finsupp.mem_support_iff.mpr hne) rfl
private lemma not_dvd_of_finLastPolyEquiv_coeff_one_eq_one {K : Type*} [Field K] [CharZero K]
    {f : Polynomial K} (hf : f ≠ 0) {g : MvPolynomial (Fin 2) K}
    (hg1 : (finLastPolyEquiv K 1 g).coeff 1 = 1) {p : MvPolynomial (Fin 2) K} (hp : Irreducible p)
    (hpf : p ∣ Polynomial.aeval (X 0) f) : ¬ p ∣ g := by
  rintro ⟨r, hr⟩; rcases hpf with ⟨q, hq⟩
  have hq0 : q ≠ 0 := fun h0 ↦
    hf (aeval_X_injective (0 : Fin 2) (by rw [hq, h0, mul_zero, map_zero]))
  have hdeg1 : p.degreeOf 1 = 0 := by
    have h := congrArg (degreeOf (1 : Fin 2)) hq
    rw [degreeOf_aeval_X_of_ne (by decide), degreeOf_mul_eq hp.ne_zero hq0] at h; omega
  have hp1 : pderiv (1 : Fin 2) p = 0 := by
    simpa using iterate_pderiv_eq_zero_of_degreeOf_lt (i := (1 : Fin 2)) (k := 1)
      (by omega : p.degreeOf 1 < 1)
  obtain ⟨u, rfl⟩ := exists_aeval_X_zero_of_pderiv_one_fin2 hp1
  set c : MvPolynomial (Fin 1) K := Polynomial.aeval (X 0) u
  have hp_rename : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) u = rename Fin.castSucc c := by
    change Polynomial.aeval (X 0) u = rename Fin.castSucc (Polynomial.aeval (X 0) u)
    rw [← Polynomial.aeval_algHom_apply]; simp
  have h1 : (1 : MvPolynomial (Fin 1) K) = c * (finLastPolyEquiv K 1 r).coeff 1 := by
    have hm := congrArg (fun v ↦ (finLastPolyEquiv K 1 v).coeff 1) hr
    rwa [hg1, map_mul, hp_rename, finLastPolyEquiv_rename_castSucc, Polynomial.coeff_C_mul] at hm
  exact hp.not_isUnit
    (hp_rename ▸ (isUnit_iff_exists_inv.mpr ⟨_, h1.symm⟩).map (rename Fin.castSucc))
private def fixVarSubgroup {R ι : Type*} [CommSemiring R] (j : ι) :
    Subgroup (MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) where
  carrier := {φ | φ (X j) = X j}
  mul_mem' {σ τ} hσ hτ := by change σ (τ (X j)) = X j; rw [hτ, hσ]
  one_mem' := rfl
  inv_mem' {φ} hφ := φ.injective (by
    change φ (φ.symm (X j)) = φ (X j); rw [φ.apply_symm_apply, hφ])

end PrivateHelpers

/-! ### 2. Three-variable triangular derivation and elementary generators -/

section TriangularDeriv3Defs

variable {R : Type*} [CommSemiring R]

/-- Three-variable triangular derivation
$D = f(X) \frac{\partial}{\partial Y} + g(X, Y) \frac{\partial}{\partial Z}$ on
`MvPolynomial (Fin 3) R`. -/
noncomputable def triangularDeriv3 (f : Polynomial R) (g : MvPolynomial (Fin 2) R) :
    Derivation R (MvPolynomial (Fin 3) R) (MvPolynomial (Fin 3) R) :=
  Polynomial.aeval (X 0 : MvPolynomial (Fin 3) R) f • pderiv (R := R) (1 : Fin 3) +
    rename Fin.castSucc g • pderiv (R := R) (2 : Fin 3)
/-- Definitional unfolding of `triangularDeriv3`. -/
theorem triangularDeriv3_def (f : Polynomial R) (g : MvPolynomial (Fin 2) R) :
    triangularDeriv3 f g =
      Polynomial.aeval (X 0 : MvPolynomial (Fin 3) R) f • pderiv (R := R) (1 : Fin 3) +
        rename Fin.castSucc g • pderiv (R := R) (2 : Fin 3) := by rfl
@[simp, grind =] theorem triangularDeriv3_apply_X_zero (f : Polynomial R)
    (g : MvPolynomial (Fin 2) R) : triangularDeriv3 f g (X 0) = 0 := by simp [triangularDeriv3_def]
@[simp, grind =] theorem triangularDeriv3_apply_X_one (f : Polynomial R)
    (g : MvPolynomial (Fin 2) R) : triangularDeriv3 f g (X 1) = Polynomial.aeval (X 0) f := by
  simp [triangularDeriv3_def]
@[simp, grind =] theorem triangularDeriv3_apply_X_two (f : Polynomial R)
    (g : MvPolynomial (Fin 2) R) : triangularDeriv3 f g (X 2) = rename Fin.castSucc g := by
  simp [triangularDeriv3_def]
/-- Every three-variable derivation `triangularDeriv3 f g` is triangular. -/
theorem isTriangular_triangularDeriv3 (f : Polynomial R) (g : MvPolynomial (Fin 2) R) :
    (triangularDeriv3 f g).IsTriangular := fun i ↦ by
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [triangularDeriv3_apply_X_zero]; exact Subalgebra.zero_mem _
  · rw [triangularDeriv3_apply_X_one]; exact aeval_X_mem_adjoin (by decide : (0 : Fin 3) < 1) f
  · rw [triangularDeriv3_apply_X_two]
    induction g using MvPolynomial.induction_on with
    | C r => rw [rename_C, ← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ r
    | add u v hu hv => rw [map_add]; exact Subalgebra.add_mem _ hu hv
    | mul_X u j hu =>
      rw [map_mul, rename_X]
      refine Subalgebra.mul_mem _ hu (Algebra.subset_adjoin (Set.mem_image_of_mem X ?_))
      rcases fin2_cases j with rfl | rfl <;> decide

end TriangularDeriv3Defs

section ThreeVarGenerators

variable {R : Type*} [CommRing R]

/-- Three-variable elementary shear `(X, Y, Z + r(X))`. -/
noncomputable def shiftZ3 (r : Polynomial R) :
    MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R :=
  elementaryAut 2 1 (Polynomial.aeval (X 0) r)
    (Algebra.adjoin_mono (s := ({X 0} : Set (MvPolynomial (Fin 3) R)))
      (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem X (by decide)))
      (by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨r, rfl⟩))
/-- Definitional unfolding of `shiftZ3`. -/
theorem shiftZ3_def (r : Polynomial R) :
    shiftZ3 r = elementaryAut 2 1 (Polynomial.aeval (X 0) r)
      (Algebra.adjoin_mono (s := ({X 0} : Set (MvPolynomial (Fin 3) R)))
        (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem X (by decide)))
        (by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨r, rfl⟩)) := by rfl
@[simp, grind =] theorem shiftZ3_apply_X_zero (r : Polynomial R) : shiftZ3 r (X 0) = X 0 := by
  rw [shiftZ3_def, elementaryAut_apply_X_of_ne _ _ _ (by decide)]
@[simp, grind =] theorem shiftZ3_apply_X_one (r : Polynomial R) : shiftZ3 r (X 1) = X 1 := by
  rw [shiftZ3_def, elementaryAut_apply_X_of_ne _ _ _ (by decide)]
@[simp, grind =] theorem shiftZ3_apply_X_two (r : Polynomial R) :
    shiftZ3 r (X 2) = X 2 + Polynomial.aeval (X 0) r := by
  rw [shiftZ3_def, elementaryAut_apply_X_self, Units.val_one, C_1, one_mul]
/-- Every `shiftZ3 r` is an elementary automorphism. -/
theorem isElementaryAut_shiftZ3 (r : Polynomial R) : IsElementaryAut (shiftZ3 r) :=
  isElementaryAut_elementaryAut 2 1 (Polynomial.aeval (X 0) r) _

/-- Three-variable elementary scaling automorphism `(λ X, Y, Z)`. -/
noncomputable def scaleX3 (lam : Rˣ) : MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R :=
  elementaryAut 0 lam 0 (Subalgebra.zero_mem _)
/-- Definitional unfolding of `scaleX3`. -/
theorem scaleX3_def (lam : Rˣ) :
    scaleX3 lam = elementaryAut 0 lam 0 (Subalgebra.zero_mem _) := by rfl
@[simp, grind =] theorem scaleX3_apply_X_zero (lam : Rˣ) :
    scaleX3 lam (X 0) = C (lam : R) * X 0 := by
  rw [scaleX3_def, elementaryAut_apply_X_self, add_zero]
@[simp, grind =] theorem scaleX3_apply_X_one (lam : Rˣ) : scaleX3 lam (X 1) = X 1 := by
  rw [scaleX3_def, elementaryAut_apply_X_of_ne _ _ _ (by decide)]
@[simp, grind =] theorem scaleX3_apply_X_two (lam : Rˣ) : scaleX3 lam (X 2) = X 2 := by
  rw [scaleX3_def, elementaryAut_apply_X_of_ne _ _ _ (by decide)]
/-- Every `scaleX3 lam` is an elementary automorphism. -/
theorem isElementaryAut_scaleX3 (lam : Rˣ) : IsElementaryAut (scaleX3 lam) :=
  isElementaryAut_elementaryAut 0 lam 0 _

/-- Three-variable elementary scaling automorphism `(X, λ Y, Z)`. -/
noncomputable def scaleY3 (lam : Rˣ) : MvPolynomial (Fin 3) R ≃ₐ[R] MvPolynomial (Fin 3) R :=
  elementaryAut 1 lam 0 (Subalgebra.zero_mem _)
/-- Definitional unfolding of `scaleY3`. -/
theorem scaleY3_def (lam : Rˣ) :
    scaleY3 lam = elementaryAut 1 lam 0 (Subalgebra.zero_mem _) := by rfl
@[simp, grind =] theorem scaleY3_apply_X_zero (lam : Rˣ) : scaleY3 lam (X 0) = X 0 := by
  rw [scaleY3_def, elementaryAut_apply_X_of_ne _ _ _ (by decide)]
@[simp, grind =] theorem scaleY3_apply_X_one (lam : Rˣ) :
    scaleY3 lam (X 1) = C (lam : R) * X 1 := by
  rw [scaleY3_def, elementaryAut_apply_X_self, add_zero]
@[simp, grind =] theorem scaleY3_apply_X_two (lam : Rˣ) : scaleY3 lam (X 2) = X 2 := by
  rw [scaleY3_def, elementaryAut_apply_X_of_ne _ _ _ (by decide)]
/-- Every `scaleY3 lam` is an elementary automorphism. -/
theorem isElementaryAut_scaleY3 (lam : Rˣ) : IsElementaryAut (scaleY3 lam) :=
  isElementaryAut_elementaryAut 1 lam 0 _

end ThreeVarGenerators

/-! ### 3. Counterexamples and three-variable classification -/

section ThreeVariables

private lemma gcd_erase_zero_X {K : Type*} [Field K] :
    ((Polynomial.X : Polynomial K).support.erase 0).gcd id = 1 := by
  simp
private lemma triangularDeriv3_ne_zero_of_X_one {K : Type*} [Field K] {f : Polynomial K}
    (hf : f ≠ 0) (g : MvPolynomial (Fin 2) K) : triangularDeriv3 f g ≠ 0 := fun h0 ↦
  hf (aeval_X_injective (0 : Fin 3) (by
    simpa [triangularDeriv3_apply_X_one] using congrArg (fun D ↦ D (X 1)) h0))
private lemma triangularDeriv3_ne_zero_of_X_two {K : Type*} [Field K] (f : Polynomial K)
    {g : MvPolynomial (Fin 2) K} (hg : g ≠ 0) : triangularDeriv3 f g ≠ 0 := fun h0 ↦
  hg (rename_injective Fin.castSucc (Fin.castSucc_injective 2) (by
    simpa [triangularDeriv3_apply_X_two] using congrArg (fun D ↦ D (X 2)) h0))
private lemma two_mul_X_pow_ne_zero {K : Type*} [Field K] [CharZero K] (i : Fin 3) (k : ℕ) :
    (2 : MvPolynomial (Fin 3) K) * X i ^ k ≠ 0 := fun h0 ↦
  two_ne_zero (C_injective (Fin 3) K (by
    rw [map_ofNat, map_zero]
    exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero k (X_ne_zero i))))

private lemma mem_shiftZ3_of_mem_closure_one {K : Type*} [Field K]
    {φ : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K}
    (hmem : φ ∈ Subgroup.closure
      ({ψ : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K |
          ∃ r : Polynomial K, ψ = shiftZ3 r} ∪
       {ψ | ∃ lam : Kˣ, (lam : K) ^ 1 = 1 ∧ ψ = scaleX3 lam})) :
    ∃ r : Polynomial K, φ = shiftZ3 r := by
  have hmul : ∀ r₁ r₂ : Polynomial K, shiftZ3 r₁ * shiftZ3 r₂ = shiftZ3 (r₁ + r₂) := fun r₁ r₂ ↦
    AlgEquiv.coe_toAlgHom_injective (algHom_ext fun i ↦ by
      rcases fin3_cases i with rfl | rfl | rfl
      · simp
      · simp
      · change shiftZ3 r₁ (shiftZ3 r₂ (X 2)) = shiftZ3 (r₁ + r₂) (X 2)
        rw [shiftZ3_apply_X_two, map_add, shiftZ3_apply_X_two, ← Polynomial.aeval_algHom_apply,
          shiftZ3_apply_X_zero, shiftZ3_apply_X_two, map_add]; ring)
  have hz : (shiftZ3 (0 : Polynomial K) : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K) =
      1 := AlgEquiv.coe_toAlgHom_injective (algHom_ext fun i ↦ by
        rcases fin3_cases i with rfl | rfl | rfl <;> simp)
  let S : Subgroup (MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K) :=
    { carrier := {ψ | ∃ r : Polynomial K, ψ = shiftZ3 r}
      mul_mem' := by rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩; exact ⟨r₁ + r₂, hmul r₁ r₂⟩
      one_mem' := ⟨0, hz.symm⟩
      inv_mem' := by
        rintro _ ⟨r, rfl⟩
        exact ⟨-r, mul_eq_one_iff_inv_eq.mp (by rw [hmul, add_neg_cancel, hz])⟩ }
  refine (Subgroup.closure_le (K := S)).mpr ?_ hmem
  rintro ψ (⟨r, rfl⟩ | ⟨lam, hlam, rfl⟩)
  · exact ⟨r, rfl⟩
  · refine ⟨0, AlgEquiv.coe_toAlgHom_injective (algHom_ext fun i ↦ ?_)⟩
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [show (lam : K) = 1 by rwa [pow_one] at hlam]

/-- Counterexample showing that the scaling generator must act on `X` (`scaleX3`) rather than `Y`
(`scaleY3`): for `f = X ^ 2`, `h = X`, `s = 2`, and `g = Y`, all hypotheses of the repaired
three-variable classification hold simultaneously (also witnessing joint satisfiability), yet
`scaleY3 (-1)` lies outside `tameIsotropySubgroup (triangularDeriv3 f g)`, whereas `scaleX3 (-1)`
lies inside. -/
theorem counterexample_thm_Taut_wrong_variable {K : Type*} [Field K] [CharZero K] :
    ∃ (f h : Polynomial K) (s : ℕ) (g : MvPolynomial (Fin 2) K),
      0 < s ∧ 2 ≤ f.natDegree ∧ f.coeff (f.natDegree - 1) = 0 ∧
      f = h.comp (Polynomial.X ^ s) ∧ (h.support.erase 0).gcd id = 1 ∧ 1 ≤ g.degreeOf 1 ∧
      (∀ p : MvPolynomial (Fin 2) K, Irreducible p → p ∣ Polynomial.aeval (X 0) f → ¬ p ∣ g) ∧
      (∀ lam : K, lam ^ s = 1 → aeval ![C lam * X 0, X 1] g = g) ∧
      triangularDeriv3 f g ≠ 0 ∧
      scaleY3 (-1 : Kˣ) ∉ tameIsotropySubgroup (triangularDeriv3 f g) ∧
      scaleX3 (-1 : Kˣ) ∈ tameIsotropySubgroup (triangularDeriv3 f g) := by
  refine ⟨Polynomial.X ^ 2, Polynomial.X, 2, X 1, by decide, by simp,
    by simp [Polynomial.coeff_X_pow], by simp, gcd_erase_zero_X, by simp, ?_, fun _ _ ↦ by simp,
    triangularDeriv3_ne_zero_of_X_two _ (X_ne_zero 1), ?_, ?_⟩
  · exact fun p hp hpf ↦ not_dvd_of_finLastPolyEquiv_coeff_one_eq_one
      (pow_ne_zero 2 Polynomial.X_ne_zero)
      (by rw [show (1 : Fin 2) = Fin.last 1 from rfl, finLastPolyEquiv_X_last]; simp) hp hpf
  · intro hmem
    have h1 := ((Derivation.mem_isotropySubgroup_iff_commute _ _).mp
      (tameIsotropySubgroup_le_isotropySubgroup _ hmem)) (X 1)
    simp only [triangularDeriv3_apply_X_one, scaleY3_apply_X_one, map_pow, Polynomial.aeval_X,
      scaleY3_apply_X_zero, Units.val_neg, Units.val_one, map_neg, C_1, neg_mul, one_mul] at h1
    exact two_mul_X_pow_ne_zero (0 : Fin 3) 2 (by linear_combination h1)
  · refine mem_tameIsotropySubgroup_of_isElementaryAut (isElementaryAut_scaleX3 (-1)) ?_
    rw [mem_isotropySubgroup_mvPolynomial_iff, forall_fin_three]; exact ⟨by simp, by simp, by simp⟩

/-- Counterexample showing the necessity of `1 ≤ g.degreeOf 1` in the three-variable
classification: for `f = X ^ 2`, `h = X`, `s = 2`, and `g = X ^ 2 + 1`, all other hypotheses hold,
yet `coordShift 1 1` lies in `tameIsotropySubgroup (triangularDeriv3 f g)` and outside the
subgroup generated by `shiftZ3 r` and `scaleX3 lam` (`lam ^ 2 = 1`). -/
theorem counterexample_thm_Taut_degY_zero {K : Type*} [Field K] [CharZero K] :
    ∃ (f h : Polynomial K) (s : ℕ) (g : MvPolynomial (Fin 2) K),
      0 < s ∧ 2 ≤ f.natDegree ∧ f.coeff (f.natDegree - 1) = 0 ∧
      f = h.comp (Polynomial.X ^ s) ∧ (h.support.erase 0).gcd id = 1 ∧
      (∀ p : MvPolynomial (Fin 2) K, Irreducible p → p ∣ Polynomial.aeval (X 0) f → ¬ p ∣ g) ∧
      (∀ lam : K, lam ^ s = 1 → aeval ![C lam * X 0, X 1] g = g) ∧
      triangularDeriv3 f g ≠ 0 ∧
      coordShift (1 : Fin 3) (1 : K) ∈ tameIsotropySubgroup (triangularDeriv3 f g) ∧
      coordShift (1 : Fin 3) (1 : K) ∉ Subgroup.closure
        ({φ : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K |
            ∃ r : Polynomial K, φ = shiftZ3 r} ∪
         {φ | ∃ lam : Kˣ, (lam : K) ^ s = 1 ∧ φ = scaleX3 lam}) := by
  refine ⟨Polynomial.X ^ 2, Polynomial.X, 2, X 0 ^ 2 + 1, by decide, by simp,
    by simp [Polynomial.coeff_X_pow], by simp, gcd_erase_zero_X, ?_, fun lam hlam ↦ by
      simp only [map_add, map_pow, aeval_X, Matrix.cons_val_zero, map_one, mul_pow, ← C_pow, hlam,
        one_mul],
    triangularDeriv3_ne_zero_of_X_one (pow_ne_zero 2 Polynomial.X_ne_zero) _, ?_, ?_⟩
  · intro p hp hpf hpg
    have hsub := dvd_sub hpg (by simpa using hpf : p ∣ (X 0 : MvPolynomial (Fin 2) K) ^ 2)
    rw [add_sub_cancel_left] at hsub; exact hp.not_isUnit (isUnit_of_dvd_one hsub)
  · refine mem_tameIsotropySubgroup_of_isElementaryAut (isElementaryAut_coordShift 1 1) ?_
    rw [mem_isotropySubgroup_mvPolynomial_iff, forall_fin_three]
    exact ⟨by simp [coordShift_apply_X_of_ne], by simp [coordShift_apply_X_of_ne],
      by simp [coordShift_apply_X_of_ne]⟩
  · intro hmem
    have hfix : coordShift (1 : Fin 3) (1 : K) (X 1) = X 1 :=
      (Subgroup.closure_le (K := fixVarSubgroup (1 : Fin 3))).mpr (by
        rintro φ (⟨r, rfl⟩ | ⟨lam, _, rfl⟩)
        · exact shiftZ3_apply_X_one r
        · exact scaleX3_apply_X_one lam) hmem
    rw [coordShift_apply_X_self, C_1] at hfix
    exact one_ne_zero (add_left_cancel (a := X (1 : Fin 3)) (by rw [add_zero]; exact hfix))

/-- Counterexample showing the necessity of `2 ≤ f.natDegree` (and non-unit `f`) in the
three-variable classification: for `f = 1` and `g = Y` (`s = 1`), the elementary automorphism
`(X, Y, 2 Z - (1 / 2) Y ^ 2)` commutes with `triangularDeriv3 1 (X 1)` and lies outside the
subgroup generated by `{shiftZ3 r}` and `{scaleX3 lam | lam ^ 1 = 1}`. -/
theorem counterexample_thm_Taut_const_f {K : Type*} [Field K] [CharZero K] :
    ∃ (f h : Polynomial K) (s : ℕ) (g : MvPolynomial (Fin 2) K)
      (φ : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K),
      0 < s ∧ f = h.comp (Polynomial.X ^ s) ∧ 1 ≤ g.degreeOf 1 ∧
      (∀ p : MvPolynomial (Fin 2) K, Irreducible p → p ∣ Polynomial.aeval (X 0) f → ¬ p ∣ g) ∧
      (∀ lam : K, lam ^ s = 1 → aeval ![C lam * X 0, X 1] g = g) ∧
      triangularDeriv3 f g ≠ 0 ∧ φ ∈ tameIsotropySubgroup (triangularDeriv3 f g) ∧
      φ ∉ Subgroup.closure
        ({ψ : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K |
            ∃ r : Polynomial K, ψ = shiftZ3 r} ∪
         {ψ | ∃ lam : Kˣ, (lam : K) ^ s = 1 ∧ ψ = scaleX3 lam}) := by
  let u2 : Kˣ := Units.mk0 (2 : K) two_ne_zero
  let hq : MvPolynomial (Fin 3) K := -(C ((2 : K)⁻¹) * X 1 ^ 2)
  have hq_mem : hq ∈ Algebra.adjoin K (X '' ({2}ᶜ : Set (Fin 3))) :=
    Subalgebra.neg_mem _ (Subalgebra.mul_mem _
      (by rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem X (by decide))) 2))
  let φ : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K := elementaryAut 2 u2 hq hq_mem
  have hhq2 : pderiv (2 : Fin 3) hq = 0 := pderiv_eq_zero_of_mem_adjoin_compl hq_mem
  refine ⟨1, 1, 1, X 1, φ, by decide, by simp, by simp,
    fun p hp hpf _ ↦ hp.not_isUnit (isUnit_of_dvd_one (by simpa using hpf)),
    fun _ _ ↦ by simp, triangularDeriv3_ne_zero_of_X_two _ (X_ne_zero 1), ?_, ?_⟩
  · refine mem_tameIsotropySubgroup_of_isElementaryAut
      (isElementaryAut_elementaryAut 2 u2 hq hq_mem) ?_
    rw [mem_isotropySubgroup_mvPolynomial_iff, forall_fin_three]
    refine ⟨by simp [φ, elementaryAut_apply_X_of_ne], by simp [φ, elementaryAut_apply_X_of_ne], ?_⟩
    rw [triangularDeriv3_apply_X_two, rename_X]
    change φ (X 1) = triangularDeriv3 1 (X 1) (φ (X 2))
    rw [elementaryAut_apply_X_of_ne _ _ _ (by decide), elementaryAut_apply_X_self,
      triangularDeriv3_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, map_one,
      one_mul, rename_X]
    have h1 : pderiv (1 : Fin 3) (C (u2 : K) * X 2 + hq) = -(X 1 : MvPolynomial (Fin 3) K) := by
      rw [map_add, pderiv_C_mul, pderiv_X_of_ne (by decide), mul_zero, zero_add]; dsimp only [hq]
      rw [map_neg, pderiv_C_mul, Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, mul_one,
        nsmul_eq_mul, pow_one, Nat.cast_ofNat, ← mul_assoc, ← map_ofNat C 2, ← C_mul,
        inv_mul_cancel₀ two_ne_zero, C_1, one_mul]
    rw [h1, map_add, pderiv_C_mul, pderiv_X_self, mul_one, hhq2, add_zero]
    change (X 1 : MvPolynomial (Fin 3) K) = -(X 1 : MvPolynomial (Fin 3) K) + X 1 * C (2 : K)
    rw [map_ofNat]; ring
  · intro hmem; obtain ⟨r, hr⟩ := mem_shiftZ3_of_mem_closure_one hmem
    have hX2 := congrArg (fun ψ ↦ ψ (X 2)) hr
    rw [show φ (X 2) = C (2 : K) * X 2 + hq from elementaryAut_apply_X_self 2 u2 hq hq_mem,
      shiftZ3_apply_X_two] at hX2
    have hp2 := congrArg (pderiv (2 : Fin 3)) hX2
    rw [map_add, pderiv_C_mul, pderiv_X_self, mul_one, hhq2, add_zero, map_add, pderiv_X_self,
      pderiv_aeval_X_of_ne (by decide), add_zero] at hp2
    have h21 : (2 : K) = 1 := C_injective (Fin 3) K (by rw [C_1]; exact hp2)
    exact one_ne_zero (show (1 : K) = 0 by linear_combination h21)

/-- Counterexample showing the necessity of vanishing subleading coefficient
`f.coeff (f.natDegree - 1) = 0` in the three-variable classification: for `f = X ^ 2 + X`,
`h = f`, `s = 1`, and `g = Y`, all other hypotheses hold, yet `(-X - 1, Y, Z)` lies in
`tameIsotropySubgroup (triangularDeriv3 f g)` and outside the subgroup generated by `{shiftZ3 r}`
and `{scaleX3 lam | lam ^ 1 = 1}`. -/
theorem counterexample_thm_Taut_nonvanishing_subleading {K : Type*} [Field K] [CharZero K] :
    ∃ (f h : Polynomial K) (s : ℕ) (g : MvPolynomial (Fin 2) K)
      (φ : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K),
      0 < s ∧ 2 ≤ f.natDegree ∧ f.coeff (f.natDegree - 1) ≠ 0 ∧
      f = h.comp (Polynomial.X ^ s) ∧ (h.support.erase 0).gcd id = 1 ∧ 1 ≤ g.degreeOf 1 ∧
      (∀ p : MvPolynomial (Fin 2) K, Irreducible p → p ∣ Polynomial.aeval (X 0) f → ¬ p ∣ g) ∧
      (∀ lam : K, lam ^ s = 1 → aeval ![C lam * X 0, X 1] g = g) ∧
      triangularDeriv3 f g ≠ 0 ∧ φ ∈ tameIsotropySubgroup (triangularDeriv3 f g) ∧
      φ ∉ Subgroup.closure
        ({ψ : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K |
            ∃ r : Polynomial K, ψ = shiftZ3 r} ∪
         {ψ | ∃ lam : Kˣ, (lam : K) ^ s = 1 ∧ ψ = scaleX3 lam}) := by
  let f : Polynomial K := Polynomial.X ^ 2 + Polynomial.X
  have hf_deg : f.natDegree = 2 :=
    (Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (p := (Polynomial.X ^ 2 : Polynomial K)) (q := Polynomial.X) (by simp)).trans (by simp)
  have hf_c1 : f.coeff 1 = 1 := by simp [f, Polynomial.coeff_X_pow]
  have hgcd : (f.support.erase 0).gcd id = 1 := Nat.dvd_one.mp (Finset.gcd_dvd (by
    rw [Finset.mem_erase, Polynomial.mem_support_iff, hf_c1]
    exact ⟨one_ne_zero, one_ne_zero⟩))
  have hc_mem : (C (-1 : K) : MvPolynomial (Fin 3) K) ∈
      Algebra.adjoin K (X '' ({0}ᶜ : Set (Fin 3))) := by
    rw [← algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _
  let φ : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K :=
    elementaryAut 0 (-1 : Kˣ) (C (-1 : K)) hc_mem
  refine ⟨f, f, 1, X 1, φ, by decide, by omega, by rw [hf_deg]; simp [hf_c1], by simp [f], hgcd,
    by simp, ?_, fun _ _ ↦ by simp, triangularDeriv3_ne_zero_of_X_two _ (X_ne_zero 1), ?_, ?_⟩
  · exact fun p hp hpf ↦ not_dvd_of_finLastPolyEquiv_coeff_one_eq_one
      (fun h0 ↦ by simp [h0] at hf_deg)
      (by rw [show (1 : Fin 2) = Fin.last 1 from rfl, finLastPolyEquiv_X_last]; simp) hp hpf
  · refine mem_tameIsotropySubgroup_of_isElementaryAut
      (isElementaryAut_elementaryAut 0 (-1 : Kˣ) (C (-1 : K)) hc_mem) ?_
    rw [mem_isotropySubgroup_mvPolynomial_iff, forall_fin_three]; refine ⟨?_, ?_, ?_⟩
    · rw [triangularDeriv3_apply_X_zero, map_zero,
        show φ (X 0) = C ((-1 : Kˣ) : K) * X 0 + C (-1 : K) from
          elementaryAut_apply_X_self 0 (-1 : Kˣ) (C (-1 : K)) hc_mem,
        triangularDeriv3_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      simp
    · rw [triangularDeriv3_apply_X_one,
        show φ (X 1) = X 1 from elementaryAut_apply_X_of_ne _ _ _ (by decide),
        triangularDeriv3_apply_X_one, ← Polynomial.aeval_algHom_apply,
        show φ (X 0) = C ((-1 : Kˣ) : K) * X 0 + C (-1 : K) from
          elementaryAut_apply_X_self 0 (-1 : Kˣ) (C (-1 : K)) hc_mem]
      simp only [f, map_add, map_pow, Polynomial.aeval_X, Units.val_neg, Units.val_one, map_neg,
        C_1]; ring
    · simp [φ, elementaryAut_apply_X_of_ne]
  · intro hmem; obtain ⟨r, hr⟩ := mem_shiftZ3_of_mem_closure_one hmem
    have h0 := congrArg (fun ψ ↦ eval (0 : Fin 3 → K) (ψ (X 0))) hr
    rw [show φ (X 0) = C ((-1 : Kˣ) : K) * X 0 + C (-1 : K) from
      elementaryAut_apply_X_self 0 (-1 : Kˣ) (C (-1 : K)) hc_mem, shiftZ3_apply_X_zero] at h0
    simp at h0

/-- Counterexample showing that root-of-unity invariance `g(λ X, Y) = g(X, Y)` must hold for all
`s`-th roots of unity `λ` rather than merely some `s`-th root of unity: for `f = X ^ 2`, `h = X`,
`s = 2`, and `g = X + Y`, invariance holds for `λ = 1`, yet `scaleX3 (-1)` lies in the claimed
generator subgroup and outside `tameIsotropySubgroup (triangularDeriv3 f g)`. -/
theorem counterexample_thm_Taut_existential_root_inv {K : Type*} [Field K] [CharZero K] :
    ∃ (f h : Polynomial K) (s : ℕ) (g : MvPolynomial (Fin 2) K),
      0 < s ∧ 2 ≤ f.natDegree ∧ f.coeff (f.natDegree - 1) = 0 ∧
      f = h.comp (Polynomial.X ^ s) ∧ (h.support.erase 0).gcd id = 1 ∧ 1 ≤ g.degreeOf 1 ∧
      (∀ p : MvPolynomial (Fin 2) K, Irreducible p → p ∣ Polynomial.aeval (X 0) f → ¬ p ∣ g) ∧
      (∃ lam : K, lam ^ s = 1 ∧ aeval ![C lam * X 0, X 1] g = g) ∧
      triangularDeriv3 f g ≠ 0 ∧
      scaleX3 (-1 : Kˣ) ∈ Subgroup.closure
        ({ψ : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K |
            ∃ r : Polynomial K, ψ = shiftZ3 r} ∪
         {ψ | ∃ lam : Kˣ, (lam : K) ^ s = 1 ∧ ψ = scaleX3 lam}) ∧
      scaleX3 (-1 : Kˣ) ∉ tameIsotropySubgroup (triangularDeriv3 f g) := by
  have heq_g : finLastPolyEquiv K 1 (X 0 + X 1 : MvPolynomial (Fin 2) K) =
      Polynomial.C (X 0) + Polynomial.X := by
    rw [map_add, show (0 : Fin 2) = Fin.castSucc 0 from rfl, finLastPolyEquiv_X_castSucc,
      show (1 : Fin 2) = Fin.last 1 from rfl, finLastPolyEquiv_X_last]
  have hdegY : 1 ≤ (X 0 + X 1 : MvPolynomial (Fin 2) K).degreeOf 1 := by
    rw [degreeOf_eq_sup]
    have hne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
      simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
    exact le_trans (by simp : 1 ≤ (Finsupp.single (1 : Fin 2) 1) 1)
      (Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m 1) (b := Finsupp.single (1 : Fin 2) 1)
        (mem_support_iff.mpr (by simp [coeff_X, hne])))
  refine ⟨Polynomial.X ^ 2, Polynomial.X, 2, X 0 + X 1, by decide, by simp,
    by simp [Polynomial.coeff_X_pow], by simp, gcd_erase_zero_X, hdegY, ?_, ⟨1, by simp, by simp⟩,
    triangularDeriv3_ne_zero_of_X_one (pow_ne_zero 2 Polynomial.X_ne_zero) _,
    Subgroup.subset_closure (Or.inr ⟨-1, by simp, rfl⟩), ?_⟩
  · exact fun p hp hpf ↦ not_dvd_of_finLastPolyEquiv_coeff_one_eq_one
      (pow_ne_zero 2 Polynomial.X_ne_zero) (by rw [heq_g]; simp) hp hpf
  · intro hmem
    have h2 := ((Derivation.mem_isotropySubgroup_iff_commute _ _).mp
      (tameIsotropySubgroup_le_isotropySubgroup _ hmem)) (X 2)
    simp only [triangularDeriv3_apply_X_two, scaleX3_apply_X_two, map_add, rename_X] at h2
    change scaleX3 (-1 : Kˣ) (X 0) + scaleX3 (-1 : Kˣ) (X 1) = X 0 + X 1 at h2
    rw [scaleX3_apply_X_zero, scaleX3_apply_X_one, Units.val_neg, Units.val_one, map_neg, C_1,
      neg_mul, one_mul] at h2
    exact two_mul_X_pow_ne_zero (0 : Fin 3) 1 (by linear_combination -h2)

/-- Over a field `K` of characteristic zero, let `f = h(X ^ s) ∈ K[X]` have degree `n ≥ 2`,
vanishing degree-`(n - 1)` coefficient, and maximal exponent `s`
(`(h.erase 0).support.gcd id = 1`), and let `g ∈ K[X, Y]` have positive `Y`-degree, no common
irreducible factor with `f(X)` in `K[X, Y]`, and satisfy `g(λ X, Y) = g(X, Y)` for every `s`-th
root of unity `λ ∈ K`. Then the tame isotropy subgroup of
$D = f(X) \frac{\partial}{\partial Y} + g(X, Y) \frac{\partial}{\partial Z}$ is generated by
`(X, Y, Z + r(X))` (`r ∈ K[X]`) and `(λ X, Y, Z)` (`λ ^ s = 1`). -/
theorem tameIsotropySubgroup_triangularDeriv3 {K : Type*} [Field K] [CharZero K]
    {f h : Polynomial K} {s : ℕ} {g : MvPolynomial (Fin 2) K}
    (hf : 2 ≤ f.natDegree) (hsub : f.coeff (f.natDegree - 1) = 0)
    (hfeq : f = h.comp (Polynomial.X ^ s)) (hh_gcd : (h.support.erase 0).gcd id = 1)
    (hg_degY : 1 ≤ g.degreeOf 1)
    (hcoprime : ∀ p : MvPolynomial (Fin 2) K, Irreducible p →
      p ∣ Polynomial.aeval (X 0) f → ¬ p ∣ g)
    (hg_inv : ∀ lam : K, lam ^ s = 1 → aeval ![C lam * X 0, X 1] g = g) :
    tameIsotropySubgroup (triangularDeriv3 f g) =
      Subgroup.closure
        ({φ | ∃ r : Polynomial K, φ = shiftZ3 r} ∪
         {φ | ∃ lam : Kˣ, (lam : K) ^ s = 1 ∧ φ = scaleX3 lam}) := by
  let f2 : MvPolynomial (Fin 2) K := Polynomial.aeval (X 0) f
  let f3 : MvPolynomial (Fin 3) K := Polynomial.aeval (X 0) f
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have hf2_ne : f2 ≠ 0 := fun h0 ↦ hf_ne (aeval_X_injective (0 : Fin 2) (by simpa [f2] using h0))
  have hf3_ne : f3 ≠ 0 := fun h0 ↦ hf_ne (aeval_X_injective (0 : Fin 3) (by simpa [f3] using h0))
  have hrg_ne : rename (Fin.castSucc : Fin 2 → Fin 3) g ≠ 0 := fun h0 ↦ by
    have hg0 : g = 0 := rename_injective Fin.castSucc (Fin.castSucc_injective 2) (by simpa using h0)
    simp [hg0] at hg_degY
  have hf2_not_dvd_g : ¬ f2 ∣ g := fun hdvd ↦ by
    have hf2_nu : ¬ IsUnit f2 := fun hu ↦ by
      have hm := hu.map (aeval ![Polynomial.X, (0 : Polynomial K)])
      have hev : aeval ![Polynomial.X, (0 : Polynomial K)] f2 = f := by
        change aeval ![Polynomial.X, (0 : Polynomial K)] (Polynomial.aeval (X 0) f) = f
        rw [← Polynomial.aeval_algHom_apply]; simp
      have := Polynomial.natDegree_eq_zero_of_isUnit (hev ▸ hm); omega
    obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf2_nu hf2_ne
    exact hcoprime p hp_irr hp_dvd (hp_dvd.trans hdvd)
  have hrename_f2 : rename (Fin.castSucc : Fin 2 → Fin 3) f2 = f3 := by
    change rename Fin.castSucc (Polynomial.aeval (X 0) f) = Polynomial.aeval (X 0) f
    rw [← Polynomial.aeval_algHom_apply]; simp
  apply le_antisymm
  · rw [tameIsotropySubgroup_def, Subgroup.closure_le]
    rintro φ ⟨hφ, hiso⟩
    rw [mem_isotropySubgroup_mvPolynomial_iff] at hiso
    obtain ⟨i, u, p, hp, hXi, hXj⟩ := isElementaryAut_iff_exists_apply_X.mp hφ
    rcases fin3_cases i with rfl | rfl | rfl
    · have hX1 : φ (X 1) = X 1 := hXj 1 (by decide)
      have hX2 : φ (X 2) = X 2 := hXj 2 (by decide)
      have hp0 : pderiv (0 : Fin 3) p = 0 := (mem_adjoin_compl_iff_pderiv_eq_zero 0 p).mp hp
      have hcomm0 := hiso 0
      rw [triangularDeriv3_apply_X_zero, map_zero, hXi, triangularDeriv3_def, add_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, map_add, pderiv_C_mul,
        pderiv_X_of_ne (by decide), mul_zero, zero_add, map_add, pderiv_C_mul,
        pderiv_X_of_ne (by decide), mul_zero, zero_add] at hcomm0
      let P : Polynomial (MvPolynomial (Fin 2) K) := finLastPolyEquiv K 2 p
      have heZ_eq : Polynomial.C f2 * finLastPolyEquiv K 2 (pderiv 1 p) +
          Polynomial.C g * P.derivative = 0 := by
        have hmap := congrArg (finLastPolyEquiv K 2) hcomm0.symm
        rwa [map_zero, map_add, map_mul, map_mul,
          show Polynomial.aeval (X 0 : MvPolynomial (Fin 3) K) f = rename Fin.castSucc f2 from
            hrename_f2.symm,
          finLastPolyEquiv_rename_castSucc, finLastPolyEquiv_rename_castSucc,
          show (2 : Fin 3) = Fin.last 2 from rfl, finLastPolyEquiv_pderiv_last] at hmap
      have hcoeff_rel : ∀ k : ℕ, f2 * pderiv 1 (P.coeff k) +
          g * (P.coeff (k + 1) * ((k + 1 : ℕ) : MvPolynomial (Fin 2) K)) = 0 := fun k ↦ by
        have hk := congrArg (fun Q : Polynomial (MvPolynomial (Fin 2) K) ↦ Q.coeff k) heZ_eq
        rwa [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_derivative,
          show (1 : Fin 3) = Fin.castSucc 1 from rfl,
          finLastPolyEquiv_pderiv_castSucc_coeff, ← Nat.cast_succ] at hk
      have hcoeff_pderiv0 : ∀ k : ℕ, pderiv (0 : Fin 2) (P.coeff k) = 0 := fun k ↦ by
        rw [← finLastPolyEquiv_pderiv_castSucc_coeff 2 0 p k]
        change (finLastPolyEquiv K 2 (pderiv 0 p)).coeff k = 0
        rw [hp0, map_zero, Polynomial.coeff_zero]
      have hP_deg0 : P.natDegree = 0 := by
        by_contra hdeg_ne; set n := P.natDegree
        have hP_ne : P ≠ 0 := fun h0 ↦
          hdeg_ne (by dsimp only [n]; rw [h0, Polynomial.natDegree_zero])
        have hlead_ne : P.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
        have hrel_n := hcoeff_rel n
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self n), zero_mul, mul_zero,
          add_zero] at hrel_n
        obtain ⟨c, hc⟩ := eq_C_of_pderiv_eq_zero_fin2 (hcoeff_pderiv0 n)
          ((mul_eq_zero.mp hrel_n).resolve_left hf2_ne)
        have hc_ne : c ≠ 0 := fun h0 ↦ hlead_ne (by rwa [h0, map_zero] at hc)
        have hrel_prev := hcoeff_rel (n - 1)
        rw [show n - 1 + 1 = n by omega, hc,
          show (C c : MvPolynomial (Fin 2) K) * (n : MvPolynomial (Fin 2) K) =
            C (c * (n : K)) by rw [C_mul, map_natCast]] at hrel_prev
        have hcn_ne : c * (n : K) ≠ 0 := mul_ne_zero hc_ne (Nat.cast_ne_zero.mpr hdeg_ne)
        refine hf2_not_dvd_g ⟨-(C (c * (n : K))⁻¹ * pderiv 1 (P.coeff (n - 1))), ?_⟩
        have hmul := congrArg (fun q ↦ C (c * (n : K))⁻¹ * q) hrel_prev
        rw [mul_zero, mul_add, ← mul_assoc, ← mul_assoc, mul_comm (C (c * (n : K))⁻¹) g,
          mul_assoc g, ← C_mul, inv_mul_cancel₀ hcn_ne, C_1, mul_one] at hmul
        linear_combination hmul
      have hrel_0 := hcoeff_rel 0
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < 1), zero_mul,
        mul_zero, add_zero] at hrel_0
      obtain ⟨c, hc⟩ := eq_C_of_pderiv_eq_zero_fin2 (hcoeff_pderiv0 0)
        ((mul_eq_zero.mp hrel_0).resolve_left hf2_ne)
      have hp_eq : p = C c := (finLastPolyEquiv K 2).injective (by
        change P = finLastPolyEquiv K 2 (C c)
        rw [Polynomial.eq_C_of_natDegree_eq_zero hP_deg0, hc, finLastPolyEquiv_C])
      have hX0 : φ (X 0) = C (u : K) * X 0 + C c := by rw [hXi, hp_eq]
      have hcomm1 := hiso 1
      rw [triangularDeriv3_apply_X_one, hX1, triangularDeriv3_apply_X_one,
        ← Polynomial.aeval_algHom_apply, hX0, aeval_comp_linear] at hcomm1
      obtain ⟨hc0, hu_pow⟩ := (eq_comp_C_mul_X_add_C_iff_pow_eq_one hf hsub hfeq hh_gcd
        u.ne_zero).mp (aeval_X_injective (0 : Fin 3) hcomm1.symm)
      refine Subgroup.subset_closure (Or.inr ⟨u, hu_pow,
        AlgEquiv.coe_toAlgHom_injective (algHom_ext fun j ↦ ?_)⟩)
      rcases fin3_cases j with rfl | rfl | rfl
      · change φ (X 0) = scaleX3 u (X 0); rw [hX0, hc0, map_zero, add_zero, scaleX3_apply_X_zero]
      · exact hX1.trans (scaleX3_apply_X_one u).symm
      · exact hX2.trans (scaleX3_apply_X_two u).symm
    · have hX0 : φ (X 0) = X 0 := hXj 0 (by decide)
      have hX2 : φ (X 2) = X 2 := hXj 2 (by decide)
      have hp1 : pderiv (1 : Fin 3) p = 0 := (mem_adjoin_compl_iff_pderiv_eq_zero 1 p).mp hp
      have hcomm1 := hiso 1
      rw [triangularDeriv3_apply_X_one, ← Polynomial.aeval_algHom_apply, hX0, hXi,
        triangularDeriv3_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        map_add, pderiv_C_mul, pderiv_X_self, mul_one, hp1, add_zero, map_add, pderiv_C_mul,
        pderiv_X_of_ne (by decide), mul_zero, zero_add] at hcomm1
      have hrel : C (1 - (u : K)) * f3 = rename Fin.castSucc g * pderiv 2 p := by
        rw [eq_sub_of_add_eq' hcomm1.symm, C_sub, C_1]; ring
      have hu1 : (u : K) = 1 := by
        by_contra hne
        have h1u : (C (1 - (u : K)) : MvPolynomial (Fin 3) K) ≠ 0 := fun h0 ↦
          sub_ne_zero.mpr (Ne.symm hne) (C_injective (Fin 3) K (by simpa using h0))
        have hp2_ne : pderiv (2 : Fin 3) p ≠ 0 := fun h0 ↦
          mul_ne_zero h1u hf3_ne (by rwa [h0, mul_zero] at hrel)
        have hdeg := congrArg (degreeOf (1 : Fin 3)) hrel
        rw [degreeOf_mul_eq h1u hf3_ne, degreeOf_C, zero_add, degreeOf_aeval_X_of_ne (by decide),
          degreeOf_mul_eq hrg_ne hp2_ne, show (1 : Fin 3) = Fin.castSucc 1 from rfl,
          degreeOf_rename_of_injective (Fin.castSucc_injective 2)] at hdeg; omega
      have hp2 : pderiv (2 : Fin 3) p = 0 := by
        rw [hu1, sub_self, C_0, zero_mul] at hrel
        exact (mul_eq_zero.mp hrel.symm).resolve_left hrg_ne
      obtain ⟨sPoly, rfl⟩ := exists_aeval_X_zero_of_pderiv_one_two_eq_zero hp1 hp2
      have hX1 : φ (X 1) = X 1 + Polynomial.aeval (X 0) sPoly := by rw [hXi, hu1, C_1, one_mul]
      have hcomm2 := hiso 2
      rw [triangularDeriv3_apply_X_two, hX2, triangularDeriv3_apply_X_two] at hcomm2
      have hφ_rg := map_rename_castSucc_eq φ ![X 0, X 1 + Polynomial.aeval (X 0) sPoly]
        (by simp [hX0]) (by simp [hX1, ← Polynomial.aeval_algHom_apply]) g
      have hg_shift : aeval ![X 0, X 1 + Polynomial.aeval (X 0) sPoly] g = g :=
        rename_injective Fin.castSucc (Fin.castSucc_injective 2) (hφ_rg ▸ hcomm2)
      have hs0 : sPoly = 0 := aeval_X_injective (0 : Fin 1) (by
        simpa using eq_zero_of_natDegree_pos_of_comp_X_add_C_domain
          (one_le_natDegree_finLastPolyEquiv hg_degY)
          (by rw [← finLastPolyEquiv_shiftY sPoly g, hg_shift]))
      have hφ1 : φ = 1 := AlgEquiv.coe_toAlgHom_injective (algHom_ext fun j ↦ by
        rcases fin3_cases j with rfl | rfl | rfl
        · exact hX0
        · change φ (X 1) = X 1; rw [hX1, hs0, map_zero, add_zero]
        · exact hX2)
      rw [hφ1]; exact Subgroup.one_mem _
    · have hX0 : φ (X 0) = X 0 := hXj 0 (by decide)
      have hX1 : φ (X 1) = X 1 := hXj 1 (by decide)
      obtain ⟨h2, rfl⟩ := exists_rename_castSucc_of_mem_adjoin_compl_two hp
      have hcomm2 := hiso 2
      rw [triangularDeriv3_apply_X_two, map_rename_castSucc_self φ hX0 hX1 g, hXi,
        triangularDeriv3_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, map_add,
        pderiv_C_mul, pderiv_X_of_ne (by decide), mul_zero, zero_add,
        show (1 : Fin 3) = Fin.castSucc 1 from rfl,
        pderiv_rename (Fin.castSucc_injective 2) 1 h2, map_add, pderiv_C_mul, pderiv_X_self,
        mul_one, (mem_adjoin_compl_iff_pderiv_eq_zero 2 _).mp hp, add_zero] at hcomm2
      have hrel2 : C (1 - (u : K)) * g = f2 * pderiv 1 h2 := by
        apply rename_injective Fin.castSucc (Fin.castSucc_injective 2)
        rw [map_mul, map_mul, rename_C, hrename_f2, eq_sub_of_add_eq hcomm2.symm, C_sub, C_1]; ring
      have hu1 : (u : K) = 1 := by
        by_contra hne
        have h1u : 1 - (u : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        refine hf2_not_dvd_g ⟨C (1 - (u : K))⁻¹ * pderiv 1 h2, ?_⟩
        have hmul := congrArg (fun q ↦ C (1 - (u : K))⁻¹ * q) hrel2
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ h1u, C_1, one_mul] at hmul; rw [hmul]; ring
      have hh2_p1 : pderiv (1 : Fin 2) h2 = 0 := by
        rw [hu1, sub_self, C_0, zero_mul] at hrel2
        exact (mul_eq_zero.mp hrel2.symm).resolve_left hf2_ne
      obtain ⟨r, rfl⟩ := exists_aeval_X_zero_of_pderiv_one_fin2 hh2_p1
      refine Subgroup.subset_closure (Or.inl ⟨r,
        AlgEquiv.coe_toAlgHom_injective (algHom_ext fun j ↦ ?_)⟩)
      rcases fin3_cases j with rfl | rfl | rfl
      · exact hX0.trans (shiftZ3_apply_X_zero r).symm
      · exact hX1.trans (shiftZ3_apply_X_one r).symm
      · change φ (X 2) = shiftZ3 r (X 2)
        rw [hXi, hu1, C_1, one_mul, ← Polynomial.aeval_algHom_apply, shiftZ3_apply_X_two]; simp
  · rw [Subgroup.closure_le]
    rintro φ (⟨r, rfl⟩ | ⟨lam, hlam, rfl⟩)
    · refine mem_tameIsotropySubgroup_of_isElementaryAut (isElementaryAut_shiftZ3 r) ?_
      rw [mem_isotropySubgroup_mvPolynomial_iff, forall_fin_three]
      refine ⟨by simp, by rw [triangularDeriv3_apply_X_one, shiftZ3_apply_X_one,
        triangularDeriv3_apply_X_one, ← Polynomial.aeval_algHom_apply, shiftZ3_apply_X_zero], ?_⟩
      rw [triangularDeriv3_apply_X_two, shiftZ3_apply_X_two, triangularDeriv3_def, add_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, map_add, pderiv_X_of_ne (by decide),
        pderiv_aeval_X_of_ne (by decide), add_zero, mul_zero, zero_add, map_add, pderiv_X_self,
        pderiv_aeval_X_of_ne (by decide), add_zero, mul_one]
      exact map_rename_castSucc_self (shiftZ3 r) (shiftZ3_apply_X_zero r) (shiftZ3_apply_X_one r) g
    · refine mem_tameIsotropySubgroup_of_isElementaryAut (isElementaryAut_scaleX3 lam) ?_
      rw [mem_isotropySubgroup_mvPolynomial_iff, forall_fin_three]; refine ⟨by simp, ?_, ?_⟩
      · rw [triangularDeriv3_apply_X_one, scaleX3_apply_X_one, triangularDeriv3_apply_X_one,
          ← Polynomial.aeval_algHom_apply, scaleX3_apply_X_zero]
        have hfcomp :=
          (eq_comp_C_mul_X_add_C_iff_pow_eq_one hf hsub hfeq hh_gcd lam.ne_zero).mpr ⟨rfl, hlam⟩
        have h0 : C (lam : K) * (X 0 : MvPolynomial (Fin 3) K) = C (lam : K) * X 0 + C 0 := by simp
        rw [h0, aeval_comp_linear, ← hfcomp]
      · rw [triangularDeriv3_apply_X_two, scaleX3_apply_X_two, triangularDeriv3_apply_X_two,
          map_rename_castSucc_eq (scaleX3 lam) ![C (lam : K) * X 0, X 1] (by simp) (by simp) g,
          hg_inv (lam : K) hlam]

/-- Concrete rational instantiation of `tameIsotropySubgroup_triangularDeriv3` with
`f = X ^ 2`, `h = X`, `s = 2`, and `g = Y` over `ℚ`. -/
theorem tameIsotropySubgroup_triangularDeriv3_rat :
    tameIsotropySubgroup (triangularDeriv3 (Polynomial.X ^ 2 : Polynomial ℚ) (X 1)) =
      Subgroup.closure
        ({φ | ∃ r : Polynomial ℚ, φ = shiftZ3 r} ∪
         {φ | ∃ lam : ℚˣ, (lam : ℚ) ^ 2 = 1 ∧ φ = scaleX3 lam}) :=
  tameIsotropySubgroup_triangularDeriv3 (K := ℚ) (f := Polynomial.X ^ 2) (h := Polynomial.X)
    (s := 2) (g := X 1) (by simp) (by simp [Polynomial.coeff_X_pow]) (by simp) gcd_erase_zero_X
    (by simp)
    (fun p hp hpf ↦ not_dvd_of_finLastPolyEquiv_coeff_one_eq_one
      (pow_ne_zero 2 Polynomial.X_ne_zero)
      (by rw [show (1 : Fin 2) = Fin.last 1 from rfl, finLastPolyEquiv_X_last]; simp) hp hpf)
    (fun _ _ ↦ by simp)

end ThreeVariables

end Papers.arxiv_2501_10520

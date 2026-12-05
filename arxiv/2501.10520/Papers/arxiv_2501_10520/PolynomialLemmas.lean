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

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Technical Results on Polynomials

This module formalizes the univariate and multivariate polynomial lemmas from Section 1 of
Angelo Bianchi, Adriana Freitas, and Marcelo Veloso, *On the tame isotropy group of a derivation*
(`arXiv:2501.10520`), together with the coordinate-shift, maximal-exponent, and single-variable
substitution divisibility corollaries used in the derivation and tame-isotropy sections.

## Main declarations

- `eq_zero_of_natDegree_pos_of_comp_X_add_C_domain`: over an integral domain of
  characteristic zero, a polynomial of positive degree invariant under `X ↦ X + C c` forces `c = 0`.
- `eq_zero_of_natDegree_pos_of_comp_X_add_C`: specialization of translation rigidity to
  a field of characteristic zero.
- `eq_zero_of_degreeOf_pos_of_aeval_add_C`: multivariate coordinate-shift rigidity for
  a polynomial of positive degree in a variable `j`.
- `eq_comp_C_mul_X_add_C_iff`: characterization of affine invariance
  `g = g.comp (C lam * X + C beta)` for a polynomial `g` of degree at least `2` with vanishing
  subleading coefficient over a characteristic-zero field.
- `eq_comp_C_mul_X_add_C_iff_pow_eq_one`: sharp characterization `beta = 0 ∧ lam ^ s = 1`
  when `g = h.comp (X ^ s)` with `gcd` of the nonzero support exponents of `h` equal to `1`.
- `sub_dvd_aeval_sub_aeval`: divisibility `a - b ∣ aeval a f - aeval b f` in `R[X]`.
- `sub_dvd_aeval_sub_aeval_mvPolynomial`: divisibility `a - b ∣ aeval a f - aeval b f`
  for polynomials over a multivariate polynomial ring.
- `sub_X_dvd_algHom_sub_self`: for an algebra endomorphism `σ` fixing all variables
  except `X j`, `σ (X j) - X j` divides `σ p - p`.

## Source correspondence

- Lemma `\label{fx=fx+b}`: `eq_zero_of_natDegree_pos_of_comp_X_add_C`, generalized to
  characteristic-zero domains in `eq_zero_of_natDegree_pos_of_comp_X_add_C_domain` and
  lifted to multivariate coordinate translations in
  `eq_zero_of_degreeOf_pos_of_aeval_add_C`.
- Lemma `\label{xaxzaz}`: `eq_comp_C_mul_X_add_C_iff`, accompanied by the maximal
  monomial-exponent characterization `eq_comp_C_mul_X_add_C_iff_pow_eq_one`.
- Lemma `\label{divide}`: `sub_dvd_aeval_sub_aeval_mvPolynomial`, generalized to
  arbitrary commutative coefficient rings in `sub_dvd_aeval_sub_aeval` and specialized to
  single-coordinate algebra endomorphisms in `sub_X_dvd_algHom_sub_self`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_10520

section PolynomialLemmas

open Polynomial

/-- Given any polynomial `f` over a commutative semiring `R` of degree `n ≥ 1`, the coefficient of
`X ^ (n - 1)` in `f.comp (X + C c)` equals `f.coeff (n - 1) + n * f.leadingCoeff * c`. -/
private lemma coeff_natDegree_sub_one_comp_X_add_C {R : Type*} [CommSemiring R] {f : Polynomial R}
    (hf : 1 ≤ f.natDegree) (c : R) :
    (f.comp (X + C c)).coeff (f.natDegree - 1) =
      f.coeff (f.natDegree - 1) + (f.natDegree : R) * f.leadingCoeff * c := by
  set n := f.natDegree
  have hdeg : (hasseDeriv (n - 1) f).natDegree < 2 := by
    have hle := natDegree_hasseDeriv_le f (n - 1)
    omega
  have hchoose : n.choose (n - 1) = n := by
    have hsymm : n.choose (n - (n - 1)) = n.choose (n - 1) := Nat.choose_symm (Nat.sub_le n 1)
    rw [← hsymm, Nat.sub_sub_self hf, Nat.choose_one_right]
  rw [← taylor_apply, taylor_coeff, eval_eq_sum_range' hdeg c, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, mul_one, pow_one, hasseDeriv_coeff, zero_add, Nat.choose_self,
    Nat.cast_one, one_mul, hasseDeriv_coeff, show 1 + (n - 1) = n by omega, hchoose,
    coeff_natDegree]

/-- Over an integral domain `R` of characteristic zero, if `f ∈ R[X]` has degree at least `1` and
satisfies `f = f.comp (X + C c)`, then `c = 0`. -/
theorem eq_zero_of_natDegree_pos_of_comp_X_add_C_domain {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {f : Polynomial R} (hf : 1 ≤ f.natDegree) {c : R}
    (hcomp : f = f.comp (X + C c)) : c = 0 := by
  have hcoeff : f.coeff (f.natDegree - 1) = (f.comp (X + C c)).coeff (f.natDegree - 1) :=
    congrArg (fun p ↦ p.coeff (f.natDegree - 1)) hcomp
  rw [coeff_natDegree_sub_one_comp_X_add_C hf c] at hcoeff
  have hmul : (f.natDegree : R) * f.leadingCoeff * c = 0 :=
    add_left_cancel (a := f.coeff (f.natDegree - 1)) (by simpa [add_zero] using hcoeff.symm)
  have hn : (f.natDegree : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : f ≠ 0 := by
    intro h0
    simp [h0] at hf
  have hlead : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hn hlead)

/-- Over a field `K` of characteristic zero, if `f ∈ K[X]` has degree at least `1` and satisfies
`f = f.comp (X + C c)`, then `c = 0`. -/
theorem eq_zero_of_natDegree_pos_of_comp_X_add_C {K : Type*} [Field K] [CharZero K]
    {f : Polynomial K} (hf : 1 ≤ f.natDegree) {c : K} (hcomp : f = f.comp (X + C c)) : c = 0 :=
  eq_zero_of_natDegree_pos_of_comp_X_add_C_domain hf hcomp

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (p : Polynomial R) (lam : R)
    (k : ℕ) : (p.comp (C lam * X)).coeff k = p.coeff k * lam ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, coeff_add, coeff_add, hp, hq, add_mul]
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial,
      coeff_monomial, coeff_monomial]
    by_cases hnk : n = k <;> simp [hnk]

private lemma comp_C_mul_X_add_C_eq {R : Type*} [CommSemiring R] (g : Polynomial R) (lam beta : R) :
    g.comp (C lam * X + C beta) = (g.comp (X + C beta)).comp (C lam * X) := by
  rw [comp_assoc, add_comp, X_comp, C_comp]

private lemma beta_eq_zero_of_comp_C_mul_X_add_C {K : Type*} [Field K] [CharZero K]
    {g : Polynomial K} (hg : 2 ≤ g.natDegree) (hsub : g.coeff (g.natDegree - 1) = 0)
    {lam beta : K} (hlam : lam ≠ 0) (hcomp : g = g.comp (C lam * X + C beta)) : beta = 0 := by
  have hg1 : 1 ≤ g.natDegree := by omega
  have hcoeff : g.coeff (g.natDegree - 1) =
      (g.comp (C lam * X + C beta)).coeff (g.natDegree - 1) :=
    congrArg (fun p ↦ p.coeff (g.natDegree - 1)) hcomp
  rw [comp_C_mul_X_add_C_eq, coeff_comp_C_mul_X, coeff_natDegree_sub_one_comp_X_add_C hg1 beta,
    hsub, zero_add] at hcoeff
  have hprod : (g.natDegree : K) * g.leadingCoeff * beta * lam ^ (g.natDegree - 1) = 0 :=
    hcoeff.symm
  have hlam_pow : lam ^ (g.natDegree - 1) ≠ 0 := pow_ne_zero (g.natDegree - 1) hlam
  have hprod' : (g.natDegree : K) * g.leadingCoeff * beta = 0 :=
    (mul_eq_zero.mp hprod).resolve_right hlam_pow
  have hn : (g.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg0 : g ≠ 0 := by
    intro h0
    simp [h0] at hg
  have hlead : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  exact (mul_eq_zero.mp hprod').resolve_left (mul_ne_zero hn hlead)

private lemma pow_eq_one_of_mem_erase_support {K : Type*} [Field K] {g : Polynomial K} {lam : K}
    (hcomp : g = g.comp (C lam * X)) {k : ℕ} (hk : k ∈ g.support.erase 0) : lam ^ k = 1 := by
  rw [Finset.mem_erase, mem_support_iff] at hk
  have heq : g.coeff k * 1 = g.coeff k * lam ^ k := by
    simpa [coeff_comp_C_mul_X] using congrArg (fun p ↦ p.coeff k) hcomp
  exact (mul_left_cancel₀ hk.2 heq).symm

private lemma comp_X_pow_comp_C_mul_X {R : Type*} [CommRing R] (h : Polynomial R) {s : ℕ}
    {lam : R} (hlam_s : lam ^ s = 1) : (h.comp (X ^ s)).comp (C lam * X) = h.comp (X ^ s) := by
  rw [comp_assoc, X_pow_comp, mul_pow, ← map_pow, hlam_s, map_one, one_mul]

/-- Over a field `K` of characteristic zero, if `g ∈ K[X]` has degree `r ≥ 2` and vanishing
degree-`(r - 1)` coefficient, then for any `lam, beta ∈ K` with `lam ≠ 0`, `g` is invariant under
`X ↦ C lam * X + C beta` if and only if `beta = 0` and `g = h.comp (X ^ s)` for some `h ∈ K[X]` and
`s > 0` with `lam ^ s = 1`. -/
theorem eq_comp_C_mul_X_add_C_iff {K : Type*} [Field K] [CharZero K] {g : Polynomial K}
    (hg : 2 ≤ g.natDegree) (hsub : g.coeff (g.natDegree - 1) = 0) {lam beta : K}
    (hlam : lam ≠ 0) :
    g = g.comp (C lam * X + C beta) ↔
      beta = 0 ∧ ∃ (h : Polynomial K) (s : ℕ), 0 < s ∧ lam ^ s = 1 ∧ g = h.comp (X ^ s) := by
  constructor
  · intro hcomp
    have hbeta : beta = 0 := beta_eq_zero_of_comp_C_mul_X_add_C hg hsub hlam hcomp
    have hcomp0 : g = g.comp (C lam * X) := by simpa [hbeta] using hcomp
    set s := (g.support.erase 0).gcd id
    have hr_mem : g.natDegree ∈ g.support.erase 0 := by
      rw [Finset.mem_erase, mem_support_iff, coeff_natDegree]
      refine ⟨by omega, leadingCoeff_ne_zero.mpr fun h0 ↦ ?_⟩
      simp [h0] at hg
    have hs_ne : s ≠ 0 := by
      intro hs0
      have hr0 : id g.natDegree = 0 := Finset.gcd_eq_zero_iff.mp hs0 g.natDegree hr_mem
      simp only [id_eq] at hr0
      omega
    have hs_pos : 0 < s := Nat.pos_of_ne_zero hs_ne
    have hlam_s : lam ^ s = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one]
      refine Finset.dvd_gcd fun k hk ↦ ?_
      exact orderOf_dvd_iff_pow_eq_one.mpr (pow_eq_one_of_mem_erase_support hcomp0 hk)
    refine ⟨hbeta, g.contract s, s, hs_pos, hlam_s, ?_⟩
    rw [← expand_eq_comp_X_pow]
    ext n
    rw [coeff_expand hs_pos, coeff_contract hs_ne]
    split_ifs with hsn
    · rw [Nat.div_mul_cancel hsn]
    · rcases eq_or_ne n 0 with rfl | hn0
      · exact absurd (dvd_zero s) hsn
      · by_contra hcoeff_ne
        have hn_mem : n ∈ g.support.erase 0 := by
          rw [Finset.mem_erase, mem_support_iff]
          exact ⟨hn0, hcoeff_ne⟩
        exact hsn (Finset.gcd_dvd hn_mem)
  · rintro ⟨rfl, h, s, _, hlam_s, rfl⟩
    simpa using (comp_X_pow_comp_C_mul_X h hlam_s).symm

/-- Over a field `K` of characteristic zero, if `g ∈ K[X]` has degree `r ≥ 2`, vanishing
degree-`(r - 1)` coefficient, and `g = h.comp (X ^ s)` where the greatest common divisor of the
nonzero support exponents of `h` is `1`, then for any `lam, beta ∈ K` with `lam ≠ 0`,
`g = g.comp (C lam * X + C beta)` holds if and only if `beta = 0` and `lam ^ s = 1`. -/
theorem eq_comp_C_mul_X_add_C_iff_pow_eq_one {K : Type*} [Field K] [CharZero K]
    {g h : Polynomial K} {s : ℕ} (hg : 2 ≤ g.natDegree) (hsub : g.coeff (g.natDegree - 1) = 0)
    (hf_eq : g = h.comp (X ^ s)) (hh_gcd : (h.support.erase 0).gcd id = 1) {lam beta : K}
    (hlam : lam ≠ 0) :
    g = g.comp (C lam * X + C beta) ↔ beta = 0 ∧ lam ^ s = 1 := by
  constructor
  · intro hcomp
    have hbeta : beta = 0 := beta_eq_zero_of_comp_C_mul_X_add_C hg hsub hlam hcomp
    have hcomp0 : g = g.comp (C lam * X) := by simpa [hbeta] using hcomp
    have hs_pos : 0 < s := by
      by_contra hs0
      have hs_eq : s = 0 := by omega
      have hdeg0 : g.natDegree = 0 := by
        rw [hf_eq, ← expand_eq_comp_X_pow, hs_eq, expand_zero, natDegree_C]
      omega
    have hlam_s : lam ^ s = 1 := by
      have hdvd : orderOf (lam ^ s) ∣ (h.support.erase 0).gcd id := by
        refine Finset.dvd_gcd fun m hm ↦ ?_
        rw [id_eq, orderOf_dvd_iff_pow_eq_one, ← pow_mul, mul_comm]
        apply pow_eq_one_of_mem_erase_support hcomp0
        rw [Finset.mem_erase, mem_support_iff] at hm ⊢
        refine ⟨mul_ne_zero hm.1 hs_pos.ne', ?_⟩
        rw [hf_eq, ← expand_eq_comp_X_pow, coeff_expand_mul hs_pos]
        exact hm.2
      rw [hh_gcd] at hdvd
      simpa using orderOf_dvd_iff_pow_eq_one.mp hdvd
    exact ⟨hbeta, hlam_s⟩
  · rintro ⟨rfl, hlam_s⟩
    rw [hf_eq]
    simpa using (comp_X_pow_comp_C_mul_X h hlam_s).symm

/-- For any commutative ring `R` and polynomials `f, a, b ∈ R[X]`, `a - b` divides
`Polynomial.aeval a f - Polynomial.aeval b f` in `R[X]`. -/
theorem sub_dvd_aeval_sub_aeval {R : Type*} [CommRing R] (f a b : Polynomial R) :
    a - b ∣ Polynomial.aeval a f - Polynomial.aeval b f := by
  simpa only [aeval_def, ← eval_map] using
    sub_dvd_eval_sub a b (f.map (algebraMap R (Polynomial R)))

end PolynomialLemmas

section MvPolynomialLemmas

open MvPolynomial

/-- Over a field `K` of characteristic zero, if a multivariate polynomial `p ∈ MvPolynomial ι K`
has positive degree in variable `j` and is invariant under shifting `X j` by `C c` while fixing all
other variables, then `c = 0`. -/
theorem eq_zero_of_degreeOf_pos_of_aeval_add_C {K ι : Type*} [Field K] [CharZero K]
    [DecidableEq ι] {p : MvPolynomial ι K} {j : ι} (hdeg : 1 ≤ p.degreeOf j) {c : K}
    (hinv : aeval (fun i ↦ if i = j then MvPolynomial.X j + MvPolynomial.C c else
      MvPolynomial.X i) p = p) : c = 0 := by
  let e : MvPolynomial ι K ≃ₐ[K] Polynomial (MvPolynomial {i : ι // i ≠ j} K) :=
    (renameEquiv K (Equiv.optionSubtypeNe j).symm).trans (optionEquivLeft K {i : ι // i ≠ j})
  set f : Polynomial (MvPolynomial {i : ι // i ≠ j} K) := e p
  have hf_deg : 1 ≤ f.natDegree := by
    rw [degreeOf_eq_natDegree j p] at hdeg
    simpa only [f, e, AlgEquiv.trans_apply, renameEquiv_apply] using hdeg
  let shiftHom : MvPolynomial ι K →ₐ[K] Polynomial (MvPolynomial {i : ι // i ≠ j} K) :=
    ((Polynomial.taylorAlgHom (MvPolynomial.C c : MvPolynomial {i : ι // i ≠ j} K)).restrictScalars
      K).comp e.toAlgHom
  have hhom_eq :
      e.toAlgHom.comp (aeval (fun i ↦ if i = j then MvPolynomial.X j + MvPolynomial.C c else
        MvPolynomial.X i)) = shiftHom :=
    MvPolynomial.algHom_ext fun i ↦ by
      change e (aeval (fun i ↦ if i = j then MvPolynomial.X j + MvPolynomial.C c else
          MvPolynomial.X i) (MvPolynomial.X i)) =
        (e (MvPolynomial.X i)).comp (Polynomial.X + Polynomial.C (MvPolynomial.C c))
      rw [aeval_X]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, map_add, e, AlgEquiv.trans_apply, renameEquiv_apply, rename_X,
          Equiv.optionSubtypeNe_symm_self, optionEquivLeft_X_none, algHom_C, algebraMap_eq,
          optionEquivLeft_C, Polynomial.X_comp]
      · simp only [hij, ↓reduceIte, e, AlgEquiv.trans_apply, renameEquiv_apply, rename_X,
          Equiv.optionSubtypeNe_symm_of_ne hij, optionEquivLeft_X_some, Polynomial.C_comp]
  have hcomp : f = f.comp (Polynomial.X + Polynomial.C (MvPolynomial.C c)) := by
    have heval : (e.toAlgHom.comp (aeval (fun i ↦ if i = j then MvPolynomial.X j + MvPolynomial.C c
        else MvPolynomial.X i))) p =
        shiftHom p := congrArg (fun φ : MvPolynomial ι K →ₐ[K] _ ↦ φ p) hhom_eq
    change e (aeval (fun i ↦ if i = j then MvPolynomial.X j + MvPolynomial.C c else
        MvPolynomial.X i) p) =
      f.comp (Polynomial.X + Polynomial.C (MvPolynomial.C c)) at heval
    rwa [hinv] at heval
  have hCc : (MvPolynomial.C c : MvPolynomial {i : ι // i ≠ j} K) = 0 :=
    eq_zero_of_natDegree_pos_of_comp_X_add_C_domain hf_deg hcomp
  exact C_injective {i : ι // i ≠ j} K (hCc.trans (map_zero MvPolynomial.C).symm)

/-- For any commutative ring `K` and polynomials `f, a, b` over the multivariate polynomial ring
`MvPolynomial ι K`, `a - b` divides `Polynomial.aeval a f - Polynomial.aeval b f`. -/
theorem sub_dvd_aeval_sub_aeval_mvPolynomial {K ι : Type*} [CommRing K]
    (f a b : Polynomial (MvPolynomial ι K)) :
    a - b ∣ Polynomial.aeval a f - Polynomial.aeval b f :=
  sub_dvd_aeval_sub_aeval f a b

/-- If an `R`-algebra endomorphism `σ` of `MvPolynomial ι R` fixes every variable `X i` with
`i ≠ j`, then `σ (X j) - X j` divides `σ p - p` for every `p ∈ MvPolynomial ι R`. -/
theorem sub_X_dvd_algHom_sub_self {R ι : Type*} [CommRing R] {j : ι}
    (σ : MvPolynomial ι R →ₐ[R] MvPolynomial ι R)
    (hfix : ∀ i : ι, i ≠ j → σ (MvPolynomial.X i) = MvPolynomial.X i)
    (p : MvPolynomial ι R) :
    σ (MvPolynomial.X j) - MvPolynomial.X j ∣ σ p - p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [algHom_C]
  | add p q hp hq =>
    have hsub : σ (p + q) - (p + q) = (σ p - p) + (σ q - q) := by
      rw [map_add]
      ring
    rw [hsub]
    exact dvd_add hp hq
  | mul_X p i hp =>
    have hdecomp : σ (p * MvPolynomial.X i) - p * MvPolynomial.X i =
        (σ p - p) * σ (MvPolynomial.X i) + p * (σ (MvPolynomial.X i) - MvPolynomial.X i) := by
      rw [map_mul]
      ring
    rw [hdecomp]
    refine dvd_add (dvd_mul_of_dvd_left hp (σ (MvPolynomial.X i))) ?_
    by_cases hij : i = j
    · subst hij
      exact dvd_mul_left (σ (MvPolynomial.X i) - MvPolynomial.X i) p
    · rw [hfix i hij, sub_self, mul_zero]
      exact dvd_zero (σ (MvPolynomial.X j) - MvPolynomial.X j)

end MvPolynomialLemmas

end Papers.arxiv_2501_10520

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

public import PaperLib.RingTheory.Derivation.ShamsuddinExt
public import Papers.arxiv_2501_10520.TameIsotropy

import Mathlib.Algebra.Polynomial.Derivative
import Papers.arxiv_2501_10520.PolynomialLemmas

/-!
# Shamsuddin Derivations and Tame Isotropy

This module formalizes Section 5 ("Shamsuddin derivations") of Angelo Bianchi, Adriana Freitas,
and Marcelo Veloso, *On the tame isotropy group of a derivation* (`arXiv:2501.10520`), establishing
the coefficient degree obstructions for simple Shamsuddin derivations and the equivalence between
simplicity and triviality of the tame isotropy subgroup on $K[X, Y_0, \dots, Y_{n-1}]$ for
$n \ge 1$ over a field $K$ of characteristic zero.

## Main declarations

- `shamsuddinDerivation_coeff_a_ne_zero`: if a Shamsuddin derivation is simple over a
  characteristic-zero field, then every multiplicative coefficient $a_i(X)$ is nonzero.
- `shamsuddinDerivation_one_le_natDegree_a_or_b`: if a Shamsuddin derivation is simple over a
  characteristic-zero field, then for every $i$, at least one of $a_i(X)$ or $b_i(X)$ has degree
  at least $1$.
- `shamsuddinDerivation_simple_coeff_props`: combined bundle of the two coefficient obstructions.
- `shamsuddinElementaryAut`: elementary automorphism sending $Y_i \mapsto 2 Y_i - h$ and fixing
  $X$ and all $Y_j$ ($j \ne i$), together with its non-triviality (`shamsuddinElementaryAut_ne_one`)
  and isotropy membership (`shamsuddinElementaryAut_mem_isotropySubgroup`).
- `tameIsotropySubgroup_shamsuddinDerivation_eq_bot_of_isSimpleDifferentialRing`: forward
  implication from simplicity to triviality of the tame isotropy subgroup for $n \ge 1$.
- `isSimpleDifferentialRing_of_tameIsotropySubgroup_shamsuddinDerivation_eq_bot`: converse
  implication from triviality of the tame isotropy subgroup to simplicity.
- `isSimpleDifferentialRing_shamsuddinDerivation_iff_tameIsotropySubgroup_eq_bot`: main
  equivalence between simplicity and trivial tame isotropy subgroup for $n \ge 1$.
- `tameIsotropySubgroup_shamsuddinDerivation_rat_one_eq_bot`: explicit positive witness over
  $\mathbb{Q}$ with $n = 1$, $a_0(X) = X$, $b_0(X) = 1$.
- `counterexample_shamsuddin_univariate_ode_claim`: explicit counterexample ($n = 2$,
  $a_i(X) = X$, $b_i(X) = 1$) refuting the intermediate univariate-ODE claim in the converse proof
  of Theorem `\label{shamsuddin}` while confirming the theorem itself.
- `shamsuddinDerivation_zero_simple_and_tameIsotropy_ne_bot`: boundary witness at $n = 0$
  showing that the standing hypothesis $n \ge 1$ is essential.

## Source correspondence

- Lemma `\label{deg>0}`, item `\label{deg>0.1}`: `shamsuddinDerivation_coeff_a_ne_zero`.
- Lemma `\label{deg>0}`, item `\label{deg>0.2}`: `shamsuddinDerivation_one_le_natDegree_a_or_b`,
  bundled in `shamsuddinDerivation_simple_coeff_props`.
- Theorem `\label{shamsuddin}`:
  `isSimpleDifferentialRing_shamsuddinDerivation_iff_tameIsotropySubgroup_eq_bot` (with forward
  direction `tameIsotropySubgroup_shamsuddinDerivation_eq_bot_of_isSimpleDifferentialRing` and
  converse `isSimpleDifferentialRing_of_tameIsotropySubgroup_shamsuddinDerivation_eq_bot`,
  using `shamsuddinElementaryAut`).

## Formalization notes

In the converse proof of Theorem `\label{shamsuddin}` (`tame_isotropy.tex`, lines 584–587), the
compiled text claims that if a multi-variable Shamsuddin derivation $D$ on
$K[X, Y_1, \dots, Y_n]$ is not simple then there exist an index $i$ and a univariate polynomial
$h \in K[X]$ satisfying $h'(X) = a_i(X) h(X) + b_i(X)$. That intermediate claim is false for
$n \ge 2$, as witnessed by `counterexample_shamsuddin_univariate_ode_claim`
($n = 2$, $a_0 = a_1 = X$, $b_0 = b_1 = 1$). The classical Shamsuddin criterion instead produces
$h \in K[X, Y_j : j \ne i]$ solving $D(h) = a_i(X) h + b_i(X)$
(`Derivation.isSimpleDifferentialRing_shamsuddinDerivation_iff`), for which the elementary
automorphism $\sigma(Y_i) = 2 Y_i - h$ still commutes with $D$, so Theorem `\label{shamsuddin}`
itself holds as stated under the section's standing assumption $n \ge 1$.
-/

public section

namespace Papers.arxiv_2501_10520

section Helpers

open Polynomial

/-- Every univariate polynomial evaluated at `MvPolynomial.X none` lies in the subalgebra generated
by all indeterminates other than `MvPolynomial.X (some i)`. -/
private lemma aeval_X_none_mem_adjoin_compl {R ι : Type*} [CommSemiring R] (i : ι)
    (p : Polynomial R) :
    Polynomial.aeval (MvPolynomial.X none : MvPolynomial (Option ι) R) p ∈
      Algebra.adjoin R (MvPolynomial.X '' ({some i}ᶜ : Set (Option ι))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial k r =>
    rw [Polynomial.aeval_monomial]
    refine mul_mem (Subalgebra.algebraMap_mem _ r) (pow_mem ?_ k)
    exact Algebra.subset_adjoin ⟨none, by simp, rfl⟩

/-- Left inverse `MvPolynomial (Option ι) R →ₐ[R] Polynomial R` sending `X none ↦ Polynomial.X`
and every `X (some i) ↦ c`. -/
private noncomputable def evalBaseWith {R ι : Type*} [CommSemiring R] (c : Polynomial R) :
    MvPolynomial (Option ι) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval fun v : Option ι ↦
    match v with
    | none => Polynomial.X
    | some _ => c

private lemma evalBaseWith_X_none {R ι : Type*} [CommSemiring R] (c : Polynomial R) :
    evalBaseWith (ι := ι) c (MvPolynomial.X none) = Polynomial.X := by
  simp [evalBaseWith]

private lemma evalBaseWith_X_some {R ι : Type*} [CommSemiring R] (c : Polynomial R) (i : ι) :
    evalBaseWith (ι := ι) c (MvPolynomial.X (some i)) = c := by
  simp [evalBaseWith]

private lemma evalBaseWith_aeval_X_none {R ι : Type*} [CommSemiring R] (c : Polynomial R)
    (p : Polynomial R) :
    evalBaseWith (ι := ι) c (Polynomial.aeval (MvPolynomial.X none) p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | monomial k r =>
    rw [Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow, evalBaseWith_X_none,
      Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]

private lemma aeval_X_none_injective {R ι : Type*} [CommSemiring R] :
    Function.Injective
      (Polynomial.aeval (R := R) (MvPolynomial.X none : MvPolynomial (Option ι) R)) := by
  intro p q hpq
  have h := congrArg (evalBaseWith (ι := ι) (0 : Polynomial R)) hpq
  rwa [evalBaseWith_aeval_X_none, evalBaseWith_aeval_X_none] at h

/-- Over a characteristic-zero field, every univariate polynomial admits a polynomial
antiderivative. -/
private lemma exists_derivative_eq {K : Type*} [Field K] [CharZero K] (p : Polynomial K) :
    ∃ B : Polynomial K, B.derivative = p := by
  refine ⟨∑ k ∈ p.support,
    Polynomial.C (p.coeff k / ((k + 1 : ℕ) : K)) * Polynomial.X ^ (k + 1), ?_⟩
  rw [Polynomial.derivative_sum]
  calc
    ∑ k ∈ p.support,
        (Polynomial.C (p.coeff k / ((k + 1 : ℕ) : K)) * Polynomial.X ^ (k + 1)).derivative
      = ∑ k ∈ p.support, Polynomial.C (p.coeff k) * Polynomial.X ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hne : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc,
          ← Polynomial.C_mul, div_mul_cancel₀ _ hne, Nat.add_sub_cancel]
    _ = p := p.as_sum_support_C_mul_X_pow.symm

/-- An `R`-algebra endomorphism fixing `X none` fixes every univariate polynomial evaluated at
`X none`. -/
private lemma algHom_aeval_X_none_of_fix {R ι : Type*} [CommSemiring R]
    (φ : MvPolynomial (Option ι) R →ₐ[R] MvPolynomial (Option ι) R)
    (hfix : φ (MvPolynomial.X none) = MvPolynomial.X none) (p : Polynomial R) :
    φ (Polynomial.aeval (MvPolynomial.X none) p) = Polynomial.aeval (MvPolynomial.X none) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
  | monomial k r =>
    rw [Polynomial.aeval_monomial, map_mul, AlgHom.commutes, map_pow, hfix]

/-- A coordinate shift in the base variable `none` acts on `Polynomial.aeval (X none) p` by
univariate substitution `X ↦ X + C α`. -/
private lemma coordShift_none_aeval_X_none {R ι : Type*} [CommRing R] (α : R) (p : Polynomial R) :
    coordShift (none : Option ι) α (Polynomial.aeval (MvPolynomial.X none) p) =
      Polynomial.aeval (MvPolynomial.X none) (p.comp (Polynomial.X + Polynomial.C α)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.add_comp, map_add, hp, hq]
  | monomial k r =>
    rw [Polynomial.aeval_monomial, map_mul, AlgEquiv.commutes, map_pow, coordShift_apply_X_self,
      Polynomial.monomial_comp, Polynomial.aeval_mul, Polynomial.aeval_C, map_pow,
      map_add, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]

/-- Two `R`-algebra evaluations agreeing on all variables other than `v₀` agree on every
polynomial in the subalgebra generated by `X '' {v₀}ᶜ`. -/
private lemma aeval_eq_of_mem_adjoin_X_compl {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {v₀ : ι} {f g : ι → S} (hfg : ∀ v ≠ v₀, f v = g v) {h : MvPolynomial ι R}
    (hh : h ∈ Algebra.adjoin R (MvPolynomial.X '' ({v₀}ᶜ : Set ι))) :
    MvPolynomial.aeval f h = MvPolynomial.aeval g h := by
  have hle : Algebra.adjoin R (MvPolynomial.X '' ({v₀}ᶜ : Set ι)) ≤
      AlgHom.equalizer (MvPolynomial.aeval f) (MvPolynomial.aeval g) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨v, hv, rfl⟩
    change MvPolynomial.aeval f (MvPolynomial.X v) = MvPolynomial.aeval g (MvPolynomial.X v)
    simp only [MvPolynomial.aeval_X]
    exact hfg v hv
  exact hle hh

end Helpers

/-! ### 1. Coefficient obstructions for simple Shamsuddin derivations -/

section SimpleCoefficients

variable {K : Type*} [Field K] [CharZero K]

/-- If a Shamsuddin derivation on $K[X, Y_0, \dots, Y_{n-1}]$ over a field $K$ of characteristic
zero is simple, then every multiplicative coefficient $a_i(X)$ is nonzero. -/
theorem shamsuddinDerivation_coeff_a_ne_zero {n : ℕ} {a b : Fin n → Polynomial K}
    (hD : (Derivation.shamsuddinDerivation a b).IsSimpleDifferentialRing) (i : Fin n) :
    a i ≠ 0 := by
  intro hai
  obtain ⟨B, hB⟩ := exists_derivative_eq (b i)
  refine Derivation.not_isSimpleDifferentialRing_shamsuddinDerivation_of_exists (i := i)
    (h := Polynomial.aeval (MvPolynomial.X none) B)
    (aeval_X_none_mem_adjoin_compl i B) ?_ hD
  rw [Derivation.shamsuddinDerivation_aeval_X_none, hB, hai, map_zero, zero_mul, zero_add]

/-- If a Shamsuddin derivation on $K[X, Y_0, \dots, Y_{n-1}]$ over a field $K$ of characteristic
zero is simple, then for every index $i$, at least one of $a_i(X)$ or $b_i(X)$ has positive
degree in $X$. -/
theorem shamsuddinDerivation_one_le_natDegree_a_or_b {n : ℕ} {a b : Fin n → Polynomial K}
    (hD : (Derivation.shamsuddinDerivation a b).IsSimpleDifferentialRing) (i : Fin n) :
    1 ≤ (a i).natDegree ∨ 1 ≤ (b i).natDegree := by
  classical
  by_contra hdeg
  push Not at hdeg
  have ha0 : (a i).natDegree = 0 := Nat.lt_one_iff.mp hdeg.1
  have hb0 : (b i).natDegree = 0 := Nat.lt_one_iff.mp hdeg.2
  set c_a : K := (a i).coeff 0
  set c_b : K := (b i).coeff 0
  have ha_eq : a i = Polynomial.C c_a := Polynomial.eq_C_of_natDegree_eq_zero ha0
  have hb_eq : b i = Polynomial.C c_b := Polynomial.eq_C_of_natDegree_eq_zero hb0
  have hca_ne : c_a ≠ 0 := by
    intro h0
    apply shamsuddinDerivation_coeff_a_ne_zero hD i
    rw [ha_eq, h0, map_zero]
  set f : MvPolynomial (Option (Fin n)) K :=
    MvPolynomial.C c_a * MvPolynomial.X (some i) + MvPolynomial.C c_b
  have hDf : Derivation.shamsuddinDerivation a b f = MvPolynomial.C c_a * f := by
    have hCa : (Derivation.shamsuddinDerivation a b) (MvPolynomial.C c_a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
    have hCb : (Derivation.shamsuddinDerivation a b) (MvPolynomial.C c_b) = 0 := by
      rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
    rw [map_add, hCb, add_zero, Derivation.leibniz, hCa, smul_eq_mul, smul_eq_mul, mul_zero,
      add_zero, Derivation.shamsuddinDerivation_X_some, ha_eq, hb_eq, Polynomial.aeval_C,
      Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hdiff :
      (Ideal.span {f}).IsDifferential (Derivation.shamsuddinDerivation a b) := by
    refine Ideal.isDifferential_span_singleton_of_mem ?_
    rw [hDf]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  rcases hD.eq_bot_or_eq_top hdiff with hbot | htop
  · have hf0 : f = 0 := Ideal.span_singleton_eq_bot.mp hbot
    let ψ : MvPolynomial (Option (Fin n)) K →ₐ[K] K :=
      MvPolynomial.aeval fun v ↦ if v = some i then (1 : K) else 0
    let ψ₀ : MvPolynomial (Option (Fin n)) K →ₐ[K] K := MvPolynomial.aeval fun _ ↦ (0 : K)
    have h1 : ψ f = 0 := by rw [hf0, map_zero]
    have h0 : ψ₀ f = 0 := by rw [hf0, map_zero]
    simp only [f, ψ, ψ₀, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply, ↓reduceIte, mul_one, mul_zero, zero_add] at h1 h0
    rw [h0, add_zero] at h1
    exact hca_ne h1
  · have h1 : (1 : MvPolynomial (Option (Fin n)) K) ∈ Ideal.span {f} :=
      htop ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp h1
    let ψ : MvPolynomial (Option (Fin n)) K →ₐ[K] K :=
      MvPolynomial.aeval fun v ↦ if v = some i then -c_b / c_a else 0
    have hψf : ψ f = 0 := by
      simp only [f, ψ, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Algebra.algebraMap_self, RingHom.id_apply, ↓reduceIte]
      rw [mul_div_cancel₀ _ hca_ne, neg_add_cancel]
    have hcon := congrArg ψ hq
    rw [map_mul, hψf, zero_mul, map_one] at hcon
    exact zero_ne_one hcon.symm

/-- Combined coefficient conditions for a simple Shamsuddin derivation over a characteristic-zero
field: every $a_i$ is nonzero and at least one of $a_i, b_i$ has degree at least $1$. -/
theorem shamsuddinDerivation_simple_coeff_props {n : ℕ} {a b : Fin n → Polynomial K}
    (hD : (Derivation.shamsuddinDerivation a b).IsSimpleDifferentialRing) (i : Fin n) :
    a i ≠ 0 ∧ (1 ≤ (a i).natDegree ∨ 1 ≤ (b i).natDegree) :=
  ⟨shamsuddinDerivation_coeff_a_ne_zero hD i, shamsuddinDerivation_one_le_natDegree_a_or_b hD i⟩

end SimpleCoefficients

/-! ### 2. Elementary automorphism construction and characterization of simplicity -/

section ShamsuddinIsotropy

variable {K : Type*} [Field K] [CharZero K]

/-- Elementary automorphism of $K[X, Y_0, \dots, Y_{n-1}]$ sending $Y_i \mapsto 2 Y_i - h$ and
fixing $X$ and every $Y_j$ with $j \ne i$, where $h$ does not involve $Y_i$. -/
noncomputable def shamsuddinElementaryAut {n : ℕ} (i : Fin n)
    (h : MvPolynomial (Option (Fin n)) K)
    (hh : h ∈ Algebra.adjoin K (MvPolynomial.X '' ({some i}ᶜ : Set (Option (Fin n))))) :
    MvPolynomial (Option (Fin n)) K ≃ₐ[K] MvPolynomial (Option (Fin n)) K :=
  MvPolynomial.elementaryAut (some i) (Units.mk0 (2 : K) two_ne_zero) (-h)
    (Subalgebra.neg_mem _ hh)

/-- Definitional unfolding of `shamsuddinElementaryAut`. -/
theorem shamsuddinElementaryAut_def {n : ℕ} (i : Fin n) (h : MvPolynomial (Option (Fin n)) K)
    (hh : h ∈ Algebra.adjoin K (MvPolynomial.X '' ({some i}ᶜ : Set (Option (Fin n))))) :
    shamsuddinElementaryAut i h hh =
      MvPolynomial.elementaryAut (some i) (Units.mk0 (2 : K) two_ne_zero) (-h)
        (Subalgebra.neg_mem _ hh) := by
  rfl

/-- Action of `shamsuddinElementaryAut i h hh` on the distinguished variable $Y_i$. -/
@[simp, grind =]
theorem shamsuddinElementaryAut_apply_X_some_self {n : ℕ} (i : Fin n)
    (h : MvPolynomial (Option (Fin n)) K)
    (hh : h ∈ Algebra.adjoin K (MvPolynomial.X '' ({some i}ᶜ : Set (Option (Fin n))))) :
    shamsuddinElementaryAut i h hh (MvPolynomial.X (some i)) =
      2 * MvPolynomial.X (some i) - h := by
  rw [shamsuddinElementaryAut_def, MvPolynomial.elementaryAut_apply_X_self]
  simp [sub_eq_add_neg, map_ofNat]

/-- `shamsuddinElementaryAut i h hh` fixes the base variable $X$. -/
@[simp, grind =]
theorem shamsuddinElementaryAut_apply_X_none {n : ℕ} (i : Fin n)
    (h : MvPolynomial (Option (Fin n)) K)
    (hh : h ∈ Algebra.adjoin K (MvPolynomial.X '' ({some i}ᶜ : Set (Option (Fin n))))) :
    shamsuddinElementaryAut i h hh (MvPolynomial.X none) = MvPolynomial.X none := by
  rw [shamsuddinElementaryAut_def, MvPolynomial.elementaryAut_apply_X_of_ne]
  exact (Option.some_ne_none i).symm

/-- `shamsuddinElementaryAut i h hh` fixes every fiber variable $Y_j$ with $j \ne i$. -/
theorem shamsuddinElementaryAut_apply_X_some_of_ne {n : ℕ} {i j : Fin n} (hji : j ≠ i)
    (h : MvPolynomial (Option (Fin n)) K)
    (hh : h ∈ Algebra.adjoin K (MvPolynomial.X '' ({some i}ᶜ : Set (Option (Fin n))))) :
    shamsuddinElementaryAut i h hh (MvPolynomial.X (some j)) = MvPolynomial.X (some j) := by
  rw [shamsuddinElementaryAut_def, MvPolynomial.elementaryAut_apply_X_of_ne]
  exact fun hEq ↦ hji (Option.some.inj hEq)

/-- `shamsuddinElementaryAut i h hh` is an elementary automorphism. -/
theorem isElementaryAut_shamsuddinElementaryAut {n : ℕ} (i : Fin n)
    (h : MvPolynomial (Option (Fin n)) K)
    (hh : h ∈ Algebra.adjoin K (MvPolynomial.X '' ({some i}ᶜ : Set (Option (Fin n))))) :
    IsElementaryAut (shamsuddinElementaryAut i h hh) :=
  isElementaryAut_elementaryAut (some i) (Units.mk0 (2 : K) two_ne_zero) (-h)
    (Subalgebra.neg_mem _ hh)

/-- In characteristic zero, `shamsuddinElementaryAut i h hh` is never the identity automorphism. -/
theorem shamsuddinElementaryAut_ne_one {n : ℕ} (i : Fin n)
    (h : MvPolynomial (Option (Fin n)) K)
    (hh : h ∈ Algebra.adjoin K (MvPolynomial.X '' ({some i}ᶜ : Set (Option (Fin n))))) :
    shamsuddinElementaryAut i h hh ≠ 1 := by
  classical
  intro h1
  have hX := congrArg (fun φ ↦ φ (MvPolynomial.X (some i))) h1
  rw [shamsuddinElementaryAut_apply_X_some_self, AlgEquiv.one_apply] at hX
  have hXh : MvPolynomial.X (some i) = h := by
    rw [← sub_eq_zero]
    calc
      MvPolynomial.X (some i) - h = (2 * MvPolynomial.X (some i) - h) - MvPolynomial.X (some i) :=
        by ring
      _ = 0 := by rw [hX, sub_self]
  let f₀ : Option (Fin n) → K := fun _ ↦ 0
  let f₁ : Option (Fin n) → K := fun v ↦ if v = some i then 1 else 0
  have hfg : MvPolynomial.aeval f₀ h = MvPolynomial.aeval f₁ h :=
    aeval_eq_of_mem_adjoin_X_compl (fun v hv ↦ by simp [f₀, f₁, hv]) hh
  rw [← hXh, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at hfg
  simp [f₀, f₁] at hfg

/-- If $h \in K[X, Y_j : j \ne i]$ solves $D(h) = a_i(X) h + b_i(X)$ for the Shamsuddin derivation
$D$, then `shamsuddinElementaryAut i h hh` commutes with $D$. -/
theorem shamsuddinElementaryAut_mem_isotropySubgroup {n : ℕ} {a b : Fin n → Polynomial K}
    {i : Fin n} {h : MvPolynomial (Option (Fin n)) K}
    (hh : h ∈ Algebra.adjoin K (MvPolynomial.X '' ({some i}ᶜ : Set (Option (Fin n)))))
    (hode : Derivation.shamsuddinDerivation a b h =
      Polynomial.aeval (MvPolynomial.X none) (a i) * h +
        Polynomial.aeval (MvPolynomial.X none) (b i)) :
    shamsuddinElementaryAut i h hh ∈ (Derivation.shamsuddinDerivation a b).isotropySubgroup := by
  rw [mem_isotropySubgroup_mvPolynomial_iff]
  intro v
  have hfix : ∀ p : Polynomial K,
      shamsuddinElementaryAut i h hh (Polynomial.aeval (MvPolynomial.X none) p) =
        Polynomial.aeval (MvPolynomial.X none) p :=
    fun p ↦ algHom_aeval_X_none_of_fix (shamsuddinElementaryAut i h hh).toAlgHom
      (shamsuddinElementaryAut_apply_X_none i h hh) p
  rcases v with _ | j
  · rw [Derivation.shamsuddinDerivation_X_none, map_one, shamsuddinElementaryAut_apply_X_none,
      Derivation.shamsuddinDerivation_X_none]
  · by_cases hji : j = i
    · subst hji
      have hD2 : Derivation.shamsuddinDerivation a b (2 * MvPolynomial.X (some j)) =
          2 * Derivation.shamsuddinDerivation a b (MvPolynomial.X (some j)) := by
        rw [two_mul, map_add, two_mul]
      rw [Derivation.shamsuddinDerivation_X_some, map_add, map_mul, hfix (a j), hfix (b j),
        shamsuddinElementaryAut_apply_X_some_self, map_sub, hD2,
        Derivation.shamsuddinDerivation_X_some, hode]
      ring
    · rw [Derivation.shamsuddinDerivation_X_some, map_add, map_mul, hfix (a j), hfix (b j),
        shamsuddinElementaryAut_apply_X_some_of_ne hji, Derivation.shamsuddinDerivation_X_some]

/-- Forward direction: for $n \ge 1$ over a characteristic-zero field $K$, every simple Shamsuddin
derivation on $K[X, Y_0, \dots, Y_{n-1}]$ has trivial tame isotropy subgroup. -/
theorem tameIsotropySubgroup_shamsuddinDerivation_eq_bot_of_isSimpleDifferentialRing
    {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → Polynomial K}
    (hD : (Derivation.shamsuddinDerivation a b).IsSimpleDifferentialRing) :
    tameIsotropySubgroup (Derivation.shamsuddinDerivation a b) = ⊥ := by
  rw [tameIsotropySubgroup_eq_bot_iff]
  intro σ hσ hiso
  obtain ⟨v, α, rfl⟩ := eq_coordShift_of_isElementaryAut_of_mem_isotropySubgroup hD hσ hiso
  rw [coordShift_eq_one_iff]
  rcases v with _ | i
  · let i₀ : Fin n := ⟨0, hn⟩
    have hcomm :=
      ((Derivation.mem_isotropySubgroup_iff_commute _ _).mp hiso) (MvPolynomial.X (some i₀))
    rw [Derivation.shamsuddinDerivation_X_some, map_add, map_mul,
      coordShift_none_aeval_X_none, coordShift_none_aeval_X_none,
      coordShift_apply_X_of_ne (Option.some_ne_none i₀),
      Derivation.shamsuddinDerivation_X_some] at hcomm
    have hb_comp : (b i₀).comp (Polynomial.X + Polynomial.C α) = b i₀ := by
      have h0 := congrArg (evalBaseWith (ι := Fin n) (0 : Polynomial K)) hcomm
      simpa only [map_add, map_mul, evalBaseWith_aeval_X_none, evalBaseWith_X_some, mul_zero,
        zero_add] using h0
    have ha_comp : (a i₀).comp (Polynomial.X + Polynomial.C α) = a i₀ := by
      have h1 := congrArg (evalBaseWith (ι := Fin n) (1 : Polynomial K)) hcomm
      simp only [map_add, map_mul, evalBaseWith_aeval_X_none, evalBaseWith_X_some, mul_one] at h1
      rw [hb_comp] at h1
      exact add_right_cancel h1
    rcases shamsuddinDerivation_one_le_natDegree_a_or_b hD i₀ with hda | hdb
    · exact eq_zero_of_natDegree_pos_of_comp_X_add_C hda ha_comp.symm
    · exact eq_zero_of_natDegree_pos_of_comp_X_add_C hdb hb_comp.symm
  · have hcomm :=
      ((Derivation.mem_isotropySubgroup_iff_commute _ _).mp hiso) (MvPolynomial.X (some i))
    have hfix : ∀ p : Polynomial K,
        coordShift (some i) α (Polynomial.aeval (MvPolynomial.X none) p) =
          Polynomial.aeval (MvPolynomial.X none) p :=
      fun p ↦ algHom_aeval_X_none_of_fix (coordShift (some i) α).toAlgHom
        (coordShift_apply_X_of_ne (Option.some_ne_none i).symm) p
    have hCα : Derivation.shamsuddinDerivation a b (MvPolynomial.C α) = 0 := by
      rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
    rw [Derivation.shamsuddinDerivation_X_some, map_add, map_mul, hfix (a i), hfix (b i),
      coordShift_apply_X_self, map_add, hCα, add_zero,
      Derivation.shamsuddinDerivation_X_some] at hcomm
    have hmul :
        Polynomial.aeval (MvPolynomial.X none : MvPolynomial (Option (Fin n)) K) (a i) *
          MvPolynomial.C α = 0 := by
      have hcancel : Polynomial.aeval (MvPolynomial.X none) (a i) * MvPolynomial.X (some i) +
          Polynomial.aeval (MvPolynomial.X none) (a i) * MvPolynomial.C α =
            Polynomial.aeval (MvPolynomial.X none) (a i) * MvPolynomial.X (some i) + 0 := by
        have h' := add_right_cancel hcomm
        simpa only [mul_add, add_zero] using h'
      exact add_left_cancel hcancel
    rcases mul_eq_zero.mp hmul with hai | hα
    · exfalso
      apply shamsuddinDerivation_coeff_a_ne_zero hD i
      exact aeval_X_none_injective (hai.trans (map_zero _).symm)
    · exact MvPolynomial.C_injective _ _ (hα.trans (map_zero _).symm)

/-- Converse direction: over a characteristic-zero field $K$, if the tame isotropy subgroup of a
Shamsuddin derivation on $K[X, Y_0, \dots, Y_{n-1}]$ is trivial, then the derivation is simple. -/
theorem isSimpleDifferentialRing_of_tameIsotropySubgroup_shamsuddinDerivation_eq_bot
    {n : ℕ} {a b : Fin n → Polynomial K}
    (hbot : tameIsotropySubgroup (Derivation.shamsuddinDerivation a b) = ⊥) :
    (Derivation.shamsuddinDerivation a b).IsSimpleDifferentialRing := by
  rw [Derivation.isSimpleDifferentialRing_shamsuddinDerivation_iff]
  rintro i ⟨h, hh_mem, hh_eq⟩
  exact shamsuddinElementaryAut_ne_one i h hh_mem
    ((tameIsotropySubgroup_eq_bot_iff.mp hbot) _
      (isElementaryAut_shamsuddinElementaryAut i h hh_mem)
      (shamsuddinElementaryAut_mem_isotropySubgroup hh_mem hh_eq))

/-- Over a field $K$ of characteristic zero, for any $n \ge 1$, a Shamsuddin derivation
$D = \partial_X + \sum_{i} (a_i(X) Y_i + b_i(X)) \partial_{Y_i}$ on $K[X, Y_0, \dots, Y_{n-1}]$
is simple if and only if its tame isotropy subgroup is trivial. The hypothesis $n \ge 1$ is
essential, since at $n = 0$ the base derivation $\partial_X$ is simple yet commutes with every
translation $X \mapsto X + c$. -/
theorem isSimpleDifferentialRing_shamsuddinDerivation_iff_tameIsotropySubgroup_eq_bot
    {n : ℕ} (hn : 1 ≤ n) (a b : Fin n → Polynomial K) :
    (Derivation.shamsuddinDerivation a b).IsSimpleDifferentialRing ↔
      tameIsotropySubgroup (Derivation.shamsuddinDerivation a b) = ⊥ :=
  ⟨tameIsotropySubgroup_shamsuddinDerivation_eq_bot_of_isSimpleDifferentialRing hn,
    isSimpleDifferentialRing_of_tameIsotropySubgroup_shamsuddinDerivation_eq_bot⟩

end ShamsuddinIsotropy

/-! ### 3. Domain-authentic witnesses and counterexamples -/

section Witnesses

/-- Positive witness over $\mathbb{Q}$ ($n = 1$, $a_0(X) = X$, $b_0(X) = 1$): the simple
Shamsuddin derivation $\partial_X + (X Y_0 + 1)\partial_{Y_0}$ on $\mathbb{Q}[X, Y_0]$ has trivial
tame isotropy subgroup. -/
theorem tameIsotropySubgroup_shamsuddinDerivation_rat_one_eq_bot :
    tameIsotropySubgroup
      (Derivation.shamsuddinDerivation (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℚ))
        (fun _ : Fin 1 ↦ (1 : Polynomial ℚ))) = ⊥ :=
  (isSimpleDifferentialRing_shamsuddinDerivation_iff_tameIsotropySubgroup_eq_bot
    le_rfl _ _).mp Derivation.isSimpleDifferentialRing_shamsuddinDerivation_rat_one

/-- Counterexample refuting the intermediate univariate-ODE claim in the converse proof for
$n \ge 2$: over any field $K$ of characteristic zero, the Shamsuddin derivation on
$K[X, Y_0, Y_1]$ with $a_0(X) = a_1(X) = X$ and $b_0(X) = b_1(X) = 1$ is not simple and has
nontrivial tame isotropy subgroup, yet neither univariate ODE $h'(X) = a_i(X) h(X) + b_i(X)$
admits a polynomial solution $h \in K[X]$. -/
theorem counterexample_shamsuddin_univariate_ode_claim {K : Type*} [Field K] [CharZero K] :
    let a : Fin 2 → Polynomial K := fun _ ↦ Polynomial.X
    let b : Fin 2 → Polynomial K := fun _ ↦ 1
    ¬ (Derivation.shamsuddinDerivation a b).IsSimpleDifferentialRing ∧
      (∀ i : Fin 2, ¬ ∃ h : Polynomial K, h.derivative = a i * h + b i) ∧
      tameIsotropySubgroup (Derivation.shamsuddinDerivation a b) ≠ ⊥ := by
  intro a b
  have hnotSimple : ¬ (Derivation.shamsuddinDerivation a b).IsSimpleDifferentialRing := by
    refine Derivation.not_isSimpleDifferentialRing_shamsuddinDerivation_of_exists
      (i := (1 : Fin 2)) (h := MvPolynomial.X (some (0 : Fin 2))) ?_ ?_
    · exact Algebra.subset_adjoin ⟨some (0 : Fin 2), by decide, rfl⟩
    · rw [Derivation.shamsuddinDerivation_X_some]
  refine ⟨hnotSimple, ?_, fun hbot ↦
    hnotSimple (isSimpleDifferentialRing_of_tameIsotropySubgroup_shamsuddinDerivation_eq_bot hbot)⟩
  rintro i ⟨h, hh⟩
  change h.derivative = Polynomial.X * h + 1 at hh
  by_cases h0 : h = 0
  · subst h0
    simp at hh
  · have hdeg_mul : (Polynomial.X * h).natDegree = h.natDegree + 1 :=
      Polynomial.natDegree_X_mul h0
    have hdeg_rhs : (Polynomial.X * h + 1).natDegree = h.natDegree + 1 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact hdeg_mul
      · rw [Polynomial.natDegree_one, hdeg_mul]
        exact Nat.succ_pos _
    have hdeg_lhs : h.derivative.natDegree ≤ h.natDegree :=
      (Polynomial.natDegree_derivative_le h).trans (Nat.sub_le _ _)
    rw [hh, hdeg_rhs] at hdeg_lhs
    omega

/-- Boundary witness at $n = 0$: over any field $K$ of characteristic zero, the $0$-fiber
Shamsuddin derivation on $K[X]$ is simple, yet its tame isotropy subgroup is nontrivial because
every coordinate translation $X \mapsto X + c$ commutes with $\partial_X$. -/
theorem shamsuddinDerivation_zero_simple_and_tameIsotropy_ne_bot {K : Type*} [Field K]
    [CharZero K] (a b : Fin 0 → Polynomial K) :
    (Derivation.shamsuddinDerivation a b).IsSimpleDifferentialRing ∧
      tameIsotropySubgroup (Derivation.shamsuddinDerivation a b) ≠ ⊥ := by
  refine ⟨Derivation.isSimpleDifferentialRing_shamsuddinDerivation_zero a b, fun hbot ↦ ?_⟩
  have hiso : coordShift (none : Option (Fin 0)) (1 : K) ∈
      (Derivation.shamsuddinDerivation a b).isotropySubgroup := by
    rw [mem_isotropySubgroup_mvPolynomial_iff]
    intro v
    rcases v with _ | i
    · have hC1 : Derivation.shamsuddinDerivation a b (MvPolynomial.C (1 : K)) = 0 := by
        rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
      rw [Derivation.shamsuddinDerivation_X_none, map_one, coordShift_apply_X_self, map_add,
        Derivation.shamsuddinDerivation_X_none, hC1, add_zero]
    · exact Fin.elim0 i
  have h1 : coordShift (none : Option (Fin 0)) (1 : K) = 1 :=
    (tameIsotropySubgroup_eq_bot_iff.mp hbot) _ (isElementaryAut_coordShift none 1) hiso
  exact one_ne_zero (coordShift_eq_one_iff.mp h1)

end Witnesses

end Papers.arxiv_2501_10520

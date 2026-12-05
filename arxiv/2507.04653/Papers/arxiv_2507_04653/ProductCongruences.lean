module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin-Yue Li, Rong-Hua Wang, "$q$-Congruences
   for Z.-W. Sun's generalized polynomials $w^{(α)}_k(x)$", arXiv:2507.04653,
   https://arxiv.org/abs/2507.04653v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_04653/README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Papers.arxiv_2507_04653.Defs
public import Papers.arxiv_2507_04653.QLucas
public import Papers.arxiv_2507_04653.QSunPoly

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Product $q$-Congruences and Z.-W. Sun's Conjecture 5.4(i)–(ii)

This module formalizes Section 4 and the product congruence theorems of Li and Wang
(`arXiv:2507.04653v1`), all proved under standard Lean axioms:

* Repaired Section 4 cyclotomic congruence (`\eqref{eq:n-2Wk(x)wk+1(x)}`) with the corrected
  factor $[2(k + 1)]_q$, together with an explicit compiling counterexample to the printed
  $[k + 1]_q$ factor at $\alpha = m = r = 1, n = d = 4$.
* Theorem 1.6: $q$-congruence modulo $[n]_q$ for pairwise products
  $(w_k^{(\alpha)}(x; q) w_{k + 1}^{(\alpha)}(x; q))^m$.
* Theorem 1.7: general $2\beta$-fold product $q$-congruence
  modulo $[n]_q$ for all $\alpha, \beta, m, n, r \ge 1$.
* Theorem 1.8: $q = 1$ specialization and exact integrality modulo
  $\mathrm{lcm}(n, n + 1, \dots, n + 2\beta + 1)$ in both $\mathbb{Z}[x]$ divisibility and
  $\mathbb{Q}[x]$ integrality forms.
* Corollaries confirming Z.-W. Sun's Conjecture 5.4(i) (`\eqref{coj:(i)}`) and
  Conjecture 5.4(ii) (`\eqref{coj:(ii)}`).

## Source correspondence

* Section 4, `\label{eq:n-2Wk(x)wk+1(x)}`–`\label{eq:d>4 substitute}` of `arXiv:2507.04653v1`:
  `qCongruence_pair_range_sub_one_mod_cyclotomic`, `eq4_3_printed_counterexample`.
* Section 1, Theorem 1.6: `qCongruence_pair_mod_qInt`.
* Section 1, Theorem 1.7:
  `qCongruence_prod_mod_cyclotomic`, `qCongruence_prod_mod_qInt`.
* Section 1, $q = 1$ reduction & Theorem 1.8:
  `dvd_two_mul_sum_prod_genSunPoly_range_sub_one`, `add_dvd_two_mul_sum_prod_genSunPoly`,
  `lcm_dvd_two_mul_sum_prod_genSunPoly`, `two_div_lcm_mul_sum_prod_genSunPoly_mem_intPoly`.
* Section 1, Conjecture 1.2 (`\eqref{coj:(i)}`, `\eqref{coj:(ii)}`):
  `sun_conj_5_4_i_dvd`, `sun_conj_5_4_i`, `sun_conj_5_4_ii_dvd`, `sun_conj_5_4_ii`.

## Formalization Notes

* Section 4, `\label{eq:n-2Wk(x)wk+1(x)}` (`arXiv:2507.04653v1`, lines 544–549) prints $[k + 1]$
  in place of $[2(k + 1)]$; disproved at $\alpha = m = r = 1, n = d = 4$ by
  `eq4_3_printed_counterexample` and repaired in `qCongruence_pair_range_sub_one_mod_cyclotomic`.
-/

public section

namespace Papers.arxiv_2507_04653

open scoped Polynomial LaurentPolynomial

/-! ### 1. Algebraic and cyclotomic congruence helpers -/

private lemma dvd_mul_sub_mul {R : Type*} [CommRing R] {m x₁ y₁ x₂ y₂ : R}
    (h1 : m ∣ x₁ - y₁) (h2 : m ∣ x₂ - y₂) : m ∣ x₁ * x₂ - y₁ * y₂ := by
  have heq : x₁ * x₂ - y₁ * y₂ = (x₁ - y₁) * x₂ + y₁ * (x₂ - y₂) := by ring
  rw [heq]
  exact dvd_add (dvd_mul_of_dvd_left h1 x₂) (dvd_mul_of_dvd_right h2 y₁)

private lemma dvd_mul3_sub_mul3 {R : Type*} [CommRing R] {m x₁ y₁ x₂ y₂ x₃ y₃ : R}
    (h1 : m ∣ x₁ - y₁) (h2 : m ∣ x₂ - y₂) (h3 : m ∣ x₃ - y₃) :
    m ∣ x₁ * x₂ * x₃ - y₁ * y₂ * y₃ :=
  dvd_mul_sub_mul (dvd_mul_sub_mul h1 h2) h3

private lemma dvd_prod_sub_prod {ι R : Type*} [CommRing R] (s : Finset ι) {m : R}
    {f g : ι → R} (h : ∀ i ∈ s, m ∣ f i - g i) :
    m ∣ (∏ i ∈ s, f i) - (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact dvd_mul_sub_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma laurentCyclotomic_dvd_laurentQInt_of_dvd {d : ℕ} (hd1 : 1 < d) {z : ℤ}
    (hdvd : (d : ℤ) ∣ z) : laurentCyclotomic d ∣ laurentQInt z := by
  obtain ⟨a, rfl⟩ := hdvd
  have h := laurentCyclotomic_dvd_laurentQInt_add_mul hd1 a 0
  simpa [mul_comm] using h

private lemma laurentCyclotomic_dvd_laurentQInt_sub {d : ℕ} (hd1 : 1 < d) {x y : ℤ}
    (hmod : (d : ℤ) ∣ x - y) :
    laurentCyclotomic d ∣ laurentQInt x - laurentQInt y := by
  obtain ⟨a, ha⟩ := hmod
  rw [show x = a * (d : ℤ) + y by linarith]
  exact laurentCyclotomic_dvd_laurentQInt_add_mul hd1 a y

private lemma laurentCyclotomic_dvd_T_sub {d : ℕ} {x y : ℤ} (hmod : (d : ℤ) ∣ x - y) :
    laurentCyclotomic d ∣ LaurentPolynomial.T x - LaurentPolynomial.T y := by
  obtain ⟨a, ha⟩ := hmod
  rw [show x = a * (d : ℤ) + y by linarith, LaurentPolynomial.T_add]
  have heq : (LaurentPolynomial.T (a * (d : ℤ)) * LaurentPolynomial.T y -
      LaurentPolynomial.T y : ℤ[T;T⁻¹]) =
      (LaurentPolynomial.T (a * (d : ℤ)) - 1) * LaurentPolynomial.T y := by ring
  rw [heq]
  exact dvd_mul_of_dvd_left (laurentCyclotomic_dvd_T_mul_sub_one d a) _

private lemma C_laurentCyclotomic_dvd_C_sub {d : ℕ} {u v : ℤ[T;T⁻¹]}
    (h : laurentCyclotomic d ∣ u - v) :
    Polynomial.C (laurentCyclotomic d) ∣ Polynomial.C u - Polynomial.C v := by
  rw [← map_sub]
  exact map_dvd Polynomial.C h

private lemma laurentQInt_dvd_two_mul (n : ℤ) :
    laurentQInt n ∣ laurentQInt (2 * n) := by
  rw [show 2 * n = n + n by ring, laurentQInt_add]
  exact ⟨1 + LaurentPolynomial.T n, by ring⟩

private lemma laurentQInt_cancel_mul (c : ℤ[T;T⁻¹]) (k a E e₁ e₂ : ℤ)
    (he₁ : e₁ = E + a) (he₂ : e₂ = E + (a + k)) :
    c * laurentQInt k * LaurentPolynomial.T e₁ +
      c * laurentQInt (-k) * LaurentPolynomial.T e₂ = 0 := by
  rw [he₁, he₂, LaurentPolynomial.T_add, LaurentPolynomial.T_add]
  linear_combination c * LaurentPolynomial.T E * laurentQInt_mul_T_add_neg k a

private lemma C_dvd_iff_forall_dvd_coeff_int (c : ℤ) (P : ℤ[X]) :
    Polynomial.C c ∣ P ↔ ∀ i : ℕ, c ∣ P.coeff i := by
  classical
  refine ⟨fun ⟨Q, hQ⟩ i ↦ ?_, fun h ↦ ?_⟩
  · rw [hQ, Polynomial.coeff_C_mul]
    exact dvd_mul_right c (Q.coeff i)
  · choose q hq using h
    refine ⟨∑ i ∈ P.support, Polynomial.C (q i) * Polynomial.X ^ i, ?_⟩
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← map_mul, ← hq i]

private lemma dvd_ascFactorial_int_of_lt {k β j : ℕ} (hj : j < β) :
    ((k : ℤ) + (j : ℤ)) ∣ (k.ascFactorial β : ℤ) := by
  rw [cast_ascFactorial_eq_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)

private lemma dvd_ascFactorial_mul_or_mid_of_dvd_add {d k β t : ℕ} (ht : t ≤ 2 * β)
    (hdvd : d ∣ k + t) :
    (d : ℤ) ∣ (k.ascFactorial β : ℤ) * ((k + β + 1).ascFactorial β : ℤ) ∨
      (d : ℤ) ∣ ((k : ℤ) + (β : ℤ)) := by
  have hdvd_z : (d : ℤ) ∣ (k : ℤ) + (t : ℤ) := by exact_mod_cast hdvd
  by_cases h1 : t < β
  · exact Or.inl (dvd_mul_of_dvd_left (dvd_trans hdvd_z (dvd_ascFactorial_int_of_lt h1)) _)
  · by_cases h2 : t = β
    · subst h2; exact Or.inr hdvd_z
    · have hj : t - (β + 1) < β := by omega
      have hcast : ((k + β + 1 : ℕ) : ℤ) + ((t - (β + 1) : ℕ) : ℤ) = (k : ℤ) + (t : ℤ) := by
        omega
      refine Or.inl (dvd_mul_of_dvd_right (dvd_trans hdvd_z ?_) _)
      rw [← hcast]
      exact dvd_ascFactorial_int_of_lt hj

private lemma sum_range_mul_eq_double_sum {M : Type*} [AddCommMonoid M] (h d : ℕ)
    (f : ℕ → M) :
    ∑ k ∈ Finset.range (h * d), f k =
      ∑ a ∈ Finset.range h, ∑ b ∈ Finset.range d, f (a * d + b) := by
  induction h with
  | zero => simp
  | succ h ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

@[to_additive]
private lemma prod_range_rev {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ i ∈ Finset.range n, f (n - 1 - i) = ∏ i ∈ Finset.range n, f i :=
  Finset.prod_bij (fun i _ ↦ n - 1 - i)
    (fun _ hi ↦ by rw [Finset.mem_range] at hi ⊢; omega)
    (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_range] at h₁ h₂; omega)
    (fun j hj ↦ ⟨n - 1 - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
      by rw [Finset.mem_range] at hj; omega⟩)
    fun _ _ ↦ rfl

private lemma sum_Icc_one_reflect {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ b ∈ Finset.Icc 1 m, f b = ∑ b ∈ Finset.Icc 1 m, f (m + 1 - b) :=
  Finset.sum_bij (fun b _ ↦ m + 1 - b)
    (fun _ hb ↦ by rw [Finset.mem_Icc] at hb ⊢; omega)
    (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
    (fun b' hb' ↦ ⟨m + 1 - b', Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hb'; omega),
      by rw [Finset.mem_Icc] at hb'; omega⟩)
    fun _ hb ↦ by rw [Finset.mem_Icc] at hb; congr 1; omega

/-! ### 2. Counterexample to the printed `[k + 1]` factor and repaired Section 4 congruence -/

private lemma laurentQBinom_one_right (n : ℤ) : laurentQBinom n 1 = laurentQInt n := by
  simpa using laurentQBinom_mul_prod_laurentQInt n 1

private lemma coeff_zero_qGenSunPoly {α k : ℕ} (hk : 1 ≤ k) :
    (qGenSunPoly α k).coeff 0 = LaurentPolynomial.T ((α : ℤ) * ((k : ℤ) + 1)) := by
  rw [qGenSunPoly_def, Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.Icc 1 k,
      (Polynomial.C
          (LaurentPolynomial.T
              ((α : ℤ) * (((j + 1).choose 2 : ℤ) - ((k : ℤ) + 1) * ((j : ℤ) - 1))) *
            (laurentQBinom ((k : ℤ) - 1) ((j : ℤ) - 1) *
                laurentQBinom ((k + j : ℕ) : ℤ) (j : ℤ) -
              laurentQBinom (k : ℤ) (j : ℤ) *
                laurentQBinom ((k + j : ℕ) : ℤ) ((j : ℤ) - 1)) ^ α) *
          Polynomial.X ^ (j - 1)).coeff 0 =
        if j = 1 then LaurentPolynomial.T ((α : ℤ) * ((k : ℤ) + 1)) else 0 := by
    intro j hj
    obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hj_eq : j = 1
    · subst hj_eq
      simp only [Nat.sub_self, ↓reduceIte, mul_one, Nat.cast_one, sub_self, mul_zero, sub_zero,
        laurentQBinom_zero_right, one_mul, laurentQBinom_one_right]
      have hch : ((1 + 1).choose 2 : ℤ) = 1 := by decide
      have hdiff : laurentQInt ((k + 1 : ℕ) : ℤ) - laurentQInt (k : ℤ) =
          LaurentPolynomial.T (k : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one, laurentQInt_add, laurentQInt_one, mul_one,
          add_sub_cancel_left]
      rw [hch, mul_one, hdiff, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
      congr 1; ring
    · have hne : (0 : ℕ) ≠ j - 1 := by omega
      simp [hne, hj_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc 1 k) 1]
  simp [Finset.mem_Icc.mpr ⟨le_rfl, hk⟩]

/-- Counterexample showing that the printed factor $[k + 1]_q$ in place of $[2(k + 1)]_q$
fails divisibility by $\Phi_d(q)$ already at $\alpha = m = r = 1$ and $n = d = 4$:
evaluating the constant term ($x = 0$) at $q = 2 \in (\mathbb{Z}/5\mathbb{Z})^\times$ annihilates
$\Phi_4(q)$ while sending the sum to $1 \ne 0$ in $\mathbb{Z}/5\mathbb{Z}$. -/
theorem eq4_3_printed_counterexample :
    ¬ Polynomial.C (laurentCyclotomic 4) ∣
      ∑ k ∈ Finset.range 3,
        Polynomial.C
          (laurentQInt ((k : ℤ) * ((k : ℤ) + 2)) ^ 1 * laurentQInt ((k : ℤ) + 1) *
            LaurentPolynomial.T (((4 : ℤ) - 2 - (k : ℤ)) * (2 * 1 * 1 + 1))) *
        (qGenSunPoly 1 k * qGenSunPoly 1 (k + 1)) ^ 1 := by
  let S : (ℤ[T;T⁻¹])[X] :=
    ∑ k ∈ Finset.range 3,
      Polynomial.C
          (laurentQInt ((k : ℤ) * ((k : ℤ) + 2)) ^ 1 * laurentQInt ((k : ℤ) + 1) *
            LaurentPolynomial.T (((4 : ℤ) - 2 - (k : ℤ)) * (2 * 1 * 1 + 1))) *
        (qGenSunPoly 1 k * qGenSunPoly 1 (k + 1)) ^ 1
  change ¬ Polynomial.C (laurentCyclotomic 4) ∣ S
  intro hdvd
  let u : (ZMod 5)ˣ := Units.mk (2 : ZMod 5) (3 : ZMod 5) (by decide) (by decide)
  have heval_qInt : ∀ z : ℤ,
      TauCeti.laurentEval u (laurentQInt z) = ((u ^ z : (ZMod 5)ˣ) : ZMod 5) - 1 := by
    intro z
    have h := congrArg (TauCeti.laurentEval u) (one_sub_T_mul_laurentQInt z)
    rw [map_mul, map_sub, map_sub, map_one, TauCeti.laurentEval_T, TauCeti.laurentEval_T,
      zpow_one] at h
    have h1u : (1 : ZMod 5) - (u : ZMod 5) = -1 := by decide
    rw [h1u, neg_one_mul] at h
    have hneg := congrArg Neg.neg h
    rwa [neg_neg, neg_sub] at hneg
  have heval_phi4 : TauCeti.laurentEval u (laurentCyclotomic 4) = 0 := by
    have h4 := laurentQInt_eq_prod_laurentCyclotomic (n := 4) (by omega)
    have h2 := laurentQInt_eq_prod_laurentCyclotomic (n := 2) (by omega)
    have hdiv4 : (4 : ℕ).divisors.erase 1 = {2, 4} := by decide
    have hdiv2 : (2 : ℕ).divisors.erase 1 = {2} := by decide
    rw [hdiv4, Finset.prod_pair (by decide)] at h4
    rw [hdiv2, Finset.prod_singleton] at h2
    have hev4 := congrArg (TauCeti.laurentEval u) h4
    rw [map_mul, ← h2, heval_qInt, heval_qInt, Nat.cast_ofNat, Nat.cast_ofNat] at hev4
    have h24 : ((u ^ (4 : ℤ) : (ZMod 5)ˣ) : ZMod 5) - 1 = 0 := by decide
    have h22 : ((u ^ (2 : ℤ) : (ZMod 5)ˣ) : ZMod 5) - 1 = 3 := by decide
    rw [h24, h22] at hev4
    have hmul2 := congrArg (fun x : ZMod 5 ↦ (2 : ZMod 5) * x) hev4.symm
    have h23 : (2 : ZMod 5) * 3 = 1 := by decide
    rwa [← mul_assoc, h23, one_mul, mul_zero] at hmul2
  have hev_dvd : (0 : ZMod 5) ∣ TauCeti.laurentEval u (S.coeff 0) := by
    rw [← heval_phi4]
    exact map_dvd (TauCeti.laurentEval u).toRingHom ((C_dvd_iff_forall_dvd_coeff _ _).mp hdvd 0)
  have hev_sum : TauCeti.laurentEval u (S.coeff 0) = 1 := by
    dsimp only [S]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, pow_one,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, laurentQInt_zero, map_add, map_mul,
      map_zero, Polynomial.coeff_zero, coeff_zero_qGenSunPoly (by omega : 1 ≤ 1),
      coeff_zero_qGenSunPoly (by omega : 1 ≤ 2), coeff_zero_qGenSunPoly (by omega : 1 ≤ 3),
      TauCeti.laurentEval_T, heval_qInt]
    decide
  rw [hev_sum] at hev_dvd
  obtain ⟨c, hc⟩ := hev_dvd
  rw [zero_mul] at hc
  exact (by decide : (1 : ZMod 5) ≠ 0) hc

private lemma C_laurentCyclotomic_dvd_pairTerm_of_dvd {α m n r d k : ℕ} (hr : 1 ≤ r)
    (hd1 : 1 < d) (hdvd : d ∣ k ∨ d ∣ k + 1 ∨ d ∣ k + 2) :
    Polynomial.C (laurentCyclotomic d) ∣
      Polynomial.C
          (laurentQInt ((k : ℤ) * ((k : ℤ) + 2)) ^ r * laurentQInt (2 * ((k : ℤ) + 1)) *
            LaurentPolynomial.T (((n : ℤ) - 2 - (k : ℤ)) * (2 * (α : ℤ) * (m : ℤ) + 1))) *
        (qGenSunPoly α k * qGenSunPoly α (k + 1)) ^ m := by
  refine dvd_mul_of_dvd_left (map_dvd Polynomial.C ?_) _
  rcases hdvd with h0 | h1 | h2
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow
      (laurentCyclotomic_dvd_laurentQInt_of_dvd hd1
        (dvd_mul_of_dvd_left (by exact_mod_cast h0) _)) (by omega : r ≠ 0)) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (laurentCyclotomic_dvd_laurentQInt_of_dvd
      hd1 (dvd_mul_of_dvd_right (by exact_mod_cast h1) 2)) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow
      (laurentCyclotomic_dvd_laurentQInt_of_dvd hd1
        (dvd_mul_of_dvd_right (by exact_mod_cast h2) _)) (by omega : r ≠ 0)) _) _

/-- Repaired cyclotomic congruence over $0 \le k \le n - 2$ with the factor $[2(k + 1)]_q$:
for all $\alpha, m, n, r \ge 1$ and every divisor $d > 1$ of $n$, $\Phi_d(q)$ divides
$\sum_{k=0}^{n-2} [k(k+2)]^r [2(k+1)] q^{(n-2-k)(2\alpha m + 1)}
(w_k^{(\alpha)}(x; q) w_{k+1}^{(\alpha)}(x; q))^m$ in $(\mathbb{Z}[T, T^{-1}])[X]$. -/
theorem qCongruence_pair_range_sub_one_mod_cyclotomic {α m n r d : ℕ}
    (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) (hd : d ∣ n) (hd1 : 1 < d) :
    Polynomial.C (laurentCyclotomic d) ∣
      ∑ k ∈ Finset.range (n - 1),
        Polynomial.C
          (laurentQInt ((k : ℤ) * ((k : ℤ) + 2)) ^ r * laurentQInt (2 * ((k : ℤ) + 1)) *
            LaurentPolynomial.T (((n : ℤ) - 2 - (k : ℤ)) * (2 * (α : ℤ) * (m : ℤ) + 1))) *
        (qGenSunPoly α k * qGenSunPoly α (k + 1)) ^ m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  let m : ℕ := m' + 1
  let f : ℕ → (ℤ[T;T⁻¹])[X] := fun k ↦
    Polynomial.C
        (laurentQInt ((k : ℤ) * ((k : ℤ) + 2)) ^ r * laurentQInt (2 * ((k : ℤ) + 1)) *
          LaurentPolynomial.T (((n : ℤ) - 2 - (k : ℤ)) * (2 * (α : ℤ) * (m : ℤ) + 1))) *
      (qGenSunPoly α k * qGenSunPoly α (k + 1)) ^ m
  change Polynomial.C (laurentCyclotomic d) ∣ ∑ k ∈ Finset.range (n - 1), f k
  by_cases hd3 : d ≤ 3
  · refine Finset.dvd_sum fun k _ ↦ C_laurentCyclotomic_dvd_pairTerm_of_dvd hr hd1 ?_
    rcases (by omega : d = 2 ∨ d = 3) with rfl | rfl <;> omega
  · have hd_gt3 : 3 < d := by omega
    obtain ⟨h, hn_eq⟩ := hd
    have hn_hd : n = h * d := by rw [hn_eq, mul_comm]
    have hh1 : 1 ≤ h := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn_hd; omega
    have hn_ge2 : 2 ≤ n := by have := Nat.le_mul_of_pos_left d hh1; omega
    have hreduce :
        Polynomial.C (laurentCyclotomic d) ∣
          (∑ k ∈ Finset.range (n - 1), f k) -
            ∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 3), f (a * d + b) := by
      have hdrop : Polynomial.C (laurentCyclotomic d) ∣
          (∑ k ∈ Finset.range n, f k) - (∑ k ∈ Finset.range (n - 1), f k) := by
        have hrn : Finset.range n = Finset.range ((n - 1) + 1) := congrArg Finset.range (by omega)
        rw [hrn, Finset.sum_range_succ, add_sub_cancel_left]
        exact C_laurentCyclotomic_dvd_pairTerm_of_dvd hr hd1
          (Or.inr (Or.inl (by rw [show n - 1 + 1 = n by omega]; exact ⟨h, hn_eq⟩)))
      have hdecomp : Polynomial.C (laurentCyclotomic d) ∣
          (∑ k ∈ Finset.range n, f k) -
            ∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 3), f (a * d + b) := by
        rw [congrArg Finset.range hn_hd, sum_range_mul_eq_double_sum h d f,
          ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun a _ ↦ ?_
        have hsub : Finset.Icc 1 (d - 3) ⊆ Finset.range d := fun _ hb ↦ by
          rw [Finset.mem_Icc] at hb; rw [Finset.mem_range]; omega
        rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
        refine Finset.dvd_sum fun b hb ↦ ?_
        obtain ⟨hbr, hnot⟩ := Finset.mem_sdiff.mp hb
        rw [Finset.mem_range] at hbr; rw [Finset.mem_Icc] at hnot
        refine C_laurentCyclotomic_dvd_pairTerm_of_dvd hr hd1 ?_
        rcases (by omega : b = 0 ∨ b = d - 2 ∨ b = d - 1) with rfl | rfl | rfl
        · exact Or.inl ⟨a, by ring⟩
        · exact Or.inr (Or.inr ⟨a + 1, by rw [mul_add, mul_one, mul_comm d a]; omega⟩)
        · exact Or.inr (Or.inl ⟨a + 1, by rw [mul_add, mul_one, mul_comm d a]; omega⟩)
      have hcomb := dvd_sub hdecomp hdrop
      rwa [sub_sub_sub_cancel_left] at hcomb
    let cB (b : ℕ) : ℤ[T;T⁻¹] := laurentQInt ((b : ℤ) * ((b : ℤ) + 2)) ^ r
    let P (a b : ℕ) : (ℤ[T;T⁻¹])[X] := (qBPoly α a (b : ℤ) d * qBPoly α a ((b : ℤ) + 1) d) ^ m
    let G₁ (a b : ℕ) : (ℤ[T;T⁻¹])[X] :=
      Polynomial.C (cB b * laurentQInt (2 * ((b : ℤ) + 1)) *
        LaurentPolynomial.T ((-2 - (b : ℤ)) * (2 * (α : ℤ) * (m : ℤ) + 1))) * P a b
    let G₂ (a b : ℕ) : (ℤ[T;T⁻¹])[X] :=
      Polynomial.C (cB b * laurentQInt (-2 * ((b : ℤ) + 1)) *
        LaurentPolynomial.T
          ((b : ℤ) * (2 * (α : ℤ) * (m : ℤ) + 1) - 4 * (α : ℤ) * (m : ℤ) * ((b : ℤ) + 1))) * P a b
    have hstep1 :
        Polynomial.C (laurentCyclotomic d) ∣
          (∑ k ∈ Finset.range (n - 1), f k) -
            ∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 3), G₁ a b := by
      have hdiff :
          Polynomial.C (laurentCyclotomic d) ∣
            (∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 3), f (a * d + b)) -
              ∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 3), G₁ a b := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun a _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun b hb ↦ ?_
        obtain ⟨hb1, hbd3⟩ := Finset.mem_Icc.mp hb
        have hq1 := dvd_trans
          (laurentCyclotomic_dvd_laurentQInt_sub hd1
            (x := ((a * d + b : ℕ) : ℤ) * (((a * d + b : ℕ) : ℤ) + 2))
            (y := (b : ℤ) * ((b : ℤ) + 2))
            ⟨(a : ℤ) * ((a : ℤ) * (d : ℤ) + 2 * (b : ℤ) + 2), by push_cast; ring⟩)
          (sub_dvd_pow_sub_pow _ _ r)
        have hq2 := laurentCyclotomic_dvd_laurentQInt_sub hd1
          (x := 2 * (((a * d + b : ℕ) : ℤ) + 1)) (y := 2 * ((b : ℤ) + 1))
          ⟨2 * (a : ℤ), by push_cast; ring⟩
        have hT := laurentCyclotomic_dvd_T_sub (d := d)
          (x := ((n : ℤ) - 2 - ((a * d + b : ℕ) : ℤ)) * (2 * (α : ℤ) * (m : ℤ) + 1))
          (y := (-2 - (b : ℤ)) * (2 * (α : ℤ) * (m : ℤ) + 1))
          ⟨((h : ℤ) - (a : ℤ)) * (2 * (α : ℤ) * (m : ℤ) + 1), by rw [hn_hd]; push_cast; ring⟩
        have hw1 := qGenSunPoly_mod_cyclotomic hα (by omega : 2 < d) a hb1 (by omega : b ≤ d - 2)
        have hw2 := qGenSunPoly_add_one_mod_cyclotomic hα hd_gt3 a hbd3
        exact dvd_mul_sub_mul (C_laurentCyclotomic_dvd_C_sub (dvd_mul3_sub_mul3 hq1 hq2 hT))
          (dvd_trans (dvd_mul_sub_mul hw1 hw2) (sub_dvd_pow_sub_pow _ _ m))
      have hsum := dvd_add hreduce hdiff
      rwa [sub_add_sub_cancel] at hsum
    have hstep2 :
        Polynomial.C (laurentCyclotomic d) ∣
          (∑ k ∈ Finset.range (n - 1), f k) -
            ∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 3), G₂ a b := by
      have hrefl_double :
          ∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 3), f (a * d + b) =
            ∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 3), f (n - 2 - (a * d + b)) := by
        rw [← sum_range_rev h]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_lt : a < h := Finset.mem_range.mp ha
        rw [sum_Icc_one_reflect (d - 3)]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        obtain ⟨hb1, hbd3⟩ := Finset.mem_Icc.mp hb
        have hmul : (h - 1 - a) * d + (a + 1) * d = h * d := by
          rw [← add_mul, show h - 1 - a + (a + 1) = h by omega]
        rw [add_mul, one_mul] at hmul
        congr 1; omega
      have hdiff2 :
          Polynomial.C (laurentCyclotomic d) ∣
            (∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 3), f (n - 2 - (a * d + b))) -
              ∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 3), G₂ (h - 1 - a) b := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun a ha ↦ ?_
        have ha_lt : a < h := Finset.mem_range.mp ha
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun b hb ↦ ?_
        obtain ⟨hb1, hbd3⟩ := Finset.mem_Icc.mp hb
        let a' : ℕ := h - 1 - a
        have hmul : a' * d + (a + 1) * d = h * d := by
          rw [← add_mul, show a' + (a + 1) = h by omega]
        rw [add_mul, one_mul] at hmul
        have hk_eq : n - 2 - (a * d + b) = a' * d + d - b - 2 := by omega
        have hk1_eq : n - 2 - (a * d + b) + 1 = a' * d + d - b - 1 := by omega
        have hk_cast : ((n - 2 - (a * d + b) : ℕ) : ℤ) =
            ((h : ℤ) - (a : ℤ)) * (d : ℤ) - 2 - (b : ℤ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hn_hd]; push_cast; ring
        have hq1 := dvd_trans
          (laurentCyclotomic_dvd_laurentQInt_sub hd1
            (x := ((n - 2 - (a * d + b) : ℕ) : ℤ) * (((n - 2 - (a * d + b) : ℕ) : ℤ) + 2))
            (y := (b : ℤ) * ((b : ℤ) + 2))
            ⟨((h : ℤ) - (a : ℤ)) * (((h : ℤ) - (a : ℤ)) * (d : ℤ) - 2 - 2 * (b : ℤ)), by
              rw [hk_cast]; ring⟩)
          (sub_dvd_pow_sub_pow _ _ r)
        have hq2 := laurentCyclotomic_dvd_laurentQInt_sub hd1
          (x := 2 * (((n - 2 - (a * d + b) : ℕ) : ℤ) + 1)) (y := -2 * ((b : ℤ) + 1))
          ⟨2 * ((h : ℤ) - (a : ℤ)), by rw [hk_cast]; ring⟩
        have hT := laurentCyclotomic_dvd_T_sub (d := d)
          (x := ((n : ℤ) - 2 - ((n - 2 - (a * d + b) : ℕ) : ℤ)) * (2 * (α : ℤ) * (m : ℤ) + 1))
          (y := (b : ℤ) * (2 * (α : ℤ) * (m : ℤ) + 1))
          ⟨(a : ℤ) * (2 * (α : ℤ) * (m : ℤ) + 1), by rw [hk_cast, hn_hd]; push_cast; ring⟩
        have hw1 := qGenSunPoly_reflect_sub_two_mod_cyclotomic hα hd_gt3 a' hbd3
        have hw2 := qGenSunPoly_reflect_mod_cyclotomic hα (by omega : 2 < d) a' hb1
          (by omega : b ≤ d - 2)
        have hw_prod := dvd_trans (dvd_mul_sub_mul hw1 hw2) (sub_dvd_pow_sub_pow _ _ m)
        have hB_eq :
            (Polynomial.C (LaurentPolynomial.T (-((α : ℤ) * (2 * (b : ℤ) + 3)))) *
                qBPoly α a' ((b : ℤ) + 1) d *
              (Polynomial.C (LaurentPolynomial.T (-((α : ℤ) * (2 * (b : ℤ) + 1)))) *
                qBPoly α a' (b : ℤ) d)) ^ m =
            Polynomial.C (LaurentPolynomial.T (-4 * (α : ℤ) * (m : ℤ) * ((b : ℤ) + 1))) *
              P a' b := by
          have hTprod :
              (LaurentPolynomial.T (-((α : ℤ) * (2 * (b : ℤ) + 3))) *
                LaurentPolynomial.T (-((α : ℤ) * (2 * (b : ℤ) + 1))) : ℤ[T;T⁻¹]) ^ m =
              LaurentPolynomial.T (-4 * (α : ℤ) * (m : ℤ) * ((b : ℤ) + 1)) := by
            rw [← LaurentPolynomial.T_add, LaurentPolynomial.T_pow]; congr 1; ring
          dsimp only [P]; rw [← hTprod, map_pow, map_mul]; ring
        rw [← hk_eq, ← hk1_eq, hB_eq] at hw_prod
        have hmul_all :=
          dvd_mul_sub_mul (C_laurentCyclotomic_dvd_C_sub (dvd_mul3_sub_mul3 hq1 hq2 hT)) hw_prod
        have hG2_eq :
            Polynomial.C (cB b * laurentQInt (-2 * ((b : ℤ) + 1)) *
                LaurentPolynomial.T ((b : ℤ) * (2 * (α : ℤ) * (m : ℤ) + 1))) *
              (Polynomial.C (LaurentPolynomial.T (-4 * (α : ℤ) * (m : ℤ) * ((b : ℤ) + 1))) *
                P a' b) = G₂ a' b := by
          dsimp only [G₂]; rw [← mul_assoc, ← map_mul, mul_assoc, ← LaurentPolynomial.T_add]
          congr 4; ring
        rwa [hG2_eq] at hmul_all
      rw [hrefl_double] at hreduce
      have hsum := dvd_add hreduce hdiff2
      rwa [sub_add_sub_cancel, sum_range_rev h (fun a ↦ ∑ b ∈ Finset.Icc 1 (d - 3), G₂ a b)] at hsum
    have hcancel : ∀ a b, G₁ a b + G₂ a b = 0 := fun a b ↦ by
      dsimp only [G₁, G₂]
      rw [← add_mul, ← map_add]
      let E : ℤ := -2 * (b : ℤ) * (α : ℤ) * (m : ℤ) - 4 * (α : ℤ) * (m : ℤ)
      rw [show (-2 - (b : ℤ)) * (2 * (α : ℤ) * (m : ℤ) + 1) = E + (-(b : ℤ) - 2) by
          dsimp only [E]; ring,
        show (b : ℤ) * (2 * (α : ℤ) * (m : ℤ) + 1) - 4 * (α : ℤ) * (m : ℤ) * ((b : ℤ) + 1) =
          E + (b : ℤ) by dsimp only [E]; ring,
        LaurentPolynomial.T_add, LaurentPolynomial.T_add]
      have hzero :
          cB b * laurentQInt (2 * ((b : ℤ) + 1)) *
              (LaurentPolynomial.T E * LaurentPolynomial.T (-(b : ℤ) - 2)) +
            cB b * laurentQInt (-2 * ((b : ℤ) + 1)) *
              (LaurentPolynomial.T E * LaurentPolynomial.T (b : ℤ)) = 0 := by
        linear_combination cB b * LaurentPolynomial.T E * laurentQInt_even_symm_cancel (b : ℤ)
      rw [hzero, map_zero, zero_mul]
    have hsumG :
        (∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 3), G₁ a b) +
          (∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 3), G₂ a b) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun a _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun b _ ↦ hcancel a b
    refine C_laurentCyclotomic_dvd_of_dvd_two_mul (by omega : 1 ≤ d) ?_
    have hadd := dvd_add hstep1 hstep2
    rwa [show ((∑ k ∈ Finset.range (n - 1), f k) -
          ∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 3), G₁ a b) +
        ((∑ k ∈ Finset.range (n - 1), f k) -
          ∑ a ∈ Finset.range h, ∑ b ∈ Finset.Icc 1 (d - 3), G₂ a b) =
        2 * ∑ k ∈ Finset.range (n - 1), f k by linear_combination -hsumG] at hadd

/-- Pairwise product $q$-congruence modulo $[n]_q$: for all $\alpha, m, n, r \ge 1$,
$\sum_{k=0}^{n-1} [k(k+2)]^r [2(k+1)] q^{(n-2-k)(2\alpha m + 1)}
(w_k^{(\alpha)}(x; q) w_{k+1}^{(\alpha)}(x; q))^m \equiv 0 \pmod{[n]_q}$ in
$(\mathbb{Z}[T, T^{-1}])[X]$. -/
theorem qCongruence_pair_mod_qInt {α m n r : ℕ} (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hr : 1 ≤ r) :
    Polynomial.C (laurentQInt (n : ℤ)) ∣
      ∑ k ∈ Finset.range n,
        Polynomial.C
          (laurentQInt ((k : ℤ) * ((k : ℤ) + 2)) ^ r * laurentQInt (2 * ((k : ℤ) + 1)) *
            LaurentPolynomial.T (((n : ℤ) - 2 - (k : ℤ)) * (2 * (α : ℤ) * (m : ℤ) + 1))) *
        (qGenSunPoly α k * qGenSunPoly α (k + 1)) ^ m := by
  have hrn : Finset.range n = Finset.range ((n - 1) + 1) := congrArg Finset.range (by omega)
  rw [hrn, Finset.sum_range_succ]
  refine dvd_add ?_ ?_
  · exact C_laurentQInt_dvd_of_forall_cyclotomic_dvd hn fun _ hd hd1 ↦
      qCongruence_pair_range_sub_one_mod_cyclotomic hα hm hn hr hd hd1
  · refine dvd_mul_of_dvd_left (map_dvd Polynomial.C ?_) _
    have h2n : 2 * (((n - 1 : ℕ) : ℤ) + 1) = 2 * (n : ℤ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]; ring
    rw [h2n]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (laurentQInt_dvd_two_mul (n : ℤ)) _) _

/-! ### 3. General $2\beta$-fold product $q$-congruence (Theorem 1.7) -/

private lemma C_laurentCyclotomic_dvd_prodTerm_of_dvd_add {α β m n r d k t : ℕ}
    (hr : 1 ≤ r) (hd1 : 1 < d) (ht : t ≤ 2 * β) (hdvd : d ∣ k + t) :
    Polynomial.C (laurentCyclotomic d) ∣
      Polynomial.C
          (laurentQInt ((k.ascFactorial β : ℤ) * ((k + β + 1).ascFactorial β : ℤ)) ^ r *
            laurentQInt (2 * ((k : ℤ) + (β : ℤ))) *
            LaurentPolynomial.T
              (((n : ℤ) - 2 * (β : ℤ) - (k : ℤ)) * (2 * (β : ℤ) * (α : ℤ) * (m : ℤ) + 1))) *
        ∏ i ∈ Finset.range (2 * β), (qGenSunPoly α (k + i)) ^ m := by
  refine dvd_mul_of_dvd_left (map_dvd Polynomial.C ?_) _
  rcases dvd_ascFactorial_mul_or_mid_of_dvd_add ht hdvd with hfac | hmid
  · exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left
        (dvd_pow (laurentCyclotomic_dvd_laurentQInt_of_dvd hd1 hfac) (by omega : r ≠ 0)) _) _
  · exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right
        (laurentCyclotomic_dvd_laurentQInt_of_dvd hd1 (dvd_mul_of_dvd_right hmid 2)) _) _

private lemma prod_neg_range_rev {β : ℕ} (c : ℤ) :
    (-1 : ℤ) ^ β * ∏ i ∈ Finset.range β, (c + (i : ℤ)) =
      ∏ j ∈ Finset.range β, -(c + ((β - 1 - j : ℕ) : ℤ)) := by
  rw [Finset.prod_neg, Finset.card_range, prod_range_rev β (fun i ↦ c + (i : ℤ))]

private lemma ascFactorial_mul_reflect_modEq {d β a b : ℕ}
    (hbd : b ≤ d - 2 * β - 1) (hd_gt : 2 * β + 1 < d) :
    (d : ℤ) ∣
      (((a * d + (d - 2 * β - b)).ascFactorial β : ℤ) *
          (((a * d + (d - 2 * β - b)) + β + 1).ascFactorial β : ℤ)) -
        ((b.ascFactorial β : ℤ) * ((b + β + 1).ascFactorial β : ℤ)) := by
  let k' : ℕ := a * d + (d - 2 * β - b)
  have hk'_cast : (k' : ℤ) = ((a : ℤ) + 1) * (d : ℤ) - 2 * (β : ℤ) - (b : ℤ) := by
    dsimp only [k']
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have h1 : (d : ℤ) ∣
      (k'.ascFactorial β : ℤ) - (-1 : ℤ) ^ β * ((b + β + 1).ascFactorial β : ℤ) := by
    rw [cast_ascFactorial_eq_prod, cast_ascFactorial_eq_prod, prod_neg_range_rev]
    refine dvd_prod_sub_prod (Finset.range β) fun j hj ↦ ⟨(a : ℤ) + 1, ?_⟩
    rw [Finset.mem_range] at hj
    rw [hk'_cast, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have h2 : (d : ℤ) ∣
      ((k' + β + 1).ascFactorial β : ℤ) - (-1 : ℤ) ^ β * (b.ascFactorial β : ℤ) := by
    rw [cast_ascFactorial_eq_prod, cast_ascFactorial_eq_prod, prod_neg_range_rev]
    refine dvd_prod_sub_prod (Finset.range β) fun j hj ↦ ⟨(a : ℤ) + 1, ?_⟩
    rw [Finset.mem_range] at hj
    rw [Nat.cast_add, Nat.cast_add, hk'_cast, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hmul := dvd_mul_sub_mul h1 h2
  have hsign : (-1 : ℤ) ^ β * (-1 : ℤ) ^ β = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hsimp :
      ((-1 : ℤ) ^ β * ((b + β + 1).ascFactorial β : ℤ)) *
          ((-1 : ℤ) ^ β * (b.ascFactorial β : ℤ)) =
        (b.ascFactorial β : ℤ) * ((b + β + 1).ascFactorial β : ℤ) := by
    linear_combination (b.ascFactorial β : ℤ) * ((b + β + 1).ascFactorial β : ℤ) * hsign
  rwa [hsimp] at hmul

private lemma sum_range_two_mul_add_one (β b : ℕ) :
    ∑ j ∈ Finset.range (2 * β), (2 * ((b + j : ℕ) : ℤ) + 1) =
      4 * (β : ℤ) * ((b : ℤ) + (β : ℤ)) := by
  induction β with
  | zero => simp
  | succ β ih =>
    rw [show 2 * (β + 1) = 2 * β + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih]
    push_cast; ring

/-- Cyclotomic congruence for the general $2\beta$-fold product sum: for all
$\alpha, \beta, m, n, r \ge 1$ and every divisor $d > 1$ of $n$, $\Phi_d(q)$ divides
$\sum_{k=0}^{n-1} [(k)_\beta (k + \beta + 1)_\beta]^r [2(k + \beta)]
q^{(n - 2\beta - k)(2\beta\alpha m + 1)} \prod_{i=0}^{2\beta - 1} w_{k + i}^{(\alpha)}(x; q)^m$
in $(\mathbb{Z}[T, T^{-1}])[X]$. -/
theorem qCongruence_prod_mod_cyclotomic {α β m n r d : ℕ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hd : d ∣ n) (hd1 : 1 < d) :
    Polynomial.C (laurentCyclotomic d) ∣
      ∑ k ∈ Finset.range n,
        Polynomial.C
          (laurentQInt ((k.ascFactorial β : ℤ) * ((k + β + 1).ascFactorial β : ℤ)) ^ r *
            laurentQInt (2 * ((k : ℤ) + (β : ℤ))) *
            LaurentPolynomial.T
              (((n : ℤ) - 2 * (β : ℤ) - (k : ℤ)) * (2 * (β : ℤ) * (α : ℤ) * (m : ℤ) + 1))) *
        ∏ i ∈ Finset.range (2 * β), (qGenSunPoly α (k + i)) ^ m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  let m : ℕ := m' + 1
  let f : ℕ → (ℤ[T;T⁻¹])[X] := fun k ↦
    Polynomial.C
        (laurentQInt ((k.ascFactorial β : ℤ) * ((k + β + 1).ascFactorial β : ℤ)) ^ r *
          laurentQInt (2 * ((k : ℤ) + (β : ℤ))) *
          LaurentPolynomial.T
            (((n : ℤ) - 2 * (β : ℤ) - (k : ℤ)) * (2 * (β : ℤ) * (α : ℤ) * (m : ℤ) + 1))) *
      ∏ i ∈ Finset.range (2 * β), (qGenSunPoly α (k + i)) ^ m
  change Polynomial.C (laurentCyclotomic d) ∣ ∑ k ∈ Finset.range n, f k
  by_cases hd_le : d ≤ 2 * β + 1
  · refine Finset.dvd_sum fun k _ ↦ ?_
    let t : ℕ := (d - k % d) % d
    have hd_pos : 0 < d := by omega
    have ht_lt : t < d := Nat.mod_lt _ hd_pos
    have hdvd : d ∣ k + t := by
      refine Nat.dvd_of_mod_eq_zero ?_
      rw [Nat.add_mod, Nat.mod_mod]
      have hmod_lt : k % d < d := Nat.mod_lt k hd_pos
      rcases Nat.eq_zero_or_pos (k % d) with h0 | hpos
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : d - k % d < d), Nat.add_sub_of_le (le_of_lt hmod_lt),
          Nat.mod_self]
    exact C_laurentCyclotomic_dvd_prodTerm_of_dvd_add hr hd1 (by omega : t ≤ 2 * β) hdvd
  · have hd_gt : 2 * β + 1 < d := by omega
    obtain ⟨h, hn_eq⟩ := hd
    have hn_hd : n = h * d := by rw [hn_eq, mul_comm]
    have hh1 : 1 ≤ h := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn_hd; omega
    obtain ⟨h', rfl⟩ := Nat.exists_eq_add_of_le' hh1
    rw [congrArg Finset.range hn_hd, sum_range_mul_eq_double_sum (h' + 1) d f]
    refine Finset.dvd_sum fun a _ ↦ ?_
    have hsub : Finset.Icc 1 (d - 2 * β - 1) ⊆ Finset.range d := fun _ hb ↦ by
      rw [Finset.mem_Icc] at hb; rw [Finset.mem_range]; omega
    rw [← Finset.sum_sdiff hsub]
    refine dvd_add ?_ ?_
    · refine Finset.dvd_sum fun b hb ↦ ?_
      obtain ⟨hbr, hnot⟩ := Finset.mem_sdiff.mp hb
      rw [Finset.mem_range] at hbr; rw [Finset.mem_Icc] at hnot
      by_cases hb0 : b = 0
      · subst hb0
        exact C_laurentCyclotomic_dvd_prodTerm_of_dvd_add (t := 0) hr hd1 (by omega) ⟨a, by ring⟩
      · exact C_laurentCyclotomic_dvd_prodTerm_of_dvd_add (t := d - b) hr hd1 (by omega)
          ⟨a + 1, by rw [mul_add, mul_one, mul_comm d a]; omega⟩
    · refine C_laurentCyclotomic_dvd_of_dvd_two_mul (by omega : 1 ≤ d) ?_
      have hrefl :
          ∑ b ∈ Finset.Icc 1 (d - 2 * β - 1), f (a * d + b) =
            ∑ b ∈ Finset.Icc 1 (d - 2 * β - 1), f (a * d + (d - 2 * β - b)) := by
        rw [sum_Icc_one_reflect (d - 2 * β - 1)]
        exact Finset.sum_congr rfl fun b hb ↦ by rw [Finset.mem_Icc] at hb; congr 2; omega
      rw [two_mul]
      conv_rhs => rhs; rw [hrefl]
      rw [← Finset.sum_add_distrib]
      refine Finset.dvd_sum fun b hb ↦ ?_
      obtain ⟨hb1, hbd⟩ := Finset.mem_Icc.mp hb
      let cB : ℤ[T;T⁻¹] :=
        laurentQInt ((b.ascFactorial β : ℤ) * ((b + β + 1).ascFactorial β : ℤ)) ^ r
      let P : (ℤ[T;T⁻¹])[X] :=
        ∏ i ∈ Finset.range (2 * β), (qBPoly α a ((b + i : ℕ) : ℤ) d) ^ m
      let G₁ : (ℤ[T;T⁻¹])[X] :=
        Polynomial.C (cB * laurentQInt (2 * ((b : ℤ) + (β : ℤ))) *
          LaurentPolynomial.T
            ((-2 * (β : ℤ) - (b : ℤ)) * (2 * (β : ℤ) * (α : ℤ) * (m : ℤ) + 1))) * P
      let G₂ : (ℤ[T;T⁻¹])[X] :=
        Polynomial.C (cB * laurentQInt (-(2 * ((b : ℤ) + (β : ℤ)))) *
          LaurentPolynomial.T
            ((b : ℤ) * (2 * (β : ℤ) * (α : ℤ) * (m : ℤ) + 1) -
              4 * (β : ℤ) * (α : ℤ) * (m : ℤ) * ((b : ℤ) + (β : ℤ)))) * P
      have hG_cancel : G₁ + G₂ = 0 := by
        dsimp only [G₁, G₂]
        rw [← add_mul, ← map_add,
          laurentQInt_cancel_mul cB (2 * ((b : ℤ) + (β : ℤ))) (-(b : ℤ) - 2 * (β : ℤ))
            (-2 * (β : ℤ) * (α : ℤ) * (m : ℤ) * (b : ℤ) -
              4 * (β : ℤ) ^ 2 * (α : ℤ) * (m : ℤ)) _ _ (by ring) (by ring),
          map_zero, zero_mul]
      have hf1 : Polynomial.C (laurentCyclotomic d) ∣ f (a * d + b) - G₁ := by
        have hasc1 : (d : ℤ) ∣ ((a * d + b).ascFactorial β : ℤ) - (b.ascFactorial β : ℤ) := by
          rw [cast_ascFactorial_eq_prod, cast_ascFactorial_eq_prod]
          exact dvd_prod_sub_prod (Finset.range β) fun _ _ ↦ ⟨(a : ℤ), by push_cast; ring⟩
        have hasc2 : (d : ℤ) ∣
            ((a * d + b + β + 1).ascFactorial β : ℤ) - ((b + β + 1).ascFactorial β : ℤ) := by
          rw [cast_ascFactorial_eq_prod, cast_ascFactorial_eq_prod]
          exact dvd_prod_sub_prod (Finset.range β) fun _ _ ↦ ⟨(a : ℤ), by push_cast; ring⟩
        have hq1 := dvd_trans
          (laurentCyclotomic_dvd_laurentQInt_sub hd1 (dvd_mul_sub_mul hasc1 hasc2))
          (sub_dvd_pow_sub_pow _ _ r)
        have hq2 := laurentCyclotomic_dvd_laurentQInt_sub hd1
          (x := 2 * (((a * d + b : ℕ) : ℤ) + (β : ℤ))) (y := 2 * ((b : ℤ) + (β : ℤ)))
          ⟨2 * (a : ℤ), by push_cast; ring⟩
        have hT := laurentCyclotomic_dvd_T_sub (d := d)
          (x := ((n : ℤ) - 2 * (β : ℤ) - ((a * d + b : ℕ) : ℤ)) *
            (2 * (β : ℤ) * (α : ℤ) * (m : ℤ) + 1))
          (y := (-2 * (β : ℤ) - (b : ℤ)) * (2 * (β : ℤ) * (α : ℤ) * (m : ℤ) + 1))
          ⟨((h' : ℤ) + 1 - (a : ℤ)) * (2 * (β : ℤ) * (α : ℤ) * (m : ℤ) + 1), by
            rw [hn_hd]; push_cast; ring⟩
        have hprod : Polynomial.C (laurentCyclotomic d) ∣
            (∏ i ∈ Finset.range (2 * β), (qGenSunPoly α (a * d + b + i)) ^ m) - P := by
          refine dvd_prod_sub_prod (Finset.range (2 * β)) fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hw := qGenSunPoly_mod_cyclotomic hα (by omega : 2 < d) a
            (by omega : 1 ≤ b + i) (by omega : b + i ≤ d - 2)
          rw [show a * d + (b + i) = a * d + b + i by omega] at hw
          exact dvd_trans hw (sub_dvd_pow_sub_pow _ _ m)
        exact dvd_mul_sub_mul (C_laurentCyclotomic_dvd_C_sub (dvd_mul3_sub_mul3 hq1 hq2 hT)) hprod
      have hf2 : Polynomial.C (laurentCyclotomic d) ∣ f (a * d + (d - 2 * β - b)) - G₂ := by
        let k' : ℕ := a * d + (d - 2 * β - b)
        have hk'_cast : (k' : ℤ) = ((a : ℤ) + 1) * (d : ℤ) - 2 * (β : ℤ) - (b : ℤ) := by
          dsimp only [k']
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
        have hq1 := dvd_trans
          (laurentCyclotomic_dvd_laurentQInt_sub hd1
            (ascFactorial_mul_reflect_modEq (a := a) hbd hd_gt))
          (sub_dvd_pow_sub_pow _ _ r)
        have hq2 := laurentCyclotomic_dvd_laurentQInt_sub hd1
          (x := 2 * ((k' : ℤ) + (β : ℤ))) (y := -(2 * ((b : ℤ) + (β : ℤ))))
          ⟨2 * ((a : ℤ) + 1), by rw [hk'_cast]; ring⟩
        have hT := laurentCyclotomic_dvd_T_sub (d := d)
          (x := ((n : ℤ) - 2 * (β : ℤ) - (k' : ℤ)) * (2 * (β : ℤ) * (α : ℤ) * (m : ℤ) + 1))
          (y := (b : ℤ) * (2 * (β : ℤ) * (α : ℤ) * (m : ℤ) + 1))
          ⟨((h' : ℤ) - (a : ℤ)) * (2 * (β : ℤ) * (α : ℤ) * (m : ℤ) + 1), by
            rw [hk'_cast, hn_hd]; push_cast; ring⟩
        have hprod_rev :
            ∏ i ∈ Finset.range (2 * β), (qGenSunPoly α (k' + i)) ^ m =
              ∏ j ∈ Finset.range (2 * β), (qGenSunPoly α (a * d + d - (b + j) - 1)) ^ m := by
          rw [← prod_range_rev (2 * β)]
          exact Finset.prod_congr rfl fun j hj ↦ by
            rw [Finset.mem_range] at hj; congr 2; dsimp only [k']; omega
        have hprod_raw := dvd_prod_sub_prod (Finset.range (2 * β))
          (m := Polynomial.C (laurentCyclotomic d))
          (f := fun j ↦ (qGenSunPoly α (a * d + d - (b + j) - 1)) ^ m)
          (g := fun j ↦ (Polynomial.C (LaurentPolynomial.T
              (-((α : ℤ) * (2 * ((b + j : ℕ) : ℤ) + 1)))) *
            qBPoly α a ((b + j : ℕ) : ℤ) d) ^ m) fun j hj ↦ by
            rw [Finset.mem_range] at hj
            exact dvd_trans
              (qGenSunPoly_reflect_mod_cyclotomic hα (by omega : 2 < d) a
                (by omega : 1 ≤ b + j) (by omega : b + j ≤ d - 2))
              (sub_dvd_pow_sub_pow _ _ m)
        have hprod_simp :
            (∏ j ∈ Finset.range (2 * β),
              (Polynomial.C (LaurentPolynomial.T (-((α : ℤ) * (2 * ((b + j : ℕ) : ℤ) + 1)))) *
                qBPoly α a ((b + j : ℕ) : ℤ) d) ^ m) =
            Polynomial.C
                (LaurentPolynomial.T (-4 * (β : ℤ) * (α : ℤ) * (m : ℤ) * ((b : ℤ) + (β : ℤ)))) *
              P := by
          have hterm : ∀ j ∈ Finset.range (2 * β),
              (Polynomial.C (LaurentPolynomial.T (-((α : ℤ) * (2 * ((b + j : ℕ) : ℤ) + 1)))) *
                qBPoly α a ((b + j : ℕ) : ℤ) d) ^ m =
              Polynomial.C
                  (LaurentPolynomial.T (-((m : ℤ) * (α : ℤ) * (2 * ((b + j : ℕ) : ℤ) + 1)))) *
                (qBPoly α a ((b + j : ℕ) : ℤ) d) ^ m := fun j _ ↦ by
            rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow]; congr 3; ring
          rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod,
            ← LaurentPolynomial.T_sum]
          congr 3
          have hsum_exp :
              ∑ j ∈ Finset.range (2 * β), (-((m : ℤ) * (α : ℤ) * (2 * ((b + j : ℕ) : ℤ) + 1))) =
                -((m : ℤ) * (α : ℤ)) *
                  ∑ j ∈ Finset.range (2 * β), (2 * ((b + j : ℕ) : ℤ) + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hsum_exp, sum_range_two_mul_add_one]; ring
        rw [← hprod_rev, hprod_simp] at hprod_raw
        have hmul_all :=
          dvd_mul_sub_mul (C_laurentCyclotomic_dvd_C_sub (dvd_mul3_sub_mul3 hq1 hq2 hT)) hprod_raw
        have hG2_eq :
            Polynomial.C (cB * laurentQInt (-(2 * ((b : ℤ) + (β : ℤ)))) *
              LaurentPolynomial.T ((b : ℤ) * (2 * (β : ℤ) * (α : ℤ) * (m : ℤ) + 1))) *
              (Polynomial.C (LaurentPolynomial.T
                (-4 * (β : ℤ) * (α : ℤ) * (m : ℤ) * ((b : ℤ) + (β : ℤ)))) * P) = G₂ := by
          dsimp only [G₂]
          rw [← mul_assoc, ← map_mul, mul_assoc, ← LaurentPolynomial.T_add]
          congr 4; ring
        rwa [hG2_eq] at hmul_all
      have hsum := dvd_add hf1 hf2
      have hcomb : (f (a * d + b) - G₁) + (f (a * d + (d - 2 * β - b)) - G₂) =
          f (a * d + b) + f (a * d + (d - 2 * β - b)) := by
        linear_combination -hG_cancel
      rwa [hcomb] at hsum

/-- General $2\beta$-fold product $q$-congruence modulo $[n]_q$: for all
$\alpha, \beta, m, n, r \ge 1$,
$\sum_{k=0}^{n-1} [(k)_\beta (k + \beta + 1)_\beta]^r [2(k + \beta)]
q^{(n - 2\beta - k)(2\beta\alpha m + 1)} \prod_{i=0}^{2\beta - 1} w_{k + i}^{(\alpha)}(x; q)^m
\equiv 0 \pmod{[n]_q}$ in $(\mathbb{Z}[T, T^{-1}])[X]$. -/
theorem qCongruence_prod_mod_qInt {α β m n r : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Polynomial.C (laurentQInt (n : ℤ)) ∣
      ∑ k ∈ Finset.range n,
        Polynomial.C
          (laurentQInt ((k.ascFactorial β : ℤ) * ((k + β + 1).ascFactorial β : ℤ)) ^ r *
            laurentQInt (2 * ((k : ℤ) + (β : ℤ))) *
            LaurentPolynomial.T
              (((n : ℤ) - 2 * (β : ℤ) - (k : ℤ)) * (2 * (β : ℤ) * (α : ℤ) * (m : ℤ) + 1))) *
        ∏ i ∈ Finset.range (2 * β), (qGenSunPoly α (k + i)) ^ m :=
  C_laurentQInt_dvd_of_forall_cyclotomic_dvd hn fun _ hd hd1 ↦
    qCongruence_prod_mod_cyclotomic hα hβ hm hn hr hd hd1

/-! ### 4. Specialization at $q = 1$ and Theorem 1.8 -/

/-- Specialization of the general product $q$-congruence at $q = 1$: for all
$\alpha, \beta, m, n, r \ge 1$, $n$ divides
$2 \sum_{k=1}^{n-1} (k)_\beta^r (k + \beta + 1)_\beta^r (k + \beta)
\prod_{i=0}^{2\beta - 1} w_{k + i}^{(\alpha)}(x)^m$ in $\mathbb{Z}[X]$. -/
theorem dvd_two_mul_sum_prod_genSunPoly_range_sub_one {α β m n r : ℕ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Polynomial.C (n : ℤ) ∣
      Polynomial.C 2 *
        ∑ k ∈ Finset.Icc 1 (n - 1),
          Polynomial.C
            ((k.ascFactorial β : ℤ) ^ r * ((k + β + 1).ascFactorial β : ℤ) ^ r *
              ((k : ℤ) + (β : ℤ))) *
          ∏ i ∈ Finset.range (2 * β), (genSunPoly α (k + i)) ^ m := by
  let T : ℕ → ℤ[X] := fun k ↦
    Polynomial.C
        ((k.ascFactorial β : ℤ) ^ r * ((k + β + 1).ascFactorial β : ℤ) ^ r *
          ((k : ℤ) + (β : ℤ))) *
      ∏ i ∈ Finset.range (2 * β), (genSunPoly α (k + i)) ^ m
  change Polynomial.C (n : ℤ) ∣ Polynomial.C 2 * ∑ k ∈ Finset.Icc 1 (n - 1), T k
  have hq := map_dvd polyLaurEvalOne (qCongruence_prod_mod_qInt hα hβ hm hn hr)
  rw [polyLaurEvalOne_C, laurentEval_one_laurentQInt, map_sum] at hq
  have hterm : ∀ k ∈ Finset.range n,
      polyLaurEvalOne
        (Polynomial.C
            (laurentQInt ((k.ascFactorial β : ℤ) * ((k + β + 1).ascFactorial β : ℤ)) ^ r *
              laurentQInt (2 * ((k : ℤ) + (β : ℤ))) *
              LaurentPolynomial.T
                (((n : ℤ) - 2 * (β : ℤ) - (k : ℤ)) * (2 * (β : ℤ) * (α : ℤ) * (m : ℤ) + 1))) *
          ∏ i ∈ Finset.range (2 * β), (qGenSunPoly α (k + i)) ^ m) =
      Polynomial.C 2 * T k := by
    intro k _
    dsimp only [T]
    rw [map_mul, polyLaurEvalOne_C, map_prod]
    have hprod :
        ∏ i ∈ Finset.range (2 * β), polyLaurEvalOne ((qGenSunPoly α (k + i)) ^ m) =
          ∏ i ∈ Finset.range (2 * β), (genSunPoly α (k + i)) ^ m :=
      Finset.prod_congr rfl fun _ _ ↦ by rw [map_pow, polyLaurEvalOne_qGenSunPoly]
    rw [hprod, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    rw [map_mul, map_mul, map_pow, laurentEval_one_laurentQInt, laurentEval_one_laurentQInt,
      TauCeti.laurentEval_T, one_zpow, Units.val_one, mul_one, mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hq
  have hrange : ∑ k ∈ Finset.range n, T k = ∑ k ∈ Finset.Icc 1 (n - 1), T k := by
    symm
    refine Finset.sum_subset
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      fun k hk hnot ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc] at hnot
    have hk0 : k = 0 := by omega
    subst hk0
    have hasc0 : ((0 : ℕ).ascFactorial β : ℤ) = 0 := by
      rw [cast_ascFactorial_eq_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hβ) (by simp)
    simp only [T, hasc0, zero_pow (by omega : r ≠ 0), zero_mul, map_zero]
  rwa [hrange] at hq

private lemma C_dvd_prod_genSunPoly_term_of_dvd_add {α β m r M k t : ℕ}
    (hr : 1 ≤ r) (ht : t ≤ 2 * β) (hdvd : M ∣ k + t) :
    Polynomial.C (M : ℤ) ∣
      Polynomial.C
        ((k.ascFactorial β : ℤ) ^ r * ((k + β + 1).ascFactorial β : ℤ) ^ r *
          ((k : ℤ) + (β : ℤ))) *
      ∏ j ∈ Finset.range (2 * β), (genSunPoly α (k + j)) ^ m := by
  refine dvd_mul_of_dvd_left (map_dvd Polynomial.C ?_) _
  rcases dvd_ascFactorial_mul_or_mid_of_dvd_add ht hdvd with hfac | hmid
  · rw [← mul_pow]
    exact dvd_mul_of_dvd_left (dvd_pow hfac (by omega : r ≠ 0)) _
  · exact dvd_mul_of_dvd_right hmid _

/-- Shifted divisibility at $q = 1$: for all $\alpha, \beta, m, n, r \ge 1$ and every
$0 \le i \le 2\beta + 1$, $n + i$ divides
$2 \sum_{k=1}^{n} (k)_\beta^r (k + \beta + 1)_\beta^r (k + \beta)
\prod_{j=0}^{2\beta - 1} w_{k + j}^{(\alpha)}(x)^m$ in $\mathbb{Z}[X]$. -/
theorem add_dvd_two_mul_sum_prod_genSunPoly {α β m n r i : ℕ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) (hi : i ≤ 2 * β + 1) :
    Polynomial.C ((n + i : ℕ) : ℤ) ∣
      Polynomial.C 2 *
        ∑ k ∈ Finset.Icc 1 n,
          Polynomial.C
            ((k.ascFactorial β : ℤ) ^ r * ((k + β + 1).ascFactorial β : ℤ) ^ r *
              ((k : ℤ) + (β : ℤ))) *
          ∏ j ∈ Finset.range (2 * β), (genSunPoly α (k + j)) ^ m := by
  let T : ℕ → ℤ[X] := fun k ↦
    Polynomial.C
        ((k.ascFactorial β : ℤ) ^ r * ((k + β + 1).ascFactorial β : ℤ) ^ r *
          ((k : ℤ) + (β : ℤ))) *
      ∏ j ∈ Finset.range (2 * β), (genSunPoly α (k + j)) ^ m
  change Polynomial.C ((n + i : ℕ) : ℤ) ∣ Polynomial.C 2 * ∑ k ∈ Finset.Icc 1 n, T k
  have hbase := dvd_two_mul_sum_prod_genSunPoly_range_sub_one (n := n + i) hα hβ hm (by omega) hr
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp only [add_zero] at hbase ⊢
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by rw [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, mul_add]
    exact dvd_add
      (dvd_mul_of_dvd_right (C_dvd_prod_genSunPoly_term_of_dvd_add (t := 0) hr (by omega) (by simp))
        _)
      hbase
  · have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 (n + i - 1) := Finset.Icc_subset_Icc_right (by omega)
    rw [← Finset.sum_sdiff hsub, mul_add] at hbase
    have htail : Polynomial.C ((n + i : ℕ) : ℤ) ∣
        Polynomial.C 2 * ∑ k ∈ Finset.Icc 1 (n + i - 1) \ Finset.Icc 1 n, T k := by
      refine dvd_mul_of_dvd_right (Finset.dvd_sum fun k hk ↦ ?_) _
      obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.mp hk
      rw [Finset.mem_Icc] at hk1 hk2
      exact C_dvd_prod_genSunPoly_term_of_dvd_add (t := n + i - k) hr (by omega) ⟨1, by omega⟩
    exact (dvd_add_right htail).mp hbase

/-- Exact $\mathbb{Z}[X]$ divisibility form of the $\mathrm{lcm}$-normalized product congruence:
for all $\alpha, \beta, m, n, r \ge 1$, $\mathrm{lcm}(n, n + 1, \dots, n + 2\beta + 1)$ divides
$2 \sum_{k=1}^{n} (k)_\beta^r (k + \beta + 1)_\beta^r (k + \beta)
\prod_{j=0}^{2\beta - 1} w_{k + j}^{(\alpha)}(x)^m$ in $\mathbb{Z}[X]$. -/
theorem lcm_dvd_two_mul_sum_prod_genSunPoly {α β m n r : ℕ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Polynomial.C (((Finset.Icc n (n + 2 * β + 1)).lcm id : ℕ) : ℤ) ∣
      Polynomial.C 2 *
        ∑ k ∈ Finset.Icc 1 n,
          Polynomial.C
            ((k.ascFactorial β : ℤ) ^ r * ((k + β + 1).ascFactorial β : ℤ) ^ r *
              ((k : ℤ) + (β : ℤ))) *
          ∏ j ∈ Finset.range (2 * β), (genSunPoly α (k + j)) ^ m := by
  rw [C_dvd_iff_forall_dvd_coeff_int]
  intro c
  rw [Int.natCast_dvd]
  refine Finset.lcm_dvd fun a ha ↦ ?_
  rw [Finset.mem_Icc] at ha
  have hdvd := add_dvd_two_mul_sum_prod_genSunPoly (i := a - n) hα hβ hm hn hr (by omega)
  rw [show n + (a - n) = a by omega] at hdvd
  exact Int.natCast_dvd.mp ((C_dvd_iff_forall_dvd_coeff_int _ _).mp hdvd c)

private lemma lcm_Icc_ne_zero {a b : ℕ} (ha : 1 ≤ a) :
    (Finset.Icc a b).lcm id ≠ 0 := by
  rw [Finset.lcm_ne_zero_iff]
  intro x hx
  rw [Finset.mem_Icc] at hx
  simp only [id_eq]
  omega

private lemma exists_intPoly_of_C_dvd_two_mul {D : ℕ} {S : ℤ[X]} (hD : D ≠ 0)
    (hdvd : Polynomial.C (D : ℤ) ∣ Polynomial.C 2 * S) :
    ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) =
      Polynomial.C ((2 : ℚ) / (D : ℚ)) * S.map (Int.castRingHom ℚ) := by
  obtain ⟨P, hP⟩ := hdvd
  refine ⟨P, ?_⟩
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) hP
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C] at hmap
  have h2 : Int.castRingHom ℚ (2 : ℤ) = (2 : ℚ) := by norm_num
  have hDcast : Int.castRingHom ℚ (D : ℤ) = (D : ℚ) := by simp
  rw [h2, hDcast] at hmap
  have hmul : Polynomial.C ((D : ℚ)⁻¹) * (Polynomial.C (D : ℚ) * P.map (Int.castRingHom ℚ)) =
      Polynomial.C ((D : ℚ)⁻¹) * (Polynomial.C (2 : ℚ) * S.map (Int.castRingHom ℚ)) := by
    rw [hmap]
  rwa [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hD_ne, Polynomial.C_1, one_mul,
    ← mul_assoc, ← Polynomial.C_mul, inv_mul_eq_div] at hmul

/-- Rational-polynomial integrality form: for all $\alpha, \beta, m, n, r \ge 1$,
$\frac{2}{\mathrm{lcm}(n, n + 1, \dots, n + 2\beta + 1)}
\sum_{k=1}^{n} (k)_\beta^r (k + \beta + 1)_\beta^r (k + \beta)
\prod_{j=0}^{2\beta - 1} w_{k + j}^{(\alpha)}(x)^m$ lies in $\mathbb{Z}[x]$. -/
theorem two_div_lcm_mul_sum_prod_genSunPoly_mem_intPoly {α β m n r : ℕ}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hm : 1 ≤ m) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ P : ℤ[X],
      P.map (Int.castRingHom ℚ) =
        Polynomial.C ((2 : ℚ) / (((Finset.Icc n (n + 2 * β + 1)).lcm id : ℕ) : ℚ)) *
          (∑ k ∈ Finset.Icc 1 n,
            Polynomial.C
              ((k.ascFactorial β : ℤ) ^ r * ((k + β + 1).ascFactorial β : ℤ) ^ r *
                ((k : ℤ) + (β : ℤ))) *
            ∏ j ∈ Finset.range (2 * β), (genSunPoly α (k + j)) ^ m).map (Int.castRingHom ℚ) :=
  exists_intPoly_of_C_dvd_two_mul (lcm_Icc_ne_zero hn)
    (lcm_dvd_two_mul_sum_prod_genSunPoly hα hβ hm hn hr)

/-! ### 5. Proof of Z.-W. Sun's Conjecture 5.4(i) and (ii) -/

private lemma denom_dvd_lcm_Icc_add_three (n : ℕ) :
    n * (n + 1) * (n + 2) / Nat.gcd 2 n ∣ (Finset.Icc n (n + 3)).lcm id := by
  have hcop1 : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hcop2 : Nat.Coprime (n + 1) (n + 2) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (n + 1))
  have hlcm1 : Nat.lcm n (n + 1) = n * (n + 1) := hcop1.lcm_eq_mul
  have hgcd2 : Nat.gcd (n * (n + 1)) (n + 2) = Nat.gcd 2 n := by
    rw [mul_comm n (n + 1), hcop2.gcd_mul_left_cancel, Nat.gcd_self_add_right, Nat.gcd_comm]
  have hlcm2 : Nat.lcm (Nat.lcm n (n + 1)) (n + 2) = n * (n + 1) * (n + 2) / Nat.gcd 2 n := by
    rw [hlcm1, Nat.lcm, hgcd2]
  rw [← hlcm2]
  refine Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) ?_
  · exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  · exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private lemma denom_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    n * (n + 1) * (n + 2) / Nat.gcd 2 n ≠ 0 := by
  have hgcd_dvd : Nat.gcd 2 n ∣ n * (n + 1) * (n + 2) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right 2 n) _) _
  have hmul := Nat.div_mul_cancel hgcd_dvd
  have hpos : 0 < n * (n + 1) * (n + 2) := by positivity
  intro h0
  rw [h0, zero_mul] at hmul
  omega

private lemma two_div_denom_rat {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℚ) / ((n * (n + 1) * (n + 2) / Nat.gcd 2 n : ℕ) : ℚ) =
      (2 * (Nat.gcd 2 n : ℚ)) / ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2)) := by
  have hgcd_dvd : Nat.gcd 2 n ∣ n * (n + 1) * (n + 2) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_right 2 n) _) _
  have hD_cast : ((n * (n + 1) * (n + 2) / Nat.gcd 2 n : ℕ) : ℚ) * (Nat.gcd 2 n : ℚ) =
      (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) := by
    exact_mod_cast Nat.div_mul_cancel hgcd_dvd
  have hD_ne : ((n * (n + 1) * (n + 2) / Nat.gcd 2 n : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (denom_ne_zero hn)
  have hden_ne : (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) ≠ 0 := by positivity
  rw [div_eq_div_iff hD_ne hden_ne, ← hD_cast]
  ring

/-- Exact $\mathbb{Z}[X]$ divisibility form of Z.-W. Sun's Conjecture 5.4(i): for all
$\alpha, m, n \ge 1$, $\frac{n(n+1)(n+2)}{\gcd(2, n)}$ divides
$2 \sum_{k=1}^{n} k(k+1)(k+2) (w_k^{(\alpha)}(x) w_{k+1}^{(\alpha)}(x))^m$ in $\mathbb{Z}[X]$. -/
theorem sun_conj_5_4_i_dvd {α m n : ℕ} (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Polynomial.C ((n * (n + 1) * (n + 2) / Nat.gcd 2 n : ℕ) : ℤ) ∣
      Polynomial.C 2 *
        ∑ k ∈ Finset.Icc 1 n,
          Polynomial.C ((k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 2)) *
            (genSunPoly α k * genSunPoly α (k + 1)) ^ m := by
  have h18 := lcm_dvd_two_mul_sum_prod_genSunPoly (β := 1) (r := 1) hα le_rfl hm hn le_rfl
  have hdvd :
      Polynomial.C ((n * (n + 1) * (n + 2) / Nat.gcd 2 n : ℕ) : ℤ) ∣
        Polynomial.C (((Finset.Icc n (n + 2 * 1 + 1)).lcm id : ℕ) : ℤ) := by
    rw [show n + 2 * 1 + 1 = n + 3 by omega]
    exact map_dvd Polynomial.C (Int.ofNat_dvd.mpr (denom_dvd_lcm_Icc_add_three n))
  have hsum :
      ∑ k ∈ Finset.Icc 1 n,
        Polynomial.C
          ((k.ascFactorial 1 : ℤ) ^ 1 * ((k + 1 + 1).ascFactorial 1 : ℤ) ^ 1 *
            ((k : ℤ) + (1 : ℕ))) *
        ∏ j ∈ Finset.range (2 * 1), (genSunPoly α (k + j)) ^ m =
      ∑ k ∈ Finset.Icc 1 n,
        Polynomial.C ((k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 2)) *
          (genSunPoly α k * genSunPoly α (k + 1)) ^ m := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hprod : ∏ j ∈ Finset.range (2 * 1), (genSunPoly α (k + j)) ^ m =
        (genSunPoly α k * genSunPoly α (k + 1)) ^ m := by
      rw [show 2 * 1 = 2 by decide, Finset.prod_range_succ, Finset.prod_range_one, add_zero,
        mul_pow]
    simp only [hprod, Nat.ascFactorial_succ, Nat.ascFactorial_zero, pow_one]
    congr 2; push_cast; ring
  rw [hsum] at h18
  exact dvd_trans hdvd h18

/-- Rational-polynomial integrality form of Z.-W. Sun's Conjecture 5.4(i): for all
$\alpha, m, n \ge 1$,
$\frac{2 \gcd(2, n)}{n(n + 1)(n + 2)}
\sum_{k=1}^{n} k(k + 1)(k + 2) (w_k^{(\alpha)}(x) w_{k + 1}^{(\alpha)}(x))^m$ lies in
$\mathbb{Z}[x]$. -/
theorem sun_conj_5_4_i {α m n : ℕ} (hα : 1 ≤ α) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ P : ℤ[X],
      P.map (Int.castRingHom ℚ) =
        Polynomial.C
            ((2 * (Nat.gcd 2 n : ℚ)) / ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2))) *
          (∑ k ∈ Finset.Icc 1 n,
            Polynomial.C ((k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 2)) *
              (genSunPoly α k * genSunPoly α (k + 1)) ^ m).map (Int.castRingHom ℚ) := by
  rw [← two_div_denom_rat hn]
  exact exists_intPoly_of_C_dvd_two_mul (denom_ne_zero hn) (sun_conj_5_4_i_dvd hα hm hn)

private lemma isPrimitive_two_mul_X_add_one_pow (m : ℕ) :
    ((2 * Polynomial.X + 1 : ℤ[X]) ^ m).IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r ⟨q, hq⟩
  have hc0 : ((2 * Polynomial.X + 1 : ℤ[X]) ^ m).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]; simp
  have hrc : (Polynomial.C r * q).coeff 0 = r * q.coeff 0 := Polynomial.coeff_C_mul q
  rw [hq, hrc] at hc0
  exact IsUnit.of_mul_eq_one (q.coeff 0) hc0

/-- Exact $\mathbb{Z}[X]$ divisibility form of Z.-W. Sun's Conjecture 5.4(ii): for all
$m, n \ge 1$, $\frac{n(n+1)(n+2)}{\gcd(2, n)} (2X + 1)^m$ divides
$2 \sum_{k=1}^{n} k(k+1)(k+2) (w_k(x) w_{k+1}(x))^m$ in $\mathbb{Z}[X]$. -/
theorem sun_conj_5_4_ii_dvd {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Polynomial.C ((n * (n + 1) * (n + 2) / Nat.gcd 2 n : ℕ) : ℤ) *
        (2 * Polynomial.X + 1 : ℤ[X]) ^ m ∣
      Polynomial.C 2 *
        ∑ k ∈ Finset.Icc 1 n,
          Polynomial.C ((k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 2)) *
            (sunPoly k * sunPoly (k + 1)) ^ m := by
  let S : ℤ[X] :=
    ∑ k ∈ Finset.Icc 1 n,
      Polynomial.C ((k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 2)) *
        (sunPoly k * sunPoly (k + 1)) ^ m
  let D : ℕ := n * (n + 1) * (n + 2) / Nat.gcd 2 n
  have hi := sun_conj_5_4_i_dvd (α := 1) le_rfl hm hn
  simp only [genSunPoly_one_left] at hi
  obtain ⟨Q, hQ⟩ := hi
  have hX_dvd_S : (2 * Polynomial.X + 1 : ℤ[X]) ^ m ∣ S := by
    refine Finset.dvd_sum fun k hk ↦ ?_
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    refine dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ?_ m) _
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [show j + j = 2 * j by omega]
      exact dvd_mul_of_dvd_left (two_mul_X_add_one_dvd_sunPoly_two_mul (by omega)) _
    · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
      exact dvd_mul_of_dvd_right (two_mul_X_add_one_dvd_sunPoly_two_mul (by omega)) _
  have hX_dvd_DQ : (2 * Polynomial.X + 1 : ℤ[X]) ^ m ∣ Polynomial.C (D : ℤ) * Q := by
    rw [← hQ]; exact dvd_mul_of_dvd_right hX_dvd_S _
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (denom_ne_zero hn)
  have hX_dvd_Q : (2 * Polynomial.X + 1 : ℤ[X]) ^ m ∣ Q := by
    rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      (isPrimitive_two_mul_X_add_one_pow m)]
    have hmap_dvd := Polynomial.map_dvd (Int.castRingHom ℚ) hX_dvd_DQ
    rw [Polynomial.map_mul, Polynomial.map_C] at hmap_dvd
    have hDcast : Int.castRingHom ℚ (D : ℤ) = (D : ℚ) := by simp
    rw [hDcast] at hmap_dvd
    exact (Polynomial.isUnit_C.mpr hD_ne.isUnit).dvd_mul_left.mp hmap_dvd
  obtain ⟨P, rfl⟩ := hX_dvd_Q
  exact ⟨P, by rw [hQ]; ring⟩

/-- Rational-polynomial integrality form of Z.-W. Sun's Conjecture 5.4(ii): for all $m, n \ge 1$,
there exists $P \in \mathbb{Z}[X]$ such that
$P(x) (2x + 1)^m = \frac{2 \gcd(2, n)}{n(n + 1)(n + 2)}
\sum_{k=1}^{n} k(k + 1)(k + 2) (w_k(x) w_{k + 1}(x))^m$ in $\mathbb{Q}[X]$. -/
theorem sun_conj_5_4_ii {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ P : ℤ[X],
      P.map (Int.castRingHom ℚ) * (2 * Polynomial.X + 1 : ℚ[X]) ^ m =
        Polynomial.C
            ((2 * (Nat.gcd 2 n : ℚ)) / ((n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2))) *
          (∑ k ∈ Finset.Icc 1 n,
            Polynomial.C ((k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 2)) *
              (sunPoly k * sunPoly (k + 1)) ^ m).map (Int.castRingHom ℚ) := by
  obtain ⟨P, hP⟩ := sun_conj_5_4_ii_dvd hm hn
  refine ⟨P, ?_⟩
  let D : ℕ := n * (n + 1) * (n + 2) / Nat.gcd 2 n
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (denom_ne_zero hn)
  have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) hP
  have hQ_eq : (2 * Polynomial.X + 1 : ℤ[X]).map (Int.castRingHom ℚ) =
      (2 * Polynomial.X + 1 : ℚ[X]) := by simp
  have h2 : Int.castRingHom ℚ (2 : ℤ) = (2 : ℚ) := by norm_num
  have hDcast : Int.castRingHom ℚ (D : ℤ) = (D : ℚ) := by simp
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_C, Polynomial.map_pow, hQ_eq, h2, hDcast] at hmap
  have hmul := congrArg (Polynomial.C ((D : ℚ)⁻¹) * ·) hmap.symm
  rw [show Polynomial.C ((D : ℚ)⁻¹) *
        (Polynomial.C (D : ℚ) * (2 * Polynomial.X + 1 : ℚ[X]) ^ m * P.map (Int.castRingHom ℚ)) =
      (Polynomial.C ((D : ℚ)⁻¹) * Polynomial.C (D : ℚ)) *
        (P.map (Int.castRingHom ℚ) * (2 * Polynomial.X + 1 : ℚ[X]) ^ m) by ring,
    ← Polynomial.C_mul, inv_mul_cancel₀ hD_ne, Polynomial.C_1, one_mul,
    ← mul_assoc, ← Polynomial.C_mul, inv_mul_eq_div, two_div_denom_rat hn] at hmul
  exact hmul

end Papers.arxiv_2507_04653

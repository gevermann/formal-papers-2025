module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, "Refined
   enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths",
   arXiv:2501.09208v2, https://arxiv.org/abs/2501.09208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09208.SkewGeneratingFunctions
public import Papers.arxiv_2501_09208.CoeffSkew
public import Papers.arxiv_2501_09208.CoeffSkewPart2
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Refined Skew-Shape Enumeration Theorem (Section 1 & Section 10: Theorem 6)

This file formalizes Theorem 6 (`\TF`, Equations `(1.6)` and `(1.7)`) of Christian Krattenthaler's
*Refined enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths*
(`arXiv:2501.09208v2`, lines 2161–2258 and 5368–5381), combining Lemma 8 (`TableauxMotzkin`),
Proposition 10 (`SkewGeneratingFunctions`), Lemma 12 (`CoeffStraight`), and Lemmas 19–28
(`CoeffSkew` and `CoeffSkewPart2`), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_09208.theorem6_skew_tableaux_lt`: repaired Theorem 6 (`(1.6)`) for `t < f`.
* `Papers.arxiv_2501_09208.theorem6_lt_printed_counterexample_chi1`,
  `Papers.arxiv_2501_09208.theorem6_lt_printed_counterexample_chi2`,
  `Papers.arxiv_2501_09208.theorem6_lt_printed_counterexample_lemma20`: genuine-carrier
  counterexamples to printed `(1.6)` at `(n, f, t, c, d, e) = (1, 2, 1, 0, 0, 1)`,
  `(2, 1, 0, 1, 0, 1)`, and `(6, 2, 1, 1, 0, 3)`.
* `Papers.arxiv_2501_09208.theorem6_skew_tableaux_ge`: exact Theorem 6 (`(1.7)`) for `f ≤ t`.
* `Papers.arxiv_2501_09208.theorem6_nonempty_examples`: concrete intended-domain non-vacuity
  witnesses for both `t < f` and `f ≤ t`.

## Source correspondence

In `main.tex` (`arXiv:2501.09208v2`):
* Section 1, Theorem 6 (`\TF`, Eq. `(1.6)`, lines 2161–2219) and Section 10 (lines 5368–5374):
  `theorem6_skew_tableaux_lt`, `theorem6_lt_printed_counterexample_chi1`,
  `theorem6_lt_printed_counterexample_chi2`, `theorem6_lt_printed_counterexample_lemma20`.
* Section 1, Theorem 6 (`\TF`, Eq. `(1.7)`, lines 2220–2253) and Section 10 (lines 5375–5381):
  `theorem6_skew_tableaux_ge`.

## Formalization notes

* Section 1, Theorem 6 (`arXiv:2501.09208v2`, Eq. `(1.6)`, lines 2169–2219): two discrepancies
  appear in the `t < f` formula:
  1. Line 2170 writes `\chi(t = 0 \text{ and } e = f)\binom{n - 1}{f - 1}` instead of
     `\chi(c = 0 \text{ and } e = f - t)\binom{n - 1}{f - t - 1}` coming from
     `[x^c y^d \alpha^e z^n] (\alpha z / (1 - y z))^{f - t}` (Lemma 19). At
     `(n, f, t, c, d, e) = (1, 2, 1, 0, 0, 1)`, the actual count is `1` while printed `(1.6)` gives
     `0` (`theorem6_lt_printed_counterexample_chi1`); at `(2, 1, 0, 1, 0, 1)`, the actual count is
     `0` while printed `(1.6)` gives `1` (`theorem6_lt_printed_counterexample_chi2`).
  2. Propagating the printed one-term Lemma 20 into Section 10 leaves a spurious factor
     `(c + e - f + t) / (c + e - f)` in the second term and a spurious residual term
     `t (n - 1)! (n - d - f - 1)! / ((n - d - e)(c + e - f) c! d! (n - d - 1)! (e - f - 1)!`
     `(e - f + t - 1)!)`. At `(n, f, t, c, d, e) = (6, 2, 1, 1, 0, 3)`, the actual count is `35`
     while printed `(1.6)` gives `34` (`theorem6_lt_printed_counterexample_lemma20`).
  With repaired Lemma 20, all `(n - d - f - 1)!` and `(n + t - d - f - 1)!` terms cancel
  identically and the second term simplifies to
  `-(n - 1)! / ((c + e + t) c! d! (e - f - 1)! (e + t - 1)!)`, yielding the clean closed form
  `theorem6_skew_tableaux_lt` for all `1 ≤ n, 1 ≤ f, t < f, c + d + 2 * e + t = n + f`.
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Private multivariate extraction and rational simplification helpers -/

private noncomputable def skewMon3 (c d e : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 c + Finsupp.single 1 d + Finsupp.single 2 e

private theorem skewMon3_inj {a₁ b₁ g₁ a₂ b₂ g₂ : ℕ} :
    skewMon3 a₁ b₁ g₁ = skewMon3 a₂ b₂ g₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ g₁ = g₂ := by
  constructor
  · intro h
    have h0 := congrArg (fun p : Fin 3 →₀ ℕ ↦ p 0) h
    have h1 := congrArg (fun p : Fin 3 →₀ ℕ ↦ p 1) h
    have h2 := congrArg (fun p : Fin 3 →₀ ℕ ↦ p 2) h
    simp only [skewMon3, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
      add_zero, zero_add] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem coeff_skewMon3_mul_C (a b g c d e : ℕ) (q : ℚ) :
    ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ a * MvPolynomial.X 1 ^ b *
        MvPolynomial.X 2 ^ g * MvPolynomial.C q).coeff (skewMon3 c d e) =
      if a = c ∧ b = d ∧ g = e then q else 0 := by
  have hm :
      (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ a *
          MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ g =
        MvPolynomial.monomial (skewMon3 a b g) (1 : ℚ) := by
    simp only [skewMon3, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
      mul_one]
  rw [hm, MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial, add_zero, one_mul,
    MvPolynomial.coeff_monomial]
  exact if_congr skewMon3_inj rfl rfl

private theorem coeff_skewPaths_sum (f t n c d e : ℕ) :
    (∑ P : AdmissibleMotzkinPath f t n,
      ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ P.1.umberCount *
        MvPolynomial.X 1 ^ P.1.denimCount *
        MvPolynomial.X 2 ^ P.1.downCount).coeff (skewMon3 c d e)) =
      (Fintype.card {P : AdmissibleMotzkinPath f t n //
        P.1.umberCount = c ∧ P.1.downCount = e ∧ P.1.denimCount = d} : ℚ) := by
  classical
  have hterm : ∀ P : AdmissibleMotzkinPath f t n,
      ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ P.1.umberCount *
        MvPolynomial.X 1 ^ P.1.denimCount *
        MvPolynomial.X 2 ^ P.1.downCount).coeff (skewMon3 c d e) =
        if P.1.umberCount = c ∧ P.1.downCount = e ∧ P.1.denimCount = d then (1 : ℚ) else 0 := by
    intro P
    have h1 := coeff_skewMon3_mul_C P.1.umberCount P.1.denimCount P.1.downCount c d e 1
    simp only [map_one, mul_one] at h1
    rw [h1]
    exact if_congr (by tauto) rfl rfl
  simp_rw [hterm, Finset.sum_boole, Fintype.card_subtype]

private theorem coeff_skewTriples_sum {n f t c d e : ℕ} (hsum : c + d + 2 * e + t = n + f)
    (g : ℕ × ℕ × ℕ → ℚ) :
    (∑ cde ∈ skewTriples n f t,
      ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ cde.1 *
        MvPolynomial.X 1 ^ cde.2.1 * MvPolynomial.X 2 ^ cde.2.2 *
        MvPolynomial.C (g cde)).coeff (skewMon3 c d e)) = g (c, d, e) := by
  have hmem : (c, d, e) ∈ skewTriples n f t := mem_skewTriples.mpr hsum
  simp_rw [coeff_skewMon3_mul_C]
  rw [Finset.sum_eq_single (c, d, e)]
  · simp
  · intro p _ hp
    rw [ite_eq_right_iff]
    intro h; exact absurd (by rcases p with ⟨a, b, g'⟩; simp_all) hp
  · intro hnot; exact absurd hmem hnot

private theorem fact_eq_nat_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
  have h : n = (n - 1) + 1 := by omega
  conv_lhs => rw [h, Nat.factorial_succ]
  push_cast [Nat.cast_sub hn]
  ring

private theorem neg_sum_alt_sign {n f c d e : ℕ} :
    -(∑ b ∈ Finset.Icc (n + f - c - e + 1) (n + f - e + 1),
      (-1 : ℚ) ^ ((n : ℤ) - b - c - e + f + 1) *
        (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
          invFact d * invFact ((b : ℤ) - 1 - d) *
          invFact ((e : ℤ) - f - 1) * invFact ((n : ℤ) - b - e + f + 1))) =
    ∑ b ∈ Finset.Icc (n + f - c - e + 1) (n + f - e + 1),
      (-1 : ℚ) ^ ((n : ℤ) - b - c - e + f) *
        (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
          invFact d * invFact ((b : ℤ) - 1 - d) *
          invFact ((e : ℤ) - f - 1) * invFact ((n : ℤ) - b - e + f + 1)) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [zpow_add_one₀ (by norm_num : (-1 : ℚ) ≠ 0)]
  ring

/-! ### Theorem 6 (`t < f`): Repaired Eq. `(1.6)` and printed counterexamples -/

private theorem thm6_lt_rat_alg {n f t c d e : ℕ} (hn : 1 ≤ n) (hf : 1 ≤ f)
    (hsum : c + d + 2 * e + t = n + f) :
    (((f + t : ℚ) * ((n - 1).factorial : ℚ) /
        (((c : ℚ) + e - f) * ((c : ℚ) + e + t)) *
        invFact c * invFact d * invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) + t - 1) -
      (t : ℚ) * ((n - 1).factorial : ℚ) * ((n - d - f - 1).factorial : ℚ) /
        (((c : ℚ) + e - f) * ((c : ℚ) + e - f + t)) *
        invFact c * invFact d * invFact ((n : ℤ) - d - 1) *
        invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) - f + t - 1)) +
    (((n - 1).factorial : ℚ) / ((c : ℚ) + e - f + t) *
        invFact c * invFact d * invFact ((e : ℤ) - f + t - 1) * invFact ((e : ℤ) - 1) -
      ((n - 1).factorial : ℚ) * ((n + t - d - f - 1).factorial : ℚ) /
        ((c : ℚ) + e - f + t) *
        invFact c * invFact d * invFact ((n : ℤ) - d - 1) *
        invFact ((e : ℤ) - f + t - 1) ^ 2 -
      ((n - 1).factorial : ℚ) / ((c : ℚ) + e - f) *
        invFact c * invFact d * invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) + t - 1) +
      ((n - 1).factorial : ℚ) * ((n + t - d - f - 1).factorial : ℚ) /
        ((c : ℚ) + e - f) *
        invFact c * invFact d * invFact ((n : ℤ) - d - 1) *
        invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) - f + 2 * t - 1)) +
    (((n - 1).factorial : ℚ) * ((n + t - d - f - 1).factorial : ℚ) /
        ((n : ℚ) - d - e) *
        invFact c * invFact d * invFact ((n : ℤ) - d - 1) *
        invFact ((e : ℤ) - f + t - 1) ^ 2 -
      ((n - 1).factorial : ℚ) * ((n - d - f - 1).factorial : ℚ) /
        ((n : ℚ) - d - e) *
        invFact c * invFact d * invFact ((n : ℤ) - d - 1) *
        invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) - f + t - 1)) +
    (((n - 1).factorial : ℚ) * ((n - d - f - 1).factorial : ℚ) /
        ((c : ℚ) + e - f) *
        invFact c * invFact d * invFact ((n : ℤ) - d - 1) *
        invFact ((e : ℤ) - f + t - 1) * invFact ((e : ℤ) - f - 1) -
      ((n - 1).factorial : ℚ) * ((n + t - d - f - 1).factorial : ℚ) /
        ((c : ℚ) + e - f) *
        invFact c * invFact d * invFact ((n : ℤ) - d - 1) *
        invFact ((e : ℤ) - f + 2 * t - 1) * invFact ((e : ℤ) - f - 1)) +
    (((n - 1).factorial : ℚ) / ((n : ℚ) - c - e + f) *
        invFact c * invFact d * invFact ((e : ℤ) - f - 1) *
        invFact ((n : ℤ) - c - d - e + f - 1)) +
    (((n - 1).factorial : ℚ) / ((n : ℚ) - c - e + f - t) *
        invFact c * invFact d * invFact ((e : ℤ) - f + t - 1) * invFact ((e : ℤ) - 1) -
      ((n - 1).factorial : ℚ) / ((n : ℚ) - c - e + f) *
        invFact c * invFact d * invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) + t - 1))) =
    -(((n - 1).factorial : ℚ) / ((c : ℚ) + e + t) *
        invFact c * invFact d * invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) + t - 1)) +
      (n.factorial : ℚ) / (((c : ℚ) + e - f + t) * ((d : ℚ) + e)) *
        invFact c * invFact d * invFact ((e : ℤ) - 1) * invFact ((e : ℤ) - f + t - 1) := by
  have hsum_q : (c : ℚ) + d + 2 * e + t = (n : ℚ) + f := by exact_mod_cast hsum
  have hnde : (n : ℚ) - d - e = (c : ℚ) + e - f + t := by linarith
  have hnceft : (n : ℚ) - c - e + f - t = (d : ℚ) + e := by linarith
  have hidx : (n : ℤ) - c - d - e + f - 1 = (e : ℤ) + t - 1 := by omega
  rw [hnde, hnceft, hidx]
  have hG1 :
      ((f + t : ℚ) * ((n - 1).factorial : ℚ) /
          (((c : ℚ) + e - f) * ((c : ℚ) + e + t)) *
          invFact c * invFact d * invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) + t - 1) -
        ((n - 1).factorial : ℚ) / ((c : ℚ) + e - f) *
          invFact c * invFact d * invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) + t - 1)) =
      -(((n - 1).factorial : ℚ) / ((c : ℚ) + e + t) *
          invFact c * invFact d * invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) + t - 1)) := by
    by_cases he : (e : ℤ) - f - 1 < 0
    · simp [invFact_of_neg he]
    · have hef : (f : ℚ) + 1 ≤ e := by exact_mod_cast (by omega : f + 1 ≤ e)
      have hd1 : (c : ℚ) + e - f ≠ 0 := by linarith [(by positivity : (0 : ℚ) ≤ c)]
      have hd2 : (c : ℚ) + e + t ≠ 0 := by
        have hf1 : (1 : ℚ) ≤ f := by exact_mod_cast hf
        linarith [(by positivity : (0 : ℚ) ≤ c), (by positivity : (0 : ℚ) ≤ t)]
      field_simp [hd1, hd2]; ring
  have hG2 :
      (-((t : ℚ) * ((n - 1).factorial : ℚ) * ((n - d - f - 1).factorial : ℚ) /
          (((c : ℚ) + e - f) * ((c : ℚ) + e - f + t)) *
          invFact c * invFact d * invFact ((n : ℤ) - d - 1) *
          invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) - f + t - 1)) -
        ((n - 1).factorial : ℚ) * ((n - d - f - 1).factorial : ℚ) /
          ((c : ℚ) + e - f + t) *
          invFact c * invFact d * invFact ((n : ℤ) - d - 1) *
          invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) - f + t - 1) +
        ((n - 1).factorial : ℚ) * ((n - d - f - 1).factorial : ℚ) /
          ((c : ℚ) + e - f) *
          invFact c * invFact d * invFact ((n : ℤ) - d - 1) *
          invFact ((e : ℤ) - f + t - 1) * invFact ((e : ℤ) - f - 1)) = 0 := by
    by_cases he : (e : ℤ) - f - 1 < 0
    · simp [invFact_of_neg he]
    · have hef : (f : ℚ) + 1 ≤ e := by exact_mod_cast (by omega : f + 1 ≤ e)
      have hd1 : (c : ℚ) + e - f ≠ 0 := by linarith [(by positivity : (0 : ℚ) ≤ c)]
      have hd2 : (c : ℚ) + e - f + t ≠ 0 := by
        linarith [(by positivity : (0 : ℚ) ≤ c), (by positivity : (0 : ℚ) ≤ t)]
      field_simp [hd1, hd2]; ring
  have hG3 :
      (((n - 1).factorial : ℚ) / ((c : ℚ) + e - f + t) *
          invFact c * invFact d * invFact ((e : ℤ) - f + t - 1) * invFact ((e : ℤ) - 1) +
        ((n - 1).factorial : ℚ) / ((d : ℚ) + e) *
          invFact c * invFact d * invFact ((e : ℤ) - f + t - 1) * invFact ((e : ℤ) - 1)) =
      (n.factorial : ℚ) / (((c : ℚ) + e - f + t) * ((d : ℚ) + e)) *
        invFact c * invFact d * invFact ((e : ℤ) - 1) * invFact ((e : ℤ) - f + t - 1) := by
    by_cases he1 : (e : ℤ) - 1 < 0
    · simp [invFact_of_neg he1]
    · by_cases he2 : (e : ℤ) - f + t - 1 < 0
      · simp [invFact_of_neg he2]
      · have h1 : (1 : ℚ) ≤ e := by exact_mod_cast (by omega : 1 ≤ e)
        have h2 : (1 : ℚ) ≤ (e : ℚ) - f + t := by exact_mod_cast (by omega : (1 : ℤ) ≤ e - f + t)
        have hd1 : (c : ℚ) + e - f + t ≠ 0 := by linarith [(by positivity : (0 : ℚ) ≤ c)]
        have hd2 : (d : ℚ) + e ≠ 0 := by linarith [(by positivity : (0 : ℚ) ≤ d)]
        rw [fact_eq_nat_mul_pred hn]
        field_simp [hd1, hd2]
        have hn_eq : (n : ℚ) = (c : ℚ) + e - f + t + ((d : ℚ) + e) := by linarith
        rw [hn_eq]; ring
  linear_combination hG1 + hG2 + hG3

/-- **Theorem 6, case `t < f` (`\TF`, repaired Eq. `(1.6)`)**: number of skew set-valued standard
tableaux of shape `(e + t, e) / (f, 0)` with `c + e + t - f` entries in row `0` (stated without
natural-number subtraction as `T.rowEntryCount 0 + f = c + e + t`) and `d + e` entries in row `1`
(where `1 ≤ n`, `1 ≤ f`, `t < f`, and `c + d + 2 * e + t = n + f`). -/
theorem theorem6_skew_tableaux_lt {n f t c d e : ℕ} (hn : 1 ≤ n) (hf : 1 ≤ f) (htf : t < f)
    (hsum : c + d + 2 * e + t = n + f) :
    (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n //
        T.rowEntryCount 0 + f = c + e + t ∧ T.rowEntryCount 1 = d + e} : ℚ) =
      (if c = 0 ∧ e = f - t then (zchoose ((n : ℤ) - 1) ((f : ℤ) - t - 1) : ℚ) else 0) -
        ((n - 1).factorial : ℚ) / ((c : ℚ) + e + t) *
          invFact c * invFact d * invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) + t - 1) +
        (n.factorial : ℚ) / (((c : ℚ) + e - f + t) * ((d : ℚ) + e)) *
          invFact c * invFact d * invFact ((e : ℤ) - 1) * invFact ((e : ℤ) - f + t - 1) +
        ∑ b ∈ Finset.Icc (n + f - c - e + 1) (n + f - e + 1),
          (-1 : ℚ) ^ ((n : ℤ) - b - c - e + f) *
            (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
              invFact d * invFact ((b : ℤ) - 1 - d) *
              invFact ((e : ℤ) - f - 1) * invFact ((n : ℤ) - b - e + f + 1)) := by
  classical
  rw [card_skewSetValuedStandardTableau_eq_card_admissibleMotzkinPath f t e c d n hsum]
  let P3 := MvPolynomial (Fin 3) ℚ
  let K := FractionRing P3
  let φ : P3 →+* K := algebraMap P3 K
  have hφ_inj : Function.Injective φ := IsFractionRing.injective P3 K
  let vx : K := φ (MvPolynomial.X 0)
  let vy : K := φ (MvPolynomial.X 1)
  let vα : K := φ (MvPolynomial.X 2)
  have hvα : vα ≠ 0 := by
    intro h0
    have hX : (MvPolynomial.X (2 : Fin 3) : P3) = 0 := hφ_inj (by simpa [vα] using h0)
    have hc := congrArg (fun p : P3 ↦ p.coeff (Finsupp.single 2 1)) hX
    simp at hc
  have hrat : ∀ q : ℚ, (q : K) = φ (MvPolynomial.C q) := fun q ↦
    (map_ratCast (φ.comp (MvPolynomial.C : ℚ →+* P3)) q).symm
  let A2 : ℕ × ℕ × ℕ → ℚ := fun q ↦
    (f + t : ℚ) * ((n - 1).factorial : ℚ) /
        (((q.1 : ℚ) + q.2.2 - f) * ((q.1 : ℚ) + q.2.2 + t)) *
        invFact q.1 * invFact q.2.1 * invFact ((q.2.2 : ℤ) - f - 1) *
        invFact ((q.2.2 : ℤ) + t - 1) -
      (t : ℚ) * ((n - 1).factorial : ℚ) * ((n - q.2.1 - f - 1).factorial : ℚ) /
        (((q.1 : ℚ) + q.2.2 - f) * ((q.1 : ℚ) + q.2.2 - f + t)) *
        invFact q.1 * invFact q.2.1 * invFact ((n : ℤ) - q.2.1 - 1) *
        invFact ((q.2.2 : ℤ) - f - 1) * invFact ((q.2.2 : ℤ) - f + t - 1)
  let A3 : ℕ × ℕ × ℕ → ℚ := fun q ↦
    ((n - 1).factorial : ℚ) / ((q.1 : ℚ) + q.2.2 - f + t) *
        invFact q.1 * invFact q.2.1 * invFact ((q.2.2 : ℤ) - f + t - 1) *
        invFact ((q.2.2 : ℤ) - 1) -
      ((n - 1).factorial : ℚ) * ((n + t - q.2.1 - f - 1).factorial : ℚ) /
        ((q.1 : ℚ) + q.2.2 - f + t) *
        invFact q.1 * invFact q.2.1 * invFact ((n : ℤ) - q.2.1 - 1) *
        invFact ((q.2.2 : ℤ) - f + t - 1) ^ 2 -
      ((n - 1).factorial : ℚ) / ((q.1 : ℚ) + q.2.2 - f) *
        invFact q.1 * invFact q.2.1 * invFact ((q.2.2 : ℤ) - f - 1) *
        invFact ((q.2.2 : ℤ) + t - 1) +
      ((n - 1).factorial : ℚ) * ((n + t - q.2.1 - f - 1).factorial : ℚ) /
        ((q.1 : ℚ) + q.2.2 - f) *
        invFact q.1 * invFact q.2.1 * invFact ((n : ℤ) - q.2.1 - 1) *
        invFact ((q.2.2 : ℤ) - f - 1) * invFact ((q.2.2 : ℤ) - f + 2 * t - 1)
  let A4 : ℕ × ℕ × ℕ → ℚ := fun q ↦
    ((n - 1).factorial : ℚ) * ((n + t - q.2.1 - f - 1).factorial : ℚ) /
        ((n : ℚ) - q.2.1 - q.2.2) *
        invFact q.1 * invFact q.2.1 * invFact ((n : ℤ) - q.2.1 - 1) *
        invFact ((q.2.2 : ℤ) - f + t - 1) ^ 2 -
      ((n - 1).factorial : ℚ) * ((n - q.2.1 - f - 1).factorial : ℚ) /
        ((n : ℚ) - q.2.1 - q.2.2) *
        invFact q.1 * invFact q.2.1 * invFact ((n : ℤ) - q.2.1 - 1) *
        invFact ((q.2.2 : ℤ) - f - 1) * invFact ((q.2.2 : ℤ) - f + t - 1)
  let A5 : ℕ × ℕ × ℕ → ℚ := fun q ↦
    ((n - 1).factorial : ℚ) * ((n - q.2.1 - f - 1).factorial : ℚ) /
        ((q.1 : ℚ) + q.2.2 - f) *
        invFact q.1 * invFact q.2.1 * invFact ((n : ℤ) - q.2.1 - 1) *
        invFact ((q.2.2 : ℤ) - f + t - 1) * invFact ((q.2.2 : ℤ) - f - 1) -
      ((n - 1).factorial : ℚ) * ((n + t - q.2.1 - f - 1).factorial : ℚ) /
        ((q.1 : ℚ) + q.2.2 - f) *
        invFact q.1 * invFact q.2.1 * invFact ((n : ℤ) - q.2.1 - 1) *
        invFact ((q.2.2 : ℤ) - f + 2 * t - 1) * invFact ((q.2.2 : ℤ) - f - 1)
  let A6 : ℕ × ℕ × ℕ → ℚ := fun q ↦
    ((n - 1).factorial : ℚ) / ((n : ℚ) - q.1 - q.2.2 + f) *
        invFact q.1 * invFact q.2.1 * invFact ((q.2.2 : ℤ) - f - 1) *
        invFact ((n : ℤ) - q.1 - q.2.1 - q.2.2 + f - 1) -
      ∑ b ∈ Finset.Icc (n + f - q.1 - q.2.2 + 1) (n + f - q.2.2 + 1),
        (-1 : ℚ) ^ ((n : ℤ) - b - q.1 - q.2.2 + f + 1) *
          (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
            invFact q.2.1 * invFact ((b : ℤ) - 1 - q.2.1) *
            invFact ((q.2.2 : ℤ) - f - 1) * invFact ((n : ℤ) - b - q.2.2 + f + 1))
  let A7 : ℕ × ℕ × ℕ → ℚ := fun q ↦
    ((n - 1).factorial : ℚ) / ((n : ℚ) - q.1 - q.2.2 + f - t) *
        invFact q.1 * invFact q.2.1 * invFact ((q.2.2 : ℤ) - f + t - 1) *
        invFact ((q.2.2 : ℤ) - 1) -
      ((n - 1).factorial : ℚ) / ((n : ℚ) - q.1 - q.2.2 + f) *
        invFact q.1 * invFact q.2.1 * invFact ((q.2.2 : ℤ) - f - 1) *
        invFact ((q.2.2 : ℤ) + t - 1)
  let mkPoly : (ℕ × ℕ × ℕ → ℚ) → P3 := fun g ↦
    ∑ q ∈ skewTriples n f t,
      MvPolynomial.X 0 ^ q.1 * MvPolynomial.X 1 ^ q.2.1 * MvPolynomial.X 2 ^ q.2.2 *
        MvPolynomial.C (g q)
  have hmk : ∀ g : ℕ × ℕ × ℕ → ℚ,
      φ (mkPoly g) = ∑ q ∈ skewTriples n f t, vx ^ q.1 * vy ^ q.2.1 * vα ^ q.2.2 * (g q : K) :=
    fun g ↦ by simp only [mkPoly, map_sum, map_mul, map_pow, ← hrat, vx, vy, vα]
  have hlhs_K : ((admissibleMotzkinGF f t vx vy vα : K⸨X⸩)).coeff (n : ℤ) =
      φ (∑ P : AdmissibleMotzkinPath f t n,
        MvPolynomial.X 0 ^ P.1.umberCount *
          MvPolynomial.X 1 ^ P.1.denimCount *
          MvPolynomial.X 2 ^ P.1.downCount) := by
    rw [PowerSeries.coeff_coe, ite_eq_right_iff.mpr (by omega), Int.natAbs_natCast,
      admissibleMotzkinGF_coeff_eq_sum_admissibleMotzkinPath]
    simp only [map_sum, map_mul, map_pow, vx, vy, vα]
  have hrhs_K : ((admissibleMotzkinGF f t vx vy vα : K⸨X⸩)).coeff (n : ℤ) =
      φ (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ (n - (f - t)) * MvPolynomial.X 2 ^ (f - t) *
          MvPolynomial.C (zchoose ((n : ℤ) - 1) ((f : ℤ) - t - 1) : ℚ) +
        mkPoly A2 + mkPoly A3 + mkPoly A4 + mkPoly A5 + mkPoly A6 + mkPoly A7) := by
    rw [admissibleMotzkinGF_pos_lt_eq (Or.inr hvα) hf htf, sub_eq_add_neg]
    simp only [HahnSeries.coeff_add]
    have h1 := coeff_V0_pow (K := K) hn (f - t) vy vα
    have h2 : _ = ∑ q ∈ skewTriples n f t, vx ^ q.1 * vy ^ q.2.1 * vα ^ q.2.2 * (A2 q : K) :=
      coeff_skew_lt_term2 (K := K) hn hf t vx vy vα (Or.inr hvα)
    have h3 : _ = ∑ q ∈ skewTriples n f t, vx ^ q.1 * vy ^ q.2.1 * vα ^ q.2.2 * (A3 q : K) :=
      coeff_skew_lt_term3 (K := K) hn (le_of_lt htf) vx vy vα (Or.inr hvα)
    have h4 : _ = ∑ q ∈ skewTriples n f t, vx ^ q.1 * vy ^ q.2.1 * vα ^ q.2.2 * (A4 q : K) :=
      coeff_skew_lt_term4 (K := K) hn (le_of_lt htf) vx vy vα
    have h5_neg :
        -(HahnSeries.C vα ^ (f + 1) * (single 1 1 / (1 - HahnSeries.C vy * single 1 1)) ^ (f - t) *
          (((single 1 1 * (motzkinGF vx vy vα : K⸨X⸩)) ^ t -
            (single 1 1 / (1 - HahnSeries.C vy * single 1 1)) ^ t) /
            (HahnSeries.C vx + HahnSeries.C vα * single 1 1 * (motzkinGF vx vy vα : K⸨X⸩))) *
          ((single 1 1 * (motzkinGF vx vy vα : K⸨X⸩)) ^ (t + 1) /
            (1 - HahnSeries.C vα * single 1 1 ^ 2 * (motzkinGF vx vy vα : K⸨X⸩) ^ 2))) =
        HahnSeries.C vα ^ (f + 1) * (single 1 1 / (1 - HahnSeries.C vy * single 1 1)) ^ (f - t) *
          (((single 1 1 / (1 - HahnSeries.C vy * single 1 1)) ^ t -
            (single 1 1 * (motzkinGF vx vy vα : K⸨X⸩)) ^ t) /
            (HahnSeries.C vx + HahnSeries.C vα * single 1 1 * (motzkinGF vx vy vα : K⸨X⸩))) *
          ((single 1 1 * (motzkinGF vx vy vα : K⸨X⸩)) ^ (t + 1) /
            (1 - HahnSeries.C vα * single 1 1 ^ 2 * (motzkinGF vx vy vα : K⸨X⸩) ^ 2)) := by ring
    have h5 : _ = ∑ q ∈ skewTriples n f t, vx ^ q.1 * vy ^ q.2.1 * vα ^ q.2.2 * (A5 q : K) :=
      coeff_skew_lt_term5 (K := K) hn (le_of_lt htf) vx vy vα (Or.inr hvα)
    have h6 : _ = ∑ q ∈ skewTriples n f t, vx ^ q.1 * vy ^ q.2.1 * vα ^ q.2.2 * (A6 q : K) :=
      coeff_skew_term6 (K := K) hn f t vx vy vα
    have h7 : _ = ∑ q ∈ skewTriples n f t, vx ^ q.1 * vy ^ q.2.1 * vα ^ q.2.2 * (A7 q : K) :=
      coeff_skew_lt_term7 (K := K) hn (le_of_lt htf) vx vy vα
    rw [h1, h2, h3, h4, h5_neg, h5, h6, h7,
      show ((f - t : ℕ) : ℤ) - 1 = (f : ℤ) - t - 1 by omega]
    simp only [map_add, hmk, map_mul, map_pow, pow_zero, one_mul, ← hrat, Rat.cast_intCast,
      vx, vy, vα]
    ring
  have hpoly := hφ_inj (hlhs_K.symm.trans hrhs_K)
  have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom (skewMon3 c d e)) hpoly
  simp only [mkPoly, map_add, map_sum, MvPolynomial.coeffAddMonoidHom_apply] at hcoeff
  rw [coeff_skewPaths_sum, coeff_skewMon3_mul_C,
    coeff_skewTriples_sum hsum A2, coeff_skewTriples_sum hsum A3,
    coeff_skewTriples_sum hsum A4, coeff_skewTriples_sum hsum A5,
    coeff_skewTriples_sum hsum A6, coeff_skewTriples_sum hsum A7] at hcoeff
  have hcond :
      (if 0 = c ∧ n - (f - t) = d ∧ f - t = e
        then (zchoose ((n : ℤ) - 1) ((f : ℤ) - t - 1) : ℚ) else 0) =
      if c = 0 ∧ e = f - t then (zchoose ((n : ℤ) - 1) ((f : ℤ) - t - 1) : ℚ) else 0 :=
    if_congr (by omega) rfl rfl
  rw [hcoeff, hcond]
  dsimp only [A2, A3, A4, A5, A6, A7]
  linear_combination thm6_lt_rat_alg hn hf hsum + neg_sum_alt_sign (n := n) (f := f) (c := c)
    (d := d) (e := e)

/-- Genuine-carrier counterexample to printed Theorem 6 `(1.6)` at `n = 1, f = 2, t = 1, c = 0,
d = 0, e = 1` (standing assumptions `1 ≤ n`, `1 ≤ f`, `t < f`, `c + d + 2 * e + t = n + f`): the
actual skew tableau count is `1`, while printed `(1.6)` with `\chi(t = 0 \text{ and } e = f)`
evaluates to `0 ≠ 1`. -/
theorem theorem6_lt_printed_counterexample_chi1 :
    (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape 1 1) 1 //
        T.rowEntryCount 0 + 2 = 0 + 1 + 1 ∧ T.rowEntryCount 1 = 0 + 1} : ℚ) = 1 ∧
    ((if (1 : ℕ) = 0 ∧ (1 : ℕ) = 2 then (zchoose ((1 : ℤ) - 1) ((2 : ℤ) - 1) : ℚ) else 0) -
      ((0 : ℚ) + 1 - 2 + 1) * ((1 - 1).factorial : ℚ) /
        (((0 : ℚ) + 1 - 2) * ((0 : ℚ) + 1 + 1)) *
        invFact (0 : ℕ) * invFact (0 : ℕ) * invFact ((1 : ℤ) - 2 - 1) *
        invFact ((1 : ℤ) + 1 - 1) +
      ((1 : ℕ).factorial : ℚ) / (((0 : ℚ) + 1 - 2 + 1) * ((0 : ℚ) + 1)) *
        invFact (0 : ℕ) * invFact (0 : ℕ) * invFact ((1 : ℤ) - 1) *
        invFact ((1 : ℤ) - 2 + 1 - 1) +
      (1 : ℚ) * ((1 - 1).factorial : ℚ) * ((1 - 0 - 2 - 1).factorial : ℚ) /
        (((1 : ℚ) - 0 - 1) * ((0 : ℚ) + 1 - 2)) *
        invFact (0 : ℕ) * invFact (0 : ℕ) * invFact ((1 : ℤ) - 0 - 1) *
        invFact ((1 : ℤ) - 2 - 1) * invFact ((1 : ℤ) - 2 + 1 - 1) +
      ∑ b ∈ Finset.Icc (1 + 2 - 0 - 1 + 1 : ℕ) (1 + 2 - 1 + 1),
        (-1 : ℚ) ^ ((1 : ℤ) - b - 0 - 1 + 2) *
          (((1 : ℚ) - b) * ((1 - 1).factorial : ℚ) / (b : ℚ) *
            invFact (0 : ℕ) * invFact ((b : ℤ) - 1 - 0) *
            invFact ((1 : ℤ) - 2 - 1) * invFact ((1 : ℤ) - b - 1 + 2 + 1))) = 0 ∧
    (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape 1 1) 1 //
        T.rowEntryCount 0 + 2 = 0 + 1 + 1 ∧ T.rowEntryCount 1 = 0 + 1} : ℚ) ≠
    ((if (1 : ℕ) = 0 ∧ (1 : ℕ) = 2 then (zchoose ((1 : ℤ) - 1) ((2 : ℤ) - 1) : ℚ) else 0) -
      ((0 : ℚ) + 1 - 2 + 1) * ((1 - 1).factorial : ℚ) /
        (((0 : ℚ) + 1 - 2) * ((0 : ℚ) + 1 + 1)) *
        invFact (0 : ℕ) * invFact (0 : ℕ) * invFact ((1 : ℤ) - 2 - 1) *
        invFact ((1 : ℤ) + 1 - 1) +
      ((1 : ℕ).factorial : ℚ) / (((0 : ℚ) + 1 - 2 + 1) * ((0 : ℚ) + 1)) *
        invFact (0 : ℕ) * invFact (0 : ℕ) * invFact ((1 : ℤ) - 1) *
        invFact ((1 : ℤ) - 2 + 1 - 1) +
      (1 : ℚ) * ((1 - 1).factorial : ℚ) * ((1 - 0 - 2 - 1).factorial : ℚ) /
        (((1 : ℚ) - 0 - 1) * ((0 : ℚ) + 1 - 2)) *
        invFact (0 : ℕ) * invFact (0 : ℕ) * invFact ((1 : ℤ) - 0 - 1) *
        invFact ((1 : ℤ) - 2 - 1) * invFact ((1 : ℤ) - 2 + 1 - 1) +
      ∑ b ∈ Finset.Icc (1 + 2 - 0 - 1 + 1 : ℕ) (1 + 2 - 1 + 1),
        (-1 : ℚ) ^ ((1 : ℤ) - b - 0 - 1 + 2) *
          (((1 : ℚ) - b) * ((1 - 1).factorial : ℚ) / (b : ℚ) *
            invFact (0 : ℕ) * invFact ((b : ℤ) - 1 - 0) *
            invFact ((1 : ℤ) - 2 - 1) * invFact ((1 : ℤ) - b - 1 + 2 + 1))) := by
  have hact :
      (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape 1 1) 1 //
          T.rowEntryCount 0 + 2 = 0 + 1 + 1 ∧ T.rowEntryCount 1 = 0 + 1} : ℚ) = 1 := by
    rw [theorem6_skew_tableaux_lt (n := 1) (f := 2) (t := 1) (c := 0) (d := 0) (e := 1)
      (by omega) (by omega) (by omega) (by omega)]
    norm_num [invFact_def, zchoose_def]
  refine ⟨hact, ?_, ?_⟩
  · norm_num [invFact_def, zchoose_def]
  · rw [hact]; norm_num [invFact_def, zchoose_def]

/-- Genuine-carrier counterexample to printed Theorem 6 `(1.6)` at `n = 2, f = 1, t = 0, c = 1,
d = 0, e = 1` (standing assumptions `1 ≤ n`, `1 ≤ f`, `t < f`, `c + d + 2 * e + t = n + f`): the
actual skew tableau count is `0`, while printed `(1.6)` with `\chi(t = 0 \text{ and } e = f)`
evaluates to `1 ≠ 0`. -/
theorem theorem6_lt_printed_counterexample_chi2 :
    (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 1) (twoRowShape 1 0) 2 //
        T.rowEntryCount 0 + 1 = 1 + 1 + 0 ∧ T.rowEntryCount 1 = 0 + 1} : ℚ) = 0 ∧
    ((if (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 then (zchoose ((2 : ℤ) - 1) ((1 : ℤ) - 1) : ℚ) else 0) -
      ((1 : ℚ) + 1 - 1 + 0) * ((2 - 1).factorial : ℚ) /
        (((1 : ℚ) + 1 - 1) * ((1 : ℚ) + 1 + 0)) *
        invFact (1 : ℕ) * invFact (0 : ℕ) * invFact ((1 : ℤ) - 1 - 1) *
        invFact ((1 : ℤ) + 0 - 1) +
      ((2 : ℕ).factorial : ℚ) / (((1 : ℚ) + 1 - 1 + 0) * ((0 : ℚ) + 1)) *
        invFact (1 : ℕ) * invFact (0 : ℕ) * invFact ((1 : ℤ) - 1) *
        invFact ((1 : ℤ) - 1 + 0 - 1) +
      (0 : ℚ) * ((2 - 1).factorial : ℚ) * ((2 - 0 - 1 - 1).factorial : ℚ) /
        (((2 : ℚ) - 0 - 1) * ((1 : ℚ) + 1 - 1)) *
        invFact (1 : ℕ) * invFact (0 : ℕ) * invFact ((2 : ℤ) - 0 - 1) *
        invFact ((1 : ℤ) - 1 - 1) * invFact ((1 : ℤ) - 1 + 0 - 1) +
      ∑ b ∈ Finset.Icc (2 + 1 - 1 - 1 + 1 : ℕ) (2 + 1 - 1 + 1),
        (-1 : ℚ) ^ ((2 : ℤ) - b - 1 - 1 + 1) *
          (((2 : ℚ) - b) * ((2 - 1).factorial : ℚ) / (b : ℚ) *
            invFact (0 : ℕ) * invFact ((b : ℤ) - 1 - 0) *
            invFact ((1 : ℤ) - 1 - 1) * invFact ((2 : ℤ) - b - 1 + 1 + 1))) = 1 ∧
    (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 1) (twoRowShape 1 0) 2 //
        T.rowEntryCount 0 + 1 = 1 + 1 + 0 ∧ T.rowEntryCount 1 = 0 + 1} : ℚ) ≠
    ((if (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 then (zchoose ((2 : ℤ) - 1) ((1 : ℤ) - 1) : ℚ) else 0) -
      ((1 : ℚ) + 1 - 1 + 0) * ((2 - 1).factorial : ℚ) /
        (((1 : ℚ) + 1 - 1) * ((1 : ℚ) + 1 + 0)) *
        invFact (1 : ℕ) * invFact (0 : ℕ) * invFact ((1 : ℤ) - 1 - 1) *
        invFact ((1 : ℤ) + 0 - 1) +
      ((2 : ℕ).factorial : ℚ) / (((1 : ℚ) + 1 - 1 + 0) * ((0 : ℚ) + 1)) *
        invFact (1 : ℕ) * invFact (0 : ℕ) * invFact ((1 : ℤ) - 1) *
        invFact ((1 : ℤ) - 1 + 0 - 1) +
      (0 : ℚ) * ((2 - 1).factorial : ℚ) * ((2 - 0 - 1 - 1).factorial : ℚ) /
        (((2 : ℚ) - 0 - 1) * ((1 : ℚ) + 1 - 1)) *
        invFact (1 : ℕ) * invFact (0 : ℕ) * invFact ((2 : ℤ) - 0 - 1) *
        invFact ((1 : ℤ) - 1 - 1) * invFact ((1 : ℤ) - 1 + 0 - 1) +
      ∑ b ∈ Finset.Icc (2 + 1 - 1 - 1 + 1 : ℕ) (2 + 1 - 1 + 1),
        (-1 : ℚ) ^ ((2 : ℤ) - b - 1 - 1 + 1) *
          (((2 : ℚ) - b) * ((2 - 1).factorial : ℚ) / (b : ℚ) *
            invFact (0 : ℕ) * invFact ((b : ℤ) - 1 - 0) *
            invFact ((1 : ℤ) - 1 - 1) * invFact ((2 : ℤ) - b - 1 + 1 + 1))) := by
  have hact :
      (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 1) (twoRowShape 1 0) 2 //
          T.rowEntryCount 0 + 1 = 1 + 1 + 0 ∧ T.rowEntryCount 1 = 0 + 1} : ℚ) = 0 := by
    rw [theorem6_skew_tableaux_lt (n := 2) (f := 1) (t := 0) (c := 1) (d := 0) (e := 1)
      (by omega) (by omega) (by omega) (by omega)]
    norm_num [invFact_def, zchoose_def]
  refine ⟨hact, ?_, ?_⟩
  · norm_num [invFact_def, zchoose_def]
  · rw [hact]; norm_num [invFact_def, zchoose_def]

/-- Genuine-carrier counterexample to printed Theorem 6 `(1.6)` at `n = 6, f = 2, t = 1, c = 1,
d = 0, e = 3` (standing assumptions `1 ≤ n`, `1 ≤ f`, `t < f`, `c + d + 2 * e + t = n + f`): the
leading indicator vanishes in both versions, yet the propagated Lemma 20 discrepancy makes printed
`(1.6)` evaluate to `34` whereas the actual skew tableau count is `35 ≠ 34`. -/
theorem theorem6_lt_printed_counterexample_lemma20 :
    (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape 3 1) 6 //
        T.rowEntryCount 0 + 2 = 1 + 3 + 1 ∧ T.rowEntryCount 1 = 0 + 3} : ℚ) = 35 ∧
    ((if (1 : ℕ) = 0 ∧ (3 : ℕ) = 2 then (zchoose ((6 : ℤ) - 1) ((2 : ℤ) - 1) : ℚ) else 0) -
      ((1 : ℚ) + 3 - 2 + 1) * ((6 - 1).factorial : ℚ) /
        (((1 : ℚ) + 3 - 2) * ((1 : ℚ) + 3 + 1)) *
        invFact (1 : ℕ) * invFact (0 : ℕ) * invFact ((3 : ℤ) - 2 - 1) *
        invFact ((3 : ℤ) + 1 - 1) +
      ((6 : ℕ).factorial : ℚ) / (((1 : ℚ) + 3 - 2 + 1) * ((0 : ℚ) + 3)) *
        invFact (1 : ℕ) * invFact (0 : ℕ) * invFact ((3 : ℤ) - 1) *
        invFact ((3 : ℤ) - 2 + 1 - 1) +
      (1 : ℚ) * ((6 - 1).factorial : ℚ) * ((6 - 0 - 2 - 1).factorial : ℚ) /
        (((6 : ℚ) - 0 - 3) * ((1 : ℚ) + 3 - 2)) *
        invFact (1 : ℕ) * invFact (0 : ℕ) * invFact ((6 : ℤ) - 0 - 1) *
        invFact ((3 : ℤ) - 2 - 1) * invFact ((3 : ℤ) - 2 + 1 - 1) +
      ∑ b ∈ Finset.Icc (6 + 2 - 1 - 3 + 1 : ℕ) (6 + 2 - 3 + 1),
        (-1 : ℚ) ^ ((6 : ℤ) - b - 1 - 3 + 2) *
          (((6 : ℚ) - b) * ((6 - 1).factorial : ℚ) / (b : ℚ) *
            invFact (0 : ℕ) * invFact ((b : ℤ) - 1 - 0) *
            invFact ((3 : ℤ) - 2 - 1) * invFact ((6 : ℤ) - b - 3 + 2 + 1))) = 34 ∧
    (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape 3 1) 6 //
        T.rowEntryCount 0 + 2 = 1 + 3 + 1 ∧ T.rowEntryCount 1 = 0 + 3} : ℚ) ≠
    ((if (1 : ℕ) = 0 ∧ (3 : ℕ) = 2 then (zchoose ((6 : ℤ) - 1) ((2 : ℤ) - 1) : ℚ) else 0) -
      ((1 : ℚ) + 3 - 2 + 1) * ((6 - 1).factorial : ℚ) /
        (((1 : ℚ) + 3 - 2) * ((1 : ℚ) + 3 + 1)) *
        invFact (1 : ℕ) * invFact (0 : ℕ) * invFact ((3 : ℤ) - 2 - 1) *
        invFact ((3 : ℤ) + 1 - 1) +
      ((6 : ℕ).factorial : ℚ) / (((1 : ℚ) + 3 - 2 + 1) * ((0 : ℚ) + 3)) *
        invFact (1 : ℕ) * invFact (0 : ℕ) * invFact ((3 : ℤ) - 1) *
        invFact ((3 : ℤ) - 2 + 1 - 1) +
      (1 : ℚ) * ((6 - 1).factorial : ℚ) * ((6 - 0 - 2 - 1).factorial : ℚ) /
        (((6 : ℚ) - 0 - 3) * ((1 : ℚ) + 3 - 2)) *
        invFact (1 : ℕ) * invFact (0 : ℕ) * invFact ((6 : ℤ) - 0 - 1) *
        invFact ((3 : ℤ) - 2 - 1) * invFact ((3 : ℤ) - 2 + 1 - 1) +
      ∑ b ∈ Finset.Icc (6 + 2 - 1 - 3 + 1 : ℕ) (6 + 2 - 3 + 1),
        (-1 : ℚ) ^ ((6 : ℤ) - b - 1 - 3 + 2) *
          (((6 : ℚ) - b) * ((6 - 1).factorial : ℚ) / (b : ℚ) *
            invFact (0 : ℕ) * invFact ((b : ℤ) - 1 - 0) *
            invFact ((3 : ℤ) - 2 - 1) * invFact ((6 : ℤ) - b - 3 + 2 + 1))) := by
  have hIcc : Finset.Icc (6 + 2 - 1 - 3 + 1 : ℕ) (6 + 2 - 3 + 1) = {5, 6} := by decide
  have hact :
      (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape 3 1) 6 //
          T.rowEntryCount 0 + 2 = 1 + 3 + 1 ∧ T.rowEntryCount 1 = 0 + 3} : ℚ) = 35 := by
    rw [theorem6_skew_tableaux_lt (n := 6) (f := 2) (t := 1) (c := 1) (d := 0) (e := 3)
      (by omega) (by omega) (by omega) (by omega), hIcc]
    norm_num [invFact_def, zchoose_def, Nat.factorial]
  refine ⟨hact, ?_, ?_⟩
  · rw [hIcc]; norm_num [invFact_def, zchoose_def, Nat.factorial]
  · rw [hact, hIcc]; norm_num [invFact_def, zchoose_def, Nat.factorial]

/-! ### Theorem 6 (`f ≤ t`): Exact Eq. `(1.7)` and non-vacuity witnesses -/

private theorem thm6_ge_rat_alg {n f t c d e : ℕ} (hn : 1 ≤ n) (hft : f ≤ t)
    (hsum : c + d + 2 * e + t = n + f) :
    ((((n - 1).factorial : ℚ) / ((n : ℚ) - d - e) *
        invFact c * invFact d * invFact ((e : ℤ) - 1) * invFact ((e : ℤ) - f + t - 1) -
      ((n - 1).factorial : ℚ) / ((n : ℚ) - d - e + f) *
        invFact c * invFact d * invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) + t - 1)) +
    (((n - 1).factorial : ℚ) / ((n : ℚ) - c - e + f) *
        invFact c * invFact d * invFact ((e : ℤ) - f - 1) *
        invFact ((n : ℤ) - c - d - e + f - 1)) +
    (((t : ℚ) - f) * ((n - 1).factorial : ℚ) /
        (((d : ℚ) + e) * ((n : ℚ) - c - e)) *
        invFact ((n : ℤ) - c - d - e - 1) *
        invFact c * invFact d * invFact ((e : ℤ) - 1)) +
    (((n - 1).factorial : ℚ) / ((d : ℚ) + e - f + t) *
        invFact c * invFact d * invFact ((e : ℤ) - 1) * invFact ((e : ℤ) - f + t - 1) -
      ((n - 1).factorial : ℚ) / ((d : ℚ) + e + t) *
        invFact c * invFact d * invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) + t - 1))) =
    (n.factorial : ℚ) / (((c : ℚ) + e - f + t) * ((d : ℚ) + e)) *
        invFact c * invFact d * invFact ((e : ℤ) - 1) * invFact ((e : ℤ) - f + t - 1) -
      ((n - 1).factorial : ℚ) / ((c : ℚ) + e + t) *
        invFact c * invFact d * invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) + t - 1) := by
  have hsum_q : (c : ℚ) + d + 2 * e + t = (n : ℚ) + f := by exact_mod_cast hsum
  have hnde : (n : ℚ) - d - e = (c : ℚ) + e - f + t := by linarith
  have hndef : (n : ℚ) - d - e + f = (c : ℚ) + e + t := by linarith
  have hncef : (n : ℚ) - c - e + f = (d : ℚ) + e + t := by linarith
  have hnce : (n : ℚ) - c - e = (d : ℚ) + e - f + t := by linarith
  have hidx1 : (n : ℤ) - c - d - e + f - 1 = (e : ℤ) + t - 1 := by omega
  have hidx2 : (n : ℤ) - c - d - e - 1 = (e : ℤ) - f + t - 1 := by omega
  rw [hndef, hnde, hncef, hnce, hidx1, hidx2]
  have hcomb :
      (((n - 1).factorial : ℚ) / ((c : ℚ) + e - f + t) *
          invFact c * invFact d * invFact ((e : ℤ) - 1) * invFact ((e : ℤ) - f + t - 1) +
        ((t : ℚ) - f) * ((n - 1).factorial : ℚ) /
          (((d : ℚ) + e) * ((d : ℚ) + e - f + t)) *
          invFact ((e : ℤ) - f + t - 1) *
          invFact c * invFact d * invFact ((e : ℤ) - 1) +
        ((n - 1).factorial : ℚ) / ((d : ℚ) + e - f + t) *
          invFact c * invFact d * invFact ((e : ℤ) - 1) * invFact ((e : ℤ) - f + t - 1)) =
      (n.factorial : ℚ) / (((c : ℚ) + e - f + t) * ((d : ℚ) + e)) *
        invFact c * invFact d * invFact ((e : ℤ) - 1) * invFact ((e : ℤ) - f + t - 1) := by
    by_cases he : (e : ℤ) - 1 < 0
    · simp [invFact_of_neg he]
    · have h1 : (1 : ℚ) ≤ e := by exact_mod_cast (by omega : 1 ≤ e)
      have hft_q : (f : ℚ) ≤ t := by exact_mod_cast hft
      have hd1 : (c : ℚ) + e - f + t ≠ 0 := by linarith [(by positivity : (0 : ℚ) ≤ c)]
      have hd2 : (d : ℚ) + e ≠ 0 := by linarith [(by positivity : (0 : ℚ) ≤ d)]
      have hd3 : (d : ℚ) + e - f + t ≠ 0 := by linarith [(by positivity : (0 : ℚ) ≤ d)]
      rw [fact_eq_nat_mul_pred hn]
      field_simp [hd1, hd2, hd3]
      have hn_eq : (n : ℚ) = (c : ℚ) + e - f + t + ((d : ℚ) + e) := by linarith
      rw [hn_eq]; ring
  linear_combination hcomb

/-- **Theorem 6, case `f ≤ t` (`\TF`, exact Eq. `(1.7)`)**: number of skew set-valued standard
tableaux of shape `(e + t, e) / (f, 0)` with `c + e + t - f` entries in row `0` (stated without
natural-number subtraction as `T.rowEntryCount 0 + f = c + e + t`) and `d + e` entries in row `1`
(where `1 ≤ n`, `1 ≤ f`, `f ≤ t`, and `c + d + 2 * e + t = n + f`). -/
theorem theorem6_skew_tableaux_ge {n f t c d e : ℕ} (hn : 1 ≤ n) (hf : 1 ≤ f) (hft : f ≤ t)
    (hsum : c + d + 2 * e + t = n + f) :
    (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape f) (twoRowShape e t) n //
        T.rowEntryCount 0 + f = c + e + t ∧ T.rowEntryCount 1 = d + e} : ℚ) =
      (if d = 0 ∧ e = 0 then (zchoose ((n : ℤ) - 1) ((t : ℤ) - f - 1) : ℚ) else 0) +
        (n.factorial : ℚ) / (((c : ℚ) + e - f + t) * ((d : ℚ) + e)) *
          invFact c * invFact d * invFact ((e : ℤ) - 1) * invFact ((e : ℤ) - f + t - 1) -
        ((n - 1).factorial : ℚ) / ((c : ℚ) + e + t) *
          invFact c * invFact d * invFact ((e : ℤ) - f - 1) * invFact ((e : ℤ) + t - 1) +
        ∑ b ∈ Finset.Icc (n + f - c - e + 1) (n + f - e + 1),
          (-1 : ℚ) ^ ((n : ℤ) - b - c - e + f) *
            (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
              invFact d * invFact ((b : ℤ) - 1 - d) *
              invFact ((e : ℤ) - f - 1) * invFact ((n : ℤ) - b - e + f + 1)) := by
  classical
  rw [card_skewSetValuedStandardTableau_eq_card_admissibleMotzkinPath f t e c d n hsum]
  let P3 := MvPolynomial (Fin 3) ℚ
  let K := FractionRing P3
  let φ : P3 →+* K := algebraMap P3 K
  have hφ_inj : Function.Injective φ := IsFractionRing.injective P3 K
  let vx : K := φ (MvPolynomial.X 0)
  let vy : K := φ (MvPolynomial.X 1)
  let vα : K := φ (MvPolynomial.X 2)
  have hvα : vα ≠ 0 := by
    intro h0
    have hX : (MvPolynomial.X (2 : Fin 3) : P3) = 0 := hφ_inj (by simpa [vα] using h0)
    have hc := congrArg (fun p : P3 ↦ p.coeff (Finsupp.single 2 1)) hX
    simp at hc
  have hrat : ∀ q : ℚ, (q : K) = φ (MvPolynomial.C q) := fun q ↦
    (map_ratCast (φ.comp (MvPolynomial.C : ℚ →+* P3)) q).symm
  let B2 : ℕ × ℕ × ℕ → ℚ := fun q ↦
    ((n - 1).factorial : ℚ) / ((n : ℚ) - q.2.1 - q.2.2) *
        invFact q.1 * invFact q.2.1 * invFact ((q.2.2 : ℤ) - 1) *
        invFact ((q.2.2 : ℤ) - f + t - 1) -
      ((n - 1).factorial : ℚ) / ((n : ℚ) - q.2.1 - q.2.2 + f) *
        invFact q.1 * invFact q.2.1 * invFact ((q.2.2 : ℤ) - f - 1) *
        invFact ((q.2.2 : ℤ) + t - 1)
  let B3 : ℕ × ℕ × ℕ → ℚ := fun q ↦
    ((n - 1).factorial : ℚ) / ((n : ℚ) - q.1 - q.2.2 + f) *
        invFact q.1 * invFact q.2.1 * invFact ((q.2.2 : ℤ) - f - 1) *
        invFact ((n : ℤ) - q.1 - q.2.1 - q.2.2 + f - 1) -
      ∑ b ∈ Finset.Icc (n + f - q.1 - q.2.2 + 1) (n + f - q.2.2 + 1),
        (-1 : ℚ) ^ ((n : ℤ) - b - q.1 - q.2.2 + f + 1) *
          (((n : ℚ) - b) * ((n - 1).factorial : ℚ) / (b : ℚ) *
            invFact q.2.1 * invFact ((b : ℤ) - 1 - q.2.1) *
            invFact ((q.2.2 : ℤ) - f - 1) * invFact ((n : ℤ) - b - q.2.2 + f + 1))
  let B4 : ℕ × ℕ × ℕ → ℚ := fun q ↦
    ((t : ℚ) - f) * ((n - 1).factorial : ℚ) /
        (((q.2.1 : ℚ) + q.2.2) * ((n : ℚ) - q.1 - q.2.2)) *
        invFact ((n : ℤ) - q.1 - q.2.1 - q.2.2 - 1) *
        invFact q.1 * invFact q.2.1 * invFact ((q.2.2 : ℤ) - 1)
  let B5 : ℕ × ℕ × ℕ → ℚ := fun q ↦
    ((n - 1).factorial : ℚ) / ((q.2.1 : ℚ) + q.2.2 - f + t) *
        invFact q.1 * invFact q.2.1 * invFact ((q.2.2 : ℤ) - 1) *
        invFact ((q.2.2 : ℤ) - f + t - 1) -
      ((n - 1).factorial : ℚ) / ((q.2.1 : ℚ) + q.2.2 + t) *
        invFact q.1 * invFact q.2.1 * invFact ((q.2.2 : ℤ) - f - 1) *
        invFact ((q.2.2 : ℤ) + t - 1)
  let mkPoly : (ℕ × ℕ × ℕ → ℚ) → P3 := fun g ↦
    ∑ q ∈ skewTriples n f t,
      MvPolynomial.X 0 ^ q.1 * MvPolynomial.X 1 ^ q.2.1 * MvPolynomial.X 2 ^ q.2.2 *
        MvPolynomial.C (g q)
  have hmk : ∀ g : ℕ × ℕ × ℕ → ℚ,
      φ (mkPoly g) = ∑ q ∈ skewTriples n f t, vx ^ q.1 * vy ^ q.2.1 * vα ^ q.2.2 * (g q : K) :=
    fun g ↦ by simp only [mkPoly, map_sum, map_mul, map_pow, ← hrat, vx, vy, vα]
  have hlhs_K : ((admissibleMotzkinGF f t vx vy vα : K⸨X⸩)).coeff (n : ℤ) =
      φ (∑ P : AdmissibleMotzkinPath f t n,
        MvPolynomial.X 0 ^ P.1.umberCount *
          MvPolynomial.X 1 ^ P.1.denimCount *
          MvPolynomial.X 2 ^ P.1.downCount) := by
    rw [PowerSeries.coeff_coe, ite_eq_right_iff.mpr (by omega), Int.natAbs_natCast,
      admissibleMotzkinGF_coeff_eq_sum_admissibleMotzkinPath]
    simp only [map_sum, map_mul, map_pow, vx, vy, vα]
  have hrhs_K : ((admissibleMotzkinGF f t vx vy vα : K⸨X⸩)).coeff (n : ℤ) =
      φ (MvPolynomial.X 0 ^ (n - (t - f)) * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0 *
          MvPolynomial.C (zchoose ((n : ℤ) - 1) ((t : ℤ) - f - 1) : ℚ) +
        mkPoly B2 + mkPoly B3 + mkPoly B4 + mkPoly B5) := by
    rw [admissibleMotzkinGF_pos_ge_eq (Or.inr hvα) hf hft]
    simp only [HahnSeries.coeff_add]
    have h1 := coeff_U0_pow (K := K) hn (t - f) vx
    have h2 : _ = ∑ q ∈ skewTriples n f t, vx ^ q.1 * vy ^ q.2.1 * vα ^ q.2.2 * (B2 q : K) :=
      coeff_skew_ge_term2 (K := K) hn hft vx vy vα
    have h3 : _ = ∑ q ∈ skewTriples n f t, vx ^ q.1 * vy ^ q.2.1 * vα ^ q.2.2 * (B3 q : K) :=
      coeff_skew_term6 (K := K) hn f t vx vy vα
    have h4 : _ = ∑ q ∈ skewTriples n f t, vx ^ q.1 * vy ^ q.2.1 * vα ^ q.2.2 * (B4 q : K) :=
      coeff_skew_ge_term4 (K := K) hn hft vx vy vα (Or.inr hvα)
    have h5 : _ = ∑ q ∈ skewTriples n f t, vx ^ q.1 * vy ^ q.2.1 * vα ^ q.2.2 * (B5 q : K) :=
      coeff_skew_ge_term5 (K := K) hn hft vx vy vα
    rw [h1, h2, h3, h4, h5,
      show ((t - f : ℕ) : ℤ) - 1 = (t : ℤ) - f - 1 by omega]
    simp only [map_add, hmk, map_mul, map_pow, pow_zero, mul_one, ← hrat, Rat.cast_intCast,
      vx, vy, vα]
    ring
  have hpoly := hφ_inj (hlhs_K.symm.trans hrhs_K)
  have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom (skewMon3 c d e)) hpoly
  simp only [mkPoly, map_add, map_sum, MvPolynomial.coeffAddMonoidHom_apply] at hcoeff
  rw [coeff_skewPaths_sum, coeff_skewMon3_mul_C,
    coeff_skewTriples_sum hsum B2, coeff_skewTriples_sum hsum B3,
    coeff_skewTriples_sum hsum B4, coeff_skewTriples_sum hsum B5] at hcoeff
  have hcond :
      (if n - (t - f) = c ∧ 0 = d ∧ 0 = e
        then (zchoose ((n : ℤ) - 1) ((t : ℤ) - f - 1) : ℚ) else 0) =
      if d = 0 ∧ e = 0 then (zchoose ((n : ℤ) - 1) ((t : ℤ) - f - 1) : ℚ) else 0 :=
    if_congr (by omega) rfl rfl
  rw [hcoeff, hcond]
  dsimp only [B2, B3, B4, B5]
  linear_combination thm6_ge_rat_alg hn hft hsum + neg_sum_alt_sign (n := n) (f := f) (c := c)
    (d := d) (e := e)

/-- Concrete intended-domain non-vacuity checks for Theorem 6 on genuine
`SkewSetValuedStandardTableau` carriers in both regimes: `t < f` at `(n, f, t, c, d, e) =
(6, 2, 1, 1, 0, 3)` (exact count `35 > 0`) and `f ≤ t` at `(n, f, t, c, d, e) =
(4, 1, 2, 0, 1, 1)` (exact count `6 > 0`). -/
theorem theorem6_nonempty_examples :
    (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape 3 1) 6 //
        T.rowEntryCount 0 + 2 = 1 + 3 + 1 ∧ T.rowEntryCount 1 = 0 + 3} = 35 ∧
      0 < Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape 3 1) 6 //
        T.rowEntryCount 0 + 2 = 1 + 3 + 1 ∧ T.rowEntryCount 1 = 0 + 3}) ∧
    (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 1) (twoRowShape 1 2) 4 //
        T.rowEntryCount 0 + 1 = 0 + 1 + 2 ∧ T.rowEntryCount 1 = 1 + 1} = 6 ∧
      0 < Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 1) (twoRowShape 1 2) 4 //
        T.rowEntryCount 0 + 1 = 0 + 1 + 2 ∧ T.rowEntryCount 1 = 1 + 1}) := by
  have hlt_q :
      (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape 3 1) 6 //
          T.rowEntryCount 0 + 2 = 1 + 3 + 1 ∧ T.rowEntryCount 1 = 0 + 3} : ℚ) = (35 : ℕ) := by
    simpa using theorem6_lt_printed_counterexample_lemma20.1
  have hlt :
      Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 2) (twoRowShape 3 1) 6 //
        T.rowEntryCount 0 + 2 = 1 + 3 + 1 ∧ T.rowEntryCount 1 = 0 + 3} = 35 :=
    Nat.cast_injective hlt_q
  have hge_q :
      (Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 1) (twoRowShape 1 2) 4 //
          T.rowEntryCount 0 + 1 = 0 + 1 + 2 ∧ T.rowEntryCount 1 = 1 + 1} : ℚ) = (6 : ℕ) := by
    rw [theorem6_skew_tableaux_ge (n := 4) (f := 1) (t := 2) (c := 0) (d := 1) (e := 1)
      (by omega) (by omega) (by omega) (by omega)]
    norm_num [invFact_def, zchoose_def, Nat.factorial]
  have hge :
      Fintype.card {T : SkewSetValuedStandardTableau (firstRowShape 1) (twoRowShape 1 2) 4 //
        T.rowEntryCount 0 + 1 = 0 + 1 + 2 ∧ T.rowEntryCount 1 = 1 + 1} = 6 :=
    Nat.cast_injective hge_q
  exact ⟨⟨hlt, by omega⟩, ⟨hge, by omega⟩⟩

end Papers.arxiv_2501_09208

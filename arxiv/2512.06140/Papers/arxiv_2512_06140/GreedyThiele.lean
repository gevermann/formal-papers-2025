module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll,
   "RationalFunctionApproximation.jl: Rational Approximation On Discrete and Continuous
   Domains", arXiv:2512.06140, https://arxiv.org/abs/2512.06140. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Papers.arxiv_2512_06140.ThieleContinuedFraction

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Finset.Max

/-!
# Greedy Thiele Rational Types and Salazar's Adaptive Node-Selection Step

This module formalizes the parity classification of Thiele continued-fraction rational types, the
incremental `ThieleInterpolant` representation (including its pole and root characterizations and
pole-free complex differentiability), and Salazar's greedy adaptive test-point selection step from
Tobin A. Driscoll, *"RationalFunctionApproximation.jl: Rational Approximation On Discrete and
Continuous Domains"* (`arXiv:2512.06140v1`), under standard Lean axioms.

## Main declarations

- `monic_thieleDenPoly_odd`, `degree_thieleDenPoly_odd`, `degree_thieleNumPoly_odd_eq_iff`,
  `monic_thieleNumPoly_even`, `degree_thieleNumPoly_even`, `degree_thieleDenPoly_even_eq_iff`,
  `degree_thielePoly_odd_paper`, `degree_thieleRatFunc_odd_paper_le`,
  `degree_num_thieleRatFunc_odd_paper_eq`, `degree_thieleRatFunc_even_le`,
  `degree_num_thieleRatFunc_even_eq`: sharp parity classification of Thiele rational types, proving
  generic type $(m - 1, m - 1)$ when $n = 2m - 1$ ($m \ge 1$) and generic type $(m, m - 1)$ when
  $n = 2m$ ($m \ge 1$).
- `thiele_odd_type_counterexample`, `thiele_even_type_counterexample`: concrete interpolating
  counterexamples on `ℂ` for $n = 3$ and $n = 4$ demonstrating the $(1, 1)$ upward index shift in
  the rational type formula printed in the source text.
- `ThieleInterpolant`, `thieleApproximateValues`, `thieleApproximateOnNodes`,
  `ThieleInterpolant.addNode`, `isRoot_denom_thieleInterpolant_iff`,
  `isRoot_num_thieleInterpolant_iff`, `differentiableOn_thiele_div_of_poles_disjoint`: bundled
  Thiele interpolant data structure, $O(n)$ incremental single-node weight update, characterization
  of reduced `RatFunc` poles and roots via continuant polynomials, and complex differentiability on
  domains disjoint from the poles.
- `thieleResidualNorm`, `salazarGreedyPoint`, `thieleGreedy_lt_tol_iff`, `salazarGreedyStep`,
  `salazarGreedyStep_interpolates_new_node`, `isNonDegenerateThieleStep_salazar_of_one`,
  `salazarGreedyStep_intended_domain_witness`: Salazar's greedy worst-residual test-point selector,
  equivalence of the `tol` stopping criterion across all test points with the greedy maximum,
  single-step node promotion, and a multi-node ($n = 2 \to 3$) complex rational recovery witness.

## Source correspondence

In `paper.tex` (`arXiv:2512.06140v1`):
- Subsection 2.2 (`\label{sec:thiele}`, lines 89–108): rational type parity analysis for odd and
  even node counts $n$, incremental node addition, and Salazar's greedy worst-residual test-point
  selection.
- Subsection 3.3, Table 1 (`\label{tab:ratfun_methods}`, lines 168–184), Table 2
  (`\label{tab:ratinterp_methods}`, lines 188–197), and Subsubsection 3.3.2 (`Thiele`, lines
  205–208): `Thiele` interpolant interface (`nodes`, `values`, `weights`, `degrees`, `poles`,
  `roots`, evaluation).
- Subsection 3.4 (`\label{sec:approximation}`, lines 218–226): `approximate(y, z)`, `approximate(f,
  z)`, incremental `add_nodes!` updates, the `tol` error-tolerance stopping criterion, and the
  `allowed` pole-free domain guarantee.

## Formalization notes

- In `arXiv:2512.06140v1`, Subsection 2.2 (`paper.tex` line 105) states that an $n$-node Thiele
  continued fraction is generically a rational function of type $(m, m)$ if $n = 2m - 1$ or type
  $(m + 1, m)$ if $n = 2m$. Under the indexing convention of Equation (5), $n = 1$ ($m = 1$) gives
  the constant $r(z) = d_1$ of type $(0, 0)$ and $n = 2$ ($m = 1$) gives $r(z) = d_1 + (z - z_1) /
  d_2$ of type $(1, 0)$, so both degree pairs in the printed formula are shifted upward by $(1, 1)$.
  The sharp generic type is $(m - 1, m - 1)$ for $n = 2m - 1$ ($m \ge 1$) and $(m, m - 1)$ for
  $n = 2m$ ($m \ge 1$), proved in `degree_num_thieleRatFunc_odd_paper_eq` and
  `degree_num_thieleRatFunc_even_eq` and witnessed on `ℂ` by `thiele_odd_type_counterexample`
  ($m = 2, n = 3$, type $(1, 1)$) and `thiele_even_type_counterexample` ($m = 2, n = 4$, type
  $(2, 1)$).
-/

public section
noncomputable section
open Polynomial

namespace Papers.arxiv_2512_06140

/-! ### 1. Sharp Rational Type Classification and Source Discrepancy Counterexamples -/

private lemma degree_C_mul_le_of_commRing {R : Type*} [CommRing R] (a : R) (p : R[X]) :
    (C a * p).degree ≤ p.degree :=
  le_trans (Polynomial.degree_mul_le _ _)
    (le_trans (add_le_add Polynomial.degree_C_le le_rfl) (zero_add p.degree).le)

private lemma degree_X_sub_C_le_one {R : Type*} [CommRing R] (a : R) :
    (X - C a).degree ≤ (1 : WithBot ℕ) :=
  le_trans (Polynomial.degree_sub_le _ _) (max_le Polynomial.degree_X_le
    (le_trans Polynomial.degree_C_le (WithBot.coe_le_coe.mpr (Nat.zero_le 1))))

private lemma monic_and_degree_eq_of_degree_le_of_coeff_eq_one {R : Type*} [CommRing R]
    [Nontrivial R] {p : R[X]} {m : ℕ}
    (hle : p.degree ≤ (m : WithBot ℕ)) (hc : p.coeff m = 1) :
    p.Monic ∧ p.degree = (m : WithBot ℕ) := by
  have hc_ne : p.coeff m ≠ 0 := hc ▸ one_ne_zero
  have hdeg : p.degree = (m : WithBot ℕ) := le_antisymm hle (Polynomial.le_degree_of_ne_zero hc_ne)
  have hnat : p.natDegree = m := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hnat, hc], hdeg⟩

private lemma degree_eq_iff_coeff_ne_zero_of_degree_le {R : Type*} [CommRing R]
    {p : R[X]} {m : ℕ} (hle : p.degree ≤ (m : WithBot ℕ)) :
    p.degree = (m : WithBot ℕ) ↔ p.coeff m ≠ 0 := by
  constructor
  · intro hdeg hc
    have hp : p ≠ 0 := Polynomial.ne_zero_of_degree_gt (n := ⊥) (by
      rw [hdeg]; exact WithBot.bot_lt_coe m)
    have hnat : p.natDegree = m := Polynomial.natDegree_eq_of_degree_eq_some hdeg
    exact Polynomial.leadingCoeff_ne_zero.mpr hp (by rw [Polynomial.leadingCoeff, hnat, hc])
  · exact fun hc => le_antisymm hle (Polynomial.le_degree_of_ne_zero hc)

private lemma thieleNumPoly_cast {R : Type*} [CommRing R] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (z d : Fin n₂ → R) : thieleNumPoly (z ∘ Fin.cast h) (d ∘ Fin.cast h) = thieleNumPoly z d := by
  cases h; rfl

private lemma thieleDenPoly_cast {R : Type*} [CommRing R] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (z d : Fin n₂ → R) : thieleDenPoly (z ∘ Fin.cast h) (d ∘ Fin.cast h) = thieleDenPoly z d := by
  cases h; rfl

private lemma thieleRatFunc_cast {K : Type*} [Field K] {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (z d : Fin n₂ → K) : thieleRatFunc (z ∘ Fin.cast h) (d ∘ Fin.cast h) = thieleRatFunc z d := by
  cases h; rfl

private theorem thiele_continuant_parity_aux {R : Type*} [CommRing R] :
    ∀ m : ℕ,
      (∀ z d : Fin (2 * m + 1) → R,
        (thieleDenPoly z d).degree ≤ (m : WithBot ℕ) ∧ (thieleDenPoly z d).coeff m = 1 ∧
          (thieleNumPoly z d).degree ≤ (m : WithBot ℕ) ∧
          (thieleNumPoly z d).coeff m = ∑ i : Fin (m + 1), d ⟨2 * i.1, by omega⟩) ∧
      (∀ z d : Fin (2 * m + 2) → R,
        (thieleNumPoly z d).degree ≤ ((m + 1 : ℕ) : WithBot ℕ) ∧
          (thieleNumPoly z d).coeff (m + 1) = 1 ∧ (thieleDenPoly z d).degree ≤ (m : WithBot ℕ) ∧
          (thieleDenPoly z d).coeff m = ∑ i : Fin (m + 1), d ⟨2 * i.1 + 1, by omega⟩)
  | 0 => by
      refine ⟨fun z d => by simp [Polynomial.degree_C_le], fun z d => ?_⟩
      rw [thieleNumPoly_succ_succ, thieleDenPoly_succ_succ, thieleNumPoly_one, thieleDenPoly_one]
      refine ⟨le_trans (Polynomial.degree_add_le _ _) (max_le ?_ ?_), by simp,
        Polynomial.degree_C_le, by simp⟩
      · rw [← C_mul]; exact le_trans Polynomial.degree_C_le (WithBot.coe_le_coe.mpr (Nat.zero_le 1))
      · rw [mul_one]; exact degree_X_sub_C_le_one (z 0)
  | m + 1 => by
      obtain ⟨_, ih_even⟩ := thiele_continuant_parity_aux (R := R) m
      have h_odd : ∀ z d : Fin (2 * (m + 1) + 1) → R,
          (thieleDenPoly z d).degree ≤ ((m + 1 : ℕ) : WithBot ℕ) ∧
            (thieleDenPoly z d).coeff (m + 1) = 1 ∧
            (thieleNumPoly z d).degree ≤ ((m + 1 : ℕ) : WithBot ℕ) ∧
            (thieleNumPoly z d).coeff (m + 1) = ∑ i : Fin (m + 2), d ⟨2 * i.1, by omega⟩ := by
        intro z d
        obtain ⟨hP_deg, hP_c, hQ_deg, hQ_c⟩ := ih_even (z ∘ Fin.succ) (d ∘ Fin.succ)
        refine ⟨by rw [thieleDenPoly_succ_succ]; exact hP_deg,
          by rw [thieleDenPoly_succ_succ]; exact hP_c, ?_, ?_⟩
        · rw [thieleNumPoly_succ_succ]
          refine le_trans (Polynomial.degree_add_le _ _) (max_le
            (le_trans (degree_C_mul_le_of_commRing _ _) hP_deg) ?_)
          exact le_trans (Polynomial.degree_mul_le _ _)
            (le_trans (add_le_add (degree_X_sub_C_le_one (z 0)) hQ_deg) (by norm_cast; omega))
        · have hQ_zero : (thieleDenPoly (z ∘ Fin.succ) (d ∘ Fin.succ)).coeff (m + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_le_of_lt hQ_deg (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)))
          have hsum_tail : (∑ i : Fin (m + 1), (d ∘ Fin.succ) ⟨2 * i.1 + 1, by omega⟩) =
              ∑ i : Fin (m + 1), d ⟨2 * i.succ.1, by omega⟩ :=
            Finset.sum_congr rfl fun i _ => congrArg d (Fin.ext (by simp [Nat.mul_add]))
          rw [thieleNumPoly_succ_succ, coeff_add, coeff_C_mul, sub_mul, coeff_sub, coeff_X_mul,
            coeff_C_mul, hP_c, hQ_zero, hQ_c, mul_one, mul_zero, sub_zero, hsum_tail]
          exact (Fin.sum_univ_succ (fun i : Fin (m + 2) => d ⟨2 * i.1, by omega⟩)).symm
      refine ⟨h_odd, fun z d => ?_⟩
      obtain ⟨hQ_deg, hQ_c, hP_deg, hP_c⟩ := h_odd (z ∘ Fin.succ) (d ∘ Fin.succ)
      refine ⟨?_, ?_, by rw [thieleDenPoly_succ_succ]; exact hP_deg,
        by rw [thieleDenPoly_succ_succ, hP_c]; rfl⟩
      · rw [thieleNumPoly_succ_succ]
        refine le_trans (Polynomial.degree_add_le _ _) (max_le
          (le_trans (degree_C_mul_le_of_commRing _ _)
            (le_trans hP_deg (WithBot.coe_le_coe.mpr (Nat.le_succ _)))) ?_)
        exact le_trans (Polynomial.degree_mul_le _ _)
          (le_trans (add_le_add (degree_X_sub_C_le_one (z 0)) hQ_deg) (by norm_cast; omega))
      · have hP_zero : (thieleNumPoly (z ∘ Fin.succ) (d ∘ Fin.succ)).coeff (m + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_le_of_lt hP_deg (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self (m + 1))))
        have hQ_zero : (thieleDenPoly (z ∘ Fin.succ) (d ∘ Fin.succ)).coeff (m + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_le_of_lt hQ_deg (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self (m + 1))))
        rw [thieleNumPoly_succ_succ, coeff_add, coeff_C_mul, sub_mul, coeff_sub, coeff_X_mul,
          coeff_C_mul, hP_zero, hQ_zero, hQ_c]; ring

/-- For an odd number of nodes `2 * m + 1`, `thieleDenPoly z d` is unconditionally monic. -/
theorem monic_thieleDenPoly_odd {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ}
    (z d : Fin (2 * m + 1) → R) : (thieleDenPoly z d).Monic :=
  (monic_and_degree_eq_of_degree_le_of_coeff_eq_one ((thiele_continuant_parity_aux m).1 z d).1
    ((thiele_continuant_parity_aux m).1 z d).2.1).1

/-- For an odd number of nodes `2 * m + 1`, `thieleDenPoly z d` has exact degree `m`. -/
theorem degree_thieleDenPoly_odd {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ}
    (z d : Fin (2 * m + 1) → R) : (thieleDenPoly z d).degree = (m : WithBot ℕ) :=
  (monic_and_degree_eq_of_degree_le_of_coeff_eq_one ((thiele_continuant_parity_aux m).1 z d).1
    ((thiele_continuant_parity_aux m).1 z d).2.1).2

/-- For an odd number of nodes `2 * m + 1`, `thieleNumPoly z d` has degree at most `m`. -/
theorem degree_thieleNumPoly_odd_le {R : Type*} [CommRing R] {m : ℕ}
    (z d : Fin (2 * m + 1) → R) : (thieleNumPoly z d).degree ≤ (m : WithBot ℕ) :=
  ((thiele_continuant_parity_aux (R := R) m).1 z d).2.2.1

/-- For an odd number of nodes `2 * m + 1`, the `m`-th coefficient of `thieleNumPoly z d` is
`∑ i : Fin (m + 1), d (2 * i)`. -/
theorem coeff_thieleNumPoly_odd {R : Type*} [CommRing R] {m : ℕ}
    (z d : Fin (2 * m + 1) → R) :
    (thieleNumPoly z d).coeff m = ∑ i : Fin (m + 1), d ⟨2 * i.1, by omega⟩ :=
  ((thiele_continuant_parity_aux (R := R) m).1 z d).2.2.2

/-- Exact degree criterion for `thieleNumPoly` on `2 * m + 1` nodes. -/
theorem degree_thieleNumPoly_odd_eq_iff {R : Type*} [CommRing R] {m : ℕ}
    (z d : Fin (2 * m + 1) → R) :
    (thieleNumPoly z d).degree = (m : WithBot ℕ) ↔
      (∑ i : Fin (m + 1), d ⟨2 * i.1, by omega⟩) ≠ 0 := by
  rw [degree_eq_iff_coeff_ne_zero_of_degree_le (degree_thieleNumPoly_odd_le z d),
    coeff_thieleNumPoly_odd]

private lemma thiele_continuant_even_aux {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (z d : Fin (2 * m) → R) :
    (thieleNumPoly z d).degree ≤ (m : WithBot ℕ) ∧
      (thieleNumPoly z d).coeff m = 1 ∧
      (thieleDenPoly z d).degree ≤ ((m - 1 : ℕ) : WithBot ℕ) ∧
      (thieleDenPoly z d).coeff (m - 1) = ∑ i : Fin m, d ⟨2 * i.1 + 1, by omega⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hlen : 2 * k + 2 = 2 * (k + 1) := by omega
  obtain ⟨hP_deg, hP_c, hQ_deg, hQ_c⟩ := (thiele_continuant_parity_aux (R := R) k).2
    (z ∘ Fin.cast hlen) (d ∘ Fin.cast hlen)
  rw [thieleNumPoly_cast hlen z d] at hP_deg hP_c
  rw [thieleDenPoly_cast hlen z d] at hQ_deg hQ_c
  exact ⟨hP_deg, hP_c, hQ_deg, hQ_c⟩

/-- For an even positive number of nodes `2 * m` (`1 ≤ m`), `thieleNumPoly z d` is monic. -/
theorem monic_thieleNumPoly_even {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm : 1 ≤ m)
    (z d : Fin (2 * m) → R) : (thieleNumPoly z d).Monic :=
  (monic_and_degree_eq_of_degree_le_of_coeff_eq_one (thiele_continuant_even_aux hm z d).1
    (thiele_continuant_even_aux hm z d).2.1).1

/-- For an even positive number of nodes `2 * m` (`1 ≤ m`), `thieleNumPoly z d` has exact degree
`m` unconditionally. -/
theorem degree_thieleNumPoly_even {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm : 1 ≤ m)
    (z d : Fin (2 * m) → R) : (thieleNumPoly z d).degree = (m : WithBot ℕ) :=
  (monic_and_degree_eq_of_degree_le_of_coeff_eq_one (thiele_continuant_even_aux hm z d).1
    (thiele_continuant_even_aux hm z d).2.1).2

/-- For an even positive number of nodes `2 * m` (`1 ≤ m`), `thieleDenPoly z d` has degree at most
`m - 1`. -/
theorem degree_thieleDenPoly_even_le {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (z d : Fin (2 * m) → R) : (thieleDenPoly z d).degree ≤ ((m - 1 : ℕ) : WithBot ℕ) :=
  (thiele_continuant_even_aux hm z d).2.2.1

/-- For an even positive number of nodes `2 * m` (`1 ≤ m`), the `(m - 1)`-st coefficient of
`thieleDenPoly z d` is `∑ i : Fin m, d (2 * i + 1)`. -/
theorem coeff_thieleDenPoly_even {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (z d : Fin (2 * m) → R) :
    (thieleDenPoly z d).coeff (m - 1) = ∑ i : Fin m, d ⟨2 * i.1 + 1, by omega⟩ :=
  (thiele_continuant_even_aux hm z d).2.2.2

/-- Exact degree criterion for `thieleDenPoly` on `2 * m` (`1 ≤ m`) nodes. -/
theorem degree_thieleDenPoly_even_eq_iff {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (z d : Fin (2 * m) → R) :
    (thieleDenPoly z d).degree = ((m - 1 : ℕ) : WithBot ℕ) ↔
      (∑ i : Fin m, d ⟨2 * i.1 + 1, by omega⟩) ≠ 0 := by
  rw [degree_eq_iff_coeff_ne_zero_of_degree_le (degree_thieleDenPoly_even_le hm z d),
    coeff_thieleDenPoly_even hm]

/-- On an odd number of nodes `2 * m + 1` over a nontrivial commutative ring, `thieleDenPoly z d`
is unconditionally nonzero. -/
theorem thieleDenPoly_odd_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ}
    (z d : Fin (2 * m + 1) → R) : thieleDenPoly z d ≠ 0 :=
  (monic_thieleDenPoly_odd z d).ne_zero

private lemma degree_num_div_le {K : Type*} [Field K] (p : K[X]) {q : K[X]} (hq : q ≠ 0) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).num.degree ≤ p.degree := by
  by_cases hp : p = 0
  · simp [hp]
  · exact Polynomial.degree_le_of_dvd (RatFunc.num_div_dvd p hq) hp

private lemma degree_denom_div_le {K : Type*} [Field K] (p : K[X]) {q : K[X]} (hq : q ≠ 0) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).denom.degree ≤ q.degree :=
  Polynomial.degree_le_of_dvd (RatFunc.denom_div_dvd p q) hq

private lemma dvd_of_div_isCoprime {K : Type*} [Field K]
    {p q : K[X]} (hq : q ≠ 0) (hcop : IsCoprime p q) :
    let r := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
    (r.num ∣ p ∧ p ∣ r.num) ∧ (r.denom ∣ q ∧ q ∣ r.denom) := by
  intro r
  have hmul : r.num * q = p * r.denom := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  refine ⟨⟨RatFunc.num_div_dvd p hq, hcop.dvd_of_dvd_mul_right ⟨r.denom, hmul⟩⟩,
    ⟨RatFunc.denom_div_dvd p q,
      hcop.symm.dvd_of_dvd_mul_left ⟨r.num, by rw [mul_comm q, ← hmul, mul_comm]⟩⟩⟩

private lemma degree_num_denom_div_eq_of_isCoprime {K : Type*} [Field K]
    {p q : K[X]} (hq : q ≠ 0) (hcop : IsCoprime p q) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).num.degree = p.degree ∧
      (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).denom.degree = q.degree := by
  obtain ⟨⟨_, hp_dvd⟩, ⟨_, hq_dvd⟩⟩ := dvd_of_div_isCoprime hq hcop
  let r := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
  refine ⟨?_, le_antisymm (degree_denom_div_le p hq)
    (Polynomial.degree_le_of_dvd hq_dvd r.denom_ne_zero)⟩
  by_cases hp : p = 0
  · simp [hp]
  · have hr_ne : r ≠ 0 :=
      div_ne_zero (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq)
    exact le_antisymm (degree_num_div_le p hq)
      (Polynomial.degree_le_of_dvd hp_dvd (RatFunc.num_ne_zero hr_ne))

private theorem thieleRatFunc_exists_poly_bounds {K : Type*} [Field K] :
    ∀ m : ℕ,
      (∀ z d : Fin (2 * m + 1) → K,
        ∃ p q : K[X], q ≠ 0 ∧ p.degree ≤ (m : WithBot ℕ) ∧ q.degree ≤ (m : WithBot ℕ) ∧
          thieleRatFunc z d = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ∧
      (∀ z d : Fin (2 * m + 2) → K,
        ∃ p q : K[X], q ≠ 0 ∧ p.degree ≤ ((m + 1 : ℕ) : WithBot ℕ) ∧ q.degree ≤ (m : WithBot ℕ) ∧
          thieleRatFunc z d = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)
  | 0 => by
      refine ⟨fun z d => ⟨C (d 0), 1, one_ne_zero, Polynomial.degree_C_le, by simp,
        by simp [← RatFunc.algebraMap_C]⟩, fun z d => ?_⟩
      by_cases hd1 : d 1 = 0
      · refine ⟨C (d 0), 1, one_ne_zero,
          le_trans Polynomial.degree_C_le (WithBot.coe_le_coe.mpr (Nat.zero_le 1)), by simp, ?_⟩
        have hd1' : (d ∘ Fin.succ) 0 = 0 := hd1
        rw [thieleRatFunc_succ_succ, thieleRatFunc_one, hd1', map_zero, div_zero, add_zero,
          ← RatFunc.algebraMap_C, map_one, div_one]
      · refine ⟨C (d 0) * C (d 1) + (X - C (z 0)), C (d 1), Polynomial.C_ne_zero.mpr hd1,
          ?_, Polynomial.degree_C_le, ?_⟩
        · refine le_trans (Polynomial.degree_add_le _ _) (max_le ?_ (degree_X_sub_C_le_one (z 0)))
          rw [← C_mul]
          exact le_trans Polynomial.degree_C_le (WithBot.coe_le_coe.mpr (Nat.zero_le 1))
        · have htails : HasNonzeroThieleTails z d := by
            rw [hasNonzeroThieleTails_succ_succ, hasNonzeroThieleTails_one]
            exact ⟨by simpa [thieleDenPoly_succ_succ] using hd1, trivial⟩
          rw [thieleRatFunc_eq_algebraMap_div z d htails]
          simp [thieleNumPoly_succ_succ, thieleDenPoly_succ_succ]
  | m + 1 => by
      obtain ⟨_, ih_even⟩ := thieleRatFunc_exists_poly_bounds (K := K) m
      have h0le1 : (0 : WithBot ℕ) ≤ ((m + 1 : ℕ) : WithBot ℕ) :=
        WithBot.coe_le_coe.mpr (Nat.zero_le (m + 1))
      have h0le2 : (0 : WithBot ℕ) ≤ ((m + 2 : ℕ) : WithBot ℕ) :=
        WithBot.coe_le_coe.mpr (Nat.zero_le (m + 2))
      have h_odd : ∀ z d : Fin (2 * (m + 1) + 1) → K,
          ∃ p q : K[X], q ≠ 0 ∧ p.degree ≤ ((m + 1 : ℕ) : WithBot ℕ) ∧
            q.degree ≤ ((m + 1 : ℕ) : WithBot ℕ) ∧
            thieleRatFunc z d = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q := by
        intro z d
        obtain ⟨p, q, hq, hp_deg, hq_deg, heq⟩ := ih_even (z ∘ Fin.succ) (d ∘ Fin.succ)
        by_cases hp : p = 0
        · refine ⟨C (d 0), 1, one_ne_zero, le_trans Polynomial.degree_C_le h0le1,
            Polynomial.degree_one.le.trans h0le1, ?_⟩
          rw [thieleRatFunc_succ_succ, heq, hp, map_zero, zero_div, div_zero, add_zero,
            ← RatFunc.algebraMap_C, map_one, div_one]
        · refine ⟨C (d 0) * p + (X - C (z 0)) * q, p, hp, ?_, hp_deg, ?_⟩
          · refine le_trans (Polynomial.degree_add_le _ _) (max_le
              (le_trans (degree_C_mul_le_of_commRing _ _) hp_deg) ?_)
            exact le_trans (Polynomial.degree_mul_le _ _)
              (le_trans (add_le_add (degree_X_sub_C_le_one (z 0)) hq_deg) (by norm_cast; omega))
          · have hp' : algebraMap K[X] (RatFunc K) p ≠ 0 := RatFunc.algebraMap_ne_zero hp
            rw [thieleRatFunc_succ_succ, heq, ← RatFunc.algebraMap_C (d 0),
              ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C (z 0), ← map_sub,
              div_div_eq_mul_div, add_div' _ _ _ hp', map_add, map_mul, map_mul,
              mul_comm (algebraMap K[X] (RatFunc K) (C (d 0)))]
      refine ⟨h_odd, fun z d => ?_⟩
      obtain ⟨p, q, hq, hp_deg, hq_deg, heq⟩ := h_odd (z ∘ Fin.succ) (d ∘ Fin.succ)
      by_cases hp : p = 0
      · refine ⟨C (d 0), 1, one_ne_zero, le_trans Polynomial.degree_C_le h0le2,
          Polynomial.degree_one.le.trans h0le1, ?_⟩
        rw [thieleRatFunc_succ_succ, heq, hp, map_zero, zero_div, div_zero, add_zero,
          ← RatFunc.algebraMap_C, map_one, div_one]
      · refine ⟨C (d 0) * p + (X - C (z 0)) * q, p, hp, ?_, hp_deg, ?_⟩
        · refine le_trans (Polynomial.degree_add_le _ _) (max_le
            (le_trans (degree_C_mul_le_of_commRing _ _)
              (le_trans hp_deg (WithBot.coe_le_coe.mpr (Nat.le_succ _)))) ?_)
          exact le_trans (Polynomial.degree_mul_le _ _)
            (le_trans (add_le_add (degree_X_sub_C_le_one (z 0)) hq_deg) (by norm_cast; omega))
        · have hp' : algebraMap K[X] (RatFunc K) p ≠ 0 := RatFunc.algebraMap_ne_zero hp
          rw [thieleRatFunc_succ_succ, heq, ← RatFunc.algebraMap_C (d 0),
            ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C (z 0), ← map_sub,
            div_div_eq_mul_div, add_div' _ _ _ hp', map_add, map_mul, map_mul,
            mul_comm (algebraMap K[X] (RatFunc K) (C (d 0)))]

/-- Restated in the odd-node parameter `m ≥ 1` (`n = 2 * m - 1`): `thieleDenPoly z d` is monic of
exact degree `m - 1`, and `thieleNumPoly z d` has degree at most `m - 1` (equal iff the
even-indexed weight sum is nonzero). -/
theorem degree_thielePoly_odd_paper {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm : 1 ≤ m)
    (z d : Fin (2 * m - 1) → R) :
    (thieleDenPoly z d).Monic ∧
      (thieleDenPoly z d).degree = ((m - 1 : ℕ) : WithBot ℕ) ∧
      (thieleNumPoly z d).degree ≤ ((m - 1 : ℕ) : WithBot ℕ) ∧
      ((thieleNumPoly z d).degree = ((m - 1 : ℕ) : WithBot ℕ) ↔
        (∑ i : Fin m, d ⟨2 * i.1, by omega⟩) ≠ 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hlen : 2 * k + 1 = 2 * (k + 1) - 1 := by omega
  let z' : Fin (2 * k + 1) → R := z ∘ Fin.cast hlen
  let d' : Fin (2 * k + 1) → R := d ∘ Fin.cast hlen
  have hP : thieleNumPoly z' d' = thieleNumPoly z d := thieleNumPoly_cast hlen z d
  have hQ : thieleDenPoly z' d' = thieleDenPoly z d := thieleDenPoly_cast hlen z d
  refine ⟨hQ ▸ monic_thieleDenPoly_odd z' d', by simpa [hQ] using degree_thieleDenPoly_odd z' d',
    by simpa [hP] using degree_thieleNumPoly_odd_le z' d', ?_⟩
  have hiff := degree_thieleNumPoly_odd_eq_iff z' d'
  rw [hP] at hiff; exact hiff

/-- Unconditional rational type bound `(m - 1, m - 1)` in `RatFunc K` for `n = 2 * m - 1`
(`1 ≤ m`). -/
theorem degree_thieleRatFunc_odd_paper_le {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (z d : Fin (2 * m - 1) → K) :
    (thieleRatFunc z d).num.degree ≤ ((m - 1 : ℕ) : WithBot ℕ) ∧
      (thieleRatFunc z d).denom.degree ≤ ((m - 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hlen : 2 * k + 1 = 2 * (k + 1) - 1 := by omega
  obtain ⟨p, q, hq, hp_deg, hq_deg, heq⟩ :=
    (thieleRatFunc_exists_poly_bounds k).1 (z ∘ Fin.cast hlen) (d ∘ Fin.cast hlen)
  rw [thieleRatFunc_cast hlen z d] at heq
  rw [heq]
  exact ⟨le_trans (degree_num_div_le p hq) hp_deg, le_trans (degree_denom_div_le p hq) hq_deg⟩

/-- Exact generic rational type `(m - 1, m - 1)` in `RatFunc K` for `n = 2 * m - 1` (`1 ≤ m`) under
coprimality and nonzero even-indexed weight sum. -/
theorem degree_num_thieleRatFunc_odd_paper_eq {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (z d : Fin (2 * m - 1) → K)
    (hcop : IsCoprime (thieleNumPoly z d) (thieleDenPoly z d))
    (hsum : (∑ i : Fin m, d ⟨2 * i.1, by omega⟩) ≠ 0) :
    (thieleRatFunc z d).num.degree = ((m - 1 : ℕ) : WithBot ℕ) ∧
      (thieleRatFunc z d).denom.degree = ((m - 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨hQ_monic, hQ_deg, _, hP_iff⟩ := degree_thielePoly_odd_paper hm z d
  rw [thieleRatFunc_eq_algebraMap_div_of_isCoprime z d hcop]
  obtain ⟨hnum, hden⟩ := degree_num_denom_div_eq_of_isCoprime hQ_monic.ne_zero hcop
  exact ⟨hnum.trans (hP_iff.mpr hsum), hden.trans hQ_deg⟩

/-- Unconditional rational type bound `(m, m - 1)` in `RatFunc K` for `n = 2 * m` (`1 ≤ m`). -/
theorem degree_thieleRatFunc_even_le {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (z d : Fin (2 * m) → K) :
    (thieleRatFunc z d).num.degree ≤ (m : WithBot ℕ) ∧
      (thieleRatFunc z d).denom.degree ≤ ((m - 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hlen : 2 * k + 2 = 2 * (k + 1) := by omega
  obtain ⟨p, q, hq, hp_deg, hq_deg, heq⟩ :=
    (thieleRatFunc_exists_poly_bounds k).2 (z ∘ Fin.cast hlen) (d ∘ Fin.cast hlen)
  rw [thieleRatFunc_cast hlen z d] at heq
  rw [heq]
  exact ⟨le_trans (degree_num_div_le p hq) hp_deg, le_trans (degree_denom_div_le p hq) hq_deg⟩

/-- Exact generic rational type `(m, m - 1)` in `RatFunc K` for `n = 2 * m` (`1 ≤ m`) under
coprimality and nonzero odd-indexed weight sum. -/
theorem degree_num_thieleRatFunc_even_eq {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (z d : Fin (2 * m) → K)
    (hcop : IsCoprime (thieleNumPoly z d) (thieleDenPoly z d))
    (hsum : (∑ i : Fin m, d ⟨2 * i.1 + 1, by omega⟩) ≠ 0) :
    (thieleRatFunc z d).num.degree = (m : WithBot ℕ) ∧
      (thieleRatFunc z d).denom.degree = ((m - 1 : ℕ) : WithBot ℕ) := by
  have hQ_deg : (thieleDenPoly z d).degree = ((m - 1 : ℕ) : WithBot ℕ) :=
    (degree_thieleDenPoly_even_eq_iff hm z d).mpr hsum
  have hQ_ne : thieleDenPoly z d ≠ 0 := Polynomial.ne_zero_of_degree_gt (n := ⊥) (by
    rw [hQ_deg]; exact WithBot.bot_lt_coe _)
  rw [thieleRatFunc_eq_algebraMap_div_of_isCoprime z d hcop]
  obtain ⟨hnum, hden⟩ := degree_num_denom_div_eq_of_isCoprime hQ_ne hcop
  exact ⟨hnum.trans (degree_thieleNumPoly_even hm z d), hden.trans hQ_deg⟩

/-- Concrete odd-node counterexample (`m = 2`, `n = 2 * m - 1 = 3`) on `ℂ` with distinct nodes
`z = ![0, 1, 2]` and values `![1, 2, 4]`: all inverse differences are non-degenerate, `thieleEval`
and `P / Q` interpolate all three nodes with coprime `(P, Q)`, and `thieleRatFunc` has exact type
`(1, 1)` rather than `(2, 2)`. -/
theorem thiele_odd_type_counterexample :
    let z : Fin 3 → ℂ := ![0, 1, 2]
    let f : ℂ → ℂ := fun w => (w ^ 2 + w + 2) / 2
    let d := thieleWeights f z
    Function.Injective z ∧ (f (z 0) = 1 ∧ f (z 1) = 2 ∧ f (z 2) = 4) ∧
      (∀ j : Fin 3, IsNonDegenerateThieleStep f z j) ∧ d = ![1, 1, -3] ∧
      (∀ j : Fin 3, thieleEval z d (z j) = f (z j) ∧
        (thieleNumPoly z d).eval (z j) / (thieleDenPoly z d).eval (z j) = f (z j)) ∧
      IsCoprime (thieleNumPoly z d) (thieleDenPoly z d) ∧
      (thieleRatFunc z d).num.degree = (1 : WithBot ℕ) ∧
      (thieleRatFunc z d).denom.degree = (1 : WithBot ℕ) ∧
      (thieleRatFunc z d).num.degree ≠ (2 : WithBot ℕ) ∧
      (thieleRatFunc z d).denom.degree ≠ (2 : WithBot ℕ) := by
  intro z f d
  have hz : Function.Injective z := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢
  have hf : f (z 0) = 1 ∧ f (z 1) = 2 ∧ f (z 2) = 4 := by simp [z, f]; norm_num
  have hd_eq : d = ![1, 1, -3] := by
    change thieleWeights f z = ![1, 1, -3]
    rw [thieleWeights_three_eq]; ext i; fin_cases i <;> simp [z, f] <;> norm_num
  have hnd : ∀ j : Fin 3, IsNonDegenerateThieleStep f z j :=
    isNonDegenerateThieleStep_three_iff f z (by simp [z, f]; norm_num) (by simp [z, f]; norm_num)
      (by simp [z, f]; norm_num)
  have hQ : thieleDenPoly z d = X - C (4 : ℂ) := by
    rw [hd_eq, thieleDenPoly_succ_succ, thieleNumPoly_succ_succ, thieleNumPoly_one,
      thieleDenPoly_one]
    simp only [z, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, map_one,
      one_mul, mul_one]
    have h4 : C (-3 : ℂ) - 1 = -C (4 : ℂ) := by rw [← C_1, ← C_sub, ← C_neg]; norm_num
    linear_combination h4
  have hP : thieleNumPoly z d = C (-2 : ℂ) * X + C (-4 : ℂ) := by
    rw [hd_eq, thieleNumPoly_succ_succ, ← thieleDenPoly_succ_succ, ← hd_eq, hQ, hd_eq,
      thieleDenPoly_succ_succ, thieleNumPoly_one]
    simp only [z, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, map_zero,
      sub_zero, map_one, one_mul]
    have hlin : (1 : ℂ[X]) + C (-3 : ℂ) = C (-2 : ℂ) := by rw [← C_1, ← C_add]; norm_num
    linear_combination hlin * X + (map_neg C (4 : ℂ)).symm
  have hcop : IsCoprime (thieleNumPoly z d) (thieleDenPoly z d) := by
    rw [hP, hQ]; refine ⟨C (-1 / 12 : ℂ), C (-1 / 6 : ℂ), ?_⟩
    have hconst : C (-1 / 12 : ℂ) * C (-4 : ℂ) - C (-1 / 6 : ℂ) * C (4 : ℂ) = 1 := by
      rw [← C_mul, ← C_mul, ← C_sub]; norm_num
    have hlin : C (-1 / 12 : ℂ) * C (-2 : ℂ) + C (-1 / 6 : ℂ) = 0 := by
      rw [← C_mul, ← C_add]; norm_num
    linear_combination X * hlin + hconst
  have hsum : (∑ i : Fin 2, d ⟨2 * i.1, by omega⟩) ≠ 0 := by
    rw [Fin.sum_univ_two, hd_eq]; norm_num
  obtain ⟨hdeg_num, hdeg_den⟩ :=
    degree_num_thieleRatFunc_odd_paper_eq (m := 2) (by decide) z d hcop hsum
  have hinterp : ∀ j : Fin 3, thieleEval z d (z j) = f (z j) ∧
      (thieleNumPoly z d).eval (z j) / (thieleDenPoly z d).eval (z j) = f (z j) := fun j => by
    have hden : HasNonvanishingPartialDenoms z d (z j) := by
      rw [hasNonvanishingPartialDenoms_succ_succ, hasNonvanishingPartialDenoms_succ_succ,
        hasNonvanishingPartialDenoms_one]
      refine ⟨by rw [hQ]; fin_cases j <;> simp [z] <;> norm_num, ?_, trivial⟩
      rw [hd_eq]; simp [thieleDenPoly_succ_succ]
    exact ⟨thieleEval_node f z j hnd hden,
      eval_thiele_div_node f z j hnd hden.eval_thieleDenPoly_ne_zero⟩
  exact ⟨hz, hf, hnd, hd_eq, hinterp, hcop, hdeg_num, hdeg_den,
    by rw [hdeg_num]; decide, by rw [hdeg_den]; decide⟩

/-- Concrete even-node counterexample (`m = 2`, `n = 2 * m = 4`) on `ℂ` with distinct nodes
`z = ![0, 1, 2, 3]` and values `![1, 2, 4, 8]`: all inverse differences are non-degenerate
(`d = ![1, 1, -3, -2]`), `thieleEval` and `P / Q` (`P = X^2 + 3X + 6`, `Q = -X + 6`) interpolate
all four nodes with coprime `(P, Q)`, and `thieleRatFunc` has exact type `(2, 1)` rather than
`(3, 2)`. -/
theorem thiele_even_type_counterexample :
    let z : Fin 4 → ℂ := ![0, 1, 2, 3]
    let f : ℂ → ℂ := fun w => (w ^ 3 + 5 * w + 6) / 6
    let d := thieleWeights f z
    Function.Injective z ∧ (f (z 0) = 1 ∧ f (z 1) = 2 ∧ f (z 2) = 4 ∧ f (z 3) = 8) ∧
      (∀ j : Fin 4, IsNonDegenerateThieleStep f z j) ∧ d = ![1, 1, -3, -2] ∧
      thieleNumPoly z d = X ^ 2 + C (3 : ℂ) * X + C (6 : ℂ) ∧
      thieleDenPoly z d = C (-1 : ℂ) * X + C (6 : ℂ) ∧
      (∀ j : Fin 4, thieleEval z d (z j) = f (z j) ∧
        (thieleNumPoly z d).eval (z j) / (thieleDenPoly z d).eval (z j) = f (z j)) ∧
      IsCoprime (thieleNumPoly z d) (thieleDenPoly z d) ∧
      (thieleRatFunc z d).num.degree = (2 : WithBot ℕ) ∧
      (thieleRatFunc z d).denom.degree = (1 : WithBot ℕ) ∧
      (thieleRatFunc z d).num.degree ≠ (3 : WithBot ℕ) ∧
      (thieleRatFunc z d).denom.degree ≠ (2 : WithBot ℕ) := by
  intro z f d
  have hz : Function.Injective z := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢
  have hf : f (z 0) = 1 ∧ f (z 1) = 2 ∧ f (z 2) = 4 ∧ f (z 3) = 8 := by simp [z, f]; norm_num
  have hz_snoc : z = Fin.snoc (![0, 1, 2] : Fin 3 → ℂ) 3 := by ext i; fin_cases i <;> rfl
  have hd3 : thieleWeights f (![0, 1, 2] : Fin 3 → ℂ) = ![1, 1, -3] := by
    rw [thieleWeights_three_eq]; ext i; fin_cases i <;> simp [f] <;> norm_num
  have hd_eq : d = ![1, 1, -3, -2] := by
    change thieleWeights f z = ![1, 1, -3, -2]
    rw [hz_snoc, thieleWeights_snoc, hd3]; ext i; fin_cases i
    · exact fin_snoc_zero _ _
    · exact fin_snoc_castSucc _ _ (1 : Fin 3)
    · exact fin_snoc_castSucc _ _ (2 : Fin 3)
    · change (Fin.snoc _ _ : Fin 4 → ℂ) (Fin.last 3) = -2
      rw [fin_snoc_last, thieleIter_three_last]; simp [f]; norm_num
  have hnd : ∀ j : Fin 4, IsNonDegenerateThieleStep f z j := by
    refine (isNonDegenerateThieleStep_last_iff f z).mp ?_
    change IsNonDegenerateThieleStepValues (f ∘ z) z (2 : Fin 3).succ
    refine (isNonDegenerateThieleStepValues_succ_iff _ _ _).mpr ⟨fun m _ => ?_, ?_⟩
    · fin_cases m <;> simp [z, f] <;> norm_num
    · change IsNonDegenerateThieleStepValues _ _ (1 : Fin 2).succ
      refine (isNonDegenerateThieleStepValues_succ_iff _ _ _).mpr ⟨fun m _ => ?_, ?_⟩
      · fin_cases m <;> simp [z, f] <;> norm_num
      · change IsNonDegenerateThieleStepValues _ _ (0 : Fin 1).succ
        refine (isNonDegenerateThieleStepValues_succ_iff _ _ _).mpr
          ⟨fun m _ => ?_, isNonDegenerateThieleStepValues_zero _ _⟩
        fin_cases m; simp [z, f]; norm_num
  have htail2 : thieleNumPoly ((z ∘ Fin.succ) ∘ Fin.succ) ((d ∘ Fin.succ) ∘ Fin.succ) =
      X + C (4 : ℂ) := by
    rw [hd_eq, thieleNumPoly_succ_succ, thieleNumPoly_one, thieleDenPoly_one]
    simp only [z, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
    have hc : C (-3 : ℂ) * C (-2 : ℂ) - C (2 : ℂ) = C (4 : ℂ) := by
      rw [← C_mul, ← C_sub]; norm_num
    linear_combination hc
  have hQ : thieleDenPoly z d = C (-1 : ℂ) * X + C (6 : ℂ) := by
    rw [thieleDenPoly_succ_succ, thieleNumPoly_succ_succ, htail2, thieleDenPoly_succ_succ,
      thieleNumPoly_one]
    simp only [hd_eq, z, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      map_one, one_mul]
    have h1 : (1 : ℂ[X]) + C (-2 : ℂ) = C (-1 : ℂ) := by rw [← C_1, ← C_add]; norm_num
    have h0 : C (4 : ℂ) - C (-2 : ℂ) = C (6 : ℂ) := by rw [← C_sub]; norm_num
    linear_combination X * h1 + h0
  have hP : thieleNumPoly z d = X ^ 2 + C (3 : ℂ) * X + C (6 : ℂ) := by
    rw [thieleNumPoly_succ_succ, ← thieleDenPoly_succ_succ, hQ, thieleDenPoly_succ_succ, htail2]
    simp only [hd_eq, z, Matrix.cons_val_zero, map_zero, sub_zero, map_one, one_mul]
    have h1 : C (-1 : ℂ) + C (4 : ℂ) = C (3 : ℂ) := by rw [← C_add]; norm_num
    linear_combination X * h1
  have hcop : IsCoprime (thieleNumPoly z d) (thieleDenPoly z d) := by
    rw [hP, hQ]; refine ⟨C (1 / 60 : ℂ), C (1 / 60 : ℂ) * X + C (9 / 60 : ℂ), ?_⟩
    have h2 : C (1 / 60 : ℂ) + C (1 / 60 : ℂ) * C (-1 : ℂ) = 0 := by
      rw [← C_mul, ← C_add]; norm_num
    have h1 : C (1 / 60 : ℂ) * C (3 : ℂ) + C (1 / 60 : ℂ) * C (6 : ℂ) +
        C (9 / 60 : ℂ) * C (-1 : ℂ) = 0 := by
      rw [← C_mul, ← C_mul, ← C_mul, ← C_add, ← C_add]; norm_num
    have h0 : C (1 / 60 : ℂ) * C (6 : ℂ) + C (9 / 60 : ℂ) * C (6 : ℂ) = 1 := by
      rw [← C_mul, ← C_mul, ← C_add]; norm_num
    linear_combination X ^ 2 * h2 + X * h1 + h0
  have hsum : (∑ i : Fin 2, d ⟨2 * i.1 + 1, by omega⟩) ≠ 0 := by
    rw [Fin.sum_univ_two, hd_eq]; norm_num
  obtain ⟨hdeg_num, hdeg_den⟩ :=
    degree_num_thieleRatFunc_even_eq (m := 2) (by decide) z d hcop hsum
  have hinterp : ∀ j : Fin 4, thieleEval z d (z j) = f (z j) ∧
      (thieleNumPoly z d).eval (z j) / (thieleDenPoly z d).eval (z j) = f (z j) := fun j => by
    have hden : HasNonvanishingPartialDenoms z d (z j) := by
      rw [hasNonvanishingPartialDenoms_succ_succ, hasNonvanishingPartialDenoms_succ_succ,
        hasNonvanishingPartialDenoms_succ_succ, hasNonvanishingPartialDenoms_one]
      refine ⟨by rw [hQ]; fin_cases j <;> simp [z] <;> norm_num, ?_, ?_, trivial⟩
      · rw [thieleDenPoly_succ_succ, htail2]; fin_cases j <;> simp [z] <;> norm_num
      · rw [hd_eq]; simp [thieleDenPoly_succ_succ]
    exact ⟨thieleEval_node f z j hnd hden,
      eval_thiele_div_node f z j hnd hden.eval_thieleDenPoly_ne_zero⟩
  exact ⟨hz, hf, hnd, hd_eq, hP, hQ, hinterp, hcop, hdeg_num, hdeg_den,
    by rw [hdeg_num]; decide, by rw [hdeg_den]; decide⟩

/-! ### 2. Incremental `ThieleInterpolant`, Poles, Roots, and Salazar's Greedy Step -/

/-- Bundled $n$-node Thiele rational interpolant storing `nodes`, `values`, and `weights`. -/
@[ext] structure ThieleInterpolant (K : Type*) (n : ℕ) where
  /-- Interpolation nodes $z_0, \ldots, z_{n-1}$. -/
  nodes : Fin n → K
  /-- Target values $y_0, \ldots, y_{n-1}$ at the interpolation nodes. -/
  values : Fin n → K
  /-- Thiele continued-fraction weights $d_0, \ldots, d_{n-1}$. -/
  weights : Fin n → K

/-- Pointwise continued-fraction evaluation of a `ThieleInterpolant`. -/
def ThieleInterpolant.eval {K : Type*} [Field K] {n : ℕ} (r : ThieleInterpolant K n) (x : K) : K :=
  thieleEval r.nodes r.weights x

/-- Rational function in `RatFunc K` associated to a `ThieleInterpolant`. -/
def ThieleInterpolant.ratFunc {K : Type*} [Field K] {n : ℕ}
    (r : ThieleInterpolant K n) : RatFunc K := thieleRatFunc r.nodes r.weights

/-- Continuant numerator polynomial of a `ThieleInterpolant`. -/
def ThieleInterpolant.numPoly {R : Type*} [CommRing R] {n : ℕ}
    (r : ThieleInterpolant R n) : R[X] := thieleNumPoly r.nodes r.weights

/-- Continuant denominator polynomial of a `ThieleInterpolant`. -/
def ThieleInterpolant.denPoly {R : Type*} [CommRing R] {n : ℕ}
    (r : ThieleInterpolant R n) : R[X] := thieleDenPoly r.nodes r.weights

/-- Pointwise unfolding of `ThieleInterpolant.eval` as `thieleEval r.nodes r.weights`. -/
@[simp, grind =] theorem ThieleInterpolant.eval_apply {K : Type*} [Field K] {n : ℕ}
    (r : ThieleInterpolant K n) (x : K) : r.eval x = thieleEval r.nodes r.weights x := by rfl

/-- Unfolding of `ThieleInterpolant.ratFunc` as `thieleRatFunc r.nodes r.weights`. -/
@[simp, grind =] theorem ThieleInterpolant.ratFunc_apply {K : Type*} [Field K] {n : ℕ}
    (r : ThieleInterpolant K n) : r.ratFunc = thieleRatFunc r.nodes r.weights := by rfl

/-- Unfolding of `ThieleInterpolant.numPoly` as `thieleNumPoly r.nodes r.weights`. -/
@[simp, grind =] theorem ThieleInterpolant.numPoly_apply {R : Type*} [CommRing R] {n : ℕ}
    (r : ThieleInterpolant R n) : r.numPoly = thieleNumPoly r.nodes r.weights := by rfl

/-- Unfolding of `ThieleInterpolant.denPoly` as `thieleDenPoly r.nodes r.weights`. -/
@[simp, grind =] theorem ThieleInterpolant.denPoly_apply {R : Type*} [CommRing R] {n : ℕ}
    (r : ThieleInterpolant R n) : r.denPoly = thieleDenPoly r.nodes r.weights := by rfl

/-- Construct a `ThieleInterpolant` from prescribed value and node vectors `(y, z)`. -/
def thieleApproximateValues {K : Type*} [Field K] {n : ℕ}
    (y z : Fin n → K) : ThieleInterpolant K n :=
  { nodes := z, values := y, weights := thieleWeightsOfValues y z }

/-- Nodes projection of `thieleApproximateValues y z`. -/
@[simp, grind =] theorem thieleApproximateValues_nodes {K : Type*} [Field K] {n : ℕ}
    (y z : Fin n → K) : (thieleApproximateValues y z).nodes = z := by rfl

/-- Values projection of `thieleApproximateValues y z`. -/
@[simp, grind =] theorem thieleApproximateValues_values {K : Type*} [Field K] {n : ℕ}
    (y z : Fin n → K) : (thieleApproximateValues y z).values = y := by rfl

/-- Weights projection of `thieleApproximateValues y z`. -/
@[simp, grind =] theorem thieleApproximateValues_weights {K : Type*} [Field K] {n : ℕ}
    (y z : Fin n → K) : (thieleApproximateValues y z).weights = thieleWeightsOfValues y z := by rfl

/-- Construct a `ThieleInterpolant` for `f` on nodes `z`. -/
def thieleApproximateOnNodes {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin n → K) : ThieleInterpolant K n := thieleApproximateValues (f ∘ z) z

/-- Nodes projection of `thieleApproximateOnNodes f z`. -/
@[simp, grind =] theorem thieleApproximateOnNodes_nodes {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin n → K) : (thieleApproximateOnNodes f z).nodes = z := by rfl

/-- Values projection of `thieleApproximateOnNodes f z`. -/
@[simp, grind =] theorem thieleApproximateOnNodes_values {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin n → K) : (thieleApproximateOnNodes f z).values = f ∘ z := by rfl

/-- Weights projection of `thieleApproximateOnNodes f z`. -/
@[simp, grind =] theorem thieleApproximateOnNodes_weights {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin n → K) : (thieleApproximateOnNodes f z).weights = thieleWeights f z := by rfl

/-- Incremental $O(n)$ node-addition update (`add_nodes!`) appending `(z_new, y_new)` and computing
only the single new weight via `thieleIter`. -/
def ThieleInterpolant.addNode {K : Type*} [Field K] {n : ℕ}
    (r : ThieleInterpolant K n) (z_new y_new : K) : ThieleInterpolant K (n + 1) :=
  { nodes := Fin.snoc r.nodes z_new
    values := Fin.snoc r.values y_new
    weights := Fin.snoc r.weights (thieleIter z_new y_new r.nodes r.weights (Fin.last n)) }

/-- Nodes projection of `r.addNode z_new y_new`. -/
@[simp, grind =] theorem ThieleInterpolant.addNode_nodes {K : Type*} [Field K] {n : ℕ}
    (r : ThieleInterpolant K n) (z_new y_new : K) :
    (r.addNode z_new y_new).nodes = Fin.snoc r.nodes z_new := by rfl

/-- Values projection of `r.addNode z_new y_new`. -/
@[simp, grind =] theorem ThieleInterpolant.addNode_values {K : Type*} [Field K] {n : ℕ}
    (r : ThieleInterpolant K n) (z_new y_new : K) :
    (r.addNode z_new y_new).values = Fin.snoc r.values y_new := by rfl

/-- Weights projection of `r.addNode z_new y_new`. -/
@[simp, grind =] theorem ThieleInterpolant.addNode_weights {K : Type*} [Field K] {n : ℕ}
    (r : ThieleInterpolant K n) (z_new y_new : K) :
    (r.addNode z_new y_new).weights =
      Fin.snoc r.weights (thieleIter z_new y_new r.nodes r.weights (Fin.last n)) := by rfl

/-- Incremental `addNode` on `thieleApproximateValues y z` agrees with `thieleApproximateValues` on
the extended vectors `(Fin.snoc y y_new, Fin.snoc z z_new)`. -/
theorem addNode_thieleApproximateValues {K : Type*} [Field K] {n : ℕ}
    (y z : Fin n → K) (z_new y_new : K) :
    (thieleApproximateValues y z).addNode z_new y_new =
      thieleApproximateValues (Fin.snoc y y_new) (Fin.snoc z z_new) := by ext i <;> simp

/-- Incremental `addNode` on `thieleApproximateOnNodes f z` with `(z_new, f z_new)` agrees with
`thieleApproximateOnNodes f (Fin.snoc z z_new)`. -/
theorem addNode_thieleApproximateOnNodes {K : Type*} [Field K] (f : K → K) {n : ℕ}
    (z : Fin n → K) (z_new : K) :
    (thieleApproximateOnNodes f z).addNode z_new (f z_new) =
      thieleApproximateOnNodes f (Fin.snoc z z_new) := by
  have hcomp : f ∘ (Fin.snoc z z_new : Fin (n + 1) → K) = Fin.snoc (f ∘ z) (f z_new) := by
    ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  rw [thieleApproximateOnNodes, addNode_thieleApproximateValues, ← hcomp,
    ← thieleApproximateOnNodes]

/-- Characterization of the poles of a coprime `ThieleInterpolant`: the roots of the reduced
denominator `r.ratFunc.denom` in `K` coincide with the roots of the continuant denominator
polynomial `r.denPoly`. -/
theorem isRoot_denom_thieleInterpolant_iff {K : Type*} [Field K] {n : ℕ}
    (r : ThieleInterpolant K n) (hQ : r.denPoly ≠ 0) (hcop : IsCoprime r.numPoly r.denPoly)
    (μ : K) : r.ratFunc.denom.IsRoot μ ↔ r.denPoly.IsRoot μ := by
  have hr : r.ratFunc =
      algebraMap K[X] (RatFunc K) r.numPoly / algebraMap K[X] (RatFunc K) r.denPoly :=
    thieleRatFunc_eq_algebraMap_div_of_isCoprime r.nodes r.weights hcop
  obtain ⟨_, hdvd₁, hdvd₂⟩ := dvd_of_div_isCoprime hQ hcop
  rw [← hr] at hdvd₁ hdvd₂
  exact ⟨Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd₁,
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd₂⟩

/-- Characterization of the roots of a coprime `ThieleInterpolant`: the roots of the reduced
numerator `r.ratFunc.num` in `K` coincide with the roots of the continuant numerator polynomial
`r.numPoly`. -/
theorem isRoot_num_thieleInterpolant_iff {K : Type*} [Field K] {n : ℕ}
    (r : ThieleInterpolant K n) (hQ : r.denPoly ≠ 0) (hcop : IsCoprime r.numPoly r.denPoly)
    (μ : K) : r.ratFunc.num.IsRoot μ ↔ r.numPoly.IsRoot μ := by
  have hr : r.ratFunc =
      algebraMap K[X] (RatFunc K) r.numPoly / algebraMap K[X] (RatFunc K) r.denPoly :=
    thieleRatFunc_eq_algebraMap_div_of_isCoprime r.nodes r.weights hcop
  obtain ⟨⟨hdvd₁, hdvd₂⟩, _⟩ := dvd_of_div_isCoprime hQ hcop
  rw [← hr] at hdvd₁ hdvd₂
  exact ⟨Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd₁,
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd₂⟩

/-- Complex differentiability of a coprime `ThieleInterpolant` polynomial quotient on any domain
`D ⊆ ℂ` containing none of the poles of `r.ratFunc`. -/
theorem differentiableOn_thiele_div_of_poles_disjoint {n : ℕ}
    (r : ThieleInterpolant ℂ n) (hQ : r.denPoly ≠ 0) (hcop : IsCoprime r.numPoly r.denPoly)
    {D : Set ℂ} (hpoles : ∀ μ ∈ D, ¬ r.ratFunc.denom.IsRoot μ) :
    DifferentiableOn ℂ (fun w ↦ r.numPoly.eval w / r.denPoly.eval w) D :=
  r.numPoly.differentiableOn.div r.denPoly.differentiableOn fun w hw h0 ↦
    hpoles w hw ((isRoot_denom_thieleInterpolant_iff r hQ hcop w).mpr h0)

/-- True approximation residual norm `‖f t - thieleEval z d t‖` over a normed field `K`. -/
def thieleResidualNorm {K : Type*} [NormedField K] (f : K → K) {n : ℕ}
    (z d : Fin n → K) (t : K) : ℝ := ‖f t - thieleEval z d t‖

/-- Pointwise unfolding of `thieleResidualNorm`. -/
@[simp, grind =] theorem thieleResidualNorm_apply {K : Type*} [NormedField K] (f : K → K) {n : ℕ}
    (z d : Fin n → K) (t : K) : thieleResidualNorm f z d t = ‖f t - thieleEval z d t‖ := by rfl

/-- Salazar's greedy test-point selector: picks a candidate point in `S` maximizing
`‖f t - thieleEval z d t‖`. -/
def salazarGreedyPoint {K : Type*} [NormedField K] (f : K → K) {n : ℕ}
    (z d : Fin n → K) (S : Finset K) (hS : S.Nonempty) : K :=
  (Finset.exists_max_image S (thieleResidualNorm f z d) hS).choose

/-- The point selected by `salazarGreedyPoint` belongs to the candidate test set `S`. -/
theorem salazarGreedyPoint_mem {K : Type*} [NormedField K] (f : K → K) {n : ℕ}
    (z d : Fin n → K) (S : Finset K) (hS : S.Nonempty) : salazarGreedyPoint f z d S hS ∈ S :=
  (Finset.exists_max_image S (thieleResidualNorm f z d) hS).choose_spec.1

/-- Maximality of `salazarGreedyPoint` with respect to `thieleResidualNorm` across `S`. -/
theorem le_thieleResidualNorm_salazarGreedyPoint {K : Type*} [NormedField K] (f : K → K) {n : ℕ}
    (z d : Fin n → K) (S : Finset K) (hS : S.Nonempty) {t : K} (ht : t ∈ S) :
    thieleResidualNorm f z d t ≤ thieleResidualNorm f z d (salazarGreedyPoint f z d S hS) :=
  (Finset.exists_max_image S (thieleResidualNorm f z d) hS).choose_spec.2 t ht

/-- Equivalence of the uniform error-tolerance stopping criterion across all test points `t ∈ S`
with the residual bound at `salazarGreedyPoint`. -/
theorem thieleGreedy_lt_tol_iff {K : Type*} [NormedField K] (f : K → K) {n : ℕ}
    (z d : Fin n → K) {S : Finset K} (hS : S.Nonempty) (tol : ℝ) :
    (∀ t ∈ S, thieleResidualNorm f z d t < tol) ↔
      thieleResidualNorm f z d (salazarGreedyPoint f z d S hS) < tol :=
  ⟨fun h ↦ h _ (salazarGreedyPoint_mem f z d S hS),
    fun htol _ ht ↦ lt_of_le_of_lt (le_thieleResidualNorm_salazarGreedyPoint f z d S hS ht) htol⟩

/-- Single step of Salazar's greedy Thiele algorithm: selects the worst-residual test point in `S`
and performs the $O(n)$ incremental `addNode` update. -/
def salazarGreedyStep {K : Type*} [NormedField K] (f : K → K) {n : ℕ}
    (r : ThieleInterpolant K n) (S : Finset K) (hS : S.Nonempty) : ThieleInterpolant K (n + 1) :=
  let t_max := salazarGreedyPoint f r.nodes r.weights S hS
  r.addNode t_max (f t_max)

/-- Correctness of Salazar's greedy update step: when `S` consists of candidate test points
disjoint from the current distinct nodes `z`, every partial denominator of the current Thiele
continued fraction is nonzero throughout `S` (so `r` has no poles on `S` and agrees with its
polynomial quotient `r.numPoly / r.denPoly` there), and all `n + 1` inverse-difference steps on the
extended node vector `Fin.snoc z t_max` are non-degenerate, the selected point `t_max ∈ S`
maximizes both the continued-fraction and polynomial-quotient residuals over `S`, and the updated
`(n + 1)`-node interpolant maintains distinct nodes, preserves all `n` prior weights, has nonzero
denominator at `t_max`, and achieves exact zero-residual interpolation at `t_max`. -/
theorem salazarGreedyStep_interpolates_new_node {K : Type*} [NormedField K] (f : K → K) {n : ℕ}
    (z : Fin n → K) (hz : Function.Injective z) (S : Finset K) (hS : S.Nonempty)
    (hdisj : ∀ i : Fin n, z i ∉ S)
    (hpoles : ∀ t ∈ S, HasNonvanishingPartialDenoms z (thieleWeights f z) t)
    (hnd : ∀ i : Fin (n + 1), IsNonDegenerateThieleStep f
      (Fin.snoc z (salazarGreedyPoint f z (thieleWeights f z) S hS)) i) :
    let r := thieleApproximateOnNodes f z
    let t_max := salazarGreedyPoint f z (thieleWeights f z) S hS
    let r' := salazarGreedyStep f r S hS
    t_max ∈ S ∧
      (∀ t ∈ S, r.denPoly.eval t ≠ 0 ∧ r.eval t = r.numPoly.eval t / r.denPoly.eval t) ∧
      (∀ t ∈ S, ‖f t - r.eval t‖ ≤ ‖f t_max - r.eval t_max‖) ∧
      (∀ t ∈ S, ‖f t - r.numPoly.eval t / r.denPoly.eval t‖ ≤
        ‖f t_max - r.numPoly.eval t_max / r.denPoly.eval t_max‖) ∧
      Function.Injective r'.nodes ∧ (∀ i : Fin n, r'.weights i.castSucc = r.weights i) ∧
      r'.denPoly.eval t_max ≠ 0 ∧ r'.eval t_max = f t_max ∧
      thieleResidualNorm f r'.nodes r'.weights t_max = 0 := by
  intro r t_max r'
  have ht_mem : t_max ∈ S := salazarGreedyPoint_mem f z (thieleWeights f z) S hS
  have hr_pole : ∀ t ∈ S,
      r.denPoly.eval t ≠ 0 ∧ r.eval t = r.numPoly.eval t / r.denPoly.eval t := fun t ht => by
    rw [ThieleInterpolant.denPoly_apply, ThieleInterpolant.eval_apply,
      ThieleInterpolant.numPoly_apply, thieleApproximateOnNodes_nodes,
      thieleApproximateOnNodes_weights]
    exact ⟨(hpoles t ht).eval_thieleDenPoly_ne_zero,
      thieleEval_eq_poly_div z (thieleWeights f z) t (hpoles t ht)⟩
  have hmax_eval : ∀ t ∈ S, ‖f t - r.eval t‖ ≤ ‖f t_max - r.eval t_max‖ := fun t ht =>
    le_thieleResidualNorm_salazarGreedyPoint f z (thieleWeights f z) S hS ht
  have hmax_div : ∀ t ∈ S, ‖f t - r.numPoly.eval t / r.denPoly.eval t‖ ≤
      ‖f t_max - r.numPoly.eval t_max / r.denPoly.eval t_max‖ := fun t ht => by
    rw [← (hr_pole t ht).2, ← (hr_pole t_max ht_mem).2]
    exact hmax_eval t ht
  have hr'_eq : r' = thieleApproximateOnNodes f (Fin.snoc z t_max) :=
    addNode_thieleApproximateOnNodes f z t_max
  have hz' : Function.Injective (Fin.snoc z t_max : Fin (n + 1) → K) := fun i j => by
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
      rw [fin_snoc_last, fin_snoc_castSucc] at hij; exact False.elim (hdisj j' (hij ▸ ht_mem))
    · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
      · rw [fin_snoc_castSucc, fin_snoc_last] at hij
        exact False.elim (hdisj i' (hij.symm ▸ ht_mem))
      · rw [fin_snoc_castSucc, fin_snoc_castSucc] at hij; exact congrArg Fin.castSucc (hz hij)
  have hlast : (Fin.snoc z t_max : Fin (n + 1) → K) (Fin.last n) = t_max := fin_snoc_last z t_max
  have heval : thieleEval (Fin.snoc z t_max) (thieleWeights f (Fin.snoc z t_max)) t_max =
      f t_max := by simpa only [hlast] using thieleEval_last_node f (Fin.snoc z t_max) hz' hnd
  refine ⟨ht_mem, hr_pole, hmax_eval, hmax_div,
    hr'_eq ▸ hz', fun i => fin_snoc_castSucc _ _ i, ?_, ?_, ?_⟩
  · rw [hr'_eq, ThieleInterpolant.denPoly_apply, thieleApproximateOnNodes_nodes,
      thieleApproximateOnNodes_weights]
    simpa only [hlast] using eval_thieleDenPoly_last_node_ne_zero f (Fin.snoc z t_max) hz' hnd
  · rw [hr'_eq, ThieleInterpolant.eval_apply, thieleApproximateOnNodes_nodes,
      thieleApproximateOnNodes_weights]; exact heval
  · rw [hr'_eq, thieleResidualNorm_apply, thieleApproximateOnNodes_nodes,
      thieleApproximateOnNodes_weights, heval, sub_self, norm_zero]

/-- On a single existing node (`n = 1`), any positive approximation error on `S` automatically
guarantees non-degeneracy of Salazar's greedy step without extra hypotheses. -/
theorem isNonDegenerateThieleStep_salazar_of_one {K : Type*} [NormedField K]
    (f : K → K) (z : Fin 1 → K) (S : Finset K) (hS : S.Nonempty)
    (herr : ∃ t ∈ S, f t ≠ thieleEval z (thieleWeights f z) t) :
    IsNonDegenerateThieleStep f
      (Fin.snoc z (salazarGreedyPoint f z (thieleWeights f z) S hS)) (Fin.last 1) := by
  rcases herr with ⟨t, ht, hne⟩
  let t_max := salazarGreedyPoint f z (thieleWeights f z) S hS
  have hpos : 0 < thieleResidualNorm f z (thieleWeights f z) t :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hmax_pos : 0 < thieleResidualNorm f z (thieleWeights f z) t_max :=
    lt_of_lt_of_le hpos (le_thieleResidualNorm_salazarGreedyPoint f z (thieleWeights f z) S hS ht)
  have hne_max : f t_max - f (z 0) ≠ 0 := by
    simpa [thieleResidualNorm, thieleEval_one] using norm_pos_iff.mp hmax_pos
  change IsNonDegenerateThieleStepValues (f ∘ Fin.snoc z t_max) (Fin.snoc z t_max) (0 : Fin 1).succ
  refine (isNonDegenerateThieleStepValues_succ_iff _ _ _).mpr
    ⟨fun m _ => ?_, isNonDegenerateThieleStepValues_zero _ _⟩
  have hm : m = 0 := Fin.eq_zero m; subst hm
  have h0 : (Fin.snoc z t_max : Fin 2 → K) 0 = z 0 := fin_snoc_zero z t_max
  have h1 : (Fin.snoc z t_max : Fin 2 → K) ((0 : Fin 1).succ) = t_max := fin_snoc_last z t_max
  dsimp only [Function.comp_apply]; rw [h0, h1]; exact hne_max

/-- Concrete multi-node complex witness (`n = 2 → 3`) for `f w = (w - 2)⁻¹` on initial nodes
`z = ![-1, 0]` and complex candidate test set `S = {1, Complex.I}`: Salazar's greedy step uniquely
selects `1 ∈ S`, satisfies pole-free partial denominators across `S`, full inverse-difference
non-degeneracy, and continuant coprimality, recovers `f` identically away from `w = 2` with
`r'.numPoly = 1` and `r'.denPoly = X - C 2`, and detects the exact pole at `2`. -/
theorem salazarGreedyStep_intended_domain_witness :
    let f : ℂ → ℂ := fun w ↦ (w - 2)⁻¹
    let z : Fin 2 → ℂ := ![-1, 0]
    let S : Finset ℂ := {1, Complex.I}
    let hS : S.Nonempty := ⟨1, Finset.mem_insert_self 1 {Complex.I}⟩
    let r := thieleApproximateOnNodes f z
    let r' := salazarGreedyStep f r S hS
    Function.Injective z ∧ (∀ i : Fin 2, z i ∉ S) ∧
      (∀ t ∈ S, HasNonvanishingPartialDenoms z (thieleWeights f z) t) ∧
      salazarGreedyPoint f z (thieleWeights f z) S hS = 1 ∧
      IsNonDegenerateThieleStep f
        (Fin.snoc z (salazarGreedyPoint f z (thieleWeights f z) S hS)) (Fin.last 2) ∧
      (∀ j : Fin 3, IsNonDegenerateThieleStep f r'.nodes j) ∧
      IsCoprime r'.numPoly r'.denPoly ∧
      (∀ w : ℂ, w ≠ 2 → r'.numPoly.eval w / r'.denPoly.eval w = f w) ∧
      r'.ratFunc.denom.IsRoot 2 := by
  intro f z S hS r r'
  have hz : Function.Injective z := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢
  have hI_ne_neg1 : (-1 : ℂ) ≠ Complex.I := fun h ↦ by simpa using congrArg Complex.im h
  have hI_ne_0 : (0 : ℂ) ≠ Complex.I := fun h ↦ by simpa using congrArg Complex.im h
  have hdisj : ∀ i : Fin 2, z i ∉ S := fun i ↦ by
    fin_cases i <;> simp [z, S, hI_ne_neg1, hI_ne_0]; norm_num
  have hz2_snoc : z = Fin.snoc ![-1] 0 := by ext i; fin_cases i <;> rfl
  have hd1 : thieleWeights f ![-1] = ![-1 / 3] := by ext i; fin_cases i; simp [f]; norm_num
  have hd2 : thieleWeights f z = ![-1 / 3, -6] := by
    rw [hz2_snoc, thieleWeights_snoc, hd1]; ext i; fin_cases i
    · exact fin_snoc_zero _ _
    · change (Fin.snoc _ _ : Fin 2 → ℂ) (Fin.last 1) = -6
      have hlast1 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
      rw [fin_snoc_last, hlast1, thieleIter_succ, Fin.castSucc_zero, thieleIter_zero]
      simp [f]; norm_num
  have hpoles : ∀ t ∈ S, HasNonvanishingPartialDenoms z (thieleWeights f z) t := fun t _ => by
    rw [hd2, hasNonvanishingPartialDenoms_succ_succ, hasNonvanishingPartialDenoms_one,
      thieleDenPoly_succ_succ, thieleNumPoly_one]
    simp
  have hres1 : thieleResidualNorm f z (thieleWeights f z) 1 = 1 / 3 := by
    rw [thieleResidualNorm_apply, thieleEval_two, hd2]; simp [f, z]; norm_num
  have hI_sub : f Complex.I - thieleEval z (thieleWeights f z) Complex.I =
      (3 - Complex.I) / 30 := by
    have hI2 : Complex.I - 2 ≠ 0 := fun h ↦ by simpa using congrArg Complex.im h
    rw [thieleEval_two, hd2]; simp only [f, z, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hI2]; ring_nf; rw [Complex.I_sq]; ring
  have hresI : thieleResidualNorm f z (thieleWeights f z) Complex.I < 1 / 3 := by
    rw [thieleResidualNorm_apply, hI_sub, norm_div]
    have hle : ‖(3 : ℂ) - Complex.I‖ ≤ 4 :=
      (norm_sub_le (3 : ℂ) Complex.I).trans (by simp; norm_num)
    have h30 : ‖(30 : ℂ)‖ = 30 := by norm_num
    rw [h30]; linarith
  have ht_max : salazarGreedyPoint f z (thieleWeights f z) S hS = 1 := by
    have hmem := salazarGreedyPoint_mem f z (thieleWeights f z) S hS
    have hge := le_thieleResidualNorm_salazarGreedyPoint f z (thieleWeights f z) S hS
      (by simp [S] : (1 : ℂ) ∈ S)
    rcases Finset.mem_insert.mp hmem with h1 | hI
    · exact h1
    · rw [Finset.mem_singleton.mp hI, hres1] at hge; linarith
  let z' : Fin 3 → ℂ := ![-1, 0, 1]
  have hsnoc_eq : Fin.snoc z (1 : ℂ) = z' := by ext i; fin_cases i <;> rfl
  have hr'_eq : r' = thieleApproximateOnNodes f z' := by
    dsimp only [r', salazarGreedyStep]
    rw [show r.nodes = z from rfl, show r.weights = thieleWeights f z from rfl, ht_max,
      addNode_thieleApproximateOnNodes, hsnoc_eq]
  have hnd_all : ∀ j : Fin 3, IsNonDegenerateThieleStep f z' j :=
    isNonDegenerateThieleStep_three_iff f z' (by simp [z', f]; norm_num)
      (by simp [z', f]; norm_num) (by simp [z', f]; norm_num)
  have hd3 : thieleWeights f z' = ![-1 / 3, -6, 1 / 3] := by
    rw [thieleWeights_three_eq]; ext i; fin_cases i <;> simp [z', f] <;> norm_num
  have hQ : r'.denPoly = X - C 2 := by
    rw [hr'_eq, ThieleInterpolant.denPoly_apply, thieleApproximateOnNodes_nodes,
      thieleApproximateOnNodes_weights, hd3, thieleDenPoly_succ_succ, thieleNumPoly_succ_succ,
      thieleNumPoly_one, thieleDenPoly_one]
    simp only [z', Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, map_zero,
      sub_zero, mul_one]
    have hc : C (-6 : ℂ) * C (1 / 3 : ℂ) = -C (2 : ℂ) := by rw [← C_mul, ← C_neg]; norm_num
    linear_combination hc
  have hP : r'.numPoly = 1 := by
    rw [hr'_eq, ThieleInterpolant.numPoly_apply, thieleApproximateOnNodes_nodes,
      thieleApproximateOnNodes_weights, thieleNumPoly_succ_succ, ← thieleDenPoly_succ_succ]
    have hQ' : thieleDenPoly z' (thieleWeights f z') = X - C 2 := by simpa [hr'_eq] using hQ
    rw [hQ', hd3, thieleDenPoly_succ_succ, thieleNumPoly_one]
    simp only [z', Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, map_neg,
      map_one]
    have hlin : C (-1 / 3 : ℂ) + C (1 / 3 : ℂ) = 0 := by rw [← C_add]; norm_num
    have hconst : -C (-1 / 3 : ℂ) * C (2 : ℂ) + C (1 / 3 : ℂ) = 1 := by
      rw [← C_neg, ← C_mul, ← C_add]; norm_num
    linear_combination X * hlin + hconst
  have hcop : IsCoprime r'.numPoly r'.denPoly := hP ▸ isCoprime_one_left
  have hQ_ne : r'.denPoly ≠ 0 := hQ ▸ Polynomial.X_sub_C_ne_zero 2
  refine ⟨hz, hdisj, hpoles, ht_max, ?_, ?_, hcop, ?_, ?_⟩
  · rw [ht_max, hsnoc_eq]; exact hnd_all (Fin.last 2)
  · rw [hr'_eq, thieleApproximateOnNodes_nodes]; exact hnd_all
  · intro w hw
    have hw2 : w - 2 ≠ 0 := sub_ne_zero.mpr hw
    rw [hP, hQ, eval_one, eval_sub, eval_X, eval_C, div_eq_iff hw2]
    exact (inv_mul_cancel₀ hw2).symm
  · rw [isRoot_denom_thieleInterpolant_iff r' hQ_ne hcop, hQ]; simp [Polynomial.IsRoot]

end Papers.arxiv_2512_06140

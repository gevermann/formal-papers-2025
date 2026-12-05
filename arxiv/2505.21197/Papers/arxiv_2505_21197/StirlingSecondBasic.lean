module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Frixione, "Some identities which
   involve Stirling numbers", arXiv:2505.21197 (v1), https://arxiv.org/abs/2505.21197v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.StirlingAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Papers.arxiv_2505_21197.Notation

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Section 3 Part 1: Basic `c_l` and `\bar{c}_l` Identities for Stirling Numbers of the Second Kind

This module formalizes the first part of Section 3 (`\label{sec:S2}`, eqs. `(\ref{cjcffmod})`--
`(\ref{hcdef})`) of Stefano Frixione, *Some identities which involve Stirling numbers*
(`arXiv:2505.21197v1`).

## Main declarations

- `cCoeff`, `cCoeff_def`, `cCoeff_eq_zero_of_lt`, `cCoeff_eq_div`: inner binomial-power sum
  $c_l(n, q; \{n_i\})$ (`(\ref{cjcffmod})`--`(\ref{cjcff0b})`).
- `cBar`, `cBar_def`, `map_cBar`, `cBar_eq_zero_of_lt`: weighted partition sum
  $\bar{c}_l(n, q; w)$ (`(\ref{bcsol0Wmod})`).
- `risingFactorialWeight`, `risingFactorialWeight_def`, `ascFactorial_one_add_eq_gamma_div`:
  rising-factorial weight (`(\ref{weqRF})`) and its Gamma-function form (`(\ref{atomshort2})`).
- `hatC`, `hatC_def`, `hatC_zero_m`, `hatC_pos_m`, `hatC_eq_raw_choose`, `hatC_eq_ring_choose`:
  auxiliary sum $\hat{c}(j, q, m, \alpha)$ (`(\ref{hcdef})`) and its $\binom{-1}{0} = 1$
  extension to $m = 0$.
- `sum_cCoeff_mul_pow`, `stirlingSecond_prod_one_sub_eq_one`, `hatCSeries`, `hatCSeries_def`,
  `coeff_hatCSeries`, `hatCSeries_mul_prod_eq_one`,
  `prod_rescale_invOneSubPow_mul_prod_one_sub_eq_one`, `cBar_risingWeight_eq_extract`,
  `cBar_risingWeight_eq_extract_of_mul_eq_one`, `cBar_risingWeight_eq_coeff_of_mul_eq`:
  generating-function infrastructure in `ℚ⟦X⟧` and `(Polynomial ℚ)⟦X⟧`.
- `cBar_one_eq`, `cBar_one_eq_double_sum`, `cBar_one_eq_zero_of_lt`,
  `stirlingSecond_eq_sum_antidiagonalTuple`, `cBar_single_eq`, `cBar_single_zero_eq`,
  `cBar_single_zero_rhs_eq`, `cBar_single_eq_zero_of_lt`, `cBar_single_eq_risingFactorialWeight`:
  closed forms (`(\ref{bcsolmod})`, `(\ref{bcsolmod2})`, the $l = 0$ specialization, and
  `(\ref{albega1b2})`).

## Source correspondence

- `strid.tex:493`--`strid.tex:504`: `cCoeff`,
  `cCoeff_def`, `cCoeff_eq_zero_of_lt`, `cCoeff_eq_div`.
- `strid.tex:508`--`strid.tex:540`: `cBar`, `risingFactorialWeight`,
  `ascFactorial_one_add_eq_gamma_div`.
- `strid.tex:544`--`strid.tex:561`: `cBar_one_eq`,
  `cBar_one_eq_double_sum`, `cBar_one_eq_zero_of_lt`, `stirlingSecond_eq_sum_antidiagonalTuple`.
- `strid.tex:574`--`strid.tex:585`: `hatC`,
  `cBar_single_eq`, `cBar_single_zero_eq`, `cBar_single_zero_rhs_eq`, `hatC_eq_raw_choose`,
  `hatC_eq_ring_choose`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21197

open Finset

/-! ### Basic definitions `cCoeff`, `cBar`, `risingFactorialWeight`, `hatC` -/

section Definitions

/-- The inner coefficient $c_l(n, q; \{n_i\})$, defined as the sum over
`jVec ∈ Finset.Nat.antidiagonalTuple (q + 1) l` of
$\prod_{i=0}^{q} (i + 1)^{n_i - j_i} \binom{n_i}{j_i}$. -/
@[expose] def cCoeff (l q : ℕ) (nVec : Fin (q + 1) → ℕ) : ℕ :=
  ∑ jVec ∈ Finset.Nat.antidiagonalTuple (q + 1) l,
    ∏ i : Fin (q + 1), (i.1 + 1) ^ (nVec i - jVec i) * (nVec i).choose (jVec i)

/-- Definitional unfolding of `cCoeff`. -/
theorem cCoeff_def (l q : ℕ) (nVec : Fin (q + 1) → ℕ) :
    cCoeff l q nVec =
      ∑ jVec ∈ Finset.Nat.antidiagonalTuple (q + 1) l,
        ∏ i : Fin (q + 1), (i.1 + 1) ^ (nVec i - jVec i) * (nVec i).choose (jVec i) :=
  rfl

/-- Vanishing of `cCoeff l q nVec` when `∑ i, nVec i < l`. -/
theorem cCoeff_eq_zero_of_lt {l q : ℕ} {nVec : Fin (q + 1) → ℕ}
    (hl : ∑ i : Fin (q + 1), nVec i < l) :
    cCoeff l q nVec = 0 := by
  rw [cCoeff_def]
  refine Finset.sum_eq_zero fun jVec hj ↦ ?_
  have hj_sum : ∑ i : Fin (q + 1), jVec i = l := Finset.Nat.mem_antidiagonalTuple.mp hj
  have hex : ∃ i : Fin (q + 1), nVec i < jVec i := by
    by_contra! hle
    have hsum : ∑ i : Fin (q + 1), jVec i ≤ ∑ i : Fin (q + 1), nVec i :=
      Finset.sum_le_sum fun i _ ↦ hle i
    omega
  obtain ⟨i, hi⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])

/-- Divided form of `cCoeff` over any field `K` of characteristic zero:
$c_l(n, q; \{n_i\}) = \sum_{\{j_i\} \in \overline{\Pi}^{(l, q+1)}}
\prod_{i=0}^{q} \frac{(i + 1)^{n_i}}{(i + 1)^{j_i}} \binom{n_i}{j_i}$. -/
theorem cCoeff_eq_div {K : Type*} [Field K] [CharZero K] (l q : ℕ)
    (nVec : Fin (q + 1) → ℕ) :
    (cCoeff l q nVec : K) =
      ∑ jVec ∈ Finset.Nat.antidiagonalTuple (q + 1) l,
        ∏ i : Fin (q + 1),
          ((i.1 + 1 : K) ^ nVec i / (i.1 + 1 : K) ^ jVec i) *
            ((nVec i).choose (jVec i) : K) := by
  rw [cCoeff_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun jVec _ ↦ ?_
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  by_cases hle : jVec i ≤ nVec i
  · have hne : (i.1 + 1 : K) ≠ 0 := Nat.cast_add_one_ne_zero i.1
    rw [pow_sub₀ _ hne hle, div_eq_mul_inv]
  · have hlt : nVec i < jVec i := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Weighted sum $\bar{c}_l(n, q; w) = \sum_{\{n_i\}} w(\{n_i\}) c_l(n, q; \{n_i\})$ over
`Finset.Nat.antidiagonalTuple (q + 1) n`. -/
@[expose] def cBar {R : Type*} [CommSemiring R] (l n q : ℕ)
    (w : (Fin (q + 1) → ℕ) → R) : R :=
  ∑ nVec ∈ Finset.Nat.antidiagonalTuple (q + 1) n, w nVec * (cCoeff l q nVec : R)

/-- Definitional unfolding of `cBar`. -/
theorem cBar_def {R : Type*} [CommSemiring R] (l n q : ℕ)
    (w : (Fin (q + 1) → ℕ) → R) :
    cBar l n q w =
      ∑ nVec ∈ Finset.Nat.antidiagonalTuple (q + 1) n, w nVec * (cCoeff l q nVec : R) :=
  rfl

/-- Ring homomorphisms preserve `cBar`. -/
theorem map_cBar {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (l n q : ℕ) (w : (Fin (q + 1) → ℕ) → R) :
    f (cBar l n q w) = cBar l n q (fun nVec ↦ f (w nVec)) := by
  simp [cBar_def, map_sum, map_mul, map_natCast]

/-- Vanishing of `cBar l n q w` when `n < l`. -/
theorem cBar_eq_zero_of_lt {R : Type*} [CommSemiring R] {l n : ℕ} (q : ℕ)
    (w : (Fin (q + 1) → ℕ) → R) (hl : n < l) :
    cBar l n q w = 0 := by
  rw [cBar_def]
  refine Finset.sum_eq_zero fun nVec hn ↦ ?_
  have hn_sum : ∑ i : Fin (q + 1), nVec i = n := Finset.Nat.mem_antidiagonalTuple.mp hn
  rw [cCoeff_eq_zero_of_lt (hn_sum.symm ▸ hl), Nat.cast_zero, mul_zero]

/-- Rising-factorial weight $w(\{n_i\}) = \prod_{i=0}^{\lambda - 1} (1 + n_{\alpha_i})^{(m_i)}$. -/
@[expose] def risingFactorialWeight (q lam : ℕ) (alpha : Fin lam → Fin (q + 1))
    (m : Fin lam → ℕ) (nVec : Fin (q + 1) → ℕ) : ℕ :=
  ∏ i : Fin lam, (1 + nVec (alpha i)).ascFactorial (m i)

/-- Definitional unfolding of `risingFactorialWeight`. -/
theorem risingFactorialWeight_def (q lam : ℕ) (alpha : Fin lam → Fin (q + 1))
    (m : Fin lam → ℕ) (nVec : Fin (q + 1) → ℕ) :
    risingFactorialWeight q lam alpha m nVec =
      ∏ i : Fin lam, (1 + nVec (alpha i)).ascFactorial (m i) :=
  rfl

/-- Gamma-function representation of the rising factorial:
$(1 + n)^{(m)} = \Gamma(n + m + 1) / \Gamma(n + 1)$. -/
theorem ascFactorial_one_add_eq_gamma_div (n m : ℕ) :
    ((1 + n).ascFactorial m : ℝ) = Real.Gamma (n + m + 1) / Real.Gamma (n + 1) := by
  have hfac := Nat.factorial_mul_ascFactorial n m
  have hpos : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← Nat.cast_add n m, Real.Gamma_nat_eq_factorial (n + m), Real.Gamma_nat_eq_factorial n,
    eq_div_iff hpos, add_comm 1 n, mul_comm]
  exact_mod_cast hfac

/-- Auxiliary sequence $\hat{c}(j, q, m, \alpha) = \sum_{s=0}^j \binom{j - s + m - 1}{j - s}
(\alpha + 1)^{j - s} \genfrac{\{}{\}}{0pt}{}{s + q + 1}{q + 1}$ for $m > 0$, extending to
$m = 0$ via $\hat{c}(j, q, 0, \alpha) = \genfrac{\{}{\}}{0pt}{}{j + q + 1}{q + 1}$. -/
@[expose] def hatC (j q m alpha : ℕ) : ℕ :=
  if m = 0 then Nat.stirlingSecond (j + q + 1) (q + 1)
  else
    ∑ s ∈ Finset.range (j + 1),
      (j - s + m - 1).choose (j - s) * (alpha + 1) ^ (j - s) *
        Nat.stirlingSecond (s + q + 1) (q + 1)

/-- Definitional unfolding of `hatC`. -/
theorem hatC_def (j q m alpha : ℕ) :
    hatC j q m alpha =
      if m = 0 then Nat.stirlingSecond (j + q + 1) (q + 1)
      else
        ∑ s ∈ Finset.range (j + 1),
          (j - s + m - 1).choose (j - s) * (alpha + 1) ^ (j - s) *
            Nat.stirlingSecond (s + q + 1) (q + 1) :=
  rfl

/-- Evaluation of `hatC` at $m = 0$. -/
@[simp]
theorem hatC_zero_m (j q alpha : ℕ) :
    hatC j q 0 alpha = Nat.stirlingSecond (j + q + 1) (q + 1) :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `hatC` for positive $m > 0$ as
$\sum_{s=0}^j \binom{j - s + m - 1}{j - s} (\alpha + 1)^{j - s}
\genfrac{\{}{\}}{0pt}{}{s + q + 1}{q + 1}$. -/
theorem hatC_pos_m (j q : ℕ) {m : ℕ} (hm : 0 < m) (alpha : ℕ) :
    hatC j q m alpha =
      ∑ s ∈ Finset.range (j + 1),
        (j - s + m - 1).choose (j - s) * (alpha + 1) ^ (j - s) *
          Nat.stirlingSecond (s + q + 1) (q + 1) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hm.ne'

/-- The natural-number sum $\sum_{s=0}^j \binom{j - s + m - 1}{j - s} (\alpha + 1)^{j - s}
\genfrac{\{}{\}}{0pt}{}{s + q + 1}{q + 1}$ agrees with `hatC j q m alpha` for every
`m : ℕ`, including `m = 0`. -/
theorem hatC_eq_raw_choose (j q m alpha : ℕ) :
    hatC j q m alpha =
      ∑ s ∈ Finset.range (j + 1),
        (j - s + m - 1).choose (j - s) * (alpha + 1) ^ (j - s) *
          Nat.stirlingSecond (s + q + 1) (q + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hatC_zero_m, Finset.sum_range_succ]
    have hzero :
        ∑ s ∈ Finset.range j,
          (j - s + 0 - 1).choose (j - s) * (alpha + 1) ^ (j - s) *
            Nat.stirlingSecond (s + q + 1) (q + 1) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsj : s < j := Finset.mem_range.mp hs
      have hlt : j - s + 0 - 1 < j - s := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, zero_mul]
    rw [hzero, zero_add, Nat.sub_self]
    simp
  · exact hatC_pos_m j q hm alpha

/-- Integer-ring binomial formula for `hatC` using `Ring.choose`, implementing the convention
$\binom{-1}{0} = 1$ at $m = 0$ and $s = j$. -/
theorem hatC_eq_ring_choose (j q m alpha : ℕ) :
    (hatC j q m alpha : ℤ) =
      ∑ s ∈ Finset.range (j + 1),
        Ring.choose ((j : ℤ) - s + m - 1) (j - s) *
          ((alpha : ℤ) + 1) ^ (j - s) *
          (Nat.stirlingSecond (s + q + 1) (q + 1) : ℤ) := by
  rw [hatC_eq_raw_choose, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsj : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  congr 2
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases eq_or_lt_of_le hsj with rfl | hlt
    · simp
    · have hsub : (j : ℤ) - s + (0 : ℕ) - 1 = ((j - s + 0 - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ j - s + 0), Nat.cast_add, Nat.cast_sub hsj]
        simp
      rw [hsub, Ring.choose_natCast]
  · have hsub : (j : ℤ) - s + m - 1 = ((j - s + m - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ j - s + m), Nat.cast_add, Nat.cast_sub hsj]
      simp
    rw [hsub, Ring.choose_natCast]

end Definitions

/-! ### Generating-function infrastructure -/

section GeneratingFunctions

/-- Binomial generating identity for `cCoeff`: for `∑ i, nVec i = n` and any element `Y` of a
commutative semiring `R`,
$\sum_{l=0}^{n} c_l(n, q; \{n_i\})\, Y^l = \prod_{i=0}^{q} ((i + 1) + Y)^{n_i}$. -/
theorem sum_cCoeff_mul_pow {R : Type*} [CommSemiring R] {n : ℕ} (q : ℕ)
    {nVec : Fin (q + 1) → ℕ} (hn : ∑ i : Fin (q + 1), nVec i = n) (Y : R) :
    ∑ l ∈ Finset.range (n + 1), (cCoeff l q nVec : R) * Y ^ l =
      ∏ i : Fin (q + 1), ((i.1 + 1 : R) + Y) ^ nVec i := by
  let B : Finset (Fin (q + 1) → ℕ) :=
    Fintype.piFinset fun i : Fin (q + 1) ↦ Finset.range (nVec i + 1)
  have hprod :
      ∏ i : Fin (q + 1), ((i.1 + 1 : R) + Y) ^ nVec i =
        ∑ jVec ∈ B,
          (∏ i : Fin (q + 1),
              ((i.1 + 1 : R) ^ (nVec i - jVec i) * ((nVec i).choose (jVec i) : R))) *
            Y ^ (∑ i : Fin (q + 1), jVec i) := by
    have hbin : ∀ i : Fin (q + 1),
        ((i.1 + 1 : R) + Y) ^ nVec i =
          ∑ j ∈ Finset.range (nVec i + 1),
            ((i.1 + 1 : R) ^ (nVec i - j) * ((nVec i).choose j : R)) * Y ^ j := by
      intro i
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hbin]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun jVec _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  have hmaps : ∀ jVec ∈ B, ∑ i : Fin (q + 1), jVec i ∈ Finset.range (n + 1) := by
    intro jVec hj
    simp only [B, Fintype.mem_piFinset, Finset.mem_range] at hj ⊢
    have hle : ∑ i : Fin (q + 1), jVec i ≤ ∑ i : Fin (q + 1), nVec i :=
      Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (hj i)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hfib :
      ∑ jVec ∈ B with ∑ i : Fin (q + 1), jVec i = l,
          (∏ i : Fin (q + 1),
              ((i.1 + 1 : R) ^ (nVec i - jVec i) * ((nVec i).choose (jVec i) : R))) *
            Y ^ (∑ i : Fin (q + 1), jVec i) =
        (∑ jVec ∈ B with ∑ i : Fin (q + 1), jVec i = l,
          ∏ i : Fin (q + 1),
            ((i.1 + 1 : R) ^ (nVec i - jVec i) * ((nVec i).choose (jVec i) : R))) *
          Y ^ l := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun jVec hj ↦ ?_
    rw [(Finset.mem_filter.mp hj).2]
  rw [hfib]
  congr 1
  rw [cCoeff_def, Nat.cast_sum]
  have hsub : B.filter (fun jVec ↦ ∑ i : Fin (q + 1), jVec i = l) ⊆
      Finset.Nat.antidiagonalTuple (q + 1) l := by
    intro jVec hj
    exact Finset.Nat.mem_antidiagonalTuple.mpr (Finset.mem_filter.mp hj).2
  have hcast_eq :
      ∑ jVec ∈ B with ∑ i : Fin (q + 1), jVec i = l,
          ∏ i : Fin (q + 1),
            ((i.1 + 1 : R) ^ (nVec i - jVec i) * ((nVec i).choose (jVec i) : R)) =
        ∑ jVec ∈ B with ∑ i : Fin (q + 1), jVec i = l,
          ((∏ i : Fin (q + 1),
              (i.1 + 1) ^ (nVec i - jVec i) * (nVec i).choose (jVec i) : ℕ) : R) := by
    refine Finset.sum_congr rfl fun jVec _ ↦ ?_
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [hcast_eq]
  symm
  refine Finset.sum_subset hsub fun jVec hj hnot ↦ ?_
  have hsum : ∑ i : Fin (q + 1), jVec i = l := Finset.Nat.mem_antidiagonalTuple.mp hj
  have hnotB : jVec ∉ B := fun hB ↦ hnot (Finset.mem_filter.mpr ⟨hB, hsum⟩)
  simp only [B, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hnotB
  obtain ⟨i, hi⟩ := hnotB
  have hlt : nVec i < jVec i := by omega
  have hprod0 :
      ∏ k : Fin (q + 1), (k.1 + 1) ^ (nVec k - jVec k) * (nVec k).choose (jVec k) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hlt])
  rw [hprod0, Nat.cast_zero]

private lemma stirlingSecond_prod_one_sub_eq_one_aux (R : Type*) [CommRing R] (q : ℕ) :
    (PowerSeries.mk fun s ↦ (Nat.stirlingSecond (s + q + 1) (q + 1) : R)) *
      ∏ i : Fin (q + 1), (1 - PowerSeries.C (i.1 + 1 : R) * PowerSeries.X) = 1 := by
  induction q with
  | zero =>
    have hmk :
        (PowerSeries.mk fun s ↦ (Nat.stirlingSecond (s + 0 + 1) (0 + 1) : R)) =
          PowerSeries.mk 1 := by
      ext s
      simp [Nat.stirlingSecond_one_right]
    have hprod :
        ∏ i : Fin 1, (1 - PowerSeries.C (i.1 + 1 : R) * PowerSeries.X) =
          1 - PowerSeries.X := by
      simp
    rw [hmk, hprod, PowerSeries.mk_one_mul_one_sub_eq_one]
  | succ q ih =>
    have hstep :
        (PowerSeries.mk fun s ↦ (Nat.stirlingSecond (s + (q + 1) + 1) (q + 1 + 1) : R)) *
          (1 - PowerSeries.C ((q + 1 : ℕ) + 1 : R) * PowerSeries.X) =
          PowerSeries.mk fun s ↦ (Nat.stirlingSecond (s + q + 1) (q + 1) : R) := by
      ext s
      cases s with
      | zero =>
        simp [mul_sub, Nat.stirlingSecond_self]
      | succ s =>
        rw [mul_sub, map_sub, mul_one, mul_comm _ (PowerSeries.C _ * PowerSeries.X),
          mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        have hrec := Nat.stirlingSecond_succ_succ (s + q + 2) (q + 1)
        have hcast :
            (Nat.stirlingSecond (s + q + 3) (q + 2) : R) =
              ((q + 1 : ℕ) + 1 : R) * (Nat.stirlingSecond (s + q + 2) (q + 2) : R) +
                (Nat.stirlingSecond (s + q + 2) (q + 1) : R) := by
          have h := congrArg (Nat.cast (R := R)) hrec
          simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using h
        have h1 : s + 1 + (q + 1) + 1 = s + q + 3 := by omega
        have h2 : s + (q + 1) + 1 = s + q + 2 := by omega
        have h3 : s + 1 + q + 1 = s + q + 2 := by omega
        rw [h1, h2, h3, hcast, add_sub_cancel_left]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_comm (∏ i : Fin (q + 1), _), ← mul_assoc, hstep]
    exact ih

/-- Rational generating series identity for fixed-column shifted Stirling numbers of the second
kind: $\left(\sum_{s=0}^\infty \genfrac{\{}{\}}{0pt}{}{s + q + 1}{q + 1} X^s\right)
\prod_{i=0}^{q} (1 - (i + 1) X) = 1$ in `PowerSeries ℚ`. -/
theorem stirlingSecond_prod_one_sub_eq_one (q : ℕ) :
    (PowerSeries.mk fun s ↦ (Nat.stirlingSecond (s + q + 1) (q + 1) : ℚ)) *
      ∏ i : Fin (q + 1), (1 - PowerSeries.C (i.1 + 1 : ℚ) * PowerSeries.X) = 1 :=
  stirlingSecond_prod_one_sub_eq_one_aux ℚ q

/-- Formal power series $\widehat{C}(X; q, m, \alpha) = \sum_{j=0}^\infty \hat{c}(j, q, m, \alpha)
X^j \in \mathbb{Q}\llbracket X \rrbracket$. -/
@[expose] noncomputable def hatCSeries (q m alpha : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j ↦ (hatC j q m alpha : ℚ)

/-- Definitional unfolding of `hatCSeries`. -/
theorem hatCSeries_def (q m alpha : ℕ) :
    hatCSeries q m alpha = PowerSeries.mk fun j ↦ (hatC j q m alpha : ℚ) :=
  rfl

/-- `j`-th coefficient of `hatCSeries q m alpha`. -/
@[simp]
theorem coeff_hatCSeries (q m alpha j : ℕ) :
    PowerSeries.coeff j (hatCSeries q m alpha) = (hatC j q m alpha : ℚ) :=
  PowerSeries.coeff_mk j _

private lemma rescale_invOneSubPow_mul_one_sub_pow {R : Type*} [CommRing R] (a : R) (d : ℕ) :
    PowerSeries.rescale a (PowerSeries.invOneSubPow R d).val *
        (1 - PowerSeries.C a * PowerSeries.X) ^ d = 1 := by
  have h := congrArg (PowerSeries.rescale a) (PowerSeries.invOneSubPow R d).val_inv
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h
  simpa [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X] using h

/-- Multiplicative inverse identity for `hatCSeries`:
$\widehat{C}(X; q, m, \alpha) \cdot (1 - (\alpha + 1) X)^m \prod_{i=0}^{q} (1 - (i + 1) X) = 1$
in `PowerSeries ℚ`. -/
theorem hatCSeries_mul_prod_eq_one (q m alpha : ℕ) :
    hatCSeries q m alpha *
      ((1 - PowerSeries.C (alpha + 1 : ℚ) * PowerSeries.X) ^ m *
        ∏ i : Fin (q + 1), (1 - PowerSeries.C (i.1 + 1 : ℚ) * PowerSeries.X)) = 1 := by
  cases m with
  | zero =>
    have h0 :
        hatCSeries q 0 alpha =
          PowerSeries.mk fun s ↦ (Nat.stirlingSecond (s + q + 1) (q + 1) : ℚ) := by
      ext j
      simp
    rw [h0, pow_zero, one_mul]
    exact stirlingSecond_prod_one_sub_eq_one q
  | succ k =>
    let A : PowerSeries ℚ :=
      PowerSeries.rescale (alpha + 1 : ℚ) (PowerSeries.invOneSubPow ℚ (k + 1)).val
    let S : PowerSeries ℚ :=
      PowerSeries.mk fun s ↦ (Nat.stirlingSecond (s + q + 1) (q + 1) : ℚ)
    have hsplit : hatCSeries q (k + 1) alpha = S * A := by
      ext j
      rw [coeff_hatCSeries, hatC_pos_m j q (Nat.succ_pos k) alpha, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun s t ↦ PowerSeries.coeff s S * PowerSeries.coeff t A),
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [A, S, PowerSeries.coeff_rescale,
        PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have hch : (k + (j - s)).choose k = (j - s + (k + 1) - 1).choose (j - s) := by
        rw [show j - s + (k + 1) - 1 = j - s + k by omega, add_comm k (j - s),
          Nat.choose_symm_add]
      rw [hch]
      ring
    have hA : A * (1 - PowerSeries.C (alpha + 1 : ℚ) * PowerSeries.X) ^ (k + 1) = 1 :=
      rescale_invOneSubPow_mul_one_sub_pow (alpha + 1 : ℚ) (k + 1)
    have hS : S * ∏ i : Fin (q + 1), (1 - PowerSeries.C (i.1 + 1 : ℚ) * PowerSeries.X) = 1 :=
      stirlingSecond_prod_one_sub_eq_one q
    calc
      hatCSeries q (k + 1) alpha *
          ((1 - PowerSeries.C (alpha + 1 : ℚ) * PowerSeries.X) ^ (k + 1) *
            ∏ i : Fin (q + 1), (1 - PowerSeries.C (i.1 + 1 : ℚ) * PowerSeries.X))
          = (A * (1 - PowerSeries.C (alpha + 1 : ℚ) * PowerSeries.X) ^ (k + 1)) *
              (S * ∏ i : Fin (q + 1), (1 - PowerSeries.C (i.1 + 1 : ℚ) * PowerSeries.X)) := by
            rw [hsplit]
            ring
      _ = 1 := by rw [hA, hS, mul_one]

/-- Product cancellation identity for $\prod_{i=0}^{q} (1 - ((i + 1) + Y) X)^{-(M_i + 1)}$
in `PowerSeries (Polynomial ℚ)`. -/
theorem prod_rescale_invOneSubPow_mul_prod_one_sub_eq_one (q : ℕ) (M : Fin (q + 1) → ℕ) :
    (∏ i : Fin (q + 1),
        PowerSeries.rescale ((i.1 + 1 : Polynomial ℚ) + Polynomial.X)
          (PowerSeries.invOneSubPow (Polynomial ℚ) (M i + 1)).val) *
      (∏ i : Fin (q + 1),
        (1 - PowerSeries.C ((i.1 + 1 : Polynomial ℚ) + Polynomial.X) *
          PowerSeries.X) ^ (M i + 1)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  exact rescale_invOneSubPow_mul_one_sub_pow ((i.1 + 1 : Polynomial ℚ) + Polynomial.X)
    (M i + 1)

private lemma coeff_prod_rescale_invOneSubPow {R : Type*} [CommRing R] (n q : ℕ)
    (a : Fin (q + 1) → R) (M : Fin (q + 1) → ℕ) :
    PowerSeries.coeff n
        (∏ i : Fin (q + 1),
          PowerSeries.rescale (a i) (PowerSeries.invOneSubPow R (M i + 1)).val) =
      ∑ nVec ∈ Finset.Nat.antidiagonalTuple (q + 1) n,
        ∏ i : Fin (q + 1), a i ^ nVec i * (((M i + nVec i).choose (M i) : ℕ) : R) := by
  classical
  rw [PowerSeries.coeff_prod]
  refine Finset.sum_bij (fun (l : Fin (q + 1) →₀ ℕ) _ i ↦ l i) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_finsuppAntidiag] at hl
    exact Finset.Nat.mem_antidiagonalTuple.mpr hl.1
  · intro l₁ _ l₂ _ h
    ext i
    exact congrFun h i
  · intro nVec hn
    refine ⟨Finsupp.equivFunOnFinite.symm nVec, Finset.mem_finsuppAntidiag.mpr ⟨?_, ?_⟩, ?_⟩
    · simpa [Finsupp.equivFunOnFinite] using Finset.Nat.mem_antidiagonalTuple.mp hn
    · exact Finset.subset_univ _
    · rfl
  · intro l _
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_mk]

/-- Bivariate coefficient extraction in `PowerSeries (Polynomial ℚ)` (with outer variable
`Y = Polynomial.X` and inner variable `PowerSeries.X`):
$\bar{c}_l\left(n, q; \prod_{i=0}^{q} (1 + n_i)^{(M_i)}\right)$ equals the coefficient of
$Y^l X^n$ in $\left(\prod_{i=0}^{q} M_i!\right)
\prod_{i=0}^{q} (1 - ((i + 1) + Y) X)^{-(M_i + 1)}$. -/
theorem cBar_risingWeight_eq_extract (l n q : ℕ) (M : Fin (q + 1) → ℕ) :
    cBar l n q
        (fun nVec ↦ ∏ i : Fin (q + 1), ((1 + nVec i).ascFactorial (M i) : ℚ)) =
      (PowerSeries.coeff n
        (PowerSeries.C ((∏ i : Fin (q + 1), (M i).factorial : ℕ) : Polynomial ℚ) *
          ∏ i : Fin (q + 1),
            PowerSeries.rescale ((i.1 + 1 : Polynomial ℚ) + Polynomial.X)
              (PowerSeries.invOneSubPow (Polynomial ℚ) (M i + 1)).val)).coeff l := by
  let a : Fin (q + 1) → Polynomial ℚ := fun i ↦ (i.1 + 1 : Polynomial ℚ) + Polynomial.X
  have hcoeff_n :
      PowerSeries.coeff n
          (PowerSeries.C ((∏ i : Fin (q + 1), (M i).factorial : ℕ) : Polynomial ℚ) *
            ∏ i : Fin (q + 1),
              PowerSeries.rescale (a i)
                (PowerSeries.invOneSubPow (Polynomial ℚ) (M i + 1)).val) =
        ∑ nVec ∈ Finset.Nat.antidiagonalTuple (q + 1) n,
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C
                ((∏ i : Fin (q + 1), ((1 + nVec i).ascFactorial (M i) : ℚ)) *
                  (cCoeff k q nVec : ℚ)) *
              Polynomial.X ^ k := by
    rw [PowerSeries.coeff_C_mul, coeff_prod_rescale_invOneSubPow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun nVec hn ↦ ?_
    have hn_sum : ∑ i : Fin (q + 1), nVec i = n := Finset.Nat.mem_antidiagonalTuple.mp hn
    have hfac :
        ((∏ i : Fin (q + 1), (M i).factorial : ℕ) : Polynomial ℚ) *
            ∏ i : Fin (q + 1),
              a i ^ nVec i * (((M i + nVec i).choose (M i) : ℕ) : Polynomial ℚ) =
          ((∏ i : Fin (q + 1), (1 + nVec i).ascFactorial (M i) : ℕ) : Polynomial ℚ) *
            ∏ i : Fin (q + 1), a i ^ nVec i := by
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hasc : (M i).factorial * (M i + nVec i).choose (M i) =
          (1 + nVec i).ascFactorial (M i) := by
        rw [add_comm 1 (nVec i), add_comm (M i) (nVec i),
          Nat.ascFactorial_eq_factorial_mul_choose]
      have hcast :
          ((M i).factorial : Polynomial ℚ) * ((M i + nVec i).choose (M i) : Polynomial ℚ) =
            ((1 + nVec i).ascFactorial (M i) : Polynomial ℚ) := by
        exact_mod_cast hasc
      rw [← hcast]
      ring
    rw [hfac, ← sum_cCoeff_mul_pow q hn_sum Polynomial.X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [← Nat.cast_prod, Polynomial.C_mul, ← Polynomial.C_eq_natCast]
    ring
  rw [hcoeff_n, Polynomial.finsetSum_coeff]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  by_cases hl : l ≤ n
  · rw [cBar_def]
    refine Finset.sum_congr rfl fun nVec _ ↦ ?_
    rw [Finset.sum_ite_eq]
    have hmem : l ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hl)
    exact (ite_eq_left_iff.mpr fun h ↦ absurd hmem h).symm
  · have hlt : n < l := Nat.lt_of_not_ge hl
    rw [cBar_eq_zero_of_lt q _ hlt]
    symm
    refine Finset.sum_eq_zero fun nVec _ ↦ ?_
    rw [Finset.sum_ite_eq]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mp h) (by omega)

/-- Inverse-equation variant of `cBar_risingWeight_eq_extract`: any series
`F : PowerSeries (Polynomial ℚ)` canceling
$\prod_{i=0}^{q} (1 - ((i + 1) + Y) X)^{M_i + 1}$ extracts the same `cBar` value. -/
theorem cBar_risingWeight_eq_extract_of_mul_eq_one (l n q : ℕ) (M : Fin (q + 1) → ℕ)
    {F : PowerSeries (Polynomial ℚ)}
    (hF : F * ∏ i : Fin (q + 1),
      (1 - PowerSeries.C ((i.1 + 1 : Polynomial ℚ) + Polynomial.X) *
        PowerSeries.X) ^ (M i + 1) = 1) :
    cBar l n q
        (fun nVec ↦ ∏ i : Fin (q + 1), ((1 + nVec i).ascFactorial (M i) : ℚ)) =
      (PowerSeries.coeff n
        (PowerSeries.C
          ((∏ i : Fin (q + 1), (M i).factorial : ℕ) : Polynomial ℚ) * F)).coeff l := by
  let F0 : PowerSeries (Polynomial ℚ) :=
    ∏ i : Fin (q + 1),
      PowerSeries.rescale ((i.1 + 1 : Polynomial ℚ) + Polynomial.X)
        (PowerSeries.invOneSubPow (Polynomial ℚ) (M i + 1)).val
  let D : PowerSeries (Polynomial ℚ) :=
    ∏ i : Fin (q + 1),
      (1 - PowerSeries.C ((i.1 + 1 : Polynomial ℚ) + Polynomial.X) * PowerSeries.X) ^ (M i + 1)
  have hF0 : F0 * D = 1 := prod_rescale_invOneSubPow_mul_prod_one_sub_eq_one q M
  have heq : F = F0 := by
    calc
      F = F * (D * F0) := by rw [mul_comm D F0, hF0, mul_one]
      _ = (F * D) * F0 := by rw [mul_assoc]
      _ = F0 := by rw [hF, one_mul]
  rw [heq]
  exact cBar_risingWeight_eq_extract l n q M

/-- Cleared-denominator variant of `cBar_risingWeight_eq_extract` for `StirlingSecondMulti`:
if $\Phi \cdot \prod_{i=0}^{q} (1 - ((i + 1) + Y) X)^{M_i + 1} = \prod_{i=0}^{q} M_i!$, then
`cBar` equals `(PowerSeries.coeff n Φ).coeff l`. -/
theorem cBar_risingWeight_eq_coeff_of_mul_eq (l n q : ℕ) (M : Fin (q + 1) → ℕ)
    {Φ : PowerSeries (Polynomial ℚ)}
    (hΦ : Φ * ∏ i : Fin (q + 1),
      (1 - PowerSeries.C ((i.1 + 1 : Polynomial ℚ) + Polynomial.X) *
        PowerSeries.X) ^ (M i + 1) =
      PowerSeries.C ((∏ i : Fin (q + 1), (M i).factorial : ℕ) : Polynomial ℚ)) :
    cBar l n q
        (fun nVec ↦ ∏ i : Fin (q + 1), ((1 + nVec i).ascFactorial (M i) : ℚ)) =
      (PowerSeries.coeff n Φ).coeff l := by
  let F0 : PowerSeries (Polynomial ℚ) :=
    ∏ i : Fin (q + 1),
      PowerSeries.rescale ((i.1 + 1 : Polynomial ℚ) + Polynomial.X)
        (PowerSeries.invOneSubPow (Polynomial ℚ) (M i + 1)).val
  let D : PowerSeries (Polynomial ℚ) :=
    ∏ i : Fin (q + 1),
      (1 - PowerSeries.C ((i.1 + 1 : Polynomial ℚ) + Polynomial.X) * PowerSeries.X) ^ (M i + 1)
  have hF0 : F0 * D = 1 := prod_rescale_invOneSubPow_mul_prod_one_sub_eq_one q M
  have heq :
      Φ = PowerSeries.C ((∏ i : Fin (q + 1), (M i).factorial : ℕ) : Polynomial ℚ) * F0 := by
    calc
      Φ = Φ * (D * F0) := by rw [mul_comm D F0, hF0, mul_one]
      _ = (Φ * D) * F0 := by rw [mul_assoc]
      _ = PowerSeries.C ((∏ i : Fin (q + 1), (M i).factorial : ℕ) : Polynomial ℚ) * F0 := by
        rw [hΦ]
  rw [heq]
  exact cBar_risingWeight_eq_extract l n q M

end GeneratingFunctions

/-! ### Main Section 3 identities: `bcsolmod`, NIST `l = 0`, and `albega1b2` -/

section MainIdentities

private lemma coeff_X_pow_mul_rescale_invOneSubPow {R : Type*} [CommRing R] (a : R)
    (d k n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.X ^ d *
          PowerSeries.rescale a (PowerSeries.invOneSubPow R k).val) =
      if d ≤ n then a ^ (n - d) *
        (if k = 0 then (if n = d then 1 else 0)
         else (((k - 1) + (n - d)).choose (k - 1) : R))
      else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hdn : d ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdn h, ite_eq_left_iff.mpr fun h ↦ absurd hdn h]
    rcases eq_or_ne k 0 with rfl | hk
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, PowerSeries.invOneSubPow_zero,
        Units.val_one, map_one, PowerSeries.coeff_one]
      by_cases hnd : n = d
      · subst hnd
        simp
      · have hsub : n - d ≠ 0 := by omega
        simp [hnd, hsub]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, PowerSeries.coeff_rescale,
        PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos R k (Nat.pos_of_ne_zero hk),
        PowerSeries.coeff_mk]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdn, ite_eq_right_iff.mpr fun h ↦ absurd h hdn]

private lemma invOneSubPow_one_pow_mul {R : Type*} [CommRing R] (d k : ℕ) :
    PowerSeries.invOneSubPow R 1 ^ d * PowerSeries.invOneSubPow R k =
      PowerSeries.invOneSubPow R (d + k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc, ih, ← PowerSeries.invOneSubPow_add,
      show 1 + (d + k) = d + 1 + k by omega]

private lemma coeff_subst_X_mul_rescale_invOneSubPow {R : Type*} [CommRing R] (a : R)
    (G : PowerSeries R) (k n : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff n
        (G.subst (PowerSeries.X * PowerSeries.rescale a (PowerSeries.invOneSubPow R 1).val) *
          PowerSeries.rescale a (PowerSeries.invOneSubPow R k).val) =
      ∑ d ∈ Finset.range (n + 1),
        PowerSeries.coeff d G *
          (a ^ (n - d) * (((n + (k - 1)).choose (n - d) : ℕ) : R)) := by
  let U1 : PowerSeries R := PowerSeries.rescale a (PowerSeries.invOneSubPow R 1).val
  let Uk : PowerSeries R := PowerSeries.rescale a (PowerSeries.invOneSubPow R k).val
  let b : PowerSeries R := PowerSeries.X * U1
  have hb0 : PowerSeries.constantCoeff b = 0 := by simp [b]
  have hb_subst : PowerSeries.HasSubst b := PowerSeries.HasSubst.of_constantCoeff_zero' hb0
  have hb_pow : ∀ d e : ℕ, e < d → PowerSeries.coeff e (b ^ d) = 0 := by
    intro d e hed
    have heq : b ^ d = PowerSeries.X ^ d * U1 ^ d := by simp [b, mul_pow]
    rw [heq, PowerSeries.coeff_X_pow_mul', ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun e j ↦ PowerSeries.coeff e (G.subst b) * PowerSeries.coeff j Uk)]
  have hsubst_range : ∀ e ∈ Finset.range (n + 1),
      PowerSeries.coeff e (G.subst b) =
        ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d G * PowerSeries.coeff e (b ^ d) := by
    intro e he
    have hen : e ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    rw [PowerSeries.coeff_subst' hb_subst G e]
    simp_rw [smul_eq_mul]
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnd
    have hlt : e < d := by omega
    exact hd (by simp [hb_pow d e hlt])
  calc
    ∑ e ∈ Finset.range (n + 1),
        PowerSeries.coeff e (G.subst b) * PowerSeries.coeff (n - e) Uk
        = ∑ e ∈ Finset.range (n + 1),
            (∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d G * PowerSeries.coeff e (b ^ d)) *
              PowerSeries.coeff (n - e) Uk := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [hsubst_range e he]
    _ = ∑ d ∈ Finset.range (n + 1),
          PowerSeries.coeff d G *
            ∑ e ∈ Finset.range (n + 1),
              PowerSeries.coeff e (b ^ d) * PowerSeries.coeff (n - e) Uk := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ d ∈ Finset.range (n + 1),
          PowerSeries.coeff d G * PowerSeries.coeff n (b ^ d * Uk) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun e j ↦ PowerSeries.coeff e (b ^ d) * PowerSeries.coeff j Uk)]
    _ = ∑ d ∈ Finset.range (n + 1),
          PowerSeries.coeff d G *
            (a ^ (n - d) * (((n + (k - 1)).choose (n - d) : ℕ) : R)) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          have hmul : b ^ d * Uk =
              PowerSeries.X ^ d *
                PowerSeries.rescale a (PowerSeries.invOneSubPow R (d + k)).val := by
            have hpow : U1 ^ d * Uk =
                PowerSeries.rescale a (PowerSeries.invOneSubPow R (d + k)).val := by
              simp only [U1, Uk, ← map_pow, ← map_mul]
              congr 1
              rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, invOneSubPow_one_pow_mul]
            calc
              b ^ d * Uk = PowerSeries.X ^ d * (U1 ^ d * Uk) := by
                simp only [b, mul_pow, mul_assoc]
              _ = PowerSeries.X ^ d *
                    PowerSeries.rescale a (PowerSeries.invOneSubPow R (d + k)).val := by
                rw [hpow]
          rw [hmul, coeff_X_pow_mul_rescale_invOneSubPow,
            ite_eq_left_iff.mpr fun h ↦ absurd hdn h,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : d + k ≠ 0)]
          have hch : (d + k - 1 + (n - d)).choose (d + k - 1) = (n + (k - 1)).choose (n - d) := by
            have hsum : d + k - 1 + (n - d) = n + (k - 1) := by omega
            rw [Nat.choose_symm_add, hsum]
          rw [hch]

/-- Single rising-factorial identity: for `l ≤ n` and `alpha : Fin (q + 1)`,
$\bar{c}_l(n, q; (1 + n_\alpha)^{(m)}) = m! \binom{n + q + m}{l} \hat{c}(n - l, q, m, \alpha)$. -/
theorem cBar_single_eq {l n : ℕ} (q m : ℕ) (alpha : Fin (q + 1)) (hl : l ≤ n) :
    cBar l n q (fun nVec ↦ (1 + nVec alpha).ascFactorial m) =
      m.factorial * (n + q + m).choose l * hatC (n - l) q m alpha.1 := by
  suffices hrat :
      ((cBar l n q (fun nVec ↦ (1 + nVec alpha).ascFactorial m) : ℕ) : ℚ) =
        ((m.factorial * (n + q + m).choose l * hatC (n - l) q m alpha.1 : ℕ) : ℚ) by
    exact_mod_cast hrat
  let M : Fin (q + 1) → ℕ := fun i ↦ if i = alpha then m else 0
  have hweight :
      cBar l n q (fun nVec ↦ ((1 + nVec alpha).ascFactorial m : ℚ)) =
        cBar l n q
          (fun nVec ↦ ∏ i : Fin (q + 1), ((1 + nVec i).ascFactorial (M i) : ℚ)) := by
    rw [cBar_def, cBar_def]
    refine Finset.sum_congr rfl fun nVec _ ↦ ?_
    have hprod : ∏ i : Fin (q + 1), ((1 + nVec i).ascFactorial (M i) : ℚ) =
        ((1 + nVec alpha).ascFactorial m : ℚ) := by
      rw [Finset.prod_eq_single alpha]
      · simp [M]
      · intro i _ hne
        simp [M, hne]
      · intro h
        exact absurd (Finset.mem_univ alpha) h
    rw [hprod]
  have hcast_lhs :
      ((cBar l n q (fun nVec ↦ (1 + nVec alpha).ascFactorial m) : ℕ) : ℚ) =
        cBar l n q (fun nVec ↦ ((1 + nVec alpha).ascFactorial m : ℚ)) := by
    simp [cBar_def]
  have hM_fac : ∏ i : Fin (q + 1), (M i).factorial = m.factorial := by
    rw [Finset.prod_eq_single alpha]
    · simp [M]
    · intro i _ hne
      simp [M, hne]
    · intro h
      exact absurd (Finset.mem_univ alpha) h
  let Y : Polynomial ℚ := Polynomial.X
  let U1 : PowerSeries (Polynomial ℚ) :=
    PowerSeries.rescale Y (PowerSeries.invOneSubPow (Polynomial ℚ) 1).val
  let Uk : PowerSeries (Polynomial ℚ) :=
    PowerSeries.rescale Y (PowerSeries.invOneSubPow (Polynomial ℚ) (m + q + 1)).val
  let t : PowerSeries (Polynomial ℚ) := PowerSeries.X * U1
  have ht0 : PowerSeries.constantCoeff t = 0 := by simp [t]
  have htsub : PowerSeries.HasSubst t := PowerSeries.HasSubst.of_constantCoeff_zero' ht0
  have hU1 : U1 * (1 - PowerSeries.C Y * PowerSeries.X) = 1 := by
    simpa [U1] using rescale_invOneSubPow_mul_one_sub_pow Y 1
  have hUk : Uk * (1 - PowerSeries.C Y * PowerSeries.X) ^ (m + q + 1) = 1 :=
    rescale_invOneSubPow_mul_one_sub_pow Y (m + q + 1)
  have hlin : ∀ c : ℚ,
      (1 - PowerSeries.C (Polynomial.C c) * t) * (1 - PowerSeries.C Y * PowerSeries.X) =
        1 - PowerSeries.C (Polynomial.C c + Y) * PowerSeries.X := by
    intro c
    calc
      (1 - PowerSeries.C (Polynomial.C c) * t) * (1 - PowerSeries.C Y * PowerSeries.X)
          = (1 - PowerSeries.C Y * PowerSeries.X) -
              PowerSeries.C (Polynomial.C c) *
                (PowerSeries.X * (U1 * (1 - PowerSeries.C Y * PowerSeries.X))) := by
            simp only [t]
            ring
      _ = (1 - PowerSeries.C Y * PowerSeries.X) -
            PowerSeries.C (Polynomial.C c) * PowerSeries.X := by
            rw [hU1, mul_one]
      _ = 1 - PowerSeries.C (Polynomial.C c + Y) * PowerSeries.X := by
            rw [map_add]
            ring
  let G : PowerSeries (Polynomial ℚ) := (hatCSeries q m alpha.1).map Polynomial.C
  have hG_inv :
      G.subst t *
        ((1 - PowerSeries.C (Polynomial.C (alpha.1 + 1 : ℚ)) * t) ^ m *
          ∏ i : Fin (q + 1), (1 - PowerSeries.C (Polynomial.C (i.1 + 1 : ℚ)) * t)) = 1 := by
    have hmap := congrArg (PowerSeries.map Polynomial.C) (hatCSeries_mul_prod_eq_one q m alpha.1)
    simp only [map_mul, map_pow, map_sub, map_one, map_prod, PowerSeries.map_C,
      PowerSeries.map_X] at hmap
    have hsubst := congrArg (PowerSeries.substAlgHom htsub) hmap
    simp only [map_mul, map_pow, map_sub, map_one, map_prod, PowerSeries.coe_substAlgHom,
      PowerSeries.substAlgHom_X, PowerSeries.subst_C] at hsubst
    exact hsubst
  let H : PowerSeries (Polynomial ℚ) := G.subst t * Uk
  have hD_split :
      ∏ i : Fin (q + 1),
          (1 - PowerSeries.C ((i.1 + 1 : Polynomial ℚ) + Y) * PowerSeries.X) ^ (M i + 1) =
        (1 - PowerSeries.C (Polynomial.C (alpha.1 + 1 : ℚ) + Y) * PowerSeries.X) ^ m *
          ∏ i : Fin (q + 1),
            (1 - PowerSeries.C (Polynomial.C (i.1 + 1 : ℚ) + Y) * PowerSeries.X) := by
    have hpow_succ : ∀ i : Fin (q + 1),
        (1 - PowerSeries.C ((i.1 + 1 : Polynomial ℚ) + Y) * PowerSeries.X) ^ (M i + 1) =
          (1 - PowerSeries.C ((i.1 + 1 : Polynomial ℚ) + Y) * PowerSeries.X) ^ M i *
            (1 - PowerSeries.C ((i.1 + 1 : Polynomial ℚ) + Y) * PowerSeries.X) := fun i ↦
      pow_succ _ _
    simp_rw [hpow_succ, Finset.prod_mul_distrib]
    have hsingle :
        ∏ i : Fin (q + 1),
            (1 - PowerSeries.C ((i.1 + 1 : Polynomial ℚ) + Y) * PowerSeries.X) ^ M i =
          (1 - PowerSeries.C (Polynomial.C (alpha.1 + 1 : ℚ) + Y) * PowerSeries.X) ^ m := by
      rw [Finset.prod_eq_single alpha]
      · simp [M, Polynomial.C_add, Polynomial.C_1]
      · intro i _ hne
        simp [M, hne]
      · intro h
        exact absurd (Finset.mem_univ alpha) h
    rw [hsingle]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Polynomial.C_add, Polynomial.C_1]
  have hH_inv :
      H * ∏ i : Fin (q + 1),
          (1 - PowerSeries.C ((i.1 + 1 : Polynomial ℚ) + Y) * PowerSeries.X) ^ (M i + 1) = 1 := by
    rw [hD_split]
    have hprod_lin :
        (1 - PowerSeries.C (Polynomial.C (alpha.1 + 1 : ℚ) + Y) * PowerSeries.X) ^ m *
            ∏ i : Fin (q + 1),
              (1 - PowerSeries.C (Polynomial.C (i.1 + 1 : ℚ) + Y) * PowerSeries.X) =
          ((1 - PowerSeries.C (Polynomial.C (alpha.1 + 1 : ℚ)) * t) ^ m *
              ∏ i : Fin (q + 1), (1 - PowerSeries.C (Polynomial.C (i.1 + 1 : ℚ)) * t)) *
            (1 - PowerSeries.C Y * PowerSeries.X) ^ (m + q + 1) := by
      rw [← hlin (alpha.1 + 1 : ℚ), mul_pow]
      simp_rw [← hlin]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, pow_add, add_assoc]
      ring
    rw [hprod_lin]
    calc
      (G.subst t * Uk) *
          (((1 - PowerSeries.C (Polynomial.C (alpha.1 + 1 : ℚ)) * t) ^ m *
              ∏ i : Fin (q + 1), (1 - PowerSeries.C (Polynomial.C (i.1 + 1 : ℚ)) * t)) *
            (1 - PowerSeries.C Y * PowerSeries.X) ^ (m + q + 1))
          = (G.subst t *
              ((1 - PowerSeries.C (Polynomial.C (alpha.1 + 1 : ℚ)) * t) ^ m *
                ∏ i : Fin (q + 1), (1 - PowerSeries.C (Polynomial.C (i.1 + 1 : ℚ)) * t))) *
              (Uk * (1 - PowerSeries.C Y * PowerSeries.X) ^ (m + q + 1)) := by ring
      _ = 1 := by rw [hG_inv, hUk, mul_one]
  rw [hcast_lhs, hweight, cBar_risingWeight_eq_extract_of_mul_eq_one l n q M hH_inv, hM_fac]
  have hcoeff_H :
      PowerSeries.coeff n H =
        ∑ d ∈ Finset.range (n + 1),
          Polynomial.C ((hatC d q m alpha.1 : ℚ) * ((n + q + m).choose (n - d) : ℚ)) *
            Polynomial.X ^ (n - d) := by
    rw [coeff_subst_X_mul_rescale_invOneSubPow Y G (m + q + 1) n (by omega)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [G, PowerSeries.coeff_map, coeff_hatCSeries, Polynomial.C_mul]
    have hsum : n + (m + q + 1 - 1) = n + q + m := by omega
    rw [hsum]
    simp only [← Polynomial.C_eq_natCast]
    ring
  rw [PowerSeries.coeff_C_mul, hcoeff_H, Finset.mul_sum, Polynomial.finsetSum_coeff]
  have hterm :
      ∑ d ∈ Finset.range (n + 1),
          ((m.factorial : Polynomial ℚ) *
            (Polynomial.C ((hatC d q m alpha.1 : ℚ) * ((n + q + m).choose (n - d) : ℚ)) *
              Polynomial.X ^ (n - d))).coeff l =
        ∑ d ∈ Finset.range (n + 1),
          if n - d = l then
            (m.factorial : ℚ) * (hatC d q m alpha.1 : ℚ) * ((n + q + m).choose (n - d) : ℚ)
          else 0 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hrew :
        (m.factorial : Polynomial ℚ) *
            (Polynomial.C ((hatC d q m alpha.1 : ℚ) * ((n + q + m).choose (n - d) : ℚ)) *
              Polynomial.X ^ (n - d)) =
          Polynomial.C
              ((m.factorial : ℚ) * (hatC d q m alpha.1 : ℚ) * ((n + q + m).choose (n - d) : ℚ)) *
            Polynomial.X ^ (n - d) := by
      rw [← mul_assoc, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul, mul_assoc]
    rw [hrew, Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  rw [hterm, Finset.sum_eq_single (n - l)]
  · have hsub : n - (n - l) = l := Nat.sub_sub_self hl
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h, hsub]
    push_cast
    ring
  · intro d hd _
    have hdn : d ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hnot : n - d ≠ l := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n l))) hnot

/-- Specialization of `cBar_single_eq` at $m = 0$, reducing to `cBar l n q (fun _ ↦ 1)`. -/
theorem cBar_single_zero_eq (l n q : ℕ) (alpha : Fin (q + 1)) :
    cBar l n q (fun nVec ↦ (1 + nVec alpha).ascFactorial 0) =
      cBar l n q (fun _ ↦ (1 : ℕ)) := by
  simp [Nat.ascFactorial_zero]

/-- Specialization of the right-hand side of `cBar_single_eq` at $m = 0$, matching
`cBar_one_eq`. -/
theorem cBar_single_zero_rhs_eq (l n q : ℕ) (alpha : Fin (q + 1)) :
    Nat.factorial 0 * (n + q + 0).choose l * hatC (n - l) q 0 alpha.1 =
      (n + q).choose l * Nat.stirlingSecond (n - l + q + 1) (q + 1) := by
  simp

/-- Vanishing of `cBar l n q (fun nVec ↦ (1 + nVec alpha).ascFactorial m)` when `n < l`. -/
theorem cBar_single_eq_zero_of_lt {l n : ℕ} (q m : ℕ) (alpha : Fin (q + 1)) (hl : n < l) :
    cBar l n q (fun nVec ↦ (1 + nVec alpha).ascFactorial m) = 0 :=
  cBar_eq_zero_of_lt q _ hl

/-- Constant-weight identity: for `l ≤ n`,
$\bar{c}_l(n, q; 1) = \binom{n + q}{l} \genfrac{\{}{\}}{0pt}{}{n - l + q + 1}{q + 1}$. -/
theorem cBar_one_eq {l n : ℕ} (q : ℕ) (hl : l ≤ n) :
    cBar l n q (fun _ ↦ (1 : ℕ)) =
      (n + q).choose l * Nat.stirlingSecond (n - l + q + 1) (q + 1) := by
  have h := cBar_single_eq q 0 ⟨0, Nat.succ_pos q⟩ hl
  simpa [cBar_single_zero_eq] using h

/-- Explicit double-sum identity for `l ≤ n`: expanding $\bar{c}_l(n, q; 1) = \binom{n + q}{l}
\genfrac{\{}{\}}{0pt}{}{n - l + q + 1}{q + 1}$ over `antidiagonalTuple (q + 1) n` and
`antidiagonalTuple (q + 1) l`. -/
theorem cBar_one_eq_double_sum {l n : ℕ} (q : ℕ) (hl : l ≤ n) :
    ∑ nVec ∈ Finset.Nat.antidiagonalTuple (q + 1) n,
        ∑ jVec ∈ Finset.Nat.antidiagonalTuple (q + 1) l,
          ∏ i : Fin (q + 1), (i.1 + 1) ^ (nVec i - jVec i) * (nVec i).choose (jVec i) =
      (n + q).choose l * Nat.stirlingSecond (n - l + q + 1) (q + 1) := by
  have h := cBar_one_eq q hl
  simpa [cBar_def, cCoeff_def] using h

/-- Vanishing of `cBar l n q (fun _ ↦ (1 : ℕ))` when `n < l`. -/
theorem cBar_one_eq_zero_of_lt {l n : ℕ} (q : ℕ) (hl : n < l) :
    cBar l n q (fun _ ↦ (1 : ℕ)) = 0 :=
  cBar_eq_zero_of_lt q _ hl

/-- Constant-weight $l = 0$ specialization for Stirling numbers of the second kind: for
`1 ≤ k` and `k ≤ n`,
$\genfrac{\{}{\}}{0pt}{}{n}{k} =
\sum_{c \in \overline{\Pi}^{(n - k, k)}} \prod_{i=0}^{k - 1} (i + 1)^{c_i}$. -/
theorem stirlingSecond_eq_sum_antidiagonalTuple {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nat.stirlingSecond n k =
      ∑ c ∈ Finset.Nat.antidiagonalTuple k (n - k), ∏ i : Fin k, (i.1 + 1) ^ (c i) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := cBar_one_eq (l := 0) (n := n - (q + 1)) q (Nat.zero_le _)
  have hsub : n - (q + 1) - 0 + q + 1 = n := by omega
  rw [Nat.choose_zero_right, one_mul, hsub] at h
  rw [← h, cBar_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [one_mul, cCoeff_def, Finset.Nat.antidiagonalTuple_zero_right, Finset.sum_singleton]
  simp

/-- Equivalence between `cBar_single_eq` and `risingFactorialWeight` for `lam = 1`. -/
theorem cBar_single_eq_risingFactorialWeight {l n : ℕ} (q m : ℕ) (alpha : Fin (q + 1))
    (hl : l ≤ n) :
    cBar l n q (risingFactorialWeight q 1 (fun _ ↦ alpha) (fun _ ↦ m)) =
      m.factorial * (n + q + m).choose l * hatC (n - l) q m alpha.1 := by
  have hrw : risingFactorialWeight q 1 (fun _ ↦ alpha) (fun _ ↦ m) =
      fun nVec ↦ (1 + nVec alpha).ascFactorial m := by
    ext nVec
    simp [risingFactorialWeight_def]
  rw [hrw]
  exact cBar_single_eq q m alpha hl

end MainIdentities

end Papers.arxiv_2505_21197

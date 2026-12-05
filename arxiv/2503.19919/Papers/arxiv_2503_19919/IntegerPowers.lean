module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Treeby, Edward Wang, "An Extension of
   the Prouhet-Tarry-Escott Problem to Nonnegative, Noninteger Powers", arXiv:2503.19919 (v1),
   https://arxiv.org/abs/2503.19919v1, DOI: https://doi.org/10.1080/00029890.2024.2419799.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Monic

/-!
# Difference Polynomials and Prouhet–Tarry–Escott Identities for Nonnegative Integer Powers

This module formalizes Sections 1 and 2 of David Treeby and Edward Wang's paper
*An Extension of the Prouhet-Tarry-Escott Problem to Nonnegative, Noninteger Powers*
(`arXiv:2503.19919v1`).

Starting from $f_0^j(x) = (x + 1)^j$ and the recurrence
$f_n^j(x) = f_{n-1}^j(x) - f_{n-1}^j(x + 2^{n-1})$, we prove the explicit Thue–Morse signed sum
formula $f_n^j(x) = \sum_{k=1}^{2^n} s_k (x + k)^j$ using `TauCeti.thueMorseSign`, establish the
polynomial degree-reduction lemma for $P(x) - P(x + c)$, prove the degree characterization of
$f_n^j$, and derive the Prouhet–Tarry–Escott equal-power-sum partition and the sixteen-cubes
partition application.

## Main declarations

- `Papers.arxiv_2503_19919.diffPoly`: the recursive difference polynomial $f_n^j \in R[X]$.
- `Papers.arxiv_2503_19919.diffPoly_eq_sum_range`,
  `Papers.arxiv_2503_19919.diffPoly_eq_sum_Icc`: Thue–Morse signed sum representations.
- `Papers.arxiv_2503_19919.degree_sub_comp_X_add_C`,
  `Papers.arxiv_2503_19919.degree_comp_X_add_C_sub`: degree reduction for $P(x) - P(x + c)$.
- `Papers.arxiv_2503_19919.degree_diffPoly_of_le`,
  `Papers.arxiv_2503_19919.natDegree_diffPoly_of_le`,
  `Papers.arxiv_2503_19919.diffPoly_self_isConst_ne_zero`,
  `Papers.arxiv_2503_19919.diffPoly_eq_zero_of_lt`: degree and vanishing theorems for $f_n^j$.
- `Papers.arxiv_2503_19919.prouhet_tarry_escott_consecutive`,
  `Papers.arxiv_2503_19919.sixteen_consecutive_signed_sum_eq_zero`,
  `Papers.arxiv_2503_19919.sixteen_cubes_balanced_partition`: Prouhet–Tarry–Escott and cube
  partition applications.

## Source correspondence

- `monthly.tex` (lines 32–54, Introduction):
  `prouhet_tarry_escott_consecutive`, `sixteen_consecutive_signed_sum_eq_zero`,
  `sixteen_cubes_balanced_partition`.
- `monthly.tex` (lines 63–80, Section 2):
  `diffPoly`, `diffPoly_one_eq`, `diffPoly_two_eq`, `diffPoly_eq_sum_range`,
  `diffPoly_eq_sum_Icc`, `degree_sub_comp_X_add_C`, `degree_comp_X_add_C_sub`.
- `monthly.tex` (`\label{thm1}`, lines 82–85):
  `degree_diffPoly_of_le`, `natDegree_diffPoly_of_le`, `diffPoly_self_isConst_ne_zero`,
  `diffPoly_eq_zero_of_lt`, `diffPoly_four_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_19919

open Polynomial

section DiffPoly

variable {R : Type*} [CommRing R]

/-- The recursive difference polynomial $f_n^j(X) \in R[X]$, defined by $f_0^j(X) = (X + 1)^j$
and $f_{n+1}^j(X) = f_n^j(X) - f_n^j(X + 2^n)$. -/
noncomputable def diffPoly (j : ℕ) : ℕ → R[X]
  | 0 => (X + 1) ^ j
  | n + 1 => diffPoly j n - (diffPoly j n).comp (X + C ((2 : R) ^ n))

/-- Unfolding equation for `diffPoly` at `0`. -/
@[simp]
theorem diffPoly_zero (j : ℕ) : diffPoly (R := R) j 0 = (X + 1) ^ j := by
  rfl

/-- Unfolding recurrence for `diffPoly` at `n + 1`. -/
@[simp]
theorem diffPoly_succ (j n : ℕ) :
    diffPoly (R := R) j (n + 1) =
      diffPoly j n - (diffPoly j n).comp (X + C ((2 : R) ^ n)) := by
  rfl

/-- Explicit expression for $f_1^j(X) = (X + 1)^j - (X + 2)^j$. -/
theorem diffPoly_one_eq (j : ℕ) :
    diffPoly (R := R) j 1 = (X + 1) ^ j - (X + 2) ^ j := by
  rw [diffPoly_succ j 0, diffPoly_zero]
  simp only [pow_zero, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.one_comp, Polynomial.C_1]
  have h11 : (X + (1 : R[X]) + 1) = X + 2 := by ring
  rw [h11]

/-- Explicit expression for $f_2^j(X) = (X + 1)^j - (X + 2)^j - (X + 3)^j + (X + 4)^j$. -/
theorem diffPoly_two_eq (j : ℕ) :
    diffPoly (R := R) j 2 = (X + 1) ^ j - (X + 2) ^ j - (X + 3) ^ j + (X + 4) ^ j := by
  rw [diffPoly_succ j 1, diffPoly_one_eq j]
  have h2_eq : (2 : R[X]) = C (2 : R) := rfl
  have h3_eq : (3 : R[X]) = C (3 : R) := rfl
  have h4_eq : (4 : R[X]) = C (4 : R) := rfl
  rw [h2_eq]
  simp only [pow_one, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.one_comp, Polynomial.C_comp]
  have h21 : X + C (2 : R) + 1 = X + 3 := by
    rw [← C_1, add_assoc, ← C_add, h3_eq]
    congr 2
    norm_num
  have h22 : X + C (2 : R) + C (2 : R) = X + 4 := by
    rw [add_assoc, ← C_add, h4_eq]
    congr 2
    norm_num
  rw [h21, h22]
  ring

/-- Pointwise recurrence for evaluating `diffPoly`. -/
theorem eval_diffPoly_succ (j n : ℕ) (x : R) :
    (diffPoly (R := R) j (n + 1)).eval x =
      (diffPoly j n).eval x - (diffPoly j n).eval (x + (2 : R) ^ n) := by
  simp [Polynomial.eval_comp]

/-- Explicit Thue–Morse signed sum representation of $f_n^j(X)$ indexed over `Finset.range (2^n)`:
$f_n^j(X) = \sum_{r=0}^{2^n - 1} \varepsilon_{\mathrm{TM}}(r) (X + r + 1)^j$. -/
theorem diffPoly_eq_sum_range (j n : ℕ) :
    diffPoly (R := R) j n =
      ∑ r ∈ Finset.range (2 ^ n),
        C (TauCeti.thueMorseSign r : R) * (X + C ((r + 1 : ℕ) : R)) ^ j := by
  induction n with
  | zero =>
    rw [diffPoly_zero, pow_zero, Finset.range_one, Finset.sum_singleton,
      TauCeti.thueMorseSign_zero]
    simp
  | succ n ih =>
    rw [diffPoly_succ, ih, pow_succ', two_mul, Finset.sum_range_add, Polynomial.sum_comp]
    have hcomp :
        ∑ r ∈ Finset.range (2 ^ n),
            (C (TauCeti.thueMorseSign r : R) * (X + C ((r + 1 : ℕ) : R)) ^ j).comp
              (X + C ((2 : R) ^ n)) =
          ∑ r ∈ Finset.range (2 ^ n),
            C (TauCeti.thueMorseSign r : R) * (X + C ((2 ^ n + r + 1 : ℕ) : R)) ^ j := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.add_comp, Polynomial.X_comp]
      have heq :
          (X + C ((2 : R) ^ n) + C ((r + 1 : ℕ) : R) : R[X]) =
            X + C ((2 ^ n + r + 1 : ℕ) : R) := by
        rw [add_assoc, ← C_add]
        congr 2
        push_cast
        ring
      rw [heq]
    rw [hcomp, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' : r < 2 ^ n := Finset.mem_range.mp hr
    rw [TauCeti.thueMorseSign_two_pow_add hr', Int.cast_neg, map_neg, neg_mul]

/-- Explicit Thue–Morse signed sum representation of $f_n^j(X)$ indexed over `Finset.Icc 1 (2^n)`:
$f_n^j(X) = \sum_{k=1}^{2^n} s_k (X + k)^j$ where $s_k = \varepsilon_{\mathrm{TM}}(k - 1)$. -/
theorem diffPoly_eq_sum_Icc (j n : ℕ) :
    diffPoly (R := R) j n =
      ∑ k ∈ Finset.Icc 1 (2 ^ n),
        C (TauCeti.thueMorseSign (k - 1) : R) * (X + C (k : R)) ^ j := by
  rw [diffPoly_eq_sum_range]
  symm
  refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro r hr
    rw [Finset.mem_range] at hr
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    refine ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    congr 3
    rw [Nat.sub_add_cancel hk.1]

/-- Evaluation of $f_n^j$ at $x \in R$ as a `Finset.range (2^n)` Thue–Morse signed sum. -/
theorem eval_diffPoly_eq_sum_range (j n : ℕ) (x : R) :
    (diffPoly (R := R) j n).eval x =
      ∑ r ∈ Finset.range (2 ^ n),
        (TauCeti.thueMorseSign r : R) * (x + ((r + 1 : ℕ) : R)) ^ j := by
  rw [diffPoly_eq_sum_range, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp

/-- Evaluation of $f_n^j$ at $x \in R$ as a `Finset.Icc 1 (2^n)` Thue–Morse signed sum. -/
theorem eval_diffPoly_eq_sum_Icc (j n : ℕ) (x : R) :
    (diffPoly (R := R) j n).eval x =
      ∑ k ∈ Finset.Icc 1 (2 ^ n),
        (TauCeti.thueMorseSign (k - 1) : R) * (x + (k : R)) ^ j := by
  rw [diffPoly_eq_sum_Icc, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

end DiffPoly

section DegreeReduction

variable {R : Type*} [CommRing R]

/-- If `p` has natural degree `0`, shifting by `c` annihilates the difference `p - p(X + c)`. -/
theorem sub_comp_X_add_C_eq_zero_of_natDegree_eq_zero {p : R[X]} (hp : p.natDegree = 0)
    (c : R) :
    p - p.comp (X + C c) = 0 := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hp, Polynomial.C_comp, sub_self]

/-- All coefficients of `p - p.comp (X + C c)` at indices `m ≥ p.natDegree` vanish. -/
theorem coeff_sub_comp_X_add_C_ge (p : R[X]) (c : R) {m : ℕ} (hm : p.natDegree ≤ m) :
    (p - p.comp (X + C c)).coeff m = 0 := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · rw [sub_comp_X_add_C_eq_zero_of_natDegree_eq_zero h0, Polynomial.coeff_zero]
  · nontriviality R
    rw [Polynomial.coeff_sub]
    have hdeg_le : (p.comp (X + C c)).natDegree ≤ p.natDegree := by
      have h1 := Polynomial.natDegree_comp_le (p := p) (q := X + C c)
      rw [Polynomial.natDegree_X_add_C, mul_one] at h1
      exact h1
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have hcoeff : (p.comp (X + C c)).coeff p.natDegree = p.coeff p.natDegree := by
        nth_rw 1 [p.as_sum_range_C_mul_X_pow]
        rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff, Finset.sum_eq_single p.natDegree]
        · simp [Polynomial.coeff_X_add_C_pow]
        · intro i hi _
          have hilt : i < p.natDegree := by
            have := Finset.mem_range.mp hi
            omega
          simp [Polynomial.coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hilt]
        · simp
      rw [hcoeff, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_le.trans_lt hlt), sub_zero]

/-- For `1 ≤ p.natDegree`, the `(p.natDegree - 1)`-th coefficient of `p - p.comp (X + C c)`
equals `-(p.leadingCoeff * p.natDegree * c)`. -/
theorem coeff_sub_comp_X_add_C_pred {p : R[X]} (hp : 1 ≤ p.natDegree) (c : R) :
    (p - p.comp (X + C c)).coeff (p.natDegree - 1) =
      -(p.leadingCoeff * (p.natDegree : R) * c) := by
  let d := p.natDegree
  have hd : 1 ≤ d := hp
  have hcomp_coeff :
      (p.comp (X + C c)).coeff (d - 1) =
        p.coeff (d - 1) + p.leadingCoeff * (d : R) * c := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [Polynomial.sum_comp, Polynomial.finsetSum_coeff, Finset.sum_range_succ]
    have htop :
        ((C (p.coeff d) * X ^ d).comp (X + C c)).coeff (d - 1) =
          p.leadingCoeff * (d : R) * c := by
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
      have hsub : d - (d - 1) = 1 := by omega
      have hch : d.choose (d - 1) = d := by
        rw [← Nat.choose_symm (by omega), hsub, Nat.choose_one_right]
      rw [hsub, pow_one, hch, ← Polynomial.leadingCoeff]
      ring
    have hprev :
        (∑ i ∈ Finset.range d, ((C (p.coeff i) * X ^ i).comp (X + C c)).coeff (d - 1)) =
          p.coeff (d - 1) := by
      rw [Finset.sum_eq_single (d - 1)]
      · simp [Polynomial.coeff_X_add_C_pow]
      · intro i hi _
        have hilt : i < d - 1 := by
          have := Finset.mem_range.mp hi
          omega
        simp [Polynomial.coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hilt]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    rw [htop, hprev, add_comm]
  rw [Polynomial.coeff_sub, hcomp_coeff]
  ring

section DomainCharZero

variable [IsDomain R] [CharZero R]

/-- Over a characteristic-zero integral domain, subtracting `p(X + c)` (`c ≠ 0`) from a
polynomial `p` of positive natural degree `d ≥ 1` reduces the degree by `1`. -/
theorem natDegree_sub_comp_X_add_C {p : R[X]} (hp : 1 ≤ p.natDegree) {c : R} (hc : c ≠ 0) :
    (p - p.comp (X + C c)).natDegree = p.natDegree - 1 := by
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hp
    omega
  have hne : (p - p.comp (X + C c)).coeff (p.natDegree - 1) ≠ 0 := by
    rw [coeff_sub_comp_X_add_C_pred hp c, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0)
      (Nat.cast_ne_zero.mpr (by omega))) hc
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ hne
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  exact coeff_sub_comp_X_add_C_ge p c (by omega)

/-- Under the hypotheses of `natDegree_sub_comp_X_add_C`, `p - p.comp (X + C c)` is nonzero. -/
theorem sub_comp_X_add_C_ne_zero {p : R[X]} (hp : 1 ≤ p.natDegree) {c : R} (hc : c ≠ 0) :
    p - p.comp (X + C c) ≠ 0 := by
  intro h0
  have hne : (p - p.comp (X + C c)).coeff (p.natDegree - 1) ≠ 0 := by
    rw [coeff_sub_comp_X_add_C_pred hp c, neg_ne_zero]
    have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
    exact mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0)
      (Nat.cast_ne_zero.mpr (by omega))) hc
  rw [h0, Polynomial.coeff_zero] at hne
  exact hne rfl

/-- Degree reduction for `p - p.comp (X + C c)` in `WithBot ℕ`. -/
theorem degree_sub_comp_X_add_C {p : R[X]} (hp : 1 ≤ p.natDegree) {c : R} (hc : c ≠ 0) :
    (p - p.comp (X + C c)).degree = ↑(p.natDegree - 1) := by
  rw [Polynomial.degree_eq_natDegree (sub_comp_X_add_C_ne_zero hp hc),
    natDegree_sub_comp_X_add_C hp hc]

/-- Degree reduction for `p.comp (X + C c) - p` in `WithBot ℕ`. -/
theorem degree_comp_X_add_C_sub {p : R[X]} (hp : 1 ≤ p.natDegree) {c : R} (hc : c ≠ 0) :
    (p.comp (X + C c) - p).degree = ↑(p.natDegree - 1) := by
  rw [← neg_sub p (p.comp (X + C c)), Polynomial.degree_neg]
  exact degree_sub_comp_X_add_C hp hc

end DomainCharZero

end DegreeReduction

section Theorem1

section DomainCharZero

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- For `n ≤ j`, `diffPoly (R := R) j n` has natural degree `j - n` and is nonzero. -/
theorem natDegree_diffPoly_of_le_and_ne_zero {j n : ℕ} (hn : n ≤ j) :
    (diffPoly (R := R) j n).natDegree = j - n ∧ diffPoly (R := R) j n ≠ 0 := by
  induction n with
  | zero =>
    have hmonic : ((X + C (1 : R)) ^ j).Monic := (Polynomial.monic_X_add_C (1 : R)).pow j
    have hdeg : ((X + C (1 : R)) ^ j).natDegree = j := by
      rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C (1 : R)),
        Polynomial.natDegree_X_add_C, mul_one]
    simp only [diffPoly_zero, ← C_1]
    exact ⟨hdeg, hmonic.ne_zero⟩
  | succ n ih =>
    obtain ⟨hdeg_n, _⟩ := ih (Nat.le_of_succ_le hn)
    have hpos : 1 ≤ (diffPoly (R := R) j n).natDegree := by omega
    have hc : ((2 : R) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    rw [diffPoly_succ]
    refine ⟨?_, sub_comp_X_add_C_ne_zero hpos hc⟩
    rw [natDegree_sub_comp_X_add_C hpos hc, hdeg_n]
    omega

/-- For `n ≤ j`, the natural degree of $f_n^j$ is $j - n$. -/
theorem natDegree_diffPoly_of_le {j n : ℕ} (hn : n ≤ j) :
    (diffPoly (R := R) j n).natDegree = j - n :=
  (natDegree_diffPoly_of_le_and_ne_zero hn).1

/-- For `n ≤ j`, $f_n^j$ is nonzero. -/
theorem diffPoly_ne_zero_of_le {j n : ℕ} (hn : n ≤ j) :
    diffPoly (R := R) j n ≠ 0 :=
  (natDegree_diffPoly_of_le_and_ne_zero hn).2

/-- For `n ≤ j`, the degree of $f_n^j$ in `WithBot ℕ` is $j - n$. -/
theorem degree_diffPoly_of_le {j n : ℕ} (hn : n ≤ j) :
    (diffPoly (R := R) j n).degree = ↑(j - n) := by
  rw [Polynomial.degree_eq_natDegree (diffPoly_ne_zero_of_le hn), natDegree_diffPoly_of_le hn]

/-- $f_j^j$ is a nonzero constant polynomial. -/
theorem diffPoly_self_isConst_ne_zero (j : ℕ) :
    ∃ c : R, c ≠ 0 ∧ diffPoly (R := R) j j = C c := by
  have hdeg : (diffPoly (R := R) j j).natDegree = 0 := by
    rw [natDegree_diffPoly_of_le le_rfl, Nat.sub_self]
  have hne : diffPoly (R := R) j j ≠ 0 := diffPoly_ne_zero_of_le le_rfl
  refine ⟨(diffPoly (R := R) j j).coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero hdeg⟩
  intro hc0
  apply hne
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, hc0, map_zero]

/-- For $j < n$, $f_n^j$ is the zero polynomial (proved via the constant-polynomial step at
`n = j`). -/
theorem diffPoly_eq_zero_of_lt {j n : ℕ} (hn : j < n) :
    diffPoly (R := R) j n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  induction k with
  | zero =>
    obtain ⟨c, _, hc⟩ := diffPoly_self_isConst_ne_zero (R := R) j
    rw [add_zero, diffPoly_succ, hc, Polynomial.C_comp, sub_self]
  | succ k ih =>
    have ih' : diffPoly (R := R) j (j + k + 1) = 0 := ih (by omega)
    rw [show j + (k + 1) + 1 = (j + k + 1) + 1 by omega, diffPoly_succ, ih',
      Polynomial.zero_comp, sub_zero]

end DomainCharZero

/-- Over an arbitrary commutative ring `R`, $f_n^j = 0$ whenever $j < n$. -/
theorem diffPoly_eq_zero_of_lt_commRing {R : Type*} [CommRing R] {j n : ℕ} (hn : j < n) :
    diffPoly (R := R) j n = 0 := by
  rw [diffPoly_eq_sum_range]
  have h := TauCeti.sum_thueMorseSign_mul_add_pow_eq_zero (X + 1 : R[X]) (1 : R[X]) hn
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_intCast, map_natCast C (r + 1), Nat.cast_add, Nat.cast_one]
  ring

/-- Evaluating $f_n^j$ at any $x \in R$ gives `0` whenever $j < n$. -/
theorem eval_diffPoly_eq_zero_of_lt {R : Type*} [CommRing R] {j n : ℕ} (hn : j < n) (x : R) :
    (diffPoly (R := R) j n).eval x = 0 := by
  rw [diffPoly_eq_zero_of_lt_commRing hn, Polynomial.eval_zero]

/-- For $n = 4$, $f_4^0, f_4^1, f_4^2, f_4^3$ are all the zero polynomial. -/
theorem diffPoly_four_eq_zero {R : Type*} [CommRing R] {j : ℕ} (hj : j < 4) :
    diffPoly (R := R) j 4 = 0 :=
  diffPoly_eq_zero_of_lt_commRing hj

end Theorem1

section Applications

/-- **Prouhet–Tarry–Escott partition for $2^n$ consecutive ring elements**: partitioning
`{1, …, 2^n}` by the Thue–Morse parity into `S₁` (`thueMorse (k - 1) = false`) and `S₂`
(`thueMorse (k - 1) = true`) equalizes all $j$-th power sums of `a + k` for $j < n$. -/
theorem prouhet_tarry_escott_consecutive {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    let S₁ := (Finset.Icc 1 (2 ^ n)).filter (fun k ↦ !TauCeti.thueMorse (k - 1))
    let S₂ := (Finset.Icc 1 (2 ^ n)).filter (fun k ↦ TauCeti.thueMorse (k - 1))
    Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Finset.Icc 1 (2 ^ n) ∧
      ∀ j < n, ∑ k ∈ S₁, (a + (k : R)) ^ j = ∑ k ∈ S₂, (a + (k : R)) ^ j := by
  intro S₁ S₂
  refine ⟨?_, ?_, fun j hj ↦ ?_⟩
  · rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [S₁, S₂, Finset.mem_filter] at hk₁ hk₂
    have hk₁' : TauCeti.thueMorse (k - 1) = false := by simpa using hk₁.2
    exact Bool.false_ne_true (hk₁'.symm.trans hk₂.2)
  · ext k
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hk
      by_cases htm : TauCeti.thueMorse (k - 1) = true
      · exact Or.inr ⟨hk, htm⟩
      · exact Or.inl ⟨hk, by simp [htm]⟩
  · have hzero : (diffPoly (R := R) j n).eval a = 0 := eval_diffPoly_eq_zero_of_lt hj a
    rw [eval_diffPoly_eq_sum_Icc] at hzero
    rw [← sub_eq_zero, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hzero
    rw [TauCeti.thueMorseSign_def]
    cases TauCeti.thueMorse (k - 1) <;> simp

/-- For sixteen consecutive elements `x + 1, …, x + 16` (`n = 4`), the Thue–Morse signed sum
of `j`-th powers vanishes for `j = 0, 1, 2, 3`. -/
theorem sixteen_consecutive_signed_sum_eq_zero {R : Type*} [CommRing R] (x : R)
    {j : ℕ} (hj : j < 4) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 16,
      (TauCeti.thueMorseSign (k - 1) : R) * (x + (k : R)) ^ j = 0 := by
  have h := eval_diffPoly_eq_zero_of_lt (R := R) hj x
  rw [eval_diffPoly_eq_sum_Icc] at h
  simpa using h

/-- **Sixteen-cubes balanced partition**: any sixteen cubes with consecutive side lengths
`a + 1, …, a + 16` (`a : ℕ`) can be partitioned into two disjoint sets `S₁` and `S₂` with
identical cardinality, total side length, total surface area (`6 s²`), and total volume (`s³`). -/
theorem sixteen_cubes_balanced_partition (a : ℕ) :
    ∃ S₁ S₂ : Finset ℕ,
      Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Finset.Icc 1 16 ∧
        S₁.card = S₂.card ∧
        (∑ k ∈ S₁, (a + k)) = ∑ k ∈ S₂, (a + k) ∧
        (∑ k ∈ S₁, 6 * (a + k) ^ 2) = ∑ k ∈ S₂, 6 * (a + k) ^ 2 ∧
        (∑ k ∈ S₁, (a + k) ^ 3) = ∑ k ∈ S₂, (a + k) ^ 3 := by
  let S₁ := (Finset.Icc 1 16).filter (fun k ↦ !TauCeti.thueMorse (k - 1))
  let S₂ := (Finset.Icc 1 16).filter (fun k ↦ TauCeti.thueMorse (k - 1))
  have hpte := prouhet_tarry_escott_consecutive (R := ℤ) (a : ℤ) 4
  dsimp only at hpte
  have h0 : (∑ k ∈ S₁, ((a + k : ℕ) : ℤ) ^ 0) = ∑ k ∈ S₂, ((a + k : ℕ) : ℤ) ^ 0 := by
    simpa [S₁, S₂, Nat.cast_add] using hpte.2.2 0 (by omega)
  have h1 : (∑ k ∈ S₁, ((a + k : ℕ) : ℤ) ^ 1) = ∑ k ∈ S₂, ((a + k : ℕ) : ℤ) ^ 1 := by
    simpa [S₁, S₂, Nat.cast_add] using hpte.2.2 1 (by omega)
  have h2 : (∑ k ∈ S₁, ((a + k : ℕ) : ℤ) ^ 2) = ∑ k ∈ S₂, ((a + k : ℕ) : ℤ) ^ 2 := by
    simpa [S₁, S₂, Nat.cast_add] using hpte.2.2 2 (by omega)
  have h3 : (∑ k ∈ S₁, ((a + k : ℕ) : ℤ) ^ 3) = ∑ k ∈ S₂, ((a + k : ℕ) : ℤ) ^ 3 := by
    simpa [S₁, S₂, Nat.cast_add] using hpte.2.2 3 (by omega)
  have hcard : S₁.card = S₂.card := by
    apply Nat.cast_injective (R := ℤ)
    simpa using h0
  have hlen : (∑ k ∈ S₁, (a + k)) = ∑ k ∈ S₂, (a + k) := by
    apply Nat.cast_injective (R := ℤ)
    simpa using h1
  have harea : (∑ k ∈ S₁, 6 * (a + k) ^ 2) = ∑ k ∈ S₂, 6 * (a + k) ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    push_cast
    simp only [← Finset.mul_sum]
    have h2' : (∑ x ∈ S₁, ((a : ℤ) + (x : ℤ)) ^ 2) =
        ∑ x ∈ S₂, ((a : ℤ) + (x : ℤ)) ^ 2 := by
      simpa using h2
    rw [h2']
  have hvol : (∑ k ∈ S₁, (a + k) ^ 3) = ∑ k ∈ S₂, (a + k) ^ 3 := by
    apply Nat.cast_injective (R := ℤ)
    simpa using h3
  exact ⟨S₁, S₂, by simpa [S₁, S₂] using hpte.1, by simpa [S₁, S₂] using hpte.2.1,
    hcard, hlen, harea, hvol⟩

/-- Concrete non-vacuity check for `diffPoly_self_isConst_ne_zero`: $f_2^2 = 4 \ne 0$
over $\mathbb{Z}$. -/
theorem diffPoly_two_two_eq_C : diffPoly (R := ℤ) 2 2 = C 4 := by
  have h4 : (4 : ℤ[X]) = C 4 := rfl
  rw [diffPoly_two_eq, ← h4]
  ring

end Applications

end Papers.arxiv_2503_19919

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333 (v1),
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08333.AlmostTransitive
public import Papers.arxiv_2511_08333.Basic
public import Papers.arxiv_2511_08333.PowerSums

import Mathlib.Data.Nat.Choose.Sum

/-!
# Almost-Transitive Tournaments: Walk-Polynomial Power Sums

Formalization of the polynomial structure, degree bounds, and leading coefficients of the walk
polynomial power sums $\mathsf{p}_k(\mathrm{Walk}_{T_t, d})$ for almost-transitive tournaments
$T_t$ (`arXiv:2511.08333v1`, Lemma 6.6) under standard Lean axioms, together with a
counterexample showing the necessity of $k \le d$.

## Main declarations

- `Papers.«arxiv-2511.08333».almostTransitiveWalkPowerPoly`,
  `Papers.«arxiv-2511.08333».almostTransitiveWalkPowerPoly_zero`,
  `Papers.«arxiv-2511.08333».almostTransitiveWalkPowerPoly_succ`,
  `Papers.«arxiv-2511.08333».eval_almostTransitiveWalkPowerPoly`: Newton-recursive polynomial
  in $t$ representing $\mathsf{p}_k(\mathrm{Walk}_{T_t, d})$ for $1 \le k \le d$.
- `Papers.«arxiv-2511.08333».almostTransitiveWalkPowerPoly_one`,
  `Papers.«arxiv-2511.08333».almostTransitiveWalkPowerPoly_two`,
  `Papers.«arxiv-2511.08333».almostTransitiveWalkPowerPoly_three`: explicit formulas for
  $k = 1, 2, 3$.
- `Papers.«arxiv-2511.08333».natDegree_almostTransitiveWalkPowerPoly_even_le`,
  `Papers.«arxiv-2511.08333».natDegree_and_leadingCoeff_almostTransitiveWalkPowerPoly_odd`,
  `Papers.«arxiv-2511.08333».lem_pWalk_poly`,
  `Papers.«arxiv-2511.08333».intPolyPowerSum_walkPoly_almostTransitive_poly`: degree bounds and
  leading-coefficient formulas for $k \ge 3$ and $1 \le k \le d$ (`\label{lem:pWalk}`).
- `Papers.«arxiv-2511.08333».pWalk_counterexample_k_gt_d`: counterexample at $d = 3, k = 4$
  showing that the degree bound fails when $k > d$.

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - Section 6.4 (`paper.tex:1334-1423`, `\label{lem:pWalk}`).

## Formalization notes

- `lem:pWalk` (`paper.tex:1337`) states the polynomial identity and degree bounds for all
  $k \in \mathbb{N}$ without requiring $1 \le k \le d$; `pWalk_counterexample_k_gt_d` shows
  this fails at $d = 3, k = 4$. The inductive statement at `paper.tex:1351` also omits the
  minus sign in $-2k / (k - 2)!$ present at `paper.tex:1342, 1392, 1501`. See
  `## Formalization Notes` in `Papers/arxiv-2511.08333/README.md`.
-/

public section

namespace Papers.arxiv_2511_08333

open Polynomial Matrix Finset BigOperators

/-! ### Newton-recursive walk power-sum polynomial and small-index evaluations -/

/-- Explicit rational polynomial in $t$ giving the walk-polynomial power sum
$\mathsf{p}_k(\mathrm{Walk}_{T_t, d})$ for $1 \le k \le d$, defined via Newton's identity from
`almostTransitiveWalkCoeffPoly` (with `0 ↦ 0` as a guard value off $1 \le k \le d$). -/
noncomputable def almostTransitiveWalkPowerPoly : ℕ → ℚ[X]
  | 0 => 0
  | k + 1 =>
    -((∑ i ∈ Icc 1 k,
        almostTransitiveWalkCoeffPoly i * almostTransitiveWalkPowerPoly (k + 1 - max 1 i)) +
      C ((k + 1 : ℕ) : ℚ) * almostTransitiveWalkCoeffPoly (k + 1))
termination_by k => k
decreasing_by omega

@[simp]
theorem almostTransitiveWalkPowerPoly_zero : almostTransitiveWalkPowerPoly 0 = 0 := by
  rw [almostTransitiveWalkPowerPoly]

/-- Newton recursion step for `almostTransitiveWalkPowerPoly` at $k + 1$. -/
theorem almostTransitiveWalkPowerPoly_succ (k : ℕ) :
    almostTransitiveWalkPowerPoly (k + 1) =
      -((∑ i ∈ Icc 1 k,
          almostTransitiveWalkCoeffPoly i * almostTransitiveWalkPowerPoly (k + 1 - i)) +
        C ((k + 1 : ℕ) : ℚ) * almostTransitiveWalkCoeffPoly (k + 1)) := by
  conv_lhs => rw [almostTransitiveWalkPowerPoly]
  congr 2
  exact sum_congr rfl fun i hi ↦ by rw [Nat.max_eq_right (mem_Icc.mp hi).1]

/-- Evaluation identity for `almostTransitiveWalkPowerPoly`: whenever $1 \le k \le d$, evaluating
`almostTransitiveWalkPowerPoly k` at $t \in \mathbb{N}$ equals
$\mathsf{p}_k(\mathrm{Walk}_{T_t, d})$. -/
theorem eval_almostTransitiveWalkPowerPoly {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) (t : ℕ) :
    (almostTransitiveWalkPowerPoly k).eval (t : ℚ) =
      (intPolyPowerSum (walkPoly (almostTransitiveTournament t) d) k : ℚ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hmon := monic_walkPoly (almostTransitiveTournament t) d
    rw [almostTransitiveWalkPowerPoly_succ,
      intPolyPowerSum_monic_newton hmon (Nat.succ_pos m)]
    simp only [eval_neg, eval_add, eval_finsetSum, eval_mul, eval_C, Int.cast_neg,
      Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    have hsum :
        ∑ i ∈ Icc 1 m,
            (almostTransitiveWalkCoeffPoly i).eval (t : ℚ) *
              (almostTransitiveWalkPowerPoly (m + 1 - i)).eval (t : ℚ) =
          ∑ i ∈ Icc 1 m,
            ((polyTopCoeff (walkPoly (almostTransitiveTournament t) d) i : ℤ) : ℚ) *
              (intPolyPowerSum (walkPoly (almostTransitiveTournament t) d) (m + 1 - i) : ℚ) :=
      sum_congr rfl fun i hi ↦ by
        rw [mem_Icc] at hi
        rw [eval_almostTransitiveWalkCoeffPoly (d := d) (k := i) hi.1 (by omega) t,
          ih (m + 1 - i) (by omega) (by omega) (by omega)]
    rw [hsum, eval_almostTransitiveWalkCoeffPoly (d := d) (k := m + 1) (Nat.succ_pos m) hkd t]
    have hsub1 : m.succ - 1 = m := by omega
    have hsucc : m.succ = m + 1 := rfl
    rw [hsub1, hsucc]

private theorem ratPoly_eq_of_natCast_eval_eq {p q : ℚ[X]}
    (h : ∀ t : ℕ, p.eval (t : ℚ) = q.eval (t : ℚ)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro x ⟨t, rfl⟩
  exact h t

private theorem finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  change (lcoeff ℚ n) (∑ i ∈ s, f i) = ∑ i ∈ s, (lcoeff ℚ n) (f i)
  exact map_sum (lcoeff ℚ n) f s

private theorem almostTransitiveWalkCoeffPoly_two_eq :
    almostTransitiveWalkCoeffPoly 2 =
      C (1 / 2 : ℚ) * X ^ 2 + C (3 / 2 : ℚ) * X + 1 := by
  rw [almostTransitiveWalkCoeffPoly_two]
  refine ratPoly_eq_of_natCast_eval_eq fun t ↦ ?_
  have hnat : ((t + 2 : ℕ) : ℚ) = (t : ℚ) + 2 := by push_cast; ring
  have hch : 2 * ((t + 2).choose 2 : ℚ) = ((t : ℚ) + 2) * ((t : ℚ) + 1) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose (t + 2) 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one] at hdesc
    have hq : ((2 : ℕ).factorial : ℚ) * ((t + 2).choose 2 : ℚ) =
        ((t + 1 : ℕ) : ℚ) * ((t + 2 : ℕ) : ℚ) := by
      exact_mod_cast hdesc.symm
    push_cast at hq
    norm_num [Nat.factorial] at hq
    linarith
  simp only [eval_comp, eval_add, eval_X, eval_C, ← hnat, eval_binomPoly_natCast, eval_mul,
    eval_pow, eval_one]
  linarith

private theorem walkCoeffTop3Approx_deg {k : ℕ} (hk : 3 ≤ k) :
    (binomPoly k + 2 * binomPoly (k - 1) + binomPoly (k - 2) +
      C ((2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ)) * X ^ (k - 2)).natDegree = k := by
  have hlt :
      (2 * binomPoly (k - 1) + binomPoly (k - 2) +
        C ((2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ)) * X ^ (k - 2)).degree <
          (binomPoly k).degree := by
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (degree_mul_le _ _).trans_lt ?_
        rw [← map_ofNat C 2, degree_C two_ne_zero, zero_add,
          degree_eq_natDegree (binomPoly_ne_zero _), degree_eq_natDegree (binomPoly_ne_zero _),
          natDegree_binomPoly, natDegree_binomPoly, Nat.cast_lt]
        omega
      · rw [degree_eq_natDegree (binomPoly_ne_zero _), degree_eq_natDegree (binomPoly_ne_zero _),
          natDegree_binomPoly, natDegree_binomPoly, Nat.cast_lt]
        omega
    · refine (degree_mul_le _ _).trans_lt ?_
      have hC : (C ((2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ))).degree ≤ 0 := degree_C_le
      have hX : (X ^ (k - 2) : ℚ[X]).degree ≤ ((k - 2 : ℕ) : WithBot ℕ) := by simp
      calc
        _ ≤ (0 : WithBot ℕ) + ((k - 2 : ℕ) : WithBot ℕ) := add_le_add hC hX
        _ < ((k : ℕ) : WithBot ℕ) := by rw [zero_add, Nat.cast_lt]; omega
        _ = (binomPoly k).degree := by
            rw [degree_eq_natDegree (binomPoly_ne_zero _), natDegree_binomPoly]
  rw [show binomPoly k + 2 * binomPoly (k - 1) + binomPoly (k - 2) +
      C ((2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ)) * X ^ (k - 2) =
    binomPoly k + (2 * binomPoly (k - 1) + binomPoly (k - 2) +
      C ((2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ)) * X ^ (k - 2)) by ring,
    natDegree_add_eq_left_of_degree_lt hlt, natDegree_binomPoly]

private theorem walkSum_almostTransitive_zero_two :
    walkSum ((almostTransitiveTournament 0).adjMatrix ℤ) 2 = 0 := by
  classical
  rw [walkSum_eq_sum, pow_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem almostTransitiveWalkCoeffPoly_three_eq :
    almostTransitiveWalkCoeffPoly 3 =
      binomPoly 3 + 2 * binomPoly 2 + 3 * binomPoly 1 := by
  set P := almostTransitiveWalkCoeffPoly 3
  set Q : ℚ[X] := binomPoly 3 + 2 * binomPoly 2 + 3 * binomPoly 1
  have hQ_eq :
      Q = binomPoly 3 + 2 * binomPoly (3 - 1) + binomPoly (3 - 2) +
        C ((2 : ℚ) ^ (3 - 2) / ((3 - 2).factorial : ℚ)) * X ^ (3 - 2) := by
    simp only [Q, Nat.reduceSub, pow_one, Nat.factorial_one, Nat.cast_one, div_one, binomPoly_one,
      map_ofNat]
    ring
  have hPdeg : P.natDegree = 3 := natDegree_almostTransitiveWalkCoeffPoly (by omega)
  have hQdeg : Q.natDegree = 3 := by
    rw [hQ_eq]
    exact walkCoeffTop3Approx_deg (by omega)
  have hdiff_coeff : ∀ m : ℕ, 1 ≤ m → (P - Q).coeff m = 0 := by
    intro m hm
    by_cases hm3 : m ≤ 3
    · have hi_mem : 3 - m ∈ ({0, 1, 2} : Finset ℕ) := by
        simp only [mem_insert, mem_singleton]
        omega
      have htop := polyTopCoeff_almostTransitiveWalkCoeffPoly_top3 (k := 3) (by omega) hi_mem
      rw [← hQ_eq] at htop
      rw [polyTopCoeff_of_le (by rw [hPdeg]; omega), polyTopCoeff_of_le (by rw [hQdeg]; omega),
        hPdeg, hQdeg, show 3 - (3 - m) = m by omega] at htop
      rw [coeff_sub, htop, sub_self]
    · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
  have hdiff_deg : (P - Q).natDegree ≤ 0 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ hdiff_coeff N (by omega)
  have hconst : P - Q = C ((P - Q).coeff 0) := eq_C_of_natDegree_le_zero hdiff_deg
  have heval0 : (P - Q).eval ((0 : ℕ) : ℚ) = 0 := by
    have hP0 : P.eval ((0 : ℕ) : ℚ) = 0 := by
      have he := eval_almostTransitiveWalkCoeffPoly (d := 3) (k := 3) (by omega) (le_refl 3) 0
      rw [polyTopCoeff_walkPoly _ (by omega) (le_refl 3), walkSum_almostTransitive_zero_two,
        Int.cast_zero] at he
      exact he
    have hQ0 : Q.eval ((0 : ℕ) : ℚ) = 0 := by
      simp only [Q, eval_add, eval_mul, eval_ofNat, eval_binomPoly_natCast]
      norm_num
    rw [eval_sub, hP0, hQ0, sub_zero]
  rw [hconst, eval_C] at heval0
  rw [heval0, map_zero] at hconst
  exact sub_eq_zero.mp hconst

private theorem almostTransitiveWalkCoeffPoly_three_poly :
    almostTransitiveWalkCoeffPoly 3 =
      C (1 / 6 : ℚ) * X ^ 3 + C (1 / 2 : ℚ) * X ^ 2 + C (7 / 3 : ℚ) * X := by
  rw [almostTransitiveWalkCoeffPoly_three_eq]
  refine ratPoly_eq_of_natCast_eval_eq fun t ↦ ?_
  have hch2 : 2 * (t.choose 2 : ℚ) = (t : ℚ) * ((t : ℚ) - 1) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose t 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one] at hdesc
    have hq : ((2 : ℕ).factorial : ℚ) * (t.choose 2 : ℚ) = ((t - 1 : ℕ) : ℚ) * (t : ℚ) := by
      exact_mod_cast hdesc.symm
    rcases t with _ | t
    · simp
    · simp only [Nat.factorial, Nat.mul_one, Nat.add_sub_cancel] at hq
      push_cast at hq ⊢
      linarith
  have hch3 : 6 * (t.choose 3 : ℚ) = (t : ℚ) * ((t : ℚ) - 1) * ((t : ℚ) - 2) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose t 3
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at hdesc
    have hq : ((3 : ℕ).factorial : ℚ) * (t.choose 3 : ℚ) =
        ((t - 2 : ℕ) : ℚ) * (((t - 1 : ℕ) : ℚ) * (t : ℚ)) := by
      exact_mod_cast hdesc.symm
    rcases t with _ | _ | t
    · simp
    · norm_num [Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]
    · simp only [Nat.factorial, Nat.mul_one] at hq
      push_cast at hq ⊢
      linarith
  simp only [eval_add, eval_mul, eval_ofNat, eval_binomPoly_natCast, eval_C, eval_pow, eval_X,
    Nat.choose_one_right]
  linarith

/-- Explicit formula $\mathsf{p}_1(\mathrm{Walk}_{T_t, d}) = -t - 2$. -/
@[simp]
theorem almostTransitiveWalkPowerPoly_one : almostTransitiveWalkPowerPoly 1 = -X - C 2 := by
  refine ratPoly_eq_of_natCast_eval_eq fun t ↦ ?_
  rw [almostTransitiveWalkPowerPoly_succ 0]
  simp [almostTransitiveWalkCoeffPoly_one]
  ring

/-- Explicit formula $\mathsf{p}_2(\mathrm{Walk}_{T_t, d}) = t + 2$. -/
@[simp]
theorem almostTransitiveWalkPowerPoly_two : almostTransitiveWalkPowerPoly 2 = X + C 2 := by
  refine ratPoly_eq_of_natCast_eval_eq fun t ↦ ?_
  rw [almostTransitiveWalkPowerPoly_succ 1, Icc_self, sum_singleton,
    almostTransitiveWalkCoeffPoly_one, almostTransitiveWalkPowerPoly_one,
    almostTransitiveWalkCoeffPoly_two_eq]
  simp
  ring

/-- Explicit formula $\mathsf{p}_3(\mathrm{Walk}_{T_t, d}) = -7t - 2$. -/
@[simp]
theorem almostTransitiveWalkPowerPoly_three :
    almostTransitiveWalkPowerPoly 3 = -C 7 * X - C 2 := by
  refine ratPoly_eq_of_natCast_eval_eq fun t ↦ ?_
  rw [almostTransitiveWalkPowerPoly_succ 2]
  have hIcc : Icc 1 2 = ({1, 2} : Finset ℕ) := by
    ext i; simp only [mem_Icc, mem_insert, mem_singleton]; omega
  rw [hIcc, sum_pair (by decide), almostTransitiveWalkCoeffPoly_one,
    almostTransitiveWalkCoeffPoly_two_eq, almostTransitiveWalkPowerPoly_one,
    almostTransitiveWalkPowerPoly_two, almostTransitiveWalkCoeffPoly_three_poly]
  simp
  ring

/-! ### Top coefficients of `almostTransitiveWalkCoeffPoly` and falling factorials -/

private theorem descPochhammer_succ_topCoeff (k i : ℕ) (hk : 1 ≤ k) (hi : 1 ≤ i) :
    polyTopCoeff (descPochhammer ℚ k) i =
      polyTopCoeff (descPochhammer ℚ (k - 1)) i -
        ((k - 1 : ℕ) : ℚ) * polyTopCoeff (descPochhammer ℚ (k - 1)) (i - 1) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk_eq]
  rw [descPochhammer_succ_right, show (X - ↑(k - 1) : ℚ[X]) = X - C ((k - 1 : ℕ) : ℚ) by simp]
  have hm1 : (descPochhammer ℚ (k - 1)).Monic := monic_descPochhammer ℚ (k - 1)
  have hm2 : (X - C ((k - 1 : ℕ) : ℚ) : ℚ[X]).Monic := monic_X_sub_C _
  have hdeg : (descPochhammer ℚ (k - 1) * (X - C ((k - 1 : ℕ) : ℚ))).natDegree =
      (descPochhammer ℚ (k - 1)).natDegree + (X - C ((k - 1 : ℕ) : ℚ)).natDegree :=
    hm1.natDegree_mul hm2
  rw [polyTopCoeff_mul_of_natDegree_add hdeg]
  have h0 : polyTopCoeff (X - C ((k - 1 : ℕ) : ℚ)) 0 = 1 := polyTopCoeff_monic_zero hm2
  have h1 : polyTopCoeff (X - C ((k - 1 : ℕ) : ℚ)) 1 = -((k - 1 : ℕ) : ℚ) := by
    rw [polyTopCoeff_of_le (by rw [natDegree_X_sub_C]), natDegree_X_sub_C]
    simp
  have hgt : ∀ j : ℕ, 2 ≤ j → polyTopCoeff (X - C ((k - 1 : ℕ) : ℚ)) j = 0 := fun j hj ↦
    polyTopCoeff_of_gt (by rw [natDegree_X_sub_C]; omega)
  have hrange : range (i + 1) = insert i (insert (i - 1) (range (i - 1))) := by
    ext j; simp only [mem_range, mem_insert]; omega
  rw [hrange, sum_insert (by simp; omega), sum_insert (by simp)]
  have htail :
      ∑ j ∈ range (i - 1),
          polyTopCoeff (descPochhammer ℚ (k - 1)) j *
            polyTopCoeff (X - C ((k - 1 : ℕ) : ℚ)) (i - j) = 0 :=
    sum_eq_zero fun j hj ↦ by
      rw [mem_range] at hj
      rw [hgt (i - j) (by omega), mul_zero]
  rw [htail, add_zero, Nat.sub_self, show i - (i - 1) = 1 by omega, h0, h1]
  ring

private theorem polyTopCoeff_binomPoly (m j : ℕ) :
    polyTopCoeff (binomPoly m) j =
      polyTopCoeff (descPochhammer ℚ m) j / (m.factorial : ℚ) := by
  have hm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [binomPoly_def]
  by_cases hj : j ≤ m
  · rw [polyTopCoeff_of_le (by rw [natDegree_C_mul (inv_ne_zero hm),
      descPochhammer_natDegree]; exact hj),
      polyTopCoeff_of_le (by rw [descPochhammer_natDegree]; exact hj),
      natDegree_C_mul (inv_ne_zero hm), descPochhammer_natDegree, coeff_C_mul,
      div_eq_inv_mul]
  · rw [polyTopCoeff_of_gt (by rw [natDegree_C_mul (inv_ne_zero hm),
      descPochhammer_natDegree]; omega),
      polyTopCoeff_of_gt (by rw [descPochhammer_natDegree]; omega), zero_div]

private theorem walkCoeff_coeff_top0 {k : ℕ} (hk : 1 ≤ k) :
    (almostTransitiveWalkCoeffPoly k).coeff k = ((k.factorial : ℕ) : ℚ)⁻¹ := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
  · simp [almostTransitiveWalkCoeffPoly_one]
  · rw [almostTransitiveWalkCoeffPoly_two_eq]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    norm_num
  · have htop := polyTopCoeff_almostTransitiveWalkCoeffPoly_top3 hk3
      (by simp : (0 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
    have hdeg := natDegree_almostTransitiveWalkCoeffPoly hk
    have hQ_deg := walkCoeffTop3Approx_deg hk3
    rw [polyTopCoeff_zero_right, ← coeff_natDegree, hdeg] at htop
    rw [polyTopCoeff_zero_right, ← coeff_natDegree, hQ_deg] at htop
    rw [htop]
    have hlt1 : (2 * binomPoly (k - 1)).natDegree < k := by
      refine (natDegree_mul_le).trans_lt ?_
      rw [← map_ofNat C 2, natDegree_C, zero_add, natDegree_binomPoly]
      omega
    have hlt2 : (binomPoly (k - 2)).natDegree < k := by rw [natDegree_binomPoly]; omega
    have hlt3 : (C ((2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ)) * X ^ (k - 2)).natDegree < k :=
      (natDegree_C_mul_le _ _).trans_lt (by simp; omega)
    simp only [coeff_add, coeff_eq_zero_of_natDegree_lt hlt1,
      coeff_eq_zero_of_natDegree_lt hlt2, coeff_eq_zero_of_natDegree_lt hlt3, add_zero]
    have hb := coeff_natDegree (p := binomPoly k)
    rw [natDegree_binomPoly, leadingCoeff_binomPoly] at hb
    exact hb

private theorem walkCoeff_coeff_top1 {k : ℕ} (hk : 1 ≤ k) :
    (almostTransitiveWalkCoeffPoly k).coeff (k - 1) =
      polyTopCoeff (descPochhammer ℚ k) 1 / (k.factorial : ℚ) +
        2 / ((k - 1).factorial : ℚ) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
  · simp [almostTransitiveWalkCoeffPoly_one, polyTopCoeff_of_le]
  · rw [almostTransitiveWalkCoeffPoly_two_eq]
    have hp1 : polyTopCoeff (descPochhammer ℚ 2) 1 = -1 := by
      rw [descPochhammer_succ_topCoeff 2 1 (by omega) (by omega)]
      simp [polyTopCoeff_of_le]
    rw [hp1]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
    norm_num [Nat.factorial]
  · have htop := polyTopCoeff_almostTransitiveWalkCoeffPoly_top3 hk3
      (by simp : (1 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
    have hdeg := natDegree_almostTransitiveWalkCoeffPoly hk
    have hQ_deg := walkCoeffTop3Approx_deg hk3
    rw [polyTopCoeff_of_le (by rw [hdeg]; omega), hdeg] at htop
    rw [polyTopCoeff_of_le (by rw [hQ_deg]; omega), hQ_deg] at htop
    rw [htop]
    have hc1 : (binomPoly k).coeff (k - 1) =
        polyTopCoeff (descPochhammer ℚ k) 1 / (k.factorial : ℚ) := by
      rw [← polyTopCoeff_binomPoly, polyTopCoeff_of_le (by rw [natDegree_binomPoly]; omega),
        natDegree_binomPoly]
    have hc2 : (2 * binomPoly (k - 1)).coeff (k - 1) = 2 / ((k - 1).factorial : ℚ) := by
      have hb := coeff_natDegree (p := binomPoly (k - 1))
      rw [natDegree_binomPoly, leadingCoeff_binomPoly] at hb
      rw [← map_ofNat C 2, coeff_C_mul, hb, div_eq_mul_inv]
    have hlt3 : (binomPoly (k - 2)).natDegree < k - 1 := by rw [natDegree_binomPoly]; omega
    have hlt4 : (C ((2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ)) * X ^ (k - 2)).natDegree <
        k - 1 := (natDegree_C_mul_le _ _).trans_lt (by simp; omega)
    simp only [coeff_add, hc1, hc2, coeff_eq_zero_of_natDegree_lt hlt3,
      coeff_eq_zero_of_natDegree_lt hlt4, add_zero]

private theorem walkCoeff_coeff_top2 {k : ℕ} (hk : 3 ≤ k) :
    (almostTransitiveWalkCoeffPoly k).coeff (k - 2) =
      polyTopCoeff (descPochhammer ℚ k) 2 / (k.factorial : ℚ) +
        2 * polyTopCoeff (descPochhammer ℚ (k - 1)) 1 / ((k - 1).factorial : ℚ) +
        ((2 : ℚ) ^ (k - 2) + 1) / ((k - 2).factorial : ℚ) := by
  have htop := polyTopCoeff_almostTransitiveWalkCoeffPoly_top3 hk
    (by simp : (2 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
  have hdeg := natDegree_almostTransitiveWalkCoeffPoly (by omega : 1 ≤ k)
  have hQ_deg := walkCoeffTop3Approx_deg hk
  rw [polyTopCoeff_of_le (by rw [hdeg]; omega), hdeg] at htop
  rw [polyTopCoeff_of_le (by rw [hQ_deg]; omega), hQ_deg] at htop
  rw [htop]
  have hc1 : (binomPoly k).coeff (k - 2) =
      polyTopCoeff (descPochhammer ℚ k) 2 / (k.factorial : ℚ) := by
    rw [← polyTopCoeff_binomPoly, polyTopCoeff_of_le (by rw [natDegree_binomPoly]; omega),
      natDegree_binomPoly]
  have hc2 : (2 * binomPoly (k - 1)).coeff (k - 2) =
      2 * polyTopCoeff (descPochhammer ℚ (k - 1)) 1 / ((k - 1).factorial : ℚ) := by
    rw [← map_ofNat C 2, coeff_C_mul, mul_div_assoc, ← polyTopCoeff_binomPoly,
      polyTopCoeff_of_le (by rw [natDegree_binomPoly]; omega), natDegree_binomPoly,
      show k - 1 - 1 = k - 2 by omega]
  have hc3 : (binomPoly (k - 2)).coeff (k - 2) = (((k - 2).factorial : ℕ) : ℚ)⁻¹ := by
    have hb := coeff_natDegree (p := binomPoly (k - 2))
    rw [natDegree_binomPoly, leadingCoeff_binomPoly] at hb
    exact hb
  have hc4 : (C ((2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ)) * X ^ (k - 2)).coeff (k - 2) =
      (2 : ℚ) ^ (k - 2) / ((k - 2).factorial : ℚ) := by
    simp
  simp only [coeff_add, hc1, hc2, hc3, hc4]
  ring

/-! ### Key alternating binomial/factorial sum -/

private theorem sum_filter_odd_sub_choose {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ∑ i ∈ (range (m + 1)).filter (fun i ↦ Odd (k - i)), (m.choose i : ℚ) =
      (2 : ℚ) ^ (m - 1) := by
  have hadd : ∑ i ∈ range (m + 1), (m.choose i : ℚ) = (2 : ℚ) ^ m := by
    have h := add_pow (1 : ℚ) 1 m
    simpa [one_add_one_eq_two] using h.symm
  have halt : ∑ i ∈ range (m + 1), (-1 : ℚ) ^ i * (m.choose i : ℚ) = 0 := by
    have h := add_pow (-1 : ℚ) 1 m
    have hm0 : m ≠ 0 := by omega
    simp only [neg_add_cancel, zero_pow hm0, one_pow, mul_one] at h
    exact h.symm
  have hmul2 :
      2 * ∑ i ∈ (range (m + 1)).filter (fun i ↦ Odd (k - i)), (m.choose i : ℚ) =
        ∑ i ∈ range (m + 1), (1 - (-1 : ℚ) ^ (k - i)) * (m.choose i : ℚ) := by
    rw [mul_sum, Finset.sum_filter]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hodd : Odd (k - i)
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h), hodd.neg_one_pow]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd),
        (Nat.not_odd_iff_even.mp hodd).neg_one_pow]
      ring
  have hsplit :
      ∑ i ∈ range (m + 1), (1 - (-1 : ℚ) ^ (k - i)) * (m.choose i : ℚ) =
        (∑ i ∈ range (m + 1), (m.choose i : ℚ)) -
          (-1 : ℚ) ^ k * ∑ i ∈ range (m + 1), (-1 : ℚ) ^ i * (m.choose i : ℚ) := by
    simp_rw [sub_mul, one_mul]
    rw [sum_sub_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    rw [mem_range] at hi
    have hik : i ≤ k := by omega
    have hpow : (-1 : ℚ) ^ (k - i) = (-1 : ℚ) ^ k * (-1 : ℚ) ^ i := by
      have hsq : (-1 : ℚ) ^ i * (-1 : ℚ) ^ i = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        (-1 : ℚ) ^ (k - i) = (-1 : ℚ) ^ (k - i) * ((-1 : ℚ) ^ i * (-1 : ℚ) ^ i) := by
          rw [hsq, mul_one]
        _ = (-1 : ℚ) ^ (k - i + i) * (-1 : ℚ) ^ i := by rw [← mul_assoc, ← pow_add]
        _ = (-1 : ℚ) ^ k * (-1 : ℚ) ^ i := by rw [Nat.sub_add_cancel hik]
    rw [hpow, mul_assoc]
  have hp : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  rw [hadd, halt, mul_zero, sub_zero, hp] at hsplit
  linarith

private theorem sum_odd_shift_factorial_term {k i : ℕ} (hk : 4 ≤ k) (hik : i ≤ k - 4) :
    2 * ((k - i : ℕ) : ℚ) / (((k - i - 2).factorial : ℕ) * (i.factorial : ℕ) : ℚ) =
      2 * ((k - 3).choose i : ℚ) / ((k - 3).factorial : ℚ) +
        4 * ((k - 2).choose i : ℚ) / ((k - 2).factorial : ℚ) := by
  have hfac : ((k - i - 2).factorial : ℚ) =
      ((k - i - 2 : ℕ) : ℚ) * ((k - 3 - i).factorial : ℚ) := by
    have hnat : (k - i - 2).factorial = (k - i - 2) * (k - 3 - i).factorial := by
      rw [show k - i - 2 = (k - 3 - i) + 1 by omega, Nat.factorial_succ]
    exact_mod_cast hnat
  have hch3 : ((k - 3).choose i : ℚ) * (i.factorial : ℚ) * ((k - 3 - i).factorial : ℚ) =
      ((k - 3).factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ k - 3)
  have hch2 : ((k - 2).choose i : ℚ) * (i.factorial : ℚ) * ((k - 2 - i).factorial : ℚ) =
      ((k - 2).factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ k - 2)
  have hif : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3f : ((k - 3 - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2f : ((k - 2 - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hch3_ne : ((k - 3).choose i : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hch2_ne : ((k - 2).choose i : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hsub3 : k - 2 - i = k - i - 2 := by omega
  rw [hsub3] at hch2
  have hk_eq : ((k - i : ℕ) : ℚ) = ((k - i - 2 : ℕ) : ℚ) + 2 := by
    have : k - i = (k - i - 2) + 2 := by omega
    exact_mod_cast this
  have hdiv1 :
      2 * ((k - i - 2 : ℕ) : ℚ) / (((k - i - 2).factorial : ℕ) * (i.factorial : ℕ) : ℚ) =
        2 * ((k - 3).choose i : ℚ) / ((k - 3).factorial : ℚ) := by
    have hpos : ((k - i - 2 : ℕ) : ℚ) ≠ 0 := by
      have : 1 ≤ k - i - 2 := by omega
      positivity
    rw [hfac, ← hch3]
    field_simp [hpos, hif, h3f, hch3_ne]
  have hdiv2 :
      4 / (((k - i - 2).factorial : ℕ) * (i.factorial : ℕ) : ℚ) =
        4 * ((k - 2).choose i : ℚ) / ((k - 2).factorial : ℚ) := by
    rw [← hch2]
    field_simp [hif, h2f, hch2_ne]
  rw [hk_eq, mul_add, add_div, hdiv1]
  norm_num [hdiv2]

private theorem filter_odd_sub_range_k3 {k : ℕ} (hk : 4 ≤ k) :
    (range (k - 3 + 1)).filter (fun i ↦ Odd (k - i)) =
      insert (k - 3)
        (if Odd k then insert 0 ((Icc 1 (k - 4)).filter (fun i ↦ Odd (k - i)))
        else (Icc 1 (k - 4)).filter (fun i ↦ Odd (k - i))) := by
  have h3_odd : Odd (k - (k - 3)) := by rw [show k - (k - 3) = 3 by omega]; decide
  by_cases hodd : Odd k
  · simp only [hodd, ↓reduceIte]
    ext i
    simp only [mem_filter, mem_range, mem_insert, mem_Icc]
    constructor
    · rintro ⟨hi, hki⟩
      rcases (by omega : i = 0 ∨ i = k - 3 ∨ (1 ≤ i ∧ i ≤ k - 4)) with rfl | rfl | hmid
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hmid, hki⟩)
    · rintro (rfl | rfl | ⟨hmid, hki⟩)
      · exact ⟨by omega, h3_odd⟩
      · exact ⟨by omega, by simpa using hodd⟩
      · exact ⟨by omega, hki⟩
  · simp only [hodd, ↓reduceIte]
    ext i
    simp only [mem_filter, mem_range, mem_insert, mem_Icc]
    constructor
    · rintro ⟨hi, hki⟩
      rcases (by omega : i = 0 ∨ i = k - 3 ∨ (1 ≤ i ∧ i ≤ k - 4)) with rfl | rfl | hmid
      · exact absurd (by simpa using hki) hodd
      · exact Or.inl rfl
      · exact Or.inr ⟨hmid, hki⟩
    · rintro (rfl | ⟨hmid, hki⟩)
      · exact ⟨by omega, h3_odd⟩
      · exact ⟨by omega, hki⟩

private theorem filter_odd_sub_range_k2 {k : ℕ} (hk : 4 ≤ k) :
    (range (k - 2 + 1)).filter (fun i ↦ Odd (k - i)) =
      (range (k - 3 + 1)).filter (fun i ↦ Odd (k - i)) := by
  have h2_even : ¬ Odd (k - (k - 2)) := by rw [show k - (k - 2) = 2 by omega]; decide
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hi, hki⟩
    refine ⟨?_, hki⟩
    by_cases heq : i = k - 2
    · subst heq; exact absurd hki h2_even
    · omega
  · rintro ⟨hi, hki⟩
    exact ⟨by omega, hki⟩

private theorem sum_odd_shift_factorial_eq {k : ℕ} (hk : 4 ≤ k) :
    ∑ i ∈ (Icc 1 (k - 4)).filter (fun i ↦ Odd (k - i)),
        2 * ((k - i : ℕ) : ℚ) / (((k - i - 2).factorial : ℕ) * (i.factorial : ℕ) : ℚ) =
      (2 : ℚ) ^ (k - 3) / ((k - 3).factorial : ℚ) +
        (2 : ℚ) ^ (k - 1) / ((k - 2).factorial : ℚ) -
        6 / ((k - 3).factorial : ℚ) -
        (if Even k then 0 else 2 * (k : ℚ) / ((k - 2).factorial : ℚ)) := by
  have hk3f : ((k - 3).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk2f : ((k - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm : ∀ i ∈ (Icc 1 (k - 4)).filter (fun i ↦ Odd (k - i)),
      2 * ((k - i : ℕ) : ℚ) / (((k - i - 2).factorial : ℕ) * (i.factorial : ℕ) : ℚ) =
        2 * ((k - 3).choose i : ℚ) / ((k - 3).factorial : ℚ) +
          4 * ((k - 2).choose i : ℚ) / ((k - 2).factorial : ℚ) := fun i hi ↦ by
    rw [mem_filter, mem_Icc] at hi
    exact sum_odd_shift_factorial_term hk hi.1.2
  rw [sum_congr rfl hterm, sum_add_distrib]
  have hsum3 :
      ∑ i ∈ (Icc 1 (k - 4)).filter (fun i ↦ Odd (k - i)),
          2 * ((k - 3).choose i : ℚ) / ((k - 3).factorial : ℚ) =
        2 / ((k - 3).factorial : ℚ) *
          ∑ i ∈ (Icc 1 (k - 4)).filter (fun i ↦ Odd (k - i)), ((k - 3).choose i : ℚ) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ by ring
  have hsum2 :
      ∑ i ∈ (Icc 1 (k - 4)).filter (fun i ↦ Odd (k - i)),
          4 * ((k - 2).choose i : ℚ) / ((k - 2).factorial : ℚ) =
        4 / ((k - 2).factorial : ℚ) *
          ∑ i ∈ (Icc 1 (k - 4)).filter (fun i ↦ Odd (k - i)), ((k - 2).choose i : ℚ) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ by ring
  have hbin3 := sum_filter_odd_sub_choose (k := k) (m := k - 3) (by omega) (by omega)
  have hbin2 := sum_filter_odd_sub_choose (k := k) (m := k - 2) (by omega) (by omega)
  rw [filter_odd_sub_range_k3 hk] at hbin3
  rw [filter_odd_sub_range_k2 hk, filter_odd_sub_range_k3 hk] at hbin2
  have hk2_eq : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hfac_rel : ((k - 2).factorial : ℚ) = ((k : ℚ) - 2) * ((k - 3).factorial : ℚ) := by
    have hnat : (k - 2).factorial = (k - 2) * (k - 3).factorial := by
      rw [show k - 2 = (k - 3) + 1 by omega, Nat.factorial_succ]
    have hq : ((k - 2).factorial : ℚ) = ((k - 2 : ℕ) : ℚ) * ((k - 3).factorial : ℚ) := by
      exact_mod_cast hnat
    rwa [hk2_eq] at hq
  have hch_k3 : ((k - 2).choose (k - 3) : ℚ) = (k : ℚ) - 2 := by
    rw [show k - 3 = (k - 2) - 1 by omega, Nat.choose_symm (by omega : 1 ≤ k - 2),
      Nat.choose_one_right]
    exact hk2_eq
  have hp3 : (2 : ℚ) ^ (k - 3) = 2 * (2 : ℚ) ^ (k - 3 - 1) := by
    conv_lhs => rw [show k - 3 = (k - 3 - 1) + 1 by omega, pow_succ']
  have hp2 : (2 : ℚ) ^ (k - 1) = 4 * (2 : ℚ) ^ (k - 2 - 1) := by
    conv_lhs => rw [show k - 1 = (k - 2 - 1) + 2 by omega, pow_add]
    ring
  rw [hsum3, hsum2]
  by_cases heven : Even k
  · have hnodd : ¬ Odd k := Nat.not_odd_iff_even.mpr heven
    simp only [hnodd, ↓reduceIte, heven] at hbin3 hbin2 ⊢
    rw [sum_insert (by simp; omega), Nat.choose_self, Nat.cast_one] at hbin3
    rw [sum_insert (by simp; omega), hch_k3] at hbin2
    have h3 : ∑ i ∈ (Icc 1 (k - 4)).filter (fun i ↦ Odd (k - i)), ((k - 3).choose i : ℚ) =
        (2 : ℚ) ^ (k - 3 - 1) - 1 := by linarith
    have h2 : ∑ i ∈ (Icc 1 (k - 4)).filter (fun i ↦ Odd (k - i)), ((k - 2).choose i : ℚ) =
        (2 : ℚ) ^ (k - 2 - 1) - ((k : ℚ) - 2) := by linarith
    rw [h3, h2, hp3, hp2]
    field_simp [hk3f, hk2f]
    rw [hfac_rel]
    ring
  · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
    simp only [hodd, ↓reduceIte, heven] at hbin3 hbin2 ⊢
    rw [sum_insert (by simp; omega), sum_insert (by simp), Nat.choose_self,
      Nat.choose_zero_right, Nat.cast_one] at hbin3
    rw [sum_insert (by simp; omega), sum_insert (by simp), hch_k3,
      Nat.choose_zero_right, Nat.cast_one] at hbin2
    have h3 : ∑ i ∈ (Icc 1 (k - 4)).filter (fun i ↦ Odd (k - i)), ((k - 3).choose i : ℚ) =
        (2 : ℚ) ^ (k - 3 - 1) - 2 := by linarith
    have h2 : ∑ i ∈ (Icc 1 (k - 4)).filter (fun i ↦ Odd (k - i)), ((k - 2).choose i : ℚ) =
        (2 : ℚ) ^ (k - 2 - 1) - ((k : ℚ) - 1) := by linarith
    rw [h3, h2, hp3, hp2]
    field_simp [hk3f, hk2f]
    rw [hfac_rel]
    ring

/-! ### Main degree and leading-coefficient induction -/

private theorem coeff_mul_linear {f : ℚ[X]} {a b : ℚ} {m : ℕ} (hm : 1 ≤ m) :
    (f * (C a * X + C b)).coeff m = a * f.coeff (m - 1) + b * f.coeff m := by
  have hm_eq : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm_eq]
  rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_X, coeff_mul_C, coeff_mul_C, ← hm_eq]
  ring

private theorem walkPowerPoly_top4_coeff_k_sub_2 {k : ℕ} (hk : 4 ≤ k) :
    (C (k : ℚ) * almostTransitiveWalkCoeffPoly k +
        almostTransitiveWalkCoeffPoly (k - 1) * almostTransitiveWalkPowerPoly 1 +
        almostTransitiveWalkCoeffPoly (k - 2) * almostTransitiveWalkPowerPoly 2 +
        almostTransitiveWalkCoeffPoly (k - 3) * almostTransitiveWalkPowerPoly 3).coeff (k - 2) =
      (2 : ℚ) ^ (k - 3) / ((k - 3).factorial : ℚ) +
        (2 : ℚ) ^ (k - 1) / ((k - 2).factorial : ℚ) -
        6 / ((k - 3).factorial : ℚ) := by
  have hm : 1 ≤ k - 2 := by omega
  have h1 : almostTransitiveWalkPowerPoly 1 = C (-1 : ℚ) * X + C (-2 : ℚ) := by
    rw [almostTransitiveWalkPowerPoly_one]; simp; ring
  have h2 : almostTransitiveWalkPowerPoly 2 = C (1 : ℚ) * X + C (2 : ℚ) := by
    rw [almostTransitiveWalkPowerPoly_two]; simp
  have h3 : almostTransitiveWalkPowerPoly 3 = C (-7 : ℚ) * X + C (-2 : ℚ) := by
    rw [almostTransitiveWalkPowerPoly_three]; simp; ring
  simp only [coeff_add, coeff_C_mul]
  rw [h1, h2, h3, coeff_mul_linear hm, coeff_mul_linear hm, coeff_mul_linear hm]
  have hc_k : (almostTransitiveWalkCoeffPoly k).coeff (k - 2) =
      polyTopCoeff (descPochhammer ℚ k) 2 / (k.factorial : ℚ) +
        2 * polyTopCoeff (descPochhammer ℚ (k - 1)) 1 / ((k - 1).factorial : ℚ) +
        ((2 : ℚ) ^ (k - 2) + 1) / ((k - 2).factorial : ℚ) :=
    walkCoeff_coeff_top2 (by omega)
  have hc_km1_top2 : (almostTransitiveWalkCoeffPoly (k - 1)).coeff (k - 2) =
      polyTopCoeff (descPochhammer ℚ (k - 1)) 1 / ((k - 1).factorial : ℚ) +
        2 / ((k - 2).factorial : ℚ) := by
    have h := walkCoeff_coeff_top1 (k := k - 1) (by omega)
    rwa [show k - 1 - 1 = k - 2 by omega] at h
  have hc_km1_top3 : (almostTransitiveWalkCoeffPoly (k - 1)).coeff (k - 3) =
      polyTopCoeff (descPochhammer ℚ (k - 1)) 2 / ((k - 1).factorial : ℚ) +
        2 * polyTopCoeff (descPochhammer ℚ (k - 2)) 1 / ((k - 2).factorial : ℚ) +
        ((2 : ℚ) ^ (k - 3) + 1) / ((k - 3).factorial : ℚ) := by
    have h := walkCoeff_coeff_top2 (k := k - 1) (by omega)
    rwa [show k - 1 - 2 = k - 3 by omega, show k - 1 - 1 = k - 2 by omega] at h
  have hc_km2_top1 : (almostTransitiveWalkCoeffPoly (k - 2)).coeff (k - 2) =
      (((k - 2).factorial : ℕ) : ℚ)⁻¹ := walkCoeff_coeff_top0 (by omega)
  have hc_km2_top2 : (almostTransitiveWalkCoeffPoly (k - 2)).coeff (k - 3) =
      polyTopCoeff (descPochhammer ℚ (k - 2)) 1 / ((k - 2).factorial : ℚ) +
        2 / ((k - 3).factorial : ℚ) := by
    have h := walkCoeff_coeff_top1 (k := k - 2) (by omega)
    rwa [show k - 2 - 1 = k - 3 by omega] at h
  have hc_km3_top1 : (almostTransitiveWalkCoeffPoly (k - 3)).coeff (k - 3) =
      (((k - 3).factorial : ℕ) : ℚ)⁻¹ := walkCoeff_coeff_top0 (by omega)
  have hc_km3_zero : (almostTransitiveWalkCoeffPoly (k - 3)).coeff (k - 2) = 0 :=
    coeff_eq_zero_of_natDegree_lt
      (by rw [natDegree_almostTransitiveWalkCoeffPoly (by omega)]; omega)
  rw [show k - 2 - 1 = k - 3 by omega, hc_k, hc_km1_top2, hc_km1_top3, hc_km2_top1, hc_km2_top2,
    hc_km3_top1, hc_km3_zero]
  have hef2 := descPochhammer_succ_topCoeff k 2 (by omega) (by omega)
  have hef1 := descPochhammer_succ_topCoeff (k - 1) 1 (by omega) (by omega)
  have hc0 : polyTopCoeff (descPochhammer ℚ (k - 2)) 0 = 1 :=
    polyTopCoeff_monic_zero (monic_descPochhammer ℚ (k - 2))
  rw [show k - 1 - 1 = k - 2 by omega, hc0, mul_one] at hef1
  have hk1_cast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hk2_cast : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hfk : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    have hnat : k.factorial = k * (k - 1).factorial := by
      rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
      simp
    exact_mod_cast hnat
  have hfkm1 : ((k - 1).factorial : ℚ) = ((k : ℚ) - 1) * ((k - 2).factorial : ℚ) := by
    have hnat : (k - 1).factorial = (k - 1) * (k - 2).factorial := by
      rw [show k - 1 = (k - 2) + 1 by omega, Nat.factorial_succ]
    have hq : ((k - 1).factorial : ℚ) = ((k - 1 : ℕ) : ℚ) * ((k - 2).factorial : ℚ) := by
      exact_mod_cast hnat
    rwa [hk1_cast] at hq
  have hfkm2 : ((k - 2).factorial : ℚ) = ((k : ℚ) - 2) * ((k - 3).factorial : ℚ) := by
    have hnat : (k - 2).factorial = (k - 2) * (k - 3).factorial := by
      rw [show k - 2 = (k - 3) + 1 by omega, Nat.factorial_succ]
    have hq : ((k - 2).factorial : ℚ) = ((k - 2 : ℕ) : ℚ) * ((k - 3).factorial : ℚ) := by
      exact_mod_cast hnat
    rwa [hk2_cast] at hq
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkm1f : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkm2f : ((k - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkm3f : ((k - 3).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp2 : (2 : ℚ) ^ (k - 2) = 2 * (2 : ℚ) ^ (k - 3) := by
    conv_lhs => rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']
  have hp1 : (2 : ℚ) ^ (k - 1) = 4 * (2 : ℚ) ^ (k - 3) := by
    rw [show k - 1 = (k - 3) + 2 by omega, pow_add]
    ring
  rw [hef2, hef1, hk1_cast, hk2_cast, hp2, hp1]
  field_simp [hkf, hkm1f, hkm2f, hkm3f]
  rw [hfk, hfkm1, hfkm2]
  ring

private theorem natDegree_C_mul_X_add_C_eq_one {a b : ℚ} (ha : a ≠ 0) :
    (C a * X + C b).natDegree = 1 := by
  rw [natDegree_add_C, natDegree_C_mul_X a ha]

private theorem walkPowerPoly_rec_ge1 {k : ℕ} (hk : 1 ≤ k) :
    almostTransitiveWalkPowerPoly k =
      -((∑ i ∈ Icc 1 (k - 1),
          almostTransitiveWalkCoeffPoly i * almostTransitiveWalkPowerPoly (k - i)) +
        C (k : ℚ) * almostTransitiveWalkCoeffPoly k) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  conv_lhs => rw [hk_eq]
  rw [almostTransitiveWalkPowerPoly_succ]
  simp only [show k - 1 + 1 = k by omega]

private theorem walkPowerPoly_term_natDegree_le {k : ℕ} (hk : 4 ≤ k)
    (hih : ∀ j, 4 ≤ j → j < k → (almostTransitiveWalkPowerPoly j).natDegree ≤ j - 2)
    {i : ℕ} (hi : i ∈ Icc 1 (k - 1)) :
    (almostTransitiveWalkCoeffPoly i * almostTransitiveWalkPowerPoly (k - i)).natDegree ≤
      if i = k - 1 then k
      else if i = k - 2 then k - 1
      else k - 2 := by
  rw [mem_Icc] at hi
  have hci : (almostTransitiveWalkCoeffPoly i).natDegree = i :=
    natDegree_almostTransitiveWalkCoeffPoly hi.1
  by_cases him : i = k - 1
  · subst him
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hp1 : (almostTransitiveWalkPowerPoly (k - (k - 1))).natDegree = 1 := by
      rw [show k - (k - 1) = 1 by omega, almostTransitiveWalkPowerPoly_one,
        show (-X - C 2 : ℚ[X]) = C (-1 : ℚ) * X + C (-2 : ℚ) by simp; ring,
        natDegree_C_mul_X_add_C_eq_one (by norm_num)]
    exact natDegree_mul_le.trans (by omega)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h him)]
    by_cases him1 : i = k - 2
    · subst him1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      have hp2 : (almostTransitiveWalkPowerPoly (k - (k - 2))).natDegree = 1 := by
        rw [show k - (k - 2) = 2 by omega, almostTransitiveWalkPowerPoly_two,
          natDegree_X_add_C]
      exact natDegree_mul_le.trans (by omega)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h him1)]
      by_cases him2 : i = k - 3
      · subst him2
        have hp3 : (almostTransitiveWalkPowerPoly (k - (k - 3))).natDegree = 1 := by
          rw [show k - (k - 3) = 3 by omega, almostTransitiveWalkPowerPoly_three,
            show (-C 7 * X - C 2 : ℚ[X]) = C (-7 : ℚ) * X + C (-2 : ℚ) by simp; ring,
            natDegree_C_mul_X_add_C_eq_one (by norm_num)]
        exact natDegree_mul_le.trans (by omega)
      · have hp_le := hih (k - i) (by omega) (by omega)
        exact natDegree_mul_le.trans (by omega)

private theorem walkPowerPoly_coeff_k_eq_zero {k : ℕ} (hk : 4 ≤ k)
    (hih : ∀ j, 4 ≤ j → j < k → (almostTransitiveWalkPowerPoly j).natDegree ≤ j - 2) :
    (almostTransitiveWalkPowerPoly k).coeff k = 0 := by
  rw [walkPowerPoly_rec_ge1 (by omega), coeff_neg, coeff_add, finset_sum_coeff]
  have hsplit : Icc 1 (k - 1) = insert (k - 1) (Icc 1 (k - 2)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp; omega)]
  have htail :
      ∑ i ∈ Icc 1 (k - 2),
          (almostTransitiveWalkCoeffPoly i * almostTransitiveWalkPowerPoly (k - i)).coeff k = 0 :=
    sum_eq_zero fun i hi ↦ by
      rw [mem_Icc] at hi
      have h := walkPowerPoly_term_natDegree_le hk hih (mem_Icc.mpr ⟨hi.1, by omega⟩)
      have hne : i ≠ k - 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hne)] at h
      have hlt : (almostTransitiveWalkCoeffPoly i *
          almostTransitiveWalkPowerPoly (k - i)).natDegree < k := by
        split_ifs at h <;> omega
      exact coeff_eq_zero_of_natDegree_lt hlt
  have hm_term :
      (almostTransitiveWalkCoeffPoly (k - 1) *
          almostTransitiveWalkPowerPoly (k - (k - 1))).coeff k =
        -(((k - 1).factorial : ℕ) : ℚ)⁻¹ := by
    rw [show k - (k - 1) = 1 by omega, almostTransitiveWalkPowerPoly_one,
      show (-X - C 2 : ℚ[X]) = C (-1 : ℚ) * X + C (-2 : ℚ) by simp; ring,
      coeff_mul_linear (by omega : 1 ≤ k), walkCoeff_coeff_top0 (by omega),
      coeff_eq_zero_of_natDegree_lt
        (by rw [natDegree_almostTransitiveWalkCoeffPoly (by omega)]; omega)]
    ring
  have hck :
      (C (k : ℚ) * almostTransitiveWalkCoeffPoly k).coeff k =
        (((k - 1).factorial : ℕ) : ℚ)⁻¹ := by
    rw [coeff_C_mul, walkCoeff_coeff_top0 (by omega)]
    have hnat : k.factorial = k * (k - 1).factorial := by
      rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]; simp
    have hfk : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by exact_mod_cast hnat
    have hkm1f : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkpos : (k : ℚ) ≠ 0 := by positivity
    rw [hfk]
    field_simp [hkm1f, hkpos]
  rw [htail, add_zero, hm_term, hck, neg_add_cancel, neg_zero]

private theorem walkPowerPoly_coeff_k_sub_1_eq_zero {k : ℕ} (hk : 4 ≤ k)
    (hih : ∀ j, 4 ≤ j → j < k → (almostTransitiveWalkPowerPoly j).natDegree ≤ j - 2) :
    (almostTransitiveWalkPowerPoly k).coeff (k - 1) = 0 := by
  rw [walkPowerPoly_rec_ge1 (by omega), coeff_neg, coeff_add, finset_sum_coeff]
  have hsplit : Icc 1 (k - 1) = insert (k - 1) (insert (k - 2) (Icc 1 (k - 3))) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp; omega), sum_insert (by simp; omega)]
  have htail :
      ∑ i ∈ Icc 1 (k - 3),
          (almostTransitiveWalkCoeffPoly i *
            almostTransitiveWalkPowerPoly (k - i)).coeff (k - 1) = 0 :=
    sum_eq_zero fun i hi ↦ by
      rw [mem_Icc] at hi
      have h := walkPowerPoly_term_natDegree_le hk hih (mem_Icc.mpr ⟨hi.1, by omega⟩)
      have hne1 : i ≠ k - 1 := by omega
      have hne2 : i ≠ k - 2 := by omega
      rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hne1),
        ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hne2)] at h
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hm_term :
      (almostTransitiveWalkCoeffPoly (k - 1) *
          almostTransitiveWalkPowerPoly (k - (k - 1))).coeff (k - 1) =
        -(polyTopCoeff (descPochhammer ℚ (k - 1)) 1 / ((k - 1).factorial : ℚ) +
          2 / ((k - 2).factorial : ℚ)) -
        2 * (((k - 1).factorial : ℕ) : ℚ)⁻¹ := by
    rw [show k - (k - 1) = 1 by omega, almostTransitiveWalkPowerPoly_one,
      show (-X - C 2 : ℚ[X]) = C (-1 : ℚ) * X + C (-2 : ℚ) by simp; ring,
      coeff_mul_linear (by omega : 1 ≤ k - 1), show k - 1 - 1 = k - 2 by omega,
      walkCoeff_coeff_top0 (by omega)]
    have ht1 := walkCoeff_coeff_top1 (k := k - 1) (by omega)
    rw [show k - 1 - 1 = k - 2 by omega] at ht1
    rw [ht1]
    ring
  have hmm1_term :
      (almostTransitiveWalkCoeffPoly (k - 2) *
          almostTransitiveWalkPowerPoly (k - (k - 2))).coeff (k - 1) =
        (((k - 2).factorial : ℕ) : ℚ)⁻¹ := by
    rw [show k - (k - 2) = 2 by omega, almostTransitiveWalkPowerPoly_two,
      show X + C (2 : ℚ) = C (1 : ℚ) * X + C (2 : ℚ) by simp,
      coeff_mul_linear (by omega : 1 ≤ k - 1), show k - 1 - 1 = k - 2 by omega,
      walkCoeff_coeff_top0 (by omega),
      coeff_eq_zero_of_natDegree_lt
        (by rw [natDegree_almostTransitiveWalkCoeffPoly (by omega)]; omega)]
    ring
  have hck :
      (C (k : ℚ) * almostTransitiveWalkCoeffPoly k).coeff (k - 1) =
        (k : ℚ) *
          (polyTopCoeff (descPochhammer ℚ k) 1 / (k.factorial : ℚ) +
            2 / ((k - 1).factorial : ℚ)) := by
    rw [coeff_C_mul, walkCoeff_coeff_top1 (by omega)]
  rw [htail, add_zero, hm_term, hmm1_term, hck]
  have hef := descPochhammer_succ_topCoeff k 1 (by omega) (le_refl 1)
  have hc0 : polyTopCoeff (descPochhammer ℚ (k - 1)) 0 = 1 :=
    polyTopCoeff_monic_zero (monic_descPochhammer ℚ (k - 1))
  rw [Nat.sub_self, hc0, mul_one] at hef
  have hk1_cast : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hfac1 : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
    have hnat : k.factorial = k * (k - 1).factorial := by
      rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]; simp
    exact_mod_cast hnat
  have hfac2 : ((k - 1).factorial : ℚ) = ((k : ℚ) - 1) * ((k - 2).factorial : ℚ) := by
    have hnat : (k - 1).factorial = (k - 1) * (k - 2).factorial := by
      rw [show k - 1 = (k - 2) + 1 by omega, Nat.factorial_succ]
    have hq : ((k - 1).factorial : ℚ) = ((k - 1 : ℕ) : ℚ) * ((k - 2).factorial : ℚ) := by
      exact_mod_cast hnat
    rwa [hk1_cast] at hq
  have hf0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf1 : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((k - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hef, hk1_cast]
  field_simp [hf0, hf1, hf2]
  rw [hfac1, hfac2]
  ring

private theorem walkPowerPoly_ind_ge4 :
    ∀ k : ℕ, 4 ≤ k →
      (Even k → (almostTransitiveWalkPowerPoly k).natDegree ≤ k - 3) ∧
        (Odd k →
          (almostTransitiveWalkPowerPoly k).natDegree = k - 2 ∧
            (almostTransitiveWalkPowerPoly k).leadingCoeff =
              -2 * (k : ℚ) / ((k - 2).factorial : ℚ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk4
    have hih_le : ∀ j, 4 ≤ j → j < k →
        (almostTransitiveWalkPowerPoly j).natDegree ≤ j - 2 := fun j hj4 hjk ↦ by
      by_cases he : Even j
      · exact ((ih j hjk hj4).1 he).trans (by omega)
      · exact ((ih j hjk hj4).2 (Nat.not_even_iff_odd.mp he)).1.le
    have hdeg_le_k : (almostTransitiveWalkPowerPoly k).natDegree ≤ k := by
      rw [walkPowerPoly_rec_ge1 (by omega), natDegree_neg]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
        have h := walkPowerPoly_term_natDegree_le hk4 hih_le hi
        split_ifs at h <;> omega
      · exact (natDegree_C_mul_le _ _).trans
          (by rw [natDegree_almostTransitiveWalkCoeffPoly (by omega)])
    have hcoeff_k := walkPowerPoly_coeff_k_eq_zero hk4 hih_le
    have hcoeff_km1 := walkPowerPoly_coeff_k_sub_1_eq_zero hk4 hih_le
    have hdeg_le_km2 : (almostTransitiveWalkPowerPoly k).natDegree ≤ k - 2 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
      by_cases hNm : N = k - 1
      · subst hNm; exact hcoeff_km1
      · by_cases hNm1 : N = k
        · subst hNm1; exact hcoeff_k
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have hcoeff_km2 :
        (almostTransitiveWalkPowerPoly k).coeff (k - 2) =
          if Even k then 0 else -2 * (k : ℚ) / (((k - 2).factorial : ℕ) : ℚ) := by
      rw [walkPowerPoly_rec_ge1 (by omega), coeff_neg, coeff_add, finset_sum_coeff]
      have hsplit :
          Icc 1 (k - 1) =
            insert (k - 1) (insert (k - 2) (insert (k - 3) (Icc 1 (k - 4)))) := by
        ext i; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp; omega), sum_insert (by simp; omega),
        sum_insert (by simp; omega)]
      have htop4 := walkPowerPoly_top4_coeff_k_sub_2 hk4
      simp only [coeff_add] at htop4
      have htail :
          ∑ i ∈ Icc 1 (k - 4),
              (almostTransitiveWalkCoeffPoly i *
                almostTransitiveWalkPowerPoly (k - i)).coeff (k - 2) =
            -(∑ i ∈ (Icc 1 (k - 4)).filter (fun i ↦ Odd (k - i)),
                2 * ((k - i : ℕ) : ℚ) /
                  (((k - i - 2).factorial : ℕ) * (i.factorial : ℕ) : ℚ)) := by
        rw [← sum_neg_distrib, Finset.sum_filter]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [mem_Icc] at hi
        have hci_deg : (almostTransitiveWalkCoeffPoly i).natDegree ≤ i :=
          (natDegree_almostTransitiveWalkCoeffPoly hi.1).le
        have ih_i := ih (k - i) (by omega) (by omega)
        by_cases hodd : Odd (k - i)
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd h)]
          have hp_deg := (ih_i.2 hodd).1
          have hlc : (almostTransitiveWalkPowerPoly (k - i)).coeff (k - i - 2) =
              -2 * ((k - i : ℕ) : ℚ) / (((k - i - 2).factorial : ℕ) : ℚ) := by
            have hb := coeff_natDegree (p := almostTransitiveWalkPowerPoly (k - i))
            rw [hp_deg, (ih_i.2 hodd).2] at hb
            exact hb
          have hsum_deg : i + (k - i - 2) = k - 2 := by omega
          rw [← hsum_deg, coeff_mul_add_eq_of_natDegree_le hci_deg hp_deg.le,
            walkCoeff_coeff_top0 hi.1, hlc]
          ring
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd)]
          have hp_deg := ih_i.1 (Nat.not_odd_iff_even.mp hodd)
          exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
      rw [sum_odd_shift_factorial_eq hk4] at htail
      have hcomb :
          (almostTransitiveWalkCoeffPoly (k - 1) *
              almostTransitiveWalkPowerPoly (k - (k - 1))).coeff (k - 2) +
            ((almostTransitiveWalkCoeffPoly (k - 2) *
                almostTransitiveWalkPowerPoly (k - (k - 2))).coeff (k - 2) +
              ((almostTransitiveWalkCoeffPoly (k - 3) *
                  almostTransitiveWalkPowerPoly (k - (k - 3))).coeff (k - 2) +
                ∑ i ∈ Icc 1 (k - 4),
                  (almostTransitiveWalkCoeffPoly i *
                    almostTransitiveWalkPowerPoly (k - i)).coeff (k - 2))) +
            (C (k : ℚ) * almostTransitiveWalkCoeffPoly k).coeff (k - 2) =
          (C (k : ℚ) * almostTransitiveWalkCoeffPoly k).coeff (k - 2) +
            (almostTransitiveWalkCoeffPoly (k - 1) * almostTransitiveWalkPowerPoly 1).coeff
              (k - 2) +
            (almostTransitiveWalkCoeffPoly (k - 2) * almostTransitiveWalkPowerPoly 2).coeff
              (k - 2) +
            (almostTransitiveWalkCoeffPoly (k - 3) * almostTransitiveWalkPowerPoly 3).coeff
              (k - 2) +
            ∑ i ∈ Icc 1 (k - 4),
              (almostTransitiveWalkCoeffPoly i *
                almostTransitiveWalkPowerPoly (k - i)).coeff (k - 2) := by
        rw [show k - (k - 1) = 1 by omega, show k - (k - 2) = 2 by omega,
          show k - (k - 3) = 3 by omega]
        ring
      rw [hcomb, htop4, htail]
      by_cases he : Even k <;> simp [he]
      ring
    refine ⟨fun he ↦ ?_, fun hodd ↦ ?_⟩
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
      by_cases hN1 : N = k - 2
      · subst hN1; rw [hcoeff_km2, ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr hodd
      have hcoeff_ne : (almostTransitiveWalkPowerPoly k).coeff (k - 2) ≠ 0 := by
        rw [hcoeff_km2, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        have hnum : -2 * (k : ℚ) ≠ 0 := by positivity
        have hden : (((k - 2).factorial : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        exact div_ne_zero hnum hden
      have hge : k - 2 ≤ (almostTransitiveWalkPowerPoly k).natDegree :=
        le_natDegree_of_ne_zero hcoeff_ne
      have hdeg_eq : (almostTransitiveWalkPowerPoly k).natDegree = k - 2 := by omega
      refine ⟨hdeg_eq, ?_⟩
      rw [← coeff_natDegree, hdeg_eq, hcoeff_km2, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

/-- For $k \ge 4$ even, `almostTransitiveWalkPowerPoly k` has degree at most $k - 3$. -/
theorem natDegree_almostTransitiveWalkPowerPoly_even_le {k : ℕ} (hk : 4 ≤ k) (heven : Even k) :
    (almostTransitiveWalkPowerPoly k).natDegree ≤ k - 3 :=
  (walkPowerPoly_ind_ge4 k hk).1 heven

/-- For $k \ge 3$ odd, `almostTransitiveWalkPowerPoly k` has degree $k - 2$, and for $k \ge 4$ odd
its leading coefficient is $-2k / (k - 2)!$. -/
theorem natDegree_and_leadingCoeff_almostTransitiveWalkPowerPoly_odd {k : ℕ} (hk : 3 ≤ k)
    (hodd : Odd k) :
    (almostTransitiveWalkPowerPoly k).natDegree = k - 2 ∧
      (4 ≤ k →
        (almostTransitiveWalkPowerPoly k).leadingCoeff =
          -2 * (k : ℚ) / ((k - 2).factorial : ℚ)) := by
  rcases eq_or_ne k 3 with rfl | hk3
  · refine ⟨?_, fun h4 ↦ by omega⟩
    rw [almostTransitiveWalkPowerPoly_three,
      show (-C 7 * X - C 2 : ℚ[X]) = C (-7 : ℚ) * X + C (-2 : ℚ) by simp; ring,
      natDegree_C_mul_X_add_C_eq_one (by norm_num)]
  · have hk4 : 4 ≤ k := by omega
    have hind := (walkPowerPoly_ind_ge4 k hk4).2 hodd
    exact ⟨hind.1, fun _ ↦ hind.2⟩

/-- Combined degree and leading-coefficient theorem for `almostTransitiveWalkPowerPoly k` when
$k \ge 3$. -/
theorem lem_pWalk_poly {k : ℕ} (hk : 3 ≤ k) :
    (Even k → (almostTransitiveWalkPowerPoly k).natDegree ≤ k - 3) ∧
      (Odd k →
        (almostTransitiveWalkPowerPoly k).natDegree = k - 2 ∧
          (4 ≤ k →
            (almostTransitiveWalkPowerPoly k).leadingCoeff =
              -2 * (k : ℚ) / ((k - 2).factorial : ℚ))) :=
  ⟨fun heven ↦ natDegree_almostTransitiveWalkPowerPoly_even_le
      (by
        rcases eq_or_ne k 3 with rfl | hne
        · exact absurd heven (by decide)
        · omega)
      heven,
    fun hodd ↦ natDegree_and_leadingCoeff_almostTransitiveWalkPowerPoly_odd hk hodd⟩

/-- Repaired polynomial structure of $\mathsf{p}_k(\mathrm{Walk}_{T_t, d})$ for $d \ge 3$ and
$1 \le k \le d$: evaluation identity, global degree bound $\le d - 2$, and parity-refined degree
and leading-coefficient formulas. -/
theorem intPolyPowerSum_walkPoly_almostTransitive_poly {d k : ℕ} (hd : 3 ≤ d) (hk1 : 1 ≤ k)
    (hkd : k ≤ d) :
    (∀ t : ℕ, (almostTransitiveWalkPowerPoly k).eval (t : ℚ) =
        (intPolyPowerSum (walkPoly (almostTransitiveTournament t) d) k : ℚ)) ∧
      (almostTransitiveWalkPowerPoly k).natDegree ≤ d - 2 ∧
      (4 ≤ k → Even k → (almostTransitiveWalkPowerPoly k).natDegree ≤ k - 3) ∧
      (3 ≤ k → Odd k → (almostTransitiveWalkPowerPoly k).natDegree = k - 2) ∧
      (4 ≤ k → Odd k →
        (almostTransitiveWalkPowerPoly k).leadingCoeff =
          -2 * (k : ℚ) / ((k - 2).factorial : ℚ)) := by
  have heval : ∀ t : ℕ, (almostTransitiveWalkPowerPoly k).eval (t : ℚ) =
      (intPolyPowerSum (walkPoly (almostTransitiveTournament t) d) k : ℚ) :=
    eval_almostTransitiveWalkPowerPoly hk1 hkd
  have hdeg_d : (almostTransitiveWalkPowerPoly k).natDegree ≤ d - 2 := by
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
    · rw [almostTransitiveWalkPowerPoly_one,
        show (-X - C 2 : ℚ[X]) = C (-1 : ℚ) * X + C (-2 : ℚ) by simp; ring,
        natDegree_C_mul_X_add_C_eq_one (by norm_num)]
      omega
    · rw [almostTransitiveWalkPowerPoly_two, natDegree_X_add_C]
      omega
    · by_cases heven : Even k
      · exact (natDegree_almostTransitiveWalkPowerPoly_even_le
          (by
            rcases eq_or_ne k 3 with rfl | hne
            · exact absurd heven (by decide)
            · omega)
          heven).trans (by omega)
      · exact ((natDegree_and_leadingCoeff_almostTransitiveWalkPowerPoly_odd hk3
          (Nat.not_even_iff_odd.mp heven)).1).le.trans (by omega)
  exact ⟨heval, hdeg_d,
    fun hk4 heven ↦ natDegree_almostTransitiveWalkPowerPoly_even_le hk4 heven,
    fun hk3 hodd ↦ (natDegree_and_leadingCoeff_almostTransitiveWalkPowerPoly_odd hk3 hodd).1,
    fun hk4 hodd ↦ (natDegree_and_leadingCoeff_almostTransitiveWalkPowerPoly_odd
      (by omega) hodd).2 hk4⟩

/-! ### Counterexample for $k > d$ -/

private theorem intPolyPowerSum_walkPoly_three_four (t : ℕ) :
    (intPolyPowerSum (walkPoly (almostTransitiveTournament t) 3) 4 : ℚ) =
      -(((t : ℚ) + 2) * (-7 * (t : ℚ) - 2) +
          ((t : ℚ) + 2) * ((t : ℚ) + 1) / 2 * ((t : ℚ) + 2) +
          ((1 / 6 : ℚ) * (t : ℚ) ^ 3 + (1 / 2 : ℚ) * (t : ℚ) ^ 2 + (7 / 3 : ℚ) * (t : ℚ)) *
            (-(t : ℚ) - 2)) := by
  have hmon := monic_walkPoly (almostTransitiveTournament t) 3
  rw [intPolyPowerSum_monic_newton hmon (by omega : 1 ≤ 4)]
  have htop4 : polyTopCoeff (walkPoly (almostTransitiveTournament t) 3) 4 = 0 :=
    polyTopCoeff_of_gt (by rw [natDegree_walkPoly]; omega)
  have hIcc : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by
    ext i; simp only [mem_Icc, mem_insert, mem_singleton]; omega
  rw [htop4, mul_zero, add_zero]
  simp only [Int.cast_neg, hIcc, sum_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
    sum_pair (by decide : 2 ≠ 3), Int.cast_add, Int.cast_mul]
  have hc1 := eval_almostTransitiveWalkCoeffPoly (d := 3) (k := 1) (by omega) (by omega) t
  have hc2 := eval_almostTransitiveWalkCoeffPoly (d := 3) (k := 2) (by omega) (by omega) t
  have hc3 := eval_almostTransitiveWalkCoeffPoly (d := 3) (k := 3) (by omega) (by omega) t
  have hp1 := eval_almostTransitiveWalkPowerPoly (d := 3) (k := 1) (by omega) (by omega) t
  have hp2 := eval_almostTransitiveWalkPowerPoly (d := 3) (k := 2) (by omega) (by omega) t
  have hp3 := eval_almostTransitiveWalkPowerPoly (d := 3) (k := 3) (by omega) (by omega) t
  rw [almostTransitiveWalkCoeffPoly_one] at hc1
  rw [almostTransitiveWalkCoeffPoly_two_eq] at hc2
  rw [almostTransitiveWalkCoeffPoly_three_poly] at hc3
  rw [almostTransitiveWalkPowerPoly_one] at hp1
  rw [almostTransitiveWalkPowerPoly_two] at hp2
  rw [almostTransitiveWalkPowerPoly_three] at hp3
  simp only [eval_add, eval_sub, eval_neg, eval_mul, eval_pow, eval_X, eval_C, eval_one]
    at hc1 hc2 hc3 hp1 hp2 hp3
  rw [show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
    ← hc1, ← hc2, ← hc3, ← hp1, ← hp2, ← hp3]
  ring

/-- Counterexample showing that the degree bound $\deg_t \mathsf{p}_k(\mathrm{Walk}_{T_t, d})
\le k - 3$ cannot hold without $k \le d$: at $d = 3$ and $k = 4$, no rational polynomial of
degree at most $4 - 3 = 1$ agrees with $\mathsf{p}_4(\mathrm{Walk}_{T_t, 3})$ for all
$t \in \mathbb{N}$ (which takes values $2, 27, 72$ at $t = 0, 1, 2$). -/
theorem pWalk_counterexample_k_gt_d :
    ¬ ∃ P : ℚ[X], P.natDegree ≤ 4 - 3 ∧
      ∀ t : ℕ, P.eval (t : ℚ) =
        (intPolyPowerSum (walkPoly (almostTransitiveTournament t) 3) 4 : ℚ) := by
  rintro ⟨P, hdeg, heval⟩
  have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  have h0 := heval 0
  have h1 := heval 1
  have h2 := heval 2
  rw [intPolyPowerSum_walkPoly_three_four] at h0 h1 h2
  norm_num at h0 h1 h2
  rw [hlin] at h0 h1 h2
  simp only [eval_add, eval_mul, eval_C, eval_X] at h0 h1 h2
  linarith

end Papers.arxiv_2511_08333

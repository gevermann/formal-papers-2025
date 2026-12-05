module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Spivey's type
   recurrence relation for Lah-Bell polynomials", arXiv:2503.10124,
   https://arxiv.org/abs/2503.10124v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10124.LahBellOperators

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# $r$-Lah Numbers, $r$-Lah-Bell Polynomials, and Spivey-Type Recurrence Relations

This module formalizes under standard Lean axioms the $r$-Lah numbers, $r$-Lah-Bell numbers and
polynomials, generating functions, Dobinski-like series, and shifted Euler-operator proofs of
Spivey-type recurrence relations from Section 2 of Taekyun Kim and Dae San Kim, *Spivey's type
recurrence relation for Lah-Bell polynomials* (`arXiv:2503.10124v1`).

## Main declarations

- `Papers.arxiv_2503_10124.rLahNumber`,
  `Papers.arxiv_2503_10124.ascPochhammer_comp_X_add_natCast_eq_sum_rLahNumber`,
  `Papers.arxiv_2503_10124.eq_rLahNumber_of_sum_descPochhammer`,
  `Papers.arxiv_2503_10124.rLahNumber_eq_choose_mul_ascFactorial`,
  `Papers.arxiv_2503_10124.factorial_mul_rLahNumber`,
  `Papers.arxiv_2503_10124.rLahNumber_eq_div_factorial_mul_choose`,
  `Papers.arxiv_2503_10124.rLahNumber_eq_div_factorial_mul_ringChoose`: $r$-Lah numbers
  $L^r(n, k)$, their falling-factorial basis expansion and uniqueness, closed rising-factorial and
  binomial formulas.
- `Papers.arxiv_2503_10124.rLahPow`,
  `Papers.arxiv_2503_10124.rLahPow_eq_inv_factorial_smul_mul_pow`,
  `Papers.arxiv_2503_10124.hasSum_rLahNumber_div_factorial`,
  `Papers.arxiv_2503_10124.rLahNumber_egf_tsum`: formal exponential generating series in
  $R\llbracket X \rrbracket$ and convergent real exponential generating series for $L^r(n, k)$.
- `Papers.arxiv_2503_10124.rLahBellNumber`, `Papers.arxiv_2503_10124.rLahBellPoly`,
  `Papers.arxiv_2503_10124.rLahBellPolynomial`,
  `Papers.arxiv_2503_10124.subst_exp_rLahBellPoly`,
  `Papers.arxiv_2503_10124.hasSum_rLahBellPoly_div_factorial`,
  `Papers.arxiv_2503_10124.rLahBellPoly_egf_tsum`,
  `Papers.arxiv_2503_10124.hasSum_rLahBellPoly_dobinski`,
  `Papers.arxiv_2503_10124.rLahBellPoly_eq_exp_neg_mul_tsum`: $r$-Lah-Bell numbers and
  polynomials $\mathrm{LB}_n^{(r)}(x)$, their formal and analytic EGFs, and the Dobinski-like
  formula.
- `Papers.arxiv_2503_10124.aeval_ascPochhammer_eulerOp_add_monomialSmooth`,
  `Papers.arxiv_2503_10124.aeval_ascPochhammer_eulerOp_add_natCast_eq_sum_rLahNumber`,
  `Papers.arxiv_2503_10124.inv_exp_mul_aeval_ascPochhammer_eulerOp_add_expSmooth`,
  `Papers.arxiv_2503_10124.aeval_ascPochhammer_eulerOp_add_natCast_add_eq_mul`,
  `Papers.arxiv_2503_10124.aeval_ascPochhammer_eulerOp_add_add_mul_mulXOp_pow`,
  `Papers.arxiv_2503_10124.aeval_ascPochhammer_eulerOp_add_natCast_add`,
  `Papers.arxiv_2503_10124.rLahBellPoly_add_real`,
  `Papers.arxiv_2503_10124.rLahBellPolynomial_add`,
  `Papers.arxiv_2503_10124.rLahBellPoly_add`,
  `Papers.arxiv_2503_10124.rLahBellNumber_add`: shifted Euler operator identities,
  normal-ordering decomposition, and Spivey-type recurrence relations for $r$-Lah-Bell polynomials
  and numbers.

## Source correspondence

Source file: `main.tex`, Section 2 (lines 235--344):

- Equations `(22)`--`(26)` (`\label{22}`--`\label{26}`) ↔ `rLahNumber`,
  `ascPochhammer_comp_X_add_natCast_eq_sum_rLahNumber`,
  `ascPochhammer_eval_add_natCast_eq_sum_rLahNumber`, `eq_rLahNumber_of_sum_descPochhammer`,
  `rLahNumber_eq_choose_mul_ascFactorial`, `factorial_mul_rLahNumber`,
  `rLahNumber_eq_div_factorial_mul_choose`, `rLahNumber_eq_div_factorial_mul_ringChoose`,
  `rLahPow_eq_inv_factorial_smul_mul_pow`, `rLahPow_eq_inv_factorial_smul_X_pow_mul`,
  `hasSum_sum_rLahNumber_descPochhammer_div_factorial`,
  `hasSum_descPochhammer_mul_div_one_sub_pow_add`, `one_div_one_sub_rpow_add_eq_tsum_rLahNumber`,
  `hasSum_rLahNumber_div_factorial_add`, `rLahNumber_egf_tsum_add`,
  `hasSum_rLahNumber_div_factorial`, `rLahNumber_egf_tsum`.
- Equations `(27)`--`(30)` (`\label{27}`--`\label{30}`) ↔ `rLahBellNumber`, `rLahBellPoly`,
  `rLahBellPolynomial`, `subst_exp_rLahBellPoly`, `hasSum_rLahBellPoly_div_factorial`,
  `rLahBellPoly_egf_tsum`, `hasSum_rLahBellPoly_dobinski`,
  `rLahBellPoly_eq_exp_neg_mul_tsum`, `rLahBellPoly_eq_exp_neg_mul_tsum_ascPochhammer`.
- Equations `(31)`--`(32)` (`\label{31}`--`\label{32}`) ↔
  `aeval_ascPochhammer_eulerOp_add_monomialSmooth`,
  `aeval_ascPochhammer_eulerOp_add_monomialSmooth_eq_sum`,
  `aeval_ascPochhammer_eulerOp_add_natCast_eq_sum_rLahNumber`.
- Equations `(33)`--`(34)` and Theorem 2.3 (`\label{33}`--`\label{34}`) ↔
  `inv_exp_mul_aeval_ascPochhammer_eulerOp_add_expSmooth`.
- Equations `(35)`--`(37)` and Theorem 2.4 (`\label{35}`--`\label{37}`) ↔
  `aeval_ascPochhammer_eulerOp_add_natCast_add_eq_mul`,
  `aeval_ascPochhammer_eulerOp_add_add_mul_mulXOp_pow`.
- Equations `(39)`--`(40)` and Theorem 2.5 (`\label{39}`--`\label{40}`) ↔
  `aeval_ascPochhammer_eulerOp_add_natCast_add`.
- Equation `(41)` and Theorem 2.6 ↔ `rLahBellPoly_add_real`,
  `rLahBellPolynomial_add`, `rLahBellPoly_add`, `rLahBellNumber_add`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2503_10124

/-! ### $r$-Lah numbers, Pochhammer basis expansion, and closed formulas -/

/-- The unsigned $r$-Lah number $L^r(n, k) \in \mathbb{N}$, defined recursively by
$L^r(0, 0) = 1$, $L^r(0, k + 1) = 0$, $L^r(n + 1, 0) = (r + n) L^r(n, 0)$, and
$L^r(n + 1, k + 1) = (r + n + k + 1) L^r(n, k + 1) + L^r(n, k)$. -/
def rLahNumber (r : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (r + n) * rLahNumber r n 0
  | n + 1, k + 1 => (r + n + k + 1) * rLahNumber r n (k + 1) + rLahNumber r n k

/-- Pattern-matching characterization of `rLahNumber`. -/
theorem rLahNumber_def (r n k : ℕ) :
    rLahNumber r n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => (r + n) * rLahNumber r n 0
      | n + 1, k + 1 => (r + n + k + 1) * rLahNumber r n (k + 1) + rLahNumber r n k := by
  cases n <;> cases k <;> rfl

/-- Base value $L^r(0, 0) = 1$. -/
@[simp, grind =]
theorem rLahNumber_zero_zero (r : ℕ) : rLahNumber r 0 0 = 1 :=
  rfl

/-- Boundary vanishing $L^r(0, k + 1) = 0$. -/
@[simp, grind =]
theorem rLahNumber_zero_succ (r k : ℕ) : rLahNumber r 0 (k + 1) = 0 :=
  rfl

/-- Left-column recurrence $L^r(n + 1, 0) = (r + n) L^r(n, 0)$. -/
@[simp, grind =]
theorem rLahNumber_succ_zero (r n : ℕ) :
    rLahNumber r (n + 1) 0 = (r + n) * rLahNumber r n 0 :=
  rfl

/-- Triangular recurrence $L^r(n + 1, k + 1) = (r + n + k + 1) L^r(n, k + 1) + L^r(n, k)$. -/
@[simp, grind =]
theorem rLahNumber_succ_succ (r n k : ℕ) :
    rLahNumber r (n + 1) (k + 1) =
      (r + n + k + 1) * rLahNumber r n (k + 1) + rLahNumber r n k :=
  rfl

/-- $r$-Lah numbers vanish above the main diagonal ($n < k$). -/
theorem rLahNumber_eq_zero_of_lt {r n k : ℕ} (h : n < k) : rLahNumber r n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [rLahNumber_succ_succ, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h)]
      simp

/-- Main-diagonal evaluation $L^r(n, n) = 1$. -/
@[simp, grind =]
theorem rLahNumber_self (r n : ℕ) : rLahNumber r n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rLahNumber_succ_succ, rLahNumber_eq_zero_of_lt n.lt_succ_self, ih]
    simp

/-- Zero-column evaluation $L^r(n, 0) = \langle r \rangle_n$. -/
@[simp, grind =]
theorem rLahNumber_zero_right (r n : ℕ) : rLahNumber r n 0 = r.ascFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rLahNumber_succ_zero, ih, Nat.ascFactorial_succ, mul_comm]

/-- Specialization $L^0(n, k) = L(n, k)$ recovering the unsigned Lah numbers at $r = 0$. -/
@[simp, grind =]
theorem rLahNumber_zero_left (n k : ℕ) : rLahNumber 0 n k = Nat.lahNumber n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [rLahNumber_zero_right, Nat.zero_ascFactorial, Nat.lahNumber_succ_zero]
    | succ k =>
      rw [rLahNumber_succ_succ, Nat.lahNumber_succ_succ, zero_add, ih (k + 1), ih k]

private lemma ascPochhammer_int_comp_X_add_natCast_eq_sum_rLahNumber (r n : ℕ) :
    (ascPochhammer ℤ n).comp (Polynomial.X + (r : ℤ[X])) =
      ∑ k ∈ Finset.range (n + 1), (rLahNumber r n k : ℤ) • descPochhammer ℤ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ k : ℕ,
        descPochhammer ℤ k * (Polynomial.X + ((r + n : ℕ) : ℤ[X])) =
          descPochhammer ℤ (k + 1) + ((r + n + k : ℕ) : ℤ) • descPochhammer ℤ k := by
      intro k
      rw [descPochhammer_succ_right, zsmul_eq_mul]
      push_cast
      ring
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            ((rLahNumber r n k : ℤ) * ((r + n + k : ℕ) : ℤ)) • descPochhammer ℤ k =
          (rLahNumber r (n + 1) 0 : ℤ) • descPochhammer ℤ 0 +
            ∑ k ∈ Finset.range n,
              (((r + n + k + 1) * rLahNumber r n (k + 1) : ℕ) : ℤ) •
                descPochhammer ℤ (k + 1) := by
      rw [Finset.sum_range_succ', add_comm (∑ k ∈ Finset.range n, _), add_zero]
      congr 1
      · rw [rLahNumber_succ_zero, Nat.cast_mul, mul_comm]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        push_cast
        ring
    have hshift2 :
        ∑ k ∈ Finset.range (n + 1),
            (rLahNumber r n k : ℤ) • descPochhammer ℤ (k + 1) =
          ∑ k ∈ Finset.range n, (rLahNumber r n k : ℤ) • descPochhammer ℤ (k + 1) +
            (rLahNumber r n n : ℤ) • descPochhammer ℤ (n + 1) :=
      Finset.sum_range_succ _ n
    rw [ascPochhammer_succ_right, mul_comp, add_comp, X_comp, natCast_comp, ih, Finset.sum_mul,
      add_assoc]
    simp_rw [smul_mul_assoc,
      show (Polynomial.X + ((r : ℤ[X]) + (n : ℤ[X]))) =
          Polynomial.X + ((r + n : ℕ) : ℤ[X]) by push_cast; ring,
      hstep, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [hshift, hshift2, Finset.sum_range_succ (fun k ↦ (rLahNumber r (n + 1) k : ℤ) •
        descPochhammer ℤ k) (n + 1),
      Finset.sum_range_succ' (fun k ↦ (rLahNumber r (n + 1) k : ℤ) • descPochhammer ℤ k) n]
    simp only [rLahNumber_succ_succ, Nat.cast_add, add_smul, Finset.sum_add_distrib,
      rLahNumber_self, rLahNumber_eq_zero_of_lt (r := r) n.lt_succ_self, mul_zero,
      Nat.cast_zero, zero_smul]
    abel

/-- Shifted rising-to-falling Pochhammer basis expansion
$(X + r)^{\overline{n}} = \sum_{k=0}^{n} L^r(n, k)\, X^{\underline{k}}$ in $R[X]$ over any ring
$R$. -/
theorem ascPochhammer_comp_X_add_natCast_eq_sum_rLahNumber (R : Type*) [Ring R] (r n : ℕ) :
    (ascPochhammer R n).comp (Polynomial.X + (r : R[X])) =
      ∑ k ∈ Finset.range (n + 1), (rLahNumber r n k : R) • descPochhammer R k := by
  have h := congrArg (Polynomial.mapRingHom (Int.castRingHom R))
    (ascPochhammer_int_comp_X_add_natCast_eq_sum_rLahNumber r n)
  rw [map_sum] at h
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_comp, ascPochhammer_map,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_natCast, map_zsmul,
    descPochhammer_map] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_natCast]

/-- Pointwise evaluation of $(X + r)^{\overline{n}}$ in the falling Pochhammer basis over any
ring $R$: $(x + r)^{\overline{n}} = \sum_{k=0}^{n} L^r(n, k)\, x^{\underline{k}}$. -/
theorem ascPochhammer_eval_add_natCast_eq_sum_rLahNumber {R : Type*} [Ring R] (r n : ℕ)
    (x : R) :
    (ascPochhammer R n).eval (x + (r : R)) =
      ∑ k ∈ Finset.range (n + 1), (rLahNumber r n k : R) * (descPochhammer R k).eval x := by
  have hcomp := congrArg (Polynomial.aeval x)
    (ascPochhammer_int_comp_X_add_natCast_eq_sum_rLahNumber r n)
  rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, map_natCast, Polynomial.aeval_def,
    ← Polynomial.eval_map, ascPochhammer_map] at hcomp
  rw [hcomp]
  simp only [map_sum, map_zsmul, Polynomial.aeval_def, ← Polynomial.eval_map, descPochhammer_map,
    ← Int.cast_smul_eq_zsmul R, Int.cast_natCast, smul_eq_mul]

/-- Semiring evaluation of $(X + r)^{\overline{n}}$ at natural numbers via `Nat.descFactorial`:
$\langle m + r \rangle_n = \sum_{k=0}^{n} L^r(n, k)\, (m)_k$. -/
theorem ascPochhammer_eval_natCast_add_eq_sum_rLahNumber (S : Type*) [Semiring S]
    (r n m : ℕ) :
    (ascPochhammer S n).eval ((m + r : ℕ) : S) =
      ∑ k ∈ Finset.range (n + 1), (rLahNumber r n k : S) * (m.descFactorial k : S) := by
  have h := ascPochhammer_eval_add_natCast_eq_sum_rLahNumber (R := ℤ) r n (m : ℤ)
  have h1 : (m : ℤ) + (r : ℤ) = ((m + r : ℕ) : ℤ) := by norm_cast
  rw [h1, ← ascPochhammer_eval_cast] at h
  have hr : ∑ k ∈ Finset.range (n + 1),
      (rLahNumber r n k : ℤ) * (descPochhammer ℤ k).eval (m : ℤ) =
      ((∑ k ∈ Finset.range (n + 1), rLahNumber r n k * m.descFactorial k : ℕ) : ℤ) := by
    simp only [descPochhammer_eval_eq_descFactorial, Nat.cast_sum, Nat.cast_mul]
  rw [hr] at h
  have hnat : (ascPochhammer ℕ n).eval (m + r) =
      ∑ k ∈ Finset.range (n + 1), rLahNumber r n k * m.descFactorial k :=
    Nat.cast_injective (R := ℤ) (by exact_mod_cast h)
  have hS := congrArg (Nat.cast : ℕ → S) hnat
  simpa [ascPochhammer_eval_cast, Nat.cast_sum] using hS

private lemma eq_of_sum_zsmul_descPochhammer_eq :
    ∀ (N : ℕ) (a b : ℕ → ℤ),
      ∑ j ∈ Finset.range N, a j • descPochhammer ℤ j =
        ∑ j ∈ Finset.range N, b j • descPochhammer ℤ j →
      ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
    have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff N) h
    have hlead : (descPochhammer ℤ N).coeff N = 1 := by
      have h1 : (descPochhammer ℤ N).coeff (descPochhammer ℤ N).natDegree = 1 :=
        (TauCeti.monic_descPochhammer (R := ℤ) N).leadingCoeff
      rwa [TauCeti.descPochhammer_natDegree] at h1
    have hlow : ∀ c : ℕ → ℤ,
        ∑ j ∈ Finset.range N, c j * (descPochhammer ℤ j).coeff N = 0 := by
      intro c
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjN : (descPochhammer ℤ j).natDegree < N := by
        rw [TauCeti.descPochhammer_natDegree]
        exact Finset.mem_range.mp hj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hjN, mul_zero]
    simp only [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hlow, zero_add, hlead, mul_one] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_zsmul_descPochhammer_eq N a b (add_right_cancel h) m hlt
    · exact hcoeff

/-- Uniqueness of the $r$-Lah coefficients in the falling Pochhammer basis over $\mathbb{Z}[X]$:
if $(X + r)^{\overline{n}} = \sum_{k=0}^{n} c(k)\, X^{\underline{k}}$, then
$c(k) = L^r(n, k)$ for all $k \le n$. -/
theorem eq_rLahNumber_of_sum_descPochhammer {r n : ℕ} {c : ℕ → ℤ}
    (h : (ascPochhammer ℤ n).comp (Polynomial.X + (r : ℤ[X])) =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * descPochhammer ℤ k) :
    ∀ k ≤ n, c k = (rLahNumber r n k : ℤ) := by
  have heq : ∑ k ∈ Finset.range (n + 1), c k • descPochhammer ℤ k =
      ∑ k ∈ Finset.range (n + 1), (rLahNumber r n k : ℤ) • descPochhammer ℤ k := by
    calc
      ∑ k ∈ Finset.range (n + 1), c k • descPochhammer ℤ k
          = ∑ k ∈ Finset.range (n + 1), Polynomial.C (c k) * descPochhammer ℤ k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [smul_eq_C_mul]
      _ = (ascPochhammer ℤ n).comp (Polynomial.X + (r : ℤ[X])) := h.symm
      _ = ∑ k ∈ Finset.range (n + 1), (rLahNumber r n k : ℤ) • descPochhammer ℤ k :=
            ascPochhammer_int_comp_X_add_natCast_eq_sum_rLahNumber r n
  intro k hk
  exact eq_of_sum_zsmul_descPochhammer_eq (n + 1) c (fun j ↦ (rLahNumber r n j : ℤ)) heq k
    (Nat.lt_succ_of_le hk)

private lemma nat_ascFactorial_succ_left (a m : ℕ) :
    a.ascFactorial (m + 1) = a * (a + 1).ascFactorial m := by
  rw [← ascPochhammer_nat_eq_ascFactorial, ascPochhammer_succ_left, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, ascPochhammer_nat_eq_ascFactorial]

/-- Closed rising-factorial formula
$L^r(n, k) = \binom{n}{k} \langle k + r \rangle_{n - k}$ holding unconditionally for all
$r, n, k \in \mathbb{N}$. -/
theorem rLahNumber_eq_choose_mul_ascFactorial (r n k : ℕ) :
    rLahNumber r n k = n.choose k * (k + r).ascFactorial (n - k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [rLahNumber_zero_right, Nat.choose_zero_right, one_mul, Nat.sub_zero, zero_add]
    | succ k =>
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · have hlt1 : n + 1 < k + 1 := Nat.succ_lt_succ hlt
        rw [rLahNumber_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt1, zero_mul]
      · rw [rLahNumber_self, Nat.choose_self, Nat.sub_self, Nat.ascFactorial_zero, mul_one]
      · have hkn : k + 1 ≤ n := hgt
        set m := n - (k + 1) with hm
        have hnk : n - k = m + 1 := by omega
        have hnk1 : n + 1 - (k + 1) = m + 1 := by omega
        have hrnk : k + 1 + r + m = r + n := by omega
        rw [rLahNumber_succ_succ, ih (k + 1), ih k, hnk1, hnk, ← hm]
        have hleft : (k + r).ascFactorial (m + 1) = (k + r) * (k + 1 + r).ascFactorial m := by
          rw [nat_ascFactorial_succ_left]
          congr 2; omega
        have hright : (k + 1 + r).ascFactorial (m + 1) =
            (r + n) * (k + 1 + r).ascFactorial m := by
          rw [Nat.ascFactorial_succ, hrnk, mul_comm]
        rw [hleft, hright]
        have hch : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
          have h := Nat.choose_succ_right_eq n k
          linarith
        have hsum : (n - k) * n.choose k + k * n.choose k = n * n.choose k := by
          have hk_le : k ≤ n := by omega
          calc
            (n - k) * n.choose k + k * n.choose k = (n - k + k) * n.choose k := by ring
            _ = n * n.choose k := by rw [Nat.sub_add_cancel hk_le]
        calc
          (r + n + k + 1) * (n.choose (k + 1) * (k + 1 + r).ascFactorial m) +
              n.choose k * ((k + r) * (k + 1 + r).ascFactorial m)
              = ((r + n) * n.choose (k + 1) + ((k + 1) * n.choose (k + 1) + k * n.choose k) +
                  r * n.choose k) * (k + 1 + r).ascFactorial m := by ring
          _ = ((r + n) * n.choose (k + 1) + (r + n) * n.choose k) *
                (k + 1 + r).ascFactorial m := by rw [hch, hsum]; ring
          _ = (n + 1).choose (k + 1) * ((r + n) * (k + 1 + r).ascFactorial m) := by
                rw [← mul_add, add_comm (n.choose (k + 1)), ← Nat.choose_succ_succ n k]
                ring

/-- Factorial-cleared binomial formula
$k!\, L^r(n, k) = n! \binom{n + r - 1}{k + r - 1}$ for all $r, n, k \in \mathbb{N}$ satisfying
$1 \le n + r$ and $1 \le k + r$. -/
theorem factorial_mul_rLahNumber {r n k : ℕ} (hnr : 1 ≤ n + r) (hkr : 1 ≤ k + r) :
    k.factorial * rLahNumber r n k = n.factorial * (n + r - 1).choose (k + r - 1) := by
  by_cases hkn : k ≤ n
  · rw [rLahNumber_eq_choose_mul_ascFactorial]
    have hpos : 0 < (k + r - 1).factorial * (n - k).factorial :=
      mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hch1 : k.factorial * n.choose k * (n - k).factorial = n.factorial := by
      rw [mul_comm k.factorial]
      exact Nat.choose_mul_factorial_mul_factorial hkn
    have hasc : (k + r - 1).factorial * (k + r).ascFactorial (n - k) =
        (n + r - 1).factorial := by
      have h := Nat.factorial_mul_ascFactorial (k + r - 1) (n - k)
      have h1 : k + r - 1 + 1 = k + r := by omega
      have h2 : k + r - 1 + (n - k) = n + r - 1 := by omega
      rwa [h1, h2] at h
    have hch2 : (n + r - 1).choose (k + r - 1) * (k + r - 1).factorial * (n - k).factorial =
        (n + r - 1).factorial := by
      have hle : k + r - 1 ≤ n + r - 1 := by omega
      have h := Nat.choose_mul_factorial_mul_factorial hle
      have hsub : n + r - 1 - (k + r - 1) = n - k := by omega
      rwa [hsub] at h
    calc
      k.factorial * (n.choose k * (k + r).ascFactorial (n - k)) *
          ((k + r - 1).factorial * (n - k).factorial)
          = (k.factorial * n.choose k * (n - k).factorial) *
              ((k + r - 1).factorial * (k + r).ascFactorial (n - k)) := by ring
      _ = n.factorial * (n + r - 1).factorial := by rw [hch1, hasc]
      _ = n.factorial * ((n + r - 1).choose (k + r - 1) *
              (k + r - 1).factorial * (n - k).factorial) := by rw [hch2]
      _ = n.factorial * (n + r - 1).choose (k + r - 1) *
              ((k + r - 1).factorial * (n - k).factorial) := by ring
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    have hlt' : n + r - 1 < k + r - 1 := by omega
    rw [rLahNumber_eq_zero_of_lt hlt, mul_zero, Nat.choose_eq_zero_of_lt hlt', mul_zero]

/-- Divided factorial-binomial formula
$L^r(n, k) = \frac{n!}{k!} \binom{n + r - 1}{k + r - 1}$ in any characteristic-zero division ring
$K$ for $1 \le n + r$ and $1 \le k + r$. -/
theorem rLahNumber_eq_div_factorial_mul_choose (K : Type*) [DivisionRing K] [CharZero K]
    {r n k : ℕ} (hnr : 1 ≤ n + r) (hkr : 1 ≤ k + r) :
    (rLahNumber r n k : K) =
      (n.factorial : K) / (k.factorial : K) * ((n + r - 1).choose (k + r - 1) : K) := by
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnat : (k.factorial : K) * (rLahNumber r n k : K) =
      (n.factorial : K) * ((n + r - 1).choose (k + r - 1) : K) := by
    exact_mod_cast factorial_mul_rLahNumber hnr hkr
  calc
    (rLahNumber r n k : K)
        = ((k.factorial : K)⁻¹ * (k.factorial : K)) * (rLahNumber r n k : K) := by
          rw [inv_mul_cancel₀ hk0, one_mul]
    _ = (k.factorial : K)⁻¹ * ((n.factorial : K) * ((n + r - 1).choose (k + r - 1) : K)) := by
          rw [mul_assoc, hnat]
    _ = (n.factorial : K) / (k.factorial : K) * ((n + r - 1).choose (k + r - 1) : K) := by
          rw [← mul_assoc, (Nat.cast_commute k.factorial (n.factorial : K)).inv_left₀.eq,
            ← div_eq_mul_inv]

private lemma descPochhammer_eval_add_sub_one_eq_ascPochhammer {R : Type*} [CommRing R]
    (m : ℕ) (x : R) :
    (descPochhammer R m).eval (x + (m : R) - 1) = (ascPochhammer R m).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hshift : x + ((m + 1 : ℕ) : R) - 1 = x + (m : R) := by push_cast; ring
    rw [hshift, descPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, ih,
      ascPochhammer_succ_eval]
    ring

/-- Unconditional `Ring.choose` closed formula
$L^r(n, k) = \frac{n!}{k!} \binom{n + r - 1}{n - k}$ over $\mathbb{R}$ for all $r, n, k \in
\mathbb{N}$ with $k \le n$. -/
theorem rLahNumber_eq_div_factorial_mul_ringChoose {r n k : ℕ} (hkn : k ≤ n) :
    (rLahNumber r n k : ℝ) =
      (n.factorial : ℝ) / (k.factorial : ℝ) * Ring.choose ((n : ℝ) + (r : ℝ) - 1) (n - k) := by
  have hch : ((n - k).factorial : ℝ) * Ring.choose ((n : ℝ) + (r : ℝ) - 1) (n - k) =
      ((k + r).ascFactorial (n - k) : ℝ) := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
    have hsm : (descPochhammer ℤ (n - k)).smeval ((n : ℝ) + (r : ℝ) - 1) =
        (descPochhammer ℝ (n - k)).eval ((n : ℝ) + (r : ℝ) - 1) := by
      rw [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, ← Polynomial.eval_map,
        descPochhammer_map]
    have harg : (n : ℝ) + (r : ℝ) - 1 = ((k + r : ℕ) : ℝ) + ((n - k : ℕ) : ℝ) - 1 := by
      have hknr : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub hkn]
      rw [hknr]
      push_cast
      ring
    rw [hsm, harg, descPochhammer_eval_add_sub_one_eq_ascPochhammer,
      ascPochhammer_nat_eq_natCast_ascFactorial]
  have hfac : ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [rLahNumber_eq_choose_mul_ascFactorial, Nat.cast_mul, ← hch, ← hfac]
  field_simp [hk0, hnk0]

/-! ### Exponential generating series for $r$-Lah numbers -/

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} L^r(n, k) \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of the $r$-Lah
numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
def rLahPow (R : Type*) [CommRing R] [Algebra ℚ R] (r k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((rLahNumber r n k : ℚ) / (n.factorial : ℚ))

/-- Unfolding identity for `rLahPow`. -/
theorem rLahPow_def (R : Type*) [CommRing R] [Algebra ℚ R] (r k : ℕ) :
    rLahPow R r k =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((rLahNumber r n k : ℚ) / (n.factorial : ℚ)) :=
  rfl

/-- Coefficient of $X^n$ in `rLahPow R r k`. -/
@[simp, grind =]
theorem coeff_rLahPow {R : Type*} [CommRing R] [Algebra ℚ R] (r k n : ℕ) :
    PowerSeries.coeff n (rLahPow R r k) =
      algebraMap ℚ R ((rLahNumber r n k : ℚ) / (n.factorial : ℚ)) :=
  PowerSeries.coeff_mk _ _

/-- Constant coefficient of `rLahPow R r k`. -/
@[simp]
theorem constantCoeff_rLahPow {R : Type*} [CommRing R] [Algebra ℚ R] (r k : ℕ) :
    PowerSeries.constantCoeff (rLahPow R r k) = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rLahPow]
  cases k <;> simp

/-- Specialization `rLahPow R 0 k = lahPow R k`. -/
@[simp]
theorem rLahPow_zero_left {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    rLahPow R 0 k = lahPow R k := by
  ext n
  simp [coeff_lahPow]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `rLahPow`. -/
@[simp]
theorem map_rLahPow {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (r k : ℕ) :
    PowerSeries.map f (rLahPow R r k) = rLahPow S r k := by
  ext n
  simp [RingHom.map_rat_algebraMap]

private lemma invUnitsSub_one_eq_mk_one (R : Type*) [CommRing R] :
    PowerSeries.invUnitsSub (1 : Rˣ) = (PowerSeries.mk 1 : PowerSeries R) := by
  ext n; simp

/-- Formal exponential generating function identity
$\sum_{n=0}^{\infty} L^r(n, k) \frac{X^n}{n!} =
\frac{1}{k!} X^k \left(\frac{1}{1 - X}\right)^{k + r}$ in $R\llbracket X \rrbracket$. -/
theorem rLahPow_eq_inv_factorial_smul_X_pow_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (r k : ℕ) :
    rLahPow R r k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        (PowerSeries.X ^ k * (PowerSeries.invUnitsSub (1 : Rˣ)) ^ (k + r)) := by
  by_cases hkr : 1 ≤ k + r
  · ext n
    rw [coeff_rLahPow, PowerSeries.coeff_smul, smul_eq_mul, invUnitsSub_one_eq_mk_one,
      PowerSeries.coeff_X_pow_mul']
    split_ifs with hkn
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hkr
      rw [hj, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk,
        ← map_natCast (algebraMap ℚ R), ← map_mul]
      congr 1
      have hfacq : (k.factorial : ℚ) * (rLahNumber r n k : ℚ) =
          (n.factorial : ℚ) * ((n + r - 1).choose (k + r - 1) : ℚ) := by
        exact_mod_cast factorial_mul_rLahNumber (r := r) (n := n) (k := k) (by omega) hkr
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hj_eq : j = k + r - 1 := by omega
      have hadd_eq : k + r - 1 + (n - k) = n + r - 1 := by omega
      rw [hj_eq, hadd_eq]
      field_simp [hk0, hn0]
      linarith
    · rw [mul_zero, rLahNumber_eq_zero_of_lt (Nat.lt_of_not_ge hkn), Nat.cast_zero, zero_div,
        map_zero]
  · have hk0 : k = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hk0 hr0
    ext n
    rcases n with _ | m <;> simp

/-- Formal exponential generating function identity
$\sum_{n=0}^{\infty} L^r(n, k) \frac{X^n}{n!} =
\frac{1}{k!} \left(\frac{X}{1 - X}\right)^k \left(\frac{1}{1 - X}\right)^r$ in
$R\llbracket X \rrbracket$. -/
theorem rLahPow_eq_inv_factorial_smul_mul_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (r k : ℕ) :
    rLahPow R r k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        ((PowerSeries.X * PowerSeries.invUnitsSub (1 : Rˣ)) ^ k *
          (PowerSeries.invUnitsSub (1 : Rˣ)) ^ r) := by
  rw [rLahPow_eq_inv_factorial_smul_X_pow_mul, mul_pow, mul_assoc, ← pow_add]

/-- Explicit `PowerSeries.mk` form of the formal exponential generating series of the $r$-Lah
numbers in $R\llbracket X \rrbracket$. -/
theorem mk_rLahNumber_div_factorial_eq {R : Type*} [CommRing R] [Algebra ℚ R] (r k : ℕ) :
    (PowerSeries.mk fun n ↦ algebraMap ℚ R ((rLahNumber r n k : ℚ) / (n.factorial : ℚ))) =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        ((PowerSeries.X * PowerSeries.invUnitsSub (1 : Rˣ)) ^ k *
          (PowerSeries.invUnitsSub (1 : Rˣ)) ^ r) :=
  rLahPow_eq_inv_factorial_smul_mul_pow r k

/-- $r$-Lah--falling-factorial expansion of the series for
$\left(\frac{1}{1 - t}\right)^{x + r}$ on $|t| < 1$:
$\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} L^r(n, k) (x)_k\right) \frac{t^n}{n!} =
\left(\frac{1}{1 - t}\right)^{x + r}$. -/
theorem hasSum_sum_rLahNumber_descPochhammer_div_factorial (r : ℕ) (x : ℝ) {t : ℝ}
    (ht : |t| < 1) :
    HasSum
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (rLahNumber r n k : ℝ) * (descPochhammer ℝ k).eval x) *
          (t ^ n / (n.factorial : ℝ)))
      ((1 / (1 - t)) ^ (x + (r : ℝ))) := by
  simpa [ascPochhammer_eval_add_natCast_eq_sum_rLahNumber] using
    hasSum_ascPochhammer_div_factorial (x + (r : ℝ)) ht

/-- Convergent binomial-quotient expansion
$\sum_{k=0}^{\infty} \frac{1}{k!} \left(\frac{1}{1 - t}\right)^r \left(\frac{t}{1 - t}\right)^k
(x)_k = \left(\frac{1}{1 - t}\right)^{x + r}$ for $x \in \mathbb{R}$ and $t < \frac{1}{2}$. -/
theorem hasSum_descPochhammer_mul_div_one_sub_pow_add (r : ℕ) (x : ℝ) {t : ℝ} (ht : t < 1 / 2) :
    HasSum
      (fun k : ℕ ↦
        1 / (k.factorial : ℝ) * (1 / (1 - t)) ^ r * (t / (1 - t)) ^ k *
          (descPochhammer ℝ k).eval x)
      ((1 / (1 - t)) ^ (x + (r : ℝ))) := by
  have hpos : 0 < 1 / (1 - t) := by
    apply one_div_pos.mpr
    linarith
  have h := (hasSum_descPochhammer_mul_div_one_sub_pow x ht).mul_left ((1 / (1 - t)) ^ r)
  refine (h.congr_fun fun k ↦ ?_).trans_eq ?_
  · ring
  · rw [← Real.rpow_natCast (1 / (1 - t)) r, mul_comm, ← Real.rpow_add hpos]

/-- Shifted convergent exponential generating series
$\sum_{m=0}^{\infty} L^r(k + m, k) \frac{t^{k + m}}{(k + m)!} =
\frac{t^k}{k!} \left(\frac{1}{1 - t}\right)^{k + r}$ on $(-1, 1)$. -/
theorem hasSum_rLahNumber_div_factorial_add (r k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun m : ℕ ↦ (rLahNumber r (k + m) k : ℝ) * (t ^ (k + m) / ((k + m).factorial : ℝ)))
      ((t ^ k / (k.factorial : ℝ)) * (1 / (1 - t)) ^ (k + r)) := by
  by_cases hkr : 1 ≤ k + r
  · have h := (hasSum_choose_add_sub_one_mul_pow ((k + r : ℕ) : ℝ) ht).mul_left
        (t ^ k / (k.factorial : ℝ))
    refine (h.congr_fun fun m ↦ ?_).trans_eq ?_
    · have hch : Ring.choose (((k + r : ℕ) : ℝ) + (m : ℝ) - 1) m =
          ((k + r + m - 1).choose (k + r - 1) : ℝ) := by
        have harg : ((k + r : ℕ) : ℝ) + (m : ℝ) - 1 = ((k + r + m - 1 : ℕ) : ℝ) := by
          have h1 : 1 ≤ k + r + m := by omega
          rw [Nat.cast_sub h1]
          push_cast
          ring
        have hle : k + r - 1 ≤ k + r + m - 1 := by omega
        have hsub : k + r + m - 1 - (k + r - 1) = m := by omega
        rw [harg, Ring.choose_natCast, ← Nat.choose_symm hle, hsub]
      rw [hch]
      have hfacr : (k.factorial : ℝ) * (rLahNumber r (k + m) k : ℝ) =
          ((k + m).factorial : ℝ) * ((k + r + m - 1).choose (k + r - 1) : ℝ) := by
        have hnat := factorial_mul_rLahNumber (r := r) (n := k + m) (k := k) (by omega) hkr
        have heq : k + m + r - 1 = k + r + m - 1 := by omega
        rw [heq] at hnat
        exact_mod_cast hnat
      have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hkm0 : ((k + m).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + m))
      rw [pow_add t k m]
      field_simp [hk0, hkm0]
      calc
        (rLahNumber r (k + m) k : ℝ) * t ^ k * t ^ m * (k.factorial : ℝ)
            = ((k.factorial : ℝ) * (rLahNumber r (k + m) k : ℝ)) * (t ^ k * t ^ m) := by ring
        _ = (((k + m).factorial : ℝ) * ((k + r + m - 1).choose (k + r - 1) : ℝ)) *
              (t ^ k * t ^ m) := by rw [hfacr]
        _ = t ^ k * t ^ m * ((k + m).factorial : ℝ) *
              ((k + r + m - 1).choose (k + r - 1) : ℝ) := by ring
    · rw [Real.rpow_natCast]
  · have hk0 : k = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hk0 hr0
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun ?_ |>.trans_eq (by simp)
    intro m
    rcases m with _ | m
    · simp
    · rw [zero_add, rLahNumber_zero_right, Nat.zero_ascFactorial]; simp

/-- Shifted `tsum` exponential generating series
$\sum_{m=0}^{\infty} L^r(k + m, k) \frac{t^{k + m}}{(k + m)!} =
\frac{t^k}{k!} \left(\frac{1}{1 - t}\right)^{k + r}$ on $(-1, 1)$. -/
theorem rLahNumber_egf_tsum_add (r k : ℕ) {t : ℝ} (ht : |t| < 1) :
    ∑' m : ℕ, (rLahNumber r (k + m) k : ℝ) * (t ^ (k + m) / ((k + m).factorial : ℝ)) =
      (t ^ k / (k.factorial : ℝ)) * (1 / (1 - t)) ^ (k + r) :=
  (hasSum_rLahNumber_div_factorial_add r k ht).tsum_eq

/-- Double-series `tsum` form
$\left(\frac{1}{1 - t}\right)^{x + r} =
\sum_{k=0}^{\infty} \left(\sum_{m=0}^{\infty} L^r(k + m, k) \frac{t^{k + m}}{(k + m)!}\right)
(x)_k$ for $x \in \mathbb{R}$ and $-1 < t < \frac{1}{2}$. -/
theorem one_div_one_sub_rpow_add_eq_tsum_rLahNumber (r : ℕ) (x : ℝ) {t : ℝ} (ht1 : |t| < 1)
    (ht2 : t < 1 / 2) :
    (1 / (1 - t)) ^ (x + (r : ℝ)) =
      ∑' k : ℕ,
        (∑' m : ℕ, (rLahNumber r (k + m) k : ℝ) * (t ^ (k + m) / ((k + m).factorial : ℝ))) *
          (descPochhammer ℝ k).eval x := by
  rw [(hasSum_descPochhammer_mul_div_one_sub_pow_add r x ht2).tsum_eq.symm]
  refine tsum_congr fun k ↦ ?_
  rw [rLahNumber_egf_tsum_add r k ht1, pow_add]
  have h1 : 1 - t ≠ 0 := by linarith [(abs_lt.mp ht1).2]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [div_pow, one_pow]
  field_simp [h1, hk0]

/-- Full-index convergent exponential generating series
$\sum_{n=0}^{\infty} L^r(n, k) \frac{t^n}{n!} =
\frac{t^k}{k!} \left(\frac{1}{1 - t}\right)^{k + r}$ on $(-1, 1)$. -/
theorem hasSum_rLahNumber_div_factorial (r k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (rLahNumber r n k : ℝ) * (t ^ n / (n.factorial : ℝ)))
      ((t ^ k / (k.factorial : ℝ)) * (1 / (1 - t)) ^ (k + r)) := by
  have hzero :
      ∑ i ∈ Finset.range k, (rLahNumber r i k : ℝ) * (t ^ i / (i.factorial : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [rLahNumber_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul]
  rw [← add_zero ((t ^ k / (k.factorial : ℝ)) * (1 / (1 - t)) ^ (k + r)), ← hzero,
    ← hasSum_nat_add_iff k]
  simpa [add_comm] using hasSum_rLahNumber_div_factorial_add r k ht

/-- `tsum` exponential generating series
$\sum_{n=0}^{\infty} L^r(n, k) \frac{t^n}{n!} =
\frac{t^k}{k!} \left(\frac{1}{1 - t}\right)^{k + r}$ on $(-1, 1)$. -/
theorem rLahNumber_egf_tsum (r k : ℕ) {t : ℝ} (ht : |t| < 1) :
    ∑' n : ℕ, (rLahNumber r n k : ℝ) * (t ^ n / (n.factorial : ℝ)) =
      (t ^ k / (k.factorial : ℝ)) * (1 / (1 - t)) ^ (k + r) :=
  (hasSum_rLahNumber_div_factorial r k ht).tsum_eq

private lemma rLahNumber_egf_rhs_eq (r k : ℕ) {t : ℝ} (ht : |t| < 1) :
    (t ^ k / (k.factorial : ℝ)) * (1 / (1 - t)) ^ (k + r) =
      1 / (k.factorial : ℝ) * (1 / (1 - t)) ^ r * (1 / (1 - t) - 1) ^ k := by
  have hne : 1 - t ≠ 0 := by linarith [(abs_lt.mp ht).2]
  have hsub : 1 / (1 - t) - 1 = t / (1 - t) := by field_simp [hne]; ring
  rw [hsub, div_pow, pow_add]
  ring

/-- Shifted convergent exponential generating series in difference form
$\sum_{m=0}^{\infty} L^r(k + m, k) \frac{t^{k + m}}{(k + m)!} =
\frac{1}{k!} \left(\frac{1}{1 - t}\right)^r \left(\frac{1}{1 - t} - 1\right)^k$ on $(-1, 1)$. -/
theorem hasSum_rLahNumber_div_factorial_add_sub_one (r k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun m : ℕ ↦ (rLahNumber r (k + m) k : ℝ) * (t ^ (k + m) / ((k + m).factorial : ℝ)))
      (1 / (k.factorial : ℝ) * (1 / (1 - t)) ^ r * (1 / (1 - t) - 1) ^ k) := by
  rw [← rLahNumber_egf_rhs_eq r k ht]
  exact hasSum_rLahNumber_div_factorial_add r k ht

/-- Shifted `tsum` exponential generating series in difference form on $(-1, 1)$. -/
theorem rLahNumber_egf_tsum_add_sub_one (r k : ℕ) {t : ℝ} (ht : |t| < 1) :
    ∑' m : ℕ, (rLahNumber r (k + m) k : ℝ) * (t ^ (k + m) / ((k + m).factorial : ℝ)) =
      1 / (k.factorial : ℝ) * (1 / (1 - t)) ^ r * (1 / (1 - t) - 1) ^ k :=
  (hasSum_rLahNumber_div_factorial_add_sub_one r k ht).tsum_eq

/-- Full-index convergent exponential generating series in difference form
$\sum_{n=0}^{\infty} L^r(n, k) \frac{t^n}{n!} =
\frac{1}{k!} \left(\frac{1}{1 - t}\right)^r \left(\frac{1}{1 - t} - 1\right)^k$ on $(-1, 1)$. -/
theorem hasSum_rLahNumber_div_factorial_sub_one (r k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (rLahNumber r n k : ℝ) * (t ^ n / (n.factorial : ℝ)))
      (1 / (k.factorial : ℝ) * (1 / (1 - t)) ^ r * (1 / (1 - t) - 1) ^ k) := by
  rw [← rLahNumber_egf_rhs_eq r k ht]
  exact hasSum_rLahNumber_div_factorial r k ht

/-- `tsum` exponential generating series in difference form on $(-1, 1)$. -/
theorem rLahNumber_egf_tsum_sub_one (r k : ℕ) {t : ℝ} (ht : |t| < 1) :
    ∑' n : ℕ, (rLahNumber r n k : ℝ) * (t ^ n / (n.factorial : ℝ)) =
      1 / (k.factorial : ℝ) * (1 / (1 - t)) ^ r * (1 / (1 - t) - 1) ^ k :=
  (hasSum_rLahNumber_div_factorial_sub_one r k ht).tsum_eq

/-! ### $r$-Lah-Bell numbers, $r$-Lah-Bell polynomials, EGF, and Dobinski-like formula -/

/-- The $n$-th $r$-Lah-Bell number $\mathrm{LB}_n^{(r)} = \sum_{k=0}^{n} L^r(n, k)$. -/
def rLahBellNumber (r n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), rLahNumber r n k

/-- Unfolding identity for `rLahBellNumber`. -/
theorem rLahBellNumber_def (r n : ℕ) :
    rLahBellNumber r n = ∑ k ∈ Finset.range (n + 1), rLahNumber r n k :=
  rfl

/-- Base evaluation $\mathrm{LB}_0^{(r)} = 1$. -/
@[simp, grind =]
theorem rLahBellNumber_zero (r : ℕ) : rLahBellNumber r 0 = 1 := by
  simp [rLahBellNumber_def]

/-- Degree-$1$ evaluation $\mathrm{LB}_1^{(r)} = r + 1$. -/
theorem rLahBellNumber_one (r : ℕ) : rLahBellNumber r 1 = r + 1 := by
  simp [rLahBellNumber_def, Finset.sum_range_succ]

/-- Degree-$2$ evaluation $\mathrm{LB}_2^{(r)} = r (r + 1) + 2 (r + 1) + 1$. -/
theorem rLahBellNumber_two (r : ℕ) :
    rLahBellNumber r 2 = r * (r + 1) + 2 * (r + 1) + 1 := by
  simp only [rLahBellNumber_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, rLahNumber_self, rLahNumber_zero_right, Nat.ascFactorial_succ,
    Nat.ascFactorial_zero, rLahNumber_succ_succ, Nat.add_zero]
  ring

/-- Specialization $\mathrm{LB}_n^{(0)} = \mathrm{LB}_n$ recovering the Lah-Bell numbers at
$r = 0$. -/
@[simp, grind =]
theorem rLahBellNumber_zero_left (n : ℕ) : rLahBellNumber 0 n = lahBellNumber n := by
  simp [rLahBellNumber_def, lahBellNumber_def]

/-- The $n$-th $r$-Lah-Bell polynomial
$\mathrm{LB}_n^{(r)}(x) = \sum_{k=0}^{n} L^r(n, k) x^k$ evaluated at an element $x$ of a
semiring $R$. -/
def rLahBellPoly {R : Type*} [Semiring R] (r : ℕ) (x : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), (rLahNumber r n k : R) * x ^ k

/-- Unfolding identity for `rLahBellPoly`. -/
theorem rLahBellPoly_def {R : Type*} [Semiring R] (r : ℕ) (x : R) (n : ℕ) :
    rLahBellPoly r x n = ∑ k ∈ Finset.range (n + 1), (rLahNumber r n k : R) * x ^ k :=
  rfl

/-- Base evaluation $\mathrm{LB}_0^{(r)}(x) = 1$. -/
@[simp, grind =]
theorem rLahBellPoly_zero {R : Type*} [Semiring R] (r : ℕ) (x : R) :
    rLahBellPoly r x 0 = 1 := by
  simp [rLahBellPoly_def]

/-- Degree-$1$ evaluation $\mathrm{LB}_1^{(r)}(x) = r + x$. -/
theorem rLahBellPoly_one {R : Type*} [Semiring R] (r : ℕ) (x : R) :
    rLahBellPoly r x 1 = (r : R) + x := by
  simp [rLahBellPoly_def, Finset.sum_range_succ]

/-- Degree-$2$ evaluation
$\mathrm{LB}_2^{(r)}(x) = r (r + 1) + 2 (r + 1) x + x^2$. -/
theorem rLahBellPoly_two {R : Type*} [Semiring R] (r : ℕ) (x : R) :
    rLahBellPoly r x 2 = ((r * (r + 1) : ℕ) : R) + ((2 * (r + 1) : ℕ) : R) * x + x ^ 2 := by
  simp only [rLahBellPoly_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, mul_one, pow_one, rLahNumber_self, Nat.cast_one, one_mul,
    rLahNumber_zero_right, Nat.ascFactorial_succ, Nat.ascFactorial_zero,
    rLahNumber_succ_succ, Nat.add_zero]
  push_cast
  noncomm_ring

/-- Specialization $\mathrm{LB}_n^{(r)}(1) = \mathrm{LB}_n^{(r)}$ recovering the $r$-Lah-Bell
numbers at $x = 1$. -/
@[simp, grind =]
theorem rLahBellPoly_one_arg {R : Type*} [Semiring R] (r n : ℕ) :
    rLahBellPoly r (1 : R) n = (rLahBellNumber r n : R) := by
  simp [rLahBellPoly_def, rLahBellNumber_def]

/-- Evaluation $\mathrm{LB}_n^{(r)}(0) = \langle r \rangle_n$ at $x = 0$. -/
theorem rLahBellPoly_zero_arg {R : Type*} [Semiring R] (r n : ℕ) :
    rLahBellPoly r (0 : R) n = (r.ascFactorial n : R) := by
  rw [rLahBellPoly_def, Finset.sum_range_succ']
  simp

/-- Specialization $\mathrm{LB}_n^{(0)}(x) = \mathrm{LB}_n(x)$ recovering the Lah-Bell
polynomials at $r = 0$. -/
@[simp, grind =]
theorem rLahBellPoly_zero_left {R : Type*} [Semiring R] (x : R) (n : ℕ) :
    rLahBellPoly 0 x n = lahBellPoly x n := by
  simp [rLahBellPoly_def, lahBellPoly_def]

/-- Semiring homomorphisms preserve `rLahBellPoly`. -/
theorem map_rLahBellPoly {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S]
    [RingHomClass F R S] (f : F) (r : ℕ) (x : R) (n : ℕ) :
    f (rLahBellPoly r x n) = rLahBellPoly r (f x) n := by
  simp [rLahBellPoly_def, map_sum]

/-- `RingHom` specialization of `map_rLahBellPoly`. -/
theorem RingHom.map_rLahBellPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (r : ℕ) (x : R) (n : ℕ) :
    f (rLahBellPoly r x n) = rLahBellPoly r (f x) n :=
  Papers.arxiv_2503_10124.map_rLahBellPoly f r x n

/-- The $n$-th formal $r$-Lah-Bell polynomial
$\mathrm{LB}_n^{(r)}(X) = \sum_{k=0}^{n} L^r(n, k) X^k \in R[X]$ over a semiring $R$. -/
noncomputable def rLahBellPolynomial (R : Type*) [Semiring R] (r n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (rLahNumber r n k : R) * Polynomial.X ^ k

/-- Unfolding identity for `rLahBellPolynomial`. -/
theorem rLahBellPolynomial_def (R : Type*) [Semiring R] (r n : ℕ) :
    rLahBellPolynomial R r n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (rLahNumber r n k : R) * Polynomial.X ^ k :=
  rfl

/-- Evaluating `rLahBellPolynomial R r n` at $x \in R$ gives `rLahBellPoly r x n`. -/
@[simp, grind =]
theorem eval_rLahBellPolynomial {R : Type*} [Semiring R] (r n : ℕ) (x : R) :
    (rLahBellPolynomial R r n).eval x = rLahBellPoly r x n := by
  simp [rLahBellPolynomial_def, rLahBellPoly_def, Polynomial.eval_finsetSum]

/-- The $k$-th coefficient of `rLahBellPolynomial R r n` is $L^r(n, k)$. -/
@[simp, grind =]
theorem coeff_rLahBellPolynomial {R : Type*} [Semiring R] (r n k : ℕ) :
    (rLahBellPolynomial R r n).coeff k = (rLahNumber r n k : R) := by
  rw [rLahBellPolynomial_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm; simp [rLahNumber_eq_zero_of_lt (by omega : n < k)]

/-- Algebra evaluation of `rLahBellPolynomial R r n` at $a \in A$ equals `rLahBellPoly r a n`. -/
@[simp, grind =]
theorem aeval_rLahBellPolynomial {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (r n : ℕ) (a : A) :
    Polynomial.aeval a (rLahBellPolynomial R r n) = rLahBellPoly r a n := by
  simp [rLahBellPolynomial_def, rLahBellPoly_def, map_sum]

/-- Mapping `rLahBellPolynomial` along a semiring homomorphism. -/
@[simp]
theorem map_rLahBellPolynomial {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (r n : ℕ) :
    (rLahBellPolynomial R r n).map f = rLahBellPolynomial S r n := by
  simp [rLahBellPolynomial_def, Polynomial.map_sum]

/-- Specialization `rLahBellPolynomial R 0 n = lahBellPolynomial R n`. -/
@[simp, grind =]
theorem rLahBellPolynomial_zero_left (R : Type*) [Semiring R] (n : ℕ) :
    rLahBellPolynomial R 0 n = lahBellPolynomial R n := by
  simp [rLahBellPolynomial_def, lahBellPolynomial_def]

/-- Formal exponential generating series
$\left(\frac{1}{1 - X}\right)^r \exp\!\left(x \left(\frac{1}{1 - X} - 1\right)\right) =
\sum_{n=0}^{\infty} \mathrm{LB}_n^{(r)}(x) \frac{X^n}{n!}$ in $R\llbracket X \rrbracket$ over
any commutative $\mathbb{Q}$-algebra $R$. -/
theorem subst_exp_rLahBellPoly {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (x : R) :
    (PowerSeries.invUnitsSub (1 : Rˣ)) ^ r *
        (PowerSeries.exp R).subst (PowerSeries.C x * (PowerSeries.invUnitsSub (1 : Rˣ) - 1)) =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * rLahBellPoly r x n := by
  rw [subst_exp_lahBellPoly]
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, rLahBellPoly_def, Finset.mul_sum]
  calc
    ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 ((PowerSeries.invUnitsSub (1 : Rˣ)) ^ r) *
          PowerSeries.coeff p.2
            (PowerSeries.mk fun m ↦
              algebraMap ℚ R (1 / (m.factorial : ℚ)) * lahBellPoly x m)
        = ∑ p ∈ Finset.antidiagonal n,
            ∑ k ∈ Finset.range (n + 1),
              PowerSeries.coeff p.1 ((PowerSeries.invUnitsSub (1 : Rˣ)) ^ r) *
                (algebraMap ℚ R (1 / (p.2.factorial : ℚ)) *
                  ((Nat.lahNumber p.2 k : R) * x ^ k)) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [PowerSeries.coeff_mk, lahBellPoly_def, Finset.mul_sum, Finset.mul_sum]
          have hp2 : p.2 ≤ n := (Finset.mem_antidiagonal.mp hp) ▸ Nat.le_add_left p.2 p.1
          refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp2)) fun k hk hkp ↦ ?_
          have hlt : p.2 < k := by
            rw [Finset.mem_range, not_lt] at hkp
            exact hkp
          rw [Nat.lahNumber_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, mul_zero, mul_zero]
    _ = ∑ k ∈ Finset.range (n + 1),
          (∑ p ∈ Finset.antidiagonal n,
            PowerSeries.coeff p.1 ((PowerSeries.invUnitsSub (1 : Rˣ)) ^ r) *
              PowerSeries.coeff p.2 (lahPow R k)) * x ^ k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [coeff_lahPow, div_eq_inv_mul, ← map_natCast (algebraMap ℚ R),
            map_mul, map_one]
          ring
    _ = ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff n ((PowerSeries.invUnitsSub (1 : Rˣ)) ^ r * lahPow R k) * x ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [PowerSeries.coeff_mul]
    _ = ∑ k ∈ Finset.range (n + 1),
          algebraMap ℚ R (1 / (n.factorial : ℚ)) * ((rLahNumber r n k : R) * x ^ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hcomm :
              (PowerSeries.invUnitsSub (1 : Rˣ) : PowerSeries R) ^ r *
                  (PowerSeries.X * PowerSeries.invUnitsSub (1 : Rˣ)) ^ k =
                (PowerSeries.X * PowerSeries.invUnitsSub (1 : Rˣ)) ^ k *
                  (PowerSeries.invUnitsSub (1 : Rˣ)) ^ r :=
            mul_comm _ _
          rw [lahPow_eq_inv_factorial_smul_pow, mul_smul_comm, hcomm,
            ← rLahPow_eq_inv_factorial_smul_mul_pow, coeff_rLahPow, one_div, div_eq_inv_mul,
            ← map_natCast (algebraMap ℚ R), map_mul]
          ring

private lemma hasSum_pow_div_factorial_real (u : ℝ) :
    HasSum (fun k : ℕ ↦ u ^ k / (k.factorial : ℝ)) (Real.exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp u

/-- Convergent real exponential generating function
$\sum_{n=0}^{\infty} \mathrm{LB}_n^{(r)}(x) \frac{t^n}{n!} =
\left(\frac{1}{1 - t}\right)^r \exp\!\left(x \left(\frac{1}{1 - t} - 1\right)\right)$ for all
$r \in \mathbb{N}$, $x \in \mathbb{R}$, and $|t| < 1$. -/
theorem hasSum_rLahBellPoly_div_factorial (r : ℕ) (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ rLahBellPoly r x n * (t ^ n / (n.factorial : ℝ)))
      ((1 / (1 - t)) ^ r * Real.exp (x * (1 / (1 - t) - 1))) := by
  let f : ℕ → ℕ → ℝ := fun k n ↦ (rLahNumber r n k : ℝ) * x ^ k * (t ^ n / (n.factorial : ℝ))
  have ht_abs : |(|t|)| < 1 := by simpa using ht
  have hnorm_row : ∀ k : ℕ, HasSum (fun n : ℕ ↦ ‖f k n‖)
      ((1 / (1 - |t|)) ^ r * ((|x| * (|t| / (1 - |t|))) ^ k / (k.factorial : ℝ))) := by
    intro k
    have hk := (hasSum_rLahNumber_div_factorial r k ht_abs).mul_left (|x| ^ k)
    refine (hk.congr_fun fun n ↦ ?_).trans_eq ?_
    · rw [Real.norm_eq_abs]; dsimp only [f]
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_pow,
        abs_of_nonneg (a := (rLahNumber r n k : ℝ)) (Nat.cast_nonneg _),
        abs_of_nonneg (a := (n.factorial : ℝ)) (Nat.cast_nonneg _)]
      ring
    · have h1 : 1 - |t| ≠ 0 := by linarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2]
      have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      simp only [pow_add, mul_pow, div_pow, one_pow]
      field_simp [h1, hk0]
  have hnorm_sum : Summable (fun p : ℕ × ℕ ↦ ‖Function.uncurry f p‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun k ↦ (hnorm_row k).summable, ?_⟩
    exact ((hasSum_pow_div_factorial_real (|x| * (|t| / (1 - |t|)))).mul_left
      ((1 / (1 - |t|)) ^ r)).summable.congr fun k ↦ ((hnorm_row k).tsum_eq).symm
  have hf_sum : Summable (Function.uncurry f) := Summable.of_norm hnorm_sum
  have hcol_eq : ∀ n : ℕ, (∑' k : ℕ, f k n) = rLahBellPoly r x n * (t ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · simp only [f, rLahBellPoly_def, Finset.sum_mul]
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk; dsimp [f]
      rw [rLahNumber_eq_zero_of_lt (by omega : n < k), Nat.cast_zero, zero_mul, zero_mul]
  have hrow_eq : ∀ k : ℕ, HasSum (fun n : ℕ ↦ f k n)
      ((1 / (1 - t)) ^ r * ((x * (t / (1 - t))) ^ k / (k.factorial : ℝ))) := by
    intro k
    refine ((hasSum_rLahNumber_div_factorial r k ht).mul_left (x ^ k)).congr_fun
      (fun n ↦ by dsimp [f]; ring) |>.trans_eq ?_
    have h1 : 1 - t ≠ 0 := by linarith [(abs_lt.mp ht).2]
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [pow_add, mul_pow, div_pow, one_pow]
    field_simp [h1, hk0]
  have hsummable_col : Summable (fun n : ℕ ↦ rLahBellPoly r x n * (t ^ n / (n.factorial : ℝ))) :=
    hf_sum.prod_symm.prod.congr hcol_eq
  rw [hsummable_col.hasSum_iff]
  calc
    (∑' n : ℕ, rLahBellPoly r x n * (t ^ n / (n.factorial : ℝ)))
        = ∑' n : ℕ, ∑' k : ℕ, f k n := tsum_congr fun n ↦ (hcol_eq n).symm
    _ = ∑' k : ℕ, ∑' n : ℕ, f k n := hf_sum.tsum_comm
    _ = ∑' k : ℕ, (1 / (1 - t)) ^ r * ((x * (t / (1 - t))) ^ k / (k.factorial : ℝ)) :=
          tsum_congr fun k ↦ (hrow_eq k).tsum_eq
    _ = (1 / (1 - t)) ^ r * ∑' k : ℕ, (x * (t / (1 - t))) ^ k / (k.factorial : ℝ) :=
          tsum_mul_left
    _ = (1 / (1 - t)) ^ r * Real.exp (x * (t / (1 - t))) := by
          rw [(hasSum_pow_div_factorial_real _).tsum_eq]
    _ = (1 / (1 - t)) ^ r * Real.exp (x * (1 / (1 - t) - 1)) := by
          have hne : 1 - t ≠ 0 := by linarith [(abs_lt.mp ht).2]
          congr 3; field_simp [hne]; ring

/-- `tsum` exponential generating function
$\left(\frac{1}{1 - t}\right)^r \exp\!\left(x \left(\frac{1}{1 - t} - 1\right)\right) =
\sum_{n=0}^{\infty} \mathrm{LB}_n^{(r)}(x) \frac{t^n}{n!}$ for all $r \in \mathbb{N}$,
$x \in \mathbb{R}$, and $|t| < 1$. -/
theorem rLahBellPoly_egf_tsum (r : ℕ) (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    (1 / (1 - t)) ^ r * Real.exp (x * (1 / (1 - t) - 1)) =
      ∑' n : ℕ, rLahBellPoly r x n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_rLahBellPoly_div_factorial r x ht).tsum_eq.symm

private lemma hasSum_descFactorial_div_factorial_mul_pow (x : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ ↦ ((k.descFactorial j : ℝ) / (k.factorial : ℝ)) * x ^ k)
      (x ^ j * Real.exp x) := by
  have hzero :
      ∑ i ∈ Finset.range j, ((i.descFactorial j : ℝ) / (i.factorial : ℝ)) * x ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_div, zero_mul]
  rw [← add_zero (x ^ j * Real.exp x), ← hzero, ← hasSum_nat_add_iff j]
  refine ((hasSum_pow_div_factorial_real x).mul_left (x ^ j)).congr_fun fun m ↦ ?_
  have hdesc : (m + j).descFactorial j * m.factorial = (m + j).factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm j.factorial]
    simpa [Nat.add_sub_cancel] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j m)
  have hdescr : ((m + j).descFactorial j : ℝ) * (m.factorial : ℝ) = ((m + j).factorial : ℝ) := by
    exact_mod_cast hdesc
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmj0 : ((m + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + j))
  rw [pow_add x m j]
  field_simp [hm0, hmj0]
  calc
    ((m + j).descFactorial j : ℝ) * x ^ m * x ^ j * (m.factorial : ℝ)
        = (((m + j).descFactorial j : ℝ) * (m.factorial : ℝ)) * (x ^ m * x ^ j) := by ring
    _ = ((m + j).factorial : ℝ) * x ^ m * x ^ j := by rw [hdescr]; ring

/-- Convergent Dobinski-like series
$\sum_{k=0}^{\infty} e^{-x} \frac{\langle k + r \rangle_n}{k!} x^k = \mathrm{LB}_n^{(r)}(x)$
holding unconditionally for all $r \in \mathbb{N}$, $x \in \mathbb{R}$, and $n \in \mathbb{N}$. -/
theorem hasSum_rLahBellPoly_dobinski (r : ℕ) (x : ℝ) (n : ℕ) :
    HasSum
      (fun k : ℕ ↦ Real.exp (-x) * ((((k + r).ascFactorial n : ℝ) / (k.factorial : ℝ)) * x ^ k))
      (rLahBellPoly r x n) := by
  have hsum : HasSum (fun k : ℕ ↦ (((k + r).ascFactorial n : ℝ) / (k.factorial : ℝ)) * x ^ k)
      (Real.exp x * rLahBellPoly r x n) := by
    have hfin : HasSum
        (fun k : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
          (rLahNumber r n j : ℝ) * (((k.descFactorial j : ℝ) / (k.factorial : ℝ)) * x ^ k))
        (∑ j ∈ Finset.range (n + 1), (rLahNumber r n j : ℝ) * (x ^ j * Real.exp x)) :=
      hasSum_sum fun j _ ↦ (hasSum_descFactorial_div_factorial_mul_pow x j).mul_left _
    refine (hfin.congr_fun fun k ↦ ?_).trans_eq ?_
    · have h1 := ascPochhammer_eval_add_natCast_eq_sum_rLahNumber (R := ℝ) r n (k : ℝ)
      rw [← Nat.cast_add, ascPochhammer_nat_eq_natCast_ascFactorial] at h1
      simp_rw [descPochhammer_eval_eq_descFactorial] at h1
      rw [h1, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · congr 1
      rw [rLahBellPoly_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine (hsum.mul_left (Real.exp (-x))).trans_eq ?_
  congr 1
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Dobinski-like `tsum` formula
$\mathrm{LB}_n^{(r)}(x) = e^{-x} \sum_{k=0}^{\infty} \frac{\langle k + r \rangle_n}{k!} x^k$ for
all $r \in \mathbb{N}$, $x \in \mathbb{R}$, and $n \in \mathbb{N}$. -/
theorem rLahBellPoly_eq_exp_neg_mul_tsum (r : ℕ) (x : ℝ) (n : ℕ) :
    rLahBellPoly r x n =
      Real.exp (-x) * ∑' k : ℕ, (((k + r).ascFactorial n : ℝ) / (k.factorial : ℝ)) * x ^ k := by
  rw [← tsum_mul_left]
  exact (hasSum_rLahBellPoly_dobinski r x n).tsum_eq.symm

/-- Rising-Pochhammer `tsum` form of the Dobinski-like formula for $\mathrm{LB}_n^{(r)}(x)$ holding
for all $r \in \mathbb{N}$, $x \in \mathbb{R}$, and $n \in \mathbb{N}$. -/
theorem rLahBellPoly_eq_exp_neg_mul_tsum_ascPochhammer (r : ℕ) (x : ℝ) (n : ℕ) :
    rLahBellPoly r x n =
      Real.exp (-x) *
        ∑' k : ℕ, ((ascPochhammer ℝ n).eval ((k : ℝ) + (r : ℝ)) / (k.factorial : ℝ)) * x ^ k := by
  simp_rw [← Nat.cast_add, ascPochhammer_nat_eq_natCast_ascFactorial]
  exact rLahBellPoly_eq_exp_neg_mul_tsum r x n

/-! ### Shifted Euler operators and operational representation -/

private lemma coe_sum_smoothFunctions {ι : Type*} (s : Finset ι) (g : ι → smoothFunctions)
    (x : ℝ) : (((∑ i ∈ s, g i : smoothFunctions) : ℝ → ℝ) x) = ∑ i ∈ s, (g i : ℝ → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih

@[simp]
private lemma end_mul_apply (T S : Module.End ℝ smoothFunctions) (f : smoothFunctions) :
    (T * S) f = T (S f) := rfl

private lemma natCast_end_apply (d : ℕ) (f : smoothFunctions) :
    (d : Module.End ℝ smoothFunctions) f = (d : ℝ) • f := by
  induction d with
  | zero => simp
  | succ d ih => simp [LinearMap.add_apply, ih, add_smul]

private lemma aeval_algebraMap_eq {A : Type*} [Semiring A] [Algebra ℝ A] (r : ℝ) (p : ℝ[X]) :
    Polynomial.aeval (algebraMap ℝ A r) p = algebraMap ℝ A (p.eval r) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

/-- Action of $\langle XD + r \rangle_n$ on `monomialSmooth m`:
$\langle XD + r \rangle_n (x^m) = \langle m + r \rangle_n x^m$. -/
theorem aeval_ascPochhammer_eulerOp_add_monomialSmooth (r n m : ℕ) :
    Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ n)
        (monomialSmooth m) =
      ((m + r).ascFactorial n : ℝ) • monomialSmooth m := by
  have h := aeval_eulerOp_add_algebraMap_monomialSmooth (r : ℝ) (ascPochhammer ℝ n) m
  have hr : algebraMap ℝ (Module.End ℝ smoothFunctions) (r : ℝ) =
      (r : Module.End ℝ smoothFunctions) :=
    map_natCast (algebraMap ℝ (Module.End ℝ smoothFunctions)) r
  rw [hr, ← Nat.cast_add, ascPochhammer_nat_eq_natCast_ascFactorial] at h
  exact h

/-- Normal-ordered operator identity
$\langle XD + r \rangle_n = \sum_{k=0}^{n} L^r(n, k) X^k D^k$ in
`Module.End ℝ smoothFunctions`. -/
theorem aeval_ascPochhammer_eulerOp_add_natCast_eq_sum_rLahNumber (r n : ℕ) :
    Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ n) =
      ∑ k ∈ Finset.range (n + 1),
        (rLahNumber r n k : Module.End ℝ smoothFunctions) * (mulXOp ^ k * derivOp ^ k) := by
  have hcomp := congrArg (Polynomial.aeval eulerOp)
    (ascPochhammer_comp_X_add_natCast_eq_sum_rLahNumber ℝ r n)
  rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, map_natCast] at hcomp
  rw [hcomp, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, ← mulXOp_pow_mul_derivOp_pow_eq_aeval_descPochhammer, Nat.cast_smul_eq_nsmul,
    nsmul_eq_mul]

/-- Monomial verification
$\langle XD + r \rangle_n (x^m) = \sum_{k=0}^{n} L^r(n, k) X^k D^k (x^m)$. -/
theorem aeval_ascPochhammer_eulerOp_add_monomialSmooth_eq_sum (r n m : ℕ) :
    Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ n)
        (monomialSmooth m) =
      ∑ k ∈ Finset.range (n + 1),
        (rLahNumber r n k : ℝ) • ((mulXOp ^ k * derivOp ^ k) (monomialSmooth m)) := by
  rw [aeval_ascPochhammer_eulerOp_add_natCast_eq_sum_rLahNumber, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [end_mul_apply, natCast_end_apply]

/-- Operational representation of the $r$-Lah-Bell polynomials:
$\frac{1}{e^x} \left(\langle XD + r \rangle_n e^x\right) = \mathrm{LB}_n^{(r)}(x)$ for all
$r, n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem inv_exp_mul_aeval_ascPochhammer_eulerOp_add_expSmooth (r n : ℕ) (x : ℝ) :
    1 / Real.exp x *
        ((Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ n)
          expSmooth : smoothFunctions) : ℝ → ℝ) x =
      rLahBellPoly r x n := by
  rw [aeval_ascPochhammer_eulerOp_add_natCast_eq_sum_rLahNumber, LinearMap.sum_apply,
    coe_sum_smoothFunctions]
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          ((((rLahNumber r n k : Module.End ℝ smoothFunctions) * (mulXOp ^ k * derivOp ^ k))
            expSmooth : smoothFunctions) : ℝ → ℝ) x =
        ∑ k ∈ Finset.range (n + 1), (rLahNumber r n k : ℝ) * (x ^ k * Real.exp x) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [end_mul_apply, end_mul_apply, derivOp_pow_expSmooth, natCast_end_apply,
      Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul, mulXOp_pow_apply, expSmooth_apply]
  rw [hsum, rLahBellPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp0 : Real.exp x ≠ 0 := Real.exp_ne_zero x
  field_simp [hexp0]

/-! ### Shifted Euler-operator decompositions and Spivey-type recurrence for $r$-Lah-Bell -/

/-- Shifted Euler operator factorizations
$\langle XD + r \rangle_{n + m} = \langle XD + r \rangle_m \langle XD + r + m \rangle_n =
\langle XD + r + m \rangle_n \langle XD + r \rangle_m$ in `Module.End ℝ smoothFunctions`. -/
theorem aeval_ascPochhammer_eulerOp_add_natCast_add_eq_mul (r m n : ℕ) :
    Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ (n + m)) =
      Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ m) *
        Polynomial.aeval
          (eulerOp + (r : Module.End ℝ smoothFunctions) + (m : Module.End ℝ smoothFunctions))
          (ascPochhammer ℝ n) ∧
    Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ (n + m)) =
      Polynomial.aeval
        (eulerOp + (r : Module.End ℝ smoothFunctions) + (m : Module.End ℝ smoothFunctions))
        (ascPochhammer ℝ n) *
      Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ m) := by
  refine ⟨?_, aeval_ascPochhammer_add_eq_mul (R := ℝ) (eulerOp + (r : Module.End ℝ smoothFunctions))
    m n⟩
  rw [add_comm n m, ← ascPochhammer_mul ℝ m n, map_mul, Polynomial.aeval_comp, map_add,
    Polynomial.aeval_X, map_natCast]

/-- Shift-and-expand commutation identity
$\langle XD + r + m \rangle_n X^k =
X^k \sum_{l=0}^{n} \binom{n}{l} \langle XD + r \rangle_l \langle m + k \rangle_{n - l}$ in
`Module.End ℝ smoothFunctions`, holding for all $r, m, n, k \in \mathbb{N}$. -/
theorem aeval_ascPochhammer_eulerOp_add_add_mul_mulXOp_pow (r m n k : ℕ) :
    Polynomial.aeval
        (eulerOp + (r : Module.End ℝ smoothFunctions) + (m : Module.End ℝ smoothFunctions))
        (ascPochhammer ℝ n) *
        mulXOp ^ k =
      mulXOp ^ k * ∑ l ∈ Finset.range (n + 1),
        (n.choose l : Module.End ℝ smoothFunctions) *
          Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ l) *
          ((m + k).ascFactorial (n - l) : Module.End ℝ smoothFunctions) := by
  have hc : Commute ((r : Module.End ℝ smoothFunctions) + (m : Module.End ℝ smoothFunctions))
      mulXOp :=
    (Nat.cast_commute r mulXOp).add_left (Nat.cast_commute m mulXOp)
  rw [add_assoc eulerOp (r : Module.End ℝ smoothFunctions) (m : Module.End ℝ smoothFunctions),
    aeval_eulerOp_add_mul_mulXOp_pow hc]
  have hrhs : eulerOp + ((r : Module.End ℝ smoothFunctions) + (m : Module.End ℝ smoothFunctions)) +
      (k : Module.End ℝ smoothFunctions) =
      (eulerOp + (r : Module.End ℝ smoothFunctions)) +
        ((m + k : ℕ) : Module.End ℝ smoothFunctions) := by
    rw [Nat.cast_add]; abel
  rw [hrhs, ascPochhammer_aeval_add
    (Nat.cast_commute (m + k) (eulerOp + (r : Module.End ℝ smoothFunctions))).symm n]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 1
  have hcast : ((m + k : ℕ) : Module.End ℝ smoothFunctions) =
      algebraMap ℝ (Module.End ℝ smoothFunctions) ((m + k : ℕ) : ℝ) := by simp
  rw [hcast, aeval_algebraMap_eq, ascPochhammer_nat_eq_natCast_ascFactorial, map_natCast]

/-- Normal-ordered operator decomposition
$\langle XD + r \rangle_{n + m} = \sum_{k=0}^{m} \sum_{l=0}^{n} \binom{n}{l} L^r(m, k)
\langle m + k \rangle_{n - l} X^k \langle XD + r \rangle_l D^k$ in
`Module.End ℝ smoothFunctions`. -/
theorem aeval_ascPochhammer_eulerOp_add_natCast_add (r m n : ℕ) :
    Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ (n + m)) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        (n.choose l : Module.End ℝ smoothFunctions) *
          (rLahNumber r m k : Module.End ℝ smoothFunctions) *
          ((m + k).ascFactorial (n - l) : Module.End ℝ smoothFunctions) *
          (mulXOp ^ k *
            Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ l) *
            derivOp ^ k) := by
  rw [(aeval_ascPochhammer_eulerOp_add_natCast_add_eq_mul r m n).2,
    aeval_ascPochhammer_eulerOp_add_natCast_eq_sum_rLahNumber r m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomm_r :
      Polynomial.aeval
          (eulerOp + (r : Module.End ℝ smoothFunctions) + (m : Module.End ℝ smoothFunctions))
          (ascPochhammer ℝ n) *
          ((rLahNumber r m k : Module.End ℝ smoothFunctions) * (mulXOp ^ k * derivOp ^ k)) =
        (rLahNumber r m k : Module.End ℝ smoothFunctions) *
          ((Polynomial.aeval
            (eulerOp + (r : Module.End ℝ smoothFunctions) + (m : Module.End ℝ smoothFunctions))
            (ascPochhammer ℝ n) * mulXOp ^ k) * derivOp ^ k) := by
    rw [← mul_assoc,
      (Nat.cast_commute (rLahNumber r m k)
        (Polynomial.aeval
          (eulerOp + (r : Module.End ℝ smoothFunctions) + (m : Module.End ℝ smoothFunctions))
          (ascPochhammer ℝ n))).symm.eq]
    simp only [mul_assoc]
  rw [hcomm_r, aeval_ascPochhammer_eulerOp_add_add_mul_mulXOp_pow, Finset.mul_sum, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hc1 := Nat.cast_commute (n.choose l) (mulXOp ^ k)
  have hc2 := Nat.cast_commute ((m + k).ascFactorial (n - l))
    (mulXOp ^ k *
      Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ l))
  have hc3 := Nat.cast_commute (rLahNumber r m k) (n.choose l : Module.End ℝ smoothFunctions)
  calc
    (rLahNumber r m k : Module.End ℝ smoothFunctions) *
        (mulXOp ^ k * ((n.choose l : Module.End ℝ smoothFunctions) *
          Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ l) *
          ((m + k).ascFactorial (n - l) : Module.End ℝ smoothFunctions)) * derivOp ^ k)
        = (rLahNumber r m k : Module.End ℝ smoothFunctions) *
            (((mulXOp ^ k * (n.choose l : Module.End ℝ smoothFunctions)) *
              Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions))
                (ascPochhammer ℝ l) *
              ((m + k).ascFactorial (n - l) : Module.End ℝ smoothFunctions)) * derivOp ^ k) := by
          simp only [mul_assoc]
    _ = (rLahNumber r m k : Module.End ℝ smoothFunctions) *
          (((n.choose l : Module.End ℝ smoothFunctions) *
            ((mulXOp ^ k *
              Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions))
                (ascPochhammer ℝ l)) *
              ((m + k).ascFactorial (n - l) : Module.End ℝ smoothFunctions))) * derivOp ^ k) := by
          rw [← hc1.eq]; simp only [mul_assoc]
    _ = ((rLahNumber r m k : Module.End ℝ smoothFunctions) *
            (n.choose l : Module.End ℝ smoothFunctions)) *
          ((m + k).ascFactorial (n - l) : Module.End ℝ smoothFunctions) *
          (mulXOp ^ k *
            Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ l) *
            derivOp ^ k) := by
          rw [← hc2.eq]; simp only [mul_assoc]
    _ = (n.choose l : Module.End ℝ smoothFunctions) *
          (rLahNumber r m k : Module.End ℝ smoothFunctions) *
          ((m + k).ascFactorial (n - l) : Module.End ℝ smoothFunctions) *
          (mulXOp ^ k *
            Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions)) (ascPochhammer ℝ l) *
            derivOp ^ k) := by
          rw [hc3.eq]

/-- Spivey-type recurrence relation for real $r$-Lah-Bell polynomials:
$\mathrm{LB}_{n + m}^{(r)}(x) = \sum_{k=0}^{m} \sum_{l=0}^{n} \binom{n}{l} L^r(m, k)
\langle m + k \rangle_{n - l} x^k \mathrm{LB}_l^{(r)}(x)$ for all $r, m, n \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem rLahBellPoly_add_real (r m n : ℕ) (x : ℝ) :
    rLahBellPoly r x (n + m) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * (rLahNumber r m k : ℝ) * ((m + k).ascFactorial (n - l) : ℝ) *
          x ^ k * rLahBellPoly r x l := by
  rw [← inv_exp_mul_aeval_ascPochhammer_eulerOp_add_expSmooth r (n + m) x,
    aeval_ascPochhammer_eulerOp_add_natCast_add r m n, LinearMap.sum_apply,
    coe_sum_smoothFunctions, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.sum_apply, coe_sum_smoothFunctions, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let c : ℕ := n.choose l * rLahNumber r m k * (m + k).ascFactorial (n - l)
  have hcast :
      (n.choose l : Module.End ℝ smoothFunctions) *
          (rLahNumber r m k : Module.End ℝ smoothFunctions) *
          ((m + k).ascFactorial (n - l) : Module.End ℝ smoothFunctions) =
        (c : Module.End ℝ smoothFunctions) := by simp [c]
  rw [hcast, end_mul_apply, end_mul_apply, end_mul_apply, derivOp_pow_expSmooth,
    natCast_end_apply, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul, mulXOp_pow_apply]
  have hl := inv_exp_mul_aeval_ascPochhammer_eulerOp_add_expSmooth r l x
  calc
    1 / Real.exp x *
        ((c : ℝ) * (x ^ k *
          ((Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions))
            (ascPochhammer ℝ l) expSmooth : smoothFunctions) : ℝ → ℝ) x))
        = (c : ℝ) * x ^ k *
            (1 / Real.exp x *
              ((Polynomial.aeval (eulerOp + (r : Module.End ℝ smoothFunctions))
                (ascPochhammer ℝ l) expSmooth : smoothFunctions) : ℝ → ℝ) x) := by ring
    _ = (c : ℝ) * x ^ k * rLahBellPoly r x l := by rw [hl]
    _ = (n.choose l : ℝ) * (rLahNumber r m k : ℝ) * ((m + k).ascFactorial (n - l) : ℝ) *
          x ^ k * rLahBellPoly r x l := by simp only [c, Nat.cast_mul]

/-- Spivey-type polynomial identity for `rLahBellPolynomial R` over any semiring $R$. -/
theorem rLahBellPolynomial_add (R : Type*) [Semiring R] (r m n : ℕ) :
    rLahBellPolynomial R r (n + m) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        Polynomial.C
          ((n.choose l * rLahNumber r m k * (m + k).ascFactorial (n - l) : ℕ) : R) *
          Polynomial.X ^ k * rLahBellPolynomial R r l := by
  have hreal : rLahBellPolynomial ℝ r (n + m) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        Polynomial.C
          ((n.choose l * rLahNumber r m k * (m + k).ascFactorial (n - l) : ℕ) : ℝ) *
          Polynomial.X ^ k * rLahBellPolynomial ℝ r l := by
    apply Polynomial.funext; intro x
    rw [eval_rLahBellPolynomial, rLahBellPoly_add_real r m n x, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [eval_rLahBellPolynomial]
  have hnat : rLahBellPolynomial ℕ r (n + m) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        Polynomial.C (n.choose l * rLahNumber r m k * (m + k).ascFactorial (n - l)) *
          Polynomial.X ^ k * rLahBellPolynomial ℕ r l := by
    ext d
    apply Nat.cast_injective (R := ℝ)
    have hd := congrArg (fun p : ℝ[X] ↦ p.coeff d) hreal
    have hmapL : rLahBellPolynomial ℝ r (n + m) =
        (rLahBellPolynomial ℕ r (n + m)).map (Nat.castRingHom ℝ) :=
      (map_rLahBellPolynomial (Nat.castRingHom ℝ) r (n + m)).symm
    have hmapR :
        (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
          Polynomial.C
            ((n.choose l * rLahNumber r m k * (m + k).ascFactorial (n - l) : ℕ) : ℝ) *
            Polynomial.X ^ k * rLahBellPolynomial ℝ r l) =
          (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
            Polynomial.C (n.choose l * rLahNumber r m k * (m + k).ascFactorial (n - l)) *
              Polynomial.X ^ k * rLahBellPolynomial ℕ r l).map (Nat.castRingHom ℝ) := by
      simp [Polynomial.map_sum, map_rLahBellPolynomial]
    rw [hmapL, hmapR, Polynomial.coeff_map, Polynomial.coeff_map] at hd
    exact hd
  simpa [Polynomial.map_sum, map_rLahBellPolynomial] using
    congrArg (Polynomial.map (Nat.castRingHom R)) hnat

/-- Spivey-type recurrence relation for `rLahBellPoly` over any commutative semiring $R$:
$\mathrm{LB}_{n + m}^{(r)}(x) = \sum_{k=0}^{m} \sum_{l=0}^{n} \binom{n}{l} L^r(m, k)
\langle m + k \rangle_{n - l} x^k \mathrm{LB}_l^{(r)}(x)$. -/
theorem rLahBellPoly_add {R : Type*} [CommSemiring R] (r m n : ℕ) (x : R) :
    rLahBellPoly r x (n + m) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        (n.choose l : R) * (rLahNumber r m k : R) * ((m + k).ascFactorial (n - l) : R) *
          x ^ k * rLahBellPoly r x l := by
  have h := congrArg (Polynomial.eval x) (rLahBellPolynomial_add R r m n)
  rw [eval_rLahBellPolynomial, Polynomial.eval_finsetSum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [eval_rLahBellPolynomial]

/-- Spivey-type recurrence relation for $r$-Lah-Bell numbers:
$\mathrm{LB}_{n + m}^{(r)} = \sum_{k=0}^{m} \sum_{l=0}^{n} \binom{n}{l} L^r(m, k)
\langle m + k \rangle_{n - l} \mathrm{LB}_l^{(r)}$ for all $r, m, n \in \mathbb{N}$. -/
theorem rLahBellNumber_add (r m n : ℕ) :
    rLahBellNumber r (n + m) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
        n.choose l * rLahNumber r m k * (m + k).ascFactorial (n - l) * rLahBellNumber r l := by
  simpa using rLahBellPoly_add (R := ℕ) r m n 1

/-! ### Non-vacuity and boundary-sharpness benchmarks -/

/-- Concrete benchmark evaluations and hypothesis-sharpness checks for $r$-Lah numbers,
$r$-Lah-Bell polynomials and numbers at $r \ge 1$, and boundary divergence of the real
$r$-Lah-Bell exponential generating series at $t = 1$. -/
theorem rLahBell_nonvacuity_and_sharpness :
    rLahBellPoly 1 (2 : ℝ) 2 = 14 ∧
      rLahBellNumber 1 2 ≠ lahBellNumber 2 ∧
      ¬ Summable
        (fun n : ℕ ↦ rLahBellPoly 1 (1 : ℝ) n * ((1 : ℝ) ^ n / (n.factorial : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rLahBellPoly_two]; norm_num
  · rw [rLahBellNumber_two, lahBellNumber_two]; omega
  · intro hsum
    have hshift : Summable
        (fun m : ℕ ↦
          rLahBellPoly 1 (1 : ℝ) (m + 1) * ((1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))) :=
      (summable_nat_add_iff 1).mpr hsum
    have htend := hshift.tendsto_atTop_zero
    have hge : ∀ m : ℕ, 1 ≤
        rLahBellPoly 1 (1 : ℝ) (m + 1) * ((1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      intro m
      rw [rLahBellPoly_one_arg, one_pow, mul_one_div]
      have hle_nat : (m + 1).factorial ≤ rLahBellNumber 1 (m + 1) := by
        rw [rLahBellNumber_def]
        have h1 : (m + 1).factorial ≤ rLahNumber 1 (m + 1) 1 := by
          rw [rLahNumber_eq_choose_mul_ascFactorial, Nat.choose_one_right, Nat.add_sub_cancel]
          have hasc : m.factorial ≤ (1 + 1).ascFactorial m := by
            induction m with
            | zero => simp
            | succ j ihj =>
              rw [Nat.factorial_succ, Nat.ascFactorial_succ]
              exact Nat.mul_le_mul (by omega) ihj
          rw [Nat.factorial_succ]
          exact Nat.mul_le_mul_left (m + 1) hasc
        have hmem : 1 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
        exact h1.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)
      have hpos : (0 : ℝ) < ((m + 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (m + 1))
      rw [le_div_iff₀ hpos, one_mul]
      exact_mod_cast hle_nat
    have hle : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.Eventually.of_forall hge)
    linarith

end Papers.arxiv_2503_10124

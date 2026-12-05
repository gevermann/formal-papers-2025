module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Mirjanić, Daattavya Aggarwal,
   Challenger Mishra, "A remark on weighted average multiplicities in prime factorisation",
   arXiv:2510.06993, https://arxiv.org/abs/2510.06993. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import Papers.arxiv_2510_06993.Defs

import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Units
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Divergence of Polynomial Weighted Average Multiplicity ($\Re(s) < 1$)

Formalizes Section 3 (`3_ProofPoly.tex`) and Theorem 2 (`1_Introduction.tex`) of
Viktor Mirjanić, Daattavya Aggarwal, and Challenger Mishra, *A remark on weighted average
multiplicities in prime factorisation* (`arXiv:2510.06993`):

* **Section 3.1 ($\mathbb{Q}[X]$)**: WAM evaluation on $(1, X^p - 1, X^p)$, Erratum 1
  counterexample at $p = 3$, $s = 1$, and divergence for $\Re(s) < 1$.
* **Section 3.2 ($\mathbb{F}_q[X]$)**: Gauss-counting lower bound, pigeonhole pair construction
  with $\deg R \le k - 1$, Erratum 2 counterexample over $\mathbb{F}_5$, and $O(\log n)$ bounds.
* **Theorem 2 ($\mathbb{F}_q[X]$, unconditional)**: divergence for any finite field and
  $\Re(s) < 1$ via a cyclotomic tower $(1, X^{\ell^m} - 1, X^{\ell^m})$ and Lifting the Exponent.

## Main declarations

* `Papers.arxiv_2510_06993.polyWam_rat_prime_triple`, `erratum1_cyclotomic_degree_counterexample`
* `Papers.arxiv_2510_06993.wam_divergence_rat_polynomials`
* `Papers.arxiv_2510_06993.mul_monicIrreducibleCount_ge_card_pow_sub`
* `Papers.arxiv_2510_06993.exists_monic_irreducible_pair_same_lower_part`
* `Papers.arxiv_2510_06993.erratum2_remainder_degree_counterexample`
* `Papers.arxiv_2510_06993.exists_pigeonhole_polyABCTriple_asymptotics`
* `Papers.arxiv_2510_06993.wam_divergence_polynomials`

## Source correspondence & errata

* `3_ProofPoly.tex`: Subsections 3.1–3.2.
* `1_Introduction.tex`: `wam_divergence_polynomials`.
* Erratum 1 (`3_ProofPoly.tex:21–22`): states $\deg \Phi_p = p$ instead of $p - 1$
  (`erratum1_cyclotomic_degree_counterexample`).
* Erratum 2 (`3_ProofPoly.tex:55`): states $\deg R = k$ instead of $\deg R \le k - 1$
  (`erratum2_remainder_degree_counterexample`).
-/

@[expose] public section

noncomputable section

open Complex Finset Polynomial
open scoped Polynomial

namespace Papers.arxiv_2510_06993

/-! ### 1. Rational Polynomial Divergence ($\mathbb{Q}[X]$) -/

/-- For every prime `p`, `(1, X^p - 1, X^p)` is a polynomial ABC triple over `ℚ`. -/
theorem isPolyABCTriple_one_X_pow_sub_one (p : ℕ) (hp : p.Prime) :
    IsPolyABCTriple (1 : ℚ[X]) (X ^ p - 1) (X ^ p) := by
  refine ⟨isCoprime_one_left, by ring, Or.inr (Or.inr ?_)⟩
  rw [Polynomial.derivative_X_pow]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
    (pow_ne_zero _ Polynomial.X_ne_zero)

private lemma X_pow_prime_sub_one_eq_rat {p : ℕ} (hp : p.Prime) :
    (X ^ p - 1 : ℚ[X]) = (X - 1) * Polynomial.cyclotomic p ℚ := by
  rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hp.pos ℚ, hp.divisors,
    Finset.prod_pair hp.one_lt.ne, Polynomial.cyclotomic_one]

private lemma polyWam_rat_prime_triple_aux {p : ℕ} (hp : p.Prime) (s : ℂ) :
    polyWamNum ((1 : ℚ[X]) * (X ^ p - 1) * X ^ p) s =
        (p : ℂ) + ((p - 1 : ℕ) : ℂ) ^ s + 1 ∧
      polyWamDenom ((1 : ℚ[X]) * (X ^ p - 1) * X ^ p) s = ((p - 1 : ℕ) : ℂ) ^ s + 2 := by
  let Φ := Polynomial.cyclotomic p ℚ
  let I : Finset ℚ[X] := {X - 1, Φ, X}
  let e : ℚ[X] → ℕ := fun f ↦ if f = X then p else 1
  have hevΦ : Φ.eval 0 = 1 := by
    have h := congrArg (Polynomial.eval (0 : ℚ)) (X_pow_prime_sub_one_eq_rat hp)
    simp [hp.ne_zero] at h; linarith
  have h12 : (X - 1 : ℚ[X]) ≠ Φ := fun h ↦ by
    have hv := congrArg (Polynomial.eval (0 : ℚ)) h; simp [hevΦ] at hv; norm_num at hv
  have h1X : (X - 1 : ℚ[X]) ≠ X := fun h ↦ by
    have hv := congrArg (Polynomial.eval (0 : ℚ)) h; simp at hv
  have h2X : Φ ≠ X := fun h ↦ by
    have hv := congrArg (Polynomial.eval (0 : ℚ)) h; simp [hevΦ] at hv
  have hq : ∀ f ∈ I, f.Monic ∧ Irreducible f := fun f hf ↦ by
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨Polynomial.monic_X_sub_C 1, Polynomial.irreducible_X_sub_C 1⟩
    · exact ⟨Polynomial.cyclotomic.monic p ℚ, Polynomial.cyclotomic.irreducible_rat hp.pos⟩
    · exact ⟨Polynomial.monic_X, Polynomial.irreducible_X⟩
  have he : ∀ f ∈ I, 1 ≤ e f := fun f _ ↦ by dsimp [e]; split_ifs <;> [exact hp.pos; exact le_rfl]
  have hnin1 : (X - 1 : ℚ[X]) ∉ ({Φ, X} : Finset ℚ[X]) := by simp [h12, h1X]
  have hnin2 : Φ ∉ ({X} : Finset ℚ[X]) := by simp [h2X]
  have hf : (1 : ℚ[X]) * (X ^ p - 1) * X ^ p =
      Polynomial.C ((1 : ℚˣ) : ℚ) * ∏ f ∈ I, f ^ e f := by
    rw [Finset.prod_insert hnin1, Finset.prod_insert hnin2, Finset.prod_singleton,
      X_pow_prime_sub_one_eq_rat hp]; simp [e, h1X, h2X, Φ]; ring
  have hfac := polyWam_eq_of_factorization (K := ℚ) I id e 1 hq
    (Set.injOn_id (s := (I : Set ℚ[X]))) he s
  simp only [id_eq] at hfac; rw [← hf] at hfac
  have hdegΦ : Φ.natDegree = p - 1 := by
    simp [Φ, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  rcases hfac with ⟨hnum, hden⟩
  have hdeg1 : (X - 1 : ℚ[X]).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (1 : ℚ)
  rw [Finset.sum_insert hnin1, Finset.sum_insert hnin2, Finset.sum_singleton,
    hdeg1, hdegΦ, Polynomial.natDegree_X] at hnum hden
  simp only [e, h1X, h2X, ↓reduceIte, Nat.cast_one, Complex.ofReal_one, Complex.one_cpow, mul_one,
    Complex.ofReal_natCast] at hnum hden
  exact ⟨by rw [hnum]; ring, by rw [hden]; ring⟩

/-- Exact WAM numerator for `(1, X^p - 1, X^p)` over `ℚ`. -/
theorem polyWamNum_rat_prime_triple {p : ℕ} (hp : p.Prime) (s : ℂ) :
    polyWamNum ((1 : ℚ[X]) * (X ^ p - 1) * X ^ p) s = (p : ℂ) + ((p - 1 : ℕ) : ℂ) ^ s + 1 :=
  (polyWam_rat_prime_triple_aux hp s).1

/-- Exact WAM denominator for `(1, X^p - 1, X^p)` over `ℚ`. -/
theorem polyWamDenom_rat_prime_triple {p : ℕ} (hp : p.Prime) (s : ℂ) :
    polyWamDenom ((1 : ℚ[X]) * (X ^ p - 1) * X ^ p) s = ((p - 1 : ℕ) : ℂ) ^ s + 2 :=
  (polyWam_rat_prime_triple_aux hp s).2

/-- Exact WAM value for `(1, X^p - 1, X^p)` over `ℚ`. -/
theorem polyWam_rat_prime_triple {p : ℕ} (hp : p.Prime) (s : ℂ) :
    polyWam ((1 : ℚ[X]) * (X ^ p - 1) * X ^ p) s =
      ((p : ℂ) + ((p - 1 : ℕ) : ℂ) ^ s + 1) / (((p - 1 : ℕ) : ℂ) ^ s + 2) := by
  rw [polyWam_def, polyWamNum_rat_prime_triple hp s, polyWamDenom_rat_prime_triple hp s]

/-- Counterexample witnessing Erratum 1: for `p = 3` and `s = 1`, `(1, X^3 - 1, X^3)` is a valid
polynomial ABC triple over `ℚ` with WAM `3 / 2`, whereas replacing `p - 1` by `p` yields `7 / 5`.
-/
theorem erratum1_cyclotomic_degree_counterexample :
    IsPolyABCTriple (1 : ℚ[X]) (X ^ 3 - 1) (X ^ 3) ∧
      polyWam ((1 : ℚ[X]) * (X ^ 3 - 1) * X ^ 3) 1 = 3 / 2 ∧
      ((3 : ℂ) + (3 : ℂ) ^ (1 : ℂ) + 1) / ((3 : ℂ) ^ (1 : ℂ) + 2) = 7 / 5 ∧
      (3 / 2 : ℂ) ≠ 7 / 5 := by
  refine ⟨isPolyABCTriple_one_X_pow_sub_one 3 Nat.prime_three, ?_, by norm_num, by norm_num⟩
  rw [polyWam_rat_prime_triple Nat.prime_three 1]; norm_num

private lemma norm_sub_le_norm_add_left (a b : ℂ) : ‖a‖ - ‖b‖ ≤ ‖a + b‖ := by
  have h := norm_add_le (a + b) (-b)
  simp only [add_neg_cancel_right, norm_neg] at h; linarith

/-- Divergence of the WAM over polynomial ABC triples in `ℚ[X]` for `Re(s) < 1`. -/
theorem wam_divergence_rat_polynomials {s : ℂ} (hs : s.re < 1) (B : ℝ) :
    ∃ a b c : ℚ[X],
      IsPolyABCTriple a b c ∧ polyWamDenom (a * b * c) s ≠ 0 ∧ B < ‖polyWam (a * b * c) s‖ := by
  let α : ℝ := max s.re 0
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, ∀ p ≥ N0, 3 ≤ p → 1 ≤ ‖((p - 1 : ℕ) : ℂ) ^ s + 2‖ := by
    by_cases hre : s.re ≤ 0
    · refine ⟨0, fun p _ hp3 ↦ ?_⟩
      have hp_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
      have hcp : ‖((p - 1 : ℕ) : ℂ) ^ s‖ ≤ 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ p - 1)) hre
      have h := norm_sub_le_norm_add_left 2 (((p - 1 : ℕ) : ℂ) ^ s)
      rw [add_comm] at h; norm_num at h; linarith
    · push Not at hre
      have ht := (tendsto_rpow_atTop hre).comp (Filter.tendsto_atTop_atTop.mpr fun b ↦
        ⟨Nat.ceil b + 1, fun n hn ↦ show b ≤ ((n - 1 : ℕ) : ℝ) from
          (Nat.le_ceil b).trans (by exact_mod_cast (by omega : Nat.ceil b ≤ n - 1))⟩)
      obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop 3)
      refine ⟨N0, fun p hpN hp3 ↦ ?_⟩
      have hp_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
      have hcp : 3 ≤ ‖((p - 1 : ℕ) : ℂ) ^ s‖ := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]; exact hN0 p hpN
      have h := norm_sub_le_norm_add_left (((p - 1 : ℕ) : ℂ) ^ s) 2; norm_num at h; linarith
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop (sub_pos.mpr (max_lt hs zero_lt_one))).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop (max 6 (6 * max B 0 + 6)))
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max 3 (max N0 N1))
  have hp3 : 3 ≤ p := (le_max_left _ _).trans hpN
  have hp_gt : max 6 (6 * max B 0 + 6) < (p : ℝ) ^ (1 - α) :=
    hN1 p ((le_max_right _ _).trans ((le_max_right _ _).trans hpN))
  have hden_ge : 1 ≤ ‖polyWamDenom ((1 : ℚ[X]) * (X ^ p - 1) * X ^ p) s‖ := by
    rw [polyWamDenom_rat_prime_triple hp s]
    exact hN0 p ((le_max_left _ _).trans ((le_max_right _ _).trans hpN)) hp3
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hcp_le : ‖((p - 1 : ℕ) : ℂ) ^ s‖ ≤ (p : ℝ) ^ α := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpm1_pos]
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p - 1))
      (le_max_left s.re 0)).trans
      (Real.rpow_le_rpow hpm1_pos.le (by exact_mod_cast (by omega : p - 1 ≤ p)) (le_max_right _ _))
  have hpα_ge1 : 1 ≤ (p : ℝ) ^ α :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ p)) (le_max_right _ _)
  have hp_mul : (p : ℝ) ^ (1 - α) * (p : ℝ) ^ α = (p : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; simp
  have h6 : 6 * (p : ℝ) ^ α < (p : ℝ) := by
    have := (le_max_left 6 (6 * max B 0 + 6)).trans_lt hp_gt; nlinarith
  have hden_le : ‖polyWamDenom ((1 : ℚ[X]) * (X ^ p - 1) * X ^ p) s‖ ≤ 3 * (p : ℝ) ^ α := by
    rw [polyWamDenom_rat_prime_triple hp s]
    have h := norm_add_le (((p - 1 : ℕ) : ℂ) ^ s) 2; norm_num at h; linarith
  have hnum_ge : (p : ℝ) / 2 ≤ ‖polyWamNum ((1 : ℚ[X]) * (X ^ p - 1) * X ^ p) s‖ := by
    rw [polyWamNum_rat_prime_triple hp s, add_assoc]
    have h1 := norm_sub_le_norm_add_left (p : ℂ) (((p - 1 : ℕ) : ℂ) ^ s + 1)
    have h2 := norm_add_le (((p - 1 : ℕ) : ℂ) ^ s) 1
    rw [Complex.norm_natCast] at h1; norm_num at h2; linarith
  refine ⟨1, X ^ p - 1, X ^ p, isPolyABCTriple_one_X_pow_sub_one p hp,
    fun h0 ↦ by rw [h0, norm_zero] at hden_ge; linarith, ?_⟩
  rw [polyWam_def, norm_div]
  have hdiv_ge := div_le_div₀ (by positivity) hnum_ge (by linarith) hden_le
  have hid : ((p : ℝ) / 2) / (3 * (p : ℝ) ^ α) = (p : ℝ) ^ (1 - α) / 6 :=
    (div_eq_div_iff (by positivity) (by norm_num)).mpr (by linarith [hp_mul])
  have hB4 : 6 * max B 0 + 6 < (p : ℝ) ^ (1 - α) := (le_max_right _ _).trans_lt hp_gt
  linarith [le_max_left B 0]

/-! ### 2. Finite-Field Pigeonhole Construction ($\mathbb{F}_q[X]$) and Erratum 2 -/

/-- Upper bound `monicIrreducibleCount K d ≤ Fintype.card K ^ d` for all `d : ℕ`. -/
theorem monicIrreducibleCount_le_card_pow (K : Type*) [Field K] [Fintype K] (d : ℕ) :
    Polynomial.monicIrreducibleCount K d ≤ Fintype.card K ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hle := Polynomial.mul_monicIrreducibleCount_le_natCard_pow K hd
    rw [Nat.card_eq_fintype_card] at hle; exact (Nat.le_mul_of_pos_left _ hd).trans hle

private lemma sum_Icc_pow_lt_nat {q m : ℕ} (hq : 2 ≤ q) :
    ∑ k ∈ Finset.Icc 1 m, q ^ k < q ^ (m + 1) := by
  induction m with
  | zero => rw [show Finset.Icc 1 0 = ∅ from by simp, Finset.sum_empty, zero_add, pow_one]; omega
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by ext x; simp; omega
    rw [hins, Finset.sum_insert (by simp)]
    calc q ^ (m + 1) + ∑ x ∈ Finset.Icc 1 m, q ^ x < q ^ (m + 1) + q ^ (m + 1) :=
          Nat.add_lt_add_left ih _
      _ = q ^ (m + 1) * 2 := by ring
      _ ≤ q ^ (m + 1 + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hq

/-- Counting lower bound `n * monicIrreducibleCount K n ≥ q^n - q^(n / 2 + 1)` over `𝔽_q`. -/
theorem mul_monicIrreducibleCount_ge_card_pow_sub (K : Type*) [Field K] [Fintype K] {n : ℕ}
    (hn : 0 < n) :
    Fintype.card K ^ n - Fintype.card K ^ (n / 2 + 1) ≤
      n * Polynomial.monicIrreducibleCount K n := by
  have hsum := Polynomial.sum_divisors_mul_monicIrreducibleCount K hn
  rw [Nat.card_eq_fintype_card, ← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons] at hsum
  have hsub : n.properDivisors ⊆ Finset.Icc 1 (n / 2) := fun d hd ↦ by
    rw [Nat.mem_properDivisors] at hd; rw [Finset.mem_Icc]
    refine ⟨Nat.pos_of_dvd_of_pos hd.1 hn, ?_⟩
    obtain ⟨k, hk⟩ := hd.1; rcases k with _ | _ | k <;> try omega
    exact (Nat.le_div_iff_mul_le two_pos).mpr
      (calc d * 2 ≤ d * (k + 2) := Nat.mul_le_mul_left d (by omega)
        _ = n := hk.symm)
  have hproper : ∑ d ∈ n.properDivisors, d * Polynomial.monicIrreducibleCount K d ≤
      ∑ d ∈ Finset.Icc 1 (n / 2), Fintype.card K ^ d :=
    (Finset.sum_le_sum fun d hd ↦ by
      have h := Polynomial.mul_monicIrreducibleCount_le_natCard_pow K
        (Nat.pos_of_mem_properDivisors hd)
      rwa [Nat.card_eq_fintype_card] at h).trans (Finset.sum_le_sum_of_subset hsub)
  have hlt := sum_Icc_pow_lt_nat (m := n / 2) (Fintype.one_lt_card : 1 < Fintype.card K)
  omega

private lemma two_mul_le_two_pow_sub {n c : ℕ} (hc : c ≤ 2) (hn : 2 * c + 2 ≤ n) :
    2 * n ≤ 2 ^ (n - c) := by
  induction n, hn using Nat.le_induction with
  | base => rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;> decide
  | succ k _ ih => rw [show k + 1 - c = k - c + 1 from by omega, pow_succ]; omega

private lemma clog_two_mul_add_one_le {q n : ℕ} (hq : 2 ≤ q) (hn : 4 ≤ n) :
    Nat.clog q (2 * n) + 1 ≤ n := by
  have h := (Nat.clog_le_iff_le_pow (by omega)).mpr
    ((two_mul_le_two_pow_sub (by decide : 1 ≤ 2) hn).trans (Nat.pow_le_pow_left hq _))
  omega

private lemma clog_two_mul_add_one_lt {q n : ℕ} (hq : 2 ≤ q) (hn : 6 ≤ n) :
    Nat.clog q (2 * n) + 1 < n := by
  have h := (Nat.clog_le_iff_le_pow (by omega)).mpr
    ((two_mul_le_two_pow_sub le_rfl hn).trans (Nat.pow_le_pow_left hq _))
  omega

/-- For `n ≥ 4`, `q^(n - k) < monicIrreducibleCount K n` when `k = Nat.clog q (2 * n) + 1`. -/
theorem card_pow_sub_clog_lt_monicIrreducibleCount (K : Type*) [Field K] [Fintype K] {n : ℕ}
    (hn : 4 ≤ n) :
    Fintype.card K ^ (n - (Nat.clog (Fintype.card K) (2 * n) + 1)) <
      Polynomial.monicIrreducibleCount K n := by
  set q := Fintype.card K; set k := Nat.clog q (2 * n) + 1
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hk_le : k ≤ n := clog_two_mul_add_one_le hq hn
  have h2n_lt_qk : 2 * n < q ^ k := by
    have hle := Nat.le_pow_clog (by omega : 1 < q) (2 * n)
    have hpos : 0 < q ^ Nat.clog q (2 * n) := pow_pos (by omega) _
    have hlt : q ^ Nat.clog q (2 * n) < q ^ k := by dsimp [k]; rw [pow_succ]; nlinarith
    exact lt_of_le_of_lt hle hlt
  have hmul_lt : 2 * n * q ^ (n - k) < q ^ n :=
    calc 2 * n * q ^ (n - k) < q ^ k * q ^ (n - k) :=
          Nat.mul_lt_mul_of_pos_right h2n_lt_qk (pow_pos (by omega) _)
      _ = q ^ n := by rw [← pow_add, Nat.add_sub_of_le hk_le]
  have hge := mul_monicIrreducibleCount_ge_card_pow_sub K (by omega : 0 < n)
  have hhalf : 2 * q ^ (n / 2 + 1) ≤ q ^ n :=
    calc 2 * q ^ (n / 2 + 1) ≤ q * q ^ (n / 2 + 1) := Nat.mul_le_mul_right _ hq
      _ ≤ q * q ^ (n - 1) := Nat.mul_le_mul_left q (Nat.pow_le_pow_right (by omega) (by omega))
      _ = q ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  change q ^ n - q ^ (n / 2 + 1) ≤ n * Polynomial.monicIrreducibleCount K n at hge
  have hlower : q ^ n ≤ 2 * (n * Polynomial.monicIrreducibleCount K n) := by omega
  change q ^ (n - k) < Polynomial.monicIrreducibleCount K n
  nlinarith

/-- General obstruction to Erratum 2: any two distinct monic polynomials `P, Q` of degree `n`
whose difference is `X^(n - k) * R` satisfy `R ≠ 0` and `R.natDegree < k`. -/
theorem natDegree_remainder_lt_of_monic_sub {K : Type*} [Field K] {P Q R : K[X]} {n k : ℕ}
    (hP : P.Monic) (hQ : Q.Monic) (hPn : P.natDegree = n) (hQn : Q.natDegree = n)
    (hPQ : P ≠ Q) (hk : k ≤ n) (hdiff : P - Q = X ^ (n - k) * R) :
    R ≠ 0 ∧ R.natDegree < k := by
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  have hR_ne : R ≠ 0 := fun h0 ↦ hsub_ne (by rw [hdiff, h0, mul_zero])
  have hsub_deg : (P - Q).degree < P.degree :=
    Polynomial.degree_sub_lt_left
      (by rw [Polynomial.degree_eq_natDegree hP.ne_zero,
        Polynomial.degree_eq_natDegree hQ.ne_zero, hPn, hQn])
      hP.ne_zero (by rw [hP.leadingCoeff, hQ.leadingCoeff])
  rw [Polynomial.degree_eq_natDegree hP.ne_zero, hPn,
    ← Polynomial.natDegree_lt_iff_degree_lt hsub_ne, hdiff,
    Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hR_ne,
    Polynomial.natDegree_X_pow] at hsub_deg
  exact ⟨hR_ne, by omega⟩

/-- Pigeonhole construction in `𝔽_q[X]`: for `n ≥ 4` and `k = Nat.clog q (2 * n) + 1`, there
exist distinct monic irreducible polynomials `P, Q` of degree `n` with `P - Q = X^(n - k) * R`,
`R ≠ 0`, and `R.natDegree ≤ k - 1`. -/
theorem exists_monic_irreducible_pair_same_lower_part (K : Type*) [Field K] [Fintype K] {n : ℕ}
    (hn : 4 ≤ n) :
    ∃ P Q R : K[X],
      P.Monic ∧ Irreducible P ∧ P.natDegree = n ∧
      Q.Monic ∧ Irreducible Q ∧ Q.natDegree = n ∧
      P ≠ Q ∧
      P - Q = X ^ (n - (Nat.clog (Fintype.card K) (2 * n) + 1)) * R ∧
      R ≠ 0 ∧ R.natDegree ≤ Nat.clog (Fintype.card K) (2 * n) := by
  classical
  let k := Nat.clog (Fintype.card K) (2 * n) + 1
  let S := Polynomial.monicIrreduciblesFinset K n
  let lower : S → (Fin (n - k) → K) := fun f i ↦ (f : K[X]).coeff i
  have hlt : Fintype.card (Fin (n - k) → K) < Fintype.card S := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Polynomial.card_monicIrreduciblesFinset]
    exact card_pow_sub_clog_lt_monicIrreducibleCount K hn
  obtain ⟨P', Q', hPQ', hlow⟩ := Fintype.exists_ne_map_eq_of_card_lt lower hlt
  have hPmem := Polynomial.mem_monicIrreduciblesFinset.mp P'.2
  have hQmem := Polynomial.mem_monicIrreduciblesFinset.mp Q'.2
  have hPQ : (P' : K[X]) ≠ (Q' : K[X]) := fun h ↦ hPQ' (Subtype.ext h)
  obtain ⟨R, hR⟩ : X ^ (n - k) ∣ (P' : K[X]) - (Q' : K[X]) := by
    rw [Polynomial.X_pow_dvd_iff]; intro i hi
    simpa [lower, Polynomial.coeff_sub, sub_eq_zero] using congrFun hlow ⟨i, hi⟩
  obtain ⟨hR_ne, hR_lt⟩ := natDegree_remainder_lt_of_monic_sub
    hPmem.1 hQmem.1 hPmem.2.2 hQmem.2.2 hPQ (clog_two_mul_add_one_le Fintype.one_lt_card hn) hR
  exact ⟨P', Q', R, hPmem.1, hPmem.2.1, hPmem.2.2, hQmem.1, hQmem.2.1, hQmem.2.2, hPQ, hR,
    hR_ne, Nat.lt_succ_iff.mp hR_lt⟩

private lemma zmod5_eval_p_ne_zero (x : ZMod 5) : x ^ 2 + x + 2 ≠ 0 := by
  fin_cases x <;> decide

private lemma zmod5_eval_q_ne_zero (x : ZMod 5) : x ^ 2 + 2 ≠ 0 := by
  fin_cases x <;> decide

private lemma zmod5_eval_one_ne : (1 : ZMod 5) ^ 2 + 1 + 2 ≠ (1 : ZMod 5) ^ 2 + 2 := by
  decide

/-- Counterexample witnessing Erratum 2: over `𝔽_5`, for `n = 2` and `k = 1`, `P = X^2 + X + 2`
and `Q = X^2 + 2` are distinct monic irreducibles of degree `2` sharing constant term `2`, with
`5^(2 - 1) < N_5(2)` and `5 ∤ 2`, yet `P - Q = X^1 * 1` has `deg 1 = 0 < 1` and no polynomial
`R` of degree `1` satisfies `P - Q = X^1 * R`. -/
theorem erratum2_remainder_degree_counterexample :
    let P : (ZMod 5)[X] := X ^ 2 + X + 2
    let Q : (ZMod 5)[X] := X ^ 2 + 2
    P.Monic ∧ Irreducible P ∧ P.natDegree = 2 ∧
      Q.Monic ∧ Irreducible Q ∧ Q.natDegree = 2 ∧
      P ≠ Q ∧ ¬ (ringChar (ZMod 5) ∣ 2) ∧
      Fintype.card (ZMod 5) ^ (2 - 1) < Polynomial.monicIrreducibleCount (ZMod 5) 2 ∧
      P.coeff 0 = Q.coeff 0 ∧
      P - Q = X ^ (2 - 1) * (1 : (ZMod 5)[X]) ∧
      (1 : (ZMod 5)[X]).natDegree < 1 ∧
      ¬ ∃ R : (ZMod 5)[X], P - Q = X ^ 1 * R ∧ R.natDegree = 1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro P Q
  have hPmon : P.Monic := by dsimp [P]; monicity!
  have hQmon : Q.Monic := by dsimp [Q]; monicity!
  have hPdeg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hQdeg : Q.natDegree = 2 := by dsimp [Q]; compute_degree!
  have hPirr : Irreducible P :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hPdeg]; decide) fun x hx ↦ by
      simp only [P, IsRoot, eval_add, eval_pow, eval_X, eval_ofNat] at hx
      exact zmod5_eval_p_ne_zero x hx
  have hQirr : Irreducible Q :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hQdeg]; decide) fun x hx ↦ by
      simp only [Q, IsRoot, eval_add, eval_pow, eval_X, eval_ofNat] at hx
      exact zmod5_eval_q_ne_zero x hx
  have hPQ : P ≠ Q := fun h ↦ by
    have hev := congrArg (Polynomial.eval (1 : ZMod 5)) h
    simp only [P, Q, eval_add, eval_pow, eval_X, eval_ofNat] at hev
    exact zmod5_eval_one_ne hev
  have hchar : ¬ (ringChar (ZMod 5) ∣ 2) := by rw [ZMod.ringChar_zmod_n 5]; decide
  have hcnt : Fintype.card (ZMod 5) ^ (2 - 1) < Polynomial.monicIrreducibleCount (ZMod 5) 2 := by
    rw [ZMod.card 5, Polynomial.monicIrreducibleCount_two (ZMod 5), Nat.card_zmod 5]; decide
  refine ⟨hPmon, hPirr, hPdeg, hQmon, hQirr, hQdeg, hPQ, hchar, hcnt, by simp [P, Q],
    by dsimp [P, Q]; ring, by simp, ?_⟩
  rintro ⟨R, hR, hRdeg⟩
  have ⟨_, hlt⟩ := natDegree_remainder_lt_of_monic_sub hPmon hQmon hPdeg hQdeg hPQ
    (by decide : 1 ≤ 2) (show P - Q = X ^ (2 - 1) * R from hR)
  omega

/-- The pigeonhole triple `(Q, X^(n - k) * R, P)` is a valid polynomial ABC triple whenever
`P ≠ Q` are monic irreducibles of degree `n` with `ringChar K ∤ n`. -/
theorem isPolyABCTriple_pigeonhole {K : Type*} [Field K] {P Q R : K[X]} {n m : ℕ}
    (hPmon : P.Monic) (hPirr : Irreducible P) (hPn : P.natDegree = n)
    (hQmon : Q.Monic) (hQirr : Irreducible Q) (hPQ : P ≠ Q)
    (hchar : ¬ (ringChar K ∣ n)) (hdiff : P - Q = X ^ m * R) :
    IsPolyABCTriple Q (X ^ m * R) P := by
  have hQP_cop : IsCoprime Q P := by
    rw [hQirr.coprime_iff_not_dvd]
    exact fun hdvd ↦ hPQ (Polynomial.eq_of_monic_of_associated hPmon hQmon
      (hQirr.associated_of_dvd hPirr hdvd).symm)
  have hQ_sub : IsCoprime Q (X ^ m * R) := by
    rw [← hdiff]; obtain ⟨u, v, huv⟩ := hQP_cop; exact ⟨u + v, v, by linear_combination huv⟩
  have hderivP : Polynomial.derivative P ≠ 0 := by
    have hn1 : 1 ≤ n := by
      by_contra hlt; exact hchar (by rw [show n = 0 from by omega]; exact dvd_zero _)
    intro h0
    have hcoeff := congrArg (fun f : K[X] ↦ f.coeff (n - 1)) h0
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn1, ← hPn, hPmon.coeff_natDegree,
      one_mul, Polynomial.coeff_zero, hPn] at hcoeff
    have hnat : ((n - 1 : ℕ) : K) + 1 = (n : K) := by
      simpa using congrArg (Nat.cast : ℕ → K) (Nat.sub_add_cancel hn1)
    rw [hnat] at hcoeff
    exact hchar ((ringChar.spec K n).mp hcoeff)
  exact ⟨hQ_sub, by linear_combination -hdiff, Or.inr (Or.inr hderivP)⟩

private lemma norm_natDegree_cpow_le {K : Type*} [Field K] {p : K[X]} (hp : Irreducible p)
    {s : ℂ} (hs : s.re ≤ 1) : ‖((p.natDegree : ℝ) : ℂ) ^ s‖ ≤ (p.natDegree : ℝ) := by
  have hp_pos : (0 : ℝ) < (p.natDegree : ℝ) := by exact_mod_cast hp.natDegree_pos
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.natDegree_pos) hs).trans
    (Real.rpow_one _).le

private lemma norm_polyWamNum_le_natDegree {K : Type*} [Field K] (R : K[X]) {s : ℂ}
    (hs : s.re ≤ 1) : ‖polyWamNum R s‖ ≤ (R.natDegree : ℝ) := by
  classical
  rw [polyWamNum_def]
  have hsum : (∑ p ∈ monicIrreducibleFactors R, (polyMult p R : ℝ) * (p.natDegree : ℝ)) =
      (R.natDegree : ℝ) := by exact_mod_cast sum_polyMult_mul_natDegree_eq_natDegree R
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp ↦ ?_).trans hsum.le)
  by_cases hR0 : R = 0
  · subst hR0; simp at hp
  obtain ⟨_, hpirr, _⟩ := (mem_monicIrreducibleFactors hR0).mp hp
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_natDegree_cpow_le hpirr hs) (Nat.cast_nonneg _)

private lemma norm_sum_erase_X_le_natDegree {K : Type*} [Field K] [DecidableEq K] (R : K[X])
    {s : ℂ} (hs : s.re ≤ 1) :
    ‖∑ p ∈ (monicIrreducibleFactors R).erase X, ((p.natDegree : ℝ) : ℂ) ^ s‖ ≤
      (R.natDegree : ℝ) := by
  have hsum : (∑ p ∈ monicIrreducibleFactors R, (polyMult p R : ℝ) * (p.natDegree : ℝ)) =
      (R.natDegree : ℝ) := by exact_mod_cast sum_polyMult_mul_natDegree_eq_natDegree R
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp ↦ ?_).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by
      positivity).trans hsum.le))
  have hmem := Finset.mem_of_mem_erase hp
  by_cases hR0 : R = 0
  · subst hR0; simp at hmem
  obtain ⟨_, hpirr, _⟩ := (mem_monicIrreducibleFactors hR0).mp hmem
  have hmult : (1 : ℝ) ≤ (polyMult p R : ℝ) := by exact_mod_cast one_le_polyMult_of_mem hmem
  exact (norm_natDegree_cpow_le hpirr hs).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hmult)

private lemma polyWam_pigeonhole_decomp {K : Type*} [Field K] [DecidableEq K] {P Q R : K[X]}
    {n m : ℕ} (hm : 1 ≤ m) (hPmon : P.Monic) (hPirr : Irreducible P) (hPn : P.natDegree = n)
    (hQmon : Q.Monic) (hQirr : Irreducible Q) (hQn : Q.natDegree = n) (hPQ : P ≠ Q)
    (hR0 : R ≠ 0) (hRn : R.natDegree < n) (hdiff : P - Q = X ^ m * R) (s : ℂ) :
    polyWamNum (Q * (X ^ m * R) * P) s =
        2 * ((n : ℝ) : ℂ) ^ s + (m : ℂ) + polyWamNum R s ∧
      polyWamDenom (Q * (X ^ m * R) * P) s =
        2 * ((n : ℝ) : ℂ) ^ s + 1 +
          ∑ p ∈ (monicIrreducibleFactors R).erase X, ((p.natDegree : ℝ) : ℂ) ^ s := by
  have hn2 : 2 ≤ n := by
    have hlt : (P - Q).degree < P.degree := Polynomial.degree_sub_lt_left
      (by rw [Polynomial.degree_eq_natDegree hPmon.ne_zero,
        Polynomial.degree_eq_natDegree hQmon.ne_zero, hPn, hQn])
      hPmon.ne_zero (by rw [hPmon.leadingCoeff, hQmon.leadingCoeff])
    rw [Polynomial.degree_eq_natDegree hPmon.ne_zero, hPn,
      ← Polynomial.natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hPQ), hdiff,
      Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hR0,
      Polynomial.natDegree_X_pow] at hlt
    omega
  let E := (monicIrreducibleFactors R).erase X
  let I : Finset K[X] := insert P (insert Q (insert X E))
  let e : K[X] → ℕ := fun f ↦
    if f = P then 1 else if f = Q then 1 else if f = X then m + polyMult X R else polyMult f R
  have hP_ne_X : P ≠ X := fun h ↦ by
    have := congrArg natDegree h; rw [hPn, natDegree_X] at this; omega
  have hQ_ne_X : Q ≠ X := fun h ↦ by
    have := congrArg natDegree h; rw [hQn, natDegree_X] at this; omega
  have hnot_E : ∀ F : K[X], F.natDegree = n → F ∉ E := fun F hFn h ↦ by
    obtain ⟨_, _, hd⟩ := (mem_monicIrreducibleFactors hR0).mp (Finset.mem_of_mem_erase h)
    exact absurd (Polynomial.natDegree_le_of_dvd hd hR0) (by omega)
  have hP_not_E := hnot_E P hPn; have hQ_not_E := hnot_E Q hQn
  have hX_not_E : X ∉ E := Finset.notMem_erase X _
  have he_E : ∀ f ∈ E, e f = polyMult f R := fun f hf ↦ by
    simp [e, show f ≠ P from fun h ↦ hP_not_E (h ▸ hf),
      show f ≠ Q from fun h ↦ hQ_not_E (h ▸ hf), show f ≠ X from fun h ↦ hX_not_E (h ▸ hf)]
  have hI_hq : ∀ f ∈ I, f.Monic ∧ Irreducible f := fun f hf ↦ by
    simp only [I, Finset.mem_insert] at hf
    rcases hf with rfl | rfl | rfl | hfE
    · exact ⟨hPmon, hPirr⟩
    · exact ⟨hQmon, hQirr⟩
    · exact ⟨Polynomial.monic_X, Polynomial.irreducible_X⟩
    · have h := (mem_monicIrreducibleFactors hR0).mp (Finset.mem_of_mem_erase hfE)
      exact ⟨h.1, h.2.1⟩
  have hI_he : ∀ f ∈ I, 1 ≤ e f := fun f hf ↦ by
    simp only [I, Finset.mem_insert] at hf
    rcases hf with rfl | rfl | rfl | hfE
    · simp [e]
    · simp [e, hPQ.symm]
    · simp [e, hP_ne_X.symm, hQ_ne_X.symm]; omega
    · rw [he_E f hfE]; exact one_le_polyMult_of_mem (Finset.mem_of_mem_erase hfE)
  obtain ⟨uK, huK⟩ := associated_prod_monicIrreducibleFactors hR0
  obtain ⟨c, hc0, hc⟩ := Polynomial.isUnit_iff.mp uK.isUnit
  let u : Kˣ := Units.mk0 c (by rintro rfl; simp at hc0)
  have huR : R = Polynomial.C (u : K) * (X ^ polyMult X R * ∏ f ∈ E, f ^ polyMult f R) := by
    conv_lhs => rw [← huK, show (uK : K[X]) = Polynomial.C (u : K) from hc.symm,
      mul_comm _ (Polynomial.C (u : K))]
    congr 1
    by_cases hXR : X ∈ monicIrreducibleFactors R
    · rw [← Finset.mul_prod_erase (monicIrreducibleFactors R) (fun f ↦ f ^ polyMult f R) hXR]
    · dsimp only [E]
      rw [polyMult_eq_zero_of_notMem hXR, pow_zero, one_mul, Finset.erase_eq_of_notMem hXR]
  have hP_nin : P ∉ insert Q (insert X E) := by simp [hPQ, hP_ne_X, hP_not_E]
  have hQ_nin : Q ∉ insert X E := by simp [hQ_ne_X, hQ_not_E]
  have hprod_eq : Q * (X ^ m * R) * P = Polynomial.C (u : K) * ∏ f ∈ I, f ^ e f := by
    rw [Finset.prod_insert hP_nin, Finset.prod_insert hQ_nin, Finset.prod_insert hX_not_E,
      show e P = 1 from by simp [e], show e Q = 1 from by simp [e, hPQ.symm],
      show e X = m + polyMult X R from by simp [e, hP_ne_X.symm, hQ_ne_X.symm],
      pow_one, pow_one, Finset.prod_congr rfl fun f hf ↦ by rw [he_E f hf]]
    nth_rw 1 [huR]; rw [pow_add]; ring
  have hfac := polyWam_eq_of_factorization (K := K) I id e u hI_hq
    (Set.injOn_id (s := (I : Set K[X]))) hI_he s
  simp only [id_eq] at hfac; rw [← hprod_eq] at hfac
  have hsum_num_R : polyWamNum R s = (polyMult X R : ℂ) +
      ∑ f ∈ E, (polyMult f R : ℂ) * ((f.natDegree : ℝ) : ℂ) ^ s := by
    rw [polyWamNum_def]
    by_cases hXR : X ∈ monicIrreducibleFactors R
    · rw [← Finset.add_sum_erase (monicIrreducibleFactors R) _ hXR]; simp [E]
    · dsimp only [E]
      rw [polyMult_eq_zero_of_notMem hXR, Nat.cast_zero, zero_add, Finset.erase_eq_of_notMem hXR]
  rcases hfac with ⟨hnum, hden⟩
  refine ⟨?_, ?_⟩
  · rw [hnum, Finset.sum_insert hP_nin, Finset.sum_insert hQ_nin, Finset.sum_insert hX_not_E,
      show e P = 1 from by simp [e], show e Q = 1 from by simp [e, hPQ.symm],
      show e X = m + polyMult X R from by simp [e, hP_ne_X.symm, hQ_ne_X.symm],
      hPn, hQn, Polynomial.natDegree_X]
    simp only [Nat.cast_one, Complex.ofReal_one, Complex.one_cpow, mul_one, one_mul, Nat.cast_add]
    rw [Finset.sum_congr rfl fun f hf ↦ by rw [he_E f hf], hsum_num_R]; ring
  · rw [hden, Finset.sum_insert hP_nin, Finset.sum_insert hQ_nin, Finset.sum_insert hX_not_E,
      hPn, hQn, Polynomial.natDegree_X]
    simp only [Nat.cast_one, Complex.ofReal_one, Complex.one_cpow]; ring

/-- Pigeonhole ABC triple and asymptotic WAM decomposition with `O(log n)` error bounds in
`𝔽_q[X]` for any `n ≥ 6` not divisible by `ringChar K`. -/
theorem exists_pigeonhole_polyABCTriple_asymptotics (K : Type*) [Field K] [Fintype K] {n : ℕ}
    (hn : 6 ≤ n) (hchar : ¬ (ringChar K ∣ n)) :
    let q := Fintype.card K
    let k := Nat.clog q (2 * n) + 1
    ∃ P Q R : K[X],
      IsPolyABCTriple Q (X ^ (n - k) * R) P ∧
      ∀ s : ℂ, s.re ≤ 1 →
        ∃ errNum errDenom : ℂ,
          polyWamNum (Q * (X ^ (n - k) * R) * P) s =
            2 * ((n : ℝ) : ℂ) ^ s + ((n - k : ℕ) : ℂ) + errNum ∧
          polyWamDenom (Q * (X ^ (n - k) * R) * P) s =
            2 * ((n : ℝ) : ℂ) ^ s + 1 + errDenom ∧
          ‖errNum‖ ≤ (k - 1 : ℝ) ∧ ‖errDenom‖ ≤ (k - 1 : ℝ) := by
  classical
  intro q k
  obtain ⟨P, Q, R, hPmon, hPirr, hPn, hQmon, hQirr, hQn, hPQ, hdiff, hR0, hRdeg⟩ :=
    exists_monic_irreducible_pair_same_lower_part K (by omega : 4 ≤ n)
  have hk_lt : k < n := clog_two_mul_add_one_lt Fintype.one_lt_card hn
  have hR_lt_n : R.natDegree < n := by dsimp only [q, k] at hRdeg hk_lt ⊢; omega
  refine ⟨P, Q, R, isPolyABCTriple_pigeonhole hPmon hPirr hPn hQmon hQirr hPQ hchar hdiff, ?_⟩
  intro s hs
  obtain ⟨hnum, hden⟩ := polyWam_pigeonhole_decomp (by omega : 1 ≤ n - k) hPmon hPirr hPn hQmon
    hQirr hQn hPQ hR0 hR_lt_n hdiff s
  have hR_le : (R.natDegree : ℝ) ≤ (k - 1 : ℝ) := by
    have hnat : R.natDegree ≤ k - 1 := by dsimp only [q, k]; omega
    have hcast : (R.natDegree : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub (by dsimp only [k]; omega), Nat.cast_one] at hcast
  exact ⟨polyWamNum R s,
    ∑ p ∈ (monicIrreducibleFactors R).erase X, ((p.natDegree : ℝ) : ℂ) ^ s,
    hnum, hden, (norm_polyWamNum_le_natDegree R hs).trans hR_le,
    (norm_sum_erase_X_le_natDegree R hs).trans hR_le⟩

/-! ### 3. Unconditional Polynomial Divergence over Every Finite Field -/

private lemma exists_odd_prime_not_dvd_card (K : Type*) [Field K] [Fintype K] :
    ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ¬ (ℓ ∣ Fintype.card K) := by
  let N := 2 * Fintype.card K + 1
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hℓ : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : N.minFac ∣ N := Nat.minFac_dvd N
  exact ⟨N.minFac, hℓ, hℓ.odd_of_ne_two fun h2 ↦ by rw [h2] at hdvd; omega, fun hdiv ↦
    hℓ.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hdiv 2)).mp hdvd)⟩

private lemma prod_range_cyclotomic_prime_pow (K : Type*) [Field K] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (m : ℕ) :
    ∏ j ∈ Finset.range (m + 1), Polynomial.cyclotomic (ℓ ^ j) K = X ^ (ℓ ^ m) - 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, mul_comm]
    exact Polynomial.cyclotomic_prime_pow_mul_X_pow_sub_one K ℓ m

private lemma monic_prod_monicIrreducibleFactors_of_squarefree {K : Type*} [Field K] {g : K[X]}
    (hg : g.Monic) (hsq : Squarefree g) : ∏ P ∈ monicIrreducibleFactors g, P = g := by
  classical
  have hnodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hg.ne_zero).mp hsq
  have hprod : ∏ P ∈ monicIrreducibleFactors g, P =
      (UniqueFactorizationMonoid.normalizedFactors g).prod := by
    rw [monicIrreducibleFactors_eq_toFinset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hnodup]; simp
  have hmonL : ((UniqueFactorizationMonoid.normalizedFactors g).prod).Monic := by
    rw [← hprod]
    exact Polynomial.monic_prod_of_monic _ _ fun P hP ↦
      ((mem_monicIrreducibleFactors hg.ne_zero).mp hP).1
  rw [hprod]
  exact Polynomial.eq_of_monic_of_associated hmonL hg
    (UniqueFactorizationMonoid.prod_normalizedFactors hg.ne_zero)

private lemma lte_orderOf_cyclotomic_tower {q ℓ : ℕ} (hq : 2 ≤ q) (hℓ : ℓ.Prime)
    (hℓ_odd : Odd ℓ) (hq_cop : ∀ j, q.Coprime (ℓ ^ j)) :
    let u : ∀ j, (ZMod (ℓ ^ j))ˣ := fun j ↦ ZMod.unitOfCoprime q (hq_cop j)
    let d : ℕ → ℕ := fun j ↦ orderOf (u j)
    let c : ℕ := multiplicity ℓ (q ^ d 1 - 1)
    1 ≤ c ∧ ∀ t : ℕ, d (c + t) = d 1 * ℓ ^ t := by
  intro u d c
  have hu_iff : ∀ j m : ℕ, 1 ≤ j → (d j ∣ m ↔ ℓ ^ j ∣ q ^ m - 1) := fun j m hj ↦ by
    have : NeZero (ℓ ^ j) := ⟨pow_ne_zero j hℓ.ne_zero⟩
    rw [orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
      ZMod.coe_unitOfCoprime, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' (Nat.one_le_pow m q (by omega)))
  have hd1_dvd : ℓ ∣ q ^ d 1 - 1 := by simpa [pow_one] using (hu_iff 1 (d 1) le_rfl).mp dvd_rfl
  have hq1_pos : 0 < q ^ d 1 - 1 := by
    have h2 : 2 ≤ q ^ d 1 := Nat.le_trans hq (Nat.le_self_pow (orderOf_pos _).ne' q); omega
  have hfin_c : FiniteMultiplicity ℓ (q ^ d 1 - 1) :=
    Nat.finiteMultiplicity_iff.mpr ⟨hℓ.ne_one, hq1_pos⟩
  have hc1 : 1 ≤ c := hfin_c.pow_dvd_iff_le_multiplicity.mp (by simpa using hd1_dvd)
  refine ⟨hc1, fun t ↦ ?_⟩
  have hnot_dvd : ¬ (ℓ ∣ q ^ d 1) := fun hd ↦
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨ℓ, hℓ, hℓ.dvd_of_dvd_pow hd, dvd_rfl⟩)
      (by simpa using hq_cop 1)
  have hemul : ∀ m : ℕ, emultiplicity ℓ (q ^ (d 1 * m) - 1) = (c : ℕ∞) + emultiplicity ℓ m :=
    fun m ↦ by
      rw [show q ^ (d 1 * m) - 1 = (q ^ d 1) ^ m - 1 ^ m by rw [pow_mul, one_pow],
        Nat.emultiplicity_pow_sub_pow hℓ hℓ_odd hd1_dvd hnot_dvd,
        hfin_c.emultiplicity_eq_multiplicity]
  have hdvd1 : d (c + t) ∣ d 1 * ℓ ^ t := by
    rw [hu_iff (c + t) (d 1 * ℓ ^ t) (by omega), pow_dvd_iff_le_emultiplicity, hemul,
      hℓ.emultiplicity_pow_self]; norm_cast
  obtain ⟨k, hk⟩ := (hu_iff 1 (d (c + t)) le_rfl).mpr (by
    rw [pow_one]; exact dvd_trans (dvd_pow_self ℓ (by omega))
      ((hu_iff (c + t) (d (c + t)) (by omega)).mp dvd_rfl))
  have hdvd2 : d 1 * ℓ ^ t ∣ d (c + t) := by
    rw [hk]; refine mul_dvd_mul_left (d 1) ?_
    have hct := (hu_iff (c + t) (d 1 * k) (by omega)).mp (hk ▸ dvd_rfl)
    rw [pow_dvd_iff_le_emultiplicity, hemul] at hct
    rw [pow_dvd_iff_le_emultiplicity]
    exact (WithTop.add_le_add_iff_left (WithTop.coe_ne_top (a := c))).mp hct
  exact Nat.dvd_antisymm hdvd1 hdvd2

private lemma cyclotomic_tower_wam_formula (K : Type*) [Field K] [Fintype K] {ℓ p f : ℕ}
    (hℓ : ℓ.Prime) (hp : p.Prime) (hcard : Fintype.card K = p ^ f)
    (hcast_ne : ∀ m : ℕ, ((ℓ ^ m : ℕ) : K) ≠ 0) (hp_cop : ∀ n : ℕ, p.Coprime (ℓ ^ n))
    (s : ℂ) :
    let S : ℕ → Finset K[X] := fun j ↦ monicIrreducibleFactors (Polynomial.cyclotomic (ℓ ^ j) K)
    let d : ℕ → ℕ := fun j ↦ orderOf (ZMod.unitOfCoprime (p ^ f) ((hp_cop j).pow_left f))
    (∀ j, (S j).card = (ℓ ^ j).totient / d j) ∧
    (∀ m : ℕ,
      IsPolyABCTriple (1 : K[X]) (X ^ (ℓ ^ m) - 1) (X ^ (ℓ ^ m)) ∧
      polyWamDenom ((1 : K[X]) * (X ^ (ℓ ^ m) - 1) * X ^ (ℓ ^ m)) s =
        1 + ∑ j ∈ Finset.range (m + 1), ((S j).card : ℂ) * ((d j : ℝ) : ℂ) ^ s ∧
      polyWamNum ((1 : K[X]) * (X ^ (ℓ ^ m) - 1) * X ^ (ℓ ^ m)) s =
        ((ℓ ^ m : ℕ) : ℂ) +
          (polyWamDenom ((1 : K[X]) * (X ^ (ℓ ^ m) - 1) * X ^ (ℓ ^ m)) s - 1)) := by
  classical
  intro S d
  have : Fact p.Prime := ⟨hp⟩
  have hS_deg : ∀ j, ∀ P ∈ S j, P.natDegree = d j := fun j P hP ↦
    Polynomial.natDegree_of_dvd_cyclotomic_of_irreducible hcard (hp_cop j)
      ((mem_monicIrreducibleFactors (Polynomial.cyclotomic_ne_zero _ K)).mp hP).2.2
      ((mem_monicIrreducibleFactors (Polynomial.cyclotomic_ne_zero _ K)).mp hP).2.1
  have hS_card : ∀ j, (S j).card = (ℓ ^ j).totient / d j := fun j ↦ by
    have hfin : S j = (UniqueFactorizationMonoid.normalizedFactors
        (Polynomial.cyclotomic (ℓ ^ j) K)).toFinset :=
      monicIrreducibleFactors_eq_toFinset _
    rw [hfin, Polynomial.normalizedFactors_cyclotomic_card hcard (hp_cop j)]
  have hX_nin_S : ∀ j, X ∉ S j := fun j hX ↦ by
    have hdvd := ((mem_monicIrreducibleFactors (Polynomial.cyclotomic_ne_zero _ K)).mp hX).2.2.trans
      (Polynomial.cyclotomic.dvd_X_pow_sub_one (ℓ ^ j) K)
    have hev := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd Polynomial.eval_X
    simp [zero_pow (pow_ne_zero j hℓ.ne_zero)] at hev
  have hsep : ∀ M : ℕ, (X ^ (ℓ ^ M) - 1 : K[X]).Separable := fun M ↦ by
    simpa using Polynomial.separable_X_pow_sub_C_unit (1 : Kˣ) (IsUnit.mk0 _ (hcast_ne M))
  have hS_disj : ∀ i j, i ≠ j → Disjoint (S i) (S j) := fun i j hij ↦ by
    rw [Finset.disjoint_left]; intro P hPi hPj
    obtain ⟨_, hPirr, hdi⟩ :=
      (mem_monicIrreducibleFactors (Polynomial.cyclotomic_ne_zero _ K)).mp hPi
    obtain ⟨_, _, hdj⟩ := (mem_monicIrreducibleFactors (Polynomial.cyclotomic_ne_zero _ K)).mp hPj
    have hsub : {i, j} ⊆ Finset.range (max i j + 1) := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      rcases hx with rfl | rfl <;> omega
    have hprod_dvd : Polynomial.cyclotomic (ℓ ^ i) K * Polynomial.cyclotomic (ℓ ^ j) K ∣
        X ^ (ℓ ^ max i j) - 1 := by
      rw [← prod_range_cyclotomic_prime_pow K hℓ (max i j),
        ← Finset.prod_pair (f := fun k ↦ Polynomial.cyclotomic (ℓ ^ k) K) hij]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact hPirr.not_isUnit ((hsep (max i j)).squarefree P ((mul_dvd_mul hdi hdj).trans hprod_dvd))
  have hS_prod : ∀ j, ∏ P ∈ S j, P = Polynomial.cyclotomic (ℓ ^ j) K := fun j ↦
    monic_prod_monicIrreducibleFactors_of_squarefree (Polynomial.cyclotomic.monic _ K)
      (Squarefree.squarefree_of_dvd (Polynomial.cyclotomic.dvd_X_pow_sub_one _ K)
        (hsep j).squarefree)
  refine ⟨hS_card, fun m ↦ ?_⟩
  have htriple : IsPolyABCTriple (1 : K[X]) (X ^ (ℓ ^ m) - 1) (X ^ (ℓ ^ m)) := by
    refine ⟨isCoprime_one_left, by ring, Or.inr (Or.inr ?_)⟩
    rw [Polynomial.derivative_X_pow]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (hcast_ne m)) (pow_ne_zero _ Polynomial.X_ne_zero)
  let B_m := (Finset.range (m + 1)).biUnion S
  let I_m := insert X B_m
  let e_m : K[X] → ℕ := fun P ↦ if P = X then ℓ ^ m else 1
  have hX_nin_B : X ∉ B_m := by
    simp only [B_m, Finset.mem_biUnion, not_exists, not_and]; exact fun j _ ↦ hX_nin_S j
  have hI_hq : ∀ P ∈ I_m, P.Monic ∧ Irreducible P := fun P hP ↦ by
    simp only [I_m, B_m, Finset.mem_insert, Finset.mem_biUnion] at hP
    rcases hP with rfl | ⟨j, _, hPj⟩
    · exact ⟨Polynomial.monic_X, Polynomial.irreducible_X⟩
    · have h := (mem_monicIrreducibleFactors (Polynomial.cyclotomic_ne_zero _ K)).mp hPj
      exact ⟨h.1, h.2.1⟩
  have hI_he : ∀ P ∈ I_m, 1 ≤ e_m P := fun P _ ↦ by
    dsimp [e_m]; split_ifs <;> [exact Nat.one_le_pow _ _ hℓ.pos; exact le_rfl]
  have hprod_B : ∏ P ∈ B_m, P = X ^ (ℓ ^ m) - 1 := by
    rw [Finset.prod_biUnion (fun i _ j _ hij ↦ hS_disj i j hij),
      Finset.prod_congr rfl fun j _ ↦ hS_prod j, prod_range_cyclotomic_prime_pow K hℓ m]
  have he_B : ∏ P ∈ B_m, P ^ e_m P = ∏ P ∈ B_m, P := Finset.prod_congr rfl fun P hP ↦ by
    have hPX : P ≠ X := fun h ↦ hX_nin_B (h ▸ hP); simp [e_m, hPX]
  have hf : (1 : K[X]) * (X ^ (ℓ ^ m) - 1) * X ^ (ℓ ^ m) =
      Polynomial.C ((1 : Kˣ) : K) * ∏ P ∈ I_m, P ^ e_m P := by
    rw [Finset.prod_insert hX_nin_B, show e_m X = ℓ ^ m from by simp [e_m], he_B, hprod_B]
    simp [mul_comm]
  have hfac := polyWam_eq_of_factorization (K := K) I_m id e_m 1 hI_hq
    (Set.injOn_id (s := (I_m : Set K[X]))) hI_he s
  simp only [id_eq] at hfac; rw [← hf] at hfac
  have hsum_B : ∑ P ∈ B_m, ((P.natDegree : ℝ) : ℂ) ^ s =
      ∑ j ∈ Finset.range (m + 1), ((S j).card : ℂ) * ((d j : ℝ) : ℂ) ^ s := by
    rw [Finset.sum_biUnion (fun i _ j _ hij ↦ hS_disj i j hij)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl fun P hP ↦ by rw [hS_deg j P hP], Finset.sum_const, nsmul_eq_mul]
  rcases hfac with ⟨hnum, hden⟩
  rw [Finset.sum_insert hX_nin_B, Polynomial.natDegree_X] at hden hnum
  simp only [Nat.cast_one, Complex.ofReal_one, Complex.one_cpow] at hden hnum
  have hden_eq : polyWamDenom ((1 : K[X]) * (X ^ (ℓ ^ m) - 1) * X ^ (ℓ ^ m)) s =
      1 + ∑ j ∈ Finset.range (m + 1), ((S j).card : ℂ) * ((d j : ℝ) : ℂ) ^ s := by rw [hden, hsum_B]
  have hsum_num_B : ∑ P ∈ B_m, (e_m P : ℂ) * ((P.natDegree : ℝ) : ℂ) ^ s =
      ∑ P ∈ B_m, ((P.natDegree : ℝ) : ℂ) ^ s := Finset.sum_congr rfl fun P hP ↦ by
    have hPX : P ≠ X := fun h ↦ hX_nin_B (h ▸ hP); simp [e_m, hPX]
  refine ⟨htriple, hden_eq, ?_⟩
  rw [hnum, hsum_num_B, hsum_B, hden_eq, show e_m X = ℓ ^ m from by simp [e_m], mul_one]; ring

private lemma geom_denom_tail_bound {ℓ c d1 rc : ℕ} (hℓ : ℓ.Prime) (hd1 : 0 < d1) (hrc : 1 ≤ rc)
    {s : ℂ} {S_card : ℕ → ℕ} {d : ℕ → ℕ}
    (hS_const : ∀ t, S_card (c + t) = rc) (hd_growth : ∀ t, d (c + t) = d1 * ℓ ^ t) :
    let α := max s.re (1 / 2)
    let r := (ℓ : ℝ) ^ α
    let A := ∑ j ∈ Finset.range c, (S_card j : ℝ) * ‖((d j : ℝ) : ℂ) ^ s‖
    let K2 := (rc : ℝ) * ((d1 : ℝ) ^ s.re) * (r ^ 2 / (r - 1))
    1 < r ∧ 0 < K2 ∧ 0 ≤ 1 + A ∧
      ∀ t : ℕ, ‖1 + ∑ j ∈ Finset.range (c + t + 1), (S_card j : ℂ) * ((d j : ℝ) : ℂ) ^ s‖ ≤
        (1 + A) + K2 * r ^ t := by
  intro α r A K2
  have hr_gt1 : 1 < r := Real.one_lt_rpow (by exact_mod_cast hℓ.one_lt)
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr_gt1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ.pos
  have hd1_pos : (0 : ℝ) < (d1 : ℝ) := Nat.cast_pos.mpr hd1
  have hK2_pos : 0 < K2 := mul_pos (mul_pos (by exact_mod_cast hrc)
    (Real.rpow_pos_of_pos hd1_pos _)) (div_pos (pow_pos (by linarith) 2) hr_sub_pos)
  have hC1_nonneg : 0 ≤ 1 + A := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine ⟨hr_gt1, hK2_pos, hC1_nonneg, fun t ↦ ?_⟩
  have hsplit : Finset.range (c + t + 1) = Finset.range c ∪ Finset.Ico c (c + t + 1) := by
    ext x; simp; omega
  have hdisj : Disjoint (Finset.range c) (Finset.Ico c (c + t + 1)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp at h1 h2; omega
  have hIco : ∑ j ∈ Finset.Ico c (c + t + 1), (S_card j : ℂ) * ((d j : ℝ) : ℂ) ^ s =
      ∑ i ∈ Finset.range (t + 1), (S_card (c + i) : ℂ) * ((d (c + i) : ℝ) : ℂ) ^ s :=
    Finset.sum_bij (fun j _ ↦ j - c) (fun j hj ↦ by simp at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp at hj₁ hj₂; omega)
      (fun i hi ↦ ⟨c + i, by simp at hi ⊢; omega, by omega⟩)
      (fun j hj ↦ by simp only [Finset.mem_Ico] at hj; rw [Nat.add_sub_of_le hj.1])
  rw [hsplit, Finset.sum_union hdisj, hIco]
  have htri : ‖1 + (∑ j ∈ Finset.range c, (S_card j : ℂ) * ((d j : ℝ) : ℂ) ^ s +
      ∑ i ∈ Finset.range (t + 1), (S_card (c + i) : ℂ) * ((d (c + i) : ℝ) : ℂ) ^ s)‖ ≤
      1 + A + ∑ i ∈ Finset.range (t + 1),
        (S_card (c + i) : ℝ) * ‖((d (c + i) : ℝ) : ℂ) ^ s‖ := by
    refine (norm_add_le (1 : ℂ) _).trans ?_; rw [norm_one, add_assoc]; gcongr
    exact (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (by simp [A]))
      ((norm_sum_le _ _).trans (by simp)))
  have hsum_i : ∑ i ∈ Finset.range (t + 1),
        (S_card (c + i) : ℝ) * ‖((d (c + i) : ℝ) : ℂ) ^ s‖ ≤
      (rc : ℝ) * (d1 : ℝ) ^ s.re * ∑ i ∈ Finset.range (t + 1), r ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hS_const i, hd_growth i, Complex.norm_cpow_eq_rpow_re_of_pos
      (Nat.cast_pos.mpr (mul_pos hd1 (pow_pos hℓ.pos i))), Nat.cast_mul, Nat.cast_pow,
      Real.mul_rpow hd1_pos.le (pow_nonneg hℓ_pos.le i), ← Real.rpow_natCast (ℓ : ℝ) i,
      ← Real.rpow_mul hℓ_pos.le, mul_comm (i : ℝ) s.re, Real.rpow_mul hℓ_pos.le, Real.rpow_natCast]
    have hle_r := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hℓ.one_lt.le : (1 : ℝ) ≤ ℓ)
      (le_max_left s.re (1 / 2))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hℓ_pos.le _) hle_r i)
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hd1_pos.le _))
  have hgeom : ∑ i ∈ Finset.range (t + 1), r ^ i ≤ (r ^ 2 / (r - 1)) * r ^ t := by
    have hgm := geom_sum_mul r (t + 1)
    calc ∑ i ∈ Finset.range (t + 1), r ^ i ≤ r ^ (t + 1) / (r - 1) :=
          (le_div_iff₀ hr_sub_pos).mpr (by linarith)
      _ ≤ r ^ (t + 2) / (r - 1) :=
          div_le_div_of_nonneg_right (pow_le_pow_right₀ hr_gt1.le (by omega)) hr_sub_pos.le
      _ = (r ^ 2 / (r - 1)) * r ^ t := by rw [pow_add, mul_comm (r ^ t)]; ring
  calc ‖1 + (∑ j ∈ Finset.range c, _ + ∑ i ∈ Finset.range (t + 1), _)‖
      ≤ 1 + A + ∑ i ∈ Finset.range (t + 1),
          (S_card (c + i) : ℝ) * ‖((d (c + i) : ℝ) : ℂ) ^ s‖ := htri
    _ ≤ 1 + A + ((rc : ℝ) * (d1 : ℝ) ^ s.re * ∑ i ∈ Finset.range (t + 1), r ^ i) := by linarith
    _ ≤ 1 + A + (rc : ℝ) * (d1 : ℝ) ^ s.re * ((r ^ 2 / (r - 1)) * r ^ t) := by gcongr
    _ = 1 + A + K2 * r ^ t := by dsimp [K2]; ring

/-- **Theorem 2 (`thm:wam_divergence_polynomials`)**: For every finite field `K`, every `s : ℂ`
with `Re(s) < 1`, and every `B : ℝ`, there exists a polynomial ABC triple `(a, b, c)` over `K`
with `polyWamDenom (a * b * c) s ≠ 0` and `B < ‖polyWam (a * b * c) s‖`. -/
theorem wam_divergence_polynomials (K : Type*) [Field K] [Finite K]
    {s : ℂ} (hs : s.re < 1) (B : ℝ) :
    ∃ a b c : K[X],
      IsPolyABCTriple a b c ∧ polyWamDenom (a * b * c) s ≠ 0 ∧ B < ‖polyWam (a * b * c) s‖ := by
  have := Fintype.ofFinite K
  obtain ⟨ℓ, hℓ, hℓ_odd, hℓ_ndvd_card⟩ := exists_odd_prime_not_dvd_card K
  obtain ⟨p, _, f, hp, hcard⟩ := FiniteField.card' K
  have hp_ne_ℓ : p ≠ ℓ := by rintro rfl; exact hℓ_ndvd_card (hcard ▸ dvd_pow_self p f.ne_zero)
  have hp_cop : ∀ n : ℕ, p.Coprime (ℓ ^ n) := fun n ↦
    ((Nat.coprime_primes hp hℓ).mpr hp_ne_ℓ).pow_right n
  have hq_cop : ∀ n : ℕ, (Fintype.card K).Coprime (ℓ ^ n) := fun n ↦
    hcard ▸ (hp_cop n).pow_left (f : ℕ)
  have hcast_ne : ∀ m : ℕ, ((ℓ ^ m : ℕ) : K) ≠ 0 := fun m hm ↦
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, dvd_rfl, (CharP.cast_eq_zero_iff K p (ℓ ^ m)).mp hm⟩
      (hp_cop m)
  let S : ℕ → Finset K[X] := fun j ↦ monicIrreducibleFactors (Polynomial.cyclotomic (ℓ ^ j) K)
  let d : ℕ → ℕ := fun j ↦ orderOf (ZMod.unitOfCoprime (p ^ (f : ℕ)) ((hp_cop j).pow_left (f : ℕ)))
  obtain ⟨hS_card, hWam⟩ := cyclotomic_tower_wam_formula K hℓ hp hcard hcast_ne hp_cop s
  change (∀ j, (S j).card = (ℓ ^ j).totient / d j) at hS_card
  change (∀ m : ℕ, IsPolyABCTriple (1 : K[X]) (X ^ (ℓ ^ m) - 1) (X ^ (ℓ ^ m)) ∧
    polyWamDenom ((1 : K[X]) * (X ^ (ℓ ^ m) - 1) * X ^ (ℓ ^ m)) s =
      1 + ∑ j ∈ Finset.range (m + 1), ((S j).card : ℂ) * ((d j : ℝ) : ℂ) ^ s ∧
    polyWamNum ((1 : K[X]) * (X ^ (ℓ ^ m) - 1) * X ^ (ℓ ^ m)) s =
      ((ℓ ^ m : ℕ) : ℂ) +
        (polyWamDenom ((1 : K[X]) * (X ^ (ℓ ^ m) - 1) * X ^ (ℓ ^ m)) s - 1)) at hWam
  have hlte :=
    lte_orderOf_cyclotomic_tower (q := Fintype.card K) Fintype.one_lt_card hℓ hℓ_odd hq_cop
  have hd_eq : ∀ j, orderOf (ZMod.unitOfCoprime (Fintype.card K) (hq_cop j)) = d j :=
    fun j ↦ congrArg orderOf (Units.ext (by simp [hcard]))
  dsimp only at hlte; simp_rw [hd_eq] at hlte
  set c : ℕ := multiplicity ℓ (Fintype.card K ^ d 1 - 1)
  obtain ⟨hc1, hd_growth⟩ := hlte
  have hrc_pos : 1 ≤ (S c).card := by
    have : NeZero (ℓ ^ 1) := ⟨pow_ne_zero 1 hℓ.ne_zero⟩
    have hdv : d 1 ∣ Fintype.card (ZMod (ℓ ^ 1))ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hℓ zero_lt_one] at hdv
    simp only [tsub_self, pow_zero, one_mul] at hdv
    have hle := (Nat.le_of_dvd (Nat.sub_pos_of_lt hℓ.one_lt) hdv).trans
      (Nat.le_mul_of_pos_left _ (pow_pos hℓ.pos (c - 1)))
    rw [hS_card c, hd_growth 0, pow_zero, mul_one, Nat.totient_prime_pow hℓ (by omega)]
    exact Nat.div_pos hle (orderOf_pos _)
  have hS_const : ∀ t : ℕ, (S (c + t)).card = (S c).card := fun t ↦ by
    rw [hS_card (c + t), hS_card c, hd_growth t, hd_growth 0, pow_zero, mul_one,
      Nat.totient_prime_pow hℓ (by omega), Nat.totient_prime_pow hℓ (by omega),
      show c + t - 1 = t + (c - 1) by omega, pow_add, mul_assoc, mul_comm (d 1) (ℓ ^ t)]
    exact Nat.mul_div_mul_left _ _ (pow_pos hℓ.pos t)
  have hdiff_ne : ∀ t : ℕ,
      polyWamDenom ((1 : K[X]) * (X ^ (ℓ ^ (c + t + 1)) - 1) * X ^ (ℓ ^ (c + t + 1))) s -
        polyWamDenom ((1 : K[X]) * (X ^ (ℓ ^ (c + t)) - 1) * X ^ (ℓ ^ (c + t))) s ≠ 0 := by
    intro t; rw [(hWam (c + t + 1)).2.1, (hWam (c + t)).2.1, Finset.sum_range_succ]
    have hsub : 1 + (∑ j ∈ Finset.range (c + t + 1), ((S j).card : ℂ) * ((d j : ℝ) : ℂ) ^ s +
        ((S (c + t + 1)).card : ℂ) * ((d (c + t + 1) : ℝ) : ℂ) ^ s) -
        (1 + ∑ j ∈ Finset.range (c + t + 1), ((S j).card : ℂ) * ((d j : ℝ) : ℂ) ^ s) =
        ((S (c + t + 1)).card : ℂ) * ((d (c + t + 1) : ℝ) : ℂ) ^ s := by ring
    rw [hsub]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (by rw [add_assoc c t 1, hS_const (t + 1)]; omega)) ?_
    exact Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (orderOf_pos _).ne')))
  obtain ⟨hr_gt1, hK2_pos, hC1_nonneg, hD_bound⟩ := geom_denom_tail_bound hℓ (orderOf_pos _)
    hrc_pos (S_card := fun j ↦ (S j).card) (d := d) hS_const hd_growth
  let α : ℝ := max s.re (1 / 2); let r : ℝ := (ℓ : ℝ) ^ α; let base : ℝ := (ℓ : ℝ) ^ (1 - α)
  let C1 : ℝ := 1 + ∑ j ∈ Finset.range c, ((S j).card : ℝ) * ‖((d j : ℝ) : ℂ) ^ s‖
  let K2 : ℝ := ((S c).card : ℝ) * ((d 1 : ℝ) ^ s.re) * (r ^ 2 / (r - 1))
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ.pos
  have hbase_gt1 : 1 < base :=
    Real.one_lt_rpow (by exact_mod_cast hℓ.one_lt) (sub_pos.mpr (max_lt hs (by norm_num)))
  have hbase_mul_r : base * r = (ℓ : ℝ) := by
    dsimp [base, r]; rw [← Real.rpow_add hℓ_pos]; simp
  let M_target : ℝ := (max B 0 + 2) * (C1 + K2 * r) + 1
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hbase_gt1).eventually_gt_atTop (M_target / (ℓ : ℝ) ^ c))
  have hT_gt : M_target < (ℓ : ℝ) ^ c * base ^ T := by
    have := hT T le_rfl; rwa [div_lt_iff₀' (pow_pos hℓ_pos c)] at this
  have hchoose : ∃ m : ℕ, (c + T ≤ m ∧ m ≤ c + T + 1) ∧
      polyWamDenom ((1 : K[X]) * (X ^ (ℓ ^ m) - 1) * X ^ (ℓ ^ m)) s ≠ 0 := by
    by_cases h0 : polyWamDenom ((1 : K[X]) * (X ^ (ℓ ^ (c + T)) - 1) * X ^ (ℓ ^ (c + T))) s = 0
    · exact ⟨c + T + 1, ⟨by omega, le_rfl⟩, fun h1 ↦ hdiff_ne T (by rw [h0, h1, sub_zero])⟩
    · exact ⟨c + T, ⟨le_rfl, by omega⟩, h0⟩
  obtain ⟨m, ⟨hm_ge, hm_le⟩, hm_ne⟩ := hchoose
  refine ⟨1, X ^ (ℓ ^ m) - 1, X ^ (ℓ ^ m), (hWam m).1, hm_ne, ?_⟩
  have hrT_ge1 : 1 ≤ r ^ T := one_le_pow₀ hr_gt1.le
  have hD_le : ‖polyWamDenom ((1 : K[X]) * (X ^ (ℓ ^ m) - 1) * X ^ (ℓ ^ m)) s‖ ≤
      (C1 + K2 * r) * r ^ T := by
    rcases (by omega : m = c + T ∨ m = c + T + 1) with rfl | rfl
    · have h1 := (hWam (c + T)).2.1 ▸ hD_bound T
      have h2 : K2 * r ^ T ≤ K2 * r * r ^ T :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK2_pos.le hr_gt1.le)
          (pow_nonneg (by linarith) T)
      have h3 : C1 ≤ C1 * r ^ T := le_mul_of_one_le_right hC1_nonneg hrT_ge1
      linarith
    · have h1 := (hWam (c + T + 1)).2.1 ▸ hD_bound (T + 1)
      have h2 : K2 * r ^ (T + 1) = K2 * r * r ^ T := by rw [pow_succ']; ring
      have h3 : C1 ≤ C1 * r ^ T := le_mul_of_one_le_right hC1_nonneg hrT_ge1
      linarith
  have hpow_ge : (ℓ : ℝ) ^ (c + T) ≤ ((ℓ ^ m : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right hℓ.pos hm_ge
  have hpow_id : (ℓ : ℝ) ^ (c + T) = ((ℓ : ℝ) ^ c * base ^ T) * r ^ T := by
    rw [pow_add, ← hbase_mul_r, mul_pow]; ring
  have hpow_gt : (max B 0 + 2) * ((C1 + K2 * r) * r ^ T) < ((ℓ ^ m : ℕ) : ℝ) - 1 := by
    have h1 : (max B 0 + 2) * ((C1 + K2 * r) * r ^ T) + 1 ≤ M_target * r ^ T := by
      dsimp [M_target]; nlinarith
    have h2 : M_target * r ^ T < ((ℓ : ℝ) ^ c * base ^ T) * r ^ T :=
      mul_lt_mul_of_pos_right hT_gt (by linarith)
    linarith
  set D := polyWamDenom ((1 : K[X]) * (X ^ (ℓ ^ m) - 1) * X ^ (ℓ ^ m)) s
  have hnum_ge : ((ℓ ^ m : ℕ) : ℝ) - 1 - ‖D‖ ≤
      ‖polyWamNum ((1 : K[X]) * (X ^ (ℓ ^ m) - 1) * X ^ (ℓ ^ m)) s‖ := by
    rw [(hWam m).2.2]
    have htri := norm_sub_le_norm_add_left ((ℓ ^ m : ℕ) : ℂ) (D - 1)
    rw [Complex.norm_natCast] at htri
    have htri2 : ‖D - 1‖ ≤ ‖D‖ + 1 := by simpa using norm_sub_le D (1 : ℂ)
    linarith
  have hD_pos : 0 < ‖D‖ := norm_pos_iff.mpr hm_ne
  rw [polyWam_def, norm_div]
  have hdiv_gt : B + 1 < (((ℓ ^ m : ℕ) : ℝ) - 1 - ‖D‖) / ‖D‖ := by
    rw [lt_div_iff₀ hD_pos]
    have hmul : (B + 2) * ‖D‖ ≤ (max B 0 + 2) * ((C1 + K2 * r) * r ^ T) :=
      mul_le_mul (by linarith [le_max_left B 0]) hD_le hD_pos.le (by positivity)
    linarith
  exact lt_of_lt_of_le (by linarith)
    (hdiv_gt.le.trans (div_le_div_of_nonneg_right hnum_ge hD_pos.le))

end Papers.arxiv_2510_06993

end

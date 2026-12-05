module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kawałek and Armin Weiß, "Violating
   Constant Degree Hypothesis Requires Breaking Symmetry", lipics-stacs-2025-58, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.58. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.lipics_stacs_2025_58.Circuits

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Binomial Inversion, Lucas Digit Characterization, and Hypergraph Fourier Basis

This file supplies the algebraic and combinatorial infrastructure used in the constructive circuit
of Proposition 19 (`CircuitConstruction.lean`):
- Alternating binomial inversion (`binomial_inversion_sdiff`, `choose_mul_choose_sdiff_zmod`),
- Existence of zero-sum weights `φ : ZMod p → ZMod q` with nonzero leading alternating
  binomial transform (`exists_zeroSum_coeff_ne_zero`),
- Lucas modulo-`p` characterization of `m % p ^ k_p` via `C(m, p ^ i)`
  (`mod_pow_eq_iff_choose_pow`),
- Symmetric binomial and subset-sum hypergraphs and Fourier residue indicator over `𝔽_p` into `𝔽_q`.
-/

public section

namespace Papers.lipics_stacs_2025_58

open Finset

section BinomialInversion

theorem binomial_inversion_sdiff :
    ∀ M N r : ℕ, M ≤ N →
      (∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ j * (((N - j).choose (r - j) : ℕ) : ℤ) * ((M.choose j : ℕ) : ℤ)) =
        (((N - M).choose r : ℕ) : ℤ)
  | 0, N, r, _ => by
    have hsum : (∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ j * (((N - j).choose (r - j) : ℕ) : ℤ) * ((Nat.choose 0 j : ℕ) : ℤ)) =
        (-1 : ℤ) ^ 0 * (((N - 0).choose (r - 0) : ℕ) : ℤ) * ((Nat.choose 0 0 : ℕ) : ℤ) := by
      refine Finset.sum_eq_single 0 (fun j _ hj ↦ ?_)
        (fun h ↦ absurd (Finset.mem_range.2 (Nat.succ_pos r)) h)
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    rw [hsum]; simp
  | M + 1, N, 0, _ => by simp
  | M + 1, N, r + 1, hMN => by
    have hsplit : (∑ j ∈ Finset.range (r + 2),
        (-1 : ℤ) ^ j * (((N - j).choose (r + 1 - j) : ℕ) : ℤ) *
          (((M + 1).choose j : ℕ) : ℤ)) =
        (∑ j ∈ Finset.range (r + 2),
          (-1 : ℤ) ^ j * (((N - j).choose (r + 1 - j) : ℕ) : ℤ) * ((M.choose j : ℕ) : ℤ)) +
        ∑ j ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ (j + 1) * (((N - (j + 1)).choose (r - j) : ℕ) : ℤ) *
            ((M.choose j : ℕ) : ℤ) := by
      rw [Finset.sum_range_succ' _ (r + 1), Finset.sum_range_succ' _ (r + 1)]
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, one_mul, Nat.sub_zero]
      have hmid : (∑ k ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ (k + 1) * (((N - (k + 1)).choose (r + 1 - (k + 1)) : ℕ) : ℤ) *
            (((M + 1).choose (k + 1) : ℕ) : ℤ)) =
          (∑ k ∈ Finset.range (r + 1),
            (-1 : ℤ) ^ (k + 1) * (((N - (k + 1)).choose (r + 1 - (k + 1)) : ℕ) : ℤ) *
              ((M.choose (k + 1) : ℕ) : ℤ)) +
          ∑ k ∈ Finset.range (r + 1),
            (-1 : ℤ) ^ (k + 1) * (((N - (k + 1)).choose (r - k) : ℕ) : ℤ) *
              ((M.choose k : ℕ) : ℤ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.choose_succ_succ M k, show r + 1 - (k + 1) = r - k by omega]
        push_cast
        ring
      rw [hmid]
      ring
    have ih1 := binomial_inversion_sdiff M N (r + 1) (by omega)
    have ih2 := binomial_inversion_sdiff M (N - 1) r (by omega)
    have hrew2 : (∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (j + 1) * (((N - (j + 1)).choose (r - j) : ℕ) : ℤ) *
          ((M.choose j : ℕ) : ℤ)) =
        -∑ j ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ j * ((((N - 1) - j).choose (r - j) : ℕ) : ℤ) *
            ((M.choose j : ℕ) : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show N - (j + 1) = (N - 1) - j by omega, pow_succ]
      ring
    rw [hsplit, ih1, hrew2, ih2]
    have hNM : N - M = (N - (M + 1)) + 1 := by omega
    have hN1M : N - 1 - M = N - (M + 1) := by omega
    rw [hNM, hN1M, Nat.choose_succ_succ]
    push_cast
    ring

theorem choose_mul_choose_sdiff_zmod {q : ℕ} (φ : ℕ → ZMod q)
    {n m t : ℕ} (hm : m ≤ n) :
    (∑ s ∈ Finset.range (t + 1),
        φ s * ((m.choose s * (n - m).choose (t - s) : ℕ) : ZMod q)) =
      ∑ k ∈ Finset.range (t + 1),
        ((m.choose k * (n - k).choose (t - k) : ℕ) : ZMod q) *
          ∑ s ∈ Finset.range (k + 1),
            (-1 : ZMod q) ^ (k - s) * (k.choose s : ZMod q) * φ s := by
  have term_eq : ∀ s ∈ Finset.range (t + 1),
      φ s * ((m.choose s * (n - m).choose (t - s) : ℕ) : ZMod q) =
        ∑ k ∈ Finset.Icc s t,
          φ s * ((-1 : ZMod q) ^ (k - s) * (k.choose s : ZMod q) *
            ((m.choose k * (n - k).choose (t - k) : ℕ) : ZMod q)) := by
    intro s hs
    have hst : s ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    by_cases hsm : s ≤ m
    · have hinv : (((n - m).choose (t - s) : ℕ) : ZMod q) =
          ∑ j ∈ Finset.range (t - s + 1),
            (-1 : ZMod q) ^ j * (((n - s - j).choose (t - s - j) : ℕ) : ZMod q) *
              (((m - s).choose j : ℕ) : ZMod q) := by
        have hz := congrArg (Int.cast : ℤ → ZMod q)
          (binomial_inversion_sdiff (m - s) (n - s) (t - s) (by omega))
        rw [show (n - s) - (m - s) = n - m by omega] at hz
        simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow] using hz.symm
      rw [Nat.cast_mul, hinv, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_bij' (fun j _ ↦ s + j) (fun k _ ↦ k - s) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        exact Finset.mem_Icc.2 ⟨Nat.le_add_right s j, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact Finset.mem_range.2 (by omega)
      · intro j _; omega
      · intro k hk; exact Nat.add_sub_cancel' (Finset.mem_Icc.1 hk).1
      · intro j _
        have hch : m.choose (s + j) * (s + j).choose s = m.choose s * (m - s).choose j := by
          simpa [Nat.add_sub_cancel_left] using
            Nat.choose_mul (n := m) (k := s + j) (s := s) (Nat.le_add_right s j)
        have hchz : ((m.choose (s + j) : ℕ) : ZMod q) * (((s + j).choose s : ℕ) : ZMod q) =
            ((m.choose s : ℕ) : ZMod q) * (((m - s).choose j : ℕ) : ZMod q) := by
          simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod q) hch
        rw [Nat.add_sub_cancel_left, show n - s - j = n - (s + j) by omega,
          show t - s - j = t - (s + j) by omega, Nat.cast_mul]
        calc
          φ s * (((m.choose s : ℕ) : ZMod q) *
              ((-1 : ZMod q) ^ j * (((n - (s + j)).choose (t - (s + j)) : ℕ) : ZMod q) *
                ((m - s).choose j : ZMod q)))
            = φ s * (-1 : ZMod q) ^ j * (((n - (s + j)).choose (t - (s + j)) : ℕ) : ZMod q) *
                ((m.choose s : ZMod q) * ((m - s).choose j : ZMod q)) := by ring
          _ = φ s * (-1 : ZMod q) ^ j * (((n - (s + j)).choose (t - (s + j)) : ℕ) : ZMod q) *
                (((m.choose (s + j) : ℕ) : ZMod q) * (((s + j).choose s : ℕ) : ZMod q)) := by
              rw [hchz]
          _ = φ s * ((-1 : ZMod q) ^ j * (((s + j).choose s : ℕ) : ZMod q) *
                (((m.choose (s + j) : ℕ) : ZMod q) *
                  (((n - (s + j)).choose (t - (s + j)) : ℕ) : ZMod q))) := by ring
    · have hms : m < s := lt_of_not_ge hsm
      rw [Nat.choose_eq_zero_of_lt hms, zero_mul, Nat.cast_zero, mul_zero]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hmk : m < k := lt_of_lt_of_le hms (Finset.mem_Icc.1 hk).1
      simp [Nat.choose_eq_zero_of_lt hmk]
  rw [Finset.sum_congr rfl term_eq]
  have hswap : (∑ s ∈ Finset.range (t + 1), ∑ k ∈ Finset.Icc s t,
      φ s * ((-1 : ZMod q) ^ (k - s) * (k.choose s : ZMod q) *
        ((m.choose k * (n - k).choose (t - k) : ℕ) : ZMod q))) =
      ∑ k ∈ Finset.range (t + 1), ∑ s ∈ Finset.range (k + 1),
        φ s * ((-1 : ZMod q) ^ (k - s) * (k.choose s : ZMod q) *
          ((m.choose k * (n - k).choose (t - k) : ℕ) : ZMod q)) := by
    have h1 : ∀ s ∈ Finset.range (t + 1),
        (Finset.Icc s t).sum (fun k ↦ φ s * ((-1 : ZMod q) ^ (k - s) * (k.choose s : ZMod q) *
          ((m.choose k * (n - k).choose (t - k) : ℕ) : ZMod q))) =
        (Finset.range (t + 1)).sum fun k ↦ if s ≤ k then
          φ s * ((-1 : ZMod q) ^ (k - s) * (k.choose s : ZMod q) *
            ((m.choose k * (n - k).choose (t - k) : ℕ) : ZMod q)) else 0 := by
      intro s _
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.sum_filter]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    have hk_le : k ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    omega
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

theorem natCast_zmod_ne_zero_of_prime_ne {p q : ℕ} [hp : Fact p.Prime]
    [hq : Fact q.Prime] (hpq : p ≠ q) : (p : ZMod q) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact hpq ((hp.out.dvd_iff_eq hq.out.ne_one).1 h0)

private theorem poly_eval_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, Finset.sum_insert ha, ih]

private theorem poly_coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, Finset.sum_insert ha, ih]

theorem exists_zeroSum_coeff_ne_zero {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) {t : ℕ} (ht : 1 ≤ t) :
    ∃ φ : ZMod p → ZMod q, (∑ r : ZMod p, φ r = 0) ∧
      (∑ s ∈ Finset.range (t + 1),
        (-1 : ZMod q) ^ (t - s) * (t.choose s : ZMod q) * φ (s : ZMod p)) ≠ 0 := by
  classical
  let c : ZMod p → ZMod q := fun r ↦ ∑ s ∈ Finset.range (t + 1),
    if (s : ZMod p) = r then (-1 : ZMod q) ^ (t - s) * (t.choose s : ZMod q) else 0
  have hsum_c : ∑ r : ZMod p, c r = 0 := by
    dsimp only [c]
    rw [Finset.sum_comm]
    have hinner : ∀ s : ℕ, (∑ r : ZMod p,
        if (s : ZMod p) = r then (-1 : ZMod q) ^ (t - s) * (t.choose s : ZMod q) else 0) =
        (-1 : ZMod q) ^ (t - s) * (t.choose s : ZMod q) := by
      intro s
      rw [Finset.sum_eq_single (s : ZMod p)]
      · simp
      · intro r _ hr; simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have hbin := add_pow (1 : ZMod q) (-1 : ZMod q) t
    have h0 : (1 + (-1 : ZMod q)) ^ t = 0 := by
      rw [add_neg_cancel, zero_pow (by omega : t ≠ 0)]
    rw [h0] at hbin
    trans ∑ s ∈ Finset.range (t + 1),
        (1 : ZMod q) ^ s * (-1 : ZMod q) ^ (t - s) * (t.choose s : ZMod q)
    · refine Finset.sum_congr rfl fun s _ ↦ by rw [one_pow, one_mul]
    · exact hbin.symm
  have hpq0 : (p : ZMod q) ≠ 0 := natCast_zmod_ne_zero_of_prime_ne hpq
  have hc_ne : ∃ r₀ : ZMod p, c r₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    open Polynomial in
    let P : Polynomial (ZMod q) := (X - 1) ^ t
    have hP_exp : P = ∑ s ∈ Finset.range (t + 1),
        C ((-1 : ZMod q) ^ (t - s) * (t.choose s : ZMod q)) * X ^ s := by
      dsimp only [P]
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [C_mul, C_pow, C_neg, C_1, ← C_eq_natCast]
      ring
    have hmod_dvd : ∀ s : ℕ, (X ^ p - 1 : Polynomial (ZMod q)) ∣ (X ^ s - X ^ (s % p)) := by
      intro s
      have hs_eq : s = s % p + p * (s / p) := (Nat.mod_add_div s p).symm
      have hx : (X ^ s : Polynomial (ZMod q)) = X ^ (s % p) * (X ^ p) ^ (s / p) := by
        rw [← pow_mul, ← pow_add, ← hs_eq]
      have hexp : (X ^ s - X ^ (s % p) : Polynomial (ZMod q)) =
          X ^ (s % p) * ((X ^ p) ^ (s / p) - 1) := by
        rw [hx]
        ring
      have hd := sub_dvd_pow_sub_pow (X ^ p : Polynomial (ZMod q)) 1 (s / p)
      rw [one_pow] at hd
      rw [hexp]
      exact dvd_mul_of_dvd_right hd _
    have hdvd_diff : (X ^ p - 1 : Polynomial (ZMod q)) ∣
        (P - ∑ s ∈ Finset.range (t + 1),
          C ((-1 : ZMod q) ^ (t - s) * (t.choose s : ZMod q)) * X ^ (s % p)) := by
      rw [hP_exp, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun s _ ↦ ?_
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (hmod_dvd s) _
    have hred0 : (∑ s ∈ Finset.range (t + 1),
        C ((-1 : ZMod q) ^ (t - s) * (t.choose s : ZMod q)) * X ^ (s % p)) = 0 := by
      have hsplit : ∀ s : ℕ,
          C ((-1 : ZMod q) ^ (t - s) * (t.choose s : ZMod q)) * X ^ (s % p) =
            ∑ r ∈ Finset.range p, if s % p = r then
              C ((-1 : ZMod q) ^ (t - s) * (t.choose s : ZMod q)) * X ^ r else 0 := by
        intro s
        rw [Finset.sum_eq_single (s % p)]
        · simp
        · intro r _ hr; simp [hr.symm]
        · intro h; exact absurd (Finset.mem_range.2 (Nat.mod_lt s hp.out.pos)) h
      simp_rw [hsplit]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hcoeff0 : c (r : ZMod p) = 0 := hall (r : ZMod p)
      have hrmod : ∀ s : ℕ, s % p = r ↔ (s : ZMod p) = (r : ZMod p) := fun s ↦ by
        rw [Finset.mem_range] at hr
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
      have hsum_eq : (∑ s ∈ Finset.range (t + 1),
          if s % p = r then
            C ((-1 : ZMod q) ^ (t - s) * (t.choose s : ZMod q)) * X ^ r else 0) =
          C (c (r : ZMod p)) * X ^ r := by
        dsimp only [c]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp_rw [hrmod s]
        split_ifs <;> simp
      rw [hsum_eq, hcoeff0, map_zero, zero_mul]
    rw [hred0, sub_zero] at hdvd_diff
    let geom : Polynomial (ZMod q) := ∑ i ∈ Finset.range p, X ^ i
    have hfactor : (X ^ p - 1 : Polynomial (ZMod q)) = (X - 1) * geom := by
      dsimp only [geom]
      rw [sub_mul, Finset.mul_sum, one_mul]
      simp_rw [← pow_succ']
      rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i ↦ (X : Polynomial (ZMod q)) ^ i) p,
        pow_zero]
    have hP_pow : P = (X - 1) * (X - 1) ^ (t - 1) := by
      dsimp only [P]
      conv_lhs => rw [show t = 1 + (t - 1) by omega, pow_add, pow_one]
    rw [hfactor, hP_pow] at hdvd_diff
    have hx1 : (X - 1 : Polynomial (ZMod q)) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    have hdvd_geom : geom ∣ (X - 1) ^ (t - 1) := (mul_dvd_mul_iff_left hx1).1 hdvd_diff
    have heval_geom : geom.eval (1 : ZMod q) = (p : ZMod q) := by
      dsimp only [geom]
      rw [poly_eval_finset_sum]
      simp
    have hdvd_sub : (X - 1 : Polynomial (ZMod q)) ∣ (geom - C (p : ZMod q)) := by
      rw [← heval_geom, ← C_1]
      exact Polynomial.X_sub_C_dvd_sub_C_eval
    obtain ⟨Q, hQ⟩ := hdvd_sub
    have hcop : IsCoprime geom (X - 1 : Polynomial (ZMod q)) := by
      refine ⟨C ((p : ZMod q)⁻¹), -(C ((p : ZMod q)⁻¹) * Q), ?_⟩
      have h1 : C ((p : ZMod q)⁻¹) * geom - C ((p : ZMod q)⁻¹) * ((X - 1) * Q) =
          C ((p : ZMod q)⁻¹ * (p : ZMod q)) := by
        rw [← mul_sub, ← hQ]
        simp [C_mul]
      rw [inv_mul_cancel₀ hpq0, map_one] at h1
      linear_combination h1
    have hunit : IsUnit geom := (hcop.pow_right).isUnit_of_dvd hdvd_geom
    have hdeg0 : geom.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have hdeg_pos : 1 ≤ geom.natDegree := by
      have hp2 : 2 ≤ p := hp.out.two_le
      have hlc : geom.coeff (p - 1) = 1 := by
        dsimp only [geom]
        rw [poly_coeff_finset_sum]
        simp only [Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single (p - 1)]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
      have hne0 : geom.coeff (p - 1) ≠ 0 := by rw [hlc]; exact one_ne_zero
      have hle := Polynomial.le_natDegree_of_ne_zero hne0
      omega
    omega
  obtain ⟨r₀, hr₀⟩ := hc_ne
  have hex_r₁ : ∃ r₁ : ZMod p, c r₁ ≠ c r₀ := by
    by_contra hall
    push Not at hall
    have hcon : ∑ r : ZMod p, c r = (p : ZMod q) * c r₀ := by
      rw [Finset.sum_congr rfl (fun r _ ↦ hall r), Finset.sum_const, Finset.card_univ,
        ZMod.card p, nsmul_eq_mul]
    rw [hsum_c] at hcon
    exact (mul_eq_zero.1 hcon.symm).elim hpq0 hr₀
  obtain ⟨r₁, hr₁⟩ := hex_r₁
  have hr_ne : r₁ ≠ r₀ := fun h ↦ hr₁ (congrArg c h)
  let φ : ZMod p → ZMod q := fun r ↦ if r = r₀ then 1 else if r = r₁ then -1 else 0
  refine ⟨φ, ?_, ?_⟩
  · dsimp only [φ]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), ite_eq_left rfl]
    rw [← Finset.add_sum_erase (Finset.univ.erase r₀) _
      (Finset.mem_erase.2 ⟨hr_ne, Finset.mem_univ _⟩), ite_eq_right hr_ne, ite_eq_left rfl]
    have hrest : (∑ r ∈ (Finset.univ.erase r₀).erase r₁,
        if r = r₀ then (1 : ZMod q) else if r = r₁ then -1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr1 : r ≠ r₁ := (Finset.mem_erase.1 hr).1
      have hr0 : r ≠ r₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
      simp [hr0, hr1]
    rw [hrest, add_zero, add_neg_cancel]
  · have hsum_eq : (∑ s ∈ Finset.range (t + 1),
        (-1 : ZMod q) ^ (t - s) * (t.choose s : ZMod q) * φ (s : ZMod p)) =
        ∑ r : ZMod p, c r * φ r := by
      dsimp only [c]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single (s : ZMod p)]
      · simp
      · intro r _ hr; simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_eq]
    dsimp only [φ]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀), ite_eq_left rfl, mul_one]
    rw [← Finset.add_sum_erase (Finset.univ.erase r₀) _
      (Finset.mem_erase.2 ⟨hr_ne, Finset.mem_univ _⟩), ite_eq_right hr_ne, ite_eq_left rfl,
      mul_neg_one]
    have hrest : (∑ r ∈ (Finset.univ.erase r₀).erase r₁,
        c r * if r = r₀ then (1 : ZMod q) else if r = r₁ then -1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr1 : r ≠ r₁ := (Finset.mem_erase.1 hr).1
      have hr0 : r ≠ r₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
      simp [hr0, hr1]
    rw [hrest, add_zero, ← sub_eq_add_neg]
    exact sub_ne_zero.2 hr₁.symm

end BinomialInversion

section LucasModP

theorem choose_pow_eq_digit {p : ℕ} [hp : Fact p.Prime] (m i : ℕ) :
    ((m.choose (p ^ i) : ℕ) : ZMod p) = ((m / p ^ i % p : ℕ) : ZMod p) := by
  have hL := Choose.choose_modEq_choose_mul_prod_range_choose (n := m) (k := p ^ i) (p := p) (i + 1)
  have hdiv : p ^ i / p ^ (i + 1) = 0 :=
    Nat.div_eq_of_lt (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self i))
  rw [hdiv, Nat.choose_zero_right] at hL
  have hprod : (∏ j ∈ Finset.range (i + 1), (m / p ^ j % p).choose (p ^ i / p ^ j % p)) =
      m / p ^ i % p := by
    rw [Finset.prod_range_succ]
    have hfirst : (∏ j ∈ Finset.range i, (m / p ^ j % p).choose (p ^ i / p ^ j % p)) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji : j < i := Finset.mem_range.1 hj
      have hdiv0 : p ^ i / p ^ j % p = 0 := by
        have hexp : p ^ i = (p * p ^ (i - j - 1)) * p ^ j := by
          conv_lhs => rw [show i = (1 + (i - j - 1)) + j by omega, pow_add, pow_add, pow_one]
        rw [hexp, Nat.mul_div_left _ (pow_pos hp.out.pos j), Nat.mul_mod_right]
      rw [hdiv0, Nat.choose_zero_right]
    have hself : p ^ i / p ^ i % p = 1 := by
      rw [Nat.div_self (pow_pos hp.out.pos i), Nat.mod_eq_of_lt hp.out.one_lt]
    rw [hfirst, one_mul, hself, Nat.choose_one_right]
  rw [hprod, Nat.cast_one, one_mul] at hL
  exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ _).2 hL

theorem mod_pow_eq_iff_digits {p : ℕ} (hp : p.Prime) :
    ∀ k m a : ℕ, m % p ^ k = a % p ^ k ↔ ∀ i < k, m / p ^ i % p = a / p ^ i % p
  | 0, m, a => by simp [Nat.mod_one]
  | k + 1, m, a => by
    have hm : m % p ^ (k + 1) = m % p ^ k + p ^ k * (m / p ^ k % p) := by
      have h1 : m % (p ^ k * p) = m % p ^ k + p ^ k * ((m / p ^ k) % p) := Nat.mod_mul
      simpa [pow_succ] using h1
    have ha : a % p ^ (k + 1) = a % p ^ k + p ^ k * (a / p ^ k % p) := by
      have h1 : a % (p ^ k * p) = a % p ^ k + p ^ k * ((a / p ^ k) % p) := Nat.mod_mul
      simpa [pow_succ] using h1
    have hmlt : m % p ^ k < p ^ k := Nat.mod_lt m (pow_pos hp.pos k)
    have halt : a % p ^ k < p ^ k := Nat.mod_lt a (pow_pos hp.pos k)
    constructor
    · intro heq i hi
      rw [hm, ha] at heq
      have hdiv_eq : m / p ^ k % p = a / p ^ k % p := by
        have hd1 := congrArg (· / p ^ k) heq
        rw [Nat.add_mul_div_left _ _ (pow_pos hp.pos k),
          Nat.add_mul_div_left _ _ (pow_pos hp.pos k),
          Nat.div_eq_of_lt hmlt, Nat.div_eq_of_lt halt, zero_add, zero_add] at hd1
        exact hd1
      have hmod_eq : m % p ^ k = a % p ^ k := by
        have hm1 := congrArg (· % p ^ k) heq
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hmlt, Nat.mod_eq_of_lt halt] at hm1
        exact hm1
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hik | rfl
      · exact (mod_pow_eq_iff_digits hp k m a).1 hmod_eq i hik
      · exact hdiv_eq
    · intro hdigits
      have hmod_eq : m % p ^ k = a % p ^ k :=
        (mod_pow_eq_iff_digits hp k m a).2 fun i hik ↦ hdigits i (Nat.lt_succ_of_lt hik)
      have htop : m / p ^ k % p = a / p ^ k % p := hdigits k (Nat.lt_succ_self k)
      rw [hm, ha, hmod_eq, htop]

theorem mod_pow_eq_iff_choose_pow {p k_p : ℕ} [hp : Fact p.Prime] (m a : ℕ) :
    m % p ^ k_p = a % p ^ k_p ↔
      ∀ i : Fin k_p, ((m.choose (p ^ i.1) : ℕ) : ZMod p) = ((a.choose (p ^ i.1) : ℕ) : ZMod p) := by
  rw [mod_pow_eq_iff_digits hp.out k_p m a]
  constructor
  · intro h i
    rw [choose_pow_eq_digit m i.1, choose_pow_eq_digit a i.1, h i.1 i.2]
  · intro h i hi
    have h1 := h ⟨i, hi⟩
    rw [choose_pow_eq_digit m i, choose_pow_eq_digit a i] at h1
    rw [ZMod.natCast_eq_natCast_iff] at h1
    exact Nat.ModEq.eq_of_lt_of_lt h1 (Nat.mod_lt _ hp.out.pos) (Nat.mod_lt _ hp.out.pos)

end LucasModP

section HypergraphBasis

/-- Hypergraph whose edges are all `j`-subsets of `Fin n` (when `j ≥ 1`) labeled by `1`. -/
@[expose] noncomputable def binomHypergraph (p n j : ℕ) : LabeledHypergraph p (Fin n) where
  lam e := if e.card = j ∧ e.Nonempty then 1 else 0
  lam_empty := by simp

theorem perm_smul_binomHypergraph (p n j : ℕ) (π : Equiv.Perm (Fin n)) :
    π • binomHypergraph p n j = binomHypergraph p n j := by
  classical
  ext e
  rw [LabeledHypergraph.perm_smul_lam]
  simp [binomHypergraph, Finset.card_map]

theorem binomHypergraph_eval {p n j : ℕ} (hj : 1 ≤ j) (x : Fin n → Bool) :
    (binomHypergraph p n j).eval x =
      (((Finset.univ.filter fun v : Fin n ↦ x v = true).card.choose j : ℕ) : ZMod p) := by
  classical
  let A := Finset.univ.filter fun v : Fin n ↦ x v = true
  have h1 : (binomHypergraph p n j).eval x = ∑ _e ∈ A.powersetCard j, (1 : ZMod p) := by
    rw [LabeledHypergraph.eval_eq_sum,
      ← Finset.sum_subset (Finset.subset_univ (A.powersetCard j))]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.mem_powersetCard] at he
      have hene : e.Nonempty := Finset.card_pos.1 (by omega)
      have hAx : ∀ v ∈ e, x v = true := fun v hv ↦ (Finset.mem_filter.1 (he.1 hv)).2
      rw [ite_eq_left hAx]
      simp [binomHypergraph, he.2, hene]
    · intro e _ hnot
      rw [Finset.mem_powersetCard] at hnot
      by_cases hAx : ∀ v ∈ e, x v = true
      · have heA : e ⊆ A := fun v hv ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hAx v hv⟩
        have hnej : e.card ≠ j := fun h ↦ hnot ⟨heA, h⟩
        rw [ite_eq_left hAx]
        simp [binomHypergraph, hnej]
      · exact ite_eq_right hAx
  rw [h1, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]

theorem binomHypergraph_isBounded {p n j d : ℕ} (hjd : j ≤ d) :
    (binomHypergraph p n j).IsBounded d := by
  classical
  intro e he
  simp only [binomHypergraph]
  rw [ite_eq_right]
  intro ⟨hcard, _⟩
  omega

/-- Hypergraph with weight `1` on each singleton `{v}` for `v ∈ T`. -/
@[expose] noncomputable def subsetSumHypergraph (p : ℕ) {n : ℕ} (T : Finset (Fin n)) :
    LabeledHypergraph p (Fin n) where
  lam e := if ∃ v ∈ T, e = {v} then 1 else 0
  lam_empty := by simp

theorem perm_smul_subsetSumHypergraph {p n : ℕ} (π : Equiv.Perm (Fin n))
    (T : Finset (Fin n)) :
    π • subsetSumHypergraph p T = subsetSumHypergraph p (T.map π.toEmbedding) := by
  classical
  ext e
  rw [LabeledHypergraph.perm_smul_lam]
  simp only [subsetSumHypergraph, Finset.mem_map, Equiv.toEmbedding_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨v, hvT, heq⟩
    refine ⟨π v, ⟨v, hvT, rfl⟩, ?_⟩
    ext w
    have hmem : π.symm w ∈ ({v} : Finset (Fin n)) ↔ π.symm w ∈ e.map π.symm.toEmbedding := by
      rw [heq]
    simpa [Equiv.symm_apply_eq] using hmem.symm
  · rintro ⟨w, ⟨v, hvT, rfl⟩, rfl⟩
    refine ⟨v, hvT, ?_⟩
    ext u
    simp

theorem subsetSumHypergraph_eval {p n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) :
    (subsetSumHypergraph p T).eval x =
      (((T ∩ Finset.univ.filter fun v : Fin n ↦ x v = true).card : ℕ) : ZMod p) := by
  classical
  let A := Finset.univ.filter fun v : Fin n ↦ x v = true
  have hsub : (subsetSumHypergraph p T).eval x =
      ∑ e ∈ T.image (fun v ↦ ({v} : Finset (Fin n))),
        if ∀ v ∈ e, x v = true then (1 : ZMod p) else 0 := by
    rw [LabeledHypergraph.eval_eq_sum,
      ← Finset.sum_subset (Finset.subset_univ (T.image fun v ↦ ({v} : Finset (Fin n))))]
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.mem_image] at he
      obtain ⟨v, hvT, rfl⟩ := he
      simp [subsetSumHypergraph, hvT]
    · intro e _ hnot
      rw [Finset.mem_image] at hnot
      have hlam0 : (subsetSumHypergraph p T).lam e = 0 := by
        simp only [subsetSumHypergraph]
        exact ite_eq_right fun ⟨v, hvT, heq⟩ ↦ hnot ⟨v, hvT, heq.symm⟩
      simp [hlam0]
  rw [hsub, Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
  have hflt : (∑ v ∈ T, if ∀ w ∈ ({v} : Finset (Fin n)), x w = true then (1 : ZMod p) else 0) =
      ∑ _v ∈ T ∩ A, (1 : ZMod p) := by
    have h1 : (∑ v ∈ T, if ∀ w ∈ ({v} : Finset (Fin n)), x w = true then (1 : ZMod p) else 0) =
        ∑ _v ∈ T.filter (fun v ↦ x v = true), (1 : ZMod p) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ by simp
    rw [h1]
    congr 1
    ext v
    simp [A]
  rw [hflt, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem subsetSumHypergraph_isBounded {p n d : ℕ} (hd : 1 ≤ d) (T : Finset (Fin n)) :
    (subsetSumHypergraph p T).IsBounded d := by
  classical
  intro e he
  simp only [subsetSumHypergraph]
  rw [ite_eq_right]
  rintro ⟨v, _, rfl⟩
  simp at he
  omega

theorem eval_sum_powersetCard {α : Type*} [AddCommMonoid α] {n t : ℕ}
    (A : Finset (Fin n)) (g : ℕ → α) :
    (∑ T ∈ Finset.univ.powersetCard t, g (T ∩ A).card) =
      ∑ s ∈ Finset.range (t + 1),
        (A.card.choose s * (n - A.card).choose (t - s)) • g s := by
  classical
  let B : Finset (Fin n) := Finset.univ \ A
  have hdisjAB : Disjoint A B := disjoint_sdiff_self_right
  have hBcard : B.card = n - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  let part : ℕ → Finset (Finset (Fin n)) := fun s ↦
    (A.powersetCard s ×ˢ B.powersetCard (t - s)).image fun pq ↦ pq.1 ∪ pq.2
  have hsplit : Finset.univ.powersetCard t = (Finset.range (t + 1)).biUnion part := by
    ext T
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, part, Finset.mem_image, Finset.mem_product]
    constructor
    · intro hT
      have hcard_inter : (T ∩ A).card ≤ t :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq hT
      have hcard_B : (T ∩ B).card = t - (T ∩ A).card := by
        have hcomp := Finset.card_inter_add_card_sdiff T A
        have hTB : T ∩ B = T \ A := by ext v; simp [B]
        rw [← hTB, hT] at hcomp
        omega
      refine ⟨(T ∩ A).card, Nat.lt_succ_of_le hcard_inter, ⟨T ∩ A, T ∩ B⟩,
        ⟨⟨Finset.inter_subset_right, rfl⟩, ⟨Finset.inter_subset_right, hcard_B⟩⟩, ?_⟩
      ext v
      simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      by_cases hv : v ∈ A <;> simp [hv]
    · rintro ⟨s, hs, ⟨P, Q⟩, ⟨⟨hPA, hPc⟩, ⟨hQB, hQc⟩⟩, rfl⟩
      have hdisjPQ : Disjoint P Q := hdisjAB.mono hPA hQB
      rw [Finset.card_union_of_disjoint hdisjPQ, hPc, hQc]
      omega
  have hdisj_part : ∀ s₁ ∈ Finset.range (t + 1), ∀ s₂ ∈ Finset.range (t + 1), s₁ ≠ s₂ →
      Disjoint (part s₁) (part s₂) := by
    intro s₁ _ s₂ _ hne
    rw [Finset.disjoint_left]
    rintro T h1 h2
    simp only [part, Finset.mem_image, Finset.mem_product, Finset.mem_powersetCard] at h1 h2
    obtain ⟨⟨P₁, Q₁⟩, ⟨⟨hP₁A, hP₁c⟩, ⟨hQ₁B, _⟩⟩, rfl⟩ := h1
    obtain ⟨⟨P₂, Q₂⟩, ⟨⟨hP₂A, hP₂c⟩, ⟨hQ₂B, _⟩⟩, heq⟩ := h2
    dsimp only at heq
    have h1A : (P₁ ∪ Q₁) ∩ A = P₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hP₁A,
        Finset.disjoint_iff_inter_eq_empty.1 (hdisjAB.symm.mono_left hQ₁B), Finset.union_empty]
    have h2A : (P₂ ∪ Q₂) ∩ A = P₂ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hP₂A,
        Finset.disjoint_iff_inter_eq_empty.1 (hdisjAB.symm.mono_left hQ₂B), Finset.union_empty]
    have hPeq : P₁ = P₂ := by rw [← h1A, ← heq, h2A]
    exact hne (hP₁c.symm.trans ((congrArg Finset.card hPeq).trans hP₂c))
  rw [hsplit, Finset.sum_biUnion hdisj_part]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hinj : Set.InjOn (fun pq : Finset (Fin n) × Finset (Fin n) ↦ pq.1 ∪ pq.2)
      (A.powersetCard s ×ˢ B.powersetCard (t - s) :
        Finset (Finset (Fin n) × Finset (Fin n))) := by
    rintro ⟨P₁, Q₁⟩ h1 ⟨P₂, Q₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at h1 h2
    dsimp only at heq
    have h1A : (P₁ ∪ Q₁) ∩ A = P₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 h1.1.1,
        Finset.disjoint_iff_inter_eq_empty.1 (hdisjAB.symm.mono_left h1.2.1), Finset.union_empty]
    have h2A : (P₂ ∪ Q₂) ∩ A = P₂ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 h2.1.1,
        Finset.disjoint_iff_inter_eq_empty.1 (hdisjAB.symm.mono_left h2.2.1), Finset.union_empty]
    have h1B : (P₁ ∪ Q₁) ∩ B = Q₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 h1.2.1,
        Finset.disjoint_iff_inter_eq_empty.1 (hdisjAB.mono_left h1.1.1), Finset.empty_union]
    have h2B : (P₂ ∪ Q₂) ∩ B = Q₂ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 h2.2.1,
        Finset.disjoint_iff_inter_eq_empty.1 (hdisjAB.mono_left h2.1.1), Finset.empty_union]
    have hPeq : P₁ = P₂ := by rw [← h1A, heq, h2A]
    have hQeq : Q₁ = Q₂ := by rw [← h1B, heq, h2B]
    exact Prod.ext hPeq hQeq
  rw [Finset.sum_image hinj]
  have hconst : ∀ pq ∈ A.powersetCard s ×ˢ B.powersetCard (t - s),
      g ((pq.1 ∪ pq.2) ∩ A).card = g s := by
    rintro ⟨P, Q⟩ hpq
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hpq
    have hPA : (P ∪ Q) ∩ A = P := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hpq.1.1,
        Finset.disjoint_iff_inter_eq_empty.1 (hdisjAB.symm.mono_left hpq.2.1), Finset.union_empty]
    rw [hPA, hpq.1.2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_product,
    Finset.card_powersetCard, Finset.card_powersetCard, hBcard]

theorem fourier_modP_indicator {p q k_p : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (v₀ v : Fin k_p → ZMod p) (s : ZMod p) (φ : ZMod p → ZMod q)
    (hφ : ∑ r : ZMod p, φ r = 0) :
    (∑ c : Fin k_p → ZMod p, ∑ r : ZMod p,
        φ r * bVal ((∑ i : Fin k_p, c i * v i) + s) (r + ∑ i : Fin k_p, c i * v₀ i)) =
      if v = v₀ then ((p ^ k_p : ℕ) : ZMod q) * φ s else 0 := by
  by_cases hv : v = v₀
  · subst hv
    rw [ite_eq_left rfl]
    have hterm : ∀ c : Fin k_p → ZMod p, (∑ r : ZMod p,
        φ r * bVal ((∑ i : Fin k_p, c i * v i) + s) (r + ∑ i : Fin k_p, c i * v i)) = φ s := by
      intro c
      rw [Finset.sum_eq_single s]
      · simp [bVal_eq, add_comm]
      · intro r _ hr
        have hne : (∑ i : Fin k_p, c i * v i) + s ≠ r + ∑ i : Fin k_p, c i * v i := by
          intro heq
          apply hr
          linear_combination -heq
        simp [bVal_eq, hne]
      · intro h; exact absurd (Finset.mem_univ s) h
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, nsmul_eq_mul]
  · rw [ite_eq_right hv]
    have hex : ∃ i₀ : Fin k_p, v i₀ ≠ v₀ i₀ := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    let d₀ : ZMod p := v i₀ - v₀ i₀
    have hd₀ : d₀ ≠ 0 := sub_ne_zero.2 hi₀
    rw [Finset.sum_comm]
    have hcount : ∀ r₀ r₁ : ZMod p,
        (∑ c : Fin k_p → ZMod p,
          (bVal ((∑ i : Fin k_p, c i * v i) + s) (r₀ + ∑ i : Fin k_p, c i * v₀ i) : ZMod q)) =
        ∑ c : Fin k_p → ZMod p,
          (bVal ((∑ i : Fin k_p, c i * v i) + s) (r₁ + ∑ i : Fin k_p, c i * v₀ i) : ZMod q) := by
      intro r₀ r₁
      let shift : (Fin k_p → ZMod p) ≃ (Fin k_p → ZMod p) :=
        { toFun := fun c ↦ Function.update c i₀ (c i₀ + (r₁ - r₀) * d₀⁻¹)
          invFun := fun c ↦ Function.update c i₀ (c i₀ - (r₁ - r₀) * d₀⁻¹)
          left_inv := fun c ↦ by
            ext i
            by_cases hi : i = i₀
            · subst hi; simp
            · simp [hi]
          right_inv := fun c ↦ by
            ext i
            by_cases hi : i = i₀
            · subst hi; simp
            · simp [hi] }
      refine Fintype.sum_equiv shift _ _ fun c ↦ ?_
      have hdiff : ((∑ i : Fin k_p, shift c i * v i) + s) -
          (r₁ + ∑ i : Fin k_p, shift c i * v₀ i) =
          ((∑ i : Fin k_p, c i * v i) + s) - (r₀ + ∑ i : Fin k_p, c i * v₀ i) := by
        have hsum_d : (∑ i : Fin k_p, shift c i * (v i - v₀ i)) =
            (∑ i : Fin k_p, c i * (v i - v₀ i)) + (r₁ - r₀) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          have hshift_eq : shift c i₀ = c i₀ + (r₁ - r₀) * d₀⁻¹ := by simp [shift]
          have hrest : (∑ i ∈ Finset.univ.erase i₀, shift c i * (v i - v₀ i)) =
              ∑ i ∈ Finset.univ.erase i₀, c i * (v i - v₀ i) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hne := (Finset.mem_erase.1 hi).1
            simp [shift, hne]
          rw [hrest, hshift_eq]
          change (c i₀ + (r₁ - r₀) * d₀⁻¹) * d₀ + _ = c i₀ * d₀ + _ + (r₁ - r₀)
          rw [add_mul, mul_assoc, inv_mul_cancel₀ hd₀, mul_one]
          ring
        have hsum_v : (∑ i : Fin k_p, shift c i * v i) - ∑ i : Fin k_p, shift c i * v₀ i =
            ∑ i : Fin k_p, shift c i * (v i - v₀ i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hsum_v0 : (∑ i : Fin k_p, c i * v i) - ∑ i : Fin k_p, c i * v₀ i =
            ∑ i : Fin k_p, c i * (v i - v₀ i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        linear_combination hsum_v - hsum_v0 + hsum_d
      simp only [bVal_eq]
      have hiff : (∑ i : Fin k_p, c i * v i) + s = r₀ + ∑ i : Fin k_p, c i * v₀ i ↔
          (∑ i : Fin k_p, shift c i * v i) + s = r₁ + ∑ i : Fin k_p, shift c i * v₀ i := by
        rw [← sub_eq_zero, ← sub_eq_zero (a := (∑ i : Fin k_p, shift c i * v i) + s), hdiff]
      congr 1
      exact propext hiff
    simp_rw [← Finset.mul_sum]
    have hcst : ∀ r : ZMod p,
        (∑ c : Fin k_p → ZMod p,
          (bVal ((∑ i : Fin k_p, c i * v i) + s) (r + ∑ i : Fin k_p, c i * v₀ i) : ZMod q)) =
        ∑ c : Fin k_p → ZMod p,
          (bVal ((∑ i : Fin k_p, c i * v i) + s) (0 + ∑ i : Fin k_p, c i * v₀ i) : ZMod q) :=
      fun r ↦ hcount r 0
    simp_rw [hcst]
    rw [← Finset.sum_mul, hφ, zero_mul]

end HypergraphBasis

end Papers.lipics_stacs_2025_58

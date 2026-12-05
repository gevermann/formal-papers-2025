module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heorhii Zhylinskyi, "Random braids and
   random walks on finite groups", arXiv:2507.21999v1, https://arxiv.org/abs/2507.21999v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2507_21999.Defs
public import Papers.arxiv_2507_21999.RandomWalks
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.KnotTheory.Markov.Basic

import all TauCeti.KnotTheory.Markov.Basic

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Braid Closure Components of Random Walks on the Symmetric Group

This module formalizes Proposition 4.2 (Section 4) of H. M. Zhylinskyi, *Random braids and random
walks on finite groups* (`arXiv:2507.21999`), under standard Lean axioms:

* **Braid closure component count**: `symBraidClosure` and
  `componentCount_symBraidClosure_eq_orbitCount`, showing that the number of connected components of
  the closure of the Matsumoto lift `w̃ ∈ Br_n` of `w ∈ S_n` (`1 ≤ n`) equals the cycle count
  `c(w)` (`TauCeti.orbitCount w`).
* **Cycle-count generating function and moments**: `sum_pow_orbitCount_eq_ascPochhammer`
  (`∑_{w ∈ S_n} X^{c(w)} = ascPochhammer ℝ n`), `sum_orbitCount_eq_factorial_mul_harmonic`
  (`∑_{w ∈ S_n} c(w) = n! H_n`), `sum_neg_one_pow_length_mul_orbitCount`
  (`∑_{w ∈ S_n} (-1)^{ℓ(w)} c(w) = (-1)^n (n - 2)!` for `n ≥ 2`), and the exact even/odd-length
  averages `avg_orbitCount_even_length` and `avg_orbitCount_odd_length`.
* **Sharp repaired Proposition 4.2**: `prp_symmetric_closure_even` and `prp_symmetric_closure_odd`,
  proving that for every `n ≥ 2` and every doubly stochastic Cayley random walk on `S_n`, the
  limiting expected closure component counts are `H_n + (-1)^n / (n(n - 1))` at even steps and
  `H_n - (-1)^n / (n(n - 1))` at odd steps (matching the paper's proof).
* **Sign-discrepancy disproofs and `n = 3` witness**: `literal_prp_4_2_even_false`,
  `literal_prp_4_2_odd_false`, and `literal_prp_4_2_counterexample_n3`, refuting the swapped signs
  printed in the statement of Proposition 4.2.
-/

namespace Papers.arxiv_2507_21999

public section

open Filter MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped Topology

/-! ## Braid closure component count of Matsumoto-lifted permutations -/

section BraidClosureComponents

/-- The Markov braid closure data associated to the Matsumoto lift `w̃ ∈ Br_n` of a permutation
`w ∈ S_n` (`1 ≤ n`). -/
noncomputable def symBraidClosure {n : ℕ} (hn : 1 ≤ n) (w : Equiv.Perm (Fin n)) :
    TauCeti.MarkovBraid :=
  ⟨n - 1, cast (by rw [Nat.sub_add_cancel hn]) (braidLift (TauCeti.permCoxeterSystem n) w)⟩

/-- Defining equation for `symBraidClosure`. -/
lemma symBraidClosure_def {n : ℕ} (hn : 1 ≤ n) (w : Equiv.Perm (Fin n)) :
    symBraidClosure hn w =
      ⟨n - 1, cast (by rw [Nat.sub_add_cancel hn])
        (braidLift (TauCeti.permCoxeterSystem n) w)⟩ := by
  rfl

/-- For `n + 1` strands, `symBraidClosure` reduces directly to `⟨n, braidLift ... w⟩`. -/
@[simp]
theorem symBraidClosure_succ {n : ℕ} (hn : 1 ≤ n + 1) (w : Equiv.Perm (Fin (n + 1))) :
    symBraidClosure hn w = ⟨n, braidLift (TauCeti.permCoxeterSystem (n + 1)) w⟩ := by
  rfl

/-- The number of connected components of the braid closure `w̃̄` of the Matsumoto lift of
`w ∈ S_n` (`1 ≤ n`) equals the cycle count `c(w)` of `w`. -/
@[simp]
theorem componentCount_symBraidClosure_eq_orbitCount {n : ℕ} (hn : 1 ≤ n)
    (w : Equiv.Perm (Fin n)) :
    (symBraidClosure hn w).componentCount = TauCeti.orbitCount w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [symBraidClosure_succ]
  have hcomp :
      TauCeti.MarkovBraid.componentCount
        ⟨m, braidLift (TauCeti.permCoxeterSystem (m + 1)) w⟩ =
      TauCeti.orbitCount
        (TauCeti.BraidGroup.permHom (m + 1)
          (braidLift (TauCeti.permCoxeterSystem (m + 1)) w)) :=
    rfl
  rw [hcomp, TauCeti.BraidGroup.permHom_eq_toCoxeterGroup, toCoxeterGroup_braidLift]

/-- Unpacked `(n + 1)`-strand form of `componentCount_symBraidClosure_eq_orbitCount`. -/
theorem componentCount_braidLift_eq_orbitCount (n : ℕ) (w : Equiv.Perm (Fin (n + 1))) :
    TauCeti.MarkovBraid.componentCount
      ⟨n, braidLift (TauCeti.permCoxeterSystem (n + 1)) w⟩ = TauCeti.orbitCount w :=
  componentCount_symBraidClosure_eq_orbitCount (Nat.succ_pos n) w

end BraidClosureComponents

/-! ## Cycle-count generating function and signed cycle sums on `S_n` -/

section CycleGeneratingFunction

private lemma decomposeFin_symm_eq_swap_mul {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    Equiv.Perm.decomposeFin.symm (p, e) =
      Equiv.swap 0 p * Equiv.Perm.decomposeFin.symm (0, e) := by
  ext x
  refine Fin.cases ?_ (fun y => ?_) x
  · simp [Equiv.Perm.decomposeFin_symm_apply_zero]
  · simp [Equiv.Perm.decomposeFin_symm_apply_succ]

private lemma orbitCount_decomposeFin_symm_zero {n : ℕ} (e : Equiv.Perm (Fin n)) :
    TauCeti.orbitCount (Equiv.Perm.decomposeFin.symm (0, e)) = TauCeti.orbitCount e + 1 := by
  symm
  refine TauCeti.orbitCount_add_one_eq_of_semiconj (f := Fin.succ) (p := (0 : Fin (n + 1)))
    (Fin.succ_injective n) (fun x => Fin.succ_ne_zero x) ?_ ?_
  · intro y hy
    refine Fin.cases (fun h => absurd rfl h) (fun x _ => ⟨x, rfl⟩) y hy
  · intro x
    simp [Equiv.Perm.decomposeFin_symm_apply_succ]

private lemma orbitCount_decomposeFin_symm_succ {n : ℕ} (k : Fin n) (e : Equiv.Perm (Fin n)) :
    TauCeti.orbitCount (Equiv.Perm.decomposeFin.symm (k.succ, e)) = TauCeti.orbitCount e := by
  set τ₀ : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (0, e)
  have hτ₀_zero : τ₀ 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 e
  have hswap :
      TauCeti.orbitCount (τ₀ * Equiv.swap k.succ 0) + 1 = TauCeti.orbitCount τ₀ :=
    TauCeti.orbitCount_mul_swap_add_one hτ₀_zero (Fin.succ_ne_zero k)
  have hmul :
      TauCeti.orbitCount (Equiv.Perm.decomposeFin.symm (k.succ, e)) =
        TauCeti.orbitCount (τ₀ * Equiv.swap k.succ 0) := by
    rw [decomposeFin_symm_eq_swap_mul, TauCeti.orbitCount_mul_comm, Equiv.swap_comm]
  have h0 : TauCeti.orbitCount τ₀ = TauCeti.orbitCount e + 1 :=
    orbitCount_decomposeFin_symm_zero e
  omega

/-- The cycle-count generating polynomial on `S_n` equals the rising factorial
`ascPochhammer ℝ n = X (X + 1) ⋯ (X + n - 1)`. -/
theorem sum_pow_orbitCount_eq_ascPochhammer (n : ℕ) :
    ∑ w : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℝ) ^ (TauCeti.orbitCount w) =
      ascPochhammer ℝ n := by
  induction n with
  | zero =>
    rw [ascPochhammer_zero]
    have h1 : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext w
      simp [Subsingleton.elim w 1]
    rw [h1, Finset.sum_singleton, TauCeti.orbitCount_one]
    simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, ← ih]
    calc
      ∑ w : Equiv.Perm (Fin (n + 1)), (Polynomial.X : Polynomial ℝ) ^ (TauCeti.orbitCount w)
          = ∑ pe : Fin (n + 1) × Equiv.Perm (Fin n),
              (Polynomial.X : Polynomial ℝ) ^
                (TauCeti.orbitCount (Equiv.Perm.decomposeFin.symm pe)) := by
            refine Fintype.sum_equiv Equiv.Perm.decomposeFin _ _ fun w => ?_
            simp
      _ = ∑ e : Equiv.Perm (Fin n), ∑ p : Fin (n + 1),
            (Polynomial.X : Polynomial ℝ) ^
              (TauCeti.orbitCount (Equiv.Perm.decomposeFin.symm (p, e))) := by
            rw [Fintype.sum_prod_type_right]
      _ = ∑ e : Equiv.Perm (Fin n),
            (Polynomial.X : Polynomial ℝ) ^ (TauCeti.orbitCount e) *
              (Polynomial.X + (n : Polynomial ℝ)) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Fin.sum_univ_succ, orbitCount_decomposeFin_symm_zero]
            simp_rw [orbitCount_decomposeFin_symm_succ]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
            ring
      _ = (∑ e : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℝ) ^ (TauCeti.orbitCount e)) *
            (Polynomial.X + (n : Polynomial ℝ)) := by
            rw [Finset.sum_mul]

/-- The derivative of `ascPochhammer ℝ n` evaluated at `1` equals `n! * H_n`. -/
theorem eval_one_derivative_ascPochhammer (n : ℕ) :
    (Polynomial.derivative (ascPochhammer ℝ n)).eval 1 =
      (n.factorial : ℝ) * (harmonic n : ℝ) := by
  induction n with
  | zero =>
    simp [ascPochhammer_zero, harmonic_zero]
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_X, Polynomial.derivative_natCast, add_zero, mul_one]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_natCast, ih, ascPochhammer_eval_one]
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The total number of cycles summed over `S_n` is `n! * H_n`. -/
theorem sum_orbitCount_eq_factorial_mul_harmonic (n : ℕ) :
    ∑ w : Equiv.Perm (Fin n), (TauCeti.orbitCount w : ℝ) =
      (n.factorial : ℝ) * (harmonic n : ℝ) := by
  have h := congrArg (fun p : Polynomial ℝ => (Polynomial.derivative p).eval 1)
    (sum_pow_orbitCount_eq_ascPochhammer n)
  rw [eval_one_derivative_ascPochhammer, map_sum, ← Polynomial.coe_evalRingHom, map_sum] at h
  simp only [Polynomial.coe_evalRingHom] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [Polynomial.derivative_X_pow]

/-- For `n ≥ 2`, the derivative of `ascPochhammer ℝ n` evaluated at `-1` equals `-(n - 2)!`. -/
theorem eval_neg_one_derivative_ascPochhammer (n : ℕ) (hn : 2 ≤ n) :
    (Polynomial.derivative (ascPochhammer ℝ n)).eval (-1) = -((n - 2).factorial : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, ascPochhammer_succ_right, ascPochhammer_one,
      Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_natCast, add_zero, mul_one, one_mul]
    simp
  | succ k hk ih =>
    rw [ascPochhammer_succ_right, Polynomial.derivative_mul, Polynomial.derivative_add,
      Polynomial.derivative_X, Polynomial.derivative_natCast, add_zero, mul_one]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_natCast, ih]
    have hzero : (ascPochhammer ℝ k).eval (-1) = 0 := by
      simpa using ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) (n := k) (k := 1) (by omega)
    rw [hzero, add_zero]
    have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [hsub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hkcast : ((k - 2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]
      push_cast
      ring
    rw [hkcast]
    ring

/-- The permutation sign of `w ∈ S_n` equals `(-1)^{ℓ(w)}` for the Coxeter length `ℓ(w)` of
`TauCeti.permCoxeterSystem n`. -/
theorem sign_eq_neg_one_pow_length_permCoxeterSystem (n : ℕ) (w : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign w = (-1 : ℤˣ) ^ (TauCeti.permCoxeterSystem n).length w := by
  obtain ⟨ω, hred, rfl⟩ := (TauCeti.permCoxeterSystem n).exists_isReduced w
  rw [hred.eq]
  clear hred
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple, map_mul, ih,
      TauCeti.BraidGroup.transposition_eq_swap,
      Equiv.Perm.sign_swap (TauCeti.BraidGroup.strand_ne_strandSucc i), List.length_cons, pow_succ']

/-- Parity identity `(-1)^{ℓ(w)} = (-1)^{n - c(w)}` in `ℝ` for every `w ∈ S_n`. -/
theorem neg_one_pow_length_permCoxeterSystem (n : ℕ) (w : Equiv.Perm (Fin n)) :
    (-1 : ℝ) ^ (TauCeti.permCoxeterSystem n).length w =
      (-1 : ℝ) ^ (n - TauCeti.orbitCount w) := by
  have hsign :
      ((-1 : ℤˣ) ^ (TauCeti.permCoxeterSystem n).length w : ℤˣ) =
        (-1 : ℤˣ) ^ (n - TauCeti.orbitCount w) := by
    rw [← sign_eq_neg_one_pow_length_permCoxeterSystem,
      Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_fin]
  have hcast := congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) hsign
  simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one] using hcast

/-- Alternating cycle sum on `S_n` (`n ≥ 2`): `∑_{w ∈ S_n} (-1)^{ℓ(w)} c(w) = (-1)^n (n - 2)!`. -/
theorem sum_neg_one_pow_length_mul_orbitCount {n : ℕ} (hn : 2 ≤ n) :
    ∑ w : Equiv.Perm (Fin n),
        (-1 : ℝ) ^ (TauCeti.permCoxeterSystem n).length w * (TauCeti.orbitCount w : ℝ) =
      (-1 : ℝ) ^ n * ((n - 2).factorial : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hderiv := congrArg (fun p : Polynomial ℝ => (Polynomial.derivative p).eval (-1))
    (sum_pow_orbitCount_eq_ascPochhammer n)
  rw [eval_neg_one_derivative_ascPochhammer n hn, map_sum, ← Polynomial.coe_evalRingHom,
    map_sum] at hderiv
  simp only [Polynomial.coe_evalRingHom] at hderiv
  have hsum :
      ∑ w : Equiv.Perm (Fin n),
          (-1 : ℝ) ^ (TauCeti.permCoxeterSystem n).length w * (TauCeti.orbitCount w : ℝ) =
        (-1 : ℝ) ^ (n + 1) *
          ∑ w : Equiv.Perm (Fin n),
            (Polynomial.derivative
              ((Polynomial.X : Polynomial ℝ) ^ (TauCeti.orbitCount w))).eval (-1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [neg_one_pow_length_permCoxeterSystem, Polynomial.derivative_X_pow]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hc_pos : 1 ≤ TauCeti.orbitCount w := Equiv.Perm.orbitCount_pos w
    have hc_le : TauCeti.orbitCount w ≤ n := by
      simpa using Equiv.Perm.orbitCount_le_card w
    have hpow :
        (-1 : ℝ) ^ (n - TauCeti.orbitCount w) =
          (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (TauCeti.orbitCount w - 1) := by
      rw [← pow_add]
      have hdiff : n + 1 + (TauCeti.orbitCount w - 1) =
          (n - TauCeti.orbitCount w) + 2 * TauCeti.orbitCount w := by omega
      rw [hdiff, pow_add, pow_mul]
      norm_num
    rw [hpow]
    ring
  rw [hsum, hderiv, pow_succ]
  ring

private lemma sum_filter_even_add_odd_orbitCount (n : ℕ) :
    (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
        Even ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)),
        (TauCeti.orbitCount w : ℝ)) +
      (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
        Odd ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)),
        (TauCeti.orbitCount w : ℝ)) =
      ∑ w : Equiv.Perm (Fin n), (TauCeti.orbitCount w : ℝ) := by
  have hodd :
      Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
          Odd ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)) =
        Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
          ¬ Even ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)) := by
    ext w
    simp [Nat.not_even_iff_odd]
  rw [hodd]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ _ _

private lemma sum_filter_even_sub_odd_orbitCount (n : ℕ) :
    (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
        Even ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)),
        (TauCeti.orbitCount w : ℝ)) -
      (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
        Odd ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)),
        (TauCeti.orbitCount w : ℝ)) =
      ∑ w : Equiv.Perm (Fin n),
        (-1 : ℝ) ^ (TauCeti.permCoxeterSystem n).length w * (TauCeti.orbitCount w : ℝ) := by
  have hodd :
      Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
          Odd ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)) =
        Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
          ¬ Even ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)) := by
    ext w
    simp [Nat.not_even_iff_odd]
  rw [hodd, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [wordLength_coxeterPresentation]
  by_cases h : Even ((TauCeti.permCoxeterSystem n).length w)
  · simp [h, Even.neg_one_pow h]
  · simp [h, Odd.neg_one_pow (Nat.not_even_iff_odd.mp h)]

private lemma factorial_eq_mul_pred_mul_sub_two_factorial {n : ℕ} (hn : 2 ≤ n) :
    (n.factorial : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

/-- Exact average cycle count over even-length permutations in `S_n` (`n ≥ 2`). -/
theorem avg_orbitCount_even_length {n : ℕ} (hn : 2 ≤ n) :
    (2 / (n.factorial : ℝ)) *
        ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
          Even ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)),
          (TauCeti.orbitCount w : ℝ) =
      (harmonic n : ℝ) + (-1 : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hadd := sum_filter_even_add_odd_orbitCount n
  have hsub := sum_filter_even_sub_odd_orbitCount n
  rw [sum_orbitCount_eq_factorial_mul_harmonic] at hadd
  rw [sum_neg_one_pow_length_mul_orbitCount hn] at hsub
  have h2ev :
      2 * (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
          Even ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)),
          (TauCeti.orbitCount w : ℝ)) =
        (n.factorial : ℝ) * (harmonic n : ℝ) + (-1 : ℝ) ^ n * ((n - 2).factorial : ℝ) := by
    linarith
  have hfac := factorial_eq_mul_pred_mul_sub_two_factorial hn
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsub_ne : ((n - 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  calc
    (2 / (n.factorial : ℝ)) *
        ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
          Even ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)),
          (TauCeti.orbitCount w : ℝ)
        = (2 * ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
            Even ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)),
            (TauCeti.orbitCount w : ℝ)) / (n.factorial : ℝ) := by ring
    _ = ((n.factorial : ℝ) * (harmonic n : ℝ) + (-1 : ℝ) ^ n * ((n - 2).factorial : ℝ)) /
          (n.factorial : ℝ) := by rw [h2ev]
    _ = (harmonic n : ℝ) + (-1 : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)) := by
          rw [add_div, mul_div_cancel_left₀ _ hfac_ne, hfac]
          field_simp

/-- Exact average cycle count over odd-length permutations in `S_n` (`n ≥ 2`). -/
theorem avg_orbitCount_odd_length {n : ℕ} (hn : 2 ≤ n) :
    (2 / (n.factorial : ℝ)) *
        ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
          Odd ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)),
          (TauCeti.orbitCount w : ℝ) =
      (harmonic n : ℝ) - (-1 : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hadd := sum_filter_even_add_odd_orbitCount n
  have hsub := sum_filter_even_sub_odd_orbitCount n
  rw [sum_orbitCount_eq_factorial_mul_harmonic] at hadd
  rw [sum_neg_one_pow_length_mul_orbitCount hn] at hsub
  have h2odd :
      2 * (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
          Odd ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)),
          (TauCeti.orbitCount w : ℝ)) =
        (n.factorial : ℝ) * (harmonic n : ℝ) - (-1 : ℝ) ^ n * ((n - 2).factorial : ℝ) := by
    linarith
  have hfac := factorial_eq_mul_pred_mul_sub_two_factorial hn
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsub_ne : ((n - 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  calc
    (2 / (n.factorial : ℝ)) *
        ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
          Odd ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)),
          (TauCeti.orbitCount w : ℝ)
        = (2 * ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) =>
            Odd ((coxeterPresentation (TauCeti.permCoxeterSystem n)).wordLength w)),
            (TauCeti.orbitCount w : ℝ)) / (n.factorial : ℝ) := by ring
    _ = ((n.factorial : ℝ) * (harmonic n : ℝ) - (-1 : ℝ) ^ n * ((n - 2).factorial : ℝ)) /
          (n.factorial : ℝ) := by rw [h2odd]
    _ = (harmonic n : ℝ) - (-1 : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)) := by
          rw [sub_div, mul_div_cancel_left₀ _ hfac_ne, hfac]
          field_simp

end CycleGeneratingFunction

/-! ## Sharp repaired Proposition 4.2 -/

section Proposition42

/-- **Proposition 4.2 (sharp repaired statement, even steps)**: For every `n ≥ 2` and every doubly
stochastic Cayley random walk `RW(S_n, P)` on the symmetric group, the expected number of connected
components of the closed lifted braid `X̃_{2N}` converges to `H_n + (-1)^n / (n(n - 1))`. -/
theorem prp_symmetric_closure_even {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    {P : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ}
    (hP : (coxeterPresentation (TauCeti.permCoxeterSystem n)).IsCayleyWalkMatrix P) :
    Tendsto
      (fun N =>
        ∫ ω, ((symBraidClosure (Nat.le_of_succ_le hn) (ω (2 * N))).componentCount : ℝ)
          ∂(GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)))
      atTop (𝓝 ((harmonic n : ℝ) + (-1 : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)))) := by
  have hlim := cor_main_even_relators_even hP
    (allEvenRelators_coxeterMatrix (CoxeterMatrix.A (n - 1)))
    (fun w : Equiv.Perm (Fin n) => (TauCeti.orbitCount w : ℝ))
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n.factorial : ℝ) := by
    simp [Fintype.card_perm]
  rw [hcard, avg_orbitCount_even_length hn] at hlim
  simpa only [componentCount_symBraidClosure_eq_orbitCount] using hlim

/-- **Proposition 4.2 (sharp repaired statement, odd steps)**: For every `n ≥ 2` and every doubly
stochastic Cayley random walk `RW(S_n, P)` on the symmetric group, the expected number of connected
components of the closed lifted braid `X̃_{2N+1}` converges to `H_n - (-1)^n / (n(n - 1))`. -/
theorem prp_symmetric_closure_odd {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    {P : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ}
    (hP : (coxeterPresentation (TauCeti.permCoxeterSystem n)).IsCayleyWalkMatrix P) :
    Tendsto
      (fun N =>
        ∫ ω, ((symBraidClosure (Nat.le_of_succ_le hn) (ω (2 * N + 1))).componentCount : ℝ)
          ∂(GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)))
      atTop (𝓝 ((harmonic n : ℝ) - (-1 : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)))) := by
  have hlim := cor_main_even_relators_odd hP
    (allEvenRelators_coxeterMatrix (CoxeterMatrix.A (n - 1)))
    (fun w : Equiv.Perm (Fin n) => (TauCeti.orbitCount w : ℝ))
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n.factorial : ℝ) := by
    simp [Fintype.card_perm]
  rw [hcard, avg_orbitCount_odd_length hn] at hlim
  simpa only [componentCount_symBraidClosure_eq_orbitCount] using hlim

end Proposition42

/-! ## Disproof of the literal swapped-sign statement in Proposition 4.2 -/

section LiteralProposition42Disproof

private lemma harmonic_plus_ne_sub {n : ℕ} (hn : 2 ≤ n) :
    (harmonic n : ℝ) + (-1 : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)) ≠
      (harmonic n : ℝ) - (-1 : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)) := by
  intro heq
  have hzero : (-1 : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)) = 0 := by linarith
  have hnum : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hden : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    exact mul_ne_zero hn_ne hn1_ne
  exact (div_ne_zero hnum hden) hzero

/-- **Disproof of literal Proposition 4.2 (even steps)**: For every `n ≥ 2` and every doubly
stochastic Cayley random walk on `S_n`, the expected component count at even steps does NOT
converge to the printed value `H_n - (-1)^n / (n(n - 1))`. -/
theorem literal_prp_4_2_even_false {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    {P : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ}
    (hP : (coxeterPresentation (TauCeti.permCoxeterSystem n)).IsCayleyWalkMatrix P) :
    ¬ Tendsto
        (fun N =>
          ∫ ω, ((symBraidClosure (Nat.le_of_succ_le hn) (ω (2 * N))).componentCount : ℝ)
            ∂(GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)))
        atTop (𝓝 ((harmonic n : ℝ) - (-1 : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)))) := by
  intro hlit
  exact harmonic_plus_ne_sub hn (tendsto_nhds_unique (prp_symmetric_closure_even hn hP) hlit)

/-- **Disproof of literal Proposition 4.2 (odd steps)**: For every `n ≥ 2` and every doubly
stochastic Cayley random walk on `S_n`, the expected component count at odd steps does NOT
converge to the printed value `H_n + (-1)^n / (n(n - 1))`. -/
theorem literal_prp_4_2_odd_false {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    {P : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ}
    (hP : (coxeterPresentation (TauCeti.permCoxeterSystem n)).IsCayleyWalkMatrix P) :
    ¬ Tendsto
        (fun N =>
          ∫ ω, ((symBraidClosure (Nat.le_of_succ_le hn) (ω (2 * N + 1))).componentCount : ℝ)
            ∂(GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)))
        atTop (𝓝 ((harmonic n : ℝ) + (-1 : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)))) := by
  intro hlit
  exact (harmonic_plus_ne_sub hn).symm
    (tendsto_nhds_unique (prp_symmetric_closure_odd hn hP) hlit)

/-- Concrete `n = 3` non-vacuity and counterexample witness on `S_3` with the discrete measurable
space and simple random walk transition matrix: the true even-step limit is `5 / 3` (whereas the
literal statement gives `2`), and the true odd-step limit is `2` (whereas the literal statement
gives `5 / 3`). -/
theorem literal_prp_4_2_counterexample_n3 :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    ∃ (P : Matrix (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) ℝ)
      (hP : (coxeterPresentation (TauCeti.permCoxeterSystem 3)).IsCayleyWalkMatrix P),
      Tendsto
        (fun N =>
          ∫ ω, ((symBraidClosure (by decide : 1 ≤ 3) (ω (2 * N))).componentCount : ℝ)
            ∂(GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)))
        atTop (𝓝 (5 / 3 : ℝ)) ∧
      Tendsto
        (fun N =>
          ∫ ω, ((symBraidClosure (by decide : 1 ≤ 3) (ω (2 * N + 1))).componentCount : ℝ)
            ∂(GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)))
        atTop (𝓝 (2 : ℝ)) ∧
      ((harmonic 3 : ℝ) - (-1 : ℝ) ^ (3 : ℕ) / ((3 : ℝ) * ((3 : ℝ) - 1)) = 2) ∧
      ((harmonic 3 : ℝ) + (-1 : ℝ) ^ (3 : ℕ) / ((3 : ℝ) * ((3 : ℝ) - 1)) = 5 / 3) ∧
      ¬ Tendsto
          (fun N =>
            ∫ ω, ((symBraidClosure (by decide : 1 ≤ 3) (ω (2 * N))).componentCount : ℝ)
              ∂(GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)))
          atTop
          (𝓝 ((harmonic 3 : ℝ) - (-1 : ℝ) ^ (3 : ℕ) / ((3 : ℝ) * ((3 : ℝ) - 1)))) ∧
      ¬ Tendsto
          (fun N =>
            ∫ ω, ((symBraidClosure (by decide : 1 ≤ 3) (ω (2 * N + 1))).componentCount : ℝ)
              ∂(GroupPresentation.rwMeasure (isCayleyWalkMatrix_mem_doublyStochastic hP)))
          atTop
          (𝓝 ((harmonic 3 : ℝ) + (-1 : ℝ) ^ (3 : ℕ) / ((3 : ℝ) * ((3 : ℝ) - 1)))) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  have : Nonempty (Fin (3 - 1)) := ⟨⟨0, by decide⟩⟩
  let P := (coxeterPresentation (TauCeti.permCoxeterSystem 3)).simpleRandomWalkMatrix
  have hP : (coxeterPresentation (TauCeti.permCoxeterSystem 3)).IsCayleyWalkMatrix P :=
    (coxeterPresentation (TauCeti.permCoxeterSystem 3)).simpleRandomWalkMatrix_isCayleyWalkMatrix
  have hH3 : (harmonic 3 : ℝ) = 11 / 6 := by
    have hq : harmonic 3 = 11 / 6 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, harmonic_succ,
        show (2 : ℕ) = 1 + 1 from rfl, harmonic_succ,
        show (1 : ℕ) = 0 + 1 from rfl, harmonic_succ, harmonic_zero]
      norm_num
    rw [hq]
    norm_num
  have hplus : (harmonic 3 : ℝ) + (-1 : ℝ) ^ (3 : ℕ) / ((3 : ℝ) * ((3 : ℝ) - 1)) = 5 / 3 := by
    rw [hH3]
    norm_num
  have hminus : (harmonic 3 : ℝ) - (-1 : ℝ) ^ (3 : ℕ) / ((3 : ℝ) * ((3 : ℝ) - 1)) = 2 := by
    rw [hH3]
    norm_num
  have h23 : (2 : ℕ) ≤ 3 := by decide
  have hev := prp_symmetric_closure_even h23 hP
  have hodd := prp_symmetric_closure_odd h23 hP
  have hcast3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [hcast3, hplus] at hev
  rw [hcast3, hminus] at hodd
  have hnev := literal_prp_4_2_even_false h23 hP
  have hnodd := literal_prp_4_2_odd_false h23 hP
  rw [hcast3] at hnev hnodd
  exact ⟨P, hP, hev, hodd, hminus, hplus, hnev, hnodd⟩

end LiteralProposition42Disproof

end

end Papers.arxiv_2507_21999

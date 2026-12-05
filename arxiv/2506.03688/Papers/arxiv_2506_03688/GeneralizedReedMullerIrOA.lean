module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Bajalan, Peter Boyvalenkov, "On
   irredundant orthogonal arrays", arXiv:2506.03688 (v1), https://arxiv.org/abs/2506.03688.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2506_03688.LinearDuality

import Mathlib.FieldTheory.Finite.Basic

/-!
# Irredundant Orthogonal Arrays from Generalized Reed–Muller Codes

This module formalizes Section 3.4 (Lemma 5, `\label{073}`, and Theorem 6, `\label{thm-grm}`) of
Maryam Bajalan and Peter Boyvalenkov, *On irredundant orthogonal arrays* (`arXiv:2506.03688v1`),
on `TauCeti.reedMullerCode`.

## Main declarations

* `Papers.«arxiv-2506.03688».intChoose`,
  `Papers.«arxiv-2506.03688».finrank_reedMullerCode_eq_alternating_sum`,
  `Papers.«arxiv-2506.03688».euclideanDual_reedMullerCode_eq`,
  `Papers.«arxiv-2506.03688».hammingMinDist_reedMullerCode`: generalized Reed–Muller dimension
  alternating sum, Euclidean duality, and minimum Hamming distance `(q - b) * q ^ (m - a - 1)`
  (Lemma 5).
* `Papers.«arxiv-2506.03688».not_natCard_reedMullerCode_eq_pow_pow_counterexample`,
  `Papers.«arxiv-2506.03688».reedMullerCode_isIrredundantOA_of_eq_two_mul_add_one`,
  `Papers.«arxiv-2506.03688».euclideanDual_reedMullerCode_isIrredundantOA`,
  `Papers.«arxiv-2506.03688».reedMullerCode_isIrredundantOA`: irredundant orthogonal arrays from
  generalized Reed–Muller codes and their Euclidean duals (Theorem 6).

## Source correspondence

* `Irredundant_Orthogonal_Arrays.tex` (`arXiv:2506.03688v1`):
  * `\label{073}` (Lemma 5): `Papers.«arxiv-2506.03688».finrank_reedMullerCode_eq_alternating_sum`,
    `Papers.«arxiv-2506.03688».euclideanDual_reedMullerCode_eq`,
    `Papers.«arxiv-2506.03688».hammingMinDist_reedMullerCode`.
  * `\label{thm-grm}` (Theorem 6):
    `Papers.«arxiv-2506.03688».not_natCard_reedMullerCode_eq_pow_pow_counterexample`,
    `Papers.«arxiv-2506.03688».reedMullerCode_isIrredundantOA_of_eq_two_mul_add_one`,
    `Papers.«arxiv-2506.03688».euclideanDual_reedMullerCode_isIrredundantOA`,
    `Papers.«arxiv-2506.03688».reedMullerCode_isIrredundantOA`.

## Formalization notes

* Section 3.4, Theorem 6(1) (`\label{thm-grm}`, `arXiv:2506.03688v1`, line 297): writes
  `IrOA(q^{q^{m-1}}, q^m, q, d - 1)` for a self-dual GRM code (`m(q - 1) = 2r + 1`), whereas the
  dimension of a self-dual code of length `q ^ m` is `q ^ m / 2 = (q / 2) * q ^ (m - 1)` (which
  equals `q ^ (m - 1)` only when `q = 2`). Counterexample on `GF(4)` (`GaloisField 2 2`), `m = 1`,
  `r = 1` (`|R_4(1, 1)| = 16 ≠ 4 = 4 ^ (4 ^ (1 - 1))`) and repaired statement (`q ^ (q ^ m / 2)`).
-/

@[expose] public section

namespace Papers.arxiv_2506_03688

open Finset Function Module Set Submodule TauCeti

section GeneralizedReedMuller

/-- Integer-indexed binomial coefficient $\binom{n}{k}$, vanishing when $k < 0$ or $n < k$. -/
def intChoose (n k : ℤ) : ℤ :=
  if 0 ≤ k ∧ k ≤ n then (Nat.choose n.toNat k.toNat : ℤ) else 0

private lemma intChoose_pascal {n k : ℤ} (hn : 0 ≤ n) :
    intChoose (n + 1) k = intChoose n k + intChoose n (k - 1) := by
  unfold intChoose
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · have ha : (n + 1).toNat = n.toNat + 1 := by omega
    have hb : k.toNat = (k - 1).toNat + 1 := by omega
    rw [ha, hb, Nat.choose_succ_succ, Nat.cast_add, add_comm]
  · have ha : (n + 1).toNat = n.toNat + 1 := by omega
    have hb : k = 0 := by omega
    subst hb
    simp [ha]
  · have ha : (n + 1).toNat = n.toNat + 1 := by omega
    have hb : (n + 1 - 1).toNat = n.toNat := by omega
    have hk : k = n + 1 := by omega
    subst hk
    simp [ha]
  · omega
  · omega
  · omega
  · omega
  · simp

private lemma sum_intChoose_range (m q : ℕ) (s : ℤ) :
    (∑ d ∈ Finset.range q, intChoose (m + s - d) (s - d)) =
      intChoose (m + 1 + s) s - intChoose (m + 1 + (s - q)) (s - q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : intChoose (m + 1 + (s - q)) (s - q) -
        intChoose (m + s - q) (s - q) =
        intChoose (m + 1 + (s - (q + 1 : ℕ))) (s - (q + 1 : ℕ)) := by
      by_cases hsq : 0 ≤ s - q
      · have hp := intChoose_pascal (n := (m : ℤ) + s - q) (k := s - q) (by omega)
        have h1 :
            intChoose ((m : ℤ) + s - q + 1) (s - q) = intChoose (m + 1 + (s - q)) (s - q) := by
          congr 1; omega
        have h2 : intChoose ((m : ℤ) + s - q) (s - q - 1) =
            intChoose (m + 1 + (s - ((q + 1 : ℕ) : ℤ))) (s - ((q + 1 : ℕ) : ℤ)) := by
          congr 1 <;> push_cast <;> omega
        rw [h1, h2] at hp
        linarith
      · unfold intChoose
        split_ifs <;> push_cast at * <;> omega
    have hcast : (m : ℤ) + s - (q : ℕ) = m + s - q := rfl
    linarith

private lemma card_reducedExponents_filter_le_eq_alternating_sum
    {q : ℕ} (m : ℕ) (r : ℤ) :
    (#((reducedExponents q m).filter fun i ↦ (∑ j, i j : ℤ) ≤ r) : ℤ) =
      ∑ i ∈ Finset.Iic m, (-1 : ℤ) ^ i * (m.choose i : ℤ) *
        intChoose (m + r - i * q) (r - i * q) := by
  induction m generalizing r with
  | zero =>
    rw [show Finset.Iic 0 = {0} by ext x; simp, Finset.sum_singleton]
    simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul,
      Nat.cast_zero, zero_mul, sub_zero, zero_add, intChoose]
    by_cases hr : 0 ≤ r
    · simp only [hr, le_rfl, and_self, ↓reduceIte, Nat.choose_self]
      have hcard : #((reducedExponents q 0).filter fun i ↦ (∑ j, i j : ℤ) ≤ r) = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨Fin.elim0, ?_⟩
        ext i
        simp only [Finset.mem_filter, mem_reducedExponents_iff, Finset.univ_eq_empty,
          Finset.sum_empty, Finset.mem_singleton]
        exact ⟨fun _ ↦ funext fun j ↦ j.elim0, fun _ ↦ ⟨fun j ↦ j.elim0, hr⟩⟩
      rw [hcard]
    · simp only [hr, false_and, ↓reduceIte]
      have hcard : #((reducedExponents q 0).filter fun i ↦ (∑ j, i j : ℤ) ≤ r) = 0 := by
        rw [Finset.card_eq_zero]
        ext i
        simp only [Finset.mem_filter, mem_reducedExponents_iff, Finset.univ_eq_empty,
          Finset.sum_empty, Finset.notMem_empty, iff_false, not_and]
        intro _
        omega
      rw [hcard]
      simp
  | succ m ih =>
    let F_succ := (reducedExponents q (m + 1)).filter fun i ↦ (∑ j, i j : ℤ) ≤ r
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun i : Fin (m + 1) → ℕ ↦ i 0) (s := F_succ) (t := Finset.range q)
      (fun i hi ↦ Finset.mem_range.mpr
        ((mem_reducedExponents_iff.mp (Finset.mem_filter.mp hi).1) 0))
    have hfib : ∀ d ∈ Finset.range q,
        (F_succ.filter fun i ↦ i 0 = d).card =
          #((reducedExponents q m).filter fun i' ↦ (∑ j, i' j : ℤ) ≤ r - d) := by
      intro d hd
      have hd_lt : d < q := Finset.mem_range.mp hd
      refine Finset.card_bij (fun i _ ↦ Fin.tail i) (fun i hi ↦ ?_)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun i' hi' ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_filter, mem_reducedExponents_iff] at hi
        rcases hi with ⟨⟨hilt, hsum⟩, hi0⟩
        rw [Finset.mem_filter, mem_reducedExponents_iff]
        refine ⟨fun j ↦ hilt j.succ, ?_⟩
        have hsum_split : (∑ j : Fin (m + 1), (i j : ℤ)) =
            (i 0 : ℤ) + ∑ j : Fin m, (Fin.tail i j : ℤ) := by
          rw [Fin.sum_univ_succ]
          rfl
        omega
      · rw [Finset.mem_filter] at hi₁ hi₂
        ext j
        refine Fin.cases ?_ (fun k ↦ congrFun heq k) j
        exact hi₁.2.trans hi₂.2.symm
      · rw [Finset.mem_filter, mem_reducedExponents_iff] at hi'
        refine ⟨Fin.cons d i', ?_, by ext k; simp [Fin.tail]⟩
        rw [Finset.mem_filter, Finset.mem_filter, mem_reducedExponents_iff]
        refine ⟨⟨Fin.cases hd_lt hi'.1, ?_⟩, rfl⟩
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        have := hi'.2
        omega
    rw [hpart, Finset.sum_congr rfl hfib, Nat.cast_sum]
    simp_rw [ih]
    rw [Finset.sum_comm]
    have hinner : ∀ i ∈ Finset.Iic m,
        (∑ d ∈ Finset.range q, (-1 : ℤ) ^ i * (m.choose i : ℤ) *
            intChoose (m + (r - d) - i * q) ((r - d) - i * q)) =
          (-1 : ℤ) ^ i * (m.choose i : ℤ) * intChoose (m + 1 + r - i * q) (r - i * q) +
          (-1 : ℤ) ^ (i + 1) * (m.choose i : ℤ) *
            intChoose (m + 1 + r - (i + 1) * q) (r - (i + 1) * q) := by
      intro i _
      rw [← Finset.mul_sum]
      have harg : (∑ d ∈ Finset.range q,
            intChoose (m + (r - d) - i * q) ((r - d) - i * q)) =
          ∑ d ∈ Finset.range q, intChoose (m + (r - i * q) - d) ((r - i * q) - d) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        congr 1 <;> omega
      rw [harg, sum_intChoose_range]
      have heqA : (m : ℤ) + 1 + (r - i * q) = m + 1 + r - i * q := by omega
      rw [heqA, pow_succ]
      ring_nf
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    have hshift :
        (∑ i ∈ Finset.Iic m, (-1 : ℤ) ^ (i + 1) * (m.choose i : ℤ) *
            intChoose (m + 1 + r - (i + 1) * q) (r - (i + 1) * q)) =
          ∑ j ∈ Finset.Icc 1 (m + 1), (-1 : ℤ) ^ j * (m.choose (j - 1) : ℤ) *
            intChoose (m + 1 + r - j * q) (r - j * q) := by
      refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_)
        (fun a _ b _ hab ↦ by omega) (fun j hj ↦ ?_) (fun i _ ↦ by simp)
      · rw [Finset.mem_Iic] at hi
        rw [Finset.mem_Icc]
        omega
      · rw [Finset.mem_Icc] at hj
        refine ⟨j - 1, Finset.mem_Iic.mpr (by omega), by omega⟩
    rw [hshift, show Finset.Iic (m + 1) = insert 0 (Finset.Icc 1 (m + 1)) by
      ext x; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), show Finset.Iic m = insert 0 (Finset.Icc 1 m) by
      ext x; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul,
      sub_zero, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_add]
    have hmid : (∑ x ∈ Finset.Icc 1 m, (-1 : ℤ) ^ x * (m.choose x : ℤ) *
          intChoose (m + 1 + r - x * q) (r - x * q)) +
        ∑ x ∈ Finset.Icc 1 m, (-1 : ℤ) ^ x * (m.choose (x - 1) : ℤ) *
          intChoose (m + 1 + r - x * q) (r - x * q) =
        ∑ x ∈ Finset.Icc 1 m, (-1 : ℤ) ^ x * ((m + 1).choose x : ℤ) *
          intChoose (m + 1 + r - x * q) (r - x * q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
      have hch : (m + 1).choose x = m.choose x + m.choose (x - 1) := by
        conv_lhs => rw [show x = (x - 1) + 1 by omega]
        rw [Nat.choose_succ_succ, show (x - 1).succ = x by omega, add_comm]
      rw [hch, Nat.cast_add]
      ring
    linarith

/-- **Section 3.4, Lemma 5(1) (`\label{073}`)**: For every finite field `F` (`q = Fintype.card F`),
`m : ℕ`, and `r : ℤ`, the dimension of `reedMullerCode F r m` is given by the alternating sum
`∑ i ∈ Finset.Iic m, (-1 : ℤ) ^ i * (m.choose i : ℤ) * intChoose (m + r - i * q) (r - i * q)`. -/
theorem finrank_reedMullerCode_eq_alternating_sum
    (F : Type*) [Field F] [Fintype F] (r : ℤ) (m : ℕ) :
    (Module.finrank F (reedMullerCode F r m) : ℤ) =
      ∑ i ∈ Finset.Iic m, (-1 : ℤ) ^ i * (m.choose i : ℤ) *
        intChoose (m + r - i * Fintype.card F) (r - i * Fintype.card F) := by
  rw [finrank_reedMullerCode]
  exact card_reducedExponents_filter_le_eq_alternating_sum m r

/-- **Section 3.4, Lemma 5(2) (`\label{073}`)**: The Euclidean dual of `reedMullerCode F r m` is
`reedMullerCode F (m * (q - 1) - 1 - r) m`. -/
theorem euclideanDual_reedMullerCode_eq
    (F : Type*) [Field F] [Fintype F] (r : ℤ) (m : ℕ) :
    (reedMullerCode F r m).euclideanDual =
      reedMullerCode F ((m : ℤ) * ((Fintype.card F : ℤ) - 1) - 1 - r) m :=
  TauCeti.euclideanDual_reedMullerCode (F := F) r m

private lemma exists_nonzero_reedMullerCode_hammingNorm_eq
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m a b : ℕ} (hb : b < Fintype.card F - 1)
    (hr : a * (Fintype.card F - 1) + b < m * (Fintype.card F - 1)) :
    ∃ f ∈ reedMullerCode F ((a * (Fintype.card F - 1) + b : ℕ) : ℤ) m,
      f ≠ 0 ∧ hammingNorm f = (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have ha_lt : a < m := by
    by_contra hge
    have hmul : m * (Fintype.card F - 1) ≤ a * (Fintype.card F - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  let e : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
  let β : Fin b → F := fun j ↦ e ⟨j.1, by omega⟩
  have hβ_inj : Function.Injective β := fun j₁ j₂ h ↦ by
    have := e.injective h
    exact Fin.ext (Fin.mk.inj this)
  have totalDegree_prod_le : ∀ {κ : Type} (s : Finset κ) (g : κ → MvPolynomial (Fin m) F),
      (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, (g i).totalDegree := by
    intro κ s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
  have totalDegree_sub_le : ∀ (p q : MvPolynomial (Fin m) F),
      (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
    intro p q
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    have hneg : (-q).totalDegree = q.totalDegree := by
      change ((-q).support.sup fun s ↦ s.sum fun _ e ↦ e) =
        q.support.sup fun s ↦ s.sum fun _ e ↦ e
      congr 1
      ext s
      simp [MvPolynomial.mem_support_iff]
    rw [hneg]
  let p₁ : MvPolynomial (Fin m) F :=
    ∏ k ∈ (Finset.range a).attach,
      (1 - (MvPolynomial.X ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ :
        MvPolynomial (Fin m) F) ^ (Fintype.card F - 1))
  let p₂ : MvPolynomial (Fin m) F :=
    ∏ j : Fin b, ((MvPolynomial.X ⟨a, ha_lt⟩ : MvPolynomial (Fin m) F) - MvPolynomial.C (β j))
  let p : MvPolynomial (Fin m) F := p₁ * p₂
  have hp_deg : p.totalDegree ≤ a * (Fintype.card F - 1) + b := by
    have hdeg1 : p₁.totalDegree ≤ a * (Fintype.card F - 1) := by
      dsimp only [p₁]
      refine (totalDegree_prod_le _ _).trans ?_
      have hterm : ∀ k ∈ (Finset.range a).attach,
          (1 - (MvPolynomial.X ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ :
            MvPolynomial (Fin m) F) ^ (Fintype.card F - 1)).totalDegree ≤ Fintype.card F - 1 := by
        intro k _
        refine (totalDegree_sub_le _ _).trans ?_
        rw [MvPolynomial.totalDegree_one, zero_max]
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        simp
      exact (Finset.sum_le_sum hterm).trans (by simp)
    have hdeg2 : p₂.totalDegree ≤ b := by
      dsimp only [p₂]
      refine (totalDegree_prod_le _ _).trans ?_
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin b)),
          ((MvPolynomial.X ⟨a, ha_lt⟩ : MvPolynomial (Fin m) F) -
            MvPolynomial.C (β j)).totalDegree ≤ 1 := by
        intro j _
        refine (totalDegree_sub_le _ _).trans ?_
        simp
      exact (Finset.sum_le_sum hterm).trans (by simp)
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hdeg1 hdeg2)
  let f : (Fin m → F) → F := evalFuncLinearMap F m p
  have hf_mem : f ∈ reedMullerCode F ((a * (Fintype.card F - 1) + b : ℕ) : ℤ) m :=
    eval_mem_reedMullerCode_of_totalDegree_le F hp_deg
  have hsupp_iff : ∀ x : Fin m → F,
      f x ≠ 0 ↔
        (∀ (k : ℕ) (hk : k < a), x ⟨k, lt_trans hk ha_lt⟩ = 0) ∧
          (∀ j : Fin b, x ⟨a, ha_lt⟩ ≠ β j) := by
    intro x
    simp only [f, evalFuncLinearMap_apply, p, p₁, p₂, map_mul, map_prod, map_sub, map_one, map_pow,
      MvPolynomial.eval_X, MvPolynomial.eval_C, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
      Finset.mem_attach, Finset.mem_univ, forall_true_left, sub_ne_zero]
    refine and_congr ⟨fun hall k hk ↦ ?_, fun hall k ↦ ?_⟩ Iff.rfl
    · have hk_mem : k ∈ Finset.range a := Finset.mem_range.mpr hk
      have h1 := hall ⟨k, hk_mem⟩
      by_cases hxk : x ⟨k, lt_trans hk ha_lt⟩ = 0
      · exact hxk
      · have hpow1 : x ⟨k, lt_trans hk ha_lt⟩ ^ (Fintype.card F - 1) = 1 := by
          rw [← Fintype.card_units]
          exact congrArg Units.val (@pow_card_eq_one Fˣ _ _ (Units.mk0 _ hxk))
        rw [hpow1] at h1
        exact False.elim (h1 rfl)
    · have hk := Finset.mem_range.mp k.2
      simp [hall k.1 hk, zero_pow (show Fintype.card F - 1 ≠ 0 by omega)]
  let S_bad : Finset F := Finset.univ.image β
  have hS_bad_card : S_bad.card = b := by
    rw [Finset.card_image_of_injective _ hβ_inj, Finset.card_univ, Fintype.card_fin]
  let allowed (i : Fin m) : Finset F :=
    if i.1 < a then {0} else if i.1 = a then Finset.univ \ S_bad else Finset.univ
  have hfilter_eq : (Finset.univ.filter fun x : Fin m → F ↦ f x ≠ 0) =
      Fintype.piFinset allowed := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, hsupp_iff]
    constructor
    · rintro ⟨h1, h2⟩ i
      dsimp only [allowed]
      split_ifs with hlt heq
      · simp [h1 i.1 hlt]
      · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S_bad, Finset.mem_image,
          not_exists]
        intro j hval
        have hi_eq : i = ⟨a, ha_lt⟩ := Fin.ext heq
        rw [hi_eq] at hval
        exact h2 j hval.symm
      · exact Finset.mem_univ _
    · intro hall
      refine ⟨fun k hk ↦ ?_, fun j hval ↦ ?_⟩
      · have hi := hall ⟨k, lt_trans hk ha_lt⟩
        simp only [allowed, hk, ↓reduceIte, Finset.mem_singleton] at hi
        exact hi
      · have hi := hall ⟨a, ha_lt⟩
        simp only [allowed, lt_irrefl, ↓reduceIte, Finset.mem_sdiff, Finset.mem_univ, true_and,
          S_bad, Finset.mem_image] at hi
        exact hi ⟨j, hval.symm⟩
  have hnorm : hammingNorm f = (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) := by
    rw [hammingNorm, hfilter_eq, Fintype.card_piFinset]
    have hterm : ∀ i : Fin m, (allowed i).card =
        if i.1 < a then 1 else if i.1 = a then Fintype.card F - b else Fintype.card F := by
      intro i
      dsimp only [allowed]
      split_ifs with hlt heq
      · simp
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hS_bad_card]
      · exact Finset.card_univ
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_ite]
    have hcard_eq : (Finset.univ.filter fun i : Fin m ↦ ¬ i.1 < a ∧ i.1 = a).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨⟨a, ha_lt⟩, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    have hcard_gt : (Finset.univ.filter fun i : Fin m ↦ ¬ i.1 < a ∧ ¬ i.1 = a).card =
        m - a - 1 := by
      have hsub_eq : (Finset.univ.filter fun i : Fin m ↦ ¬ i.1 < a ∧ ¬ i.1 = a) =
          (Finset.Ico (a + 1) m).attach.map
            ⟨fun k ↦ ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩,
              fun x y h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_map,
          Finset.mem_attach]
        constructor
        · intro h
          refine ⟨⟨i.1, Finset.mem_Ico.mpr ⟨by omega, i.2⟩⟩, rfl⟩
        · rintro ⟨k, rfl⟩
          change a ≤ k.1 ∧ ¬ k.1 = a
          have hk := (Finset.mem_Ico.mp k.2).1
          exact ⟨by omega, by omega⟩
      rw [hsub_eq, Finset.card_map, Finset.card_attach, Nat.card_Ico]
      omega
    simp only [Finset.filter_filter, Finset.prod_const, hcard_eq, pow_one, hcard_gt]
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at hnorm
    have hpos : 0 < (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) :=
      Nat.mul_pos (by omega) (pow_pos (by omega) _)
    omega
  exact ⟨f, hf_mem, hf_ne, hnorm⟩

private lemma le_hammingNorm_reedMullerCode_induction
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∀ (m r a b : ℕ), r = a * (Fintype.card F - 1) + b → b < Fintype.card F - 1 →
      r < m * (Fintype.card F - 1) →
      ∀ f ∈ reedMullerCode F (r : ℤ) m, f ≠ 0 →
        (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) ≤ hammingNorm f := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  intro m
  induction m with
  | zero =>
    intro r a b _ _ hr
    simp at hr
  | succ m ih =>
    intro r a b hr_eq hb hr f hf hf0
    have ha_lt : a < m + 1 := by
      by_contra hge
      have hmul : (m + 1) * (Fintype.card F - 1) ≤ a * (Fintype.card F - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    let P : reducedMvPolySubmodule F (m + 1) := (reducedMvPolyEvalEquiv F (m + 1)).symm f
    have hP_eval : evalFuncLinearMap F (m + 1) P.1 = f := by
      ext x
      rw [evalFuncLinearMap_apply]
      exact eval_reducedMvPolyEvalEquiv_symm F (m + 1) f x
    have hP_ne : P.1 ≠ 0 := by
      intro h0
      apply hf0
      rw [← hP_eval, h0, map_zero]
    have hP_deg : P.1.totalDegree ≤ r := by
      have hf_span : f ∈ Submodule.span F
          ((fun i : Fin (m + 1) → ℕ ↦ monomialFun F i) ''
            reducedExponentsLE (Fintype.card F) (r : ℤ) (m + 1)) := by
        simpa [reedMullerCode_def] using hf
      have hex_poly : ∃ p ∈ reducedMvPolySubmodule F (m + 1),
          (p : MvPolynomial (Fin (m + 1)) F).totalDegree ≤ r ∧
            evalFuncLinearMap F (m + 1) p = f := by
        refine Submodule.span_induction ?_
          ⟨0, Submodule.zero_mem _, by simp, by simp⟩
          (fun _ _ _ _ ⟨p₁, hp₁, hd₁, he₁⟩ ⟨p₂, hp₂, hd₂, he₂⟩ ↦
            ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂,
              (MvPolynomial.totalDegree_add _ _).trans (max_le hd₁ hd₂),
              by rw [map_add, he₁, he₂]⟩)
          (fun c _ _ ⟨p₁, hp₁, hd₁, he₁⟩ ↦
            ⟨c • p₁, Submodule.smul_mem _ c hp₁,
              (MvPolynomial.totalDegree_smul_le _ _).trans hd₁,
              by rw [map_smul, he₁]⟩) hf_span
        rintro _ ⟨i, hi, rfl⟩
        rcases mem_reducedExponentsLE_iff.mp hi with ⟨hilt, hisum⟩
        let mon : MvPolynomial (Fin (m + 1)) F :=
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i) 1
        refine ⟨mon, ?_, ?_, ?_⟩
        · rw [mem_reducedMvPolySubmodule_iff]
          intro d hd
          have hd_eq : d = Finsupp.equivFunOnFinite.symm i :=
            Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
          subst hd_eq
          intro j
          simpa using hilt j
        · rw [show mon.totalDegree = (Finsupp.equivFunOnFinite.symm i).sum fun _ e ↦ e by
            simp [mon], Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          have hsum_eq : (∑ j : Fin (m + 1), (Finsupp.equivFunOnFinite.symm i) j) =
              ∑ j : Fin (m + 1), i j :=
            Finset.sum_congr rfl fun j _ ↦ by simp
          rw [hsum_eq]
          exact_mod_cast hisum
        · ext x
          simpa [mon, evalFuncLinearMap_apply] using
            congrFun (evalFuncLinearMap_monomial_one F (Finsupp.equivFunOnFinite.symm i)) x
      obtain ⟨p, hp_mem, hp_deg, hp_eval⟩ := hex_poly
      have hp_eq : (⟨p, hp_mem⟩ : reducedMvPolySubmodule F (m + 1)) = P :=
        (reducedMvPolyEvalEquiv F (m + 1)).injective (by
          ext x
          simp only [reducedMvPolyEvalEquiv_apply, ← evalFuncLinearMap_apply]
          exact (congrFun hp_eval x).trans (congrFun hP_eval x).symm)
      have hp_val : p = P.1 := congrArg Subtype.val hp_eq
      rw [← hp_val]
      exact hp_deg
    let Q : Polynomial (MvPolynomial (Fin m) F) := MvPolynomial.finSuccEquiv F m P.1
    have hQ_ne : Q ≠ 0 := by
      intro h0
      exact hP_ne ((MvPolynomial.finSuccEquiv F m).injective (by simpa [Q] using h0))
    let D : ℕ := Q.natDegree
    have hD_le_q : D ≤ Fintype.card F - 1 := by
      have hdeg0 := (mem_reducedMvPolySubmodule_iff_degreeOf_lt.mp P.2) 0
      have hnat : Q.natDegree = P.1.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv P.1
      omega
    have hD_le_r : D ≤ r := by
      have hcoeffD_ne : Q.coeff D ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hcoeffD_ne
      have hmem_sup : Finsupp.cons D s ∈ P.1.support := by
        rw [← MvPolynomial.mem_support_coeff_finSuccEquiv]
        exact hs
      have hle := MvPolynomial.le_totalDegree hmem_sup
      have hsum_cons : ((Finsupp.cons D s).sum fun _ e ↦ e) = D + s.sum fun x e ↦ e := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
          Fin.sum_univ_succ]
        simp
      have hle' : D + (s.sum fun x e ↦ e) ≤ r := hsum_cons ▸ hle.trans hP_deg
      omega
    have hcoeff_prop : ∀ d ≤ D,
        Q.coeff d ∈ reducedMvPolySubmodule F m ∧ (Q.coeff d).totalDegree + d ≤ r := by
      intro d hdD
      refine ⟨mem_reducedMvPolySubmodule_iff.mpr fun s hs j ↦ ?_, ?_⟩
      · have hmem_sup : Finsupp.cons d s ∈ P.1.support := by
          rw [← MvPolynomial.mem_support_coeff_finSuccEquiv]
          exact hs
        have hred := mem_reducedMvPolySubmodule_iff.mp P.2 (Finsupp.cons d s) hmem_sup j.succ
        simpa using hred
      · have hsup : (Q.coeff d).totalDegree ≤ r - d := by
          rw [MvPolynomial.totalDegree]
          refine Finset.sup_le fun s hs ↦ ?_
          have hmem_sup : Finsupp.cons d s ∈ P.1.support := by
            rw [← MvPolynomial.mem_support_coeff_finSuccEquiv]
            exact hs
          have hle := MvPolynomial.le_totalDegree hmem_sup
          have hsum_cons : ((Finsupp.cons d s).sum fun _ e ↦ e) = d + s.sum fun x e ↦ e := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
              Fin.sum_univ_succ]
            simp
          have hle' : d + (s.sum fun x e ↦ e) ≤ r := hsum_cons ▸ hle.trans hP_deg
          exact Nat.le_sub_of_add_le' hle'
        omega
    let gD : (Fin m → F) → F := evalFuncLinearMap F m (Q.coeff D)
    have hgD_mem : gD ∈ reedMullerCode F ((r - D : ℕ) : ℤ) m :=
      eval_mem_reedMullerCode_of_totalDegree_le F (by
        have hdegD : (Q.coeff D).totalDegree + D ≤ r := (hcoeff_prop D le_rfl).2
        omega)
    have hgD_ne : gD ≠ 0 := by
      intro h0
      have hinj := (reducedMvPolyEvalEquiv F m).injective
      have hzero :
          (⟨Q.coeff D, (hcoeff_prop D le_rfl).1⟩ : reducedMvPolySubmodule F m) = 0 := by
        refine hinj (funext fun y ↦ ?_)
        simp only [reducedMvPolyEvalEquiv_apply, map_zero, ZeroMemClass.coe_zero]
        rw [← evalFuncLinearMap_apply]
        exact congrFun h0 y
      exact Polynomial.leadingCoeff_ne_zero.mpr hQ_ne (congrArg Subtype.val hzero)
    have hcoeff_sum_poly : ∀ (s : Finset ℕ) (g : ℕ → Polynomial F) (k : ℕ),
        (∑ d ∈ s, g d).coeff k = ∑ d ∈ s, (g d).coeff k := by
      intro s g k
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    have heval_sum_poly : ∀ (s : Finset ℕ) (g : ℕ → Polynomial F) (x₀ : F),
        (∑ d ∈ s, g d).eval x₀ = ∑ d ∈ s, (g d).eval x₀ := by
      intro s g x₀
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hslice_count : ∀ y : Fin m → F, gD y ≠ 0 →
        Fintype.card F - D ≤ (Finset.univ.filter fun x₀ : F ↦ f (Fin.cons x₀ y) ≠ 0).card := by
      intro y hy
      let univPoly : Polynomial F :=
        ∑ d ∈ Finset.range (D + 1), Polynomial.monomial d (evalFuncLinearMap F m (Q.coeff d) y)
      have huniv_ne : univPoly ≠ 0 := by
        intro h0
        have hcD := congrArg (fun p : Polynomial F ↦ p.coeff D) h0
        dsimp only [univPoly] at hcD
        rw [hcoeff_sum_poly, Polynomial.coeff_zero] at hcD
        simp only [Polynomial.coeff_monomial, Finsupp.single_apply] at hcD
        rw [Finset.sum_eq_single D (fun d _ hd ↦ ite_eq_right hd)
          (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self D))))] at hcD
        simp only [↓reduceIte] at hcD
        exact hy hcD
      have huniv_deg : univPoly.natDegree ≤ D := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        refine Finset.sup_le fun d hd ↦ ?_
        exact (Polynomial.natDegree_monomial_le _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
      have heval_eq : ∀ x₀ : F, univPoly.eval x₀ = f (Fin.cons x₀ y) := by
        intro x₀
        rw [← hP_eval, evalFuncLinearMap_apply]
        have hfin := MvPolynomial.eval_eq_eval_mv_eval' y x₀ P.1
        rw [hfin, Polynomial.eval_map]
        have hhom :=
          (Polynomial.hom_eval₂ (MvPolynomial.finSuccEquiv F m P.1)
            (RingHom.id (MvPolynomial (Fin m) F)) (MvPolynomial.eval y) (MvPolynomial.C x₀)).symm
        simp only [MvPolynomial.eval_C, RingHom.comp_id] at hhom
        rw [hhom]
        dsimp only [univPoly, Q]
        rw [heval_sum_poly, Polynomial.eval₂_eq_sum_range]
        simp only [Polynomial.eval_monomial, evalFuncLinearMap_apply, RingHom.id_apply,
          map_sum, map_mul, map_pow, MvPolynomial.eval_C]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        ring
      have hroots_sub :
          (Finset.univ.filter fun x₀ : F ↦ f (Fin.cons x₀ y) = 0) ⊆ univPoly.roots.toFinset := by
        intro x₀ hx₀
        rw [Finset.mem_filter] at hx₀
        rw [Multiset.mem_toFinset, Polynomial.mem_roots huniv_ne, Polynomial.IsRoot, heval_eq,
          hx₀.2]
      have hzeros_le : (Finset.univ.filter fun x₀ : F ↦ f (Fin.cons x₀ y) = 0).card ≤ D :=
        (Finset.card_le_card hroots_sub).trans
          ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' univPoly).trans huniv_deg))
      have hcomp := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset F)) (fun x₀ : F ↦ f (Fin.cons x₀ y) = 0)
      rw [Finset.card_univ] at hcomp
      simp only [ne_eq] at hcomp ⊢
      omega
    have hnorm_ge : hammingNorm gD * (Fintype.card F - D) ≤ hammingNorm f := by
      let eCons : (Fin m → F) × F ≃ (Fin (m + 1) → F) :=
        { toFun := fun p ↦ Fin.cons p.2 p.1
          invFun := fun x ↦ (Fin.tail x, x 0)
          left_inv := fun p ↦ Prod.ext (by ext k; simp [Fin.tail]) (by simp)
          right_inv := fun x ↦ Fin.cons_self_tail x }
      have hnorm_sum : hammingNorm f =
          ∑ y : Fin m → F, (Finset.univ.filter fun x₀ : F ↦ f (Fin.cons x₀ y) ≠ 0).card := by
        simp only [hammingNorm, Finset.card_filter]
        rw [← Fintype.sum_equiv eCons (fun p ↦ if f (eCons p) ≠ 0 then 1 else 0)
          (fun x ↦ if f x ≠ 0 then 1 else 0) (fun _ ↦ rfl), Fintype.sum_prod_type]
        rfl
      rw [hnorm_sum]
      calc
        hammingNorm gD * (Fintype.card F - D) =
            ∑ _y ∈ Finset.univ.filter (fun y : Fin m → F ↦ gD y ≠ 0), (Fintype.card F - D) := by
          rw [hammingNorm, Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ Finset.univ.filter (fun y : Fin m → F ↦ gD y ≠ 0),
              (Finset.univ.filter fun x₀ : F ↦ f (Fin.cons x₀ y) ≠ 0).card :=
            Finset.sum_le_sum fun y hy ↦ hslice_count y (Finset.mem_filter.mp hy).2
        _ ≤ ∑ y : Fin m → F, (Finset.univ.filter fun x₀ : F ↦ f (Fin.cons x₀ y) ≠ 0).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
    by_cases hrD_ge : m * (Fintype.card F - 1) ≤ r - D
    · have ha_eq : a = m := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmul : (a + 1) * (Fintype.card F - 1) ≤ m * (Fintype.card F - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have hadd : (a + 1) * (Fintype.card F - 1) =
              a * (Fintype.card F - 1) + (Fintype.card F - 1) := by ring
          omega
        · have hmul : (m + 1) * (Fintype.card F - 1) ≤ a * (Fintype.card F - 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      subst ha_eq
      have hD_le_b : D ≤ b := by omega
      have hgD_pos : 1 ≤ hammingNorm gD := hammingNorm_pos_iff.mpr hgD_ne
      rw [Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, mul_one]
      calc
        Fintype.card F - b ≤ Fintype.card F - D := by omega
        _ = 1 * (Fintype.card F - D) := (one_mul _).symm
        _ ≤ hammingNorm gD * (Fintype.card F - D) := Nat.mul_le_mul_right _ hgD_pos
        _ ≤ hammingNorm f := hnorm_ge
    · push Not at hrD_ge
      let a' : ℕ := (r - D) / (Fintype.card F - 1)
      let b' : ℕ := (r - D) % (Fintype.card F - 1)
      have hdiv_eq : r - D = a' * (Fintype.card F - 1) + b' := by
        dsimp only [a', b']
        have hmod := Nat.div_add_mod (r - D) (Fintype.card F - 1)
        have hcomm :
            (Fintype.card F - 1) * ((r - D) / (Fintype.card F - 1)) =
              ((r - D) / (Fintype.card F - 1)) * (Fintype.card F - 1) := mul_comm _ _
        linarith
      have hb'_lt : b' < Fintype.card F - 1 := Nat.mod_lt _ (by omega)
      have hgD_lb : (Fintype.card F - b') * Fintype.card F ^ (m - a' - 1) ≤ hammingNorm gD :=
        ih (r - D) a' b' hdiv_eq hb'_lt hrD_ge gD hgD_mem hgD_ne
      have hsub_rD : (r - D) + D = r := Nat.sub_add_cancel hD_le_r
      have hcomb : (Fintype.card F - b) * Fintype.card F ^ (m + 1 - a - 1) ≤
          (Fintype.card F - D) * ((Fintype.card F - b') * Fintype.card F ^ (m - a' - 1)) := by
        by_cases hDb : D ≤ b
        · have ha_lt_m : a < m := by
            by_contra hge
            have hmul := Nat.mul_le_mul_right (Fintype.card F - 1) (show m ≤ a by omega)
            omega
          have ha'_eq : a' = a := by
            have h1 : a' * (Fintype.card F - 1) + b' + D = a * (Fintype.card F - 1) + b := by
              omega
            have hle1 : a' ≤ a := by
              by_contra hgt
              have hm : (a + 1) * (Fintype.card F - 1) ≤ a' * (Fintype.card F - 1) :=
                Nat.mul_le_mul_right _ (by omega)
              have ha1 : (a + 1) * (Fintype.card F - 1) =
                  a * (Fintype.card F - 1) + (Fintype.card F - 1) := by ring
              omega
            have hle2 : a ≤ a' := by
              by_contra hgt
              have hm : (a' + 1) * (Fintype.card F - 1) ≤ a * (Fintype.card F - 1) :=
                Nat.mul_le_mul_right _ (by omega)
              have ha1 : (a' + 1) * (Fintype.card F - 1) =
                  a' * (Fintype.card F - 1) + (Fintype.card F - 1) := by ring
              omega
            omega
          have hb'_eq : b' = b - D := by
            rw [ha'_eq] at hdiv_eq
            omega
          rw [ha'_eq, hb'_eq, show m + 1 - a - 1 = (m - a - 1) + 1 by omega, pow_succ']
          have hquad : Fintype.card F * (Fintype.card F - b) ≤
              (Fintype.card F - D) * (Fintype.card F - (b - D)) := by
            zify [show b ≤ Fintype.card F by omega, show D ≤ Fintype.card F by omega,
              show b - D ≤ Fintype.card F by omega, hDb]
            have hnonneg : (0 : ℤ) ≤ (D : ℤ) * ((b : ℤ) - (D : ℤ)) :=
              mul_nonneg (by omega) (by omega)
            nlinarith
          calc
            (Fintype.card F - b) * (Fintype.card F * Fintype.card F ^ (m - a - 1)) =
                (Fintype.card F * (Fintype.card F - b)) * Fintype.card F ^ (m - a - 1) := by ring
            _ ≤ ((Fintype.card F - D) * (Fintype.card F - (b - D))) *
                  Fintype.card F ^ (m - a - 1) := Nat.mul_le_mul_right _ hquad
            _ = (Fintype.card F - D) *
                  ((Fintype.card F - (b - D)) * Fintype.card F ^ (m - a - 1)) := by ring
        · push Not at hDb
          have ha_pos : 1 ≤ a := by
            by_contra h0
            have ha0 : a = 0 := by omega
            subst ha0
            simp at hr_eq
            omega
          have ha'_eq : a' = a - 1 := by
            have h1 : a' * (Fintype.card F - 1) + b' =
                (a - 1) * (Fintype.card F - 1) + (Fintype.card F - 1 + b - D) := by
              have ha_sub : a * (Fintype.card F - 1) =
                  (a - 1) * (Fintype.card F - 1) + (Fintype.card F - 1) := by
                conv_lhs => rw [show a = (a - 1) + 1 by omega]
                ring
              omega
            have hle1 : a' ≤ a - 1 := by
              by_contra hgt
              have hm : a * (Fintype.card F - 1) ≤ a' * (Fintype.card F - 1) :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            have hle2 : a - 1 ≤ a' := by
              by_contra hgt
              have hm : (a' + 1) * (Fintype.card F - 1) ≤ (a - 1) * (Fintype.card F - 1) :=
                Nat.mul_le_mul_right _ (by omega)
              have ha1 : (a' + 1) * (Fintype.card F - 1) =
                  a' * (Fintype.card F - 1) + (Fintype.card F - 1) := by ring
              omega
            omega
          have hb'_eq : b' = Fintype.card F - 1 + b - D := by
            rw [ha'_eq] at hdiv_eq
            have ha_sub : a * (Fintype.card F - 1) =
                (a - 1) * (Fintype.card F - 1) + (Fintype.card F - 1) := by
              conv_lhs => rw [show a = (a - 1) + 1 by omega]
              ring
            omega
          rw [ha'_eq, hb'_eq, show m + 1 - a - 1 = m - (a - 1) - 1 by omega]
          have hquad : Fintype.card F - b ≤
              (Fintype.card F - D) * (Fintype.card F - (Fintype.card F - 1 + b - D)) := by
            rw [show Fintype.card F - 1 + b - D = (Fintype.card F + b) - (D + 1) by omega]
            zify [show b ≤ Fintype.card F by omega, show D ≤ Fintype.card F by omega,
              show D + 1 ≤ Fintype.card F + b by omega,
              show (Fintype.card F + b) - (D + 1) ≤ Fintype.card F by omega]
            have hnonneg :
                (0 : ℤ) ≤ ((Fintype.card F : ℤ) - (D : ℤ) - 1) * ((D : ℤ) - (b : ℤ)) :=
              mul_nonneg (by omega) (by omega)
            have hid :
                ((Fintype.card F : ℤ) - (D : ℤ)) *
                  ((Fintype.card F : ℤ) - ((Fintype.card F : ℤ) + (b : ℤ) - ((D : ℤ) + 1))) -
                ((Fintype.card F : ℤ) - (b : ℤ)) =
                ((Fintype.card F : ℤ) - (D : ℤ) - 1) * ((D : ℤ) - (b : ℤ)) := by ring
            linarith
          exact (Nat.mul_le_mul_right _ hquad).trans_eq (by ring)
      calc
        (Fintype.card F - b) * Fintype.card F ^ (m + 1 - a - 1)
          ≤ (Fintype.card F - D) * ((Fintype.card F - b') * Fintype.card F ^ (m - a' - 1)) := hcomb
        _ = ((Fintype.card F - b') * Fintype.card F ^ (m - a' - 1)) * (Fintype.card F - D) :=
            mul_comm _ _
        _ ≤ hammingNorm gD * (Fintype.card F - D) := Nat.mul_le_mul_right _ hgD_lb
        _ ≤ hammingNorm f := hnorm_ge

/-- **Section 3.4, Lemma 5(3) (`\label{073}`)**: For any finite field `F` (`q = Fintype.card F`),
if `r = a * (q - 1) + b < m * (q - 1)` with `0 ≤ b < q - 1`, then the generalized Reed–Muller
code `reedMullerCode F (r : ℤ) m` has minimum Hamming distance `(q - b) * q ^ (m - a - 1)`. -/
theorem hammingMinDist_reedMullerCode
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m a b : ℕ} (hb : b < Fintype.card F - 1)
    (hr : a * (Fintype.card F - 1) + b < m * (Fintype.card F - 1)) :
    (reedMullerCode F ((a * (Fintype.card F - 1) + b : ℕ) : ℤ) m :
        Set ((Fin m → F) → F)).hammingMinDist =
      (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨f₀, hf₀_mem, hf₀_ne, hf₀_norm⟩ := exists_nonzero_reedMullerCode_hammingNorm_eq F hb hr
  have hne_bot :
      (reedMullerCode F ((a * (Fintype.card F - 1) + b : ℕ) : ℤ) m).toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hm : f₀ ∈ (⊥ : AddSubgroup ((Fin m → F) → F)) := hbot ▸ hf₀_mem
    exact hf₀_ne (AddSubgroup.mem_bot.mp hm)
  obtain ⟨x, hx_mem, hx_ne, hx_dist⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne_bot
  have hle1 :
      (reedMullerCode F ((a * (Fintype.card F - 1) + b : ℕ) : ℤ) m :
        Set ((Fin m → F) → F)).hammingMinDist ≤
      (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) := by
    rw [← hf₀_norm]
    exact Set.hammingMinDist_le_hammingNorm
      (reedMullerCode F ((a * (Fintype.card F - 1) + b : ℕ) : ℤ) m).zero_mem hf₀_mem hf₀_ne
  have hle2 : (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) ≤
      (reedMullerCode F ((a * (Fintype.card F - 1) + b : ℕ) : ℤ) m :
        Set ((Fin m → F) → F)).hammingMinDist := by
    have hx_dist' : (reedMullerCode F ((a * (Fintype.card F - 1) + b : ℕ) : ℤ) m :
        Set ((Fin m → F) → F)).hammingMinDist = hammingNorm x := hx_dist.symm
    rw [hx_dist']
    exact le_hammingNorm_reedMullerCode_induction F m (a * (Fintype.card F - 1) + b) a b rfl hb hr
      x hx_mem hx_ne
  omega

private lemma euclideanDual_hammingMinDist_reedMullerCode
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m a b : ℕ} (hb : b < Fintype.card F - 1)
    (hr : a * (Fintype.card F - 1) + b < m * (Fintype.card F - 1)) :
    ((reedMullerCode F ((a * (Fintype.card F - 1) + b : ℕ) : ℤ) m).euclideanDual :
      Set ((Fin m → F) → F)).hammingMinDist = (b + 2) * Fintype.card F ^ a := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have ha_lt : a < m := by
    by_contra hge
    have hm : m * (Fintype.card F - 1) ≤ a * (Fintype.card F - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  let a' : ℕ := m - a - 1
  let b' : ℕ := Fintype.card F - b - 2
  have hb'_lt : b' < Fintype.card F - 1 := by omega
  have hr'_eq : (m * (Fintype.card F - 1) : ℤ) - 1 - ((a * (Fintype.card F - 1) + b : ℕ) : ℤ) =
      ((a' * (Fintype.card F - 1) + b' : ℕ) : ℤ) := by
    dsimp only [a', b']
    have hmul : m * (Fintype.card F - 1) =
        (m - a - 1) * (Fintype.card F - 1) + a * (Fintype.card F - 1) + (Fintype.card F - 1) := by
      have hm_split : m = (m - a - 1) + a + 1 := by omega
      conv_lhs => rw [hm_split]
      ring
    zify [show 1 ≤ Fintype.card F by omega, show b + 2 ≤ Fintype.card F by omega,
      show a + 1 ≤ m by omega] at hmul ⊢
    omega
  have hr'_lt : a' * (Fintype.card F - 1) + b' < m * (Fintype.card F - 1) := by
    dsimp only [a', b']
    have hmul : (m - a - 1) * (Fintype.card F - 1) + (Fintype.card F - 1) ≤
        m * (Fintype.card F - 1) := by
      have h1 : (m - a - 1 + 1) * (Fintype.card F - 1) ≤ m * (Fintype.card F - 1) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    omega
  rw [euclideanDual_reedMullerCode, hr'_eq, hammingMinDist_reedMullerCode F hb'_lt hr'_lt]
  have hsub_b : Fintype.card F - b' = b + 2 := by omega
  have hsub_a : m - a' - 1 = a := by omega
  rw [hsub_b, hsub_a]

/-- **Theorem 6(1) (`\label{thm-grm}`, repaired)**: Let `r = a * (q - 1) + b` with
`0 ≤ b < q - 1`. If `m * (q - 1) = 2 * r + 1`, then `reedMullerCode F (r : ℤ) m` is Euclidean
self-dual of dimension `q ^ m / 2 = (q / 2) * q ^ (m - 1)` and forms an
`IrOA(q ^ (q ^ m / 2), q ^ m, q, d - 1)` where `d = (q - b) * q ^ (m - a - 1)` and
`2 * (d - 1) ≤ q ^ m`. -/
theorem reedMullerCode_isIrredundantOA_of_eq_two_mul_add_one
    (F : Type*) [Field F] [Fintype F]
    {m a b : ℕ} (hb : b < Fintype.card F - 1)
    (hm : m * (Fintype.card F - 1) = 2 * (a * (Fintype.card F - 1) + b) + 1) :
    let q := Fintype.card F
    let r := a * (q - 1) + b
    let d := (q - b) * q ^ (m - a - 1)
    let C := reedMullerCode F (r : ℤ) m
    C.IsSelfDual ∧
      Nat.card (C : Set ((Fin m → F) → F)) = q ^ (q ^ m / 2) ∧
      IsIrredundantOA (C : Set ((Fin m → F) → F)) (d - 1) (q ^ (q ^ m / 2 - (d - 1))) ∧
      2 * (d - 1) ≤ q ^ m := by
  classical
  intro q r d C
  dsimp only [q, r, d]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hsd : C.IsSelfDual := by
    rw [Submodule.isSelfDual_iff, euclideanDual_reedMullerCode]
    have hq1 : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 :=
      Nat.cast_sub (by omega)
    have hm_int : (m : ℤ) * ((Fintype.card F : ℤ) - 1) =
        2 * ((a : ℤ) * ((Fintype.card F : ℤ) - 1) + (b : ℤ)) + 1 := by
      have h0 : ((m * (Fintype.card F - 1) : ℕ) : ℤ) =
          ((2 * (a * (Fintype.card F - 1) + b) + 1 : ℕ) : ℤ) := congrArg Nat.cast hm
      simpa [hq1] using h0
    have hr_int : (r : ℤ) = (a : ℤ) * ((Fintype.card F : ℤ) - 1) + (b : ℤ) := by
      dsimp only [r, q]
      push_cast [hq1]
      ring
    rw [hr_int]
    refine congrArg (fun s : ℤ ↦ reedMullerCode F s m) ?_
    linarith
  have hr_lt : a * (Fintype.card F - 1) + b < m * (Fintype.card F - 1) := by omega
  have hd : (C : Set ((Fin m → F) → F)).hammingMinDist =
      (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) :=
    hammingMinDist_reedMullerCode F hb hr_lt
  have hcard_idx : Fintype.card (Fin m → F) = Fintype.card F ^ m := by
    simp [Fintype.card_fin]
  have h := isIrredundantOA_of_isSelfDual (C := C) hsd
  dsimp only at h
  rw [hd, hcard_idx] at h
  have hlen :
      2 * ((Fintype.card F - b) * Fintype.card F ^ (m - a - 1) - 1) ≤ Fintype.card F ^ m := by
    have h2 :
        2 * ((Fintype.card F - b) * Fintype.card F ^ (m - a - 1)) ≤ Fintype.card F ^ m + 2 := by
      have hsum := hammingMinDist_add_hammingMinDist_euclideanDual_le
        (C := C) (by
          intro hbot
          have h2k := hsd.two_mul_finrank_eq_card
          rw [hbot, finrank_bot, hcard_idx] at h2k
          have hpos : 0 < Fintype.card F ^ m := pow_pos (by omega) _
          omega)
        (by
          rw [hsd.euclideanDual_eq]
          intro hbot
          have h2k := hsd.two_mul_finrank_eq_card
          rw [hbot, finrank_bot, hcard_idx] at h2k
          have hpos : 0 < Fintype.card F ^ m := pow_pos (by omega) _
          omega)
      rw [hsd.euclideanDual_eq, hd, hcard_idx] at hsum
      omega
    omega
  exact ⟨hsd, h.1, h.2.1, hlen⟩

/-- **Counterexample to Section 3.4, Theorem 6(1) (`\label{thm-grm}`) cardinality exponent**:
Over `GF(4)` (`GaloisField 2 2`) with `m = 1` and `r = 1` (`a = 0, b = 1`), we have
`m * (q - 1) = 3 = 2 * r + 1`, so `reedMullerCode (GaloisField 2 2) 1 1` is Euclidean self-dual
of length `4` and dimension `2`. Its cardinality is `16 = 4 ^ 2 = 4 ^ (4 ^ 1 / 2)`, whereas
`4 ^ (4 ^ (1 - 1)) = 4 ^ 1 = 4`. -/
theorem not_natCard_reedMullerCode_eq_pow_pow_counterexample :
    let _ := Fintype.ofFinite (GaloisField 2 2)
    let q := Fintype.card (GaloisField 2 2)
    let C := reedMullerCode (GaloisField 2 2) 1 1
    q = 4 ∧
      1 * (q - 1) = 2 * (0 * (q - 1) + 1) + 1 ∧
      C.IsSelfDual ∧
      Nat.card (C : Set ((Fin 1 → GaloisField 2 2) → GaloisField 2 2)) = 16 ∧
      Nat.card (C : Set ((Fin 1 → GaloisField 2 2) → GaloisField 2 2)) ≠ q ^ (q ^ (1 - 1)) := by
  let _ := Fintype.ofFinite (GaloisField 2 2)
  intro _ q C
  have hq : q = 4 := by
    dsimp only [q]
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by omega)]
    norm_num
  have hres := reedMullerCode_isIrredundantOA_of_eq_two_mul_add_one (GaloisField 2 2)
    (m := 1) (a := 0) (b := 1) (by omega) (by omega)
  simp only [zero_mul, zero_add, Nat.cast_one] at hres
  dsimp only [C] at hres ⊢
  have h1 : Nat.card (reedMullerCode (GaloisField 2 2) 1 1 :
      Set ((Fin 1 → GaloisField 2 2) → GaloisField 2 2)) = 16 := by
    have h1' := hres.2.1
    rw [show Fintype.card (GaloisField 2 2) = 4 from hq] at h1'
    norm_num at h1'
    exact h1'
  refine ⟨hq, by omega, hres.1, h1, ?_⟩
  rw [hq]
  norm_num at h1 ⊢
  omega

/-- **Theorem 6(2) (`\label{thm-grm}`)**: Let `r = a * (q - 1) + b < m * (q - 1)` with
`0 ≤ b < q - 1`. If `m * (q - 1) < 2 * r + 1` and `2 * (q - b) ≤ q ^ (a + 1)`, then
`(reedMullerCode F (r : ℤ) m).euclideanDual` forms an `IrOA(q ^ k', q ^ m, q, d - 1)` where
`d = (q - b) * q ^ (m - a - 1)`, `k' = Module.finrank F (reedMullerCode F (r : ℤ) m).euclideanDual`
(given explicitly by `finrank_reedMullerCode_eq_alternating_sum`), and `2 * (d - 1) ≤ q ^ m`. -/
theorem euclideanDual_reedMullerCode_isIrredundantOA
    (F : Type*) [Field F] [Fintype F]
    {m a b : ℕ} (hb : b < Fintype.card F - 1)
    (hr : a * (Fintype.card F - 1) + b < m * (Fintype.card F - 1))
    (hm : m * (Fintype.card F - 1) < 2 * (a * (Fintype.card F - 1) + b) + 1)
    (hnec : 2 * (Fintype.card F - b) ≤ Fintype.card F ^ (a + 1)) :
    let q := Fintype.card F
    let r := a * (q - 1) + b
    let r' : ℤ := (m : ℤ) * ((q : ℤ) - 1) - 1 - (r : ℤ)
    let d := (q - b) * q ^ (m - a - 1)
    let C := reedMullerCode F (r : ℤ) m
    let k' := Module.finrank F C.euclideanDual
    Nat.card (C.euclideanDual : Set ((Fin m → F) → F)) = q ^ k' ∧
      IsIrredundantOA (C.euclideanDual : Set ((Fin m → F) → F)) (d - 1) (q ^ (k' - (d - 1))) ∧
      2 * (d - 1) ≤ q ^ m ∧
      (k' : ℤ) = ∑ i ∈ Finset.Iic m, (-1 : ℤ) ^ i * (m.choose i : ℤ) *
        intChoose (m + r' - i * q) (r' - i * q) := by
  classical
  intro q r r' d C k'
  dsimp only [q, r, d]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have ha_lt : a < m := by
    by_contra hge
    have hmul : m * (Fintype.card F - 1) ≤ a * (Fintype.card F - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hd : (C : Set ((Fin m → F) → F)).hammingMinDist =
      (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) :=
    hammingMinDist_reedMullerCode F hb hr
  have hd_dual : (C.euclideanDual : Set ((Fin m → F) → F)).hammingMinDist =
      (b + 2) * Fintype.card F ^ a :=
    euclideanDual_hammingMinDist_reedMullerCode F hb hr
  have hm_le : m ≤ 2 * a + 1 := by
    by_contra hgt
    have hm1 : 2 * a + 2 ≤ m := by omega
    have hmul : (2 * a + 2) * (Fintype.card F - 1) ≤ m * (Fintype.card F - 1) :=
      Nat.mul_le_mul_right _ hm1
    have hmul2 : (2 * a + 2) * (Fintype.card F - 1) =
        2 * (a * (Fintype.card F - 1)) + 2 * (Fintype.card F - 1) := by ring
    omega
  have hd_le_dual : (C : Set ((Fin m → F) → F)).hammingMinDist ≤
      (C.euclideanDual : Set ((Fin m → F) → F)).hammingMinDist := by
    rw [hd, hd_dual]
    by_cases hm_eq : m = 2 * a + 1
    · rw [hm_eq, show 2 * a + 1 - a - 1 = a by omega]
      have hqb : Fintype.card F - b ≤ b + 2 := by
        rw [hm_eq] at hm
        have hmul : (2 * a + 1) * (Fintype.card F - 1) =
            2 * (a * (Fintype.card F - 1)) + (Fintype.card F - 1) := by ring
        omega
      exact Nat.mul_le_mul_right _ hqb
    · have hm_le2 : m ≤ 2 * a := by omega
      have hexp : m - a - 1 + 1 ≤ a := by omega
      calc
        (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) ≤
            Fintype.card F * Fintype.card F ^ (m - a - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        _ = Fintype.card F ^ (m - a - 1 + 1) := (pow_succ' _ _).symm
        _ ≤ Fintype.card F ^ a := Nat.pow_le_pow_right (by omega) hexp
        _ ≤ (b + 2) * Fintype.card F ^ a := Nat.le_mul_of_pos_left _ (by omega)
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    have hd0 := congrArg (fun M : Submodule F ((Fin m → F) → F) ↦
      (M : Set ((Fin m → F) → F)).hammingMinDist) hbot
    rw [hd] at hd0
    simp only [Submodule.bot_coe, Set.hammingMinDist_singleton] at hd0
    have hpos : 0 < (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) :=
      Nat.mul_pos (by omega) (pow_pos (by omega) _)
    omega
  have hdual_ne : C.euclideanDual ≠ ⊥ := by
    intro hbot
    have hd0 := congrArg (fun M : Submodule F ((Fin m → F) → F) ↦
      (M : Set ((Fin m → F) → F)).hammingMinDist) hbot
    rw [hd_dual] at hd0
    simp only [Submodule.bot_coe, Set.hammingMinDist_singleton] at hd0
    have hpos : 0 < (b + 2) * Fintype.card F ^ a := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    omega
  have hirr := (isIrredundantOA_euclideanDual_iff_hammingMinDist_le hC_ne hdual_ne).mpr hd_le_dual
  have hcard_idx : Fintype.card (Fin m → F) = Fintype.card F ^ m := by
    simp [Fintype.card_fin]
  have hsub_eq : Fintype.card F ^ m - Module.finrank F C = k' := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    rw [hcard_idx] at hsum
    omega
  rw [hd, hcard_idx, hsub_eq] at hirr
  have hcard : Nat.card (C.euclideanDual : Set ((Fin m → F) → F)) = Fintype.card F ^ k' := by
    change Nat.card C.euclideanDual = Fintype.card F ^ k'
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
  have hlen :
      2 * ((Fintype.card F - b) * Fintype.card F ^ (m - a - 1) - 1) ≤ Fintype.card F ^ m := by
    have hpow_eq :
        Fintype.card F ^ m = Fintype.card F ^ (a + 1) * Fintype.card F ^ (m - a - 1) := by
      rw [← pow_add, show a + 1 + (m - a - 1) = m by omega]
    have h2 :
        2 * ((Fintype.card F - b) * Fintype.card F ^ (m - a - 1)) ≤ Fintype.card F ^ m := by
      rw [hpow_eq]
      calc
        2 * ((Fintype.card F - b) * Fintype.card F ^ (m - a - 1)) =
            (2 * (Fintype.card F - b)) * Fintype.card F ^ (m - a - 1) := by ring
        _ ≤ Fintype.card F ^ (a + 1) * Fintype.card F ^ (m - a - 1) :=
            Nat.mul_le_mul_right _ hnec
    omega
  have hk' : (k' : ℤ) = ∑ i ∈ Finset.Iic m, (-1 : ℤ) ^ i * (m.choose i : ℤ) *
      intChoose (m + r' - i * Fintype.card F) (r' - i * Fintype.card F) := by
    dsimp only [k', C, r', r, q]
    rw [euclideanDual_reedMullerCode, finrank_reedMullerCode_eq_alternating_sum]
  exact ⟨hcard, hirr, hlen, hk'⟩

/-- **Theorem 6(3) (`\label{thm-grm}`)**: Let `r = a * (q - 1) + b` with `0 ≤ b < q - 1`. If
`2 * r + 1 < m * (q - 1)` and `2 * (b + 2) ≤ q ^ (m - a)`, then `reedMullerCode F (r : ℤ) m`
forms an `IrOA(q ^ k, q ^ m, q, d⊥ - 1)` where `d⊥ = (b + 2) * q ^ a`,
`k = Module.finrank F (reedMullerCode F (r : ℤ) m)` (given explicitly by
`finrank_reedMullerCode_eq_alternating_sum`), and `2 * (d⊥ - 1) ≤ q ^ m`. -/
theorem reedMullerCode_isIrredundantOA
    (F : Type*) [Field F] [Fintype F]
    {m a b : ℕ} (hb : b < Fintype.card F - 1)
    (hm : 2 * (a * (Fintype.card F - 1) + b) + 1 < m * (Fintype.card F - 1))
    (hnec : 2 * (b + 2) ≤ Fintype.card F ^ (m - a)) :
    let q := Fintype.card F
    let r := a * (q - 1) + b
    let dDual := (b + 2) * q ^ a
    let C := reedMullerCode F (r : ℤ) m
    let k := Module.finrank F C
    Nat.card (C : Set ((Fin m → F) → F)) = q ^ k ∧
      IsIrredundantOA (C : Set ((Fin m → F) → F)) (dDual - 1) (q ^ (k - (dDual - 1))) ∧
      2 * (dDual - 1) ≤ q ^ m ∧
      (k : ℤ) = ∑ i ∈ Finset.Iic m, (-1 : ℤ) ^ i * (m.choose i : ℤ) *
        intChoose (m + r - i * q) (r - i * q) := by
  classical
  intro q r dDual C k
  dsimp only [q, r, dDual]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hr : a * (Fintype.card F - 1) + b < m * (Fintype.card F - 1) := by omega
  have ha_lt : a < m := by
    by_contra hge
    have hmul : m * (Fintype.card F - 1) ≤ a * (Fintype.card F - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hd : (C : Set ((Fin m → F) → F)).hammingMinDist =
      (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) :=
    hammingMinDist_reedMullerCode F hb hr
  have hd_dual : (C.euclideanDual : Set ((Fin m → F) → F)).hammingMinDist =
      (b + 2) * Fintype.card F ^ a :=
    euclideanDual_hammingMinDist_reedMullerCode F hb hr
  have hm_ge : 2 * a + 1 ≤ m := by
    by_contra hlt
    have hm1 : m ≤ 2 * a := by omega
    have hmul : m * (Fintype.card F - 1) ≤ (2 * a) * (Fintype.card F - 1) :=
      Nat.mul_le_mul_right _ hm1
    have hmul2 : (2 * a) * (Fintype.card F - 1) = 2 * (a * (Fintype.card F - 1)) := by ring
    omega
  have hdDual_le_d : (C.euclideanDual : Set ((Fin m → F) → F)).hammingMinDist ≤
      (C : Set ((Fin m → F) → F)).hammingMinDist := by
    rw [hd, hd_dual]
    by_cases hm_eq : m = 2 * a + 1
    · rw [hm_eq, show 2 * a + 1 - a - 1 = a by omega]
      have hqb : b + 2 ≤ Fintype.card F - b := by
        rw [hm_eq] at hm
        have hmul : (2 * a + 1) * (Fintype.card F - 1) =
            2 * (a * (Fintype.card F - 1)) + (Fintype.card F - 1) := by ring
        omega
      exact Nat.mul_le_mul_right _ hqb
    · have hm_ge2 : 2 * a + 2 ≤ m := by omega
      have hexp : a + 1 ≤ m - a - 1 := by omega
      calc
        (b + 2) * Fintype.card F ^ a ≤ Fintype.card F * Fintype.card F ^ a :=
          Nat.mul_le_mul_right _ (by omega)
        _ = Fintype.card F ^ (a + 1) := (pow_succ' _ a).symm
        _ ≤ Fintype.card F ^ (m - a - 1) := Nat.pow_le_pow_right (by omega) hexp
        _ ≤ (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) :=
            Nat.le_mul_of_pos_left _ (by omega)
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    have hd0 := congrArg (fun M : Submodule F ((Fin m → F) → F) ↦
      (M : Set ((Fin m → F) → F)).hammingMinDist) hbot
    rw [hd] at hd0
    simp only [Submodule.bot_coe, Set.hammingMinDist_singleton] at hd0
    have hpos : 0 < (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) :=
      Nat.mul_pos (by omega) (pow_pos (by omega) _)
    omega
  have hdual_ne : C.euclideanDual ≠ ⊥ := by
    intro hbot
    have hd0 := congrArg (fun M : Submodule F ((Fin m → F) → F) ↦
      (M : Set ((Fin m → F) → F)).hammingMinDist) hbot
    rw [hd_dual] at hd0
    simp only [Submodule.bot_coe, Set.hammingMinDist_singleton] at hd0
    have hpos : 0 < (b + 2) * Fintype.card F ^ a := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    omega
  have hirr := (isIrredundantOA_linearCode_iff_hammingMinDist_euclideanDual_le hC_ne hdual_ne).mpr
    hdDual_le_d
  rw [hd_dual] at hirr
  have hcard : Nat.card (C : Set ((Fin m → F) → F)) = Fintype.card F ^ k := by
    change Nat.card C = Fintype.card F ^ k
    rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
  have hlen : 2 * ((b + 2) * Fintype.card F ^ a - 1) ≤ Fintype.card F ^ m := by
    have hpow_eq : Fintype.card F ^ m = Fintype.card F ^ (m - a) * Fintype.card F ^ a := by
      rw [← pow_add, Nat.sub_add_cancel ha_lt.le]
    have h2 : 2 * ((b + 2) * Fintype.card F ^ a) ≤ Fintype.card F ^ m := by
      rw [hpow_eq]
      calc
        2 * ((b + 2) * Fintype.card F ^ a) = (2 * (b + 2)) * Fintype.card F ^ a := by ring
        _ ≤ Fintype.card F ^ (m - a) * Fintype.card F ^ a := Nat.mul_le_mul_right _ hnec
    omega
  exact ⟨hcard, hirr, hlen, finrank_reedMullerCode_eq_alternating_sum F (r : ℤ) m⟩

end GeneralizedReedMuller

end Papers.arxiv_2506_03688

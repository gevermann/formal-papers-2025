module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Su Gao and Tianhao Wang, "Strong marker
   sets and applications", arXiv:2502.00598 (v1), https://arxiv.org/abs/2502.00598. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2502_00598.Packaging

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong Marker Sets in $\mathbb{Z}^n$ and Parameterized Packaging

This module formalizes the parameterized packaging-and-spacing induction on generalized integer
rectangles $R \subseteq \mathbb{Z}^n$ and proves Theorem `thm:strongZn` of
`main.tex` (with both side-cardinality and side-length variants,
together with a concrete 2D non-vacuity witness).

## Main declarations

- `Arxiv250200598.strongZnDSeq`, `Arxiv250200598.strongZnNSeq`: the decreasing spacing sequence
  $d_i = (6 n)^{n - i} \cdot \mathrm{baseD}$ ($0 \le i < n$) and package-count bound sequence
  $N_0 = 4^{n-1}$, $N_{i+1} = 4^{n-1} (2 N_i + 1)^{n-1} + 2 N_i + 1$.
- `Arxiv250200598.exists_avoiding_subrect`: extracts an $n$-dimensional subrectangle
  $R_P \subseteq T_P \subseteq R$ around a previous package $P \subseteq R$ with
  $\sigma_i(R_P) = \sigma_i(T_P)$, $\mathrm{req}_i \le |R_P|_i \le d_i$, and
  $\rho(R_P, P) \ge d_i$.
- `Arxiv250200598.le_setLInfDist_of_disjoint_dropCoord`: shows that any subrectangle $Q \subseteq R$
  whose $\sigma_i$-projection is disjoint from $\sigma_i(R_P)$ is at $\ell_\infty$-distance at
  least $2 d_i$ from $P$.
- `Arxiv250200598.biUnion_dropCoord_eq_of_cover`: equivalence between line-covering on $R$ and
  projection-covering of $\sigma_i(R)$.
- `Arxiv250200598.exists_strongZn_packages`: parameterized inductive package theorem constructing
  collections $\mathcal{P}_0, \dots, \mathcal{P}_{n-1}$ of subrectangles of $R$ satisfying arbitrary
  per-direction cardinality requirements $\mathrm{req}_i \ge 1$ and the hierarchical separation,
  widening, and count invariants.
- `Arxiv250200598.thm_strongZn`, `Arxiv250200598.thm_strongZn_of_sideLen`: existence of a
  $d_0$-separated subset $M \subseteq R$ meeting every coordinate line through $R$ whenever every
  side cardinality (or side length) of $R$ is at least $D_0$.
- `Arxiv250200598.exists_witness_thm_strongZn`: non-vacuity witness on a nondegenerate 2D
  rectangle.

## Source correspondence

- `main.tex`:
  - `\label{thm:strongZn}`: `Arxiv250200598.thm_strongZn`,
    `Arxiv250200598.thm_strongZn_of_sideLen`. Note that `main.tex` measures "side length at least
    $D_0$"; `thm_strongZn_of_sideLen` formalizes the literal side-length statement and
    `thm_strongZn` gives the side-cardinality version matching the inductive proof.

-/

@[expose] public section

namespace Papers.arxiv_2502_00598

open Combinatorics.Grid

section ParameterSequences

/-- Decreasing spacing sequence $d_0 > d_1 > \dots > d_{n-1} > \mathrm{baseD}$ defined by
$d_i = (6 n)^{n - i} \cdot \mathrm{baseD}$ for $i : \mathrm{Fin}\,n$, so $d_{n-1} = 6 n \cdot
\mathrm{baseD}$ and $d_i = 6 n \cdot d_{i+1}$. -/
def strongZnDSeq (n baseD : ℕ) (i : Fin n) : ℕ :=
  (6 * n) ^ (n - i.val) * baseD

/-- Definitional unfolding of `Arxiv250200598.strongZnDSeq`. -/
lemma strongZnDSeq_def (n baseD : ℕ) (i : Fin n) :
    strongZnDSeq n baseD i = (6 * n) ^ (n - i.val) * baseD := rfl

/-- The final term of `Arxiv250200598.strongZnDSeq` equals $6 n \cdot \mathrm{baseD}$. -/
lemma strongZnDSeq_last {n : ℕ} (hn : 1 ≤ n) (baseD : ℕ) :
    strongZnDSeq n baseD ⟨n - 1, by omega⟩ = 6 * n * baseD := by
  have hsub : n - (n - 1) = 1 := by omega
  simp [strongZnDSeq_def, hsub]

/-- Recurrence relating consecutive terms of `Arxiv250200598.strongZnDSeq`. -/
lemma strongZnDSeq_succ {n : ℕ} (baseD : ℕ) (i : Fin n) (hi : i.val + 1 < n) :
    strongZnDSeq n baseD i = 6 * n * strongZnDSeq n baseD ⟨i.val + 1, hi⟩ := by
  have hsub : n - i.val = (n - (i.val + 1)) + 1 := by omega
  rw [strongZnDSeq_def, strongZnDSeq_def, hsub, pow_succ']
  ring

/-- Every term of `Arxiv250200598.strongZnDSeq` is at least $6 n \cdot \mathrm{baseD}$ when
$n \ge 1$. -/
lemma six_mul_baseD_le_strongZnDSeq {n : ℕ} (hn : 1 ≤ n) (baseD : ℕ) (i : Fin n) :
    6 * n * baseD ≤ strongZnDSeq n baseD i := by
  rw [strongZnDSeq_def]
  have hpow : 6 * n ≤ (6 * n) ^ (n - i.val) :=
    (pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  nlinarith

/-- Every term of `Arxiv250200598.strongZnDSeq` strictly exceeds $\mathrm{baseD}$ when
$n \ge 1$ and $\mathrm{baseD} \ge 1$. -/
lemma baseD_lt_strongZnDSeq {n baseD : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ baseD) (i : Fin n) :
    baseD < strongZnDSeq n baseD i := by
  have h := six_mul_baseD_le_strongZnDSeq hn baseD i; nlinarith

/-- Every term of `Arxiv250200598.strongZnDSeq` is positive when $n \ge 1$ and
$\mathrm{baseD} \ge 1$. -/
lemma one_le_strongZnDSeq {n baseD : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ baseD) (i : Fin n) :
    1 ≤ strongZnDSeq n baseD i :=
  (lt_of_le_of_lt hb (baseD_lt_strongZnDSeq hn hb i)).le

/-- If $j < i$, then $6 n \cdot d_i \le d_j$ for `Arxiv250200598.strongZnDSeq`. -/
lemma six_mul_strongZnDSeq_le {n baseD : ℕ} {j i : Fin n} (hji : j < i) :
    6 * n * strongZnDSeq n baseD i ≤ strongZnDSeq n baseD j := by
  have hpow : (6 * n) ^ (n - i.val + 1) ≤ (6 * n) ^ (n - j.val) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ'] at hpow
  rw [strongZnDSeq_def, strongZnDSeq_def]
  nlinarith

/-- `Arxiv250200598.strongZnDSeq` is antitone on $\mathrm{Fin}\,n$. -/
lemma strongZnDSeq_anti {n baseD : ℕ} {j i : Fin n} (hji : j ≤ i) :
    strongZnDSeq n baseD i ≤ strongZnDSeq n baseD j := by
  rcases eq_or_lt_of_le hji with rfl | hlt
  · exact le_rfl
  · have hn : 1 ≤ n := by omega
    exact le_trans (by nlinarith) (six_mul_strongZnDSeq_le hlt)

/-- Tail-sum dominance: $5 \sum_{s > j} d_s < d_j$ when $n \ge 1$ and $\mathrm{baseD} \ge 1$. -/
lemma five_mul_sum_Ioi_strongZnDSeq_lt {n baseD : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ baseD)
    (j : Fin n) :
    5 * ∑ s ∈ Finset.Ioi j, strongZnDSeq n baseD s < strongZnDSeq n baseD j := by
  have hdpos := one_le_strongZnDSeq hn hb j
  have hcard : (Finset.Ioi j).card ≤ n - 1 := by
    have hsub : Finset.Ioi j ⊆ Finset.univ.erase j := fun s hs ↦
      Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_Ioi.mp hs), Finset.mem_univ s⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin] at this
  have hsum : 6 * n * ∑ s ∈ Finset.Ioi j, strongZnDSeq n baseD s ≤
      (n - 1) * strongZnDSeq n baseD j := by
    rw [Finset.mul_sum]
    calc ∑ s ∈ Finset.Ioi j, 6 * n * strongZnDSeq n baseD s
        ≤ ∑ _s ∈ Finset.Ioi j, strongZnDSeq n baseD j :=
          Finset.sum_le_sum fun s hs ↦ six_mul_strongZnDSeq_le (Finset.mem_Ioi.mp hs)
      _ ≤ (n - 1) * strongZnDSeq n baseD j := by simpa using Nat.mul_le_mul_right _ hcard
  have hmul : 6 * n * (5 * ∑ s ∈ Finset.Ioi j, strongZnDSeq n baseD s) <
      6 * n * strongZnDSeq n baseD j := by
    calc 6 * n * (5 * ∑ s ∈ Finset.Ioi j, strongZnDSeq n baseD s)
        = 5 * (6 * n * ∑ s ∈ Finset.Ioi j, strongZnDSeq n baseD s) := by ring
      _ ≤ (5 * (n - 1)) * strongZnDSeq n baseD j := by nlinarith
      _ < (6 * n) * strongZnDSeq n baseD j := Nat.mul_lt_mul_of_pos_right (by omega) hdpos
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Four times the partial tail sum $\sum_{0 < s \le i} d_s$ is strictly less than $d_0$. -/
lemma four_mul_sum_Ioc_strongZnDSeq_lt {n baseD : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ baseD)
    (i : Fin n) :
    4 * ∑ s ∈ Finset.Ioc ⟨0, hn⟩ i, strongZnDSeq n baseD s <
      strongZnDSeq n baseD ⟨0, hn⟩ := by
  have hsub : Finset.Ioc ⟨0, hn⟩ i ⊆ Finset.Ioi ⟨0, hn⟩ := fun s hs ↦
    Finset.mem_Ioi.mpr (Finset.mem_Ioc.mp hs).1
  have hle := Finset.sum_le_sum_of_subset (f := strongZnDSeq n baseD) hsub
  have hfive := five_mul_sum_Ioi_strongZnDSeq_lt hn hb ⟨0, hn⟩; omega

/-- Package-count bound sequence $N_0 = 4^{n-1}$ and
$N_{i+1} = 4^{n-1} (2 N_i + 1)^{n-1} + 2 N_i + 1$. -/
def strongZnNSeq (n : ℕ) : ℕ → ℕ
  | 0 => 4 ^ (n - 1)
  | i + 1 => 4 ^ (n - 1) * (2 * strongZnNSeq n i + 1) ^ (n - 1) + 2 * strongZnNSeq n i + 1

/-- Base term $N_0 = 4^{n-1}$ of `Arxiv250200598.strongZnNSeq`. -/
@[simp] lemma strongZnNSeq_zero (n : ℕ) : strongZnNSeq n 0 = 4 ^ (n - 1) := rfl

/-- Step recurrence of `Arxiv250200598.strongZnNSeq`. -/
lemma strongZnNSeq_succ (n i : ℕ) :
    strongZnNSeq n (i + 1) =
      4 ^ (n - 1) * (2 * strongZnNSeq n i + 1) ^ (n - 1) + 2 * strongZnNSeq n i + 1 := rfl

/-- Every value of `Arxiv250200598.strongZnNSeq` is at least $1$. -/
lemma one_le_strongZnNSeq (n i : ℕ) : 1 ≤ strongZnNSeq n i := by
  cases i with
  | zero => rw [strongZnNSeq_zero]; exact Nat.one_le_pow _ _ (by omega)
  | succ i => rw [strongZnNSeq_succ]; omega

/-- `Arxiv250200598.strongZnNSeq` is monotone in its step index. -/
lemma strongZnNSeq_mono (n : ℕ) : Monotone (strongZnNSeq n) :=
  monotone_nat_of_le_succ fun i ↦ by rw [strongZnNSeq_succ]; omega

/-- For $n \ge 2$, $N_1 \ge 45$ in `Arxiv250200598.strongZnNSeq`. -/
lemma fortyfive_le_strongZnNSeq_one {n : ℕ} (hn : 2 ≤ n) : 45 ≤ strongZnNSeq n 1 := by
  have h4 : 4 ≤ 4 ^ (n - 1) :=
    (pow_one 4).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hN0 : 4 ≤ strongZnNSeq n 0 := by rw [strongZnNSeq_zero]; exact h4
  have hpow : 9 ≤ (2 * strongZnNSeq n 0 + 1) ^ (n - 1) :=
    (by omega : 9 ≤ 2 * strongZnNSeq n 0 + 1).trans
      ((pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [show (1 : ℕ) = 0 + 1 from rfl, strongZnNSeq_succ]; nlinarith

/-- For $n \ge 2$, the final count bound $N_{n-1} \ge 45$. -/
lemma fortyfive_le_strongZnNSeq_pred {n : ℕ} (hn : 2 ≤ n) : 45 ≤ strongZnNSeq n (n - 1) :=
  (fortyfive_le_strongZnNSeq_one hn).trans (strongZnNSeq_mono n (by omega))

/-- For $n \ge 2$, $3 (N_0 + 1) \le 4 N_{n-1}$, validating the step-$0$ application of
`Arxiv250200598.lem_1directionmultiple`. -/
lemma three_mul_succ_strongZnNSeq_zero_le {n : ℕ} (hn : 2 ≤ n) :
    3 * (strongZnNSeq n 0 + 1) ≤ 4 * strongZnNSeq n (n - 1) := by
  have h4 : 4 ≤ 4 ^ (n - 1) :=
    (pow_one 4).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hpow : 2 * strongZnNSeq n 0 + 1 ≤ (2 * strongZnNSeq n 0 + 1) ^ (n - 1) :=
    (pow_one _).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hN1 : 3 * (strongZnNSeq n 0 + 1) ≤ strongZnNSeq n 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, strongZnNSeq_succ]; nlinarith
  have := strongZnNSeq_mono n (show 1 ≤ n - 1 by omega); omega

end ParameterSequences

section AvoidingSubrect

/-- Extracting a subrectangle $R_P \subseteq T_P \subseteq R$ around $P \subseteq R$ in
direction $i$, with $\sigma_i(R_P) = \sigma_i(T_P)$, coordinate-$i$ cardinality between
$\mathrm{req}$ and $d$, and $\rho(R_P, P) \ge d$. -/
theorem exists_avoiding_subrect {n d req : ℕ} (hreq : 1 ≤ req) (hd : req ≤ d) (i : Fin n)
    (R P : GenIntRect n) (hPR : P.toSet ⊆ R.toSet) (hP_half : P.sideCard i ≤ R.sideCard i / 2)
    (hR_large : 8 * d ≤ R.sideCard i) :
    ∃ R_P : GenIntRect n,
      R_P.toSet ⊆ R.toSet ∧
      (∀ x ∈ R_P.toSet, ∀ k : Fin n,
        P.lower k - 2 * (d : ℤ) ≤ x k ∧ x k ≤ P.upper k + 2 * (d : ℤ)) ∧
      (∀ x ∈ R_P.toSet, ∃ y ∈ P.toSet, intLInfDist x y ≤ 2 * d) ∧
      (∀ k : Fin n, k ≠ i →
        R_P.lower k = max (R.lower k) (P.lower k - 2 * (d : ℤ)) ∧
        R_P.upper k = min (R.upper k) (P.upper k + 2 * (d : ℤ))) ∧
      req ≤ R_P.sideCard i ∧ R_P.sideCard i ≤ d ∧
      (∀ k : Fin n, k ≠ i → R_P.sideCard k ≤ P.sideCard k + 4 * d) ∧
      (d : ℕ∞) ≤ setLInfDist R_P.toSet P.toSet := by
  have hPR_bounds := GenIntRect.subset_toSet_iff.mp hPR
  have hR_i := R.natCast_sideCard i; have hP_i := P.natCast_sideCard i
  have hR_cast : ((8 * d : ℕ) : ℤ) ≤ (R.sideCard i : ℤ) := by exact_mod_cast hR_large
  have hP_cast : ((P.sideCard i * 2 : ℕ) : ℤ) ≤ (R.sideCard i : ℤ) := by
    exact_mod_cast (by omega : P.sideCard i * 2 ≤ R.sideCard i)
  let lo : Fin n → ℤ := fun k ↦ max (R.lower k) (P.lower k - 2 * (d : ℤ))
  let hi : Fin n → ℤ := fun k ↦ min (R.upper k) (P.upper k + 2 * (d : ℤ))
  let T : GenIntRect n := ⟨lo, hi, fun k ↦ by
    have := hPR_bounds k; have := P.le k; dsimp only [lo, hi]; omega⟩
  have hbuild : ∃ a b : ℤ, a ≤ b ∧ R.lower i ≤ a ∧ b ≤ R.upper i ∧
      P.lower i - 2 * (d : ℤ) ≤ a ∧ b ≤ P.upper i + 2 * (d : ℤ) ∧
      req ≤ (b - a + 1).toNat ∧ (b - a + 1).toNat ≤ d ∧
      (P.upper i + (d : ℤ) ≤ a ∨ b + (d : ℤ) ≤ P.lower i) := by
    have := (hPR_bounds i).1; have := (hPR_bounds i).2; have := P.le i
    rcases (by omega : P.upper i + 2 * (d : ℤ) ≤ R.upper i ∨
        R.lower i ≤ P.lower i - 2 * (d : ℤ)) with hup | hlo
    · exact ⟨P.upper i + (d : ℤ), P.upper i + (d : ℤ) + (req : ℤ) - 1,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, Or.inl le_rfl⟩
    · exact ⟨P.lower i - (d : ℤ) - (req : ℤ) + 1, P.lower i - (d : ℤ),
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, Or.inr (by omega)⟩
  obtain ⟨a, b, hab, haR, hbR, haP, hbP, hcard_lo, hcard_hi, hsep⟩ := hbuild
  let R_P : GenIntRect n := T.updateCoord i a b hab
  refine ⟨R_P, ?_, ?_, ?_, fun k hki ↦ by simp [R_P, Function.update_of_ne hki, T, lo, hi],
    by simpa [R_P, GenIntRect.sideCard_def] using hcard_lo,
    by simpa [R_P, GenIntRect.sideCard_def] using hcard_hi, ?_, ?_⟩
  · rw [GenIntRect.subset_toSet_iff]; intro k; by_cases hki : k = i
    · subst hki; simp [R_P, haR, hbR]
    · simp only [R_P, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
        Function.update_of_ne hki, T, lo, hi]; exact ⟨le_max_left _ _, min_le_left _ _⟩
  · intro x hx k; have hxk := hx k; by_cases hki : k = i
    · subst hki; simp only [R_P, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
        Function.update_self] at hxk; omega
    · simp only [R_P, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
        Function.update_of_ne hki, T, lo, hi] at hxk; omega
  · intro x hx; let y : Fin n → ℤ := fun k ↦ min (P.upper k) (max (P.lower k) (x k))
    refine ⟨y, fun k ↦ by have := P.le k; dsimp only [y]; omega,
      intLInfDist_le_iff.mpr fun k ↦ ?_⟩
    have hxk := hx k; have := P.le k; by_cases hki : k = i
    · subst hki; simp only [R_P, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
        Function.update_self] at hxk; dsimp only [y]; omega
    · simp only [R_P, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
        Function.update_of_ne hki, T, lo, hi] at hxk; dsimp only [y]; omega
  · intro k hki; rw [GenIntRect.sideCard_def, P.sideCard_def]
    simp only [R_P, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
      Function.update_of_ne hki, T, lo, hi]; have := P.le k; omega
  · apply GenIntRect.le_setLInfDist_of_coord_sep i
    simp only [R_P, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
      Function.update_self]
    exact hsep.symm

/-- If $Q \subseteq R$ and $\sigma_i(Q)$ is disjoint from $\sigma_i(R_P)$ (where $R_P$ has the
$2 d$-tube endpoints in coordinates $k \ne i$), then $\rho(Q, P) \ge 2 d$. -/
lemma le_setLInfDist_of_disjoint_dropCoord {m d : ℕ} (i : Fin (m + 1))
    {R P R_P Q : GenIntRect (m + 1)} (hQR : Q.toSet ⊆ R.toSet)
    (hRP_eq : ∀ k : Fin (m + 1), k ≠ i →
      R_P.lower k = max (R.lower k) (P.lower k - 2 * (d : ℤ)) ∧
      R_P.upper k = min (R.upper k) (P.upper k + 2 * (d : ℤ)))
    (hdisj : Disjoint (Q.dropCoord i).toSet (R_P.dropCoord i).toSet) :
    ((2 * d : ℕ) : ℕ∞) ≤ setLInfDist Q.toSet P.toSet := by
  rw [le_setLInfDist_iff]; intro x hxQ y hyP
  have hdrop_not : dropCoord i x ∉ (R_P.dropCoord i).toSet :=
    Set.disjoint_left.mp hdisj fun j ↦ hxQ (i.succAbove j)
  simp only [GenIntRect.mem_dropCoord_toSet_iff, not_forall, not_and_or, not_le] at hdrop_not
  obtain ⟨j, hviol⟩ := hdrop_not; let k := i.succAbove j
  obtain ⟨hk_lo, hk_hi⟩ := hRP_eq k (Fin.succAbove_ne i j)
  have hxkR := hQR hxQ k; have hykP := hyP k; have hxkj : x k = dropCoord i x j := rfl
  have hsep : 2 * d ≤ (x k - y k).natAbs := by
    rcases hviol with hlt | hgt <;> [rw [hk_lo] at hlt; rw [hk_hi] at hgt] <;> omega
  exact hsep.trans (natAbs_le_intLInfNorm (x - y) k)

end AvoidingSubrect

section ParameterizedPackages

/-- Shrinking coordinate $i$ of a rectangle $q$ from below to cardinality at most $r$ ($r \ge 1$).
When $r \le |q|_i$, the resulting rectangle has coordinate-$i$ cardinality exactly $r$. -/
private def shrinkCoord {n : ℕ} (i : Fin n) (r : ℕ) (hr : 1 ≤ r) (q : GenIntRect n) :
    GenIntRect n :=
  q.updateCoord i (q.lower i) (min (q.upper i) (q.lower i + (r : ℤ) - 1)) (by
    have := q.le i; omega)

private lemma shrinkCoord_toSet_subset {n : ℕ} (i : Fin n) (r : ℕ) (hr : 1 ≤ r)
    (q : GenIntRect n) : (shrinkCoord i r hr q).toSet ⊆ q.toSet := by
  rw [GenIntRect.subset_toSet_iff]; intro k; by_cases hki : k = i
  · subst hki; simp [shrinkCoord]
  · simp [shrinkCoord, Function.update_of_ne hki]

private lemma shrinkCoord_sideCard_self {n : ℕ} {i : Fin n} {r : ℕ} (hr : 1 ≤ r)
    {q : GenIntRect n} (hq : r ≤ q.sideCard i) : (shrinkCoord i r hr q).sideCard i = r := by
  have := q.natCast_sideCard i; rw [GenIntRect.sideCard_def]
  simp only [shrinkCoord, GenIntRect.updateCoord_lower, GenIntRect.updateCoord_upper,
    Function.update_self]; omega

private lemma shrinkCoord_sideCard_ne {n : ℕ} {i k : Fin n} (hki : k ≠ i) (r : ℕ)
    (hr : 1 ≤ r) (q : GenIntRect n) : (shrinkCoord i r hr q).sideCard k = q.sideCard k := by
  simp [shrinkCoord, GenIntRect.sideCard_def, Function.update_of_ne hki]

private lemma shrinkCoord_dropCoord {m : ℕ} (i : Fin (m + 1)) (r : ℕ) (hr : 1 ≤ r)
    (q : GenIntRect (m + 1)) : (shrinkCoord i r hr q).dropCoord i = q.dropCoord i := by
  ext j <;> simp [shrinkCoord]

/-- In any dimension, covering all points of $R$ up to shifts along $\mathbf{e}_i$ by a family
$P$ of subrectangles of $R$ implies that the $\sigma_i$-projections of $P$ cover $\sigma_i(R)$. -/
lemma biUnion_dropCoord_eq_of_cover {m : ℕ} (i : Fin (m + 1)) {R : GenIntRect (m + 1)}
    {P : Finset (GenIntRect (m + 1))} (hsub : ∀ Q ∈ P, Q.toSet ⊆ R.toSet)
    (hcov : ∀ x ∈ R.toSet,
      ∃ Q ∈ P, ∃ a : ℤ, x + a • stdBasisVec (m + 1) i ∈ Q.toSet) :
    (⋃ Q ∈ P, (Q.dropCoord i).toSet) = (R.dropCoord i).toSet := by
  ext y; simp only [Set.mem_iUnion, exists_prop]; refine ⟨?_, fun hyR ↦ ?_⟩
  · rintro ⟨Q, hQP, hyQ⟩; rw [GenIntRect.dropCoord_toSet_eq_image] at hyQ ⊢
    obtain ⟨x, hxQ, rfl⟩ := hyQ; exact ⟨x, hsub Q hQP hxQ, rfl⟩
  · rw [GenIntRect.dropCoord_toSet_eq_image] at hyR
    obtain ⟨x, hxR, rfl⟩ := hyR; obtain ⟨Q, hQP, a, haQ⟩ := hcov x hxR
    exact ⟨Q, hQP, fun j ↦ by
      simpa [stdBasisVec_ne (Fin.succAbove_ne i j)] using haQ (i.succAbove j)⟩

/-- Helper covering step: if $y = \sigma_i(x) \in \sigma_i(Q)$, then $x$ shifts into $Q$ along
$\mathbf{e}_i$. -/
private lemma exists_shift_mem_of_dropCoord_mem {m : ℕ} {i : Fin (m + 1)} {Q : GenIntRect (m + 1)}
    {x : Fin (m + 1) → ℤ} (hdrop : dropCoord i x ∈ (Q.dropCoord i).toSet) :
    ∃ a : ℤ, x + a • stdBasisVec (m + 1) i ∈ Q.toSet := by
  refine ⟨Q.lower i - x i, fun k ↦ Fin.succAboveCases i ?_ (fun j ↦ ?_) k⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one]
    have := Q.le i; omega
  · simpa [stdBasisVec_ne (Fin.succAbove_ne i j)] using hdrop j

/-- Dividing $\sigma_i(R) \setminus \bigcup S_{\mathrm{proj}}$ and 4-ary subdividing each piece
into subrectangles of side cardinalities at most $\lfloor |R|_r / 4 \rfloor + 1$. -/
private lemma exists_complement_subdiv {m : ℕ} (i : Fin (m + 1)) (R : GenIntRect (m + 1))
    (Sproj : Finset (GenIntRect m)) {bound : ℕ} (hSproj : Sproj.card ≤ bound) :
    ∃ Ssub : Finset (GenIntRect m),
      Ssub.card ≤ 4 ^ m * (2 * bound + 1) ^ m ∧
      (⋃ U ∈ Ssub, U.toSet) = (R.dropCoord i).toSet \ ⋃ T ∈ Sproj, T.toSet ∧
      (∀ U ∈ Ssub, U.toSet ⊆ (R.dropCoord i).toSet) ∧
      (∀ U ∈ Ssub, ∀ j : Fin m, U.sideCard j ≤ R.sideCard (i.succAbove j) / 4 + 1) := by
  classical
  obtain ⟨Sdiv, hSdiv_card, _, hSdiv_union⟩ := lem_division (R.dropCoord i) Sproj
  have hSdiv_bound : Sdiv.card ≤ (2 * bound + 1) ^ m :=
    hSdiv_card.trans (Nat.pow_le_pow_left (by omega) m)
  have hsub_ex : ∀ T : Sdiv, ∃ P_T : Finset (GenIntRect m),
      P_T.card ≤ 4 ^ m ∧ (P_T : Set (GenIntRect m)).PairwiseDisjoint GenIntRect.toSet ∧
      (⋃ U ∈ P_T, U.toSet) = T.1.toSet ∧ ∀ U ∈ P_T, ∀ j : Fin m,
        T.1.sideCard j / 4 ≤ U.sideCard j ∧ U.sideCard j ≤ T.1.sideCard j / 4 + 1 :=
    fun T ↦ exists_subdivide_genIntRect_le (k := 4) (by omega) T.1
  let Ssub : Finset (GenIntRect m) := Sdiv.attach.biUnion fun T ↦ (hsub_ex T).choose
  have hSsub_eq_div : (⋃ U ∈ Ssub, U.toSet) = ⋃ T ∈ Sdiv, T.toSet := by
    ext y; simp only [Ssub, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Subtype.exists, exists_prop]
    refine ⟨fun ⟨U, ⟨T, hT, hUT⟩, hyU⟩ ↦ ⟨T, hT, ?_⟩, fun ⟨T, hT, hyT⟩ ↦ ?_⟩
    · rw [← (hsub_ex ⟨T, hT⟩).choose_spec.2.2.1]; exact Set.mem_biUnion hUT hyU
    · rw [← (hsub_ex ⟨T, hT⟩).choose_spec.2.2.1] at hyT
      obtain ⟨U, hUT, hyU⟩ := Set.mem_iUnion₂.mp hyT; exact ⟨U, ⟨T, hT, hUT⟩, hyU⟩
  refine ⟨Ssub, ?_, hSsub_eq_div.trans hSdiv_union, ?_, ?_⟩
  · calc Ssub.card ≤ ∑ T ∈ Sdiv.attach, (hsub_ex T).choose.card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ Sdiv.attach, 4 ^ m := Finset.sum_le_sum fun T _ ↦ (hsub_ex T).choose_spec.1
      _ = Sdiv.card * 4 ^ m := by simp
      _ ≤ (2 * bound + 1) ^ m * 4 ^ m := Nat.mul_le_mul_right _ hSdiv_bound
      _ = 4 ^ m * (2 * bound + 1) ^ m := Nat.mul_comm _ _
  · intro U hU
    have h1 : U.toSet ⊆ ⋃ V ∈ Ssub, V.toSet := Set.subset_biUnion_of_mem hU
    rw [hSsub_eq_div, hSdiv_union] at h1; exact h1.trans Set.sdiff_subset
  · intro U hU j; obtain ⟨⟨T, hT⟩, _, hUT⟩ := Finset.mem_biUnion.mp hU
    have hT_sub : T.toSet ⊆ (R.dropCoord i).toSet :=
      (Set.subset_biUnion_of_mem hT).trans (hSdiv_union ▸ Set.sdiff_subset)
    have hT_le : T.sideCard j ≤ (R.dropCoord i).sideCard j := by
      have hb := (GenIntRect.subset_toSet_iff.mp hT_sub) j
      rw [GenIntRect.sideCard_def, GenIntRect.sideCard_def]; omega
    simpa [GenIntRect.sideCard_dropCoord] using
      ((hsub_ex ⟨T, hT⟩).choose_spec.2.2.2 U hUT j).2.trans
        (Nat.add_le_add_right (Nat.div_le_div_right hT_le) 1)

/-- Inductive invariant up to step `k` for `exists_strongZn_packages`. -/
private def strongZnPackageInv {m : ℕ} (req : Fin (m + 1) → ℕ) (d : Fin (m + 1) → ℕ)
    (N : ℕ → ℕ) (R : GenIntRect (m + 1)) (k : ℕ)
    (P : Fin (m + 1) → Finset (GenIntRect (m + 1))) : Prop :=
  (∀ i : Fin (m + 1), i.val ≤ k →
    ∀ x ∈ R.toSet, ∃ Q ∈ P i, ∃ a : ℤ, x + a • stdBasisVec (m + 1) i ∈ Q.toSet) ∧
  (∀ i : Fin (m + 1), i.val ≤ k →
    ∀ Q ∈ P i, Q.toSet ⊆ R.toSet ∧ req i ≤ Q.sideCard i ∧ Q.sideCard i ≤ d i) ∧
  (∀ i : Fin (m + 1), i.val ≤ k →
    ∀ Q₁ ∈ P i, ∀ Q₂ ∈ P i, Q₁ ≠ Q₂ → (d i : ℕ∞) ≤ setLInfDist Q₁.toSet Q₂.toSet) ∧
  (∀ j i : Fin (m + 1), i.val ≤ k → j < i →
    ∀ Q₁ ∈ P j, ∀ Q₂ ∈ P i, (d i : ℕ∞) ≤ setLInfDist Q₂.toSet Q₁.toSet) ∧
  (∀ i : Fin (m + 1), i.val ≤ k → ∀ Q ∈ P i, ∀ r : Fin (m + 1),
    Q.sideCard r ≤ R.sideCard r / 4 + 1 + 4 * ∑ s ∈ Finset.Ioc 0 i, d s ∧
    Q.sideCard r ≤ R.sideCard r / 2) ∧
  (∀ i : Fin (m + 1), i.val ≤ k →
    ((Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ i).biUnion P).card ≤ N i.val)

/-- Arithmetic bridge from the widened invariant to `Q.sideCard r ≤ R.sideCard r / 2`. -/
private lemma sideCard_half_of_widening {m baseD : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ baseD)
    {R : GenIntRect (m + 1)} (i r : Fin (m + 1))
    (hR : 4 * strongZnNSeq (m + 1) m * strongZnDSeq (m + 1) baseD 0 ≤ R.sideCard r)
    {c : ℕ} (hc : c ≤ R.sideCard r / 4 + 1 +
      4 * ∑ s ∈ Finset.Ioc 0 i, strongZnDSeq (m + 1) baseD s) :
    c ≤ R.sideCard r / 2 := by
  have hN := fortyfive_le_strongZnNSeq_pred (n := m + 1) (by omega)
  rw [Nat.add_sub_cancel] at hN
  have hd0 := one_le_strongZnDSeq (n := m + 1) (by omega) hb 0
  have hsum := four_mul_sum_Ioc_strongZnDSeq_lt (n := m + 1) (baseD := baseD) (by omega) hb i
  rw [show (⟨0, by omega⟩ : Fin (m + 1)) = 0 from rfl] at hsum
  have hRbig : 180 * strongZnDSeq (m + 1) baseD 0 ≤ R.sideCard r := by nlinarith
  omega

/-- Base step $k = 0$ in dimension $n = 1$. -/
private lemma strongZn_packages_base_one (req : Fin 1 → ℕ)
    (hreq : ∀ i : Fin 1, 1 ≤ req i) (R : GenIntRect 1)
    (hR : ∀ r : Fin 1,
      4 * strongZnNSeq 1 0 * strongZnDSeq 1 (Finset.univ.sup req) 0 ≤ R.sideCard r) :
    ∃ P : Fin 1 → Finset (GenIntRect 1),
      strongZnPackageInv req (strongZnDSeq 1 (Finset.univ.sup req)) (strongZnNSeq 1) R 0 P := by
  let baseD := Finset.univ.sup req; let d := strongZnDSeq 1 baseD
  have hb : 1 ≤ baseD := le_trans (hreq 0) (Finset.le_sup (Finset.mem_univ (0 : Fin 1)))
  have hreq_le_d : req 0 ≤ d 0 :=
    le_trans (Finset.le_sup (Finset.mem_univ 0)) (le_of_lt (baseD_lt_strongZnDSeq le_rfl hb 0))
  have hR0 : 4 * d 0 ≤ R.sideCard 0 := by simpa [baseD, d] using hR 0
  let Q₀ := shrinkCoord 0 (req 0) (hreq 0) R
  have hQ₀_card : Q₀.sideCard 0 = req 0 :=
    shrinkCoord_sideCard_self (hreq 0) (le_trans hreq_le_d (by omega))
  refine ⟨fun _ ↦ {Q₀}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi x _; obtain rfl : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    refine ⟨Q₀, Finset.mem_singleton_self Q₀, Q₀.lower 0 - x 0, fun k ↦ ?_⟩
    obtain rfl : k = 0 := Fin.ext (by omega)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasisVec_self, mul_one]
    have := Q₀.le 0; omega
  · intro i hi Q hQ; obtain rfl : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    rw [Finset.mem_singleton.mp hQ]
    exact ⟨shrinkCoord_toSet_subset 0 (req 0) (hreq 0) R, hQ₀_card ▸ le_rfl, hQ₀_card ▸ hreq_le_d⟩
  · intro _ _ Q₁ hQ₁ Q₂ hQ₂ hne
    rw [Finset.mem_singleton.mp hQ₁, Finset.mem_singleton.mp hQ₂] at hne; exact (hne rfl).elim
  · intro j i hi hji; obtain rfl : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    exact absurd hji (Fin.not_lt_zero j)
  · intro i hi Q hQ r; obtain rfl : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    obtain rfl : r = 0 := Fin.ext (by omega); rw [Finset.mem_singleton.mp hQ, hQ₀_card]
    simp only [Finset.Ioc_self, Finset.sum_empty, mul_zero, add_zero]; omega
  · intro i hi; obtain rfl : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    rw [show Finset.univ.filter (fun j : Fin 1 ↦ j ≤ 0) = {0} from by ext j; simp [Fin.ext_iff]]
    simp

/-- Base step $k = 0$ in dimension $n = m' + 2 \ge 2$. -/
private lemma strongZn_packages_base_succ {m' : ℕ} (req : Fin (m' + 2) → ℕ)
    (hreq : ∀ i : Fin (m' + 2), 1 ≤ req i) (R : GenIntRect (m' + 2))
    (hR : ∀ r : Fin (m' + 2),
      4 * strongZnNSeq (m' + 2) (m' + 1) * strongZnDSeq (m' + 2) (Finset.univ.sup req) 0 ≤
        R.sideCard r) :
    ∃ P : Fin (m' + 2) → Finset (GenIntRect (m' + 2)),
      strongZnPackageInv req (strongZnDSeq (m' + 2) (Finset.univ.sup req))
        (strongZnNSeq (m' + 2)) R 0 P := by
  classical
  let baseD := Finset.univ.sup req; let d := strongZnDSeq (m' + 2) baseD
  let N := strongZnNSeq (m' + 2)
  have hb : 1 ≤ baseD := le_trans (hreq 0) (Finset.le_sup (Finset.mem_univ (0 : Fin (m' + 2))))
  have hreq0 : req 0 ≤ d 0 :=
    le_trans (Finset.le_sup (Finset.mem_univ 0)) (le_of_lt (baseD_lt_strongZnDSeq (by omega) hb 0))
  have hd0_pos : 1 ≤ d 0 := one_le_strongZnDSeq (by omega) hb 0
  obtain ⟨S, hS_card, _, hS_union, hS_size⟩ :=
    exists_subdivide_genIntRect_le (k := 4) (by omega) (R.dropCoord 0)
  have hS_sub : ∀ p ∈ S, p.toSet ⊆ (R.dropCoord 0).toSet :=
    fun p hp ↦ hS_union ▸ Set.subset_biUnion_of_mem hp
  have hR0_lem : 3 * d 0 * (2 * 0 + S.card + 1) ≤ R.sideCard 0 := by
    have h34 := three_mul_succ_strongZnNSeq_zero_le (n := m' + 2) (by omega)
    rw [strongZnNSeq_zero, show m' + 2 - 1 = m' + 1 from rfl] at h34
    have hR0 := hR 0; dsimp only [baseD, d, N] at hS_card hR0 ⊢; nlinarith
  obtain ⟨_, Qlift, _, _, _, _, hQlift_card, hQlift_sub, hQlift_img, hQlift_len, _,
      hQlift_sep, _, _⟩ :=
    lem_1directionmultiple hd0_pos (0 : Fin (m' + 2)) R S hS_sub Fin.elim0
      (fun j ↦ Fin.elim0 j) hR0_lem
  let P₀ : Finset (GenIntRect (m' + 2)) := Qlift.image (shrinkCoord 0 (req 0) (hreq 0))
  let P : Fin (m' + 2) → Finset (GenIntRect (m' + 2)) := fun j ↦ if j = 0 then P₀ else ∅
  have hP0 : P 0 = P₀ := by simp [P]
  have hq_card : ∀ q ∈ Qlift, req 0 ≤ q.sideCard 0 := fun q hq ↦ by
    have := hQlift_len q hq; have := q.sideCard_eq_sideLen_add_one 0; omega
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi x hxR; obtain rfl : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    have hdrop : dropCoord 0 x ∈ (R.dropCoord 0).toSet := fun j ↦ hxR (Fin.succ j)
    rw [← hS_union] at hdrop; obtain ⟨p, hpS, hx_p⟩ := Set.mem_iUnion₂.mp hdrop
    rw [← hQlift_img] at hpS; obtain ⟨q, hq_mem, hq_eq⟩ := Finset.mem_image.mp hpS
    refine ⟨shrinkCoord 0 (req 0) (hreq 0) q, hP0 ▸ Finset.mem_image_of_mem _ hq_mem,
      exists_shift_mem_of_dropCoord_mem (by simpa [shrinkCoord_dropCoord, hq_eq] using hx_p)⟩
  · intro i hi Q hQ; obtain rfl : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    rw [hP0] at hQ; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hQ
    refine ⟨(shrinkCoord_toSet_subset 0 (req 0) (hreq 0) q).trans (hQlift_sub q hq), ?_⟩
    rw [shrinkCoord_sideCard_self (hreq 0) (hq_card q hq)]; exact ⟨le_rfl, hreq0⟩
  · intro i hi Q₁ hQ₁ Q₂ hQ₂ hne; obtain rfl : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    rw [hP0] at hQ₁ hQ₂; obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hQ₁
    obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hQ₂
    exact (hQlift_sep q₁ hq₁ q₂ hq₂ (fun h ↦ hne (by rw [h]))).trans
      (setLInfDist_mono (shrinkCoord_toSet_subset 0 (req 0) (hreq 0) q₁)
        (shrinkCoord_toSet_subset 0 (req 0) (hreq 0) q₂))
  · intro j i hi hji; obtain rfl : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    exact absurd hji (Fin.not_lt_zero j)
  · intro i hi Q hQ r; obtain rfl : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    rw [hP0] at hQ; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hQ
    have hwide : (shrinkCoord 0 (req 0) (hreq 0) q).sideCard r ≤
        R.sideCard r / 4 + 1 + 4 * ∑ s ∈ Finset.Ioc 0 0, d s := by
      simp only [Finset.Ioc_self, Finset.sum_empty, mul_zero, add_zero]
      refine Fin.cases ?_ (fun j ↦ ?_) r
      · rw [shrinkCoord_sideCard_self (hreq 0) (hq_card q hq)]
        have hN1 := one_le_strongZnNSeq (m' + 2) (m' + 1); have := hR 0
        have hR0 : 4 * d 0 ≤ R.sideCard 0 := by nlinarith
        omega
      · rw [shrinkCoord_sideCard_ne (Fin.succ_ne_zero j) (req 0) (hreq 0) q]
        simpa using (hS_size (q.dropCoord 0) (hQlift_img ▸ Finset.mem_image_of_mem _ hq) j).2
    exact ⟨hwide, sideCard_half_of_widening (by omega) hb 0 r (hR r) hwide⟩
  · intro i hi; obtain rfl : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    rw [show Finset.univ.filter (fun j : Fin (m' + 2) ↦ j ≤ 0) = {0} from by ext j; simp,
      Finset.singleton_biUnion, hP0]
    exact Finset.card_image_le.trans (hQlift_card.symm ▸ (by simpa [N] using hS_card))

/-- Cardinality, membership, and $(6 d_i)$-separation of previous-round packages `Qprev`. -/
private lemma strongZn_step_Qprev_facts {m k : ℕ} (hk : k + 1 < m + 1)
    (req : Fin (m + 1) → ℕ) (N : ℕ → ℕ) (R : GenIntRect (m + 1))
    (P : Fin (m + 1) → Finset (GenIntRect (m + 1)))
    (hP : strongZnPackageInv req (strongZnDSeq (m + 1) (Finset.univ.sup req)) N R k P) :
    let d := strongZnDSeq (m + 1) (Finset.univ.sup req)
    let i : Fin (m + 1) := ⟨k + 1, hk⟩
    let ik : Fin (m + 1) := ⟨k, by omega⟩
    let Qprev := (Finset.univ.filter fun j : Fin (m + 1) ↦ j < i).biUnion P
    Qprev.card ≤ N k ∧
    (∀ p ∈ Qprev, ∃ j : Fin (m + 1), j ≤ ik ∧ p ∈ P j) ∧
    (∀ p₁ ∈ Qprev, ∀ p₂ ∈ Qprev, p₁ ≠ p₂ →
      ((6 * d i : ℕ) : ℕ∞) ≤ setLInfDist p₁.toSet p₂.toSet) := by
  intro d i ik Qprev
  have hfilt : (Finset.univ.filter fun j : Fin (m + 1) ↦ j < i) =
      (Finset.univ.filter fun j : Fin (m + 1) ↦ j ≤ ik) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, i, ik]
    omega
  have hcard : Qprev.card ≤ N k := by
    dsimp only [Qprev]; rw [hfilt]; exact hP.2.2.2.2.2 ik le_rfl
  have hmem : ∀ p ∈ Qprev, ∃ j : Fin (m + 1), j ≤ ik ∧ p ∈ P j := fun p hp ↦ by
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
    have hlt := (Finset.mem_filter.mp hj).2
    simp only [Fin.lt_def, i] at hlt; exact ⟨j, Fin.le_def.mpr (show j.val ≤ k by omega), hpj⟩
  refine ⟨hcard, hmem, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_⟩
  obtain ⟨j₁, hj₁, hp₁j₁⟩ := hmem p₁ hp₁; obtain ⟨j₂, hj₂, hp₂j₂⟩ := hmem p₂ hp₂
  have h6 : ∀ j : Fin (m + 1), j < i → ((6 * d i : ℕ) : ℕ∞) ≤ d j := fun j hji ↦ by
    have := six_mul_strongZnDSeq_le (baseD := Finset.univ.sup req) hji
    exact_mod_cast (by nlinarith : 6 * d i ≤ d j)
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · rw [setLInfDist_symm]
    exact (h6 j₂ (Fin.mk_lt_mk.mpr (Nat.lt_succ_of_le hj₂))).trans
      (hP.2.2.2.1 j₁ j₂ hj₂ hlt p₁ hp₁j₁ p₂ hp₂j₂)
  · exact (h6 j₁ (Fin.mk_lt_mk.mpr (Nat.lt_succ_of_le hj₁))).trans
      (hP.2.2.1 j₁ hj₁ p₁ hp₁j₁ p₂ hp₂j₂ hne)
  · exact (h6 j₁ (Fin.mk_lt_mk.mpr (Nat.lt_succ_of_le hj₁))).trans
      (hP.2.2.2.1 j₂ j₁ hj₁ hgt p₂ hp₂j₂ p₁ hp₁j₁)

/-- Monotonicity of `∑ s ∈ Ioc 0 j, d s` when adding `d i` for `j < i`. -/
private lemma strongZn_step_Ioc_add_le {m baseD : ℕ} (d : Fin (m + 1) → ℕ)
    (hd : d = strongZnDSeq (m + 1) baseD) {j i : Fin (m + 1)} (hji : j < i) :
    ∑ s ∈ Finset.Ioc 0 j, d s + d i ≤ ∑ s ∈ Finset.Ioc 0 i, d s := by
  subst hd
  have hsub : Finset.Ioc 0 j ⊆ Finset.Ioc 0 i := fun s hs ↦
    Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hs).1, (Finset.mem_Ioc.mp hs).2.trans hji.le⟩
  have hi_not : i ∉ Finset.Ioc 0 j := fun h ↦
    absurd ((Finset.mem_Ioc.mp h).2.trans_lt hji) (lt_irrefl _)
  have hdisj : insert i (Finset.Ioc 0 j) ⊆ Finset.Ioc 0 i := fun s hs ↦ by
    rcases Finset.mem_insert.mp hs with rfl | h
    · exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt (Fin.zero_le j) hji, le_rfl⟩
    · exact hsub h
  rw [add_comm, ← Finset.sum_insert hi_not]
  exact Finset.sum_le_sum_of_subset hdisj

/-- Triangle-inequality bridge: `(2 D)`-balls around `(6 D)`-separated points are `D`-separated. -/
private lemma strongZn_step_tri_sep {n D : ℕ} {x₁ x₂ y₁ y₂ : Fin n → ℤ}
    (h1 : intLInfDist x₁ y₁ ≤ 2 * D) (h2 : intLInfDist x₂ y₂ ≤ 2 * D)
    (h6 : 6 * D ≤ intLInfDist y₁ y₂) : D ≤ intLInfDist x₁ x₂ := by
  have t1 := intLInfDist_triangle y₁ x₁ y₂; rw [intLInfDist_comm y₁ x₁] at t1
  have t2 := intLInfDist_triangle x₁ x₂ y₂; omega

/-- Widening bound along coordinate `i` for a shrunk lifted package or avoiding subrectangle. -/
private lemma strongZn_step_widening {m k : ℕ} (hk : k + 1 < m + 1) {req : Fin (m + 1) → ℕ}
    {R : GenIntRect (m + 1)} (hR : 4 * strongZnNSeq (m + 1) m *
      strongZnDSeq (m + 1) (Finset.univ.sup req) 0 ≤ R.sideCard ⟨k + 1, hk⟩)
    (q_side_i : ℕ) (hq_i : q_side_i ≤ strongZnDSeq (m + 1) (Finset.univ.sup req) ⟨k + 1, hk⟩) :
    q_side_i ≤ R.sideCard ⟨k + 1, hk⟩ / 4 + 1 +
      4 * ∑ s ∈ Finset.Ioc 0 ⟨k + 1, hk⟩,
        strongZnDSeq (m + 1) (Finset.univ.sup req) s := by
  have hdi_le : strongZnDSeq (m + 1) (Finset.univ.sup req) ⟨k + 1, hk⟩ ≤
      strongZnDSeq (m + 1) (Finset.univ.sup req) 0 := strongZnDSeq_anti (Fin.zero_le _)
  have hN := one_le_strongZnNSeq (m + 1) m
  have hRd : 4 * strongZnDSeq (m + 1) (Finset.univ.sup req) 0 ≤ R.sideCard ⟨k + 1, hk⟩ := by
    nlinarith
  omega

/-- Separation of shrunk lifted packages `shrinkCoord q₀` from previous packages `p`. -/
private lemma strongZn_step_Rnew_prev_sep {m D r : ℕ} (hr : 1 ≤ r) (i : Fin (m + 1))
    {R P R_P q₀ : GenIntRect (m + 1)} {Sproj Ssub : Finset (GenIntRect m)}
    (hSsub_union : (⋃ U ∈ Ssub, U.toSet) = (R.dropCoord i).toSet \ ⋃ T ∈ Sproj, T.toSet)
    (hdrop_mem : q₀.dropCoord i ∈ Ssub) (hRp_mem : R_P.dropCoord i ∈ Sproj)
    (hq₀_sub : q₀.toSet ⊆ R.toSet)
    (hRP_eq : ∀ k : Fin (m + 1), k ≠ i →
      R_P.lower k = max (R.lower k) (P.lower k - 2 * (D : ℤ)) ∧
      R_P.upper k = min (R.upper k) (P.upper k + 2 * (D : ℤ))) :
    (D : ℕ∞) ≤ setLInfDist (shrinkCoord i r hr q₀).toSet P.toSet := by
  have hdisj : Disjoint (q₀.dropCoord i).toSet (R_P.dropCoord i).toSet := by
    rw [Set.disjoint_left]; intro y hyq hyRp
    have h1 : y ∈ ⋃ U ∈ Ssub, U.toSet := Set.mem_biUnion hdrop_mem hyq
    rw [hSsub_union] at h1; exact h1.2 (Set.mem_biUnion hRp_mem hyRp)
  have h2d := le_setLInfDist_of_disjoint_dropCoord i hq₀_sub hRP_eq hdisj
  have hmono := setLInfDist_mono (shrinkCoord_toSet_subset i r hr q₀) Set.Subset.rfl (B₂ := P.toSet)
  have hle : (D : ℕ∞) ≤ ((2 * D : ℕ) : ℕ∞) := by exact_mod_cast (by omega : D ≤ 2 * D)
  exact hle.trans (h2d.trans hmono)

/-- Inductive step package construction for direction `i = k + 1`. -/
private lemma strongZn_step_avoid_and_lift {m k : ℕ} (hk : k + 1 < m + 1)
    (req : Fin (m + 1) → ℕ) (hreq : ∀ i : Fin (m + 1), 1 ≤ req i) (R : GenIntRect (m + 1))
    (hR : ∀ r : Fin (m + 1),
      4 * strongZnNSeq (m + 1) m * strongZnDSeq (m + 1) (Finset.univ.sup req) 0 ≤ R.sideCard r)
    (P : Fin (m + 1) → Finset (GenIntRect (m + 1)))
    (hP : strongZnPackageInv req (strongZnDSeq (m + 1) (Finset.univ.sup req))
      (strongZnNSeq (m + 1)) R k P) :
    let d := strongZnDSeq (m + 1) (Finset.univ.sup req)
    let N := strongZnNSeq (m + 1)
    let i : Fin (m + 1) := ⟨k + 1, hk⟩
    let Qprev := (Finset.univ.filter fun j : Fin (m + 1) ↦ j < i).biUnion P
    ∃ Pnew : Finset (GenIntRect (m + 1)),
      Pnew.card ≤ 4 ^ m * (2 * N k + 1) ^ m + N k ∧ Qprev.card ≤ N k ∧
      (∀ x ∈ R.toSet, ∃ Q ∈ Pnew, ∃ a : ℤ, x + a • stdBasisVec (m + 1) i ∈ Q.toSet) ∧
      (∀ Q ∈ Pnew, Q.toSet ⊆ R.toSet ∧ req i ≤ Q.sideCard i ∧ Q.sideCard i ≤ d i) ∧
      (∀ Q₁ ∈ Pnew, ∀ Q₂ ∈ Pnew, Q₁ ≠ Q₂ → (d i : ℕ∞) ≤ setLInfDist Q₁.toSet Q₂.toSet) ∧
      (∀ Q ∈ Pnew, ∀ p ∈ Qprev, (d i : ℕ∞) ≤ setLInfDist Q.toSet p.toSet) ∧
      (∀ Q ∈ Pnew, ∀ r : Fin (m + 1),
        Q.sideCard r ≤ R.sideCard r / 4 + 1 + 4 * ∑ s ∈ Finset.Ioc 0 i, d s) := by
  classical
  let baseD := Finset.univ.sup req; let d := strongZnDSeq (m + 1) baseD
  let N := strongZnNSeq (m + 1); let i : Fin (m + 1) := ⟨k + 1, hk⟩
  have hb : 1 ≤ baseD := le_trans (hreq 0) (Finset.le_sup (Finset.mem_univ (0 : Fin (m + 1))))
  have hreq_le_d : req i ≤ d i :=
    le_trans (Finset.le_sup (Finset.mem_univ _)) (le_of_lt (baseD_lt_strongZnDSeq (by omega) hb _))
  have hdi_pos : 1 ≤ d i := one_le_strongZnDSeq (by omega) hb i
  let Qprev := (Finset.univ.filter fun j : Fin (m + 1) ↦ j < i).biUnion P
  obtain ⟨hQprev_card, hQprev_mem, hQprev_sep⟩ := strongZn_step_Qprev_facts hk req N R P hP
  have hdi_le_d0 : d i ≤ d 0 := strongZnDSeq_anti (Fin.zero_le i)
  have hRp_ex (p : Qprev) :=
    let ⟨j, hj, hpj⟩ := hQprev_mem p.1 p.2
    have hRlarge : 8 * d i ≤ R.sideCard i := by
      have hN := fortyfive_le_strongZnNSeq_pred (n := m + 1) (by omega)
      rw [Nat.add_sub_cancel] at hN
      calc 8 * d i ≤ 8 * d 0 := by omega
        _ ≤ 4 * N m * d 0 := by nlinarith
        _ ≤ R.sideCard i := hR i
    exists_avoiding_subrect (hreq i) hreq_le_d i R p.1
      (hP.2.1 j hj p.1 hpj).1 (hP.2.2.2.2.1 j hj p.1 hpj i).2 hRlarge
  let Rp : Qprev → GenIntRect (m + 1) := fun p ↦ (hRp_ex p).choose
  let Rspecial : Finset (GenIntRect (m + 1)) := Qprev.attach.image Rp
  let Sproj : Finset (GenIntRect m) := Qprev.attach.image fun p ↦ (Rp p).dropCoord i
  have hRspec_card : Rspecial.card ≤ N k :=
    (Finset.card_image_le.trans (by rw [Finset.card_attach])).trans hQprev_card
  obtain ⟨Ssub, hSsub_card, hSsub_union, hSsub_sub, hSsub_size⟩ :=
    exists_complement_subdiv i R Sproj
      ((Finset.card_image_le.trans (by rw [Finset.card_attach])).trans hQprev_card)
  let eSpec := Rspecial.equivFin.symm
  let J : Fin Rspecial.card → ℤ × ℤ := fun t ↦ ((eSpec t).1.lower i, (eSpec t).1.upper i)
  have hJ : ∀ t : Fin Rspecial.card, (J t).2 - (J t).1 ≤ (d i : ℤ) := fun t ↦ by
    obtain ⟨p, _, hp_eq⟩ := Finset.mem_image.mp (eSpec t).2
    have hcard := (hRp_ex p).choose_spec.2.2.2.2.2.1
    have hnat := (hRp_ex p).choose.natCast_sideCard i
    dsimp only [J, Rp, baseD, d, i] at *; rw [← hp_eq]; omega
  have hRi_lem : 3 * d i * (2 * Rspecial.card + Ssub.card + 1) ≤ R.sideCard i := by
    have hsum : 2 * Rspecial.card + Ssub.card + 1 ≤ N (k + 1) := by
      have h1 : Ssub.card ≤ 4 ^ m * (2 * N k + 1) ^ m := hSsub_card
      dsimp only [N] at h1 hRspec_card ⊢; rw [strongZnNSeq_succ, Nat.add_sub_cancel]; omega
    have hNle := strongZnNSeq_mono (m + 1) (show k + 1 ≤ m by omega)
    have hR_i := hR i; dsimp only [baseD, d, N] at *; nlinarith
  obtain ⟨_, Qlift, _, _, _, _, hQlift_card, hQlift_sub, hQlift_img, hQlift_len, _,
      hQlift_sep, _, hQlift_avoid⟩ := lem_1directionmultiple hdi_pos i R Ssub hSsub_sub J hJ hRi_lem
  let Rnew : Finset (GenIntRect (m + 1)) := Qlift.image (shrinkCoord i (req i) (hreq i))
  have hRnew_card_lt : ∀ q ∈ Qlift, req i ≤ q.sideCard i := fun q hq ↦ by
    have hlen := hQlift_len q hq; have hsc := q.sideCard_eq_sideLen_add_one i
    dsimp only [baseD, d, i] at *; omega
  have hRnew_Rspec : ∀ q₁ ∈ Rnew, ∀ q₂ ∈ Rspecial,
      (d i : ℕ∞) ≤ setLInfDist q₁.toSet q₂.toSet := fun q₁ hq₁ q₂ hq₂ ↦ by
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq₁
    exact (hQlift_avoid q₀ hq₀ q₂ fun t ht ↦ ⟨eSpec.symm ⟨q₂, hq₂⟩, by simpa [J] using ht⟩).trans
      (setLInfDist_mono (shrinkCoord_toSet_subset i (req i) (hreq i) q₀) Set.Subset.rfl)
  refine ⟨Rnew ∪ Rspecial, ?_, hQprev_card, ?_, ?_, ?_, ?_, ?_⟩
  · have hcu := Finset.card_union_le Rnew Rspecial
    have hci : Rnew.card ≤ Qlift.card := Finset.card_image_le
    dsimp only [N] at hSsub_card hRspec_card ⊢; omega
  · intro x hxR; let y := dropCoord i x
    have hyR : y ∈ (R.dropCoord i).toSet := fun t ↦ hxR (i.succAbove t)
    by_cases hyS : y ∈ ⋃ T ∈ Sproj, T.toSet
    · obtain ⟨T, hT, hyT⟩ := Set.mem_iUnion₂.mp hyS
      obtain ⟨p, _, hp_eq⟩ := Finset.mem_image.mp hT
      exact ⟨Rp p, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ p)),
        exists_shift_mem_of_dropCoord_mem (hp_eq ▸ hyT)⟩
    · have hy_diff : y ∈ (R.dropCoord i).toSet \ ⋃ T ∈ Sproj, T.toSet := ⟨hyR, hyS⟩
      rw [← hSsub_union] at hy_diff; obtain ⟨U, hU, hyU⟩ := Set.mem_iUnion₂.mp hy_diff
      rw [← hQlift_img] at hU; obtain ⟨q₀, hq₀, hq₀_eq⟩ := Finset.mem_image.mp hU
      exact ⟨shrinkCoord i (req i) (hreq i) q₀, Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hq₀), exists_shift_mem_of_dropCoord_mem
          (by simpa [y, i, shrinkCoord_dropCoord, hq₀_eq] using hyU)⟩
  · intro Q hQ; rcases Finset.mem_union.mp hQ with hnew | hspec
    · obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hnew
      refine ⟨(shrinkCoord_toSet_subset i (req i) (hreq i) q₀).trans (hQlift_sub q₀ hq₀), ?_⟩
      rw [shrinkCoord_sideCard_self (hreq i) (hRnew_card_lt q₀ hq₀)]; exact ⟨le_rfl, hreq_le_d⟩
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hspec
      have hs := (hRp_ex p).choose_spec; exact ⟨hs.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    rcases Finset.mem_union.mp hQ₁ with h1 | h1 <;> rcases Finset.mem_union.mp hQ₂ with h2 | h2
    · obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp h2
      exact (hQlift_sep q₁ hq₁ q₂ hq₂ (fun h ↦ hne (by rw [h]))).trans
        (setLInfDist_mono (shrinkCoord_toSet_subset i (req i) (hreq i) q₁)
          (shrinkCoord_toSet_subset i (req i) (hreq i) q₂))
    · exact hRnew_Rspec Q₁ h1 Q₂ h2
    · rw [setLInfDist_symm]; exact hRnew_Rspec Q₂ h2 Q₁ h1
    · obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp h2
      rw [le_setLInfDist_iff]; intro x₁ hx₁ x₂ hx₂
      obtain ⟨y₁, hy₁, hd1⟩ := (hRp_ex p₁).choose_spec.2.2.1 x₁ hx₁
      obtain ⟨y₂, hy₂, hd2⟩ := (hRp_ex p₂).choose_spec.2.2.1 x₂ hx₂
      have h6 := le_setLInfDist_iff.mp (hQprev_sep p₁.1 p₁.2 p₂.1 p₂.2
        (fun h ↦ hne (congrArg Rp (Subtype.ext h)))) y₁ hy₁ y₂ hy₂
      dsimp only [baseD, d, i] at hd1 hd2 h6 ⊢; exact strongZn_step_tri_sep hd1 hd2 h6
  · intro Q hQ p hp; rcases Finset.mem_union.mp hQ with hnew | hspec
    · obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hnew
      exact strongZn_step_Rnew_prev_sep (hreq i) i hSsub_union
        (hQlift_img ▸ Finset.mem_image_of_mem _ hq₀)
        (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
        (hQlift_sub q₀ hq₀) (hRp_ex ⟨p, hp⟩).choose_spec.2.2.2.1
    · obtain ⟨p', _, rfl⟩ := Finset.mem_image.mp hspec
      by_cases hpp : p'.1 = p
      · subst hpp; exact (hRp_ex p').choose_spec.2.2.2.2.2.2.2
      · rw [le_setLInfDist_iff]; intro x hx y hy
        obtain ⟨y', hy', hdist1⟩ := (hRp_ex p').choose_spec.2.2.1 x hx
        have h6 := le_setLInfDist_iff.mp (hQprev_sep p'.1 p'.2 p hp hpp) y' hy' y hy
        dsimp only [baseD, d, i] at hdist1 h6 ⊢; exact strongZn_step_tri_sep hdist1 (by simp) h6
  · intro Q hQ r; rcases Finset.mem_union.mp hQ with hnew | hspec
    · obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hnew
      by_cases hri : r = i
      · rw [hri, shrinkCoord_sideCard_self (hreq i) (hRnew_card_lt q₀ hq₀)]
        exact strongZn_step_widening hk (hR i) (req i) hreq_le_d
      · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hri; subst ht
        rw [shrinkCoord_sideCard_ne hri (req i) (hreq i) q₀]
        have hsz := hSsub_size (q₀.dropCoord i) (hQlift_img ▸ Finset.mem_image_of_mem _ hq₀) t
        simp only [GenIntRect.sideCard_dropCoord] at hsz; omega
    · obtain ⟨⟨p, hp⟩, _, rfl⟩ := Finset.mem_image.mp hspec
      obtain ⟨j₀, hj₀, hpj₀⟩ := hQprev_mem p hp; have hs := (hRp_ex ⟨p, hp⟩).choose_spec
      by_cases hri : r = i
      · rw [hri]; exact strongZn_step_widening hk (hR i) _ hs.2.2.2.2.2.1
      · have hsum_le := strongZn_step_Ioc_add_le d rfl
          (show j₀ < i from Fin.mk_lt_mk.mpr (Nat.lt_succ_of_le (Fin.le_def.mp hj₀)))
        have hRp_sz := hs.2.2.2.2.2.2.1 r hri; have hp_sz := (hP.2.2.2.2.1 j₀ hj₀ p hpj₀ r).1
        dsimp only [baseD, d, i, Rp] at *; omega

/-- Inductive step $k \to k + 1$ for `exists_strongZn_packages`. -/
private lemma strongZn_packages_step {m k : ℕ} (hk : k + 1 < m + 1)
    (req : Fin (m + 1) → ℕ) (hreq : ∀ i : Fin (m + 1), 1 ≤ req i) (R : GenIntRect (m + 1))
    (hR : ∀ r : Fin (m + 1),
      4 * strongZnNSeq (m + 1) m * strongZnDSeq (m + 1) (Finset.univ.sup req) 0 ≤ R.sideCard r)
    (P : Fin (m + 1) → Finset (GenIntRect (m + 1)))
    (hP : strongZnPackageInv req (strongZnDSeq (m + 1) (Finset.univ.sup req))
      (strongZnNSeq (m + 1)) R k P) :
    ∃ P' : Fin (m + 1) → Finset (GenIntRect (m + 1)),
      strongZnPackageInv req (strongZnDSeq (m + 1) (Finset.univ.sup req))
        (strongZnNSeq (m + 1)) R (k + 1) P' := by
  classical
  have hm : 1 ≤ m := by omega
  have hb : 1 ≤ Finset.univ.sup req :=
    le_trans (hreq 0) (Finset.le_sup (Finset.mem_univ (0 : Fin (m + 1))))
  let i : Fin (m + 1) := ⟨k + 1, hk⟩
  let Qprev := (Finset.univ.filter fun j : Fin (m + 1) ↦ j < i).biUnion P
  obtain ⟨Pnew, hPnew_card, hQprev_card, hcov, hsub, hsep_same, hsep_prev, hwide_new⟩ :=
    strongZn_step_avoid_and_lift hk req hreq R hR P hP
  let P' := Function.update P i Pnew
  have hP'_eq : ∀ j : Fin (m + 1), j.val ≤ k → P' j = P j := fun j hj ↦ by
    dsimp only [P']; rw [Function.update_of_ne]
    intro heq; have hv := congrArg Fin.val heq; simp [i] at hv; omega
  have hP'_i : P' i = Pnew := Function.update_self i Pnew P
  refine ⟨P', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj x hxR; rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · rw [hP'_eq j (by omega)]; exact hP.1 j (by omega) x hxR
    · obtain rfl : j = i := Fin.ext heq; exact hP'_i ▸ hcov x hxR
  · intro j hj Q hQ; rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · rw [hP'_eq j (by omega)] at hQ; exact hP.2.1 j (by omega) Q hQ
    · obtain rfl : j = i := Fin.ext heq; exact hsub Q (hP'_i ▸ hQ)
  · intro j hj Q₁ hQ₁ Q₂ hQ₂ hne; rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · rw [hP'_eq j (by omega)] at hQ₁ hQ₂; exact hP.2.2.1 j (by omega) Q₁ hQ₁ Q₂ hQ₂ hne
    · obtain rfl : j = i := Fin.ext heq; exact hsep_same Q₁ (hP'_i ▸ hQ₁) Q₂ (hP'_i ▸ hQ₂) hne
  · intro j₁ j₂ hj₂ hjlt Q₁ hQ₁ Q₂ hQ₂
    rw [hP'_eq j₁ (by have : j₁.val < j₂.val := hjlt; omega)] at hQ₁
    rcases Nat.lt_or_eq_of_le hj₂ with hlt | heq
    · rw [hP'_eq j₂ (by omega)] at hQ₂; exact hP.2.2.2.1 j₁ j₂ (by omega) hjlt Q₁ hQ₁ Q₂ hQ₂
    · obtain rfl : j₂ = i := Fin.ext heq
      exact hsep_prev Q₂ (hP'_i ▸ hQ₂) Q₁ (Finset.mem_biUnion.mpr
        ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩, hQ₁⟩)
  · intro j hj Q hQ r; rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · rw [hP'_eq j (by omega)] at hQ; exact hP.2.2.2.2.1 j (by omega) Q hQ r
    · obtain rfl : j = i := Fin.ext heq; rw [hP'_i] at hQ
      exact ⟨hwide_new Q hQ r, sideCard_half_of_widening hm hb i r (hR r) (hwide_new Q hQ r)⟩
  · intro j hj; rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · rw [Finset.biUnion_congr rfl fun u hu ↦
        hP'_eq u (by have : u.val ≤ j.val := (Finset.mem_filter.mp hu).2; omega)]
      exact hP.2.2.2.2.2 j (by omega)
    · obtain rfl : j = i := Fin.ext heq
      have hsplit : (Finset.univ.filter fun t : Fin (m + 1) ↦ t ≤ i).biUnion P' ⊆
          Pnew ∪ Qprev := fun Q hQ ↦ by
        obtain ⟨t, ht, hQt⟩ := Finset.mem_biUnion.mp hQ
        rcases eq_or_lt_of_le (Finset.mem_filter.mp ht).2 with rfl | hlt
        · exact Finset.mem_union_left _ (hP'_i ▸ hQt)
        · rw [hP'_eq t (by have : t.val < i.val := hlt; simp [i] at this; omega)] at hQt
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hQt⟩)
      refine (Finset.card_le_card hsplit).trans ?_
      dsimp only [Qprev, i] at hQprev_card ⊢; rw [strongZnNSeq_succ, Nat.add_sub_cancel]
      exact (Finset.card_union_le _ _).trans (by omega)

/-- Parameterized inductive package theorem in $\mathbb{Z}^n$: given $n \ge 1$ and arbitrary
per-direction cardinality requirements $\mathrm{req}_i \ge 1$, for every generalized
$n$-dimensional rectangle $R$ whose side cardinalities are all at least
$D_0 = 4 N_{n-1} d_0$ (with $\mathrm{baseD} = \sup_i \mathrm{req}_i$ and
$d = \mathrm{strongZnDSeq}\,n\,\mathrm{baseD}$), there exist package collections
$\mathcal{P}_0, \dots, \mathcal{P}_{n-1}$ satisfying coverage, target side-cardinality bounds,
intra-round and inter-round separation, the half-side widening invariant, and the count bound
$|\bigcup_{j \le i} \mathcal{P}_j| \le N_i$. -/
theorem exists_strongZn_packages {n : ℕ} (hn : 1 ≤ n) (req : Fin n → ℕ)
    (hreq : ∀ i : Fin n, 1 ≤ req i) :
    let baseD := Finset.univ.sup req
    let d := strongZnDSeq n baseD
    let N := strongZnNSeq n
    let D₀ := 4 * N (n - 1) * d ⟨0, hn⟩
    ∀ R : GenIntRect n, (∀ j : Fin n, D₀ ≤ R.sideCard j) →
      ∃ P : Fin n → Finset (GenIntRect n),
        (∀ i : Fin n, ∀ x ∈ R.toSet,
          ∃ Q ∈ P i, ∃ a : ℤ, x + a • stdBasisVec n i ∈ Q.toSet) ∧
        (∀ i : Fin n, ∀ Q ∈ P i,
          Q.toSet ⊆ R.toSet ∧ req i ≤ Q.sideCard i ∧ Q.sideCard i ≤ d i) ∧
        (∀ i : Fin n, ∀ Q₁ ∈ P i, ∀ Q₂ ∈ P i, Q₁ ≠ Q₂ →
          (d i : ℕ∞) ≤ setLInfDist Q₁.toSet Q₂.toSet) ∧
        (∀ j i : Fin n, j < i → ∀ Q₁ ∈ P j, ∀ Q₂ ∈ P i,
          (d i : ℕ∞) ≤ setLInfDist Q₂.toSet Q₁.toSet) ∧
        (∀ i : Fin n, ∀ Q ∈ P i, ∀ r : Fin n,
          Q.sideCard r ≤ R.sideCard r / 4 + 1 + 4 * ∑ s ∈ Finset.Ioc ⟨0, hn⟩ i, d s ∧
          Q.sideCard r ≤ R.sideCard r / 2) ∧
        (∀ i : Fin n,
          ((Finset.univ.filter fun j : Fin n ↦ j ≤ i).biUnion P).card ≤ N i.val) := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m =>
    intro baseD d N D₀ R hR
    have hind : ∀ k : ℕ, k < m + 1 →
        ∃ P : Fin (m + 1) → Finset (GenIntRect (m + 1)), strongZnPackageInv req d N R k P := by
      intro k; induction k with
      | zero => intro _; cases m with
        | zero => exact strongZn_packages_base_one req hreq R hR
        | succ m' => exact strongZn_packages_base_succ req hreq R hR
      | succ k ih => intro hk; obtain ⟨P, hP⟩ := ih (by omega)
                     exact strongZn_packages_step hk req hreq R hR P hP
    obtain ⟨P, hP⟩ := hind m (Nat.lt_succ_self m)
    exact ⟨P, fun i ↦ hP.1 i (Nat.le_of_lt_succ i.isLt),
      fun i ↦ hP.2.1 i (Nat.le_of_lt_succ i.isLt),
      fun i ↦ hP.2.2.1 i (Nat.le_of_lt_succ i.isLt),
      fun j i hji ↦ hP.2.2.2.1 j i (Nat.le_of_lt_succ i.isLt) hji,
      fun i ↦ hP.2.2.2.2.1 i (Nat.le_of_lt_succ i.isLt),
      fun i ↦ hP.2.2.2.2.2 i (Nat.le_of_lt_succ i.isLt)⟩

end ParameterizedPackages

section StrongZnTheorem

/-- Strong marker theorem in $\mathbb{Z}^n$ (cardinality version): for all $n, d_0 \ge 1$, there
exists $D_0 \ge 1$ such that every generalized $n$-dimensional integer rectangle $R$ with
`R.sideCard j ≥ D₀` in every coordinate $j$ contains a $d_0$-separated finite marker set $M$
meeting every line through $R$ parallel to any standard basis vector $\mathbf{e}_i$. -/
theorem thm_strongZn {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ R : GenIntRect n, (∀ j : Fin n, D₀ ≤ R.sideCard j) →
      ∃ M : Finset (Fin n → ℤ),
        (M : Set (Fin n → ℤ)) ⊆ R.toSet ∧
        (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d₀ ≤ intLInfDist x y) ∧
        (∀ i : Fin n, ∀ x ∈ R.toSet, ∃ a : ℤ, x + a • stdBasisVec n i ∈ M) := by
  classical
  let req : Fin n → ℕ := fun _ ↦ 2 * d₀ ^ n - d₀
  have hpow : d₀ ≤ d₀ ^ n := (pow_one d₀).symm.trans_le (Nat.pow_le_pow_right hd₀ hn)
  have hreq : ∀ i : Fin n, 1 ≤ req i := fun _ ↦ by dsimp only [req]; omega
  let baseD := Finset.univ.sup req; let d := strongZnDSeq n baseD
  let N := strongZnNSeq n; let D₀ := 4 * N (n - 1) * d ⟨0, hn⟩
  have hb : 1 ≤ baseD :=
    le_trans (hreq ⟨0, hn⟩) (Finset.le_sup (Finset.mem_univ (⟨0, hn⟩ : Fin n)))
  have hD₀ : 1 ≤ D₀ := by
    have := one_le_strongZnNSeq n (n - 1); have := one_le_strongZnDSeq hn hb ⟨0, hn⟩
    dsimp only [D₀]; nlinarith
  have hd₀_le_d : ∀ i : Fin n, d₀ ≤ d i := fun i ↦
    ((show d₀ ≤ req i by dsimp only [req]; omega).trans
      (Finset.le_sup (Finset.mem_univ i))).trans (baseD_lt_strongZnDSeq hn hb i).le
  refine ⟨D₀, hD₀, fun R hR ↦ ?_⟩
  obtain ⟨P, hcov, hsub, hsep_same, hsep_diff, _, _⟩ := exists_strongZn_packages hn req hreq R hR
  have hM_ex : ∀ (i : Fin n) (Q : P i), ∃ M_Q : Finset (Fin n → ℤ),
      (M_Q : Set (Fin n → ℤ)) ⊆ Q.1.toSet ∧
      (∀ x ∈ M_Q, ∀ y ∈ M_Q, x ≠ y → d₀ ≤ intLInfDist x y) ∧
      (∀ x ∈ Q.1.toSet, ∃ a : ℤ, x + a • stdBasisVec n i ∈ M_Q) :=
    fun i Q ↦ lem_1direction hd₀ i Q.1 (hsub i Q.1 Q.2).2.1
  let M_Q : (i : Fin n) → P i → Finset (Fin n → ℤ) := fun i Q ↦ (hM_ex i Q).choose
  let M := Finset.univ.biUnion fun i : Fin n ↦ (P i).attach.biUnion (M_Q i)
  refine ⟨M, ?_, ?_, ?_⟩
  · intro x hx; simp only [Finset.mem_coe, M, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_attach, Subtype.exists] at hx
    obtain ⟨i, Q, hQ, hxM⟩ := hx; exact (hsub i Q hQ).1 ((hM_ex i ⟨Q, hQ⟩).choose_spec.1 hxM)
  · intro x hx y hy hne
    simp only [M, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_attach,
      Subtype.exists] at hx hy
    obtain ⟨i₁, Q₁, hQ₁, hxM⟩ := hx; obtain ⟨i₂, Q₂, hQ₂, hyM⟩ := hy
    have hxQ := (hM_ex i₁ ⟨Q₁, hQ₁⟩).choose_spec.1 hxM
    have hyQ := (hM_ex i₂ ⟨Q₂, hQ₂⟩).choose_spec.1 hyM
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hsep := hsep_diff i₁ i₂ hlt Q₁ hQ₁ Q₂ hQ₂; rw [setLInfDist_symm] at hsep
      exact (hd₀_le_d i₂).trans (le_setLInfDist_iff.mp hsep x hxQ y hyQ)
    · by_cases hQQ : Q₁ = Q₂
      · subst hQQ; exact (hM_ex i₁ ⟨Q₁, hQ₁⟩).choose_spec.2.1 x hxM y hyM hne
      · exact (hd₀_le_d i₁).trans
          (le_setLInfDist_iff.mp (hsep_same i₁ Q₁ hQ₁ Q₂ hQ₂ hQQ) x hxQ y hyQ)
    · exact (hd₀_le_d i₁).trans
        (le_setLInfDist_iff.mp (hsep_diff i₂ i₁ hgt Q₂ hQ₂ Q₁ hQ₁) x hxQ y hyQ)
  · intro i x hxR; obtain ⟨Q, hQ, a, haQ⟩ := hcov i x hxR
    obtain ⟨b, hbM⟩ := (hM_ex i ⟨Q, hQ⟩).choose_spec.2.2 (x + a • stdBasisVec n i) haQ
    refine ⟨a + b, ?_⟩
    rw [show x + (a + b) • stdBasisVec n i = (x + a • stdBasisVec n i) + b • stdBasisVec n i from
      funext fun k ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_biUnion.mpr ⟨⟨Q, hQ⟩, Finset.mem_attach _ _, hbM⟩⟩

/-- Side-length form of `Arxiv250200598.thm_strongZn`: for all $n, d_0 \ge 1$, there exists
$D_0 \ge 1$ such that every $n$-dimensional rectangle $R$ with `R.sideLen j ≥ D₀` in every
direction $j$ contains a $d_0$-separated finite marker set $M \subseteq R$ hitting every
$\mathbf{e}_i$-line through $R$. -/
theorem thm_strongZn_of_sideLen {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ R : GenIntRect n, (∀ j : Fin n, D₀ ≤ R.sideLen j) →
      ∃ M : Finset (Fin n → ℤ),
        (M : Set (Fin n → ℤ)) ⊆ R.toSet ∧
        (∀ x ∈ M, ∀ y ∈ M, x ≠ y → d₀ ≤ intLInfDist x y) ∧
        (∀ i : Fin n, ∀ x ∈ R.toSet, ∃ a : ℤ, x + a • stdBasisVec n i ∈ M) := by
  obtain ⟨D₀, hD₀, hthm⟩ := thm_strongZn hn hd₀
  exact ⟨D₀, hD₀, fun R hR ↦ hthm R fun j ↦ by
    rw [GenIntRect.sideCard_eq_sideLen_add_one]; exact (hR j).trans (Nat.le_succ _)⟩

end StrongZnTheorem

section Witnesses

/-- Non-vacuity witness for `Arxiv250200598.thm_strongZn`: for $n = 2$ and $d_0 = 1$, on the
nondegenerate 2D square $R = [0, D_0] \times [0, D_0]$, there exists a $1$-separated marker set
$M \subseteq R$ of cardinality at least $2$ hitting every horizontal and vertical line through $R$.
-/
theorem exists_witness_thm_strongZn :
    ∃ (D₀ : ℕ) (R : GenIntRect 2) (M : Finset (Fin 2 → ℤ)),
      1 ≤ D₀ ∧ R.IsNondegen ∧ 2 ≤ M.card ∧
      (M : Set (Fin 2 → ℤ)) ⊆ R.toSet ∧
      (∀ x ∈ M, ∀ y ∈ M, x ≠ y → 1 ≤ intLInfDist x y) ∧
      (∀ i : Fin 2, ∀ x ∈ R.toSet, ∃ a : ℤ, x + a • stdBasisVec 2 i ∈ M) := by
  obtain ⟨D₀, hD₀, hthm⟩ := thm_strongZn (n := 2) (d₀ := 1) (by omega) (by omega)
  let R : GenIntRect 2 := ⟨fun _ ↦ 0, fun _ ↦ (D₀ : ℤ), fun _ ↦ by omega⟩
  have hRnd : R.IsNondegen := fun _ ↦ by dsimp only [R]; omega
  obtain ⟨M, hsub, hsep, hcov⟩ := hthm R fun j ↦ by
    rw [GenIntRect.sideCard_def]; dsimp only [R]; omega
  obtain ⟨a₀, ha₀⟩ := hcov 0 (fun _ ↦ 0) (fun _ ↦ by dsimp only [R]; omega)
  obtain ⟨a₁, ha₁⟩ := hcov 0 (fun j ↦ if j = 0 then 0 else 1) (fun j ↦ by
    dsimp only [R]; split_ifs <;> omega)
  have hpne : (fun _ ↦ 0) + a₀ • stdBasisVec 2 0 ≠
      (fun j ↦ if j = 0 then 0 else 1) + a₁ • stdBasisVec 2 0 := fun h ↦ by
    have := congr_fun h 1
    simp [stdBasisVec_ne (show (1 : Fin 2) ≠ 0 by decide)] at this
  exact ⟨D₀, R, M, hD₀, hRnd, Finset.one_lt_card.mpr ⟨_, ha₀, _, ha₁, hpne⟩, hsub, hsep, hcov⟩

end Witnesses

end Papers.arxiv_2502_00598

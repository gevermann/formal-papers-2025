module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystian Gajdzica, Bernhard Heim, Markus
   Neuhauser, "Log-Concavity and Log-Convexity of Restricted Infinite Products",
   arXiv:2509.11246, https://arxiv.org/abs/2509.11246v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.MaxPartProduct
public import Papers.arxiv_2509_11246.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases

/-!
# Extremal Part-Product Lemmata and Maximizer Classifications

This module formalizes the extremal composition lemmata and exact `maxSupportProduct`
classifications under standard Lean axioms, covering both infinite and finite allowed-part
supports $S = \mathbb{N}_{\ge 1} \setminus E$.

## Main declarations

- `Papers.arxiv_2509_11246.lt_maxSupportProduct_of_exists_two_mul_le`,
  `Papers.arxiv_2509_11246.lt_two_mul_of_mem_of_prod_eq_maxSupportProduct`: for $a_2 \ge 3$, no
  part $m \ge 2 a_2$ can occur in a maximizing $S$-composition.
- `Papers.arxiv_2509_11246.maxSupportProduct_eq_pow_of_gap`,
  `Papers.arxiv_2509_11246.prod_eq_maxSupportProduct_iff_perm_of_gap`,
  `Papers.arxiv_2509_11246.maxSupportProduct_eq_three_pow_of_mem_two_four_five`: closed form
  $M_E(n) = a_2^{\lfloor n / a_2 \rfloor}$ and permutation uniqueness when no part lies in
  $(a_2, 2 a_2)$, together with the $a_2 = 3$, $2, 4, 5 \in E$ specialization.
- `Papers.arxiv_2509_11246.mem_one_three_five_of_prod_eq_maxSupportProduct`,
  `Papers.arxiv_2509_11246.maxSupportProduct_of_one_three_five_mod_three_zero`,
  `Papers.arxiv_2509_11246.maxSupportProduct_of_one_three_five_mod_three_one`,
  `Papers.arxiv_2509_11246.maxSupportProduct_of_one_three_five_mod_three_two`: exact
  evaluations and maximizer characterizations for $1, 3, 5 \notin E$, $2, 4 \in E$.
- `Papers.arxiv_2509_11246.maxSupportProduct_eq_maxPartProduct_of_one_two_three`,
  `Papers.arxiv_2509_11246.prod_eq_maxSupportProduct_iff_of_one_two_three_four_mem`,
  `Papers.arxiv_2509_11246.prod_eq_maxSupportProduct_iff_of_one_two_three_four_notMem`,
  `Papers.arxiv_2509_11246.maxSupportProduct_eq_two_pow_of_three_five_mem`,
  `Papers.arxiv_2509_11246.prod_eq_maxSupportProduct_iff_of_two_four_notMem`,
  `Papers.arxiv_2509_11246.maxSupportProduct_of_one_two_five_notMem_three_mem`,
  `Papers.arxiv_2509_11246.prod_eq_maxSupportProduct_iff_of_three_four_mem_five_notMem`,
  `Papers.arxiv_2509_11246.prod_eq_maxSupportProduct_iff_of_three_four_five_mem`: complete
  $a_2 = 2$ classification across all four subcases.
- `Papers.arxiv_2509_11246.count_le_sub_one_of_prod_eq_maxSupportProduct`: multiplicity cap
  `K.count m ≤ a₂ - 1` for every part $m \neq a_2$ in a maximizer when $a_2 \ge 3$.
- `Papers.arxiv_2509_11246.maxSupportProduct_eq_of_succ_notMem`,
  `Papers.arxiv_2509_11246.prod_eq_maxSupportProduct_iff_perm_of_succ_notMem`: exact evaluation
  and permutation uniqueness for $a_2 = r \ge 3$, $a_3 = r + 1$, and
  $n \ge r (r - 1) (3 r - 1) / 2$.

## Source correspondence

Source file: `GHN14092025.tex`:
- Section 4.2--4.5 (lines 940--1038): `maxSupportProduct_of_one_two_five_notMem_three_mem`,
  `maxSupportProduct_eq_two_pow_of_three_five_mem`,
  `maxSupportProduct_of_one_three_five_mod_three_zero`,
  `maxSupportProduct_of_one_three_five_mod_three_one`,
  `maxSupportProduct_of_one_three_five_mod_three_two`,
  `maxSupportProduct_eq_three_pow_of_mem_two_four_five`.
- Section 6, Lemma 6.1:
  `lt_maxSupportProduct_of_exists_two_mul_le`,
  `lt_two_mul_of_mem_of_prod_eq_maxSupportProduct`.
- Section 6, Corollary 6.2:
  `maxSupportProduct_eq_pow_of_gap`, `prod_eq_maxSupportProduct_iff_perm_of_gap`.
- Section 6, Lemma 6.3: parts (1)--(4) and exact maximizer
  equivalences.
- Section 6, Lemma 6.4:
  `count_le_sub_one_of_prod_eq_maxSupportProduct`.
- Section 6, Lemma 6.5:
  `maxSupportProduct_eq_of_succ_notMem`, `prod_eq_maxSupportProduct_iff_perm_of_succ_notMem`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2509_11246

/-! ### 1. List-replacement and elementary arithmetic helpers -/

private lemma prod_pos_of_mem_partSupport {E : Set ℕ} {B : List ℕ}
    (hB : ∀ x ∈ B, x ∈ partSupport E) : 0 < B.prod := by
  induction B with
  | nil => simp
  | cons x B ih =>
    simp only [List.prod_cons]
    have hx : 1 ≤ x := one_le_of_mem_partSupport (hB x List.mem_cons_self)
    have hB' : 0 < B.prod := ih fun y hy ↦ hB y (List.mem_cons_of_mem x hy)
    exact Nat.mul_pos hx hB'

private lemma prod_lt_maxSupportProduct_of_replace {E : Set ℕ} {n : ℕ} {K A A' B : List ℕ}
    (hK : K ∈ supportCompositions E n) (hperm : K.Perm (A ++ B)) (hsum : A'.sum = A.sum)
    (hA' : ∀ x ∈ A', x ∈ partSupport E) (hlt : A.prod < A'.prod) :
    K.prod < maxSupportProduct E n := by
  have hKS := (mem_supportCompositions_iff.mp hK).2
  have hB : ∀ x ∈ B, x ∈ partSupport E := fun x hx ↦
    hKS x (hperm.mem_iff.mpr (List.mem_append.mpr (Or.inr hx)))
  have hmem : A' ++ B ∈ supportCompositions E n := by
    rw [mem_supportCompositions_iff]
    refine ⟨?_, fun x hx ↦ (List.mem_append.mp hx).elim (hA' x) (hB x)⟩
    rw [List.sum_append, hsum, ← List.sum_append, ← hperm.sum_eq,
      (mem_supportCompositions_iff.mp hK).1]
  have hB_pos : 0 < B.prod := prod_pos_of_mem_partSupport hB
  calc K.prod = A.prod * B.prod := by rw [hperm.prod_eq, List.prod_append]
    _ < A'.prod * B.prod := Nat.mul_lt_mul_of_pos_right hlt hB_pos
    _ = (A' ++ B).prod := (List.prod_append).symm
    _ ≤ maxSupportProduct E n := prod_le_maxSupportProduct hmem

private lemma perm_replicate_of_le_count {x : ℕ} :
    ∀ {r : ℕ} {K : List ℕ}, r ≤ K.count x → ∃ B, K.Perm (List.replicate r x ++ B)
  | 0, K, _ => ⟨K, by simp⟩
  | r + 1, K, hr => by
    have hx : x ∈ K := List.count_pos_iff.mp (by omega)
    obtain ⟨B, hB⟩ := perm_replicate_of_le_count (r := r) (K := K.erase x)
      (by rw [List.count_erase_self]; omega)
    exact ⟨B, (List.perm_cons_erase hx).trans (by simpa [List.replicate_succ] using hB.cons x)⟩

private lemma prod_lt_maxSupportProduct_of_mem_replace {E : Set ℕ} {n m : ℕ} {K A' : List ℕ}
    (hK : K ∈ supportCompositions E n) (hm : m ∈ K) (hsum : A'.sum = m)
    (hA' : ∀ x ∈ A', x ∈ partSupport E) (hlt : m < A'.prod) :
    K.prod < maxSupportProduct E n :=
  prod_lt_maxSupportProduct_of_replace (A := [m]) (B := K.erase m) hK (List.perm_cons_erase hm)
    (by simpa using hsum) hA' (by simpa using hlt)

private lemma prod_lt_maxSupportProduct_of_count_replace {E : Set ℕ} {n r a : ℕ}
    {K A' : List ℕ} (hK : K ∈ supportCompositions E n) (hr : r ≤ K.count a)
    (hsum : A'.sum = r * a) (hA' : ∀ x ∈ A', x ∈ partSupport E) (hlt : a ^ r < A'.prod) :
    K.prod < maxSupportProduct E n := by
  obtain ⟨B, hperm⟩ := perm_replicate_of_le_count hr
  exact prod_lt_maxSupportProduct_of_replace hK hperm
    (by simpa [List.sum_replicate, smul_eq_mul] using hsum) hA' (by simpa using hlt)

private lemma prod_lt_maxSupportProduct_of_pair_replace {E : Set ℕ} {n a b : ℕ} {K A' : List ℕ}
    (hK : K ∈ supportCompositions E n) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (hsum : A'.sum = a + b) (hA' : ∀ x ∈ A', x ∈ partSupport E) (hlt : a * b < A'.prod) :
    K.prod < maxSupportProduct E n := by
  have hb' : b ∈ K.erase a := List.count_pos_iff.mp (by
    rw [List.count_erase_of_ne hab.symm]; exact List.count_pos_iff.mpr hb)
  have hperm : K.Perm ([a, b] ++ (K.erase a).erase b) :=
    (List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons a)
  exact prod_lt_maxSupportProduct_of_replace hK hperm
    (by simpa [List.sum_cons, add_assoc] using hsum) hA' (by simpa [mul_one] using hlt)

private lemma mul_le_pow_of_three_le {a u : ℕ} (ha : 3 ≤ a) (hu : 2 ≤ u) :
    (u + 1) * a ≤ a ^ u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hu
  induction k with
  | zero =>
    simp only [Nat.zero_add]
    nlinarith
  | succ k ih =>
    have hk := ih (by omega)
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
    have h1 : (k + 2 + 1 + 1) * a ≤ 3 * ((k + 2 + 1) * a) := by nlinarith
    have h2 : 3 * ((k + 2 + 1) * a) ≤ (k + 2 + 1) * a * a := by nlinarith
    have h3 : (k + 2 + 1) * a * a ≤ a ^ (k + 2) * a := Nat.mul_le_mul_right a hk
    exact h1.trans (h2.trans h3)

private lemma lt_pow_of_two_mul_le {a m : ℕ} (ha : 3 ≤ a) (hm : 2 * a ≤ m) :
    m < a ^ (m / a) := by
  have ha0 : 0 < a := by omega
  have hu : 2 ≤ m / a := (Nat.le_div_iff_mul_le ha0).mpr (by omega)
  have hmod : m % a < a := Nat.mod_lt m ha0
  have hdiv : m = m / a * a + m % a := by
    rw [mul_comm]; exact (Nat.div_add_mod m a).symm
  have hbound := mul_le_pow_of_three_le ha hu
  rw [add_mul, one_mul] at hbound
  omega

private lemma two_mul_lt_two_pow {k : ℕ} (hk : 3 ≤ k) : 2 * k + 1 < 2 ^ k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction t with
  | zero => decide
  | succ t ih =>
    have hk' := ih (by omega)
    rw [show t + 1 + 3 = (t + 3) + 1 by omega, pow_succ]
    omega

private lemma pow_lt_pow_swap {u v : ℕ} (hu : 3 ≤ u) (huv : u < v) : v ^ u < u ^ v := by
  have hstep : ∀ w : ℕ, u ≤ w → (w + 1) ^ u < u * w ^ u := by
    intro w hw
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hinv_ne : (1 : ℝ) / (w : ℝ) ≠ 0 := by positivity
    have hexp1 : 1 + (1 : ℝ) / (w : ℝ) < Real.exp (1 / (w : ℝ)) := by
      rw [add_comm]; exact Real.add_one_lt_exp hinv_ne
    have hpow : (1 + (1 : ℝ) / (w : ℝ)) ^ u < (Real.exp (1 / (w : ℝ))) ^ u :=
      pow_lt_pow_left₀ hexp1 (by positivity) (by omega)
    have hle1 : (u : ℝ) * (1 / (w : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hw_pos]
      exact_mod_cast hw
    have hexp2 : (Real.exp (1 / (w : ℝ))) ^ u ≤ Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr hle1
    have hlt3 : (1 + (1 : ℝ) / (w : ℝ)) ^ u < (u : ℝ) := by
      have huR : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      linarith [Real.exp_one_lt_d9]
    have hw_pow_pos : (0 : ℝ) < (w : ℝ) ^ u := by positivity
    have hmul : ((w + 1 : ℕ) : ℝ) ^ u < (u : ℝ) * (w : ℝ) ^ u := by
      have hcast : ((w + 1 : ℕ) : ℝ) = (1 + (1 : ℝ) / (w : ℝ)) * (w : ℝ) := by
        push_cast
        field_simp [hw_pos.ne']
      rw [hcast, mul_pow]
      exact mul_lt_mul_of_pos_right hlt3 hw_pow_pos
    exact_mod_cast hmul
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : u + 1 ≤ v)
  induction d with
  | zero =>
    simpa [pow_succ'] using hstep u le_rfl
  | succ d ih =>
    have h1 : (d + (u + 1)) ^ u < u ^ (d + (u + 1)) := ih (by omega)
    have h2 : ((d + (u + 1)) + 1) ^ u < u * (d + (u + 1)) ^ u := hstep _ (by omega)
    have hmul : u * (d + (u + 1)) ^ u < u * u ^ (d + (u + 1)) :=
      Nat.mul_lt_mul_of_pos_left h1 (by omega)
    rw [show d + 1 + (u + 1) = (d + (u + 1)) + 1 by omega, pow_succ']
    exact h2.trans hmul

private lemma add_mul_pow_lt_pow_succ {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (r + 1 + m) * r ^ m < (r + 1) ^ (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    simp only [Nat.zero_add, pow_succ]
    nlinarith
  | succ k ih =>
    have hk := ih (by omega)
    have hcmp : (r + 1 + (k + 2)) * r < (r + 1) * (r + 1 + (k + 1)) := by nlinarith
    have hrpow : 0 < r ^ (k + 1) := Nat.pow_pos (by omega)
    rw [show k + 1 + 1 = k + 2 by omega] at hk ⊢
    calc (r + 1 + (k + 2)) * r ^ (k + 2)
        = ((r + 1 + (k + 2)) * r) * r ^ (k + 1) := by rw [pow_succ']; ring
      _ < ((r + 1) * (r + 1 + (k + 1))) * r ^ (k + 1) := Nat.mul_lt_mul_of_pos_right hcmp hrpow
      _ = (r + 1) * ((r + 1 + (k + 1)) * r ^ (k + 1)) := by ring
      _ < (r + 1) * (r + 1) ^ (k + 2) := Nat.mul_lt_mul_of_pos_left hk (by omega)
      _ = (r + 1) ^ (k + 3) := (pow_succ' (r + 1) (k + 2)).symm

private lemma perm_two_parts_of_subset {K : List ℕ} {a b : ℕ} (hab : a ≠ b)
    (h : ∀ m ∈ K, m = a ∨ m = b) :
    K.Perm (List.replicate (K.count a) a ++ List.replicate (K.count b) b) := by
  rw [List.perm_iff_count]
  intro x
  simp only [List.count_append, List.count_replicate]
  by_cases hxa : x = a
  · subst hxa; simp [hab.symm]
  · by_cases hxb : x = b
    · subst hxb; simp [hab]
    · have hnot : x ∉ K := fun hx ↦ by rcases h x hx with rfl | rfl <;> contradiction
      simp [List.count_eq_zero.mpr hnot, Ne.symm hxa, Ne.symm hxb]

private lemma perm_three_parts_of_subset {K : List ℕ} {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h : ∀ m ∈ K, m = a ∨ m = b ∨ m = c) :
    K.Perm (List.replicate (K.count a) a ++ List.replicate (K.count b) b ++
      List.replicate (K.count c) c) := by
  rw [List.perm_iff_count]
  intro x
  simp only [List.count_append, List.count_replicate]
  by_cases hxa : x = a
  · subst hxa; simp [hab.symm, hac.symm]
  · by_cases hxb : x = b
    · subst hxb; simp [hab, hbc.symm]
    · by_cases hxc : x = c
      · subst hxc; simp [hac, hbc]
      · have hnot : x ∉ K := fun hx ↦ by rcases h x hx with rfl | rfl | rfl <;> contradiction
        simp [List.count_eq_zero.mpr hnot, Ne.symm hxa, Ne.symm hxb, Ne.symm hxc]

private lemma sum_eq_two_parts {E : Set ℕ} {n a b : ℕ} {K : List ℕ}
    (hK : K ∈ supportCompositions E n) (hab : a ≠ b) (h : ∀ m ∈ K, m = a ∨ m = b) :
    a * K.count a + b * K.count b = n := by
  have hk := (mem_supportCompositions_iff.mp hK).1
  rw [(perm_two_parts_of_subset hab h).sum_eq, List.sum_append, List.sum_replicate,
    List.sum_replicate, smul_eq_mul, smul_eq_mul, mul_comm (K.count a) a,
    mul_comm (K.count b) b] at hk
  exact hk

private lemma sum_eq_three_parts {E : Set ℕ} {n a b c : ℕ} {K : List ℕ}
    (hK : K ∈ supportCompositions E n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ m ∈ K, m = a ∨ m = b ∨ m = c) :
    a * K.count a + b * K.count b + c * K.count c = n := by
  have hk := (mem_supportCompositions_iff.mp hK).1
  rw [(perm_three_parts_of_subset hab hac hbc h).sum_eq, List.sum_append, List.sum_append,
    List.sum_replicate, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_comm (K.count a) a, mul_comm (K.count b) b, mul_comm (K.count c) c] at hk
  exact hk

private lemma prod_two_four_eq {K : List ℕ} (h : ∀ m ∈ K, m = 2 ∨ m = 4) :
    K.prod = 2 ^ (K.count 2 + 2 * K.count 4) := by
  rw [(perm_two_parts_of_subset (by decide) h).prod_eq, List.prod_append, List.prod_replicate,
    List.prod_replicate, show 4 ^ K.count 4 = 2 ^ (2 * K.count 4) by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul], ← pow_add]

private lemma prod_one_two_four_eq {K : List ℕ} (h : ∀ m ∈ K, m = 1 ∨ m = 2 ∨ m = 4) :
    K.prod = 2 ^ (K.count 2 + 2 * K.count 4) := by
  rw [(perm_three_parts_of_subset (a := 1) (b := 2) (c := 4)
    (by decide) (by decide) (by decide) h).prod_eq, List.prod_append, List.prod_append,
    List.prod_replicate, List.prod_replicate, List.prod_replicate, one_pow, one_mul,
    show 4 ^ K.count 4 = 2 ^ (2 * K.count 4) by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul], ← pow_add]

private lemma prod_two_four_five_eq {K : List ℕ} (h : ∀ m ∈ K, m = 2 ∨ m = 4 ∨ m = 5) :
    K.prod = 5 ^ K.count 5 * 2 ^ (K.count 2 + 2 * K.count 4) := by
  rw [(perm_three_parts_of_subset (a := 2) (b := 4) (c := 5)
    (by decide) (by decide) (by decide) h).prod_eq, List.prod_append, List.prod_append,
    List.prod_replicate, List.prod_replicate, List.prod_replicate,
    show 4 ^ K.count 4 = 2 ^ (2 * K.count 4) by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul], ← pow_add, mul_comm]

private lemma maxSupportProduct_eq_and_iff_of_char {E : Set ℕ} (h1 : 1 ∉ E) {n p : ℕ}
    {P : List ℕ → Prop}
    (hmax_imp : ∀ M ∈ supportCompositions E n, M.prod = maxSupportProduct E n → P M)
    (hP_prod : ∀ M ∈ supportCompositions E n, P M → M.prod = p) :
    maxSupportProduct E n = p ∧
      ∀ K ∈ supportCompositions E n, (K.prod = maxSupportProduct E n ↔ P K) := by
  obtain ⟨M, hM, hMp⟩ := exists_mem_supportCompositions_prod_eq h1 n
  have hp : maxSupportProduct E n = p := hMp.symm.trans (hP_prod M hM (hmax_imp M hM hMp))
  refine ⟨hp, fun K hK ↦ ⟨hmax_imp K hK, fun hPK ↦ ?_⟩⟩
  rw [hp]; exact hP_prod K hK hPK

/-! ### 2. Smallest non-unit part at least 3 and large-gap characterizations -/

/-- When $1 \notin E$ and $a_2 \notin E$ with $a_2 \ge 3$, any $S$-composition containing a part
$m \ge 2 a_2$ has product strictly below $M_E(n)$. -/
theorem lt_maxSupportProduct_of_exists_two_mul_le {E : Set ℕ} {a₂ n : ℕ}
    (h1 : 1 ∉ E) (ha₂ : a₂ ∉ E) (ha₂_ge : 3 ≤ a₂)
    {K : List ℕ} (hK : K ∈ supportCompositions E n) (hex : ∃ m ∈ K, 2 * a₂ ≤ m) :
    K.prod < maxSupportProduct E n := by
  obtain ⟨m, hmK, hm_ge⟩ := hex
  have ha₂_S : a₂ ∈ partSupport E := ⟨by omega, ha₂⟩
  have h1_S : 1 ∈ partSupport E := one_mem_partSupport h1
  let A' := List.replicate (m / a₂) a₂ ++ List.replicate (m % a₂) 1
  have hsum : A'.sum = m := by
    simp only [A', List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
    rw [mul_comm, Nat.div_add_mod]
  have hA' : ∀ x ∈ A', x ∈ partSupport E := fun x hx ↦ by
    rcases List.mem_append.mp hx with hx' | hx'
    · rwa [List.eq_of_mem_replicate hx']
    · rwa [List.eq_of_mem_replicate hx']
  have hlt : m < A'.prod := by
    simpa [A', List.prod_append, List.prod_replicate] using lt_pow_of_two_mul_le ha₂_ge hm_ge
  exact prod_lt_maxSupportProduct_of_mem_replace hK hmK hsum hA' hlt

/-- Every part $m$ appearing in a maximizing $S$-composition ($1, a_2 \notin E$, $a_2 \ge 3$)
satisfies $m < 2 a_2$. -/
theorem lt_two_mul_of_mem_of_prod_eq_maxSupportProduct {E : Set ℕ} {a₂ n : ℕ}
    (h1 : 1 ∉ E) (ha₂ : a₂ ∉ E) (ha₂_ge : 3 ≤ a₂)
    {K : List ℕ} (hK : K ∈ supportCompositions E n) (hprod : K.prod = maxSupportProduct E n)
    {m : ℕ} (hm : m ∈ K) : m < 2 * a₂ := by
  by_contra hge
  have hlt := lt_maxSupportProduct_of_exists_two_mul_le h1 ha₂ ha₂_ge hK ⟨m, hm, by omega⟩
  omega

private lemma mem_one_or_eq_of_gap {E : Set ℕ} {a₂ n : ℕ}
    (h1 : 1 ∉ E) (ha₂ : a₂ ∉ E) (ha₂_ge : 3 ≤ a₂)
    (hgap1 : ∀ x : ℕ, 2 ≤ x → x < a₂ → x ∈ E)
    (hgap2 : ∀ x : ℕ, a₂ < x → x < 2 * a₂ → x ∈ E)
    {K : List ℕ} (hK : K ∈ supportCompositions E n) (hprod : K.prod = maxSupportProduct E n)
    {m : ℕ} (hm : m ∈ K) : m = 1 ∨ m = a₂ := by
  have hmS := (mem_supportCompositions_iff.mp hK).2 m hm
  have hm1 := one_le_of_mem_partSupport hmS
  have hmE := notMem_of_mem_partSupport hmS
  have hlt := lt_two_mul_of_mem_of_prod_eq_maxSupportProduct h1 ha₂ ha₂_ge hK hprod hm
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · exact Or.inl rfl
  · by_contra hne
    push Not at hne
    rcases lt_or_gt_of_ne hne.2 with hlt_a₂ | hgt_a₂
    · exact hmE (hgap1 m hm2 hlt_a₂)
    · exact hmE (hgap2 m hgt_a₂ hlt)

private lemma count_one_lt_of_prod_eq_maxSupportProduct {E : Set ℕ} {a₂ n : ℕ}
    (ha₂ : a₂ ∉ E) (ha₂_ge : 3 ≤ a₂)
    {K : List ℕ} (hK : K ∈ supportCompositions E n) (hprod : K.prod = maxSupportProduct E n) :
    K.count 1 < a₂ := by
  by_contra hge
  have hlt := prod_lt_maxSupportProduct_of_count_replace (r := a₂) (a := 1) (A' := [a₂])
    hK (by omega) (by simp)
    (fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; exact ⟨by omega, ha₂⟩)
    (by simpa using (by omega : 1 < a₂))
  omega

private lemma gap_maximizer_perm {E : Set ℕ} {a₂ n : ℕ}
    (h1 : 1 ∉ E) (ha₂ : a₂ ∉ E) (ha₂_ge : 3 ≤ a₂)
    (hgap1 : ∀ x : ℕ, 2 ≤ x → x < a₂ → x ∈ E)
    (hgap2 : ∀ x : ℕ, a₂ < x → x < 2 * a₂ → x ∈ E)
    {M : List ℕ} (hM : M ∈ supportCompositions E n) (hMprod : M.prod = maxSupportProduct E n) :
    M.Perm (List.replicate (n / a₂) a₂ ++ List.replicate (n % a₂) 1) := by
  have hsub : ∀ m ∈ M, m = a₂ ∨ m = 1 := fun m hm ↦
    (mem_one_or_eq_of_gap h1 ha₂ ha₂_ge hgap1 hgap2 hM hMprod hm).symm
  have hperm := perm_two_parts_of_subset (by omega : a₂ ≠ 1) hsub
  have hc1_lt := count_one_lt_of_prod_eq_maxSupportProduct ha₂ ha₂_ge hM hMprod
  have hsum : a₂ * M.count a₂ + 1 * M.count 1 = n :=
    sum_eq_two_parts hM (by omega : a₂ ≠ 1) hsub
  rw [one_mul] at hsum
  have hc1 : M.count 1 = n % a₂ := by
    rw [← hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1_lt]
  have hca₂ : M.count a₂ = n / a₂ := by
    rw [← hsum, Nat.mul_add_div (by omega : 0 < a₂), Nat.div_eq_of_lt hc1_lt, add_zero]
  rwa [hc1, hca₂] at hperm

/-- Exact maximizer characterization when $a_2 \ge 3$ and no allowed part lies in $(a_2, 2 a_2)$:
$K \in \mathrm{supportCompositions}(E, n)$ maximizes $\prod K$ iff $K$ is a permutation of
$\lfloor n / a_2 \rfloor$ copies of $a_2$ and $n \bmod a_2$ copies of $1$. -/
theorem prod_eq_maxSupportProduct_iff_perm_of_gap {E : Set ℕ} {a₂ n : ℕ}
    (h1 : 1 ∉ E) (ha₂ : a₂ ∉ E) (ha₂_ge : 3 ≤ a₂)
    (hgap1 : ∀ x : ℕ, 2 ≤ x → x < a₂ → x ∈ E)
    (hgap2 : ∀ x : ℕ, a₂ < x → x < 2 * a₂ → x ∈ E)
    {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔
      K.Perm (List.replicate (n / a₂) a₂ ++ List.replicate (n % a₂) 1) :=
  (maxSupportProduct_eq_and_iff_of_char h1 (p := a₂ ^ (n / a₂))
    (fun _ hM hMp ↦ gap_maximizer_perm h1 ha₂ ha₂_ge hgap1 hgap2 hM hMp)
    (fun _ _ h ↦ by rw [h.prod_eq]; simp)).2 K hK

/-- Closed form for $M_E(n)$ when $a_2 \ge 3$ and no allowed part lies in $(a_2, 2 a_2)$:
$M_E(n) = a_2^{\lfloor n / a_2 \rfloor}$ for all $n \in \mathbb{N}$ (covering both infinite
and finite supports $S$). -/
theorem maxSupportProduct_eq_pow_of_gap {E : Set ℕ} {a₂ : ℕ}
    (h1 : 1 ∉ E) (ha₂ : a₂ ∉ E) (ha₂_ge : 3 ≤ a₂)
    (hgap1 : ∀ x : ℕ, 2 ≤ x → x < a₂ → x ∈ E)
    (hgap2 : ∀ x : ℕ, a₂ < x → x < 2 * a₂ → x ∈ E) (n : ℕ) :
    maxSupportProduct E n = a₂ ^ (n / a₂) :=
  (maxSupportProduct_eq_and_iff_of_char h1 (p := a₂ ^ (n / a₂))
    (fun _ hM hMp ↦ gap_maximizer_perm h1 ha₂ ha₂_ge hgap1 hgap2 hM hMp)
    (fun _ _ h ↦ by rw [h.prod_eq]; simp)).1

/-- Specialization to $1, 3 \notin E$ and $2, 4, 5 \in E$: $M_E(n) = 3^{\lfloor n / 3 \rfloor}$
for every $n \in \mathbb{N}$. -/
theorem maxSupportProduct_eq_three_pow_of_mem_two_four_five {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E) (n : ℕ) :
    maxSupportProduct E n = 3 ^ (n / 3) :=
  maxSupportProduct_eq_pow_of_gap h1 h3 le_rfl
    (fun x hx1 hx2 ↦ by interval_cases x; exact h2)
    (fun x hx1 hx2 ↦ by interval_cases x <;> assumption) n

/-- Residue form of $M_E(n)$ for $1, 3 \notin E$ and $2, 4, 5 \in E$ when $n \equiv 1 \pmod 3$:
$M_E(n) = 3^{(n - 1) / 3}$. -/
theorem maxSupportProduct_of_mem_two_four_five_mod_one {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E)
    {n : ℕ} (hmod : n % 3 = 1) :
    maxSupportProduct E n = 3 ^ ((n - 1) / 3) := by
  rw [maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5,
    show n / 3 = (n - 1) / 3 by omega]

/-- Residue form of $M_E(n)$ for $1, 3 \notin E$ and $2, 4, 5 \in E$ when $n \equiv 2 \pmod 3$:
$M_E(n) = 3^{(n - 2) / 3}$. -/
theorem maxSupportProduct_of_mem_two_four_five_mod_two {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E)
    {n : ℕ} (hmod : n % 3 = 2) :
    maxSupportProduct E n = 3 ^ ((n - 2) / 3) := by
  rw [maxSupportProduct_eq_three_pow_of_mem_two_four_five h1 h3 h2 h4 h5,
    show n / 3 = (n - 2) / 3 by omega]

/-- Exact maximizer characterization for $1, 3 \notin E$ and $2, 4, 5 \in E$. -/
theorem prod_eq_maxSupportProduct_iff_perm_of_mem_two_four_five {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E) (h5 : 5 ∈ E)
    {n : ℕ} {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔
      K.Perm (List.replicate (n / 3) 3 ++ List.replicate (n % 3) 1) :=
  prod_eq_maxSupportProduct_iff_perm_of_gap h1 h3 le_rfl
    (fun x hx1 hx2 ↦ by interval_cases x; exact h2)
    (fun x hx1 hx2 ↦ by interval_cases x <;> assumption) hK

/-! ### 3. The case $1, 3, 5 \notin E$ and $2, 4 \in E$ -/

/-- When $1, 3, 5 \notin E$ and $2, 4 \in E$, every maximizing $S$-composition uses only parts in
$\{1, 3, 5\}$, uses $5$ at most once, uses $1$ at most twice, and does not contain both $5$ and
$1$. -/
theorem mem_one_three_five_of_prod_eq_maxSupportProduct {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} {K : List ℕ} (hK : K ∈ supportCompositions E n)
    (hprod : K.prod = maxSupportProduct E n) :
    (∀ m ∈ K, m = 1 ∨ m = 3 ∨ m = 5) ∧ K.count 5 ≤ 1 ∧ K.count 1 ≤ 2 ∧ (5 ∈ K → 1 ∉ K) := by
  have h1S : 1 ∈ partSupport E := one_mem_partSupport h1
  have h3S : 3 ∈ partSupport E := ⟨by decide, h3⟩
  have hsub : ∀ m ∈ K, m = 1 ∨ m = 3 ∨ m = 5 := by
    intro m hm
    have hmS := (mem_supportCompositions_iff.mp hK).2 m hm
    have hm1 := one_le_of_mem_partSupport hmS
    have hmE := notMem_of_mem_partSupport hmS
    have hm6 := lt_two_mul_of_mem_of_prod_eq_maxSupportProduct h1 h3 le_rfl hK hprod hm
    interval_cases m <;> simp_all
  have hc5 : K.count 5 ≤ 1 := by
    by_contra hge
    have hlt := prod_lt_maxSupportProduct_of_count_replace (r := 2) (a := 5)
      (A' := [3, 3, 3, 1]) hK (by omega) (by decide)
      (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
      (by decide)
    omega
  have hc1 : K.count 1 ≤ 2 := by
    by_contra hge
    have hlt := prod_lt_maxSupportProduct_of_count_replace (r := 3) (a := 1)
      (A' := [3]) hK (by omega) (by decide)
      (fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; exact h3S) (by decide)
    omega
  have h51 : 5 ∈ K → 1 ∉ K := fun h5K h1K ↦ by
    have hlt := prod_lt_maxSupportProduct_of_pair_replace (A' := [3, 3]) hK h5K h1K (by decide)
      (by decide) (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact h3S)
      (by decide)
    omega
  exact ⟨hsub, hc5, hc1, h51⟩

private lemma maxSupportProduct_one_three_five_core {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h5 : 5 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} {K : List ℕ} (hK : K ∈ supportCompositions E n)
    (hprod : K.prod = maxSupportProduct E n) :
    (n % 3 = 0 → K = List.replicate (n / 3) 3) ∧
    (n % 3 = 1 → K.Perm (1 :: List.replicate ((n - 1) / 3) 3)) ∧
    (3 ≤ n → n % 3 = 2 → K.Perm (5 :: List.replicate ((n - 5) / 3) 3)) := by
  obtain ⟨hsub, hc5, hc1, h51⟩ :=
    mem_one_three_five_of_prod_eq_maxSupportProduct h1 h3 h2 h4 hK hprod
  have hperm := perm_three_parts_of_subset (a := 1) (b := 3) (c := 5)
    (by decide) (by decide) (by decide) hsub
  have hsum : 1 * K.count 1 + 3 * K.count 3 + 5 * K.count 5 = n :=
    sum_eq_three_parts hK (by decide) (by decide) (by decide) hsub
  have hc5_cases : K.count 5 = 0 ∨ K.count 5 = 1 := by omega
  have hc1_cases : K.count 1 = 0 ∨ K.count 1 = 1 ∨ K.count 1 = 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro hmod
    rcases hc5_cases with h50 | h51'
    · rcases hc1_cases with h10 | h11 | h12 <;> try omega
      have h3eq : K.count 3 = n / 3 := by omega
      rw [h10, h50, h3eq] at hperm
      exact List.perm_replicate.mp (by simpa using hperm)
    · have h10 : K.count 1 = 0 := List.count_eq_zero.mpr (h51 (List.count_pos_iff.mp (by omega)))
      omega
  · intro hmod
    rcases hc5_cases with h50 | h51'
    · rcases hc1_cases with h10 | h11 | h12 <;> try omega
      have h3eq : K.count 3 = (n - 1) / 3 := by omega
      rw [h11, h50, h3eq] at hperm
      simpa using hperm
    · have h10 : K.count 1 = 0 := List.count_eq_zero.mpr (h51 (List.count_pos_iff.mp (by omega)))
      omega
  · intro hn3 hmod
    rcases hc5_cases with h50 | h51'
    · rcases hc1_cases with h10 | h11 | h12 <;> try omega
      have h3ge : 1 ≤ K.count 3 := by omega
      obtain ⟨B, hpermB⟩ := perm_replicate_of_le_count (r := 2) (x := 1) (K := K) (by omega)
      have h3B : 3 ∈ B := by
        by_contra h3not
        have hc3 := hpermB.symm.count_eq 3
        rw [List.count_append, List.count_eq_zero.mpr fun h ↦ by
            have := List.eq_of_mem_replicate h; omega,
          List.count_eq_zero.mpr h3not] at hc3
        omega
      have hperm31 : K.Perm ([1, 1, 3] ++ B.erase 3) :=
        hpermB.trans (List.Perm.append_left [1, 1] (List.perm_cons_erase h3B))
      have hlt := prod_lt_maxSupportProduct_of_replace (A' := [5]) hK hperm31 (by decide)
        (fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; exact ⟨by decide, h5⟩)
        (by decide)
      omega
    · have h10 : K.count 1 = 0 := List.count_eq_zero.mpr (h51 (List.count_pos_iff.mp (by omega)))
      have h3eq : K.count 3 = (n - 5) / 3 := by omega
      rw [h10, h51', h3eq] at hperm
      exact hperm.trans (by simp)

/-- Exact maximizer characterization for $1, 3, 5 \notin E$, $2, 4 \in E$ when
$n \equiv 0 \pmod 3$. -/
theorem prod_eq_maxSupportProduct_iff_of_one_three_five_mod_zero {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h5 : 5 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hmod : n % 3 = 0) {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔ K = List.replicate (n / 3) 3 :=
  (maxSupportProduct_eq_and_iff_of_char h1 (p := 3 ^ (n / 3))
    (fun _ hM hMp ↦ (maxSupportProduct_one_three_five_core h1 h3 h5 h2 h4 hM hMp).1 hmod)
    (fun _ _ h ↦ by rw [h, List.prod_replicate])).2 K hK

/-- Closed form for $M_E(n)$ with $1, 3, 5 \notin E$, $2, 4 \in E$ when $n \equiv 0 \pmod 3$:
$M_E(n) = 3^{n / 3}$. -/
theorem maxSupportProduct_of_one_three_five_mod_three_zero {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h5 : 5 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hmod : n % 3 = 0) :
    maxSupportProduct E n = 3 ^ (n / 3) :=
  (maxSupportProduct_eq_and_iff_of_char h1 (p := 3 ^ (n / 3))
    (fun _ hM hMp ↦ (maxSupportProduct_one_three_five_core h1 h3 h5 h2 h4 hM hMp).1 hmod)
    (fun _ _ h ↦ by rw [h, List.prod_replicate])).1

/-- Exact maximizer characterization for $1, 3, 5 \notin E$, $2, 4 \in E$ when
$n \equiv 1 \pmod 3$. -/
theorem prod_eq_maxSupportProduct_iff_of_one_three_five_mod_one {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h5 : 5 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hmod : n % 3 = 1) {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔ K.Perm (1 :: List.replicate ((n - 1) / 3) 3) :=
  (maxSupportProduct_eq_and_iff_of_char h1 (p := 3 ^ ((n - 1) / 3))
    (fun _ hM hMp ↦ (maxSupportProduct_one_three_five_core h1 h3 h5 h2 h4 hM hMp).2.1 hmod)
    (fun _ _ h ↦ by rw [h.prod_eq]; simp)).2 K hK

/-- Closed form for $M_E(n)$ with $1, 3, 5 \notin E$, $2, 4 \in E$ when $n \equiv 1 \pmod 3$:
$M_E(n) = 3^{(n - 1) / 3}$. -/
theorem maxSupportProduct_of_one_three_five_mod_three_one {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h5 : 5 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hmod : n % 3 = 1) :
    maxSupportProduct E n = 3 ^ ((n - 1) / 3) :=
  (maxSupportProduct_eq_and_iff_of_char h1 (p := 3 ^ ((n - 1) / 3))
    (fun _ hM hMp ↦ (maxSupportProduct_one_three_five_core h1 h3 h5 h2 h4 hM hMp).2.1 hmod)
    (fun _ _ h ↦ by rw [h.prod_eq]; simp)).1

/-- Exact maximizer characterization for $1, 3, 5 \notin E$, $2, 4 \in E$ when $n \ge 3$ and
$n \equiv 2 \pmod 3$. -/
theorem prod_eq_maxSupportProduct_iff_of_one_three_five_mod_two {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h5 : 5 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2) {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔ K.Perm (5 :: List.replicate ((n - 5) / 3) 3) :=
  (maxSupportProduct_eq_and_iff_of_char h1 (p := 5 * 3 ^ ((n - 5) / 3))
    (fun _ hM hMp ↦ (maxSupportProduct_one_three_five_core h1 h3 h5 h2 h4 hM hMp).2.2 hn hmod)
    (fun _ _ h ↦ by rw [h.prod_eq]; simp)).2 K hK

/-- Closed form for $M_E(n)$ with $1, 3, 5 \notin E$, $2, 4 \in E$ when $n \ge 3$ and
$n \equiv 2 \pmod 3$: $M_E(n) = 5 \cdot 3^{(n - 5) / 3}$. -/
theorem maxSupportProduct_of_one_three_five_mod_three_two {E : Set ℕ}
    (h1 : 1 ∉ E) (h3 : 3 ∉ E) (h5 : 5 ∉ E) (h2 : 2 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2) :
    maxSupportProduct E n = 5 * 3 ^ ((n - 5) / 3) :=
  (maxSupportProduct_eq_and_iff_of_char h1 (p := 5 * 3 ^ ((n - 5) / 3))
    (fun _ hM hMp ↦ (maxSupportProduct_one_three_five_core h1 h3 h5 h2 h4 hM hMp).2.2 hn hmod)
    (fun _ _ h ↦ by rw [h.prod_eq]; simp)).1

/-! ### 4. Smallest non-unit part equal to 2 (`a₂ = 2`) -/

private lemma supportCompositions_subset_posCompositions {E : Set ℕ} {n : ℕ} {K : List ℕ}
    (hK : K ∈ supportCompositions E n) : K ∈ Combinatorics.posCompositions n := by
  rcases mem_supportCompositions_iff.mp hK with ⟨hsum, hS⟩
  exact Combinatorics.mem_posCompositions_iff.mpr ⟨fun m hm ↦ (hS m hm).1, hsum⟩

/-- When $1, 2, 3 \notin E$, $M_E(n) = \mathrm{maxPartProduct}(n)$ for every $n \in \mathbb{N}$
(independent of whether $4 \in E$ or $4 \notin E$). -/
theorem maxSupportProduct_eq_maxPartProduct_of_one_two_three {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) (n : ℕ) :
    maxSupportProduct E n = Combinatorics.maxPartProduct n := by
  refine le_antisymm ?_ ?_
  · exact Finset.sup_le fun K hK ↦
      Combinatorics.prod_le_maxPartProduct_of_mem_posCompositions
        (supportCompositions_subset_posCompositions hK)
  · by_cases hn : n ≤ 1
    · interval_cases n <;> simp [h1]
    · have hmod3 : n % 3 < 3 := Nat.mod_lt n (by decide)
      interval_cases hmod : n % 3
      · rw [Combinatorics.maxPartProduct_of_mod_three_eq_zero hmod]
        have hmem : List.replicate (n / 3) 3 ∈ supportCompositions E n := by
          rw [mem_supportCompositions_iff]
          refine ⟨by simp; omega, fun x hx ↦ ?_⟩
          rw [List.eq_of_mem_replicate hx]; exact ⟨by decide, h3⟩
        simpa using prod_le_maxSupportProduct hmem
      · have hn4 : 4 ≤ n := by omega
        rw [Combinatorics.maxPartProduct_of_mod_three_eq_one hn4 hmod]
        have hmem : 2 :: 2 :: List.replicate ((n - 4) / 3) 3 ∈ supportCompositions E n := by
          rw [mem_supportCompositions_iff]
          refine ⟨by simp; omega, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨by decide, h2⟩
          · rcases List.mem_cons.mp hx' with rfl | hx''
            · exact ⟨by decide, h2⟩
            · rw [List.eq_of_mem_replicate hx'']; exact ⟨by decide, h3⟩
        have hprod := prod_le_maxSupportProduct hmem
        rw [List.prod_cons, List.prod_cons, List.prod_replicate, ← mul_assoc] at hprod
        simpa using hprod
      · have hn2 : 2 ≤ n := by omega
        rw [Combinatorics.maxPartProduct_of_mod_three_eq_two hn2 hmod]
        have hmem : 2 :: List.replicate ((n - 2) / 3) 3 ∈ supportCompositions E n := by
          rw [mem_supportCompositions_iff]
          refine ⟨by simp; omega, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨by decide, h2⟩
          · rw [List.eq_of_mem_replicate hx']; exact ⟨by decide, h3⟩
        simpa using prod_le_maxSupportProduct hmem

/-- When $1, 2, 3 \notin E$ and $n \equiv 0 \pmod 3$, $M_E(n) = 3^{n / 3}$. -/
theorem maxSupportProduct_of_one_two_three_mod_zero {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) {n : ℕ} (hmod : n % 3 = 0) :
    maxSupportProduct E n = 3 ^ (n / 3) := by
  rw [maxSupportProduct_eq_maxPartProduct_of_one_two_three h1 h2 h3,
    Combinatorics.maxPartProduct_of_mod_three_eq_zero hmod]

/-- When $1, 2, 3 \notin E$, $n \ge 4$, and $n \equiv 1 \pmod 3$, $M_E(n) = 4 \cdot 3^{(n - 4) /
3}$. -/
theorem maxSupportProduct_of_one_two_three_mod_one {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) {n : ℕ} (hn : 4 ≤ n) (hmod : n % 3 = 1) :
    maxSupportProduct E n = 4 * 3 ^ ((n - 4) / 3) := by
  rw [maxSupportProduct_eq_maxPartProduct_of_one_two_three h1 h2 h3,
    Combinatorics.maxPartProduct_of_mod_three_eq_one hn hmod]

/-- When $1, 2, 3 \notin E$, $n \ge 2$, and $n \equiv 2 \pmod 3$, $M_E(n) = 2 \cdot 3^{(n - 2) /
3}$. -/
theorem maxSupportProduct_of_one_two_three_mod_two {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 2) :
    maxSupportProduct E n = 2 * 3 ^ ((n - 2) / 3) := by
  rw [maxSupportProduct_eq_maxPartProduct_of_one_two_three h1 h2 h3,
    Combinatorics.maxPartProduct_of_mod_three_eq_two hn hmod]

/-- Maximizer characterization at $n = 1$ when $1 \notin E$. -/
theorem prod_eq_maxSupportProduct_one_iff {E : Set ℕ} (h1 : 1 ∉ E)
    {K : List ℕ} (hK : K ∈ supportCompositions E 1) :
    K.prod = maxSupportProduct E 1 ↔ K = [1] := by
  have hpos := supportCompositions_subset_posCompositions hK
  rw [Combinatorics.posCompositions_one, Finset.mem_singleton] at hpos
  subst hpos; simp [h1]

/-- Maximizer characterization for $1, 2, 3 \notin E$ when $n \equiv 0 \pmod 3$: the unique
maximizing $S$-composition is `List.replicate (n / 3) 3`. -/
theorem prod_eq_maxSupportProduct_iff_of_one_two_three_mod_zero {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) {n : ℕ} (hmod : n % 3 = 0)
    {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔ K = List.replicate (n / 3) 3 := by
  rw [maxSupportProduct_of_one_two_three_mod_zero h1 h2 h3 hmod]
  have hK' : K ∈ Combinatorics.posCompositions (3 * (n / 3)) := by
    rw [show 3 * (n / 3) = n by omega]
    exact supportCompositions_subset_posCompositions hK
  exact Combinatorics.prod_eq_three_pow_iff_of_mem_posCompositions hK'

/-- Maximizer characterization for $1, 2, 3 \notin E$ when $n \ge 2$ and $n \equiv 2 \pmod 3$:
$K$ maximizes iff `K.Perm (2 :: List.replicate ((n - 2) / 3) 3)`. -/
theorem prod_eq_maxSupportProduct_iff_of_one_two_three_mod_two {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) {n : ℕ} (hn : 2 ≤ n) (hmod : n % 3 = 2)
    {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔ K.Perm (2 :: List.replicate ((n - 2) / 3) 3) := by
  rw [maxSupportProduct_of_one_two_three_mod_two h1 h2 h3 hn hmod]
  have hK' : K ∈ Combinatorics.posCompositions (3 * ((n - 2) / 3) + 2) := by
    rw [show 3 * ((n - 2) / 3) + 2 = n by omega]
    exact supportCompositions_subset_posCompositions hK
  exact Combinatorics.prod_eq_two_mul_three_pow_iff_of_mem_posCompositions hK'

/-- Maximizer characterization for $1, 2, 3 \notin E$ and $4 \in E$ when $n \ge 4$ and
$n \equiv 1 \pmod 3$: the `4 :: ...` branch is excluded, so $K$ maximizes iff
`K.Perm (2 :: 2 :: List.replicate ((n - 4) / 3) 3)`. -/
theorem prod_eq_maxSupportProduct_iff_of_one_two_three_four_mem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) (h4 : 4 ∈ E) {n : ℕ} (hn : 4 ≤ n)
    (hmod : n % 3 = 1) {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔ K.Perm (2 :: 2 :: List.replicate ((n - 4) / 3) 3) := by
  rw [maxSupportProduct_of_one_two_three_mod_one h1 h2 h3 hn hmod]
  have hK' : K ∈ Combinatorics.posCompositions (3 * ((n - 4) / 3) + 4) := by
    rw [show 3 * ((n - 4) / 3) + 4 = n by omega]
    exact supportCompositions_subset_posCompositions hK
  rw [Combinatorics.prod_eq_four_mul_three_pow_iff_of_mem_posCompositions hK']
  refine ⟨fun h ↦ h.elim (fun hperm ↦ ?_) id, fun h ↦ Or.inr h⟩
  have h4K : 4 ∈ K := hperm.mem_iff.mpr List.mem_cons_self
  exact absurd ((mem_supportCompositions_iff.mp hK).2 4 h4K).2 (not_not.mpr h4)

/-- Maximizer characterization for $1, 2, 3, 4 \notin E$ when $n \ge 4$ and $n \equiv 1 \pmod 3$:
$K$ maximizes iff $K$ is a permutation of `4 :: List.replicate ((n - 4) / 3) 3` or
`2 :: 2 :: List.replicate ((n - 4) / 3) 3`. -/
theorem prod_eq_maxSupportProduct_iff_of_one_two_three_four_notMem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∉ E) {n : ℕ} (hn : 4 ≤ n)
    (hmod : n % 3 = 1) {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔
      K.Perm (4 :: List.replicate ((n - 4) / 3) 3) ∨
        K.Perm (2 :: 2 :: List.replicate ((n - 4) / 3) 3) := by
  rw [maxSupportProduct_of_one_two_three_mod_one h1 h2 h3 hn hmod]
  have hK' : K ∈ Combinatorics.posCompositions (3 * ((n - 4) / 3) + 4) := by
    rw [show 3 * ((n - 4) / 3) + 4 = n by omega]
    exact supportCompositions_subset_posCompositions hK
  exact Combinatorics.prod_eq_four_mul_three_pow_iff_of_mem_posCompositions hK'

private lemma lt_six_and_count_one_le_one_of_two {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) {n : ℕ} {K : List ℕ} (hK : K ∈ supportCompositions E n)
    (hprod : K.prod = maxSupportProduct E n) :
    (∀ m ∈ K, m < 6) ∧ K.count 1 ≤ 1 := by
  have h1S : 1 ∈ partSupport E := one_mem_partSupport h1
  have h2S : 2 ∈ partSupport E := ⟨by decide, h2⟩
  have hlt6 : ∀ m ∈ K, m < 6 := by
    intro m hm
    by_contra hm6
    have hm_ge : 6 ≤ m := by omega
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · let A' := List.replicate k 2
      have hA' : ∀ x ∈ A', x ∈ partSupport E := fun x hx ↦ by
        rw [List.eq_of_mem_replicate hx]; exact h2S
      have hlt : 2 * k < A'.prod := by
        simpa [A'] using lt_trans (by omega : 2 * k < 2 * k + 1) (two_mul_lt_two_pow (by omega))
      have hlt_max := prod_lt_maxSupportProduct_of_mem_replace hK hm
        (by simp [A', Nat.mul_comm]) hA' hlt
      omega
    · let A' := 1 :: List.replicate k 2
      have hA' : ∀ x ∈ A', x ∈ partSupport E := fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact h1S
        · rw [List.eq_of_mem_replicate hx']; exact h2S
      have hlt : 2 * k + 1 < A'.prod := by
        simpa [A'] using two_mul_lt_two_pow (by omega : 3 ≤ k)
      have hlt_max := prod_lt_maxSupportProduct_of_mem_replace hK hm
        (by simp [A', Nat.mul_comm]; omega) hA' hlt
      omega
  have hc1 : K.count 1 ≤ 1 := by
    by_contra hc1_ge
    have hlt := prod_lt_maxSupportProduct_of_count_replace (r := 2) (a := 1) (A' := [2])
      hK (by omega) (by decide)
      (fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; exact h2S) (by decide)
    omega
  exact ⟨hlt6, hc1⟩

private lemma mem_one_two_four_of_three_five_mem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∈ E) (h5 : 5 ∈ E) {n : ℕ}
    {K : List ℕ} (hK : K ∈ supportCompositions E n) (hprod : K.prod = maxSupportProduct E n) :
    (∀ m ∈ K, m = 1 ∨ m = 2 ∨ m = 4) ∧ K.count 1 ≤ 1 := by
  obtain ⟨hlt6, hc1⟩ := lt_six_and_count_one_le_one_of_two h1 h2 hK hprod
  refine ⟨fun m hm ↦ ?_, hc1⟩
  have hmS := (mem_supportCompositions_iff.mp hK).2 m hm
  have hm1 := one_le_of_mem_partSupport hmS
  have hmE := notMem_of_mem_partSupport hmS
  have hm6 := hlt6 m hm
  interval_cases m <;> simp_all

private lemma three_five_mem_char {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∈ E) (h5 : 5 ∈ E) (n : ℕ) :
    maxSupportProduct E n = 2 ^ (n / 2) ∧
      ∀ K ∈ supportCompositions E n,
        (K.prod = maxSupportProduct E n ↔
          (∀ m ∈ K, m = 1 ∨ m = 2 ∨ m = 4) ∧ K.count 1 = n % 2) :=
  maxSupportProduct_eq_and_iff_of_char h1 (p := 2 ^ (n / 2))
    (fun _ hM hMp ↦ by
      obtain ⟨hsub, hc1⟩ := mem_one_two_four_of_three_five_mem h1 h2 h3 h5 hM hMp
      have hsum := sum_eq_three_parts hM (by decide) (by decide) (by decide) hsub
      exact ⟨hsub, by omega⟩)
    (fun M hM ⟨hsub, hc1⟩ ↦ by
      have hsum := sum_eq_three_parts hM (by decide) (by decide) (by decide) hsub
      have hdiv : M.count 2 + 2 * M.count 4 = n / 2 := by omega
      rw [prod_one_two_four_eq hsub, hdiv])

/-- Closed form for $M_E(n)$ when $1, 2 \notin E$ and $3, 5 \in E$: $M_E(n) = 2^{\lfloor n / 2
\rfloor}$ for every $n \in \mathbb{N}$ (holding both for $4 \in E$ and for $4 \notin E$). -/
theorem maxSupportProduct_eq_two_pow_of_three_five_mem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∈ E) (h5 : 5 ∈ E) (n : ℕ) :
    maxSupportProduct E n = 2 ^ (n / 2) :=
  (three_five_mem_char h1 h2 h3 h5 n).1

/-- Residue form of $M_E(n)$ for $1, 2 \notin E$ and $3, 5 \in E$ when $n$ is odd:
$M_E(n) = 2^{(n - 1) / 2}$. -/
theorem maxSupportProduct_of_three_five_mem_odd {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∈ E) (h5 : 5 ∈ E) {n : ℕ} (hmod : n % 2 = 1) :
    maxSupportProduct E n = 2 ^ ((n - 1) / 2) := by
  rw [maxSupportProduct_eq_two_pow_of_three_five_mem h1 h2 h3 h5,
    show n / 2 = (n - 1) / 2 by omega]

/-- Exact maximizer characterization when $1, 2, 4 \notin E$ and $3, 5 \in E$:
$K \in \mathrm{supportCompositions}(E, n)$ maximizes iff all parts belong to $\{1, 2, 4\}$ and
$K$ contains exactly $n \bmod 2$ ones. -/
theorem prod_eq_maxSupportProduct_iff_of_two_four_notMem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∈ E) (h5 : 5 ∈ E)
    {n : ℕ} {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔
      (∀ m ∈ K, m = 1 ∨ m = 2 ∨ m = 4) ∧ K.count 1 = n % 2 :=
  (three_five_mem_char h1 h2 h3 h5 n).2 K hK

/-- Permutation-witness form of the maximizer characterization for $1, 2, 4 \notin E$ and
$3, 5 \in E$. -/
theorem prod_eq_maxSupportProduct_iff_exists_perm_of_two_four_notMem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∈ E) (h5 : 5 ∈ E)
    {n : ℕ} {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔
      ∃ t : ℕ, 4 * t ≤ n - n % 2 ∧
        K.Perm (List.replicate t 4 ++ List.replicate ((n - n % 2 - 4 * t) / 2) 2 ++
          List.replicate (n % 2) 1) := by
  rw [prod_eq_maxSupportProduct_iff_of_two_four_notMem h1 h2 h3 h5 hK]
  constructor
  · rintro ⟨hsub, hc1⟩
    have hsub' : ∀ m ∈ K, m = 4 ∨ m = 2 ∨ m = 1 := fun m hm ↦ by
      rcases hsub m hm with rfl | rfl | rfl <;> tauto
    have hperm := perm_three_parts_of_subset (by decide) (by decide) (by decide) hsub'
    have hsum := sum_eq_three_parts hK (by decide) (by decide) (by decide) hsub'
    refine ⟨K.count 4, by omega, ?_⟩
    rw [show (n - n % 2 - 4 * K.count 4) / 2 = K.count 2 by omega, ← hc1]
    exact hperm
  · rintro ⟨t, ht, hperm⟩
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rcases List.mem_append.mp (hperm.mem_iff.mp hm) with h42 | h1'
      · rcases List.mem_append.mp h42 with h4' | h2'
        · exact Or.inr (Or.inr (List.eq_of_mem_replicate h4'))
        · exact Or.inr (Or.inl (List.eq_of_mem_replicate h2'))
      · exact Or.inl (List.eq_of_mem_replicate h1')
    · rw [hperm.count_eq, List.count_append, List.count_append, List.count_replicate,
        List.count_replicate, List.count_replicate]
      simp

private lemma mem_one_two_four_five_of_three_mem_five_notMem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E) {n : ℕ}
    {K : List ℕ} (hK : K ∈ supportCompositions E n) (hprod : K.prod = maxSupportProduct E n) :
    (∀ m ∈ K, m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 5) ∧ K.count 1 ≤ 1 ∧ K.count 5 ≤ 1 ∧
      (5 ∈ K → 1 ∉ K) ∧ (4 ≤ n → 1 ∉ K) := by
  obtain ⟨hlt6, hc1⟩ := lt_six_and_count_one_le_one_of_two h1 h2 hK hprod
  have h2S : 2 ∈ partSupport E := ⟨by decide, h2⟩
  have h5S : 5 ∈ partSupport E := ⟨by decide, h5⟩
  have hsub : ∀ m ∈ K, m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 5 := by
    intro m hm
    have hmS := (mem_supportCompositions_iff.mp hK).2 m hm
    have hm1 := one_le_of_mem_partSupport hmS
    have hmE := notMem_of_mem_partSupport hmS
    have hm6 := hlt6 m hm
    interval_cases m <;> simp_all
  have hc5 : K.count 5 ≤ 1 := by
    by_contra hc5_ge
    have hlt := prod_lt_maxSupportProduct_of_count_replace (r := 2) (a := 5)
      (A' := List.replicate 5 2) hK (by omega) (by decide)
      (fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; exact h2S) (by decide)
    omega
  have h51 : 5 ∈ K → 1 ∉ K := fun h5K h1K ↦ by
    have hlt := prod_lt_maxSupportProduct_of_pair_replace (A' := [2, 2, 2]) hK h5K h1K
      (by decide) (by decide)
      (fun x hx ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> exact h2S)
      (by decide)
    omega
  have h4no1 : 4 ≤ n → 1 ∉ K := fun hn4 h1K ↦ by
    have h5not : 5 ∉ K := fun h5K ↦ h51 h5K h1K
    have hK_erase : ∀ x ∈ K.erase 1, x = 2 ∨ x = 4 := fun x hx ↦ by
      have hxK := List.mem_of_mem_erase hx
      have hxne : x ≠ 1 := fun h ↦ by
        subst h
        have hpos : 0 < (K.erase 1).count 1 := List.count_pos_iff.mpr hx
        rw [List.count_erase_self] at hpos
        omega
      rcases hsub x hxK with rfl | rfl | rfl | rfl
      · exact absurd rfl hxne
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hxK h5not
    have hp := List.perm_cons_erase h1K
    have hsum_er : (K.erase 1).sum = n - 1 := by
      have hk := (mem_supportCompositions_iff.mp hK).1
      have hs := hp.sum_eq
      rw [List.sum_cons, hk] at hs
      omega
    have heven : 2 ∣ (K.erase 1).sum := List.dvd_sum fun x hx ↦ by
      rcases hK_erase x hx with rfl | rfl <;> decide
    have hge4 : 4 ≤ (K.erase 1).sum := by rcases heven with ⟨q, hq⟩; omega
    by_cases h4er : 4 ∈ K.erase 1
    · have hlt := prod_lt_maxSupportProduct_of_pair_replace (A' := [5]) hK
        (List.mem_of_mem_erase h4er) h1K (by decide) (by decide)
        (fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; exact h5S) (by decide)
      omega
    · have hall2 : ∀ x ∈ K.erase 1, x = 2 := fun x hx ↦
        (hK_erase x hx).resolve_right fun h ↦ h4er (h ▸ hx)
      have hrep : K.erase 1 = List.replicate (K.erase 1).length 2 :=
        List.eq_replicate_iff.mpr ⟨rfl, hall2⟩
      have hlen2 : 2 ≤ (K.erase 1).length := by
        have hs : (K.erase 1).sum = 2 * (K.erase 1).length := by
          conv_lhs => rw [hrep]
          simp [mul_comm]
        omega
      obtain ⟨B, hB⟩ := perm_replicate_of_le_count (r := 2) (x := 2) (K := K.erase 1) (by
        rw [hrep, List.count_replicate]; simpa using hlen2)
      have hperm221 : K.Perm ([2, 2, 1] ++ B) := by
        refine hp.trans ((hB.cons 1).trans ?_)
        change (1 :: 2 :: 2 :: B).Perm (2 :: 2 :: 1 :: B)
        exact (List.Perm.swap 2 1 (2 :: B)).trans (List.Perm.cons 2 (List.Perm.swap 2 1 B))
      have hlt := prod_lt_maxSupportProduct_of_replace (A' := [5]) hK hperm221 (by decide)
        (fun x hx ↦ by simp only [List.mem_singleton] at hx; subst hx; exact h5S) (by decide)
      omega
  exact ⟨hsub, hc1, hc5, h51, h4no1⟩

/-- Closed form for $M_E(n)$ at $n = 2$ when $2 \notin E$: $M_E(2) = 2$. -/
theorem maxSupportProduct_two_of_two_notMem {E : Set ℕ} (h2 : 2 ∉ E) :
    maxSupportProduct E 2 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [show (2 : ℕ) = Combinatorics.maxPartProduct 2 by decide]
    exact Finset.sup_le fun K hK ↦
      Combinatorics.prod_le_maxPartProduct_of_mem_posCompositions
        (supportCompositions_subset_posCompositions hK)
  · have hmem : [2] ∈ supportCompositions E 2 := by
      rw [mem_supportCompositions_iff]
      exact ⟨by decide, fun x hx ↦ by
        simp only [List.mem_singleton] at hx; subst hx; exact ⟨by decide, h2⟩⟩
    simpa using prod_le_maxSupportProduct hmem

/-- Maximizer characterization at $n = 2$ when $2 \notin E$. -/
theorem prod_eq_maxSupportProduct_two_iff {E : Set ℕ} (h2 : 2 ∉ E)
    {K : List ℕ} (hK : K ∈ supportCompositions E 2) :
    K.prod = maxSupportProduct E 2 ↔ K = [2] := by
  rw [maxSupportProduct_two_of_two_notMem h2]
  have hpos := supportCompositions_subset_posCompositions hK
  rw [Combinatorics.posCompositions_two] at hpos
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpos
  rcases hpos with rfl | rfl <;> decide

/-- Closed form for $M_E(n)$ at $n = 3$ when $1, 2 \notin E$ and $3 \in E$: $M_E(3) = 2$. -/
theorem maxSupportProduct_three_of_three_mem {E : Set ℕ} (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∈ E) :
    maxSupportProduct E 3 = 2 := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun K hK ↦ ?_
    have hpos := supportCompositions_subset_posCompositions hK
    have h3not : 3 ∉ K := fun h3K ↦ ((mem_supportCompositions_iff.mp hK).2 3 h3K).2 h3
    rw [Combinatorics.posCompositions_three] at hpos
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpos
    rcases hpos with rfl | rfl | rfl | rfl
    · exact absurd List.mem_cons_self h3not
    · decide
    · decide
    · decide
  · have hmem : [2, 1] ∈ supportCompositions E 3 := by
      rw [mem_supportCompositions_iff]
      refine ⟨by decide, fun x hx ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by decide, h2⟩
      · exact one_mem_partSupport h1
    simpa using prod_le_maxSupportProduct hmem

/-- Maximizer characterization at $n = 3$ when $1, 2 \notin E$ and $3 \in E$. -/
theorem prod_eq_maxSupportProduct_three_iff_of_three_mem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h3 : 3 ∈ E) {K : List ℕ} (hK : K ∈ supportCompositions E 3) :
    K.prod = maxSupportProduct E 3 ↔ K.Perm [2, 1] := by
  rw [maxSupportProduct_three_of_three_mem h1 h2 h3]
  have hpos := supportCompositions_subset_posCompositions hK
  have h3not : 3 ∉ K := fun h3K ↦ ((mem_supportCompositions_iff.mp hK).2 3 h3K).2 h3
  rw [Combinatorics.posCompositions_three] at hpos
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpos
  rcases hpos with rfl | rfl | rfl | rfl
  · exact absurd List.mem_cons_self h3not
  · decide
  · decide
  · decide

private lemma three_mem_five_notMem_even_char {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E) {n : ℕ} (hmod : n % 2 = 0) :
    maxSupportProduct E n = 2 ^ (n / 2) ∧
      ∀ K ∈ supportCompositions E n,
        (K.prod = maxSupportProduct E n ↔ ∀ m ∈ K, m = 2 ∨ m = 4) :=
  maxSupportProduct_eq_and_iff_of_char h1 (p := 2 ^ (n / 2))
    (fun M hM hMp ↦ by
      rcases lt_or_ge n 4 with hn4 | hn4
      · interval_cases n
        · rw [supportCompositions_zero, Finset.mem_singleton] at hM; subst hM; simp
        · omega
        · have hpos := supportCompositions_subset_posCompositions hM
          rw [Combinatorics.posCompositions_two] at hpos
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpos
          rcases hpos with rfl | rfl
          · simp
          · rw [maxSupportProduct_two_of_two_notMem h2] at hMp; simp at hMp
        · omega
      · obtain ⟨hsub, _, hc5, _, hno1⟩ :=
          mem_one_two_four_five_of_three_mem_five_notMem h1 h2 h5 h3 hM hMp
        have hM245 : ∀ m ∈ M, m = 2 ∨ m = 4 ∨ m = 5 := fun m hm ↦ by
          rcases hsub m hm with rfl | h'
          · exact absurd hm (hno1 hn4)
          · exact h'
        have hsum := sum_eq_three_parts hM (by decide) (by decide) (by decide) hM245
        have h5not : 5 ∉ M := fun h5M ↦ by
          have hpos : 1 ≤ M.count 5 := List.count_pos_iff.mpr h5M
          omega
        intro m hm
        rcases hM245 m hm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hm h5not)
    (fun M hM h24 ↦ by
      have hsum := sum_eq_two_parts hM (by decide) h24
      have hdiv : M.count 2 + 2 * M.count 4 = n / 2 := by omega
      rw [prod_two_four_eq h24, hdiv])

private lemma three_mem_five_notMem_odd_char {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E) {n : ℕ} (hn : 4 ≤ n)
    (hmod : n % 2 = 1) :
    maxSupportProduct E n = 5 * 2 ^ ((n - 5) / 2) ∧
      ∀ K ∈ supportCompositions E n,
        (K.prod = maxSupportProduct E n ↔
          K.count 5 = 1 ∧ ∀ m ∈ K, m = 2 ∨ m = 4 ∨ m = 5) :=
  maxSupportProduct_eq_and_iff_of_char h1 (p := 5 * 2 ^ ((n - 5) / 2))
    (fun M hM hMp ↦ by
      obtain ⟨hsub, _, hc5, _, hno1⟩ :=
        mem_one_two_four_five_of_three_mem_five_notMem h1 h2 h5 h3 hM hMp
      have hM245 : ∀ m ∈ M, m = 2 ∨ m = 4 ∨ m = 5 := fun m hm ↦ by
        rcases hsub m hm with rfl | h'
        · exact absurd hm (hno1 hn)
        · exact h'
      have hsum := sum_eq_three_parts hM (by decide) (by decide) (by decide) hM245
      exact ⟨by omega, hM245⟩)
    (fun M hM ⟨hc5, h245⟩ ↦ by
      have hsum := sum_eq_three_parts hM (by decide) (by decide) (by decide) h245
      have hdiv : M.count 2 + 2 * M.count 4 = (n - 5) / 2 := by omega
      rw [prod_two_four_five_eq h245, hc5, pow_one, hdiv])

/-- Closed form for $M_E(n)$ when $1, 2, 5 \notin E$ and $3 \in E$ for even $n$:
$M_E(n) = 2^{n / 2}$ (valid for both $4 \in E$ and $4 \notin E$). -/
theorem maxSupportProduct_of_one_two_five_notMem_three_mem_even {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E) {n : ℕ} (hmod : n % 2 = 0) :
    maxSupportProduct E n = 2 ^ (n / 2) :=
  (three_mem_five_notMem_even_char h1 h2 h5 h3 hmod).1

/-- Closed form for $M_E(n)$ when $1, 2, 5 \notin E$ and $3 \in E$ for odd $n \ge 4$ (i.e. $n \ge
5$): $M_E(n) = 5 \cdot 2^{(n - 5) / 2}$ (valid for both $4 \in E$ and $4 \notin E$). -/
theorem maxSupportProduct_of_one_two_five_notMem_three_mem_odd {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E) {n : ℕ} (hn : 4 ≤ n)
    (hmod : n % 2 = 1) :
    maxSupportProduct E n = 5 * 2 ^ ((n - 5) / 2) :=
  (three_mem_five_notMem_odd_char h1 h2 h5 h3 hn hmod).1

/-- Combined closed form for $M_E(n)$ when $1, 2, 5 \notin E$, $3 \in E$, and $n \ge 4$. -/
theorem maxSupportProduct_of_one_two_five_notMem_three_mem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E) {n : ℕ} (hn : 4 ≤ n) :
    maxSupportProduct E n =
      if n % 2 = 0 then 2 ^ (n / 2) else 5 * 2 ^ ((n - 5) / 2) := by
  by_cases hmod : n % 2 = 0
  · rw [ite_eq_left hmod]
    exact maxSupportProduct_of_one_two_five_notMem_three_mem_even h1 h2 h5 h3 hmod
  · rw [ite_eq_right hmod]
    exact maxSupportProduct_of_one_two_five_notMem_three_mem_odd h1 h2 h5 h3 hn (by omega)

/-- Exact maximizer characterization when $1, 2, 4, 5 \notin E$ and $3 \in E$ for even $n$:
$K \in \mathrm{supportCompositions}(E, n)$ maximizes iff all parts belong to $\{2, 4\}$. -/
theorem prod_eq_maxSupportProduct_iff_of_three_mem_four_five_notMem_even {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E) {n : ℕ} (hmod : n % 2 = 0)
    {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔ ∀ m ∈ K, m = 2 ∨ m = 4 :=
  (three_mem_five_notMem_even_char h1 h2 h5 h3 hmod).2 K hK

/-- Exact maximizer characterization when $1, 2, 4, 5 \notin E$ and $3 \in E$ for odd $n \ge 4$:
$K \in \mathrm{supportCompositions}(E, n)$ maximizes iff $K$ has one copy of $5$ and all other
parts in $\{2, 4\}$. -/
theorem prod_eq_maxSupportProduct_iff_of_three_mem_four_five_notMem_odd {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E) {n : ℕ} (hn : 4 ≤ n)
    (hmod : n % 2 = 1) {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔
      K.count 5 = 1 ∧ ∀ m ∈ K, m = 2 ∨ m = 4 ∨ m = 5 :=
  (three_mem_five_notMem_odd_char h1 h2 h5 h3 hn hmod).2 K hK

/-- Permutation-witness maximizer characterization for $1, 2, 4, 5 \notin E$ and $3 \in E$
when $n$ is even: $K$ maximizes iff $K$ permutes `t` fours and `(n - 4 * t) / 2` twos. -/
theorem prod_eq_maxSupportProduct_iff_exists_perm_even_of_three_mem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E) {n : ℕ} (hmod : n % 2 = 0)
    {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔
      ∃ t : ℕ, 4 * t ≤ n ∧ K.Perm (List.replicate t 4 ++ List.replicate ((n - 4 * t) / 2) 2) := by
  rw [prod_eq_maxSupportProduct_iff_of_three_mem_four_five_notMem_even h1 h2 h5 h3 hmod hK]
  constructor
  · intro h24
    have hsum := sum_eq_two_parts hK (by decide) (fun m hm ↦ (h24 m hm).symm)
    refine ⟨K.count 4, by omega, ?_⟩
    rw [show (n - 4 * K.count 4) / 2 = K.count 2 by omega]
    exact perm_two_parts_of_subset (by decide) (fun m hm ↦ (h24 m hm).symm)
  · rintro ⟨t, _, hperm⟩ m hm
    rcases List.mem_append.mp (hperm.mem_iff.mp hm) with h4' | h2'
    · exact Or.inr (List.eq_of_mem_replicate h4')
    · exact Or.inl (List.eq_of_mem_replicate h2')

/-- Permutation-witness maximizer characterization for $1, 2, 4, 5 \notin E$ and $3 \in E$
when $n \ge 4$ is odd: $K$ maximizes iff $K$ permutes one `5`, `t` fours, and `(n - 5 - 4 * t) / 2`
twos. -/
theorem prod_eq_maxSupportProduct_iff_exists_perm_odd_of_three_mem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E) {n : ℕ} (hn : 4 ≤ n)
    (hmod : n % 2 = 1) {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔
      ∃ t : ℕ, 4 * t ≤ n - 5 ∧
        K.Perm (5 :: List.replicate t 4 ++ List.replicate ((n - 5 - 4 * t) / 2) 2) := by
  rw [prod_eq_maxSupportProduct_iff_of_three_mem_four_five_notMem_odd h1 h2 h5 h3 hn hmod hK]
  constructor
  · rintro ⟨hc5, h245⟩
    have h542 : ∀ m ∈ K, m = 5 ∨ m = 4 ∨ m = 2 := fun m hm ↦ by
      rcases h245 m hm with rfl | rfl | rfl <;> tauto
    have hperm := perm_three_parts_of_subset (by decide) (by decide) (by decide) h542
    have hsum := sum_eq_three_parts hK (by decide) (by decide) (by decide) h542
    refine ⟨K.count 4, by omega, ?_⟩
    rw [hc5, List.replicate_one, List.singleton_append] at hperm
    rwa [show (n - 5 - 4 * K.count 4) / 2 = K.count 2 by omega]
  · rintro ⟨t, _, hperm⟩
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [hperm.count_eq, List.cons_append, List.count_cons_self, List.count_append,
        List.count_replicate, List.count_replicate]
      simp
    · rcases List.mem_append.mp (hperm.mem_iff.mp hm) with h54 | h2'
      · rcases List.mem_cons.mp h54 with rfl | h4'
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl (List.eq_of_mem_replicate h4'))
      · exact Or.inl (List.eq_of_mem_replicate h2')

/-- Exact maximizer characterization when $1, 2, 5 \notin E$ and $3, 4 \in E$ for even $n$:
$K = \mathrm{replicate}(n / 2, 2)$. -/
theorem prod_eq_maxSupportProduct_iff_of_three_four_mem_five_notMem_even {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hmod : n % 2 = 0) {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔ K = List.replicate (n / 2) 2 := by
  rw [prod_eq_maxSupportProduct_iff_of_three_mem_four_five_notMem_even h1 h2 h5 h3 hmod hK]
  constructor
  · intro h24
    have h2' : ∀ m ∈ K, m = 2 := fun m hm ↦ (h24 m hm).resolve_right fun h4eq ↦
      ((mem_supportCompositions_iff.mp hK).2 m hm).2 (h4eq ▸ h4)
    have hrep := List.eq_replicate_iff.mpr ⟨rfl, h2'⟩
    have hk := (mem_supportCompositions_iff.mp hK).1
    conv_lhs at hk => rw [hrep]
    simp only [List.sum_replicate, smul_eq_mul] at hk
    exact List.eq_replicate_iff.mpr ⟨by omega, h2'⟩
  · rintro rfl m hm
    exact Or.inl (List.eq_of_mem_replicate hm)

/-- Exact maximizer characterization when $1, 2, 5 \notin E$ and $3, 4 \in E$ for odd $n \ge 5$:
`K.Perm (5 :: List.replicate ((n - 5) / 2) 2)`. -/
theorem prod_eq_maxSupportProduct_iff_of_three_four_mem_five_notMem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (h5 : 5 ∉ E) (h3 : 3 ∈ E) (h4 : 4 ∈ E)
    {n : ℕ} (hn : 5 ≤ n) (hmod : n % 2 = 1) {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔ K.Perm (5 :: List.replicate ((n - 5) / 2) 2) := by
  rw [prod_eq_maxSupportProduct_iff_of_three_mem_four_five_notMem_odd
    h1 h2 h5 h3 (by omega) hmod hK]
  constructor
  · rintro ⟨hc5, h245⟩
    have h25 : ∀ m ∈ K, m = 5 ∨ m = 2 := fun m hm ↦ by
      rcases h245 m hm with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd ((mem_supportCompositions_iff.mp hK).2 4 hm).2 (not_not.mpr h4)
      · exact Or.inl rfl
    have hperm := perm_two_parts_of_subset (by decide) h25
    have hsum := sum_eq_two_parts hK (by decide) h25
    have hc2 : K.count 2 = (n - 5) / 2 := by omega
    rwa [hc5, hc2] at hperm
  · intro hperm
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [hperm.count_eq, List.count_cons_self, List.count_replicate]; simp
    · rcases List.mem_cons.mp (hperm.mem_iff.mp hm) with rfl | h2'
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (List.eq_of_mem_replicate h2')

/-- Exact maximizer characterization when $1, 2 \notin E$ and $3, 4, 5 \in E$ ($a_3 \ge 6$ or
$S = \{1, 2\}$): $K$ maximizes iff $K$ is a permutation of `n / 2` twos and `n % 2` ones. -/
theorem prod_eq_maxSupportProduct_iff_of_three_four_five_mem {E : Set ℕ}
    (h1 : 1 ∉ E) (h2 : 2 ∉ E) (hgap : ∀ x : ℕ, 3 ≤ x → x < 6 → x ∈ E)
    {n : ℕ} {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔
      K.Perm (List.replicate (n / 2) 2 ++ List.replicate (n % 2) 1) := by
  have h3 : 3 ∈ E := hgap 3 (by decide) (by decide)
  have h4 : 4 ∈ E := hgap 4 (by decide) (by decide)
  have h5 : 5 ∈ E := hgap 5 (by decide) (by decide)
  rw [prod_eq_maxSupportProduct_iff_of_two_four_notMem h1 h2 h3 h5 hK]
  constructor
  · rintro ⟨hsub, hc1⟩
    have h21 : ∀ m ∈ K, m = 2 ∨ m = 1 := fun m hm ↦ by
      rcases hsub m hm with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact absurd ((mem_supportCompositions_iff.mp hK).2 4 hm).2 (not_not.mpr h4)
    have hperm := perm_two_parts_of_subset (by decide) h21
    have hsum := sum_eq_two_parts hK (by decide) h21
    have hc2 : K.count 2 = n / 2 := by omega
    rwa [hc1, hc2] at hperm
  · intro hperm
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rcases List.mem_append.mp (hperm.mem_iff.mp hm) with h2' | h1'
      · exact Or.inr (Or.inl (List.eq_of_mem_replicate h2'))
      · exact Or.inl (List.eq_of_mem_replicate h1')
    · rw [hperm.count_eq, List.count_append, List.count_replicate, List.count_replicate]
      simp

/-! ### 5. Multiplicity bound for non-$a_2$ parts (`a₂ ≥ 3`) -/

/-- Multiplicity cap for non-$a_2$ parts in a maximizing $S$-composition ($1, a_2 \notin E$,
$a_2 \ge 3$, and $2, \ldots, a_2 - 1 \in E$): any part $m \neq a_2$ occurs at most $a_2 - 1$
times. -/
theorem count_le_sub_one_of_prod_eq_maxSupportProduct {E : Set ℕ} {a₂ n : ℕ}
    (ha₂ : a₂ ∉ E) (ha₂_ge : 3 ≤ a₂)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < a₂ → x ∈ E)
    {K : List ℕ} (hK : K ∈ supportCompositions E n)
    (hprod : K.prod = maxSupportProduct E n) {m : ℕ} (hm : m ≠ a₂) :
    K.count m ≤ a₂ - 1 := by
  by_contra hge
  have hm_pos : 0 < K.count m := by omega
  have hmK : m ∈ K := List.count_pos_iff.mp hm_pos
  have hmS := (mem_supportCompositions_iff.mp hK).2 m hmK
  have hm1 := one_le_of_mem_partSupport hmS
  have hmE := notMem_of_mem_partSupport hmS
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hc1 := count_one_lt_of_prod_eq_maxSupportProduct ha₂ ha₂_ge hK hprod
    omega
  · have ha₂_lt : a₂ < m := by
      by_contra hle
      have hlt : m < a₂ := lt_of_le_of_ne (by omega) hm
      exact hmE (hgap m hm2 hlt)
    have hlt := prod_lt_maxSupportProduct_of_count_replace (r := a₂) (a := m)
      (A' := List.replicate m a₂) hK (by omega) (by simp [Nat.mul_comm])
      (fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; exact ⟨by omega, ha₂⟩)
      (by simpa using pow_lt_pow_swap ha₂_ge ha₂_lt)
    omega

/-! ### 6. The case $a_3 = a_2 + 1$ (`r` and `r + 1` in $S$) -/

private lemma list_sum_eq_sum_count :
    ∀ (K : List ℕ) {N : ℕ}, (∀ m ∈ K, m ≤ N) →
      K.sum = ∑ x ∈ Finset.range (N + 1), x * K.count x
  | [], _, _ => by simp
  | a :: K, N, h => by
    have ha : a ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (by have := h a List.mem_cons_self; omega)
    have ih := list_sum_eq_sum_count K (fun m hm ↦ h m (List.mem_cons_of_mem a hm))
    simp only [List.sum_cons, ih]
    have hsplit : ∑ x ∈ Finset.range (N + 1), x * (a :: K).count x =
        ∑ x ∈ Finset.range (N + 1), (x * K.count x + if x = a then x else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [List.count_cons, mul_add]
      by_cases hax : x = a
      · subst hax; simp
      · have hne : (a == x) = false := beq_false_of_ne (Ne.symm hax)
        simp [hax, hne]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range (N + 1)) a]
    simp [ha, add_comm]

private lemma two_mul_sum_Icc (a : ℕ) :
    ∀ b : ℕ, a ≤ b → 2 * ∑ x ∈ Finset.Icc a b, x = (b + 1 - a) * (a + b)
  | 0, hab => by
    have ha0 : a = 0 := by omega
    rw [ha0]; simp
  | b + 1, hab => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp; ring
    · have ih := two_mul_sum_Icc a b (by omega)
      have hins : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot : b + 1 ∉ Finset.Icc a b := by simp
      rw [hins, Finset.sum_insert hnot, mul_add, ih]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : a ≤ b)
      rw [show d + a + 1 - a = d + 1 by omega, show d + a + 1 + 1 - a = d + 2 by omega]
      ring

private lemma succ_notMem_maximizer_parts {E : Set ℕ} {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : r * (r - 1) * (3 * r - 1) / 2 ≤ n)
    {M : List ℕ} (hM : M ∈ supportCompositions E n) (hMp : M.prod = maxSupportProduct E n) :
    M.Perm (List.replicate (n % r) (r + 1) ++
      List.replicate ((n - (n % r) * (r + 1)) / r) r) := by
  have hr1S : r + 1 ∈ partSupport E := ⟨by omega, hr1⟩
  have hlt2r : ∀ m ∈ M, m ≤ 2 * r - 1 := fun m hm ↦ by
    have := lt_two_mul_of_mem_of_prod_eq_maxSupportProduct h1 hr hr_ge hM hMp hm
    omega
  have hcap : ∀ m : ℕ, m ≠ r → M.count m ≤ r - 1 := fun m hm ↦
    count_le_sub_one_of_prod_eq_maxSupportProduct hr hr_ge hgap hM hMp hm
  have hcr : r - 1 ≤ M.count r := by
    by_contra hcr_lt
    have hsum_eq := list_sum_eq_sum_count M hlt2r
    rw [show 2 * r - 1 + 1 = 2 * r by omega] at hsum_eq
    have hM_sum : M.sum = n := (mem_supportCompositions_iff.mp hM).1
    have hr_bound : ∑ x ∈ Finset.range (2 * r), x * M.count x ≤
        (r - 1) + r * (r - 2) + (r - 1) * ∑ x ∈ Finset.Icc (r + 1) (2 * r - 1), x := by
      have hpart : Finset.range (2 * r) =
          insert 0 (insert 1 (Finset.Icc 2 (r - 1) ∪
            insert r (Finset.Icc (r + 1) (2 * r - 1)))) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
        omega
      have h0 : 0 ∉ insert 1 (Finset.Icc 2 (r - 1) ∪
          insert r (Finset.Icc (r + 1) (2 * r - 1))) := by simp; omega
      have h1' : 1 ∉ Finset.Icc 2 (r - 1) ∪ insert r (Finset.Icc (r + 1) (2 * r - 1)) := by
        simp; omega
      have hdisj : Disjoint (Finset.Icc 2 (r - 1))
          (insert r (Finset.Icc (r + 1) (2 * r - 1))) := by
        rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_Icc] at hx
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hr_not : r ∉ Finset.Icc (r + 1) (2 * r - 1) := by simp
      have hgap0 : ∑ x ∈ Finset.Icc 2 (r - 1), x * M.count x = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        simp only [Finset.mem_Icc] at hx
        have hxM : x ∉ M := fun hx' ↦
          ((mem_supportCompositions_iff.mp hM).2 x hx').2 (hgap x hx.1 (by omega))
        simp [List.count_eq_zero.mpr hxM]
      have hIcc_le : ∑ x ∈ Finset.Icc (r + 1) (2 * r - 1), x * M.count x ≤
          (r - 1) * ∑ x ∈ Finset.Icc (r + 1) (2 * r - 1), x := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x hx ↦ ?_
        simp only [Finset.mem_Icc] at hx
        rw [mul_comm (r - 1) x]
        exact Nat.mul_le_mul_left x (hcap x (by omega))
      rw [hpart, Finset.sum_insert h0, Finset.sum_insert h1', Finset.sum_union hdisj,
        Finset.sum_insert hr_not, hgap0, zero_mul, zero_add, zero_add, one_mul]
      have hc1 := hcap 1 (by omega)
      have hcr' : M.count r ≤ r - 2 := by omega
      have hrm : r * M.count r ≤ r * (r - 2) := Nat.mul_le_mul_left r hcr'
      omega
    have hIcc := two_mul_sum_Icc (r + 1) (2 * r - 1) (by omega)
    rw [show 2 * r - 1 + 1 - (r + 1) = r - 1 by omega,
      show r + 1 + (2 * r - 1) = 3 * r by omega] at hIcc
    have heven : 2 ∣ r * (r - 1) * (3 * r - 1) := by
      rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t - 1) * (3 * (t + t) - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t * (3 * (2 * t + 1) - 1), by
          rw [show 2 * t + 1 - 1 = 2 * t by omega]; ring⟩
    have h2mul : r * (r - 1) * (3 * r - 1) = 2 * (r * (r - 1) * (3 * r - 1) / 2) :=
      (Nat.mul_div_cancel' heven).symm
    have h2sum : 2 * n < r * (r - 1) * (3 * r - 1) := by
      have hk_le : n ≤ (r - 1) + r * (r - 2) +
          (r - 1) * ∑ x ∈ Finset.Icc (r + 1) (2 * r - 1), x := by
        rw [← hM_sum, hsum_eq]; exact hr_bound
      have h2sum_le : 2 * n ≤ 2 * (r - 1) + 2 * (r * (r - 2)) +
          (r - 1) * ((r - 1) * (3 * r)) := by
        nlinarith
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr_ge
      rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] at h2sum_le
      rw [show k + 3 - 1 = k + 2 by omega, show 3 * (k + 3) - 1 = 3 * k + 8 by omega]
      nlinarith
    omega
  have h1not : 1 ∉ M := fun h1M ↦ by
    have hrM : r ∈ M := List.count_pos_iff.mp (by omega)
    have hlt := prod_lt_maxSupportProduct_of_pair_replace (A' := [r + 1]) hM h1M hrM
      (by omega) (by simp [add_comm]) (fun x hx ↦ by
        simp only [List.mem_singleton] at hx; subst hx; exact hr1S) (by simp)
    omega
  have hle_succ : ∀ m ∈ M, m ≤ r + 1 := fun m hm ↦ by
    by_contra hge
    have hm2r := hlt2r m hm
    set j := m - (r + 1)
    have hj1 : 1 ≤ j := by omega
    have hj_le : j ≤ M.count r := by omega
    have hm_ne_r : m ≠ r := by omega
    have hce : (M.erase m).count r = M.count r := List.count_erase_of_ne hm_ne_r.symm
    obtain ⟨B, hB⟩ := perm_replicate_of_le_count (r := j) (x := r) (K := M.erase m) (by omega)
    have hperm_j : M.Perm ((m :: List.replicate j r) ++ B) :=
      (List.perm_cons_erase hm).trans (hB.cons m)
    have hlt := prod_lt_maxSupportProduct_of_replace (A' := List.replicate (j + 1) (r + 1))
      hM hperm_j (by
        simp only [List.sum_replicate, smul_eq_mul, List.sum_cons]
        rw [show m = r + 1 + j by omega]
        ring)
      (fun x hx ↦ by rw [List.eq_of_mem_replicate hx]; exact hr1S)
      (by simpa [List.prod_replicate, show m = r + 1 + j by omega] using
        add_mul_pow_lt_pow_succ (by omega : 1 ≤ r) hj1)
    omega
  have hsub : ∀ m ∈ M, m = r + 1 ∨ m = r := fun m hm ↦ by
    have hmS := (mem_supportCompositions_iff.mp hM).2 m hm
    have hm1 := one_le_of_mem_partSupport hmS
    have hmE := notMem_of_mem_partSupport hmS
    have hm_ne1 : m ≠ 1 := fun h ↦ h1not (h ▸ hm)
    have hm_le := hle_succ m hm
    by_contra hnot
    push Not at hnot
    exact hmE (hgap m (by omega) (by omega))
  have hsum := sum_eq_two_parts hM (by omega : r + 1 ≠ r) hsub
  have hcr1_lt : M.count (r + 1) < r := by
    have := hcap (r + 1) (by omega); omega
  have hsum' : r * (M.count (r + 1) + M.count r) + M.count (r + 1) = n := by
    rw [mul_add, add_assoc]; linarith
  have hcr1_eq : M.count (r + 1) = n % r := by
    rw [← hsum', Nat.mul_add_mod, Nat.mod_eq_of_lt hcr1_lt]
  have hcr_eq : M.count r = (n - (n % r) * (r + 1)) / r := by
    have hle : M.count (r + 1) * (r + 1) ≤ n := by nlinarith
    have hmul : r * M.count r = n - (n % r) * (r + 1) := by
      rw [← hcr1_eq]
      zify [hle]
      linarith
    rw [← hmul, Nat.mul_div_right _ (by omega)]
  have hperm := perm_two_parts_of_subset (by omega : r + 1 ≠ r) hsub
  rwa [hcr1_eq, hcr_eq] at hperm

/-- Exact maximizer characterization when $a_2 = r \ge 3$, $a_3 = r + 1$, and
$n \ge r (r - 1) (3 r - 1) / 2$: $K \in \mathrm{supportCompositions}(E, n)$ maximizes iff $K$
permutes $n \bmod r$ copies of $r + 1$ and $\lfloor (n - (n \bmod r)(r + 1)) / r \rfloor$ copies
of $r$. -/
theorem prod_eq_maxSupportProduct_iff_perm_of_succ_notMem {E : Set ℕ} {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : r * (r - 1) * (3 * r - 1) / 2 ≤ n)
    {K : List ℕ} (hK : K ∈ supportCompositions E n) :
    K.prod = maxSupportProduct E n ↔
      K.Perm (List.replicate (n % r) (r + 1) ++
        List.replicate ((n - (n % r) * (r + 1)) / r) r) :=
  (maxSupportProduct_eq_and_iff_of_char h1
    (p := (r + 1) ^ (n % r) * r ^ ((n - (n % r) * (r + 1)) / r))
    (fun _ hM hMp ↦ succ_notMem_maximizer_parts h1 hr hr1 hr_ge hgap hn hM hMp)
    (fun _ _ h ↦ by rw [h.prod_eq]; simp)).2 K hK

/-- Closed form for $M_E(n)$ when $a_2 = r \ge 3$, $a_3 = r + 1$, and
$n \ge r (r - 1) (3 r - 1) / 2$:
$M_E(n) = (r + 1)^{n \bmod r}\, r^{\lfloor (n - (n \bmod r)(r + 1)) / r \rfloor}$. -/
theorem maxSupportProduct_eq_of_succ_notMem {E : Set ℕ} {r n : ℕ}
    (h1 : 1 ∉ E) (hr : r ∉ E) (hr1 : r + 1 ∉ E) (hr_ge : 3 ≤ r)
    (hgap : ∀ x : ℕ, 2 ≤ x → x < r → x ∈ E)
    (hn : r * (r - 1) * (3 * r - 1) / 2 ≤ n) :
    maxSupportProduct E n =
      (r + 1) ^ (n % r) * r ^ ((n - (n % r) * (r + 1)) / r) :=
  (maxSupportProduct_eq_and_iff_of_char h1
    (p := (r + 1) ^ (n % r) * r ^ ((n - (n % r) * (r + 1)) / r))
    (fun _ hM hMp ↦ succ_notMem_maximizer_parts h1 hr hr1 hr_ge hgap hn hM hMp)
    (fun _ _ h ↦ by rw [h.prod_eq]; simp)).1

end Papers.arxiv_2509_11246

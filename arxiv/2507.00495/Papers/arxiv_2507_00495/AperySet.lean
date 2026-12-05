module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Azim Shaikh, Amitabha Tripathi, "On
   the Frobenius Problem for Some Generalized Fibonacci Subsequences -- II", arXiv:2507.00495
   (arXiv:2507.00495v1), https://arxiv.org/abs/2507.00495v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00495.EmbeddingDimension
public import Papers.arxiv_2507_00495.GreedyAlgorithm

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Apéry Set of Generalized Fibonacci Subsequence Semigroups

This module formalizes Subsection 3.3 of Shaikh and Tripathi, *On the Frobenius Problem for Some
Generalized Fibonacci Subsequences -- II* (`arXiv:2507.00495v1`), under standard Lean axioms.

We establish weight-splitting and additive weight-peeling identities for `subseqAperyElem`, prove
greedy optimality among all nonnegative integer representations (`subseqAperyElem_le_sum_genFib`),
deduce one-step strict growth and strict monotonicity of `subseqAperyElem`, and determine the
exact Apéry set `Ap(S, V_n)` of `genFibSubseqSemigroup a b n d` together with its residue-class
minimality characterization.

## Main declarations

- `Papers.arxiv_2507_00495.subseqAperyElem_fibWeight`,
  `Papers.arxiv_2507_00495.subseqAperyElem_split_top`,
  `Papers.arxiv_2507_00495.subseqAperyElem_split_top_of_mem_Ico`,
  `Papers.arxiv_2507_00495.subseqAperyElem_add_fibWeight`,
  `Papers.arxiv_2507_00495.subseqAperyElem_sub_fibWeight`,
  `Papers.arxiv_2507_00495.subseqAperyElem_add_mul_fibWeight`: weight-splitting and additive
  peeling identities for `subseqAperyElem`.
- `Papers.arxiv_2507_00495.subseqAperyElem_le_sum_genFib`,
  `Papers.arxiv_2507_00495.subseqAperyElem_sum_finsupp_le`: greedy optimality among all
  nonnegative integer representations of a weight sum.
- `Papers.arxiv_2507_00495.subseqAperyElem_fibWeight_succ_sub_one_add_all`,
  `Papers.arxiv_2507_00495.subseqAperyElem_lt_succ`,
  `Papers.arxiv_2507_00495.subseqAperyElem_strictMono`: one-step strict increase and strict
  monotonicity of `subseqAperyElem`.
- `Papers.arxiv_2507_00495.subseqAperyElem_mem_genFibSubseqSemigroup`,
  `Papers.arxiv_2507_00495.genFib_add_mul_modEq`,
  `Papers.arxiv_2507_00495.subseqAperyElem_isLeast_modEq`,
  `Papers.arxiv_2507_00495.aperySet_genFibSubseqSemigroup`,
  `Papers.arxiv_2507_00495.aperySet_genFibSubseqSemigroup_insert`,
  `Papers.arxiv_2507_00495.toFinset_aperySet_genFibSubseqSemigroup`,
  `Papers.arxiv_2507_00495.toFinset_aperySet_genFibSubseqSemigroup_insert`: semigroup
  membership, residue-class minimality, and exact Apéry-set characterizations.

## Source correspondence

Specification file: `Ryan.tex` (`arXiv:2507.00495v1`).

- Subsection 3.3:
  - `\label{Greedy_is_optimum}` — `subseqAperyElem_fibWeight`, `subseqAperyElem_split_top`,
    `subseqAperyElem_split_top_of_mem_Ico`, `subseqAperyElem_add_fibWeight`,
    `subseqAperyElem_sub_fibWeight`, `subseqAperyElem_add_mul_fibWeight`,
    `subseqAperyElem_le_sum_genFib`, `subseqAperyElem_sum_finsupp_le`.
  - `\label{s_increasing}` — `subseqAperyElem_fibWeight_succ_sub_one_add_all`,
    `subseqAperyElem_lt_succ`, `subseqAperyElem_strictMono`.
  - `\label{Apery_set}` — `subseqAperyElem_mem_genFibSubseqSemigroup`, `genFib_add_mul_modEq`,
    `subseqAperyElem_isLeast_modEq`, `aperySet_genFibSubseqSemigroup`,
    `aperySet_genFibSubseqSemigroup_insert`, `toFinset_aperySet_genFibSubseqSemigroup`,
    `toFinset_aperySet_genFibSubseqSemigroup_insert`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_00495

section Helpers

private lemma three_le_lucas_of_two_le {d : ℕ} (hd : 2 ≤ d) : 3 ≤ Nat.lucas d := by
  have h := Nat.lucas_strictMonoOn.monotoneOn (by simp : (2 : ℕ) ∈ Set.Ici 1)
    (by simp only [Set.mem_Ici]; omega : d ∈ Set.Ici 1) hd
  rwa [Nat.lucas_two] at h

private lemma icc_insert_top {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) :
    Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma top_not_mem_icc (a : ℕ) {b : ℕ} (hb : 1 ≤ b) : b ∉ Finset.Icc a (b - 1) := by
  simp only [Finset.mem_Icc]; omega

private lemma icc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b - 1 ≤ c) (hb : 1 ≤ b) :
    Finset.Icc a c = Finset.Icc a (b - 1) ∪ Finset.Icc b c := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega

private lemma icc_split_succ (a j k : ℕ) (haj : a ≤ j + 1) (hjk : j ≤ k) :
    Finset.Icc a k = Finset.Icc a j ∪ Finset.Icc (j + 1) k := by
  simpa [Nat.add_sub_cancel] using icc_split haj (by omega : j + 1 - 1 ≤ k) (by omega)

private lemma icc_disjoint (a : ℕ) {b : ℕ} (hb : 1 ≤ b) (c : ℕ) :
    Disjoint (Finset.Icc a (b - 1)) (Finset.Icc b c) := by
  rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega

private lemma icc_disjoint_succ (a j k : ℕ) :
    Disjoint (Finset.Icc a j) (Finset.Icc (j + 1) k) := by
  simpa [Nat.add_sub_cancel] using icc_disjoint a (by omega : 1 ≤ j + 1) k

private lemma sum_Icc_sub_one {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (c f : ℕ → ℕ)
    (hc : 1 ≤ c k) :
    ∑ i ∈ Finset.Icc 1 m, (if i = k then c k - 1 else c i) * f i + f k =
      ∑ i ∈ Finset.Icc 1 m, c i * f i := by
  have hmem : k ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hk1, hkm⟩
  rw [← Finset.add_sum_erase (Finset.Icc 1 m) (fun i ↦ (if i = k then c k - 1 else c i) * f i)
        hmem,
    ← Finset.add_sum_erase (Finset.Icc 1 m) (fun i ↦ c i * f i) hmem]
  have hcongr : ∑ i ∈ (Finset.Icc 1 m).erase k, (if i = k then c k - 1 else c i) * f i =
      ∑ i ∈ (Finset.Icc 1 m).erase k, c i * f i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  have hmul : c k * f k = (c k - 1) * f k + f k := by
    conv_lhs => rw [← Nat.sub_add_cancel hc, add_mul, one_mul]
  simp only [↓reduceIte, hcongr]
  omega

private lemma sum_Icc_sub_add_one {m k j : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hj1 : 1 ≤ j)
    (hjm : j ≤ m) (c f : ℕ → ℕ) (hc : 1 ≤ c k) :
    ∑ i ∈ Finset.Icc 1 m, ((if i = k then c k - 1 else c i) + if i = j then 1 else 0) * f i +
        f k =
      ∑ i ∈ Finset.Icc 1 m, c i * f i + f j := by
  have hsplit : ∑ i ∈ Finset.Icc 1 m,
        ((if i = k then c k - 1 else c i) + if i = j then 1 else 0) * f i =
      ∑ i ∈ Finset.Icc 1 m, (if i = k then c k - 1 else c i) * f i +
        ∑ i ∈ Finset.Icc 1 m, (if i = j then 1 else 0) * f i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ add_mul _ _ _
  have hit : ∑ i ∈ Finset.Icc 1 m, (if i = j then 1 else 0) * f i = f j := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc, hj1, hjm,
      and_self, ↓reduceIte]
  rw [hsplit, hit]
  have hsub := sum_Icc_sub_one hk1 hkm c f hc
  omega

private lemma sum_Icc_trunc_add_one {m t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) (c f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 m, ((if i ≤ t then c i else 0) + if i = t then 1 else 0) * f i =
      ∑ i ∈ Finset.Icc 1 t, c i * f i + f t := by
  have hsplit : ∑ i ∈ Finset.Icc 1 m,
        ((if i ≤ t then c i else 0) + if i = t then 1 else 0) * f i =
      ∑ i ∈ Finset.Icc 1 m, (if i ≤ t then c i else 0) * f i +
        ∑ i ∈ Finset.Icc 1 m, (if i = t then 1 else 0) * f i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ add_mul _ _ _
  have h1 : ∑ i ∈ Finset.Icc 1 m, (if i ≤ t then c i else 0) * f i =
      ∑ i ∈ Finset.Icc 1 t, c i * f i := by
    rw [icc_split_succ 1 t m (by omega) htm, Finset.sum_union (icc_disjoint_succ 1 t m)]
    have ha : ∑ i ∈ Finset.Icc 1 t, (if i ≤ t then c i else 0) * f i =
        ∑ i ∈ Finset.Icc 1 t, c i * f i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_Icc.mp hi).2]
    have hb : ∑ i ∈ Finset.Icc (t + 1) m, (if i ≤ t then c i else 0) * f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hgt := (Finset.mem_Icc.mp hi).1
        simp [show ¬i ≤ t by omega]
    rw [ha, hb, add_zero]
  have h2 : ∑ i ∈ Finset.Icc 1 m, (if i = t then 1 else 0) * f i = f t := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc, ht1, htm,
      and_self, ↓reduceIte]
  rw [hsplit, h1, h2]

private lemma sum_Icc_tail_lucas {r m d : ℕ} (hrm : r ≤ m) (hd : 3 ≤ Nat.lucas d)
    (c f : ℕ → ℕ) (hcr : c r = Nat.lucas d - 1)
    (hc_gt : ∀ i ∈ Finset.Icc (r + 1) m, c i = Nat.lucas d - 2) :
    ∑ i ∈ Finset.Icc r m, c i * f i =
      (Nat.lucas d - 2) * ∑ i ∈ Finset.Icc r m, f i + f r := by
  have hsplit : Finset.Icc r m = insert r (Finset.Icc (r + 1) m) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hr_not : r ∉ Finset.Icc (r + 1) m := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hr_not, Finset.sum_insert hr_not, mul_add, hcr,
    show Nat.lucas d - 1 = (Nat.lucas d - 2) + 1 by omega, add_mul, one_mul]
  have hcongr : ∑ i ∈ Finset.Icc (r + 1) m, c i * f i =
      (Nat.lucas d - 2) * ∑ i ∈ Finset.Icc (r + 1) m, f i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hc_gt i hi]
  rw [hcongr]; ring

private lemma modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℕ} {m : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end Helpers

section GreedySplittingAndOptimality

/-- Value of `subseqAperyElem` at a pure weight `fibWeight d k`:
`s(F_{k * d} / F_d) = V_{n + k * d}` for `2 ≤ d` and `1 ≤ k`. -/
theorem subseqAperyElem_fibWeight {a b n d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    subseqAperyElem a b n d (fibWeight d k) = genFib a b (n + k * d) := by
  have hw_pos : 0 < fibWeight d k := fibWeight_pos (by omega) hk
  have hlt : fibWeight d k < fibWeight d (k + 1) := fibWeight_lt hd (Nat.lt_succ_self k)
  have hrank : greedyFibRank d (fibWeight d k) = k :=
    (greedyFibRank_eq_iff hd hw_pos).mpr ⟨hk, le_rfl, hlt⟩
  rw [subseqAperyElem_eq_sum hw_pos, hrank, icc_insert_top hk hk,
    Finset.sum_insert (top_not_mem_icc 1 hk), greedyFibCoeff_top hk, Nat.div_self hw_pos, one_mul]
  have htail : ∑ i ∈ Finset.Icc 1 (k - 1),
      greedyFibCoeff d k (fibWeight d k) i * genFib a b (n + i * d) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
    have hk_eq : k = m + 1 := by omega
    rw [hk_eq, greedyFibCoeff_succ, ite_eq_right_iff.mpr (fun heq ↦ by omega)]
    rw [← hk_eq, Nat.div_self hw_pos, one_mul, Nat.sub_self, greedyFibCoeff_zero_target, zero_mul]
  rw [htail, add_zero]

/-- Top-weight decomposition of `subseqAperyElem a b n d x` for `2 ≤ d` and `1 ≤ x`:
`s(x) = λ_k * V_{n + k * d} + s(x - λ_k * F_{k * d} / F_d)` where `k = greedyFibRank d x`. -/
theorem subseqAperyElem_split_top {a b n d x : ℕ} (hd : 2 ≤ d) (hx : 1 ≤ x) :
    subseqAperyElem a b n d x =
      greedyFibCoeff d (greedyFibRank d x) x (greedyFibRank d x) *
          genFib a b (n + greedyFibRank d x * d) +
        subseqAperyElem a b n d
          (x - greedyFibCoeff d (greedyFibRank d x) x (greedyFibRank d x) *
            fibWeight d (greedyFibRank d x)) := by
  set k := greedyFibRank d x
  have hk1 : 1 ≤ k := greedyFibRank_pos hd hx
  have hwk_pos : 0 < fibWeight d k := fibWeight_pos (by omega) hk1
  have htop : greedyFibCoeff d k x k = x / fibWeight d k := greedyFibCoeff_top hk1
  set rem := x - greedyFibCoeff d k x k * fibWeight d k
  have hrem_lt : rem < fibWeight d k := by
    have hdm := Nat.div_add_mod x (fibWeight d k)
    have hmod := Nat.mod_lt x hwk_pos
    dsimp [rem]
    rw [htop, mul_comm (x / fibWeight d k)]
    omega
  have hrank_rem : greedyFibRank d rem ≤ k - 1 := by
    rcases Nat.eq_zero_or_pos rem with hrem0 | hrem_pos
    · rw [hrem0, greedyFibRank_zero]; exact Nat.zero_le _
    · have hle_w := fibWeight_greedyFibRank_le hd hrem_pos
      have hlt_rank : greedyFibRank d rem < k :=
        (fibWeight_strictMono hd).lt_iff_lt.mp (lt_of_le_of_lt hle_w hrem_lt)
      omega
  rw [subseqAperyElem_eq_sum hx, icc_insert_top hk1 hk1,
    Finset.sum_insert (top_not_mem_icc 1 hk1)]
  congr 1
  have htail : ∑ i ∈ Finset.Icc 1 (k - 1),
      greedyFibCoeff d k x i * genFib a b (n + i * d) =
      ∑ i ∈ Finset.Icc 1 (k - 1),
        greedyFibCoeff d (k - 1) rem i * genFib a b (n + i * d) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk1
    have hk_eq : k = m + 1 := by omega
    have hsub_eq : k - 1 = m := by omega
    rw [hsub_eq]
    conv_lhs => rw [hk_eq, greedyFibCoeff_succ, ite_eq_right_iff.mpr (fun heq ↦ by omega)]
    rw [← hk_eq, ← htop]
  rw [htail, subseqAperyElem_eq_sum_of_le hd hrank_rem]

/-- Top-weight decomposition of `subseqAperyElem a b n d x` whenever
`fibWeight d k ≤ x < fibWeight d (k + 1)` for `1 ≤ k` and `2 ≤ d`. -/
theorem subseqAperyElem_split_top_of_mem_Ico {a b n d k x : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hx_lo : fibWeight d k ≤ x) (hx_hi : x < fibWeight d (k + 1)) :
    subseqAperyElem a b n d x =
      greedyFibCoeff d k x k * genFib a b (n + k * d) +
        subseqAperyElem a b n d (x - greedyFibCoeff d k x k * fibWeight d k) := by
  have hx1 : 1 ≤ x := le_trans (fibWeight_pos (by omega) hk) hx_lo
  have hrank : greedyFibRank d x = k := (greedyFibRank_eq_iff hd hx1).mpr ⟨hk, hx_lo, hx_hi⟩
  simpa [hrank] using subseqAperyElem_split_top (a := a) (b := b) (n := n) hd hx1

/-- Additive weight-peeling identity for `subseqAperyElem`: whenever
`y + fibWeight d k < fibWeight d (k + 1)` with `2 ≤ d` and `1 ≤ k`,
`s(y + F_{k * d} / F_d) = s(y) + V_{n + k * d}`. -/
theorem subseqAperyElem_add_fibWeight {a b n d k y : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hy : y + fibWeight d k < fibWeight d (k + 1)) :
    subseqAperyElem a b n d (y + fibWeight d k) =
      subseqAperyElem a b n d y + genFib a b (n + k * d) := by
  set w := fibWeight d k
  have hw_pos : 0 < w := fibWeight_pos (by omega) hk
  have hx1 : 1 ≤ y + w := by omega
  have hrank_x : greedyFibRank d (y + w) = k :=
    (greedyFibRank_eq_iff hd hx1).mpr ⟨hk, Nat.le_add_left w y, hy⟩
  have hx_split := subseqAperyElem_split_top (a := a) (b := b) (n := n) hd hx1
  rw [hrank_x, greedyFibCoeff_top hk] at hx_split
  rw [hx_split]
  have hdiv : (y + w) / w = y / w + 1 := Nat.add_div_right y hw_pos
  have hsub : y + w - (y / w + 1) * w = y - (y / w) * w := by
    rw [add_mul, one_mul]; omega
  rw [hdiv, hsub, add_mul, one_mul]
  rcases lt_or_ge y w with hy_lt | hy_ge
  · simp [Nat.div_eq_of_lt hy_lt, add_comm]
  · have hy1 : 1 ≤ y := le_trans hw_pos hy_ge
    have hrank_y : greedyFibRank d y = k :=
      (greedyFibRank_eq_iff hd hy1).mpr ⟨hk, hy_ge, lt_of_le_of_lt (Nat.le_add_right y w) hy⟩
    have hy_split := subseqAperyElem_split_top (a := a) (b := b) (n := n) hd hy1
    rw [hrank_y, greedyFibCoeff_top hk] at hy_split
    rw [hy_split]; ring

/-- Subtracting a top-rank weight from `x` in `subseqAperyElem`: whenever
`fibWeight d k ≤ x < fibWeight d (k + 1)` with `2 ≤ d` and `1 ≤ k`,
`s(x - F_{k * d} / F_d) + V_{n + k * d} = s(x)`. -/
theorem subseqAperyElem_sub_fibWeight {a b n d k x : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hx_lo : fibWeight d k ≤ x) (hx_hi : x < fibWeight d (k + 1)) :
    subseqAperyElem a b n d (x - fibWeight d k) + genFib a b (n + k * d) =
      subseqAperyElem a b n d x := by
  have hy : (x - fibWeight d k) + fibWeight d k < fibWeight d (k + 1) := by
    rwa [Nat.sub_add_cancel hx_lo]
  have h := (subseqAperyElem_add_fibWeight (a := a) (b := b) (n := n) hd hk hy).symm
  rwa [Nat.sub_add_cancel hx_lo] at h

/-- Multi-step additive weight-peeling identity for `subseqAperyElem`: whenever
`y + c * fibWeight d k < fibWeight d (k + 1)` with `2 ≤ d` and `1 ≤ k`,
`s(y + c * F_{k * d} / F_d) = s(y) + c * V_{n + k * d}`. -/
theorem subseqAperyElem_add_mul_fibWeight {a b n d k c y : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hy : y + c * fibWeight d k < fibWeight d (k + 1)) :
    subseqAperyElem a b n d (y + c * fibWeight d k) =
      subseqAperyElem a b n d y + c * genFib a b (n + k * d) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hy' : y + c * fibWeight d k < fibWeight d (k + 1) := by
      have : y + c * fibWeight d k ≤ y + (c + 1) * fibWeight d k := by
        rw [add_mul, one_mul]; omega
      omega
    have hstep : y + (c + 1) * fibWeight d k = (y + c * fibWeight d k) + fibWeight d k := by ring
    rw [hstep, subseqAperyElem_add_fibWeight hd hk (hstep ▸ hy), ih hy']
    ring

private lemma greedy_case2_tail {a b n d k σ : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hd_even : Even d)
    (hk2 : 2 ≤ k) (hσ_lo : fibWeight d k ≤ σ)
    (hσ''_hi : σ - fibWeight d (k - 1) < fibWeight d k) :
    ∃ r ∈ Finset.Icc 1 (k - 1),
      σ = ∑ i ∈ Finset.Icc 1 (r - 1),
          greedyFibCoeff d (k - 1) (σ - fibWeight d (k - 1)) i * fibWeight d i +
          fibWeight d k + fibWeight d (r - 1) ∧
      subseqAperyElem a b n d (σ - fibWeight d (k - 1)) + genFib a b (n + (k - 1) * d) =
        ∑ i ∈ Finset.Icc 1 (r - 1),
            greedyFibCoeff d (k - 1) (σ - fibWeight d (k - 1)) i * genFib a b (n + i * d) +
            genFib a b (n + k * d) + genFib a b (n + (r - 1) * d) := by
  have hk1 : 1 ≤ k := by omega
  have h2w : 2 * fibWeight d (k - 1) < fibWeight d k := by
    simpa [Nat.sub_add_cancel hk1] using
      two_mul_fibWeight_lt hd hd_even (k := k - 1) (by omega)
  set σ'' := σ - fibWeight d (k - 1)
  have hσ''_lo : fibWeight d (k - 1) ≤ σ'' := by omega
  have hσ''_pos : 1 ≤ σ'' := le_trans (fibWeight_pos (by omega) (by omega)) hσ''_lo
  have hrank'' : greedyFibRank d σ'' = k - 1 :=
    (greedyFibRank_eq_iff hd hσ''_pos).mpr ⟨by omega, hσ''_lo, by rwa [Nat.sub_add_cancel hk1]⟩
  let l'' := greedyFibCoeff d (k - 1) σ''
  have hl''_w : ∑ i ∈ Finset.Icc 1 (k - 1), l'' i * fibWeight d i = σ'' :=
    sum_greedyFibCoeff_mul_fibWeight (by omega) (by omega)
  have hl''_s : subseqAperyElem a b n d σ'' =
      ∑ i ∈ Finset.Icc 1 (k - 1), l'' i * genFib a b (n + i * d) := by
    rw [subseqAperyElem_eq_sum hσ''_pos, hrank'']
  have hl''_le : ∀ i ∈ Finset.Icc 1 (k - 1), l'' i ≤ Nat.lucas d - 1 := by
    have h := (greedyFibCoeff_le_and_one_le_top hd hd_even hσ''_pos).1
    rwa [hrank''] at h
  have hL3 : 3 ≤ Nat.lucas d := three_le_lucas_of_two_le hd
  let T := (Finset.Icc 1 (k - 1)).filter fun i ↦ l'' i ≠ Nat.lucas d - 2
  have hT : T.Nonempty := by
    by_contra hT_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hT_empty
    have hall : ∀ i ∈ Finset.Icc 1 (k - 1), l'' i = Nat.lucas d - 2 := fun i hi ↦ by
      by_contra hne
      have hmem : i ∈ T := Finset.mem_filter.mpr ⟨hi, hne⟩
      rw [hT_empty] at hmem
      exact Finset.notMem_empty i hmem
    have hsum_all : σ'' = (Nat.lucas d - 2) * ∑ i ∈ Finset.Icc 1 (k - 1), fibWeight d i := by
      rw [← hl''_w, Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hall i hi]
    have htel := lucas_sub_two_mul_sum_fibWeight_one (k := k - 1) (d := d) (by omega) hd hd_even
    rw [Nat.sub_add_cancel hk1] at htel
    have hle_w : fibWeight d (k - 1) ≤ fibWeight d k := fibWeight_mono d (by omega)
    omega
  set r := T.max' hT
  have hr_filter := Finset.mem_filter.mp (Finset.max'_mem T hT)
  have hr_icc := Finset.mem_Icc.mp hr_filter.1
  have hr1 : 1 ≤ r := hr_icc.1
  have hr_le : r ≤ k - 1 := hr_icc.2
  have hr_gt : ∀ i ∈ Finset.Icc (r + 1) (k - 1), l'' i = Nat.lucas d - 2 := fun i hi ↦ by
    simp only [Finset.mem_Icc] at hi
    by_contra hne
    have hle := Finset.le_max' T i
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi.2⟩, hne⟩)
    omega
  have hlr : l'' r = Nat.lucas d - 1 := by
    have hle_r := hl''_le r (Finset.mem_Icc.mpr hr_icc)
    have hlt_or_eq : l'' r < Nat.lucas d - 2 ∨ l'' r = Nat.lucas d - 1 := by
      have := hr_filter.2; change l'' r ≠ Nat.lucas d - 2 at this; omega
    rcases hlt_or_eq with hlt_r | h_eq
    · exfalso
      have hrec := greedyFibCoeff_rec (d := d) (k := k - 1) (x := σ'') (j := r) hr1 hr_le
      change l'' r = (σ'' - ∑ i ∈ Finset.Icc (r + 1) (k - 1), l'' i * fibWeight d i) /
        fibWeight d r at hrec
      have hstep : ∀ m, 1 ≤ m →
          (Nat.lucas d - 2) * fibWeight d m ≤ fibWeight d (m + 1) - fibWeight d m := by
        intro m hm1
        rcases eq_or_lt_of_le hm1 with rfl | hm2
        · rw [fibWeight_one (by omega), mul_one, show 1 + 1 = 2 from rfl, fibWeight_two (by omega)]
          omega
        · have hrec_w := fibWeight_add_sub_two (d := d) (k := m + 1) hd hd_even (by omega)
          rw [show m + 1 - 1 = m from rfl, show m + 1 - 2 = m - 1 by omega] at hrec_w
          have hlt_w := fibWeight_lt hd (by omega : m - 1 < m)
          have hle_L : Nat.lucas d * fibWeight d m =
              (Nat.lucas d - 2) * fibWeight d m + 2 * fibWeight d m := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ Nat.lucas d), add_mul]
          omega
      have htail_ge : (Nat.lucas d - 2) * fibWeight d r ≤
          σ'' - ∑ i ∈ Finset.Icc (r + 1) (k - 1), l'' i * fibWeight d i := by
        rcases eq_or_lt_of_le hr_le with hr_eq | hr_lt
        · rw [hr_eq, Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.sub_zero]
          have hs_r := hstep r hr1
          rw [hr_eq, Nat.sub_add_cancel hk1] at hs_r
          omega
        · have htel := lucas_sub_two_mul_sum_fibWeight (t := r + 1) (k := k - 1) (d := d)
            (by omega) (by omega) hd hd_even
          rw [Nat.sub_add_cancel hk1, Nat.add_sub_cancel] at htel
          have htail_eq : ∑ i ∈ Finset.Icc (r + 1) (k - 1), l'' i * fibWeight d i =
              (fibWeight d k - fibWeight d (k - 1)) - (fibWeight d (r + 1) - fibWeight d r) := by
            rw [← htel, Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by rw [hr_gt i hi]
          rw [htail_eq]
          have hle_wk := fibWeight_mono d (by omega : k - 1 ≤ k)
          have hle_wr := fibWeight_mono d (by omega : r ≤ r + 1)
          have hpos : 0 < (Nat.lucas d - 2) * ∑ i ∈ Finset.Icc (r + 1) (k - 1), fibWeight d i :=
            Nat.mul_pos (by omega) (Finset.sum_pos
              (fun i hi ↦ fibWeight_pos (by omega) (by have := (Finset.mem_Icc.mp hi).1; omega))
              ⟨r + 1, Finset.mem_Icc.mpr ⟨le_rfl, hr_lt⟩⟩)
          have hs_r := hstep r hr1
          omega
      have hwr_pos := fibWeight_pos (by omega : 1 ≤ d) hr1
      have hdiv_le := Nat.div_le_div_right (c := fibWeight d r) htail_ge
      rw [Nat.mul_div_cancel _ hwr_pos, ← hrec] at hdiv_le
      omega
    · exact h_eq
  have htail_split : Finset.Icc 1 (k - 1) = Finset.Icc 1 (r - 1) ∪ Finset.Icc r (k - 1) :=
    icc_split hr1 (by omega) hr1
  have htail_disj : Disjoint (Finset.Icc 1 (r - 1)) (Finset.Icc r (k - 1)) :=
    icc_disjoint 1 hr1 (k - 1)
  have htel_w := lucas_sub_two_mul_sum_fibWeight (t := r) (k := k - 1) (d := d)
    hr1 hr_le hd hd_even
  rw [Nat.sub_add_cancel hk1] at htel_w
  have hpos_w : 0 < (Nat.lucas d - 2) * ∑ i ∈ Finset.Icc r (k - 1), fibWeight d i :=
    Nat.mul_pos (by omega) (Finset.sum_pos
      (fun i hi ↦ fibWeight_pos (by omega) (by have := (Finset.mem_Icc.mp hi).1; omega))
      ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, hr_le⟩⟩)
  have hle_wk := fibWeight_mono d (by omega : k - 1 ≤ k)
  have hle_wr := fibWeight_mono d (by omega : r - 1 ≤ r)
  have htail_r_w := sum_Icc_tail_lucas hr_le hL3 l'' (fibWeight d) hlr hr_gt
  have htail_r_V := sum_Icc_tail_lucas hr_le hL3 l'' (fun i ↦ genFib a b (n + i * d)) hlr hr_gt
  have htel_V := lucas_sub_two_mul_sum_genFib_add (a := a) (b := b) (n := n)
    (t := r) (k := k - 1) (d := d) hn hr1 hr_le hd hd_even
  rw [Nat.sub_add_cancel hk1] at htel_V
  have hsum_w_eq : ∑ i ∈ Finset.Icc 1 (r - 1), l'' i * fibWeight d i +
      ∑ i ∈ Finset.Icc r (k - 1), l'' i * fibWeight d i = σ'' := by
    rw [← Finset.sum_union htail_disj, ← htail_split, hl''_w]
  have hsum_V_eq : ∑ i ∈ Finset.Icc 1 (r - 1), l'' i * genFib a b (n + i * d) +
      ∑ i ∈ Finset.Icc r (k - 1), l'' i * genFib a b (n + i * d) =
      subseqAperyElem a b n d σ'' := by
    rw [← Finset.sum_union htail_disj, ← htail_split, hl''_s]
  refine ⟨r, Finset.mem_Icc.mpr hr_icc, ?_, ?_⟩
  · change σ = ∑ i ∈ Finset.Icc 1 (r - 1), l'' i * fibWeight d i + fibWeight d k +
      fibWeight d (r - 1)
    omega
  · change subseqAperyElem a b n d σ'' + genFib a b (n + (k - 1) * d) =
      ∑ i ∈ Finset.Icc 1 (r - 1), l'' i * genFib a b (n + i * d) +
        genFib a b (n + k * d) + genFib a b (n + (r - 1) * d)
    omega

/-- **Greedy Optimality**: for any nonnegative integer sequence `α : ℕ → ℕ`, the greedy candidate
`s(∑_{i=1}^m α_i F_{id} / F_d)` is at most `∑_{i=1}^m α_i V_{n + id}` whenever `1 ≤ n`, `2 ≤ d`,
and `Even d`. (When the weighted sum is `0`, both sides hold trivially since `s(0) = 0`.) -/
theorem subseqAperyElem_le_sum_genFib {a b n d m : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) (α : ℕ → ℕ) :
    subseqAperyElem a b n d (∑ i ∈ Finset.Icc 1 m, α i * fibWeight d i) ≤
      ∑ i ∈ Finset.Icc 1 m, α i * genFib a b (n + i * d) := by
  have hmain : ∀ σ m (α : ℕ → ℕ),
      ∑ i ∈ Finset.Icc 1 m, α i * fibWeight d i = σ →
      subseqAperyElem a b n d σ ≤ ∑ i ∈ Finset.Icc 1 m, α i * genFib a b (n + i * d) := by
    intro σ
    induction σ using Nat.strong_induction_on with
    | ind σ ih =>
      intro m α hσ
      rcases Nat.eq_zero_or_pos σ with rfl | hσ_pos
      · rw [subseqAperyElem_zero]; exact Nat.zero_le _
      · let S := (Finset.Icc 1 m).filter fun i ↦ α i ≠ 0
        have hS : S.Nonempty := by
          by_contra hS_empty
          rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
          have h0 : ∑ i ∈ Finset.Icc 1 m, α i * fibWeight d i = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hα0 : α i = 0 := by
                by_contra hne
                have hmem : i ∈ S := Finset.mem_filter.mpr ⟨hi, hne⟩
                rw [hS_empty] at hmem
                exact Finset.notMem_empty i hmem
              rw [hα0, zero_mul]
          omega
        set m₀ := S.max' hS
        have hm₀_filter := Finset.mem_filter.mp (Finset.max'_mem S hS)
        have hm₀_icc := Finset.mem_Icc.mp hm₀_filter.1
        have hm₀_1 : 1 ≤ m₀ := hm₀_icc.1
        have hm₀_m : m₀ ≤ m := hm₀_icc.2
        have hα_pos : 1 ≤ α m₀ := Nat.pos_of_ne_zero hm₀_filter.2
        have htail_zero : ∑ i ∈ Finset.Icc (m₀ + 1) m, α i * fibWeight d i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          simp only [Finset.mem_Icc] at hi
          have hα0 : α i = 0 := by
            by_contra hne
            have hle := Finset.le_max' S i
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi.2⟩, hne⟩)
            omega
          rw [hα0, zero_mul]
        have hσ₀ : ∑ i ∈ Finset.Icc 1 m₀, α i * fibWeight d i = σ := by
          rw [← hσ, icc_split_succ 1 m₀ m (by omega) hm₀_m,
            Finset.sum_union (icc_disjoint_succ 1 m₀ m), htail_zero, add_zero]
        have hle_sum : ∑ i ∈ Finset.Icc 1 m₀, α i * genFib a b (n + i * d) ≤
            ∑ i ∈ Finset.Icc 1 m, α i * genFib a b (n + i * d) :=
          Finset.sum_le_sum_of_subset fun i hi ↦ by
            simp only [Finset.mem_Icc] at hi ⊢; exact ⟨hi.1, le_trans hi.2 hm₀_m⟩
        refine le_trans ?_ hle_sum
        set k := greedyFibRank d σ
        have hk1 : 1 ≤ k := greedyFibRank_pos hd hσ_pos
        have hσ_lo : fibWeight d k ≤ σ := fibWeight_greedyFibRank_le hd hσ_pos
        have hσ_hi : σ < fibWeight d (k + 1) := lt_fibWeight_greedyFibRank_succ hd hσ_pos
        have hm₀_le : m₀ ≤ k := by
          by_contra! hkm₀
          have hle1 : fibWeight d (k + 1) ≤ fibWeight d m₀ := fibWeight_mono d hkm₀
          have hle2 : fibWeight d m₀ ≤ α m₀ * fibWeight d m₀ := Nat.le_mul_of_pos_left _ hα_pos
          have hle3 : α m₀ * fibWeight d m₀ ≤ σ := by
            rw [← hσ₀]
            exact Finset.single_le_sum (f := fun i ↦ α i * fibWeight d i)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hm₀_1, le_rfl⟩)
          omega
        let α' : ℕ → ℕ := fun i ↦ if i = m₀ then α m₀ - 1 else α i
        have hσ'_w : ∑ i ∈ Finset.Icc 1 m₀, α' i * fibWeight d i + fibWeight d m₀ = σ := by
          simpa [α', hσ₀] using sum_Icc_sub_one hm₀_1 le_rfl α (fibWeight d) hα_pos
        have hσ'_V : ∑ i ∈ Finset.Icc 1 m₀, α' i * genFib a b (n + i * d) +
            genFib a b (n + m₀ * d) =
            ∑ i ∈ Finset.Icc 1 m₀, α i * genFib a b (n + i * d) :=
          sum_Icc_sub_one hm₀_1 le_rfl α (fun i ↦ genFib a b (n + i * d)) hα_pos
        rcases eq_or_lt_of_le hm₀_le with hm₀_eq | hm₀_lt
        · have hwk_pos : 0 < fibWeight d m₀ := fibWeight_pos (by omega) hm₀_1
          have hIH := ih (σ - fibWeight d m₀) (by omega) m₀ α' (by omega)
          have hadd := Nat.add_le_add_right hIH (genFib a b (n + m₀ * d))
          rw [hσ'_V] at hadd
          have hsub_s := subseqAperyElem_sub_fibWeight (a := a) (b := b) (n := n)
            hd hk1 hσ_lo hσ_hi
          rw [← hm₀_eq] at hsub_s
          omega
        · set σ' := σ - fibWeight d m₀
          have hwm₀_lt : fibWeight d m₀ < fibWeight d k := fibWeight_lt hd hm₀_lt
          have hwm₀_pos : 0 < fibWeight d m₀ := fibWeight_pos (by omega) hm₀_1
          have hσ'_pos : 1 ≤ σ' := by omega
          have hIH' := ih σ' (by omega) m₀ α' (by omega)
          by_cases hcase : fibWeight d k ≤ σ'
          · have hrank' : greedyFibRank d σ' = k :=
              (greedyFibRank_eq_iff hd hσ'_pos).mpr ⟨hk1, hcase, by omega⟩
            let l' := greedyFibCoeff d k σ'
            have hl'_top : 1 ≤ l' k := by
              have h := (greedyFibCoeff_le_and_one_le_top hd hd_even hσ'_pos).2
              rwa [hrank'] at h
            have hl'_w : ∑ i ∈ Finset.Icc 1 k, l' i * fibWeight d i = σ' :=
              sum_greedyFibCoeff_mul_fibWeight (by omega) hk1
            have hl'_s : subseqAperyElem a b n d σ' =
                ∑ i ∈ Finset.Icc 1 k, l' i * genFib a b (n + i * d) := by
              rw [subseqAperyElem_eq_sum hσ'_pos, hrank']
            let β : ℕ → ℕ := fun i ↦
              (if i = k then l' k - 1 else l' i) + (if i = m₀ then 1 else 0)
            have hβ_w : ∑ i ∈ Finset.Icc 1 k, β i * fibWeight d i = σ - fibWeight d k := by
              have h := sum_Icc_sub_add_one hk1 le_rfl hm₀_1 hm₀_lt.le l' (fibWeight d) hl'_top
              change ∑ i ∈ Finset.Icc 1 k, β i * fibWeight d i + fibWeight d k = _ at h
              omega
            have hβ_V : ∑ i ∈ Finset.Icc 1 k, β i * genFib a b (n + i * d) +
                genFib a b (n + k * d) =
                subseqAperyElem a b n d σ' + genFib a b (n + m₀ * d) := by
              have h := sum_Icc_sub_add_one hk1 le_rfl hm₀_1 hm₀_lt.le l'
                (fun i ↦ genFib a b (n + i * d)) hl'_top
              change ∑ i ∈ Finset.Icc 1 k, β i * genFib a b (n + i * d) +
                genFib a b (n + k * d) = _ at h
              rwa [hl'_s]
            have hwk_pos : 0 < fibWeight d k := fibWeight_pos (by omega) hk1
            have hIH_k := ih (σ - fibWeight d k) (by omega) k β hβ_w
            have hstep1 := Nat.add_le_add_right hIH_k (genFib a b (n + k * d))
            rw [subseqAperyElem_sub_fibWeight hd hk1 hσ_lo hσ_hi, hβ_V] at hstep1
            omega
          · push Not at hcase
            have hk2 : 2 ≤ k := by omega
            have hwm₀_le : fibWeight d m₀ ≤ fibWeight d (k - 1) := fibWeight_mono d (by omega)
            have hwm1_pos : 0 < fibWeight d (k - 1) := fibWeight_pos (by omega) (by omega)
            set σ'' := σ - fibWeight d (k - 1)
            have h2w : 2 * fibWeight d (k - 1) < fibWeight d k := by
              simpa [Nat.sub_add_cancel hk1] using
                two_mul_fibWeight_lt hd hd_even (k := k - 1) (by omega)
            have hσ'_lo : fibWeight d (k - 1) ≤ σ' := by omega
            have hrank' : greedyFibRank d σ' = k - 1 :=
              (greedyFibRank_eq_iff hd hσ'_pos).mpr
                ⟨by omega, hσ'_lo, by rwa [Nat.sub_add_cancel hk1]⟩
            let l' := greedyFibCoeff d (k - 1) σ'
            have hl'_top : 1 ≤ l' (k - 1) := by
              have h := (greedyFibCoeff_le_and_one_le_top hd hd_even hσ'_pos).2
              rwa [hrank'] at h
            have hl'_w : ∑ i ∈ Finset.Icc 1 (k - 1), l' i * fibWeight d i = σ' :=
              sum_greedyFibCoeff_mul_fibWeight (by omega) (by omega)
            have hl'_s : subseqAperyElem a b n d σ' =
                ∑ i ∈ Finset.Icc 1 (k - 1), l' i * genFib a b (n + i * d) := by
              rw [subseqAperyElem_eq_sum hσ'_pos, hrank']
            let γ : ℕ → ℕ := fun i ↦
              (if i = k - 1 then l' (k - 1) - 1 else l' i) + (if i = m₀ then 1 else 0)
            have hγ_w : ∑ i ∈ Finset.Icc 1 (k - 1), γ i * fibWeight d i = σ'' := by
              have h := sum_Icc_sub_add_one (by omega : 1 ≤ k - 1) le_rfl hm₀_1
                (by omega : m₀ ≤ k - 1) l' (fibWeight d) hl'_top
              change ∑ i ∈ Finset.Icc 1 (k - 1), γ i * fibWeight d i + fibWeight d (k - 1) = _ at h
              omega
            have hγ_V : ∑ i ∈ Finset.Icc 1 (k - 1), γ i * genFib a b (n + i * d) +
                genFib a b (n + (k - 1) * d) =
                subseqAperyElem a b n d σ' + genFib a b (n + m₀ * d) := by
              have h := sum_Icc_sub_add_one (by omega : 1 ≤ k - 1) le_rfl hm₀_1
                (by omega : m₀ ≤ k - 1) l' (fun i ↦ genFib a b (n + i * d)) hl'_top
              change ∑ i ∈ Finset.Icc 1 (k - 1), γ i * genFib a b (n + i * d) +
                genFib a b (n + (k - 1) * d) = _ at h
              rwa [hl'_s]
            have hIH'' := ih σ'' (by omega) (k - 1) γ hγ_w
            have hs''_le : subseqAperyElem a b n d σ'' + genFib a b (n + (k - 1) * d) ≤
                subseqAperyElem a b n d σ' + genFib a b (n + m₀ * d) := by
              have hadd := Nat.add_le_add_right hIH'' (genFib a b (n + (k - 1) * d))
              rwa [hγ_V] at hadd
            obtain ⟨r, hr_mem, hσ_decomp, hs''_decomp⟩ :=
              greedy_case2_tail (a := a) (b := b) hn hd hd_even hk2 hσ_lo (by omega)
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr_mem).1
            have hr_le : r ≤ k - 1 := (Finset.mem_Icc.mp hr_mem).2
            let l'' := greedyFibCoeff d (k - 1) σ''
            have hσ_final : subseqAperyElem a b n d σ ≤
                ∑ i ∈ Finset.Icc 1 (r - 1), l'' i * genFib a b (n + i * d) +
                  genFib a b (n + k * d) + genFib a b (n + (r - 1) * d) := by
              rcases eq_or_lt_of_le hr1 with hr_eq1 | hr2
              · have hσ_eq : σ = fibWeight d k := by
                  rw [← hr_eq1] at hσ_decomp; simpa using hσ_decomp
                rw [hσ_eq, subseqAperyElem_fibWeight hd hk1, ← hr_eq1]
                simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
                  Finset.sum_empty, zero_add, zero_mul, add_zero]
                exact Nat.le_add_right _ _
              · let δ : ℕ → ℕ := fun i ↦
                  (if i ≤ r - 1 then l'' i else 0) + (if i = r - 1 then 1 else 0)
                have hδ_w := sum_Icc_trunc_add_one (by omega : 1 ≤ r - 1)
                  (by omega : r - 1 ≤ k - 1) l'' (fibWeight d)
                have hδ_V : ∑ i ∈ Finset.Icc 1 (k - 1), δ i * genFib a b (n + i * d) =
                    ∑ i ∈ Finset.Icc 1 (r - 1), l'' i * genFib a b (n + i * d) +
                      genFib a b (n + (r - 1) * d) :=
                  sum_Icc_trunc_add_one (by omega : 1 ≤ r - 1) (by omega : r - 1 ≤ k - 1)
                    l'' (fun i ↦ genFib a b (n + i * d))
                have hwk_pos : 0 < fibWeight d k := fibWeight_pos (by omega) hk1
                have hδ_eq : ∑ i ∈ Finset.Icc 1 (k - 1), δ i * fibWeight d i =
                    σ - fibWeight d k := by
                  change ∑ i ∈ Finset.Icc 1 (k - 1), δ i * fibWeight d i =
                    ∑ i ∈ Finset.Icc 1 (r - 1), l'' i * fibWeight d i + fibWeight d (r - 1) at hδ_w
                  dsimp [l'', σ''] at hδ_w hσ_decomp
                  omega
                have hIH_δ := ih (σ - fibWeight d k) (by omega) (k - 1) δ hδ_eq
                rw [hδ_V] at hIH_δ
                have hsub_s := subseqAperyElem_sub_fibWeight (a := a) (b := b) (n := n)
                  hd hk1 hσ_lo hσ_hi
                omega
            change subseqAperyElem a b n d σ'' + genFib a b (n + (k - 1) * d) =
              ∑ i ∈ Finset.Icc 1 (r - 1), l'' i * genFib a b (n + i * d) +
                genFib a b (n + k * d) + genFib a b (n + (r - 1) * d) at hs''_decomp
            omega
  exact hmain _ m α rfl

/-- `Finsupp` variant of greedy optimality (`subseqAperyElem_le_sum_genFib`):
`s(u.sum fun i c ↦ c * fibWeight d i) ≤ u.sum fun i c ↦ c * genFib a b (n + i * d)`. -/
theorem subseqAperyElem_sum_finsupp_le {a b n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hd_even : Even d) (u : ℕ →₀ ℕ) :
    subseqAperyElem a b n d (u.sum fun i c ↦ c * fibWeight d i) ≤
      u.sum fun i c ↦ c * genFib a b (n + i * d) := by
  classical
  let m := if h : u.support.Nonempty then u.support.max' h else 0
  have hle_m : ∀ i ∈ u.support, i ≤ m := fun i hi ↦ by
    have hne : u.support.Nonempty := ⟨i, hi⟩
    simpa [m, hne] using Finset.le_max' u.support i hi
  have hsub : u.support ⊆ insert 0 (Finset.Icc 1 m) := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · exact Or.inl rfl
    · exact Or.inr ⟨hi_pos, hle_m i hi⟩
  have hsum_w : (u.sum fun i c ↦ c * fibWeight d i) =
      ∑ i ∈ Finset.Icc 1 m, u i * fibWeight d i := by
    rw [Finsupp.sum, Finset.sum_subset hsub (fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]),
      Finset.sum_insert (by simp), fibWeight_zero, mul_zero, zero_add]
  have hsum_V : ∑ i ∈ Finset.Icc 1 m, u i * genFib a b (n + i * d) ≤
      (u.sum fun i c ↦ c * genFib a b (n + i * d)) := by
    rw [Finsupp.sum, Finset.sum_subset hsub (fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]),
      Finset.sum_insert (by simp)]
    exact Nat.le_add_left _ _
  rw [hsum_w]
  exact le_trans (subseqAperyElem_le_sum_genFib hn hd hd_even u) hsum_V

end GreedySplittingAndOptimality

section StrictMonotonicityAndAperySet

/-- Extension of `subseqAperyElem_fibWeight_succ_sub_one_add` to all `1 ≤ k` (including `k = 1`):
`s(F_{(k+1)d} / F_d - 1) + V_{n + d} = V_{n + (k + 1) * d} + V_n`. -/
theorem subseqAperyElem_fibWeight_succ_sub_one_add_all {a b n d k : ℕ} (hn : 1 ≤ n)
    (hd : 2 ≤ d) (hd_even : Even d) (hk : 1 ≤ k) :
    subseqAperyElem a b n d (fibWeight d (k + 1) - 1) + genFib a b (n + d) =
      genFib a b (n + (k + 1) * d) + genFib a b n := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hL3 := three_le_lucas_of_two_le hd
    have h2 : fibWeight d (1 + 1) - 1 = Nat.lucas d - 1 := by
      rw [show 1 + 1 = 2 from rfl, fibWeight_two (by omega)]
    have hrank : greedyFibRank d (Nat.lucas d - 1) = 1 :=
      (greedyFibRank_eq_iff hd (by omega)).mpr ⟨le_rfl,
        by rw [fibWeight_one (by omega)]; omega,
        by rw [show 1 + 1 = 2 from rfl, fibWeight_two (by omega)]; omega⟩
    rw [h2, subseqAperyElem_eq_sum (by omega), hrank, Finset.Icc_self, Finset.sum_singleton,
      greedyFibCoeff_top le_rfl, fibWeight_one (by omega), Nat.div_one, one_mul]
    have hrec := genFib_add_mul_eq_lucas_mul_sub (a := a) (b := b) hn le_rfl hd hd_even
    rw [Nat.sub_self, zero_mul, add_zero, one_mul] at hrec
    have hmul : Nat.lucas d * genFib a b (n + d) =
        (Nat.lucas d - 1) * genFib a b (n + d) + genFib a b (n + d) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ Nat.lucas d), add_mul, one_mul]
    omega
  · exact subseqAperyElem_fibWeight_succ_sub_one_add hn hd hd_even hk2

/-- One-step strict increase `s(m) < s(m + 1)` for all `m : ℕ` (`0 < a`, `0 < b`, `1 ≤ n`,
even `d ≥ 2`). -/
theorem subseqAperyElem_lt_succ {a b n d m : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n)
    (hd : 2 ≤ d) (hd_even : Even d) :
    subseqAperyElem a b n d m < subseqAperyElem a b n d (m + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [subseqAperyElem_zero, zero_add, subseqAperyElem_one hd]
      exact genFib_pos ha hb (by omega)
    · set k := greedyFibRank d m
      have hk1 : 1 ≤ k := greedyFibRank_pos hd hm_pos
      have hm_lo : fibWeight d k ≤ m := fibWeight_greedyFibRank_le hd hm_pos
      have hm_hi : m < fibWeight d (k + 1) := lt_fibWeight_greedyFibRank_succ hd hm_pos
      rcases eq_or_lt_of_le (by omega : m + 1 ≤ fibWeight d (k + 1)) with hsucc_eq | hsucc_lt
      · have hm_eq : m = fibWeight d (k + 1) - 1 := by omega
        have h1 := subseqAperyElem_fibWeight_succ_sub_one_add_all (a := a) (b := b)
          hn hd hd_even hk1
        have h2 : subseqAperyElem a b n d (m + 1) = genFib a b (n + (k + 1) * d) := by
          rw [hsucc_eq]
          exact subseqAperyElem_fibWeight hd (by omega)
        have hlt_V : genFib a b n < genFib a b (n + d) := genFib_lt_add_even ha hb hn hd
        rw [hm_eq] at *
        omega
      · have hwk_pos : 0 < fibWeight d k := fibWeight_pos (by omega) hk1
        have hih := ih (m - fibWeight d k) (by omega)
        have h_lhs : subseqAperyElem a b n d m =
            subseqAperyElem a b n d (m - fibWeight d k) + genFib a b (n + k * d) := by
          have hy : (m - fibWeight d k) + fibWeight d k < fibWeight d (k + 1) := by
            rwa [Nat.sub_add_cancel hm_lo]
          simpa [Nat.sub_add_cancel hm_lo] using
            subseqAperyElem_add_fibWeight (a := a) (b := b) (n := n) hd hk1 hy
        have h_rhs : subseqAperyElem a b n d (m + 1) =
            subseqAperyElem a b n d (m - fibWeight d k + 1) + genFib a b (n + k * d) := by
          have hy : (m - fibWeight d k + 1) + fibWeight d k < fibWeight d (k + 1) := by omega
          have heq : (m - fibWeight d k + 1) + fibWeight d k = m + 1 := by omega
          simpa [heq] using subseqAperyElem_add_fibWeight (a := a) (b := b) (n := n) hd hk1 hy
        omega

/-- Strict monotonicity of `subseqAperyElem a b n d` on `ℕ` (`0 < a`, `0 < b`, `1 ≤ n`, even
`d ≥ 2`). -/
theorem subseqAperyElem_strictMono {a b n d : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n)
    (hd : 2 ≤ d) (hd_even : Even d) :
    StrictMono (subseqAperyElem a b n d) :=
  strictMono_nat_of_lt_succ fun _ ↦ subseqAperyElem_lt_succ ha hb hn hd hd_even

/-- Every value `subseqAperyElem a b n d x` lies in `genFibSubseqSemigroup a b n d`. -/
theorem subseqAperyElem_mem_genFibSubseqSemigroup {a b n d x : ℕ} :
    subseqAperyElem a b n d x ∈ genFibSubseqSemigroup a b n d := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [subseqAperyElem_zero]
    exact (genFibSubseqSemigroup a b n d).zero_mem
  · rw [subseqAperyElem_eq_sum hx]
    refine (genFibSubseqSemigroup a b n d).sum_mem fun i _ ↦ ?_
    rw [← smul_eq_mul]
    exact (genFibSubseqSemigroup a b n d).nsmul_mem
      (genFib_add_mul_mem_genFibSubseqSemigroup a b n d i) _

/-- Congruence `V_{n + i * d} ≡ (F_{i * d} / F_d) * V_{n + d} [MOD V_n]` for `1 ≤ n`, `1 ≤ i`,
and even `2 ≤ d`. -/
theorem genFib_add_mul_modEq {a b n d i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) (hd : 2 ≤ d)
    (hd_even : Even d) :
    genFib a b (n + i * d) ≡ fibWeight d i * genFib a b (n + d) [MOD genFib a b n] := by
  rw [Nat.modEq_iff_dvd]
  have hid := genFib_add_mul_eq_div (a := a) (b := b) hn hi hd hd_even
  refine ⟨((fibWeight d (i - 1) : ℕ) : ℤ), ?_⟩
  have hw1 : fibWeight d i = Nat.fib (i * d) / Nat.fib d := fibWeight_def d i
  have hw2 : fibWeight d (i - 1) = Nat.fib ((i - 1) * d) / Nat.fib d := fibWeight_def d (i - 1)
  rw [← hw1, ← hw2] at hid
  push_cast
  linarith

/-- Residue-class minimality of `subseqAperyElem`: for every `x < V_n`, `s(x)` is the least element
of `genFibSubseqSemigroup a b n d` congruent to `V_{n + d} * x` modulo `V_n`. -/
theorem subseqAperyElem_isLeast_modEq {a b n d x : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n)
    (hd : 2 ≤ d) (hd_even : Even d) (hab : a.Coprime b)
    (hnd : (genFib a b n).Coprime (Nat.fib d)) (hx : x < genFib a b n) :
    IsLeast {t ∈ genFibSubseqSemigroup a b n d | t ≡ genFib a b (n + d) * x [MOD genFib a b n]}
      (subseqAperyElem a b n d x) := by
  let S := genFibSubseqSemigroup a b n d
  have hmem : subseqAperyElem a b n d x ∈ S := subseqAperyElem_mem_genFibSubseqSemigroup
  have hmod : subseqAperyElem a b n d x ≡ genFib a b (n + d) * x [MOD genFib a b n] := by
    rcases Nat.eq_zero_or_pos x with rfl | hx_pos
    · simp [Nat.ModEq]
    · exact subseqAperyElem_modEq hn hd hd_even hx_pos
  refine ⟨⟨hmem, hmod⟩, fun t ⟨htS, htmod⟩ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
  · rw [subseqAperyElem_zero]; exact Nat.zero_le _
  · classical
    obtain ⟨u, hu⟩ := mem_genFibSubseqSemigroup_iff.mp htS
    let M := if h : u.support.Nonempty then u.support.max' h else 0
    have hle_M : ∀ i ∈ u.support, i ≤ M := fun i hi ↦ by
      have hne : u.support.Nonempty := ⟨i, hi⟩
      simpa [M, hne] using Finset.le_max' u.support i hi
    have hsum_t : u 0 * genFib a b n + ∑ i ∈ Finset.Icc 1 M, u i * genFib a b (n + i * d) = t := by
      have hsub : u.support ⊆ insert 0 (Finset.Icc 1 M) := fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · exact Or.inl rfl
        · exact Or.inr ⟨hi_pos, hle_M i hi⟩
      rw [← hu, Finsupp.sum, Finset.sum_subset hsub (fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi]), Finset.sum_insert (by simp), zero_mul, add_zero]
    set σ := ∑ i ∈ Finset.Icc 1 M, u i * fibWeight d i
    have hmod_t : t ≡ genFib a b (n + d) * σ [MOD genFib a b n] := by
      rw [← hsum_t]
      have h0 : u 0 * genFib a b n ≡ 0 [MOD genFib a b n] := by
        rw [Nat.ModEq, Nat.mul_mod_left, Nat.zero_mod]
      have hsum_mod : ∑ i ∈ Finset.Icc 1 M, u i * genFib a b (n + i * d) ≡
          ∑ i ∈ Finset.Icc 1 M, u i * (fibWeight d i * genFib a b (n + d)) [MOD genFib a b n] :=
        modEq_sum (Finset.Icc 1 M) fun i hi ↦
          Nat.ModEq.mul_left (u i)
            (genFib_add_mul_modEq hn (Finset.mem_Icc.mp hi).1 hd hd_even)
      have hsum_eq : ∑ i ∈ Finset.Icc 1 M, u i * (fibWeight d i * genFib a b (n + d)) =
          genFib a b (n + d) * σ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simpa [hsum_eq] using h0.add hsum_mod
    have hcop : (genFib a b n).Coprime (genFib a b (n + d)) :=
      coprime_genFib_add hn (by omega) hab hnd
    have hσ_mod : σ ≡ x [MOD genFib a b n] :=
      Nat.ModEq.cancel_left_of_coprime hcop (hmod_t.symm.trans htmod)
    have hx_le_σ : x ≤ σ := by
      have hxmod : σ % genFib a b n = x := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hx] at hσ_mod
        exact hσ_mod
      rw [← hxmod]
      exact Nat.mod_le σ (genFib a b n)
    have h1 : subseqAperyElem a b n d x ≤ subseqAperyElem a b n d σ :=
      (subseqAperyElem_strictMono ha hb hn hd hd_even).monotone hx_le_σ
    have h2 : subseqAperyElem a b n d σ ≤ ∑ i ∈ Finset.Icc 1 M, u i * genFib a b (n + i * d) :=
      subseqAperyElem_le_sum_genFib hn hd hd_even u
    have h3 : ∑ i ∈ Finset.Icc 1 M, u i * genFib a b (n + i * d) ≤ t := by omega
    exact le_trans h1 (le_trans h2 h3)

/-- **Apéry Set of Generalized Fibonacci Subsequence Semigroups**:
`Ap(S, V_n) = {s(x) | 0 ≤ x < V_n}` when `0 < a, 0 < b`, `1 ≤ n`, `2 ≤ d` is even,
`gcd(a, b) = 1`, and `gcd(V_n, F_d) = 1`. -/
theorem aperySet_genFibSubseqSemigroup {a b n d : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 1 ≤ n)
    (hd : 2 ≤ d) (hd_even : Even d) (hab : a.Coprime b)
    (hnd : (genFib a b n).Coprime (Nat.fib d)) :
    (genFibSubseqSemigroup a b n d).aperySet (genFib a b n) =
      subseqAperyElem a b n d '' Set.Iio (genFib a b n) := by
  let S := genFibSubseqSemigroup a b n d
  have hS := isNumericalSemigroup_genFibSubseqSemigroup hn (by omega) hab hnd
  have hVn_mem : genFib a b n ∈ S := by
    simpa using genFib_add_mul_mem_genFibSubseqSemigroup a b n d 0
  have hVn_pos : 0 < genFib a b n := genFib_pos ha hb hn
  have hcop : (genFib a b n).Coprime (genFib a b (n + d)) :=
    coprime_genFib_add hn (by omega) hab hnd
  ext w
  rw [Set.mem_image]
  constructor
  · intro hw
    let f : Fin (genFib a b n) → Fin (genFib a b n) := fun x ↦
      ⟨(genFib a b (n + d) * x.1) % genFib a b n, Nat.mod_lt _ hVn_pos⟩
    have hf_inj : Function.Injective f := by
      intro x₁ x₂ heq
      have hmod : genFib a b (n + d) * x₁.1 ≡ genFib a b (n + d) * x₂.1 [MOD genFib a b n] :=
        congrArg Fin.val heq
      have hmod_x := Nat.ModEq.cancel_left_of_coprime hcop hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt x₁.2, Nat.mod_eq_of_lt x₂.2] at hmod_x
      exact Fin.ext hmod_x
    have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
    obtain ⟨x, hx⟩ := hf_surj ⟨w % genFib a b n, Nat.mod_lt w hVn_pos⟩
    have hx_least := subseqAperyElem_isLeast_modEq ha hb hn hd hd_even hab hnd x.2
    have hw_mod : subseqAperyElem a b n d x.1 ≡ w [MOD genFib a b n] := by
      have h2 : genFib a b (n + d) * x.1 ≡ w [MOD genFib a b n] := by
        simpa [f, Nat.ModEq] using congrArg Fin.val hx
      exact hx_least.1.2.trans h2
    have hset : {t ∈ S | t ≡ subseqAperyElem a b n d x.1 [MOD genFib a b n]} =
        {t ∈ S | t ≡ genFib a b (n + d) * x.1 [MOD genFib a b n]} := by
      ext t; simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun _ ↦
        ⟨fun h ↦ h.trans hx_least.1.2, fun h ↦ h.trans hx_least.1.2.symm⟩
    have hx_ap : subseqAperyElem a b n d x.1 ∈ S.aperySet (genFib a b n) :=
      (AddSubmonoid.mem_aperySet_iff_isLeast hVn_mem hVn_pos).mpr (hset ▸ hx_least)
    obtain ⟨_, _, hu_uniq⟩ := AddSubmonoid.existsUnique_aperySet_mem_modEq hS hVn_mem hVn_pos w
    exact ⟨x.1, x.2, (hu_uniq _ ⟨hx_ap, hw_mod⟩).trans (hu_uniq _ ⟨hw, rfl⟩).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hx_least := subseqAperyElem_isLeast_modEq ha hb hn hd hd_even hab hnd hx
    have hset : {t ∈ S | t ≡ subseqAperyElem a b n d x [MOD genFib a b n]} =
        {t ∈ S | t ≡ genFib a b (n + d) * x [MOD genFib a b n]} := by
      ext t; simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun _ ↦
        ⟨fun h ↦ h.trans hx_least.1.2, fun h ↦ h.trans hx_least.1.2.symm⟩
    exact (AddSubmonoid.mem_aperySet_iff_isLeast hVn_mem hVn_pos).mpr (hset ▸ hx_least)

/-- Insert-zero form of `aperySet_genFibSubseqSemigroup`:
`Ap(S, V_n) = insert 0 {s(x) | 1 ≤ x < V_n}`. -/
theorem aperySet_genFibSubseqSemigroup_insert {a b n d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : 1 ≤ n) (hd : 2 ≤ d) (hd_even : Even d) (hab : a.Coprime b)
    (hnd : (genFib a b n).Coprime (Nat.fib d)) :
    (genFibSubseqSemigroup a b n d).aperySet (genFib a b n) =
      insert 0 (subseqAperyElem a b n d '' Set.Ico 1 (genFib a b n)) := by
  rw [aperySet_genFibSubseqSemigroup ha hb hn hd hd_even hab hnd]
  have hVn_pos : 0 < genFib a b n := genFib_pos ha hb hn
  ext w
  simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff, Set.mem_Ico]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases Nat.eq_zero_or_pos x with rfl | hx1
    · exact Or.inl (subseqAperyElem_zero a b n d)
    · exact Or.inr ⟨x, ⟨hx1, hx⟩, rfl⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨0, hVn_pos, subseqAperyElem_zero a b n d⟩
    · exact ⟨x, hx.2, rfl⟩

/-- Finset form of `aperySet_genFibSubseqSemigroup`. -/
theorem toFinset_aperySet_genFibSubseqSemigroup {a b n d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : 1 ≤ n) (hd : 2 ≤ d) (hd_even : Even d) (hab : a.Coprime b)
    (hnd : (genFib a b n).Coprime (Nat.fib d)) :
    ((isNumericalSemigroup_genFibSubseqSemigroup hn (by omega) hab hnd).finite_aperySet
        (genFib a b n)).toFinset =
      (Finset.range (genFib a b n)).image (subseqAperyElem a b n d) := by
  ext w
  simp [aperySet_genFibSubseqSemigroup ha hb hn hd hd_even hab hnd]

/-- Insert-zero Finset form of `aperySet_genFibSubseqSemigroup`. -/
theorem toFinset_aperySet_genFibSubseqSemigroup_insert {a b n d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : 1 ≤ n) (hd : 2 ≤ d) (hd_even : Even d) (hab : a.Coprime b)
    (hnd : (genFib a b n).Coprime (Nat.fib d)) :
    ((isNumericalSemigroup_genFibSubseqSemigroup hn (by omega) hab hnd).finite_aperySet
        (genFib a b n)).toFinset =
      insert 0 ((Finset.Ico 1 (genFib a b n)).image (subseqAperyElem a b n d)) := by
  ext w
  simp [aperySet_genFibSubseqSemigroup_insert ha hb hn hd hd_even hab hnd]

end StrictMonotonicityAndAperySet

end Papers.arxiv_2507_00495

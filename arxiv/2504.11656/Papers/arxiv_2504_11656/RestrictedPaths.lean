module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Di Braccio, Kyriakos Katsamaktsis, Jie Ma, Alexandru Malekshahian, Ziyuan Zhao,
"Leaf-to-leaf paths and cycles in degree-critical graphs", arXiv:2504.11656 (Combinatorica 46,
2026, 11; DOI: 10.1007/s00493-026-00205-2), https://arxiv.org/abs/2504.11656. Original paper
copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_11656.Defs

import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import PaperLib.Order.Monotone.ErdosSzekeres

/-!
# Short Leaf-to-Leaf Path Lengths in Degree-2-Free Trees

This module formalizes Section 2.2 ("Paths of restricted length") of Di Braccio, Katsamaktsis, Ma,
Malekshahian, and Zhao, *Leaf-to-leaf paths and cycles in degree-critical graphs*
(arXiv:2504.11656):

1. **Real Erdős–Szekeres theorem (`erdosSzekeres_real`)**: every sequence `a : Fin n → ℝ` admits
   an index subset of cardinality at least `√n` on which `a` is monotone or antitone.
2. **Additive spread of bounded real sequences (`additive_seq_card_bound`,
   `additive_seq_counterexample`)**: if `a : Fin n → ℝ` satisfies `0 ≤ a i ≤ m` for all `i` with
   `1 / 16 ≤ m`, then `max |{a i + (i + 1)}| |{a i - (i + 1)}| ≥ n / (4 * √m)`. The threshold
   `1 / 16 ≤ m` is sharp: `additive_seq_counterexample` refutes the bound for `m = 1 / 25 > 0`.
3. **Lower bound for short leaf-to-leaf path lengths
   (`exists_leaf_witnessedPathLengthsIn_ge_rpow_two_thirds`)**: for all
   sufficiently large `N`, every finite tree with no vertex of degree `2` containing a simple path
   of length at least `N / 2` has a leaf witnessing `Ω(N ^ (2 / 3))` distinct leaf-to-leaf path
   lengths in `[0, N]`.

## Main declarations

- `erdosSzekeres_real`
- `additive_seq_card_bound`
- `additive_seq_counterexample`
- `exists_leaf_witnessedPathLengthsIn_ge_rpow_two_thirds`

## Source correspondence

Corresponds to Section 2.2 (`pfthm2`) of `main.tex`:
- `\label{erdos-szekeres-variant}`: `erdosSzekeres_real`.
- `\label{additive}`: `additive_seq_card_bound` (repaired hypothesis `1 / 16 ≤ m`) and
  `additive_seq_counterexample`.
- `\label{lots}` part (i):
  `exists_leaf_witnessedPathLengthsIn_ge_rpow_two_thirds`.

## Formalization Notes

- In `\label{additive}`, the source states the bound `n / (4 * √m)` for arbitrary real `m > 0`,
  but for `0 < m < 1 / 16` and `n ≥ 1` the right-hand side exceeds `n`, whereas both sets on the
  left-hand side have cardinality at most `n` (witnessed by `additive_seq_counterexample` at
  `n = 1`, `m = 1 / 25`, `a = 0`). The inequality holds sharply for all real `m ≥ 1 / 16`
  (in particular, for every positive integer `m` and in the application `m = N ^ (2 / 3) / 2` of
  `\label{lots}` part (i)).
- In the proof of `\label{lots}` part (i), indexing the attached subtrees up to `i = N / 2`
  includes the endpoint `v_{N/2}` when the longest path has exact length `N / 2`, in which case
  `v_{N/2}` is a leaf rather than an internal vertex of degree at least `3`. Restricting to
  strictly internal indices `1 ≤ i ≤ N / 2 - 1` resolves this boundary case.
-/

public section

namespace Papers.arxiv_2504_11656

open SimpleGraph

/-! ### 1. Real Erdős–Szekeres Theorem -/

section ErdosSzekeresReal

private lemma exists_subset_sqrt_le_monotoneOn_or_antitoneOn {n : ℕ}
    (s : Finset (Fin n)) (a : Fin n → ℝ) :
    ∃ t ⊆ s, Real.sqrt s.card ≤ (t.card : ℝ) ∧
      (MonotoneOn a (t : Set (Fin n)) ∨ AntitoneOn a (t : Set (Fin n))) := by
  by_cases hs : s.card = 0
  · refine ⟨∅, Finset.empty_subset s, ?_, Or.inl (by simp [MonotoneOn])⟩
    simp [hs]
  · set k : ℕ := Nat.ceil (Real.sqrt s.card)
    have hk_pos : 0 < k :=
      Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)))
    have hk_le : (k - 1) * (k - 1) + 1 ≤ s.card := by
      have hlt : ((k - 1 : ℕ) : ℝ) < Real.sqrt s.card := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]
        linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg s.card)]
      have hsq : (((k - 1) * (k - 1) : ℕ) : ℝ) < (s.card : ℝ) := by
        calc (((k - 1) * (k - 1) : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) ^ 2 := by rw [Nat.cast_mul, sq]
          _ < (Real.sqrt s.card) ^ 2 :=
              sq_lt_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (k - 1)]) hlt
          _ = s.card := Real.sq_sqrt (Nat.cast_nonneg _)
      have : (k - 1) * (k - 1) < s.card := by exact_mod_cast hsq
      omega
    rcases Finset.exists_subset_card_eq_monotoneOn_or_strictAntiOn k k hk_le a with
      ⟨t, hts, htc, hmono⟩ | ⟨t, hts, htc, hanti⟩
    · exact ⟨t, hts, by rw [htc]; exact Nat.le_ceil _, Or.inl hmono⟩
    · exact ⟨t, hts, by rw [htc]; exact Nat.le_ceil _, Or.inr hanti.antitoneOn⟩

/-- **Erdős–Szekeres theorem for real sequences**: any sequence `a : Fin n → ℝ` of `n` not
necessarily distinct real numbers contains a monotone or antitone subsequence on an index subset of
cardinality at least `√n`. -/
theorem erdosSzekeres_real {n : ℕ} (a : Fin n → ℝ) :
    ∃ s : Finset (Fin n), Real.sqrt n ≤ (s.card : ℝ) ∧
      (MonotoneOn a (s : Set (Fin n)) ∨ AntitoneOn a (s : Set (Fin n))) := by
  obtain ⟨t, -, hcard, hmon⟩ := exists_subset_sqrt_le_monotoneOn_or_antitoneOn Finset.univ a
  exact ⟨t, by simpa only [Finset.card_univ, Fintype.card_fin] using hcard, hmon⟩

end ErdosSzekeresReal

/-! ### 2. Additive Spread of Bounded Real Sequences -/

section AdditiveSpread

private lemma card_image_shift_of_monotone {n : ℕ} {a : Fin n → ℝ} {t : Finset (Fin n)} {sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1)
    (ht : ∀ i ∈ t, ∀ j ∈ t, i ≤ j → sgn * a i ≤ sgn * a j) :
    (t.image fun i : Fin n ↦ a i + sgn * (i.val + 1 : ℝ)).card = t.card := by
  refine Finset.card_image_of_injOn fun i hi j hj heq ↦ ?_
  have step : ∀ {u v : Fin n}, u ∈ t → v ∈ t → u < v →
      a u + sgn * (u.val + 1 : ℝ) ≠ a v + sgn * (v.val + 1 : ℝ) := fun {u v} hu hv huv h ↦ by
    have hle := ht u hu v hv huv.le
    have hval : (u.val : ℝ) < (v.val : ℝ) := Nat.cast_lt.mpr huv
    rcases hsgn with rfl | rfl <;> linarith
  exact (lt_trichotomy i j).elim (fun h ↦ (step hi hj h heq).elim)
    (·.elim id fun h ↦ (step hj hi h heq.symm).elim)

private lemma card_block_eq {n G k : ℕ} :
    (Finset.univ.filter fun i : Fin n ↦
      2 * k * G ≤ i.val ∧ i.val < (2 * k + 1) * G).card =
      min ((2 * k + 1) * G) n - 2 * k * G := by
  rw [show (Finset.univ.filter fun i : Fin n ↦
      2 * k * G ≤ i.val ∧ i.val < (2 * k + 1) * G).card =
      (Finset.Ico (2 * k * G) (min ((2 * k + 1) * G) n)).card from
    Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2.1,
        lt_min (Finset.mem_filter.mp hi).2.2 i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun x hx ↦ ⟨⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 (min_le_right _ _)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hx).1,
          lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 (min_le_left _ _)⟩, rfl⟩), Nat.card_Ico]

private lemma disjoint_image_shift_of_block_ne {n G : ℕ} {a : Fin n → ℝ} {m sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hGm : m < (G : ℝ) + 1) (ha : ∀ i : Fin n, 0 ≤ a i ∧ a i ≤ m)
    {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) {t₁ t₂ : Finset (Fin n)}
    (ht₁ : ∀ i ∈ t₁, 2 * k₁ * G ≤ i.val ∧ i.val < (2 * k₁ + 1) * G)
    (ht₂ : ∀ i ∈ t₂, 2 * k₂ * G ≤ i.val ∧ i.val < (2 * k₂ + 1) * G) :
    Disjoint (t₁.image fun i : Fin n ↦ a i + sgn * (i.val + 1 : ℝ))
      (t₂.image fun i : Fin n ↦ a i + sgn * (i.val + 1 : ℝ)) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hy₁
  obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp hy₂
  have sep : ∀ {p q : ℕ} {u v : Fin n}, p < q →
      2 * p * G ≤ u.val ∧ u.val < (2 * p + 1) * G →
      2 * q * G ≤ v.val ∧ v.val < (2 * q + 1) * G →
      a u + sgn * (u.val + 1 : ℝ) ≠ a v + sgn * (v.val + 1 : ℝ) := fun {p q u v} hpq hu hv h ↦ by
    have hstep : (u.val : ℝ) + (G : ℝ) + 1 ≤ (v.val : ℝ) := by
      exact_mod_cast (by nlinarith : u.val + G + 1 ≤ v.val)
    have := ha u; have := ha v; rcases hsgn with rfl | rfl <;> linarith
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ sep h (ht₁ i₁ hi₁) (ht₂ i₂ hi₂) heq.symm)
    (fun h ↦ sep h (ht₂ i₂ hi₂) (ht₁ i₁ hi₁) heq)

private lemma sum_card_le_shift_image {n G : ℕ} {a : Fin n → ℝ} {m sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hGm : m < (G : ℝ) + 1) (ha : ∀ i : Fin n, 0 ≤ a i ∧ a i ≤ m)
    {t : ℕ → Finset (Fin n)} (ht_mem : ∀ k, ∀ i ∈ t k, 2 * k * G ≤ i.val ∧ i.val < (2 * k + 1) * G)
    (K : Finset ℕ) (hK : ∀ k ∈ K, ∀ i ∈ t k, ∀ j ∈ t k, i ≤ j → sgn * a i ≤ sgn * a j) :
    ∑ k ∈ K, ((t k).card : ℝ) ≤
      ((Finset.univ.image fun i : Fin n ↦ a i + sgn * (i.val + 1 : ℝ)).card : ℝ) := by
  classical
  let f : Fin n → ℝ := fun i ↦ a i + sgn * (i.val + 1 : ℝ)
  have hsub : K.biUnion (fun k ↦ (t k).image f) ⊆ Finset.univ.image f := fun y hy ↦ by
    obtain ⟨_, -, hyk⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hyk
    exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hdisj : Set.PairwiseDisjoint (K : Set ℕ) (fun k ↦ (t k).image f) :=
    fun k₁ _ k₂ _ hne ↦ disjoint_image_shift_of_block_ne hsgn hGm ha hne (ht_mem k₁) (ht_mem k₂)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun k hk ↦ card_image_shift_of_monotone hsgn (hK k hk)] at hle
  dsimp only [f] at hle
  exact_mod_cast hle

private lemma div_four_sqrt_le_sqrt_min {G r : ℕ} (hG : 0 < G) (hr : r < 2 * G) :
    (r : ℝ) / (4 * Real.sqrt G) ≤ Real.sqrt (min G r : ℕ) := by
  have hGpos : (0 : ℝ) < G := Nat.cast_pos.mpr hG
  have hsqG_pos : 0 < Real.sqrt G := Real.sqrt_pos.mpr hGpos
  rw [div_le_iff₀ (by positivity)]
  by_cases hle : r ≤ G
  · rw [min_eq_right hle]
    have hsq_le : Real.sqrt r ≤ Real.sqrt G := Real.sqrt_le_sqrt (Nat.cast_le.mpr hle)
    have hsq_nonneg : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
    calc (r : ℝ) = Real.sqrt r * Real.sqrt r := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt r * (4 * Real.sqrt G) := by nlinarith
  · rw [min_eq_left (Nat.le_of_not_ge hle)]
    have hrR : (r : ℝ) < 2 * (G : ℝ) := by exact_mod_cast hr
    have hmul : Real.sqrt G * (4 * Real.sqrt G) = 4 * (G : ℝ) := by
      calc Real.sqrt G * (4 * Real.sqrt G) = 4 * (Real.sqrt G * Real.sqrt G) := by ring
        _ = 4 * (G : ℝ) := by rw [Real.mul_self_sqrt hGpos.le]
    linarith

private lemma additive_seq_card_bound_of_ge_one {n : ℕ} (a : Fin n → ℝ) {m : ℝ} (hm1 : 1 ≤ m)
    (ha : ∀ i : Fin n, 0 ≤ a i ∧ a i ≤ m) :
    (n : ℝ) / (4 * Real.sqrt m) ≤
      max ((Finset.univ.image fun i : Fin n ↦ a i + (i.val + 1 : ℝ)).card : ℝ)
        ((Finset.univ.image fun i : Fin n ↦ a i - (i.val + 1 : ℝ)).card : ℝ) := by
  classical
  set SPlus : Finset ℝ := Finset.univ.image fun i : Fin n ↦ a i + (i.val + 1 : ℝ)
  set SMinus : Finset ℝ := Finset.univ.image fun i : Fin n ↦ a i - (i.val + 1 : ℝ)
  set G : ℕ := Nat.floor m
  have hG_pos : 0 < G := Nat.floor_pos.mpr hm1
  have hG_le : (G : ℝ) ≤ m := Nat.floor_le (by linarith)
  have hGm : m < (G : ℝ) + 1 := Nat.lt_floor_add_one m
  have hsqG_pos : 0 < Real.sqrt G := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hG_pos)
  refine (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG_le) (by norm_num))).trans ?_
  let B : ℕ → Finset (Fin n) := fun k ↦
    Finset.univ.filter fun i : Fin n ↦ 2 * k * G ≤ i.val ∧ i.val < (2 * k + 1) * G
  choose t ht_sub ht_card ht_mon using
    fun k ↦ exists_subset_sqrt_le_monotoneOn_or_antitoneOn (B k) a
  have ht_mem : ∀ k, ∀ i ∈ t k, 2 * k * G ≤ i.val ∧ i.val < (2 * k + 1) * G :=
    fun k i hi ↦ (Finset.mem_filter.mp (ht_sub k hi)).2
  have hsum_plus : ∀ K : Finset ℕ, (∀ k ∈ K, MonotoneOn a (t k : Set (Fin n))) →
      ∑ k ∈ K, ((t k).card : ℝ) ≤ (SPlus.card : ℝ) := fun K hK ↦ by
    simpa only [one_mul, SPlus] using sum_card_le_shift_image (Or.inl rfl) hGm ha ht_mem K
      fun k hk i hi j hj hij ↦ by simpa only [one_mul] using hK k hk hi hj hij
  have hsum_minus : ∀ K : Finset ℕ, (∀ k ∈ K, AntitoneOn a (t k : Set (Fin n))) →
      ∑ k ∈ K, ((t k).card : ℝ) ≤ (SMinus.card : ℝ) := fun K hK ↦ by
    simpa only [neg_one_mul, ← sub_eq_add_neg, SMinus] using
      sum_card_le_shift_image (Or.inr rfl) hGm ha ht_mem K
        fun k hk i hi j hj hij ↦ by
          have := hK k hk hi hj hij
          linarith
  set q : ℕ := n / (2 * G)
  set r : ℕ := n % (2 * G)
  have hdiv_mod : 2 * G * q + r = n := Nat.div_add_mod n (2 * G)
  have hr_lt : r < 2 * G := Nat.mod_lt n (by omega)
  have hBk_full : ∀ k < q, (B k).card = G := fun k hk ↦ by
    rw [card_block_eq, min_eq_left (by nlinarith), Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  have hBq : (B q).card = min G r := by
    rw [card_block_eq]
    have h2q : 2 * q * G = 2 * G * q := by ring
    have hmin : min ((2 * q + 1) * G) n = 2 * q * G + min G r := by
      rw [Nat.add_mul, one_mul, ← hdiv_mod, ← h2q]; omega
    rw [hmin, Nat.add_sub_cancel_left]
  let X : Finset ℕ := (Finset.range q).filter fun k ↦ MonotoneOn a (t k : Set (Fin n))
  let Y : Finset ℕ := (Finset.range q).filter fun k ↦ ¬ MonotoneOn a (t k : Set (Fin n))
  have hXY : X.card + Y.card = q := by
    simpa only [Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range q)
        (fun k ↦ MonotoneOn a (t k : Set (Fin n)))
  have hcard_le_sum : ∀ K : Finset ℕ, (∀ k ∈ K, k < q) →
      (K.card : ℝ) * Real.sqrt G ≤ ∑ k ∈ K, ((t k).card : ℝ) := fun K hKq ↦ by
    calc (K.card : ℝ) * Real.sqrt G
        = ∑ _k ∈ K, Real.sqrt G := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ K, ((t k).card : ℝ) :=
          Finset.sum_le_sum fun k hk ↦ by simpa only [hBk_full k (hKq k hk)] using ht_card k
  by_cases hbig : q + 1 ≤ 2 * max X.card Y.card
  · have hmax_le : ((max X.card Y.card : ℕ) : ℝ) * Real.sqrt G ≤
        max (SPlus.card : ℝ) (SMinus.card : ℝ) := by
      rcases le_total X.card Y.card with hle | hle
      · rw [max_eq_right hle]
        exact (hcard_le_sum Y fun k hk ↦ Finset.mem_range.mp (Finset.mem_filter.mp hk).1).trans
          ((hsum_minus Y fun k hk ↦
            (ht_mon k).resolve_left (Finset.mem_filter.mp hk).2).trans (le_max_right _ _))
      · rw [max_eq_left hle]
        exact (hcard_le_sum X fun k hk ↦ Finset.mem_range.mp (Finset.mem_filter.mp hk).1).trans
          ((hsum_plus X fun k hk ↦ (Finset.mem_filter.mp hk).2).trans (le_max_left _ _))
    refine le_trans ?_ hmax_le
    rw [div_le_iff₀ (by positivity)]
    have hsq : Real.sqrt G * Real.sqrt G = G := Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc (n : ℝ) ≤ 4 * (max X.card Y.card : ℕ) * (G : ℝ) := by
            exact_mod_cast (by nlinarith : n ≤ 4 * max X.card Y.card * G)
      _ = 4 * (max X.card Y.card : ℕ) * (Real.sqrt G * Real.sqrt G) := by rw [hsq]
      _ = ((max X.card Y.card : ℕ) : ℝ) * Real.sqrt G * (4 * Real.sqrt G) := by ring
  · have hXe : 2 * X.card = q := by omega
    have hYe : 2 * Y.card = q := by omega
    have hqX : q ∉ X := fun hq ↦ (lt_irrefl q) (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
    have hqY : q ∉ Y := fun hq ↦ (lt_irrefl q) (Finset.mem_range.mp (Finset.mem_filter.mp hq).1)
    have hsplit : (X.card : ℝ) * Real.sqrt G + Real.sqrt (min G r : ℕ) ≤
        max (SPlus.card : ℝ) (SMinus.card : ℝ) := by
      have add_q : ∀ (K : Finset ℕ) (S : Finset ℝ), q ∉ K → K.card = X.card →
          (∀ k ∈ K, k < q) →
          (∑ k ∈ insert q K, ((t k).card : ℝ) ≤ (S.card : ℝ)) →
          (X.card : ℝ) * Real.sqrt G + Real.sqrt (min G r : ℕ) ≤ (S.card : ℝ) := by
        intro K S hqK hKc hKq hsumK
        calc (X.card : ℝ) * Real.sqrt G + Real.sqrt (min G r : ℕ)
            = (K.card : ℝ) * Real.sqrt G + Real.sqrt (min G r : ℕ) := by rw [hKc]
          _ ≤ (∑ k ∈ K, ((t k).card : ℝ)) + ((t q).card : ℝ) :=
              add_le_add (hcard_le_sum K hKq) (by simpa only [hBq] using ht_card q)
          _ = ∑ k ∈ insert q K, ((t k).card : ℝ) := by rw [Finset.sum_insert hqK, add_comm]
          _ ≤ (S.card : ℝ) := hsumK
      rcases ht_mon q with hq_mono | hq_anti
      · exact (add_q X SPlus hqX rfl
          (fun k hk ↦ Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
          (hsum_plus (insert q X) fun k hk ↦ (Finset.mem_insert.mp hk).elim
            (· ▸ hq_mono) (fun hkX ↦ (Finset.mem_filter.mp hkX).2))).trans (le_max_left _ _)
      · exact (add_q Y SMinus hqY (by omega)
          (fun k hk ↦ Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
          (hsum_minus (insert q Y) fun k hk ↦ (Finset.mem_insert.mp hk).elim
            (· ▸ hq_anti) (fun hkY ↦ (ht_mon k).resolve_left
              (Finset.mem_filter.mp hkY).2))).trans (le_max_right _ _)
    refine le_trans ?_ hsplit
    have hn_eq : (n : ℝ) = 4 * (G : ℝ) * (X.card : ℝ) + (r : ℝ) := by
      exact_mod_cast (by nlinarith : n = 4 * G * X.card + r)
    have hterm : (4 * (G : ℝ) * (X.card : ℝ)) / (4 * Real.sqrt G) =
        (X.card : ℝ) * Real.sqrt G := by
      have hsq : Real.sqrt G * Real.sqrt G = G := Real.mul_self_sqrt (Nat.cast_nonneg _)
      rw [div_eq_iff (by positivity)]
      calc 4 * (G : ℝ) * (X.card : ℝ) = 4 * (Real.sqrt G * Real.sqrt G) * X.card := by rw [hsq]
        _ = (X.card : ℝ) * Real.sqrt G * (4 * Real.sqrt G) := by ring
    rw [hn_eq, add_div, hterm]
    exact add_le_add_right (div_four_sqrt_le_sqrt_min hG_pos hr_lt) _

/-- **Additive spread of bounded real sequences**: if `a : Fin n → ℝ` satisfies `0 ≤ a i ≤ m`
for all `i` with `1 / 16 ≤ m`, then at least one of the sets `{a i + (i + 1) | i : Fin n}` or
`{a i - (i + 1) | i : Fin n}` has cardinality at least `n / (4 * √m)`.

The lower bound `1 / 16 ≤ m` is sharp; see `additive_seq_counterexample`. -/
theorem additive_seq_card_bound {n : ℕ} (a : Fin n → ℝ) {m : ℝ} (hm : (1 : ℝ) / 16 ≤ m)
    (ha : ∀ i : Fin n, 0 ≤ a i ∧ a i ≤ m) :
    (n : ℝ) / (4 * Real.sqrt m) ≤
      max ((Finset.univ.image fun i : Fin n ↦ a i + (i.val + 1 : ℝ)).card : ℝ)
        ((Finset.univ.image fun i : Fin n ↦ a i - (i.val + 1 : ℝ)).card : ℝ) := by
  by_cases hm1 : m < 1
  · set fPlus : Fin n → ℝ := fun i ↦ a i + (i.val + 1 : ℝ)
    have hsmono : StrictMono fPlus := fun i j hij ↦ by
      have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
      dsimp only [fPlus]; linarith [(ha i).2, (ha j).1]
    have hcard : (Finset.univ.image fPlus).card = n := by
      rw [Finset.card_image_of_injective _ hsmono.injective, Finset.card_univ, Fintype.card_fin]
    have h4sq : (1 : ℝ) ≤ 4 * Real.sqrt m := by
      have hsq : (1 : ℝ) / 4 ≤ Real.sqrt m := by
        calc (1 : ℝ) / 4 = Real.sqrt (((1 : ℝ) / 4) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ = Real.sqrt ((1 : ℝ) / 16) := by norm_num
          _ ≤ Real.sqrt m := Real.sqrt_le_sqrt hm
      linarith
    have hcardR : (n : ℝ) = ((Finset.univ.image fPlus).card : ℝ) := by exact_mod_cast hcard.symm
    exact (div_le_self (Nat.cast_nonneg n) h4sq).trans (hcardR.le.trans (le_max_left _ _))
  · exact additive_seq_card_bound_of_ge_one a (le_of_not_gt hm1) ha

/-- Sharpness of the hypothesis `1 / 16 ≤ m` in `additive_seq_card_bound`: for `m = 1 / 25 > 0`
and the constant zero sequence of length `1`, every term lies in `[0, m]`, yet both shifted image
sets have cardinality `1 < 5 / 4 = 1 / (4 * √m)`. -/
theorem additive_seq_counterexample :
    ∃ (n : ℕ) (a : Fin n → ℝ) (m : ℝ), 0 < m ∧ (∀ i : Fin n, 0 ≤ a i ∧ a i ≤ m) ∧
      max ((Finset.univ.image fun i : Fin n ↦ a i + (i.val + 1 : ℝ)).card : ℝ)
        ((Finset.univ.image fun i : Fin n ↦ a i - (i.val + 1 : ℝ)).card : ℝ) <
      (n : ℝ) / (4 * Real.sqrt m) := by
  refine ⟨1, fun _ ↦ 0, 1 / 25, by norm_num, fun _ ↦ ⟨le_rfl, by norm_num⟩, ?_⟩
  have h1 : (Finset.univ.image fun i : Fin 1 ↦ (0 : ℝ) + (i.val + 1 : ℝ)).card = 1 := by
    rw [Finset.univ_unique, Finset.image_singleton, Finset.card_singleton]
  have h2 : (Finset.univ.image fun i : Fin 1 ↦ (0 : ℝ) - (i.val + 1 : ℝ)).card = 1 := by
    rw [Finset.univ_unique, Finset.image_singleton, Finset.card_singleton]
  have hsq : Real.sqrt ((1 : ℝ) / 25) = 1 / 5 := by
    rw [show (1 : ℝ) / 25 = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, h2, hsq]; norm_num

end AdditiveSpread

/-! ### 3. Short Leaf-to-Leaf Path Lengths in Degree-2-Free Trees -/

section TreeMetricHelpers

variable {V : Type*} {T : SimpleGraph V}

private lemma dist_triangle (hT : T.IsTree) (x y z : V) :
    T.dist x z ≤ T.dist x y + T.dist y z := by
  have hlen : ((hT.uniquePath x y).append (hT.uniquePath y z)).length =
      T.dist x y + T.dist y z := by
    rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist]
  exact hlen ▸ dist_le ((hT.uniquePath x y).append (hT.uniquePath y z))

private lemma dist_getVert_eq (hT : T.IsTree) {u w : V} {i : ℕ}
    (hi : i ≤ (hT.uniquePath u w).length) :
    T.dist u ((hT.uniquePath u w).getVert i) = i := by
  let v : V := (hT.uniquePath u w).getVert i
  have hv_mem : v ∈ (hT.uniquePath u w).support := (hT.uniquePath u w).getVert_mem_support i
  have hlen_le : (hT.uniquePath u v).length ≤ (hT.uniquePath u w).length := by
    rw [hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist]
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support hv_mem; omega
  have hget : (hT.uniquePath u w).getVert (hT.uniquePath u v).length = v := by
    rw [← hT.uniquePath_append_of_mem_support hv_mem, Walk.getVert_append]; simp
  rw [← hT.uniquePath_length_eq_dist, (hT.uniquePath_isPath u w).getVert_injOn hlen_le hi hget]

private lemma dist_getVert_getVert (hT : T.IsTree) {u w : V} {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ (hT.uniquePath u w).length) :
    T.dist ((hT.uniquePath u w).getVert i) ((hT.uniquePath u w).getVert j) = j - i := by
  let vi : V := (hT.uniquePath u w).getVert i
  let vj : V := (hT.uniquePath u w).getVert j
  have hvj_mem : vj ∈ (hT.uniquePath u w).support := (hT.uniquePath u w).getVert_mem_support j
  have hlen_j : (hT.uniquePath u vj).length = j := by
    rw [hT.uniquePath_length_eq_dist, dist_getVert_eq hT hj]
  have hvi_eq : (hT.uniquePath u vj).getVert i = vi := by
    have hget : vi = ((hT.uniquePath u vj).append (hT.uniquePath vj w)).getVert i := by
      dsimp only [vi]; rw [hT.uniquePath_append_of_mem_support hvj_mem]
    rw [hget, Walk.getVert_append]
    by_cases hlt : i < j
    · simp [hlen_j, hlt]
    · have heq : i = j := by omega
      subst heq
      rw [ite_eq_right (by omega), hlen_j, Nat.sub_self, Walk.getVert_zero, ← hlen_j,
        Walk.getVert_length]
  have hvi_mem : vi ∈ (hT.uniquePath u vj).support :=
    hvi_eq ▸ (hT.uniquePath u vj).getVert_mem_support i
  have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hvi_mem
  have hd_i : T.dist u vi = i := dist_getVert_eq hT (le_trans hij hj)
  have hd_j : T.dist u vj = j := dist_getVert_eq hT hj
  change T.dist vi vj = j - i; omega

private lemma dist_add_eq_of_mem_sector (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    {v w u x : V} (hv : v ∈ H.verts) (hw : w ∈ H.verts) (hvu : T.Adj v u) (hu : u ∉ H.verts)
    (hx : x ∈ hT.sector v u) :
    T.dist v x + T.dist v w = T.dist x w := by
  by_cases hwv : w = v
  · subst hwv; simp [dist_comm]
  · obtain ⟨c, ⟨hvc, hwc⟩, -⟩ :=
      hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hT.isAncestor_root v w, hwv⟩
    have hcu : u ≠ c := fun h ↦ hu ((hT.pathSubgraph_le_of_isSubtree hH hv hw).1
      ((hT.mem_verts_pathSubgraph_iff).mpr (h ▸ hwc)))
    have hd_xw := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hvu hvc.adj hcu
      ((hT.bridgeReachSet_eq_sector hvu).symm ▸ hx)
      ((hT.bridgeReachSet_eq_sector hvc.adj).symm ▸ hwc)
    have hd_vx := hT.isAncestor_iff_dist_add_dist_eq.mp hx
    have hd_vw := hT.isAncestor_iff_dist_add_dist_eq.mp hwc
    rw [dist_eq_one_iff_adj.mpr hvu] at hd_vx
    rw [dist_eq_one_iff_adj.mpr hvc.adj] at hd_vw
    rw [T.dist_comm (u := x) (v := u)] at hd_xw; omega

private lemma dist_eq_of_mem_sector_ne (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    {v₁ v₂ u₁ u₂ x₁ x₂ : V} (hv₁ : v₁ ∈ H.verts) (hv₂ : v₂ ∈ H.verts) (hne : v₁ ≠ v₂)
    (hvu₁ : T.Adj v₁ u₁) (hu₁ : u₁ ∉ H.verts) (hx₁ : x₁ ∈ hT.sector v₁ u₁)
    (hvu₂ : T.Adj v₂ u₂) (hu₂ : u₂ ∉ H.verts) (hx₂ : x₂ ∈ hT.sector v₂ u₂) :
    T.dist x₁ x₂ = T.dist v₁ x₁ + T.dist v₁ v₂ + T.dist v₂ x₂ := by
  obtain ⟨c₁, ⟨hvc₁, hv₂_c₁⟩, -⟩ :=
    hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hT.isAncestor_root v₁ v₂, hne.symm⟩
  have hcu₁ : u₁ ≠ c₁ := fun h ↦ hu₁ ((hT.pathSubgraph_le_of_isSubtree hH hv₁ hv₂).1
    ((hT.mem_verts_pathSubgraph_iff).mpr (h ▸ hv₂_c₁)))
  have hd_x₂v₁ := dist_add_eq_of_mem_sector hT hH hv₂ hv₁ hvu₂ hu₂ hx₂
  rw [T.dist_comm (u := v₂) (v := v₁), T.dist_comm (u := x₂) (v := v₁)] at hd_x₂v₁
  have hd_v₁v₂ := hT.isAncestor_iff_dist_add_dist_eq.mp hv₂_c₁
  have hx₂_c₁ : x₂ ∈ hT.sector v₁ c₁ := by
    rw [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq]
    have := dist_triangle hT c₁ v₂ x₂; have := dist_triangle hT v₁ c₁ x₂; omega
  have hd_x₁x₂ := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hvu₁ hvc₁.adj hcu₁
    ((hT.bridgeReachSet_eq_sector hvu₁).symm ▸ hx₁)
    ((hT.bridgeReachSet_eq_sector hvc₁.adj).symm ▸ hx₂_c₁)
  have hd_v₁x₁ := hT.isAncestor_iff_dist_add_dist_eq.mp hx₁
  have hd_v₁x₂ := hT.isAncestor_iff_dist_add_dist_eq.mp hx₂_c₁
  rw [dist_eq_one_iff_adj.mpr hvu₁] at hd_v₁x₁
  rw [dist_eq_one_iff_adj.mpr hvc₁.adj] at hd_v₁v₂ hd_v₁x₂
  rw [T.dist_comm (u := x₁) (v := u₁)] at hd_x₁x₂; omega

private lemma dist_add_one_of_isChild_mem_sector (hT : T.IsTree) {o u c x : V}
    (huc : hT.IsChild o u c) (hx : x ∈ hT.sector o c) :
    T.dist u x = T.dist c x + 1 ∧ x ∈ hT.sector u c := by
  have hd1 := hT.isAncestor_iff_dist_add_dist_eq.mp (hT.isAncestor_trans huc.isAncestor hx)
  have hd2 := hT.isAncestor_iff_dist_add_dist_eq.mp hx
  have hd3 := (hT.isChild_iff_adj_and_dist_eq.mp huc).2
  refine ⟨by omega, ?_⟩
  rw [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq, dist_eq_one_iff_adj.mpr huc.adj]
  omega

private lemma degree_eq_card_childrenFinset_add_one (hT : T.IsTree) [Fintype V]
    [DecidableRel T.Adj] {o x : V} (hx : x ≠ o) :
    T.degree x = (hT.childrenFinset o x).card + 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hnotmem : hT.treeParent o x ∉ hT.childrenFinset o x := fun hch ↦
    (hT.isChild_treeParent hx).ne (hT.isAncestor_antisymm (hT.isChild_treeParent hx).isAncestor
      ((hT.mem_childrenFinset_iff).mp hch).isAncestor)
  have heq : T.neighborFinset x = insert (hT.treeParent o x) (hT.childrenFinset o x) := by
    ext y
    simp only [mem_neighborFinset, Finset.mem_insert, IsTree.mem_childrenFinset_iff]
    rw [hT.adj_iff_isChild_or_isChild (o := o)]
    exact ⟨fun h ↦ h.elim Or.inr fun hyx ↦ Or.inl ((hT.treeParent_eq_iff hx).mpr hyx).symm,
      fun h ↦ h.elim (fun hy ↦ Or.inr (hy ▸ hT.isChild_treeParent hx)) Or.inl⟩
  rw [heq, Finset.card_insert_of_notMem hnotmem]

private lemma exists_leaf_in_sector (hT : T.IsTree) [Fintype V] [DecidableRel T.Adj]
    {o u : V} (hu : u ≠ o) :
    ∃ x ∈ hT.sector o u, x ∈ (treeLeaves T) := by
  classical
  let S : Finset V := Finset.univ.filter (· ∈ hT.sector o u)
  obtain ⟨x, hxS, hmax⟩ := Finset.exists_max_image S (fun y ↦ T.dist o y)
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hT.self_mem_sector o u⟩⟩
  have hx_sec : x ∈ hT.sector o u := (Finset.mem_filter.mp hxS).2
  have hx_ne : x ≠ o := fun h ↦ hu (hT.isAncestor_root_iff.mp (h ▸ hx_sec))
  have hch_empty : hT.childrenFinset o x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ by
    have hxc : hT.IsChild o x c := (hT.mem_childrenFinset_iff).mp hc
    have hle := hmax c (Finset.mem_filter.mpr ⟨Finset.mem_univ c,
      hT.isAncestor_trans hx_sec hxc.isAncestor⟩)
    have hlt := (hT.isChild_iff_adj_and_dist_eq.mp hxc).2
    omega
  refine ⟨x, hx_sec, ?_⟩
  rw [mem_treeLeaves_iff, degree_eq_card_childrenFinset_add_one hT hx_ne, hch_empty,
    Finset.card_empty]

private inductive BinaryWitnessTree (hT : T.IsTree) [Fintype V] [DecidableRel T.Adj] (o : V) :
    V → ℕ → ℕ → Type _
  | leaf {u x : V} {a : ℕ}
      (hx_sec : x ∈ hT.sector o u) (hx_leaf : x ∈ (treeLeaves T)) (hx_dist : T.dist u x = a) :
      BinaryWitnessTree hT o u a 0
  | unary {u c : V} {b s : ℕ}
      (hc : hT.IsChild o u c) (t : BinaryWitnessTree hT o c b s) :
      BinaryWitnessTree hT o u (b + 1) s
  | branch {u c₁ c₂ : V} {b s₁ s₂ : ℕ}
      (hc₁ : hT.IsChild o u c₁) (hc₂ : hT.IsChild o u c₂) (hne : c₁ ≠ c₂)
      (t₁ : BinaryWitnessTree hT o c₁ b s₁) (t₂ : BinaryWitnessTree hT o c₂ b s₂) :
      BinaryWitnessTree hT o u (b + 1) (max s₁ s₂ + 1)

private def BinaryWitnessTree.mem {hT : T.IsTree} [Fintype V] [DecidableRel T.Adj] {o : V} :
    ∀ {u : V} {a s : ℕ}, BinaryWitnessTree hT o u a s → V → Prop
  | _, _, _, .leaf (x := x) _ _ _, y => y = x
  | _, _, _, .unary _ t, y => t.mem y
  | _, _, _, .branch _ _ _ t₁ t₂, y => t₁.mem y ∨ t₂.mem y

private lemma BinaryWitnessTree.mem_spec {hT : T.IsTree} [Fintype V] [DecidableRel T.Adj] {o : V} :
    ∀ {u : V} {a s : ℕ} (t : BinaryWitnessTree hT o u a s),
      (∃ x, t.mem x) ∧ ∀ x, t.mem x → x ∈ hT.sector o u ∧ x ∈ (treeLeaves T) ∧ T.dist u x = a
  | _, _, _, .leaf (x := x) hs hl hd => ⟨⟨x, rfl⟩, fun _ hy ↦ hy ▸ ⟨hs, hl, hd⟩⟩
  | _, _, _, .unary hc t => by
      obtain ⟨⟨x, hx⟩, ih⟩ := t.mem_spec
      refine ⟨⟨x, hx⟩, fun y hy ↦ ?_⟩
      obtain ⟨hs, hl, hd⟩ := ih y hy
      have := (dist_add_one_of_isChild_mem_sector hT hc hs).1
      exact ⟨hT.isAncestor_trans hc.isAncestor hs, hl, by omega⟩
  | _, _, _, .branch hc₁ hc₂ _ t₁ t₂ => by
      obtain ⟨⟨x₁, hx₁⟩, h₁⟩ := t₁.mem_spec
      obtain ⟨_, h₂⟩ := t₂.mem_spec
      refine ⟨⟨x₁, Or.inl hx₁⟩, fun y hy ↦ hy.elim (fun hy₁ ↦ ?_) (fun hy₂ ↦ ?_)⟩
      · obtain ⟨hs, hl, hd⟩ := h₁ y hy₁
        have := (dist_add_one_of_isChild_mem_sector hT hc₁ hs).1
        exact ⟨hT.isAncestor_trans hc₁.isAncestor hs, hl, by omega⟩
      · obtain ⟨hs, hl, hd⟩ := h₂ y hy₂
        have := (dist_add_one_of_isChild_mem_sector hT hc₂ hs).1
        exact ⟨hT.isAncestor_trans hc₂.isAncestor hs, hl, by omega⟩

private lemma BinaryWitnessTree.exists_witness {hT : T.IsTree} [Fintype V] [DecidableRel T.Adj]
    {o : V} : ∀ {u : V} {a s : ℕ} (t : BinaryWitnessTree hT o u a s),
      ∃ x, t.mem x ∧ s + 1 ≤ (witnessedPathLengthsIn T x (2 * a)).card
  | _, _, _, .leaf (x := x) _ hl _ =>
      ⟨x, rfl, Finset.card_pos.mpr ⟨0, mem_witnessedPathLengthsIn_iff.mpr
        ⟨zero_mem_witnessedPathLengths hl, Nat.zero_le _⟩⟩⟩
  | _, _, _, .unary _ t => by
      obtain ⟨x, hx, hcard⟩ := t.exists_witness
      exact ⟨x, hx, hcard.trans (Finset.card_le_card fun l hl ↦
        mem_witnessedPathLengthsIn_iff.mpr ⟨(mem_witnessedPathLengthsIn_iff.mp hl).1,
          by have := (mem_witnessedPathLengthsIn_iff.mp hl).2; omega⟩)⟩
  | u, _, _, .branch (b := b) (s₁ := s₁) (s₂ := s₂) hc₁ hc₂ hne t₁ t₂ => by
      classical
      have step : ∀ {sa sb : ℕ} {ca cb : V} (hca : hT.IsChild o u ca) (hcb : hT.IsChild o u cb),
          ca ≠ cb → (ta : BinaryWitnessTree hT o ca b sa) →
          (tb : BinaryWitnessTree hT o cb b sb) →
          ∃ x, (ta.mem x ∨ tb.mem x) ∧
            sa + 1 + 1 ≤ (witnessedPathLengthsIn T x (2 * (b + 1))).card := by
        intro sa sb ca cb hca hcb hcab ta tb
        obtain ⟨x, hxa, hx_card⟩ := ta.exists_witness
        obtain ⟨⟨y, hyb⟩, hb_all⟩ := tb.mem_spec
        obtain ⟨hxs, hxl, hxd⟩ := ta.mem_spec.2 x hxa
        obtain ⟨hys, hyl, hyd⟩ := hb_all y hyb
        have hdist_xy : T.dist x y = 2 * (b + 1) := by
          have h1 := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hca.adj hcb.adj hcab
            ((hT.bridgeReachSet_eq_sector hca.adj).symm ▸
              (dist_add_one_of_isChild_mem_sector hT hca hxs).2)
            ((hT.bridgeReachSet_eq_sector hcb.adj).symm ▸
              (dist_add_one_of_isChild_mem_sector hT hcb hys).2)
          have := (dist_add_one_of_isChild_mem_sector hT hca hxs).1
          have := (dist_add_one_of_isChild_mem_sector hT hcb hys).1
          rw [T.dist_comm (u := x) (v := ca)] at h1; omega
        have hnew_mem : 2 * (b + 1) ∈ witnessedPathLengthsIn T x (2 * (b + 1)) := by
          rw [mem_witnessedPathLengthsIn_iff, (mem_witnessedPathLengths_iff_dist hT)]
          exact ⟨⟨hxl, y, hyl, hdist_xy⟩, le_rfl⟩
        have hnew_not : 2 * (b + 1) ∉ witnessedPathLengthsIn T x (2 * b) := by
          rw [mem_witnessedPathLengthsIn_iff]; omega
        have hsub : insert (2 * (b + 1)) (witnessedPathLengthsIn T x (2 * b)) ⊆
            witnessedPathLengthsIn T x (2 * (b + 1)) :=
          Finset.insert_subset_iff.mpr ⟨hnew_mem, fun l hl ↦
            mem_witnessedPathLengthsIn_iff.mpr ⟨(mem_witnessedPathLengthsIn_iff.mp hl).1,
              by have := (mem_witnessedPathLengthsIn_iff.mp hl).2; omega⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnew_not] at hle
        exact ⟨x, Or.inl hxa, by omega⟩
      rcases le_total s₁ s₂ with hle | hle
      · obtain ⟨x, hx, hc⟩ := step hc₂ hc₁ hne.symm t₂ t₁
        exact ⟨x, hx.symm, by rwa [max_eq_right hle]⟩
      · obtain ⟨x, hx, hc⟩ := step hc₁ hc₂ hne t₁ t₂
        exact ⟨x, hx, by rwa [max_eq_left hle]⟩

private lemma exists_depth_witness_tree (hT : T.IsTree) [Fintype V] [DecidableRel T.Adj]
    (o : V) (hdeg : ∀ v : V, T.degree v ≠ 2) :
    ∀ (d : ℕ) (u : V), u ≠ o →
      (∀ x ∈ hT.sector o u, x ∈ (treeLeaves T) → d ≤ T.dist u x) →
      ∃ L : Finset V,
        (∀ x ∈ L, x ∈ hT.sector o u ∧ x ∈ (treeLeaves T)) ∧
        2 ^ d ≤ L.card ∧
        ∀ (a s : ℕ) (S : Finset V), S ⊆ L → (∀ x ∈ S, T.dist u x = a) → 2 ^ s ≤ S.card →
          ∃ s' ≥ s, Nonempty (BinaryWitnessTree hT o u a s') := by
  classical
  intro d
  induction d with
  | zero =>
    intro u hu _
    obtain ⟨x, hx_sec, hx_leaf⟩ := exists_leaf_in_sector hT hu
    refine ⟨{x}, fun y hy ↦ by rw [Finset.mem_singleton.mp hy]; exact ⟨hx_sec, hx_leaf⟩,
      by simp, fun a s S hSL hSa hScard ↦ ?_⟩
    have hS1 : S.card ≤ 1 := (Finset.card_le_card hSL).trans (by simp)
    have hs0 : s = 0 := by_contra fun hs ↦ by
      have : 2 ≤ 2 ^ s := by
        simpa only [pow_one] using
          Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.pos_of_ne_zero hs)
      omega
    obtain ⟨y, hyS⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hScard)
    exact ⟨0, hs0.le, ⟨.leaf hx_sec hx_leaf ((Finset.mem_singleton.mp (hSL hyS)) ▸ hSa y hyS)⟩⟩
  | succ d ih =>
    intro u hu hdeep
    have hu_not_leaf : ¬ T.degree u ≤ 1 := fun hleaf ↦ by
      have := hdeep u (hT.self_mem_sector o u) (mem_treeLeaves_iff.mpr hleaf)
      simp at this
    have hch_ge2 : 1 < (hT.childrenFinset o u).card := by
      have := hdeg u; have := degree_eq_card_childrenFinset_add_one hT hu; omega
    obtain ⟨c₁, hc₁, c₂, hc₂, hc_ne⟩ := Finset.one_lt_card.mp hch_ge2
    have huc₁ : hT.IsChild o u c₁ := (hT.mem_childrenFinset_iff).mp hc₁
    have huc₂ : hT.IsChild o u c₂ := (hT.mem_childrenFinset_iff).mp hc₂
    have mk_deep : ∀ {c : V}, hT.IsChild o u c →
        ∀ x ∈ hT.sector o c, x ∈ (treeLeaves T) → d ≤ T.dist c x := fun huc x hx hxl ↦ by
      have := hdeep x (hT.isAncestor_trans huc.isAncestor hx) hxl
      have := (dist_add_one_of_isChild_mem_sector hT huc hx).1; omega
    obtain ⟨L₁, hL₁_mem, hL₁_card, hL₁_tr⟩ := ih c₁ huc₁.ne_root (mk_deep huc₁)
    obtain ⟨L₂, hL₂_mem, hL₂_card, hL₂_tr⟩ := ih c₂ huc₂.ne_root (mk_deep huc₂)
    have hdisj : Disjoint L₁ L₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne huc₁ huc₂ hc_ne)
        (hL₁_mem x hx₁).1 (hL₂_mem x hx₂).1
    refine ⟨L₁ ∪ L₂, fun x hx ↦ (Finset.mem_union.mp hx).elim
        (fun h ↦ ⟨hT.isAncestor_trans huc₁.isAncestor (hL₁_mem x h).1, (hL₁_mem x h).2⟩)
        (fun h ↦ ⟨hT.isAncestor_trans huc₂.isAncestor (hL₂_mem x h).1, (hL₂_mem x h).2⟩),
      by rw [Finset.card_union_of_disjoint hdisj, pow_succ]; omega,
      fun a s S hSL hSa hScard ↦ ?_⟩
    obtain ⟨x₀, hx₀S⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) hScard)
    rcases a with _ | b
    · exfalso
      rcases Finset.mem_union.mp (hSL hx₀S) with h₁ | h₂
      · have := (dist_add_one_of_isChild_mem_sector hT huc₁ (hL₁_mem x₀ h₁).1).1
        have := hSa x₀ hx₀S; omega
      · have := (dist_add_one_of_isChild_mem_sector hT huc₂ (hL₂_mem x₀ h₂).1).1
        have := hSa x₀ hx₀S; omega
    · let S₁ : Finset V := S ∩ L₁
      let S₂ : Finset V := S ∩ L₂
      have hS_sum : S₁.card + S₂.card = S.card := by
        rw [← Finset.card_union_of_disjoint (Disjoint.mono inf_le_right inf_le_right hdisj),
          ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hSL]
      have hS₁_d : ∀ x ∈ S₁, T.dist c₁ x = b := fun x hx ↦ by
        obtain ⟨hxS, hx₁⟩ := Finset.mem_inter.mp hx
        have := (dist_add_one_of_isChild_mem_sector hT huc₁ (hL₁_mem x hx₁).1).1
        have := hSa x hxS; omega
      have hS₂_d : ∀ x ∈ S₂, T.dist c₂ x = b := fun x hx ↦ by
        obtain ⟨hxS, hx₂⟩ := Finset.mem_inter.mp hx
        have := (dist_add_one_of_isChild_mem_sector hT huc₂ (hL₂_mem x hx₂).1).1
        have := hSa x hxS; omega
      by_cases h10 : S₁.card = 0
      · obtain ⟨s', hs', ⟨t⟩⟩ := hL₂_tr b s S₂ Finset.inter_subset_right hS₂_d (by omega)
        exact ⟨s', hs', ⟨.unary huc₂ t⟩⟩
      · by_cases h20 : S₂.card = 0
        · obtain ⟨s', hs', ⟨t⟩⟩ := hL₁_tr b s S₁ Finset.inter_subset_right hS₁_d (by omega)
          exact ⟨s', hs', ⟨.unary huc₁ t⟩⟩
        · have h1_pos : 1 ≤ S₁.card := Nat.pos_of_ne_zero h10
          have h2_pos : 1 ≤ S₂.card := Nat.pos_of_ne_zero h20
          have pow_side : ∀ {u v : ℕ}, 2 ^ s ≤ u + v → v ≤ u → 1 ≤ u → 2 ^ (s - 1) ≤ u := by
            intro u v hsc hvu hu1
            rcases s with _ | s₀
            · simpa using hu1
            · have : 2 * 2 ^ s₀ ≤ u + v := by rwa [← pow_succ']
              simpa using (by omega : 2 ^ s₀ ≤ u)
          rcases le_total S₂.card S₁.card with hle | hle
          · obtain ⟨s₁, hs₁, ⟨t₁⟩⟩ := hL₁_tr b (s - 1) S₁ Finset.inter_subset_right hS₁_d
              (pow_side (hS_sum.symm ▸ hScard) hle h1_pos)
            obtain ⟨s₂, -, ⟨t₂⟩⟩ := hL₂_tr b 0 S₂ Finset.inter_subset_right hS₂_d
              (by simpa using h2_pos)
            exact ⟨max s₁ s₂ + 1, by omega, ⟨.branch huc₁ huc₂ hc_ne t₁ t₂⟩⟩
          · obtain ⟨s₁, -, ⟨t₁⟩⟩ := hL₁_tr b 0 S₁ Finset.inter_subset_right hS₁_d
              (by simpa using h1_pos)
            obtain ⟨s₂, hs₂, ⟨t₂⟩⟩ := hL₂_tr b (s - 1) S₂ Finset.inter_subset_right hS₂_d
              (pow_side (by rw [add_comm, hS_sum]; exact hScard) hle h2_pos)
            exact ⟨max s₁ s₂ + 1, by omega, ⟨.branch huc₁ huc₂ hc_ne t₁ t₂⟩⟩

private lemma cube_le_two_pow : ∀ m : ℕ, 10 ≤ m → m ^ 3 ≤ 2 ^ m := fun m hm ↦ by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm2 : 3 * m + 1 ≤ m * m := by nlinarith
    have hstep : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
      nlinarith [show 4 * m ^ 2 ≤ m ^ 3 by nlinarith,
        show (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 by ring]
    exact hstep.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (pow_succ' 2 m).symm)

private lemma rpow_one_third_ge_sixteen {N : ℕ} (hN : 4096 ≤ N) :
    (16 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have h1 : (16 : ℝ) ^ (3 : ℝ) ≤ (N : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast (by omega : 16 ^ 3 ≤ N)
  exact (by rw [← Real.rpow_mul (by norm_num)]; norm_num :
    (16 : ℝ) = ((16 : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3)).trans_le
    (Real.rpow_le_rpow (by positivity) h1 (by norm_num))

private lemma rpow_two_thirds_eq_sq {N : ℕ} :
    ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num

private lemma rpow_one_third_mul_two_thirds {N : ℕ} :
    (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · rw [← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0))]; norm_num

private lemma exists_leaf_witnessed_deep_case [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hdeg : ∀ v : V, T.degree v ≠ 2)
    {N : ℕ} (hN : 4096 ≤ N) {o u : V} (hadj : T.Adj o u)
    (hbound : ∀ x ∈ hT.sector o u, T.dist o x ≤ N / 2 - 1)
    (hdeep : ∀ x ∈ hT.sector o u, x ∈ (treeLeaves T) →
      (N : ℝ) ^ ((2 : ℝ) / 3) / 2 < (T.dist o x : ℝ)) :
    ∃ x ∈ (treeLeaves T),
      (1 : ℝ) / 24 * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ ((witnessedPathLengthsIn T x N).card : ℝ) := by
  classical
  set k : ℕ := N / 2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set d₀ : ℕ := Nat.floor ((N : ℝ) ^ ((2 : ℝ) / 3) / 2)
  have hdeep_u : ∀ x ∈ hT.sector o u, x ∈ (treeLeaves T) → d₀ ≤ T.dist u x := fun x hx hxl ↦ by
    have hlt := hdeep x hx hxl
    have hdist_ox := hT.isAncestor_iff_dist_add_dist_eq.mp hx
    rw [dist_eq_one_iff_adj.mpr hadj] at hdist_ox
    have hfl : (d₀ : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) / 2 := Nat.floor_le (by positivity)
    have hox : (T.dist o x : ℝ) = 1 + (T.dist u x : ℝ) := by exact_mod_cast hdist_ox.symm
    have : d₀ < T.dist u x + 1 := by exact_mod_cast (by linarith : (d₀ : ℝ) < (T.dist u x : ℝ) + 1)
    omega
  obtain ⟨L, hL_mem, hL_card, hL_tr⟩ :=
    exists_depth_witness_tree hT o hdeg d₀ u hadj.ne.symm hdeep_u
  have hL_depth_lt : ∀ x ∈ L, T.dist u x < k := fun x hxL ↦ by
    have := hbound x (hL_mem x hxL).1
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp (hL_mem x hxL).1
    rw [dist_eq_one_iff_adj.mpr hadj] at h2; omega
  have hsum_fib : ∑ a ∈ Finset.range k, (L.filter fun x ↦ T.dist u x = a).card = L.card := by
    have := Finset.sum_card_fiberwise_eq_card_filter L (Finset.range k) (fun x ↦ T.dist u x)
    rwa [Finset.filter_true_of_mem fun x hx ↦ Finset.mem_range.mpr (hL_depth_lt x hx)] at this
  obtain ⟨a, ha_range, ha_card⟩ :
      ∃ a ∈ Finset.range k, L.card ≤ k * (L.filter fun x ↦ T.dist u x = a).card := by
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ hall
    rw [← Finset.mul_sum, hsum_fib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_comm] at hlt
    exact lt_irrefl _ hlt
  have ha_lt_k : a < k := Finset.mem_range.mp ha_range
  set m : ℕ := Nat.ceil ((N : ℝ) ^ ((1 : ℝ) / 3))
  have hm_ge16 : 16 ≤ m := by exact_mod_cast (rpow_one_third_ge_sixteen hN).trans (Nat.le_ceil _)
  have hN_le_m3 : N ≤ m ^ 3 := by
    have h3 : (N : ℝ) ≤ (m : ℝ) ^ (3 : ℕ) :=
      calc (N : ℝ) = ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
        _ ≤ (m : ℝ) ^ (3 : ℕ) := by gcongr; exact Nat.le_ceil _
    exact_mod_cast h3
  have hk_le_2m : k ≤ 2 ^ m := le_trans (by omega) (hN_le_m3.trans (cube_le_two_pow m (by omega)))
  have h2m_le_d0 : 2 * m ≤ d₀ := by
    have hm_lt : ((m - 1 : ℕ) : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 3))]
    have hsq_lt : ((m - 1 : ℕ) : ℝ) ^ 2 < (N : ℝ) ^ ((2 : ℝ) / 3) :=
      rpow_two_thirds_eq_sq (N := N) ▸ sq_lt_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (m - 1)])
        hm_lt
    have h4m_le : (4 * m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) ^ 2 := by
      have : 6 * m ≤ m * m + 1 := by nlinarith
      have : (m - 1) * (m - 1) + 2 * m = m * m + 1 := by zify [show 1 ≤ m by omega]; ring
      exact_mod_cast (by rw [sq]; omega : 4 * m ≤ (m - 1) ^ 2)
    exact Nat.le_floor (by push_cast; linarith : ((2 * m : ℕ) : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) / 2)
  set s : ℕ := d₀ - m
  have h2s_le : 2 ^ s ≤ (L.filter fun x ↦ T.dist u x = a).card := Nat.le_of_mul_le_mul_left (by
    calc k * 2 ^ s ≤ 2 ^ m * 2 ^ s := Nat.mul_le_mul_right _ hk_le_2m
      _ = 2 ^ d₀ := by rw [← pow_add, show m + s = d₀ by omega]
      _ ≤ L.card := hL_card
      _ ≤ k * (L.filter fun x ↦ T.dist u x = a).card := ha_card) (by omega)
  obtain ⟨s', hs', ⟨t⟩⟩ := hL_tr a s _ (Finset.filter_subset _ _)
    (fun _ hy ↦ (Finset.mem_filter.mp hy).2) h2s_le
  obtain ⟨x, hx_mem, hx_card⟩ := t.exists_witness
  refine ⟨x, (t.mem_spec.2 x hx_mem).2.1, ?_⟩
  have hcard_N : d₀ + 1 ≤ 2 * (witnessedPathLengthsIn T x N).card := by
    have h1 : s + 1 ≤ (witnessedPathLengthsIn T x N).card :=
      (Nat.add_le_add_right hs' 1).trans (hx_card.trans (Finset.card_le_card fun l hl ↦
        mem_witnessedPathLengthsIn_iff.mpr ⟨(mem_witnessedPathLengthsIn_iff.mp hl).1,
          by have := (mem_witnessedPathLengthsIn_iff.mp hl).2; omega⟩))
    omega
  have h2s_geR : ((d₀ : ℝ) + 1) ≤ 2 * ((witnessedPathLengthsIn T x N).card : ℝ) := by
    exact_mod_cast hcard_N
  linarith [Nat.lt_floor_add_one ((N : ℝ) ^ ((2 : ℝ) / 3) / 2)]

private lemma exists_leaf_witnessed_shallow_case [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {N : ℕ} (hN : 4096 ≤ N) {v : ℕ → V} {x : Fin (N / 2 - 1) → V}
    (hx_leaf : ∀ j, x j ∈ (treeLeaves T))
    (hx_dist : ∀ j, (T.dist (v (j.val + 1)) (x j) : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) / 2)
    (hdist_pair : ∀ {j₁ j₂ : Fin (N / 2 - 1)}, j₁ < j₂ →
      T.dist (x j₁) (x j₂) =
        T.dist (v (j₁.val + 1)) (x j₁) + T.dist (v (j₂.val + 1)) (x j₂) + (j₂.val - j₁.val)) :
    ∃ y ∈ (treeLeaves T),
      (1 : ℝ) / 24 * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ ((witnessedPathLengthsIn T y N).card : ℝ) := by
  classical
  let k : ℕ := N / 2
  have hk_ge : 2048 ≤ k := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN13_ge : (16 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := rpow_one_third_ge_sixteen hN
  have hN23_ge : (256 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← rpow_two_thirds_eq_sq]; nlinarith
  have hN23_le_half : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) / 2 := by
    have := rpow_one_third_mul_two_thirds (N := N); nlinarith
  let a : Fin (k - 1) → ℝ := fun j ↦ (T.dist (v (j.val + 1)) (x j) : ℝ)
  let m : ℝ := (N : ℝ) ^ ((2 : ℝ) / 3) / 2
  have hm_ge : (1 : ℝ) / 16 ≤ m := by dsimp only [m]; linarith
  have hadd := additive_seq_card_bound a hm_ge fun j ↦ ⟨Nat.cast_nonneg _, hx_dist j⟩
  have hsqrt_le : Real.sqrt m ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
    calc Real.sqrt m ≤ Real.sqrt ((N : ℝ) ^ ((2 : ℝ) / 3)) :=
          Real.sqrt_le_sqrt (by dsimp only [m]; linarith)
      _ = (N : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← rpow_two_thirds_eq_sq, Real.sqrt_sq (Real.rpow_nonneg hN_pos.le _)]
  have hlhs : (1 : ℝ) / 12 * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ ((k - 1 : ℕ) : ℝ) / (4 * Real.sqrt m) := by
    have hsq_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
    have hk1_ge : (N : ℝ) / 3 ≤ ((k - 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ 3 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 3 * (k - 1))
      linarith
    rw [le_div_iff₀ (by positivity)]
    have hstep : (N : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt m ≤ (N : ℝ) := by
      calc (N : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt m
          ≤ (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) := by rw [mul_comm, rpow_one_third_mul_two_thirds]
    linarith
  have hdist_le_N : ∀ {j₁ j₂ : Fin (k - 1)}, j₁ < j₂ → T.dist (x j₁) (x j₂) ≤ N := by
    intro j₁ j₂ hlt
    rw [hdist_pair hlt]
    have hreal : ((T.dist (v (j₁.val + 1)) (x j₁) + T.dist (v (j₂.val + 1)) (x j₂) +
        (j₂.val - j₁.val) : ℕ) : ℝ) ≤ (N : ℝ) := by
      have h1 := hx_dist j₁; have h2 := hx_dist j₂
      have h3 : ((j₂.val - j₁.val : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
        have hR : 2 * ((j₂.val - j₁.val : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (by omega : 2 * (j₂.val - j₁.val) ≤ N)
        linarith
      push_cast; linarith
    exact_mod_cast hreal
  have witness_ep : ∀ (j₀ : Fin (k - 1)) (f : Fin (k - 1) → ℝ) (c : ℝ),
      (1 : ℝ) / 12 * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ ((Finset.univ.image f).card : ℝ) →
      (∀ j : Fin (k - 1), j ≠ j₀ → T.dist (x j₀) (x j) ≤ N ∧
        f j + c = (T.dist (x j₀) (x j) : ℝ)) →
      ∃ y ∈ (treeLeaves T),
        (1 : ℝ) / 24 * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ ((witnessedPathLengthsIn T y N).card : ℝ) := by
    intro j₀ f c hf hdist_eq
    refine ⟨x j₀, hx_leaf j₀, ?_⟩
    let E : Finset (Fin (k - 1)) := Finset.univ.erase j₀
    have hcard_le : (Finset.univ.image f).card ≤ (E.image f).card + 1 :=
      (Finset.card_le_card (t := insert (f j₀) (E.image f)) fun y hy ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
        by_cases hj : j = j₀
        · exact hj ▸ Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))).trans
        (Finset.card_insert_le _ _)
    have hshift : (E.image f).card ≤ (witnessedPathLengthsIn T (x j₀) N).card := by
      calc (E.image f).card = ((E.image f).image (fun y ↦ y + c)).card :=
            (Finset.card_image_of_injective _ (add_left_injective _)).symm
        _ ≤ ((witnessedPathLengthsIn T (x j₀) N).image (Nat.cast : ℕ → ℝ)).card :=
            Finset.card_le_card fun z hz ↦ by
              obtain ⟨_, hy, rfl⟩ := Finset.mem_image.mp hz
              obtain ⟨j, hjE, rfl⟩ := Finset.mem_image.mp hy
              obtain ⟨hleN, heqR⟩ := hdist_eq j (Finset.mem_erase.mp hjE).1
              exact Finset.mem_image.mpr ⟨T.dist (x j₀) (x j), mem_witnessedPathLengthsIn_iff.mpr
                ⟨((mem_witnessedPathLengths_iff_dist hT)).mpr ⟨hx_leaf j₀, x j, hx_leaf j, rfl⟩,
                  hleN⟩, heqR.symm⟩
        _ ≤ (witnessedPathLengthsIn T (x j₀) N).card := Finset.card_image_le
    have hle_R : ((Finset.univ.image f).card : ℝ) ≤
        ((witnessedPathLengthsIn T (x j₀) N).card : ℝ) + 1 := by
      exact_mod_cast hcard_le.trans (Nat.add_le_add_right hshift 1)
    linarith
  rcases le_max_iff.mp (hlhs.trans hadd) with hplus | hminus
  · let j₀ : Fin (k - 1) := ⟨0, by omega⟩
    refine witness_ep j₀ (fun j ↦ a j + (j.val + 1 : ℝ)) (a j₀ - 1) hplus fun j hne ↦ ?_
    have hlt : j₀ < j := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0))
    refine ⟨hdist_le_N hlt, ?_⟩
    rw [hdist_pair hlt, Nat.sub_zero]; simp only [a, j₀]; push_cast; ring
  · let jl : Fin (k - 1) := ⟨k - 2, by omega⟩
    refine witness_ep jl (fun j ↦ a j - (j.val + 1 : ℝ)) (a jl + (k - 1 : ℝ)) hminus fun j hne ↦ ?_
    have hlt : j < jl := Fin.lt_def.mpr (by
      have : j.val ≠ k - 2 := fun h ↦ hne (Fin.ext h); have := j.isLt; dsimp only [jl]; omega)
    refine ⟨by rw [dist_comm]; exact hdist_le_N hlt, ?_⟩
    rw [dist_comm, hdist_pair hlt]; simp only [a, jl]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (Nat.le_of_lt hlt),
      Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast; ring

end TreeMetricHelpers

/-- **Short leaf-to-leaf path lengths in degree-2-free trees**: there exist absolute constants
`C > 0` and `N₀ : ℕ` such that for all `N ≥ N₀`, every finite tree `T` with no vertex of degree `2`
containing a simple path of length at least `N / 2` has a leaf `v ∈ (treeLeaves T)` witnessing at
least `C * N ^ (2 / 3)` distinct leaf-to-leaf path lengths in `[0, N]`. -/
theorem exists_leaf_witnessedPathLengthsIn_ge_rpow_two_thirds :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj],
        T.IsTree → (∀ v : V, T.degree v ≠ 2) →
        (∃ u w : V, ∃ p : T.Walk u w, p.IsPath ∧ N / 2 ≤ p.length) →
        ∃ v ∈ (treeLeaves T),
          C * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ ((witnessedPathLengthsIn T v N).card : ℝ) := by
  classical
  refine ⟨1 / 24, by norm_num, 4096, fun N hN {V} _ {T} _ hT hdeg hlong ↦ ?_⟩
  set k : ℕ := N / 2
  have hk_ge : 2048 ≤ k := by omega
  obtain ⟨⟨v₀, vM⟩, -, hmax_pair⟩ := Finset.exists_max_image (Finset.univ : Finset (V × V))
    (fun p ↦ T.dist p.1 p.2) (by obtain ⟨u, w, -⟩ := hlong; exact ⟨(u, w), Finset.mem_univ _⟩)
  set P := hT.uniquePath v₀ vM
  set M : ℕ := P.length
  have hdist_le_M : ∀ x y : V, T.dist x y ≤ M := fun x y ↦
    (hmax_pair (x, y) (Finset.mem_univ _)).trans_eq (hT.uniquePath_length_eq_dist v₀ vM).symm
  have hk_le_M : k ≤ M := by
    obtain ⟨u, w, p, hp, hplen⟩ := hlong
    have hduw : T.dist u w = p.length := by
      rw [← hT.uniquePath_length_eq_dist, hT.uniquePath_eq_of_isPath hp]
    exact hplen.trans (hduw ▸ hdist_le_M u w)
  let H : T.Subgraph := hT.pathSubgraph v₀ vM
  have hH : H.IsSubtree := hT.isSubtree_pathSubgraph v₀ vM
  let v : ℕ → V := fun i ↦ P.getVert i
  have hv_mem : ∀ i, v i ∈ H.verts := fun i ↦
    (hT.mem_verts_pathSubgraph_iff).mpr (P.getVert_mem_support i)
  have hv_dist : ∀ {i j : ℕ}, i ≤ j → j ≤ M → T.dist (v i) (v j) = j - i :=
    fun hij hj ↦ dist_getVert_getVert hT hij hj
  have hex_off : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → ∃ u : V, T.Adj (v i) u ∧ u ∉ H.verts := by
    intro i hi1 hik
    have hiM : i + 1 ≤ M := by omega
    have hadj_prev : T.Adj (v i) (v (i - 1)) := by
      rw [← dist_eq_one_iff_adj, dist_comm, hv_dist (by omega) (by omega)]; omega
    have hadj_next : T.Adj (v i) (v (i + 1)) := by
      rw [← dist_eq_one_iff_adj, hv_dist (by omega) hiM]; omega
    have hne_pn : v (i - 1) ≠ v (i + 1) := fun heq ↦ by
      have h2 := hv_dist (i := i - 1) (j := i + 1) (by omega) hiM
      rw [heq, dist_self] at h2; omega
    have hdeg_ge2 : 2 ≤ T.degree (v i) := by
      rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_pair hne_pn).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (mem_neighborFinset T (v i) _).mpr hadj_prev
      · rw [Finset.mem_singleton.mp hz]; exact (mem_neighborFinset T (v i) _).mpr hadj_next
    have hdeg_ge3 : 3 ≤ T.degree (v i) := by have := hdeg (v i); omega
    by_contra hall; push Not at hall
    have hsub : T.neighborFinset (v i) ⊆ {v (i - 1), v (i + 1)} := fun z hz ↦ by
      have hadj_z : T.Adj (v i) z := (mem_neighborFinset T (v i) z).mp hz
      obtain ⟨j, hj_eq, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp
        ((hT.mem_verts_pathSubgraph_iff).mp (hall z hadj_z))
      have hd1 : T.dist (v i) z = 1 := dist_eq_one_iff_adj.mpr hadj_z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases le_total j i with hji | hij
      · have hdist_ji := hv_dist hji (by omega)
        rw [dist_comm, ← hj_eq] at hd1; have : i - j = 1 := hdist_ji.symm.trans hd1
        exact Or.inl (by rw [← hj_eq, show j = i - 1 by omega])
      · have hdist_ij := hv_dist hij hj_le
        rw [← hj_eq] at hd1; have : j - i = 1 := hdist_ij.symm.trans hd1
        exact Or.inr (by rw [← hj_eq, show j = i + 1 by omega])
    have : T.degree (v i) ≤ 2 :=
      T.card_neighborFinset_eq_degree (v i) ▸ (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have hsec_bound : ∀ {i : ℕ} {u x : V}, 1 ≤ i → i ≤ k - 1 → T.Adj (v i) u → u ∉ H.verts →
      x ∈ hT.sector (v i) u → T.dist (v i) x ≤ i := fun {i u x} hi1 hik hadj hu hx ↦ by
    have hdist_M := dist_add_eq_of_mem_sector hT hH (hv_mem i)
      (hT.right_mem_verts_pathSubgraph v₀ vM) hadj hu hx
    have hviM : T.dist (v i) vM = M - i := by
      simpa only [show v M = vM from P.getVert_length] using hv_dist (by omega) le_rfl
    have := hdist_le_M x vM; omega
  by_cases hcase1 : ∃ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ k - 1) (u : V),
      T.Adj (v i) u ∧ u ∉ H.verts ∧
      ∀ x ∈ hT.sector (v i) u, x ∈ (treeLeaves T) →
        (N : ℝ) ^ ((2 : ℝ) / 3) / 2 < (T.dist (v i) x : ℝ)
  · obtain ⟨i, hi1, hik, u, hadj, hu_not, hdeep⟩ := hcase1
    exact exists_leaf_witnessed_deep_case hT hdeg hN hadj
      (fun x hx ↦ (hsec_bound hi1 hik hadj hu_not hx).trans hik) hdeep
  · push Not at hcase1
    have hex_shallow : ∀ j : Fin (k - 1), ∃ u x : V,
        T.Adj (v (j.val + 1)) u ∧ u ∉ H.verts ∧ x ∈ hT.sector (v (j.val + 1)) u ∧
        x ∈ (treeLeaves T) ∧
        (T.dist (v (j.val + 1)) x : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) / 2 := fun j ↦ by
      obtain ⟨u, hadj, hu_not⟩ := hex_off (j.val + 1) (by omega) (by omega)
      obtain ⟨x, hx_sec, hx_leaf, hx_dist⟩ :=
        hcase1 (j.val + 1) (by omega) (by omega) u hadj hu_not
      exact ⟨u, x, hadj, hu_not, hx_sec, hx_leaf, hx_dist⟩
    choose u x hadj hu_not hx_sec hx_leaf hx_dist using hex_shallow
    exact exists_leaf_witnessed_shallow_case hT hN hx_leaf hx_dist fun {j₁ j₂} hlt ↦ by
      have hne_v : v (j₁.val + 1) ≠ v (j₂.val + 1) := fun heq ↦ by
        have hd := hv_dist (i := j₁.val + 1) (j := j₂.val + 1) (by omega) (by omega)
        rw [heq, dist_self] at hd; omega
      have hd := dist_eq_of_mem_sector_ne hT hH (hv_mem _) (hv_mem _) hne_v
        (hadj j₁) (hu_not j₁) (hx_sec j₁) (hadj j₂) (hu_not j₂) (hx_sec j₂)
      rw [hv_dist (i := j₁.val + 1) (j := j₂.val + 1) (by omega) (by omega)] at hd; omega

end Papers.arxiv_2504_11656

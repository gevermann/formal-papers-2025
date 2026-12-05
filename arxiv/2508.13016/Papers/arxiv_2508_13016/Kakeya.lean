module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Marchwicki, Błażej Żmija, "Bounded
   ranges of cardinal functions", arXiv:2508.13016, https://arxiv.org/abs/2508.13016. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2508_13016.Dyadic
public import Papers.arxiv_2508_13016.Lockers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Interval.Set.Nat

/-!
# Kakeya Conditions and Bounded Ranges for Interval-Filling Sequences

This module formalizes Kakeya's theorem and the second half of Section 4 of Jacek Marchwicki
and Błażej Żmija's *Bounded ranges of cardinal functions* (`arXiv:2508.13016`, lines 378–391
and 455–598), inside `namespace Papers.arxiv_2508_13016`, under standard Lean axioms:

1. **Kakeya's theorem**: `isFiniteUnionIntervals_iff_eventually_le_tailSum` and
   `isCantorSet_of_eventually_tailSum_lt`.
2. **Consecutive tail-sum equalities and geometric tails**:
   `eq_two_mul_succ_of_eq_tailSum` and `isBoundedRange_iff_eventually_geometric`.
3. **Presence of `2` in bounded interval-filling ranges and excluded sets**:
   `two_mem_cardinalRange_of_isBoundedRange`, `two_mem_of_mem_I1Class_of_isBoundedRange`, and
   the ten excluded subsets of `{1, ..., 6}` (`set_134_notMem_I1Class` through
   `set_13456_notMem_I1Class`).
4. **Unique strict inequality**: `cardinalRange_of_unique_lt_tailSum` and
   `cardinalRange_of_strictSet_eq_singleton`.
5. **Arbitrarily many strict inequalities with range `{1, 2, 3}`**: `example123Seq` and
   `exists_strictSet_range_Ico_cardinalRange_123`.
6. **Sharp exponential upper bound `2 ^ (k + 1)`**:
   `cardinalRange_le_two_pow_of_ncard_lt_tailSum`, `sharpTwoPowSeq`, and
   `exists_sharp_two_pow_bound`.
7. **Lower bound `≥ 4` from two strict inequalities**: `exists_ge_four_of_two_lt_tailSum` and
   `not_two_lt_tailSum_example123Seq`.

## Main declarations

- `Papers.arxiv_2508_13016.isFiniteUnionIntervals_iff_eventually_le_tailSum`
- `Papers.arxiv_2508_13016.isCantorSet_of_eventually_tailSum_lt`
- `Papers.arxiv_2508_13016.eq_two_mul_succ_of_eq_tailSum`
- `Papers.arxiv_2508_13016.isBoundedRange_iff_eventually_geometric`
- `Papers.arxiv_2508_13016.two_mem_cardinalRange_of_isBoundedRange`
- `Papers.arxiv_2508_13016.two_mem_of_mem_I1Class_of_isBoundedRange`
- `Papers.arxiv_2508_13016.cardinalRange_of_unique_lt_tailSum`
- `Papers.arxiv_2508_13016.exists_strictSet_range_Ico_cardinalRange_123`
- `Papers.arxiv_2508_13016.cardinalRange_le_two_pow_of_ncard_lt_tailSum`
- `Papers.arxiv_2508_13016.exists_sharp_two_pow_bound`
- `Papers.arxiv_2508_13016.exists_ge_four_of_two_lt_tailSum`

## Source correspondence

- `arXiv:2508.13016`, Section 4 (`ThmKakeya`, `dwasasiednie`, `geometrycznyogon`,
  `musibycdwojka`, `jedentrzyczteryprzedzial`, `jednaostra`, `zawszerazdwatrzy`, `majoranta`,
  sharpness example, and `dwieostre`).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2508_13016

/-! ### Private tail-sequence, prefix-splitting, and tsum utilities -/

private lemma subsum_eq_tsum_of_ne_zero {x : ℕ → ℝ} (hx : ∀ n, x n ≠ 0)
    (ε : {n : ℕ // x n ≠ 0} → Bool) :
    subsum x ε = ∑' m : ℕ, if ε ⟨m, hx m⟩ then x m else 0 := by
  let e : ℕ ≃ {n : ℕ // x n ≠ 0} :=
    ⟨fun m ↦ ⟨m, hx m⟩, fun i ↦ i.1, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [subsum_def, ← e.tsum_eq]; rfl

private lemma summable_if_bool {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n) (hxs : Summable x)
    (p : ℕ → Bool) : Summable (fun n ↦ if p n then x n else 0) :=
  hxs.of_nonneg_of_le (fun n ↦ by cases p n <;> simp [hx0 n])
    (fun n ↦ by cases p n <;> simp [hx0 n])

private lemma tailSeq_tailSeq (a b : ℕ) (x : ℕ → ℝ) :
    tailSeq a (tailSeq b x) = tailSeq (a + b) x := by
  ext n; simp only [tailSeq_apply]; congr 1; omega

private lemma tailSum_tailSeq (k : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    tailSum (tailSeq k x) n = tailSum x (n + k) := by
  rw [tailSum_def, tailSum_def]; refine tsum_congr fun m ↦ ?_
  simp only [tailSeq_apply]; congr 1; omega

private lemma tailSum_consSeq (y : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    tailSum (consSeq y x) (n + 1) = tailSum x n := by
  rw [tailSum_def, tailSum_def]; refine tsum_congr fun m ↦ ?_
  rw [show n + 1 + m + 1 = (n + m + 1) + 1 by omega, consSeq_succ]

private lemma tailSum_consSeq_zero (y : ℝ) (x : ℕ → ℝ) :
    tailSum (consSeq y x) 0 = ∑' m, x m := by
  rw [tailSum_def]; exact tsum_congr fun m ↦ by rw [zero_add, consSeq_succ]

private lemma eq_prependFin_tailSeq (x : ℕ → ℝ) (k : ℕ) :
    x = prependFin (fun i : Fin k ↦ x i.1) (tailSeq k x) := by
  ext n; by_cases hn : n < k
  · simp [prependFin_lt, hn]
  · rw [prependFin_ge _ _ (not_lt.mp hn), tailSeq_apply]; congr 1; omega

private lemma tsum_add_succ_eq_tailSum (x : ℕ → ℝ) (k : ℕ) :
    (∑' n, x (n + (k + 1))) = tailSum x k := by
  rw [tailSum_eq_tsum_tailSeq]; simp [tailSeq_apply]

private lemma cardinalFun_tailSeq_succ {x : ℕ → ℝ} (hx : IsPositiveAntitone x) (k : ℕ)
    (t : ℝ) :
    cardinalFun (tailSeq k x) t =
      cardinalFun (tailSeq (k + 1) x) t + cardinalFun (tailSeq (k + 1) x) (t - x k) := by
  rw [tailSeq_succ k x]; exact cardinalFun_consSeq (hx.ne_zero k) (summable_tailSeq hx.summable) t

private lemma cardinalFun_ge_tailSeq_sub {x : ℕ → ℝ} (hx : IsPositiveAntitone x)
    (s : Finset ℕ) (t : ℝ) (n : ℕ) :
    cardinalFun (tailSeq n x) (t - ∑ i ∈ s ∩ Finset.range n, x i) ≤ cardinalFun x t := by
  induction n with
  | zero => simp [tailSeq_zero]
  | succ n ih =>
    rw [Finset.range_add_one]
    by_cases hn : n ∈ s
    · rw [Finset.inter_insert_of_mem hn, Finset.sum_insert (by simp), add_comm (x n),
        sub_add_eq_sub_sub]
      exact (le_add_self.trans_eq (cardinalFun_tailSeq_succ hx n _).symm).trans ih
    · rw [Finset.inter_insert_of_notMem hn]
      exact (le_self_add.trans_eq (cardinalFun_tailSeq_succ hx n _).symm).trans ih

private lemma cardinalFun_tailSeq_le_self {x : ℕ → ℝ} (hx : IsPositiveAntitone x) (n : ℕ)
    (t : ℝ) : cardinalFun (tailSeq n x) t ≤ cardinalFun x t := by
  simpa using cardinalFun_ge_tailSeq_sub hx ∅ t n

private lemma cardinalFun_tailSeq_anti {x : ℕ → ℝ} (hx : IsPositiveAntitone x) {a b : ℕ}
    (hab : a ≤ b) (t : ℝ) :
    cardinalFun (tailSeq b x) t ≤ cardinalFun (tailSeq a x) t := by
  have heq : tailSeq b x = tailSeq (b - a) (tailSeq a x) := by
    rw [tailSeq_tailSeq]; congr 1; omega
  rw [heq]; exact cardinalFun_tailSeq_le_self (hx.tailSeq a) (b - a) t

private lemma cardinalRange_consSeq_tsum_aux {x : ℕ → ℝ} (hx0 : ∀ n, 0 ≤ x n)
    (hxs : Summable x) (hS : 0 < ∑' n, x n) :
    cardinalRange (consSeq (∑' n, x n) x) = cardinalRange x ∪ {2} := by
  let S := ∑' n, x n
  have hA : achievementSet (consSeq S x) = achievementSet x ∪ (S + ·) '' achievementSet x :=
    achievementSet_consSeq hS.ne' hxs
  have hcf : ∀ t, cardinalFun (consSeq S x) t = cardinalFun x t + cardinalFun x (t - S) :=
    cardinalFun_consSeq hS.ne' hxs
  ext c; simp only [mem_cardinalRange_iff, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩; rw [hcf t]
    rcases lt_trichotomy t S with hlt | rfl | hgt
    · have h0 : cardinalFun x (t - S) = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
        linarith [(achievementSet_subset_Icc hx0 hxs hm).1]
      rw [h0, add_zero]; left; rw [hA] at ht
      rcases ht with ht1 | ⟨u, hu, rfl⟩
      · exact ⟨t, ht1, rfl⟩
      · exfalso; linarith [(achievementSet_subset_Icc hx0 hxs hu).1]
    · right; rw [sub_self, cardinalFun_tsum_eq_one hx0 hxs, cardinalFun_zero_eq_one hx0 hxs]
      norm_num
    · have h0 : cardinalFun x t = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
        linarith [(achievementSet_subset_Icc hx0 hxs hm).2]
      rw [h0, zero_add]; left; rw [hA] at ht
      rcases ht with ht1 | ⟨u, hu, rfl⟩
      · exfalso; linarith [(achievementSet_subset_Icc hx0 hxs ht1).2]
      · exact ⟨u, hu, by simp [add_sub_cancel_left]⟩
  · rintro (⟨t, ht, rfl⟩ | rfl)
    · rcases eq_or_lt_of_le (achievementSet_subset_Icc hx0 hxs ht).2 with rfl | ht_lt
      · refine ⟨2 * S, hA ▸ Or.inr ⟨S, ht, by ring⟩, ?_⟩
        have h0 : cardinalFun x (2 * S) = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
          linarith [(achievementSet_subset_Icc hx0 hxs hm).2]
        rw [hcf, h0, zero_add, show 2 * S - S = S by ring]
      · refine ⟨t, hA ▸ Or.inl ht, ?_⟩
        have h0 : cardinalFun x (t - S) = 0 := cardinalFun_eq_zero_of_notMem fun hm ↦ by
          linarith [(achievementSet_subset_Icc hx0 hxs hm).1]
        rw [hcf, h0, add_zero]
    · refine ⟨S, hA ▸ Or.inl (tsum_mem_achievementSet x), ?_⟩
      rw [hcf, sub_self, cardinalFun_tsum_eq_one hx0 hxs, cardinalFun_zero_eq_one hx0 hxs]
      norm_num

/-! ### Kakeya's theorem (`ThmKakeya`) -/

/-- For a positive nonincreasing summable sequence `x`, `achievementSet x` is a finite union of
nontrivial closed intervals if and only if `x n ≤ tailSum x n` holds for all sufficiently large
indices `n`. -/
theorem isFiniteUnionIntervals_iff_eventually_le_tailSum {x : ℕ → ℝ}
    (hx : IsPositiveAntitone x) :
    IsFiniteUnionIntervals (achievementSet x) ↔ ∃ N : ℕ, ∀ n ≥ N, x n ≤ tailSum x n := by
  constructor
  · intro hI
    rw [isFiniteUnionIntervals_def] at hI
    obtain ⟨s, _, hs_lt, hA⟩ := hI
    have h0_mem : (0 : ℝ) ∈ ⋃ p ∈ s, Set.Icc p.1 p.2 := hA ▸ zero_mem_achievementSet x
    rw [Set.mem_iUnion₂] at h0_mem
    obtain ⟨p₀, hp₀, hp₀0⟩ := h0_mem
    have hp₀_sub : Set.Icc p₀.1 p₀.2 ⊆ achievementSet x := by
      rw [hA]
      exact Set.subset_biUnion_of_mem (u := fun q : ℝ × ℝ ↦ Set.Icc q.1 q.2) hp₀
    have hp₀_Icc := (hp₀_sub.trans (achievementSet_subset_Icc hx.nonneg hx.summable))
      ⟨le_rfl, (hs_lt p₀ hp₀).le⟩
    have hp₀1 : p₀.1 = 0 := le_antisymm hp₀0.1 hp₀_Icc.1
    have hp₀2_pos : 0 < p₀.2 := hp₀1 ▸ hs_lt p₀ hp₀
    have hIcc_sub : Set.Icc 0 p₀.2 ⊆ achievementSet x := hp₀1 ▸ hp₀_sub
    have htend := hx.summable.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend p₀.2 hp₀2_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra hnot
    have htail_lt : tailSum x n < x n := lt_of_not_ge hnot
    have hxn_lt : x n < p₀.2 := by
      have hd := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hx.nonneg n)] at hd
    let mid : ℝ := (tailSum x n + x n) / 2
    have hmid_mem : mid ∈ achievementSet x := hIcc_sub
      ⟨by dsimp [mid]; linarith [tailSum_nonneg hx.nonneg n], by dsimp [mid]; linarith⟩
    obtain ⟨ε, hε⟩ := mem_achievementSet_iff.mp hmid_mem
    have hfalse_le : ∀ i ≤ n, ε ⟨i, hx.ne_zero i⟩ = false := fun i hi ↦ by
      by_contra htrue
      have hxi_le : x i ≤ subsum x ε := by
        rw [subsum_def]
        simpa [Bool.eq_true_of_not_eq_false htrue] using
          (summable_subsum_terms hx.summable ε).le_tsum ⟨i, hx.ne_zero i⟩
            fun j _ ↦ by cases ε j <;> simp [hx.nonneg]
      dsimp [mid] at hε
      linarith [hx.antitone hi]
    have hle_tail : subsum x ε ≤ tailSum x n := by
      have hsumm := summable_if_bool hx.nonneg hx.summable fun m ↦ ε ⟨m, hx.ne_zero m⟩
      rw [subsum_eq_tsum_of_ne_zero hx.ne_zero ε, ← hsumm.sum_add_tsum_nat_add (n + 1),
        Finset.sum_eq_zero fun m hm ↦ by
          rw [hfalse_le m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]; simp,
        zero_add, ← tsum_add_succ_eq_tailSum x n]
      exact ((summable_nat_add_iff (n + 1)).mpr hsumm).tsum_le_tsum
        (fun m ↦ by cases ε ⟨m + (n + 1), hx.ne_zero _⟩ <;> simp [hx.nonneg])
        ((summable_nat_add_iff (n + 1)).mpr hx.summable)
    dsimp [mid] at hε
    linarith
  · rintro ⟨N, hN⟩
    let y := tailSeq N x
    have hyPA : IsPositiveAntitone y := hx.tailSeq N
    have hyIF : IsIntervalFilling y := by
      rw [isIntervalFilling_iff_le_tailSum]
      refine ⟨hyPA, fun n ↦ ?_⟩
      dsimp [y]
      rw [tailSum_tailSeq, tailSeq_apply]
      exact hN (n + N) (Nat.le_add_left N n)
    let S : ℝ := ∑' n, y n
    have hS_pos : 0 < S :=
      lt_of_lt_of_le (hyPA.pos 0) (hyPA.summable.le_tsum 0 fun k _ ↦ hyPA.nonneg k)
    let v : Fin N → ℝ := fun i ↦ x i.1
    have hv_ne : ∀ i : Fin N, v i ≠ 0 := fun i ↦ hx.ne_zero i.1
    let s : Finset (ℝ × ℝ) := (Finset.univ : Finset (Fin N → Bool)).image
      fun ε ↦ (∑ i : Fin N, if ε i then v i else 0, (∑ i : Fin N, if ε i then v i else 0) + S)
    rw [isFiniteUnionIntervals_def]
    refine ⟨s, Finset.image_nonempty.mpr Finset.univ_nonempty, ?_, ?_⟩
    · intro p hp
      obtain ⟨ε, _, rfl⟩ := Finset.mem_image.mp hp
      linarith
    · conv_lhs => rw [eq_prependFin_tailSeq x N]
      rw [achievementSet_prependFin hv_ne hyPA.summable, hyIF.achievementSet_eq]
      ext t
      simp only [s, S, Set.mem_iUnion, Set.mem_image, Finset.mem_image, Finset.mem_univ,
        true_and, Set.mem_Icc]
      constructor
      · rintro ⟨ε, u, ⟨hu0, huS⟩, rfl⟩
        exact ⟨(_, _), ⟨ε, rfl⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨_, ⟨ε, rfl⟩, ⟨ht1, ht2⟩⟩
        exact ⟨ε, t - ∑ i : Fin N, if ε i then v i else 0, ⟨by linarith, by linarith⟩, by ring⟩

/-- If `x` is a positive nonincreasing summable sequence and `tailSum x n < x n` holds for all
sufficiently large `n`, then `achievementSet x` is a Cantor set. -/
theorem isCantorSet_of_eventually_tailSum_lt {x : ℕ → ℝ} (hx : IsPositiveAntitone x)
    (h : ∃ N : ℕ, ∀ n ≥ N, tailSum x n < x n) :
    IsCantorSet (achievementSet x) := by
  classical
  obtain ⟨N, hN⟩ := h
  let y := tailSeq N x
  have hyPA : IsPositiveAntitone y := hx.tailSeq N
  have hy_gap : ∀ n, tailSum y n < y n := fun n ↦ by
    dsimp [y]
    rw [tailSum_tailSeq, tailSeq_apply]
    exact hN (n + N) (Nat.le_add_left N n)
  have hdisagree : ∀ ε₁ ε₂ : {n : ℕ // y n ≠ 0} → Bool,
      subsum y ε₁ = subsum y ε₂ → ∀ k : ℕ,
      (∀ i < k, ε₁ ⟨i, hyPA.ne_zero i⟩ = ε₂ ⟨i, hyPA.ne_zero i⟩) →
      ¬ (ε₁ ⟨k, hyPA.ne_zero k⟩ = true ∧ ε₂ ⟨k, hyPA.ne_zero k⟩ = false) := by
    rintro ε₁ ε₂ hsum k hprev ⟨h1, h2⟩
    have hf1 := summable_if_bool hyPA.nonneg hyPA.summable fun n ↦ ε₁ ⟨n, hyPA.ne_zero n⟩
    have hf2 := summable_if_bool hyPA.nonneg hyPA.summable fun n ↦ ε₂ ⟨n, hyPA.ne_zero n⟩
    rw [subsum_eq_tsum_of_ne_zero hyPA.ne_zero ε₁, subsum_eq_tsum_of_ne_zero hyPA.ne_zero ε₂,
      ← hf1.sum_add_tsum_nat_add (k + 1), ← hf2.sum_add_tsum_nat_add (k + 1)] at hsum
    have hp1 : ∑ i ∈ Finset.range (k + 1), (if ε₁ ⟨i, hyPA.ne_zero i⟩ then y i else 0) =
        (∑ i ∈ Finset.range k, (if ε₂ ⟨i, hyPA.ne_zero i⟩ then y i else 0)) + y k := by
      rw [Finset.sum_range_succ, h1]
      simp only [↓reduceIte]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hprev i (Finset.mem_range.mp hi)]
    have hp2 : ∑ i ∈ Finset.range (k + 1), (if ε₂ ⟨i, hyPA.ne_zero i⟩ then y i else 0) =
        ∑ i ∈ Finset.range k, (if ε₂ ⟨i, hyPA.ne_zero i⟩ then y i else 0) := by
      rw [Finset.sum_range_succ, h2]
      simp
    have htail1 : 0 ≤ ∑' m, if ε₁ ⟨m + (k + 1), hyPA.ne_zero _⟩ then y (m + (k + 1)) else 0 :=
      tsum_nonneg fun m ↦ by cases ε₁ _ <;> simp [hyPA.nonneg]
    have htail2 : (∑' m, if ε₂ ⟨m + (k + 1), hyPA.ne_zero _⟩ then y (m + (k + 1)) else 0) ≤
        tailSum y k := by
      rw [← tsum_add_succ_eq_tailSum y k]
      exact ((summable_nat_add_iff (k + 1)).mpr hf2).tsum_le_tsum
        (fun m ↦ by cases ε₂ _ <;> simp [hyPA.nonneg])
        ((summable_nat_add_iff (k + 1)).mpr hyPA.summable)
    linarith [hy_gap k]
  have hinj : Function.Injective (subsum y) := by
    intro ε₁ ε₂ hsum
    by_contra hne
    have hex : ∃ n : ℕ, ε₁ ⟨n, hyPA.ne_zero n⟩ ≠ ε₂ ⟨n, hyPA.ne_zero n⟩ := by
      by_contra hall
      push Not at hall
      exact hne (funext fun ⟨n, _⟩ ↦ hall n)
    let k := Nat.find hex
    have hk_prev : ∀ i < k, ε₁ ⟨i, hyPA.ne_zero i⟩ = ε₂ ⟨i, hyPA.ne_zero i⟩ :=
      fun i hi ↦ not_not.mp (Nat.find_min hex hi)
    have hk_ne : ε₁ ⟨k, hyPA.ne_zero k⟩ ≠ ε₂ ⟨k, hyPA.ne_zero k⟩ := Nat.find_spec hex
    cases h1 : ε₁ ⟨k, hyPA.ne_zero k⟩ <;> cases h2 : ε₂ ⟨k, hyPA.ne_zero k⟩
    · exact hk_ne (h1.trans h2.symm)
    · exact hdisagree ε₂ ε₁ hsum.symm k (fun i hi ↦ (hk_prev i hi).symm) ⟨h2, h1⟩
    · exact hdisagree ε₁ ε₂ hsum k hk_prev ⟨h1, h2⟩
    · exact hk_ne (h1.trans h2.symm)
  have hy_rng : cardinalRange y = {1} := by
    ext c
    simp only [mem_cardinalRange_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨ε, rfl⟩ := mem_achievementSet_iff.mp ht
      rw [cardinalFun_def, Cardinal.eq_one_iff_unique]
      exact ⟨⟨fun ⟨η₁, h₁⟩ ⟨η₂, h₂⟩ ↦ Subtype.ext (hinj (h₁.trans h₂.symm))⟩, ⟨⟨ε, rfl⟩⟩⟩
    · rintro rfl
      exact ⟨0, zero_mem_achievementSet y, cardinalFun_zero_eq_one hyPA.nonneg hyPA.summable⟩
  have hy_inf : (achievementSet y).Infinite := by
    let g : ℕ → {n : ℕ // y n ≠ 0} → Bool := fun m i ↦ decide (i.1 = m)
    have hg_inj : Function.Injective g := fun m₁ m₂ hm ↦ by
      have := congrFun hm ⟨m₁, hyPA.ne_zero m₁⟩
      simpa [g] using this
    rw [achievementSet_def]
    exact Set.infinite_of_injective_forall_mem (hinj.comp hg_inj) fun m ↦ ⟨g m, rfl⟩
  have hy_cantor : IsCantorSet (achievementSet y) :=
    isCantorSet_of_cardinalRange_eq_singleton hyPA.summable hy_inf hy_rng
  let v : Fin N → ℝ := fun i ↦ x i.1
  have hv_ne : ∀ i : Fin N, v i ≠ 0 := fun i ↦ hx.ne_zero i.1
  let F : Finset ℝ := (Finset.univ : Finset (Fin N → Bool)).image
    fun ε ↦ ∑ i : Fin N, if ε i then v i else 0
  have hA_eq : achievementSet x = ⋃ σ ∈ F, (σ + ·) '' achievementSet y := by
    conv_lhs => rw [eq_prependFin_tailSeq x N]
    rw [achievementSet_prependFin hv_ne hyPA.summable]
    ext t
    simp only [F, Set.mem_iUnion, Set.mem_image, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ε, u, hu, rfl⟩
      exact ⟨_, ⟨ε, rfl⟩, u, hu, rfl⟩
    · rintro ⟨_, ⟨ε, rfl⟩, u, hu, rfl⟩
      exact ⟨ε, u, hu, rfl⟩
  rw [hA_eq]
  exact isCantorSet_iUnion_translate hy_cantor F (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-! ### Consecutive tail-sum equalities and geometric tails -/

/-- If `x n = tailSum x n` and `x (n + 1) = tailSum x (n + 1)` for a summable sequence `x`, then
`x n = 2 * x (n + 1)`. -/
theorem eq_two_mul_succ_of_eq_tailSum {x : ℕ → ℝ} (hx : Summable x) {n : ℕ}
    (h1 : x n = tailSum x n) (h2 : x (n + 1) = tailSum x (n + 1)) :
    x n = 2 * x (n + 1) := by
  have h := tailSum_eq_x_add_tailSum hx n; linarith

private lemma tsum_tailSeq_antitone {x : ℕ → ℝ} (hx : IsPositiveAntitone x) :
    Antitone (fun n ↦ ∑' j, tailSeq n x j) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have h := tsum_eq_x_add_tailSum (hx.tailSeq n).summable
  have htail : tailSum (tailSeq n x) 0 = ∑' j, tailSeq (n + 1) x j := by
    rw [tailSum_tailSeq, zero_add, tailSum_eq_tsum_tailSeq]
  rw [tailSeq_apply, zero_add, htail] at h; linarith [hx.pos n]

private lemma exists_ge_nat_cardinalFun_of_infinite_lt_tailSum {x : ℕ → ℝ}
    (hx : IsIntervalFilling x) (hinf : {n : ℕ | x n < tailSum x n}.Infinite) :
    ∀ d N : ℕ, ∃ t ∈ Set.Ioo 0 (∑' j, tailSeq N x j),
      ((d + 1 : ℕ) : Cardinal) ≤ cardinalFun (tailSeq N x) t := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  let T : ℕ → ℝ := fun n ↦ ∑' j, tailSeq n x j
  have hT_pos : ∀ n, 0 < T n := fun n ↦
    lt_of_lt_of_le ((hxPA.tailSeq n).pos 0)
      ((hxPA.tailSeq n).summable.le_tsum 0 fun k _ ↦ (hxPA.tailSeq n).nonneg k)
  have hT_succ : ∀ n, T (n + 1) = tailSum x n := fun n ↦ (tailSum_eq_tsum_tailSeq x n).symm
  have hT_step : ∀ n, T n = x n + T (n + 1) := fun n ↦ by
    have h := tsum_eq_x_add_tailSum (hxPA.tailSeq n).summable
    rw [tailSeq_apply, zero_add, tailSum_tailSeq, zero_add] at h
    exact h.trans (by rw [hT_succ])
  intro d; induction d with
  | zero =>
    intro N; have hpos := hT_pos N
    refine ⟨T N / 2, ⟨by linarith, by linarith⟩, ?_⟩
    simpa using one_le_cardinalFun_of_mem (by
      rw [(hx.tailSeq N).achievementSet_eq]; exact ⟨by linarith, by linarith⟩)
  | succ d ih =>
    intro N
    obtain ⟨k, ⟨hk_lt, hk_notMem⟩⟩ := (hinf.sdiff (Finset.range N).finite_toSet).nonempty
    have hNk : N ≤ k :=
      not_lt.mp fun hlt ↦ hk_notMem (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
    change x k < tailSum x k at hk_lt; rw [← hT_succ k] at hk_lt
    have htend := tailSum_tendsto_zero hxPA.summable; rw [Metric.tendsto_atTop] at htend
    obtain ⟨M₀, hM₀⟩ := htend (T (k + 1) - x k) (by linarith)
    let m : ℕ := max (k + 1) M₀
    have hm_dist := hM₀ m (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailSum_nonneg hxPA.nonneg m)] at hm_dist
    let M : ℕ := m + 1
    have hk1M : k + 1 ≤ M := le_trans (le_max_left _ _) (Nat.le_succ m)
    have hTM_lt : T M < T (k + 1) - x k := by rwa [hT_succ m]
    obtain ⟨u, ⟨hu0, huM⟩, hu_card⟩ := ih M
    let z : ℝ := x k + T M - u
    have hz_mem : z ∈ achievementSet (tailSeq (k + 1) x) := by
      rw [(hx.tailSeq (k + 1)).achievementSet_eq]
      exact ⟨by dsimp [z]; linarith [hxPA.pos k], by dsimp [z]; linarith⟩
    let L : ℕ := M - (k + 1)
    let v : Fin L → ℝ := fun i ↦ tailSeq (k + 1) x i.1
    have hv_ne : ∀ i : Fin L, v i ≠ 0 := fun i ↦ (hxPA.tailSeq (k + 1)).ne_zero i.1
    have hdecomp : tailSeq (k + 1) x = prependFin v (tailSeq M x) := by
      have h1 := eq_prependFin_tailSeq (tailSeq (k + 1) x) L
      rw [tailSeq_tailSeq, show L + (k + 1) = M by omega] at h1; exact h1
    rw [hdecomp, achievementSet_prependFin hv_ne (hxPA.tailSeq M).summable, Set.mem_iUnion]
      at hz_mem
    obtain ⟨η, v₀, hv₀_mem, hzv⟩ := hz_mem
    rw [(hx.tailSeq M).achievementSet_eq] at hv₀_mem
    let sη : ℝ := ∑ i : Fin L, if η i then v i else 0
    change sη + v₀ = z at hzv
    let t : ℝ := sη + u
    have ht_eq : t = x k + T M - v₀ := by dsimp [t, z] at hzv ⊢; linarith
    have ht_ge_xk : x k ≤ t := by linarith [hv₀_mem.2]
    have ht_lt_Tk1 : t < T (k + 1) := by linarith [hv₀_mem.1]
    have ht_Ioo_N : t ∈ Set.Ioo 0 (T N) := by
      have hTk : T (k + 1) < T k := by linarith [hT_step k, hxPA.pos k]
      have hTN : T k ≤ T N := tsum_tailSeq_antitone hxPA hNk
      exact ⟨lt_of_lt_of_le (hxPA.pos k) ht_ge_xk, ht_lt_Tk1.trans (lt_of_lt_of_le hTk hTN)⟩
    have hcard_t : ((d + 1 : ℕ) : Cardinal) ≤ cardinalFun (tailSeq (k + 1) x) t := by
      rw [hdecomp, cardinalFun_prependFin hv_ne (hxPA.tailSeq M).summable t]
      have hsingle := Finset.single_le_sum
        (f := fun ε : Fin L → Bool ↦ cardinalFun (tailSeq M x)
          (t - ∑ i : Fin L, if ε i then v i else 0))
        (fun _ _ ↦ zero_le) (Finset.mem_univ η)
      have harg : t - sη = u := by dsimp [t]; ring
      exact hu_card.trans (by simpa [sη, harg] using hsingle)
    have hcard_sub : (1 : Cardinal) ≤ cardinalFun (tailSeq (k + 1) x) (t - x k) :=
      one_le_cardinalFun_of_mem (by
        rw [(hx.tailSeq (k + 1)).achievementSet_eq]
        exact ⟨by linarith, by linarith [hxPA.pos k]⟩)
    refine ⟨t, ht_Ioo_N, ?_⟩
    have htk := cardinalFun_tailSeq_succ hxPA k t
    have hadd : ((d + 2 : ℕ) : Cardinal) ≤ cardinalFun (tailSeq k x) t := by
      rw [htk, show ((d + 2 : ℕ) : Cardinal) = ((d + 1 : ℕ) : Cardinal) + 1 by push_cast; ring]
      exact add_le_add hcard_t hcard_sub
    exact hadd.trans (cardinalFun_tailSeq_anti hxPA hNk t)

private lemma cardinalFun_le_of_eventually_geometric {x : ℕ → ℝ} (hx : IsPositiveAntitone x)
    {k : ℕ} {c : ℝ} (hc : c ≠ 0) (hgeom : ∀ n ≥ k, x n = c / (2 : ℝ) ^ (n + 1)) (t : ℝ) :
    cardinalFun x t ≤ ((2 ^ (k + 1) : ℕ) : Cardinal) := by
  let s : ℝ := c / (2 : ℝ) ^ k
  have hs_ne : s ≠ 0 := div_ne_zero hc (by positivity)
  have htail_eq : tailSeq k x = fun j ↦ s * dyadicSeq j := by
    ext j
    rw [tailSeq_apply, hgeom (j + k) (Nat.le_add_left k j), dyadicSeq_apply]
    dsimp [s]
    rw [show j + k + 1 = k + (j + 1) by omega, pow_add]
    ring
  have htail_le : ∀ u : ℝ, cardinalFun (tailSeq k x) u ≤ 2 := fun u ↦ by
    rw [htail_eq, show u = s * (u / s) by rw [mul_div_cancel₀ _ hs_ne],
      cardinalFun_smul hs_ne (u / s)]
    rcases cardinalFun_dyadicSeq_mem_zero_one_two (u / s) with h0 | h1 | h2 <;>
      [rw [h0]; rw [h1]; rw [h2]] <;> norm_num
  let v : Fin k → ℝ := fun i ↦ x i.1
  have hv_ne : ∀ i : Fin k, v i ≠ 0 := fun i ↦ hx.ne_zero i.1
  conv_lhs => rw [eq_prependFin_tailSeq x k]
  rw [cardinalFun_prependFin hv_ne (summable_tailSeq hx.summable) t]
  calc
    (∑ ε : Fin k → Bool, cardinalFun (tailSeq k x) (t - ∑ i : Fin k, if ε i then v i else 0))
      ≤ ∑ _ : Fin k → Bool, (2 : Cardinal) := Finset.sum_le_sum fun _ _ ↦ htail_le _
    _ = ((2 ^ (k + 1) : ℕ) : Cardinal) := by
      simp [pow_succ, mul_comm]

/-- For an interval-filling sequence `x`, `cardinalRange x` is bounded if and only if `x` is
eventually geometric with ratio `1 / 2`, i.e., `x n = c / 2 ^ (n + 1)` for all `n ≥ k` for some
`k : ℕ` and `c ≠ 0`. -/
theorem isBoundedRange_iff_eventually_geometric {x : ℕ → ℝ} (hx : IsIntervalFilling x) :
    IsBoundedRange (cardinalRange x) ↔
      ∃ (k : ℕ) (c : ℝ), c ≠ 0 ∧ ∀ n ≥ k, x n = c / (2 : ℝ) ^ (n + 1) := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  constructor
  · intro hb
    rw [isBoundedRange_iff] at hb
    obtain ⟨B, hB⟩ := hb
    have hfin : {n : ℕ | x n < tailSum x n}.Finite := by
      by_contra hinf
      rw [Set.not_finite] at hinf
      obtain ⟨t, ht_Ioo, ht_ge⟩ := exists_ge_nat_cardinalFun_of_infinite_lt_tailSum hx hinf B 0
      rw [tailSeq_zero] at ht_Ioo ht_ge
      have ht_mem : t ∈ achievementSet x := by
        rw [hx.achievementSet_eq]
        exact ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩
      have hle_B := hB _ (mem_cardinalRange_iff.mpr ⟨t, ht_mem, rfl⟩)
      have hnat : B + 1 ≤ B := by exact_mod_cast ht_ge.trans hle_B
      omega
    let k : ℕ := hfin.toFinset.sup id + 1
    have heq_tail : ∀ n ≥ k, x n = tailSum x n := fun n hn ↦ by
      refine le_antisymm ((isIntervalFilling_iff_le_tailSum.mp hx).2 n) ?_
      by_contra hnot
      have hn_mem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr (lt_of_not_ge hnot)
      have hn_le : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hn_mem
      omega
    have hstep : ∀ n ≥ k, x (n + 1) = x n / 2 := fun n hn ↦ by
      have h2 := eq_two_mul_succ_of_eq_tailSum hxPA.summable (heq_tail n hn)
        (heq_tail (n + 1) (Nat.le_succ_of_le hn))
      linarith
    let c : ℝ := x k * (2 : ℝ) ^ (k + 1)
    have hc_ne : c ≠ 0 := mul_ne_zero (hxPA.ne_zero k) (by positivity)
    refine ⟨k, c, hc_ne, fun n hn ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction j with
    | zero =>
      dsimp [c]
      rw [mul_div_cancel_right₀ _ (by positivity)]
    | succ j ih =>
      rw [show k + (j + 1) = (k + j) + 1 by omega, hstep (k + j) (Nat.le_add_right k j),
        ih (Nat.le_add_right k j), pow_succ]
      ring
  · rintro ⟨k, c, hc, hgeom⟩
    rw [isBoundedRange_iff]
    refine ⟨2 ^ (k + 1), fun m hm ↦ ?_⟩
    obtain ⟨t, _, rfl⟩ := mem_cardinalRange_iff.mp hm
    exact cardinalFun_le_of_eventually_geometric hxPA hc hgeom t

/-! ### Presence of `2` in bounded interval-filling ranges (`musibycdwojka`) -/

private lemma cardinalFun_eq_tailSeq_of_lt_prefix {x : ℕ → ℝ} (hx : IsPositiveAntitone x)
    (k : ℕ) {t : ℝ} (ht : ∀ i < k, t < x i) :
    cardinalFun x t = cardinalFun (tailSeq k x) t := by
  let v : Fin k → ℝ := fun i ↦ x i.1
  have hv_ne : ∀ i : Fin k, v i ≠ 0 := fun i ↦ hx.ne_zero i.1
  conv_lhs => rw [eq_prependFin_tailSeq x k]
  rw [cardinalFun_prependFin hv_ne (summable_tailSeq hx.summable) t]
  rw [Finset.sum_eq_single (fun _ : Fin k ↦ false)]
  · simp
  · intro ε _ hε
    have hex : ∃ i : Fin k, ε i = true := by
      by_contra hall
      push Not at hall
      exact hε (funext fun i ↦ Bool.eq_false_iff.mpr (hall i))
    obtain ⟨i₀, hi₀⟩ := hex
    have hsum_ge : x i₀.1 ≤ ∑ i : Fin k, if ε i then v i else 0 := by
      have hle := Finset.single_le_sum (f := fun i : Fin k ↦ if ε i then v i else 0)
        (fun i _ ↦ by cases ε i <;> simp [v, hx.nonneg]) (Finset.mem_univ i₀)
      simpa [hi₀, v] using hle
    exact cardinalFun_eq_zero_of_notMem fun hmem ↦ by
      have h0 := (achievementSet_subset_Icc (hx.tailSeq k).nonneg (hx.tailSeq k).summable hmem).1
      linarith [ht i₀.1 i₀.2]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- If `x` is interval-filling and `cardinalRange x` is bounded, then `2 ∈ cardinalRange x`. -/
theorem two_mem_cardinalRange_of_isBoundedRange {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    (hb : IsBoundedRange (cardinalRange x)) :
    (2 : Cardinal) ∈ cardinalRange x := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  obtain ⟨k, c, _, hgeom⟩ := (isBoundedRange_iff_eventually_geometric hx).mp hb
  have hc_pos : 0 < c := by
    have hxk := hgeom k le_rfl
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    exact (div_pos_iff_of_pos_right hpow).mp (hxk ▸ hxPA.pos k)
  let s : ℝ := c / (2 : ℝ) ^ k
  have hs_ne : s ≠ 0 := (div_pos hc_pos (by positivity)).ne'
  have htail_eq : tailSeq k x = fun j ↦ s * dyadicSeq j := by
    ext j
    rw [tailSeq_apply, hgeom (j + k) (Nat.le_add_left k j), dyadicSeq_apply]
    dsimp [s]
    rw [show j + k + 1 = k + (j + 1) by omega, pow_add]
    ring
  let t : ℝ := x k / 2
  have ht_lt : ∀ i < k, t < x i := fun i hi ↦ by
    dsimp [t]
    linarith [hxPA.pos k, hxPA.antitone hi.le]
  have ht_mem : t ∈ achievementSet x := by
    rw [hx.achievementSet_eq]
    exact ⟨by dsimp [t]; linarith [hxPA.pos k],
      by dsimp [t]; linarith [hxPA.pos k, hxPA.summable.le_tsum k fun j _ ↦ hxPA.nonneg j]⟩
  refine mem_cardinalRange_iff.mpr ⟨t, ht_mem, ?_⟩
  rw [cardinalFun_eq_tailSeq_of_lt_prefix hxPA k ht_lt, htail_eq]
  have ht_scale : t = s * (1 / 4 : ℝ) := by
    dsimp [t, s]
    rw [hgeom k le_rfl, pow_succ]
    ring
  rw [ht_scale, cardinalFun_smul hs_ne (1 / 4)]
  exact cardinalFun_dyadicSeq_of_dyadic (by constructor <;> norm_num)
    (by convert isDyadicReal_inv_two_pow 2 using 1; norm_num)

/-- Every bounded set in `I1Class` contains `2`. -/
theorem two_mem_of_mem_I1Class_of_isBoundedRange {M : Set Cardinal} (hM : M ∈ I1Class)
    (hb : IsBoundedRange M) : (2 : Cardinal) ∈ M := by
  obtain ⟨x, hx_pos, hx_anti, hx_sum, hx_I, rfl⟩ := exists_antitone_pos_of_mem_I1Class hM
  exact two_mem_cardinalRange_of_isBoundedRange
    (isIntervalFilling_iff.mpr ⟨isPositiveAntitone_iff.mpr ⟨hx_pos, hx_anti, hx_sum⟩, hx_I⟩) hb

/-! ### Corollary `jedentrzyczteryprzedzial`: ten excluded subsets of `{1, ..., 6}` -/

private lemma two_notMem_finset_notMem_I1Class {s : Finset ℕ} (h2 : 2 ∉ s)
    {M : Set Cardinal} (hM : M = (s : Set ℕ).image Nat.cast) : M ∉ I1Class := by
  subst hM
  intro hI
  have hb : IsBoundedRange ((s : Set ℕ).image Nat.cast) := by
    rw [isBoundedRange_iff]
    refine ⟨s.sup id, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact_mod_cast Finset.le_sup (f := id) hn
  obtain ⟨n, hn, hn2⟩ := two_mem_of_mem_I1Class_of_isBoundedRange hI hb
  have : n = 2 := by exact_mod_cast hn2
  exact h2 (this ▸ hn)

/-- `{1, 3, 4}` does not belong to `I1Class`. -/
theorem set_134_notMem_I1Class : ({1, 3, 4} : Set Cardinal) ∉ I1Class :=
  two_notMem_finset_notMem_I1Class (s := {1, 3, 4}) (by decide) (by ext c; simp)

/-- `{1, 4, 5}` does not belong to `I1Class`. -/
theorem set_145_notMem_I1Class : ({1, 4, 5} : Set Cardinal) ∉ I1Class :=
  two_notMem_finset_notMem_I1Class (s := {1, 4, 5}) (by decide) (by ext c; simp)

/-- `{1, 3, 4, 5}` does not belong to `I1Class`. -/
theorem set_1345_notMem_I1Class : ({1, 3, 4, 5} : Set Cardinal) ∉ I1Class :=
  two_notMem_finset_notMem_I1Class (s := {1, 3, 4, 5}) (by decide) (by ext c; simp)

/-- `{1, 3, 6}` does not belong to `I1Class`. -/
theorem set_136_notMem_I1Class : ({1, 3, 6} : Set Cardinal) ∉ I1Class :=
  two_notMem_finset_notMem_I1Class (s := {1, 3, 6}) (by decide) (by ext c; simp)

/-- `{1, 4, 6}` does not belong to `I1Class`. -/
theorem set_146_notMem_I1Class : ({1, 4, 6} : Set Cardinal) ∉ I1Class :=
  two_notMem_finset_notMem_I1Class (s := {1, 4, 6}) (by decide) (by ext c; simp)

/-- `{1, 5, 6}` does not belong to `I1Class`. -/
theorem set_156_notMem_I1Class : ({1, 5, 6} : Set Cardinal) ∉ I1Class :=
  two_notMem_finset_notMem_I1Class (s := {1, 5, 6}) (by decide) (by ext c; simp)

/-- `{1, 3, 4, 6}` does not belong to `I1Class`. -/
theorem set_1346_notMem_I1Class : ({1, 3, 4, 6} : Set Cardinal) ∉ I1Class :=
  two_notMem_finset_notMem_I1Class (s := {1, 3, 4, 6}) (by decide) (by ext c; simp)

/-- `{1, 3, 5, 6}` does not belong to `I1Class`. -/
theorem set_1356_notMem_I1Class : ({1, 3, 5, 6} : Set Cardinal) ∉ I1Class :=
  two_notMem_finset_notMem_I1Class (s := {1, 3, 5, 6}) (by decide) (by ext c; simp)

/-- `{1, 4, 5, 6}` does not belong to `I1Class`. -/
theorem set_1456_notMem_I1Class : ({1, 4, 5, 6} : Set Cardinal) ∉ I1Class :=
  two_notMem_finset_notMem_I1Class (s := {1, 4, 5, 6}) (by decide) (by ext c; simp)

/-- `{1, 3, 4, 5, 6}` does not belong to `I1Class`. -/
theorem set_13456_notMem_I1Class : ({1, 3, 4, 5, 6} : Set Cardinal) ∉ I1Class :=
  two_notMem_finset_notMem_I1Class (s := {1, 3, 4, 5, 6}) (by decide) (by ext c; simp)

/-! ### Theorem `jednaostra`: unique strict inequality `x k < tailSum x k` -/

private lemma cardinalRange_eq_tailSeq_of_eq_tailSum_prefix {x : ℕ → ℝ}
    (hx : IsPositiveAntitone x) {m : ℕ} (hpref : ∀ j < m, x j = tailSum x j)
    (h2 : (2 : Cardinal) ∈ cardinalRange (tailSeq m x)) :
    cardinalRange x = cardinalRange (tailSeq m x) := by
  suffices h : ∀ r ≤ m, cardinalRange (tailSeq (m - r) x) = cardinalRange (tailSeq m x) by
    simpa [tailSeq_zero] using h m le_rfl
  intro r hr
  induction r with
  | zero => simp
  | succ r ih =>
    have hm_sub : m - r = (m - (r + 1)) + 1 := by omega
    let j := m - (r + 1)
    have hj_lt : j < m := by omega
    have hstep := tailSeq_succ j x
    have hS : x j = ∑' n, tailSeq (j + 1) x n :=
      (hpref j hj_lt).trans (tailSum_eq_tsum_tailSeq x j)
    have hS_pos : 0 < ∑' n, tailSeq (j + 1) x n := hS ▸ hx.pos j
    have hrng_prev : cardinalRange (tailSeq (j + 1) x) = cardinalRange (tailSeq m x) := by
      simpa [j, hm_sub] using ih (Nat.le_of_succ_le hr)
    change cardinalRange (tailSeq j x) = cardinalRange (tailSeq m x)
    rw [hstep, hS, cardinalRange_consSeq_tsum_aux (hx.tailSeq (j + 1)).nonneg
      (hx.tailSeq (j + 1)).summable hS_pos, hrng_prev]
    exact Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr h2)

/-- If `x` is an interval-filling sequence with `x k < tailSum x k` and `x n = tailSum x n` for
all `n ≠ k`, then `cardinalRange x` is either `{1, 2, 3}` or `{1, 2, 3, 4}` (specifically,
`{1, 2, 3, 4}` when `x k / (2 * x (k + 1))` is dyadic and `{1, 2, 3}` otherwise). -/
theorem cardinalRange_of_unique_lt_tailSum {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    {k : ℕ} (hk : x k < tailSum x k) (huniq : ∀ n, n ≠ k → x n = tailSum x n) :
    cardinalRange x = {1, 2, 3} ∨ cardinalRange x = {1, 2, 3, 4} := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  let s : ℝ := 2 * x (k + 1)
  have hs_pos : 0 < s := by dsimp [s]; linarith [hxPA.pos (k + 1)]
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hstep : ∀ j : ℕ, x (k + 1 + j + 1) = x (k + 1 + j) / 2 := fun j ↦ by
    have h := eq_two_mul_succ_of_eq_tailSum hxPA.summable
      (huniq (k + 1 + j) (by omega)) (huniq (k + 1 + j + 1) (by omega))
    linarith
  have htail_geom : ∀ j : ℕ, x (j + (k + 1)) = s * dyadicSeq j := by
    intro j
    rw [add_comm j (k + 1)]
    induction j with
    | zero =>
      dsimp [s]
      rw [dyadicSeq_apply, zero_add, pow_one]
      ring
    | succ j ih =>
      rw [← add_assoc, hstep j, ih, dyadicSeq_apply, dyadicSeq_apply, pow_succ]
      ring
  let yk : ℝ := x k / s
  have hyk_pos : 0 < yk := div_pos (hxPA.pos k) hs_pos
  have htail_k : tailSum x k = s := by
    rw [tailSum_eq_x_add_tailSum hxPA.summable k, ← huniq (k + 1) (by omega)]
    dsimp [s]
    ring
  have hyk_lt : yk < 1 := (div_lt_one hs_pos).mpr (htail_k ▸ hk)
  have htail_seq_eq : tailSeq k x = fun n ↦ s * consSeq yk dyadicSeq n := by
    ext n
    cases n with
    | zero =>
      simp only [tailSeq_apply, zero_add, consSeq_zero]
      dsimp [yk]
      exact (mul_div_cancel₀ (x k) hs_ne).symm
    | succ j =>
      simp only [tailSeq_apply, consSeq_succ]
      rw [show j + 1 + k = j + (k + 1) by omega]
      exact htail_geom j
  have htail_rng : cardinalRange (tailSeq k x) = cardinalRange (consSeq yk dyadicSeq) := by
    rw [htail_seq_eq]
    exact cardinalRange_smul hs_ne
  by_cases hyd : isDyadicReal yk
  · have hrng_yk := cardinalRange_consSeq_dyadicSeq_of_dyadic hyk_pos hyk_lt hyd
    have h2_mem : (2 : Cardinal) ∈ cardinalRange (tailSeq k x) := by
      rw [htail_rng, hrng_yk]
      simp
    right
    rw [cardinalRange_eq_tailSeq_of_eq_tailSum_prefix hxPA (fun j hj ↦ huniq j hj.ne) h2_mem,
      htail_rng, hrng_yk]
  · have hrng_yk := cardinalRange_consSeq_dyadicSeq_of_not_dyadic hyk_pos hyk_lt hyd
    have h2_mem : (2 : Cardinal) ∈ cardinalRange (tailSeq k x) := by
      rw [htail_rng, hrng_yk]
      simp
    left
    rw [cardinalRange_eq_tailSeq_of_eq_tailSum_prefix hxPA (fun j hj ↦ huniq j hj.ne) h2_mem,
      htail_rng, hrng_yk]

/-- Equivalent singleton-set formulation of `cardinalRange_of_unique_lt_tailSum`: if `x` is
interval-filling and `{n | x n < tailSum x n} = {k}`, then `cardinalRange x` is `{1, 2, 3}` or
`{1, 2, 3, 4}`. -/
theorem cardinalRange_of_strictSet_eq_singleton {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    {k : ℕ} (hset : {n : ℕ | x n < tailSum x n} = {k}) :
    cardinalRange x = {1, 2, 3} ∨ cardinalRange x = {1, 2, 3, 4} := by
  have hk : x k < tailSum x k := by
    have : k ∈ ({k} : Set ℕ) := Set.mem_singleton k
    rwa [← hset] at this
  refine cardinalRange_of_unique_lt_tailSum hx hk fun n hnk ↦ ?_
  refine le_antisymm ((isIntervalFilling_iff_le_tailSum.mp hx).2 n) ?_
  by_contra hnot
  have hn_mem : n ∈ {m : ℕ | x m < tailSum x m} := lt_of_not_ge hnot
  rw [hset, Set.mem_singleton_iff] at hn_mem
  exact hnk hn_mem

/-! ### Example `zawszerazdwatrzy`: `K` strict inequalities with range `{1, 2, 3}` -/

/-- Explicit sequence realizing `{n | x n < tailSum x n} = Set.Iio K` with
`cardinalRange = {1, 2, 3}` for `1 ≤ K`, inserting the non-dyadic term `(5 / 3) / 2 ^ K` at index
`K - 1` into `dyadicSeq`. -/
noncomputable def example123Seq (K : ℕ) (n : ℕ) : ℝ :=
  if n < K - 1 then 1 / (2 : ℝ) ^ (n + 1)
  else if n = K - 1 then (5 / 3 : ℝ) / (2 : ℝ) ^ K
  else 1 / (2 : ℝ) ^ n

/-- Unapplied definitional unfolding of `example123Seq`. -/
theorem example123Seq_def (K : ℕ) :
    example123Seq K = fun n ↦
      if n < K - 1 then 1 / (2 : ℝ) ^ (n + 1)
      else if n = K - 1 then (5 / 3 : ℝ) / (2 : ℝ) ^ K
      else 1 / (2 : ℝ) ^ n := by rfl

@[simp]
theorem example123Seq_apply_lt {K n : ℕ} (hn : n < K - 1) :
    example123Seq K n = 1 / (2 : ℝ) ^ (n + 1) := by simp [example123Seq, hn]

@[simp]
theorem example123Seq_apply_eq (K : ℕ) :
    example123Seq K (K - 1) = (5 / 3 : ℝ) / (2 : ℝ) ^ K := by simp [example123Seq]

@[simp]
theorem example123Seq_apply_gt {K n : ℕ} (hn : K - 1 < n) :
    example123Seq K n = 1 / (2 : ℝ) ^ n := by
  have h1 : ¬ n < K - 1 := by omega
  have h2 : n ≠ K - 1 := by omega
  simp [example123Seq, h1, h2]

private lemma not_isDyadicReal_five_thirds_div_two_pow (K : ℕ) :
    ¬ isDyadicReal ((5 / 3 : ℝ) / (2 : ℝ) ^ K) := by
  intro hd
  have hmul : ∀ m : ℕ, isDyadicReal ((2 : ℝ) ^ m * ((5 / 3 : ℝ) / (2 : ℝ) ^ K)) := fun m ↦ by
    induction m with
    | zero => simpa using hd
    | succ m ih => rw [pow_succ', mul_assoc]; exact isDyadicReal_mul_two ih
  have h53 : isDyadicReal (5 / 3 : ℝ) := by
    have hK := hmul K; rwa [mul_div_cancel₀ _ (by positivity)] at hK
  have h2 : isDyadicReal (2 : ℝ) :=
    by simpa [← two_mul] using isDyadicReal_mul_two isDyadicReal_one
  exact not_isDyadicReal_one_third
    (by convert isDyadicReal_sub h2 h53 using 1; norm_num)

private def insertIdxEquiv (m : ℕ) : ℕ ≃ ℕ where
  toFun
    | 0 => m
    | i + 1 => if i < m then i else i + 1
  invFun n := if n < m then n + 1 else if n = m then 0 else n
  left_inv k := by
    cases k with
    | zero => simp
    | succ i =>
      by_cases hi : i < m
      · simp [hi]
      · have h1 : ¬ i + 1 < m := by omega
        have h2 : i + 1 ≠ m := by omega
        simp [hi, h1, h2]
  right_inv n := by
    by_cases hn1 : n < m
    · simp [hn1]
    · by_cases hn2 : n = m
      · subst hn2; simp
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        have hi : ¬ i < m := by omega
        simp [hn1, hn2, hi]

private lemma example123Seq_comp_equiv (K : ℕ) (k : ℕ) :
    example123Seq K (insertIdxEquiv (K - 1) k) =
      consSeq ((5 / 3 : ℝ) / (2 : ℝ) ^ K) dyadicSeq k := by
  cases k with
  | zero => simp [insertIdxEquiv]
  | succ i =>
    by_cases hi : i < K - 1
    · simp [insertIdxEquiv, hi]
    · have hgt : K - 1 < i + 1 := by omega
      simp [insertIdxEquiv, hi, example123Seq_apply_gt hgt]

private lemma example123Seq_pos (K : ℕ) (n : ℕ) : 0 < example123Seq K n := by
  rw [example123Seq_def]; dsimp only; split_ifs <;> positivity

private lemma example123Seq_antitone {K : ℕ} (hK : 1 ≤ K) : Antitone (example123Seq K) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rcases lt_trichotomy n (K - 1) with hlt | rfl | hgt
  · rcases eq_or_lt_of_le (by omega : n + 1 ≤ K - 1) with heq | hlt2
    · conv_lhs => rw [heq]
      rw [example123Seq_apply_eq, example123Seq_apply_lt hlt,
        show K = (n + 1) + 1 by omega, pow_succ',
        show (5 / 3 : ℝ) / (2 * (2 : ℝ) ^ (n + 1)) = (5 / 6) * (1 / (2 : ℝ) ^ (n + 1)) by ring]
      have : (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 1) := by positivity
      linarith
    · rw [example123Seq_apply_lt hlt, example123Seq_apply_lt hlt2]
      gcongr <;> [norm_num; omega]
  · rw [example123Seq_apply_eq, example123Seq_apply_gt (by omega : K - 1 < K - 1 + 1),
      show K - 1 + 1 = K by omega]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    exact div_le_div_of_nonneg_right (by norm_num) hpos.le
  · rw [example123Seq_apply_gt hgt, example123Seq_apply_gt (by omega : K - 1 < n + 1)]
    gcongr <;> [norm_num; omega]

private lemma summable_example123Seq (K : ℕ) : Summable (example123Seq K) := by
  have hs : Summable (consSeq ((5 / 3 : ℝ) / (2 : ℝ) ^ K) dyadicSeq) :=
    summable_consSeq_iff.mpr summable_dyadicSeq
  have hcomp : Summable (example123Seq K ∘ insertIdxEquiv (K - 1)) :=
    hs.congr fun k ↦ (example123Seq_comp_equiv K k).symm
  exact (Equiv.summable_iff (insertIdxEquiv (K - 1))).mp hcomp

/-- Exact tail sums of `example123Seq K`: for `n ≥ K`, `tailSum = x n`; for `n = K - 1`,
`tailSum = 1 / 2 ^ (K - 1)`; and for `n < K - 1`, `tailSum = x n + x (K - 1)`. -/
theorem tailSum_example123Seq {K : ℕ} (hK : 1 ≤ K) :
    (∀ n ≥ K, tailSum (example123Seq K) n = example123Seq K n) ∧
      tailSum (example123Seq K) (K - 1) = 1 / (2 : ℝ) ^ (K - 1) ∧
      (∀ n < K - 1,
        tailSum (example123Seq K) n = example123Seq K n + example123Seq K (K - 1)) := by
  have hge : ∀ m ≥ K - 1, tailSum (example123Seq K) m = 1 / (2 : ℝ) ^ m := fun m hm ↦ by
    rw [tailSum_def]
    have hfun : (fun k : ℕ ↦ example123Seq K (m + k + 1)) =
        fun k ↦ (1 / (2 : ℝ) ^ m) * dyadicSeq k := by
      ext k; rw [example123Seq_apply_gt (by omega : K - 1 < m + k + 1), dyadicSeq_apply,
        show m + k + 1 = m + (k + 1) by omega, pow_add]; ring
    rw [hfun, tsum_mul_left, tsum_dyadicSeq, mul_one]
  refine ⟨fun n hn ↦ by
      have hgt : K - 1 < n := lt_of_lt_of_le (Nat.sub_lt hK zero_lt_one) hn
      rw [hge n hgt.le, example123Seq_apply_gt hgt],
    hge (K - 1) le_rfl, ?_⟩
  suffices h : ∀ d : ℕ, ∀ n, n + 1 + d = K - 1 →
      tailSum (example123Seq K) n = example123Seq K n + example123Seq K (K - 1) from
    fun n hn ↦ h (K - 1 - (n + 1)) n (by omega)
  intro d; induction d with
  | zero =>
    intro n hn; have hn1 : n + 1 = K - 1 := by omega
    rw [tailSum_eq_x_add_tailSum (summable_example123Seq K) n, hn1, hge (K - 1) le_rfl,
      example123Seq_apply_lt (by omega : n < K - 1), ← hn1]; ring
  | succ d ih =>
    intro n hn; have hsucc := ih (n + 1) (by omega)
    rw [tailSum_eq_x_add_tailSum (summable_example123Seq K) n, hsucc,
      example123Seq_apply_lt (by omega : n < K - 1),
      example123Seq_apply_lt (by omega : n + 1 < K - 1),
      show n + 1 + 1 = (n + 1) + 1 by rfl, pow_succ]; ring

/-- For every `K ≥ 1`, there exists an interval-filling sequence `x` whose strict Kakeya set
`{n | x n < tailSum x n}` is `Set.Iio K` (of size `K`) while `cardinalRange x = {1, 2, 3}`. -/
theorem exists_strictSet_range_Ico_cardinalRange_123 :
    ∀ K : ℕ, 1 ≤ K → ∃ x : ℕ → ℝ, IsIntervalFilling x ∧
      {n : ℕ | x n < tailSum x n} = Set.Iio K ∧ cardinalRange x = {1, 2, 3} := by
  intro K hK
  let a : ℝ := (5 / 3 : ℝ) / (2 : ℝ) ^ K
  have ha_pos : 0 < a := by positivity
  have ha_lt_one : a < 1 := by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ K := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK; rw [pow_succ']
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); linarith
    dsimp [a]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have had : ¬ isDyadicReal a := not_isDyadicReal_five_thirds_div_two_pow K
  let y := consSeq a dyadicSeq
  have hy_ne : ∀ k, y k ≠ 0 := fun k ↦ by
    cases k with
    | zero => dsimp [y]; rw [consSeq_zero]; exact ha_pos.ne'
    | succ j => dsimp [y]; rw [consSeq_succ]; exact dyadicSeq_ne_zero j
  let e : {n : ℕ // example123Seq K n ≠ 0} ≃ {k : ℕ // y k ≠ 0} :=
    { toFun := fun ⟨n, _⟩ ↦ ⟨(insertIdxEquiv (K - 1)).symm n, hy_ne _⟩
      invFun := fun ⟨k, _⟩ ↦ ⟨insertIdxEquiv (K - 1) k, (example123Seq_pos K _).ne'⟩
      left_inv := fun ⟨n, _⟩ ↦ by ext1; exact (insertIdxEquiv (K - 1)).apply_symm_apply n
      right_inv := fun ⟨k, _⟩ ↦ by ext1; exact (insertIdxEquiv (K - 1)).symm_apply_apply k }
  have he : ∀ i : {n : ℕ // example123Seq K n ≠ 0}, example123Seq K i.1 = y (e i).1 := by
    rintro ⟨n, _⟩; dsimp [e, y, a]
    have h := example123Seq_comp_equiv K ((insertIdxEquiv (K - 1)).symm n)
    rwa [(insertIdxEquiv (K - 1)).apply_symm_apply n] at h
  have hA_eq : achievementSet (example123Seq K) = achievementSet y :=
    achievementSet_rearrange e he
  have hR_eq : cardinalRange (example123Seq K) = cardinalRange y := cardinalRange_rearrange e he
  have hxIF : IsIntervalFilling (example123Seq K) := by
    rw [isIntervalFilling_iff, hA_eq]
    exact ⟨isPositiveAntitone_iff.mpr
      ⟨example123Seq_pos K, example123Seq_antitone hK, summable_example123Seq K⟩,
      isSingleInterval_consSeq_dyadicSeq ha_pos.le ha_lt_one.le⟩
  obtain ⟨ht_ge, ht_eq, ht_lt⟩ := tailSum_example123Seq hK
  refine ⟨example123Seq K, hxIF, ?_,
    hR_eq.trans (cardinalRange_consSeq_dyadicSeq_of_not_dyadic ha_pos ha_lt_one had)⟩
  ext n; simp only [Set.mem_ofPred_eq, Set.mem_Iio]
  rcases lt_trichotomy n (K - 1) with hlt | rfl | hgt
  · rw [ht_lt n hlt]
    exact ⟨fun _ ↦ by omega, fun _ ↦ by linarith [example123Seq_pos K (K - 1)]⟩
  · rw [ht_eq, example123Seq_apply_eq]
    have hlt_K : (5 / 3 : ℝ) / (2 : ℝ) ^ K < 1 / (2 : ℝ) ^ (K - 1) := by
      have hpow : (2 : ℝ) ^ K = 2 * (2 : ℝ) ^ (K - 1) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
      rw [hpow, show (5 / 3 : ℝ) / (2 * (2 : ℝ) ^ (K - 1)) =
        (5 / 6) * (1 / (2 : ℝ) ^ (K - 1)) by ring]
      have : (0 : ℝ) < 1 / (2 : ℝ) ^ (K - 1) := by positivity
      linarith
    exact ⟨fun _ ↦ by omega, fun _ ↦ hlt_K⟩
  · have hnK : K ≤ n := by omega
    rw [ht_ge n hnK]; exact ⟨fun h ↦ False.elim (lt_irrefl _ h), fun _ ↦ by omega⟩

/-! ### Theorem `majoranta` and sharpness of `2 ^ (k + 1)` -/

/-- Pointwise upper bound on `cardinalFun x` when an interval-filling sequence `x` has at most `k`
indices with `x n < tailSum x n`. -/
theorem cardinalFun_le_two_pow_of_ncard_lt_tailSum {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    {k : ℕ} (hfin : {n : ℕ | x n < tailSum x n}.Finite)
    (hcard : {n : ℕ | x n < tailSum x n}.ncard ≤ k) (t : ℝ) :
    cardinalFun x t ≤ ((2 ^ (k + 1) : ℕ) : Cardinal) := by
  classical
  induction k generalizing x t with
  | zero =>
    have hempty : {n : ℕ | x n < tailSum x n} = ∅ :=
      (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hcard)
    have hxPA := (isIntervalFilling_iff.mp hx).1
    have heq_all : ∀ n, x n = tailSum x n := fun n ↦ by
      refine le_antisymm ((isIntervalFilling_iff_le_tailSum.mp hx).2 n) ?_
      by_contra hnot
      have : n ∈ ({m : ℕ | x m < tailSum x m}) := lt_of_not_ge hnot
      rw [hempty] at this; exact this
    have hstep : ∀ n, x (n + 1) = x n / 2 := fun n ↦ by
      have h := eq_two_mul_succ_of_eq_tailSum hxPA.summable (heq_all n) (heq_all (n + 1))
      linarith
    have hgeom : ∀ n ≥ 0, x n = (2 * x 0) / (2 : ℝ) ^ (n + 1) := fun n _ ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [hstep n, ih (Nat.zero_le n), pow_succ]; ring
    exact cardinalFun_le_of_eventually_geometric hxPA (by linarith [hxPA.pos 0]) hgeom t
  | succ k ih =>
    have hxPA := (isIntervalFilling_iff.mp hx).1
    rcases ({n : ℕ | x n < tailSum x n}).eq_empty_or_nonempty with hempty | hne
    · refine (ih hx hfin (by rw [hempty, Set.ncard_empty]; exact Nat.zero_le k) t).trans ?_
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ (k + 1))
    · have hex : ∃ n : ℕ, x n < tailSum x n := hne
      let n₁ := Nat.find hex
      have hn₁_spec : x n₁ < tailSum x n₁ := Nat.find_spec hex
      have hn₁_min : ∀ j < n₁, x j = tailSum x j := fun j hj ↦
        le_antisymm ((isIntervalFilling_iff_le_tailSum.mp hx).2 j)
          (not_lt.mp (Nat.find_min hex hj))
      let y := tailSeq (n₁ + 1) x
      have hyIF : IsIntervalFilling y := hx.tailSeq (n₁ + 1)
      let Sy : Set ℕ := {m : ℕ | y m < tailSum y m}
      let Sx : Set ℕ := {n : ℕ | x n < tailSum x n}
      have himg : (· + (n₁ + 1)) '' Sy = Sx \ {n₁} := by
        ext n; simp only [Sy, Sx, y, Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff,
          Set.mem_singleton_iff, tailSeq_apply, tailSum_tailSeq]
        constructor
        · rintro ⟨m, hm, rfl⟩; exact ⟨hm, by omega⟩
        · rintro ⟨hn, hne1⟩
          have hge : n₁ + 1 ≤ n := by
            by_contra hlt; exact (hn₁_min n (by omega)).not_lt hn
          exact ⟨n - (n₁ + 1), by simpa [Nat.sub_add_cancel hge] using hn,
            Nat.sub_add_cancel hge⟩
      have hfin_Sy : Sy.Finite :=
        Finite.of_finite_image (himg ▸ hfin.sdiff) (add_left_injective (n₁ + 1)).injOn
      have hcard_Sy : Sy.ncard ≤ k := by
        have h1 : ((· + (n₁ + 1)) '' Sy).ncard = Sy.ncard :=
          Set.ncard_image_of_injective Sy (add_left_injective (n₁ + 1))
        rw [himg] at h1
        have hins : insert n₁ (Sx \ {n₁}) = Sx :=
          Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hn₁_spec)
        have h2 := Set.ncard_insert_of_notMem (a := n₁) (s := Sx \ {n₁}) (by simp) hfin.sdiff
        rw [hins, h1] at h2; change Sx.ncard ≤ k + 1 at hcard; omega
      have hy_bound : ∀ u : ℝ, cardinalFun y u ≤ ((2 ^ (k + 1) : ℕ) : Cardinal) :=
        ih hyIF hfin_Sy hcard_Sy
      have htn1_bound : ∀ u : ℝ,
          cardinalFun (tailSeq n₁ x) u ≤ ((2 ^ (k + 2) : ℕ) : Cardinal) := fun u ↦ by
        rw [cardinalFun_tailSeq_succ hxPA n₁ u]
        calc
          cardinalFun y u + cardinalFun y (u - x n₁)
            ≤ ((2 ^ (k + 1) : ℕ) : Cardinal) + ((2 ^ (k + 1) : ℕ) : Cardinal) :=
              add_le_add (hy_bound u) (hy_bound (u - x n₁))
          _ = ((2 ^ (k + 2) : ℕ) : Cardinal) := by
              rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; push_cast; ring
      by_cases ht_mem : t ∈ achievementSet x
      · have hb_tn1 : IsBoundedRange (cardinalRange (tailSeq n₁ x)) := by
          rw [isBoundedRange_iff]; refine ⟨2 ^ (k + 2), fun m hm ↦ ?_⟩
          obtain ⟨u, _, rfl⟩ := mem_cardinalRange_iff.mp hm; exact htn1_bound u
        have h2_mem : (2 : Cardinal) ∈ cardinalRange (tailSeq n₁ x) :=
          two_mem_cardinalRange_of_isBoundedRange (hx.tailSeq n₁) hb_tn1
        have hrng_eq := cardinalRange_eq_tailSeq_of_eq_tailSum_prefix hxPA hn₁_min h2_mem
        have hmem_rng : cardinalFun x t ∈ cardinalRange (tailSeq n₁ x) :=
          hrng_eq ▸ mem_cardinalRange_iff.mpr ⟨t, ht_mem, rfl⟩
        obtain ⟨u, _, hu_eq⟩ := mem_cardinalRange_iff.mp hmem_rng
        rw [← hu_eq]; exact htn1_bound u
      · rw [cardinalFun_eq_zero_of_notMem ht_mem]; exact zero_le

/-- If `x` is interval-filling and the set `{n | x n < tailSum x n}` is finite of cardinality at
most `k`, then every cardinal in `cardinalRange x` is at most `2 ^ (k + 1)`. -/
theorem cardinalRange_le_two_pow_of_ncard_lt_tailSum {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    {k : ℕ} (hfin : {n : ℕ | x n < tailSum x n}.Finite)
    (hcard : {n : ℕ | x n < tailSum x n}.ncard ≤ k) :
    ∀ c ∈ cardinalRange x, c ≤ ((2 ^ (k + 1) : ℕ) : Cardinal) := by
  intro c hc; obtain ⟨t, _, rfl⟩ := mem_cardinalRange_iff.mp hc
  exact cardinalFun_le_two_pow_of_ncard_lt_tailSum hx hfin hcard t

/-- The family of interval-filling sequences `(3^(k-1), 3^(k-1), ..., 1, 1, 1/2, 1/4, ...)`
witnessing the sharpness of the bound `2 ^ (k + 1)`. -/
noncomputable def sharpTwoPowSeq : ℕ → ℕ → ℝ
  | 0 => dyadicSeq
  | k + 1 => consSeq ((3 : ℝ) ^ k) (consSeq ((3 : ℝ) ^ k) (sharpTwoPowSeq k))

/-- Definitional unfolding of `sharpTwoPowSeq` at `0` and `k + 1`. -/
theorem sharpTwoPowSeq_def (k : ℕ) :
    sharpTwoPowSeq k = match k with
      | 0 => dyadicSeq
      | m + 1 => consSeq ((3 : ℝ) ^ m) (consSeq ((3 : ℝ) ^ m) (sharpTwoPowSeq m)) := by
  cases k <;> rfl

@[simp]
theorem sharpTwoPowSeq_zero : sharpTwoPowSeq 0 = dyadicSeq := by rfl

@[simp]
theorem sharpTwoPowSeq_succ (k : ℕ) :
    sharpTwoPowSeq (k + 1) =
      consSeq ((3 : ℝ) ^ k) (consSeq ((3 : ℝ) ^ k) (sharpTwoPowSeq k)) := by rfl

private lemma sharpTwoPowSeq_head_le (k : ℕ) : sharpTwoPowSeq k 0 ≤ (3 : ℝ) ^ k := by
  cases k with
  | zero => rw [sharpTwoPowSeq_zero, dyadicSeq_apply]; norm_num
  | succ m =>
    rw [sharpTwoPowSeq_succ, consSeq_zero]
    have : (0 : ℝ) ≤ (3 : ℝ) ^ m := by positivity
    rw [pow_succ']; linarith

private lemma isPositiveAntitone_sharpTwoPowSeq (k : ℕ) :
    IsPositiveAntitone (sharpTwoPowSeq k) := by
  induction k with
  | zero => exact isPositiveAntitone_dyadicSeq
  | succ k ih =>
    rw [isPositiveAntitone_iff]
    refine ⟨fun n ↦ ?_, antitone_nat_of_succ_le fun n ↦ ?_,
      summable_consSeq_iff.mpr (summable_consSeq_iff.mpr ih.summable)⟩
    · cases n with
      | zero => rw [sharpTwoPowSeq_succ, consSeq_zero]; positivity
      | succ n =>
        cases n with
        | zero => rw [sharpTwoPowSeq_succ, consSeq_succ, consSeq_zero]; positivity
        | succ m => rw [sharpTwoPowSeq_succ, consSeq_succ, consSeq_succ]; exact ih.pos m
    · cases n with
      | zero => simp
      | succ n =>
        cases n with
        | zero =>
          simp only [sharpTwoPowSeq_succ, consSeq_succ, consSeq_zero]
          exact sharpTwoPowSeq_head_le k
        | succ m =>
          simp only [sharpTwoPowSeq_succ, consSeq_succ]; exact ih.antitone (Nat.le_succ m)

/-- The total sum of `sharpTwoPowSeq k` is `3 ^ k`. -/
theorem tsum_sharpTwoPowSeq (k : ℕ) : ∑' n, sharpTwoPowSeq k n = (3 : ℝ) ^ k := by
  induction k with
  | zero => rw [sharpTwoPowSeq_zero, tsum_dyadicSeq]; norm_num
  | succ k ih =>
    have hs := (isPositiveAntitone_sharpTwoPowSeq k).summable
    rw [sharpTwoPowSeq_succ, tsum_consSeq (summable_consSeq_iff.mpr hs), tsum_consSeq hs, ih,
      pow_succ']; ring

/-- `sharpTwoPowSeq k` is interval-filling and its strict Kakeya set equals
`{n | n < 2 * k ∧ n % 2 = 0}`, which is finite of cardinality `k`. -/
theorem isIntervalFilling_and_strictSet_sharpTwoPowSeq (k : ℕ) :
    IsIntervalFilling (sharpTwoPowSeq k) ∧
      {n : ℕ | sharpTwoPowSeq k n < tailSum (sharpTwoPowSeq k) n} =
        {n : ℕ | n < 2 * k ∧ n % 2 = 0} := by
  induction k with
  | zero =>
    refine ⟨isIntervalFilling_dyadicSeq, ?_⟩; ext n; simp [sharpTwoPowSeq_zero, tailSum_dyadicSeq]
  | succ k ih =>
    obtain ⟨ih_IF, ih_set⟩ := ih
    have hs_k := (isPositiveAntitone_sharpTwoPowSeq k).summable
    have hPA := isPositiveAntitone_sharpTwoPowSeq (k + 1)
    have htail0 : tailSum (sharpTwoPowSeq (k + 1)) 0 = 2 * (3 : ℝ) ^ k := by
      rw [sharpTwoPowSeq_succ, tailSum_consSeq_zero, tsum_consSeq hs_k, tsum_sharpTwoPowSeq k]
      ring
    have htail1 : tailSum (sharpTwoPowSeq (k + 1)) 1 = (3 : ℝ) ^ k := by
      change tailSum (sharpTwoPowSeq (k + 1)) (0 + 1) = (3 : ℝ) ^ k
      rw [sharpTwoPowSeq_succ, tailSum_consSeq, tailSum_consSeq_zero, tsum_sharpTwoPowSeq k]
    have htail_add2 : ∀ m : ℕ,
        tailSum (sharpTwoPowSeq (k + 1)) (m + 2) = tailSum (sharpTwoPowSeq k) m := fun m ↦ by
      change tailSum (sharpTwoPowSeq (k + 1)) ((m + 1) + 1) = tailSum (sharpTwoPowSeq k) m
      rw [sharpTwoPowSeq_succ, tailSum_consSeq, tailSum_consSeq]
    have hle_all : ∀ n, sharpTwoPowSeq (k + 1) n ≤ tailSum (sharpTwoPowSeq (k + 1)) n := by
      intro n; cases n with
      | zero =>
        rw [htail0, sharpTwoPowSeq_succ, consSeq_zero]
        have : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
        linarith
      | succ n =>
        cases n with
        | zero => rw [htail1, sharpTwoPowSeq_succ, consSeq_succ, consSeq_zero]
        | succ m =>
          change sharpTwoPowSeq (k + 1) (m + 2) ≤ tailSum (sharpTwoPowSeq (k + 1)) (m + 2)
          rw [htail_add2 m, sharpTwoPowSeq_succ, consSeq_succ, consSeq_succ]
          exact (isIntervalFilling_iff_le_tailSum.mp ih_IF).2 m
    refine ⟨(isIntervalFilling_iff_le_tailSum).mpr ⟨hPA, hle_all⟩, ?_⟩
    ext n; simp only [Set.mem_ofPred_eq]
    cases n with
    | zero =>
      rw [htail0, sharpTwoPowSeq_succ, consSeq_zero]
      have : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
      exact ⟨fun _ ↦ ⟨by omega, rfl⟩, fun _ ↦ by linarith⟩
    | succ n =>
      cases n with
      | zero =>
        change sharpTwoPowSeq (k + 1) 1 < tailSum (sharpTwoPowSeq (k + 1)) 1 ↔ _
        rw [htail1, sharpTwoPowSeq_succ, consSeq_succ, consSeq_zero]; simp
      | succ m =>
        change sharpTwoPowSeq (k + 1) (m + 2) < tailSum (sharpTwoPowSeq (k + 1)) (m + 2) ↔ _
        rw [htail_add2 m, sharpTwoPowSeq_succ, consSeq_succ, consSeq_succ]
        have hmem_iff := Set.ext_iff.mp ih_set m
        simp only [Set.mem_ofPred_eq] at hmem_iff; rw [hmem_iff]; omega

/-- For any dyadic `d ∈ (0, 1)`, `cardinalFun (sharpTwoPowSeq k) (d + ∑ m ∈ range k, 3 ^ m)`
equals `2 ^ (k + 1)`. -/
theorem cardinalFun_sharpTwoPowSeq_dyadic (k : ℕ) {d : ℝ} (hd : d ∈ Set.Ioo 0 1)
    (hdd : isDyadicReal d) :
    cardinalFun (sharpTwoPowSeq k) (d + ∑ m ∈ Finset.range k, (3 : ℝ) ^ m) =
      ((2 ^ (k + 1) : ℕ) : Cardinal) := by
  have hgeom_sum : ∀ r : ℕ, 2 * (∑ m ∈ Finset.range r, (3 : ℝ) ^ m) = (3 : ℝ) ^ r - 1 :=
    fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring
  induction k with
  | zero => simp [cardinalFun_dyadicSeq_of_dyadic hd hdd]
  | succ k ih =>
    let uk : ℝ := d + ∑ m ∈ Finset.range k, (3 : ℝ) ^ m
    have huk_pos : 0 < uk := by
      dsimp [uk]
      have : 0 ≤ ∑ m ∈ Finset.range k, (3 : ℝ) ^ m := Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith [hd.1]
    have huk_lt : uk < (3 : ℝ) ^ k := by
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hgk := hgeom_sum k; dsimp [uk]; linarith [hd.2]
    have hs_k := (isPositiveAntitone_sharpTwoPowSeq k).summable
    have hPA_k := isPositiveAntitone_sharpTwoPowSeq k
    have hpow_ne : ((3 : ℝ) ^ k) ≠ 0 := by positivity
    rw [Finset.sum_range_succ, ← add_assoc]
    change cardinalFun (sharpTwoPowSeq (k + 1)) (uk + (3 : ℝ) ^ k) = _
    rw [sharpTwoPowSeq_succ, cardinalFun_consSeq hpow_ne (summable_consSeq_iff.mpr hs_k),
      cardinalFun_consSeq hpow_ne hs_k, cardinalFun_consSeq hpow_ne hs_k,
      add_sub_cancel_right]
    have h0_hi : cardinalFun (sharpTwoPowSeq k) (uk + (3 : ℝ) ^ k) = 0 :=
      cardinalFun_eq_zero_of_notMem fun hmem ↦ by
        have h := (achievementSet_subset_Icc hPA_k.nonneg hs_k hmem).2
        rw [tsum_sharpTwoPowSeq k] at h; linarith
    have h0_lo : cardinalFun (sharpTwoPowSeq k) (uk - (3 : ℝ) ^ k) = 0 :=
      cardinalFun_eq_zero_of_notMem fun hmem ↦ by
        linarith [(achievementSet_subset_Icc hPA_k.nonneg hs_k hmem).1]
    rw [h0_hi, h0_lo, zero_add, add_zero]
    change cardinalFun (sharpTwoPowSeq k) uk + cardinalFun (sharpTwoPowSeq k) uk = _
    rw [ih, show k + 1 + 1 = (k + 1) + 1 by rfl, pow_succ]; push_cast; ring

/-- Sharpness of `cardinalRange_le_two_pow_of_ncard_lt_tailSum`: for every `k : ℕ`, there exists
an interval-filling sequence `x` whose strict Kakeya set `{n | x n < tailSum x n}` is finite of
cardinality `k` and whose `cardinalRange x` contains `2 ^ (k + 1)`. -/
theorem exists_sharp_two_pow_bound :
    ∀ k : ℕ, ∃ x : ℕ → ℝ, IsIntervalFilling x ∧
      {n : ℕ | x n < tailSum x n}.Finite ∧
      {n : ℕ | x n < tailSum x n}.ncard = k ∧
      ((2 ^ (k + 1) : ℕ) : Cardinal) ∈ cardinalRange x := by
  intro k
  obtain ⟨hIF, hset⟩ := isIntervalFilling_and_strictSet_sharpTwoPowSeq k
  have himg : (fun i : ℕ ↦ 2 * i) '' Set.Iio k = {n : ℕ | n < 2 * k ∧ n % 2 = 0} := by
    ext n; simp only [Set.mem_image, Set.mem_Iio, Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hn1, hn2⟩ ↦ ⟨n / 2, by omega, by omega⟩⟩
  have hfin : {n : ℕ | sharpTwoPowSeq k n < tailSum (sharpTwoPowSeq k) n}.Finite := by
    rw [hset, ← himg]; exact (Set.finite_Iio k).image _
  have hncard : {n : ℕ | sharpTwoPowSeq k n < tailSum (sharpTwoPowSeq k) n}.ncard = k := by
    rw [hset, ← himg, Set.ncard_image_of_injective _ (mul_right_injective₀ (by omega : 2 ≠ 0)),
      Set.ncard_Iio_nat]
  let t : ℝ := (1 / 2 : ℝ) + ∑ m ∈ Finset.range k, (3 : ℝ) ^ m
  have hcf := cardinalFun_sharpTwoPowSeq_dyadic k (d := 1 / 2) (by constructor <;> norm_num)
    (by simpa using isDyadicReal_inv_two_pow 1)
  have ht_mem : t ∈ achievementSet (sharpTwoPowSeq k) :=
    cardinalFun_ne_zero_iff.mp (by rw [hcf]; positivity)
  exact ⟨sharpTwoPowSeq k, hIF, hfin, hncard, mem_cardinalRange_iff.mpr ⟨t, ht_mem, hcf⟩⟩

/-! ### Theorem `dwieostre`: lower bound `≥ 4` from two strict inequalities -/

private lemma exists_two_le_cardinalFun_tailSeq_of_lt {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    (m : ℕ) {R : ℝ} (hxm : x m < R) (hR : R ≤ tailSum x m) :
    ∃ t ∈ Set.Ioo (x m) R, (2 : Cardinal) ≤ cardinalFun (tailSeq (m + 1) x) t := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  let z := tailSeq (m + 1) x; have hzIF := hx.tailSeq (m + 1)
  have hzPA := (isIntervalFilling_iff.mp hzIF).1
  let mid : ℝ := (x m + R) / 2
  have hmid_mem : mid ∈ achievementSet z := by
    rw [achievementSet_tailSeq_of_isIntervalFilling hx m]
    exact ⟨by dsimp [mid]; linarith [hxPA.pos m], by dsimp [mid]; linarith⟩
  obtain ⟨ε, hε⟩ := mem_achievementSet_iff.mp hmid_mem
  let f : ℕ → ℝ := fun n ↦ if ε ⟨n, hzPA.ne_zero n⟩ then z n else 0
  have hf_sum := summable_if_bool hzPA.nonneg hzPA.summable fun n ↦ ε ⟨n, hzPA.ne_zero n⟩
  have htend := hf_sum.hasSum.tendsto_sum_nat; rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend ((R - x m) / 2) (by linarith)
  let t : ℝ := ∑ n ∈ Finset.range N, f n
  have hdist : dist t mid < (R - x m) / 2 := by
    rw [← hε, subsum_eq_tsum_of_ne_zero hzPA.ne_zero]; exact hN N le_rfl
  rw [Real.dist_eq, abs_lt] at hdist
  have ht_gt : x m < t := by dsimp [mid] at hdist; linarith [hdist.1]
  have ht_lt : t < R := by dsimp [mid] at hdist; linarith [hdist.2]
  let B : Finset ℕ := (Finset.range N).filter fun n ↦ ε ⟨n, hzPA.ne_zero n⟩ = true
  have ht_eq_B : ∑ n ∈ B, z n = t := by dsimp [t, f, B]; rw [← Finset.sum_filter]
  have hB_ne : B.Nonempty := by
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty.mp hnone, Finset.sum_empty] at ht_eq_B
    linarith [hxPA.pos m]
  let m₀ : ℕ := B.max' hB_ne; have hm₀_mem : m₀ ∈ B := Finset.max'_mem B hB_ne
  refine ⟨t, ⟨ht_gt, ht_lt⟩, ?_⟩
  have hge := cardinalFun_ge_tailSeq_sub hzPA (B.erase m₀) t m₀
  have hinter : (B.erase m₀) ∩ Finset.range m₀ = B.erase m₀ :=
    Finset.inter_eq_left.mpr fun b hb ↦ Finset.mem_range.mpr (lt_of_le_of_ne
      (Finset.le_max' B b (Finset.erase_subset _ _ hb)) (Finset.mem_erase.mp hb).1)
  have hsub : t - ∑ i ∈ B.erase m₀, z i = z m₀ := by
    rw [← ht_eq_B, ← Finset.add_sum_erase B z hm₀_mem]; ring
  rw [hinter, hsub, cardinalFun_tailSeq_succ hzPA m₀ (z m₀), sub_self,
    cardinalFun_zero_eq_one (hzPA.tailSeq (m₀ + 1)).nonneg
      (hzPA.tailSeq (m₀ + 1)).summable] at hge
  have hz1 : 1 ≤ cardinalFun (tailSeq (m₀ + 1) z) (z m₀) := one_le_cardinalFun_of_mem (by
    rw [achievementSet_tailSeq_of_isIntervalFilling hzIF m₀]
    exact ⟨(hzPA.pos m₀).le, (isIntervalFilling_iff_le_tailSum.mp hzIF).2 m₀⟩)
  exact (by norm_num : (2 : Cardinal) = 1 + 1).trans_le ((add_le_add hz1 le_rfl).trans hge)

/-- If `x` is interval-filling and `k < m` satisfy `x m < tailSum x m` and
`x k + x m < tailSum x k`, then `cardinalRange x` contains a cardinal at least `4`. -/
theorem exists_ge_four_of_two_lt_tailSum {x : ℕ → ℝ} (hx : IsIntervalFilling x)
    {k m : ℕ} (hkm : k < m) (hm : x m < tailSum x m) (hk : x k + x m < tailSum x k) :
    ∃ c ∈ cardinalRange x, (4 : Cardinal) ≤ c := by
  have hxPA := (isIntervalFilling_iff.mp hx).1
  let R : ℝ := min (tailSum x m) (tailSum x k - x k)
  have hxm_R : x m < R := lt_min hm (by linarith)
  obtain ⟨t, ⟨ht_gt, ht_lt⟩, ht2⟩ :=
    exists_two_le_cardinalFun_tailSeq_of_lt hx m hxm_R (min_le_left _ _)
  have ht_lt_rm : t < tailSum x m := ht_lt.trans_le (min_le_left _ _)
  have ht_lt_rk : t < tailSum x k - x k := ht_lt.trans_le (min_le_right _ _)
  have h1_sub_m : (1 : Cardinal) ≤ cardinalFun (tailSeq (m + 1) x) (t - x m) :=
    one_le_cardinalFun_of_mem (by
      rw [achievementSet_tailSeq_of_isIntervalFilling hx m]
      exact ⟨by linarith, by linarith [hxPA.pos m]⟩)
  have h3_tail_m : (3 : Cardinal) ≤ cardinalFun (tailSeq m x) t := by
    rw [cardinalFun_tailSeq_succ hxPA m t]
    exact (by norm_num : (3 : Cardinal) = 2 + 1).trans_le (add_le_add ht2 h1_sub_m)
  let y : ℝ := x k + t
  have h3_k1 : (3 : Cardinal) ≤ cardinalFun (tailSeq (k + 1) x) (y - x k) := by
    have hy_sub : y - x k = t := by dsimp [y]; ring
    rw [hy_sub]; exact h3_tail_m.trans (cardinalFun_tailSeq_anti hxPA (Nat.succ_le_of_lt hkm) t)
  have h1_y : (1 : Cardinal) ≤ cardinalFun (tailSeq (k + 1) x) y :=
    one_le_cardinalFun_of_mem (by
      rw [achievementSet_tailSeq_of_isIntervalFilling hx k]
      exact ⟨by dsimp [y]; linarith [hxPA.pos k, hxPA.pos m], by dsimp [y]; linarith⟩)
  have h4_k : (4 : Cardinal) ≤ cardinalFun (tailSeq k x) y := by
    rw [cardinalFun_tailSeq_succ hxPA k y]
    exact (by norm_num : (4 : Cardinal) = 1 + 3).trans_le (add_le_add h1_y h3_k1)
  have h4_x : (4 : Cardinal) ≤ cardinalFun x y :=
    h4_k.trans (cardinalFun_tailSeq_le_self hxPA k y)
  have hy_mem : y ∈ achievementSet x :=
    cardinalFun_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : Cardinal) < 4) h4_x))
  exact ⟨cardinalFun x y, mem_cardinalRange_iff.mpr ⟨y, hy_mem, rfl⟩, h4_x⟩

/-- `example123Seq K` never satisfies the joint hypotheses of
`exists_ge_four_of_two_lt_tailSum` for any `k < m`. -/
theorem not_two_lt_tailSum_example123Seq {K : ℕ} (hK : 1 ≤ K) {k m : ℕ} (hkm : k < m) :
    ¬ (example123Seq K m < tailSum (example123Seq K) m ∧
        example123Seq K k + example123Seq K m < tailSum (example123Seq K) k) := by
  rintro ⟨hm_lt, hk_lt⟩
  obtain ⟨ht_ge, _, ht_lt⟩ := tailSum_example123Seq hK
  have hm_le : m ≤ K - 1 := by
    by_contra hgt; rw [ht_ge m (by omega)] at hm_lt; exact lt_irrefl _ hm_lt
  rw [ht_lt k (lt_of_lt_of_le hkm hm_le)] at hk_lt
  linarith [(example123Seq_antitone hK) hm_le]

end Papers.arxiv_2508_13016

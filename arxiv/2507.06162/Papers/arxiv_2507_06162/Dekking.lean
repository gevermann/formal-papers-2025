module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns,
   "Shifting Zeckendorf and Chung-Graham representations", arXiv:2507.06162 (v1),
   https://arxiv.org/abs/2507.06162v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06162.Zeckendorf

import Mathlib.Tactic.Ring

/-!
# Dekking's Theorem on Zeckendorf Prefix Sets and the Alternating `00`-Block Identity

Formalization of Dekking's generalized Beatty characterization of the set `R_b` of natural numbers
whose Zeckendorf representation begins with a valid binary prefix word `b` (`IsNoAdjacentOnes b`),
together with the alternating `00`-block identity `1 + ∑_{k ∈ T₀₀} F_k = -γ_b`, for Rob Burns,
*"Shifting Zeckendorf and Chung-Graham representations"* (`arXiv:2507.06162v1`).
-/

public section

namespace Papers.arxiv_2507_06162

open Nat
open PaperLib.Nat

/-! ### 1. Private list and sequence-splitting helpers -/

private lemma getElem!_append_singleton_of_lt {b : List ℕ} {d i : ℕ} (hi : i < b.length) :
    (b ++ [d])[i]! = b[i]! := by
  rw [getElem!_pos (b ++ [d]) i (by simp; omega), getElem!_pos b i hi, List.getElem_append_left hi]

private lemma getElem!_append_singleton_self (b : List ℕ) (d : ℕ) :
    (b ++ [d])[b.length]! = d := by
  rw [getElem!_pos (b ++ [d]) b.length (by simp), List.getElem_append_right le_rfl]
  simp

private lemma mem_zeckendorfZeroPrefix_iff_zeckendorfSeq {t x : ℕ} :
    x ∈ zeckendorfZeroPrefix t ↔ ∀ i < t, zeckendorfSeq x i = 0 := by
  rw [mem_zeckendorfZeroPrefix_iff]
  constructor
  · intro h i hi
    rw [zeckendorfSeq_apply, ite_eq_right_iff]
    intro hmem
    have := h (i + 2) hmem
    omega
  · intro h j hj
    have hj2 : 2 ≤ j := (isZeckendorfRep_zeckendorf x).two_le_of_mem hj
    by_contra! hlt
    have h1 := h (j - 2) (by omega)
    rw [zeckendorfSeq_apply, Nat.sub_add_cancel hj2, ite_eq_left hj] at h1
    omega

private noncomputable def prefixSeq (b : List ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range b.length) (fun i ↦ if i < b.length then b[i]! else 0)
    fun _ hi ↦ Finset.mem_range.mpr (by by_contra hnot; simp [hnot] at hi)

private lemma prefixSeq_apply (b : List ℕ) (i : ℕ) :
    prefixSeq b i = if i < b.length then b[i]! else 0 :=
  Finsupp.onFinset_apply

private lemma sum_prefixSeq_mul_fib (b : List ℕ) :
    (prefixSeq b).sum (fun i c ↦ c * fib (i + 2)) =
      ∑ i ∈ Finset.range b.length, b[i]! * fib (i + 2) := by
  rw [prefixSeq, Finsupp.sum_onFinset _ _ _ _ (fun _ _ ↦ zero_mul _)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [ite_eq_left (Finset.mem_range.mp hi)]

private lemma zeckendorfPrefixSet_eq_add_zeckendorfZeroPrefix_aux {b : List ℕ}
    (hb : IsNoAdjacentOnes b) (hm : 0 < b.length) {t : ℕ}
    (ht : (b[b.length - 1]! = 0 ∧ t = b.length) ∨
      (b[b.length - 1]! = 1 ∧ t = b.length + 1)) :
    zeckendorfPrefixSet b =
      {n : ℕ | ∃ x ∈ zeckendorfZeroPrefix t,
        n = (∑ i ∈ Finset.range b.length, b[i]! * fib (i + 2)) + x} := by
  set m := b.length
  set s := ∑ i ∈ Finset.range m, b[i]! * fib (i + 2)
  have hmt : m ≤ t := by rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  ext n
  rw [mem_zeckendorfPrefixSet_iff, Set.mem_ofPred_eq]
  constructor
  · intro hn
    let aHi : ℕ →₀ ℕ :=
      Finsupp.onFinset ((zeckendorfSeq n).support.filter (m ≤ ·))
        (fun i ↦ if m ≤ i then zeckendorfSeq n i else 0) fun i hi ↦ by
        refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, ?_⟩
        · by_contra h0
          simp [h0] at hi
        · by_contra hnot
          simp [hnot] at hi
    have haHi_apply : ∀ i, aHi i = if m ≤ i then zeckendorfSeq n i else 0 :=
      fun _ ↦ Finsupp.onFinset_apply
    set x := aHi.sum (fun i c ↦ c * fib (i + 2))
    have haHi_valid : IsZeckendorfSeq aHi := by
      rw [isZeckendorfSeq_def]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [haHi_apply]
        split_ifs
        exacts [(isZeckendorfSeq_zeckendorfSeq n).le_one i, Nat.zero_le 1]
      · rw [haHi_apply, haHi_apply]
        by_cases hi : m ≤ i
        · rw [ite_eq_left hi, ite_eq_left (by omega : m ≤ i + 1)]
          exact (isZeckendorfSeq_zeckendorfSeq n).mul_succ_eq_zero i
        · rw [ite_eq_right hi, zero_mul]
    have hx_seq : zeckendorfSeq x = aHi :=
      (zeckendorf_existsUnique_seq x).unique
        ⟨isZeckendorfSeq_zeckendorfSeq x, sum_zeckendorfSeq_mul_fib x⟩ ⟨haHi_valid, rfl⟩
    have hsplit : zeckendorfSeq n = prefixSeq b + aHi := by
      ext i
      rw [Finsupp.add_apply, prefixSeq_apply, haHi_apply]
      by_cases hi : i < m
      · rw [ite_eq_left hi, ite_eq_right (by omega : ¬ m ≤ i), add_zero]
        exact hn i hi
      · rw [ite_eq_right hi, ite_eq_left (by omega : m ≤ i), zero_add]
    have hnsx : n = s + x := by
      have hsum := congrArg (fun a : ℕ →₀ ℕ ↦ a.sum fun i c ↦ c * fib (i + 2)) hsplit
      rw [sum_zeckendorfSeq_mul_fib,
        Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        sum_prefixSeq_mul_fib] at hsum
      exact hsum
    refine ⟨x, ?_, hnsx⟩
    rw [mem_zeckendorfZeroPrefix_iff_zeckendorfSeq]
    intro i hit
    rw [hx_seq, haHi_apply]
    by_cases him : i < m
    · rw [ite_eq_right (by omega : ¬ m ≤ i)]
    · rcases ht with ⟨_, rfl⟩ | ⟨h1, rfl⟩
      · omega
      · obtain rfl : i = m := by omega
        rw [ite_eq_left le_rfl]
        have hpred := hn (m - 1) (by omega)
        have hmul := (isZeckendorfSeq_zeckendorfSeq n).mul_succ_eq_zero (m - 1)
        rw [hpred, h1, show m - 1 + 1 = m by omega, one_mul] at hmul
        exact hmul
  · rintro ⟨x, hx, rfl⟩
    rw [mem_zeckendorfZeroPrefix_iff_zeckendorfSeq] at hx
    let a := prefixSeq b + zeckendorfSeq x
    have ha_valid : IsZeckendorfSeq a := by
      rw [isZeckendorfSeq_def]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [Finsupp.add_apply, prefixSeq_apply]
        by_cases him : i < m
        · rw [ite_eq_left him, hx i (lt_of_lt_of_le him hmt), add_zero]
          exact hb.getElem_le_one him
        · rw [ite_eq_right him, zero_add]
          exact (isZeckendorfSeq_zeckendorfSeq x).le_one i
      · rw [Finsupp.add_apply, Finsupp.add_apply, prefixSeq_apply, prefixSeq_apply]
        rcases lt_trichotomy (i + 1) m with hilt | hieq | higt
        · rw [ite_eq_left (by omega : i < m), ite_eq_left hilt,
            hx i (by omega), hx (i + 1) (by omega), add_zero, add_zero]
          exact hb.mul_succ_eq_zero hilt
        · rw [ite_eq_left (by omega : i < m), ite_eq_right (by omega : ¬ i + 1 < m),
            hx i (by omega), add_zero, zero_add, show i + 1 = m by omega,
            show i = m - 1 by omega]
          rcases ht with ⟨h0, _⟩ | ⟨_, rfl⟩
          · rw [h0, zero_mul]
          · rw [hx m (Nat.lt_succ_self m), mul_zero]
        · rw [ite_eq_right (by omega : ¬ i < m), ite_eq_right (by omega : ¬ i + 1 < m),
            zero_add, zero_add]
          exact (isZeckendorfSeq_zeckendorfSeq x).mul_succ_eq_zero i
    have ha_sum : a.sum (fun i c ↦ c * fib (i + 2)) = s + x := by
      dsimp only [a]
      rw [Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        sum_prefixSeq_mul_fib, sum_zeckendorfSeq_mul_fib]
    have hseq_eq : zeckendorfSeq (s + x) = a :=
      (zeckendorf_existsUnique_seq (s + x)).unique
        ⟨isZeckendorfSeq_zeckendorfSeq (s + x), sum_zeckendorfSeq_mul_fib (s + x)⟩
        ⟨ha_valid, ha_sum⟩
    intro i hi
    rw [hseq_eq]
    dsimp only [a]
    rw [Finsupp.add_apply, prefixSeq_apply, ite_eq_left hi, hx i (lt_of_lt_of_le hi hmt), add_zero]

/-! ### 2. Prefix set decompositions and Dekking's characterization of `R_b` -/

/-- Prefix decomposition when `b` ends in `0`: `zeckendorfPrefixSet b` equals
`{s + x : x ∈ zeckendorfZeroPrefix b.length}` where
`s = ∑ i ∈ Finset.range b.length, b[i]! * fib (i + 2)`. -/
theorem zeckendorfPrefixSet_eq_add_zeckendorfZeroPrefix_of_last_eq_zero {b : List ℕ}
    (hb : IsNoAdjacentOnes b) (hm : 0 < b.length) (h0 : b[b.length - 1]! = 0) :
    zeckendorfPrefixSet b =
      {n : ℕ | ∃ x ∈ zeckendorfZeroPrefix b.length,
        n = (∑ i ∈ Finset.range b.length, b[i]! * fib (i + 2)) + x} :=
  zeckendorfPrefixSet_eq_add_zeckendorfZeroPrefix_aux hb hm (Or.inl ⟨h0, rfl⟩)

/-- Prefix decomposition when `b` ends in `1`: `zeckendorfPrefixSet b` equals
`{s + x : x ∈ zeckendorfZeroPrefix (b.length + 1)}` where
`s = ∑ i ∈ Finset.range b.length, b[i]! * fib (i + 2)`. -/
theorem zeckendorfPrefixSet_eq_add_zeckendorfZeroPrefix_of_last_eq_one {b : List ℕ}
    (hb : IsNoAdjacentOnes b) (hm : 0 < b.length) (h1 : b[b.length - 1]! = 1) :
    zeckendorfPrefixSet b =
      {n : ℕ | ∃ x ∈ zeckendorfZeroPrefix (b.length + 1),
        n = (∑ i ∈ Finset.range b.length, b[i]! * fib (i + 2)) + x} :=
  zeckendorfPrefixSet_eq_add_zeckendorfZeroPrefix_aux hb hm (Or.inr ⟨h1, rfl⟩)

private lemma sum_range_eq_sum_range_sub_one_of_last_eq_zero {b : List ℕ}
    (hm : 0 < b.length) (h0 : b[b.length - 1]! = 0) :
    (∑ i ∈ Finset.range b.length, (b[i]! : ℤ) * fib (i + 2)) =
      ∑ i ∈ Finset.range (b.length - 1), (b[i]! : ℤ) * fib (i + 2) := by
  have hm_eq : b.length = (b.length - 1) + 1 := by omega
  conv_lhs => rw [hm_eq, Finset.sum_range_succ]
  rw [h0, Nat.cast_zero, zero_mul, add_zero]

/-- **Dekking's characterization** (`b[m - 1]! = 0` case): if `b` is a nonempty
valid Zeckendorf prefix word ending in `0`, then `zeckendorfPrefixSet b` is the generalized Beatty
set `{n : ℕ | ∃ k ≥ 1, (n : ℤ) = (fib m : ℤ) * ⌊(k : ℝ) * φ⌋ + (fib (m - 1) : ℤ) * k + γ_b}`.
-/
theorem dekking_zeckendorfPrefixSet_of_last_eq_zero {b : List ℕ} (hb : IsNoAdjacentOnes b)
    (hm : 0 < b.length) (h0 : b[b.length - 1]! = 0) :
    zeckendorfPrefixSet b =
      {n : ℕ | ∃ k ≥ (1 : ℕ),
        (n : ℤ) = (fib b.length : ℤ) * ⌊(k : ℝ) * Real.goldenRatio⌋ +
          (fib (b.length - 1) : ℤ) * k + dekkingGamma b} := by
  rw [zeckendorfPrefixSet_eq_add_zeckendorfZeroPrefix_of_last_eq_zero hb hm h0]
  ext n
  simp only [Set.mem_ofPred_eq, zeckendorfZeroPrefix_eq hm]
  have hs_cast :
      ((∑ i ∈ Finset.range b.length, b[i]! * fib (i + 2) : ℕ) : ℤ) =
        ∑ i ∈ Finset.range (b.length - 1), (b[i]! : ℤ) * fib (i + 2) := by
    push_cast
    exact sum_range_eq_sum_range_sub_one_of_last_eq_zero hm h0
  have hgamma := dekkingGamma_of_last_eq_zero h0
  constructor
  · rintro ⟨x, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨k, hk, ?_⟩
    have hle := fib_add_one_le_floor_mul_goldenRatio_fib hk hm
    have hfl : (⌊(k : ℝ) * Real.goldenRatio⌋₊ : ℤ) = ⌊(k : ℝ) * Real.goldenRatio⌋ :=
      Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg k) Real.goldenRatio_pos.le)
    rw [Nat.cast_add, hs_cast, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hfl,
      hgamma]
    ring
  · rintro ⟨k, hk, hn⟩
    refine ⟨⌊(k : ℝ) * Real.goldenRatio⌋₊ * fib b.length + k * fib (b.length - 1) -
      fib (b.length + 1), ⟨k, hk, rfl⟩, ?_⟩
    have hle := fib_add_one_le_floor_mul_goldenRatio_fib hk hm
    have hfl : (⌊(k : ℝ) * Real.goldenRatio⌋₊ : ℤ) = ⌊(k : ℝ) * Real.goldenRatio⌋ :=
      Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg k) Real.goldenRatio_pos.le)
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_add, hs_cast, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hfl]
    rw [hn, hgamma]
    ring

/-- **Dekking's characterization** (`b[m - 1]! = 1` case): if `b` is a nonempty
valid Zeckendorf prefix word ending in `1`, then `zeckendorfPrefixSet b` is the generalized Beatty
set `{n : ℕ | ∃ k ≥ 1, (n : ℤ) = (fib (m + 1) : ℤ) * ⌊(k : ℝ) * φ⌋ + (fib m : ℤ) * k + γ_b}`.
-/
theorem dekking_zeckendorfPrefixSet_of_last_eq_one {b : List ℕ} (hb : IsNoAdjacentOnes b)
    (hm : 0 < b.length) (h1 : b[b.length - 1]! = 1) :
    zeckendorfPrefixSet b =
      {n : ℕ | ∃ k ≥ (1 : ℕ),
        (n : ℤ) = (fib (b.length + 1) : ℤ) * ⌊(k : ℝ) * Real.goldenRatio⌋ +
          (fib b.length : ℤ) * k + dekkingGamma b} := by
  rw [zeckendorfPrefixSet_eq_add_zeckendorfZeroPrefix_of_last_eq_one hb hm h1]
  ext n
  simp only [Set.mem_ofPred_eq, zeckendorfZeroPrefix_eq (by omega : 1 ≤ b.length + 1),
    Nat.add_sub_cancel]
  have hs_cast :
      ((∑ i ∈ Finset.range b.length, b[i]! * fib (i + 2) : ℕ) : ℤ) =
        ∑ i ∈ Finset.range b.length, (b[i]! : ℤ) * fib (i + 2) := by
    push_cast
    rfl
  have hgamma := dekkingGamma_of_last_ne_zero (by omega : b[b.length - 1]! ≠ 0)
  constructor
  · rintro ⟨x, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨k, hk, ?_⟩
    have hle := fib_add_one_le_floor_mul_goldenRatio_fib hk (by omega : 1 ≤ b.length + 1)
    rw [Nat.add_sub_cancel] at hle
    have hfl : (⌊(k : ℝ) * Real.goldenRatio⌋₊ : ℤ) = ⌊(k : ℝ) * Real.goldenRatio⌋ :=
      Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg k) Real.goldenRatio_pos.le)
    rw [Nat.cast_add, hs_cast, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hfl,
      hgamma]
    ring
  · rintro ⟨k, hk, hn⟩
    refine ⟨⌊(k : ℝ) * Real.goldenRatio⌋₊ * fib (b.length + 1) + k * fib b.length -
      fib (b.length + 1 + 1), ⟨k, hk, rfl⟩, ?_⟩
    have hle := fib_add_one_le_floor_mul_goldenRatio_fib hk (by omega : 1 ≤ b.length + 1)
    rw [Nat.add_sub_cancel] at hle
    have hfl : (⌊(k : ℝ) * Real.goldenRatio⌋₊ : ℤ) = ⌊(k : ℝ) * Real.goldenRatio⌋ :=
      Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg k) Real.goldenRatio_pos.le)
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_add, hs_cast, Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hfl]
    rw [hn, hgamma]
    ring

/-- **Dekking's characterization**: for any nonempty valid Zeckendorf prefix word `b`,
`zeckendorfPrefixSet b` is the generalized Beatty sequence determined by the length of `b`,
its last digit `b[b.length - 1]!`, and `dekkingGamma b`. -/
theorem dekking_zeckendorfPrefixSet {b : List ℕ} (hb : IsNoAdjacentOnes b)
    (hm : 0 < b.length) :
    zeckendorfPrefixSet b =
      if b[b.length - 1]! = 0 then
        {n : ℕ | ∃ k ≥ (1 : ℕ),
          (n : ℤ) = (fib b.length : ℤ) * ⌊(k : ℝ) * Real.goldenRatio⌋ +
            (fib (b.length - 1) : ℤ) * k + dekkingGamma b}
      else
        {n : ℕ | ∃ k ≥ (1 : ℕ),
          (n : ℤ) = (fib (b.length + 1) : ℤ) * ⌊(k : ℝ) * Real.goldenRatio⌋ +
            (fib b.length : ℤ) * k + dekkingGamma b} := by
  rcases hb.getElem_eq_zero_or_one (Nat.sub_lt hm Nat.zero_lt_one) with h0 | h1
  · rw [ite_eq_left h0]
    exact dekking_zeckendorfPrefixSet_of_last_eq_zero hb hm h0
  · rw [ite_eq_right (by omega)]
    exact dekking_zeckendorfPrefixSet_of_last_eq_one hb hm h1

/-! ### 3. Alternating `00`-block identity for `γ_b` -/

private lemma dekking_gamma_nat_aux {b : List ℕ} (hb : IsNoAdjacentOnes b) (hm : 0 < b.length) :
    1 + (∑ k ∈ (Finset.Ioo 0 b.length).filter (fun k ↦ b[k - 1]! = 0 ∧ b[k]! = 0), fib k) +
        (∑ i ∈ Finset.range b.length, b[i]! * fib (i + 2)) =
      if b[b.length - 1]! = 0 then fib (b.length + 1) else fib (b.length + 2) := by
  induction b using List.reverseRecOn with
  | nil => simp at hm
  | append_singleton b d ih =>
    rw [isNoAdjacentOnes_append_singleton_iff] at hb
    rcases hb with ⟨hb', hd, hlast⟩
    rcases Nat.eq_zero_or_pos b.length with hb0 | hbpos
    · obtain rfl : b = [] := List.length_eq_zero_iff.mp hb0
      simp only [List.nil_append, List.length_singleton, Nat.sub_self, Finset.range_one,
        Finset.sum_singleton]
      have hIoo : Finset.Ioo 0 1 = ∅ := by ext k; simp; omega
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
      · simp [hIoo]
      · simp [hIoo, show fib 3 = 2 from rfl]
    · set m := b.length
      have ih' := ih hb' hbpos
      have hlen : (b ++ [d]).length = m + 1 := by simp [m]
      have hlast_val : (b ++ [d])[(b ++ [d]).length - 1]! = d := by
        rw [hlen, Nat.add_sub_cancel]
        exact getElem!_append_singleton_self b d
      have hsumY :
          (∑ i ∈ Finset.range (b ++ [d]).length, (b ++ [d])[i]! * fib (i + 2)) =
            (∑ i ∈ Finset.range m, b[i]! * fib (i + 2)) + d * fib (m + 2) := by
        rw [hlen, Finset.sum_range_succ, getElem!_append_singleton_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [getElem!_append_singleton_of_lt (Finset.mem_range.mp hi)]
      let T := (Finset.Ioo 0 m).filter (fun k ↦ b[k - 1]! = 0 ∧ b[k]! = 0)
      let T' := (Finset.Ioo 0 (b ++ [d]).length).filter
        (fun k ↦ (b ++ [d])[k - 1]! = 0 ∧ (b ++ [d])[k]! = 0)
      have hT_sub : ∀ k ∈ Finset.Ioo 0 m,
          ((b ++ [d])[k - 1]! = 0 ∧ (b ++ [d])[k]! = 0) ↔ (b[k - 1]! = 0 ∧ b[k]! = 0) := by
        intro k hk
        rw [Finset.mem_Ioo] at hk
        rw [getElem!_append_singleton_of_lt (by omega), getElem!_append_singleton_of_lt hk.2]
      have hT_last :
          ((b ++ [d])[m - 1]! = 0 ∧ (b ++ [d])[m]! = 0) ↔ (b[m - 1]! = 0 ∧ d = 0) := by
        rw [getElem!_append_singleton_of_lt (Nat.sub_lt hbpos zero_lt_one),
          getElem!_append_singleton_self]
      have hsumX :
          (∑ k ∈ T', fib k) =
            if b[m - 1]! = 0 ∧ d = 0 then fib m + ∑ k ∈ T, fib k else ∑ k ∈ T, fib k := by
        by_cases h00 : b[m - 1]! = 0 ∧ d = 0
        · rw [ite_eq_left h00]
          have hT'_eq : T' = insert m T := by
            ext k
            simp only [T', T, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert, hlen]
            constructor
            · rintro ⟨⟨hk0, hkm⟩, hk1, hk2⟩
              rcases (by omega : k = m ∨ k < m) with rfl | hlt
              · exact Or.inl rfl
              · right
                have hsub := (hT_sub k (Finset.mem_Ioo.mpr ⟨hk0, hlt⟩)).mp ⟨hk1, hk2⟩
                exact ⟨⟨hk0, hlt⟩, hsub⟩
            · rintro (rfl | ⟨hk, hsub⟩)
              · exact ⟨⟨hbpos, Nat.lt_succ_self m⟩, hT_last.mpr h00⟩
              · exact ⟨⟨hk.1, Nat.lt_succ_of_lt hk.2⟩, (hT_sub k (Finset.mem_Ioo.mpr hk)).mpr hsub⟩
          have hm_not : m ∉ T := by
            simp [T]
          rw [hT'_eq, Finset.sum_insert hm_not]
        · rw [ite_eq_right h00]
          have hT'_eq : T' = T := by
            ext k
            simp only [T', T, Finset.mem_filter, Finset.mem_Ioo, hlen]
            constructor
            · rintro ⟨⟨hk0, hkm⟩, hk1, hk2⟩
              rcases (by omega : k = m ∨ k < m) with rfl | hlt
              · exact False.elim (h00 (hT_last.mp ⟨hk1, hk2⟩))
              · exact ⟨⟨hk0, hlt⟩, (hT_sub k (Finset.mem_Ioo.mpr ⟨hk0, hlt⟩)).mp ⟨hk1, hk2⟩⟩
            · rintro ⟨hk, hsub⟩
              exact ⟨⟨hk.1, Nat.lt_succ_of_lt hk.2⟩, (hT_sub k (Finset.mem_Ioo.mpr hk)).mpr hsub⟩
          rw [hT'_eq]
      change 1 + ∑ k ∈ T', fib k +
          ∑ i ∈ Finset.range (b ++ [d]).length, (b ++ [d])[i]! * fib (i + 2) =
        if (b ++ [d])[(b ++ [d]).length - 1]! = 0 then fib ((b ++ [d]).length + 1)
        else fib ((b ++ [d]).length + 2)
      rw [hsumX, hsumY, hlast_val, hlen]
      have hlast' := hlast hbpos
      have hbm : b[m - 1]! = 0 ∨ b[m - 1]! = 1 :=
        hb'.getElem_eq_zero_or_one (Nat.sub_lt hbpos zero_lt_one)
      change 1 + ∑ k ∈ T, fib k + ∑ i ∈ Finset.range m, b[i]! * fib (i + 2) =
        if b[m - 1]! = 0 then fib (m + 1) else fib (m + 2) at ih'
      rcases hbm with hb0 | hb1 <;> rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
      · rw [ite_eq_left ⟨hb0, rfl⟩, ite_eq_left rfl, zero_mul, add_zero,
          show m + 1 + 1 = m + 2 from rfl]
        rw [ite_eq_left hb0] at ih'
        have hfib : fib (m + 2) = fib m + fib (m + 1) := fib_add_two
        omega
      · rw [ite_eq_right (by omega : ¬ (b[m - 1]! = 0 ∧ 1 = 0)),
          ite_eq_right (by omega : ¬ (1 = 0)), one_mul, show m + 1 + 2 = m + 3 from rfl]
        rw [ite_eq_left hb0] at ih'
        have hfib : fib (m + 3) = fib (m + 1) + fib (m + 2) := fib_add_two
        omega
      · rw [ite_eq_right (by omega : ¬ (b[m - 1]! = 0 ∧ 0 = 0)), ite_eq_left rfl,
          zero_mul, add_zero, show m + 1 + 1 = m + 2 from rfl]
        rw [ite_eq_right (by omega : b[m - 1]! ≠ 0)] at ih'
        exact ih'
      · change b[m - 1]! * 1 = 0 at hlast'
        omega

/-- **Dekking's alternating identity**: for every nonempty valid Zeckendorf prefix word `b` of
length `m`, `1 + ∑_{k ∈ T₀₀} F_k = -γ_b`, where `T₀₀ = {0 < k < m : b[k - 1]! = 0 ∧ b[k]! = 0}`.
-/
theorem dekking_gamma_identity {b : List ℕ} (hb : IsNoAdjacentOnes b) (hm : 0 < b.length) :
    (1 : ℤ) +
        ∑ k ∈ (Finset.Ioo 0 b.length).filter (fun k ↦ b[k - 1]! = 0 ∧ b[k]! = 0),
          (fib k : ℤ) =
      -dekkingGamma b := by
  have hnat := congrArg (Nat.cast (R := ℤ)) (dekking_gamma_nat_aux hb hm)
  push_cast at hnat
  rcases hb.getElem_eq_zero_or_one (Nat.sub_lt hm Nat.zero_lt_one) with h0 | h1
  · rw [ite_eq_left h0] at hnat
    rw [dekkingGamma_of_last_eq_zero h0, ← sum_range_eq_sum_range_sub_one_of_last_eq_zero hm h0]
    omega
  · rw [ite_eq_right (by omega)] at hnat
    rw [dekkingGamma_of_last_ne_zero (by omega)]
    omega

/-! ### 4. Non-degenerate concrete witness -/

/-- Non-degenerate witness on `b = [0, 0, 1, 0]` confirming `IsNoAdjacentOnes b`, `0 < b.length`,
`dekkingGamma b = -2`, and the alternating `00`-block identity `1 + ∑_{k ∈ T₀₀} F_k = -γ_b`. -/
theorem dekking_witness_zero_zero_one_zero :
    let b : List ℕ := [0, 0, 1, 0]
    IsNoAdjacentOnes b ∧
      0 < b.length ∧
      dekkingGamma b = -2 ∧
      (1 : ℤ) +
          ∑ k ∈ (Finset.Ioo 0 b.length).filter (fun k ↦ b[k - 1]! = 0 ∧ b[k]! = 0),
            (fib k : ℤ) =
        -dekkingGamma b := by
  intro b
  have hb : IsNoAdjacentOnes b := by
    rw [isNoAdjacentOnes_def]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [b, List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · intro i hi
      simp only [b, List.length_cons, List.length_nil] at hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  have hm : 0 < b.length := by decide
  have hgamma : dekkingGamma b = -2 := by
    rw [dekkingGamma_of_last_eq_zero (by decide)]
    decide
  exact ⟨hb, hm, hgamma, dekking_gamma_identity hb hm⟩

end Papers.arxiv_2507_06162

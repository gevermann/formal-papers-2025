module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbora Batíková, Tomáš J. Kepka,
   Petr C. Němec, "Size-minimal combinatorial designs of staircase type", arXiv:2503.14373,
   https://arxiv.org/abs/2503.14373. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_14373/README.md.
-/

public import Papers.arxiv_2503_14373.Consequences

import Mathlib.Data.List.TFAE
import Mathlib.Tactic

/-!
# Section 6: Preparatory Results on the Intervals `I_k` and `J_k`

This module formalizes Section 6 (interval partition properties of `I k` and `J k`, Lemmas 6.1 and
6.2, Proposition 6.3, Example 6.4, Lemmas 6.5 and 6.6, Proposition 6.7 including disproof and
repair of the `\le` → `\ge` typo in `(i)`, and Example 6.8 including the `60` → `66` correction at
`k = 8`) of Barbora Batíková, Tomáš J. Kepka, and Petr C. Němec, *Size-minimal combinatorial
designs of staircase type* (`arXiv:2503.14373`, Math. Slovaca 76 (2026), 291–301).

## Main declarations

- `Papers.arxiv_2503_14373.card_I`, `Papers.arxiv_2503_14373.card_J`,
  `Papers.arxiv_2503_14373.disjoint_I_I`, `Papers.arxiv_2503_14373.disjoint_J_J`,
  `Papers.arxiv_2503_14373.disjoint_I_J`,
  `Papers.arxiv_2503_14373.pos_iff_mem_iUnion_I_or_J`: partition and ordering properties of
  `I k` and `J k`.
- `Papers.arxiv_2503_14373.min_delta_on_I`: Lemma 6.1.
- `Papers.arxiv_2503_14373.lemma6_2_tfae`: Lemma 6.2.
- `Papers.arxiv_2503_14373.prop6_3_i`, `Papers.arxiv_2503_14373.prop6_3_ii`,
  `Papers.arxiv_2503_14373.example6_4`: Proposition 6.3 and Example 6.4.
- `Papers.arxiv_2503_14373.min_delta_on_J`: Lemma 6.5.
- `Papers.arxiv_2503_14373.lemma6_6_tfae`: Lemma 6.6.
- `Papers.arxiv_2503_14373.prop6_7_i_counterexample`,
  `Papers.arxiv_2503_14373.prop6_7_i_literal_false`,
  `Papers.arxiv_2503_14373.prop6_7_i`, `Papers.arxiv_2503_14373.prop6_7_ii`,
  `Papers.arxiv_2503_14373.example6_8`: Proposition 6.7 and Example 6.8.

## Source correspondence

- `main.tex`, Section 6 (`main.tex:300-344`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14373

/-! ### 1. Partition and Order Properties of `I k` and `J k` (`main.tex:300`) -/

/-- For `k ≥ 1`, `|I_k| = k` (`main.tex:300`). -/
theorem card_I {k : ℕ} (hk : 1 ≤ k) : (I k).card = k := by
  have hk2 : k ≤ k ^ 2 := by nlinarith
  rw [I_def, ite_eq_right (by omega), Nat.card_Icc]
  omega

/-- For `k ≥ 1`, `|J_k| = k` (`main.tex:300`). -/
theorem card_J {k : ℕ} (hk : 1 ≤ k) : (J k).card = k := by
  rw [J_def, ite_eq_right (by omega), Nat.card_Icc]
  omega

/-- Elementwise order `I_k < J_k` (`main.tex:300`). -/
theorem lt_of_mem_I_of_mem_J {k a b : ℕ} (ha : a ∈ I k) (hb : b ∈ J k) : a < b := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp at ha
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    rw [mem_I_iff hk] at ha
    rw [mem_J_iff hk] at hb
    omega

/-- Elementwise order `J_k < I_{k+1}` (`main.tex:300`). -/
theorem lt_of_mem_J_of_mem_I_succ {k a b : ℕ} (ha : a ∈ J k) (hb : b ∈ I (k + 1)) : a < b := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp at ha
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    rw [mem_J_iff hk] at ha
    rw [mem_I_iff (show 0 < k + 1 by omega)] at hb
    have hlow : (k + 1) ^ 2 - (k + 1) + 1 = k ^ 2 + k + 1 := by
      have h1 : k + 1 ≤ (k + 1) ^ 2 := by nlinarith
      zify [h1]
      ring
    omega

/-- Elementwise order `I_{k₁} < I_{k₂}` for `k₁ < k₂` (`main.tex:300`). -/
theorem lt_of_mem_I_of_lt {k₁ k₂ a b : ℕ} (hlt : k₁ < k₂) (ha : a ∈ I k₁) (hb : b ∈ I k₂) :
    a < b := by
  rcases eq_or_ne k₁ 0 with rfl | hk₁0
  · simp at ha
  · have hk₁ : 0 < k₁ := Nat.pos_of_ne_zero hk₁0
    have hk₂ : 0 < k₂ := by omega
    rw [mem_I_iff hk₁] at ha
    rw [mem_I_iff hk₂] at hb
    have hstep : k₁ ^ 2 < k₂ ^ 2 - k₂ + 1 := by
      have hk₂_ge : k₁ + 1 ≤ k₂ := hlt
      have hk₂_sq : k₂ ≤ k₂ ^ 2 := by nlinarith
      zify [hk₂_sq]
      nlinarith
    omega

/-- Elementwise order `J_{k₁} < J_{k₂}` for `k₁ < k₂` (`main.tex:300`). -/
theorem lt_of_mem_J_of_lt {k₁ k₂ a b : ℕ} (hlt : k₁ < k₂) (ha : a ∈ J k₁) (hb : b ∈ J k₂) :
    a < b := by
  rcases eq_or_ne k₁ 0 with rfl | hk₁0
  · simp at ha
  · have hk₁ : 0 < k₁ := Nat.pos_of_ne_zero hk₁0
    have hk₂ : 0 < k₂ := by omega
    rw [mem_J_iff hk₁] at ha
    rw [mem_J_iff hk₂] at hb
    have hstep : k₁ ^ 2 + k₁ < k₂ ^ 2 + 1 := by nlinarith
    omega

/-- Pairwise disjointness `Disjoint (I k₁) (I k₂)` for `k₁ ≠ k₂` (`main.tex:300`). -/
theorem disjoint_I_I {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) : Disjoint (I k₁) (I k₂) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (lt_of_mem_I_of_lt hlt ha₁ ha₂).ne rfl
  · exact hne rfl
  · exact (lt_of_mem_I_of_lt hgt ha₂ ha₁).ne rfl

/-- Pairwise disjointness `Disjoint (J k₁) (J k₂)` for `k₁ ≠ k₂` (`main.tex:300`). -/
theorem disjoint_J_J {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) : Disjoint (J k₁) (J k₂) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (lt_of_mem_J_of_lt hlt ha₁ ha₂).ne rfl
  · exact hne rfl
  · exact (lt_of_mem_J_of_lt hgt ha₂ ha₁).ne rfl

/-- Mutual disjointness `Disjoint (I k₁) (J k₂)` for all `k₁, k₂` (`main.tex:300`). -/
theorem disjoint_I_J (k₁ k₂ : ℕ) : Disjoint (I k₁) (J k₂) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  rcases eq_or_ne k₁ 0 with rfl | hk₁0
  · simp at ha₁
  rcases eq_or_ne k₂ 0 with rfl | hk₂0
  · simp at ha₂
  have hk₁ : 0 < k₁ := Nat.pos_of_ne_zero hk₁0
  have hk₂ : 0 < k₂ := Nat.pos_of_ne_zero hk₂0
  rw [mem_I_iff hk₁] at ha₁
  rw [mem_J_iff hk₂] at ha₂
  rcases le_or_gt k₁ k₂ with hle | hgt
  · have hsq : k₁ ^ 2 ≤ k₂ ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · have hk_succ : k₂ + 1 ≤ k₁ := hgt
    have hk₁_sq : k₁ ≤ k₁ ^ 2 := by nlinarith
    have hgap : k₂ ^ 2 + k₂ < k₁ ^ 2 - k₁ + 1 := by
      zify [hk₁_sq]
      nlinarith
    omega

/-- Existence and uniqueness of the block index `k ≥ 1` with `n ∈ I k ∨ n ∈ J k`
(`main.tex:300, 390`). -/
theorem existsUnique_mem_I_or_J {n : ℕ} (hn : 0 < n) :
    ∃! k : ℕ, 1 ≤ k ∧ (n ∈ I k ∨ n ∈ J k) := by
  set m := n.sqrt
  have hm1 : 1 ≤ m := Nat.le_sqrt.mpr hn
  have hm_lo : m ^ 2 ≤ n := by
    rw [sq]
    exact Nat.sqrt_le n
  have hm_hi : n < (m + 1) ^ 2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt n
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (n ∈ I k ∨ n ∈ J k) := by
    rcases eq_or_lt_of_le hm_lo with hm_eq | hgt_sq
    · refine ⟨m, hm1, Or.inl ?_⟩
      rw [mem_I_iff hm1, ← hm_eq]
      have hm_sq : m ≤ m ^ 2 := by nlinarith
      omega
    · rcases le_or_gt n (m ^ 2 + m) with hle_mid | hgt_mid
      · refine ⟨m, hm1, Or.inr ?_⟩
        rw [mem_J_iff hm1]
        omega
      · refine ⟨m + 1, by omega, Or.inl ?_⟩
        rw [mem_I_iff (show 0 < m + 1 by omega)]
        have hm1_sq : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
        have hlow : (m + 1) ^ 2 - (m + 1) + 1 = m ^ 2 + m + 1 := by
          zify [hm1_sq]
          ring
        have htop : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
        omega
  obtain ⟨k, hk, hmem⟩ := hex
  refine ⟨k, ⟨hk, hmem⟩, fun k' ⟨hk', hmem'⟩ ↦ ?_⟩
  by_contra hne
  rcases hmem with haI | haJ
  · rcases hmem' with hbI | hbJ
    · exact Finset.disjoint_left.mp (disjoint_I_I (Ne.symm hne)) haI hbI
    · exact Finset.disjoint_left.mp (disjoint_I_J k k') haI hbJ
  · rcases hmem' with hbI | hbJ
    · exact Finset.disjoint_left.mp (disjoint_I_J k' k) hbI haJ
    · exact Finset.disjoint_left.mp (disjoint_J_J (Ne.symm hne)) haJ hbJ

/-- Covering identity `\N_{>0} = \bigcup_{k \ge 1} I_k \cup \bigcup_{k \ge 1} J_k`
(`main.tex:300`). -/
theorem pos_iff_mem_iUnion_I_or_J {n : ℕ} :
    0 < n ↔ n ∈ (⋃ k ≥ 1, (I k : Set ℕ)) ∪ (⋃ k ≥ 1, (J k : Set ℕ)) := by
  simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe, exists_prop]
  constructor
  · intro hn
    obtain ⟨k, ⟨hk, hIJ⟩, _⟩ := existsUnique_mem_I_or_J hn
    rcases hIJ with hI | hJ
    · exact Or.inl ⟨k, hk, hI⟩
    · exact Or.inr ⟨k, hk, hJ⟩
  · rintro (⟨k, hk, hI⟩ | ⟨k, hk, hJ⟩)
    · rw [mem_I_iff hk] at hI
      omega
    · rw [mem_J_iff hk] at hJ
      omega

/-! ### 2. Lemmas 6.1–6.2, Proposition 6.3, and Example 6.4 (`main.tex:302-322`) -/

/-- Proposition 6.3(i) / Lemma 6.1 lower bound (`main.tex:302, 317`): for `k ≥ 1` and `n ∈ I k`,
`2 * k ≤ delta n`. -/
theorem prop6_3_i {k n : ℕ} (hk : 1 ≤ k) (hn : n ∈ I k) : 2 * k ≤ delta n := by
  rw [mem_I_iff hk] at hn
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hn1 : n = 1 := by omega
    subst hn1
    have hd1 : delta 1 = 2 := (delta_eq_add_one_iff (by norm_num)).mpr (Or.inl rfl)
    omega
  · set j := k - 1
    have hj1 : 1 ≤ j := by omega
    have hkj : k = j + 1 := by omega
    have hjj : j ^ 2 + j < n := by
      have hsq : (j + 1) ^ 2 - (j + 1) + 1 = j ^ 2 + j + 1 := by
        have hle : j + 1 ≤ (j + 1) ^ 2 := by nlinarith
        zify [hle]
        ring
      rw [hkj, hsq] at hn
      omega
    have hlt : delta (j ^ 2 + j) < delta n :=
      (forall_gt_delta_lt_iff (n := j ^ 2 + j) (by positivity)).mpr
        ⟨j, hj1, Or.inr rfl⟩ n hjj
    rw [delta_sq_add_self hj1] at hlt
    omega

/-- Lemma 6.1 (`main.tex:302`): `min { delta n | n ∈ I k } = delta (k ^ 2) = 2 * k`. -/
theorem min_delta_on_I {k : ℕ} (hk : 1 ≤ k) :
    IsLeast (delta '' (I k : Set ℕ)) (2 * k) ∧ delta (k ^ 2) = 2 * k := by
  have hsq_mem : k ^ 2 ∈ I k := by
    rw [mem_I_iff hk]
    have hle : k ≤ k ^ 2 := by nlinarith
    omega
  have hdsq : delta (k ^ 2) = 2 * k := delta_sq hk
  refine ⟨⟨⟨k ^ 2, hsq_mem, hdsq⟩, ?_⟩, hdsq⟩
  rintro d ⟨n, hn, rfl⟩
  exact prop6_3_i hk hn

/-- Equivalence `(i) ↔ (ii)` in Lemma 6.2 (`main.tex:307-308`). -/
theorem lemma6_2_i_iff_ii {k n r s : ℕ} (hk : 1 ≤ k) :
    (n ∈ I k ∧ (r, s) ∈ B n ∧ r + s ≤ 2 * k) ↔
      (n ∈ I k ∧ (r, s) ∈ B n ∧ r + s = 2 * k) := by
  refine ⟨fun ⟨hnI, hB, hle⟩ ↦ ⟨hnI, hB, ?_⟩, fun ⟨hnI, hB, heq⟩ ↦ ⟨hnI, hB, heq.le⟩⟩
  have hdn : 2 * k ≤ delta n := prop6_3_i hk hnI
  have hdrs : delta n ≤ r + s := delta_le_of_mem_B hB
  omega

/-- Equivalence `(ii) ↔ (iii)` in Lemma 6.2 (`main.tex:308-309`). -/
theorem lemma6_2_ii_iff_iii {k n r s : ℕ} (hk : 1 ≤ k) :
    (n ∈ I k ∧ (r, s) ∈ B n ∧ r + s = 2 * k) ↔
      ∃ l : ℕ, l ^ 2 ≤ k - 1 ∧ n = k ^ 2 - l ^ 2 ∧ r = k - l ∧ s = k + l := by
  constructor
  · rintro ⟨hnI, hB, hsum⟩
    rw [mem_I_iff hk] at hnI
    have hpos := pos_of_mem_B hB
    rw [mem_B_iff] at hB
    rcases hB with ⟨hrs, hmul, _⟩
    have hr_le_k : r ≤ k := by omega
    set l := k - r
    have hr_eq : r = k - l := by omega
    have hs_eq : s = k + l := by omega
    have hl_le_k : l ≤ k := by omega
    have hl2_le_k2 : l ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hl_le_k 2
    have hn_eq : n = k ^ 2 - l ^ 2 := by
      have hZ : (n : ℤ) = (k : ℤ) ^ 2 - (l : ℤ) ^ 2 := by
        have hmZ : (r : ℤ) * (s : ℤ) = (n : ℤ) := by exact_mod_cast hmul
        have hrZ : (r : ℤ) = (k : ℤ) - (l : ℤ) := by
          zify [hl_le_k] at hr_eq
          exact hr_eq
        have hsZ : (s : ℤ) = (k : ℤ) + (l : ℤ) := by exact_mod_cast hs_eq
        rw [hrZ, hsZ] at hmZ
        linarith
      zify [hl2_le_k2]
      exact hZ
    have hl_sq : l ^ 2 ≤ k - 1 := by
      have hk_le_k2 : k ≤ k ^ 2 := by nlinarith
      zify [hk, hk_le_k2, hl2_le_k2] at hnI hn_eq ⊢
      linarith
    exact ⟨l, hl_sq, hn_eq, hr_eq, hs_eq⟩
  · rintro ⟨l, hl_sq, rfl, rfl, rfl⟩
    have hl_lt_k : l < k := by
      by_contra hge
      have hk_le_l : k ≤ l := Nat.le_of_not_lt hge
      have hsq : k ^ 2 ≤ l ^ 2 := Nat.pow_le_pow_left hk_le_l 2
      have hk_le_k2 : k ≤ k ^ 2 := by nlinarith
      omega
    have hl2_le_k2 : l ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hl_lt_k.le 2
    have hk_le_k2 : k ≤ k ^ 2 := by nlinarith
    have hmul : (k - l) * (k + l) = k ^ 2 - l ^ 2 := by
      zify [hl_lt_k.le, hl2_le_k2]
      ring
    have hn_lo : k ^ 2 - k + 1 ≤ k ^ 2 - l ^ 2 := by
      zify [hk, hk_le_k2, hl2_le_k2] at hl_sq ⊢
      linarith
    refine ⟨?_, ?_, by omega⟩
    · rw [mem_I_iff hk]
      exact ⟨hn_lo, Nat.sub_le _ _⟩
    · rw [mem_B_iff]
      exact ⟨by omega, hmul, by omega⟩

/-- Lemma 6.2 (`main.tex:306-309`): TFAE for `(i)`, `(ii)`, and `(iii)` on `I k`. -/
theorem lemma6_2_tfae {k n r s : ℕ} (hk : 1 ≤ k) :
    List.TFAE
      [n ∈ I k ∧ (r, s) ∈ B n ∧ r + s ≤ 2 * k,
       n ∈ I k ∧ (r, s) ∈ B n ∧ r + s = 2 * k,
       ∃ l : ℕ, l ^ 2 ≤ k - 1 ∧ n = k ^ 2 - l ^ 2 ∧ r = k - l ∧ s = k + l] := by
  refine List.tfae_of_forall (b := n ∈ I k ∧ (r, s) ∈ B n ∧ r + s = 2 * k) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact lemma6_2_i_iff_ii hk
  · exact Iff.rfl
  · exact (lemma6_2_ii_iff_iii hk).symm

/-- Proposition 6.3(ii) (`main.tex:318`): for `k ≥ 1` and `n ∈ I k`, `delta n = 2 * k` iff
`n = k ^ 2 - l ^ 2` for some `l : ℕ` with `l ^ 2 ≤ k - 1`. -/
theorem prop6_3_ii {k n : ℕ} (hk : 1 ≤ k) (hnI : n ∈ I k) :
    delta n = 2 * k ↔ ∃ l : ℕ, l ^ 2 ≤ k - 1 ∧ n = k ^ 2 - l ^ 2 := by
  have hn_pos : 0 < n := by
    rw [mem_I_iff hk] at hnI
    have hk_le : k ≤ k ^ 2 := by nlinarith
    omega
  constructor
  · intro hd
    obtain ⟨⟨r, s⟩, hB, hsum⟩ := exists_mem_B_delta hn_pos
    rw [hd] at hsum
    obtain ⟨l, hl_sq, hn_eq, _, _⟩ := (lemma6_2_ii_iff_iii hk).mp ⟨hnI, hB, hsum⟩
    exact ⟨l, hl_sq, hn_eq⟩
  · rintro ⟨l, hl_sq, hn_eq⟩
    obtain ⟨_, hB, hsum⟩ :=
      (lemma6_2_ii_iff_iii (r := k - l) (s := k + l) hk).mpr ⟨l, hl_sq, hn_eq, rfl, rfl⟩
    exact le_antisymm (hsum ▸ delta_le_of_mem_B hB) (prop6_3_i hk hnI)

/-- Proposition 6.3(ii) real parenthetical (`main.tex:318`): `l ^ 2 ≤ k - 1` iff
`(l : ℝ) ≤ Real.sqrt ((k : ℝ) - 1)` for `k ≥ 1`. -/
theorem prop6_3_ii_real {k n : ℕ} (hk : 1 ≤ k) (hnI : n ∈ I k) :
    delta n = 2 * k ↔ ∃ l : ℕ, (l : ℝ) ≤ Real.sqrt ((k : ℝ) - 1) ∧ n = k ^ 2 - l ^ 2 := by
  rw [prop6_3_ii hk hnI]
  refine exists_congr fun l ↦ and_congr_left fun _ ↦ ?_
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have hR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [← Real.sqrt_sq (Nat.cast_nonneg l), Real.sqrt_le_sqrt_iff hk_nn]
  constructor
  · intro h
    have hR : ((l ^ 2 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hk] at hR
    simpa using hR
  · intro h
    have hR : ((l ^ 2 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk]
      simpa using h
    exact_mod_cast hR

private lemma filter_I_delta_eq_fast {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    (I k).filter (fun n ↦ delta n = 2 * k) =
      (Finset.Icc (k ^ 2 - k + 1) (k ^ 2)).filter (fun n ↦ deltaFast n = 2 * k) := by
  rw [I_def, ite_eq_right (by omega)]
  refine Finset.filter_congr fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hk_le : k ≤ k ^ 2 := by nlinarith
  have hn1 : 1 ≤ n := by omega
  have hn256 : n ≤ 256 := by nlinarith
  rw [(eps_eq_epsFast_of_le_256 hn1 hn256).2]

/-- Example 6.4 (`main.tex:322`): explicit sets `{ n ∈ I k | delta n = 2 * k }` for
`1 ≤ k ≤ 10`. -/
theorem example6_4 :
    (I 1).filter (fun n ↦ delta n = 2) = {1} ∧
    (I 2).filter (fun n ↦ delta n = 4) = {3, 4} ∧
    (I 3).filter (fun n ↦ delta n = 6) = {8, 9} ∧
    (I 4).filter (fun n ↦ delta n = 8) = {15, 16} ∧
    (I 5).filter (fun n ↦ delta n = 10) = {21, 24, 25} ∧
    (I 6).filter (fun n ↦ delta n = 12) = {32, 35, 36} ∧
    (I 7).filter (fun n ↦ delta n = 14) = {45, 48, 49} ∧
    (I 8).filter (fun n ↦ delta n = 16) = {60, 63, 64} ∧
    (I 9).filter (fun n ↦ delta n = 18) = {77, 80, 81} ∧
    (I 10).filter (fun n ↦ delta n = 20) = {91, 96, 99, 100} := by
  rw [filter_I_delta_eq_fast (k := 1) le_rfl (by norm_num),
    filter_I_delta_eq_fast (k := 2) (by norm_num) (by norm_num),
    filter_I_delta_eq_fast (k := 3) (by norm_num) (by norm_num),
    filter_I_delta_eq_fast (k := 4) (by norm_num) (by norm_num),
    filter_I_delta_eq_fast (k := 5) (by norm_num) (by norm_num),
    filter_I_delta_eq_fast (k := 6) (by norm_num) (by norm_num),
    filter_I_delta_eq_fast (k := 7) (by norm_num) (by norm_num),
    filter_I_delta_eq_fast (k := 8) (by norm_num) (by norm_num),
    filter_I_delta_eq_fast (k := 9) (by norm_num) (by norm_num),
    filter_I_delta_eq_fast (k := 10) (by norm_num) le_rfl]
  decide

/-! ### 3. Lemmas 6.5–6.6, Proposition 6.7, and Example 6.8 (`main.tex:324-344`) -/

/-- Repaired Proposition 6.7(i) / Lemma 6.5 lower bound (`main.tex:324, 339`, correcting `\le`
to `\ge`): for `k ≥ 1` and `n ∈ J k`, `2 * k + 1 ≤ delta n`. -/
theorem prop6_7_i {k n : ℕ} (hk : 1 ≤ k) (hn : n ∈ J k) : 2 * k + 1 ≤ delta n := by
  rw [mem_J_iff hk] at hn
  have hlt : delta (k ^ 2) < delta n :=
    (forall_gt_delta_lt_iff (n := k ^ 2) (by positivity)).mpr
      ⟨k, hk, Or.inl rfl⟩ n (by omega)
  rw [delta_sq hk] at hlt
  omega

/-- Explicit counterexample witness at `k = 2, n = 5` for the literal `\le` typo in
Proposition 6.7(i) (`main.tex:339`): `5 ∈ J 2`, yet `delta 5 = 6 > 5 = 2 * 2 + 1`. -/
theorem prop6_7_i_counterexample :
    ∃ k n : ℕ, 1 ≤ k ∧ n ∈ J k ∧ ¬ (delta n ≤ 2 * k + 1) := by
  refine ⟨2, 5, by norm_num, ?_, ?_⟩
  · rw [mem_J_iff (by norm_num)]
    omega
  · have hd5 : delta 5 = 6 :=
      (delta_eq_add_one_iff (by norm_num)).mpr (Or.inr (isPrimeFast_iff.mp (by decide)))
    omega

/-- Disproof of the literal `\le` statement in Proposition 6.7(i) (`main.tex:339`). -/
theorem prop6_7_i_literal_false :
    ¬ (∀ k n : ℕ, 1 ≤ k → n ∈ J k → delta n ≤ 2 * k + 1) := by
  intro h
  obtain ⟨k, n, hk, hn, hnot⟩ := prop6_7_i_counterexample
  exact hnot (h k n hk hn)

/-- Lemma 6.5 (`main.tex:324`): `min { delta n | n ∈ J k } = delta (k ^ 2 + k) = 2 * k + 1`. -/
theorem min_delta_on_J {k : ℕ} (hk : 1 ≤ k) :
    IsLeast (delta '' (J k : Set ℕ)) (2 * k + 1) ∧ delta (k ^ 2 + k) = 2 * k + 1 := by
  have hmem : k ^ 2 + k ∈ J k := by
    rw [mem_J_iff hk]
    omega
  have hd : delta (k ^ 2 + k) = 2 * k + 1 := delta_sq_add_self hk
  refine ⟨⟨⟨k ^ 2 + k, hmem, hd⟩, ?_⟩, hd⟩
  rintro d ⟨n, hn, rfl⟩
  exact prop6_7_i hk hn

/-- Equivalence `(i) ↔ (ii)` in Lemma 6.6 (`main.tex:329-330`). -/
theorem lemma6_6_i_iff_ii {k n r s : ℕ} (hk : 1 ≤ k) :
    (n ∈ J k ∧ (r, s) ∈ B n ∧ r + s ≤ 2 * k + 1) ↔
      (n ∈ J k ∧ (r, s) ∈ B n ∧ r + s = 2 * k + 1) := by
  refine ⟨fun ⟨hnJ, hB, hle⟩ ↦ ⟨hnJ, hB, ?_⟩, fun ⟨hnJ, hB, heq⟩ ↦ ⟨hnJ, hB, heq.le⟩⟩
  have hdn : 2 * k + 1 ≤ delta n := prop6_7_i hk hnJ
  have hdrs : delta n ≤ r + s := delta_le_of_mem_B hB
  omega

/-- Equivalence `(ii) ↔ (iii)` in Lemma 6.6 (`main.tex:330-331`). -/
theorem lemma6_6_ii_iff_iii {k n r s : ℕ} (hk : 1 ≤ k) :
    (n ∈ J k ∧ (r, s) ∈ B n ∧ r + s = 2 * k + 1) ↔
      ∃ l : ℕ, l ^ 2 + l ≤ k - 1 ∧ n = (k ^ 2 + k) - (l ^ 2 + l) ∧
        r = k - l ∧ s = k + l + 1 := by
  constructor
  · rintro ⟨hnJ, hB, hsum⟩
    rw [mem_J_iff hk] at hnJ
    have hpos := pos_of_mem_B hB
    rw [mem_B_iff] at hB
    rcases hB with ⟨hrs, hmul, _⟩
    have hr_le_k : r ≤ k := by omega
    set l := k - r
    have hr_eq : r = k - l := by omega
    have hs_eq : s = k + l + 1 := by omega
    have hl_le_k : l ≤ k := by omega
    have hl_ll : l ^ 2 + l ≤ k ^ 2 + k := by nlinarith
    have hn_eq : n = (k ^ 2 + k) - (l ^ 2 + l) := by
      have hZ : (n : ℤ) = ((k : ℤ) ^ 2 + k) - ((l : ℤ) ^ 2 + l) := by
        have hmZ : (r : ℤ) * (s : ℤ) = (n : ℤ) := by exact_mod_cast hmul
        have hrZ : (r : ℤ) = (k : ℤ) - (l : ℤ) := by
          zify [hl_le_k] at hr_eq
          exact hr_eq
        have hsZ : (s : ℤ) = (k : ℤ) + (l : ℤ) + 1 := by exact_mod_cast hs_eq
        rw [hrZ, hsZ] at hmZ
        linarith
      zify [hl_ll]
      exact hZ
    have hl_sq : l ^ 2 + l ≤ k - 1 := by
      zify [hk, hl_ll] at hnJ hn_eq ⊢
      linarith
    exact ⟨l, hl_sq, hn_eq, hr_eq, hs_eq⟩
  · rintro ⟨l, hl_sq, rfl, rfl, rfl⟩
    have hl_lt_k : l < k := by
      have hl_le : l ≤ l ^ 2 + l := by nlinarith
      omega
    have hl_ll : l ^ 2 + l ≤ k ^ 2 + k := by nlinarith
    have hmul : (k - l) * (k + l + 1) = (k ^ 2 + k) - (l ^ 2 + l) := by
      zify [hl_lt_k.le, hl_ll]
      ring
    have hn_lo : k ^ 2 + 1 ≤ (k ^ 2 + k) - (l ^ 2 + l) := by
      zify [hk, hl_ll] at hl_sq ⊢
      linarith
    refine ⟨?_, ?_, by omega⟩
    · rw [mem_J_iff hk]
      exact ⟨hn_lo, Nat.sub_le _ _⟩
    · rw [mem_B_iff]
      exact ⟨by omega, hmul, by omega⟩

/-- Lemma 6.6 (`main.tex:328-331`): TFAE for `(i)`, `(ii)`, and `(iii)` on `J k`. -/
theorem lemma6_6_tfae {k n r s : ℕ} (hk : 1 ≤ k) :
    List.TFAE
      [n ∈ J k ∧ (r, s) ∈ B n ∧ r + s ≤ 2 * k + 1,
       n ∈ J k ∧ (r, s) ∈ B n ∧ r + s = 2 * k + 1,
       ∃ l : ℕ, l ^ 2 + l ≤ k - 1 ∧ n = (k ^ 2 + k) - (l ^ 2 + l) ∧
         r = k - l ∧ s = k + l + 1] := by
  refine List.tfae_of_forall (b := n ∈ J k ∧ (r, s) ∈ B n ∧ r + s = 2 * k + 1) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact lemma6_6_i_iff_ii hk
  · exact Iff.rfl
  · exact (lemma6_6_ii_iff_iii hk).symm

/-- Proposition 6.7(ii) (`main.tex:340`): for `k ≥ 1` and `n ∈ J k`, `delta n = 2 * k + 1` iff
`n = (k ^ 2 + k) - (l ^ 2 + l)` for some `l : ℕ` with `l ^ 2 + l ≤ k - 1`. -/
theorem prop6_7_ii {k n : ℕ} (hk : 1 ≤ k) (hnJ : n ∈ J k) :
    delta n = 2 * k + 1 ↔
      ∃ l : ℕ, l ^ 2 + l ≤ k - 1 ∧ n = (k ^ 2 + k) - (l ^ 2 + l) := by
  have hn_pos : 0 < n := by
    rw [mem_J_iff hk] at hnJ
    omega
  constructor
  · intro hd
    obtain ⟨⟨r, s⟩, hB, hsum⟩ := exists_mem_B_delta hn_pos
    rw [hd] at hsum
    obtain ⟨l, hl_sq, hn_eq, _, _⟩ := (lemma6_6_ii_iff_iii hk).mp ⟨hnJ, hB, hsum⟩
    exact ⟨l, hl_sq, hn_eq⟩
  · rintro ⟨l, hl_sq, hn_eq⟩
    obtain ⟨_, hB, hsum⟩ :=
      (lemma6_6_ii_iff_iii (r := k - l) (s := k + l + 1) hk).mpr ⟨l, hl_sq, hn_eq, rfl, rfl⟩
    exact le_antisymm (hsum ▸ delta_le_of_mem_B hB) (prop6_7_i hk hnJ)

/-- Proposition 6.7(ii) real parenthetical (`main.tex:340`): `l ^ 2 + l ≤ k - 1` iff
`(l : ℝ) ≤ (Real.sqrt (4 * k - 3) - 1) / 2` for `k ≥ 1`. -/
theorem prop6_7_ii_real {k n : ℕ} (hk : 1 ≤ k) (hnJ : n ∈ J k) :
    delta n = 2 * k + 1 ↔
      ∃ l : ℕ, (l : ℝ) ≤ (Real.sqrt (4 * (k : ℝ) - 3) - 1) / 2 ∧
        n = (k ^ 2 + k) - (l ^ 2 + l) := by
  rw [prop6_7_ii hk hnJ]
  refine exists_congr fun l ↦ and_congr_left fun _ ↦ ?_
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h4k3_nn : (0 : ℝ) ≤ 4 * (k : ℝ) - 3 := by linarith
  constructor
  · intro h
    have hR : ((l ^ 2 + l : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hk] at hR
    push_cast at hR
    have hsq : (2 * (l : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) - 3 := by linarith
    have hle : 2 * (l : ℝ) + 1 ≤ Real.sqrt (4 * (k : ℝ) - 3) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (l : ℝ) + 1)]
      exact Real.sqrt_le_sqrt hsq
    linarith
  · intro h
    have hle : 2 * (l : ℝ) + 1 ≤ Real.sqrt (4 * (k : ℝ) - 3) := by linarith
    have hsq : (2 * (l : ℝ) + 1) ^ 2 ≤ (Real.sqrt (4 * (k : ℝ) - 3)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hle 2
    rw [Real.sq_sqrt h4k3_nn] at hsq
    have hR : ((l ^ 2 + l : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk]
      push_cast
      linarith
    exact_mod_cast hR

private lemma filter_J_delta_eq_fast {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10) :
    (J k).filter (fun n ↦ delta n = 2 * k + 1) =
      (Finset.Icc (k ^ 2 + 1) (k ^ 2 + k)).filter (fun n ↦ deltaFast n = 2 * k + 1) := by
  rw [J_def, ite_eq_right (by omega)]
  refine Finset.filter_congr fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hn1 : 1 ≤ n := by omega
  have hn256 : n ≤ 256 := by nlinarith
  rw [(eps_eq_epsFast_of_le_256 hn1 hn256).2]

/-- Example 6.8 (`main.tex:344`): explicit sets `{ n ∈ J k | delta n = 2 * k + 1 }` for
`1 ≤ k ≤ 10` (with the `k = 8, l = 2` value corrected from `60` to `66`). -/
theorem example6_8 :
    (J 1).filter (fun n ↦ delta n = 3) = {2} ∧
    (J 2).filter (fun n ↦ delta n = 5) = {6} ∧
    (J 3).filter (fun n ↦ delta n = 7) = {10, 12} ∧
    (J 4).filter (fun n ↦ delta n = 9) = {18, 20} ∧
    (J 5).filter (fun n ↦ delta n = 11) = {28, 30} ∧
    (J 6).filter (fun n ↦ delta n = 13) = {40, 42} ∧
    (J 7).filter (fun n ↦ delta n = 15) = {50, 54, 56} ∧
    (J 8).filter (fun n ↦ delta n = 17) = {66, 70, 72} ∧
    (J 9).filter (fun n ↦ delta n = 19) = {84, 88, 90} ∧
    (J 10).filter (fun n ↦ delta n = 21) = {104, 108, 110} := by
  rw [filter_J_delta_eq_fast (k := 1) le_rfl (by norm_num),
    filter_J_delta_eq_fast (k := 2) (by norm_num) (by norm_num),
    filter_J_delta_eq_fast (k := 3) (by norm_num) (by norm_num),
    filter_J_delta_eq_fast (k := 4) (by norm_num) (by norm_num),
    filter_J_delta_eq_fast (k := 5) (by norm_num) (by norm_num),
    filter_J_delta_eq_fast (k := 6) (by norm_num) (by norm_num),
    filter_J_delta_eq_fast (k := 7) (by norm_num) (by norm_num),
    filter_J_delta_eq_fast (k := 8) (by norm_num) (by norm_num),
    filter_J_delta_eq_fast (k := 9) (by norm_num) (by norm_num),
    filter_J_delta_eq_fast (k := 10) (by norm_num) le_rfl]
  decide

/-- Counterexample witness for the `k = 8, l = 2` typo `60` (for `(8^2 + 8) - (2^2 + 2) = 66`)
in Example 6.8 (`main.tex:344`): `60 ∉ J 8` and `delta 60 = 16 ≠ 17`, whereas `66 ∈ J 8` and
`delta 66 = 17`. -/
theorem example6_8_k8_counterexample :
    60 ∉ J 8 ∧ delta 60 ≠ 17 ∧ 66 ∈ J 8 ∧ delta 66 = 17 := by
  have hd60 : delta 60 = 16 :=
    (eps_and_delta_of_checkEpsCert (n := 60) (e := 6) (by decide)).2
  have hd66 : delta 66 = 17 :=
    (eps_and_delta_of_checkEpsCert (n := 66) (e := 6) (by decide)).2
  refine ⟨?_, by omega, ?_, hd66⟩
  · rw [mem_J_iff (by norm_num)]
    omega
  · rw [mem_J_iff (by norm_num)]
    omega

/-- Disproof of the literal `k = 8` list `{60, 70, 72}` in Example 6.8 (`main.tex:344`). -/
theorem example6_8_k8_literal_60_false :
    (J 8).filter (fun n ↦ delta n = 17) ≠ {60, 70, 72} := by
  rw [example6_8.2.2.2.2.2.2.2.1]
  decide

end Papers.arxiv_2503_14373

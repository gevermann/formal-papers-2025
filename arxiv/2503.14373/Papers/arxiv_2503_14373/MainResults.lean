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

public import Papers.arxiv_2503_14373.Preparatory

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Sections 7 and 8: Concluding Results, Summary Theorem, and Minimal Staircase Designs

This module formalizes Section 7 (Proposition 7.1, Examples 7.2–7.4, Remark 7.5, Example 7.6,
Proposition 7.7, Examples 7.8–7.10, Remark 7.11, and Example 7.12) and Section 8 (Theorem 8.1,
the minimum-size corollary for combinatorial designs of staircase type, Remark 8.2, and
Example 8.3 including the `n = 1` and `n = 1111111` table corrections) of Barbora Batíková,
Tomáš J. Kepka, and Petr C. Němec, *Size-minimal combinatorial designs of staircase type*
(`arXiv:2503.14373`, Math. Slovaca 76 (2026), 291–301).

## Main declarations

- `Papers.arxiv_2503_14373.prop7_1`: Proposition 7.1 (`2 * k ≤ w` on `I k`).
- `Papers.arxiv_2503_14373.example7_2`, `Papers.arxiv_2503_14373.example7_3`,
  `Papers.arxiv_2503_14373.example7_4_i` through `Papers.arxiv_2503_14373.example7_4_iv`:
  explicit minimal staircase decompositions on `I k`.
- `Papers.arxiv_2503_14373.rem7_5_ge_two`, `Papers.arxiv_2503_14373.rem7_5_one`,
  `Papers.arxiv_2503_14373.example7_6_i`, `Papers.arxiv_2503_14373.example7_6_ii`:
  Remark 7.5 and Example 7.6 (`n = k ^ 2` with `t ≥ 2`).
- `Papers.arxiv_2503_14373.prop7_7`: Proposition 7.7 (`2 * k + 1 ≤ w` on `J k`).
- `Papers.arxiv_2503_14373.example7_8`, `Papers.arxiv_2503_14373.example7_9`,
  `Papers.arxiv_2503_14373.example7_10_i`, `Papers.arxiv_2503_14373.example7_10_ii`:
  explicit minimal staircase decompositions on `J k`.
- `Papers.arxiv_2503_14373.rem7_11_one`, `Papers.arxiv_2503_14373.rem7_11_ge_two`,
  `Papers.arxiv_2503_14373.example7_12`: Remark 7.11 and Example 7.12 (`n = k ^ 2 + k` with
  `t ≥ 2`).
- `Papers.arxiv_2503_14373.theorem8_1_i`, `Papers.arxiv_2503_14373.theorem8_1_ii`,
  `Papers.arxiv_2503_14373.theorem8_1_iii`,
  `Papers.arxiv_2503_14373.exists_minimal_staircaseDesign`: Theorem 8.1 and minimal staircase
  combinatorial design existence.
- `Papers.arxiv_2503_14373.rem8_2`, `Papers.arxiv_2503_14373.example8_3_verified`,
  `Papers.arxiv_2503_14373.phi_1_eq_2`, `Papers.arxiv_2503_14373.phi_1111111_eq_2109`,
  `Papers.arxiv_2503_14373.example8_3_counterexample`,
  `Papers.arxiv_2503_14373.example8_3_literal_false`: Remark 8.2 and Example 8.3.

## Source correspondence

- `main.tex`, Section 7 (`main.tex:348-385`).
- `main.tex`, Section 8 (`main.tex:389-411`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14373

/-! ### 0. Staircase Sum Helpers -/

private lemma sum_fin_val :
    ∀ (m : ℕ) (f : ℕ → ℕ), (∑ i : Fin m, f i.1) = ∑ x ∈ Finset.range m, f x
  | 0, _ => rfl
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc, Finset.sum_range_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_val m f]

private lemma two_mul_tri : ∀ m : ℕ, 2 * (m * (m + 1) / 2) = m * (m + 1)
  | 0 => rfl
  | m + 1 => by
    have heq : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [show m + 1 + 1 = m + 2 by omega, heq,
      Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    have ih := two_mul_tri m
    omega

private lemma two_mul_sum_desc :
    ∀ (m k : ℕ), m ≤ k →
      2 * (∑ y ∈ Finset.range m, (k - y)) = m * (2 * k + 1 - m)
  | 0, _, _ => by simp
  | m + 1, k, hmk => by
    rw [Finset.sum_range_succ]
    have ih := two_mul_sum_desc m k (by omega)
    have h1 : m ≤ 2 * k + 1 := by omega
    have h2 : m + 1 ≤ 2 * k + 1 := by omega
    have h3 : m ≤ k := by omega
    zify [h1, h2, h3] at ih ⊢
    linarith

private lemma four_mul_le_add_sq (a b : ℕ) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]

private lemma staircase_sum_le_head_mul {n t : ℕ} {r s : Fin t → ℕ}
    (hrep : IsStaircaseRep n t r s) :
    n ≤ r ⟨0, isStaircaseRep_pos hrep⟩ * ∑ i, s i := by
  have ht := isStaircaseRep_pos hrep
  rcases isStaircaseRep_iff.mp hrep with ⟨_, _, _, hanti, hsum⟩
  calc n = ∑ i, r i * s i := hsum.symm
    _ ≤ ∑ i, r ⟨0, ht⟩ * s i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact Nat.mul_le_mul_right (s i) (hanti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    _ = r ⟨0, ht⟩ * ∑ i, s i := (Finset.mul_sum _ _ _).symm

private lemma staircase_sum_lt_head_mul_of_two_le {n t : ℕ} {r s : Fin t → ℕ}
    (hrep : IsStaircaseRep n t r s) (ht2 : 2 ≤ t) :
    n < r ⟨0, isStaircaseRep_pos hrep⟩ * ∑ i, s i := by
  have ht := isStaircaseRep_pos hrep
  rcases isStaircaseRep_iff.mp hrep with ⟨_, _, hs, hanti, hsum⟩
  calc n = ∑ i, r i * s i := hsum.symm
    _ < ∑ i, r ⟨0, ht⟩ * s i := by
      refine Finset.sum_lt_sum ?_ ⟨⟨1, ht2⟩, Finset.mem_univ _, ?_⟩
      · intro i _
        exact Nat.mul_le_mul_right (s i) (hanti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
      · have hlt : r ⟨1, ht2⟩ < r ⟨0, ht⟩ := hanti (Fin.mk_lt_mk.mpr Nat.one_pos)
        exact Nat.mul_lt_mul_of_pos_right hlt (hs ⟨1, ht2⟩)
    _ = r ⟨0, ht⟩ * ∑ i, s i := (Finset.mul_sum _ _ _).symm

private lemma staircase_t_one_eq {n t : ℕ} {r s : Fin t → ℕ}
    (hrep : IsStaircaseRep n t r s) (ht1 : t = 1) :
    r ⟨0, isStaircaseRep_pos hrep⟩ * s ⟨0, isStaircaseRep_pos hrep⟩ = n ∧
      staircaseWeight (isStaircaseRep_pos hrep) r s =
        r ⟨0, isStaircaseRep_pos hrep⟩ + s ⟨0, isStaircaseRep_pos hrep⟩ := by
  subst ht1
  rcases isStaircaseRep_iff.mp hrep with ⟨_, _, _, _, hsum⟩
  rw [Fin.sum_univ_one] at hsum
  refine ⟨hsum, ?_⟩
  rw [staircaseWeight_def, Fin.sum_univ_one]
  rfl

private lemma strictAnti_vecCons_nil (a : ℕ) :
    StrictAnti (Matrix.vecCons a (![] : Fin 0 → ℕ)) := by
  intro i j hij
  omega

private lemma strictAnti_vecCons_cons {m a b : ℕ} {v : Fin m → ℕ}
    (hab : b < a) (hv : StrictAnti (Matrix.vecCons b v)) :
    StrictAnti (Matrix.vecCons a (Matrix.vecCons b v)) := by
  intro i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · intro h00
      exact absurd h00 (lt_irrefl _)
    · intro _
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
      have hle : Matrix.vecCons b v j' ≤ Matrix.vecCons b v 0 :=
        hv.antitone (Fin.zero_le j')
      simp only [Matrix.cons_val_zero] at hle
      exact lt_of_le_of_lt hle hab
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · intro h0
      exact absurd h0 (Fin.not_lt_zero _)
    · intro hlt
      simp only [Matrix.cons_val_succ]
      exact hv (Fin.succ_lt_succ_iff.mp hlt)

/-! ### 1. Section 7 (First Half): Proposition 7.1, Examples 7.2–7.4, Remark 7.5, Example 7.6 -/

/-- Proposition 7.1 (`main.tex:348`): if `k ≥ 1`, `n ∈ I k` (`k^2 - k + 1 ≤ n ≤ k^2`), and
`(t, r, s)` is a staircase representation of `n`, then `2 * k ≤ r₁ + s₁ + ... + sₜ`. -/
theorem prop7_1 {k n t : ℕ} {r s : Fin t → ℕ} (hk : 1 ≤ k) (hnI : n ∈ I k)
    (hrep : IsStaircaseRep n t r s) :
    2 * k ≤ staircaseWeight (isStaircaseRep_pos hrep) r s := by
  have ht := isStaircaseRep_pos hrep
  have hn_bounds := (mem_I_iff hk).mp hnI
  have hk_le_sq : k ≤ k ^ 2 := by nlinarith
  have hn_pos : 0 < n := by omega
  rcases eq_or_lt_of_le (show 1 ≤ t from ht) with h1 | ht2
  · obtain ⟨hmul, hw⟩ := staircase_t_one_eq hrep h1.symm
    rw [hw]
    have hdvd : r ⟨0, ht⟩ ∣ n := ⟨s ⟨0, ht⟩, hmul.symm⟩
    have hr_pos : 0 < r ⟨0, ht⟩ := (isStaircaseRep_iff.mp hrep).2.1 ⟨0, ht⟩
    have hs_eq : s ⟨0, ht⟩ = n / r ⟨0, ht⟩ := by
      rw [← hmul, Nat.mul_div_cancel_left _ hr_pos]
    rw [hs_eq]
    exact (prop6_3_i hk hnI).trans (delta_le_add_div hn_pos hdvd)
  · have hstrict := staircase_sum_lt_head_mul_of_two_le hrep ht2
    set r₁ := r ⟨0, ht⟩
    set S := ∑ i, s i
    set w := staircaseWeight ht r s
    have h4 : 4 * (r₁ * S) ≤ w ^ 2 := four_mul_le_add_sq r₁ S
    have hw_sq : (2 * k - 1) ^ 2 < w ^ 2 := by
      have h2k1 : 1 ≤ 2 * k := by omega
      zify [hk, hk_le_sq, h2k1] at hn_bounds hstrict h4 ⊢
      linarith
    by_contra hlt_w
    have hw_le : w ≤ 2 * k - 1 := by omega
    have hsq_le : w ^ 2 ≤ (2 * k - 1) ^ 2 := Nat.pow_le_pow_left hw_le 2
    omega

/-- Example 7.2 (`main.tex:356`): for `k ≥ 2` and `k^2 - k + 1 ≤ n ≤ k^2 - 1`, the `2`-step
staircase `r = ![k, n - (k^2 - k)]`, `s = ![k - 1, 1]` represents `n` with minimum weight
`2 * k`. -/
theorem example7_2 {k n : ℕ} (hk : 2 ≤ k) (hlo : k ^ 2 - k + 1 ≤ n) (hhi : n ≤ k ^ 2 - 1) :
    let l := n - (k ^ 2 - k)
    IsStaircaseRep n 2 ![k, l] ![k - 1, 1] ∧
      staircaseWeight Nat.two_pos ![k, l] ![k - 1, 1] = 2 * k := by
  intro l
  have hk_le_sq : k ≤ k ^ 2 := by nlinarith
  have hl_pos : 0 < l := by omega
  have hl_lt_k : l < k := by
    dsimp only [l]
    have hsub : k ^ 2 - k ≤ n := by omega
    zify [hk_le_sq, hsub, show 1 ≤ k ^ 2 by nlinarith] at hlo hhi ⊢
    linarith
  refine ⟨?_, ?_⟩
  · rw [isStaircaseRep_iff]
    refine ⟨Nat.two_pos, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simp
        omega
      · simpa using hl_pos
    · intro i
      fin_cases i
      · simp
        omega
      · simp
    · exact strictAnti_vecCons_cons hl_lt_k (strictAnti_vecCons_nil l)
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      have hmul : k * (k - 1) = k ^ 2 - k := by
        zify [show 1 ≤ k by omega, hk_le_sq]
        ring
      rw [hmul]
      dsimp only [l]
      omega
  · rw [staircaseWeight_def, Fin.sum_univ_two]
    simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- Example 7.3 (`main.tex:358`): general `(j + 1)`-step staircase representation of weight
`2 * k` for `j ≥ 2`, `j^2 + j + 2 ≤ 2 * k`, and `k^2 - k + 1 ≤ n ≤ k^2 - (j^2 + j) / 2`. -/
theorem example7_3 {j k n : ℕ} (hj : 2 ≤ j) (hk : j ^ 2 + j + 2 ≤ 2 * k)
    (hlo : k ^ 2 - k + 1 ≤ n) (hhi : n ≤ k ^ 2 - (j ^ 2 + j) / 2) :
    let l := n - (k ^ 2 - k) + (j - 1) * j / 2
    let r : Fin (j + 1) → ℕ := fun i ↦ if i.1 < j then k - i.1 else l
    let s : Fin (j + 1) → ℕ := fun i ↦ if i.1 = 0 then k - j else 1
    IsStaircaseRep n (j + 1) r s ∧ staircaseWeight (Nat.succ_pos j) r s = 2 * k := by
  intro l r s
  have hj2_even : 2 * ((j - 1) * j / 2) = (j - 1) * j := by
    have h := two_mul_tri (j - 1)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact h
  have hjj_even : 2 * ((j ^ 2 + j) / 2) = j ^ 2 + j := by
    have h := two_mul_tri j
    rw [show j * (j + 1) = j ^ 2 + j by ring] at h
    exact h
  have hk_ge_j2 : j + 2 ≤ k := by nlinarith
  have hk_le_sq : k ≤ k ^ 2 := by nlinarith
  have hjj_le_k2 : (j ^ 2 + j) / 2 ≤ k ^ 2 := by nlinarith
  have hl_bounds : 2 ≤ l ∧ l ≤ k - j := by
    have h2l : 2 * l = 2 * (n - (k ^ 2 - k)) + (j - 1) * j := by
      dsimp only [l]
      omega
    have hn_lo_sub : 1 ≤ n - (k ^ 2 - k) := by omega
    have hj_prod : 2 ≤ (j - 1) * j := by nlinarith [show 1 ≤ j - 1 by omega]
    have h2l_lo : 4 ≤ 2 * l := by omega
    have h2l_hi : 2 * l ≤ 2 * (k - j) := by
      have hk_sub : k ^ 2 - k ≤ n := by omega
      zify [hk_le_sq, hk_sub, hjj_le_k2, show j ≤ k by omega, show 1 ≤ j by omega]
        at h2l hhi hjj_even ⊢
      linarith
    omega
  refine ⟨?_, ?_⟩
  · rw [isStaircaseRep_iff]
    refine ⟨Nat.succ_pos j, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [r]
      split_ifs with hi
      · omega
      · omega
    · intro i
      dsimp only [s]
      split_ifs
      · omega
      · exact Nat.one_pos
    · intro a b hab
      change a.1 < b.1 at hab
      dsimp only [r]
      split_ifs with ha hb hb
      · omega
      · have hbj : b.1 = j := by omega
        omega
      · omega
      · omega
    · have hsum_eq :
          (∑ i : Fin (j + 1), r i * s i) =
            ∑ x ∈ Finset.range (j + 1),
              (if x < j then k - x else l) * (if x = 0 then k - j else 1) :=
        sum_fin_val (j + 1) (fun x ↦
          (if x < j then k - x else l) * (if x = 0 then k - j else 1))
      rw [hsum_eq, Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, show j ≠ 0 by omega, mul_one]
      have hj_eq : j = (j - 1) + 1 := by omega
      have hsplit0 :
          ∑ x ∈ Finset.range j,
            (if x < j then k - x else l) * (if x = 0 then k - j else 1) =
          (∑ x ∈ Finset.range (j - 1),
            (if x + 1 < j then k - (x + 1) else l) * (if x + 1 = 0 then k - j else 1)) +
          (if 0 < j then k - 0 else l) * (if 0 = 0 then k - j else 1) := by
        conv_lhs =>
          arg 1
          rw [hj_eq]
        exact Finset.sum_range_succ' _ (j - 1)
      rw [hsplit0]
      simp only [show 0 < j by omega, ↓reduceIte, Nat.sub_zero, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, mul_one]
      have hmid_congr :
          ∑ x ∈ Finset.range (j - 1),
            (if x + 1 < j then k - (x + 1) else l) =
          ∑ x ∈ Finset.range (j - 1), ((k - 1) - x) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        have hlt : x + 1 < j := by omega
        simp only [hlt, ↓reduceIte]
        omega
      rw [hmid_congr]
      have hdesc := two_mul_sum_desc (j - 1) (k - 1) (by omega)
      have hk_sub : k ^ 2 - k ≤ n := by omega
      have h2sum : 2 * ((∑ x ∈ Finset.range (j - 1), (k - 1 - x)) + k * (k - j) + l) = 2 * n := by
        have h2l : 2 * l = 2 * (n - (k ^ 2 - k)) + (j - 1) * j := by
          dsimp only [l]
          omega
        have h1 : j - 1 ≤ 2 * (k - 1) + 1 := by omega
        have h2 : 1 ≤ k := by omega
        have h3 : j ≤ k := by omega
        have h4 : 1 ≤ j := by omega
        zify [h1, h2, h3, h4, hk_le_sq, hk_sub] at hdesc h2l ⊢
        nlinarith
      omega
  · rw [staircaseWeight_def]
    have hr0 : r ⟨0, Nat.succ_pos j⟩ = k := by
      dsimp only [r]
      simp [show 0 < j by omega]
    have hs_sum : (∑ i : Fin (j + 1), s i) =
        ∑ x ∈ Finset.range (j + 1), (if x = 0 then k - j else 1) :=
      sum_fin_val (j + 1) (fun x ↦ if x = 0 then k - j else 1)
    rw [hr0, hs_sum, Finset.sum_range_succ']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_one]
    omega

/-- Example 7.4(i) (`main.tex:360`): all three minimal staircase decompositions of `n = 32`
attaining weight `12 = 2 * 6`. -/
theorem example7_4_i :
    (IsStaircaseRep 32 2 ![6, 2] ![5, 1] ∧
      staircaseWeight Nat.two_pos ![6, 2] ![5, 1] = 12) ∧
    (IsStaircaseRep 32 2 ![6, 4] ![4, 2] ∧
      staircaseWeight Nat.two_pos ![6, 4] ![4, 2] = 12) ∧
    (IsStaircaseRep 32 3 ![5, 4, 3] ![5, 1, 1] ∧
      staircaseWeight (by norm_num) ![5, 4, 3] ![5, 1, 1] = 12) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [isStaircaseRep_iff]
    refine ⟨Nat.two_pos, ?_, ?_,
      strictAnti_vecCons_cons (by norm_num) (strictAnti_vecCons_nil 2), ?_⟩
    · simp [Fin.forall_fin_succ]
    · simp [Fin.forall_fin_succ]
    · simp [Fin.sum_univ_succ]
  · simp [staircaseWeight_def, Fin.sum_univ_succ]
  · rw [isStaircaseRep_iff]
    refine ⟨Nat.two_pos, ?_, ?_,
      strictAnti_vecCons_cons (by norm_num) (strictAnti_vecCons_nil 4), ?_⟩
    · simp [Fin.forall_fin_succ]
    · simp [Fin.forall_fin_succ]
    · simp [Fin.sum_univ_succ]
  · simp [staircaseWeight_def, Fin.sum_univ_succ]
  · rw [isStaircaseRep_iff]
    refine ⟨by norm_num, ?_, ?_,
      strictAnti_vecCons_cons (by norm_num)
        (strictAnti_vecCons_cons (by norm_num) (strictAnti_vecCons_nil 3)), ?_⟩
    · simp [Fin.forall_fin_succ]
    · simp [Fin.forall_fin_succ]
    · simp [Fin.sum_univ_succ]
  · simp [staircaseWeight_def, Fin.sum_univ_succ]

/-- Example 7.4(ii) (`main.tex:361`): `4`-step staircase decomposition of `n = 43` attaining
weight `14 = 2 * 7`. -/
theorem example7_4_ii :
    IsStaircaseRep 43 4 ![7, 6, 5, 4] ![4, 1, 1, 1] ∧
      staircaseWeight (by norm_num) ![7, 6, 5, 4] ![4, 1, 1, 1] = 14 := by
  refine ⟨?_, ?_⟩
  · rw [isStaircaseRep_iff]
    refine ⟨by norm_num, ?_, ?_,
      strictAnti_vecCons_cons (by norm_num)
        (strictAnti_vecCons_cons (by norm_num)
          (strictAnti_vecCons_cons (by norm_num) (strictAnti_vecCons_nil 4))), ?_⟩
    · simp [Fin.forall_fin_succ]
    · simp [Fin.forall_fin_succ]
    · simp [Fin.sum_univ_succ]
  · simp [staircaseWeight_def, Fin.sum_univ_succ]

/-- Example 7.4(iii) (`main.tex:362`): `3`-step staircase decomposition of `n = 57` attaining
weight `16 = 2 * 8 = 8 + 5 + 2 + 1` (correcting the printed arithmetic slip `18`). -/
theorem example7_4_iii :
    IsStaircaseRep 57 3 ![8, 7, 3] ![5, 2, 1] ∧
      staircaseWeight (by norm_num) ![8, 7, 3] ![5, 2, 1] = 16 ∧
      2 * 8 = 16 ∧ 2 * 8 ≠ 18 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [isStaircaseRep_iff]
    refine ⟨by norm_num, ?_, ?_,
      strictAnti_vecCons_cons (by norm_num)
        (strictAnti_vecCons_cons (by norm_num) (strictAnti_vecCons_nil 3)), ?_⟩
    · simp [Fin.forall_fin_succ]
    · simp [Fin.forall_fin_succ]
    · simp [Fin.sum_univ_succ]
  · simp [staircaseWeight_def, Fin.sum_univ_succ]

/-- Example 7.4(iv) (`main.tex:363`): `5`-step staircase decomposition of `n = 111` attaining
weight `22 = 2 * 11`. -/
theorem example7_4_iv :
    IsStaircaseRep 111 5 ![11, 10, 9, 8, 7] ![7, 1, 1, 1, 1] ∧
      staircaseWeight (by norm_num) ![11, 10, 9, 8, 7] ![7, 1, 1, 1, 1] = 22 := by
  refine ⟨?_, ?_⟩
  · rw [isStaircaseRep_iff]
    refine ⟨by norm_num, ?_, ?_,
      strictAnti_vecCons_cons (by norm_num)
        (strictAnti_vecCons_cons (by norm_num)
          (strictAnti_vecCons_cons (by norm_num)
            (strictAnti_vecCons_cons (by norm_num) (strictAnti_vecCons_nil 7)))), ?_⟩
    · simp [Fin.forall_fin_succ]
    · simp [Fin.forall_fin_succ]
    · simp [Fin.sum_univ_succ]
  · simp [staircaseWeight_def, Fin.sum_univ_succ]

/-- Remark 7.5 (`main.tex:365`, `t ≥ 2` part): for `k ≥ 1`, every staircase representation of
`k ^ 2` with `t ≥ 2` has weight at least `2 * k + 1`. -/
theorem rem7_5_ge_two {k t : ℕ} {r s : Fin t → ℕ} (_hk : 1 ≤ k)
    (hrep : IsStaircaseRep (k ^ 2) t r s) (ht2 : 2 ≤ t) :
    2 * k + 1 ≤ staircaseWeight (isStaircaseRep_pos hrep) r s := by
  have ht := isStaircaseRep_pos hrep
  have hstrict := staircase_sum_lt_head_mul_of_two_le hrep ht2
  set r₁ := r ⟨0, ht⟩
  set S := ∑ i, s i
  set w := staircaseWeight ht r s
  have h4 : 4 * (r₁ * S) ≤ w ^ 2 := four_mul_le_add_sq r₁ S
  have hw_sq : (2 * k) ^ 2 < w ^ 2 := by
    have h1 : 4 * k ^ 2 < 4 * (r₁ * S) := by omega
    have h2 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  by_contra hlt_w
  have hw_le : w ≤ 2 * k := by omega
  have hsq_le : w ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left hw_le 2
  omega

/-- Remark 7.5 (`main.tex:365`, `t = 1` part): if `t = 1` and `w = 2 * k`, then `r₁ = k = s₁`. -/
theorem rem7_5_one {k t : ℕ} {r s : Fin t → ℕ} (_hk : 1 ≤ k)
    (hrep : IsStaircaseRep (k ^ 2) t r s) (ht1 : t = 1)
    (hw : staircaseWeight (isStaircaseRep_pos hrep) r s = 2 * k) :
    r ⟨0, isStaircaseRep_pos hrep⟩ = k ∧ s ⟨0, isStaircaseRep_pos hrep⟩ = k := by
  obtain ⟨hmul, hw_eq⟩ := staircase_t_one_eq hrep ht1
  rw [hw_eq] at hw
  set r₁ := r ⟨0, isStaircaseRep_pos hrep⟩
  set s₁ := s ⟨0, isStaircaseRep_pos hrep⟩
  have hZ : ((r₁ : ℤ) - k) ^ 2 = 0 := by
    have hmZ : (r₁ : ℤ) * (s₁ : ℤ) = (k : ℤ) ^ 2 := by exact_mod_cast hmul
    have hwZ : (r₁ : ℤ) + (s₁ : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hw
    nlinarith
  have hrZ : (r₁ : ℤ) - (k : ℤ) = 0 := sq_eq_zero_iff.mp hZ
  have hrk : r₁ = k := by omega
  exact ⟨hrk, by omega⟩

/-- Example 7.6(i) (`main.tex:367`): `2^2 = 4 = 2 * 1 + 1 * 2` attains weight `5 = 2 * 2 + 1`. -/
theorem example7_6_i :
    IsStaircaseRep 4 2 ![2, 1] ![1, 2] ∧
      staircaseWeight Nat.two_pos ![2, 1] ![1, 2] = 5 := by
  refine ⟨?_, ?_⟩
  · rw [isStaircaseRep_iff]
    refine ⟨Nat.two_pos, ?_, ?_,
      strictAnti_vecCons_cons (by norm_num) (strictAnti_vecCons_nil 1), ?_⟩
    · simp [Fin.forall_fin_succ]
    · simp [Fin.forall_fin_succ]
    · simp [Fin.sum_univ_succ]
  · simp [staircaseWeight_def, Fin.sum_univ_succ]

/-- Example 7.6(ii) (`main.tex:368`): for `k ≥ 3`, `k^2 = (k + 2) * 1 + (k + 1) * (k - 2)`
attains weight `2 * k + 1` with `t = 2`. -/
theorem example7_6_ii {k : ℕ} (hk : 3 ≤ k) :
    IsStaircaseRep (k ^ 2) 2 ![k + 2, k + 1] ![1, k - 2] ∧
      staircaseWeight Nat.two_pos ![k + 2, k + 1] ![1, k - 2] = 2 * k + 1 := by
  refine ⟨?_, ?_⟩
  · rw [isStaircaseRep_iff]
    refine ⟨Nat.two_pos, ?_, ?_,
      strictAnti_vecCons_cons (by omega) (strictAnti_vecCons_nil (k + 1)), ?_⟩
    · intro i
      fin_cases i
      · simp
      · simp
    · intro i
      fin_cases i
      · simp
      · simp
        omega
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      have h2 : 2 ≤ k := by omega
      zify [h2]
      ring
  · rw [staircaseWeight_def, Fin.sum_univ_two]
    simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-! ### 2. Section 7 (Second Half): Proposition 7.7, Examples 7.8–7.10, Remark 7.11, Ex 7.12 -/

/-- Proposition 7.7 (`main.tex:370`): if `k ≥ 1`, `n ∈ J k` (`k^2 + 1 ≤ n ≤ k^2 + k`), and
`(t, r, s)` is a staircase representation of `n`, then `2 * k + 1 ≤ r₁ + s₁ + ... + sₜ`. -/
theorem prop7_7 {k n t : ℕ} {r s : Fin t → ℕ} (hk : 1 ≤ k) (hnJ : n ∈ J k)
    (hrep : IsStaircaseRep n t r s) :
    2 * k + 1 ≤ staircaseWeight (isStaircaseRep_pos hrep) r s := by
  have ht := isStaircaseRep_pos hrep
  have hn_bounds := (mem_J_iff hk).mp hnJ
  have hn_pos : 0 < n := by omega
  rcases eq_or_lt_of_le (show 1 ≤ t from ht) with h1 | ht2
  · obtain ⟨hmul, hw⟩ := staircase_t_one_eq hrep h1.symm
    rw [hw]
    have hdvd : r ⟨0, ht⟩ ∣ n := ⟨s ⟨0, ht⟩, hmul.symm⟩
    have hr_pos : 0 < r ⟨0, ht⟩ := (isStaircaseRep_iff.mp hrep).2.1 ⟨0, ht⟩
    have hs_eq : s ⟨0, ht⟩ = n / r ⟨0, ht⟩ := by
      rw [← hmul, Nat.mul_div_cancel_left _ hr_pos]
    rw [hs_eq]
    exact (prop6_7_i hk hnJ).trans (delta_le_add_div hn_pos hdvd)
  · have hstrict := staircase_sum_lt_head_mul_of_two_le hrep ht2
    set r₁ := r ⟨0, ht⟩
    set S := ∑ i, s i
    set w := staircaseWeight ht r s
    have h4 : 4 * (r₁ * S) ≤ w ^ 2 := four_mul_le_add_sq r₁ S
    have hw_sq : (2 * k) ^ 2 < w ^ 2 := by
      have h1 : 4 * k ^ 2 < 4 * (r₁ * S) := by omega
      have h2 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      omega
    by_contra hlt_w
    have hw_le : w ≤ 2 * k := by omega
    have hsq_le : w ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left hw_le 2
    omega

/-- Example 7.8 (`main.tex:374`): for `k ≥ 2` and `k^2 + 1 ≤ n ≤ k^2 + k - 1`, the `2`-step
staircase `r = ![k, n - k^2]`, `s = ![k, 1]` represents `n` with minimum weight `2 * k + 1`. -/
theorem example7_8 {k n : ℕ} (hk : 2 ≤ k) (hlo : k ^ 2 + 1 ≤ n) (hhi : n ≤ k ^ 2 + k - 1) :
    let l := n - k ^ 2
    IsStaircaseRep n 2 ![k, l] ![k, 1] ∧
      staircaseWeight Nat.two_pos ![k, l] ![k, 1] = 2 * k + 1 := by
  intro l
  have hl_pos : 0 < l := by omega
  have hl_lt_k : l < k := by omega
  refine ⟨?_, ?_⟩
  · rw [isStaircaseRep_iff]
    refine ⟨Nat.two_pos, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simp
        omega
      · simpa using hl_pos
    · intro i
      fin_cases i
      · simp
        omega
      · simp
    · exact strictAnti_vecCons_cons hl_lt_k (strictAnti_vecCons_nil l)
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      have hsq : k * k = k ^ 2 := (sq k).symm
      rw [hsq]
      dsimp only [l]
      omega
  · rw [staircaseWeight_def, Fin.sum_univ_two]
    simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- Example 7.9 (`main.tex:376`): general `(j + 2)`-step staircase representation of weight
`2 * k + 1` for `j ≥ 1`, `j^2 + 3 * j + 4 ≤ 2 * k`, and
`k^2 + 1 ≤ n ≤ k^2 + k - (j^2 + 3 * j + 2) / 2`. -/
theorem example7_9 {j k n : ℕ} (hj : 1 ≤ j) (hk : j ^ 2 + 3 * j + 4 ≤ 2 * k)
    (hlo : k ^ 2 + 1 ≤ n) (hhi : n ≤ k ^ 2 + k - (j ^ 2 + 3 * j + 2) / 2) :
    let l := n - k ^ 2 + j * (j + 1) / 2
    let r : Fin (j + 2) → ℕ := fun i ↦ if i.1 < j + 1 then k - i.1 else l
    let s : Fin (j + 2) → ℕ := fun i ↦ if i.1 = 0 then k - j else 1
    IsStaircaseRep n (j + 2) r s ∧ staircaseWeight (by omega) r s = 2 * k + 1 := by
  intro l r s
  have hjj_even : 2 * (j * (j + 1) / 2) = j * (j + 1) := two_mul_tri j
  have htop_even : 2 * ((j ^ 2 + 3 * j + 2) / 2) = j ^ 2 + 3 * j + 2 := by
    have h := two_mul_tri (j + 1)
    rw [show (j + 1) * (j + 1 + 1) = j ^ 2 + 3 * j + 2 by ring] at h
    exact h
  have hk_ge_j3 : j + 3 ≤ k := by nlinarith
  have htop_le : (j ^ 2 + 3 * j + 2) / 2 ≤ k ^ 2 + k := by nlinarith
  have hl_bounds : 2 ≤ l ∧ l ≤ k - j - 1 := by
    have h2l : 2 * l = 2 * (n - k ^ 2) + j * (j + 1) := by
      dsimp only [l]
      omega
    have hn_sub : 1 ≤ n - k ^ 2 := by omega
    have h2l_lo : 4 ≤ 2 * l := by nlinarith
    have h2l_hi : 2 * l ≤ 2 * (k - j - 1) := by
      have hk_sq_le : k ^ 2 ≤ n := by omega
      have hsub0 : j ≤ k := by omega
      have hsub2 : 1 ≤ k - j := by omega
      zify [hk_sq_le, htop_le, hsub0, hsub2] at h2l hhi htop_even ⊢
      linarith
    omega
  refine ⟨?_, ?_⟩
  · rw [isStaircaseRep_iff]
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [r]
      split_ifs
      · omega
      · omega
    · intro i
      dsimp only [s]
      split_ifs
      · omega
      · exact Nat.one_pos
    · intro a b hab
      change a.1 < b.1 at hab
      dsimp only [r]
      split_ifs with ha hb hb
      · omega
      · have hbj : b.1 = j + 1 := by omega
        omega
      · omega
      · omega
    · have hsum_eq :
          (∑ i : Fin (j + 2), r i * s i) =
            ∑ x ∈ Finset.range ((j + 1) + 1),
              (if x < j + 1 then k - x else l) * (if x = 0 then k - j else 1) :=
        sum_fin_val (j + 2) (fun x ↦
          (if x < j + 1 then k - x else l) * (if x = 0 then k - j else 1))
      rw [hsum_eq, Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, show j + 1 ≠ 0 by omega, mul_one]
      conv_lhs =>
        arg 1
        rw [Finset.sum_range_succ']
      simp only [Nat.succ_pos j, ↓reduceIte, Nat.sub_zero, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, mul_one]
      have hmid_congr :
          ∑ x ∈ Finset.range j,
            (if x + 1 < j + 1 then k - (x + 1) else l) =
          ∑ x ∈ Finset.range j, ((k - 1) - x) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        have hlt : x + 1 < j + 1 := by omega
        simp only [hlt, ↓reduceIte]
        omega
      rw [hmid_congr]
      have hdesc := two_mul_sum_desc j (k - 1) (by omega)
      have hk_sq_le : k ^ 2 ≤ n := by omega
      have h2sum : 2 * ((∑ x ∈ Finset.range j, (k - 1 - x)) + k * (k - j) + l) = 2 * n := by
        have h2l : 2 * l = 2 * (n - k ^ 2) + j * (j + 1) := by
          dsimp only [l]
          omega
        have h1 : j ≤ 2 * (k - 1) + 1 := by omega
        have h2 : 1 ≤ k := by omega
        have h3 : j ≤ k := by omega
        zify [h1, h2, h3, hk_sq_le] at hdesc h2l ⊢
        nlinarith
      omega
  · rw [staircaseWeight_def]
    have hr0 : r ⟨0, by omega⟩ = k := by
      dsimp only [r]
      simp [Nat.succ_pos j]
    have hs_sum : (∑ i : Fin (j + 2), s i) =
        ∑ x ∈ Finset.range ((j + 1) + 1), (if x = 0 then k - j else 1) :=
      sum_fin_val (j + 2) (fun x ↦ if x = 0 then k - j else 1)
    rw [hr0, hs_sum, Finset.sum_range_succ']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_one]
    omega

/-- Example 7.10(i) (`main.tex:378`): both minimal `3`-step staircase decompositions of `n = 37`
attaining weight `13 = 2 * 6 + 1`. -/
theorem example7_10_i :
    (IsStaircaseRep 37 3 ![6, 4, 3] ![5, 1, 1] ∧
      staircaseWeight (by norm_num) ![6, 4, 3] ![5, 1, 1] = 13) ∧
    (IsStaircaseRep 37 3 ![6, 5, 3] ![4, 2, 1] ∧
      staircaseWeight (by norm_num) ![6, 5, 3] ![4, 2, 1] = 13) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [isStaircaseRep_iff]
    refine ⟨by norm_num, ?_, ?_,
      strictAnti_vecCons_cons (by norm_num)
        (strictAnti_vecCons_cons (by norm_num) (strictAnti_vecCons_nil 3)), ?_⟩
    · simp [Fin.forall_fin_succ]
    · simp [Fin.forall_fin_succ]
    · simp [Fin.sum_univ_succ]
  · simp [staircaseWeight_def, Fin.sum_univ_succ]
  · rw [isStaircaseRep_iff]
    refine ⟨by norm_num, ?_, ?_,
      strictAnti_vecCons_cons (by norm_num)
        (strictAnti_vecCons_cons (by norm_num) (strictAnti_vecCons_nil 3)), ?_⟩
    · simp [Fin.forall_fin_succ]
    · simp [Fin.forall_fin_succ]
    · simp [Fin.sum_univ_succ]
  · simp [staircaseWeight_def, Fin.sum_univ_succ]

/-- Example 7.10(ii) (`main.tex:379`): `5`-step staircase decomposition of `n = 122 = 11^2 + 1`
(noting the display typo `11^2 + 11`) attaining weight `23 = 2 * 11 + 1`. -/
theorem example7_10_ii :
    122 = 11 ^ 2 + 1 ∧ 122 ≠ 11 ^ 2 + 11 ∧
      IsStaircaseRep 122 5 ![11, 10, 9, 8, 7] ![8, 1, 1, 1, 1] ∧
      staircaseWeight (by norm_num) ![11, 10, 9, 8, 7] ![8, 1, 1, 1, 1] = 23 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [isStaircaseRep_iff]
    refine ⟨by norm_num, ?_, ?_,
      strictAnti_vecCons_cons (by norm_num)
        (strictAnti_vecCons_cons (by norm_num)
          (strictAnti_vecCons_cons (by norm_num)
            (strictAnti_vecCons_cons (by norm_num) (strictAnti_vecCons_nil 7)))), ?_⟩
    · simp [Fin.forall_fin_succ]
    · simp [Fin.forall_fin_succ]
    · simp [Fin.sum_univ_succ]
  · simp [staircaseWeight_def, Fin.sum_univ_succ]

/-- Remark 7.11 (`main.tex:381`, `t = 1` part): if `t = 1` and `w = 2 * k + 1` for `n = k^2 + k`,
then `(r₁, s₁) = (k, k + 1)` or `(r₁, s₁) = (k + 1, k)`. -/
theorem rem7_11_one {k t : ℕ} {r s : Fin t → ℕ} (_hk : 1 ≤ k)
    (hrep : IsStaircaseRep (k ^ 2 + k) t r s) (ht1 : t = 1)
    (hw : staircaseWeight (isStaircaseRep_pos hrep) r s = 2 * k + 1) :
    (r ⟨0, isStaircaseRep_pos hrep⟩ = k ∧ s ⟨0, isStaircaseRep_pos hrep⟩ = k + 1) ∨
      (r ⟨0, isStaircaseRep_pos hrep⟩ = k + 1 ∧ s ⟨0, isStaircaseRep_pos hrep⟩ = k) := by
  obtain ⟨hmul, hw_eq⟩ := staircase_t_one_eq hrep ht1
  rw [hw_eq] at hw
  set r₁ := r ⟨0, isStaircaseRep_pos hrep⟩
  set s₁ := s ⟨0, isStaircaseRep_pos hrep⟩
  have hZ : ((r₁ : ℤ) - (k : ℤ)) * ((r₁ : ℤ) - ((k : ℤ) + 1)) = 0 := by
    have hmZ : (r₁ : ℤ) * (s₁ : ℤ) = (k : ℤ) ^ 2 + (k : ℤ) := by exact_mod_cast hmul
    have hwZ : (r₁ : ℤ) + (s₁ : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hw
    nlinarith
  rcases mul_eq_zero.mp hZ with h1 | h2
  · left
    have hrk : r₁ = k := by omega
    exact ⟨hrk, by omega⟩
  · right
    have hrk1 : r₁ = k + 1 := by omega
    exact ⟨hrk1, by omega⟩

/-- Remark 7.11 (`main.tex:381-383`, `t ≥ 2` part): for `k ≥ 1`, every staircase representation
of `k ^ 2 + k` with `t ≥ 2` has weight at least `2 * k + 2`. -/
theorem rem7_11_ge_two {k t : ℕ} {r s : Fin t → ℕ} (hk : 1 ≤ k)
    (hrep : IsStaircaseRep (k ^ 2 + k) t r s) (ht2 : 2 ≤ t) :
    2 * k + 2 ≤ staircaseWeight (isStaircaseRep_pos hrep) r s := by
  have ht := isStaircaseRep_pos hrep
  have hmemJ : k ^ 2 + k ∈ J k := by
    rw [mem_J_iff hk]
    omega
  have hw_ge : 2 * k + 1 ≤ staircaseWeight ht r s := prop7_7 hk hmemJ hrep
  by_contra hlt
  have hw_eq : staircaseWeight ht r s = 2 * k + 1 := by omega
  have hstrict := staircase_sum_lt_head_mul_of_two_le hrep ht2
  set r₁ := r ⟨0, ht⟩
  set S := ∑ i, s i
  have hrS : r₁ + S = 2 * k + 1 := hw_eq
  have hZ : ((r₁ : ℤ) - (k : ℤ)) * ((r₁ : ℤ) - (k : ℤ) - 1) < 0 := by
    have hstZ : ((k : ℤ) ^ 2 + (k : ℤ)) < (r₁ : ℤ) * (S : ℤ) := by exact_mod_cast hstrict
    have hrSZ : (r₁ : ℤ) + (S : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hrS
    nlinarith
  set d : ℤ := (r₁ : ℤ) - (k : ℤ)
  have hd_cases : d ≤ 0 ∨ 1 ≤ d := by omega
  rcases hd_cases with hle0 | hge1
  · nlinarith
  · nlinarith

/-- Example 7.12 (`main.tex:385`): for `k ≥ 2`, `k^2 + k = (k + 2) * (k - 1) + 2 * 1` attains
weight `2 * k + 2` with `t = 2`. -/
theorem example7_12 {k : ℕ} (hk : 2 ≤ k) :
    IsStaircaseRep (k ^ 2 + k) 2 ![k + 2, 2] ![k - 1, 1] ∧
      staircaseWeight Nat.two_pos ![k + 2, 2] ![k - 1, 1] = 2 * k + 2 := by
  refine ⟨?_, ?_⟩
  · rw [isStaircaseRep_iff]
    refine ⟨Nat.two_pos, ?_, ?_,
      strictAnti_vecCons_cons (by omega) (strictAnti_vecCons_nil 2), ?_⟩
    · intro i
      fin_cases i
      · simp
      · simp
    · intro i
      fin_cases i
      · simp
        omega
      · simp
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      have h1 : 1 ≤ k := by omega
      zify [h1]
      ring
  · rw [staircaseWeight_def, Fin.sum_univ_two]
    simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-! ### 3. Section 8: Theorem 8.1, Minimal Staircase Designs, Remark 8.2, Example 8.3 -/

/-- Theorem 8.1(i) (`main.tex:390`): for every `n ≥ 1`, there is a unique positive integer `k`
satisfying `k^2 - k + 1 ≤ n ≤ k^2 + k`. -/
theorem theorem8_1_i {n : ℕ} (hn : 0 < n) :
    ∃! k : ℕ, 1 ≤ k ∧ k ^ 2 - k + 1 ≤ n ∧ n ≤ k ^ 2 + k := by
  have hequiv : ∀ k : ℕ,
      (1 ≤ k ∧ k ^ 2 - k + 1 ≤ n ∧ n ≤ k ^ 2 + k) ↔ (1 ≤ k ∧ (n ∈ I k ∨ n ∈ J k)) := by
    intro k
    constructor
    · rintro ⟨hk, hlo, hhi⟩
      refine ⟨hk, ?_⟩
      rcases le_or_gt n (k ^ 2) with hle | hgt
      · exact Or.inl ((mem_I_iff hk).mpr ⟨hlo, hle⟩)
      · exact Or.inr ((mem_J_iff hk).mpr ⟨hgt, hhi⟩)
    · rintro ⟨hk, hI | hJ⟩
      · obtain ⟨hlo, hhi⟩ := (mem_I_iff hk).mp hI
        exact ⟨hk, hlo, by omega⟩
      · obtain ⟨hlo, hhi⟩ := (mem_J_iff hk).mp hJ
        have hk_le : k ≤ k ^ 2 := by nlinarith
        exact ⟨hk, by omega, hhi⟩
  simpa only [hequiv] using existsUnique_mem_I_or_J hn

/-- Theorem 8.1(ii) (`main.tex:391`): if `k ≥ 1` and `k^2 - k + 1 ≤ n ≤ k^2`, then
`phi n = 2 * k`. -/
theorem theorem8_1_ii {n k : ℕ} (hk : 1 ≤ k) (hlo : k ^ 2 - k + 1 ≤ n) (hhi : n ≤ k ^ 2) :
    phi n = 2 * k := by
  have hnI : n ∈ I k := (mem_I_iff hk).mpr ⟨hlo, hhi⟩
  have hk_le_sq : k ≤ k ^ 2 := by nlinarith
  have hn_pos : 0 < n := by omega
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hhi with rfl | hlt
    · have hrep1 : IsStaircaseRep (k ^ 2) 1 ![k] ![k] := by
        rw [isStaircaseRep_iff]
        refine ⟨Nat.one_pos, ?_, ?_, fun i j hij ↦ by omega, ?_⟩
        · intro i
          fin_cases i
          simp
          omega
        · intro i
          fin_cases i
          simp
          omega
        · rw [Fin.sum_univ_one]
          simp [sq]
      have hle := phi_le_weight hrep1
      rw [staircaseWeight_def, Fin.sum_univ_one] at hle
      simpa [two_mul] using hle
    · have hk2 : 2 ≤ k := by
        by_contra hk1
        have hkeq : k = 1 := by omega
        subst hkeq
        omega
      obtain ⟨hrep2, hw2⟩ := example7_2 hk2 hlo (by omega)
      exact (phi_le_weight hrep2).trans_eq hw2
  · obtain ⟨t, ht, r, s, hrep, hw⟩ := mem_staircaseSums_iff.mp (phi_mem hn_pos)
    rw [hw]
    exact prop7_1 hk hnI hrep

/-- Theorem 8.1(iii) (`main.tex:392`): if `k ≥ 1` and `k^2 + 1 ≤ n ≤ k^2 + k`, then
`phi n = 2 * k + 1`. -/
theorem theorem8_1_iii {n k : ℕ} (hk : 1 ≤ k) (hlo : k ^ 2 + 1 ≤ n) (hhi : n ≤ k ^ 2 + k) :
    phi n = 2 * k + 1 := by
  have hnJ : n ∈ J k := (mem_J_iff hk).mpr ⟨hlo, hhi⟩
  have hn_pos : 0 < n := by omega
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hhi with rfl | hlt
    · have hrep1 : IsStaircaseRep (k ^ 2 + k) 1 ![k] ![k + 1] := by
        rw [isStaircaseRep_iff]
        refine ⟨Nat.one_pos, ?_, ?_, fun i j hij ↦ by omega, ?_⟩
        · intro i
          fin_cases i
          simp
          omega
        · intro i
          fin_cases i
          simp
        · rw [Fin.sum_univ_one]
          simp only [Matrix.cons_val_zero]
          ring
      have hle := phi_le_weight hrep1
      rw [staircaseWeight_def, Fin.sum_univ_one] at hle
      simp only [Fin.zero_eta, Matrix.cons_val_zero] at hle
      omega
    · have hk2 : 2 ≤ k := by
        by_contra hk1
        have hkeq : k = 1 := by omega
        subst hkeq
        omega
      obtain ⟨hrep2, hw2⟩ := example7_8 hk2 hlo (by omega)
      exact (phi_le_weight hrep2).trans_eq hw2
  · obtain ⟨t, ht, r, s, hrep, hw⟩ := mem_staircaseSums_iff.mp (phi_mem hn_pos)
    rw [hw]
    exact prop7_7 hk hnJ hrep

/-- Combinatorial design summary (`main.tex:39, 54, 389`): for every `n ≥ 1`, there exists a
staircase combinatorial design on `n` symbols with replication number `2` whose block count
attains the minimum `phi n`, and every staircase design on `n` symbols has at least `phi n`
blocks. -/
theorem exists_minimal_staircaseDesign {n : ℕ} (hn : 0 < n) :
    (∃ (t : ℕ) (r s : Fin t → ℕ) (hrep : IsStaircaseRep n t r s),
      (staircaseCells (isStaircaseRep_pos hrep) r s).card = n ∧
      Fintype.card (Fin (r ⟨0, isStaircaseRep_pos hrep⟩) ⊕ (Σ i : Fin t, Fin (s i))) = phi n ∧
      ∀ p ∈ staircaseCells (isStaircaseRep_pos hrep) r s,
        (Finset.univ.filter
          (fun b ↦ p ∈ staircaseBlock (isStaircaseRep_pos hrep) r s b)).card = 2) ∧
    (∀ (t : ℕ) (r s : Fin t → ℕ) (hrep : IsStaircaseRep n t r s),
      phi n ≤ Fintype.card (Fin (r ⟨0, isStaircaseRep_pos hrep⟩) ⊕ (Σ i : Fin t, Fin (s i)))) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, _, r, s, hrep, hw⟩ := mem_staircaseSums_iff.mp (phi_mem hn)
    refine ⟨t, r, s, hrep, card_staircaseCells hrep, ?_,
      fun p hp ↦ card_staircaseBlock_containing hrep hp⟩
    rw [card_staircaseDesign_blocks, hw.symm]
  · intro t r s hrep
    rw [card_staircaseDesign_blocks]
    exact phi_le_weight hrep

/-- Remark 8.2 (`main.tex:396`): for `n, k ≥ 1`, `k^2 - k + 1 ≤ n ≤ k^2 + k` iff
`|n - k^2| ≤ |n - l^2|` for every `l ≥ 1` with `l ≠ k`. -/
theorem rem8_2 {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k ^ 2 - k + 1 ≤ n ∧ n ≤ k ^ 2 + k) ↔
      ∀ l : ℕ, 1 ≤ l → l ≠ k → |(n : ℤ) - (k : ℤ) ^ 2| ≤ |(n : ℤ) - (l : ℤ) ^ 2| := by
  have hk_le_sq : k ≤ k ^ 2 := by nlinarith
  constructor
  · rintro ⟨hlo, hhi⟩ l hl hne
    have hboundsZ : (k : ℤ) ^ 2 - (k : ℤ) + 1 ≤ (n : ℤ) ∧ (n : ℤ) ≤ (k : ℤ) ^ 2 + (k : ℤ) := by
      zify [hk_le_sq] at hlo hhi
      exact ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hl_le : (l : ℤ) ≤ (k : ℤ) - 1 := by omega
      have hl_nn : (0 : ℤ) ≤ (l : ℤ) := by positivity
      have hl_sq : (l : ℤ) ^ 2 ≤ ((k : ℤ) - 1) ^ 2 := by nlinarith
      have hrhs_pos : 0 ≤ (n : ℤ) - (l : ℤ) ^ 2 := by nlinarith
      rw [abs_of_nonneg hrhs_pos, abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
    · have hl_ge : (k : ℤ) + 1 ≤ (l : ℤ) := by omega
      have hk_nn : (0 : ℤ) ≤ (k : ℤ) + 1 := by positivity
      have hl_sq : ((k : ℤ) + 1) ^ 2 ≤ (l : ℤ) ^ 2 := by nlinarith
      have hrhs_neg : (n : ℤ) - (l : ℤ) ^ 2 ≤ 0 := by nlinarith
      rw [abs_of_nonpos hrhs_neg, abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
  · intro hall
    constructor
    · by_contra hlt
      have hk2 : 2 ≤ k := by
        by_contra hk1
        have hkeq : k = 1 := by omega
        subst hkeq
        omega
      have hspec := hall (k - 1) (by omega) (by omega)
      have hn_lt : (n : ℤ) ≤ (k : ℤ) ^ 2 - (k : ℤ) := by
        have hlt_nat : n ≤ k ^ 2 - k := by omega
        zify [hk_le_sq] at hlt_nat
        exact hlt_nat
      have hkZ : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk2
      have hcast_k1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [hcast_k1] at hspec
      have hle0 : (n : ℤ) - (k : ℤ) ^ 2 ≤ 0 := by linarith
      rw [abs_of_nonpos hle0] at hspec
      rcases le_total ((n : ℤ) - ((k : ℤ) - 1) ^ 2) 0 with hneg | hpos
      · rw [abs_of_nonpos hneg] at hspec
        nlinarith
      · rw [abs_of_nonneg hpos] at hspec
        nlinarith
    · by_contra hgt
      have hspec := hall (k + 1) (by omega) (by omega)
      have hn_gt : (k : ℤ) ^ 2 + (k : ℤ) + 1 ≤ (n : ℤ) := by
        exact_mod_cast (show k ^ 2 + k + 1 ≤ n by omega)
      push_cast at hspec
      have hlhs : |(n : ℤ) - (k : ℤ) ^ 2| = (n : ℤ) - (k : ℤ) ^ 2 :=
        abs_of_nonneg (by nlinarith)
      rw [hlhs] at hspec
      rcases le_total ((n : ℤ) - ((k : ℤ) + 1) ^ 2) 0 with hneg | hpos
      · rw [abs_of_nonpos hneg] at hspec
        nlinarith
      · rw [abs_of_nonneg hpos] at hspec
        nlinarith

/-- Exact 25-entry table `(n, printed_phi)` from Example 8.3 (`main.tex:402-409`). -/
def example8_3PrintedTable : List (ℕ × ℕ) :=
  [(1, 1), (2, 3), (3, 4), (4, 4), (5, 5), (6, 5), (7, 6), (8, 6),
   (9, 6), (10, 7), (11, 7), (12, 7), (13, 8), (14, 8), (15, 8), (16, 8),
   (17, 9), (18, 9), (19, 9), (20, 9), (100, 20), (1000, 64),
   (1000000, 2000), (1001000, 2001), (1111111, 2110)]

/-- Example 8.3 (`main.tex:402-409`): `example8_3PrintedTable` has `25` entries. -/
theorem example8_3PrintedTable_length : example8_3PrintedTable.length = 25 := by
  decide

/-- True value `phi 1 = 2` (correcting the printed `1` in Example 8.3, `main.tex:403`). -/
theorem phi_1_eq_2 : phi 1 = 2 :=
  theorem8_1_ii (k := 1) le_rfl (by norm_num) (by norm_num)

/-- True value `phi 1111111 = 2109` since `1054^2 + 1 = 1110917 ≤ 1111111 ≤ 1111970 =
1054^2 + 1054` (correcting the printed `2110` in Example 8.3, `main.tex:409`). -/
theorem phi_1111111_eq_2109 : phi 1111111 = 2109 :=
  theorem8_1_iii (k := 1054) (by norm_num) (by norm_num) (by norm_num)

/-- Verification of all 23 accurate cells `(n ≠ 1, 1111111)` in Example 8.3 (`main.tex:402-409`). -/
theorem example8_3_verified :
    ∀ p ∈ example8_3PrintedTable, p.1 ≠ 1 → p.1 ≠ 1111111 → phi p.1 = p.2 := by
  intro p hp hne1 hne111
  simp only [example8_3PrintedTable, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hne1
  · exact theorem8_1_iii (k := 1) le_rfl (by norm_num) (by norm_num)
  · exact theorem8_1_ii (k := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_ii (k := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_iii (k := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_iii (k := 2) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_ii (k := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_ii (k := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_ii (k := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_iii (k := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_iii (k := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_iii (k := 3) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_ii (k := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_ii (k := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_ii (k := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_ii (k := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_iii (k := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_iii (k := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_iii (k := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_iii (k := 4) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_ii (k := 10) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_ii (k := 32) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_ii (k := 1000) (by norm_num) (by norm_num) (by norm_num)
  · exact theorem8_1_iii (k := 1000) (by norm_num) (by norm_num) (by norm_num)
  · exact absurd rfl hne111

/-- Counterexample witnesses for the `n = 1` and `n = 1111111` cells in Example 8.3
(`main.tex:403, 409`). -/
theorem example8_3_counterexample :
    (1, 1) ∈ example8_3PrintedTable ∧ phi 1 ≠ 1 ∧
      (1111111, 2110) ∈ example8_3PrintedTable ∧ phi 1111111 ≠ 2110 := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · rw [phi_1_eq_2]
    decide
  · rw [phi_1111111_eq_2109]
    decide

/-- Disproof of the unedited table in Example 8.3 (`main.tex:402-409`). -/
theorem example8_3_literal_false :
    ¬ (∀ p ∈ example8_3PrintedTable, phi p.1 = p.2) := by
  intro h
  exact example8_3_counterexample.2.1 (h (1, 1) example8_3_counterexample.1)

end Papers.arxiv_2503_14373

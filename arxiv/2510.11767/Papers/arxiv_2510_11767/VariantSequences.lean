module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kahori Komaki, Ryohei Miyadera, Aoi
   Murakami, "A Variant of Wythoff's Game Defined by Hofstadter's G-Sequence", arXiv:2510.11767
   (v3), https://arxiv.org/abs/2510.11767. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11767.Defs

import Mathlib.Tactic.Linarith

/-!
# Variant Sequences `b₁`, `b₂` and Stability of `P₁` (`arXiv:2510.11767v3`, Section 3)

This module formalizes the interleaving, monotonicity, partition, internal stability, and
diagonal-$P_0$-to-$P_1$ lemmas of Section 3 in Kahori Komaki, Ryohei Miyadera, and Aoi Murakami,
*A Variant of Wythoff's Game Defined by Hofstadter's G-Sequence* (`arXiv:2510.11767v3`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.11767».from_n_to_p_lemma1`,
  `Papers.«arxiv-2510.11767».from_n_to_p_lemma2`: interleaving bounds for `b₁` and `b₂` around
  consecutive Wythoff sequence values (Lemmas `\ref{fromntoplemma1}` and `\ref{fromntoplemma2}`).
* `Papers.«arxiv-2510.11767».b₂_pred_lt`, `Papers.«arxiv-2510.11767».b₂_strictMono`,
  `Papers.«arxiv-2510.11767».b₁_one_not_gt_zero`, `Papers.«arxiv-2510.11767».b₁_pred_lt`,
  `Papers.«arxiv-2510.11767».b₁_monotone`, `Papers.«arxiv-2510.11767».b₁_lt_of_lt_of_ge_two`,
  `Papers.«arxiv-2510.11767».B₁_union_B₂`,
  `Papers.«arxiv-2510.11767».B₁_inter_B₂_ne_singleton_zero`,
  `Papers.«arxiv-2510.11767».B₁_inter_B₂_eq_empty`, `Papers.«arxiv-2510.11767».disjoint_B₁_B₂`:
  monotonicity, partition, and boundary counterexamples for `b₁`, `b₂`, `B₁`, `B₂` (repaired
  Lemma `\ref{b1b2lemma}`).
* `Papers.«arxiv-2510.11767».from_p1_not_p1`,
  `Papers.«arxiv-2510.11767».moveSet_inter_P₁_eq_empty_of_notMem_terminal`,
  `Papers.«arxiv-2510.11767».P₀_inter_P₁_eq_singleton_zero`: internal stability of `P₁` in
  `wythoffVarDigraph` (Lemma `\ref{frompnotp}`).
* `Papers.«arxiv-2510.11767».diag_to_p1_of_mem_p0`,
  `Papers.«arxiv-2510.11767».from_p0_diag_to_p1`: diagonal moves from `P₀` or through `P₀` into
  `P₁` (Lemma `\ref{formptopg}`).

## Source correspondence

* `variant_of_Wythoff.tex` (`arXiv:2510.11767v3`, Section 3):
  * Lemma `\ref{fromntoplemma1}` (lines 383–396): `from_n_to_p_lemma1`.
  * Lemma `\ref{fromntoplemma2}` (lines 462–474): `from_n_to_p_lemma2`.
  * Lemma `\ref{b1b2lemma}` (lines 525–542): `b₂_pred_lt`, `b₂_strictMono`,
    `b₁_one_not_gt_zero`, `b₁_pred_lt`, `b₁_monotone`, `b₁_lt_of_lt_of_ge_two`, `one_le_b₂`,
    `b₁_ne_b₂`, `zero_lt_b₁_of_two_le`, `B₁_union_B₂`, `B₁_inter_B₂_ne_singleton_zero`,
    `B₁_inter_B₂_eq_empty`, `disjoint_B₁_B₂`.
  * Lemma `\ref{frompnotp}` (lines 573–584): `P₀_inter_P₁_eq_singleton_zero`,
    `moveSet_inter_P₁_eq_empty_of_notMem_terminal`, `from_p1_not_p1`.
  * Lemma `\ref{formptopg}` (lines 590–606): `diag_to_p1_of_mem_p0`, `from_p0_diag_to_p1`.
-/

public section

namespace Papers.arxiv_2510_11767

open Function Relation Set

private lemma a₂_sub_pred_ge_two {m : ℕ} (hm : 1 ≤ m) : a₂ (m - 1) + 2 ≤ a₂ m := by
  have hsub : m - 1 + 1 = m := by omega
  have hstep := a₂_succ_sub (m - 1)
  rw [hsub] at hstep
  have hlt : a₂ (m - 1) < a₂ m :=
    Digraph.wythoffUpper_strictMono (by omega : m - 1 < m)
  omega

private lemma a₂_add_two_le_succ (m : ℕ) : a₂ m + 2 ≤ a₂ (m + 1) := by
  have hstep := a₂_succ_sub m
  have hlt : a₂ m < a₂ (m + 1) := Digraph.wythoffUpper_strictMono (Nat.lt_succ_self m)
  omega

/-- Interleaving bounds around consecutive Wythoff values when `a₁ n = a₂ m + 1 = a₁ (n - 1) + 2`
(Lemma `\ref{fromntoplemma1}`). -/
theorem from_n_to_p_lemma1 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h1 : a₁ n = a₂ m + 1) (h2 : a₁ n = a₁ (n - 1) + 2) :
    (a₁ n = b₁ n ∧ b₁ n ∈ B₁ ∧ a₁ n - 1 = b₂ m ∧ b₂ m ∈ B₂ ∧
        b₁ (n - 1) < b₂ m ∧ b₂ m < b₁ n ∧ b₁ n < b₂ (m + 1)) ∨
      (a₁ n = b₂ m ∧ b₂ m ∈ B₂ ∧ a₁ n - 1 = b₁ n ∧ b₁ n ∈ B₁ ∧
        b₁ (n - 1) < b₁ n ∧ b₁ n < b₂ m ∧ b₂ (m - 1) < b₁ n) := by
  have hm_pred : a₂ (m - 1) + 2 ≤ a₂ m := a₂_sub_pred_ge_two hm
  have hm_succ : a₂ m + 2 ≤ a₂ (m + 1) := a₂_add_two_le_succ m
  have hn_lt : a₁ (n - 1) < a₁ n := Digraph.wythoffLower_strictMono (by omega : n - 1 < n)
  have hg_rel : variantG n = 1 - variantG m := variantG_of_eq_add_one h1
  have hb1_n := b₁_add_one n
  have hb2_m := b₂_def m
  have hb1_pred := b₁_le_a₁ (n - 1)
  have hb2_succ := a₂_le_b₂ (m + 1)
  have hb2_pred := b₂_le_a₂_add_one (m - 1)
  have hgm_le : variantG m ≤ 1 := variantG_le_one m
  rcases variantG_eq_zero_or_one n with hgn | hgn
  · right
    have hgm : variantG m = 1 := by omega
    refine ⟨?_, mem_B₂_iff.mpr ⟨m, rfl⟩, ?_, mem_B₁_iff.mpr ⟨n, rfl⟩, ?_, ?_, ?_⟩ <;> omega
  · left
    have hgm : variantG m = 0 := by omega
    refine ⟨?_, mem_B₁_iff.mpr ⟨n, rfl⟩, ?_, mem_B₂_iff.mpr ⟨m, rfl⟩, ?_, ?_, ?_⟩ <;> omega

/-- Interleaving bounds around consecutive Wythoff values when
`a₁ n = a₁ (n - 1) + 1 = a₂ m + 2` (Lemma `\ref{fromntoplemma2}`). -/
theorem from_n_to_p_lemma2 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h1 : a₁ n = a₁ (n - 1) + 1) (h2 : a₁ n = a₂ m + 2) :
    (a₁ n = b₁ n ∧ b₁ n ∈ B₁ ∧ a₁ n - 1 = b₁ (n - 1) ∧ b₁ (n - 1) ∈ B₁ ∧
        b₂ m < b₁ (n - 1) ∧ b₁ (n - 1) < b₁ n ∧ b₁ n < b₂ (m + 1)) ∨
      (a₁ n = b₁ n ∧ b₁ n ∈ B₁ ∧ a₁ n - 1 = b₂ m ∧ b₂ m ∈ B₂ ∧
        b₁ (n - 1) < b₂ m ∧ b₂ m < b₁ n ∧ b₁ n < b₂ (m + 1)) := by
  have hm_pos : a₂ 0 < a₂ m := Digraph.wythoffUpper_strictMono (by omega : 0 < m)
  have hgn : variantG n = 1 := by
    apply variantG_of_forall_ne
    intro k hk
    rcases le_or_gt k m with hle | hgt
    · have ha2 : a₂ k ≤ a₂ m := Digraph.wythoffUpper_strictMono.monotone hle
      omega
    · have hk1 : m + 1 ≤ k := hgt
      have ha2_succ : a₂ (m + 1) ≤ a₂ k := Digraph.wythoffUpper_strictMono.monotone hk1
      have ha2_step : a₂ m + 2 ≤ a₂ (m + 1) := a₂_add_two_le_succ m
      omega
  have hpred_eq : a₁ (n - 1) = a₂ m + 1 := by omega
  have hg_rel : variantG (n - 1) = 1 - variantG m := variantG_of_eq_add_one hpred_eq
  have hb1_n := b₁_add_one n
  have ha1_lt_a2 : a₁ n < a₂ (m + 1) := by
    have hge : a₁ n ≤ a₂ (m + 1) := by
      have := a₂_add_two_le_succ m
      omega
    have hne : a₁ n ≠ a₂ (m + 1) := by
      intro heq
      have hdisj := disjoint_A₁_pos_A₂_pos
      rw [Set.disjoint_left] at hdisj
      have ha1_mem : a₁ n ∈ a₁ '' Set.Ioi 0 := ⟨n, hn, rfl⟩
      have ha2_mem : a₁ n ∈ a₂ '' Set.Ioi 0 := ⟨m + 1, Nat.succ_pos m, heq.symm⟩
      exact hdisj ha1_mem ha2_mem
    omega
  have hb2_succ := a₂_le_b₂ (m + 1)
  have hb1_pred := b₁_add_one (n - 1)
  have hb2_m := b₂_def m
  have hgm_le : variantG m ≤ 1 := variantG_le_one m
  rcases variantG_eq_zero_or_one (n - 1) with hg_pred | hg_pred
  · right
    have hgm : variantG m = 1 := by omega
    refine ⟨?_, mem_B₁_iff.mpr ⟨n, rfl⟩, ?_, mem_B₂_iff.mpr ⟨m, rfl⟩, ?_, ?_, ?_⟩ <;> omega
  · left
    have hgm : variantG m = 0 := by omega
    refine ⟨?_, mem_B₁_iff.mpr ⟨n, rfl⟩, ?_, mem_B₁_iff.mpr ⟨n - 1, rfl⟩, ?_, ?_, ?_⟩ <;> omega

/-- Strict step increase of `b₂`: `b₂ (n - 1) < b₂ n` for all `1 ≤ n`
(Lemma `\ref{b1b2lemma}`(i)). -/
theorem b₂_pred_lt {n : ℕ} (hn : 1 ≤ n) : b₂ (n - 1) < b₂ n := by
  have hle1 : b₂ (n - 1) ≤ a₂ (n - 1) + 1 := b₂_le_a₂_add_one (n - 1)
  have hle2 : a₂ n ≤ b₂ n := a₂_le_b₂ n
  have hstep : a₂ (n - 1) + 2 ≤ a₂ n := a₂_sub_pred_ge_two hn
  omega

/-- Strict monotonicity of `b₂` on `ℕ` (Lemma `\ref{b1b2lemma}`(i)). -/
theorem b₂_strictMono : StrictMono b₂ := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  simpa using b₂_pred_lt (Nat.succ_le_succ (Nat.zero_le n))

/-- Positivity lower bound `1 ≤ b₂ n` for all `n : ℕ`. -/
theorem one_le_b₂ (n : ℕ) : 1 ≤ b₂ n := by
  have h0 : b₂ 0 ≤ b₂ n := b₂_strictMono.monotone (Nat.zero_le n)
  rw [b₂_zero] at h0
  exact h0

/-- Counterexample at `n = 1` to the paper's unrestricted claim `b₁ (n - 1) < b₁ n` for `1 ≤ n`
in Lemma `\ref{b1b2lemma}`(ii): `b₁ 0 = 0 = b₁ 1`. -/
theorem b₁_one_not_gt_zero : 1 ≤ 1 ∧ ¬ b₁ (1 - 1) < b₁ 1 := by
  simp

/-- Repaired strict step increase of `b₁` for `2 ≤ n`: `b₁ (n - 1) < b₁ n`
(repaired Lemma `\ref{b1b2lemma}`(ii)). -/
theorem b₁_pred_lt {n : ℕ} (hn : 2 ≤ n) : b₁ (n - 1) < b₁ n := by
  rcases two_cases hn with ⟨m, hm, hpred, hcur⟩ | ⟨m, hm, hpred, hcur⟩
  · have h1 : a₁ n = a₁ (n - 1) + 1 := by omega
    have h2 : a₁ n = a₂ m + 2 := hcur
    rcases from_n_to_p_lemma2 (by omega : 1 ≤ n) hm h1 h2 with
      ⟨_, _, _, _, _, hlt, _⟩ | ⟨_, _, _, _, hlt1, hlt2, _⟩
    · exact hlt
    · exact lt_trans hlt1 hlt2
  · have h1 : a₁ n = a₂ m + 1 := hcur
    have h2 : a₁ n = a₁ (n - 1) + 2 := by omega
    rcases from_n_to_p_lemma1 (by omega : 1 ≤ n) hm h1 h2 with
      ⟨_, _, _, _, hlt1, hlt2, _⟩ | ⟨_, _, _, _, hlt, _, _⟩
    · exact lt_trans hlt1 hlt2
    · exact hlt

/-- Weak monotonicity of `b₁` on `ℕ` (repaired Lemma `\ref{b1b2lemma}`(ii)). -/
theorem b₁_monotone : Monotone b₁ := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  cases n with
  | zero => simp
  | succ k => exact le_of_lt (b₁_pred_lt (by omega : 2 ≤ k + 2))

/-- Strict monotonicity of `b₁` whenever the larger index satisfies `2 ≤ n`. -/
theorem b₁_lt_of_lt_of_ge_two {m n : ℕ} (hmn : m < n) (hn : 2 ≤ n) : b₁ m < b₁ n := by
  have hle : b₁ m ≤ b₁ (n - 1) := b₁_monotone (by omega : m ≤ n - 1)
  exact lt_of_le_of_lt hle (b₁_pred_lt hn)

/-- For `2 ≤ n`, `0 < b₁ n` (in fact `3 ≤ b₁ n`). -/
theorem zero_lt_b₁_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < b₁ n := by
  have h1 : b₁ 1 < b₁ n := b₁_lt_of_lt_of_ge_two (by omega : 1 < n) hn
  rw [b₁_one] at h1
  exact h1

/-- `B₁` and `B₂` cover all natural numbers: `B₁ ∪ B₂ = Set.univ`
(Lemma `\ref{b1b2lemma}`(ii)). -/
theorem B₁_union_B₂ : B₁ ∪ B₂ = Set.univ := by
  ext x
  simp only [Set.mem_union, mem_B₁_iff, mem_B₂_iff, Set.mem_univ, iff_true]
  rcases lt_or_ge x 2 with hx | hx
  · interval_cases x
    · exact .inl ⟨0, b₁_zero⟩
    · exact .inr ⟨0, b₂_zero⟩
  · obtain ⟨n, hn, hx_eq⟩ := exists_a₁_ge_two_of_ge_two hx
    rcases two_cases hn with ⟨m, hm, hpred, hcur⟩ | ⟨m, hm, hpred, hcur⟩
    · have h1 : a₁ n = a₁ (n - 1) + 1 := by omega
      have h2 : a₁ n = a₂ m + 2 := hcur
      rcases from_n_to_p_lemma2 (by omega : 1 ≤ n) hm h1 h2 with
        ⟨ha1, hb1, ha1p, hb1p, _, _, _⟩ | ⟨ha1, hb1, ha1p, hb2, _, _, _⟩
      · rcases hx_eq with rfl | ⟨_, rfl⟩
        · exact .inl (mem_B₁_iff.mp (ha1 ▸ hb1))
        · exact .inl (mem_B₁_iff.mp (ha1p ▸ hb1p))
      · rcases hx_eq with rfl | ⟨_, rfl⟩
        · exact .inl (mem_B₁_iff.mp (ha1 ▸ hb1))
        · exact .inr (mem_B₂_iff.mp (ha1p ▸ hb2))
    · have h1 : a₁ n = a₂ m + 1 := hcur
      have h2 : a₁ n = a₁ (n - 1) + 2 := by omega
      rcases from_n_to_p_lemma1 (by omega : 1 ≤ n) hm h1 h2 with
        ⟨ha1, hb1, ha1p, hb2, _, _, _⟩ | ⟨ha1, hb2, ha1p, hb1, _, _, _⟩
      · rcases hx_eq with rfl | ⟨_, rfl⟩
        · exact .inl (mem_B₁_iff.mp (ha1 ▸ hb1))
        · exact .inr (mem_B₂_iff.mp (ha1p ▸ hb2))
      · rcases hx_eq with rfl | ⟨_, rfl⟩
        · exact .inr (mem_B₂_iff.mp (ha1 ▸ hb2))
        · exact .inl (mem_B₁_iff.mp (ha1p ▸ hb1))

/-- Counterexample to the paper's claim `B₁ ∩ B₂ = {0}` in Lemma `\ref{b1b2lemma}`(ii): `0 ∉ B₂`,
so `B₁ ∩ B₂ ≠ {0}`. -/
theorem B₁_inter_B₂_ne_singleton_zero : 0 ∉ B₂ ∧ B₁ ∩ B₂ ≠ {0} := by
  have h0 : 0 ∉ B₂ := by
    rw [mem_B₂_iff]
    rintro ⟨n, hn⟩
    have h1 := one_le_b₂ n
    omega
  refine ⟨h0, ?_⟩
  intro heq
  have hmem : (0 : ℕ) ∈ B₁ ∩ B₂ := by
    rw [heq]
    exact Set.mem_singleton 0
  exact h0 hmem.2

/-- No value of `b₁` coincides with any value of `b₂`: `b₁ n ≠ b₂ m` for all `n m : ℕ`. -/
theorem b₁_ne_b₂ (n m : ℕ) : b₁ n ≠ b₂ m := by
  rcases lt_or_ge n 2 with hn | hn
  · have hb1 : b₁ n = 0 := by
      interval_cases n
      · exact b₁_zero
      · exact b₁_one
    have hb2 := one_le_b₂ m
    omega
  · rcases two_cases hn with ⟨k, hk, hpred, hcur⟩ | ⟨k, hk, hpred, hcur⟩
    · have h1 : a₁ n = a₁ (n - 1) + 1 := by omega
      have h2 : a₁ n = a₂ k + 2 := hcur
      have hbtwn : b₂ k < b₁ n ∧ b₁ n < b₂ (k + 1) := by
        rcases from_n_to_p_lemma2 (by omega : 1 ≤ n) hk h1 h2 with
          ⟨_, _, _, _, hlt1, hlt2, hlt3⟩ | ⟨_, _, _, _, _, hlt2, hlt3⟩
        · exact ⟨lt_trans hlt1 hlt2, hlt3⟩
        · exact ⟨hlt2, hlt3⟩
      rcases le_or_gt m k with hle | hgt
      · have hle_b := b₂_strictMono.monotone hle
        omega
      · have hle_b := b₂_strictMono.monotone (by omega : k + 1 ≤ m)
        omega
    · have h1 : a₁ n = a₂ k + 1 := hcur
      have h2 : a₁ n = a₁ (n - 1) + 2 := by omega
      rcases from_n_to_p_lemma1 (by omega : 1 ≤ n) hk h1 h2 with
        ⟨_, _, _, _, _, hlt2, hlt3⟩ | ⟨_, _, _, _, _, hlt2, hlt1⟩
      · rcases le_or_gt m k with hle | hgt
        · have hle_b := b₂_strictMono.monotone hle
          omega
        · have hle_b := b₂_strictMono.monotone (by omega : k + 1 ≤ m)
          omega
      · rcases le_or_gt m (k - 1) with hle | hgt
        · have hle_b := b₂_strictMono.monotone hle
          omega
        · have hle_b := b₂_strictMono.monotone (by omega : k ≤ m)
          omega

/-- Repaired disjointness of `B₁` and `B₂`: `B₁ ∩ B₂ = ∅`
(repaired Lemma `\ref{b1b2lemma}`(ii)). -/
theorem B₁_inter_B₂_eq_empty : B₁ ∩ B₂ = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, mem_B₁_iff, mem_B₂_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨n, rfl⟩, ⟨m, hm⟩⟩
  exact b₁_ne_b₂ n m hm.symm

/-- Disjointness `Disjoint B₁ B₂` (repaired Lemma `\ref{b1b2lemma}`(ii)). -/
theorem disjoint_B₁_B₂ : Disjoint B₁ B₂ :=
  Set.disjoint_iff_inter_eq_empty.mpr B₁_inter_B₂_eq_empty

/-- Exact intersection of the classical and variant $\mathcal{P}$-position sets:
`P₀ ∩ P₁ = {(0, 0)}`. -/
theorem P₀_inter_P₁_eq_singleton_zero : P₀ ∩ P₁ = {(0, 0)} := by
  have hnot : ∀ n : ℕ, (b₁ n, b₂ n) ∉ P₀ := by
    intro n hp0
    rcases mem_P₀_iff.mp hp0 with ⟨k, hk | hk⟩
    · simp only [Prod.mk.injEq] at hk
      have ha2 : a₂ k = a₁ k + k := Digraph.wythoffUpper_eq_add k
      have hb2 : b₂ n = b₁ n + n + 1 := b₂_eq_b₁_add n
      have hk_eq : k = n + 1 := by omega
      subst hk_eq
      have hle : b₁ n ≤ a₁ n := b₁_le_a₁ n
      have hlt : a₁ n < a₁ (n + 1) := Digraph.wythoffLower_strictMono (Nat.lt_succ_self n)
      omega
    · simp only [Prod.mk.injEq] at hk
      have ha2 : a₂ k = a₁ k + k := Digraph.wythoffUpper_eq_add k
      have hb2 : b₂ n = b₁ n + n + 1 := b₂_eq_b₁_add n
      omega
  ext p
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp0, hp1⟩
    rcases mem_P₁_iff.mp hp1 with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | rfl
    · exact False.elim (hnot n hp0)
    · rw [← swap_mem_P₀_iff] at hp0
      exact False.elim (hnot n hp0)
    · rfl
    · rcases mem_P₀_iff.mp hp0 with ⟨k, hk | hk⟩
      · simp only [Prod.mk.injEq] at hk
        obtain ⟨hk1, hk2⟩ := hk
        have ha2 : a₂ k = a₁ k + k := Digraph.wythoffUpper_eq_add k
        have ha0 : a₁ 0 = 0 := Digraph.wythoffLower_zero
        have hk0 : k = 0 := by omega
        subst hk0
        omega
      · simp only [Prod.mk.injEq] at hk
        obtain ⟨hk1, hk2⟩ := hk
        have ha2 : a₂ k = a₁ k + k := Digraph.wythoffUpper_eq_add k
        have ha0 : a₁ 0 = 0 := Digraph.wythoffLower_zero
        have hk0 : k = 0 := by omega
        subst hk0
        omega
  · rintro rfl
    refine ⟨mem_P₀_iff.mpr ⟨0, .inl ?_⟩, mem_P₁_iff.mpr (.inr (.inr (.inl rfl)))⟩
    simp [Digraph.wythoffLower_zero, Digraph.wythoffUpper_zero]

private lemma swap_mem_moveSet_iff {p q : ℕ × ℕ} : q.swap ∈ moveSet p.swap ↔ q ∈ moveSet p := by
  rw [mem_moveSet_iff, mem_moveSet_iff]
  simpa using (Digraph.wythoffSwapIso.map_rel_iff (a := p) (b := q))

private lemma moveSet_inter_P₁_eq_empty_upper {n : ℕ} (hn : 2 ≤ n) :
    moveSet (b₁ n, b₂ n) ∩ P₁ = ∅ := by
  ext q
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hqM, hq1⟩
  have hb1_gt1 : 1 < b₁ n := by
    have h2 : b₁ 2 ≤ b₁ n := b₁_monotone hn
    rw [b₁_two] at h2
    omega
  have hb2_gt1 : 1 < b₂ n := by
    have h2 : b₂ 2 ≤ b₂ n := b₂_strictMono.monotone hn
    rw [b₂_two] at h2
    omega
  have hb_diff := b₂_eq_b₁_add n
  rw [moveSet_def, Set.mem_union, Set.mem_union] at hqM
  rcases hqM with (hqH | hqV) | hqD
  · rw [Digraph.mem_wythoffHorizMoves_iff] at hqH
    rcases mem_P₁_iff.mp hq1 with ⟨m, rfl⟩ | ⟨m, rfl⟩ | rfl | rfl
    · have hm_eq : m = n := b₂_strictMono.injective (by simpa using hqH.2)
      subst hm_eq
      simp at hqH
    · have heq : b₁ m = b₂ n := by simpa using hqH.2
      exact b₁_ne_b₂ m n heq
    · simp at hqH; omega
    · simp at hqH; omega
  · rw [Digraph.mem_wythoffVertMoves_iff] at hqV
    rcases mem_P₁_iff.mp hq1 with ⟨m, rfl⟩ | ⟨m, rfl⟩ | rfl | rfl
    · have hfst : b₁ m = b₁ n := by simpa using hqV.1
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · have hlt_b : b₁ m < b₁ n := b₁_lt_of_lt_of_ge_two hlt hn
        omega
      · simp at hqV
      · have hm2 : 2 ≤ m := by omega
        have hlt_b : b₁ n < b₁ m := b₁_lt_of_lt_of_ge_two hgt hm2
        omega
    · have heq : b₁ n = b₂ m := by simpa using hqV.1.symm
      exact b₁_ne_b₂ n m heq
    · simp at hqV; omega
    · simp at hqV; omega
  · rw [Digraph.mem_wythoffDiagMoves_iff] at hqD
    obtain ⟨t, ht1, ht_fst, ht_snd⟩ := hqD
    rcases mem_P₁_iff.mp hq1 with ⟨m, hm⟩ | ⟨m, hm⟩ | rfl | rfl
    · have hm_diff := b₂_eq_b₁_add m
      rw [hm] at ht_fst ht_snd
      have hm_eq : m = n := by omega
      subst hm_eq
      omega
    · have hm_diff := b₂_eq_b₁_add m
      rw [hm] at ht_fst ht_snd
      omega
    · simp at ht_fst ht_snd
      omega
    · simp at ht_fst ht_snd
      omega

/-- Raw-move stability of `P₁` outside `variantTerminalSet`: for every non-terminal `p ∈ P₁`,
`moveSet p ∩ P₁ = ∅` (Lemma `\ref{frompnotp}`). -/
theorem moveSet_inter_P₁_eq_empty_of_notMem_terminal {p : ℕ × ℕ} (hp : p ∈ P₁)
    (ht : p ∉ variantTerminalSet) : moveSet p ∩ P₁ = ∅ := by
  rcases mem_P₁_iff.mp hp with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | rfl
  · have hn : 2 ≤ n := by
      by_contra hlt
      have hn1 : n ≤ 1 := by omega
      interval_cases n
      · apply ht
        rw [mem_variantTerminalSet_iff, b₁_zero, b₂_zero]
        omega
      · apply ht
        rw [mem_variantTerminalSet_iff, b₁_one, b₂_one]
        omega
    exact moveSet_inter_P₁_eq_empty_upper hn
  · have hn : 2 ≤ n := by
      by_contra hlt
      have hn1 : n ≤ 1 := by omega
      interval_cases n
      · apply ht
        rw [mem_variantTerminalSet_iff, b₁_zero, b₂_zero]
        omega
      · apply ht
        rw [mem_variantTerminalSet_iff, b₁_one, b₂_one]
        omega
    ext q
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hqM, hq1⟩
    have hswapM : q.swap ∈ moveSet (b₁ n, b₂ n) := by
      simpa [Prod.swap] using swap_mem_moveSet_iff.mpr hqM
    have hswap1 : q.swap ∈ P₁ := swap_mem_P₁_iff.mpr hq1
    have hempty := moveSet_inter_P₁_eq_empty_upper hn
    have hmem : q.swap ∈ moveSet (b₁ n, b₂ n) ∩ P₁ := ⟨hswapM, hswap1⟩
    rw [hempty] at hmem
    exact hmem
  · exact False.elim (ht (by rw [mem_variantTerminalSet_iff]; omega))
  · exact False.elim (ht (by rw [mem_variantTerminalSet_iff]; omega))

/-- Internal stability of `P₁` in `wythoffVarDigraph`: from any `p ∈ P₁`, no legal move in
`wythoffVarDigraph` lands in `P₁` (Lemma `\ref{frompnotp}`). -/
theorem from_p1_not_p1 {p q : ℕ × ℕ} (hp : p ∈ P₁) (hadj : wythoffVarDigraph.Adj p q) :
    q ∉ P₁ := by
  rw [wythoffVarDigraph_adj_iff, ← mem_moveSet_iff] at hadj
  have hempty := moveSet_inter_P₁_eq_empty_of_notMem_terminal hp hadj.1
  intro hq1
  have hmem : q ∈ moveSet p ∩ P₁ := ⟨hadj.2, hq1⟩
  rw [hempty] at hmem
  exact hmem

/-- Diagonal move from any `p ∈ P₀ \ P₁` directly to a position `r ∈ P₁`
(companion to Lemma `\ref{formptopg}`). -/
theorem diag_to_p1_of_mem_p0 {p : ℕ × ℕ} (hp0 : p ∈ P₀) (hp1 : p ∉ P₁) :
    ∃ r ∈ M₃ p, r ∈ P₁ := by
  rcases mem_P₀_iff.mp hp0 with ⟨k, rfl | rfl⟩
  · cases k with
    | zero =>
      exfalso
      apply hp1
      have ha0 : a₁ 0 = 0 := Digraph.wythoffLower_zero
      have hu0 : a₂ 0 = 0 := Digraph.wythoffUpper_zero
      rw [ha0, hu0]
      exact mem_P₁_iff.mpr (.inr (.inr (.inl rfl)))
    | succ n =>
      refine ⟨(b₁ n, b₂ n), ?_, mem_P₁_iff.mpr (.inl ⟨n, rfl⟩)⟩
      rw [Digraph.mem_wythoffDiagMoves_iff]
      have hle : b₁ n ≤ a₁ n := b₁_le_a₁ n
      have hlt : a₁ n < a₁ (n + 1) := Digraph.wythoffLower_strictMono (Nat.lt_succ_self n)
      have ha2 : a₂ (n + 1) = a₁ (n + 1) + (n + 1) := Digraph.wythoffUpper_eq_add (n + 1)
      have hb2 : b₂ n = b₁ n + n + 1 := b₂_eq_b₁_add n
      refine ⟨a₁ (n + 1) - b₁ n, by omega, by omega, by omega⟩
  · cases k with
    | zero =>
      exfalso
      apply hp1
      have ha0 : a₁ 0 = 0 := Digraph.wythoffLower_zero
      have hu0 : a₂ 0 = 0 := Digraph.wythoffUpper_zero
      rw [ha0, hu0]
      exact mem_P₁_iff.mpr (.inr (.inr (.inl rfl)))
    | succ n =>
      refine ⟨(b₂ n, b₁ n), ?_, mem_P₁_iff.mpr (.inr (.inl ⟨n, rfl⟩))⟩
      rw [Digraph.mem_wythoffDiagMoves_iff]
      have hle : b₁ n ≤ a₁ n := b₁_le_a₁ n
      have hlt : a₁ n < a₁ (n + 1) := Digraph.wythoffLower_strictMono (Nat.lt_succ_self n)
      have ha2 : a₂ (n + 1) = a₁ (n + 1) + (n + 1) := Digraph.wythoffUpper_eq_add (n + 1)
      have hb2 : b₂ n = b₁ n + n + 1 := b₂_eq_b₁_add n
      refine ⟨a₁ (n + 1) - b₁ n, by omega, by omega, by omega⟩

/-- Diagonal bridge through `P₀` into `P₁`: if `p ∉ P₁` can reach some `q ∈ P₀` via a diagonal
move `M₃`, then `p` can reach some `r ∈ P₁` via a diagonal move `M₃` (Lemma `\ref{formptopg}`). -/
theorem from_p0_diag_to_p1 {p : ℕ × ℕ} (hp : p ∉ P₁) (h : ∃ q ∈ M₃ p, q ∈ P₀) :
    ∃ r ∈ M₃ p, r ∈ P₁ := by
  obtain ⟨q, hqM, hq0⟩ := h
  by_cases hq_zero : q = (0, 0)
  · subst hq_zero
    rw [Digraph.mem_wythoffDiagMoves_iff] at hqM
    obtain ⟨t, ht1, ht1', ht2'⟩ := hqM
    have hp11 : p ≠ (1, 1) := by
      intro heq
      apply hp
      rw [heq]
      exact mem_P₁_iff.mpr (.inr (.inr (.inr rfl)))
    have ht2 : 2 ≤ t := by
      by_contra hlt
      have ht_eq : t = 1 := by omega
      apply hp11
      ext <;> simp at ht1' ht2' <;> omega
    refine ⟨(1, 1), ?_, mem_P₁_iff.mpr (.inr (.inr (.inr rfl)))⟩
    rw [Digraph.mem_wythoffDiagMoves_iff]
    refine ⟨t - 1, by omega, ?_, ?_⟩ <;> simp at ht1' ht2' <;> omega
  · have hq1 : q ∉ P₁ := by
      intro hqP1
      have hmem : q ∈ P₀ ∩ P₁ := ⟨hq0, hqP1⟩
      rw [P₀_inter_P₁_eq_singleton_zero, Set.mem_singleton_iff] at hmem
      exact hq_zero hmem
    obtain ⟨r, hrM, hr1⟩ := diag_to_p1_of_mem_p0 hq0 hq1
    exact ⟨r, Digraph.wythoffDiagMoves_trans hqM hrM, hr1⟩

end Papers.arxiv_2510_11767

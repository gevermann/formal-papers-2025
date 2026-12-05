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

public import Papers.arxiv_2510_11767.VariantSequences

import Mathlib.Tactic.Linarith

/-!
# External Domination of `P₁` and Variant Wythoff's Theorem (`arXiv:2510.11767v3`, Section 3)

This module formalizes the illustrative region examples, the two external-domination lemmas,
and the main characterization of the $\mathcal{P}$-positions of the variant of Wythoff's game
in Section 3 of Kahori Komaki, Ryohei Miyadera, and Aoi Murakami, *A Variant of Wythoff's Game
Defined by Hofstadter's G-Sequence* (`arXiv:2510.11767v3`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.11767».example_one_blue`,
  `Papers.«arxiv-2510.11767».example_one_left`,
  `Papers.«arxiv-2510.11767».example_one_right`: concrete verification of the blue, yellow/red,
  and green/red regions around $(3, 5)$ and $(10, 6)$ (Example `\ref{examfortwofigures}`).
* `Papers.«arxiv-2510.11767».example_two_blue`,
  `Papers.«arxiv-2510.11767».example_two_left`,
  `Papers.«arxiv-2510.11767».example_two_right`: concrete verification of the blue, yellow/red,
  and green/red regions around $(4, 7)$ and $(15, 9)$ (Example `\ref{examfortwofigures2}`).
* `Papers.«arxiv-2510.11767».from_n_to_p_lemma1b`,
  `Papers.«arxiv-2510.11767».from_n_to_p_lemma1b'`: external domination on rows
  $y \in \{a_1(n), a_1(n) - 1\}$ when $a_1(n) = a_2(m) + 1$ (Lemma `\ref{fromntoplemma1b}`).
* `Papers.«arxiv-2510.11767».from_n_to_p_lemma2b`: external domination on rows
  $y \in \{a_1(n), a_1(n) - 1\}$ when $a_1(n) = a_1(n - 1) + 1 = a_2(m) + 2$
  (Lemma `\ref{fromntoplemma2b}`).
* `Papers.«arxiv-2510.11767».moveSet_inter_P₁_nonempty_of_notMem`,
  `Papers.«arxiv-2510.11767».from_not_p1_to_p1`: global external domination of `P₁`
  (Lemma `\ref{fromntoplemma}`).
* `Papers.«arxiv-2510.11767».isPPosition_wythoffVar_iff`,
  `Papers.«arxiv-2510.11767».setOf_isPPosition_wythoffVar_eq_P₁`,
  `Papers.«arxiv-2510.11767».grundy_wythoffVar_eq_zero_iff`: main theorem identifying `P₁` as
  the $\mathcal{P}$-position set (and Grundy-zero locus) of `wythoffVarDigraph`
  (Theorem `\ref{theoremforwythoffandvar}`).

## Source correspondence

* `variant_of_Wythoff.tex` (`arXiv:2510.11767v3`, Section 3):
  * Example `\ref{examfortwofigures}` (lines 615–647): `example_one_blue`, `example_one_left`,
    `example_one_right`.
  * Example `\ref{examfortwofigures2}` (lines 765–773): `example_two_blue`, `example_two_left`,
    `example_two_right`.
  * Lemma `\ref{fromntoplemma1b}` (lines 675–763): `from_n_to_p_lemma1b`,
    `from_n_to_p_lemma1b'`.
  * Lemma `\ref{fromntoplemma2b}` (lines 790–872): `from_n_to_p_lemma2b`.
  * Lemma `\ref{fromntoplemma}` (lines 876–888): `moveSet_inter_P₁_nonempty_of_notMem`,
    `from_not_p1_to_p1`.
  * Theorem `\ref{theoremforwythoffandvar}` (lines 893–899): `isPPosition_wythoffVar_iff`,
    `setOf_isPPosition_wythoffVar_eq_P₁`, `grundy_wythoffVar_eq_zero_iff`.
-/

public section

namespace Papers.arxiv_2510_11767

open Function Relation Set

private lemma a₁_zero_val : a₁ 0 = 0 := Digraph.wythoffLower_zero
private lemma a₁_one_val : a₁ 1 = 1 := Digraph.wythoffLower_values.2.1
private lemma a₁_two_val : a₁ 2 = 3 := Digraph.wythoffLower_values.2.2.1
private lemma a₁_three_val : a₁ 3 = 4 := Digraph.wythoffLower_values.2.2.2.1
private lemma a₁_four_val : a₁ 4 = 6 := Digraph.wythoffLower_values.2.2.2.2.1
private lemma a₁_five_val : a₁ 5 = 8 := Digraph.wythoffLower_values.2.2.2.2.2
private lemma a₂_zero_val : a₂ 0 = 0 := Digraph.wythoffUpper_zero
private lemma a₂_one_val : a₂ 1 = 2 := Digraph.wythoffUpper_values.2.1
private lemma a₂_two_val : a₂ 2 = 5 := Digraph.wythoffUpper_values.2.2.1
private lemma a₂_three_val : a₂ 3 = 7 := Digraph.wythoffUpper_values.2.2.2.1
private lemma a₂_four_val : a₂ 4 = 10 := Digraph.wythoffUpper_values.2.2.2.2.1
private lemma a₂_five_val : a₂ 5 = 13 := Digraph.wythoffUpper_values.2.2.2.2.2
private lemma a₁_strictMono : StrictMono a₁ := Digraph.wythoffLower_strictMono
private lemma a₂_strictMono : StrictMono a₂ := Digraph.wythoffUpper_strictMono
private lemma a₂_eq_a₁_add (n : ℕ) : a₂ n = a₁ n + n := Digraph.wythoffUpper_eq_add n

private lemma a₁_six_val : a₁ 6 = 9 := by
  have h5 := a₁_five_val; have ha4 := a₂_four_val
  have hstep := a₁_succ_sub 5
  change a₁ 6 - a₁ 5 = 1 ∨ a₁ 6 - a₁ 5 = 2 at hstep
  have hlt : a₁ 5 < a₁ 6 := a₁_strictMono (by omega : 5 < 6)
  have hne : a₁ 6 ≠ a₂ 4 := fun heq ↦ Set.disjoint_left.mp disjoint_A₁_pos_A₂_pos
    ⟨6, Set.mem_Ioi.mpr (by omega), rfl⟩ ⟨4, Set.mem_Ioi.mpr (by omega), heq.symm⟩
  omega

private lemma a₂_six_val : a₂ 6 = 15 := by
  have h := a₂_eq_a₁_add 6; have h6 := a₁_six_val; omega

private lemma variantG_three_val : variantG 3 = 1 := by
  refine variantG_of_forall_ne fun m hm ↦ ?_
  have h3 := a₁_three_val; have hu0 := a₂_zero_val
  have hu1 := a₂_one_val; have hu2 := a₂_two_val
  rcases lt_or_ge m 2 with hm_lt | hm_ge
  · interval_cases m <;> omega
  · have := a₂_strictMono.monotone hm_ge; omega

private lemma b₁_three_val : b₁ 3 = 4 := by
  have := b₁_add_one 3; rw [a₁_three_val, variantG_three_val] at this; omega

private lemma b₂_three_val : b₂ 3 = 8 := by rw [b₂_def, a₂_three_val, variantG_three_val]

private lemma variantG_four_val : variantG 4 = 0 := by
  have h := variantG_of_eq_add_one (show a₁ 4 = a₂ 2 + 1 by rw [a₁_four_val, a₂_two_val])
  rw [h, variantG_two]

private lemma b₁_four_val : b₁ 4 = 5 := by
  have := b₁_add_one 4; rw [a₁_four_val, variantG_four_val] at this; omega

private lemma b₂_four_val : b₂ 4 = 10 := by rw [b₂_def, a₂_four_val, variantG_four_val]

private lemma variantG_five_val : variantG 5 = 0 := by
  have h := variantG_of_eq_add_one (show a₁ 5 = a₂ 3 + 1 by rw [a₁_five_val, a₂_three_val])
  rw [h, variantG_three_val]

private lemma b₁_five_val : b₁ 5 = 7 := by
  have := b₁_add_one 5; rw [a₁_five_val, variantG_five_val] at this; omega

private lemma b₂_five_val : b₂ 5 = 13 := by rw [b₂_def, a₂_five_val, variantG_five_val]

private lemma variantG_six_val : variantG 6 = 1 := by
  refine variantG_of_forall_ne fun t ht ↦ ?_
  have h6 := a₁_six_val; have h3 := a₂_three_val; have h4 := a₂_four_val
  rcases le_or_gt t 3 with hle | hgt
  · have := a₂_strictMono.monotone hle; omega
  · have := a₂_strictMono.monotone (by omega : 4 ≤ t); omega

private lemma b₁_six_val : b₁ 6 = 9 := by
  have := b₁_add_one 6; rw [a₁_six_val, variantG_six_val] at this; omega

private lemma b₂_six_val : b₂ 6 = 16 := by rw [b₂_def, a₂_six_val, variantG_six_val]

private lemma a₂_sub_pred_ge_two {m : ℕ} (hm : 1 ≤ m) : a₂ (m - 1) + 2 ≤ a₂ m := by
  have hsub : m - 1 + 1 = m := by omega
  have hstep := a₂_succ_sub (m - 1)
  rw [hsub] at hstep
  have hlt : a₂ (m - 1) < a₂ m := a₂_strictMono (by omega : m - 1 < m)
  omega

private lemma a₂_add_two_le_succ (m : ℕ) : a₂ m + 2 ≤ a₂ (m + 1) := by
  have hstep := a₂_succ_sub m
  have hlt : a₂ m < a₂ (m + 1) := a₂_strictMono (Nat.lt_succ_self m)
  omega

private lemma one_le_a₁ {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a₁ n := by
  have h1 := a₁_one_val; have := a₁_strictMono.monotone hn; omega

private lemma mem_moveSet_horiz {x y u : ℕ} (hu : u < x) : (u, y) ∈ moveSet (x, y) := by
  rw [moveSet_def]; left; left; exact Digraph.mem_wythoffHorizMoves_iff.mpr ⟨hu, rfl⟩

private lemma mem_moveSet_vert {x y v : ℕ} (hv : v < y) : (x, v) ∈ moveSet (x, y) := by
  rw [moveSet_def]; left; right; exact Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, hv⟩

private lemma mem_moveSet_of_M₃ {p : ℕ × ℕ} (h : (M₃ p ∩ P₁).Nonempty) :
    (moveSet p ∩ P₁).Nonempty :=
  h.imp fun _ hr ↦ ⟨by rw [moveSet_def]; exact .inr hr.1, hr.2⟩

private lemma diag_mem_P₁_from_P₀_move (x y d : ℕ) (hnot : (x, y) ∉ P₁)
    (hle : a₁ d < x) (hdiff : y + a₁ d = x + a₂ d) : (M₃ (x, y) ∩ P₁).Nonempty :=
  from_p0_diag_to_p1 hnot ⟨(a₁ d, a₂ d),
    Digraph.mem_wythoffDiagMoves_iff.mpr ⟨x - a₁ d, by omega, by omega, by omega⟩,
    mem_P₀_iff.mpr ⟨d, .inl rfl⟩⟩

private lemma diag_mem_P₁_from_P₀_swap_move (x y d : ℕ) (hnot : (x, y) ∉ P₁)
    (hle : a₁ d < y) (hdiff : x + a₁ d = y + a₂ d) : (M₃ (x, y) ∩ P₁).Nonempty :=
  from_p0_diag_to_p1 hnot ⟨(a₂ d, a₁ d),
    Digraph.mem_wythoffDiagMoves_iff.mpr ⟨y - a₁ d, by omega, by omega, by omega⟩,
    mem_P₀_iff.mpr ⟨d, .inr rfl⟩⟩

private lemma one_blue_notMem_P₁ {k u : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6)
    (hu : u = 0 ∨ u = 1) : (3 + k, 5 + u) ∉ P₁ := by
  rw [mem_P₁_iff]
  rintro (⟨t, ht⟩ | ⟨t, ht⟩ | h0 | h1) <;> simp only [Prod.mk.injEq] at *
  · rcases lt_or_ge t 3 with ht3 | ht3
    · interval_cases t <;> simp [b₂_zero, b₂_one, b₁_two, b₂_two] at ht; omega
    · have := b₂_strictMono.monotone ht3; rw [b₂_three_val] at this; omega
  · rcases lt_or_ge t 4 with ht4 | ht4
    · interval_cases t <;> simp [b₁_zero, b₁_one, b₁_two, b₁_three_val] at ht <;> omega
    · have := b₂_strictMono.monotone ht4; rw [b₂_four_val] at this; omega
  · omega
  · omega

/-- Blue region of Example `\ref{examfortwofigures}` around $(3, 5)$ and $(10, 6)$: every square
$(3 + k, 5 + u)$ with $1 \le k \le 6$ and $u \in \{0, 1\}$ reaches `P₁` via `M₃`. -/
theorem example_one_blue {k u : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) (hu : u = 0 ∨ u = 1) :
    (M₃ (3 + k, 5 + u) ∩ P₁).Nonempty := by
  have hnot := one_blue_notMem_P₁ hk1 hk6 hu
  rcases le_or_gt k (2 + u) with hk_le | hk_gt
  · set d := 2 + u - k
    have ha1_le : a₁ d ≤ 3 := by
      have hle := a₁_strictMono.monotone (by omega : d ≤ 2); rw [a₁_two_val] at hle; exact hle
    have ha2_eq := a₂_eq_a₁_add d
    exact diag_mem_P₁_from_P₀_move (3 + k) (5 + u) d hnot (by omega) (by omega)
  · rcases eq_or_lt_of_le hk6 with rfl | hk_lt
    · rcases hu with rfl | rfl
      · refine ⟨(8, 4), Digraph.mem_wythoffDiagMoves_iff.mpr ⟨1, le_refl 1, rfl, rfl⟩,
          mem_P₁_iff.mpr (.inr (.inl ⟨3, by rw [b₂_three_val, b₁_three_val]⟩))⟩
      · set d := 6 - 2 - 1
        have ha1_le : a₁ d ≤ 4 := by change a₁ 3 ≤ 4; exact le_of_eq a₁_three_val
        have ha2_eq := a₂_eq_a₁_add d
        exact diag_mem_P₁_from_P₀_swap_move (3 + 6) (5 + 1) d hnot (by omega) (by omega)
    · set d := k - 2 - u
      have ha1_le : a₁ d ≤ 4 := by
        have hle := a₁_strictMono.monotone (by omega : d ≤ 3); rw [a₁_three_val] at hle; exact hle
      have ha2_eq := a₂_eq_a₁_add d
      exact diag_mem_P₁_from_P₀_swap_move (3 + k) (5 + u) d hnot (by omega) (by omega)

/-- Left (yellow/red) region of Example `\ref{examfortwofigures}`: every square
$(3 - k, 5 + u) \notin P_1$ with $k \le 3$ and $u \in \{0, 1\}$ reaches `P₁` via `M₂ ∪ M₃`. -/
theorem example_one_left {k u : ℕ} (hk : k ≤ 3) (hu : u = 0 ∨ u = 1)
    (hnot : (3 - k, 5 + u) ∉ P₁) : ((M₂ (3 - k, 5 + u) ∪ M₃ (3 - k, 5 + u)) ∩ P₁).Nonempty := by
  interval_cases k
  · rcases hu with rfl | rfl
    · obtain ⟨r, hrM, hr1⟩ := diag_to_p1_of_mem_p0
        (mem_P₀_iff.mpr ⟨2, .inl (by rw [a₁_two_val, a₂_two_val])⟩) hnot
      exact ⟨r, .inr hrM, hr1⟩
    · exact False.elim (hnot (mem_P₁_iff.mpr (.inl ⟨2, by rw [b₁_two, b₂_two]⟩)))
  · exact ⟨(2, 0), .inl (Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩),
      mem_P₁_iff.mpr (.inr (.inl ⟨1, by rw [b₂_one, b₁_one]⟩))⟩
  · exact ⟨(1, 0), .inl (Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩),
      mem_P₁_iff.mpr (.inr (.inl ⟨0, by rw [b₂_zero, b₁_zero]⟩))⟩
  · exact ⟨(0, 1), .inl (Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩),
      mem_P₁_iff.mpr (.inl ⟨0, by rw [b₁_zero, b₂_zero]⟩)⟩

/-- Right (green/red) region of Example `\ref{examfortwofigures}`: every square
$(10 + k, 6 - u) \notin P_1$ with $u \in \{0, 1\}$ reaches `P₁` via `M₁ ∪ M₃` (correcting the
paper's prose typo labeling the horizontal move $M_2$). -/
theorem example_one_right {k u : ℕ} (hu : u = 0 ∨ u = 1) (hnot : (10 + k, 6 - u) ∉ P₁) :
    ((M₁ (10 + k, 6 - u) ∪ M₃ (10 + k, 6 - u)) ∩ P₁).Nonempty := by
  cases k with
  | zero =>
    rcases hu with rfl | rfl
    · obtain ⟨r, hrM, hr1⟩ := diag_to_p1_of_mem_p0
        (mem_P₀_iff.mpr ⟨4, .inr (by rw [a₂_four_val, a₁_four_val])⟩) hnot
      exact ⟨r, .inr hrM, hr1⟩
    · exact False.elim (hnot (mem_P₁_iff.mpr (.inr (.inl ⟨4, by rw [b₂_four_val, b₁_four_val]⟩))))
  | succ k' =>
    rcases hu with rfl | rfl
    · exact ⟨(3, 6), .inl (Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩),
        mem_P₁_iff.mpr (.inl ⟨2, by rw [b₁_two, b₂_two]⟩)⟩
    · exact ⟨(10, 5), .inl (Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩),
        mem_P₁_iff.mpr (.inr (.inl ⟨4, by rw [b₂_four_val, b₁_four_val]⟩))⟩

private lemma two_blue_notMem_P₁ {k u : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10)
    (hu : u = 1 ∨ u = 2) : (4 + k, 7 + u) ∉ P₁ := by
  rw [mem_P₁_iff]
  rintro (⟨t, ht⟩ | ⟨t, ht⟩ | h0 | h1) <;> simp only [Prod.mk.injEq] at *
  · rcases lt_or_ge t 4 with ht4 | ht4
    · interval_cases t <;> simp [b₂_zero, b₂_one, b₂_two, b₁_three_val, b₂_three_val] at ht <;>
        omega
    · have := le_trans (a₂_strictMono.monotone ht4) (a₂_le_b₂ t); rw [a₂_four_val] at this; omega
  · rcases lt_or_ge t 6 with ht6 | ht6
    · interval_cases t <;>
        simp [b₁_zero, b₁_one, b₁_two, b₁_three_val, b₁_four_val, b₁_five_val] at ht <;> omega
    · have := le_trans (a₂_strictMono.monotone ht6) (a₂_le_b₂ t); rw [a₂_six_val] at this; omega
  · omega
  · omega

/-- Blue region of Example `\ref{examfortwofigures2}` around $(4, 7)$ and $(15, 9)$: every square
$(4 + k, 7 + u)$ with $1 \le k \le 10$ and $u \in \{1, 2\}$ reaches `P₁` via `M₃`. -/
theorem example_two_blue {k u : ℕ} (hk1 : 1 ≤ k) (hk10 : k ≤ 10) (hu : u = 1 ∨ u = 2) :
    (M₃ (4 + k, 7 + u) ∩ P₁).Nonempty := by
  have hnot := two_blue_notMem_P₁ hk1 hk10 hu
  by_cases hk1u2 : k = 1 ∧ u = 2
  · obtain ⟨rfl, rfl⟩ := hk1u2
    exact ⟨(4, 8), Digraph.mem_wythoffDiagMoves_iff.mpr ⟨1, le_refl 1, rfl, rfl⟩,
      mem_P₁_iff.mpr (.inl ⟨3, by rw [b₁_three_val, b₂_three_val]⟩)⟩
  · rcases le_or_gt k (3 + u) with hk_le | hk_gt
    · set d := 3 + u - k
      have ha1_le : a₁ d ≤ 4 := by
        have hle := a₁_strictMono.monotone (by omega : d ≤ 3); rw [a₁_three_val] at hle; exact hle
      have ha2_eq := a₂_eq_a₁_add d
      exact diag_mem_P₁_from_P₀_move (4 + k) (7 + u) d hnot (by omega) (by omega)
    · rcases eq_or_lt_of_le hk10 with rfl | hk_lt
      · rcases hu with rfl | rfl
        · exact ⟨(13, 7), Digraph.mem_wythoffDiagMoves_iff.mpr ⟨1, le_refl 1, rfl, rfl⟩,
            mem_P₁_iff.mpr (.inr (.inl ⟨5, by rw [b₂_five_val, b₁_five_val]⟩))⟩
        · set d := 10 - 3 - 2
          have ha1_le : a₁ d ≤ 8 := by change a₁ 5 ≤ 8; exact le_of_eq a₁_five_val
          have ha2_eq := a₂_eq_a₁_add d
          exact diag_mem_P₁_from_P₀_swap_move (4 + 10) (7 + 2) d hnot (by omega) (by omega)
      · by_cases hk9u1 : k = 9 ∧ u = 1
        · obtain ⟨rfl, rfl⟩ := hk9u1
          exact diag_to_p1_of_mem_p0
            (mem_P₀_iff.mpr ⟨5, .inr (by rw [a₂_five_val, a₁_five_val])⟩) hnot
        · set d := k - 3 - u
          have ha2_eq := a₂_eq_a₁_add d
          rcases hu with rfl | rfl
          · have ha1_le : a₁ d ≤ 6 := by
              have hle := a₁_strictMono.monotone (by omega : d ≤ 4)
              rw [a₁_four_val] at hle; exact hle
            exact diag_mem_P₁_from_P₀_swap_move (4 + k) (7 + 1) d hnot (by omega) (by omega)
          · have ha1_le : a₁ d ≤ 8 := by
              have hle := a₁_strictMono.monotone (by omega : d ≤ 5)
              rw [a₁_five_val] at hle; exact hle
            exact diag_mem_P₁_from_P₀_swap_move (4 + k) (7 + 2) d hnot (by omega) (by omega)

/-- Left (yellow/red) region of Example `\ref{examfortwofigures2}`: every square
$(4 - k, 7 + u) \notin P_1$ with $k \le 4$ and $u \in \{1, 2\}$ reaches `P₁` via `M₂`. -/
theorem example_two_left {k u : ℕ} (hk : k ≤ 4) (hu : u = 1 ∨ u = 2)
    (hnot : (4 - k, 7 + u) ∉ P₁) : (M₂ (4 - k, 7 + u) ∩ P₁).Nonempty := by
  interval_cases k
  · rcases hu with rfl | rfl
    · exact False.elim (hnot (mem_P₁_iff.mpr (.inl ⟨3, by rw [b₁_three_val, b₂_three_val]⟩)))
    · exact ⟨(4, 8), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
        mem_P₁_iff.mpr (.inl ⟨3, by rw [b₁_three_val, b₂_three_val]⟩)⟩
  · exact ⟨(3, 6), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
      mem_P₁_iff.mpr (.inl ⟨2, by rw [b₁_two, b₂_two]⟩)⟩
  · exact ⟨(2, 0), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
      mem_P₁_iff.mpr (.inr (.inl ⟨1, by rw [b₂_one, b₁_one]⟩))⟩
  · exact ⟨(1, 0), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
      mem_P₁_iff.mpr (.inr (.inl ⟨0, by rw [b₂_zero, b₁_zero]⟩))⟩
  · exact ⟨(0, 1), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
      mem_P₁_iff.mpr (.inl ⟨0, by rw [b₁_zero, b₂_zero]⟩)⟩

/-- Right (green/red) region of Example `\ref{examfortwofigures2}`: every square
$(15 + k, 9 - u) \notin P_1$ with $u \in \{0, 1\}$ reaches `P₁` via `M₁ ∪ M₃`. -/
theorem example_two_right {k u : ℕ} (hu : u = 0 ∨ u = 1) (hnot : (15 + k, 9 - u) ∉ P₁) :
    ((M₁ (15 + k, 9 - u) ∪ M₃ (15 + k, 9 - u)) ∩ P₁).Nonempty := by
  cases k with
  | zero =>
    rcases hu with rfl | rfl
    · obtain ⟨r, hrM, hr1⟩ := diag_to_p1_of_mem_p0
        (mem_P₀_iff.mpr ⟨6, .inr (by rw [a₂_six_val, a₁_six_val])⟩) hnot
      exact ⟨r, .inr hrM, hr1⟩
    · exact ⟨(4, 8), .inl (Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩),
        mem_P₁_iff.mpr (.inl ⟨3, by rw [b₁_three_val, b₂_three_val]⟩)⟩
  | succ k' =>
    rcases hu with rfl | rfl
    · cases k' with
      | zero =>
        exact False.elim (hnot (mem_P₁_iff.mpr (.inr (.inl ⟨6, by rw [b₂_six_val, b₁_six_val]⟩))))
      | succ j =>
        exact ⟨(16, 9), .inl (Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩),
          mem_P₁_iff.mpr (.inr (.inl ⟨6, by rw [b₂_six_val, b₁_six_val]⟩))⟩
    · exact ⟨(4, 8), .inl (Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩),
        mem_P₁_iff.mpr (.inl ⟨3, by rw [b₁_three_val, b₂_three_val]⟩)⟩

private lemma two_le_and_pred_two_of_a₁_eq_a₂_add_one {n m : ℕ} (hm : 1 ≤ m)
    (h : a₁ n = a₂ m + 1) : 2 ≤ n ∧ a₁ n = a₁ (n - 1) + 2 := by
  have ha2_m : 2 ≤ a₂ m := by
    have := a₂_strictMono.monotone hm; rw [a₂_one_val] at this; exact this
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n ≤ 1 := by omega
    interval_cases n
    · rw [a₁_zero_val] at h; omega
    · rw [a₁_one_val] at h; omega
  have hsub : n - 1 + 1 = n := by omega
  have hstep := a₁_succ_sub (n - 1)
  rw [hsub] at hstep
  have hlt : a₁ (n - 1) < a₁ n := a₁_strictMono (by omega : n - 1 < n)
  rcases hstep with h1 | h2
  · exfalso
    exact Set.disjoint_left.mp disjoint_A₁_pos_A₂_pos
      ⟨n - 1, Set.mem_Ioi.mpr (by omega), rfl⟩ ⟨m, Set.mem_Ioi.mpr hm, by omega⟩
  · exact ⟨hn2, by omega⟩

private lemma lemma1b_blue {n m x y : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h1 : a₁ n = a₂ m + 1)
    (hnot : (x, y) ∉ P₁) (hy : y = a₁ n ∨ y + 1 = a₁ n)
    (hx_lo : a₁ m + 1 ≤ x) (hx_hi : x ≤ a₂ n - 1) : (moveSet (x, y) ∩ P₁).Nonempty := by
  obtain ⟨hn2, hpred⟩ := two_le_and_pred_two_of_a₁_eq_a₂_add_one hm h1
  have hn_pos : 0 < n := hn
  have ha2_m := a₂_eq_a₁_add m; have ha2_n := a₂_eq_a₁_add n; have := one_le_a₁ hm
  set k := x - a₁ m
  have hk_hi : k ≤ m + n := by omega
  rcases hy with rfl | hy_pred
  · rcases le_or_gt k (m + 1) with hk_le | hk_gt
    · set d := m + 1 - k
      have ha1_le : a₁ d ≤ a₁ m := a₁_strictMono.monotone (by omega : d ≤ m)
      have ha2_d := a₂_eq_a₁_add d
      exact mem_moveSet_of_M₃ (diag_mem_P₁_from_P₀_move x (a₁ n) d hnot (by omega) (by omega))
    · set d := k - m - 1
      have ha1_le : a₁ d ≤ a₁ (n - 1) := a₁_strictMono.monotone (by omega : d ≤ n - 1)
      have ha2_d := a₂_eq_a₁_add d
      exact mem_moveSet_of_M₃
        (diag_mem_P₁_from_P₀_swap_move x (a₁ n) d hnot (by omega) (by omega))
  · have hy_eq : y = a₂ m := by omega
    rcases le_or_gt k m with hk_le | hk_gt
    · set d := m - k
      have ha1_le : a₁ d ≤ a₁ m := a₁_strictMono.monotone (by omega : d ≤ m)
      have ha2_d := a₂_eq_a₁_add d
      exact mem_moveSet_of_M₃ (diag_mem_P₁_from_P₀_move x y d hnot (by omega) (by omega))
    · rcases eq_or_lt_of_le hk_hi with hk_eq | hk_lt
      · have hb1_le := b₁_le_a₁ (n - 1); have hb2_eq := b₂_eq_b₁_add (n - 1)
        exact mem_moveSet_of_M₃ ⟨(b₂ (n - 1), b₁ (n - 1)),
          Digraph.mem_wythoffDiagMoves_iff.mpr ⟨y - b₁ (n - 1), by omega, by omega, by omega⟩,
          mem_P₁_iff.mpr (.inr (.inl ⟨n - 1, rfl⟩))⟩
      · set d := k - m
        have ha1_le : a₁ d ≤ a₁ (n - 1) := a₁_strictMono.monotone (by omega : d ≤ n - 1)
        have ha2_d := a₂_eq_a₁_add d
        exact mem_moveSet_of_M₃ (diag_mem_P₁_from_P₀_swap_move x y d hnot (by omega) (by omega))

private lemma lemma1b_left {n m x y : ℕ} (hm : 1 ≤ m) (h1 : a₁ n = a₂ m + 1)
    (hnot : (x, y) ∉ P₁) (hy : y = a₁ n ∨ y + 1 = a₁ n)
    (hx_le : x ≤ a₁ m) : (moveSet (x, y) ∩ P₁).Nonempty := by
  have ha1_m_pos : 1 ≤ a₁ m := one_le_a₁ hm
  have ha2_m := a₂_eq_a₁_add m; have ha2_pred := a₂_sub_pred_ge_two hm
  rcases eq_or_lt_of_le hx_le with rfl | hx_lt
  · rcases hy with hy_eq | hy_pred
    · have hgm : variantG m = 0 := by
        rcases variantG_eq_zero_or_one m with h0 | h1g
        · exact h0
        · exfalso; apply hnot
          have hb1 : b₁ m = a₁ m := by have := b₁_add_one m; omega
          have hb2 : b₂ m = a₂ m + 1 := by rw [b₂_def, h1g]
          exact mem_P₁_iff.mpr (.inl ⟨m, by rw [hb1, hb2, ← h1, hy_eq]⟩)
      have hb1 : b₁ m = a₁ m - 1 := by have := b₁_add_one m; omega
      have hb2 : b₂ m = a₂ m := by rw [b₂_def, hgm, add_zero]
      exact mem_moveSet_of_M₃ ⟨(b₁ m, b₂ m),
        Digraph.mem_wythoffDiagMoves_iff.mpr ⟨1, le_refl 1, by omega, by omega⟩,
        mem_P₁_iff.mpr (.inl ⟨m, rfl⟩)⟩
    · have hy_eq : y = a₂ m := by omega
      exact mem_moveSet_of_M₃
        (diag_to_p1_of_mem_p0 (mem_P₀_iff.mpr ⟨m, .inl (by rw [hy_eq])⟩) hnot)
  · have hx_cov : x ∈ B₁ ∪ B₂ := by rw [B₁_union_B₂]; trivial
    rw [Set.mem_union, mem_B₁_iff, mem_B₂_iff] at hx_cov
    rcases hx_cov with ⟨t, ht⟩ | ⟨t, ht⟩
    · change b₁ t = x at ht
      have htm : t ≤ m := by
        by_contra hgt
        have hlt_b : b₁ m < b₁ t := b₁_lt_of_lt_of_ge_two (Nat.not_le.mp hgt) (by omega)
        have := b₁_add_one m; omega
      rcases eq_or_lt_of_le htm with rfl | ht_lt
      · have hgm : variantG t = 0 := by
          have := b₁_add_one t; have := variantG_eq_zero_or_one t; omega
        have hb2_t : b₂ t = a₂ t := by rw [b₂_def, hgm, add_zero]
        rcases hy with hy_eq | hy_pred
        · exact ⟨(b₁ t, b₂ t), ht ▸ mem_moveSet_vert (by omega), mem_P₁_iff.mpr (.inl ⟨t, rfl⟩)⟩
        · exact False.elim (hnot (mem_P₁_iff.mpr (.inl ⟨t, by rw [ht, hb2_t]; ext <;> omega⟩)))
      · have := b₂_strictMono.monotone (by omega : t ≤ m - 1)
        have := b₂_le_a₂_add_one (m - 1)
        exact ⟨(b₁ t, b₂ t), ht ▸ mem_moveSet_vert (by omega), mem_P₁_iff.mpr (.inl ⟨t, rfl⟩)⟩
    · change b₂ t = x at ht
      have ht_lt : t < m := by
        by_contra hge
        have := b₂_strictMono.monotone (Nat.not_lt.mp hge); have := a₂_le_b₂ m; omega
      have := a₁_strictMono.monotone (le_of_lt ht_lt); have := b₁_le_a₁ t
      exact ⟨(b₂ t, b₁ t), ht ▸ mem_moveSet_vert (by omega),
        mem_P₁_iff.mpr (.inr (.inl ⟨t, rfl⟩))⟩

private lemma lemma1b_right {n m x y : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h1 : a₁ n = a₂ m + 1)
    (hnot : (x, y) ∉ P₁) (hy : y = a₁ n ∨ y + 1 = a₁ n)
    (hx_ge : a₂ n ≤ x) : (moveSet (x, y) ∩ P₁).Nonempty := by
  have hn_pos : 0 < n := hn; have hm_pos : 0 < m := hm
  have hg_rel : variantG n = 1 - variantG m := variantG_of_eq_add_one h1
  have hgm_le := variantG_le_one m
  have ha2_n := a₂_eq_a₁_add n; have ha2_m := a₂_eq_a₁_add m; have := one_le_a₁ hm
  rcases variantG_eq_zero_or_one n with hgn | hgn
  · have hgm : variantG m = 1 := by omega
    rcases hy with hy_eq | hy_pred
    · have hb1_m : b₁ m = a₁ m := by have := b₁_add_one m; omega
      have hb2_m : b₂ m = y := by rw [b₂_def, hgm]; omega
      exact ⟨(b₁ m, b₂ m), hb2_m ▸ mem_moveSet_horiz (by omega), mem_P₁_iff.mpr (.inl ⟨m, rfl⟩)⟩
    · have hb1_n : b₁ n = y := by have := b₁_add_one n; omega
      have hb2_n : b₂ n = a₂ n := by rw [b₂_def, hgn, add_zero]
      have hlt_x : a₂ n < x := by
        by_contra hle
        exact hnot (mem_P₁_iff.mpr (.inr (.inl ⟨n, by rw [hb2_n, hb1_n]; ext <;> omega⟩)))
      exact ⟨(b₂ n, b₁ n), hb1_n ▸ mem_moveSet_horiz (by omega),
        mem_P₁_iff.mpr (.inr (.inl ⟨n, rfl⟩))⟩
  · have hgm : variantG m = 0 := by omega
    rcases hy with hy_eq | hy_pred
    · have hb1_n : b₁ n = y := by have := b₁_add_one n; omega
      have hb2_n : b₂ n = a₂ n + 1 := by rw [b₂_def, hgn]
      rcases lt_trichotomy x (a₂ n + 1) with hlt | heq | hgt
      · exact mem_moveSet_of_M₃
          (diag_to_p1_of_mem_p0 (mem_P₀_iff.mpr ⟨n, .inr (by ext <;> omega)⟩) hnot)
      · exact False.elim (hnot (mem_P₁_iff.mpr (.inr (.inl ⟨n, by rw [hb2_n, hb1_n, heq]⟩))))
      · exact ⟨(b₂ n, b₁ n), hb1_n ▸ mem_moveSet_horiz (by omega),
          mem_P₁_iff.mpr (.inr (.inl ⟨n, rfl⟩))⟩
    · have hb1_m : b₁ m = a₁ m - 1 := by have := b₁_add_one m; omega
      have hb2_m : b₂ m = y := by rw [b₂_def, hgm, add_zero]; omega
      exact ⟨(b₁ m, b₂ m), hb2_m ▸ mem_moveSet_horiz (by omega), mem_P₁_iff.mpr (.inl ⟨m, rfl⟩)⟩

/-- External domination on rows $y \in \{a_1(n), a_1(n) - 1\}$ when $a_1(n) = a_2(m) + 1$
(Lemma `\ref{fromntoplemma1b}`). -/
theorem from_n_to_p_lemma1b {n m x y : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h1 : a₁ n = a₂ m + 1)
    (hnot : (x, y) ∉ P₁) (hy : y = a₁ n ∨ y + 1 = a₁ n) : (moveSet (x, y) ∩ P₁).Nonempty := by
  have ha2_n := a₂_eq_a₁_add n; have ha2_m := a₂_eq_a₁_add m
  rcases le_or_gt x (a₁ m) with hx_le | hx_gt
  · exact lemma1b_left hm h1 hnot hy hx_le
  · rcases le_or_gt x (a₂ n - 1) with hx_mid | hx_hi
    · exact lemma1b_blue hn hm h1 hnot hy hx_gt hx_mid
    · exact lemma1b_right hn hm h1 hnot hy (by omega)

/-- Subtraction-form corollary of Lemma `\ref{fromntoplemma1b}` with hypothesis
`y = a₁ n ∨ y = a₁ n - 1`. -/
theorem from_n_to_p_lemma1b' {n m x y : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h1 : a₁ n = a₂ m + 1)
    (hnot : (x, y) ∉ P₁) (hy : y = a₁ n ∨ y = a₁ n - 1) : (moveSet (x, y) ∩ P₁).Nonempty := by
  have := one_le_a₁ hn
  exact from_n_to_p_lemma1b hn hm h1 hnot (hy.imp id (fun h ↦ by omega))

private lemma lemma2b_params {n m : ℕ} (hm : 1 ≤ m)
    (h1 : a₁ n = a₁ (n - 1) + 1) (h2 : a₁ n = a₂ m + 2) :
    2 ≤ n ∧ variantG n = 1 ∧ variantG (n - 1) = 1 - variantG m := by
  have ha2_m : 2 ≤ a₂ m := by
    have := a₂_strictMono.monotone hm; rw [a₂_one_val] at this; exact this
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n ≤ 1 := by omega
    interval_cases n
    · rw [a₁_zero_val] at h2; omega
    · rw [a₁_one_val] at h2; omega
  have hgn : variantG n = 1 := by
    refine variantG_of_forall_ne fun k hk ↦ ?_
    rcases le_or_gt k m with hle | hgt
    · have := a₂_strictMono.monotone hle; omega
    · have := a₂_strictMono.monotone (by omega : m + 1 ≤ k); have := a₂_add_two_le_succ m; omega
  exact ⟨hn2, hgn, variantG_of_eq_add_one (by omega)⟩

private lemma lemma2b_blue {n m x y : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h1 : a₁ n = a₁ (n - 1) + 1) (h2 : a₁ n = a₂ m + 2)
    (hnot : (x, y) ∉ P₁) (hy : y = a₁ n ∨ y = a₁ n - 1)
    (hx_lo : a₁ m + 1 ≤ x) (hx_hi : x ≤ a₂ n - 1) : (moveSet (x, y) ∩ P₁).Nonempty := by
  obtain ⟨hn2, _, _⟩ := lemma2b_params hm h1 h2
  have hn_pos : 0 < n := hn
  have ha2_m := a₂_eq_a₁_add m; have ha2_n := a₂_eq_a₁_add n; have := one_le_a₁ hm
  set k := x - a₁ m
  have hk_hi : k ≤ m + n + 1 := by omega
  rcases hy with rfl | hy_pred
  · by_cases hk_one : k = 1
    · have hb1_m := b₁_add_one m; have hb2_m := b₂_def m
      rcases variantG_eq_zero_or_one m with hgm | hgm
      · exact mem_moveSet_of_M₃ ⟨(b₁ m, b₂ m),
          Digraph.mem_wythoffDiagMoves_iff.mpr ⟨2, by omega, by omega, by omega⟩,
          mem_P₁_iff.mpr (.inl ⟨m, rfl⟩)⟩
      · exact mem_moveSet_of_M₃ ⟨(b₁ m, b₂ m),
          Digraph.mem_wythoffDiagMoves_iff.mpr ⟨1, by omega, by omega, by omega⟩,
          mem_P₁_iff.mpr (.inl ⟨m, rfl⟩)⟩
    · rcases le_or_gt k (m + 2) with hk_le | hk_gt
      · set d := m + 2 - k
        have ha1_le : a₁ d ≤ a₁ m := a₁_strictMono.monotone (by omega : d ≤ m)
        have ha2_d := a₂_eq_a₁_add d
        exact mem_moveSet_of_M₃ (diag_mem_P₁_from_P₀_move x (a₁ n) d hnot (by omega) (by omega))
      · set d := k - m - 2
        have ha1_le : a₁ d ≤ a₁ (n - 1) := a₁_strictMono.monotone (by omega : d ≤ n - 1)
        have ha2_d := a₂_eq_a₁_add d
        exact mem_moveSet_of_M₃
          (diag_mem_P₁_from_P₀_swap_move x (a₁ n) d hnot (by omega) (by omega))
  · have hy_eq : y = a₁ (n - 1) := by omega
    rcases le_or_gt k (m + 1) with hk_le | hk_gt
    · set d := m + 1 - k
      have ha1_le : a₁ d ≤ a₁ m := a₁_strictMono.monotone (by omega : d ≤ m)
      have ha2_d := a₂_eq_a₁_add d
      exact mem_moveSet_of_M₃ (diag_mem_P₁_from_P₀_move x y d hnot (by omega) (by omega))
    · rcases eq_or_lt_of_le hk_hi with hk_eq | hk_lt
      · have hg_pred : variantG (n - 1) = 0 := by
          rcases variantG_eq_zero_or_one (n - 1) with h0 | h1g
          · exact h0
          · exfalso; apply hnot
            have hb1 : b₁ (n - 1) = a₁ (n - 1) := by have := b₁_add_one (n - 1); omega
            have hb2 : b₂ (n - 1) = a₂ (n - 1) + 1 := by rw [b₂_def, h1g]
            have ha2_pred := a₂_eq_a₁_add (n - 1)
            exact mem_P₁_iff.mpr (.inr (.inl ⟨n - 1, by ext <;> omega⟩))
        have hb1_pred := b₁_add_one (n - 1); have hb2_pred := b₂_def (n - 1)
        have ha2_pred := a₂_eq_a₁_add (n - 1); have := one_le_a₁ (by omega : 1 ≤ n - 1)
        exact mem_moveSet_of_M₃ ⟨(b₂ (n - 1), b₁ (n - 1)),
          Digraph.mem_wythoffDiagMoves_iff.mpr ⟨1, le_refl 1, by omega, by omega⟩,
          mem_P₁_iff.mpr (.inr (.inl ⟨n - 1, rfl⟩))⟩
      · rcases eq_or_lt_of_le (by omega : k ≤ m + n) with hk_eq' | hk_lt'
        · have ha2_pred := a₂_eq_a₁_add (n - 1)
          exact mem_moveSet_of_M₃
            (diag_to_p1_of_mem_p0 (mem_P₀_iff.mpr ⟨n - 1, .inr (by ext <;> omega)⟩) hnot)
        · set d := k - m - 1
          have := a₁_strictMono (by omega : d < n - 1); have := a₂_eq_a₁_add d
          exact mem_moveSet_of_M₃ (diag_mem_P₁_from_P₀_swap_move x y d hnot (by omega) (by omega))

private lemma lemma2b_left {n m x y : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h1 : a₁ n = a₁ (n - 1) + 1) (h2 : a₁ n = a₂ m + 2)
    (hnot : (x, y) ∉ P₁) (hy : y = a₁ n ∨ y = a₁ n - 1)
    (hx_le : x ≤ a₁ m) : (moveSet (x, y) ∩ P₁).Nonempty := by
  have ha1_m_pos : 1 ≤ a₁ m := one_le_a₁ hm; have := one_le_a₁ hn
  have ha2_m := a₂_eq_a₁_add m; have ha2_pred := a₂_sub_pred_ge_two hm
  have hx_cov : x ∈ B₁ ∪ B₂ := by rw [B₁_union_B₂]; trivial
  rw [Set.mem_union, mem_B₁_iff, mem_B₂_iff] at hx_cov
  rcases hx_cov with ⟨t, ht⟩ | ⟨t, ht⟩
  · change b₁ t = x at ht
    have htm : t ≤ m := by
      by_contra hgt
      have hmt : m < t := Nat.not_le.mp hgt
      have := b₁_monotone (by omega : m + 1 ≤ t)
      have := b₁_add_one (m + 1); have := a₁_strictMono (by omega : m < m + 1)
      have hle_x : a₁ m ≤ b₁ t := by omega
      rcases variantG_eq_zero_or_one t with hgt0 | hgt1
      · have hex : ∃ r : ℕ, a₁ t = a₂ r + 1 := by
          by_contra hnone; push Not at hnone; have := variantG_of_forall_ne hnone; omega
        obtain ⟨r, hr⟩ := hex
        have hb1_t : b₁ t = a₂ r := by have := b₁_add_one t; omega
        have hb1_pos : 0 < b₁ t := zero_lt_b₁_of_two_le (by omega)
        have hr_pos : 1 ≤ r := by
          by_contra hr0
          have hr_eq : r = 0 := by omega
          subst hr_eq; rw [a₂_zero_val] at hb1_t; omega
        have hne : a₁ m ≠ a₂ r := fun heq ↦ Set.disjoint_left.mp disjoint_A₁_pos_A₂_pos
          ⟨m, Set.mem_Ioi.mpr hm, rfl⟩ ⟨r, Set.mem_Ioi.mpr hr_pos, heq.symm⟩
        omega
      · have hb1_t : b₁ t = a₁ t := by have := b₁_add_one t; omega
        have := a₁_strictMono hmt; omega
    rcases eq_or_lt_of_le htm with rfl | ht_lt
    · rcases variantG_eq_zero_or_one t with hgt0 | hgt1
      · have hb2_t : b₂ t = a₂ t := by rw [b₂_def, hgt0, add_zero]
        exact ⟨(b₁ t, b₂ t), ht ▸ mem_moveSet_vert (by omega), mem_P₁_iff.mpr (.inl ⟨t, rfl⟩)⟩
      · have hb2_t : b₂ t = a₂ t + 1 := by rw [b₂_def, hgt1]
        rcases hy with rfl | hy_pred
        · exact ⟨(b₁ t, b₂ t), ht ▸ mem_moveSet_vert (by omega), mem_P₁_iff.mpr (.inl ⟨t, rfl⟩)⟩
        · exact False.elim (hnot (mem_P₁_iff.mpr (.inl ⟨t, by ext <;> omega⟩)))
    · have := b₂_strictMono.monotone (by omega : t ≤ m - 1); have := b₂_le_a₂_add_one (m - 1)
      exact ⟨(b₁ t, b₂ t), ht ▸ mem_moveSet_vert (by omega), mem_P₁_iff.mpr (.inl ⟨t, rfl⟩)⟩
  · change b₂ t = x at ht
    have ht_lt : t < m := by
      by_contra hge
      have := b₂_strictMono.monotone (Nat.not_lt.mp hge); have := a₂_le_b₂ m; omega
    have := a₁_strictMono.monotone (le_of_lt ht_lt); have := b₁_le_a₁ t
    exact ⟨(b₂ t, b₁ t), ht ▸ mem_moveSet_vert (by omega), mem_P₁_iff.mpr (.inr (.inl ⟨t, rfl⟩))⟩

private lemma lemma2b_right {n m x y : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h1 : a₁ n = a₁ (n - 1) + 1) (h2 : a₁ n = a₂ m + 2)
    (hnot : (x, y) ∉ P₁) (hy : y = a₁ n ∨ y = a₁ n - 1)
    (hx_ge : a₂ n ≤ x) : (moveSet (x, y) ∩ P₁).Nonempty := by
  obtain ⟨hn2, hgn, hg_rel⟩ := lemma2b_params hm h1 h2
  have hn_pos : 0 < n := hn; have hm_pos : 0 < m := hm
  have hgm_le := variantG_le_one m
  have ha2_n := a₂_eq_a₁_add n; have ha2_m := a₂_eq_a₁_add m; have := one_le_a₁ hm
  rcases hy with rfl | hy_pred
  · have hb1_n : b₁ n = a₁ n := by have := b₁_add_one n; omega
    have hb2_n : b₂ n = a₂ n + 1 := by rw [b₂_def, hgn]
    rcases lt_trichotomy x (a₂ n + 1) with hlt | heq | hgt
    · exact mem_moveSet_of_M₃
        (diag_to_p1_of_mem_p0 (mem_P₀_iff.mpr ⟨n, .inr (by ext <;> omega)⟩) hnot)
    · exact False.elim (hnot (mem_P₁_iff.mpr (.inr (.inl ⟨n, by rw [hb2_n, hb1_n, heq]⟩))))
    · exact ⟨(b₂ n, b₁ n), hb1_n ▸ mem_moveSet_horiz (by omega),
        mem_P₁_iff.mpr (.inr (.inl ⟨n, rfl⟩))⟩
  · rcases variantG_eq_zero_or_one (n - 1) with hg_pred | hg_pred
    · have hgm : variantG m = 1 := by omega
      have hb1_m : b₁ m = a₁ m := by have := b₁_add_one m; omega
      have hb2_m : b₂ m = y := by rw [b₂_def, hgm]; omega
      exact ⟨(b₁ m, b₂ m), hb2_m ▸ mem_moveSet_horiz (by omega), mem_P₁_iff.mpr (.inl ⟨m, rfl⟩)⟩
    · have hb1_pred : b₁ (n - 1) = y := by have := b₁_add_one (n - 1); omega
      have hb2_pred : b₂ (n - 1) = a₂ (n - 1) + 1 := by rw [b₂_def, hg_pred]
      have ha2_step := a₂_sub_pred_ge_two (by omega : 1 ≤ n)
      exact ⟨(b₂ (n - 1), b₁ (n - 1)), hb1_pred ▸ mem_moveSet_horiz (by omega),
        mem_P₁_iff.mpr (.inr (.inl ⟨n - 1, rfl⟩))⟩

/-- External domination on rows $y \in \{a_1(n), a_1(n) - 1\}$ when
$a_1(n) = a_1(n - 1) + 1 = a_2(m) + 2$ (Lemma `\ref{fromntoplemma2b}`). -/
theorem from_n_to_p_lemma2b {n m x y : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h1 : a₁ n = a₁ (n - 1) + 1) (h2 : a₁ n = a₂ m + 2)
    (hnot : (x, y) ∉ P₁) (hy : y = a₁ n ∨ y = a₁ n - 1) : (moveSet (x, y) ∩ P₁).Nonempty := by
  have ha2_n := a₂_eq_a₁_add n; have ha2_m := a₂_eq_a₁_add m
  rcases le_or_gt x (a₁ m) with hx_le | hx_gt
  · exact lemma2b_left hn hm h1 h2 hnot hy hx_le
  · rcases le_or_gt x (a₂ n - 1) with hx_mid | hx_hi
    · exact lemma2b_blue hn hm h1 h2 hnot hy hx_gt hx_mid
    · exact lemma2b_right hn hm h1 h2 hnot hy (by omega)

/-- Raw-move external domination of `P₁`: every `p ∉ P₁` has a Wythoff queen move into `P₁`
(Lemma `\ref{fromntoplemma}`). -/
theorem moveSet_inter_P₁_nonempty_of_notMem {p : ℕ × ℕ} (hp : p ∉ P₁) :
    (moveSet p ∩ P₁).Nonempty := by
  rcases p with ⟨x, y⟩
  rcases lt_or_ge y 2 with hy_lt | hy_ge
  · interval_cases y
    · have hx0 : 0 < x := by
        by_contra hle; have hx_eq : x = 0 := by omega
        subst hx_eq; exact hp (mem_P₁_iff.mpr (.inr (.inr (.inl rfl))))
      exact ⟨(0, 0), mem_moveSet_horiz hx0, mem_P₁_iff.mpr (.inr (.inr (.inl rfl)))⟩
    · have hx0 : 0 < x := by
        by_contra hle; have hx_eq : x = 0 := by omega
        subst hx_eq; exact hp (mem_P₁_iff.mpr (.inl ⟨0, by rw [b₁_zero, b₂_zero]⟩))
      exact ⟨(0, 1), mem_moveSet_horiz hx0, mem_P₁_iff.mpr (.inl ⟨0, by rw [b₁_zero, b₂_zero]⟩)⟩
  · obtain ⟨n, hn2, hy_eq⟩ := exists_a₁_ge_two_of_ge_two hy_ge
    have hy' : y = a₁ n ∨ y = a₁ n - 1 := hy_eq.imp id And.right
    rcases two_cases hn2 with ⟨m, hm, hpred, hcur⟩ | ⟨m, hm, hpred, hcur⟩
    · exact from_n_to_p_lemma2b (by omega) hm (by omega) hcur hp hy'
    · exact from_n_to_p_lemma1b' (by omega) hm hcur hp hy'

/-- External domination of `P₁` in `wythoffVarDigraph`: from any `p ∉ P₁`, there is a legal move
in `wythoffVarDigraph` to some `q ∈ P₁` (Lemma `\ref{fromntoplemma}`). -/
theorem from_not_p1_to_p1 {p : ℕ × ℕ} (hp : p ∉ P₁) :
    ∃ q : ℕ × ℕ, wythoffVarDigraph.Adj p q ∧ q ∈ P₁ := by
  have hpT : p ∉ variantTerminalSet := fun hT ↦ hp (variantTerminalSet_subset_P₁ hT)
  obtain ⟨q, hqM, hq1⟩ := moveSet_inter_P₁_nonempty_of_notMem hp
  exact ⟨q, wythoffVarDigraph_adj_iff.mpr ⟨hpT, mem_moveSet_iff.mp hqM⟩, hq1⟩

/-- Main characterization of normal-play $\mathcal{P}$-positions in the variant of Wythoff's game:
`p` is a $\mathcal{P}$-position of `wythoffVarDigraph` if and only if `p ∈ P₁`
(Theorem `\ref{theoremforwythoffandvar}`). -/
theorem isPPosition_wythoffVar_iff {p : ℕ × ℕ} :
    wythoffVarDigraph.IsPPosition wythoffVar_wellFounded_flip p ↔ p ∈ P₁ :=
  Digraph.isPPosition_iff_of_kernel wythoffVar_wellFounded_flip
    (fun _ _ hp hadj ↦ from_p1_not_p1 hp hadj)
    (fun _ hp ↦ from_not_p1_to_p1 hp) p

/-- Set-level form of Theorem `\ref{theoremforwythoffandvar}`: the $\mathcal{P}$-position set of
`wythoffVarDigraph` equals `P₁`. -/
theorem setOf_isPPosition_wythoffVar_eq_P₁ :
    {p : ℕ × ℕ | wythoffVarDigraph.IsPPosition wythoffVar_wellFounded_flip p} = P₁ := by
  ext p
  exact isPPosition_wythoffVar_iff

/-- Sprague–Grundy reformulation of Theorem `\ref{theoremforwythoffandvar}`: a position has
Grundy value `0` in `wythoffVarDigraph` if and only if it belongs to `P₁`. -/
theorem grundy_wythoffVar_eq_zero_iff {p : ℕ × ℕ} :
    wythoffVarDigraph.grundy wythoffVar_wellFounded_flip wythoffVar_isOutLocallyFinite p = 0 ↔
      p ∈ P₁ := by
  rw [sprague_grundy_zero_iff_isPPosition, isPPosition_wythoffVar_iff]

end Papers.arxiv_2510_11767

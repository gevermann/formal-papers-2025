module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Rammenstein, "On the Existence of
   Optimal Strategies in a Combinatorial Game", arXiv:2508.00246 (v1),
   https://arxiv.org/abs/2508.00246. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00246.PlayerAFamilies
public import Papers.arxiv_2508_00246.SuboptimalPlay

import Mathlib.Tactic.NormNum

/-!
# Zahlenschlacht: Concrete Game Examples, Benchmarks, and Sharpness Witnesses

Formalization of all concrete game examples, remarks, negative strategy benchmarks, and sharpness
witnesses from Tim Rammenstein, *On the Existence of Optimal Strategies in a Combinatorial Game*
(`arXiv:2508.00246v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_00246.isASituation_2017_8_erase`,
  `Papers.arxiv_2508_00246.aWins_2017_8`: in the original 2017 BWM game $Z(2017, 8)$, erasing
  any $a \in \{1, \dots, 2017\}$ with $a \equiv 1 \pmod 8$ creates an $A$-situation, and Player $A$
  has a winning strategy.
- `Papers.arxiv_2508_00246.resCount_initBoard_15_7`,
  `Papers.arxiv_2508_00246.isASituation_15_7_erase`,
  `Papers.arxiv_2508_00246.aWins_15_7`,
  `Papers.arxiv_2508_00246.mem_modRel_15_7_3_11`: in the school-week variant $Z(15, 7)$, the
  initial residue counts satisfy $a_1 = 3$ and $a_r = 2$ for $r \neq 1$, erasing $1$, $8$, or $15$
  creates an $A$-situation, Player $A$ wins, and $(3, 11) \in R_7$.
- `Papers.arxiv_2508_00246.aWins_15_basic`: Player $A$ wins $Z(15, d)$ for
  $d \in \{7, 8, 15, 16, 17\}$.
- `Papers.arxiv_2508_00246.bWins_15_13`,
  `Papers.arxiv_2508_00246.not_isXYZSituation_15_13`,
  `Papers.arxiv_2508_00246.not_aWinsByXYZStrategy_15_13`: in $Z(15, 13)$, Player $B$ wins,
  $\{0, 1, 2\}$ fails `IsXYZSituation`, and Player $A$ cannot win via the $\{0, 1, 2\}$-strategy.
- `Papers.arxiv_2508_00246.aWinsByXYZStrategy_13_4`,
  `Papers.arxiv_2508_00246.aWinsByXYZStrategy_17_5`,
  `Papers.arxiv_2508_00246.aWinsByXYZStrategy_15_6`,
  `Papers.arxiv_2508_00246.aWins_15_6`: Player $A$ wins $Z(13, 4)$ and $Z(17, 5)$ via the
  $\{0, 1, 2\}$-strategy and $Z(15, 6)$ via the $\{1, 2, 3\}$-strategy.
- `Papers.arxiv_2508_00246.aWins_42_family`, `Papers.arxiv_2508_00246.aWins_42_examples`,
  `Papers.arxiv_2508_00246.aWins_19_family`, `Papers.arxiv_2508_00246.aWins_19_examples`,
  `Papers.arxiv_2508_00246.mod_19_of_38_mul_add_35`: infinite winning families and concrete
  board sizes for $d = 42$ and $d = 19$.
- `Papers.arxiv_2508_00246.bWins_15_9`,
  `Papers.arxiv_2508_00246.isSuperfluous_15_9_fig5`,
  `Papers.arxiv_2508_00246.aWins_29_7`, `Papers.arxiv_2508_00246.bWins_17_7`: in $Z(15, 9)$,
  Player $B$ wins and $10, 11$ become superfluous after moves $9, 8, 1, 7, 2$; in the
  indeterminate divisor range $d \in \{7, \dots, (n - 3) / 2\}$, Player $A$ wins $Z(29, 7)$ while
  Player $B$ wins $Z(17, 7)$.
- `Papers.arxiv_2508_00246.isSuperfluous_23_26_iff`,
  `Papers.arxiv_2508_00246.bWins_23_ge_26`: in $Z(23, 26)$, the superfluous elements of
  $\{1, \dots, 23\}$ are precisely $1, 2, 13$, and Player $B$ wins $Z(23, d)$ for all $d \geq 26$.
- `Papers.arxiv_2508_00246.bWins_4_2`, `Papers.arxiv_2508_00246.bWins_6_4`: Player $B$ wins the
  even-board games $Z(4, 2)$ and $Z(6, 4)$.
- `Papers.arxiv_2508_00246.not_isASituation_5_2_erase_2`,
  `Papers.arxiv_2508_00246.aWinsFrom_5_2_any_first_move`: sharpness witness for $d \neq 2$ — in
  $Z(5, 2)$, erasing $2$ fails to create an $A$-situation, yet Player $A$ still wins after every
  legal opening move.
- `Papers.arxiv_2508_00246.not_isASituation_15_7_erase_2`,
  `Papers.arxiv_2508_00246.bWinsByGreedyDestroy_15_7_erase_2`: in $Z(15, 7)$, opening with $2$
  fails to create an $A$-situation and allows Player $B$ to win via `BWinsByGreedyDestroy`.

## Source correspondence

References are to Tim Rammenstein, *On the Existence of Optimal Strategies in a Combinatorial
Game*, `arXiv:2508.00246v1`:
- `Section_2-Foundations_of_the_Game/Foundations_of_the_Game.tex`:
  - Sections 2.1.1–2.1.2, Example 2.3.2 (after Definition 2.3.1), Examples 2.4.1 and 2.4.4:
    `isASituation_2017_8_erase`, `aWins_2017_8`, `resCount_initBoard_15_7`,
    `isASituation_15_7_erase`, `aWins_15_7`, `mem_modRel_15_7_3_11`.
- `Section_3-Optimal_Strategies/Optimal_Strategies.tex`:
  - Example 3.1.3(1)–(2): `isASituation_2017_8_erase`, `aWins_2017_8`,
    `isASituation_15_7_erase`, `aWins_15_7`.
  - Example 3.1.5: `aWins_15_basic`.
  - Remark before Lemma 3.1.7: `bWins_15_13`, `not_isXYZSituation_15_13`,
    `not_aWinsByXYZStrategy_15_13`.
  - Theorem 3.1.8(ii)(1)–(2): `aWinsByXYZStrategy_13_4`, `aWinsByXYZStrategy_17_5`.
  - Example 3.1.9: `aWinsByXYZStrategy_15_6`, `aWins_15_6`.
  - Example 3.1.11: `aWins_42_family`, `aWins_42_examples`, `aWins_19_family`,
    `aWins_19_examples`, `mod_19_of_38_mul_add_35`.
  - Example 3.2.2 (after Theorem 3.2.1), Figure 5, and remark after Example 3.2.2:
    `bWins_15_9`, `isSuperfluous_15_9_fig5`, `aWins_29_7`, `bWins_17_7`.
  - Example 3.2.4 (after Theorem 3.2.3): `isSuperfluous_23_26_iff`, `bWins_23_ge_26`.
  - Theorem 3.2.5: `bWins_4_2`, `bWins_6_4`.
  - Remark before Theorem 3.2.6: `not_isASituation_5_2_erase_2`,
    `aWinsFrom_5_2_any_first_move`.
  - Theorem 3.2.6: `not_isASituation_15_7_erase_2`,
    `bWinsByGreedyDestroy_15_7_erase_2`.
-/

public section

namespace Papers.arxiv_2508_00246

/-- In $Z(2017, 8)$, erasing any board element $a \in \{1, \dots, 2017\}$ congruent to $1$ modulo
$8$ creates an $A$-situation modulo $8$. -/
theorem isASituation_2017_8_erase {a : ℕ} (ha : a ∈ initBoard 2017) (hamod : a % 8 = 1) :
    IsASituation 8 ((initBoard 2017).erase a) := by
  have hcnt : ∀ r < 8, resCount 8 (initBoard 2017) r = if r = 1 then 253 else 252 := by
    intro r hr
    rw [resCount_initBoard 2017 8 r (by omega) hr, rem_apply]
    have hdiv : 2017 / 8 = 252 := by norm_num
    have hmod : 2017 % 8 = 1 := by norm_num
    rw [hdiv, hmod]
    by_cases hr1 : r = 1
    · subst hr1; simp
    · rw [ite_eq_right (by omega : ¬ (1 ≤ r ∧ r ≤ 1)), ite_eq_right hr1]
  refine isASituation_erase_of_single_excess (by omega : 1 < 8) ha hamod ?_ ?_
  · intro r hrd hrI
    have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes 8)
    rw [hcnt r hrd, hcnt (8 - r) (by omega)]
    by_cases hr1 : r = 1
    · subst hr1; simp
    · by_cases hr7 : r = 8 - 1
      · subst hr7; simp
      · simp [hr1, hr7, show 8 - r ≠ 1 by omega]
  · intro r hrI
    have hrd : r < 8 := mem_selfInvRes_lt (by omega) hrI
    have hr1 : r ≠ 1 := by
      rintro rfl
      have := (mem_selfInvRes_iff_eq_sub hrd).mp hrI
      omega
    rw [ite_eq_right hr1, hcnt r hrd, ite_eq_right hr1]
    exact ⟨126, rfl⟩

/-- Player $A$ has a winning strategy in the original 2017 BWM game $Z(2017, 8)$. -/
theorem aWins_2017_8 : AWins 2017 8 :=
  aWinsFrom_A_of_exists_erase_isASituation (by omega) (by rw [card_initBoard]; omega)
    ⟨2017, mem_initBoard.mpr ⟨by omega, le_rfl⟩,
      isASituation_2017_8_erase (mem_initBoard.mpr ⟨by omega, le_rfl⟩) (by norm_num)⟩

/-- In $Z(15, 7)$, the initial residue counts on $\{1, \dots, 15\}$ satisfy $a_1 = 3$ and
$a_r = 2$ for all $r \in \{0, 2, 3, 4, 5, 6\}$. -/
theorem resCount_initBoard_15_7 {r : ℕ} (hr : r < 7) :
    resCount 7 (initBoard 15) r = if r = 1 then 3 else 2 := by
  rw [resCount_initBoard 15 7 r (by omega) hr, rem_apply]
  have hdiv : 15 / 7 = 2 := by norm_num
  have hmod : 15 % 7 = 1 := by norm_num
  rw [hdiv, hmod]
  by_cases hr1 : r = 1
  · subst hr1; simp
  · rw [ite_eq_right (by omega : ¬ (1 ≤ r ∧ r ≤ 1)), ite_eq_right hr1]

/-- In $Z(15, 7)$, erasing $a \in \{1, 8, 15\}$ creates an $A$-situation modulo $7$. -/
theorem isASituation_15_7_erase {a : ℕ} (ha : a = 1 ∨ a = 8 ∨ a = 15) :
    IsASituation 7 ((initBoard 15).erase a) := by
  have ha_mem : a ∈ initBoard 15 := by rw [mem_initBoard]; rcases ha with rfl | rfl | rfl <;> omega
  have hamod : a % 7 = 1 := by rcases ha with rfl | rfl | rfl <;> norm_num
  have hcnt : ∀ r < 7, resCount 7 (initBoard 15) r = if r = 1 then 3 else 2 := by
    intro r hr
    rw [resCount_initBoard 15 7 r (by omega) hr, rem_apply]
    have hdiv : 15 / 7 = 2 := by norm_num
    have hmod : 15 % 7 = 1 := by norm_num
    rw [hdiv, hmod]
    by_cases hr1 : r = 1
    · subst hr1; simp
    · rw [ite_eq_right (by omega : ¬ (1 ≤ r ∧ r ≤ 1)), ite_eq_right hr1]
  refine isASituation_erase_of_single_excess (by omega : 1 < 7) ha_mem hamod ?_ ?_
  · intro r hrd hrI
    have hr0 : r ≠ 0 := fun h ↦ hrI (h ▸ zero_mem_selfInvRes 7)
    rw [hcnt r hrd, hcnt (7 - r) (by omega)]
    by_cases hr1 : r = 1
    · subst hr1; simp
    · by_cases hr6 : r = 7 - 1
      · subst hr6; simp
      · simp [hr1, hr6, show 7 - r ≠ 1 by omega]
  · intro r hrI
    rw [selfInvRes_of_odd (d := 7) ⟨3, rfl⟩, Finset.mem_singleton] at hrI
    subst hrI
    rw [ite_eq_right (by omega : (0 : ℕ) ≠ 1), hcnt 0 (by omega), ite_eq_right (by omega)]
    exact ⟨1, rfl⟩

/-- Player $A$ has a winning strategy in the game variant $Z(15, 7)$. -/
theorem aWins_15_7 : AWins 15 7 :=
  aWins_of_d_mem_basic (by omega) ⟨7, rfl⟩ (Or.inl rfl)

/-- In $Z(15, 7)$, the terminal pair $(3, 11)$ belongs to the relation $R_7$. -/
theorem mem_modRel_15_7_3_11 : (3, 11) ∈ modRel 15 7 := by
  rw [mem_modRel]
  exact ⟨mem_initBoard.mpr ⟨by omega, by omega⟩,
    mem_initBoard.mpr ⟨by omega, by omega⟩, by omega, ⟨2, by omega⟩⟩

/-- Player $A$ has a winning strategy in $Z(15, d)$ for $d \in \{7, 8, 15, 16, 17\}$. -/
theorem aWins_15_basic {d : ℕ} (hd : d = 7 ∨ d = 8 ∨ d = 15 ∨ d = 16 ∨ d = 17) :
    AWins 15 d := by
  refine aWins_of_d_mem_basic (by omega) ⟨7, rfl⟩ ?_
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Player $B$ has a winning strategy in $Z(15, 13)$. -/
theorem bWins_15_13 : BWins 15 13 :=
  bWins_of_d_between (by omega) ⟨7, rfl⟩ (by omega) (by omega)

/-- In $Z(15, 13)$, $\{0, 1, 2\}$ fails `IsXYZSituation` because $a_0 = 1 < 3$. -/
theorem not_isXYZSituation_15_13 :
    ¬ IsXYZSituation 13 0 1 2 (initBoard 15) := by
  have h0 : resCount 13 (initBoard 15) 0 < 3 := by
    rw [resCount_initBoard 15 13 0 (by omega) (by omega), rem_apply]
    norm_num
  exact not_isXYZSituation_of_selfInv_lt_three (Or.inl rfl) (zero_mem_selfInvRes 13) h0

/-- In $Z(15, 13)$, Player $A$ cannot win via the $\{0, 1, 2\}$-strategy from the initial board. -/
theorem not_aWinsByXYZStrategy_15_13 :
    ¬ AWinsByXYZStrategy 13 0 1 2 (initBoard 15) := by
  intro hxyz
  exact not_aWinsFrom_and_bWinsFrom hxyz.to_aWinsFrom bWins_15_13

private lemma aWinsByXYZStrategy_012_of {d : ℕ} (hd : 3 ≤ d) {M : Finset ℕ}
    (hnonI : ∀ r < d, r ∉ selfInvRes d → r ≠ 0 → r ≠ 1 → r ≠ 2 →
      r ≠ d - 0 → r ≠ d - 1 → r ≠ d - 2 → resCount d M r = resCount d M (d - r))
    (hI_other : ∀ r ∈ selfInvRes d, r ≠ 0 → r ≠ 1 → r ≠ 2 → Even (resCount d M r))
    (hs1 : resCount d M 1 = resCount d M (d - 1) + 1)
    (hs2 : 2 ∉ selfInvRes d → resCount d M 2 = resCount d M (d - 2) + 1)
    (h0_odd : Odd (resCount d M 0))
    (h2_odd : 2 ∈ selfInvRes d → Odd (resCount d M 2))
    (h0_ge3 : 3 ≤ resCount d M 0)
    (h2_ge3 : 2 ∈ selfInvRes d → 3 ≤ resCount d M 2) :
    AWinsByXYZStrategy d 0 1 2 M := by
  have h1_notI : (1 : ℕ) ∉ selfInvRes d := by
    rw [mem_selfInvRes_iff (by omega : 1 < d)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  refine aWinsByXYZStrategy_of_isXYZSituation hd ((isXYZSituation_def d 0 1 2 M).mpr ?_)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    hnonI, hI_other, ?_, ?_, Or.inl (zero_mem_selfInvRes d), ?_⟩
  · rintro s (rfl | rfl | rfl) hsI
    · exact False.elim (hsI (zero_mem_selfInvRes d))
    · exact hs1
    · exact hs2 hsI
  · rintro i (rfl | rfl | rfl) hiI
    · exact h0_odd
    · exact False.elim (h1_notI hiI)
    · exact h2_odd hiI
  · rintro i (rfl | rfl | rfl) hiI
    · exact h0_ge3
    · exact False.elim (h1_notI hiI)
    · exact h2_ge3 hiI

/-- In $Z(13, 4)$, Player $A$ wins from the initial board via the $\{0, 1, 2\}$-strategy. -/
theorem aWinsByXYZStrategy_13_4 :
    AWinsByXYZStrategy 4 0 1 2 (initBoard 13) := by
  have hcnt : ∀ r < 4, resCount 4 (initBoard 13) r = if 1 ≤ r ∧ r ≤ 1 then 4 else 3 := by
    intro r hr
    rw [resCount_initBoard 13 4 r (by omega) hr, rem_apply]
  have hI : selfInvRes 4 = {0, 2} := selfInvRes_of_even (d := 4) ⟨2, rfl⟩
  refine aWinsByXYZStrategy_012_of (by omega)
    (fun r hrd _ hr0 hr1 hr2 _ hr3 _ ↦ by omega)
    (fun r hrI hr0 _ hr2 ↦ by
      rw [hI] at hrI; simp only [Finset.mem_insert, Finset.mem_singleton] at hrI; omega)
    ?_ (fun h ↦ False.elim (h (by rw [hI]; simp))) ?_ ?_ ?_ ?_
  · rw [hcnt 1 (by omega), hcnt 3 (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
  · rw [hcnt 0 (by omega), ite_eq_right (by omega)]; exact ⟨1, rfl⟩
  · intro _; rw [hcnt 2 (by omega), ite_eq_right (by omega)]; exact ⟨1, rfl⟩
  · rw [hcnt 0 (by omega), ite_eq_right (by omega)]
  · intro _; rw [hcnt 2 (by omega), ite_eq_right (by omega)]

/-- In $Z(17, 5)$, Player $A$ wins from the initial board via the $\{0, 1, 2\}$-strategy. -/
theorem aWinsByXYZStrategy_17_5 :
    AWinsByXYZStrategy 5 0 1 2 (initBoard 17) := by
  have hcnt : ∀ r < 5, resCount 5 (initBoard 17) r = if 1 ≤ r ∧ r ≤ 2 then 4 else 3 := by
    intro r hr
    rw [resCount_initBoard 17 5 r (by omega) hr, rem_apply]
  have hI : selfInvRes 5 = {0} := selfInvRes_of_odd (d := 5) ⟨2, rfl⟩
  refine aWinsByXYZStrategy_012_of (by omega)
    (fun r hrd _ hr0 hr1 hr2 _ hr4 hr3 ↦ by omega)
    (fun r hrI hr0 _ _ ↦ by rw [hI] at hrI; simp only [Finset.mem_singleton] at hrI; omega)
    ?_ ?_ ?_ (fun h ↦ False.elim (by rw [hI] at h; simp at h))
    ?_ (fun h ↦ False.elim (by rw [hI] at h; simp at h))
  · rw [hcnt 1 (by omega), hcnt 4 (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
  · intro _; rw [hcnt 2 (by omega), hcnt 3 (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega)]
  · rw [hcnt 0 (by omega), ite_eq_right (by omega)]; exact ⟨1, rfl⟩
  · rw [hcnt 0 (by omega), ite_eq_right (by omega)]

/-- In $Z(15, 6)$, Player $A$ wins from the initial board via the explicit
$\{1, 2, 3\}$-strategy. -/
theorem aWinsByXYZStrategy_15_6 :
    AWinsByXYZStrategy 6 1 2 3 (initBoard 15) := by
  have hcnt : ∀ r < 6, resCount 6 (initBoard 15) r = if 1 ≤ r ∧ r ≤ 3 then 3 else 2 := by
    intro r hr
    rw [resCount_initBoard 15 6 r (by omega) hr, rem_apply]
  have hI : selfInvRes 6 = {0, 3} := selfInvRes_of_even (d := 6) ⟨3, rfl⟩
  refine aWinsByXYZStrategy_of_isXYZSituation (by omega) ?_
  rw [isXYZSituation_def]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hrd hrI hr1 hr2 hr3 hr5 hr4 _
    rw [hI] at hrI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrI
    omega
  · intro r hrI _ _ hr3
    rw [hI] at hrI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrI
    rcases hrI with rfl | rfl
    · rw [hcnt 0 (by omega), ite_eq_right (by omega)]; exact ⟨1, rfl⟩
    · exact False.elim (hr3 rfl)
  · intro s hs hsI
    rcases hs with rfl | rfl | rfl
    · rw [hcnt 1 (by omega), hcnt 5 (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    · rw [hcnt 2 (by omega), hcnt 4 (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    · rw [hI] at hsI; simp at hsI
  · intro i hi hiI
    rw [hI] at hiI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiI
    have hi3 : i = 3 := by omega
    subst hi3
    rw [hcnt 3 (by omega), ite_eq_left (by omega)]
    exact ⟨1, rfl⟩
  · rw [hI]; exact Or.inr (Or.inr (by simp))
  · intro i hi hiI
    rw [hI] at hiI
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiI
    have hi3 : i = 3 := by omega
    subst hi3
    rw [hcnt 3 (by omega), ite_eq_left (by omega)]

/-- Player $A$ has a winning strategy in $Z(15, 6)$. -/
theorem aWins_15_6 : AWins 15 6 :=
  aWinsByXYZStrategy_15_6.to_aWinsFrom

/-- For $d = 42$ and any $k \geq 1$, Player $A$ has a winning strategy in $Z(n, 42)$ whenever
$n \in \{42 k - 1, 42 k + 43, 42 k + 123\}$. -/
theorem aWins_42_family {k n : ℕ} (hk : 1 ≤ k)
    (hn : n = 42 * k - 1 ∨ n = 42 * k + 43 ∨ n = 42 * k + 123) : AWins n 42 := by
  refine aWins_of_even_divisor_family (k := k) (by omega) ⟨21, rfl⟩ hk ?_
  rcases hn with rfl | rfl | rfl
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

/-- Player $A$ has a winning strategy in $Z(n, 42)$ for $n \in \{41, 85, 165, 83, 127, 207\}$. -/
theorem aWins_42_examples {n : ℕ}
    (hn : n = 41 ∨ n = 85 ∨ n = 165 ∨ n = 83 ∨ n = 127 ∨ n = 207) : AWins n 42 := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact aWins_42_family (k := 1) (by omega) (Or.inl rfl)
  · exact aWins_42_family (k := 1) (by omega) (Or.inr (Or.inl rfl))
  · exact aWins_42_family (k := 1) (by omega) (Or.inr (Or.inr rfl))
  · exact aWins_42_family (k := 2) (by omega) (Or.inl rfl)
  · exact aWins_42_family (k := 2) (by omega) (Or.inr (Or.inl rfl))
  · exact aWins_42_family (k := 2) (by omega) (Or.inr (Or.inr rfl))

/-- For $d = 19$ and any $k \geq 1$, Player $A$ has a winning strategy in $Z(n, 19)$ whenever
$n \in \{38 k - 21, 38 k - 19, 38 k - 1, 38 k + 1, 38 k + 21, 38 k + 35\}$. -/
theorem aWins_19_family {k n : ℕ} (hk : 1 ≤ k)
    (hn : n = 38 * k - 21 ∨ n = 38 * k - 19 ∨ n = 38 * k - 1 ∨
      n = 38 * k + 1 ∨ n = 38 * k + 21 ∨ n = 38 * k + 35) : AWins n 19 := by
  refine aWins_of_odd_divisor_family (k := k) (by omega) ⟨9, rfl⟩ hk ?_
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

/-- Every board size of the form $38 k + 35$ leaves remainder $16$ modulo $19$. -/
theorem mod_19_of_38_mul_add_35 (k : ℕ) : (38 * k + 35) % 19 = 16 := by
  omega

/-- Player $A$ has a winning strategy in $Z(n, 19)$ for
$n \in \{17, 19, 37, 39, 59, 73, 131, 133, 151, 153, 173, 187\}$. -/
theorem aWins_19_examples {n : ℕ}
    (hn : n = 17 ∨ n = 19 ∨ n = 37 ∨ n = 39 ∨ n = 59 ∨ n = 73 ∨
      n = 131 ∨ n = 133 ∨ n = 151 ∨ n = 153 ∨ n = 173 ∨ n = 187) : AWins n 19 := by
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact aWins_19_family (k := 1) (by omega) (Or.inl rfl)
  · exact aWins_19_family (k := 1) (by omega) (Or.inr (Or.inl rfl))
  · exact aWins_19_family (k := 1) (by omega) (Or.inr (Or.inr (Or.inl rfl)))
  · exact aWins_19_family (k := 1) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact aWins_19_family (k := 1) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact aWins_19_family (k := 1) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · exact aWins_19_family (k := 4) (by omega) (Or.inl rfl)
  · exact aWins_19_family (k := 4) (by omega) (Or.inr (Or.inl rfl))
  · exact aWins_19_family (k := 4) (by omega) (Or.inr (Or.inr (Or.inl rfl)))
  · exact aWins_19_family (k := 4) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact aWins_19_family (k := 4) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact aWins_19_family (k := 4) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

/-- Player $B$ has a winning strategy in $Z(15, 9)$. -/
theorem bWins_15_9 : BWins 15 9 :=
  bWins_of_d_between (by omega) ⟨7, rfl⟩ (by omega) (by omega)

/-- In $Z(15, 9)$, after the opening moves $9, 8, 1, 7, 2$, both $10$ and $11$ are
superfluous on the resulting board. -/
theorem isSuperfluous_15_9_fig5 :
    let M := (((((initBoard 15).erase 9).erase 8).erase 1).erase 7).erase 2
    IsSuperfluous 9 M 10 ∧ IsSuperfluous 9 M 11 := by
  intro M
  have h10 : 10 ∈ M := by
    simp only [M, Finset.mem_erase, mem_initBoard]
    omega
  have h11 : 11 ∈ M := by
    simp only [M, Finset.mem_erase, mem_initBoard]
    omega
  have hI9 : selfInvRes 9 = {0} := selfInvRes_of_odd (d := 9) ⟨4, rfl⟩
  have h10_notI : 10 % 9 ∉ selfInvRes 9 := by
    rw [hI9, Finset.mem_singleton]
    omega
  have h11_notI : 11 % 9 ∉ selfInvRes 9 := by
    rw [hI9, Finset.mem_singleton]
    omega
  have hres8 : resCount 9 M 8 = 0 := by
    have hinit8 : resCount 9 (initBoard 15) 8 = 1 := by
      rw [resCount_initBoard 15 9 8 (by omega) (by omega), rem_apply]
      have hdiv : 15 / 9 = 1 := by norm_num
      have hmod : 15 % 9 = 6 := by norm_num
      rw [hdiv, hmod, ite_eq_right (by omega)]
    have h8_mem : (8 : ℕ) ∈ (initBoard 15).erase 9 :=
      Finset.mem_erase.mpr ⟨by omega, mem_initBoard.mpr ⟨by omega, by omega⟩⟩
    dsimp [M]
    rw [resCount_erase_ne (by omega : 2 % 9 ≠ 8),
        resCount_erase_ne (by omega : 7 % 9 ≠ 8),
        resCount_erase_ne (by omega : 1 % 9 ≠ 8),
        resCount_erase_eq h8_mem, ite_eq_left (by omega),
        resCount_erase_ne (by omega : 9 % 9 ≠ 8), hinit8]
  have hres7 : resCount 9 M 7 = 0 := by
    have hinit7 : resCount 9 (initBoard 15) 7 = 1 := by
      rw [resCount_initBoard 15 9 7 (by omega) (by omega), rem_apply]
      have hdiv : 15 / 9 = 1 := by norm_num
      have hmod : 15 % 9 = 6 := by norm_num
      rw [hdiv, hmod, ite_eq_right (by omega)]
    have h7_mem : (7 : ℕ) ∈ (((initBoard 15).erase 9).erase 8).erase 1 := by
      simp only [Finset.mem_erase, mem_initBoard]
      omega
    dsimp [M]
    rw [resCount_erase_ne (by omega : 2 % 9 ≠ 7),
        resCount_erase_eq h7_mem, ite_eq_left (by omega),
        resCount_erase_ne (by omega : 1 % 9 ≠ 7),
        resCount_erase_ne (by omega : 8 % 9 ≠ 7),
        resCount_erase_ne (by omega : 9 % 9 ≠ 7), hinit7]
  rw [isSuperfluous_iff_resCount (by omega) h10, isSuperfluous_iff_resCount (by omega) h11]
  refine ⟨Or.inr ⟨h10_notI, ?_⟩, Or.inr ⟨h11_notI, ?_⟩⟩
  · rw [show 9 - 10 % 9 = 8 by omega]
    exact hres8
  · rw [show 9 - 11 % 9 = 7 by omega]
    exact hres7

/-- In the indeterminate divisor range $d \in \{7, \dots, (n - 3) / 2\}$ at $d = 7$, Player $A$ has
a winning strategy in $Z(29, 7)$. -/
theorem aWins_29_7 : AWins 29 7 := by
  have hdvd : 7 ∣ ((29 - 1) / 2) := ⟨2, rfl⟩
  exact AWins.of_dvd hdvd (aWins_of_d_mem_basic (by omega) ⟨14, rfl⟩ (Or.inl rfl))

/-- In the indeterminate divisor range $d \in \{7, \dots, (n - 3) / 2\}$ at $d = 7$, Player $B$ has
a winning strategy in $Z(17, 7)$. -/
theorem bWins_17_7 : BWins 17 7 := by
  have hcost : destroyCost 7 (initBoard 17) ≤ 7 := by
    have hcnt : ∀ r < 7, resCount 7 (initBoard 17) r =
        if 1 ≤ r ∧ r ≤ 3 then 3 else 2 := by
      intro r hr
      rw [resCount_initBoard 17 7 r (by omega) hr, rem_apply]
    rw [destroyCost_def]
    have hI : (Finset.range 7).filter (· ∈ selfInvRes 7) = {0} := by
      rw [selfInvRes_of_odd (d := 7) ⟨3, rfl⟩]; decide
    have hSL : (Finset.range 7).filter (fun r ↦ 0 < r ∧ r < 7 - r) = {1, 2, 3} := by decide
    rw [hI, hSL, Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    rw [hcnt 0 (by omega), hcnt 1 (by omega), hcnt 6 (by omega),
        hcnt 2 (by omega), hcnt 5 (by omega), hcnt 3 (by omega), hcnt 4 (by omega)]
    norm_num
  exact (bWinsFrom_of_destroyCost_le (by omega : 0 < 7) 7).2 (initBoard 17)
    (by simp) hcost

/-- On the initial board $\{1, \dots, 23\}$ of $Z(23, 26)$, an element $x \in \{1, \dots, 23\}$ is
superfluous modulo $26$ if and only if $x \in \{1, 2, 13\}$. -/
theorem isSuperfluous_23_26_iff {x : ℕ} (hx : x ∈ initBoard 23) :
    IsSuperfluous 26 (initBoard 23) x ↔ x = 1 ∨ x = 2 ∨ x = 13 := by
  rw [isSuperfluous_iff_resCount (by omega) hx]
  have hx_b := mem_initBoard.mp hx
  have hxlt : x < 26 := by omega
  have hxmod : x % 26 = x := Nat.mod_eq_of_lt hxlt
  have hI : selfInvRes 26 = {0, 13} := selfInvRes_of_even (d := 26) ⟨13, rfl⟩
  have hcnt : ∀ r < 26, resCount 26 (initBoard 23) r = if 1 ≤ r ∧ r ≤ 23 then 1 else 0 := by
    intro r hr
    rw [resCount_initBoard 23 26 r (by omega) hr, rem_apply]
  rw [hxmod, hI, hcnt x hxlt, hcnt (26 - x) (by omega), ite_eq_left hx_b]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hsub : 1 ≤ 26 - x ∧ 26 - x ≤ 23
  · rw [ite_eq_left hsub]
    constructor
    · rintro (⟨rfl | rfl, _⟩ | ⟨_, h10⟩)
      · omega
      · exact Or.inr (Or.inr rfl)
      · omega
    · rintro (rfl | rfl | rfl)
      · omega
      · omega
      · exact Or.inl ⟨Or.inr rfl, trivial⟩
  · rw [ite_eq_right hsub]
    have hx12 : x = 1 ∨ x = 2 := by omega
    rcases hx12 with rfl | rfl
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inr ⟨by omega, rfl⟩⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ Or.inr ⟨by omega, rfl⟩⟩

/-- Player $B$ has a winning strategy in $Z(23, d)$ for every $d \geq 26$ (in particular in
$Z(23, 26)$). -/
theorem bWins_23_ge_26 {d : ℕ} (hd : 26 ≤ d) : BWins 23 d :=
  bWins_of_d_ge_add_three (by omega) ⟨11, rfl⟩ hd

/-- Player $B$ has a winning strategy in $Z(4, 2)$. -/
theorem bWins_4_2 : BWins 4 2 :=
  bWins_of_even le_rfl ⟨2, rfl⟩ le_rfl

/-- Player $B$ has a winning strategy in $Z(6, 4)$. -/
theorem bWins_6_4 : BWins 6 4 :=
  bWins_of_even (by omega) ⟨3, rfl⟩ (by omega)

/-- In $Z(5, 2)$ (where $d = (5 - 1) / 2 = 2$), erasing $2$ from $\{1, \dots, 5\}$ leaves odd count
$1$ at residue $0 \in I_2$ and therefore fails to produce an $A$-situation. -/
theorem not_isASituation_5_2_erase_2 :
    ¬ IsASituation 2 ((initBoard 5).erase 2) := by
  intro hA
  have h2_mem : (2 : ℕ) ∈ initBoard 5 := mem_initBoard.mpr ⟨by omega, by omega⟩
  have hev := ((isASituation_def 2 _).mp hA).2 0 (zero_mem_selfInvRes 2)
  have h0_init : resCount 2 (initBoard 5) 0 = 2 := by
    rw [resCount_initBoard 5 2 0 (by omega) (by omega), rem_apply]; norm_num
  have h0_er : resCount 2 ((initBoard 5).erase 2) 0 = 1 := by
    rw [resCount_erase_eq h2_mem, h0_init]; norm_num
  rw [h0_er] at hev
  obtain ⟨k, hk⟩ := hev
  omega

/-- Sharpness of the $d \neq 2$ hypothesis for suboptimal play: in $Z(5, 2)$, Player $A$ still has
a winning strategy after *every* legal opening move $a \in \{1, \dots, 5\}$. -/
theorem aWinsFrom_5_2_any_first_move {a : ℕ} (ha : a ∈ initBoard 5) :
    AWinsFrom 2 ((initBoard 5).erase a) .B := by
  have hcard4 : ((initBoard 5).erase a).card = 4 := by
    rw [Finset.card_erase_of_mem ha, card_initBoard]
  refine .stepB (by omega) fun b hb ↦ ?_
  have hcard3 : (((initBoard 5).erase a).erase b).card = 3 := by
    rw [Finset.card_erase_of_mem hb, hcard4]
  obtain ⟨x, y, z, hxy, hxz, hyz, heq⟩ := Finset.card_eq_three.mp hcard3
  have hcard_xyz : ({x, y, z} : Finset ℕ).card = 3 := heq ▸ hcard3
  rw [heq]
  have hpair : (2 ∣ (y + z)) ∨ (2 ∣ (x + z)) ∨ (2 ∣ (x + y)) := by omega
  rcases hpair with h1 | h2 | h3
  · have hE : ({x, y, z} : Finset ℕ).erase x = {y, z} := by
      ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl | rfl⟩
        · exact False.elim (h rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hxy.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hxz.symm, Or.inr (Or.inr rfl)⟩
    refine .stepA (by omega) (by simp : x ∈ ({x, y, z} : Finset ℕ)) (.term ?_ ?_)
    · rw [hE, Finset.card_pair hyz]
    · rw [hE, Finset.sum_pair hyz]; exact h1
  · have hE : ({x, y, z} : Finset ℕ).erase y = {x, z} := by
      ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact False.elim (h rfl)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hxy, Or.inl rfl⟩
        · exact ⟨hyz.symm, Or.inr (Or.inr rfl)⟩
    refine .stepA (by omega) (by simp : y ∈ ({x, y, z} : Finset ℕ)) (.term ?_ ?_)
    · rw [hE, Finset.card_pair hxz]
    · rw [hE, Finset.sum_pair hxz]; exact h2
  · have hE : ({x, y, z} : Finset ℕ).erase z = {x, y} := by
      ext w; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (h rfl)
      · rintro (rfl | rfl)
        · exact ⟨hxz, Or.inl rfl⟩
        · exact ⟨hyz, Or.inr (Or.inl rfl)⟩
    refine .stepA (by omega) (by simp : z ∈ ({x, y, z} : Finset ℕ)) (.term ?_ ?_)
    · rw [hE, Finset.card_pair hxy]
    · rw [hE, Finset.sum_pair hxy]; exact h3

/-- In $Z(15, 7)$, removing $2$ on the first move fails to create an $A$-situation. -/
theorem not_isASituation_15_7_erase_2 :
    ¬ IsASituation 7 ((initBoard 15).erase 2) := by
  intro hA
  have h1 : (1 : ℕ) ∈ initBoard 15 := mem_initBoard.mpr ⟨by omega, by omega⟩
  have h2 : (2 : ℕ) ∈ initBoard 15 := mem_initBoard.mpr ⟨by omega, by omega⟩
  have hmod := (isASituation_erase_iff_mod_eq (by omega) h1
    (isASituation_15_7_erase (Or.inl rfl)) h2).mp hA
  norm_num at hmod

/-- In $Z(15, 7)$, after Player $A$ opens suboptimally with $2$, Player $B$ forces a win via
the explicit greedy destruction strategy `BWinsByGreedyDestroy`. -/
theorem bWinsByGreedyDestroy_15_7_erase_2 :
    BWinsByGreedyDestroy 7 ((initBoard 15).erase 2) .B :=
  bWinsByGreedyDestroy_of_suboptimal_move (n := 15) (d := 7) (by omega) ⟨7, rfl⟩ (by omega)
    (Or.inl rfl) Finset.Subset.rfl (by rw [card_initBoard]; omega)
    ⟨1, mem_initBoard.mpr ⟨by omega, by omega⟩, isASituation_15_7_erase (Or.inl rfl)⟩
    (mem_initBoard.mpr ⟨by omega, by omega⟩) not_isASituation_15_7_erase_2

end Papers.arxiv_2508_00246

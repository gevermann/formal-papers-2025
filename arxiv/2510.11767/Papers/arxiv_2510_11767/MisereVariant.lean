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

public import Papers.arxiv_2510_11767.VariantDomination

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Misère Version of the Variant of Wythoff's Game (`arXiv:2510.11767v3`, Section 5)

This module formalizes Section 5 of Kahori Komaki, Ryohei Miyadera, and Aoi Murakami,
*A Variant of Wythoff's Game Defined by Hofstadter's G-Sequence* (`arXiv:2510.11767v3`), under
standard Lean axioms. It defines the misère $\mathcal{P}$-position set `P₂` of the stopped
Wythoff digraph `wythoffVarDigraph`, characterizes the $8 \times 8$ boundary slices `setA`,
`setB`, and `setC` of `P₁`, `P₂`, and `P₀`, proves the move-correspondence lemmas between `setB`
and `setC`, and establishes Theorem `\ref{twogamesth}`: outside $\{0, \dots, 7\}^2$, classical
Wythoff $\mathcal{P}$-positions coincide with misère $\mathcal{P}$-positions of the variant game.

## Main declarations

* `Papers.«arxiv-2510.11767».P₂`: the set of misère $\mathcal{P}$-positions of
  `wythoffVarDigraph` (Definition `\ref{miserevariantd1}`).
* `Papers.«arxiv-2510.11767».setA`, `Papers.«arxiv-2510.11767».setB`,
  `Papers.«arxiv-2510.11767».setC`: the $8 \times 8$ boundary $\mathcal{P}$-position sets
  (Definition `\ref{defnofabc}`).
* `Papers.«arxiv-2510.11767».P₁_inter_le_seven_eq_setA`,
  `Papers.«arxiv-2510.11767».P₂_inter_le_seven_eq_setB`,
  `Papers.«arxiv-2510.11767».P₀_inter_le_seven_eq_setC`: exact $8 \times 8$ slice
  characterizations (Lemma `\ref{lemmaforsetsabc}`).
* `Papers.«arxiv-2510.11767».misere_move_part1`, `Papers.«arxiv-2510.11767».misere_move_part2`,
  `Papers.«arxiv-2510.11767».misere_move_part3`, `Papers.«arxiv-2510.11767».misere_move_part4`,
  `Papers.«arxiv-2510.11767».misere_move_iff_wythoff_move`: reachability equivalences from
  outside $\{0, \dots, 7\}^2$ into `setB` and `setC` (Lemmas `\ref{lemmamove}` and
  `\ref{lemmamove2}`).
* `Papers.«arxiv-2510.11767».isPPosition_wythoff_iff_isMiserePPosition_wythoffVar`,
  `Papers.«arxiv-2510.11767».mem_P₀_iff_mem_P₂`,
  `Papers.«arxiv-2510.11767».disjoint_P₁_P₂`: coincidence of Wythoff $\mathcal{P}$-positions
  and variant misère $\mathcal{P}$-positions for $x \ge 8$ or $y \ge 8$ (Theorem
  `\ref{twogamesth}`, Section 5), and global disjointness of `P₁` and `P₂`.

## Source correspondence

* `variant_of_Wythoff.tex` (`arXiv:2510.11767v3`, Section 5):
  * Definition `\ref{miserevariantd1}` (lines 1067–1073): `P₂`, `P₂_def`, `mem_P₂_iff`,
    `swap_mem_P₂_iff`.
  * Definition `\ref{defnofabc}` (lines 1110–1118): `setA`, `setA_def`, `mem_setA_iff`, `setB`,
    `setB_def`, `mem_setB_iff`, `setC`, `setC_def`, `mem_setC_iff`, `disjoint_setA_setB`.
  * Lemma `\ref{lemmaforsetsabc}` (lines 1120–1128): `P₁_inter_le_seven_eq_setA`,
    `isPPosition_wythoffVar_inter_le_seven_eq_setA`, `P₂_inter_le_seven_eq_setB`,
    `P₀_inter_le_seven_eq_setC`, `isPPosition_wythoff_inter_le_seven_eq_setC`.
  * Lemma `\ref{lemmamove}` (lines 1146–1157): `misere_move_part1`, `misere_move_part2`,
    `misere_move_part3`, `misere_move_part4`.
  * Lemma `\ref{lemmamove2}` (lines 1165–1170): `misere_move_iff_wythoff_move`.
  * Theorem `\ref{twogamesth}` (lines 1178–1181):
    `isPPosition_wythoff_iff_isMiserePPosition_wythoffVar`, `mem_P₀_iff_mem_P₂`,
    `disjoint_P₁_P₂`.
-/

public section

namespace Papers.arxiv_2510_11767

open Function Relation Set

/-! ### Definition of `P₂` and the $8 \times 8$ boundary sets `setA`, `setB`, `setC` -/

/-- The set $P_2$ of misère $\mathcal{P}$-positions of the variant of Wythoff's game
`wythoffVarDigraph`, where a player moving into `variantTerminalSet` loses (Definition
`\ref{miserevariantd1}`). -/
def P₂ : Set (ℕ × ℕ) :=
  {p | wythoffVarDigraph.IsMiserePPosition wythoffVar_wellFounded_flip p}

/-- Definitional equation for `P₂`. -/
theorem P₂_def :
    P₂ = {p : ℕ × ℕ | wythoffVarDigraph.IsMiserePPosition wythoffVar_wellFounded_flip p} := by
  rfl

/-- Membership criterion for `P₂`. -/
@[simp]
theorem mem_P₂_iff {p : ℕ × ℕ} :
    p ∈ P₂ ↔ wythoffVarDigraph.IsMiserePPosition wythoffVar_wellFounded_flip p := by
  rfl

/-- Symmetry of `P₂` under coordinate swap. -/
theorem swap_mem_P₂_iff {p : ℕ × ℕ} : p.swap ∈ P₂ ↔ p ∈ P₂ := by
  simp only [mem_P₂_iff, isMiserePPosition_wythoffVar_swap_iff]

/-- The $8 \times 8$ normal-play $\mathcal{P}$-position set `setA` of the variant game
(Definition `\ref{defnofabc}`). -/
def setA : Set (ℕ × ℕ) :=
  {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (3, 6), (6, 3)}

/-- Definitional equation for `setA`. -/
theorem setA_def :
    setA = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (3, 6), (6, 3)} := by
  rfl

/-- Explicit membership characterization for `setA`. -/
@[simp]
theorem mem_setA_iff {p : ℕ × ℕ} :
    p ∈ setA ↔
      p = (0, 0) ∨ p = (0, 1) ∨ p = (0, 2) ∨ p = (1, 0) ∨
        p = (1, 1) ∨ p = (2, 0) ∨ p = (3, 6) ∨ p = (6, 3) := by
  rfl

/-- The $8 \times 8$ misère $\mathcal{P}$-position set `setB` of the variant game
(Definition `\ref{defnofabc}`). -/
def setB : Set (ℕ × ℕ) :=
  {(0, 3), (1, 2), (2, 1), (3, 0), (4, 4), (5, 7), (7, 5)}

/-- Definitional equation for `setB`. -/
theorem setB_def :
    setB = {(0, 3), (1, 2), (2, 1), (3, 0), (4, 4), (5, 7), (7, 5)} := by
  rfl

/-- Explicit membership characterization for `setB`. -/
@[simp]
theorem mem_setB_iff {p : ℕ × ℕ} :
    p ∈ setB ↔
      p = (0, 3) ∨ p = (1, 2) ∨ p = (2, 1) ∨ p = (3, 0) ∨
        p = (4, 4) ∨ p = (5, 7) ∨ p = (7, 5) := by
  rfl

/-- The $8 \times 8$ classical Wythoff $\mathcal{P}$-position set `setC`
(Definition `\ref{defnofabc}`). -/
def setC : Set (ℕ × ℕ) :=
  {(0, 0), (1, 2), (2, 1), (3, 5), (5, 3), (4, 7), (7, 4)}

/-- Definitional equation for `setC`. -/
theorem setC_def :
    setC = {(0, 0), (1, 2), (2, 1), (3, 5), (5, 3), (4, 7), (7, 4)} := by
  rfl

/-- Explicit membership characterization for `setC`. -/
@[simp]
theorem mem_setC_iff {p : ℕ × ℕ} :
    p ∈ setC ↔
      p = (0, 0) ∨ p = (1, 2) ∨ p = (2, 1) ∨ p = (3, 5) ∨
        p = (5, 3) ∨ p = (4, 7) ∨ p = (7, 4) := by
  rfl

/-- Disjointness of `setA` and `setB`. -/
theorem disjoint_setA_setB : Disjoint setA setB := by
  rw [Set.disjoint_left]
  intro p hpA hpB
  rcases mem_setA_iff.mp hpA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_setB_iff, Prod.mk.injEq] at hpB <;> omega

/-! ### Lemma `\ref{lemmaforsetsabc}`: $8 \times 8$ slices of `P₁`, `P₂`, and `P₀` -/

private lemma a₁_three_val : a₁ 3 = 4 := Digraph.wythoffLower_values.2.2.2.1
private lemma a₂_one_val : a₂ 1 = 2 := Digraph.wythoffUpper_values.2.1
private lemma a₂_two_val : a₂ 2 = 5 := Digraph.wythoffUpper_values.2.2.1
private lemma a₂_three_val : a₂ 3 = 7 := Digraph.wythoffUpper_values.2.2.2.1
private lemma a₂_four_val : a₂ 4 = 10 := Digraph.wythoffUpper_values.2.2.2.2.1

private lemma variantG_three_val : variantG 3 = 1 := by
  refine variantG_of_forall_ne fun m hm ↦ ?_
  have h3 := a₁_three_val
  have hu0 : a₂ 0 = 0 := Digraph.wythoffUpper_zero
  have hu1 := a₂_one_val
  have hu2 := a₂_two_val
  rcases lt_or_ge m 2 with hm_lt | hm_ge
  · interval_cases m <;> omega
  · have hmono : a₂ 2 ≤ a₂ m := Digraph.wythoffUpper_strictMono.monotone hm_ge
    omega

private lemma b₂_three_val : b₂ 3 = 8 := by
  rw [b₂_def, a₂_three_val, variantG_three_val]

/-- The $8 \times 8$ restriction of `P₁` equals `setA` (Lemma `\ref{lemmaforsetsabc}`(i)). -/
theorem P₁_inter_le_seven_eq_setA : {p ∈ P₁ | p.1 ≤ 7 ∧ p.2 ≤ 7} = setA := by
  ext p
  simp only [mem_P₁_iff, mem_setA_iff]
  constructor
  · rintro ⟨⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | rfl, h1, h2⟩
    · have hn : n < 3 := by
        by_contra hge
        have hle := b₂_strictMono.monotone (by omega : 3 ≤ n)
        rw [b₂_three_val] at hle
        dsimp at h2
        omega
      interval_cases n <;> simp [b₁_zero, b₂_zero, b₁_one, b₂_one, b₁_two, b₂_two]
    · have hn : n < 3 := by
        by_contra hge
        have hle := b₂_strictMono.monotone (by omega : 3 ≤ n)
        rw [b₂_three_val] at hle
        dsimp at h1
        omega
      interval_cases n <;> simp [b₁_zero, b₂_zero, b₁_one, b₂_one, b₁_two, b₂_two]
    · exact .inl rfl
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨.inr (.inr (.inl rfl)), by omega, by omega⟩
    · exact ⟨.inl ⟨0, by rw [b₁_zero, b₂_zero]⟩, by omega, by omega⟩
    · exact ⟨.inl ⟨1, by rw [b₁_one, b₂_one]⟩, by omega, by omega⟩
    · exact ⟨.inr (.inl ⟨0, by rw [b₂_zero, b₁_zero]⟩), by omega, by omega⟩
    · exact ⟨.inr (.inr (.inr rfl)), by omega, by omega⟩
    · exact ⟨.inr (.inl ⟨1, by rw [b₂_one, b₁_one]⟩), by omega, by omega⟩
    · exact ⟨.inl ⟨2, by rw [b₁_two, b₂_two]⟩, by omega, by omega⟩
    · exact ⟨.inr (.inl ⟨2, by rw [b₂_two, b₁_two]⟩), by omega, by omega⟩

/-- The $8 \times 8$ restriction of normal-play $\mathcal{P}$-positions of `wythoffVarDigraph`
equals `setA` (Lemma `\ref{lemmaforsetsabc}`(i)). -/
theorem isPPosition_wythoffVar_inter_le_seven_eq_setA :
    {p : ℕ × ℕ |
      wythoffVarDigraph.IsPPosition wythoffVar_wellFounded_flip p ∧ p.1 ≤ 7 ∧ p.2 ≤ 7} =
      setA := by
  simpa only [isPPosition_wythoffVar_iff] using P₁_inter_le_seven_eq_setA

private lemma setB_subset_le_seven {p : ℕ × ℕ} (hp : p ∈ setB) : p.1 ≤ 7 ∧ p.2 ≤ 7 := by
  rcases mem_setB_iff.mp hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma setB_not_mem_terminal {p : ℕ × ℕ} (hp : p ∈ setB) :
    p ∉ variantTerminalSet := by
  rw [mem_variantTerminalSet_iff]
  rcases mem_setB_iff.mp hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma setB_internal_stable {s t : ℕ × ℕ} (hs : s ∈ setB)
    (hadj : Digraph.wythoff.Adj s t) : t ∉ setB := by
  rcases t with ⟨u, v⟩
  intro ht
  rcases Digraph.wythoff_adj_iff.mp hadj with hH | hV | hD
  · rw [Digraph.mem_wythoffHorizMoves_iff] at hH
    rcases mem_setB_iff.mp hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [mem_setB_iff, Prod.mk.injEq] at ht <;> omega
  · rw [Digraph.mem_wythoffVertMoves_iff] at hV
    rcases mem_setB_iff.mp hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [mem_setB_iff, Prod.mk.injEq] at ht <;> omega
  · rw [Digraph.mem_wythoffDiagMoves_iff] at hD
    obtain ⟨d, hd, hd1, hd2⟩ := hD
    rcases mem_setB_iff.mp hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [mem_setB_iff, Prod.mk.injEq] at ht <;> omega

private lemma le_seven_external_domination_setB {x y : ℕ} (hx : x ≤ 7) (hy : y ≤ 7)
    (hsum : 3 ≤ x + y) (hnot : (x, y) ∉ setB) :
    ∃ t : ℕ × ℕ, Digraph.wythoff.Adj (x, y) t ∧ t ∈ setB := by
  have horiz : ∀ {u : ℕ}, u < x → (u, y) ∈ setB →
      ∃ t : ℕ × ℕ, Digraph.wythoff.Adj (x, y) t ∧ t ∈ setB := fun {u} hu hB ↦
    ⟨(u, y), Digraph.wythoff_adj_iff.mpr (.inl (Digraph.mem_wythoffHorizMoves_iff.mpr ⟨hu, rfl⟩)),
      hB⟩
  have vert : ∀ {v : ℕ}, v < y → (x, v) ∈ setB →
      ∃ t : ℕ × ℕ, Digraph.wythoff.Adj (x, y) t ∧ t ∈ setB := fun {v} hv hB ↦
    ⟨(x, v), Digraph.wythoff_adj_iff.mpr (.inr (.inl (Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl,
      hv⟩))), hB⟩
  have diag : ∀ {u v d : ℕ}, 1 ≤ d → u + d = x → v + d = y → (u, v) ∈ setB →
      ∃ t : ℕ × ℕ, Digraph.wythoff.Adj (x, y) t ∧ t ∈ setB := fun {u v d} hd h1 h2 hB ↦
    ⟨(u, v), Digraph.wythoff_adj_iff.mpr (.inr (.inr (Digraph.mem_wythoffDiagMoves_iff.mpr ⟨d,
      hd, h1, h2⟩))), hB⟩
  interval_cases y
  · refine horiz ?_ (mem_setB_iff.mpr (.inr (.inr (.inr (.inl rfl)))))
    by_contra hle; exact hnot (mem_setB_iff.mpr (.inr (.inr (.inr (.inl (by ext <;> omega))))))
  · refine horiz ?_ (mem_setB_iff.mpr (.inr (.inr (.inl rfl))))
    by_contra hle; exact hnot (mem_setB_iff.mpr (.inr (.inr (.inl (by ext <;> omega)))))
  · refine horiz ?_ (mem_setB_iff.mpr (.inr (.inl rfl)))
    by_contra hle; exact hnot (mem_setB_iff.mpr (.inr (.inl (by ext <;> omega))))
  · refine horiz ?_ (mem_setB_iff.mpr (.inl rfl))
    by_contra hle; exact hnot (mem_setB_iff.mpr (.inl (by ext <;> omega)))
  · interval_cases x
    · exact vert (by omega) (mem_setB_iff.mpr (.inl rfl))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inl rfl)))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inr (.inl rfl))))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inr (.inr (.inl rfl)))))
    · exact False.elim (hnot (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl)))))))
    · exact horiz (by omega) (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl))))))
    · exact horiz (by omega) (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl))))))
    · exact horiz (by omega) (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl))))))
  · interval_cases x
    · exact vert (by omega) (mem_setB_iff.mpr (.inl rfl))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inl rfl)))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inr (.inl rfl))))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inr (.inr (.inl rfl)))))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl))))))
    · exact diag (d := 1) (by omega) rfl rfl
        (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl))))))
    · exact diag (d := 4) (by omega) rfl rfl (mem_setB_iff.mpr (.inr (.inr (.inl rfl))))
    · exact False.elim (hnot (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))
  · interval_cases x
    · exact vert (by omega) (mem_setB_iff.mpr (.inl rfl))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inl rfl)))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inr (.inl rfl))))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inr (.inr (.inl rfl)))))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl))))))
    · exact diag (d := 4) (by omega) rfl rfl (mem_setB_iff.mpr (.inr (.inl rfl)))
    · exact diag (d := 2) (by omega) rfl rfl
        (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl))))))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
  · interval_cases x
    · exact vert (by omega) (mem_setB_iff.mpr (.inl rfl))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inl rfl)))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inr (.inl rfl))))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inr (.inr (.inl rfl)))))
    · exact vert (by omega) (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl))))))
    · exact False.elim (hnot (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
    · exact horiz (by omega) (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
    · exact horiz (by omega) (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))

/-- The $8 \times 8$ restriction of `P₂` equals `setB` (Lemma `\ref{lemmaforsetsabc}`(ii)). -/
theorem P₂_inter_le_seven_eq_setB : {p ∈ P₂ | p.1 ≤ 7 ∧ p.2 ≤ 7} = setB := by
  let D : Set (ℕ × ℕ) := {p | p.1 ≤ 7 ∧ p.2 ≤ 7}
  have hD : ∀ ⦃s t : ℕ × ℕ⦄, s ∈ D → wythoffVarDigraph.Adj s t → t ∈ D := by
    intro s t hs hadj
    obtain ⟨hs1, hs2⟩ := hs
    rcases Digraph.wythoff_adj_iff.mp (wythoffVarDigraph_adj_iff.mp hadj).2 with hH | hV | hD'
    · obtain ⟨h1, h2⟩ := Digraph.mem_wythoffHorizMoves_iff.mp hH
      exact ⟨by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := Digraph.mem_wythoffVertMoves_iff.mp hV
      exact ⟨by omega, by omega⟩
    · obtain ⟨d, _, h1, h2⟩ := Digraph.mem_wythoffDiagMoves_iff.mp hD'
      exact ⟨by omega, by omega⟩
  have hiff : ∀ ⦃s : ℕ × ℕ⦄, s ∈ D → (s ∈ P₂ ↔ s ∈ setB) := by
    intro s hs
    rw [mem_P₂_iff]
    refine Digraph.isMiserePPosition_iff_of_invariant wythoffVar_wellFounded_flip hD
      (fun u _ hu_sink huB ↦ setB_not_mem_terminal huB
        (isSink_wythoffVarDigraph_iff.mp hu_sink))
      (fun u v _ huB huv ↦ setB_internal_stable huB (wythoffVarDigraph_adj_iff.mp huv).2)
      (fun ⟨x, y⟩ huD hnsink hnotB ↦ ?_) hs
    have hnotT : (x, y) ∉ variantTerminalSet := by
      rwa [← isSink_wythoffVarDigraph_iff]
    rw [mem_variantTerminalSet_iff] at hnotT
    obtain ⟨t, hadj, htB⟩ := le_seven_external_domination_setB huD.1 huD.2 (by omega) hnotB
    exact ⟨t, wythoffVarDigraph_adj_iff.mpr
      ⟨fun hT ↦ hnotT (mem_variantTerminalSet_iff.mp hT), hadj⟩, htB⟩
  ext p
  simp only [Set.mem_sep_iff]
  constructor
  · rintro ⟨hp2, h1, h2⟩
    exact (hiff ⟨h1, h2⟩).mp hp2
  · intro hpB
    have h7 := setB_subset_le_seven hpB
    exact ⟨(hiff h7).mpr hpB, h7.1, h7.2⟩

/-- The $8 \times 8$ restriction of `P₀` equals `setC` (Lemma `\ref{lemmaforsetsabc}`(iii)). -/
theorem P₀_inter_le_seven_eq_setC : {p ∈ P₀ | p.1 ≤ 7 ∧ p.2 ≤ 7} = setC := by
  have ha0 := Digraph.wythoffLower_zero
  have ha1 := Digraph.wythoffLower_values.2.1
  have ha2 := Digraph.wythoffLower_values.2.2.1
  have ha3 := a₁_three_val
  have hu0 := Digraph.wythoffUpper_zero
  have hu1 := a₂_one_val
  have hu2 := a₂_two_val
  have hu3 := a₂_three_val
  ext p
  simp only [mem_P₀_iff, mem_setC_iff]
  constructor
  · rintro ⟨⟨n, rfl | rfl⟩, h1, h2⟩
    · have hn : n < 4 := by
        by_contra hge
        have hle : a₂ 4 ≤ a₂ n := Digraph.wythoffUpper_strictMono.monotone (by omega : 4 ≤ n)
        rw [a₂_four_val] at hle
        dsimp at h2
        omega
      interval_cases n <;> simp [ha0, ha1, ha2, ha3, hu0, hu1, hu2, hu3]
    · have hn : n < 4 := by
        by_contra hge
        have hle : a₂ 4 ≤ a₂ n := Digraph.wythoffUpper_strictMono.monotone (by omega : 4 ≤ n)
        rw [a₂_four_val] at hle
        dsimp at h1
        omega
      interval_cases n <;> simp [ha0, ha1, ha2, ha3, hu0, hu1, hu2, hu3]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨0, .inl (by simp [ha0, hu0])⟩, by omega, by omega⟩
    · exact ⟨⟨1, .inl (by simp [ha1, hu1])⟩, by omega, by omega⟩
    · exact ⟨⟨1, .inr (by simp [ha1, hu1])⟩, by omega, by omega⟩
    · exact ⟨⟨2, .inl (by simp [ha2, hu2])⟩, by omega, by omega⟩
    · exact ⟨⟨2, .inr (by simp [ha2, hu2])⟩, by omega, by omega⟩
    · exact ⟨⟨3, .inl (by simp [ha3, hu3])⟩, by omega, by omega⟩
    · exact ⟨⟨3, .inr (by simp [ha3, hu3])⟩, by omega, by omega⟩

/-- The $8 \times 8$ restriction of classical Wythoff $\mathcal{P}$-positions equals `setC`
(Lemma `\ref{lemmaforsetsabc}`(iii)). -/
theorem isPPosition_wythoff_inter_le_seven_eq_setC :
    {p : ℕ × ℕ |
      Digraph.wythoff.IsPPosition Digraph.wythoff_wellFounded_flip p ∧ p.1 ≤ 7 ∧ p.2 ≤ 7} =
      setC := by
  simpa only [isPPosition_wythoff_iff_mem_P₀] using P₀_inter_le_seven_eq_setC

/-! ### Lemmas `\ref{lemmamove}` and `\ref{lemmamove2}`: Moves to `setB` and `setC` -/

private lemma setC_subset_le_seven {p : ℕ × ℕ} (hp : p ∈ setC) : p.1 ≤ 7 ∧ p.2 ≤ 7 := by
  rcases mem_setC_iff.mp hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma setB_snd_ne_six {p : ℕ × ℕ} (hp : p ∈ setB) : p.2 ≠ 6 := by
  rcases mem_setB_iff.mp hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma setC_snd_ne_six {p : ℕ × ℕ} (hp : p ∈ setC) : p.2 ≠ 6 := by
  rcases mem_setC_iff.mp hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma setB_fst_ne_six {p : ℕ × ℕ} (hp : p ∈ setB) : p.1 ≠ 6 := by
  rcases mem_setB_iff.mp hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma setC_fst_ne_six {p : ℕ × ℕ} (hp : p ∈ setC) : p.1 ≠ 6 := by
  rcases mem_setC_iff.mp hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma setB_diff_le_three {p : ℕ × ℕ} (hp : p ∈ setB) :
    p.1 ≤ p.2 + 3 ∧ p.2 ≤ p.1 + 3 := by
  rcases mem_setB_iff.mp hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma setC_diff_le_three {p : ℕ × ℕ} (hp : p ∈ setC) :
    p.1 ≤ p.2 + 3 ∧ p.2 ≤ p.1 + 3 := by
  rcases mem_setC_iff.mp hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Horizontal and vertical move intersections with `setB` and `setC` when `y ≤ 7` and
`8 ≤ x ∨ 8 ≤ y` (Lemma `\ref{lemmamove}`(i)). -/
theorem misere_move_part1 {x y : ℕ} (hxy : 8 ≤ x ∨ 8 ≤ y) (hy : y ≤ 7) :
    (y ≠ 6 → (M₁ (x, y) ∩ setB).Nonempty ∧ (M₁ (x, y) ∩ setC).Nonempty) ∧
      (M₁ (x, 6) ∩ setB = ∅ ∧ M₁ (x, 6) ∩ setC = ∅) ∧
      (M₂ (x, y) ∩ setC = ∅ ∧ M₂ (x, y) ∩ setB = ∅) := by
  have hx8 : 8 ≤ x := by omega
  refine ⟨fun hy6 ↦ ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · interval_cases y
    · exact ⟨⟨(3, 0), Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩,
          mem_setB_iff.mpr (.inr (.inr (.inr (.inl rfl))))⟩,
        ⟨(0, 0), Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩,
          mem_setC_iff.mpr (.inl rfl)⟩⟩
    · exact ⟨⟨(2, 1), Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩,
          mem_setB_iff.mpr (.inr (.inr (.inl rfl)))⟩,
        ⟨(2, 1), Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩,
          mem_setC_iff.mpr (.inr (.inr (.inl rfl)))⟩⟩
    · exact ⟨⟨(1, 2), Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩,
          mem_setB_iff.mpr (.inr (.inl rfl))⟩,
        ⟨(1, 2), Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩,
          mem_setC_iff.mpr (.inr (.inl rfl))⟩⟩
    · exact ⟨⟨(0, 3), Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩,
          mem_setB_iff.mpr (.inl rfl)⟩,
        ⟨(5, 3), Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩,
          mem_setC_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩⟩
    · exact ⟨⟨(4, 4), Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩,
          mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩,
        ⟨(7, 4), Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩,
          mem_setC_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))⟩⟩
    · exact ⟨⟨(7, 5), Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩,
          mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))⟩,
        ⟨(3, 5), Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩,
          mem_setC_iff.mpr (.inr (.inr (.inr (.inl rfl))))⟩⟩
    · exact False.elim (hy6 rfl)
    · exact ⟨⟨(5, 7), Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩,
          mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩,
        ⟨(4, 7), Digraph.mem_wythoffHorizMoves_iff.mpr ⟨by omega, rfl⟩,
          mem_setC_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩⟩
  · ext q
    simp only [Set.mem_inter_iff, Digraph.mem_wythoffHorizMoves_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨_, hq2⟩, hqB⟩
    exact setB_snd_ne_six hqB hq2
  · ext q
    simp only [Set.mem_inter_iff, Digraph.mem_wythoffHorizMoves_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨_, hq2⟩, hqC⟩
    exact setC_snd_ne_six hqC hq2
  · ext q
    simp only [Set.mem_inter_iff, Digraph.mem_wythoffVertMoves_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨hq1, _⟩, hqC⟩
    have := (setC_subset_le_seven hqC).1
    omega
  · ext q
    simp only [Set.mem_inter_iff, Digraph.mem_wythoffVertMoves_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨hq1, _⟩, hqB⟩
    have := (setB_subset_le_seven hqB).1
    omega

/-- Vertical and horizontal move intersections with `setB` and `setC` when `x ≤ 7` and
`8 ≤ x ∨ 8 ≤ y` (Lemma `\ref{lemmamove}`(ii)). -/
theorem misere_move_part2 {x y : ℕ} (hxy : 8 ≤ x ∨ 8 ≤ y) (hx : x ≤ 7) :
    (x ≠ 6 → (M₂ (x, y) ∩ setB).Nonempty ∧ (M₂ (x, y) ∩ setC).Nonempty) ∧
      (M₂ (6, y) ∩ setB = ∅ ∧ M₂ (6, y) ∩ setC = ∅) ∧
      (M₁ (x, y) ∩ setC = ∅ ∧ M₁ (x, y) ∩ setB = ∅) := by
  have hy8 : 8 ≤ y := by omega
  refine ⟨fun hx6 ↦ ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · interval_cases x
    · exact ⟨⟨(0, 3), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
          mem_setB_iff.mpr (.inl rfl)⟩,
        ⟨(0, 0), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
          mem_setC_iff.mpr (.inl rfl)⟩⟩
    · exact ⟨⟨(1, 2), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
          mem_setB_iff.mpr (.inr (.inl rfl))⟩,
        ⟨(1, 2), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
          mem_setC_iff.mpr (.inr (.inl rfl))⟩⟩
    · exact ⟨⟨(2, 1), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
          mem_setB_iff.mpr (.inr (.inr (.inl rfl)))⟩,
        ⟨(2, 1), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
          mem_setC_iff.mpr (.inr (.inr (.inl rfl)))⟩⟩
    · exact ⟨⟨(3, 0), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
          mem_setB_iff.mpr (.inr (.inr (.inr (.inl rfl))))⟩,
        ⟨(3, 5), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
          mem_setC_iff.mpr (.inr (.inr (.inr (.inl rfl))))⟩⟩
    · exact ⟨⟨(4, 4), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
          mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩,
        ⟨(4, 7), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
          mem_setC_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩⟩
    · exact ⟨⟨(5, 7), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
          mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩,
        ⟨(5, 3), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
          mem_setC_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl)))))⟩⟩
    · exact False.elim (hx6 rfl)
    · exact ⟨⟨(7, 5), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
          mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))⟩,
        ⟨(7, 4), Digraph.mem_wythoffVertMoves_iff.mpr ⟨rfl, by omega⟩,
          mem_setC_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))⟩⟩
  · ext q
    simp only [Set.mem_inter_iff, Digraph.mem_wythoffVertMoves_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨hq1, _⟩, hqB⟩
    exact setB_fst_ne_six hqB hq1
  · ext q
    simp only [Set.mem_inter_iff, Digraph.mem_wythoffVertMoves_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨hq1, _⟩, hqC⟩
    exact setC_fst_ne_six hqC hq1
  · ext q
    simp only [Set.mem_inter_iff, Digraph.mem_wythoffHorizMoves_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨_, hq2⟩, hqC⟩
    have := (setC_subset_le_seven hqC).2
    omega
  · ext q
    simp only [Set.mem_inter_iff, Digraph.mem_wythoffHorizMoves_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨_, hq2⟩, hqB⟩
    have := (setB_subset_le_seven hqB).2
    omega

/-- Diagonal move intersections with `setB` and `setC` when `|x - y| ≤ 3` and `8 ≤ x ∨ 8 ≤ y`
(Lemma `\ref{lemmamove}`(iii)). -/
theorem misere_move_part3 {x y : ℕ} (hxy : 8 ≤ x ∨ 8 ≤ y) (h1 : x ≤ y + 3) (h2 : y ≤ x + 3) :
    (M₃ (x, y) ∩ setB).Nonempty ∧ (M₃ (x, y) ∩ setC).Nonempty := by
  have hdiagB : ∀ {u v : ℕ}, (u, v) ∈ setB → x + v = y + u →
      (M₃ (x, y) ∩ setB).Nonempty := by
    intro u v hB heq
    have h7 := setB_subset_le_seven hB
    refine ⟨(u, v), Digraph.mem_wythoffDiagMoves_iff.mpr ?_, hB⟩
    rcases hxy with hx8 | hy8
    · exact ⟨x - u, by omega, by omega, by omega⟩
    · exact ⟨y - v, by omega, by omega, by omega⟩
  have hdiagC : ∀ {u v : ℕ}, (u, v) ∈ setC → x + v = y + u →
      (M₃ (x, y) ∩ setC).Nonempty := by
    intro u v hC heq
    have h7 := setC_subset_le_seven hC
    refine ⟨(u, v), Digraph.mem_wythoffDiagMoves_iff.mpr ?_, hC⟩
    rcases hxy with hx8 | hy8
    · exact ⟨x - u, by omega, by omega, by omega⟩
    · exact ⟨y - v, by omega, by omega, by omega⟩
  rcases (show x = y ∨ x = y + 1 ∨ x = y + 2 ∨ x = y + 3 ∨
      y = x + 1 ∨ y = x + 2 ∨ y = x + 3 by omega) with
      h | h | h | h | h | h | h
  · exact ⟨hdiagB (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by omega),
      hdiagC (mem_setC_iff.mpr (.inl rfl)) (by omega)⟩
  · exact ⟨hdiagB (mem_setB_iff.mpr (.inr (.inr (.inl rfl)))) (by omega),
      hdiagC (mem_setC_iff.mpr (.inr (.inr (.inl rfl)))) (by omega)⟩
  · exact ⟨hdiagB (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (by omega),
      hdiagC (mem_setC_iff.mpr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by omega)⟩
  · exact ⟨hdiagB (mem_setB_iff.mpr (.inr (.inr (.inr (.inl rfl))))) (by omega),
      hdiagC (mem_setC_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (by omega)⟩
  · exact ⟨hdiagB (mem_setB_iff.mpr (.inr (.inl rfl))) (by omega),
      hdiagC (mem_setC_iff.mpr (.inr (.inl rfl))) (by omega)⟩
  · exact ⟨hdiagB (mem_setB_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by omega),
      hdiagC (mem_setC_iff.mpr (.inr (.inr (.inr (.inl rfl))))) (by omega)⟩
  · exact ⟨hdiagB (mem_setB_iff.mpr (.inl rfl)) (by omega),
      hdiagC (mem_setC_iff.mpr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by omega)⟩

/-- Empty diagonal move intersections with `setB` and `setC` when `|x - y| ≥ 4` and
`8 ≤ x ∨ 8 ≤ y` (Lemma `\ref{lemmamove}`(iv)). -/
theorem misere_move_part4 {x y : ℕ} (_hxy : 8 ≤ x ∨ 8 ≤ y)
    (h : y + 4 ≤ x ∨ x + 4 ≤ y) : M₃ (x, y) ∩ setB = ∅ ∧ M₃ (x, y) ∩ setC = ∅ := by
  constructor
  · ext q
    simp only [Set.mem_inter_iff, Digraph.mem_wythoffDiagMoves_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨t, _, hq1, hq2⟩, hqB⟩
    have := setB_diff_le_three hqB
    omega
  · ext q
    simp only [Set.mem_inter_iff, Digraph.mem_wythoffDiagMoves_iff, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨t, _, hq1, hq2⟩, hqC⟩
    have := setC_diff_le_three hqC
    omega

/-- Outside $\{0, \dots, 7\}^2$, each move type $M_i(x, y)$ ($i = 1, 2, 3$) intersects `setB`
if and only if it intersects `setC` (Lemma `\ref{lemmamove2}`). -/
theorem misere_move_iff_wythoff_move {x y : ℕ} (hxy : 8 ≤ x ∨ 8 ≤ y) :
    ((M₁ (x, y) ∩ setB).Nonempty ↔ (M₁ (x, y) ∩ setC).Nonempty) ∧
      ((M₂ (x, y) ∩ setB).Nonempty ↔ (M₂ (x, y) ∩ setC).Nonempty) ∧
      ((M₃ (x, y) ∩ setB).Nonempty ↔ (M₃ (x, y) ∩ setC).Nonempty) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases hy : y ≤ 7
    · obtain ⟨hne, ⟨hB6, hC6⟩, _⟩ := misere_move_part1 hxy hy
      by_cases hy6 : y = 6
      · subst hy6
        simp [hB6, hC6]
      · obtain ⟨hB, hC⟩ := hne hy6
        exact iff_of_true hB hC
    · have hB : M₁ (x, y) ∩ setB = ∅ := by
        ext q
        simp only [Set.mem_inter_iff, Digraph.mem_wythoffHorizMoves_iff, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨_, hq2⟩, hqB⟩
        have := (setB_subset_le_seven hqB).2
        omega
      have hC : M₁ (x, y) ∩ setC = ∅ := by
        ext q
        simp only [Set.mem_inter_iff, Digraph.mem_wythoffHorizMoves_iff, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨_, hq2⟩, hqC⟩
        have := (setC_subset_le_seven hqC).2
        omega
      simp [hB, hC]
  · by_cases hx : x ≤ 7
    · obtain ⟨hne, ⟨hB6, hC6⟩, _⟩ := misere_move_part2 hxy hx
      by_cases hx6 : x = 6
      · subst hx6
        simp [hB6, hC6]
      · obtain ⟨hB, hC⟩ := hne hx6
        exact iff_of_true hB hC
    · have hB : M₂ (x, y) ∩ setB = ∅ := by
        ext q
        simp only [Set.mem_inter_iff, Digraph.mem_wythoffVertMoves_iff, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨hq1, _⟩, hqB⟩
        have := (setB_subset_le_seven hqB).1
        omega
      have hC : M₂ (x, y) ∩ setC = ∅ := by
        ext q
        simp only [Set.mem_inter_iff, Digraph.mem_wythoffVertMoves_iff, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨hq1, _⟩, hqC⟩
        have := (setC_subset_le_seven hqC).1
        omega
      simp [hB, hC]
  · by_cases hdiff : x ≤ y + 3 ∧ y ≤ x + 3
    · obtain ⟨hB, hC⟩ := misere_move_part3 hxy hdiff.1 hdiff.2
      exact iff_of_true hB hC
    · have hfar : y + 4 ≤ x ∨ x + 4 ≤ y := by omega
      obtain ⟨hB, hC⟩ := misere_move_part4 hxy hfar
      simp [hB, hC]

/-! ### Theorem `\ref{twogamesth}` (Section 5): Equivalence of `P₀` and `P₂` outside `{0..7}^2` -/

private lemma moveSet_inter_P₂_iff_P₀_step {p : ℕ × ℕ} (hp : 8 ≤ p.1 ∨ 8 ≤ p.2)
    (ih : ∀ q : ℕ × ℕ, Digraph.wythoff.Adj p q → (8 ≤ q.1 ∨ 8 ≤ q.2) →
      (q ∈ P₀ ↔ q ∈ P₂)) :
    (∃ q : ℕ × ℕ, Digraph.wythoff.Adj p q ∧ q ∈ P₀) ↔
      (∃ q : ℕ × ℕ, Digraph.wythoff.Adj p q ∧ q ∈ P₂) := by
  obtain ⟨hm1, hm2, hm3⟩ := misere_move_iff_wythoff_move hp
  constructor
  · rintro ⟨q, hq_adj, hq0⟩
    by_cases hq8 : 8 ≤ q.1 ∨ 8 ≤ q.2
    · exact ⟨q, hq_adj, (ih q hq_adj hq8).mp hq0⟩
    · have hqC : q ∈ setC := by
        rw [← P₀_inter_le_seven_eq_setC]
        exact ⟨hq0, by omega, by omega⟩
      rcases Digraph.wythoff_adj_iff.mp hq_adj with hH | hV | hD
      · obtain ⟨r, hrM, hrB⟩ := hm1.mpr ⟨q, hH, hqC⟩
        have hr7 := setB_subset_le_seven hrB
        have hr2 : r ∈ P₂ := by
          have hr_mem : r ∈ {u ∈ P₂ | u.1 ≤ 7 ∧ u.2 ≤ 7} := by
            rw [P₂_inter_le_seven_eq_setB]; exact hrB
          exact hr_mem.1
        exact ⟨r, Digraph.wythoff_adj_iff.mpr (.inl hrM), hr2⟩
      · obtain ⟨r, hrM, hrB⟩ := hm2.mpr ⟨q, hV, hqC⟩
        have hr2 : r ∈ P₂ := by
          have hr_mem : r ∈ {u ∈ P₂ | u.1 ≤ 7 ∧ u.2 ≤ 7} := by
            rw [P₂_inter_le_seven_eq_setB]; exact hrB
          exact hr_mem.1
        exact ⟨r, Digraph.wythoff_adj_iff.mpr (.inr (.inl hrM)), hr2⟩
      · obtain ⟨r, hrM, hrB⟩ := hm3.mpr ⟨q, hD, hqC⟩
        have hr2 : r ∈ P₂ := by
          have hr_mem : r ∈ {u ∈ P₂ | u.1 ≤ 7 ∧ u.2 ≤ 7} := by
            rw [P₂_inter_le_seven_eq_setB]; exact hrB
          exact hr_mem.1
        exact ⟨r, Digraph.wythoff_adj_iff.mpr (.inr (.inr hrM)), hr2⟩
  · rintro ⟨q, hq_adj, hq2⟩
    by_cases hq8 : 8 ≤ q.1 ∨ 8 ≤ q.2
    · exact ⟨q, hq_adj, (ih q hq_adj hq8).mpr hq2⟩
    · have hqB : q ∈ setB := by
        rw [← P₂_inter_le_seven_eq_setB]
        exact ⟨hq2, by omega, by omega⟩
      rcases Digraph.wythoff_adj_iff.mp hq_adj with hH | hV | hD
      · obtain ⟨r, hrM, hrC⟩ := hm1.mp ⟨q, hH, hqB⟩
        have hr0 : r ∈ P₀ := by
          have hr_mem : r ∈ {u ∈ P₀ | u.1 ≤ 7 ∧ u.2 ≤ 7} := by
            rw [P₀_inter_le_seven_eq_setC]; exact hrC
          exact hr_mem.1
        exact ⟨r, Digraph.wythoff_adj_iff.mpr (.inl hrM), hr0⟩
      · obtain ⟨r, hrM, hrC⟩ := hm2.mp ⟨q, hV, hqB⟩
        have hr0 : r ∈ P₀ := by
          have hr_mem : r ∈ {u ∈ P₀ | u.1 ≤ 7 ∧ u.2 ≤ 7} := by
            rw [P₀_inter_le_seven_eq_setC]; exact hrC
          exact hr_mem.1
        exact ⟨r, Digraph.wythoff_adj_iff.mpr (.inr (.inl hrM)), hr0⟩
      · obtain ⟨r, hrM, hrC⟩ := hm3.mp ⟨q, hD, hqB⟩
        have hr0 : r ∈ P₀ := by
          have hr_mem : r ∈ {u ∈ P₀ | u.1 ≤ 7 ∧ u.2 ≤ 7} := by
            rw [P₀_inter_le_seven_eq_setC]; exact hrC
          exact hr_mem.1
        exact ⟨r, Digraph.wythoff_adj_iff.mpr (.inr (.inr hrM)), hr0⟩

/-- Outside $\{0, \dots, 7\}^2$ (i.e., when $x \ge 8$ or $y \ge 8$), $(x, y)$ is a
$\mathcal{P}$-position of classical Wythoff's game if and only if it is a misère
$\mathcal{P}$-position of the variant game `wythoffVarDigraph`
(Theorem `\ref{twogamesth}`, Section 5). -/
theorem isPPosition_wythoff_iff_isMiserePPosition_wythoffVar {p : ℕ × ℕ}
    (hp : 8 ≤ p.1 ∨ 8 ≤ p.2) :
    Digraph.wythoff.IsPPosition Digraph.wythoff_wellFounded_flip p ↔
      wythoffVarDigraph.IsMiserePPosition wythoffVar_wellFounded_flip p := by
  induction p using Digraph.wythoff_wellFounded_flip.induction with
  | h p ih =>
    have hnsink : ¬ wythoffVarDigraph.IsSink p := by
      rw [isSink_wythoffVarDigraph_iff, mem_variantTerminalSet_iff]
      omega
    have hpT : p ∉ variantTerminalSet := fun hT ↦ hnsink (isSink_wythoffVarDigraph_iff.mpr hT)
    rw [Digraph.isPPosition_iff, Digraph.isMiserePPosition_iff_of_not_isSink hnsink]
    have hstep := moveSet_inter_P₂_iff_P₀_step hp fun q hq hq8 ↦ by
      rw [← isPPosition_wythoff_iff_mem_P₀, mem_P₂_iff]
      exact ih q hq hq8
    have hnot : (¬ ∃ q : ℕ × ℕ, Digraph.wythoff.Adj p q ∧ q ∈ P₀) ↔
        (¬ ∃ q : ℕ × ℕ, Digraph.wythoff.Adj p q ∧ q ∈ P₂) := not_congr hstep
    push Not at hnot
    simpa only [isPPosition_wythoff_iff_mem_P₀, wythoffVarDigraph_adj_iff, hpT,
      not_false_eq_true, true_and, mem_P₂_iff] using hnot

/-- Set-level form of Theorem `\ref{twogamesth}` (Section 5): outside $\{0, \dots, 7\}^2$,
`p ∈ P₀ ↔ p ∈ P₂`. -/
theorem mem_P₀_iff_mem_P₂ {p : ℕ × ℕ} (hp : 8 ≤ p.1 ∨ 8 ≤ p.2) : p ∈ P₀ ↔ p ∈ P₂ := by
  rw [← isPPosition_wythoff_iff_mem_P₀, mem_P₂_iff]
  exact isPPosition_wythoff_iff_isMiserePPosition_wythoffVar hp

/-- The normal-play $\mathcal{P}$-positions `P₁` and misère $\mathcal{P}$-positions `P₂` of
`wythoffVarDigraph` are globally disjoint. -/
theorem disjoint_P₁_P₂ : Disjoint P₁ P₂ := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  by_cases hp7 : p.1 ≤ 7 ∧ p.2 ≤ 7
  · have hpA : p ∈ setA := by
      rw [← P₁_inter_le_seven_eq_setA]
      exact ⟨hp1, hp7⟩
    have hpB : p ∈ setB := by
      rw [← P₂_inter_le_seven_eq_setB]
      exact ⟨hp2, hp7⟩
    exact Set.disjoint_left.mp disjoint_setA_setB hpA hpB
  · have hp8 : 8 ≤ p.1 ∨ 8 ≤ p.2 := by omega
    have hp0 : p ∈ P₀ := (mem_P₀_iff_mem_P₂ hp8).mpr hp2
    have hmem : p ∈ P₀ ∩ P₁ := ⟨hp0, hp1⟩
    rw [P₀_inter_P₁_eq_singleton_zero, Set.mem_singleton_iff] at hmem
    subst hmem
    omega

end Papers.arxiv_2510_11767

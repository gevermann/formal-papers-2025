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

public import PaperLib.Combinatorics.ImpartialGame.Misere
public import PaperLib.Combinatorics.ImpartialGame.Wythoff

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions and Preliminary Wythoff–Beatty Lemmas (`arXiv:2510.11767v3`, Sections 1–3)

This module formalizes the game-theoretic definitions of Section 1, the Wythoff–Beatty preliminary
lemmas of Section 2, and the recursive indicator function and candidate $\mathcal{P}$-position sets
of Section 3 in Kahori Komaki, Ryohei Miyadera, and Aoi Murakami, *A Variant of Wythoff's Game
Defined by Hofstadter's G-Sequence* (`arXiv:2510.11767v3`), built on the canonical game-digraph and
Beatty-sequence carriers from `PaperLib` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.11767».variantTerminalSet`, `Papers.«arxiv-2510.11767».wythoffVarDigraph`:
  the terminal set $T = \{(x, y) \in \mathbb{N}^2 : x + y \le 2\}$ and stopped Wythoff game digraph
  of Definition `\ref{wythoffvar}`.
* `Papers.«arxiv-2510.11767».M₁`, `Papers.«arxiv-2510.11767».M₂`, `Papers.«arxiv-2510.11767».M₃`,
  `Papers.«arxiv-2510.11767».moveSet`: horizontal, vertical, diagonal, and combined queen-move sets
  of Definition `\ref{movewythoff}` and Remark `\ref{explainm1m2m3}`.
* `Papers.«arxiv-2510.11767».a₁`, `Papers.«arxiv-2510.11767».a₂`, `Papers.«arxiv-2510.11767».A₁`,
  `Papers.«arxiv-2510.11767».A₂`, `Papers.«arxiv-2510.11767».P₀`: classical lower/upper Wythoff
  sequences and $\mathcal{P}$-positions, together with Theorem `\ref{theoremforwythoff}`, repaired
  Lemma `\ref{rayleigh}`, Lemma `\ref{lemmaphi12}`, Lemma `\ref{nn1eqx}`, and repaired Lemma
  `\ref{twocases}`.
* `Papers.«arxiv-2510.11767».variantG`, `Papers.«arxiv-2510.11767».b₁`,
  `Papers.«arxiv-2510.11767».b₂`, `Papers.«arxiv-2510.11767».B₁`, `Papers.«arxiv-2510.11767».B₂`,
  `Papers.«arxiv-2510.11767».P₁`: the recursive indicator sequence $g$, variant lower/upper
  sequences $b_1, b_2$, and candidate $\mathcal{P}$-position set $P_1$ of Definitions
  `\ref{newfunction}` and `\ref{definitionofb1b2}`.

## Source correspondence

* `variant_of_Wythoff.tex` (`arXiv:2510.11767v3`):
  * Definition `\ref{wythoffvar}` (lines 119–123): `variantTerminalSet`, `variantTerminalSet_def`,
    `wythoffVarDigraph`, `wythoffVarDigraph_def`.
  * Definition `\ref{movewythoff}` and Remark `\ref{explainm1m2m3}` (lines 168–182): `M₁`, `M₂`,
    `M₃`, `moveSet`, `moveSet_def`, `M₃_eq_empty_iff`.
  * Theorem `\ref{theoremofsumg}` (lines 212–218): `sprague_grundy_zero_iff_isPPosition`,
    `sprague_grundy_cartSum`.
  * Definition `\ref{wythoffpp}` and Theorem `\ref{theoremforwythoff}` (lines 228–239): `P₀₁`,
    `P₀₁_def`, `P₀₂`, `P₀₂_def`, `P₀`, `P₀_def`, `mem_P₀_iff`, `isPPosition_wythoff_iff_mem_P₀`.
  * Lemma `\ref{rayleigh}` (lines 247–251): `A₁`, `A₁_def`, `A₂`, `A₂_def`, `A₁_union_A₂`,
    `rayleigh_inter_zero_counterexample`, `A₁_inter_A₂_eq_singleton_zero`,
    `disjoint_A₁_pos_A₂_pos`, `A₁_pos_union_A₂_pos`.
  * Lemma `\ref{lemmaphi12}` (lines 259–264): `a₁_succ_sub`, `a₁_add_two_sub`, `a₂_succ_sub`.
  * Lemma `\ref{nn1eqx}` (lines 275–278): `exists_a₁_eq_or_sub_one`, `exists_a₁_ge_two_of_ge_two`.
  * Lemma `\ref{twocases}` (lines 286–292): `two_cases_counterexample_zero`,
    `two_cases_counterexample_one`, `two_cases`.
  * Definition `\ref{newfunction}` and Definition `\ref{definitionofb1b2}` (lines 310–324,
    370–373): `variantG`, `b₁`, `b₁_def`, `b₂`, `b₂_def`, `B₁`, `B₁_def`, `B₂`, `B₂_def`, `P₁₁`,
    `P₁₁_def`, `P₁₂`, `P₁₂_def`, `P₁`, `P₁_def`, `mem_P₁_iff`.
-/

public section

namespace Papers.arxiv_2510_11767

open Function Relation Set

/-! ### Section 1: Wythoff's game, its variant, moves, and Sprague–Grundy bridges -/

/-- The terminal position set $T = \{(x, y) \in \mathbb{N}^2 : x + y \le 2\}$ of the variant of
Wythoff's game. -/
def variantTerminalSet : Set (ℕ × ℕ) :=
  {p | p.1 + p.2 ≤ 2}

/-- Definitional equation for `variantTerminalSet`. -/
theorem variantTerminalSet_def : variantTerminalSet = {p : ℕ × ℕ | p.1 + p.2 ≤ 2} := by
  rfl

@[simp, grind =]
theorem mem_variantTerminalSet_iff {p : ℕ × ℕ} :
    p ∈ variantTerminalSet ↔ p.1 + p.2 ≤ 2 := by
  rfl

/-- Explicit six-element enumeration of the variant terminal set
$\{(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (0, 2)\}$. -/
theorem variantTerminalSet_eq_explicit :
    variantTerminalSet = {(0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (0, 2)} := by
  ext ⟨x, y⟩
  simp only [mem_variantTerminalSet_iff, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  omega

/-- Symmetry of `variantTerminalSet` under coordinate swap. -/
theorem swap_mem_variantTerminalSet_iff {p : ℕ × ℕ} :
    p.swap ∈ variantTerminalSet ↔ p ∈ variantTerminalSet := by
  simp only [mem_variantTerminalSet_iff, Prod.fst_swap, Prod.snd_swap]
  omega

/-- The impartial game digraph of the variant of Wythoff's game, obtained by stopping classical
Wythoff's game `Digraph.wythoff` at `variantTerminalSet`. -/
def wythoffVarDigraph : Digraph (ℕ × ℕ) :=
  Digraph.wythoff.stopAt variantTerminalSet

/-- Definitional equation for `wythoffVarDigraph`. -/
theorem wythoffVarDigraph_def :
    wythoffVarDigraph = Digraph.wythoff.stopAt variantTerminalSet := by
  rfl

@[simp, grind =]
theorem wythoffVarDigraph_adj_iff {p q : ℕ × ℕ} :
    wythoffVarDigraph.Adj p q ↔ p ∉ variantTerminalSet ∧ Digraph.wythoff.Adj p q := by
  rw [wythoffVarDigraph_def, Digraph.stopAt_adj_iff]

/-- Reverse adjacency in `wythoffVarDigraph` is well-founded. -/
theorem wythoffVar_wellFounded_flip : WellFounded (flip wythoffVarDigraph.Adj) :=
  Digraph.stopAt_wellFounded_flip Digraph.wythoff_wellFounded_flip variantTerminalSet

/-- Every position in `wythoffVarDigraph` has finitely many legal moves. -/
theorem wythoffVar_isOutLocallyFinite : wythoffVarDigraph.IsOutLocallyFinite :=
  Digraph.wythoff_isOutLocallyFinite.stopAt variantTerminalSet

/-- A position is terminal (a sink) in `wythoffVarDigraph` if and only if it belongs to
`variantTerminalSet`. -/
@[simp]
theorem isSink_wythoffVarDigraph_iff {p : ℕ × ℕ} :
    wythoffVarDigraph.IsSink p ↔ p ∈ variantTerminalSet := by
  rw [wythoffVarDigraph_def, Digraph.isSink_stopAt_iff, Digraph.isSink_wythoff_iff]
  constructor
  · rintro (h | rfl)
    · exact h
    · simp
  · exact Or.inl

/-- Coordinate-swap automorphism $(x, y) \mapsto (y, x)$ of `wythoffVarDigraph`. -/
def wythoffVarSwapIso : wythoffVarDigraph.Iso wythoffVarDigraph where
  toEquiv := Equiv.prodComm ℕ ℕ
  map_rel_iff' := by
    intro p q
    change wythoffVarDigraph.Adj p.swap q.swap ↔ wythoffVarDigraph.Adj p q
    rw [wythoffVarDigraph_adj_iff, wythoffVarDigraph_adj_iff, swap_mem_variantTerminalSet_iff]
    have hswap : Digraph.wythoff.Adj p.swap q.swap ↔ Digraph.wythoff.Adj p q := by
      simpa using (Digraph.wythoffSwapIso.map_rel_iff (a := p) (b := q))
    exact and_congr_right' hswap

@[simp]
theorem wythoffVarSwapIso_apply (p : ℕ × ℕ) : wythoffVarSwapIso p = p.swap := by
  rfl

@[simp]
theorem wythoffVarSwapIso_symm_apply (p : ℕ × ℕ) : wythoffVarSwapIso.symm p = p.swap := by
  rfl

/-- Normal-play $\mathcal{P}$-positions of `wythoffVarDigraph` are symmetric under coordinate
swap. -/
theorem isPPosition_wythoffVar_swap_iff {p : ℕ × ℕ} :
    wythoffVarDigraph.IsPPosition wythoffVar_wellFounded_flip p.swap ↔
      wythoffVarDigraph.IsPPosition wythoffVar_wellFounded_flip p := by
  rw [← wythoffVarSwapIso_apply]
  exact wythoffVarSwapIso.isPPosition_iff wythoffVar_wellFounded_flip wythoffVar_wellFounded_flip p

/-- Misère-play $\mathcal{P}$-positions of `wythoffVarDigraph` are symmetric under coordinate
swap. -/
theorem isMiserePPosition_wythoffVar_swap_iff {p : ℕ × ℕ} :
    wythoffVarDigraph.IsMiserePPosition wythoffVar_wellFounded_flip p.swap ↔
      wythoffVarDigraph.IsMiserePPosition wythoffVar_wellFounded_flip p := by
  rw [← wythoffVarSwapIso_apply]
  exact wythoffVarSwapIso.isMiserePPosition_iff wythoffVar_wellFounded_flip
    wythoffVar_wellFounded_flip p

/-- The Grundy value of `wythoffVarDigraph` is invariant under coordinate swap. -/
theorem grundy_wythoffVar_swap (p : ℕ × ℕ) :
    wythoffVarDigraph.grundy wythoffVar_wellFounded_flip wythoffVar_isOutLocallyFinite p.swap =
      wythoffVarDigraph.grundy wythoffVar_wellFounded_flip wythoffVar_isOutLocallyFinite p := by
  rw [← wythoffVarSwapIso_apply]
  exact wythoffVarSwapIso.grundy_eq wythoffVar_wellFounded_flip wythoffVar_isOutLocallyFinite
    wythoffVar_wellFounded_flip wythoffVar_isOutLocallyFinite p

/-- Horizontal queen moves $M_1(x, y) = \{(u, y) : u < x\}$. -/
abbrev M₁ : ℕ × ℕ → Set (ℕ × ℕ) :=
  Digraph.wythoffHorizMoves

/-- Vertical queen moves $M_2(x, y) = \{(x, v) : v < y\}$. -/
abbrev M₂ : ℕ × ℕ → Set (ℕ × ℕ) :=
  Digraph.wythoffVertMoves

/-- Diagonal queen moves $M_3(x, y) = \{(x - t, y - t) : 1 \le t \le \min(x, y)\}$. -/
abbrev M₃ : ℕ × ℕ → Set (ℕ × ℕ) :=
  Digraph.wythoffDiagMoves

/-- Combined queen-move set $\mathrm{move}(x, y) = M_1(x, y) \cup M_2(x, y) \cup M_3(x, y)$. -/
def moveSet (p : ℕ × ℕ) : Set (ℕ × ℕ) :=
  M₁ p ∪ M₂ p ∪ M₃ p

/-- Definitional equation for `moveSet`. -/
theorem moveSet_def (p : ℕ × ℕ) : moveSet p = M₁ p ∪ M₂ p ∪ M₃ p := by
  rfl

/-- `moveSet p` coincides with the out-neighbor set of `Digraph.wythoff` at `p`. -/
theorem moveSet_eq_outNeighborSet_wythoff (p : ℕ × ℕ) :
    moveSet p = Digraph.wythoff.outNeighborSet p := by
  rw [moveSet_def, Digraph.outNeighborSet_wythoff]

@[simp, grind =]
theorem mem_moveSet_iff {p q : ℕ × ℕ} :
    q ∈ moveSet p ↔ Digraph.wythoff.Adj p q := by
  rw [moveSet_eq_outNeighborSet_wythoff, Digraph.mem_outNeighborSet_iff]

/-- The diagonal move set $M_3(x, y)$ is empty if and only if $x = 0$ or $y = 0$. -/
theorem M₃_eq_empty_iff {p : ℕ × ℕ} : M₃ p = ∅ ↔ p.1 = 0 ∨ p.2 = 0 :=
  Digraph.wythoffDiagMoves_eq_empty_iff

/-- Part (i) of the Sprague–Grundy theorem on a well-founded out-locally finite impartial game
digraph: a position has Grundy number $0$ if and only if it is a $\mathcal{P}$-position. -/
theorem sprague_grundy_zero_iff_isPPosition {V : Type*} {G : Digraph V}
    {hwf : WellFounded (flip G.Adj)} {hfin : G.IsOutLocallyFinite} {g : V} :
    G.grundy hwf hfin g = 0 ↔ G.IsPPosition hwf g :=
  Digraph.grundy_eq_zero_iff_isPPosition

/-- Part (ii) of the Sprague–Grundy theorem on disjunctive sums of well-founded out-locally finite
impartial game digraphs: the Grundy value of $(g, h)$ in $G \mathbin{\square} H$ is the bitwise XOR
$G_G(g) \oplus G_H(h)$. -/
theorem sprague_grundy_cartSum {V W : Type*} {G : Digraph V} {H : Digraph W}
    {hwfG : WellFounded (flip G.Adj)} {hfinG : G.IsOutLocallyFinite}
    {hwfH : WellFounded (flip H.Adj)} {hfinH : H.IsOutLocallyFinite}
    (p : V × W) :
    (G.cartSum H).grundy (Digraph.cartSum_wellFounded_flip hwfG hwfH)
        (hfinG.cartSum hfinH) p =
      G.grundy hwfG hfinG p.1 ^^^ H.grundy hwfH hfinH p.2 := by
  simpa using Digraph.grundy_cartSum (hwfG := hwfG) (hfinG := hfinG)
    (hwfH := hwfH) (hfinH := hfinH) p.1 p.2

/-! ### Section 2: Classical Wythoff's game and the lower and upper Wythoff sequences -/

/-- Lower Wythoff sequence $a_1(n) = \lfloor n \varphi \rfloor_+$. -/
noncomputable abbrev a₁ : ℕ → ℕ :=
  Digraph.wythoffLower

/-- Upper Wythoff sequence $a_2(n) = \lfloor n (\varphi + 1) \rfloor_+$. -/
noncomputable abbrev a₂ : ℕ → ℕ :=
  Digraph.wythoffUpper

/-- Image set $A_1 = \{a_1(n) : n \in \mathbb{N}\}$ of the lower Wythoff sequence. -/
def A₁ : Set ℕ :=
  {x | ∃ n : ℕ, a₁ n = x}

/-- Image set $A_2 = \{a_2(n) : n \in \mathbb{N}\}$ of the upper Wythoff sequence. -/
def A₂ : Set ℕ :=
  {x | ∃ n : ℕ, a₂ n = x}

/-- Range characterization of `A₁`. -/
theorem A₁_def : A₁ = Set.range a₁ := by rfl

/-- Range characterization of `A₂`. -/
theorem A₂_def : A₂ = Set.range a₂ := by rfl

@[simp]
theorem mem_A₁_iff {x : ℕ} : x ∈ A₁ ↔ ∃ n : ℕ, a₁ n = x := by rfl

@[simp]
theorem mem_A₂_iff {x : ℕ} : x ∈ A₂ ↔ ∃ n : ℕ, a₂ n = x := by rfl

/-- Upper-branch classical Wythoff pairs $P_{0,1} = \{(a_1(n), a_2(n)) : n \in \mathbb{N}\}$. -/
def P₀₁ : Set (ℕ × ℕ) :=
  {p | ∃ n : ℕ, p = (a₁ n, a₂ n)}

/-- Lower-branch classical Wythoff pairs $P_{0,2} = \{(a_2(n), a_1(n)) : n \in \mathbb{N}\}$. -/
def P₀₂ : Set (ℕ × ℕ) :=
  {p | ∃ n : ℕ, p = (a₂ n, a₁ n)}

/-- Combined classical Wythoff pair set $P_0 = P_{0,1} \cup P_{0,2}$. -/
def P₀ : Set (ℕ × ℕ) :=
  P₀₁ ∪ P₀₂

/-- Definitional equation for `P₀₁`. -/
theorem P₀₁_def : P₀₁ = {p : ℕ × ℕ | ∃ n : ℕ, p = (a₁ n, a₂ n)} := by rfl

/-- Definitional equation for `P₀₂`. -/
theorem P₀₂_def : P₀₂ = {p : ℕ × ℕ | ∃ n : ℕ, p = (a₂ n, a₁ n)} := by rfl

/-- Definitional equation for `P₀`. -/
theorem P₀_def : P₀ = P₀₁ ∪ P₀₂ := by rfl

@[simp]
theorem mem_P₀₁_iff {p : ℕ × ℕ} : p ∈ P₀₁ ↔ ∃ n : ℕ, p = (a₁ n, a₂ n) := by rfl

@[simp]
theorem mem_P₀₂_iff {p : ℕ × ℕ} : p ∈ P₀₂ ↔ ∃ n : ℕ, p = (a₂ n, a₁ n) := by rfl

/-- `P₀` agrees with the canonical Wythoff pair set `Digraph.wythoffPairs`. -/
theorem P₀_eq_wythoffPairs : P₀ = Digraph.wythoffPairs := by
  ext p
  simp only [P₀_def, mem_union, mem_P₀₁_iff, mem_P₀₂_iff, Digraph.mem_wythoffPairs_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨n, hn⟩ ↦ ⟨n, .inl hn⟩) (fun ⟨n, hn⟩ ↦ ⟨n, .inr hn⟩),
    fun ⟨n, hn⟩ ↦ hn.elim (fun h ↦ .inl ⟨n, h⟩) (fun h ↦ .inr ⟨n, h⟩)⟩

/-- Membership criterion for `P₀`. -/
theorem mem_P₀_iff {p : ℕ × ℕ} :
    p ∈ P₀ ↔ ∃ n : ℕ, p = (a₁ n, a₂ n) ∨ p = (a₂ n, a₁ n) := by
  rw [P₀_eq_wythoffPairs, Digraph.mem_wythoffPairs_iff]

@[simp]
theorem swap_mem_P₀_iff {p : ℕ × ℕ} : p.swap ∈ P₀ ↔ p ∈ P₀ := by
  rw [P₀_eq_wythoffPairs, Digraph.swap_mem_wythoffPairs_iff]

/-- Wythoff's theorem: $P_0$ is the set of $\mathcal{P}$-positions of classical Wythoff's game. -/
theorem isPPosition_wythoff_iff_mem_P₀ {p : ℕ × ℕ} :
    Digraph.wythoff.IsPPosition Digraph.wythoff_wellFounded_flip p ↔ p ∈ P₀ := by
  rw [P₀_eq_wythoffPairs, Digraph.isPPosition_wythoff_iff]

/-- Set-level form of Wythoff's theorem: the $\mathcal{P}$-position set of `Digraph.wythoff` equals
`P₀`. -/
theorem setOf_isPPosition_wythoff_eq_P₀ :
    {p : ℕ × ℕ | Digraph.wythoff.IsPPosition Digraph.wythoff_wellFounded_flip p} = P₀ := by
  ext p
  exact isPPosition_wythoff_iff_mem_P₀

/-- Part (i) of the Rayleigh partition lemma: $A_1 \cup A_2 = \mathbb{N}$. -/
theorem A₁_union_A₂ : A₁ ∪ A₂ = Set.univ := by
  rw [A₁_def, A₂_def]
  exact Digraph.range_wythoffLower_union_range_wythoffUpper

/-- Counterexample to the literal $n = 0$ boundary of $A_1 \cap A_2 = \emptyset$: since
$a_1(0) = 0 = a_2(0)$, $0$ belongs to both $A_1$ and $A_2$. -/
theorem rayleigh_inter_zero_counterexample : 0 ∈ A₁ ∩ A₂ ∧ A₁ ∩ A₂ ≠ ∅ := by
  have h0 : 0 ∈ A₁ ∩ A₂ :=
    ⟨mem_A₁_iff.mpr ⟨0, Digraph.wythoffLower_zero⟩,
      mem_A₂_iff.mpr ⟨0, Digraph.wythoffUpper_zero⟩⟩
  exact ⟨h0, Set.nonempty_iff_ne_empty.mp ⟨0, h0⟩⟩

/-- Exact intersection of the $\mathbb{N}$-indexed Wythoff sets: $A_1 \cap A_2 = \{0\}$. -/
theorem A₁_inter_A₂_eq_singleton_zero : A₁ ∩ A₂ = {0} := by
  rw [A₁_def, A₂_def]
  exact Digraph.range_wythoffLower_inter_range_wythoffUpper

/-- Disjointness of the positive-index lower and upper Wythoff sequences:
$\{a_1(n) : n \ge 1\} \cap \{a_2(n) : n \ge 1\} = \emptyset$. -/
theorem disjoint_A₁_pos_A₂_pos : Disjoint (a₁ '' Set.Ioi 0) (a₂ '' Set.Ioi 0) :=
  Digraph.wythoffLower_pos_disjoint_wythoffUpper_pos

/-- Complementary positive-integer union $\{a_1(n) : n \ge 1\} \cup \{a_2(n) : n \ge 1\} =
\mathbb{Z}_{> 0}$. -/
theorem A₁_pos_union_A₂_pos : a₁ '' Set.Ioi 0 ∪ a₂ '' Set.Ioi 0 = Set.Ioi 0 :=
  Digraph.wythoffLower_pos_union_wythoffUpper_pos

/-- Consecutive terms of the lower Wythoff sequence differ by $1$ or $2$. -/
theorem a₁_succ_sub (n : ℕ) : a₁ (n + 1) - a₁ n = 1 ∨ a₁ (n + 1) - a₁ n = 2 :=
  Digraph.wythoffLower_succ_sub n

/-- Two-step differences $a_1(n + 2) - a_1(n)$ of the lower Wythoff sequence equal $3$ or $4$. -/
theorem a₁_add_two_sub (n : ℕ) : a₁ (n + 2) - a₁ n = 3 ∨ a₁ (n + 2) - a₁ n = 4 :=
  Digraph.wythoffLower_add_two_sub n

/-- Consecutive terms of the upper Wythoff sequence differ by $2$ or $3$. -/
theorem a₂_succ_sub (m : ℕ) : a₂ (m + 1) - a₂ m = 2 ∨ a₂ (m + 1) - a₂ m = 3 :=
  Digraph.wythoffUpper_succ_sub m

private lemma le_a₁_self (n : ℕ) : n ≤ a₁ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep := a₁_succ_sub k
    omega

/-- Every nonnegative integer $x$ equals either $a_1(n)$ or $a_1(n) - 1$ (with $1 \le a_1(n)$) for
some $n \in \mathbb{N}$. -/
theorem exists_a₁_eq_or_sub_one (x : ℕ) :
    ∃ n : ℕ, x = a₁ n ∨ (1 ≤ a₁ n ∧ x = a₁ n - 1) := by
  classical
  have hex : ∃ n : ℕ, x ≤ a₁ n := ⟨x, le_a₁_self x⟩
  have hn_le : x ≤ a₁ (Nat.find hex) := Nat.find_spec hex
  rcases hfind : Nat.find hex with _ | k
  · rw [hfind] at hn_le
    have ha0 : a₁ 0 = 0 := Digraph.wythoffLower_zero
    have hx0 : x = 0 := by omega
    exact ⟨0, .inl (by omega)⟩
  · rw [hfind] at hn_le
    have hlt : k < Nat.find hex := by omega
    have hgt : a₁ k < x := not_le.mp (Nat.find_min hex hlt)
    have hstep := a₁_succ_sub k
    refine ⟨k + 1, ?_⟩
    omega

/-- Refined index bound: whenever $2 \le x$, any representation $x \in \{a_1(n), a_1(n) - 1\}$ may
be chosen with $2 \le n$. -/
theorem exists_a₁_ge_two_of_ge_two {x : ℕ} (hx : 2 ≤ x) :
    ∃ n : ℕ, 2 ≤ n ∧ (x = a₁ n ∨ (1 ≤ a₁ n ∧ x = a₁ n - 1)) := by
  obtain ⟨n, hn⟩ := exists_a₁_eq_or_sub_one x
  refine ⟨n, ?_, hn⟩
  have hv0 : a₁ 0 = 0 := Digraph.wythoffLower_zero
  have hv1 : a₁ 1 = 1 := Digraph.wythoffLower_values.2.1
  by_contra hlt
  interval_cases n
  · rcases hn with h | ⟨h1, _⟩ <;> omega
  · rcases hn with h | ⟨_, h⟩ <;> omega

/-- Counterexample at $n = 0$ to the unrestricted three-consecutive-integers claim for
$\lfloor m(\varphi + 1) \rfloor$, $\lfloor (n - 1)\varphi \rfloor$, and $\lfloor n\varphi \rfloor$
over $\mathbb{Z}$. -/
theorem two_cases_counterexample_zero :
    ¬ ((∃ m : ℕ,
          ⌊(m : ℝ) * (Real.goldenRatio + 1)⌋ + 1 = ⌊((-1 : ℤ) : ℝ) * Real.goldenRatio⌋ ∧
            ⌊((-1 : ℤ) : ℝ) * Real.goldenRatio⌋ + 1 = ⌊(0 : ℝ) * Real.goldenRatio⌋) ∨
        (∃ m : ℕ,
          ⌊((-1 : ℤ) : ℝ) * Real.goldenRatio⌋ + 1 = ⌊(m : ℝ) * (Real.goldenRatio + 1)⌋ ∧
            ⌊(m : ℝ) * (Real.goldenRatio + 1)⌋ + 1 = ⌊(0 : ℝ) * Real.goldenRatio⌋)) := by
  have hφ_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have h0 : ⌊(0 : ℝ) * Real.goldenRatio⌋ = 0 := by simp
  rintro (⟨m, _, hm2⟩ | ⟨m, _, hm2⟩)
  · rw [h0] at hm2
    have hle : ⌊((-1 : ℤ) : ℝ) * Real.goldenRatio⌋ ≤ -2 := by
      rw [Int.floor_le_iff]
      push_cast
      linarith
    omega
  · rw [h0] at hm2
    have hnn : 0 ≤ (m : ℝ) * (Real.goldenRatio + 1) := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hfl : 0 ≤ ⌊(m : ℝ) * (Real.goldenRatio + 1)⌋ := Int.floor_nonneg.mpr hnn
    omega

/-- Counterexample at $n = 1$ to the unrestricted three-consecutive-integers claim:
$a_1(0) = 0$ and $a_1(1) = 1$, while $a_2(m) \ge 0$ cannot equal $-1$ or lie strictly between $0$
and $1$. -/
theorem two_cases_counterexample_one :
    ¬ ((∃ m : ℕ, (a₂ m : ℤ) + 1 = (a₁ (1 - 1) : ℤ) ∧ (a₁ (1 - 1) : ℤ) + 1 = (a₁ 1 : ℤ)) ∨
        (∃ m : ℕ, (a₁ (1 - 1) : ℤ) + 1 = (a₂ m : ℤ) ∧ (a₂ m : ℤ) + 1 = (a₁ 1 : ℤ))) := by
  have ha0 : a₁ (1 - 1) = 0 := Digraph.wythoffLower_zero
  have ha1 : a₁ 1 = 1 := Digraph.wythoffLower_values.2.1
  rw [ha0, ha1]
  push_cast
  omega

/-- Repaired three-consecutive-integers trichotomy for $n \ge 2$: either
$(a_2(m), a_1(n - 1), a_1(n))$ are consecutive integers or $(a_1(n - 1), a_2(m), a_1(n))$ are
consecutive integers, for some $m \ge 1$. -/
theorem two_cases {n : ℕ} (hn : 2 ≤ n) :
    (∃ m : ℕ, 1 ≤ m ∧ a₁ (n - 1) = a₂ m + 1 ∧ a₁ n = a₂ m + 2) ∨
      (∃ m : ℕ, 1 ≤ m ∧ a₂ m = a₁ (n - 1) + 1 ∧ a₁ n = a₂ m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : a₁ (k + 2) - a₁ (k + 1) = 1 ∨ a₁ (k + 2) - a₁ (k + 1) = 2 := a₁_succ_sub (k + 1)
  have h0 : a₁ (k + 1) - a₁ k = 1 ∨ a₁ (k + 1) - a₁ k = 2 := a₁_succ_sub k
  have h2 : a₁ (k + 2) - a₁ k = 3 ∨ a₁ (k + 2) - a₁ k = 4 := a₁_add_two_sub k
  have hmono_k1 : a₁ k < a₁ (k + 1) := Digraph.wythoffLower_strictMono (Nat.lt_succ_self k)
  have hmono_k2 : a₁ (k + 1) < a₁ (k + 2) :=
    Digraph.wythoffLower_strictMono (Nat.lt_succ_self (k + 1))
  have hpred : k + 2 - 1 = k + 1 := by omega
  rw [hpred]
  rcases h1 with hstep1 | hstep2
  · left
    have hk_step : a₁ (k + 1) - a₁ k = 2 := by omega
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      subst hk_eq
      change a₁ 2 - a₁ 1 = 1 at hstep1
      have hv1 : a₁ 1 = 1 := Digraph.wythoffLower_values.2.1
      have hv2 : a₁ 2 = 3 := Digraph.wythoffLower_values.2.2.1
      omega
    set z : ℕ := a₁ (k + 1) - 1
    have hz_def : z = a₁ (k + 1) - 1 := rfl
    have hz_pos : z ∈ Set.Ioi 0 := by
      have ha1_ge : 1 ≤ a₁ k := le_trans hk_pos (le_a₁_self k)
      change 0 < z
      omega
    have hz_not_A1 : z ∉ a₁ '' Set.Ioi 0 := by
      rintro ⟨r, _, hr⟩
      change a₁ r = z at hr
      rcases lt_trichotomy r k with hrk | rfl | hkr
      · have hlt_r : a₁ r < a₁ k := Digraph.wythoffLower_strictMono hrk
        omega
      · omega
      · have hrk1 : k + 1 ≤ r := hkr
        have hle_r : a₁ (k + 1) ≤ a₁ r := Digraph.wythoffLower_strictMono.monotone hrk1
        omega
    have hz_mem : z ∈ a₁ '' Set.Ioi 0 ∪ a₂ '' Set.Ioi 0 := by
      rw [A₁_pos_union_A₂_pos]
      exact hz_pos
    rcases hz_mem with hA1 | ⟨m, hm_pos, hm_eq⟩
    · exact (hz_not_A1 hA1).elim
    · change a₂ m = z at hm_eq
      refine ⟨m, hm_pos, ?_, ?_⟩ <;> omega
  · right
    set z : ℕ := a₁ (k + 1) + 1
    have hz_def : z = a₁ (k + 1) + 1 := rfl
    have ha1_pos : 1 ≤ a₁ (k + 1) := le_trans (by omega : 1 ≤ k + 1) (le_a₁_self (k + 1))
    have hz_pos : z ∈ Set.Ioi 0 := by
      change 0 < z
      omega
    have hz_not_A1 : z ∉ a₁ '' Set.Ioi 0 := by
      rintro ⟨r, _, hr⟩
      change a₁ r = z at hr
      rcases le_or_gt r (k + 1) with hrle | hrgt
      · have hle_r : a₁ r ≤ a₁ (k + 1) := Digraph.wythoffLower_strictMono.monotone hrle
        omega
      · have hrk2 : k + 2 ≤ r := hrgt
        have hle_r : a₁ (k + 2) ≤ a₁ r := Digraph.wythoffLower_strictMono.monotone hrk2
        omega
    have hz_mem : z ∈ a₁ '' Set.Ioi 0 ∪ a₂ '' Set.Ioi 0 := by
      rw [A₁_pos_union_A₂_pos]
      exact hz_pos
    rcases hz_mem with hA1 | ⟨m, hm_pos, hm_eq⟩
    · exact (hz_not_A1 hA1).elim
    · change a₂ m = z at hm_eq
      refine ⟨m, hm_pos, ?_, ?_⟩ <;> omega

/-! ### Section 3: Recursive sequence `variantG`, sequences `b₁`, `b₂`, and set `P₁` -/

private lemma lt_of_a₁_eq_a₂_add_one {n m : ℕ} (h : a₁ n = a₂ m + 1) : m < n := by
  by_contra hge
  have hmn : n ≤ m := Nat.not_lt.mp hge
  have ha1_le : a₁ n ≤ a₁ m := Digraph.wythoffLower_strictMono.monotone hmn
  have ha2_eq : a₂ m = a₁ m + m := Digraph.wythoffUpper_eq_add m
  omega

/-- The recursive binary sequence $g : \mathbb{N} \to \mathbb{N}$ of Definition `\ref{newfunction}`,
satisfying $g(0) = 1$, $g(1) = 0$, $g(n) = 1 - g(m)$ whenever $a_1(n) = a_2(m) + 1$, and $g(n) = 1$
otherwise. -/
noncomputable def variantG (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, a₁ n = a₂ m + 1 then 1 - variantG h.choose else 1
termination_by n
decreasing_by exact lt_of_a₁_eq_a₂_add_one h.choose_spec

/-- Whenever $a_1(n) = a_2(m) + 1$, `variantG n = 1 - variantG m`. -/
theorem variantG_of_eq_add_one {n m : ℕ} (h : a₁ n = a₂ m + 1) :
    variantG n = 1 - variantG m := by
  classical
  conv_lhs => unfold variantG
  have hex : ∃ k : ℕ, a₁ n = a₂ k + 1 := ⟨m, h⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hkeq : hex.choose = m := by
    apply Digraph.wythoffUpper_strictMono.injective
    have hs : a₁ n = a₂ hex.choose + 1 := hex.choose_spec
    change a₂ hex.choose = a₂ m
    omega
  rw [hkeq]

/-- Whenever no $m \in \mathbb{N}$ satisfies $a_1(n) = a_2(m) + 1$, `variantG n = 1`. -/
theorem variantG_of_forall_ne {n : ℕ} (h : ∀ m : ℕ, a₁ n ≠ a₂ m + 1) :
    variantG n = 1 := by
  classical
  conv_lhs => unfold variantG
  have hne : ¬ ∃ m : ℕ, a₁ n = a₂ m + 1 := by
    rintro ⟨m, hm⟩
    exact h m hm
  exact dite_eq_right_of_eq_false (eq_false hne)

@[simp, grind =]
theorem variantG_zero : variantG 0 = 1 := by
  apply variantG_of_forall_ne
  intro m hm
  have ha0 : a₁ 0 = 0 := Digraph.wythoffLower_zero
  omega

@[simp, grind =]
theorem variantG_one : variantG 1 = 0 := by
  have ha1 : a₁ 1 = 1 := Digraph.wythoffLower_values.2.1
  have hu0 : a₂ 0 = 0 := Digraph.wythoffUpper_zero
  have h1 : a₁ 1 = a₂ 0 + 1 := by omega
  rw [variantG_of_eq_add_one h1, variantG_zero]

/-- `variantG n` takes only the values $0$ and $1$. -/
theorem variantG_eq_zero_or_one (n : ℕ) : variantG n = 0 ∨ variantG n = 1 := by
  classical
  by_cases hex : ∃ m : ℕ, a₁ n = a₂ m + 1
  · obtain ⟨m, hm⟩ := hex
    rw [variantG_of_eq_add_one hm]
    omega
  · push Not at hex
    exact .inr (variantG_of_forall_ne hex)

/-- Upper bound `variantG n ≤ 1` for all $n \in \mathbb{N}$. -/
theorem variantG_le_one (n : ℕ) : variantG n ≤ 1 := by
  rcases variantG_eq_zero_or_one n with h | h <;> omega

/-- Non-truncation guard: $1 \le a_1(n) + g(n)$ for every $n \in \mathbb{N}$. -/
theorem one_le_a₁_add_variantG (n : ℕ) : 1 ≤ a₁ n + variantG n := by
  cases n with
  | zero => simp
  | succ k =>
    have ha : 1 ≤ a₁ (k + 1) := le_trans (Nat.succ_pos k) (le_a₁_self (k + 1))
    omega

/-- Variant lower sequence $b_1(n) = \lfloor n\varphi \rfloor_+ + g(n) - 1$. -/
noncomputable def b₁ (n : ℕ) : ℕ :=
  a₁ n + variantG n - 1

/-- Variant upper sequence $b_2(n) = \lfloor n(\varphi + 1) \rfloor_+ + g(n)$. -/
noncomputable def b₂ (n : ℕ) : ℕ :=
  a₂ n + variantG n

/-- Image set $B_1 = \{b_1(n) : n \in \mathbb{N}\}$. -/
def B₁ : Set ℕ :=
  {x | ∃ n : ℕ, b₁ n = x}

/-- Image set $B_2 = \{b_2(n) : n \in \mathbb{N}\}$. -/
def B₂ : Set ℕ :=
  {x | ∃ n : ℕ, b₂ n = x}

/-- Definitional equation for `b₁`. -/
theorem b₁_def (n : ℕ) : b₁ n = a₁ n + variantG n - 1 := by rfl

/-- Definitional equation for `b₂`. -/
theorem b₂_def (n : ℕ) : b₂ n = a₂ n + variantG n := by rfl

/-- Range characterization of `B₁`. -/
theorem B₁_def : B₁ = Set.range b₁ := by rfl

/-- Range characterization of `B₂`. -/
theorem B₂_def : B₂ = Set.range b₂ := by rfl

@[simp]
theorem mem_B₁_iff {x : ℕ} : x ∈ B₁ ↔ ∃ n : ℕ, b₁ n = x := by rfl

@[simp]
theorem mem_B₂_iff {x : ℕ} : x ∈ B₂ ↔ ∃ n : ℕ, b₂ n = x := by rfl

/-- Subtraction-free identity $b_1(n) + 1 = a_1(n) + g(n)$ valid for all $n \in \mathbb{N}$. -/
theorem b₁_add_one (n : ℕ) : b₁ n + 1 = a₁ n + variantG n := by
  have h := one_le_a₁_add_variantG n
  rw [b₁_def]
  omega

/-- For every $n \in \mathbb{N}$, $b_1(n) \le a_1(n)$. -/
theorem b₁_le_a₁ (n : ℕ) : b₁ n ≤ a₁ n := by
  have h1 := b₁_add_one n
  have h2 := variantG_le_one n
  omega

/-- For every $n \in \mathbb{N}$, $a_2(n) \le b_2(n)$. -/
theorem a₂_le_b₂ (n : ℕ) : a₂ n ≤ b₂ n := by
  rw [b₂_def]
  omega

/-- For every $n \in \mathbb{N}$, $b_2(n) \le a_2(n) + 1$. -/
theorem b₂_le_a₂_add_one (n : ℕ) : b₂ n ≤ a₂ n + 1 := by
  rw [b₂_def]
  have := variantG_le_one n
  omega

/-- Exact coordinate difference $b_2(n) = b_1(n) + n + 1$. -/
theorem b₂_eq_b₁_add (n : ℕ) : b₂ n = b₁ n + n + 1 := by
  have h1 := b₁_add_one n
  have h2 : a₂ n = a₁ n + n := Digraph.wythoffUpper_eq_add n
  rw [b₂_def]
  omega

/-- Difference identity $b_2(n) - b_1(n) = n + 1$. -/
@[simp]
theorem b₂_sub_b₁ (n : ℕ) : b₂ n - b₁ n = n + 1 := by
  have h := b₂_eq_b₁_add n
  omega

@[simp]
theorem b₁_zero : b₁ 0 = 0 := by
  have ha0 : a₁ 0 = 0 := Digraph.wythoffLower_zero
  rw [b₁_def, ha0, variantG_zero]

@[simp]
theorem b₁_one : b₁ 1 = 0 := by
  have ha1 : a₁ 1 = 1 := Digraph.wythoffLower_values.2.1
  rw [b₁_def, ha1, variantG_one]

@[simp]
theorem b₂_zero : b₂ 0 = 1 := by
  have hu0 : a₂ 0 = 0 := Digraph.wythoffUpper_zero
  rw [b₂_def, hu0, variantG_zero]

@[simp]
theorem b₂_one : b₂ 1 = 2 := by
  have hu1 : a₂ 1 = 2 := Digraph.wythoffUpper_values.2.1
  rw [b₂_def, hu1, variantG_one]

/-- Evaluation `variantG 2 = 1`. -/
theorem variantG_two : variantG 2 = 1 := by
  have ha2 : a₁ 2 = 3 := Digraph.wythoffLower_values.2.2.1
  have hu1 : a₂ 1 = 2 := Digraph.wythoffUpper_values.2.1
  have h2 : a₁ 2 = a₂ 1 + 1 := by omega
  rw [variantG_of_eq_add_one h2, variantG_one]

/-- Evaluation `b₁ 2 = 3`. -/
theorem b₁_two : b₁ 2 = 3 := by
  have ha2 : a₁ 2 = 3 := Digraph.wythoffLower_values.2.2.1
  rw [b₁_def, ha2, variantG_two]

/-- Evaluation `b₂ 2 = 6`. -/
theorem b₂_two : b₂ 2 = 6 := by
  have hu2 : a₂ 2 = 5 := Digraph.wythoffUpper_values.2.2.1
  rw [b₂_def, hu2, variantG_two]

/-- Upper-branch variant pairs $P_{1,1} = \{(b_1(n), b_2(n)) : n \in \mathbb{N}\}$. -/
def P₁₁ : Set (ℕ × ℕ) :=
  {p | ∃ n : ℕ, p = (b₁ n, b₂ n)}

/-- Lower-branch variant pairs $P_{1,2} = \{(b_2(n), b_1(n)) : n \in \mathbb{N}\}$. -/
def P₁₂ : Set (ℕ × ℕ) :=
  {p | ∃ n : ℕ, p = (b₂ n, b₁ n)}

/-- Candidate $\mathcal{P}$-position set $P_1 = P_{1,1} \cup P_{1,2} \cup \{(0, 0), (1, 1)\}$ of
the variant of Wythoff's game. -/
def P₁ : Set (ℕ × ℕ) :=
  P₁₁ ∪ P₁₂ ∪ {(0, 0), (1, 1)}

/-- Definitional equation for `P₁₁`. -/
theorem P₁₁_def : P₁₁ = {p : ℕ × ℕ | ∃ n : ℕ, p = (b₁ n, b₂ n)} := by rfl

/-- Definitional equation for `P₁₂`. -/
theorem P₁₂_def : P₁₂ = {p : ℕ × ℕ | ∃ n : ℕ, p = (b₂ n, b₁ n)} := by rfl

/-- Definitional equation for `P₁`. -/
theorem P₁_def : P₁ = P₁₁ ∪ P₁₂ ∪ {(0, 0), (1, 1)} := by rfl

@[simp]
theorem mem_P₁₁_iff {p : ℕ × ℕ} : p ∈ P₁₁ ↔ ∃ n : ℕ, p = (b₁ n, b₂ n) := by rfl

@[simp]
theorem mem_P₁₂_iff {p : ℕ × ℕ} : p ∈ P₁₂ ↔ ∃ n : ℕ, p = (b₂ n, b₁ n) := by rfl

/-- Membership criterion for `P₁`. -/
theorem mem_P₁_iff {p : ℕ × ℕ} :
    p ∈ P₁ ↔ (∃ n : ℕ, p = (b₁ n, b₂ n)) ∨ (∃ n : ℕ, p = (b₂ n, b₁ n)) ∨
      p = (0, 0) ∨ p = (1, 1) := by
  simp only [P₁_def, mem_union, mem_P₁₁_iff, mem_P₁₂_iff, mem_insert_iff, mem_singleton_iff]
  tauto

@[simp]
theorem swap_mem_P₁_iff {p : ℕ × ℕ} : p.swap ∈ P₁ ↔ p ∈ P₁ := by
  have haux : ∀ q : ℕ × ℕ, q ∈ P₁ → q.swap ∈ P₁ := by
    intro q hq
    rcases mem_P₁_iff.mp hq with ⟨n, rfl⟩ | ⟨n, rfl⟩ | rfl | rfl
    · exact mem_P₁_iff.mpr (.inr (.inl ⟨n, rfl⟩))
    · exact mem_P₁_iff.mpr (.inl ⟨n, rfl⟩)
    · exact mem_P₁_iff.mpr (.inr (.inr (.inl rfl)))
    · exact mem_P₁_iff.mpr (.inr (.inr (.inr rfl)))
  exact ⟨fun h ↦ by simpa using haux p.swap h, haux p⟩

/-- Every terminal position $(x, y)$ with $x + y \le 2$ belongs to $P_1$. -/
theorem variantTerminalSet_subset_P₁ : variantTerminalSet ⊆ P₁ := by
  intro p hp
  rw [variantTerminalSet_eq_explicit] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_P₁_iff.mpr (.inr (.inr (.inl rfl)))
  · exact mem_P₁_iff.mpr (.inr (.inl ⟨0, by simp⟩))
  · exact mem_P₁_iff.mpr (.inl ⟨0, by simp⟩)
  · exact mem_P₁_iff.mpr (.inr (.inr (.inr rfl)))
  · exact mem_P₁_iff.mpr (.inr (.inl ⟨1, by simp⟩))
  · exact mem_P₁_iff.mpr (.inl ⟨1, by simp⟩)

end Papers.arxiv_2510_11767

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Enchong Li, Akito Tsujii,
   "Two Dimensional Silver Dollar Game", arXiv:2506.06307 (v1),
   https://arxiv.org/abs/2506.06307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06307.CornerTwoRooks

/-!
# Two-Dimensional Silver Dollar Game without a Push and Isomorphism with Corner the Two Rooks

This module formalizes Subsection 1.2 and Lemma 1 of Ryohei Miyadera,
Enchong Li, and Akito Tsujii, *Two Dimensional Silver Dollar Game* (`arXiv:2506.06307v1`).

## Main declarations

- `Papers.arxiv_2506_06307.noPushSilverDollarDigraph`,
  `Papers.arxiv_2506_06307.noPushSilverDollarDigraph_adj_iff`,
  `Papers.arxiv_2506_06307.noPushSilverDollarDigraph_wellFounded_flip`
- `Papers.arxiv_2506_06307.noDropNoPushDigraph`,
  `Papers.arxiv_2506_06307.noDropNoPushDigraph_wellFounded_flip`,
  `Papers.arxiv_2506_06307.noDropNoPushIsoCornerTwoRooks`
- `Papers.arxiv_2506_06307.noPushSilverDollar_isPPosition_iff_noDrop`,
  `Papers.arxiv_2506_06307.lemma_samemath_isPPosition_iff`
- `Papers.arxiv_2506_06307.noPushP0Set`,
  `Papers.arxiv_2506_06307.noPushP1Set`,
  `Papers.arxiv_2506_06307.noPushN0Set`,
  `Papers.arxiv_2506_06307.noPushPSet`
- `Papers.arxiv_2506_06307.noPushSilverDollar_isPPosition_iff`,
  `Papers.arxiv_2506_06307.noPushSilverDollar_nonvacuity_witness`

## Source correspondence

- `1D2Dcoindrop.tex` (`arXiv:2506.06307v1`):
  - `\label{twocoinnopush}`: `noPushSilverDollarDigraph`, `noPushSilverDollarDigraph_adj_iff`,
    `noPushSilverDollarDigraph_wellFounded_flip`.
  - `\label{withoutpush}`: `noPushP0Set`, `noPushP1Set`, `noPushN0Set`, and `noPushPSet`
    (`P_0 ∪ P_1 - N_0`).
  - `\label{samemath}` (Lemma 1): `noPushSilverDollar_isPPosition_iff_noDrop`,
    `noDropNoPushIsoCornerTwoRooks`, and `lemma_samemath_isPPosition_iff` (dropping a single coin
    off the board while the other remains on the board yields a 1-coin N-position, so forbidding
    moves off the board preserves P-positions and gives a digraph isomorphism with
    *Corner the Two Rooks* via `(w, x, y, z) ↦ (w - 1, x - 1, y - 1, z - 1)`).
  - `\label{gamewithoutpush}` (Theorem 3): `noPushSilverDollar_isPPosition_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_06307

/-! ### 1. Two-Dimensional Silver Dollar Game without a Push -/

/-- Move digraph of the two-dimensional Silver Dollar game without a push:
two coins on the 1-indexed board `{1, 2, ...}^2` move horizontally left or vertically upward as
far as desired (including dropping off the board to coordinate `0`); jumping over another coin is
permitted, landing on another on-board coin is forbidden, and pushing is disallowed. -/
def noPushSilverDollarDigraph : Digraph BoardPos4 where
  Adj p q :=
    let (w, x, y, z) := p
    let (w', x', y', z') := q
    (OnBoard w x ∧ w' < w ∧ x' = x ∧ y' = y ∧ z' = z ∧
      (0 < w' → OnBoard y z → (w', x) ≠ (y, z))) ∨
    (OnBoard w x ∧ w' = w ∧ x' < x ∧ y' = y ∧ z' = z ∧
      (0 < x' → OnBoard y z → (w, x') ≠ (y, z))) ∨
    (OnBoard y z ∧ w' = w ∧ x' = x ∧ y' < y ∧ z' = z ∧
      (0 < y' → OnBoard w x → (w, x) ≠ (y', z))) ∨
    (OnBoard y z ∧ w' = w ∧ x' = x ∧ y' = y ∧ z' < z ∧
      (0 < z' → OnBoard w x → (w, x) ≠ (y, z')))

/-- Definitional unfolding of `noPushSilverDollarDigraph`. -/
lemma noPushSilverDollarDigraph_def :
    noPushSilverDollarDigraph =
      ⟨fun p q ↦
        let (w, x, y, z) := p
        let (w', x', y', z') := q
        (OnBoard w x ∧ w' < w ∧ x' = x ∧ y' = y ∧ z' = z ∧
          (0 < w' → OnBoard y z → (w', x) ≠ (y, z))) ∨
        (OnBoard w x ∧ w' = w ∧ x' < x ∧ y' = y ∧ z' = z ∧
          (0 < x' → OnBoard y z → (w, x') ≠ (y, z))) ∨
        (OnBoard y z ∧ w' = w ∧ x' = x ∧ y' < y ∧ z' = z ∧
          (0 < y' → OnBoard w x → (w, x) ≠ (y', z))) ∨
        (OnBoard y z ∧ w' = w ∧ x' = x ∧ y' = y ∧ z' < z ∧
          (0 < z' → OnBoard w x → (w, x) ≠ (y, z')))⟩ := by
  unfold noPushSilverDollarDigraph
  rfl

/-- Characterization of legal moves in `noPushSilverDollarDigraph`. -/
@[simp, grind =]
theorem noPushSilverDollarDigraph_adj_iff {w x y z w' x' y' z' : ℕ} :
    noPushSilverDollarDigraph.Adj (w, x, y, z) (w', x', y', z') ↔
      (OnBoard w x ∧ w' < w ∧ x' = x ∧ y' = y ∧ z' = z ∧
        (0 < w' → OnBoard y z → (w', x) ≠ (y, z))) ∨
      (OnBoard w x ∧ w' = w ∧ x' < x ∧ y' = y ∧ z' = z ∧
        (0 < x' → OnBoard y z → (w, x') ≠ (y, z))) ∨
      (OnBoard y z ∧ w' = w ∧ x' = x ∧ y' < y ∧ z' = z ∧
        (0 < y' → OnBoard w x → (w, x) ≠ (y', z))) ∨
      (OnBoard y z ∧ w' = w ∧ x' = x ∧ y' = y ∧ z' < z ∧
        (0 < z' → OnBoard w x → (w, x) ≠ (y, z'))) := by
  rw [noPushSilverDollarDigraph_def]

/-- The reverse move relation of `noPushSilverDollarDigraph` is well-founded. -/
theorem noPushSilverDollarDigraph_wellFounded_flip :
    WellFounded (flip noPushSilverDollarDigraph.Adj) := by
  refine Digraph.wellFounded_flip_of_measure
    (f := fun p : BoardPos4 ↦ p.1 + p.2.1 + p.2.2.1 + p.2.2.2) ?_
  rintro ⟨w, x, y, z⟩ ⟨w', x', y', z'⟩ hadj
  rw [noPushSilverDollarDigraph_adj_iff] at hadj
  dsimp only
  rcases hadj with ⟨_, hw, rfl, rfl, rfl, _⟩ | ⟨_, rfl, hx, rfl, rfl, _⟩ |
    ⟨_, rfl, rfl, hy, rfl, _⟩ | ⟨_, rfl, rfl, rfl, hz, _⟩ <;> omega

/-- Any position with both coins off the board is a sink of `noPushSilverDollarDigraph`. -/
private lemma noPushSilverDollarDigraph_isSink_of_zeroCoinPos {p : BoardPos4}
    (hp : ZeroCoinPos p) : noPushSilverDollarDigraph.IsSink p := by
  rcases p with ⟨w, x, y, z⟩
  rw [Digraph.isSink_iff]
  rintro ⟨w', x', y', z'⟩ hadj
  simp only [zeroCoinPos_iff] at hp
  simp only [noPushSilverDollarDigraph_adj_iff, onBoard_iff] at hadj
  tauto

/-- Any position with exactly one coin remaining on the board is not a $\mathcal{P}$-position in
`noPushSilverDollarDigraph`, because the remaining coin can be dropped off the board to a
`ZeroCoinPos` sink. -/
theorem noPushSilverDollarDigraph_not_isPPosition_of_oneCoinPos
    (hwf : WellFounded (flip noPushSilverDollarDigraph.Adj)) {p : BoardPos4} (hp : OneCoinPos p) :
    ¬ noPushSilverDollarDigraph.IsPPosition hwf p := by
  rcases p with ⟨w, x, y, z⟩
  rw [Digraph.isPPosition_iff, not_forall]
  simp only [oneCoinPos_iff] at hp
  rcases hp with ⟨⟨hw, hx⟩, h2⟩ | ⟨h1, ⟨hy, hz⟩⟩
  · refine ⟨(0, x, y, z), ?_⟩
    rw [not_imp, not_not]
    refine ⟨?_, Digraph.isPPosition_of_isSink (noPushSilverDollarDigraph_isSink_of_zeroCoinPos ?_)⟩
    · simp only [noPushSilverDollarDigraph_adj_iff, onBoard_iff]
      exact .inl ⟨⟨hw, hx⟩, hw, trivial, trivial, trivial, fun h _ ↦ (Nat.lt_irrefl 0 h).elim⟩
    · simp only [zeroCoinPos_iff, Nat.lt_irrefl, false_and, not_false_eq_true, h2, and_self]
  · refine ⟨(w, x, 0, z), ?_⟩
    rw [not_imp, not_not]
    refine ⟨?_, Digraph.isPPosition_of_isSink (noPushSilverDollarDigraph_isSink_of_zeroCoinPos ?_)⟩
    · simp only [noPushSilverDollarDigraph_adj_iff, onBoard_iff]
      exact .inr (.inr (.inl ⟨⟨hy, hz⟩, trivial, trivial, hy, trivial,
        fun h _ ↦ (Nat.lt_irrefl 0 h).elim⟩))
    · simp only [zeroCoinPos_iff, h1, Nat.lt_irrefl, false_and, not_false_eq_true, and_self]

/-! ### 2. Forbidding Moves Off the Board and Isomorphism with Corner the Two Rooks -/

/-- Auxiliary digraph obtained from `noPushSilverDollarDigraph` by forbidding coins from moving
outside `{1, 2, ...}^2`. -/
def noDropNoPushDigraph : Digraph BoardPos4 where
  Adj p q :=
    ValidTwoCoinPos p ∧
      ((0 < q.1 ∧ q.1 < p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 = p.2.2.1 ∧ q.2.2.2 = p.2.2.2 ∧
          (q.1, p.2.1) ≠ (p.2.2.1, p.2.2.2)) ∨
       (q.1 = p.1 ∧ 0 < q.2.1 ∧ q.2.1 < p.2.1 ∧ q.2.2.1 = p.2.2.1 ∧ q.2.2.2 = p.2.2.2 ∧
          (p.1, q.2.1) ≠ (p.2.2.1, p.2.2.2)) ∨
       (q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ 0 < q.2.2.1 ∧ q.2.2.1 < p.2.2.1 ∧ q.2.2.2 = p.2.2.2 ∧
          (p.1, p.2.1) ≠ (q.2.2.1, p.2.2.2)) ∨
       (q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 = p.2.2.1 ∧ 0 < q.2.2.2 ∧ q.2.2.2 < p.2.2.2 ∧
          (p.1, p.2.1) ≠ (p.2.2.1, q.2.2.2)))

/-- Definitional unfolding of `noDropNoPushDigraph`. -/
lemma noDropNoPushDigraph_def :
    noDropNoPushDigraph =
      ⟨fun p q ↦
        ValidTwoCoinPos p ∧
          ((0 < q.1 ∧ q.1 < p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 = p.2.2.1 ∧ q.2.2.2 = p.2.2.2 ∧
              (q.1, p.2.1) ≠ (p.2.2.1, p.2.2.2)) ∨
           (q.1 = p.1 ∧ 0 < q.2.1 ∧ q.2.1 < p.2.1 ∧ q.2.2.1 = p.2.2.1 ∧ q.2.2.2 = p.2.2.2 ∧
              (p.1, q.2.1) ≠ (p.2.2.1, p.2.2.2)) ∨
           (q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ 0 < q.2.2.1 ∧ q.2.2.1 < p.2.2.1 ∧ q.2.2.2 = p.2.2.2 ∧
              (p.1, p.2.1) ≠ (q.2.2.1, p.2.2.2)) ∨
           (q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 = p.2.2.1 ∧ 0 < q.2.2.2 ∧ q.2.2.2 < p.2.2.2 ∧
              (p.1, p.2.1) ≠ (p.2.2.1, q.2.2.2)))⟩ := by
  unfold noDropNoPushDigraph
  rfl

/-- Characterization of legal moves in `noDropNoPushDigraph` on 4-tuples. -/
@[simp, grind =]
theorem noDropNoPushDigraph_adj_iff {w x y z w' x' y' z' : ℕ} :
    noDropNoPushDigraph.Adj (w, x, y, z) (w', x', y', z') ↔
      ValidTwoCoinPos (w, x, y, z) ∧
        ((0 < w' ∧ w' < w ∧ x' = x ∧ y' = y ∧ z' = z ∧ (w', x) ≠ (y, z)) ∨
         (w' = w ∧ 0 < x' ∧ x' < x ∧ y' = y ∧ z' = z ∧ (w, x') ≠ (y, z)) ∨
         (w' = w ∧ x' = x ∧ 0 < y' ∧ y' < y ∧ z' = z ∧ (w, x) ≠ (y', z)) ∨
         (w' = w ∧ x' = x ∧ y' = y ∧ 0 < z' ∧ z' < z ∧ (w, x) ≠ (y, z'))) := by
  rw [noDropNoPushDigraph_def]

/-- Every move in `noDropNoPushDigraph` preserves `ValidTwoCoinPos`. -/
theorem validTwoCoinPos_of_noDropNoPushDigraph_adj {p q : BoardPos4}
    (h : noDropNoPushDigraph.Adj p q) : ValidTwoCoinPos q := by
  rcases p with ⟨w, x, y, z⟩
  rcases q with ⟨w', x', y', z'⟩
  rw [noDropNoPushDigraph_adj_iff] at h
  rcases h with ⟨hp, ⟨hw', _, rfl, rfl, rfl, hne⟩ | ⟨rfl, hx', _, rfl, rfl, hne⟩ |
    ⟨rfl, rfl, hy', _, rfl, hne⟩ | ⟨rfl, rfl, rfl, hz', _, hne⟩⟩
  all_goals
    simp only [validTwoCoinPos_iff] at hp ⊢
    rcases hp with ⟨⟨hw, hx⟩, ⟨hy, hz⟩, -⟩
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hne⟩

/-- The reverse move relation of `noDropNoPushDigraph` is well-founded. -/
theorem noDropNoPushDigraph_wellFounded_flip :
    WellFounded (flip noDropNoPushDigraph.Adj) := by
  refine Digraph.wellFounded_flip_of_measure
    (f := fun p : BoardPos4 ↦ p.1 + p.2.1 + p.2.2.1 + p.2.2.2) ?_
  rintro ⟨w, x, y, z⟩ ⟨w', x', y', z'⟩ hadj
  rw [noDropNoPushDigraph_adj_iff] at hadj
  dsimp only
  rcases hadj with ⟨-, h1 | h2 | h3 | h4⟩ <;> omega

/-- First part of Lemma 1: on valid two-coin configurations, forbidding
moves off the board preserves the exact set of $\mathcal{P}$-positions. -/
theorem noPushSilverDollar_isPPosition_iff_noDrop
    (hwf₁ : WellFounded (flip noPushSilverDollarDigraph.Adj))
    (hwf₂ : WellFounded (flip noDropNoPushDigraph.Adj))
    {p : BoardPos4} (hp : ValidTwoCoinPos p) :
    noPushSilverDollarDigraph.IsPPosition hwf₁ p ↔
      noDropNoPushDigraph.IsPPosition hwf₂ p := by
  induction p using hwf₁.induction with
  | h p ih =>
    rw [Digraph.isPPosition_iff, Digraph.isPPosition_iff]
    constructor
    · intro hall q hadj₂
      have hq : ValidTwoCoinPos q := validTwoCoinPos_of_noDropNoPushDigraph_adj hadj₂
      have hadj₁ : noPushSilverDollarDigraph.Adj p q := by
        rcases p with ⟨w, x, y, z⟩
        rcases q with ⟨w', x', y', z'⟩
        rw [noDropNoPushDigraph_adj_iff] at hadj₂
        rw [noPushSilverDollarDigraph_adj_iff]
        rcases hadj₂ with ⟨hpv, ⟨hw', hlt, rfl, rfl, rfl, hne⟩ | ⟨rfl, hx', hlt, rfl, rfl, hne⟩ |
          ⟨rfl, rfl, hy', hlt, rfl, hne⟩ | ⟨rfl, rfl, rfl, hz', hlt, hne⟩⟩
        · rw [validTwoCoinPos_iff] at hpv
          exact .inl ⟨onBoard_iff.mpr hpv.1, hlt, rfl, rfl, rfl, fun _ _ ↦ hne⟩
        · rw [validTwoCoinPos_iff] at hpv
          exact .inr (.inl ⟨onBoard_iff.mpr hpv.1, rfl, hlt, rfl, rfl, fun _ _ ↦ hne⟩)
        · rw [validTwoCoinPos_iff] at hpv
          exact .inr (.inr (.inl ⟨onBoard_iff.mpr hpv.2.1, rfl, rfl, hlt, rfl, fun _ _ ↦ hne⟩))
        · rw [validTwoCoinPos_iff] at hpv
          exact .inr (.inr (.inr ⟨onBoard_iff.mpr hpv.2.1, rfl, rfl, rfl, hlt, fun _ _ ↦ hne⟩))
      exact fun hP₂ ↦ hall q hadj₁ ((ih q hadj₁ hq).mpr hP₂)
    · intro hall q hadj₁
      rcases p with ⟨w, x, y, z⟩
      rcases q with ⟨w', x', y', z'⟩
      have hp' := hp
      rw [validTwoCoinPos_iff] at hp'
      rcases hp' with ⟨⟨hw, hx⟩, ⟨hy, hz⟩, -⟩
      have hadj₁' := hadj₁
      rw [noPushSilverDollarDigraph_adj_iff] at hadj₁'
      rcases hadj₁' with ⟨_, hlt, hx_eq, hy_eq, hz_eq, hne⟩ |
        ⟨_, hw_eq, hlt, hy_eq, hz_eq, hne⟩ |
        ⟨_, hw_eq, hx_eq, hlt, hz_eq, hne⟩ |
        ⟨_, hw_eq, hx_eq, hy_eq, hlt, hne⟩
      · rw [hx_eq, hy_eq, hz_eq] at hadj₁ ⊢
        by_cases hw'0 : w' = 0
        · rw [hw'0] at hadj₁ ⊢
          refine noPushSilverDollarDigraph_not_isPPosition_of_oneCoinPos hwf₁ ?_
          simp only [oneCoinPos_iff, Nat.lt_irrefl, false_and, not_false_eq_true, hy, hz,
            and_self, or_true]
        · have hw'pos : 0 < w' := Nat.pos_of_ne_zero hw'0
          have hadj₂ : noDropNoPushDigraph.Adj (w, x, y, z) (w', x, y, z) :=
            noDropNoPushDigraph_adj_iff.mpr
              ⟨hp, .inl ⟨hw'pos, hlt, rfl, rfl, rfl,
                hne hw'pos (onBoard_iff.mpr ⟨hy, hz⟩)⟩⟩
          have hq : ValidTwoCoinPos (w', x, y, z) :=
            validTwoCoinPos_of_noDropNoPushDigraph_adj hadj₂
          exact fun hP₁ ↦ hall (w', x, y, z) hadj₂ ((ih (w', x, y, z) hadj₁ hq).mp hP₁)
      · rw [hw_eq, hy_eq, hz_eq] at hadj₁ ⊢
        by_cases hx'0 : x' = 0
        · rw [hx'0] at hadj₁ ⊢
          refine noPushSilverDollarDigraph_not_isPPosition_of_oneCoinPos hwf₁ ?_
          simp only [oneCoinPos_iff, Nat.lt_irrefl, and_false, not_false_eq_true, hy, hz,
            and_self, or_true]
        · have hx'pos : 0 < x' := Nat.pos_of_ne_zero hx'0
          have hadj₂ : noDropNoPushDigraph.Adj (w, x, y, z) (w, x', y, z) :=
            noDropNoPushDigraph_adj_iff.mpr
              ⟨hp, .inr (.inl ⟨rfl, hx'pos, hlt, rfl, rfl,
                hne hx'pos (onBoard_iff.mpr ⟨hy, hz⟩)⟩)⟩
          have hq : ValidTwoCoinPos (w, x', y, z) :=
            validTwoCoinPos_of_noDropNoPushDigraph_adj hadj₂
          exact fun hP₁ ↦ hall (w, x', y, z) hadj₂ ((ih (w, x', y, z) hadj₁ hq).mp hP₁)
      · rw [hw_eq, hx_eq, hz_eq] at hadj₁ ⊢
        by_cases hy'0 : y' = 0
        · rw [hy'0] at hadj₁ ⊢
          refine noPushSilverDollarDigraph_not_isPPosition_of_oneCoinPos hwf₁ ?_
          simp only [oneCoinPos_iff, hw, hx, and_self, Nat.lt_irrefl, false_and,
            not_false_eq_true, true_or]
        · have hy'pos : 0 < y' := Nat.pos_of_ne_zero hy'0
          have hadj₂ : noDropNoPushDigraph.Adj (w, x, y, z) (w, x, y', z) :=
            noDropNoPushDigraph_adj_iff.mpr
              ⟨hp, .inr (.inr (.inl ⟨rfl, rfl, hy'pos, hlt, rfl,
                hne hy'pos (onBoard_iff.mpr ⟨hw, hx⟩)⟩))⟩
          have hq : ValidTwoCoinPos (w, x, y', z) :=
            validTwoCoinPos_of_noDropNoPushDigraph_adj hadj₂
          exact fun hP₁ ↦ hall (w, x, y', z) hadj₂ ((ih (w, x, y', z) hadj₁ hq).mp hP₁)
      · rw [hw_eq, hx_eq, hy_eq] at hadj₁ ⊢
        by_cases hz'0 : z' = 0
        · rw [hz'0] at hadj₁ ⊢
          refine noPushSilverDollarDigraph_not_isPPosition_of_oneCoinPos hwf₁ ?_
          simp only [oneCoinPos_iff, hw, hx, and_self, Nat.lt_irrefl, and_false,
            not_false_eq_true, true_or]
        · have hz'pos : 0 < z' := Nat.pos_of_ne_zero hz'0
          have hadj₂ : noDropNoPushDigraph.Adj (w, x, y, z) (w, x, y, z') :=
            noDropNoPushDigraph_adj_iff.mpr
              ⟨hp, .inr (.inr (.inr ⟨rfl, rfl, rfl, hz'pos, hlt,
                hne hz'pos (onBoard_iff.mpr ⟨hw, hx⟩)⟩))⟩
          have hq : ValidTwoCoinPos (w, x, y, z') :=
            validTwoCoinPos_of_noDropNoPushDigraph_adj hadj₂
          exact fun hP₁ ↦ hall (w, x, y, z') hadj₂ ((ih (w, x, y, z') hadj₁ hq).mp hP₁)

/-- Coordinate-shift isomorphism between `noDropNoPushDigraph` on valid
two-coin states `{1, 2, ...}^2` and `cornerTwoRooksDigraph` on valid two-rook states `ℕ × ℕ`. -/
def noDropNoPushIsoCornerTwoRooks :
    Digraph.Iso
      (noDropNoPushDigraph.induce {p | ValidTwoCoinPos p})
      (cornerTwoRooksDigraph.induce {p | ValidTwoRookPos p}) where
  toFun p := ⟨shiftToRook p.1, validTwoRookPos_shiftToRook p.2⟩
  invFun q := ⟨shiftFromRook q.1, validTwoCoinPos_shiftFromRook q.2⟩
  left_inv := by
    rintro ⟨⟨w, x, y, z⟩, hp⟩
    dsimp only
    apply Subtype.ext
    simp only [Set.mem_ofPred_eq, validTwoCoinPos_iff] at hp
    exact shiftFromRook_shiftToRook hp.1.1 hp.1.2 hp.2.1.1 hp.2.1.2
  right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (shiftToRook_shiftFromRook q)
  map_rel_iff' := by
    rintro ⟨⟨w, x, y, z⟩, hp⟩ ⟨⟨w', x', y', z'⟩, hq⟩
    dsimp only [Set.mem_ofPred_eq] at hp hq ⊢
    simp only [Digraph.induce_adj, Equiv.coe_fn_mk, shiftToRook_apply,
      cornerTwoRooksDigraph_adj_iff, noDropNoPushDigraph_adj_iff]
    simp only [validTwoCoinPos_iff] at hp hq
    rcases hp with ⟨⟨hw, hx⟩, ⟨hy, hz⟩, hpne⟩
    rcases hq with ⟨⟨hw', hx'⟩, ⟨hy', hz'⟩, -⟩
    constructor
    · rintro ⟨-, h1 | h2 | h3 | h4⟩
      · refine ⟨validTwoCoinPos_iff.mpr ⟨⟨hw, hx⟩, ⟨hy, hz⟩, hpne⟩,
          .inl ⟨hw', by omega, by omega, by omega, by omega, ?_⟩⟩
        intro heq
        apply h1.2.2.2.2
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (by omega)
      · refine ⟨validTwoCoinPos_iff.mpr ⟨⟨hw, hx⟩, ⟨hy, hz⟩, hpne⟩,
          .inr (.inl ⟨by omega, hx', by omega, by omega, by omega, ?_⟩)⟩
        intro heq
        apply h2.2.2.2.2
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (by omega)
      · refine ⟨validTwoCoinPos_iff.mpr ⟨⟨hw, hx⟩, ⟨hy, hz⟩, hpne⟩,
          .inr (.inr (.inl ⟨by omega, by omega, hy', by omega, by omega, ?_⟩))⟩
        intro heq
        apply h3.2.2.2.2
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (by omega)
      · refine ⟨validTwoCoinPos_iff.mpr ⟨⟨hw, hx⟩, ⟨hy, hz⟩, hpne⟩,
          .inr (.inr (.inr ⟨by omega, by omega, by omega, hz', by omega, ?_⟩))⟩
        intro heq
        apply h4.2.2.2.2
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (by omega)
    · rintro ⟨-, ⟨_, hwlt, hx', hy', hz', hne⟩ | ⟨hw', _, hxlt, hy', hz', hne⟩ |
        ⟨hw', hx', _, hylt, hz', hne⟩ | ⟨hw', hx', hy', _, hzlt, hne⟩⟩
      · refine ⟨?_, .inl ⟨by omega, by omega, by omega, by omega, ?_⟩⟩
        · intro heq; simp only [Prod.mk.injEq] at heq
          exact hpne (Prod.ext (by omega) (by omega))
        · intro heq; simp only [Prod.mk.injEq] at heq
          exact hne (Prod.ext (by omega) (by omega))
      · refine ⟨?_, .inr (.inl ⟨by omega, by omega, by omega, by omega, ?_⟩)⟩
        · intro heq; simp only [Prod.mk.injEq] at heq
          exact hpne (Prod.ext (by omega) (by omega))
        · intro heq; simp only [Prod.mk.injEq] at heq
          exact hne (Prod.ext (by omega) (by omega))
      · refine ⟨?_, .inr (.inr (.inl ⟨by omega, by omega, by omega, by omega, ?_⟩))⟩
        · intro heq; simp only [Prod.mk.injEq] at heq
          exact hpne (Prod.ext (by omega) (by omega))
        · intro heq; simp only [Prod.mk.injEq] at heq
          exact hne (Prod.ext (by omega) (by omega))
      · refine ⟨?_, .inr (.inr (.inr ⟨by omega, by omega, by omega, by omega, ?_⟩))⟩
        · intro heq; simp only [Prod.mk.injEq] at heq
          exact hpne (Prod.ext (by omega) (by omega))
        · intro heq; simp only [Prod.mk.injEq] at heq
          exact hne (Prod.ext (by omega) (by omega))

/-- Evaluation of `noDropNoPushIsoCornerTwoRooks` on a subtype element. -/
@[simp, grind =]
theorem noDropNoPushIsoCornerTwoRooks_apply (p : {q : BoardPos4 // ValidTwoCoinPos q}) :
    noDropNoPushIsoCornerTwoRooks p = ⟨shiftToRook p.1, validTwoRookPos_shiftToRook p.2⟩ := by
  unfold noDropNoPushIsoCornerTwoRooks
  rfl

/-- Bridge between $\mathcal{P}$-positions in `noDropNoPushDigraph` and its induced subgraph on
`ValidTwoCoinPos`. -/
private lemma noDropNoPush_isPPosition_induce_iff
    (hwf : WellFounded (flip noDropNoPushDigraph.Adj))
    (hwfInd : WellFounded (flip (noDropNoPushDigraph.induce {p | ValidTwoCoinPos p}).Adj))
    {p : BoardPos4} (hp : ValidTwoCoinPos p) :
    noDropNoPushDigraph.IsPPosition hwf p ↔
      (noDropNoPushDigraph.induce {q | ValidTwoCoinPos q}).IsPPosition hwfInd ⟨p, hp⟩ := by
  induction p using hwf.induction with
  | h p ih =>
    rw [Digraph.isPPosition_iff, Digraph.isPPosition_iff]
    constructor
    · intro hall ⟨q, hq⟩ hadj
      simp only [Digraph.induce_adj] at hadj
      exact fun hP ↦ hall q hadj ((ih q hadj hq).mpr hP)
    · intro hall q hadj
      have hq : ValidTwoCoinPos q := validTwoCoinPos_of_noDropNoPushDigraph_adj hadj
      exact fun hP ↦ hall ⟨q, hq⟩ (Digraph.induce_adj.mpr hadj) ((ih q hadj hq).mp hP)

/-- Bridge between $\mathcal{P}$-positions in `cornerTwoRooksDigraph` and its induced subgraph on
`ValidTwoRookPos`. -/
private lemma cornerTwoRooks_isPPosition_induce_iff
    (hwf : WellFounded (flip cornerTwoRooksDigraph.Adj))
    (hwfInd : WellFounded (flip (cornerTwoRooksDigraph.induce {p | ValidTwoRookPos p}).Adj))
    {p : BoardPos4} (hp : ValidTwoRookPos p) :
    cornerTwoRooksDigraph.IsPPosition hwf p ↔
      (cornerTwoRooksDigraph.induce {q | ValidTwoRookPos q}).IsPPosition hwfInd ⟨p, hp⟩ := by
  induction p using hwf.induction with
  | h p ih =>
    rw [Digraph.isPPosition_iff, Digraph.isPPosition_iff]
    constructor
    · intro hall ⟨q, hq⟩ hadj
      simp only [Digraph.induce_adj] at hadj
      exact fun hP ↦ hall q hadj ((ih q hadj hq).mpr hP)
    · intro hall q hadj
      have hq : ValidTwoRookPos q := validTwoRookPos_of_cornerTwoRooksDigraph_adj hadj
      exact fun hP ↦ hall ⟨q, hq⟩ (Digraph.induce_adj.mpr hadj) ((ih q hadj hq).mp hP)

/-- **Lemma 1**: On valid two-coin configurations `ValidTwoCoinPos p`,
`p` is a $\mathcal{P}$-position in `noPushSilverDollarDigraph` if and only if its shifted
0-indexed configuration `shiftToRook p` is a $\mathcal{P}$-position in *Corner the Two Rooks*
(`cornerTwoRooksDigraph`). -/
theorem lemma_samemath_isPPosition_iff
    (hwf₁ : WellFounded (flip noPushSilverDollarDigraph.Adj))
    (hwf₃ : WellFounded (flip cornerTwoRooksDigraph.Adj))
    {p : BoardPos4} (hp : ValidTwoCoinPos p) :
    noPushSilverDollarDigraph.IsPPosition hwf₁ p ↔
      cornerTwoRooksDigraph.IsPPosition hwf₃ (shiftToRook p) := by
  have hwf₂ := noDropNoPushDigraph_wellFounded_flip
  have hwf₂Ind : WellFounded (flip (noDropNoPushDigraph.induce {q | ValidTwoCoinPos q}).Adj) :=
    Subrelation.wf (fun h ↦ Digraph.induce_adj.mp h) (InvImage.wf Subtype.val hwf₂)
  have hwf₃Ind : WellFounded (flip (cornerTwoRooksDigraph.induce {q | ValidTwoRookPos q}).Adj) :=
    Subrelation.wf (fun h ↦ Digraph.induce_adj.mp h) (InvImage.wf Subtype.val hwf₃)
  rw [noPushSilverDollar_isPPosition_iff_noDrop hwf₁ hwf₂ hp,
    noDropNoPush_isPPosition_induce_iff hwf₂ hwf₂Ind hp,
    ← Digraph.Iso.isPPosition_iff noDropNoPushIsoCornerTwoRooks hwf₂Ind hwf₃Ind ⟨p, hp⟩,
    noDropNoPushIsoCornerTwoRooks_apply,
    ← cornerTwoRooks_isPPosition_induce_iff hwf₃ hwf₃Ind (validTwoRookPos_shiftToRook hp)]

/-! ### 3. Characteristic Sets and Theorem 3 -/

/-- Set `P_0` of 1-indexed four-tuples `(w, x, y, z)` satisfying
`(w - 1) ⊕ (x - 1) ⊕ (y - 1) ⊕ (z - 1) = 0` (`\label{withoutpush}` (a)). -/
def noPushP0Set : Set BoardPos4 :=
  {p | (p.1 - 1) ^^^ (p.2.1 - 1) ^^^ (p.2.2.1 - 1) ^^^ (p.2.2.2 - 1) = 0}

/-- Definitional unfolding of `noPushP0Set`. -/
lemma noPushP0Set_def :
    noPushP0Set = {p | (p.1 - 1) ^^^ (p.2.1 - 1) ^^^ (p.2.2.1 - 1) ^^^ (p.2.2.2 - 1) = 0} := by
  unfold noPushP0Set
  rfl

/-- Membership characterization for `noPushP0Set`. -/
@[simp, grind =]
theorem mem_noPushP0Set_iff {w x y z : ℕ} :
    (w, x, y, z) ∈ noPushP0Set ↔ (w - 1) ^^^ (x - 1) ^^^ (y - 1) ^^^ (z - 1) = 0 := by
  rw [noPushP0Set_def]
  rfl

/-- Set `P_1` of adjacent same-row or same-column pairs on the 1-indexed board
(`\label{withoutpush}` (b), where `ℕ` denotes positive integers `≥ 1`). -/
def noPushP1Set : Set BoardPos4 :=
  {p |
    (∃ w n : ℕ, 0 < w ∧ 0 < n ∧ p = (w, 2 * n - 1, w, 2 * n)) ∨
    (∃ w n : ℕ, 0 < w ∧ 0 < n ∧ p = (w, 2 * n, w, 2 * n - 1)) ∨
    (∃ x n : ℕ, 0 < x ∧ 0 < n ∧ p = (2 * n - 1, x, 2 * n, x)) ∨
    (∃ x n : ℕ, 0 < x ∧ 0 < n ∧ p = (2 * n, x, 2 * n - 1, x))}

/-- Definitional unfolding of `noPushP1Set`. -/
lemma noPushP1Set_def :
    noPushP1Set =
      {p |
        (∃ w n : ℕ, 0 < w ∧ 0 < n ∧ p = (w, 2 * n - 1, w, 2 * n)) ∨
        (∃ w n : ℕ, 0 < w ∧ 0 < n ∧ p = (w, 2 * n, w, 2 * n - 1)) ∨
        (∃ x n : ℕ, 0 < x ∧ 0 < n ∧ p = (2 * n - 1, x, 2 * n, x)) ∨
        (∃ x n : ℕ, 0 < x ∧ 0 < n ∧ p = (2 * n, x, 2 * n - 1, x))} := by
  unfold noPushP1Set
  rfl

/-- Membership characterization for `noPushP1Set`. -/
@[simp, grind =]
theorem mem_noPushP1Set_iff {w x y z : ℕ} :
    (w, x, y, z) ∈ noPushP1Set ↔
      (∃ n : ℕ, 0 < w ∧ 0 < n ∧ x = 2 * n - 1 ∧ y = w ∧ z = 2 * n) ∨
      (∃ n : ℕ, 0 < w ∧ 0 < n ∧ x = 2 * n ∧ y = w ∧ z = 2 * n - 1) ∨
      (∃ n : ℕ, 0 < x ∧ 0 < n ∧ w = 2 * n - 1 ∧ y = 2 * n ∧ z = x) ∨
      (∃ n : ℕ, 0 < x ∧ 0 < n ∧ w = 2 * n ∧ y = 2 * n - 1 ∧ z = x) := by
  rw [noPushP1Set_def]
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro (⟨w₀, n, hw, hn, rfl, hx, hy, hz⟩ | ⟨w₀, n, hw, hn, rfl, hx, hy, hz⟩ |
      ⟨x₀, n, hx, hn, hw, rfl, hy, hz⟩ | ⟨x₀, n, hx, hn, hw, rfl, hy, hz⟩)
    · exact .inl ⟨n, hw, hn, hx, hy, hz⟩
    · exact .inr (.inl ⟨n, hw, hn, hx, hy, hz⟩)
    · exact .inr (.inr (.inl ⟨n, hx, hn, hw, hy, hz⟩))
    · exact .inr (.inr (.inr ⟨n, hx, hn, hw, hy, hz⟩))
  · rintro (⟨n, hw, hn, hx, hy, hz⟩ | ⟨n, hw, hn, hx, hy, hz⟩ |
      ⟨n, hx, hn, hw, hy, hz⟩ | ⟨n, hx, hn, hw, hy, hz⟩)
    · exact .inl ⟨w, n, hw, hn, rfl, hx, hy, hz⟩
    · exact .inr (.inl ⟨w, n, hw, hn, rfl, hx, hy, hz⟩)
    · exact .inr (.inr (.inl ⟨x, n, hx, hn, hw, rfl, hy, hz⟩))
    · exact .inr (.inr (.inr ⟨x, n, hx, hn, hw, rfl, hy, hz⟩))

/-- Set `N_0` of diagonal adjacent pairs on the 1-indexed board (`\label{withoutpush}` (c), where
`ℕ` denotes positive integers `≥ 1`). -/
def noPushN0Set : Set BoardPos4 :=
  {p |
    (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ p = (2 * m, 2 * n, 2 * m - 1, 2 * n - 1)) ∨
    (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ p = (2 * m, 2 * n - 1, 2 * m - 1, 2 * n)) ∨
    (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ p = (2 * m - 1, 2 * n - 1, 2 * m, 2 * n)) ∨
    (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ p = (2 * m - 1, 2 * n, 2 * m, 2 * n - 1))}

/-- Definitional unfolding of `noPushN0Set`. -/
lemma noPushN0Set_def :
    noPushN0Set =
      {p |
        (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ p = (2 * m, 2 * n, 2 * m - 1, 2 * n - 1)) ∨
        (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ p = (2 * m, 2 * n - 1, 2 * m - 1, 2 * n)) ∨
        (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ p = (2 * m - 1, 2 * n - 1, 2 * m, 2 * n)) ∨
        (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ p = (2 * m - 1, 2 * n, 2 * m, 2 * n - 1))} := by
  unfold noPushN0Set
  rfl

/-- Membership characterization for `noPushN0Set`. -/
@[simp, grind =]
theorem mem_noPushN0Set_iff {w x y z : ℕ} :
    (w, x, y, z) ∈ noPushN0Set ↔
      (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ w = 2 * m ∧ x = 2 * n ∧ y = 2 * m - 1 ∧ z = 2 * n - 1) ∨
      (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ w = 2 * m ∧ x = 2 * n - 1 ∧ y = 2 * m - 1 ∧ z = 2 * n) ∨
      (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ w = 2 * m - 1 ∧ x = 2 * n - 1 ∧ y = 2 * m ∧ z = 2 * n) ∨
      (∃ m n : ℕ, 0 < m ∧ 0 < n ∧ w = 2 * m - 1 ∧ x = 2 * n ∧ y = 2 * m ∧ z = 2 * n - 1) := by
  rw [noPushN0Set_def]
  simp only [Set.mem_ofPred_eq, Prod.mk.injEq]

/-- The characteristic $\mathcal{P}$-position set `P_0 ∪ P_1 - N_0`. -/
def noPushPSet : Set BoardPos4 :=
  (noPushP0Set ∪ noPushP1Set) \ noPushN0Set

/-- Definitional unfolding of `noPushPSet`. -/
lemma noPushPSet_def : noPushPSet = (noPushP0Set ∪ noPushP1Set) \ noPushN0Set := by
  unfold noPushPSet
  rfl

/-- Membership characterization for `noPushPSet`. -/
@[simp, grind =]
theorem mem_noPushPSet_iff {p : BoardPos4} :
    p ∈ noPushPSet ↔ (p ∈ noPushP0Set ∨ p ∈ noPushP1Set) ∧ p ∉ noPushN0Set := by
  rw [noPushPSet_def]
  rfl

/-- `shiftToRook` matches `noPushP1Set` with `rookP1Set` on `ValidTwoCoinPos`. -/
theorem shiftToRook_mem_rookP1Set_iff {p : BoardPos4} (hp : ValidTwoCoinPos p) :
    shiftToRook p ∈ rookP1Set ↔ p ∈ noPushP1Set := by
  rcases p with ⟨w, x, y, z⟩
  simp only [validTwoCoinPos_iff] at hp
  rcases hp with ⟨⟨hw, hx⟩, ⟨hy, hz⟩, -⟩
  simp only [shiftToRook_apply, mem_rookP1Set_iff, mem_noPushP1Set_iff]
  constructor
  · rintro (⟨n, hw1, hy1, hxz⟩ | ⟨n, hw1, hy1, hxz⟩ | ⟨n, hwy, hx1, hz1⟩ | ⟨n, hwy, hx1, hz1⟩)
    · exact .inr (.inr (.inl ⟨n + 1, hx, Nat.succ_pos n, by omega, by omega, by omega⟩))
    · exact .inr (.inr (.inr ⟨n + 1, hx, Nat.succ_pos n, by omega, by omega, by omega⟩))
    · exact .inr (.inl ⟨n + 1, hw, Nat.succ_pos n, by omega, by omega, by omega⟩)
    · exact .inl ⟨n + 1, hw, Nat.succ_pos n, by omega, by omega, by omega⟩
  · rintro (⟨n, _, hn, hx1, hy1, hz1⟩ | ⟨n, _, hn, hx1, hy1, hz1⟩ |
      ⟨n, _, hn, hw1, hy1, hz1⟩ | ⟨n, _, hn, hw1, hy1, hz1⟩)
    · exact .inr (.inr (.inr ⟨n - 1, by omega, by omega, by omega⟩))
    · exact .inr (.inr (.inl ⟨n - 1, by omega, by omega, by omega⟩))
    · exact .inl ⟨n - 1, by omega, by omega, by omega⟩
    · exact .inr (.inl ⟨n - 1, by omega, by omega, by omega⟩)

/-- `shiftToRook` matches `noPushN0Set` with `rookN0Set` on `ValidTwoCoinPos`. -/
theorem shiftToRook_mem_rookN0Set_iff {p : BoardPos4} (hp : ValidTwoCoinPos p) :
    shiftToRook p ∈ rookN0Set ↔ p ∈ noPushN0Set := by
  rcases p with ⟨w, x, y, z⟩
  simp only [validTwoCoinPos_iff] at hp
  rcases hp with ⟨⟨hw, hx⟩, ⟨hy, hz⟩, -⟩
  simp only [shiftToRook_apply, mem_rookN0Set_iff, mem_noPushN0Set_iff]
  constructor
  · rintro (⟨n, m, hw1, hx1, hy1, hz1⟩ | ⟨n, m, hw1, hx1, hy1, hz1⟩ |
      ⟨n, m, hw1, hx1, hy1, hz1⟩ | ⟨n, m, hw1, hx1, hy1, hz1⟩)
    · exact .inr (.inr (.inl ⟨n + 1, m + 1, Nat.succ_pos n, Nat.succ_pos m,
        by omega, by omega, by omega, by omega⟩))
    · exact .inl ⟨n + 1, m + 1, Nat.succ_pos n, Nat.succ_pos m,
        by omega, by omega, by omega, by omega⟩
    · exact .inr (.inl ⟨n + 1, m + 1, Nat.succ_pos n, Nat.succ_pos m,
        by omega, by omega, by omega, by omega⟩)
    · exact .inr (.inr (.inr ⟨n + 1, m + 1, Nat.succ_pos n, Nat.succ_pos m,
        by omega, by omega, by omega, by omega⟩))
  · rintro (⟨m, n, hm, hn, hw1, hx1, hy1, hz1⟩ | ⟨m, n, hm, hn, hw1, hx1, hy1, hz1⟩ |
      ⟨m, n, hm, hn, hw1, hx1, hy1, hz1⟩ | ⟨m, n, hm, hn, hw1, hx1, hy1, hz1⟩)
    · exact .inr (.inl ⟨m - 1, n - 1, by omega, by omega, by omega, by omega⟩)
    · exact .inr (.inr (.inl ⟨m - 1, n - 1, by omega, by omega, by omega, by omega⟩))
    · exact .inl ⟨m - 1, n - 1, by omega, by omega, by omega, by omega⟩
    · exact .inr (.inr (.inr ⟨m - 1, n - 1, by omega, by omega, by omega, by omega⟩))

/-- `shiftToRook` matches `noPushPSet` with `rookPSet` on `ValidTwoCoinPos`. -/
theorem shiftToRook_mem_rookPSet_iff {p : BoardPos4} (hp : ValidTwoCoinPos p) :
    shiftToRook p ∈ rookPSet ↔ p ∈ noPushPSet := by
  have hp0 : shiftToRook p ∈ rookP0Set ↔ p ∈ noPushP0Set := by
    rcases p with ⟨w, x, y, z⟩
    simp only [shiftToRook_apply, mem_rookP0Set_iff, mem_noPushP0Set_iff]
  rw [mem_rookPSet_iff, mem_noPushPSet_iff, hp0, shiftToRook_mem_rookP1Set_iff hp,
    shiftToRook_mem_rookN0Set_iff hp]

/-- **Theorem 3**: On valid two-coin configurations `ValidTwoCoinPos p`,
`p` is a $\mathcal{P}$-position of the two-dimensional Silver Dollar game without a push
(`noPushSilverDollarDigraph`) if and only if `p ∈ noPushPSet` (`P_0 ∪ P_1 - N_0`). -/
theorem noPushSilverDollar_isPPosition_iff
    (hwf : WellFounded (flip noPushSilverDollarDigraph.Adj))
    {p : BoardPos4} (hp : ValidTwoCoinPos p) :
    noPushSilverDollarDigraph.IsPPosition hwf p ↔ p ∈ noPushPSet := by
  rw [lemma_samemath_isPPosition_iff hwf cornerTwoRooksDigraph_wellFounded_flip hp,
    cornerTwoRooks_isPPosition_iff cornerTwoRooksDigraph_wellFounded_flip
      (validTwoRookPos_shiftToRook hp),
    shiftToRook_mem_rookPSet_iff hp]

/-! ### 4. Non-Vacuity Witnesses -/

/-- Non-vacuity witness on `noPushSilverDollarDigraph`: `(1, 1, 2, 1)` is a valid
$\mathcal{P}$-position (corresponding to `(0, 0, 1, 0)` in *Corner the Two Rooks*), `(3, 1, 4, 1)`
is a non-terminal $\mathcal{P}$-position in `noPushP1Set`, and `(2, 2, 1, 1)` is an
$\mathcal{N}$-position in `noPushN0Set`. -/
theorem noPushSilverDollar_nonvacuity_witness :
    ValidTwoCoinPos (1, 1, 2, 1) ∧
      noPushSilverDollarDigraph.IsPPosition noPushSilverDollarDigraph_wellFounded_flip
        (1, 1, 2, 1) ∧
      ValidTwoCoinPos (3, 1, 4, 1) ∧
      (3, 1, 4, 1) ∈ noPushP1Set ∧
      noPushSilverDollarDigraph.IsPPosition noPushSilverDollarDigraph_wellFounded_flip
        (3, 1, 4, 1) ∧
      ValidTwoCoinPos (2, 2, 1, 1) ∧
      (2, 2, 1, 1) ∈ noPushN0Set ∧
      ¬ noPushSilverDollarDigraph.IsPPosition noPushSilverDollarDigraph_wellFounded_flip
        (2, 2, 1, 1) := by
  have hv1 : ValidTwoCoinPos (1, 1, 2, 1) := by simp
  have hp1_mem : (1, 1, 2, 1) ∈ noPushP1Set :=
    mem_noPushP1Set_iff.mpr (.inr (.inr (.inl ⟨1, by omega, by omega, rfl, rfl, rfl⟩)))
  have hn0_not1 : (1, 1, 2, 1) ∉ noPushN0Set := by
    rw [mem_noPushN0Set_iff]
    rintro (⟨m, n, _, _, h1, _⟩ | ⟨m, n, _, _, h1, _⟩ | ⟨m, n, _, _, _, _, h3, _⟩ |
      ⟨m, n, _, _, _, _, h3, _⟩) <;> omega
  have hv2 : ValidTwoCoinPos (3, 1, 4, 1) := by simp
  have hp2_mem : (3, 1, 4, 1) ∈ noPushP1Set :=
    mem_noPushP1Set_iff.mpr (.inr (.inr (.inl ⟨2, by omega, by omega, rfl, rfl, rfl⟩)))
  have hn0_not2 : (3, 1, 4, 1) ∉ noPushN0Set := by
    rw [mem_noPushN0Set_iff]
    rintro (⟨m, n, _, _, h1, _⟩ | ⟨m, n, _, _, h1, _⟩ | ⟨m, n, _, _, _, _, h3, _⟩ |
      ⟨m, n, _, _, _, _, h3, _⟩) <;> omega
  have hv3 : ValidTwoCoinPos (2, 2, 1, 1) := by simp
  have hn3_mem : (2, 2, 1, 1) ∈ noPushN0Set :=
    mem_noPushN0Set_iff.mpr (.inl ⟨1, 1, by omega, by omega, rfl, rfl, rfl, rfl⟩)
  refine ⟨hv1, (noPushSilverDollar_isPPosition_iff _ hv1).mpr ⟨.inr hp1_mem, hn0_not1⟩,
    hv2, hp2_mem, (noPushSilverDollar_isPPosition_iff _ hv2).mpr ⟨.inr hp2_mem, hn0_not2⟩,
    hv3, hn3_mem, ?_⟩
  rw [noPushSilverDollar_isPPosition_iff _ hv3, mem_noPushPSet_iff]
  exact fun h ↦ h.2 hn3_mem

end Papers.arxiv_2506_06307

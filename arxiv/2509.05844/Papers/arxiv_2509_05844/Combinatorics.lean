module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Marrow, "The $3\times 3$ Solution
   to the Game of Tak", arXiv:2509.05844 (v1), https://arxiv.org/abs/2509.05844. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finset.Interval
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Papers.arxiv_2509_05844.Defs

/-!
# Combinatorial Results for Tak: Tower Falls and Maximum Game Length

This module formalizes Section 2 of Joseph E. Marrow, *"The $3\times 3$ Solution to the Game of
Tak"* (`arXiv:2509.05844v1`):

1. **Stone supply table (Table 1 / Figure 2, lines 77–91 & 247)**:
   `flatStoneSupply`, `capstoneSupply`, and `availStones` ($f(n)$, the total number of available
   stones per player for board size $n$: $f(3)=10$, $f(4)=15$, $f(5)=22$, $f(6)=31$, $f(7)=42$,
   $f(8)=52$).
2. **Theorem 1 (`card_towerFall`, lines 233–240)**:
   There are $2^{\min(n, t)} - 1$ possible ways a tower of height $t$ on an $n \times n$ board can
   fall in a given direction. Proved via the canonical `Composition k` carrier from
   `Mathlib.Combinatorics.Enumerative.Composition` ($1 \le k \le \min(n, t)$) and the identity
   $$\sum_{k=1}^{\min(n, t)} 2^{k-1} = 2^{\min(n, t)} - 1,$$
   together with an explicit equivalence `towerFallEquivDropLists` to the concrete subtype of valid
   stone-drop sequences `DropList n t`.
3. **Section 2 worked $4 \times 4$ tall-tower example (lines 99–231)**:
   On a $4 \times 4$ board ($n = 4$), the 5-stone tall tower $[B, W, W, B, B]$ (top-to-bottom) has
   $2^{4-1} = 8$ ways to fall when moving all $4$ top stones (Options 1–8 depicted in Section 2),
   and $2^{\min(4, 5)} - 1 = 15$ total ways to fall across all $1 \le k \le 4$.
4. **Theorem 2 (`max_game_length_le`, lines 242–249)**:
   If at least one stone must be placed every $k$ moves, then the maximum length of a game on an
   $n \times n$ board is bounded by $2 f(n) k$. Also formalizes the author's sharpness remark
   (lines 248–249: since the game ends as soon as one player places their $f(n)$-th stone, at most
   $2 f(n) - 1$ placements can occur before the final placement, sharpening the bound).
-/

@[expose] public section

namespace Papers.arxiv_2509_05844

open scoped BigOperators

/-! ## Table 1: Stone Counts by Board Size -/

/-- Number of ordinary (flat/standing) stones per player for board size $n$
(Section 2, Table 1, lines 80–89). -/
def flatStoneSupply : ℕ → ℕ
  | 3 => 10
  | 4 => 15
  | 5 => 21
  | 6 => 30
  | 7 => 40
  | 8 => 50
  | _ => 0

/-- Number of capstones per player for board size $n$ (Section 2, Table 1, lines 80–89). -/
def capstoneSupply : ℕ → ℕ
  | 3 => 0
  | 4 => 0
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | _ => 0

/-- The total number of available stones $f(n)$ per player for board size $n$, equal to the sum of
ordinary stones and capstones (Section 2, proof of Theorem 2, line 247):
$f(3) = 10$, $f(4) = 15$, $f(5) = 22$, $f(6) = 31$, $f(7) = 42$, and $f(8) = 52$. -/
def availStones (n : ℕ) : ℕ :=
  flatStoneSupply n + capstoneSupply n

@[simp]
theorem availStones_three : availStones 3 = 10 := rfl

@[simp]
theorem availStones_four : availStones 4 = 15 := rfl

@[simp]
theorem availStones_five : availStones 5 = 22 := rfl

@[simp]
theorem availStones_six : availStones 6 = 31 := rfl

@[simp]
theorem availStones_seven : availStones 7 = 42 := rfl

@[simp]
theorem availStones_eight : availStones 8 = 52 := rfl

/-- Total number of stones available across both players combined is $2 f(n)$
(Section 2, line 248). -/
def totalGameStones (n : ℕ) : ℕ :=
  2 * availStones n

@[simp]
theorem totalGameStones_three : totalGameStones 3 = 20 := rfl

/-! ## Theorem 1: Number of Ways a Tower Can Fall -/

/-- A way for a tower of height $t$ on an $n \times n$ board (carry limit $n$) to fall consists of
choosing a number $k \in [1, \min(n, t)]$ of top stones to pick up and a composition
`c : Composition k` of $k$ into positive drop counts left behind on successive squares
(Section 2, lines 97 and 233–240). -/
abbrev TowerFall (n t : ℕ) : Type :=
  Σ k : Finset.Icc 1 (min n t), Composition k.1

/-- Predicate characterizing valid stone-drop sequences `drops : List ℕ` for a tower of height $t$
with carry limit $n$: the list is non-empty, every entry is positive, and the total number of
dropped stones is at most $\min(n, t)$. -/
def IsValidTowerDrop (n t : ℕ) (drops : List ℕ) : Prop :=
  drops ≠ [] ∧ (∀ d ∈ drops, 0 < d) ∧ drops.sum ≤ min n t

instance (n t : ℕ) (drops : List ℕ) : Decidable (IsValidTowerDrop n t drops) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The subtype of valid stone-drop lists for a tower of height $t$ on an $n \times n$ board. -/
abbrev TowerDropList (n t : ℕ) : Type :=
  { drops : List ℕ // IsValidTowerDrop n t drops }

/-- For a non-empty list of positive natural numbers, the sum of its elements is at least $1$. -/
theorem one_le_sum_of_ne_nil_of_pos {L : List ℕ} (hne : L ≠ []) (hpos : ∀ d ∈ L, 0 < d) :
    1 ≤ L.sum := by
  cases L with
  | nil => contradiction
  | cons x xs =>
    simp only [List.sum_cons]
    have hx : 0 < x := hpos x List.mem_cons_self
    omega

/-- Explicit equivalence between the composition-indexed carrier `TowerFall n t` and the concrete
stone-drop list carrier `TowerDropList n t`. -/
def towerFallEquivDropList (n t : ℕ) : TowerFall n t ≃ TowerDropList n t where
  toFun x :=
    ⟨x.2.blocks, by
      refine ⟨?_, ?_, ?_⟩
      · intro hnil
        have hk0 : x.1.1 = 0 := x.2.blocks_eq_nil.mp hnil
        have hk1 : 1 ≤ x.1.1 := (Finset.mem_Icc.mp x.1.2).1
        omega
      · intro d hd
        exact x.2.blocks_pos hd
      · rw [x.2.blocks_sum]
        exact (Finset.mem_Icc.mp x.1.2).2⟩
  invFun y :=
    ⟨⟨y.1.sum, Finset.mem_Icc.mpr ⟨one_le_sum_of_ne_nil_of_pos y.2.1 y.2.2.1, y.2.2.2⟩⟩,
      ⟨y.1, fun hd => y.2.2.1 _ hd, rfl⟩⟩
  left_inv x := by
    rcases x with ⟨⟨k, hk⟩, ⟨blocks, hpos, hsum⟩⟩
    dsimp only at hsum
    subst hsum
    rfl
  right_inv y := by
    ext
    rfl

instance (n t : ℕ) : Fintype (TowerDropList n t) :=
  Fintype.ofEquiv (TowerFall n t) (towerFallEquivDropList n t)

/-- Geometric series identity used in the proof of Theorem 1 (line 238):
$$\sum_{k=1}^{m} 2^{k-1} = 2^m - 1.$$ -/
theorem sum_two_pow_pred_Icc (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (2 : ℕ) ^ (k - 1) = 2 ^ m - 1 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    simp only [Nat.add_sub_cancel]
    have hpos : 1 ≤ (2 : ℕ) ^ m := Nat.one_le_pow m 2 (by decide)
    omega

/-- The sum of the numbers of integer compositions of $k$ for $1 \le k \le \min(n, t)$ equals
$2^{\min(n, t)} - 1$ (Section 2, proof of Theorem 1, lines 236–240). -/
theorem sum_card_composition_min (n t : ℕ) :
    ∑ k ∈ Finset.Icc 1 (min n t), Fintype.card (Composition k) = 2 ^ min n t - 1 := by
  calc
    ∑ k ∈ Finset.Icc 1 (min n t), Fintype.card (Composition k)
        = ∑ k ∈ Finset.Icc 1 (min n t), 2 ^ (k - 1) := by
          refine Finset.sum_congr rfl ?_
          intro k _
          exact composition_card k
    _ = 2 ^ min n t - 1 := sum_two_pow_pred_Icc (min n t)

/-- **Theorem 1** (Marrow `arXiv:2509.05844v1`, Section 2, p. 3, lines 233–240):
There are $2^{\min(n, t)} - 1$ possible ways a tower of height $t$ on an $n \times n$ board can
fall. -/
theorem card_towerFall (n t : ℕ) :
    Fintype.card (TowerFall n t) = 2 ^ min n t - 1 := by
  rw [Fintype.card_sigma]
  change ∑ k ∈ (Finset.Icc 1 (min n t)).attach, Fintype.card (Composition k.1) = 2 ^ min n t - 1
  rw [Finset.sum_attach (Finset.Icc 1 (min n t)) (fun k => Fintype.card (Composition k))]
  exact sum_card_composition_min n t

/-- **Theorem 1 (Drop-List Formulation)** (`arXiv:2509.05844v1`, Section 2, lines 233–240):
The number of valid non-empty positive stone-drop lists summing to at most $\min(n, t)$ is
$2^{\min(n, t)} - 1$. -/
theorem card_towerDropList (n t : ℕ) :
    Fintype.card (TowerDropList n t) = 2 ^ min n t - 1 := by
  rw [← Fintype.card_congr (towerFallEquivDropList n t)]
  exact card_towerFall n t

/-! ## Section 2 Worked Example: $4 \times 4$ Tall-Tower Diagram (Options 1–8) -/

/-- The 5-stone tall tower depicted in Section 2 (lines 99–115) on a $4 \times 4$ board, ordered
from top to bottom: a Black stone on top, two White stones in the middle, and two Black stones at
the bottom. -/
def section2TallTower : Stack :=
  [bfPiece, wfPiece, wfPiece, bfPiece, bfPiece]

/-- The 5-stone tower of Section 2 is a tall tower on a $4 \times 4$ board ($4 < 5$; line 231). -/
theorem section2TallTower_height_gt_four : 4 < section2TallTower.length := by
  decide

/-- The 8 stone-drop options depicted in Section 2 (lines 117–231) when $B$ moves the top $4$
stones of the 5-stone tower to the right on a $4 \times 4$ grid:
* Option 1: `[4]`
* Option 2: `[1, 3]`
* Option 3: `[1, 1, 2]`
* Option 4: `[1, 1, 1, 1]`
* Option 5: `[1, 2, 1]`
* Option 6: `[2, 2]`
* Option 7: `[3, 1]`
* Option 8: `[2, 1, 1]` -/
def section2EightOptions : List (List ℕ) :=
  [[4], [1, 3], [1, 1, 2], [1, 1, 1, 1], [1, 2, 1], [2, 2], [3, 1], [2, 1, 1]]

/-- Verification of the Section 2 diagram example (lines 99–231):
1. When moving all $4$ top stones of the 5-stone tower, there are $2^{4-1} = 8$ compositions of
   $4$, matching the 8 distinct options in `section2EightOptions`.
2. Every option in `section2EightOptions` is a valid tower drop for $n = 4, t = 5$ with sum $4$.
3. Across all choices of $1 \le k \le \min(4, 5) = 4$ stones carried, there are
   $2^{\min(4, 5)} - 1 = 15$ possible ways for the height-5 tower to fall. -/
theorem section2_tall_tower_example :
    Fintype.card (Composition 4) = 8 ∧
    section2EightOptions.length = 8 ∧
    section2EightOptions.Nodup ∧
    (∀ L ∈ section2EightOptions, IsValidTowerDrop 4 5 L ∧ L.sum = 4) ∧
    Fintype.card (TowerFall 4 5) = 15 := by
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · rw [composition_card 4]; rfl
  · rw [card_towerFall 4 5]; rfl

/-! ## Errata Counterexample & Sharp Board-Boundary Repair for Theorem 1 -/

/-- Stepping `k ≥ n` squares in any orthogonal direction on an $n \times n$ board always leaves the
board (`stepCoord q d k = none`). -/
theorem stepCoord_eq_none_of_ge {n : ℕ} (q : Coord n) (d : Direction) {k : ℕ} (hk : n ≤ k) :
    stepCoord q d k = none := by
  rw [stepCoord_def]
  cases d with
  | north =>
    have h : ¬ (q.2.1 + k < n) := by omega
    simp [h]
  | south =>
    have h : ¬ (k ≤ q.2.1) := by have := q.2.2; omega
    simp [h]
  | east =>
    have h : ¬ (q.1.1 + k < n) := by omega
    simp [h]
  | west =>
    have h : ¬ (k ≤ q.1.1) := by have := q.1.2; omega
    simp [h]

/-- Any legal `canSlideSteps` execution for a non-empty drop list `drops` starting at offset `step`
must satisfy `step + drops.length - 1 < n` (in particular, `drops.length < n` when `step = 1`). -/
theorem canSlideSteps_length_lt {n : ℕ} (b : Board n) (q : Coord n) (d : Direction) :
    ∀ (drops : List ℕ) (carried : Stack) (step : ℕ),
      drops ≠ [] →
      canSlideSteps b q d carried drops step = true →
      step + drops.length - 1 < n
  | [], _, _, hne, _ => absurd rfl hne
  | [c], carried, step, _, h => by
    rw [canSlideSteps_singleton] at h
    cases hs : stepCoord q d step with
    | none => rw [hs] at h; contradiction
    | some _ =>
      by_contra hge
      have hnone := stepCoord_eq_none_of_ge q d (show n ≤ step by simp at hge; omega)
      rw [hnone] at hs; contradiction
  | c₁ :: c₂ :: cs, carried, step, _, h => by
    rw [canSlideSteps_cons_cons] at h
    cases hs : stepCoord q d step with
    | none => rw [hs] at h; contradiction
    | some _ =>
      rw [hs] at h
      simp only [Bool.and_eq_true] at h
      have ih := canSlideSteps_length_lt b q d (c₂ :: cs)
        (carried.take (carried.length - c₁)) (step + 1) (List.cons_ne_nil _ _) h.2
      simp only [List.length_cons] at ih ⊢
      omega

/-- Every legal tower slide on an $n \times n$ board drops stones onto strictly fewer than $n$
squares (`drops.length < n`), because the starting square already occupies one of the $n$ squares
in its row or column. -/
theorem isLegalMove_slide_length_lt {n : ℕ} {b : Board n} {p : Player}
    {q : Coord n} {d : Direction} {drops : List ℕ}
    (h : isLegalMove b p (.slide q d drops) = true) :
    drops.length < n := by
  rw [isLegalMove_slide] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  have hlt := canSlideSteps_length_lt b q d drops ((b q).take drops.sum) 1 h.1.1.2 h.2
  omega

/-- **Counterexample to Section 2 Option 4 (`3x3_Solved_Tak.tex:99-172`, `arXiv:2509.05844v1`)**:
On a $4 \times 4$ board, Option 4 (`drops = [1, 1, 1, 1]`) requires $4$ target squares beyond the
starting square ($5$ squares in a row) and is therefore illegal from *every* square `q : Coord 4`,
in *every* direction `d : Direction`, on *every* board `b : Board 4`. -/
theorem option4_illegal_on_4x4 (b : Board 4) (p : Player) (q : Coord 4) (d : Direction) :
    isLegalMove b p (.slide q d [1, 1, 1, 1]) = false := by
  cases h : isLegalMove b p (.slide q d [1, 1, 1, 1]) with
  | false => rfl
  | true =>
    have hlt := isLegalMove_slide_length_lt h
    simp at hlt

/-- **Counterexample to Theorem 1 on an $n \times n$ Grid (`3x3_Solved_Tak.tex:233-240`)**:
For any board size $n \ge 1$, the all-ones drop list `List.replicate n 1` (which is a valid
element of `TowerDropList n t` whenever $t \ge n$) is illegal from every square and direction on an
$n \times n$ board. -/
theorem replicate_one_illegal_on_board {n : ℕ} (b : Board n) (p : Player)
    (q : Coord n) (d : Direction) :
    isLegalMove b p (.slide q d (List.replicate n 1)) = false := by
  cases h : isLegalMove b p (.slide q d (List.replicate n 1)) with
  | false => rfl
  | true =>
    have hlt := isLegalMove_slide_length_lt h
    simp at hlt

/-- Valid stone-drop lists that also fit within an $n \times n$ board (`drops.length < n`),
corresponding to all legal single-direction slides from an edge square on an unobstructed
$n \times n$ board. -/
abbrev BoardTowerDropList (n t : ℕ) : Type :=
  { drops : List ℕ // IsValidTowerDrop n t drops ∧ drops.length < n }

private theorem length_le_sum_of_pos : ∀ {L : List ℕ}, (∀ d ∈ L, 0 < d) → L.length ≤ L.sum
  | [], _ => Nat.le_refl 0
  | x :: xs, hpos => by
    simp only [List.length_cons, List.sum_cons]
    have hx : 0 < x := hpos x List.mem_cons_self
    have ih := length_le_sum_of_pos (fun d hd => hpos d (List.mem_cons_of_mem x hd))
    omega

private theorem eq_replicate_one_of_sum_le_length :
    ∀ {L : List ℕ}, (∀ d ∈ L, 0 < d) → L.sum ≤ L.length → L = List.replicate L.length 1
  | [], _, _ => rfl
  | x :: xs, hpos, hsum => by
    simp only [List.length_cons, List.sum_cons] at hsum ⊢
    have hx : 0 < x := hpos x List.mem_cons_self
    have hpos_xs : ∀ d ∈ xs, 0 < d := fun d hd => hpos d (List.mem_cons_of_mem x hd)
    have hlen_xs : xs.length ≤ xs.sum := length_le_sum_of_pos hpos_xs
    have hx1 : x = 1 := by omega
    have hsum_xs : xs.sum ≤ xs.length := by omega
    rw [hx1, List.replicate_succ]
    exact congrArg (List.cons 1) (eq_replicate_one_of_sum_le_length hpos_xs hsum_xs)

/-- When $t < n$, every valid tower drop list has length $\le t < n$, so all $2^t - 1$ patterns
fit on the $n \times n$ board. -/
def boardTowerDropList_equiv_of_lt {n t : ℕ} (hlt : t < n) :
    BoardTowerDropList n t ≃ TowerDropList n t where
  toFun x := ⟨x.1, x.2.1⟩
  invFun y :=
    ⟨y.1, y.2, by
      have h1 : y.1.length ≤ y.1.sum := length_le_sum_of_pos y.2.2.1
      have h2 : y.1.sum ≤ min n t := y.2.2.2
      omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n t : ℕ) : Fintype (BoardTowerDropList n t) :=
  Fintype.ofEquiv
    { y : TowerDropList n t // y.1.length < n }
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Sharp Board-Boundary Repair of Theorem 1 (`3x3_Solved_Tak.tex:233-240`)**:
From an edge square on an unobstructed $n \times n$ board ($n \ge 1$) with $n - 1$ squares ahead,
a tower of height $t$ has:
* $2^t - 1$ legal fall patterns when $t < n$, and
* $2^n - 2$ legal fall patterns when $t \ge n$ (one fewer than the paper's $2^{\min(n, t)} - 1$,
  because the unique all-ones composition `List.replicate n 1` requires $n + 1$ squares). -/
theorem card_boardTowerDropList_edge {n t : ℕ} (hn : 1 ≤ n) :
    Fintype.card (BoardTowerDropList n t) =
      if t < n then 2 ^ t - 1 else 2 ^ n - 2 := by
  split_ifs with hlt
  · rw [Fintype.card_congr (boardTowerDropList_equiv_of_lt hlt), card_towerDropList,
      Nat.min_eq_right (Nat.le_of_lt hlt)]
  · have hlt : n ≤ t := Nat.le_of_not_lt hlt
    let allOnes : TowerDropList n t :=
      ⟨List.replicate n 1, by
        refine ⟨?_, ?_, ?_⟩
        · intro hnil
          have := congrArg List.length hnil
          simp only [List.length_replicate, List.length_nil] at this
          omega
        · intro d hd
          rw [List.mem_replicate] at hd
          omega
        · simp [Nat.min_eq_left hlt]⟩
    let e : BoardTowerDropList n t ≃ { y : TowerDropList n t // y ≠ allOnes } :=
      { toFun := fun x =>
          ⟨⟨x.1, x.2.1⟩, by
            intro heq
            have hlen := congrArg (fun z : TowerDropList n t => z.1.length) heq
            simp only [allOnes, List.length_replicate] at hlen
            exact Nat.ne_of_lt x.2.2 hlen⟩
        invFun := fun y =>
          ⟨y.1.1, y.1.2, by
            have hlen_le : y.1.1.length ≤ y.1.1.sum := length_le_sum_of_pos y.1.2.2.1
            have hsum_le : y.1.1.sum ≤ n := by
              have := y.1.2.2.2
              rwa [Nat.min_eq_left hlt] at this
            by_contra hge
            have heq_len : y.1.1.length = n := by omega
            have hrep : y.1.1 = List.replicate n 1 := by
              have h := eq_replicate_one_of_sum_le_length y.1.2.2.1 (by omega)
              rwa [heq_len] at h
            apply y.2
            exact Subtype.ext hrep⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      card_towerDropList, Nat.min_eq_left hlt]
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    omega

/-- Explicit sharp board-boundary counts for the Section 2 $4 \times 4$ tall-tower example
($14$ legal single-direction fall patterns from an edge, vs. $15$ unconstrained compositions) and
the $3 \times 3$ height-3 tower ($6$ legal patterns, matching the exclusion of `.d111`). -/
theorem sharp_board_tower_counts :
    Fintype.card (BoardTowerDropList 4 5) = 14 ∧
    Fintype.card (BoardTowerDropList 3 3) = 6 := by
  constructor
  · rw [card_boardTowerDropList_edge (by decide)]; decide
  · rw [card_boardTowerDropList_edge (by decide)]; decide

/-- Non-vacuity / realizability of the sharp $4 \times 4$ tall-tower count: on a $4 \times 4$ board
with `section2TallTower` at column $a$ (row $1$) and empty squares elsewhere, the $7$ options
Options 1–3 and 5–8 are all legal East slides, whereas Option 4 (`[1, 1, 1, 1]`) is illegal. -/
theorem section2_tall_tower_board_witness :
    let b : Board 4 := Function.update (emptyBoard 4) (⟨0, by decide⟩, ⟨0, by decide⟩)
      section2TallTower
    let legalFourDrops : List (List ℕ) :=
      [[4], [1, 3], [1, 1, 2], [1, 2, 1], [2, 2], [3, 1], [2, 1, 1]]
    legalFourDrops.length = 7 ∧
    (∀ drops ∈ legalFourDrops,
      isLegalMove b .black (.slide (⟨0, by decide⟩, ⟨0, by decide⟩) .east drops) = true) ∧
    isLegalMove b .black (.slide (⟨0, by decide⟩, ⟨0, by decide⟩) .east [1, 1, 1, 1]) = false := by
  decide

/-! ## Theorem 2: Maximum Length of a Game under the $k$-Move Placement Rule -/

/-- Whether a move `m : Move n` is a stone placement (Section 2, lines 93 and 242–249). -/
def Move.isPlacement {n : ℕ} : Move n → Bool
  | .place _ _ => true
  | .slide _ _ _ => false

@[simp]
theorem Move.isPlacement_place {n : ℕ} (q : Coord n) (k : StoneKind) :
    (Move.place q k).isPlacement = true := rfl

@[simp]
theorem Move.isPlacement_slide {n : ℕ} (q : Coord n) (d : Direction) (drops : List ℕ) :
    (Move.slide q d drops).isPlacement = false := rfl

/-- Total number of stone placement moves in a game move sequence `moves : List (Move n)`. -/
def placementCount {n : ℕ} (moves : List (Move n)) : ℕ :=
  (moves.filter Move.isPlacement).length

/-- The genuine $k$-move placement rule (Section 2, footnote 2, line 93, and Theorem 2,
lines 242–249): in every contiguous window of $k$ moves, at least one stone must be placed. -/
def HasKMovePlacementRule {n : ℕ} (k : ℕ) (moves : List (Move n)) : Prop :=
  ∀ i : ℕ, (hi : i + k ≤ moves.length) →
    ∃ j : ℕ, ∃ hj : j < moves.length,
      i ≤ j ∧ j < i + k ∧ (moves[j]'hj).isPlacement = true

/-- Helper: `HasKMovePlacementRule k` is inherited by any suffix `moves.drop d`. -/
private theorem hasKMovePlacementRule_drop {n k : ℕ} {moves : List (Move n)} (d : ℕ)
    (hd : d ≤ moves.length) (h : HasKMovePlacementRule k moves) :
    HasKMovePlacementRule k (moves.drop d) := by
  intro i hi
  rw [List.length_drop] at hi
  rcases h (d + i) (by omega) with ⟨j, hj, hlo, hhi, hpl⟩
  refine ⟨j - d, by rw [List.length_drop]; omega, by omega, by omega, ?_⟩
  simpa [List.getElem_drop, show d + (j - d) = j by omega] using hpl

/-- Core combinatorial lemma for Theorem 2: if a move sequence satisfies the $k$-move placement
rule (`HasKMovePlacementRule k moves`) and begins with a stone placement (as required by Tak's
opening rule, Section 2, line 74), then `moves.length ≤ placementCount moves * k`. -/
theorem length_le_placementCount_mul_of_rule {n k : ℕ} :
    ∀ (moves : List (Move n)),
      HasKMovePlacementRule k moves →
      (∀ h : moves ≠ [], (moves.head h).isPlacement = true) →
      moves.length ≤ placementCount moves * k := by
  intro moves
  induction hlen : moves.length using Nat.strong_induction_on generalizing moves with
  | ind m ih =>
    intro hrule hfirst
    cases moves with
    | nil =>
      simp [placementCount, ← hlen]
    | cons hd tl =>
      have hhd : hd.isPlacement = true := hfirst (List.cons_ne_nil _ _)
      have hcount_cons : placementCount (hd :: tl) = 1 + placementCount tl := by
        simp [placementCount, hhd, Nat.add_comm]
      by_cases htl_zero : placementCount tl = 0
      · have htl_no_pl : ∀ j (hj : j < tl.length), (tl[j]'hj).isPlacement = false := by
          intro j hj
          cases hp : (tl[j]'hj).isPlacement with
          | false => rfl
          | true =>
            have hmem : tl[j]'hj ∈ tl.filter Move.isPlacement :=
              List.mem_filter.mpr ⟨List.getElem_mem hj, hp⟩
            have hpos : 0 < (tl.filter Move.isPlacement).length :=
              List.length_pos_of_mem hmem
            simp only [placementCount] at htl_zero
            omega
        have hlen_le_k : (hd :: tl).length ≤ k := by
          by_contra hgt
          rcases hrule 1 (by simp only [List.length_cons] at hgt ⊢; omega) with
            ⟨j, hj, hlo, hhi, hpl⟩
          have hj_tl : j - 1 < tl.length := by simp only [List.length_cons] at hj; omega
          have heq : (hd :: tl)[j]'hj = tl[j - 1]'hj_tl := by
            cases j with
            | zero => omega
            | succ j' => rfl
          rw [heq, htl_no_pl (j - 1) hj_tl] at hpl
          contradiction
        rw [← hlen, hcount_cons, htl_zero]
        simpa using hlen_le_k
      · have htl_ex : ∃ j : ℕ, ∃ hj : j < tl.length, (tl[j]'hj).isPlacement = true := by
          have hpos : 0 < (tl.filter Move.isPlacement).length := by
            simp only [placementCount] at htl_zero; omega
          have hne : tl.filter Move.isPlacement ≠ [] := List.ne_nil_of_length_pos hpos
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
          rw [List.mem_filter] at hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx.1
          exact ⟨j, hj, hx.2⟩
        classical
        let p : ℕ := Nat.find htl_ex
        have hp_spec : ∃ hj : p < tl.length, (tl[p]'hj).isPlacement = true := Nat.find_spec htl_ex
        obtain ⟨hp_lt, hp_pl⟩ := hp_spec
        have hp_min : ∀ j < p, ∀ hj : j < tl.length, (tl[j]'hj).isPlacement = false := by
          intro j hjlt hj
          cases hjp : (tl[j]'hj).isPlacement with
          | false => rfl
          | true => exact absurd ⟨hj, hjp⟩ (Nat.find_min htl_ex hjlt)
        have hp_lt_k : p < k := by
          by_contra hge
          rcases hrule 1 (by simp only [List.length_cons]; omega) with ⟨j, hj, hlo, hhi, hpl⟩
          have hj_tl : j - 1 < tl.length := by simp only [List.length_cons] at hj; omega
          have heq : (hd :: tl)[j]'hj = tl[j - 1]'hj_tl := by
            cases j with
            | zero => omega
            | succ j' => rfl
          rw [heq, hp_min (j - 1) (by omega) hj_tl] at hpl
          contradiction
        let suffix := tl.drop p
        have h_take_zero : (tl.take p).filter Move.isPlacement = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          rw [List.length_take] at hj
          have hj_lt_p : j < p := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
          have hj_lt_tl : j < tl.length := Nat.lt_of_lt_of_le hj (Nat.min_le_right _ _)
          rw [List.getElem_take]
          simp [hp_min j hj_lt_p hj_lt_tl]
        have htl_split : placementCount tl = placementCount suffix := by
          have hsplit := congrArg (fun L => (L.filter Move.isPlacement).length)
            (List.take_append_drop p tl)
          rw [List.filter_append, List.length_append, h_take_zero] at hsplit
          simpa [placementCount, suffix] using hsplit.symm
        have h_suf_rule : HasKMovePlacementRule k suffix := by
          have hdrop := hasKMovePlacementRule_drop (p + 1) (by simp; omega) hrule
          simpa [suffix] using hdrop
        have h_suf_first : ∀ h : suffix ≠ [], (suffix.head h).isPlacement = true := by
          intro h
          have hlen_suf : 0 < suffix.length := List.length_pos_of_ne_nil h
          have heq : suffix.head h = tl[p]'hp_lt := by
            rw [List.head_eq_getElem_zero]
            simp [suffix]
          rw [heq]
          exact hp_pl
        have h_suf_len_lt : suffix.length < m := by
          have : suffix.length = tl.length - p := List.length_drop
          simp only [List.length_cons] at hlen
          omega
        have h_ih := ih suffix.length h_suf_len_lt suffix rfl h_suf_rule h_suf_first
        have hlen_eq : (hd :: tl).length = (p + 1) + suffix.length := by
          simp only [List.length_cons, suffix, List.length_drop]
          omega
        rw [← hlen, hlen_eq, hcount_cons, htl_split]
        calc
          p + 1 + suffix.length ≤ k + placementCount suffix * k := by omega
          _ = (1 + placementCount suffix) * k := by ring

/-- A game move sequence `moves : List (Move n)` on an $n \times n$ board satisfies the stone
supply bound and the $k$-move placement rule (Section 2, footnote 2 and Theorem 2, lines 242–249)
if:
1. The total number of stones placed by both players does not exceed the total stone supply
   $2 f(n) = 2 \cdot \mathrm{availStones}(n)$.
2. Every contiguous block of $k$ moves contains at least one stone placement
   (`HasKMovePlacementRule`).
3. If the game is non-empty, its opening move is a stone placement (Section 2, line 74). -/
structure IsKPlacementBoundedGame (n k : ℕ) (moves : List (Move n)) : Prop where
  /-- At most $2 f(n)$ stones can be placed in total by the two players combined. -/
  placements_le_total_supply : placementCount moves ≤ 2 * availStones n
  /-- A stone must be placed at least once every $k$ moves. -/
  k_move_rule : HasKMovePlacementRule k moves
  /-- By Tak's opening rule, the first move of any non-empty game is a stone placement. -/
  first_move_is_placement : ∀ h : moves ≠ [], (moves.head h).isPlacement = true

/-- Lemma: if a move sequence `moves` can be partitioned into $m$ blocks of length at most $k$ each
(corresponding to intervals bounded by a stone placement), and there are at most $m \le P$ such
blocks, then `moves.length ≤ P * k`. -/
theorem length_le_of_blocks_le {α : Type*} {k P : ℕ} (blocks : List (List α))
    (hblocks_num : blocks.length ≤ P)
    (hblock_len : ∀ b ∈ blocks, b.length ≤ k) :
    blocks.flatten.length ≤ P * k := by
  induction blocks generalizing P with
  | nil =>
    simp
  | cons b bs ih =>
    cases P with
    | zero =>
      simp at hblocks_num
    | succ P =>
      simp only [List.flatten_cons, List.length_append]
      have hb : b.length ≤ k := hblock_len b List.mem_cons_self
      have hbs_num : bs.length ≤ P := Nat.le_of_succ_le_succ hblocks_num
      have hbs_len : ∀ b' ∈ bs, b'.length ≤ k :=
        fun b' hb' => hblock_len b' (List.mem_cons_of_mem b hb')
      have ih_bs := ih hbs_num hbs_len
      calc
        b.length + bs.flatten.length ≤ k + P * k := Nat.add_le_add hb ih_bs
        _ = (P + 1) * k := by ring

/-- **Theorem 2** (Marrow `arXiv:2509.05844v1`, Section 2, p. 3, lines 242–249):
If a stone must be placed every $k$ moves, then the maximum length of a game on an $n \times n$
board is bounded by $2 f(n) k$, where $f(n) = \mathrm{availStones}(n)$ is the number of available
stones for each player. -/
theorem max_game_length_le {n k : ℕ} {moves : List (Move n)}
    (h : IsKPlacementBoundedGame n k moves) :
    moves.length ≤ 2 * availStones n * k := by
  calc
    moves.length ≤ placementCount moves * k :=
      length_le_placementCount_mul_of_rule moves h.k_move_rule h.first_move_is_placement
    _ ≤ 2 * availStones n * k := Nat.mul_le_mul_right k h.placements_le_total_supply

/-- **Theorem 2 (Block-Decomposition Formulation)** (`arXiv:2509.05844v1`, Section 2,
lines 242–249):
If a game is decomposed into at most $2 f(n)$ segments between stone placements, each consisting of
at most $k$ moves, then the total length of the game is bounded by $2 f(n) k$. -/
theorem max_game_length_of_placement_segments {n k : ℕ} (segments : List (List (Move n)))
    (h_segments : segments.length ≤ 2 * availStones n)
    (h_each : ∀ seg ∈ segments, seg.length ≤ k) :
    segments.flatten.length ≤ 2 * availStones n * k :=
  length_le_of_blocks_le segments h_segments h_each

/-- **Author's Sharpness Remark on Theorem 2** (`arXiv:2509.05844v1`, Section 2, lines 248–249):
*"Be warned that this is not a sharp bound, as the game ends when one player has played their final
stone, not when they both do."*
Since the game stops immediately when one player places their $f(n)$-th stone (at most
$2 f(n) - 1$ placements total), any game satisfying the $k$-move placement rule has length at most
$(2 f(n) - 1) k \le 2 f(n) k$. -/
theorem max_game_length_single_exhaustion_le {n k : ℕ} {moves : List (Move n)}
    (h_exhaust : placementCount moves ≤ 2 * availStones n - 1)
    (h_rule : HasKMovePlacementRule k moves)
    (h_first : ∀ h : moves ≠ [], (moves.head h).isPlacement = true) :
    moves.length ≤ (2 * availStones n - 1) * k ∧
    (2 * availStones n - 1) * k ≤ 2 * availStones n * k := by
  refine ⟨?_, Nat.mul_le_mul_right k (Nat.sub_le (2 * availStones n) 1)⟩
  calc
    moves.length ≤ placementCount moves * k :=
      length_le_placementCount_mul_of_rule moves h_rule h_first
    _ ≤ (2 * availStones n - 1) * k := Nat.mul_le_mul_right k h_exhaust

/-- Non-vacuity witness for `IsKPlacementBoundedGame`: a genuine 4-move mixed placement-and-slide
sequence on a $3 \times 3$ board with $k = 2$ (strictly exercising all three active contiguous
$2$-move windows `[0, 1]`, `[1, 2]`, and `[2, 3]` with `k ≤ moves.length`). -/
theorem isKPlacementBoundedGame_nonvacuous :
    let moves : List (Move 3) :=
      [.place sq_a1 .flat, .slide sq_a1 .east [1], .place sq_b2 .flat, .slide sq_b2 .west [1]]
    IsKPlacementBoundedGame 3 2 moves ∧ 2 ≤ moves.length ∧ placementCount moves = 2 := by
  refine ⟨⟨by decide, ?_, fun _ => rfl⟩, by decide, by decide⟩
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact ⟨0, by decide, by omega, by omega, rfl⟩
  · exact ⟨2, by decide, by omega, by omega, rfl⟩
  · exact ⟨2, by decide, by omega, by omega, rfl⟩

/-- Explicit values of the Theorem 2 upper bound $2 f(n) k$ for the tournament $30$-move placement
rule ($k = 30$, Section 2, footnote 2, line 93) across board sizes $n = 3, 4, 5, 6, 7, 8$. -/
theorem tournament_30_move_bound_values :
    2 * availStones 3 * 30 = 600 ∧
    2 * availStones 4 * 30 = 900 ∧
    2 * availStones 5 * 30 = 1320 ∧
    2 * availStones 6 * 30 = 1860 ∧
    2 * availStones 7 * 30 = 2520 ∧
    2 * availStones 8 * 30 = 3120 := by
  decide

end Papers.arxiv_2509_05844

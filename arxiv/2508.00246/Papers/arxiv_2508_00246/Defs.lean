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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Zahlenschlacht: Rules, Winning Strategies, and Modular Reduction

Core game carriers, winning-strategy predicates, finite Zermelo determinacy, divisor monotonicity,
modular reduction, the finitary sum-divisibility relation $R_d$, and superfluous board elements
for the two-player combinatorial game *Zahlenschlacht* $Z(n, d)$ introduced by Tim Rammenstein
(`arXiv:2508.00246v1`), proved under standard Lean axioms.

Given $n \geq 4$ and $d \geq 2$, the initial board is $\{1, \dots, n\}$. Players $A$ and $B$
alternate crossing out one number per turn ($A$ moves first) until exactly two numbers remain.
Player $A$ wins if the sum of the two remaining numbers is divisible by $d$; otherwise Player $B$
wins.

## Main declarations

- `Papers.arxiv_2508_00246.Player`: the two players (`A` and `B`) with involution `Player.other`.
- `Papers.arxiv_2508_00246.initBoard`: the initial board $\{1, \dots, n\}$ as a `Finset ℕ`.
- `Papers.arxiv_2508_00246.AWinsTerm`: terminal winning condition for Player $A$ on a 2-element
  board.
- `Papers.arxiv_2508_00246.AWinsFrom`, `Papers.arxiv_2508_00246.BWinsFrom`: inductive
  winning-strategy predicates from any board $M$ with $|M| \geq 2$ and player to move.
- `Papers.arxiv_2508_00246.AWins`, `Papers.arxiv_2508_00246.BWins`: winning-strategy predicates
  for the full game $Z(n, d)$ starting from `initBoard n` with Player $A$ to move.
- `Papers.arxiv_2508_00246.aWinsFrom_or_bWinsFrom`,
  `Papers.arxiv_2508_00246.not_aWinsFrom_and_bWinsFrom`,
  `Papers.arxiv_2508_00246.bWinsFrom_iff_not_aWinsFrom`,
  `Papers.arxiv_2508_00246.bWins_iff_not_aWins`: finite Zermelo determinacy of $Z(n, d)$.
- `Papers.arxiv_2508_00246.AWinsFrom.of_dvd`, `Papers.arxiv_2508_00246.BWinsFrom.of_dvd`,
  `Papers.arxiv_2508_00246.AWins.of_dvd`, `Papers.arxiv_2508_00246.BWins.of_dvd`: monotonicity
  in the divisor $d$.
- `Papers.arxiv_2508_00246.aWinsFrom_one`, `Papers.arxiv_2508_00246.aWins_one`: Player $A$
  trivially wins when $d = 1$.
- `Papers.arxiv_2508_00246.residueMap`, `Papers.arxiv_2508_00246.residueMap_eq_iff_modEq`,
  `Papers.arxiv_2508_00246.add_modEq_add_residueMap`,
  `Papers.arxiv_2508_00246.dvd_add_residueMap_iff`,
  `Papers.arxiv_2508_00246.dvd_add_mod_iff`, `Papers.arxiv_2508_00246.dvd_add_iff_mod`:
  the modular reduction map $f_d(a) = a \bmod d$ and divisibility of two-element sums modulo $d$.
- `Papers.arxiv_2508_00246.modRel`, `Papers.arxiv_2508_00246.modRel_symm`: the symmetric
  finitary relation $R_d$ of distinct pairs in $\{1, \dots, n\}$ summing to $0 \pmod d$.
- `Papers.arxiv_2508_00246.IsSuperfluous`,
  `Papers.arxiv_2508_00246.bWinsFrom_of_all_superfluous`: superfluous elements (unrelated to all
  other board elements) and Player $B$'s forced win when all board elements are superfluous.

## Source correspondence

References are to Tim Rammenstein, *On the Existence of Optimal Strategies in a Combinatorial
Game*, `arXiv:2508.00246v1`:
- `Section_2-Foundations_of_the_Game/Foundations_of_the_Game.tex`:
  - Section 2.2 (combinatorial game determinacy) and Definition `\label{General Rules}`:
    `Player`, `initBoard`, `AWinsTerm`, `AWinsFrom`, `BWinsFrom`, `AWins`, `BWins`,
    `aWinsFrom_or_bWinsFrom`, `not_aWinsFrom_and_bWinsFrom`, `bWinsFrom_iff_not_aWinsFrom`,
    `bWins_iff_not_aWins`, `AWinsFrom.of_dvd`, `BWinsFrom.of_dvd`.
  - Section 2.3 (trivial divisor $d = 1$): `aWinsFrom_one`, `aWins_one`.
  - Section 2.4 (modular reduction map $f_d$ and Definition `\label{2.4.2}`(1)–(2)):
    `residueMap`, `residueMap_lt`, `residueMap_eq_iff_modEq`, `add_modEq_add_residueMap`,
    `dvd_add_residueMap_iff`, `dvd_add_mod_iff`, `dvd_add_iff_mod`, `modRel`, `modRel_symm`,
    `IsSuperfluous`, `isSuperfluous_iff_not_mem_modRel`, `IsSuperfluous.erase`,
    `bWinsFrom_of_all_superfluous`.
-/

public section

namespace Papers.arxiv_2508_00246

/-- The two players in the combinatorial game *Zahlenschlacht*. -/
inductive Player : Type
  | A
  | B
  deriving DecidableEq, Repr

/-- The opponent of a player, swapping `Player.A` and `Player.B`. -/
@[expose]
def Player.other : Player → Player
  | .A => .B
  | .B => .A

theorem Player.other_def (p : Player) :
    p.other = match p with | .A => .B | .B => .A := rfl

@[simp]
theorem Player.other_A : Player.A.other = .B := rfl

@[simp]
theorem Player.other_B : Player.B.other = .A := rfl

@[simp]
theorem Player.other_other (p : Player) : p.other.other = p := by
  cases p <;> rfl

/-- The initial board $\{x \in \mathbb{N} : 1 \leq x \leq n\}$ of positive integers up to $n$. -/
def initBoard (n : ℕ) : Finset ℕ :=
  Finset.Icc 1 n

theorem initBoard_def (n : ℕ) : initBoard n = Finset.Icc 1 n := by
  ext x; simp [initBoard]

@[simp]
theorem mem_initBoard {n x : ℕ} : x ∈ initBoard n ↔ 1 ≤ x ∧ x ≤ n := by
  exact Finset.mem_Icc

@[simp]
theorem card_initBoard (n : ℕ) : (initBoard n).card = n := by
  simp [initBoard]

/-- Terminal winning condition for Player $A$: the board has cardinality $2$ and the sum of its
two elements is divisible by $d$. -/
def AWinsTerm (d : ℕ) (M : Finset ℕ) : Prop :=
  M.card = 2 ∧ d ∣ M.sum id

theorem aWinsTerm_def (d : ℕ) (M : Finset ℕ) :
    AWinsTerm d M ↔ M.card = 2 ∧ d ∣ M.sum id := Iff.rfl

/-- On a two-element board `{x, y}` with `x ≠ y`, Player $A$'s terminal winning condition holds
if and only if `d` divides `x + y`. -/
@[simp]
theorem aWinsTerm_pair {d x y : ℕ} (hxy : x ≠ y) :
    AWinsTerm d {x, y} ↔ d ∣ (x + y) := by
  simp [AWinsTerm, Finset.card_pair hxy, Finset.sum_pair hxy]

/-- Characterization of `AWinsTerm d M` by existence of distinct elements summing to a multiple
of `d`. -/
theorem aWinsTerm_iff_exists_pair {d : ℕ} {M : Finset ℕ} :
    AWinsTerm d M ↔ ∃ x y, x ≠ y ∧ M = {x, y} ∧ d ∣ (x + y) := by
  constructor
  · rintro ⟨hcard, hdvd⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    exact ⟨x, y, hxy, rfl, by simpa [Finset.sum_pair hxy] using hdvd⟩
  · rintro ⟨x, y, hxy, rfl, hdvd⟩
    exact (aWinsTerm_pair hxy).mpr hdvd

/-- `AWinsFrom d M turn` holds when $|M| \geq 2$ and Player $A$ has a winning strategy for
divisor $d$ starting from board $M$ with player `turn` to move, stopping when $|M| = 2$ with
Player $A$ winning if $d$ divides the sum of the two remaining elements. -/
inductive AWinsFrom (d : ℕ) : Finset ℕ → Player → Prop
  | term {M : Finset ℕ} {turn : Player} :
      M.card = 2 → d ∣ M.sum id → AWinsFrom d M turn
  | stepA {M : Finset ℕ} {a : ℕ} :
      2 < M.card → a ∈ M → AWinsFrom d (M.erase a) .B → AWinsFrom d M .A
  | stepB {M : Finset ℕ} :
      2 < M.card → (∀ b ∈ M, AWinsFrom d (M.erase b) .A) → AWinsFrom d M .B

/-- `BWinsFrom d M turn` holds when $|M| \geq 2$ and Player $B$ has a winning strategy for
divisor $d$ starting from board $M$ with player `turn` to move, stopping when $|M| = 2$ with
Player $B$ winning if $d$ does not divide the sum of the two remaining elements. -/
inductive BWinsFrom (d : ℕ) : Finset ℕ → Player → Prop
  | term {M : Finset ℕ} {turn : Player} :
      M.card = 2 → ¬ d ∣ M.sum id → BWinsFrom d M turn
  | stepA {M : Finset ℕ} :
      2 < M.card → (∀ a ∈ M, BWinsFrom d (M.erase a) .B) → BWinsFrom d M .A
  | stepB {M : Finset ℕ} {b : ℕ} :
      2 < M.card → b ∈ M → BWinsFrom d (M.erase b) .A → BWinsFrom d M .B

/-- Player $A$ has a winning strategy in the game $Z(n, d)$, starting from `initBoard n` with
Player $A$ to move. -/
@[expose]
def AWins (n d : ℕ) : Prop :=
  AWinsFrom d (initBoard n) .A

/-- Player $B$ has a winning strategy in the game $Z(n, d)$, starting from `initBoard n` with
Player $A$ to move. -/
@[expose]
def BWins (n d : ℕ) : Prop :=
  BWinsFrom d (initBoard n) .A

theorem aWins_def (n d : ℕ) : AWins n d ↔ AWinsFrom d (initBoard n) .A := Iff.rfl

theorem bWins_def (n d : ℕ) : BWins n d ↔ BWinsFrom d (initBoard n) .A := Iff.rfl

private lemma aWinsFrom_one_aux :
    ∀ k, ∀ (M : Finset ℕ) (turn : Player), M.card = k → 2 ≤ k → AWinsFrom 1 M turn := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro M turn hcard hk
    by_cases hk2 : k + 1 = 2
    · exact .term (hcard.trans hk2) (one_dvd _)
    · have hgt : 2 < M.card := by omega
      have hk_ge : 2 ≤ k := by omega
      cases turn with
      | A =>
        obtain ⟨a, ha⟩ : M.Nonempty := Finset.card_pos.mp (by omega)
        have hcard' : (M.erase a).card = k := by
          rw [Finset.card_erase_of_mem ha, hcard]; omega
        exact .stepA hgt ha (ih (M.erase a) .B hcard' hk_ge)
      | B =>
        refine .stepB hgt fun b hb ↦ ?_
        have hcard' : (M.erase b).card = k := by
          rw [Finset.card_erase_of_mem hb, hcard]; omega
        exact ih (M.erase b) .A hcard' hk_ge

/-- For $d = 1$, Player $A$ trivially has a winning strategy from any board $M$ with $|M| \geq 2$
regardless of whose turn it is. -/
theorem aWinsFrom_one {M : Finset ℕ} {turn : Player} (hM : 2 ≤ M.card) :
    AWinsFrom 1 M turn :=
  aWinsFrom_one_aux M.card M turn rfl hM

/-- For $d = 1$ and $n \geq 2$, Player $A$ trivially wins the game $Z(n, 1)$. -/
theorem aWins_one {n : ℕ} (hn : 2 ≤ n) : AWins n 1 :=
  aWinsFrom_one (by simpa using hn)

/-- Terminal characterization of `AWinsFrom` on a two-element board. -/
theorem aWinsFrom_card_two_iff {d : ℕ} {M : Finset ℕ} {turn : Player} (hM : M.card = 2) :
    AWinsFrom d M turn ↔ d ∣ M.sum id := by
  constructor
  · intro h
    cases h with
    | term _ hdvd => exact hdvd
    | stepA hlt _ _ => omega
    | stepB hlt _ => omega
  · exact .term hM

/-- Terminal characterization of `BWinsFrom` on a two-element board. -/
theorem bWinsFrom_card_two_iff {d : ℕ} {M : Finset ℕ} {turn : Player} (hM : M.card = 2) :
    BWinsFrom d M turn ↔ ¬ d ∣ M.sum id := by
  constructor
  · intro h
    cases h with
    | term _ hdvd => exact hdvd
    | stepA hlt _ => omega
    | stepB hlt _ _ => omega
  · exact .term hM

/-- Step characterization of `AWinsFrom` when Player $A$ is to move on a board with $|M| > 2$. -/
theorem aWinsFrom_stepA_iff {d : ℕ} {M : Finset ℕ} (hM : 2 < M.card) :
    AWinsFrom d M .A ↔ ∃ a ∈ M, AWinsFrom d (M.erase a) .B := by
  constructor
  · intro h
    cases h with
    | term h2 _ => omega
    | stepA _ ha h' => exact ⟨_, ha, h'⟩
  · rintro ⟨a, ha, h'⟩
    exact .stepA hM ha h'

/-- Step characterization of `AWinsFrom` when Player $B$ is to move on a board with $|M| > 2$. -/
theorem aWinsFrom_stepB_iff {d : ℕ} {M : Finset ℕ} (hM : 2 < M.card) :
    AWinsFrom d M .B ↔ ∀ b ∈ M, AWinsFrom d (M.erase b) .A := by
  constructor
  · intro h
    cases h with
    | term h2 _ => omega
    | stepB _ hall => exact hall
  · exact .stepB hM

/-- Step characterization of `BWinsFrom` when Player $A$ is to move on a board with $|M| > 2$. -/
theorem bWinsFrom_stepA_iff {d : ℕ} {M : Finset ℕ} (hM : 2 < M.card) :
    BWinsFrom d M .A ↔ ∀ a ∈ M, BWinsFrom d (M.erase a) .B := by
  constructor
  · intro h
    cases h with
    | term h2 _ => omega
    | stepA _ hall => exact hall
  · exact .stepA hM

/-- Step characterization of `BWinsFrom` when Player $B$ is to move on a board with $|M| > 2$. -/
theorem bWinsFrom_stepB_iff {d : ℕ} {M : Finset ℕ} (hM : 2 < M.card) :
    BWinsFrom d M .B ↔ ∃ b ∈ M, BWinsFrom d (M.erase b) .A := by
  constructor
  · intro h
    cases h with
    | term h2 _ => omega
    | stepB _ hb h' => exact ⟨_, hb, h'⟩
  · rintro ⟨b, hb, h'⟩
    exact .stepB hM hb h'

private lemma aWinsFrom_or_bWinsFrom_aux (d : ℕ) :
    ∀ k, ∀ (M : Finset ℕ) (turn : Player), M.card = k → 2 ≤ k →
      AWinsFrom d M turn ∨ BWinsFrom d M turn := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro M turn hcard hk
    by_cases hk2 : k + 1 = 2
    · by_cases hdvd : d ∣ M.sum id
      · exact Or.inl (.term (hcard.trans hk2) hdvd)
      · exact Or.inr (.term (hcard.trans hk2) hdvd)
    · have hgt : 2 < M.card := by omega
      have hk_ge : 2 ≤ k := by omega
      cases turn with
      | A =>
        by_cases hA : ∃ a ∈ M, AWinsFrom d (M.erase a) .B
        · obtain ⟨a, ha, hwin⟩ := hA
          exact Or.inl (.stepA hgt ha hwin)
        · right
          refine .stepA hgt fun a ha ↦ ?_
          have hcard' : (M.erase a).card = k := by
            rw [Finset.card_erase_of_mem ha, hcard]; omega
          rcases ih (M.erase a) .B hcard' hk_ge with hwin | hwin
          · exact False.elim (hA ⟨a, ha, hwin⟩)
          · exact hwin
      | B =>
        by_cases hB : ∃ b ∈ M, BWinsFrom d (M.erase b) .A
        · obtain ⟨b, hb, hwin⟩ := hB
          exact Or.inr (.stepB hgt hb hwin)
        · left
          refine .stepB hgt fun b hb ↦ ?_
          have hcard' : (M.erase b).card = k := by
            rw [Finset.card_erase_of_mem hb, hcard]; omega
          rcases ih (M.erase b) .A hcard' hk_ge with hwin | hwin
          · exact hwin
          · exact False.elim (hB ⟨b, hb, hwin⟩)

/-- Two-player finite Zermelo determinacy: from every board $M$ with $|M| \geq 2$ and player
`turn` to move, either Player $A$ or Player $B$ has a winning strategy for divisor $d$. -/
theorem aWinsFrom_or_bWinsFrom {d : ℕ} {M : Finset ℕ} (turn : Player) (hM : 2 ≤ M.card) :
    AWinsFrom d M turn ∨ BWinsFrom d M turn :=
  aWinsFrom_or_bWinsFrom_aux d M.card M turn rfl hM

/-- Winning strategies for Player $A$ and Player $B$ from the same board $M$, divisor $d$, and
player `turn` to move are mutually exclusive. -/
theorem not_aWinsFrom_and_bWinsFrom {d : ℕ} {M : Finset ℕ} {turn : Player} :
    AWinsFrom d M turn → ¬ BWinsFrom d M turn := by
  intro hA
  induction hA with
  | term h2 hdvd =>
    intro hB
    exact (bWinsFrom_card_two_iff h2).mp hB hdvd
  | stepA hgt ha _ ih =>
    intro hB
    exact ih ((bWinsFrom_stepA_iff hgt).mp hB _ ha)
  | stepB hgt _ ih =>
    intro hB
    obtain ⟨b, hb, hB'⟩ := (bWinsFrom_stepB_iff hgt).mp hB
    exact ih b hb hB'

/-- Determinacy equivalence for any board $M$ with $|M| \geq 2$: Player $B$ has a winning
strategy for divisor $d$ from $M$ with `turn` to move if and only if Player $A$ does not. -/
theorem bWinsFrom_iff_not_aWinsFrom {d : ℕ} {M : Finset ℕ} {turn : Player} (hM : 2 ≤ M.card) :
    BWinsFrom d M turn ↔ ¬ AWinsFrom d M turn := by
  constructor
  · intro hB hA
    exact not_aWinsFrom_and_bWinsFrom hA hB
  · intro hnA
    rcases aWinsFrom_or_bWinsFrom turn hM with hA | hB
    · exact False.elim (hnA hA)
    · exact hB

/-- Determinacy equivalence for the full game $Z(n, d)$ with $n \geq 2$: Player $B$ has a
winning strategy if and only if Player $A$ does not. -/
theorem bWins_iff_not_aWins {n d : ℕ} (hn : 2 ≤ n) :
    BWins n d ↔ ¬ AWins n d :=
  bWinsFrom_iff_not_aWinsFrom (by simpa using hn)

/-- Divisor monotonicity for Player $A$: if $d_1 \mid d_2$ and Player $A$ has a winning strategy
from board $M$ with `turn` to move for divisor $d_2$, then Player $A$ also has a winning strategy
for divisor $d_1$. -/
theorem AWinsFrom.of_dvd {d₁ d₂ : ℕ} (hdvd : d₁ ∣ d₂) {M : Finset ℕ} {turn : Player}
    (h : AWinsFrom d₂ M turn) : AWinsFrom d₁ M turn := by
  induction h with
  | term h2 hsum => exact .term h2 (dvd_trans hdvd hsum)
  | stepA hgt ha _ ih => exact .stepA hgt ha ih
  | stepB hgt _ ih => exact .stepB hgt fun b hb ↦ ih b hb

/-- Divisor monotonicity for Player $A$ in the full game: if $d_1 \mid d_2$ and Player $A$ has a
winning strategy in $Z(n, d_2)$, then Player $A$ also has a winning strategy in $Z(n, d_1)$. -/
theorem AWins.of_dvd {n d₁ d₂ : ℕ} (hdvd : d₁ ∣ d₂) (h : AWins n d₂) : AWins n d₁ :=
  AWinsFrom.of_dvd hdvd h

/-- Divisor monotonicity for Player $B$: if $d_1 \mid d_2$ and Player $B$ has a winning strategy
from board $M$ with `turn` to move for divisor $d_1$, then Player $B$ also has a winning strategy
for divisor $d_2$. -/
theorem BWinsFrom.of_dvd {d₁ d₂ : ℕ} (hdvd : d₁ ∣ d₂) {M : Finset ℕ} {turn : Player}
    (h : BWinsFrom d₁ M turn) : BWinsFrom d₂ M turn := by
  induction h with
  | term h2 hndvd =>
    exact .term h2 fun h2dvd ↦ hndvd (dvd_trans hdvd h2dvd)
  | stepA hgt _ ih => exact .stepA hgt fun a ha ↦ ih a ha
  | stepB hgt hb _ ih => exact .stepB hgt hb ih

/-- Divisor monotonicity for Player $B$ in the full game: if $d_1 \mid d_2$ and Player $B$ has a
winning strategy in $Z(n, d_1)$, then Player $B$ also has a winning strategy in $Z(n, d_2)$. -/
theorem BWins.of_dvd {n d₁ d₂ : ℕ} (hdvd : d₁ ∣ d₂) (h : BWins n d₁) : BWins n d₂ :=
  BWinsFrom.of_dvd hdvd h

/-! ### Modular reduction map, relation $R_d$, and superfluous numbers -/

/-- The modular reduction map $f_d : \mathbb{N} \to \mathbb{N}$ sending $a$ to its remainder
$a \bmod d$. -/
def residueMap (d a : ℕ) : ℕ :=
  a % d

theorem residueMap_def (d : ℕ) : residueMap d = fun a ↦ a % d := by
  funext a; simp [residueMap]

@[simp]
theorem residueMap_apply (d a : ℕ) : residueMap d a = a % d := by
  unfold residueMap; omega

/-- For a positive divisor $d > 0$, `residueMap d a` lies in $\{0, \dots, d - 1\}$. -/
theorem residueMap_lt {d : ℕ} (hd : 0 < d) (a : ℕ) : residueMap d a < d := by
  exact Nat.mod_lt a hd

/-- Two natural numbers have the same image under `residueMap d` if and only if they are
congruent modulo `d`. -/
theorem residueMap_eq_iff_modEq {d a b : ℕ} :
    residueMap d a = residueMap d b ↔ a ≡ b [MOD d] := by
  rfl

/-- The sum of two natural numbers is divisible by `d` if and only if the sum of their
remainders modulo `d` is divisible by `d`. -/
theorem dvd_add_mod_iff {d x y : ℕ} : d ∣ (x % d + y % d) ↔ d ∣ (x + y) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod]

/-- The sum of two natural numbers is congruent modulo `d` to the sum of their images under
`residueMap d`. -/
theorem add_modEq_add_residueMap (d x y : ℕ) :
    x + y ≡ residueMap d x + residueMap d y [MOD d] := by
  rw [residueMap_apply, residueMap_apply]
  exact Nat.add_mod x y d

/-- The sum of two natural numbers is divisible by `d` if and only if the sum of their images
under `residueMap d` is divisible by `d`. -/
theorem dvd_add_residueMap_iff (d x y : ℕ) :
    d ∣ (residueMap d x + residueMap d y) ↔ d ∣ (x + y) := by
  rw [residueMap_apply, residueMap_apply]
  exact dvd_add_mod_iff

/-- For $d > 0$, the sum $x + y$ is divisible by $d$ if and only if either both $x$ and $y$ have
remainder $0$ modulo $d$, or $x \bmod d > 0$ and $y \bmod d = d - (x \bmod d)$. -/
theorem dvd_add_iff_mod {d x y : ℕ} (hd : 0 < d) :
    d ∣ (x + y) ↔
      (x % d = 0 ∧ y % d = 0) ∨ (0 < x % d ∧ y % d = d - x % d) := by
  have hx : x % d < d := Nat.mod_lt x hd
  have hy : y % d < d := Nat.mod_lt y hd
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  constructor
  · intro h
    by_cases hx0 : x % d = 0
    · left
      refine ⟨hx0, ?_⟩
      rw [hx0, Nat.zero_add, Nat.mod_eq_of_lt hy] at h
      exact h
    · right
      refine ⟨Nat.pos_of_ne_zero hx0, ?_⟩
      have hdvd : d ∣ (x % d + y % d) := Nat.dvd_iff_mod_eq_zero.mpr h
      obtain ⟨k, hk⟩ := hdvd
      have hk_lt : k < 2 := by nlinarith
      interval_cases k
      · omega
      · omega
  · rintro (⟨hx0, hy0⟩ | ⟨_, hy_eq⟩)
    · simp [hx0, hy0]
    · have : x % d + y % d = d := by omega
      rw [this, Nat.mod_self]

/-- The finitary relation $R_d$ on `initBoard n`: the set of ordered pairs of distinct elements in
`initBoard n` whose sum is divisible by $d$. -/
def modRel (n d : ℕ) : Finset (ℕ × ℕ) :=
  ((initBoard n) ×ˢ (initBoard n)).filter fun p ↦ p.1 ≠ p.2 ∧ d ∣ (p.1 + p.2)

theorem modRel_def (n d : ℕ) :
    modRel n d =
      ((initBoard n) ×ˢ (initBoard n)).filter fun p ↦ p.1 ≠ p.2 ∧ d ∣ (p.1 + p.2) := by
  ext p; simp [modRel]

@[simp]
theorem mem_modRel {n d x y : ℕ} :
    (x, y) ∈ modRel n d ↔
      x ∈ initBoard n ∧ y ∈ initBoard n ∧ x ≠ y ∧ d ∣ (x + y) := by
  simp [modRel, and_assoc]

/-- Symmetry of `modRel`: if $(x, y) \in R_d$, then $(y, x) \in R_d$. -/
theorem modRel_symm {n d x y : ℕ} (h : (x, y) ∈ modRel n d) : (y, x) ∈ modRel n d := by
  rw [mem_modRel] at h ⊢
  rcases h with ⟨hx, hy, hne, hdvd⟩
  exact ⟨hy, hx, hne.symm, by rwa [Nat.add_comm]⟩

/-- An element $a$ is *superfluous* in board $M$ with respect to divisor $d$ if $a \in M$ and no
other element $b \in M \setminus \{a\}$ satisfies $d \mid (a + b)$. -/
def IsSuperfluous (d : ℕ) (M : Finset ℕ) (a : ℕ) : Prop :=
  a ∈ M ∧ ∀ b ∈ M.erase a, ¬ d ∣ (a + b)

theorem isSuperfluous_def (d : ℕ) (M : Finset ℕ) (a : ℕ) :
    IsSuperfluous d M a ↔ a ∈ M ∧ ∀ b ∈ M.erase a, ¬ d ∣ (a + b) := by rfl

/-- For a board $M \subseteq \{1, \dots, n\}$, an element $a$ is superfluous in $M$ if and only
if $a \in M$ and no $b \in M \setminus \{a\}$ satisfies $(a, b) \in R_d$. -/
theorem isSuperfluous_iff_not_mem_modRel {n d : ℕ} {M : Finset ℕ} (hM : M ⊆ initBoard n) {a : ℕ} :
    IsSuperfluous d M a ↔ a ∈ M ∧ ∀ b ∈ M.erase a, (a, b) ∉ modRel n d := by
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun b hb hrel ↦ ?_⟩
    exact h b hb (mem_modRel.mp hrel).2.2.2
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun b hb hdvd ↦ ?_⟩
    have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hbM : b ∈ M := Finset.mem_of_mem_erase hb
    exact h b hb (mem_modRel.mpr ⟨hM ha, hM hbM, hne, hdvd⟩)

/-- A superfluous element $a$ of $M$ remains superfluous when any distinct element $c \neq a$ is
removed from $M$. -/
theorem IsSuperfluous.erase {d : ℕ} {M : Finset ℕ} {a c : ℕ}
    (h : IsSuperfluous d M a) (hne : a ≠ c) : IsSuperfluous d (M.erase c) a := by
  refine ⟨Finset.mem_erase.mpr ⟨hne, h.1⟩, fun b hb ↦ ?_⟩
  have hb' : b ∈ M.erase a := by
    rw [Finset.mem_erase] at hb ⊢
    exact ⟨hb.1, Finset.mem_of_mem_erase hb.2⟩
  exact h.2 b hb'

private lemma bWinsFrom_of_all_superfluous_aux {d : ℕ} :
    ∀ k, ∀ (M : Finset ℕ) (turn : Player), M.card = k → 2 ≤ k →
      (∀ x ∈ M, IsSuperfluous d M x) → BWinsFrom d M turn := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro M turn hcard hk hall
    by_cases hk2 : k + 1 = 2
    · have hM2 : M.card = 2 := hcard.trans hk2
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hM2
      refine .term hM2 ?_
      rw [Finset.sum_pair hxy]
      have hx := hall x (by simp)
      have hy : y ∈ ({x, y} : Finset ℕ).erase x := by
        simp [Finset.mem_erase, hxy.symm]
      exact hx.2 y hy
    · have hgt : 2 < M.card := by omega
      have hk_ge : 2 ≤ k := by omega
      have herase : ∀ a ∈ M, ∀ x ∈ M.erase a, IsSuperfluous d (M.erase a) x := by
        intro a _ x hx
        have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
        have hxM : x ∈ M := Finset.mem_of_mem_erase hx
        exact (hall x hxM).erase hxa
      cases turn with
      | A =>
        refine .stepA hgt fun a ha ↦ ?_
        have hcard' : (M.erase a).card = k := by
          rw [Finset.card_erase_of_mem ha, hcard]; omega
        exact ih (M.erase a) .B hcard' hk_ge (herase a ha)
      | B =>
        obtain ⟨b, hb⟩ : M.Nonempty := Finset.card_pos.mp (by omega)
        refine .stepB hgt hb ?_
        have hcard' : (M.erase b).card = k := by
          rw [Finset.card_erase_of_mem hb, hcard]; omega
        exact ih (M.erase b) .A hcard' hk_ge (herase b hb)

/-- If every element of the board $M$ is superfluous with respect to $d$ and $|M| \geq 2$, then
Player $B$ has a winning strategy from $M$ regardless of whose turn it is. -/
theorem bWinsFrom_of_all_superfluous {d : ℕ} {M : Finset ℕ} (turn : Player)
    (hM : 2 ≤ M.card) (hall : ∀ x ∈ M, IsSuperfluous d M x) :
    BWinsFrom d M turn :=
  bWinsFrom_of_all_superfluous_aux M.card M turn rfl hM hall

end Papers.arxiv_2508_00246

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

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Chain

/-!
# Core Definitions and Rules of the Game of Tak

This module formalizes the rules, board geometry, tower mechanics, victory conditions, and
algebraic move notation of the game of Tak on an $n \times n$ board from Sections 1–3 of
Joseph E. Marrow, *"The $3\times 3$ Solution to the Game of Tak"* (`arXiv:2509.05844v1`).

## Main Definitions

* `Player`: the two players, `white` ($W$) and `black` ($B$).
* `StoneKind`: the three orientations/types of stones: `flat` (road stone), `standing` (wall),
  and `capstone`.
* `Piece`: a stone on the board with an `owner : Player` and `kind : StoneKind`.
* `Direction`: the four orthogonal directions `north` ($+$), `south` ($-$), `east` ($>$), and
  `west` ($<$).
* `Coord n`: a square `(col, row) : Fin n × Fin n` on the $n \times n$ board.
* `Stack`: a tower of pieces on a square, ordered from top (head) to bottom.
* `Board n`: an assignment `Coord n → Stack` of towers to squares of the $n \times n$ grid.
* `IsOrthAdj`: orthogonal adjacency of squares on the $n \times n$ board.
* `HasNorthSouthRoad`, `HasEastWestRoad`, `HasRoad`: existence of an orthogonally connected
  chain of squares controlled by road stones (`flat` or `capstone`) of a single color joining
  opposite edges of the board.
* `flatCount`, `IsBoardFull`, `HasFlatWin`, `IsWin`: flat-stone count and full-board flat victory.
* `Move n`, `isLegalMove`, `applyMove`: stone placements and multi-square tower slides with carry
  limit $n$, including the Section 3 worked $6 \times 6$ notation example `c2>231`.
-/

@[expose] public section

namespace Papers.arxiv_2509_05844

/-! ## Players and Stones -/

/-- The two players in Tak: White ($W$, Player 1) and Black ($B$, Player 2). -/
inductive Player : Type where
  | white : Player
  | black : Player
  deriving DecidableEq, Repr, Inhabited

/-- Fast proof-free boolean equality on `Player`. -/
def Player.fastEq : Player → Player → Bool
  | .white, .white => true
  | .black, .black => true
  | _, _ => false

/-- Switching to the opposing player. -/
def Player.opponent : Player → Player
  | .white => .black
  | .black => .white

@[simp]
theorem Player.opponent_white : Player.white.opponent = .black := rfl

@[simp]
theorem Player.opponent_black : Player.black.opponent = .white := rfl

@[simp]
theorem Player.opponent_opponent (p : Player) : p.opponent.opponent = p := by
  cases p <;> rfl

@[simp]
theorem Player.opponent_ne_self (p : Player) : p.opponent ≠ p := by
  cases p <;> decide

instance : Fintype Player where
  elems := {.white, .black}
  complete := by intro p; cases p <;> simp

/-- The three stone types/orientations in Tak (Section 2):
`flat` (horizontal road stone), `standing` (vertical wall stone), and `capstone`. -/
inductive StoneKind : Type where
  | flat : StoneKind
  | standing : StoneKind
  | capstone : StoneKind
  deriving DecidableEq, Repr, Inhabited

instance : Fintype StoneKind where
  elems := {.flat, .standing, .capstone}
  complete := by intro k; cases k <;> simp

/-- Road stones (`flat` and `capstone`) count toward forming a road; `standing` stones do not
(Section 2, paragraphs 2 and 4). -/
def StoneKind.isRoadStone : StoneKind → Bool
  | .flat => true
  | .standing => false
  | .capstone => true

@[simp]
theorem StoneKind.isRoadStone_flat : StoneKind.flat.isRoadStone = true := rfl

@[simp]
theorem StoneKind.isRoadStone_standing : StoneKind.standing.isRoadStone = false := rfl

@[simp]
theorem StoneKind.isRoadStone_capstone : StoneKind.capstone.isRoadStone = true := rfl

/-- Whether a stone on top of a square blocks ordinary stacking (`standing` and `capstone`
cannot be stacked upon by ordinary stones; Section 2, paragraphs 3 and 4). -/
def StoneKind.blocksStack : StoneKind → Bool
  | .flat => false
  | .standing => true
  | .capstone => true

@[simp]
theorem StoneKind.blocksStack_flat : StoneKind.flat.blocksStack = false := rfl

@[simp]
theorem StoneKind.blocksStack_standing : StoneKind.standing.blocksStack = true := rfl

@[simp]
theorem StoneKind.blocksStack_capstone : StoneKind.capstone.blocksStack = true := rfl

/-- A piece on the board, consisting of its owning player and stone orientation/type. -/
structure Piece : Type where
  /-- The player who owns this stone. -/
  owner : Player
  /-- The orientation or kind of this stone (`flat`, `standing`, or `capstone`). -/
  kind : StoneKind
  deriving DecidableEq, Repr, Inhabited

/-- Shorthand for a White flat (road) stone. -/
abbrev wfPiece : Piece := ⟨.white, .flat⟩

/-- Shorthand for a White standing (wall) stone. -/
abbrev wsPiece : Piece := ⟨.white, .standing⟩

/-- Shorthand for a White capstone. -/
abbrev wcPiece : Piece := ⟨.white, .capstone⟩

/-- Shorthand for a Black flat (road) stone. -/
abbrev bfPiece : Piece := ⟨.black, .flat⟩

/-- Shorthand for a Black standing (wall) stone. -/
abbrev bsPiece : Piece := ⟨.black, .standing⟩

/-- Shorthand for a Black capstone. -/
abbrev bcPiece : Piece := ⟨.black, .capstone⟩

/-! ## Directions and Board Coordinates -/

/-- The four orthogonal movement directions on the Tak board (Section 3):
`north` ($+$, increasing row), `south` ($-$, decreasing row),
`east` ($>$, increasing column), and `west` ($<$, decreasing column). -/
inductive Direction : Type where
  | north : Direction
  | south : Direction
  | east : Direction
  | west : Direction
  deriving DecidableEq, Repr, Inhabited

/-- Fast proof-free boolean equality on `Direction`. -/
def Direction.fastEq : Direction → Direction → Bool
  | .north, .north | .south, .south | .east, .east | .west, .west => true
  | _, _ => false

instance : Fintype Direction where
  elems := {.north, .south, .east, .west}
  complete := by intro d; cases d <;> simp

/-- The opposite orthogonal direction. -/
def Direction.opposite : Direction → Direction
  | .north => .south
  | .south => .north
  | .east => .west
  | .west => .east

@[simp]
theorem Direction.opposite_opposite (d : Direction) : d.opposite.opposite = d := by
  cases d <;> rfl

/-- Algebraic notation symbol for a direction (`+`, `-`, `>`, `<`; Section 3). -/
def Direction.symbol : Direction → String
  | .north => "+"
  | .south => "-"
  | .east => ">"
  | .west => "<"

/-- A square `(col, row)` on an $n \times n$ Tak board (Figure 1, Section 2–3), where
`col` is the 0-indexed file ($a \mapsto 0, b \mapsto 1, \dots$) from West to East and
`row` is the 0-indexed rank ($1 \mapsto 0, 2 \mapsto 1, \dots$) from South to North. -/
abbrev Coord (n : ℕ) : Type := Fin n × Fin n

/-- Step `k` squares from `q : Coord n` in orthogonal direction `d`, returning `none` if the
target square lies outside the $n \times n$ board. -/
def stepCoord {n : ℕ} (q : Coord n) (d : Direction) (k : ℕ := 1) : Option (Coord n) :=
  match d with
  | .north =>
    if h : q.2.1 + k < n then some (q.1, ⟨q.2.1 + k, h⟩) else none
  | .south =>
    if k ≤ q.2.1 then some (q.1, ⟨q.2.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.2.2⟩)
    else none
  | .east =>
    if h : q.1.1 + k < n then some (⟨q.1.1 + k, h⟩, q.2) else none
  | .west =>
    if k ≤ q.1.1 then some (⟨q.1.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.1.2⟩, q.2)
    else none

@[simp]
theorem stepCoord_zero {n : ℕ} (q : Coord n) (d : Direction) :
    stepCoord q d 0 = some q := by
  cases d <;> simp [stepCoord]

/-- Two squares on an $n \times n$ board are orthogonally adjacent if they share the same column
and their rows differ by $1$, or they share the same row and their columns differ by $1$. -/
def IsOrthAdj {n : ℕ} (q₁ q₂ : Coord n) : Prop :=
  (q₁.1 = q₂.1 ∧ (q₁.2.1 + 1 = q₂.2.1 ∨ q₂.2.1 + 1 = q₁.2.1)) ∨
  (q₁.2 = q₂.2 ∧ (q₁.1.1 + 1 = q₂.1.1 ∨ q₂.1.1 + 1 = q₁.1.1))

instance {n : ℕ} (q₁ q₂ : Coord n) : Decidable (IsOrthAdj q₁ q₂) :=
  inferInstanceAs (Decidable ((_ ∧ (_ ∨ _)) ∨ (_ ∧ (_ ∨ _))))

theorem isOrthAdj_symm {n : ℕ} {q₁ q₂ : Coord n} (h : IsOrthAdj q₁ q₂) :
    IsOrthAdj q₂ q₁ := by
  rcases h with ⟨hc, hr | hr⟩ | ⟨hr, hc | hc⟩
  · exact Or.inl ⟨hc.symm, Or.inr hr⟩
  · exact Or.inl ⟨hc.symm, Or.inl hr⟩
  · exact Or.inr ⟨hr.symm, Or.inr hc⟩
  · exact Or.inr ⟨hr.symm, Or.inl hc⟩

theorem isOrthAdj_irrefl {n : ℕ} (q : Coord n) : ¬ IsOrthAdj q q := by
  intro h
  rcases h with ⟨_, hr | hr⟩ | ⟨_, hc | hc⟩ <;> omega

/-! ### Named Coordinates on the $3 \times 3$ Board -/

/-- Square $a1 = (0, 0)$ on the $3 \times 3$ board. -/
def sq_a1 : Coord 3 := (⟨0, by decide⟩, ⟨0, by decide⟩)
/-- Square $a2 = (0, 1)$ on the $3 \times 3$ board. -/
def sq_a2 : Coord 3 := (⟨0, by decide⟩, ⟨1, by decide⟩)
/-- Square $a3 = (0, 2)$ on the $3 \times 3$ board. -/
def sq_a3 : Coord 3 := (⟨0, by decide⟩, ⟨2, by decide⟩)
/-- Square $b1 = (1, 0)$ on the $3 \times 3$ board. -/
def sq_b1 : Coord 3 := (⟨1, by decide⟩, ⟨0, by decide⟩)
/-- Square $b2 = (1, 1)$ on the $3 \times 3$ board (the center square). -/
def sq_b2 : Coord 3 := (⟨1, by decide⟩, ⟨1, by decide⟩)
/-- Square $b3 = (1, 2)$ on the $3 \times 3$ board. -/
def sq_b3 : Coord 3 := (⟨1, by decide⟩, ⟨2, by decide⟩)
/-- Square $c1 = (2, 0)$ on the $3 \times 3$ board. -/
def sq_c1 : Coord 3 := (⟨2, by decide⟩, ⟨0, by decide⟩)
/-- Square $c2 = (2, 1)$ on the $3 \times 3$ board. -/
def sq_c2 : Coord 3 := (⟨2, by decide⟩, ⟨1, by decide⟩)
/-- Square $c3 = (2, 2)$ on the $3 \times 3$ board. -/
def sq_c3 : Coord 3 := (⟨2, by decide⟩, ⟨2, by decide⟩)

/-! ## Towers (Stacks) and $n \times n$ Boards -/

/-- A tower (stack) of stones on a single square, ordered from top (head of the list) to bottom
(last element of the list). An empty square has stack `[]`. -/
abbrev Stack : Type := List Piece

/-- An $n \times n$ Tak board assigns a tower `Stack` to each coordinate `Coord n`. -/
abbrev Board (n : ℕ) : Type := Coord n → Stack

/-- The empty $n \times n$ board with no stones placed. -/
def emptyBoard (n : ℕ) : Board n := fun _ => []

@[simp]
theorem emptyBoard_apply (n : ℕ) (q : Coord n) : emptyBoard n q = [] := rfl

/-- The top piece of the tower on square `q`, if non-empty. -/
def topPiece {n : ℕ} (b : Board n) (q : Coord n) : Option Piece :=
  (b q).head?

/-- Player `p` controls the tower on square `q` iff `q` is non-empty and its top stone belongs to
`p` (Section 2, paragraph 5). -/
def controlsSquare {n : ℕ} (b : Board n) (p : Player) (q : Coord n) : Bool :=
  match b q with
  | pc :: _ => pc.owner == p
  | [] => false

/-- Square `q` counts toward a road for player `p` iff its top stone belongs to `p` and is a road
stone (`flat` or `capstone`; standing stones do not count as part of a road). -/
def isRoadSquare {n : ℕ} (b : Board n) (p : Player) (q : Coord n) : Bool :=
  match b q with
  | pc :: _ => (pc.owner == p) && pc.kind.isRoadStone
  | [] => false

/-- Square `q` counts toward a flat-stone tiebreaker victory for player `p` iff its top stone
belongs to `p` and is a `flat` stone (Section 2, paragraph 3). -/
def isFlatControlled {n : ℕ} (b : Board n) (p : Player) (q : Coord n) : Bool :=
  match b q with
  | pc :: _ => (pc.owner == p) && (pc.kind == .flat)
  | [] => false

/-- A tower on square `q` is a *tall tower* if its height exceeds the board's carry limit $n$
(Section 2, line 231). -/
def IsTallTower {n : ℕ} (b : Board n) (q : Coord n) : Prop :=
  n < (b q).length

/-! ## Road Victory and Flat-Stone Victory Conditions -/

/-- A list of squares forms a road chain for player `p` on board `b` if every square in the list is
controlled by a road stone of `p` and consecutive squares are orthogonally adjacent. -/
def IsRoadChain {n : ℕ} (b : Board n) (p : Player) (path : List (Coord n)) : Prop :=
  (∀ q ∈ path, isRoadSquare b p q = true) ∧ path.IsChain IsOrthAdj

instance {n : ℕ} (b : Board n) (p : Player) (path : List (Coord n)) :
    Decidable (IsRoadChain b p path) :=
  inferInstanceAs (Decidable ((∀ q ∈ path, _) ∧ _))

/-- Player `p` has a North–South road on board `b` if there is a duplicate-free road chain starting
on the South edge (`row = 0`) and ending on the North edge (`row = n - 1`). -/
def HasNorthSouthRoad {n : ℕ} (b : Board n) (p : Player) : Prop :=
  ∃ path : List (Coord n),
    path.Nodup ∧ IsRoadChain b p path ∧
    (∃ q₀ ∈ path, q₀.2.1 = 0) ∧ (∃ q₁ ∈ path, q₁.2.1 + 1 = n)

/-- Player `p` has an East–West road on board `b` if there is a duplicate-free road chain starting
on the West edge (`col = 0`) and ending on the East edge (`col = n - 1`). -/
def HasEastWestRoad {n : ℕ} (b : Board n) (p : Player) : Prop :=
  ∃ path : List (Coord n),
    path.Nodup ∧ IsRoadChain b p path ∧
    (∃ q₀ ∈ path, q₀.1.1 = 0) ∧ (∃ q₁ ∈ path, q₁.1.1 + 1 = n)

/-- Player `p` has a winning road on board `b` if `p` has either a North–South road or an
East–West road (Section 2, paragraph 2). -/
def HasRoad {n : ℕ} (b : Board n) (p : Player) : Prop :=
  HasNorthSouthRoad b p ∨ HasEastWestRoad b p

/-- Number of squares on board `b` controlled by a flat stone of player `p`. -/
def flatCount {n : ℕ} (b : Board n) (p : Player) : ℕ :=
  (Finset.univ.filter (fun q : Coord n => isFlatControlled b p q = true)).card

/-- All squares of the $n \times n$ board are occupied (no empty squares remain). -/
def IsBoardFull {n : ℕ} (b : Board n) : Prop :=
  ∀ q : Coord n, b q ≠ []

instance {n : ℕ} (b : Board n) : Decidable (IsBoardFull b) :=
  Fintype.decidableForallFintype

/-- Player `p` achieves a full-board flat-stone victory on board `b` if neither player has a road,
there are no empty squares, and `p` controls strictly more squares with flat stones than
`p.opponent` (Section 2, paragraph 3). -/
def HasFlatWin {n : ℕ} (b : Board n) (p : Player) : Prop :=
  ¬ HasRoad b .white ∧ ¬ HasRoad b .black ∧
  IsBoardFull b ∧ flatCount b p.opponent < flatCount b p

/-- Player `p` is in a winning position on board `b` either by forming a road or by a full-board
flat-stone count victory. -/
def IsWin {n : ℕ} (b : Board n) (p : Player) : Prop :=
  HasRoad b p ∨ HasFlatWin b p

/-! ## Moves, Tower Slides, and Algebraic Move Execution -/

/-- A move on an $n \times n$ Tak board (Sections 2–3):
* `place q k`: place a stone of kind `k` on empty square `q`.
* `slide q d drops`: pick up `drops.sum` stones from the top of square `q` and move in direction
  `d`, leaving `drops[i]` stones from the bottom of the carried substack on the `(i + 1)`-th
  square in direction `d`. -/
inductive Move (n : ℕ) : Type where
  | place (q : Coord n) (k : StoneKind) : Move n
  | slide (q : Coord n) (d : Direction) (drops : List ℕ) : Move n
  deriving DecidableEq, Repr

/-- Drop `c` stones from the bottom of a carried tower `carried` onto a destination tower `dest`,
including the capstone-flattening rule: if a single capstone (`carried = [⟨owner, .capstone⟩]`,
`c = 1`) lands on a standing stone (`⟨owner₂, .standing⟩ :: rest`), the standing stone is
flattened into a flat stone (`⟨owner, .capstone⟩ :: ⟨owner₂, .flat⟩ :: rest`). -/
def dropOntoStack (carried : Stack) (c : ℕ) (dest : Stack) : Stack :=
  let dropped := carried.drop (carried.length - c)
  match dropped, dest with
  | [⟨p, .capstone⟩], ⟨p₂, .standing⟩ :: rest =>
    ⟨p, .capstone⟩ :: ⟨p₂, .flat⟩ :: rest
  | _, _ => dropped ++ dest

/-- Whether a carried substack `carried` can legally drop `c` stones onto destination stack `dest`
as the final step (`isLast = true`) or an intermediate step (`isLast = false`).
Ordinary stones can only move onto empty squares or flat stones; a capstone moving alone onto the
final square may also flatten a standing stone (Section 2, paragraphs 3–4). -/
def canDropOnto (carried : Stack) (c : ℕ) (dest : Stack) (isLast : Bool) : Bool :=
  match dest with
  | [] => true
  | ⟨_, .flat⟩ :: _ => true
  | ⟨_, .standing⟩ :: _ =>
    isLast && (c == 1) && (carried.length == 1) &&
    match carried with
    | [⟨_, .capstone⟩] => true
    | _ => false
  | ⟨_, .capstone⟩ :: _ => false

/-- Check whether sliding `carried` from `q` in direction `d` with drop counts `drops` visits only
in-bounds squares and every drop is legal on the current board `b`. -/
def canSlideSteps {n : ℕ} (b : Board n) (q : Coord n) (d : Direction)
    (carried : Stack) : List ℕ → ℕ → Bool
  | [], _ => true
  | [c], step =>
    match stepCoord q d step with
    | none => false
    | some target =>
      (0 < c) && (c == carried.length) && canDropOnto carried c (b target) true
  | c :: cs, step =>
    match stepCoord q d step with
    | none => false
    | some target =>
      (0 < c) && (c < carried.length) && canDropOnto carried c (b target) false &&
      canSlideSteps b q d (carried.take (carried.length - c)) cs (step + 1)

/-- Execute the successive stone drops of a tower slide along direction `d`. -/
def applySlideSteps {n : ℕ} (b : Board n) (q : Coord n) (d : Direction)
    (carried : Stack) : List ℕ → ℕ → Board n
  | [], _ => b
  | c :: cs, step =>
    match stepCoord q d step with
    | none => b
    | some target =>
      let b' := Function.update b target (dropOntoStack carried c (b target))
      applySlideSteps b' q d (carried.take (carried.length - c)) cs (step + 1)

/-- Whether move `m : Move n` is legal for player `p` on board `b` (Section 2):
* Placing a stone requires the target square `q` to be empty (`b q = []`). (On boards of size
  $n \le 4$, capstones are not used; `allowCapstones` defaults to `5 ≤ n`).
* Moving a tower requires `p` to control `q`, the drop list `drops` to be non-empty with positive
  entries summing to $k \in [1, \min(n, |b(q)|)]$, and each square along direction `d` to be in
  bounds and unblocked. -/
def isLegalMove {n : ℕ} (b : Board n) (p : Player) (m : Move n) : Bool :=
  match m with
  | .place q k =>
    (b q).isEmpty && (k != .capstone || decide (5 ≤ n))
  | .slide q d drops =>
    let total := drops.sum
    controlsSquare b p q &&
    !drops.isEmpty &&
    decide (1 ≤ total ∧ total ≤ min n (b q).length) &&
    canSlideSteps b q d ((b q).take total) drops 1

/-- Apply a move `m : Move n` by player `p` to board `b`. -/
def applyMove {n : ℕ} (b : Board n) (p : Player) (m : Move n) : Board n :=
  match m with
  | .place q k =>
    Function.update b q [⟨p, k⟩]
  | .slide q d drops =>
    let total := drops.sum
    let carried := (b q).take total
    let bRemoved := Function.update b q ((b q).drop total)
    applySlideSteps bRemoved q d carried drops 1

/-! ## Section 3 Worked Example: `c2>231` on a $6 \times 6$ Grid -/

/-- Square $c2 = (2, 1)$ on a $6 \times 6$ board (Section 3, line 256). -/
def sq6_c2 : Coord 6 := (⟨2, by decide⟩, ⟨1, by decide⟩)
/-- Square $d2 = (3, 1)$ on a $6 \times 6$ board. -/
def sq6_d2 : Coord 6 := (⟨3, by decide⟩, ⟨1, by decide⟩)
/-- Square $e2 = (4, 1)$ on a $6 \times 6$ board. -/
def sq6_e2 : Coord 6 := (⟨4, by decide⟩, ⟨1, by decide⟩)
/-- Square $f2 = (5, 1)$ on a $6 \times 6$ board. -/
def sq6_f2 : Coord 6 := (⟨5, by decide⟩, ⟨1, by decide⟩)

/-- The move `c2>231` from Section 3 (line 256): take the top $2 + 3 + 1 = 6$ stones from $c2$ and
move East (`>`), dropping the bottom $2$ on $d2$, the next $3$ on $e2$, and the topmost $1$ on
$f2$. -/
def move_c2_east_231 : Move 6 :=
  .slide sq6_c2 .east [2, 3, 1]

/-- Sample $6 \times 6$ board with a 7-stone tower `[p₁, p₂, p₃, p₄, p₅, p₆, p₇]` (top to bottom)
at $c2$ controlled by White (`p₁ = wfPiece`). -/
def exampleBoard6 (p₂ p₃ p₄ p₅ p₆ p₇ : Piece) : Board 6 :=
  Function.update (emptyBoard 6) sq6_c2 [wfPiece, p₂, p₃, p₄, p₅, p₆, p₇]

/-- Verification of the Section 3 example (line 256): `c2>231` is legal on a $6 \times 6$ grid when
$c2$ holds a White-controlled tower of height $\ge 6$, leaves the bottom stone `p₇` at $c2$, places
the bottom $2$ carried stones `[p₅, p₆]` on $d2$, the next $3$ carried stones `[p₂, p₃, p₄]` on
$e2$, and the topmost stone `[wfPiece]` on $f2$. -/
theorem section3_c2_east_231_spec (p₂ p₃ p₄ p₅ p₆ p₇ : Piece) :
    let b := exampleBoard6 p₂ p₃ p₄ p₅ p₆ p₇
    isLegalMove b .white move_c2_east_231 = true ∧
    applyMove b .white move_c2_east_231 sq6_c2 = [p₇] ∧
    applyMove b .white move_c2_east_231 sq6_d2 = [p₅, p₆] ∧
    applyMove b .white move_c2_east_231 sq6_e2 = [p₂, p₃, p₄] ∧
    applyMove b .white move_c2_east_231 sq6_f2 = [wfPiece] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp [applyMove, exampleBoard6, move_c2_east_231, applySlideSteps, stepCoord,
      dropOntoStack, Function.update, sq6_c2, sq6_d2, sq6_e2, sq6_f2]

/-! ## Definitional API Lemmas -/

theorem IsOrthAdj_def {n : ℕ} (q₁ q₂ : Coord n) :
    IsOrthAdj q₁ q₂ ↔
      (q₁.1 = q₂.1 ∧ (q₁.2.1 + 1 = q₂.2.1 ∨ q₂.2.1 + 1 = q₁.2.1)) ∨
      (q₁.2 = q₂.2 ∧ (q₁.1.1 + 1 = q₂.1.1 ∨ q₂.1.1 + 1 = q₁.1.1)) := Iff.rfl

theorem isRoadSquare_def {n : ℕ} (b : Board n) (p : Player) (q : Coord n) :
    isRoadSquare b p q =
      match b q with
      | pc :: _ => (pc.owner == p) && pc.kind.isRoadStone
      | [] => false := rfl

theorem isFlatControlled_def {n : ℕ} (b : Board n) (p : Player) (q : Coord n) :
    isFlatControlled b p q =
      match b q with
      | pc :: _ => (pc.owner == p) && (pc.kind == .flat)
      | [] => false := rfl

theorem controlsSquare_def {n : ℕ} (b : Board n) (p : Player) (q : Coord n) :
    controlsSquare b p q =
      match b q with
      | pc :: _ => pc.owner == p
      | [] => false := rfl

theorem flatCount_def {n : ℕ} (b : Board n) (p : Player) :
    flatCount b p =
      (Finset.univ.filter (fun q : Coord n => isFlatControlled b p q = true)).card := rfl

theorem HasRoad_def {n : ℕ} (b : Board n) (p : Player) :
    HasRoad b p ↔ HasNorthSouthRoad b p ∨ HasEastWestRoad b p := Iff.rfl

theorem HasFlatWin_def {n : ℕ} (b : Board n) (p : Player) :
    HasFlatWin b p ↔
      ¬ HasRoad b .white ∧ ¬ HasRoad b .black ∧
      IsBoardFull b ∧ flatCount b p.opponent < flatCount b p := Iff.rfl

theorem IsWin_def {n : ℕ} (b : Board n) (p : Player) :
    IsWin b p ↔ HasRoad b p ∨ HasFlatWin b p := Iff.rfl

theorem isLegalMove_place {n : ℕ} (b : Board n) (p : Player) (q : Coord n) (k : StoneKind) :
    isLegalMove b p (.place q k) = ((b q).isEmpty && (k != .capstone || decide (5 ≤ n))) := rfl

theorem isLegalMove_slide {n : ℕ} (b : Board n) (p : Player) (q : Coord n) (d : Direction)
    (drops : List ℕ) :
    isLegalMove b p (.slide q d drops) =
      (controlsSquare b p q &&
        !drops.isEmpty &&
        decide (1 ≤ drops.sum ∧ drops.sum ≤ min n (b q).length) &&
        canSlideSteps b q d ((b q).take drops.sum) drops 1) := rfl

theorem applyMove_place {n : ℕ} (b : Board n) (p : Player) (q : Coord n) (k : StoneKind) :
    applyMove b p (.place q k) = Function.update b q [⟨p, k⟩] := rfl

theorem applyMove_slide {n : ℕ} (b : Board n) (p : Player) (q : Coord n) (d : Direction)
    (drops : List ℕ) :
    applyMove b p (.slide q d drops) =
      applySlideSteps (Function.update b q ((b q).drop drops.sum)) q d
        ((b q).take drops.sum) drops 1 := rfl

theorem canSlideSteps_nil {n : ℕ} (b : Board n) (q : Coord n) (d : Direction)
    (carried : Stack) (step : ℕ) :
    canSlideSteps b q d carried [] step = true := rfl

theorem canSlideSteps_singleton {n : ℕ} (b : Board n) (q : Coord n) (d : Direction)
    (carried : Stack) (c step : ℕ) :
    canSlideSteps b q d carried [c] step =
      match stepCoord q d step with
      | none => false
      | some target =>
        (0 < c) && (c == carried.length) && canDropOnto carried c (b target) true := rfl

theorem canSlideSteps_cons_cons {n : ℕ} (b : Board n) (q : Coord n) (d : Direction)
    (carried : Stack) (c₁ c₂ : ℕ) (cs : List ℕ) (step : ℕ) :
    canSlideSteps b q d carried (c₁ :: c₂ :: cs) step =
      match stepCoord q d step with
      | none => false
      | some target =>
        (0 < c₁) && (c₁ < carried.length) && canDropOnto carried c₁ (b target) false &&
        canSlideSteps b q d (carried.take (carried.length - c₁)) (c₂ :: cs) (step + 1) := rfl

theorem applySlideSteps_nil {n : ℕ} (b : Board n) (q : Coord n) (d : Direction)
    (carried : Stack) (step : ℕ) :
    applySlideSteps b q d carried [] step = b := rfl

theorem applySlideSteps_cons {n : ℕ} (b : Board n) (q : Coord n) (d : Direction)
    (carried : Stack) (c : ℕ) (cs : List ℕ) (step : ℕ) :
    applySlideSteps b q d carried (c :: cs) step =
      match stepCoord q d step with
      | none => b
      | some target =>
        applySlideSteps (Function.update b target (dropOntoStack carried c (b target)))
          q d (carried.take (carried.length - c)) cs (step + 1) := rfl

theorem dropOntoStack_def (carried : Stack) (c : ℕ) (dest : Stack) :
    dropOntoStack carried c dest =
      let dropped := carried.drop (carried.length - c)
      match dropped, dest with
      | [⟨p, .capstone⟩], ⟨p₂, .standing⟩ :: rest =>
        ⟨p, .capstone⟩ :: ⟨p₂, .flat⟩ :: rest
      | _, _ => dropped ++ dest := rfl

theorem canDropOnto_def (carried : Stack) (c : ℕ) (dest : Stack) (isLast : Bool) :
    canDropOnto carried c dest isLast =
      match dest with
      | [] => true
      | ⟨_, .flat⟩ :: _ => true
      | ⟨_, .standing⟩ :: _ =>
        isLast && (c == 1) && (carried.length == 1) &&
        match carried with
        | [⟨_, .capstone⟩] => true
        | _ => false
      | ⟨_, .capstone⟩ :: _ => false := rfl

theorem stepCoord_def {n : ℕ} (q : Coord n) (d : Direction) (k : ℕ) :
    stepCoord q d k =
      match d with
      | .north => if h : q.2.1 + k < n then some (q.1, ⟨q.2.1 + k, h⟩) else none
      | .south =>
        if k ≤ q.2.1 then some (q.1, ⟨q.2.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.2.2⟩)
        else none
      | .east => if h : q.1.1 + k < n then some (⟨q.1.1 + k, h⟩, q.2) else none
      | .west =>
        if k ≤ q.1.1 then some (⟨q.1.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) q.1.2⟩, q.2)
        else none := rfl

end Papers.arxiv_2509_05844

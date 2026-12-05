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

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2509_05844.Defs

/-!
# The $3 \times 3$ Board Carrier, $D_4$ Symmetries, and Opening Reduction

This module formalizes the $3 \times 3$ Tak board representation `Board3`, its equivalence to the
general grid carrier `Board 3`, the action of the dihedral symmetry group $D_4$ of the $3 \times 3$
square (`BoardSym`), the 7 canonical post-Turn-2 game positions (Games 1–4 from Section 4 and
Games A–C from the Appendix), and the reduction of all $9 \times 8 = 72$ valid two-stone initial
positions to those 7 canonical games up to $D_4$ board symmetry.
-/

@[expose] public section

namespace Papers.arxiv_2509_05844

/-! ## Explicit 9-Square $3 \times 3$ Board Carrier `Board3` -/

/-- The 9 squares of a $3 \times 3$ Tak board (Figure 1 & Section 3):
columns $a, b, c$ (West to East) and rows $1, 2, 3$ (South to North). -/
inductive Sq3 : Type where
  | a1 | a2 | a3
  | b1 | b2 | b3
  | c1 | c2 | c3
  deriving DecidableEq, Repr, Inhabited

/-- Fast proof-free boolean equality on `Sq3`. -/
def Sq3.fastEq : Sq3 → Sq3 → Bool
  | .a1, .a1 | .a2, .a2 | .a3, .a3
  | .b1, .b1 | .b2, .b2 | .b3, .b3
  | .c1, .c1 | .c2, .c2 | .c3, .c3 => true
  | _, _ => false

/-- All 9 squares of the $3 \times 3$ board in canonical order. -/
def allSq3 : List Sq3 :=
  [.a1, .a2, .a3, .b1, .b2, .b3, .c1, .c2, .c3]

instance : Fintype Sq3 where
  elems := ⟨allSq3, by decide⟩
  complete := by intro q; cases q <;> decide

/-- Conversion from `Sq3` to `Coord 3 = Fin 3 × Fin 3`. -/
def Sq3.toCoord : Sq3 → Coord 3
  | .a1 => sq_a1 | .a2 => sq_a2 | .a3 => sq_a3
  | .b1 => sq_b1 | .b2 => sq_b2 | .b3 => sq_b3
  | .c1 => sq_c1 | .c2 => sq_c2 | .c3 => sq_c3

/-- Conversion from `Coord 3 = Fin 3 × Fin 3` to `Sq3`. -/
def Sq3.ofCoord (q : Coord 3) : Sq3 :=
  match q.1.1, q.2.1 with
  | 0, 0 => .a1 | 0, 1 => .a2 | 0, _ => .a3
  | 1, 0 => .b1 | 1, 1 => .b2 | 1, _ => .b3
  | _, 0 => .c1 | _, 1 => .c2 | _, _ => .c3

/-- Equivalence between `Sq3` and `Coord 3 = Fin 3 × Fin 3`. -/
def sq3EquivCoord : Sq3 ≃ Coord 3 where
  toFun := Sq3.toCoord
  invFun := Sq3.ofCoord
  left_inv := by decide
  right_inv := by decide

/-- Step 1 square from `q : Sq3` in orthogonal direction `d` on the $3 \times 3$ board. -/
def stepSq1 (q : Sq3) (d : Direction) : Option Sq3 :=
  match q, d with
  | .a1, .north => some .a2 | .a1, .east => some .b1
  | .a2, .north => some .a3 | .a2, .south => some .a1 | .a2, .east => some .b2
  | .a3, .south => some .a2 | .a3, .east => some .b3
  | .b1, .north => some .b2 | .b1, .east => some .c1 | .b1, .west => some .a1
  | .b2, .north => some .b3 | .b2, .south => some .b1
  | .b2, .east  => some .c2 | .b2, .west  => some .a2
  | .b3, .south => some .b2 | .b3, .east => some .c3 | .b3, .west => some .a3
  | .c1, .north => some .c2 | .c1, .west => some .b1
  | .c2, .north => some .c3 | .c2, .south => some .c1 | .c2, .west => some .b2
  | .c3, .south => some .c2 | .c3, .west => some .b3
  | _, _ => none

/-- Step `k` squares from `q : Sq3` in orthogonal direction `d`. -/
def stepSq3 (q : Sq3) (d : Direction) : ℕ → Option Sq3
  | 0 => some q
  | 1 => stepSq1 q d
  | 2 => (stepSq1 q d).bind (fun q₁ => stepSq1 q₁ d)
  | _ => none

/-- Orthogonal adjacency of two squares on the $3 \times 3$ board. -/
def isOrthAdj3 (q₁ q₂ : Sq3) : Bool :=
  decide (IsOrthAdj q₁.toCoord q₂.toCoord)

/-- Explicit 9-cell representation of a $3 \times 3$ Tak board, enabling fast kernel reduction
without nested `Function.update` closures. -/
structure Board3 : Type where
  /-- Tower at square $a1$. -/ a1 : Stack := []
  /-- Tower at square $a2$. -/ a2 : Stack := []
  /-- Tower at square $a3$. -/ a3 : Stack := []
  /-- Tower at square $b1$. -/ b1 : Stack := []
  /-- Tower at square $b2$. -/ b2 : Stack := []
  /-- Tower at square $b3$. -/ b3 : Stack := []
  /-- Tower at square $c1$. -/ c1 : Stack := []
  /-- Tower at square $c2$. -/ c2 : Stack := []
  /-- Tower at square $c3$. -/ c3 : Stack := []
  deriving DecidableEq, Repr, Inhabited

/-- Look up the stack at square `q : Sq3` on `b : Board3`. -/
def Board3.get (b : Board3) : Sq3 → Stack
  | .a1 => b.a1 | .a2 => b.a2 | .a3 => b.a3
  | .b1 => b.b1 | .b2 => b.b2 | .b3 => b.b3
  | .c1 => b.c1 | .c2 => b.c2 | .c3 => b.c3

/-- Update the stack at square `q : Sq3` on `b : Board3`. -/
def Board3.set (b : Board3) (q : Sq3) (s : Stack) : Board3 :=
  match q with
  | .a1 => { b with a1 := s } | .a2 => { b with a2 := s } | .a3 => { b with a3 := s }
  | .b1 => { b with b1 := s } | .b2 => { b with b2 := s } | .b3 => { b with b3 := s }
  | .c1 => { b with c1 := s } | .c2 => { b with c2 := s } | .c3 => { b with c3 := s }

@[simp]
theorem Board3.get_set_self (b : Board3) (q : Sq3) (s : Stack) :
    (b.set q s).get q = s := by
  cases q <;> rfl

theorem Board3.get_set_ne (b : Board3) {q₁ q₂ : Sq3} (h : q₁ ≠ q₂) (s : Stack) :
    (b.set q₁ s).get q₂ = b.get q₂ := by
  cases q₁ <;> cases q₂ <;> first | contradiction | rfl

/-- Convert `Board3` to the canonical function representation `Board 3 = Coord 3 → Stack`. -/
def Board3.toBoard (b : Board3) : Board 3 :=
  fun q => b.get (Sq3.ofCoord q)

/-- Construct a `Board3` from `b : Board 3`. -/
def Board3.ofBoard (b : Board 3) : Board3 where
  a1 := b sq_a1
  a2 := b sq_a2
  a3 := b sq_a3
  b1 := b sq_b1
  b2 := b sq_b2
  b3 := b sq_b3
  c1 := b sq_c1
  c2 := b sq_c2
  c3 := b sq_c3

/-- Explicit equivalence between `Board3` and `Board 3`. -/
def board3Equiv : Board3 ≃ Board 3 where
  toFun := Board3.toBoard
  invFun := Board3.ofBoard
  left_inv b := by
    cases b
    rfl
  right_inv b := by
    funext q
    have hq : (Sq3.ofCoord q).toCoord = q := sq3EquivCoord.right_inv q
    rw [← hq]
    cases Sq3.ofCoord q <;> rfl

/-! ## Road and Victory Predicates on `Board3` -/

/-- Whether square `q : Sq3` is controlled by player `p` on `b : Board3`. -/
def Board3.controls (b : Board3) (p : Player) (q : Sq3) : Bool :=
  match b.get q, p with
  | ⟨.white, _⟩ :: _, .white => true
  | ⟨.black, _⟩ :: _, .black => true
  | _, _ => false

/-- Whether square `q : Sq3` is controlled by a road stone of player `p` on `b : Board3`. -/
def Board3.isRoadSq (b : Board3) (p : Player) (q : Sq3) : Bool :=
  match b.get q, p with
  | ⟨.white, .flat⟩ :: _, .white => true
  | ⟨.white, .capstone⟩ :: _, .white => true
  | ⟨.black, .flat⟩ :: _, .black => true
  | ⟨.black, .capstone⟩ :: _, .black => true
  | _, _ => false

/-- Whether square `q : Sq3` is controlled by a flat stone of player `p` on `b : Board3`. -/
def Board3.isFlatSq (b : Board3) (p : Player) (q : Sq3) : Bool :=
  match b.get q, p with
  | ⟨.white, .flat⟩ :: _, .white => true
  | ⟨.black, .flat⟩ :: _, .black => true
  | _, _ => false

/-- Orthogonal neighbors of each square on the $3 \times 3$ board. -/
def Sq3.neighbors : Sq3 → List Sq3
  | .a1 => [.a2, .b1]
  | .a2 => [.a1, .a3, .b2]
  | .a3 => [.a2, .b3]
  | .b1 => [.a1, .b2, .c1]
  | .b2 => [.a2, .b1, .b3, .c2]
  | .b3 => [.a3, .b2, .c3]
  | .c1 => [.b1, .c2]
  | .c2 => [.b2, .c1, .c3]
  | .c3 => [.b3, .c2]

theorem Sq3.mem_neighbors_iff (q₁ q₂ : Sq3) :
    q₂ ∈ q₁.neighbors ↔ isOrthAdj3 q₁ q₂ = true := by
  revert q₁ q₂
  decide

/-- Executable North–South road check on a $3 \times 3$ board: checks whether a road-controlled
component of player `p` connects the South edge ($\{a1, b1, c1\}$) to the North edge
($\{a3, b3, c3\}$). -/
def Board3.hasNorthSouthRoad (b : Board3) (p : Player) : Bool :=
  let a1 := b.isRoadSq p .a1; let a2 := b.isRoadSq p .a2; let a3 := b.isRoadSq p .a3
  let b1 := b.isRoadSq p .b1; let b2 := b.isRoadSq p .b2; let b3 := b.isRoadSq p .b3
  let c1 := b.isRoadSq p .c1; let c2 := b.isRoadSq p .c2; let c3 := b.isRoadSq p .c3
  (a1 && a2 && a3) ||
  (b1 && b2 && b3) ||
  (c1 && c2 && c3) ||
  (a2 && b2 && ((a1 && b3) || (b1 && a3))) ||
  (b2 && c2 && ((b1 && c3) || (c1 && b3))) ||
  (a2 && b2 && c2 && ((a1 && c3) || (c1 && a3)))

/-- Executable East–West road check on a $3 \times 3$ board: checks whether a road-controlled
component of player `p` connects the West edge ($\{a1, a2, a3\}$) to the East edge
($\{c1, c2, c3\}$). -/
def Board3.hasEastWestRoad (b : Board3) (p : Player) : Bool :=
  let a1 := b.isRoadSq p .a1; let a2 := b.isRoadSq p .a2; let a3 := b.isRoadSq p .a3
  let b1 := b.isRoadSq p .b1; let b2 := b.isRoadSq p .b2; let b3 := b.isRoadSq p .b3
  let c1 := b.isRoadSq p .c1; let c2 := b.isRoadSq p .c2; let c3 := b.isRoadSq p .c3
  (a1 && b1 && c1) ||
  (a2 && b2 && c2) ||
  (a3 && b3 && c3) ||
  (b1 && b2 && ((a1 && c2) || (a2 && c1))) ||
  (b2 && b3 && ((a2 && c3) || (a3 && c2))) ||
  (b1 && b2 && b3 && ((a1 && c3) || (a3 && c1)))

/-- Whether player `p` has a winning road (North–South or East–West) on `b : Board3`. -/
def Board3.hasRoad (b : Board3) (p : Player) : Bool :=
  b.hasNorthSouthRoad p || b.hasEastWestRoad p

/-- Whether all 9 squares of `b : Board3` are non-empty. -/
def Board3.isFull (b : Board3) : Bool :=
  !b.a1.isEmpty && !b.a2.isEmpty && !b.a3.isEmpty &&
  !b.b1.isEmpty && !b.b2.isEmpty && !b.b3.isEmpty &&
  !b.c1.isEmpty && !b.c2.isEmpty && !b.c3.isEmpty

/-- Count of squares on `b : Board3` controlled by a flat stone of player `p`. -/
def Board3.flatCount (b : Board3) (p : Player) : ℕ :=
  (if b.isFlatSq p .a1 then 1 else 0) +
  (if b.isFlatSq p .a2 then 1 else 0) +
  (if b.isFlatSq p .a3 then 1 else 0) +
  (if b.isFlatSq p .b1 then 1 else 0) +
  (if b.isFlatSq p .b2 then 1 else 0) +
  (if b.isFlatSq p .b3 then 1 else 0) +
  (if b.isFlatSq p .c1 then 1 else 0) +
  (if b.isFlatSq p .c2 then 1 else 0) +
  (if b.isFlatSq p .c3 then 1 else 0)

/-- Whether player `p` has won on `b : Board3`, either by completing a road or by controlling more
flat stones when the board is completely full and neither player has a road. -/
def Board3.isWin (b : Board3) (p : Player) : Bool :=
  if b.hasRoad p then true
  else if !b.isFull then false
  else if b.hasRoad .white || b.hasRoad .black then false
  else Nat.blt (b.flatCount p.opponent) (b.flatCount p)

/-! ## Moves on the $3 \times 3$ Board (`Move3`) -/

/-- The 7 valid integer compositions of $k \in \{1, 2, 3\}$ representing all possible stone-drop
patterns for a tower slide on a $3 \times 3$ board (Theorem 1 with $n = 3$:
$2^3 - 1 = 7$ patterns). -/
inductive DropPattern3 : Type where
  | d1 : DropPattern3
  | d2 : DropPattern3
  | d11 : DropPattern3
  | d3 : DropPattern3
  | d21 : DropPattern3
  | d12 : DropPattern3
  | d111 : DropPattern3
  deriving DecidableEq, Repr, Inhabited

/-- Fast proof-free boolean equality on `DropPattern3`. -/
def DropPattern3.fastEq : DropPattern3 → DropPattern3 → Bool
  | .d1, .d1 | .d2, .d2 | .d11, .d11 | .d3, .d3
  | .d21, .d21 | .d12, .d12 | .d111, .d111 => true
  | _, _ => false

/-- Convert `DropPattern3` to the concrete stone-drop list `List ℕ`. -/
def DropPattern3.toList : DropPattern3 → List ℕ
  | .d1 => [1]
  | .d2 => [2]
  | .d11 => [1, 1]
  | .d3 => [3]
  | .d21 => [2, 1]
  | .d12 => [1, 2]
  | .d111 => [1, 1, 1]

/-- Total number of carried stones for a `DropPattern3`. -/
def DropPattern3.total : DropPattern3 → ℕ
  | .d1 => 1
  | .d2 | .d11 => 2
  | .d3 | .d21 | .d12 | .d111 => 3

@[simp]
theorem DropPattern3.sum_toList (dp : DropPattern3) : dp.toList.sum = dp.total := by
  cases dp <;> rfl

/-- All 7 drop patterns on a $3 \times 3$ board. -/
def allDropPatterns3 : List DropPattern3 :=
  [.d1, .d2, .d11, .d3, .d21, .d12, .d111]

instance : Fintype DropPattern3 where
  elems := ⟨allDropPatterns3, by decide⟩
  complete := by intro dp; cases dp <;> decide

/-- A move on a $3 \times 3$ Tak board (no capstones exist for $n = 3$, Table 1):
* `place q isStanding`: place a flat stone (`isStanding = false`) or standing stone
  (`isStanding = true`) on empty square `q`.
* `slide q d dp`: slide `dp.total` stones from `q` in direction `d` according to `dp`. -/
inductive Move3 : Type where
  | place (q : Sq3) (isStanding : Bool := false) : Move3
  | slide (q : Sq3) (d : Direction) (dp : DropPattern3 := .d1) : Move3
  deriving DecidableEq, Repr, Inhabited

/-- Fast proof-free boolean equality on `Move3`. -/
def Move3.fastEq : Move3 → Move3 → Bool
  | .place q₁ s₁, .place q₂ s₂ => Sq3.fastEq q₁ q₂ && (s₁ == s₂)
  | .slide q₁ d₁ dp₁, .slide q₂ d₂ dp₂ =>
    Sq3.fastEq q₁ q₂ && Direction.fastEq d₁ d₂ && DropPattern3.fastEq dp₁ dp₂
  | _, _ => false

/-- Convert `Move3` to the general `Move 3` type. -/
def Move3.toMove : Move3 → Move 3
  | .place q false => .place q.toCoord .flat
  | .place q true => .place q.toCoord .standing
  | .slide q d dp => .slide q.toCoord d dp.toList

/-- Whether square `q` on `b : Board3` can be moved onto by an ordinary tower slide (i.e., `q` is
empty or topped by a flat stone). -/
def Board3.isStackable (b : Board3) (q : Sq3) : Bool :=
  match b.get q with
  | [] => true
  | ⟨_, .flat⟩ :: _ => true
  | _ => false

/-- Check whether a $3 \times 3$ move `m : Move3` is legal for player `p` on `b : Board3`. -/
def isLegalMove3 (b : Board3) (p : Player) : Move3 → Bool
  | .place q _ => (b.get q).isEmpty
  | .slide q d dp =>
    if !b.controls p q then false
    else
      let st := b.get q
      if Nat.blt st.length dp.total then false
      else
        match dp with
        | .d1 | .d2 | .d3 =>
          match stepSq1 q d with
          | some q₁ => b.isStackable q₁
          | none => false
        | .d11 | .d21 | .d12 =>
          match stepSq1 q d with
          | some q₁ =>
            match stepSq1 q₁ d with
            | some q₂ => b.isStackable q₁ && b.isStackable q₂
            | none => false
          | none => false
        | .d111 => false

/-- Apply a $3 \times 3$ move `m : Move3` for player `p` to `b : Board3`. -/
def applyMove3 (b : Board3) (p : Player) : Move3 → Board3
  | .place q false => b.set q [⟨p, .flat⟩]
  | .place q true => b.set q [⟨p, .standing⟩]
  | .slide q d dp =>
    let st := b.get q
    let k := dp.total
    let carried := st.take k
    let b₀ := b.set q (st.drop k)
    match dp with
    | .d1 | .d2 | .d3 =>
      match stepSq1 q d with
      | some q₁ => b₀.set q₁ (carried ++ b₀.get q₁)
      | none => b
    | .d11 | .d21 =>
      match stepSq1 q d with
      | some q₁ =>
        match stepSq1 q₁ d with
        | some q₂ =>
          let b₁ := b₀.set q₁ (carried.drop 1 ++ b₀.get q₁)
          b₁.set q₂ (carried.take 1 ++ b₁.get q₂)
        | none => b
      | none => b
    | .d12 =>
      match stepSq1 q d with
      | some q₁ =>
        match stepSq1 q₁ d with
        | some q₂ =>
          let b₁ := b₀.set q₁ (carried.drop 2 ++ b₀.get q₁)
          b₁.set q₂ (carried.take 2 ++ b₁.get q₂)
        | none => b
      | none => b
    | .d111 => b

/-- Push a legal 1-step `.d1` slide from `q` in direction `d` onto `acc`. -/
def addDirSlide1 (b : Board3) (q : Sq3) (d : Direction) (acc : List Move3) : List Move3 :=
  match stepSq1 q d with
  | none => acc
  | some q₁ => if b.isStackable q₁ then .slide q d .d1 :: acc else acc

/-- Push all legal 1-step and 2-step slides from `q` of height `hlen ≥ 2` in direction `d` onto
`acc`. -/
def addDirSlides (b : Board3) (q : Sq3) (hlen : ℕ) (d : Direction)
    (acc : List Move3) : List Move3 :=
  match stepSq1 q d with
  | none => acc
  | some q₁ =>
    if !b.isStackable q₁ then acc
    else
      let acc₁ := .slide q d .d1 :: .slide q d .d2 :: acc
      let acc₂ := if Nat.blt hlen 3 then acc₁ else .slide q d .d3 :: acc₁
      match stepSq1 q₁ d with
      | none => acc₂
      | some q₂ =>
        if !b.isStackable q₂ then acc₂
        else
          let acc₃ := .slide q d .d11 :: acc₂
          if Nat.blt hlen 3 then acc₃
          else .slide q d .d12 :: .slide q d .d21 :: acc₃

/-- Push all legal moves for player `p` originating at square `q : Sq3` onto `acc`. -/
def addSqMoves (b : Board3) (p : Player) (q : Sq3) (acc : List Move3) : List Move3 :=
  match b.get q with
  | [] => .place q false :: .place q true :: acc
  | [pc] =>
    if !Player.fastEq pc.owner p then acc
    else
      addDirSlide1 b q .north
        (addDirSlide1 b q .south
          (addDirSlide1 b q .east
            (addDirSlide1 b q .west acc)))
  | pc :: rest =>
    if !Player.fastEq pc.owner p then acc
    else
      let hlen := rest.length + 1
      addDirSlides b q hlen .north
        (addDirSlides b q hlen .south
          (addDirSlides b q hlen .east
            (addDirSlides b q hlen .west acc)))

/-- All legal moves for player `p` from board `b : Board3`, accumulated across the 9 squares
without intermediate list allocations or proof terms. -/
def legalMoves3 (b : Board3) (p : Player) : List Move3 :=
  addSqMoves b p .a1
    (addSqMoves b p .a2
      (addSqMoves b p .a3
        (addSqMoves b p .b1
          (addSqMoves b p .b2
            (addSqMoves b p .b3
              (addSqMoves b p .c1
                (addSqMoves b p .c2
                  (addSqMoves b p .c3 []))))))))

/-! ## Dihedral Group $D_4$ Symmetries of the $3 \times 3$ Board -/

/-- An element of the dihedral symmetry group $D_4$ of the $3 \times 3$ square, represented by
optional transposition across the main diagonal (`swapDiag`), horizontal reflection (`flipCol`), and
vertical reflection (`flipRow`). -/
structure BoardSym : Type where
  /-- Reflect across the main diagonal $(c, r) \mapsto (r, c)$. -/
  swapDiag : Bool := false
  /-- Reflect columns $a \leftrightarrow c$ after optional diagonal reflection. -/
  flipCol : Bool := false
  /-- Reflect rows $1 \leftrightarrow 3$ after optional diagonal reflection. -/
  flipRow : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- All 8 symmetries in $D_4$. -/
def allBoardSyms : List BoardSym :=
  [⟨false, false, false⟩, ⟨false, false, true⟩, ⟨false, true, false⟩, ⟨false, true, true⟩,
   ⟨true, false, false⟩,  ⟨true, false, true⟩,  ⟨true, true, false⟩,  ⟨true, true, true⟩]

instance : Fintype BoardSym where
  elems := ⟨allBoardSyms, by decide⟩
  complete := by intro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide

/-- Transpose a square across the main diagonal $a1$–$c3$. -/
def Sq3.transpose : Sq3 → Sq3
  | .a1 => .a1 | .a2 => .b1 | .a3 => .c1
  | .b1 => .a2 | .b2 => .b2 | .b3 => .c2
  | .c1 => .a3 | .c2 => .b3 | .c3 => .c3

/-- Reflect a square horizontally ($a \leftrightarrow c$). -/
def Sq3.flipH : Sq3 → Sq3
  | .a1 => .c1 | .a2 => .c2 | .a3 => .c3
  | .b1 => .b1 | .b2 => .b2 | .b3 => .b3
  | .c1 => .a1 | .c2 => .a2 | .c3 => .a3

/-- Reflect a square vertically ($1 \leftrightarrow 3$). -/
def Sq3.flipV : Sq3 → Sq3
  | .a1 => .a3 | .a2 => .a2 | .a3 => .a1
  | .b1 => .b3 | .b2 => .b2 | .b3 => .b1
  | .c1 => .c3 | .c2 => .c2 | .c3 => .c1

/-- Action of a symmetry `s : BoardSym` on a square `q : Sq3`. -/
def BoardSym.applySq (s : BoardSym) (q : Sq3) : Sq3 :=
  let q₁ := if s.swapDiag then q.transpose else q
  let q₂ := if s.flipCol then q₁.flipH else q₁
  if s.flipRow then q₂.flipV else q₂

/-- The inverse symmetry in $D_4$. -/
def BoardSym.inv (s : BoardSym) : BoardSym :=
  if s.swapDiag then
    ⟨true, s.flipRow, s.flipCol⟩
  else
    s

@[simp]
theorem BoardSym.applySq_inv (s : BoardSym) (q : Sq3) :
    s.applySq (s.inv.applySq q) = q := by
  revert s q
  decide

@[simp]
theorem BoardSym.inv_applySq (s : BoardSym) (q : Sq3) :
    s.inv.applySq (s.applySq q) = q := by
  revert s q
  decide

/-- Action of `s : BoardSym` on an orthogonal direction `d : Direction`. -/
def BoardSym.applyDir (s : BoardSym) (d : Direction) : Direction :=
  let d₁ :=
    if s.swapDiag then
      match d with
      | .north => .east | .east => .north | .south => .west | .west => .south
    else d
  let d₂ :=
    if s.flipCol then
      match d₁ with
      | .east => .west | .west => .east | x => x
    else d₁
  if s.flipRow then
    match d₂ with
    | .north => .south | .south => .north | x => x
  else d₂

@[simp]
theorem BoardSym.applyDir_inv (s : BoardSym) (d : Direction) :
    s.applyDir (s.inv.applyDir d) = d := by
  revert s d
  decide

@[simp]
theorem BoardSym.inv_applyDir (s : BoardSym) (d : Direction) :
    s.inv.applyDir (s.applyDir d) = d := by
  revert s d
  decide

/-- Action of `s : BoardSym` on a move `m : Move3`. -/
def BoardSym.applyMove (s : BoardSym) : Move3 → Move3
  | .place q st => .place (s.applySq q) st
  | .slide q d dp => .slide (s.applySq q) (s.applyDir d) dp

@[simp]
theorem BoardSym.applyMove_inv (s : BoardSym) (m : Move3) :
    s.applyMove (s.inv.applyMove m) = m := by
  cases m with
  | place q st => simp [BoardSym.applyMove]
  | slide q d dp => simp [BoardSym.applyMove]

@[simp]
theorem BoardSym.inv_applyMove (s : BoardSym) (m : Move3) :
    s.inv.applyMove (s.applyMove m) = m := by
  cases m with
  | place q st => simp [BoardSym.applyMove]
  | slide q d dp => simp [BoardSym.applyMove]

/-- Action of `s : BoardSym` on a $3 \times 3$ board `b : Board3`: the stack at square `q` of
`s.applyBoard b` is the stack at `s.inv.applySq q` of `b`. -/
def BoardSym.applyBoard (s : BoardSym) (b : Board3) : Board3 where
  a1 := b.get (s.inv.applySq .a1)
  a2 := b.get (s.inv.applySq .a2)
  a3 := b.get (s.inv.applySq .a3)
  b1 := b.get (s.inv.applySq .b1)
  b2 := b.get (s.inv.applySq .b2)
  b3 := b.get (s.inv.applySq .b3)
  c1 := b.get (s.inv.applySq .c1)
  c2 := b.get (s.inv.applySq .c2)
  c3 := b.get (s.inv.applySq .c3)

@[simp]
theorem BoardSym.get_applyBoard (s : BoardSym) (b : Board3) (q : Sq3) :
    (s.applyBoard b).get q = b.get (s.inv.applySq q) := by
  cases q <;> rfl

theorem BoardSym.get_applyBoard_applySq (s : BoardSym) (b : Board3) (q : Sq3) :
    (s.applyBoard b).get (s.applySq q) = b.get q := by
  rw [BoardSym.get_applyBoard, BoardSym.inv_applySq]

/-! ## The 7 Canonical Games (Section 4 Games 1–4 and Appendix Games A–C) -/

/-- Build a $3 \times 3$ board with a single Black flat stone at `qB` and White flat stones at
each square in `qWs`. -/
def mkInitialBoard3 (qB : Sq3) (qWs : List Sq3) : Board3 :=
  qWs.foldl (fun b q => b.set q [wfPiece]) (({} : Board3).set qB [bfPiece])

/-- **Game 1** (`arXiv:2509.05844v1`, Section 4, p. 4, lines 270–287 & 307):
Black flat stone at $b1$, White flat stones at $a1$ and $a2$ (`1. a1 b1, 2. a2`). -/
def game1Board : Board3 := mkInitialBoard3 .b1 [.a1, .a2]

/-- **Game 2** (`arXiv:2509.05844v1`, Section 4, p. 4, lines 289–307):
Black flat stone at $b2$ (center), White flat stones at $a3$ and $b3$ (`1. a3 b2, 2. b3`). -/
def game2Board : Board3 := mkInitialBoard3 .b2 [.a3, .b3]

/-- **Game 3** (`arXiv:2509.05844v1`, Section 4, p. 4, lines 312–329 & 350):
Black flat stone at $b1$, White flat stones at $b3$ and $c3$ (`1. c3 b1, 2. b3`). -/
def game3Board : Board3 := mkInitialBoard3 .b1 [.b3, .c3]

/-- **Game 4** (`arXiv:2509.05844v1`, Section 4, p. 4, lines 331–350):
Black flat stone at $b1$, White flat stones at $a2$ and $b2$ (`1. b2 b1, 2. a2`). -/
def game4Board : Board3 := mkInitialBoard3 .b1 [.a2, .b2]

/-- **Game A** (`arXiv:2509.05844v1`, Appendix, p. 8, lines 772–789 & 828):
Black flat stone at $a1$ (corner), White flat stones at $a2$ and $b2$ (`1. a1 a2, 2. b2`). -/
def gameABoard : Board3 := mkInitialBoard3 .a1 [.a2, .b2]

/-- **Game B** (`arXiv:2509.05844v1`, Appendix, p. 8, lines 791–808 & 828):
Black flat stone at $a1$ (corner), White flat stones at $a3$ and $b3$ (`1. a1 a3, 2. b3`). -/
def gameBBoard : Board3 := mkInitialBoard3 .a1 [.a3, .b3]

/-- **Game C** (`arXiv:2509.05844v1`, Appendix, p. 8, lines 810–828):
Black flat stone at $a1$ (corner), White flat stones at $a3$ and $c3$ (`1. a1 c3, 2. a3`). -/
def gameCBoard : Board3 := mkInitialBoard3 .a1 [.a3, .c3]

/-- The 7 canonical post-Turn-2 game positions studied in the paper (Games 1–4 in Section 4 and
Games A–C in the Appendix). -/
def sevenCanonicalGames : List Board3 :=
  [game1Board, game2Board, game3Board, game4Board, gameABoard, gameBBoard, gameCBoard]

/-- All 7 canonical game boards are pairwise inequivalent even under the full $D_4$ dihedral
symmetry group of the $3 \times 3$ board. -/
theorem sevenCanonicalGames_pairwise_inequivalent :
    sevenCanonicalGames.Pairwise (fun b₁ b₂ => ∀ s : BoardSym, s.applyBoard b₁ ≠ b₂) := by
  decide

/-- Exhaustive opening reduction theorem (Section 4, lines 265–353, and Appendix, lines 767–831):
For every pair of distinct starting squares `(qB, qW)` on the $3 \times 3$ board ($9 \times 8 = 72$
initial configurations with one Black flat stone at `qB` and one White flat stone at `qW`), White
has a legal flat-stone placement `qW2` on an empty square on Turn 2 such that the resulting 3-stone
board is $D_4$-symmetric to one of the 7 canonical games (`game1Board` through `game4Board` or
`gameABoard` through `gameCBoard`). -/
theorem initialPosition_reduces_to_sevenCanonicalGames (qB qW : Sq3) (hne : qB ≠ qW) :
    let b₀ := mkInitialBoard3 qB [qW]
    ∃ qW2 : Sq3,
      isLegalMove3 b₀ .white (.place qW2 false) = true ∧
      ∃ g ∈ sevenCanonicalGames, ∃ s : BoardSym,
        s.applyBoard g = applyMove3 b₀ .white (.place qW2 false) := by
  revert qB qW hne
  decide

/-! ## Definitional API Lemmas -/

@[simp] theorem Sq3.ofCoord_toCoord (q : Sq3) : Sq3.ofCoord q.toCoord = q := by
  cases q <;> rfl

@[simp] theorem Sq3.toCoord_ofCoord (q : Coord 3) : (Sq3.ofCoord q).toCoord = q := by
  revert q; decide

theorem Sq3.toCoord_row_eq_zero_iff (q : Sq3) :
    q.toCoord.2.1 = 0 ↔ q = .a1 ∨ q = .b1 ∨ q = .c1 := by
  cases q <;> decide

theorem Sq3.toCoord_row_eq_two_iff (q : Sq3) :
    q.toCoord.2.1 = 2 ↔ q = .a3 ∨ q = .b3 ∨ q = .c3 := by
  cases q <;> decide

theorem isOrthAdj3_def (q₁ q₂ : Sq3) :
    isOrthAdj3 q₁ q₂ = decide (IsOrthAdj q₁.toCoord q₂.toCoord) := rfl

@[ext]
theorem Board3.ext {b₁ b₂ : Board3} (h : ∀ q : Sq3, b₁.get q = b₂.get q) : b₁ = b₂ := by
  rcases b₁ with ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3⟩
  rcases b₂ with ⟨a1', a2', a3', b1', b2', b3', c1', c2', c3'⟩
  have h1 := h .a1; have h2 := h .a2; have h3 := h .a3
  have h4 := h .b1; have h5 := h .b2; have h6 := h .b3
  have h7 := h .c1; have h8 := h .c2; have h9 := h .c3
  simp only [Board3.get] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  subst_vars; rfl

@[simp] theorem Board3.toBoard_apply (b : Board3) (q : Coord 3) :
    b.toBoard q = b.get (Sq3.ofCoord q) := rfl

theorem Board3.toBoard_toCoord (b : Board3) (q : Sq3) :
    b.toBoard q.toCoord = b.get q := by
  rw [Board3.toBoard_apply, Sq3.ofCoord_toCoord]

theorem Board3.controls_def (b : Board3) (p : Player) (q : Sq3) :
    b.controls p q =
      match b.get q, p with
      | ⟨.white, _⟩ :: _, .white => true
      | ⟨.black, _⟩ :: _, .black => true
      | _, _ => false := rfl

theorem Board3.isRoadSq_def (b : Board3) (p : Player) (q : Sq3) :
    b.isRoadSq p q =
      match b.get q, p with
      | ⟨.white, .flat⟩ :: _, .white => true
      | ⟨.white, .capstone⟩ :: _, .white => true
      | ⟨.black, .flat⟩ :: _, .black => true
      | ⟨.black, .capstone⟩ :: _, .black => true
      | _, _ => false := rfl

theorem Board3.isFlatSq_def (b : Board3) (p : Player) (q : Sq3) :
    b.isFlatSq p q =
      match b.get q, p with
      | ⟨.white, .flat⟩ :: _, .white => true
      | ⟨.black, .flat⟩ :: _, .black => true
      | _, _ => false := rfl

theorem Board3.isStackable_def (b : Board3) (q : Sq3) :
    b.isStackable q =
      match b.get q with
      | [] => true
      | ⟨_, .flat⟩ :: _ => true
      | _ => false := rfl

theorem Board3.hasNorthSouthRoad_def (b : Board3) (p : Player) :
    b.hasNorthSouthRoad p =
      let a1 := b.isRoadSq p .a1; let a2 := b.isRoadSq p .a2; let a3 := b.isRoadSq p .a3
      let b1 := b.isRoadSq p .b1; let b2 := b.isRoadSq p .b2; let b3 := b.isRoadSq p .b3
      let c1 := b.isRoadSq p .c1; let c2 := b.isRoadSq p .c2; let c3 := b.isRoadSq p .c3
      (a1 && a2 && a3) || (b1 && b2 && b3) || (c1 && c2 && c3) ||
      (a2 && b2 && ((a1 && b3) || (b1 && a3))) ||
      (b2 && c2 && ((b1 && c3) || (c1 && b3))) ||
      (a2 && b2 && c2 && ((a1 && c3) || (c1 && a3))) := rfl

theorem Board3.hasEastWestRoad_def (b : Board3) (p : Player) :
    b.hasEastWestRoad p =
      let a1 := b.isRoadSq p .a1; let a2 := b.isRoadSq p .a2; let a3 := b.isRoadSq p .a3
      let b1 := b.isRoadSq p .b1; let b2 := b.isRoadSq p .b2; let b3 := b.isRoadSq p .b3
      let c1 := b.isRoadSq p .c1; let c2 := b.isRoadSq p .c2; let c3 := b.isRoadSq p .c3
      (a1 && b1 && c1) || (a2 && b2 && c2) || (a3 && b3 && c3) ||
      (b1 && b2 && ((a1 && c2) || (a2 && c1))) ||
      (b2 && b3 && ((a2 && c3) || (a3 && c2))) ||
      (b1 && b2 && b3 && ((a1 && c3) || (a3 && c1))) := rfl

theorem Board3.hasRoad_def (b : Board3) (p : Player) :
    b.hasRoad p = (b.hasNorthSouthRoad p || b.hasEastWestRoad p) := rfl

theorem Board3.isFull_def (b : Board3) :
    b.isFull =
      (!(b.get .a1).isEmpty && !(b.get .a2).isEmpty && !(b.get .a3).isEmpty &&
       !(b.get .b1).isEmpty && !(b.get .b2).isEmpty && !(b.get .b3).isEmpty &&
       !(b.get .c1).isEmpty && !(b.get .c2).isEmpty && !(b.get .c3).isEmpty) := rfl

theorem Board3.flatCount_def (b : Board3) (p : Player) :
    b.flatCount p =
      (if b.isFlatSq p .a1 then 1 else 0) + (if b.isFlatSq p .a2 then 1 else 0) +
      (if b.isFlatSq p .a3 then 1 else 0) + (if b.isFlatSq p .b1 then 1 else 0) +
      (if b.isFlatSq p .b2 then 1 else 0) + (if b.isFlatSq p .b3 then 1 else 0) +
      (if b.isFlatSq p .c1 then 1 else 0) + (if b.isFlatSq p .c2 then 1 else 0) +
      (if b.isFlatSq p .c3 then 1 else 0) := rfl

theorem Board3.isWin_def (b : Board3) (p : Player) :
    b.isWin p =
      if b.hasRoad p then true
      else if !b.isFull then false
      else if b.hasRoad .white || b.hasRoad .black then false
      else Nat.blt (b.flatCount p.opponent) (b.flatCount p) := rfl

@[simp] theorem DropPattern3.total_d1 : DropPattern3.d1.total = 1 := rfl
@[simp] theorem DropPattern3.total_d2 : DropPattern3.d2.total = 2 := rfl
@[simp] theorem DropPattern3.total_d11 : DropPattern3.d11.total = 2 := rfl
@[simp] theorem DropPattern3.total_d3 : DropPattern3.d3.total = 3 := rfl
@[simp] theorem DropPattern3.total_d21 : DropPattern3.d21.total = 3 := rfl
@[simp] theorem DropPattern3.total_d12 : DropPattern3.d12.total = 3 := rfl
@[simp] theorem DropPattern3.total_d111 : DropPattern3.d111.total = 3 := rfl

theorem isLegalMove3_place (b : Board3) (p : Player) (q : Sq3) (st : Bool) :
    isLegalMove3 b p (.place q st) = (b.get q).isEmpty := rfl

theorem isLegalMove3_slide (b : Board3) (p : Player) (q : Sq3) (d : Direction)
    (dp : DropPattern3) :
    isLegalMove3 b p (.slide q d dp) =
      if !b.controls p q then false
      else if Nat.blt (b.get q).length dp.total then false
      else
        match dp with
        | .d1 | .d2 | .d3 =>
          match stepSq1 q d with
          | some q₁ => b.isStackable q₁
          | none => false
        | .d11 | .d21 | .d12 =>
          match stepSq1 q d with
          | some q₁ =>
            match stepSq1 q₁ d with
            | some q₂ => b.isStackable q₁ && b.isStackable q₂
            | none => false
          | none => false
        | .d111 => false := rfl

theorem applyMove3_place_false (b : Board3) (p : Player) (q : Sq3) :
    applyMove3 b p (.place q false) = b.set q [⟨p, .flat⟩] := rfl

theorem applyMove3_place_true (b : Board3) (p : Player) (q : Sq3) :
    applyMove3 b p (.place q true) = b.set q [⟨p, .standing⟩] := rfl

theorem applyMove3_slide (b : Board3) (p : Player) (q : Sq3) (d : Direction)
    (dp : DropPattern3) :
    applyMove3 b p (.slide q d dp) =
      let st := b.get q
      let k := dp.total
      let carried := st.take k
      let b₀ := b.set q (st.drop k)
      match dp with
      | .d1 | .d2 | .d3 =>
        match stepSq1 q d with
        | some q₁ => b₀.set q₁ (carried ++ b₀.get q₁)
        | none => b
      | .d11 | .d21 =>
        match stepSq1 q d with
        | some q₁ =>
          match stepSq1 q₁ d with
          | some q₂ =>
            let b₁ := b₀.set q₁ (carried.drop 1 ++ b₀.get q₁)
            b₁.set q₂ (carried.take 1 ++ b₁.get q₂)
          | none => b
        | none => b
      | .d12 =>
        match stepSq1 q d with
        | some q₁ =>
          match stepSq1 q₁ d with
          | some q₂ =>
            let b₁ := b₀.set q₁ (carried.drop 2 ++ b₀.get q₁)
            b₁.set q₂ (carried.take 2 ++ b₁.get q₂)
          | none => b
        | none => b
      | .d111 => b := rfl

theorem addDirSlide1_def (b : Board3) (q : Sq3) (d : Direction) (acc : List Move3) :
    addDirSlide1 b q d acc =
      match stepSq1 q d with
      | none => acc
      | some q₁ => if b.isStackable q₁ then .slide q d .d1 :: acc else acc := rfl

theorem addDirSlides_def (b : Board3) (q : Sq3) (hlen : ℕ) (d : Direction) (acc : List Move3) :
    addDirSlides b q hlen d acc =
      match stepSq1 q d with
      | none => acc
      | some q₁ =>
        if !b.isStackable q₁ then acc
        else
          let acc₁ := .slide q d .d1 :: .slide q d .d2 :: acc
          let acc₂ := if Nat.blt hlen 3 then acc₁ else .slide q d .d3 :: acc₁
          match stepSq1 q₁ d with
          | none => acc₂
          | some q₂ =>
            if !b.isStackable q₂ then acc₂
            else
              let acc₃ := .slide q d .d11 :: acc₂
              if Nat.blt hlen 3 then acc₃
              else .slide q d .d12 :: .slide q d .d21 :: acc₃ := rfl

theorem addSqMoves_def (b : Board3) (p : Player) (q : Sq3) (acc : List Move3) :
    addSqMoves b p q acc =
      match b.get q with
      | [] => .place q false :: .place q true :: acc
      | [pc] =>
        if !Player.fastEq pc.owner p then acc
        else
          addDirSlide1 b q .north
            (addDirSlide1 b q .south
              (addDirSlide1 b q .east
                (addDirSlide1 b q .west acc)))
      | pc :: rest =>
        if !Player.fastEq pc.owner p then acc
        else
          let hlen := rest.length + 1
          addDirSlides b q hlen .north
            (addDirSlides b q hlen .south
              (addDirSlides b q hlen .east
                (addDirSlides b q hlen .west acc))) := rfl

theorem legalMoves3_def (b : Board3) (p : Player) :
    legalMoves3 b p =
      addSqMoves b p .a1
        (addSqMoves b p .a2
          (addSqMoves b p .a3
            (addSqMoves b p .b1
              (addSqMoves b p .b2
                (addSqMoves b p .b3
                  (addSqMoves b p .c1
                    (addSqMoves b p .c2
                      (addSqMoves b p .c3 [])))))))) := rfl

@[simp] theorem BoardSym.applyMove_place (s : BoardSym) (q : Sq3) (st : Bool) :
    s.applyMove (.place q st) = .place (s.applySq q) st := rfl

@[simp] theorem BoardSym.applyMove_slide (s : BoardSym) (q : Sq3) (d : Direction)
    (dp : DropPattern3) :
    s.applyMove (.slide q d dp) = .slide (s.applySq q) (s.applyDir d) dp := rfl

theorem mem_sevenCanonicalGames (g : Board3) :
    g ∈ sevenCanonicalGames ↔
      g = game1Board ∨ g = game2Board ∨ g = game3Board ∨ g = game4Board ∨
      g = gameABoard ∨ g = gameBBoard ∨ g = gameCBoard := by
  simp [sevenCanonicalGames]

@[simp] theorem Move3.toMove_place_false (q : Sq3) :
    (Move3.place q false).toMove = .place q.toCoord .flat := rfl

@[simp] theorem Move3.toMove_place_true (q : Sq3) :
    (Move3.place q true).toMove = .place q.toCoord .standing := rfl

@[simp] theorem Move3.toMove_slide (q : Sq3) (d : Direction) (dp : DropPattern3) :
    (Move3.slide q d dp).toMove = .slide q.toCoord d dp.toList := rfl

@[simp] theorem DropPattern3.toList_d1 : DropPattern3.d1.toList = [1] := rfl
@[simp] theorem DropPattern3.toList_d2 : DropPattern3.d2.toList = [2] := rfl
@[simp] theorem DropPattern3.toList_d11 : DropPattern3.d11.toList = [1, 1] := rfl
@[simp] theorem DropPattern3.toList_d3 : DropPattern3.d3.toList = [3] := rfl
@[simp] theorem DropPattern3.toList_d21 : DropPattern3.d21.toList = [2, 1] := rfl
@[simp] theorem DropPattern3.toList_d12 : DropPattern3.d12.toList = [1, 2] := rfl
@[simp] theorem DropPattern3.toList_d111 : DropPattern3.d111.toList = [1, 1, 1] := rfl

theorem allSq3_def :
    allSq3 = [.a1, .a2, .a3, .b1, .b2, .b3, .c1, .c2, .c3] := rfl

@[simp] theorem Board3.get_empty (q : Sq3) : ({} : Board3).get q = [] := by
  cases q <;> rfl

end Papers.arxiv_2509_05844

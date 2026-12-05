module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Weyers, N. V. Vinodchandran, "Fast
   Rational Search via Stern-Brocot Tree", arXiv:2512.18036 (v1),
   https://arxiv.org/abs/2512.18036v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Farey.Mediant
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Compressed Stern–Brocot Tree Rational Search

This module provides the shared definitions and basic API for the formalization of Connor Weyers
and N. V. Vinodchandran, *Fast Rational Search via Stern-Brocot Tree* (`arXiv:2512.18036v1`).

## Main declarations

- `Papers.arxiv_2512_18036.Direction`, `Papers.arxiv_2512_18036.Direction.flip`:
  left/right traversal directions in the Stern–Brocot tree.
- `Papers.arxiv_2512_18036.SBBracket`, `Papers.arxiv_2512_18036.SBBracket.leftRat`,
  `Papers.arxiv_2512_18036.SBBracket.rightRat`, `Papers.arxiv_2512_18036.SBBracket.mediantRat`,
  `Papers.arxiv_2512_18036.SBBracket.unit`, `Papers.arxiv_2512_18036.SBBracket.leftChild`,
  `Papers.arxiv_2512_18036.SBBracket.rightChild`,
  `Papers.arxiv_2512_18036.SBBracket.toFareyInterval`,
  `Papers.arxiv_2512_18036.SBBracket.haltsAtBound`:
  unimodular Stern–Brocot search intervals $(p/q, p'/q')$ with $p' q - p q' = 1$, reduced endpoint
  and mediant characterizations, bridge to `Rat.AreFareyNeighbors`, `Rat.mediant`, and Farey
  integer intervals.
- `Papers.arxiv_2512_18036.SBBracket.stepNum`, `Papers.arxiv_2512_18036.SBBracket.stepDen`,
  `Papers.arxiv_2512_18036.SBBracket.stepRat`,
  `Papers.arxiv_2512_18036.SBBracket.advanceSegment`:
  repeated mediant traversal $(p' + x p)/(q' + x q)$ (left) and $(p + x p')/(q + x q')$ (right),
  coprimality, unimodular adjacency of consecutive steps, strict monotonicity, and segment bracket
  updates.
- `Papers.arxiv_2512_18036.ValidCompressedPath`:
  validity predicate requiring all compressed segment lengths to satisfy $x \ge 1$.
- `Papers.arxiv_2512_18036.queryCost`, `Papers.arxiv_2512_18036.pathQueryCost`:
  single-segment query cost $G(x) = 2\lfloor\log_2 x\rfloor + 1$ and total query cost
  $\sum_{i=1}^l G(x_i)$ along a compressed Stern–Brocot path.

## Source correspondence

- Section 2 (`SBTree.tex` lines 1–84): `Direction`, `SBBracket`, `SBBracket.unit`,
  `SBBracket.leftChild`, `SBBracket.rightChild`, `SBBracket.haltsAtBound`.
- Section 3 (`algorithm.tex` lines 3–67): `SBBracket.stepNum`, `SBBracket.stepDen`,
  `SBBracket.stepRat`, `SBBracket.advanceSegment`, `ValidCompressedPath`, `queryCost`,
  `pathQueryCost`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_18036

/-! ### Section 2: Stern–Brocot Directions and Unimodular Brackets -/

/-- Traversal direction (`left` or `right`) in the Stern–Brocot tree. -/
inductive Direction
  | left
  | right
  deriving DecidableEq, Repr

instance : Inhabited Direction := ⟨.left⟩

/-- Opposite traversal direction in the Stern–Brocot tree, swapping `left` and `right`. -/
def Direction.flip : Direction → Direction
  | .left => .right
  | .right => .left

/-- Definitional expansion of `Direction.flip`. -/
theorem Direction.flip_def (D : Direction) :
    D.flip = match D with | .left => .right | .right => .left := by
  rfl

/-- Flipping `Direction.left` yields `Direction.right`. -/
@[simp, grind =]
theorem Direction.flip_left : Direction.left.flip = .right := by
  rfl

/-- Flipping `Direction.right` yields `Direction.left`. -/
@[simp, grind =]
theorem Direction.flip_right : Direction.right.flip = .left := by
  rfl

/-- `Direction.flip` is an involution. -/
@[simp, grind =]
theorem Direction.flip_flip (D : Direction) : D.flip.flip = D := by
  cases D <;> rfl

/-- `Direction.flip` has no fixed points. -/
theorem Direction.flip_ne_self (D : Direction) : D.flip ≠ D := by
  cases D <;> decide

/-- A unimodular Stern–Brocot interval bracket $(p/q, p'/q')$ with positive denominators $q, q' > 0$
and unimodular determinant $p' q - p q' = 1$. -/
@[ext]
structure SBBracket where
  /-- Numerator of the left boundary fraction $p/q$. -/
  p : ℕ
  /-- Denominator of the left boundary fraction $p/q$. -/
  q : ℕ
  /-- Numerator of the right boundary fraction $p'/q'$. -/
  p' : ℕ
  /-- Denominator of the right boundary fraction $p'/q'$. -/
  q' : ℕ
  /-- Positivity of the left denominator $q > 0$. -/
  hq : 0 < q
  /-- Positivity of the right denominator $q' > 0$. -/
  hq' : 0 < q'
  /-- Unimodular Farey adjacency relation $p' q - p q' = 1$. -/
  hdet : (p' : ℤ) * (q : ℤ) - (p : ℤ) * (q' : ℤ) = 1
  deriving DecidableEq, Repr

namespace SBBracket

variable (B : SBBracket)

/-- Left rational endpoint $p / q$ of a Stern–Brocot bracket. -/
def leftRat : ℚ :=
  (B.p : ℚ) / (B.q : ℚ)

/-- Definitional formula for `SBBracket.leftRat`. -/
theorem leftRat_def : B.leftRat = (B.p : ℚ) / (B.q : ℚ) := by
  rfl

/-- Right rational endpoint $p' / q'$ of a Stern–Brocot bracket. -/
def rightRat : ℚ :=
  (B.p' : ℚ) / (B.q' : ℚ)

/-- Definitional formula for `SBBracket.rightRat`. -/
theorem rightRat_def : B.rightRat = (B.p' : ℚ) / (B.q' : ℚ) := by
  rfl

/-- Mediant numerator $p + p'$ of a Stern–Brocot bracket. -/
def mediantNum : ℕ :=
  B.p + B.p'

/-- Definitional formula for `SBBracket.mediantNum`. -/
@[simp, grind =]
theorem mediantNum_def : B.mediantNum = B.p + B.p' := by
  rfl

/-- Mediant denominator $q + q'$ of a Stern–Brocot bracket. -/
def mediantDen : ℕ :=
  B.q + B.q'

/-- Definitional formula for `SBBracket.mediantDen`. -/
@[simp, grind =]
theorem mediantDen_def : B.mediantDen = B.q + B.q' := by
  rfl

/-- The mediant denominator $q + q'$ of a Stern–Brocot bracket is strictly positive. -/
theorem mediantDen_pos : 0 < B.mediantDen :=
  add_pos B.hq B.hq'

/-- Mediant rational number $(p + p') / (q + q')$ of a Stern–Brocot bracket. -/
def mediantRat : ℚ :=
  ((B.p + B.p' : ℕ) : ℚ) / ((B.q + B.q' : ℕ) : ℚ)

/-- Definitional formula for `SBBracket.mediantRat`. -/
theorem mediantRat_def :
    B.mediantRat = ((B.p + B.p' : ℕ) : ℚ) / ((B.q + B.q' : ℕ) : ℚ) := by
  rfl

/-- Integer Bézout coprimality of the left endpoint $(p, q)$. -/
theorem isCoprime_left_int : IsCoprime (B.p : ℤ) (B.q : ℤ) :=
  ⟨-(B.q' : ℤ), (B.p' : ℤ), by linear_combination B.hdet⟩

/-- Natural-number coprimality of the left endpoint $(p, q)$. -/
theorem coprime_left : Nat.Coprime B.p B.q :=
  Nat.isCoprime_iff_coprime.mp B.isCoprime_left_int

/-- Integer Bézout coprimality of the right endpoint $(p', q')$. -/
theorem isCoprime_right_int : IsCoprime (B.p' : ℤ) (B.q' : ℤ) :=
  ⟨(B.q : ℤ), -(B.p : ℤ), by linear_combination B.hdet⟩

/-- Natural-number coprimality of the right endpoint $(p', q')$. -/
theorem coprime_right : Nat.Coprime B.p' B.q' :=
  Nat.isCoprime_iff_coprime.mp B.isCoprime_right_int

/-- Integer Bézout coprimality of the mediant $(p + p', q + q')$. -/
theorem isCoprime_mediant_int : IsCoprime (B.mediantNum : ℤ) (B.mediantDen : ℤ) := by
  refine ⟨-(B.q' : ℤ), (B.p' : ℤ), ?_⟩
  simp only [mediantNum_def, mediantDen_def, Nat.cast_add]
  linear_combination B.hdet

/-- Natural-number coprimality of the mediant $(p + p', q + q')$. -/
theorem coprime_mediant : Nat.Coprime B.mediantNum B.mediantDen :=
  Nat.isCoprime_iff_coprime.mp B.isCoprime_mediant_int

/-- The reduced numerator of `B.leftRat` is `B.p`. -/
@[simp, grind =]
theorem leftRat_num : B.leftRat.num = B.p := by
  rw [leftRat_def, ← Int.cast_natCast (R := ℚ) B.p, ← Int.cast_natCast (R := ℚ) B.q]
  exact Rat.num_div_eq_of_isCoprime (Int.natCast_pos.mpr B.hq) B.isCoprime_left_int

/-- The reduced denominator of `B.leftRat` is `B.q`. -/
@[simp, grind =]
theorem leftRat_den : B.leftRat.den = B.q := by
  apply Int.ofNat_inj.mp
  rw [leftRat_def, ← Int.cast_natCast (R := ℚ) B.p, ← Int.cast_natCast (R := ℚ) B.q]
  exact Rat.den_div_eq_of_isCoprime (Int.natCast_pos.mpr B.hq) B.isCoprime_left_int

/-- The reduced numerator of `B.rightRat` is `B.p'`. -/
@[simp, grind =]
theorem rightRat_num : B.rightRat.num = B.p' := by
  rw [rightRat_def, ← Int.cast_natCast (R := ℚ) B.p', ← Int.cast_natCast (R := ℚ) B.q']
  exact Rat.num_div_eq_of_isCoprime (Int.natCast_pos.mpr B.hq') B.isCoprime_right_int

/-- The reduced denominator of `B.rightRat` is `B.q'`. -/
@[simp, grind =]
theorem rightRat_den : B.rightRat.den = B.q' := by
  apply Int.ofNat_inj.mp
  rw [rightRat_def, ← Int.cast_natCast (R := ℚ) B.p', ← Int.cast_natCast (R := ℚ) B.q']
  exact Rat.den_div_eq_of_isCoprime (Int.natCast_pos.mpr B.hq') B.isCoprime_right_int

/-- The reduced numerator of `B.mediantRat` is `B.p + B.p'`. -/
@[simp, grind =]
theorem mediantRat_num : B.mediantRat.num = (B.p + B.p' : ℕ) := by
  rw [mediantRat_def, ← Int.cast_natCast (R := ℚ) (B.p + B.p'),
    ← Int.cast_natCast (R := ℚ) (B.q + B.q')]
  exact Rat.num_div_eq_of_isCoprime (Int.natCast_pos.mpr B.mediantDen_pos) B.isCoprime_mediant_int

/-- The reduced denominator of `B.mediantRat` is `B.q + B.q'`. -/
@[simp, grind =]
theorem mediantRat_den : B.mediantRat.den = B.q + B.q' := by
  apply Int.ofNat_inj.mp
  rw [mediantRat_def, ← Int.cast_natCast (R := ℚ) (B.p + B.p'),
    ← Int.cast_natCast (R := ℚ) (B.q + B.q')]
  exact Rat.den_div_eq_of_isCoprime (Int.natCast_pos.mpr B.mediantDen_pos) B.isCoprime_mediant_int

/-- The rational endpoints `B.leftRat` and `B.rightRat` of any Stern–Brocot bracket are ordered
Farey neighbors. -/
theorem areFareyNeighbors : Rat.AreFareyNeighbors B.leftRat B.rightRat := by
  rw [Rat.areFareyNeighbors_iff, leftRat_num, leftRat_den, rightRat_num, rightRat_den]
  exact B.hdet

/-- `B.mediantRat` coincides with `Rat.mediant B.leftRat B.rightRat`. -/
theorem mediantRat_eq_ratMediant : B.mediantRat = Rat.mediant B.leftRat B.rightRat := by
  rw [mediantRat_def, Rat.mediant_def, leftRat_num, rightRat_num, leftRat_den, rightRat_den]
  push_cast
  rfl

/-- Strict ordering `B.leftRat < B.rightRat` between the endpoints of a Stern–Brocot bracket. -/
theorem leftRat_lt_rightRat : B.leftRat < B.rightRat :=
  B.areFareyNeighbors.lt

/-- The mediant `B.mediantRat` is strictly greater than the left endpoint `B.leftRat`. -/
theorem leftRat_lt_mediantRat : B.leftRat < B.mediantRat := by
  rw [mediantRat_eq_ratMediant]
  exact Rat.lt_mediant B.leftRat_lt_rightRat

/-- The mediant `B.mediantRat` is strictly less than the right endpoint `B.rightRat`. -/
theorem mediantRat_lt_rightRat : B.mediantRat < B.rightRat := by
  rw [mediantRat_eq_ratMediant]
  exact Rat.mediant_lt B.leftRat_lt_rightRat

/-- The initial sentinel Stern–Brocot bracket $(0/1, 1/1)$ for $(0, 1)$. -/
def unit : SBBracket where
  p := 0
  q := 1
  p' := 1
  q' := 1
  hq := Nat.one_pos
  hq' := Nat.one_pos
  hdet := by decide

@[simp, grind =] theorem unit_p : unit.p = 0 := by rfl
@[simp, grind =] theorem unit_q : unit.q = 1 := by rfl
@[simp, grind =] theorem unit_p' : unit.p' = 1 := by rfl
@[simp, grind =] theorem unit_q' : unit.q' = 1 := by rfl

instance : Inhabited SBBracket := ⟨unit⟩

/-- The left sentinel fraction of `SBBracket.unit` is `0`. -/
@[simp, grind =]
theorem unit_leftRat : unit.leftRat = 0 := by
  rw [leftRat_def]
  norm_num

/-- The right sentinel fraction of `SBBracket.unit` is `1`. -/
@[simp, grind =]
theorem unit_rightRat : unit.rightRat = 1 := by
  rw [rightRat_def]
  norm_num

/-- The root mediant of `SBBracket.unit` is `1 / 2`. -/
@[simp, grind =]
theorem unit_mediantRat : unit.mediantRat = 1 / 2 := by
  rw [mediantRat_def]
  norm_num

/-- Left child bracket $(p/q, (p + p')/(q + q'))$ obtained by replacing the right boundary with the
mediant. -/
def leftChild : SBBracket where
  p := B.p
  q := B.q
  p' := B.p + B.p'
  q' := B.q + B.q'
  hq := B.hq
  hq' := B.mediantDen_pos
  hdet := by
    push_cast
    linear_combination B.hdet

/-- Right child bracket $((p + p')/(q + q'), p'/q')$ obtained by replacing the left boundary with
the mediant. -/
def rightChild : SBBracket where
  p := B.p + B.p'
  q := B.q + B.q'
  p' := B.p'
  q' := B.q'
  hq := B.mediantDen_pos
  hq' := B.hq'
  hdet := by
    push_cast
    linear_combination B.hdet

@[simp, grind =] theorem leftChild_p : B.leftChild.p = B.p := by rfl
@[simp, grind =] theorem leftChild_q : B.leftChild.q = B.q := by rfl
@[simp, grind =] theorem leftChild_p' : B.leftChild.p' = B.p + B.p' := by rfl
@[simp, grind =] theorem leftChild_q' : B.leftChild.q' = B.q + B.q' := by rfl

@[simp, grind =] theorem rightChild_p : B.rightChild.p = B.p + B.p' := by rfl
@[simp, grind =] theorem rightChild_q : B.rightChild.q = B.q + B.q' := by rfl
@[simp, grind =] theorem rightChild_p' : B.rightChild.p' = B.p' := by rfl
@[simp, grind =] theorem rightChild_q' : B.rightChild.q' = B.q' := by rfl

@[simp, grind =]
theorem leftChild_leftRat : B.leftChild.leftRat = B.leftRat := by
  rfl

@[simp, grind =]
theorem leftChild_rightRat : B.leftChild.rightRat = B.mediantRat := by
  rfl

@[simp, grind =]
theorem rightChild_leftRat : B.rightChild.leftRat = B.mediantRat := by
  rfl

@[simp, grind =]
theorem rightChild_rightRat : B.rightChild.rightRat = B.rightRat := by
  rfl

/-- Canonical conversion of an `SBBracket` to the integer Farey interval pair
`((p, q), (p', q'))` used by `PaperLib.NumberTheory.SternBrocot.Tree`. -/
def toFareyInterval : (ℤ × ℤ) × (ℤ × ℤ) :=
  (((B.p : ℤ), (B.q : ℤ)), ((B.p' : ℤ), (B.q' : ℤ)))

/-- Definitional formula for `SBBracket.toFareyInterval`. -/
theorem toFareyInterval_def :
    B.toFareyInterval = (((B.p : ℤ), (B.q : ℤ)), ((B.p' : ℤ), (B.q' : ℤ))) := by
  rfl

/-- Left integer endpoint of `B.toFareyInterval`. -/
@[simp, grind =]
theorem toFareyInterval_fst : B.toFareyInterval.1 = ((B.p : ℤ), (B.q : ℤ)) := by
  rfl

/-- Right integer endpoint of `B.toFareyInterval`. -/
@[simp, grind =]
theorem toFareyInterval_snd : B.toFareyInterval.2 = ((B.p' : ℤ), (B.q' : ℤ)) := by
  rfl

/-- `SBBracket.unit.toFareyInterval` coincides with `Int.unitFareyInterval`. -/
@[simp, grind =]
theorem toFareyInterval_unit : unit.toFareyInterval = Int.unitFareyInterval := by
  rfl

/-- Taking the left child corresponds to `Int.fareyLeftSubinterval`. -/
@[simp, grind =]
theorem toFareyInterval_leftChild :
    B.leftChild.toFareyInterval = Int.fareyLeftSubinterval B.toFareyInterval := by
  simp [toFareyInterval_def, Int.fareyLeftSubinterval_def, Int.fareyMediant_def]

/-- Taking the right child corresponds to `Int.fareyRightSubinterval`. -/
@[simp, grind =]
theorem toFareyInterval_rightChild :
    B.rightChild.toFareyInterval = Int.fareyRightSubinterval B.toFareyInterval := by
  simp [toFareyInterval_def, Int.fareyRightSubinterval_def, Int.fareyMediant_def]

/-- Termination criterion $q + q' > n$ for the finite Stern–Brocot tree bounded by denominator $n$.
-/
def haltsAtBound (n : ℕ) : Prop :=
  n < B.q + B.q'

/-- Definitional expansion of `SBBracket.haltsAtBound`. -/
theorem haltsAtBound_def (n : ℕ) : B.haltsAtBound n ↔ n < B.q + B.q' := by
  rfl

/-- Unfolding characterization of `SBBracket.haltsAtBound`. -/
@[simp, grind =]
theorem haltsAtBound_iff {n : ℕ} : B.haltsAtBound n ↔ n < B.q + B.q' := by
  rfl

instance instDecidableHaltsAtBound (n : ℕ) : Decidable (B.haltsAtBound n) :=
  inferInstanceAs (Decidable (n < B.q + B.q'))

/-! ### Section 3: Repeated Mediant Traversal and Segment Advancement -/

/-- Numerator reached by taking `x` repeated mediant steps in direction `D` from bracket `B`:
$p' + x p$ when `D = left`, and $p + x p'$ when `D = right`. -/
def stepNum (D : Direction) (x : ℕ) : ℕ :=
  match D with
  | .left => B.p' + x * B.p
  | .right => B.p + x * B.p'

/-- Definitional formula for `SBBracket.stepNum`. -/
theorem stepNum_def (D : Direction) (x : ℕ) :
    B.stepNum D x = match D with | .left => B.p' + x * B.p | .right => B.p + x * B.p' := by
  rfl

@[simp, grind =]
theorem stepNum_left (x : ℕ) : B.stepNum .left x = B.p' + x * B.p := by
  rfl

@[simp, grind =]
theorem stepNum_right (x : ℕ) : B.stepNum .right x = B.p + x * B.p' := by
  rfl

/-- Denominator reached by taking `x` repeated mediant steps in direction `D` from bracket `B`:
$q' + x q$ when `D = left`, and $q + x q'$ when `D = right`. -/
def stepDen (D : Direction) (x : ℕ) : ℕ :=
  match D with
  | .left => B.q' + x * B.q
  | .right => B.q + x * B.q'

/-- Definitional formula for `SBBracket.stepDen`. -/
theorem stepDen_def (D : Direction) (x : ℕ) :
    B.stepDen D x = match D with | .left => B.q' + x * B.q | .right => B.q + x * B.q' := by
  rfl

@[simp, grind =]
theorem stepDen_left (x : ℕ) : B.stepDen .left x = B.q' + x * B.q := by
  rfl

@[simp, grind =]
theorem stepDen_right (x : ℕ) : B.stepDen .right x = B.q + x * B.q' := by
  rfl

/-- Every repeated-mediant denominator `B.stepDen D x` is strictly positive. -/
theorem stepDen_pos (D : Direction) (x : ℕ) : 0 < B.stepDen D x := by
  cases D
  · exact Nat.add_pos_left B.hq' _
  · exact Nat.add_pos_left B.hq _

/-- Rational fraction reached by taking `x` repeated mediant steps in direction `D` from `B`:
$(p' + x p) / (q' + x q)$ when `D = left`, and $(p + x p') / (q + x q')$ when `D = right`. -/
def stepRat (D : Direction) (x : ℕ) : ℚ :=
  (B.stepNum D x : ℚ) / (B.stepDen D x : ℚ)

/-- Definitional formula for `SBBracket.stepRat`. -/
theorem stepRat_def (D : Direction) (x : ℕ) :
    B.stepRat D x = (B.stepNum D x : ℚ) / (B.stepDen D x : ℚ) := by
  rfl

/-- Integer Bézout coprimality of `(B.stepNum D x, B.stepDen D x)`. -/
theorem isCoprime_step_int (D : Direction) (x : ℕ) :
    IsCoprime (B.stepNum D x : ℤ) (B.stepDen D x : ℤ) := by
  cases D
  · refine ⟨(B.q : ℤ), -(B.p : ℤ), ?_⟩
    simp only [stepNum_left, stepDen_left, Nat.cast_add, Nat.cast_mul]
    linear_combination B.hdet
  · refine ⟨-(B.q' : ℤ), (B.p' : ℤ), ?_⟩
    simp only [stepNum_right, stepDen_right, Nat.cast_add, Nat.cast_mul]
    linear_combination B.hdet

/-- Natural-number coprimality of `B.stepNum D x` and `B.stepDen D x`. -/
theorem coprime_step (D : Direction) (x : ℕ) :
    Nat.Coprime (B.stepNum D x) (B.stepDen D x) :=
  Nat.isCoprime_iff_coprime.mp (B.isCoprime_step_int D x)

/-- The reduced numerator of `B.stepRat D x` is `B.stepNum D x`. -/
@[simp, grind =]
theorem stepRat_num (D : Direction) (x : ℕ) :
    (B.stepRat D x).num = B.stepNum D x := by
  rw [stepRat_def, ← Int.cast_natCast (R := ℚ) (B.stepNum D x),
    ← Int.cast_natCast (R := ℚ) (B.stepDen D x)]
  exact Rat.num_div_eq_of_isCoprime
    (Int.natCast_pos.mpr (B.stepDen_pos D x)) (B.isCoprime_step_int D x)

/-- The reduced denominator of `B.stepRat D x` is `B.stepDen D x`. -/
@[simp, grind =]
theorem stepRat_den (D : Direction) (x : ℕ) :
    (B.stepRat D x).den = B.stepDen D x := by
  apply Int.ofNat_inj.mp
  rw [stepRat_def, ← Int.cast_natCast (R := ℚ) (B.stepNum D x),
    ← Int.cast_natCast (R := ℚ) (B.stepDen D x)]
  exact Rat.den_div_eq_of_isCoprime
    (Int.natCast_pos.mpr (B.stepDen_pos D x)) (B.isCoprime_step_int D x)

/-- At `x = 0`, stepping left gives the right boundary `B.rightRat`. -/
@[simp, grind =]
theorem stepRat_left_zero : B.stepRat .left 0 = B.rightRat := by
  simp [stepRat_def, rightRat_def]

/-- At `x = 0`, stepping right gives the left boundary `B.leftRat`. -/
@[simp, grind =]
theorem stepRat_right_zero : B.stepRat .right 0 = B.leftRat := by
  simp [stepRat_def, leftRat_def]

/-- At `x = 1`, stepping in either direction gives the mediant `B.mediantRat`. -/
@[simp, grind =]
theorem stepRat_one (D : Direction) : B.stepRat D 1 = B.mediantRat := by
  cases D <;> simp [stepRat_def, mediantRat_def, add_comm]

/-- Cross-determinant identity for two left-traversal steps `x₁` and `x₂`. -/
theorem step_cross_left (x₁ x₂ : ℕ) :
    (B.stepNum .left x₁ : ℤ) * (B.stepDen .left x₂ : ℤ) -
      (B.stepNum .left x₂ : ℤ) * (B.stepDen .left x₁ : ℤ) = (x₂ : ℤ) - (x₁ : ℤ) := by
  simp only [stepNum_left, stepDen_left, Nat.cast_add, Nat.cast_mul]
  linear_combination ((x₂ : ℤ) - (x₁ : ℤ)) * B.hdet

/-- Cross-determinant identity for two right-traversal steps `x₁` and `x₂`. -/
theorem step_cross_right (x₁ x₂ : ℕ) :
    (B.stepNum .right x₂ : ℤ) * (B.stepDen .right x₁ : ℤ) -
      (B.stepNum .right x₁ : ℤ) * (B.stepDen .right x₂ : ℤ) = (x₂ : ℤ) - (x₁ : ℤ) := by
  simp only [stepNum_right, stepDen_right, Nat.cast_add, Nat.cast_mul]
  linear_combination ((x₂ : ℤ) - (x₁ : ℤ)) * B.hdet

/-- Consecutive left-traversal steps `x + 1` and `x` satisfy the unimodular determinant identity. -/
theorem step_det_left (x : ℕ) :
    (B.stepNum .left x : ℤ) * (B.stepDen .left (x + 1) : ℤ) -
      (B.stepNum .left (x + 1) : ℤ) * (B.stepDen .left x : ℤ) = 1 := by
  rw [B.step_cross_left x (x + 1)]
  push_cast
  ring

/-- Consecutive right-traversal steps `x` and `x + 1` satisfy the unimodular determinant identity.
-/
theorem step_det_right (x : ℕ) :
    (B.stepNum .right (x + 1) : ℤ) * (B.stepDen .right x : ℤ) -
      (B.stepNum .right x : ℤ) * (B.stepDen .right (x + 1) : ℤ) = 1 := by
  rw [B.step_cross_right x (x + 1)]
  push_cast
  ring

/-- Consecutive left repeated mediants `B.stepRat .left (x + 1)` and `B.stepRat .left x` are Farey
neighbors. -/
theorem areFareyNeighbors_stepRat_left (x : ℕ) :
    Rat.AreFareyNeighbors (B.stepRat .left (x + 1)) (B.stepRat .left x) := by
  rw [Rat.areFareyNeighbors_iff, stepRat_num, stepRat_den, stepRat_num, stepRat_den]
  exact B.step_det_left x

/-- Consecutive right repeated mediants `B.stepRat .right x` and `B.stepRat .right (x + 1)` are
Farey neighbors. -/
theorem areFareyNeighbors_stepRat_right (x : ℕ) :
    Rat.AreFareyNeighbors (B.stepRat .right x) (B.stepRat .right (x + 1)) := by
  rw [Rat.areFareyNeighbors_iff, stepRat_num, stepRat_den, stepRat_num, stepRat_den]
  exact B.step_det_right x

/-- For every `x : ℕ`, `B.leftRat` and `B.stepRat .left x` are Farey neighbors. -/
theorem areFareyNeighbors_leftRat_stepRat_left (x : ℕ) :
    Rat.AreFareyNeighbors B.leftRat (B.stepRat .left x) := by
  rw [Rat.areFareyNeighbors_iff, stepRat_num, stepRat_den, leftRat_num, leftRat_den,
    stepNum_left, stepDen_left]
  push_cast
  linear_combination B.hdet

/-- For every `x : ℕ`, `B.stepRat .right x` and `B.rightRat` are Farey neighbors. -/
theorem areFareyNeighbors_stepRat_right_rightRat (x : ℕ) :
    Rat.AreFareyNeighbors (B.stepRat .right x) B.rightRat := by
  rw [Rat.areFareyNeighbors_iff, stepRat_num, stepRat_den, rightRat_num, rightRat_den,
    stepNum_right, stepDen_right]
  push_cast
  linear_combination B.hdet

/-- Left repeated mediant traversal is strictly antitone in the step count `x`. -/
theorem stepRat_left_strictAnti : StrictAnti (B.stepRat .left) := by
  intro x₁ x₂ hlt
  rw [Rat.lt_iff, stepRat_num, stepRat_den, stepRat_num, stepRat_den]
  have hcross := B.step_cross_left x₁ x₂
  omega

/-- Right repeated mediant traversal is strictly monotone in the step count `x`. -/
theorem stepRat_right_strictMono : StrictMono (B.stepRat .right) := by
  intro x₁ x₂ hlt
  rw [Rat.lt_iff, stepRat_num, stepRat_den, stepRat_num, stepRat_den]
  have hcross := B.step_cross_right x₁ x₂
  omega

/-- For `x > 0`, the `x`-th left repeated mediant lies strictly inside `(B.leftRat, B.rightRat)`. -/
theorem stepRat_left_mem_Ioo {x : ℕ} (hx : 0 < x) :
    B.leftRat < B.stepRat .left x ∧ B.stepRat .left x < B.rightRat :=
  ⟨(B.areFareyNeighbors_leftRat_stepRat_left x).lt,
    B.stepRat_left_zero ▸ B.stepRat_left_strictAnti hx⟩

/-- For `x > 0`, the `x`-th right repeated mediant lies strictly inside `(B.leftRat, B.rightRat)`.
-/
theorem stepRat_right_mem_Ioo {x : ℕ} (hx : 0 < x) :
    B.leftRat < B.stepRat .right x ∧ B.stepRat .right x < B.rightRat :=
  ⟨B.stepRat_right_zero ▸ B.stepRat_right_strictMono hx,
    (B.areFareyNeighbors_stepRat_right_rightRat x).lt⟩

/-- Segment bracket update for compressed rational search: after locating the segment length
`x ≥ 1` in direction `D`, the new bracket is
`((p' + x p)/(q' + x q), (p' + (x - 1) p)/(q' + (x - 1) q))` when `D = left`, and
`((p + (x - 1) p')/(q + (x - 1) q'), (p + x p')/(q + x q'))` when `D = right`. -/
def advanceSegment (D : Direction) (x : ℕ) (hx : 1 ≤ x) : SBBracket :=
  match D with
  | .left =>
    { p := B.stepNum .left x
      q := B.stepDen .left x
      p' := B.stepNum .left (x - 1)
      q' := B.stepDen .left (x - 1)
      hq := B.stepDen_pos .left x
      hq' := B.stepDen_pos .left (x - 1)
      hdet := by
        have h := B.step_det_left (x - 1)
        rwa [Nat.sub_add_cancel hx] at h }
  | .right =>
    { p := B.stepNum .right (x - 1)
      q := B.stepDen .right (x - 1)
      p' := B.stepNum .right x
      q' := B.stepDen .right x
      hq := B.stepDen_pos .right (x - 1)
      hq' := B.stepDen_pos .right x
      hdet := by
        have h := B.step_det_right (x - 1)
        rwa [Nat.sub_add_cancel hx] at h }

@[simp, grind =]
theorem advanceSegment_left_p (x : ℕ) (hx : 1 ≤ x) :
    (B.advanceSegment .left x hx).p = B.stepNum .left x := by
  rfl

@[simp, grind =]
theorem advanceSegment_left_q (x : ℕ) (hx : 1 ≤ x) :
    (B.advanceSegment .left x hx).q = B.stepDen .left x := by
  rfl

@[simp, grind =]
theorem advanceSegment_left_p' (x : ℕ) (hx : 1 ≤ x) :
    (B.advanceSegment .left x hx).p' = B.stepNum .left (x - 1) := by
  rfl

@[simp, grind =]
theorem advanceSegment_left_q' (x : ℕ) (hx : 1 ≤ x) :
    (B.advanceSegment .left x hx).q' = B.stepDen .left (x - 1) := by
  rfl

@[simp, grind =]
theorem advanceSegment_right_p (x : ℕ) (hx : 1 ≤ x) :
    (B.advanceSegment .right x hx).p = B.stepNum .right (x - 1) := by
  rfl

@[simp, grind =]
theorem advanceSegment_right_q (x : ℕ) (hx : 1 ≤ x) :
    (B.advanceSegment .right x hx).q = B.stepDen .right (x - 1) := by
  rfl

@[simp, grind =]
theorem advanceSegment_right_p' (x : ℕ) (hx : 1 ≤ x) :
    (B.advanceSegment .right x hx).p' = B.stepNum .right x := by
  rfl

@[simp, grind =]
theorem advanceSegment_right_q' (x : ℕ) (hx : 1 ≤ x) :
    (B.advanceSegment .right x hx).q' = B.stepDen .right x := by
  rfl

/-- Left endpoint of `B.advanceSegment .left x hx` equals `B.stepRat .left x`. -/
@[simp, grind =]
theorem advanceSegment_left_leftRat (x : ℕ) (hx : 1 ≤ x) :
    (B.advanceSegment .left x hx).leftRat = B.stepRat .left x := by
  rfl

/-- Right endpoint of `B.advanceSegment .left x hx` equals `B.stepRat .left (x - 1)`. -/
@[simp, grind =]
theorem advanceSegment_left_rightRat (x : ℕ) (hx : 1 ≤ x) :
    (B.advanceSegment .left x hx).rightRat = B.stepRat .left (x - 1) := by
  rfl

/-- Left endpoint of `B.advanceSegment .right x hx` equals `B.stepRat .right (x - 1)`. -/
@[simp, grind =]
theorem advanceSegment_right_leftRat (x : ℕ) (hx : 1 ≤ x) :
    (B.advanceSegment .right x hx).leftRat = B.stepRat .right (x - 1) := by
  rfl

/-- Right endpoint of `B.advanceSegment .right x hx` equals `B.stepRat .right x`. -/
@[simp, grind =]
theorem advanceSegment_right_rightRat (x : ℕ) (hx : 1 ≤ x) :
    (B.advanceSegment .right x hx).rightRat = B.stepRat .right x := by
  rfl

end SBBracket

/-! ### Compressed Path Validity and Query Cost -/

/-- A list of compressed segment lengths `xs` is valid if every segment length satisfies $x \ge 1$.
-/
def ValidCompressedPath (xs : List ℕ) : Prop :=
  ∀ x ∈ xs, 1 ≤ x

/-- Definitional expansion of `ValidCompressedPath`. -/
theorem validCompressedPath_def (xs : List ℕ) :
    ValidCompressedPath xs ↔ ∀ x ∈ xs, 1 ≤ x := by
  rfl

/-- Unfolding characterization of `ValidCompressedPath`. -/
@[simp, grind =]
theorem validCompressedPath_iff {xs : List ℕ} :
    ValidCompressedPath xs ↔ ∀ x ∈ xs, 1 ≤ x := by
  rfl

/-- Number of comparison queries $G(x) = 2\lfloor\log_2 x\rfloor + 1$ required to locate a
compressed Stern–Brocot segment of length $x$ using exponential search followed by binary search. -/
def queryCost (x : ℕ) : ℕ :=
  2 * Nat.log 2 x + 1

/-- Definitional formula for `queryCost`. -/
theorem queryCost_def (x : ℕ) : queryCost x = 2 * Nat.log 2 x + 1 := by
  rfl

/-- Query cost at $x = 1$: $G(1) = 1$. -/
@[simp, grind =]
theorem queryCost_one : queryCost 1 = 1 := by
  decide

/-- Query cost at $x = 2$: $G(2) = 3$. -/
@[simp, grind =]
theorem queryCost_two : queryCost 2 = 3 := by
  decide

/-- Query cost at $x = 4$: $G(4) = 5$. -/
@[simp, grind =]
theorem queryCost_four : queryCost 4 = 5 := by
  decide

/-- Query cost at $x = 8$: $G(8) = 7$. -/
@[simp, grind =]
theorem queryCost_eight : queryCost 8 = 7 := by
  decide

/-- For every natural number $x$, `queryCost x` is strictly positive. -/
theorem queryCost_pos (x : ℕ) : 0 < queryCost x := by
  rw [queryCost_def]
  omega

/-- Total number of comparison queries $\sum_{i=1}^l G(x_i)$ along a compressed segment path `xs`.
-/
def pathQueryCost (xs : List ℕ) : ℕ :=
  (xs.map queryCost).sum

/-- Definitional formula for `pathQueryCost`. -/
theorem pathQueryCost_def (xs : List ℕ) :
    pathQueryCost xs = (xs.map queryCost).sum := by
  rfl

@[simp, grind =]
theorem pathQueryCost_nil : pathQueryCost [] = 0 := by
  rfl

@[simp, grind =]
theorem pathQueryCost_cons (x : ℕ) (xs : List ℕ) :
    pathQueryCost (x :: xs) = queryCost x + pathQueryCost xs := by
  simp [pathQueryCost]

@[simp, grind =]
theorem pathQueryCost_append (xs ys : List ℕ) :
    pathQueryCost (xs ++ ys) = pathQueryCost xs + pathQueryCost ys := by
  simp [pathQueryCost]

theorem pathQueryCost_concat (xs : List ℕ) (x : ℕ) :
    pathQueryCost (xs ++ [x]) = pathQueryCost xs + queryCost x := by
  simp [pathQueryCost]

theorem pathQueryCost_singleton (x : ℕ) :
    pathQueryCost [x] = queryCost x := by
  simp [pathQueryCost]

theorem pathQueryCost_pair (x₁ x₂ : ℕ) :
    pathQueryCost [x₁, x₂] = queryCost x₁ + queryCost x₂ := by
  simp [pathQueryCost]

theorem pathQueryCost_triple (x₁ x₂ x₃ : ℕ) :
    pathQueryCost [x₁, x₂, x₃] = queryCost x₁ + queryCost x₂ + queryCost x₃ := by
  simp [pathQueryCost, add_assoc]

theorem pathQueryCost_quad (x₁ x₂ x₃ x₄ : ℕ) :
    pathQueryCost [x₁, x₂, x₃, x₄] =
      queryCost x₁ + queryCost x₂ + queryCost x₃ + queryCost x₄ := by
  simp [pathQueryCost, add_assoc]

end Papers.arxiv_2512_18036

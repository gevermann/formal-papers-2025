module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Edward Tisdell, "Solving infinitary
   Rubik's cubes", arXiv:2502.01650, https://arxiv.org/abs/2502.01650v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.DeriveFintype

/-!
# Infinitary Rubik's Cubes: Parities, Signs, Axes, Layers, and Extended Coordinates

Foundational coordinate types (`Parity`, `CubeKind`, `Sign`, `Axis`, `Layer`, `ExtCoord`) unifying
odd and even parities and edgeless and edged structural variations over an arbitrary layer index
type `L` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_01650.Parity`, `Papers.arxiv_2502_01650.CubeKind`,
  `Papers.arxiv_2502_01650.Sign`, `Papers.arxiv_2502_01650.Axis`: parity, cube variation,
  formal signs, and ambient axes.
* `Papers.arxiv_2502_01650.Layer`, `Papers.arxiv_2502_01650.ExtCoord`: internal layer
  coordinates $L^\dagger$ (or $L^\ddagger$) and bookended ambient coordinates
  $\bar{L}^\dagger = L^\dagger \cup \{\pm\infty\}$ with their reflection and graded partial order
  $-\infty < -r < 0 < r < +\infty$.

## Source correspondence

* `sec:definitions` (`arXiv:2502.01650v1`, Section 2, lines 89–106, 152): parities, layers
  $L^\dagger$ and $L^\ddagger$, bookended coordinates $\bar{L}^\dagger$, reflections, and partial
  order.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_01650

universe u

/-! ### 1. Parity, CubeKind, Signs, Axes, Layers, and Extended Coordinates -/

/-- Parity of an infinitary Rubik's cube: `odd` cubes have a central layer `0` in each coordinate
direction, whereas `even` cubes have a central cut separating negative and positive layers. -/
inductive Parity : Type | odd | even deriving DecidableEq, Repr

/-- `Parity` is finite with elements `odd` and `even`. -/
instance Parity.instFintype : Fintype Parity where
  elems := {.odd, .even}
  complete x := by cases x <;> simp

/-- Structural variation of an infinitary Rubik's cube: `edgeless` cubes exclude edge and corner
cubies, whereas `edged` cubes include shared edge and corner cubies. -/
inductive CubeKind : Type | edgeless | edged deriving DecidableEq, Repr

/-- `CubeKind` is finite with elements `edgeless` and `edged`. -/
instance CubeKind.instFintype : Fintype CubeKind where
  elems := {.edgeless, .edged}
  complete x := by cases x <;> simp

/-- Formal sign (`neg` or `pos`) indexing opposite faces and coordinate reflections. -/
inductive Sign : Type | neg | pos deriving DecidableEq, Repr

/-- `Sign` is finite with elements `neg` and `pos`. -/
instance Sign.instFintype : Fintype Sign where
  elems := {.neg, .pos}
  complete x := by cases x <;> simp

namespace Sign

/-- Negation on `Sign` swapping `neg` and `pos`. -/
instance instNeg : Neg Sign where neg | .neg => .pos | .pos => .neg

/-- Negation on `Sign` is involutive. -/
instance instInvolutiveNeg : InvolutiveNeg Sign where neg_neg s := by cases s <;> rfl

@[simp] theorem neg_neg_eq : -Sign.neg = Sign.pos := rfl
@[simp] theorem neg_pos_eq : -Sign.pos = Sign.neg := rfl
@[simp] theorem neg_ne_self (s : Sign) : -s ≠ s := by cases s <;> decide
@[simp] theorem self_ne_neg (s : Sign) : s ≠ -s := by cases s <;> decide

/-- Embedding of `Sign` into `ℤ` sending `neg` to `-1` and `pos` to `1`. -/
def toInt : Sign → ℤ | .neg => -1 | .pos => 1

theorem toInt_def (s : Sign) : s.toInt = match s with | .neg => -1 | .pos => 1 := rfl
@[simp] theorem toInt_neg_val : Sign.neg.toInt = -1 := rfl
@[simp] theorem toInt_pos_val : Sign.pos.toInt = 1 := rfl
@[simp] theorem toInt_neg (s : Sign) : (-s).toInt = -s.toInt := by cases s <;> rfl
@[simp] theorem toInt_mul_self (s : Sign) : s.toInt * s.toInt = 1 := by cases s <;> rfl
@[simp] theorem toInt_ne_zero (s : Sign) : s.toInt ≠ 0 := by cases s <;> decide

theorem toInt_injective : Function.Injective toInt := by
  intro a b h; cases a <;> cases b <;> simp_all

@[simp] theorem toInt_inj {a b : Sign} : a.toInt = b.toInt ↔ a = b := toInt_injective.eq_iff

/-- Multiplicative composition of formal signs (`pos` acts as identity, `neg` acts as negation). -/
def mul (s₁ s₂ : Sign) : Sign := match s₁ with | .pos => s₂ | .neg => -s₂

theorem mul_def (s₁ s₂ : Sign) : s₁.mul s₂ = match s₁ with | .pos => s₂ | .neg => -s₂ := rfl
@[simp] theorem pos_mul (s : Sign) : Sign.pos.mul s = s := rfl
@[simp] theorem neg_mul (s : Sign) : Sign.neg.mul s = -s := rfl
@[simp] theorem mul_pos (s : Sign) : s.mul .pos = s := by cases s <;> rfl
@[simp] theorem mul_neg (s : Sign) : s.mul .neg = -s := by cases s <;> rfl
@[simp] theorem mul_self (s : Sign) : s.mul s = .pos := by cases s <;> rfl
theorem mul_assoc (a b c : Sign) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem mul_comm (a b : Sign) : a.mul b = b.mul a := by cases a <;> cases b <;> rfl
@[simp] theorem toInt_mul (a b : Sign) : (a.mul b).toInt = a.toInt * b.toInt := by
  cases a <;> cases b <;> rfl

/-- Action of a formal sign on a type with negation (`pos` fixes, `neg` negates). -/
def actNeg {α : Type*} [Neg α] (s : Sign) (x : α) : α := match s with | .pos => x | .neg => -x

theorem actNeg_def {α : Type*} [Neg α] (s : Sign) (x : α) :
    s.actNeg x = match s with | .pos => x | .neg => -x := rfl
@[simp] theorem actNeg_pos {α : Type*} [Neg α] (x : α) : Sign.pos.actNeg x = x := rfl
@[simp] theorem actNeg_neg {α : Type*} [Neg α] (x : α) : Sign.neg.actNeg x = -x := rfl
@[simp] theorem actNeg_mul {α : Type*} [InvolutiveNeg α] (s₁ s₂ : Sign) (x : α) :
    (s₁.mul s₂).actNeg x = s₁.actNeg (s₂.actNeg x) := by cases s₁ <;> cases s₂ <;> simp
@[simp] theorem actNeg_neg_arg {α : Type*} [InvolutiveNeg α] (s : Sign) (x : α) :
    s.actNeg (-x) = -(s.actNeg x) := by cases s <;> simp

end Sign

/-- Coordinate axes `x` (rightward), `y` (upward), and `z` (frontward) of the ambient space. -/
inductive Axis : Type | x | y | z deriving DecidableEq, Repr

/-- `Axis` is finite with elements `x`, `y`, and `z`. -/
instance Axis.instFintype : Fintype Axis where
  elems := {.x, .y, .z}
  complete a := by cases a <;> simp

namespace Axis

@[simp] theorem card : Fintype.card Axis = 3 := by decide

/-- Right-handed cyclic successor axis (`x ↦ y ↦ z ↦ x`). -/
def next : Axis → Axis | .x => .y | .y => .z | .z => .x

/-- Right-handed cyclic predecessor axis (`x ↦ z ↦ y ↦ x`). -/
def prev : Axis → Axis | .x => .z | .y => .x | .z => .y

@[simp] theorem next_x : Axis.x.next = .y := rfl
@[simp] theorem next_y : Axis.y.next = .z := rfl
@[simp] theorem next_z : Axis.z.next = .x := rfl
@[simp] theorem prev_x : Axis.x.prev = .z := rfl
@[simp] theorem prev_y : Axis.y.prev = .x := rfl
@[simp] theorem prev_z : Axis.z.prev = .y := rfl
@[simp] theorem next_ne_self (i : Axis) : i.next ≠ i := by cases i <;> decide
@[simp] theorem prev_ne_self (i : Axis) : i.prev ≠ i := by cases i <;> decide
@[simp] theorem next_ne_prev (i : Axis) : i.next ≠ i.prev := by cases i <;> decide

end Axis

/-- Internal layer coordinates $L^\dagger = -L \cup \{0\} \cup L$ (when `p = .odd`) or
$L^\ddagger = -L \cup L$ (when `p = .even`) over an index type `L`. -/
inductive Layer (p : Parity) (L : Type u) : Type u
  | neg : L → Layer p L
  | zero : p = .odd → Layer p L
  | pos : L → Layer p L

namespace Layer

/-- Decidable equality on `Layer p L` inherited from `DecidableEq L`. -/
instance instDecidableEq {p : Parity} {L : Type u} [DecidableEq L] : DecidableEq (Layer p L)
  | .neg a, .neg b => decidable_of_iff (a = b) (by simp)
  | .zero _, .zero _ => isTrue rfl
  | .pos a, .pos b => decidable_of_iff (a = b) (by simp)
  | .neg _, .zero _ | .neg _, .pos _ | .zero _, .neg _
  | .zero _, .pos _ | .pos _, .neg _ | .pos _, .zero _ => isFalse nofun

/-- Distinguished central layer `0` in an odd cube. -/
abbrev origin {L : Type u} : Layer .odd L := .zero rfl

/-- Zero instance on `Layer .odd L` representing the central layer `0`. -/
instance instZeroOdd {L : Type u} : Zero (Layer .odd L) where zero := .zero rfl

theorem zero_odd_def {L : Type u} : (0 : Layer .odd L) = .zero rfl := rfl

/-- Reflection `-` on `Layer p L` swapping `neg r` and `pos r` and fixing `zero`. -/
instance instNeg {p : Parity} {L : Type u} : Neg (Layer p L) where
  neg | .neg r => .pos r | .zero h => .zero h | .pos r => .neg r

/-- Reflection on `Layer p L` is involutive. -/
instance instInvolutiveNeg {p : Parity} {L : Type u} : InvolutiveNeg (Layer p L) where
  neg_neg a := by cases a <;> rfl

@[simp] theorem neg_neg_val {p : Parity} {L : Type u} (r : L) :
    -(Layer.neg r : Layer p L) = .pos r := rfl
@[simp] theorem neg_zero_val {p : Parity} {L : Type u} (h : p = .odd) :
    -(Layer.zero h : Layer p L) = .zero h := rfl
@[simp] theorem neg_pos_val {p : Parity} {L : Type u} (r : L) :
    -(Layer.pos r : Layer p L) = .neg r := rfl
@[simp] theorem neg_zero_odd {L : Type u} : -(0 : Layer .odd L) = 0 := rfl

theorem pos_injective {p : Parity} {L : Type u} :
    Function.Injective (Layer.pos (p := p) (L := L)) :=
  fun _ _ h => Layer.pos.inj h

theorem neg_injective {p : Parity} {L : Type u} :
    Function.Injective (Layer.neg (p := p) (L := L)) :=
  fun _ _ h => Layer.neg.inj h

/-- Coarse sign grade of a layer in `{-1, 0, 1}`. -/
def grade {p : Parity} {L : Type u} : Layer p L → ℤ
  | .neg _ => -1 | .zero _ => 0 | .pos _ => 1

theorem grade_def {p : Parity} {L : Type u} (a : Layer p L) :
    a.grade = match a with | .neg _ => -1 | .zero _ => 0 | .pos _ => 1 := rfl
@[simp] theorem grade_neg_layer {p : Parity} {L : Type u} (r : L) :
    (Layer.neg r : Layer p L).grade = -1 := rfl
@[simp] theorem grade_zero_layer {p : Parity} {L : Type u} (h : p = .odd) :
    (Layer.zero h : Layer p L).grade = 0 := rfl
@[simp] theorem grade_pos_layer {p : Parity} {L : Type u} (r : L) :
    (Layer.pos r : Layer p L).grade = 1 := rfl
@[simp] theorem grade_zero_odd {L : Type u} : (0 : Layer .odd L).grade = 0 := rfl
@[simp] theorem grade_neg {p : Parity} {L : Type u} (a : Layer p L) : (-a).grade = -a.grade := by
  cases a <;> rfl
theorem grade_bounds {p : Parity} {L : Type u} (a : Layer p L) : -1 ≤ a.grade ∧ a.grade ≤ 1 := by
  cases a <;> simp [grade]

/-- Predicate identifying positive layers (`r ∈ L`). -/
def IsPos {p : Parity} {L : Type u} (a : Layer p L) : Prop := a.grade = 1
/-- Predicate identifying non-negative layers (`0` or `r ∈ L`). -/
def IsNonneg {p : Parity} {L : Type u} (a : Layer p L) : Prop := 0 ≤ a.grade
/-- Predicate identifying the central layer `0` (only inhabited when `p = .odd`). -/
def IsZero {p : Parity} {L : Type u} (a : Layer p L) : Prop := a.grade = 0

theorem isPos_def {p : Parity} {L : Type u} (a : Layer p L) : a.IsPos ↔ a.grade = 1 := Iff.rfl
theorem isNonneg_def {p : Parity} {L : Type u} (a : Layer p L) : a.IsNonneg ↔ 0 ≤ a.grade :=
  Iff.rfl
theorem isZero_def {p : Parity} {L : Type u} (a : Layer p L) : a.IsZero ↔ a.grade = 0 := Iff.rfl

@[simp] theorem isPos_pos {p : Parity} {L : Type u} (r : L) :
    (Layer.pos r : Layer p L).IsPos = True := eq_true rfl
@[simp] theorem not_isPos_neg {p : Parity} {L : Type u} (r : L) :
    ¬ (Layer.neg r : Layer p L).IsPos := by simp [IsPos]
@[simp] theorem not_isPos_zero {p : Parity} {L : Type u} (h : p = .odd) :
    ¬ (Layer.zero h : Layer p L).IsPos := by simp [IsPos]
theorem isPos_iff_exists {p : Parity} {L : Type u} (a : Layer p L) :
    a.IsPos ↔ ∃ r : L, a = .pos r := by cases a <;> simp [IsPos]

@[simp] theorem isNonneg_pos {p : Parity} {L : Type u} (r : L) :
    (Layer.pos r : Layer p L).IsNonneg := by simp [IsNonneg]
@[simp] theorem isNonneg_zero {p : Parity} {L : Type u} (h : p = .odd) :
    (Layer.zero h : Layer p L).IsNonneg := by simp [IsNonneg]
@[simp] theorem not_isNonneg_neg {p : Parity} {L : Type u} (r : L) :
    ¬ (Layer.neg r : Layer p L).IsNonneg := by simp [IsNonneg]

@[simp] theorem isZero_zero {p : Parity} {L : Type u} (h : p = .odd) :
    (Layer.zero h : Layer p L).IsZero = True := eq_true rfl
@[simp] theorem isZero_zero_odd {L : Type u} : (0 : Layer .odd L).IsZero = True := eq_true rfl
@[simp] theorem not_isZero_pos {p : Parity} {L : Type u} (r : L) :
    ¬ (Layer.pos r : Layer p L).IsZero := by simp [IsZero]
@[simp] theorem not_isZero_neg {p : Parity} {L : Type u} (r : L) :
    ¬ (Layer.neg r : Layer p L).IsZero := by simp [IsZero]
@[simp] theorem not_isZero_even {L : Type u} (a : Layer .even L) : ¬ a.IsZero := by
  cases a with | neg _ | pos _ => simp [IsZero] | zero h => cases h

theorem isZero_iff_exists {p : Parity} {L : Type u} (a : Layer p L) :
    a.IsZero ↔ ∃ h : p = .odd, a = .zero h := by
  cases a with
  | neg _ => simp [IsZero]
  | zero h => exact ⟨fun _ => ⟨h, rfl⟩, fun _ => rfl⟩
  | pos _ => simp [IsZero]

@[simp] theorem isZero_neg_iff {p : Parity} {L : Type u} (a : Layer p L) :
    (-a).IsZero ↔ a.IsZero := by cases a <;> simp [IsZero]
@[simp] theorem neg_eq_self_iff {p : Parity} {L : Type u} (a : Layer p L) : -a = a ↔ a.IsZero := by
  cases a <;> simp

/-- Graded partial order on `Layer p L` satisfying `-r < 0 < s` with elements of `L` mutually
incomparable and elements of `-L` mutually incomparable. -/
instance instPartialOrder {p : Parity} {L : Type u} : PartialOrder (Layer p L) where
  le a b := a = b ∨ a.grade < b.grade
  lt a b := a.grade < b.grade
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab <;> rcases hbc with rfl | hbc
    · exact Or.inl rfl
    · exact Or.inr hbc
    · exact Or.inr hab
    · exact Or.inr (hab.trans hbc)
  lt_iff_le_not_ge a b := ⟨fun h => ⟨Or.inr h, by rintro (rfl | h') <;> omega⟩,
    fun ⟨h, hnot⟩ => h.resolve_left fun h' => hnot (h' ▸ Or.inl rfl)⟩
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab; · rfl
    rcases hba with rfl | hba <;> omega

theorem le_def {p : Parity} {L : Type u} (a b : Layer p L) :
    a ≤ b ↔ a = b ∨ a.grade < b.grade := Iff.rfl
theorem lt_def {p : Parity} {L : Type u} (a b : Layer p L) : a < b ↔ a.grade < b.grade := Iff.rfl

@[simp] theorem neg_lt_zero {p : Parity} {L : Type u} (r : L) (h : p = .odd) :
    (Layer.neg r : Layer p L) < .zero h := by simp [lt_def]
@[simp] theorem zero_lt_pos {p : Parity} {L : Type u} (h : p = .odd) (r : L) :
    (Layer.zero h : Layer p L) < .pos r := by simp [lt_def]
@[simp] theorem neg_lt_pos {p : Parity} {L : Type u} (r s : L) :
    (Layer.neg r : Layer p L) < .pos s := by simp [lt_def]
@[simp] theorem not_pos_lt_pos {p : Parity} {L : Type u} (r s : L) :
    ¬ ((Layer.pos r : Layer p L) < .pos s) := by simp [lt_def]
@[simp] theorem not_neg_lt_neg {p : Parity} {L : Type u} (r s : L) :
    ¬ ((Layer.neg r : Layer p L) < .neg s) := by simp [lt_def]
@[simp] theorem pos_le_pos_iff {p : Parity} {L : Type u} (r s : L) :
    (Layer.pos r : Layer p L) ≤ .pos s ↔ r = s := by simp [le_def]
@[simp] theorem neg_le_neg_layer_iff {p : Parity} {L : Type u} (r s : L) :
    (Layer.neg r : Layer p L) ≤ .neg s ↔ r = s := by simp [le_def]
@[simp] theorem neg_lt_neg_layer_iff {p : Parity} {L : Type u} (a b : Layer p L) :
    -a < -b ↔ b < a := by simp only [lt_def, grade_neg]; omega
@[simp] theorem neg_le_neg_iff {p : Parity} {L : Type u} (a b : Layer p L) :
    -a ≤ -b ↔ b ≤ a := by
  simp only [le_def, neg_inj, grade_neg, eq_comm]
  exact or_congr_right ⟨fun h => by omega, fun h => by omega⟩

end Layer

/-- Extended ambient coordinates $\bar{L}^\dagger = [-\infty, +\infty] = L^\dagger \cup
\{\pm\infty\}$ (or $\bar{L}^\ddagger$ when `p = .even`). -/
inductive ExtCoord (p : Parity) (L : Type u) : Type u
  | negInf : ExtCoord p L
  | inner : Layer p L → ExtCoord p L
  | posInf : ExtCoord p L
  deriving DecidableEq

/-- Extreme ambient coordinate `-∞` or `+∞` associated to a formal `Sign`. -/
def Sign.toExtCoord {p : Parity} {L : Type u} : Sign → ExtCoord p L
  | .neg => .negInf | .pos => .posInf

namespace Sign

theorem toExtCoord_def {p : Parity} {L : Type u} (s : Sign) :
    (s.toExtCoord : ExtCoord p L) = match s with | .neg => .negInf | .pos => .posInf := rfl
@[simp] theorem toExtCoord_neg_val {p : Parity} {L : Type u} :
    (Sign.neg.toExtCoord : ExtCoord p L) = .negInf := rfl
@[simp] theorem toExtCoord_pos_val {p : Parity} {L : Type u} :
    (Sign.pos.toExtCoord : ExtCoord p L) = .posInf := rfl

theorem toExtCoord_injective {p : Parity} {L : Type u} :
    Function.Injective (Sign.toExtCoord (p := p) (L := L)) := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

@[simp] theorem toExtCoord_inj {p : Parity} {L : Type u} {a b : Sign} :
    (a.toExtCoord : ExtCoord p L) = b.toExtCoord ↔ a = b := toExtCoord_injective.eq_iff

end Sign

namespace ExtCoord

/-- Zero instance on `ExtCoord .odd L` representing the central coordinate `0`. -/
instance instZeroOdd {L : Type u} : Zero (ExtCoord .odd L) where zero := .inner 0

theorem zero_odd_def {L : Type u} : (0 : ExtCoord .odd L) = .inner 0 := rfl

/-- Predicate identifying strictly internal coordinates (`≠ ±∞`). -/
def IsInner {p : Parity} {L : Type u} : ExtCoord p L → Prop | .inner _ => True | _ => False

/-- Predicate identifying extreme boundary coordinates (`-∞` or `+∞`). -/
def IsExtreme {p : Parity} {L : Type u} : ExtCoord p L → Prop | .inner _ => False | _ => True

/-- Unconditional decidability of `ExtCoord.IsInner` (independent of `DecidableEq L`). -/
instance instDecidableIsInner {p : Parity} {L : Type u} (x : ExtCoord p L) : Decidable x.IsInner :=
  match x with | .negInf => isFalse nofun | .inner _ => isTrue trivial | .posInf => isFalse nofun

/-- Unconditional decidability of `ExtCoord.IsExtreme` (independent of `DecidableEq L`). -/
instance instDecidableIsExtreme {p : Parity} {L : Type u} (x : ExtCoord p L) :
    Decidable x.IsExtreme :=
  match x with | .negInf => isTrue trivial | .inner _ => isFalse nofun | .posInf => isTrue trivial

@[simp] theorem isInner_inner {p : Parity} {L : Type u} (a : Layer p L) :
    (ExtCoord.inner a).IsInner := trivial
@[simp] theorem not_isInner_negInf {p : Parity} {L : Type u} :
    ¬ (ExtCoord.negInf : ExtCoord p L).IsInner := nofun
@[simp] theorem not_isInner_posInf {p : Parity} {L : Type u} :
    ¬ (ExtCoord.posInf : ExtCoord p L).IsInner := nofun
@[simp] theorem not_isInner_toExtCoord {p : Parity} {L : Type u} (s : Sign) :
    ¬ (s.toExtCoord : ExtCoord p L).IsInner := by cases s <;> simp

@[simp] theorem isExtreme_negInf {p : Parity} {L : Type u} :
    (ExtCoord.negInf : ExtCoord p L).IsExtreme := trivial
@[simp] theorem isExtreme_posInf {p : Parity} {L : Type u} :
    (ExtCoord.posInf : ExtCoord p L).IsExtreme := trivial
@[simp] theorem not_isExtreme_inner {p : Parity} {L : Type u} (a : Layer p L) :
    ¬ (ExtCoord.inner a).IsExtreme := nofun
@[simp] theorem isExtreme_toExtCoord {p : Parity} {L : Type u} (s : Sign) :
    (s.toExtCoord : ExtCoord p L).IsExtreme := by cases s <;> simp

theorem isInner_iff {p : Parity} {L : Type u} (x : ExtCoord p L) :
    x.IsInner ↔ ∃ a : Layer p L, x = .inner a := by cases x <;> simp

theorem isExtreme_iff {p : Parity} {L : Type u} (x : ExtCoord p L) :
    x.IsExtreme ↔ ∃ s : Sign, x = s.toExtCoord := by
  constructor
  · cases x with
    | negInf => exact fun _ => ⟨.neg, rfl⟩
    | inner _ => simp
    | posInf => exact fun _ => ⟨.pos, rfl⟩
  · rintro ⟨s, rfl⟩; exact isExtreme_toExtCoord s

@[simp] theorem not_isInner_iff_isExtreme {p : Parity} {L : Type u} (x : ExtCoord p L) :
    ¬ x.IsInner ↔ x.IsExtreme := by cases x <;> simp
@[simp] theorem not_isExtreme_iff_isInner {p : Parity} {L : Type u} (x : ExtCoord p L) :
    ¬ x.IsExtreme ↔ x.IsInner := by cases x <;> simp

/-- Reflection `-` on `ExtCoord p L` swapping `negInf` and `posInf` and negating `inner` layers. -/
instance instNeg {p : Parity} {L : Type u} : Neg (ExtCoord p L) where
  neg | .negInf => .posInf | .inner a => .inner (-a) | .posInf => .negInf

/-- Reflection on `ExtCoord p L` is involutive. -/
instance instInvolutiveNeg {p : Parity} {L : Type u} : InvolutiveNeg (ExtCoord p L) where
  neg_neg | .negInf => rfl | .inner a => congrArg inner (neg_neg a) | .posInf => rfl

@[simp] theorem neg_negInf {p : Parity} {L : Type u} :
    -(ExtCoord.negInf : ExtCoord p L) = .posInf := rfl
@[simp] theorem neg_inner {p : Parity} {L : Type u} (a : Layer p L) :
    -(ExtCoord.inner a) = .inner (-a) := rfl
@[simp] theorem neg_posInf {p : Parity} {L : Type u} :
    -(ExtCoord.posInf : ExtCoord p L) = .negInf := rfl
@[simp] theorem neg_zero_odd {L : Type u} : -(0 : ExtCoord .odd L) = 0 := rfl
@[simp] theorem neg_toExtCoord {p : Parity} {L : Type u} (s : Sign) :
    -(s.toExtCoord : ExtCoord p L) = (-s).toExtCoord := by cases s <;> rfl
@[simp] theorem actNeg_toExtCoord {p : Parity} {L : Type u} (s₁ s₂ : Sign) :
    s₁.actNeg (s₂.toExtCoord : ExtCoord p L) = (s₁.mul s₂).toExtCoord := by
  cases s₁ <;> cases s₂ <;> rfl
@[simp] theorem isInner_neg_iff {p : Parity} {L : Type u} (x : ExtCoord p L) :
    (-x).IsInner ↔ x.IsInner := by cases x <;> simp
@[simp] theorem isExtreme_neg_iff {p : Parity} {L : Type u} (x : ExtCoord p L) :
    (-x).IsExtreme ↔ x.IsExtreme := by cases x <;> simp
@[simp] theorem isInner_actNeg_iff {p : Parity} {L : Type u} (s : Sign) (x : ExtCoord p L) :
    (s.actNeg x).IsInner ↔ x.IsInner := by cases s <;> simp
@[simp] theorem isExtreme_actNeg_iff {p : Parity} {L : Type u} (s : Sign) (x : ExtCoord p L) :
    (s.actNeg x).IsExtreme ↔ x.IsExtreme := by cases s <;> simp

/-- Coarse integer grade of an extended coordinate in `{-2, -1, 0, 1, 2}`. -/
def grade {p : Parity} {L : Type u} : ExtCoord p L → ℤ
  | .negInf => -2 | .inner a => a.grade | .posInf => 2

theorem grade_def {p : Parity} {L : Type u} (x : ExtCoord p L) :
    x.grade = match x with | .negInf => -2 | .inner a => a.grade | .posInf => 2 := rfl
@[simp] theorem grade_negInf {p : Parity} {L : Type u} :
    (ExtCoord.negInf : ExtCoord p L).grade = -2 := rfl
@[simp] theorem grade_inner {p : Parity} {L : Type u} (a : Layer p L) :
    (ExtCoord.inner a).grade = a.grade := rfl
@[simp] theorem grade_posInf {p : Parity} {L : Type u} :
    (ExtCoord.posInf : ExtCoord p L).grade = 2 := rfl
@[simp] theorem grade_zero_odd {L : Type u} : (0 : ExtCoord .odd L).grade = 0 := rfl
@[simp] theorem grade_toExtCoord {p : Parity} {L : Type u} (s : Sign) :
    (s.toExtCoord : ExtCoord p L).grade = 2 * s.toInt := by cases s <;> rfl
@[simp] theorem grade_neg {p : Parity} {L : Type u} (x : ExtCoord p L) : (-x).grade = -x.grade := by
  cases x <;> simp
@[simp] theorem grade_actNeg {p : Parity} {L : Type u} (s : Sign) (x : ExtCoord p L) :
    (s.actNeg x).grade = s.toInt * x.grade := by cases s <;> simp

theorem grade_bounds {p : Parity} {L : Type u} (x : ExtCoord p L) :
    -2 ≤ x.grade ∧ x.grade ≤ 2 := by
  cases x with
  | negInf | posInf => simp [grade]
  | inner a => have := a.grade_bounds; simp only [grade]; omega

/-- Predicate identifying strictly positive extended coordinates (`r ∈ L` or `+∞`). -/
def IsPos {p : Parity} {L : Type u} (x : ExtCoord p L) : Prop := 0 < x.grade
/-- Predicate identifying non-negative extended coordinates (`0`, `r ∈ L`, or `+∞`). -/
def IsNonneg {p : Parity} {L : Type u} (x : ExtCoord p L) : Prop := 0 ≤ x.grade
/-- Predicate identifying the central coordinate `0`. -/
def IsZero {p : Parity} {L : Type u} (x : ExtCoord p L) : Prop := x.grade = 0

theorem isPos_def {p : Parity} {L : Type u} (x : ExtCoord p L) : x.IsPos ↔ 0 < x.grade := Iff.rfl
theorem isNonneg_def {p : Parity} {L : Type u} (x : ExtCoord p L) : x.IsNonneg ↔ 0 ≤ x.grade :=
  Iff.rfl
theorem isZero_def {p : Parity} {L : Type u} (x : ExtCoord p L) : x.IsZero ↔ x.grade = 0 := Iff.rfl

@[simp] theorem isPos_posInf {p : Parity} {L : Type u} :
    (ExtCoord.posInf : ExtCoord p L).IsPos := by simp [IsPos]
@[simp] theorem not_isPos_negInf {p : Parity} {L : Type u} :
    ¬ (ExtCoord.negInf : ExtCoord p L).IsPos := by simp [IsPos]
@[simp] theorem isPos_inner {p : Parity} {L : Type u} (a : Layer p L) :
    (ExtCoord.inner a).IsPos ↔ a.IsPos := by cases a <;> simp [IsPos, Layer.IsPos]
@[simp] theorem isNonneg_posInf {p : Parity} {L : Type u} :
    (ExtCoord.posInf : ExtCoord p L).IsNonneg := by simp [IsNonneg]
@[simp] theorem not_isNonneg_negInf {p : Parity} {L : Type u} :
    ¬ (ExtCoord.negInf : ExtCoord p L).IsNonneg := by simp [IsNonneg]
@[simp] theorem isNonneg_inner {p : Parity} {L : Type u} (a : Layer p L) :
    (ExtCoord.inner a).IsNonneg ↔ a.IsNonneg := Iff.rfl
@[simp] theorem not_isZero_negInf {p : Parity} {L : Type u} :
    ¬ (ExtCoord.negInf : ExtCoord p L).IsZero := by simp [IsZero]
@[simp] theorem not_isZero_posInf {p : Parity} {L : Type u} :
    ¬ (ExtCoord.posInf : ExtCoord p L).IsZero := by simp [IsZero]
@[simp] theorem not_isZero_toExtCoord {p : Parity} {L : Type u} (s : Sign) :
    ¬ (s.toExtCoord : ExtCoord p L).IsZero := by cases s <;> simp
@[simp] theorem isZero_inner {p : Parity} {L : Type u} (a : Layer p L) :
    (ExtCoord.inner a).IsZero ↔ a.IsZero := Iff.rfl
theorem isZero_zero_odd {L : Type u} : (0 : ExtCoord .odd L).IsZero := rfl
@[simp] theorem not_isZero_even {L : Type u} (x : ExtCoord .even L) : ¬ x.IsZero := by
  cases x with | negInf | posInf => simp [IsZero] | inner a => exact a.not_isZero_even

theorem isZero_iff_exists {p : Parity} {L : Type u} (x : ExtCoord p L) :
    x.IsZero ↔ ∃ h : p = .odd, x = .inner (.zero h) := by
  cases x with
  | negInf | posInf => simp
  | inner a => simp [Layer.isZero_iff_exists]

theorem eq_of_isZero {p : Parity} {L : Type u} {x y : ExtCoord p L}
    (hx : x.IsZero) (hy : y.IsZero) : x = y := by
  obtain ⟨h₁, rfl⟩ := (isZero_iff_exists x).mp hx
  obtain ⟨h₂, rfl⟩ := (isZero_iff_exists y).mp hy
  rfl

@[simp] theorem isZero_odd_iff {L : Type u} (x : ExtCoord .odd L) : x.IsZero ↔ x = 0 := by
  rw [isZero_iff_exists]; exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨rfl, hx⟩⟩
@[simp] theorem isZero_neg_iff {p : Parity} {L : Type u} (x : ExtCoord p L) :
    (-x).IsZero ↔ x.IsZero := by cases x <;> simp
@[simp] theorem isZero_actNeg_iff {p : Parity} {L : Type u} (s : Sign) (x : ExtCoord p L) :
    (s.actNeg x).IsZero ↔ x.IsZero := by cases s <;> simp
@[simp] theorem neg_eq_self_iff {p : Parity} {L : Type u} (x : ExtCoord p L) : -x = x ↔ x.IsZero :=
  by cases x <;> simp

/-- Graded partial order on `ExtCoord p L` satisfying `-∞ < -r < 0 < s < +∞`. -/
instance instPartialOrder {p : Parity} {L : Type u} : PartialOrder (ExtCoord p L) where
  le x y := x = y ∨ x.grade < y.grade
  lt x y := x.grade < y.grade
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy <;> rcases hyz with rfl | hyz
    · exact Or.inl rfl
    · exact Or.inr hyz
    · exact Or.inr hxy
    · exact Or.inr (hxy.trans hyz)
  lt_iff_le_not_ge x y := ⟨fun h => ⟨Or.inr h, by rintro (rfl | h') <;> omega⟩,
    fun ⟨h, hnot⟩ => h.resolve_left fun h' => hnot (h' ▸ Or.inl rfl)⟩
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | hxy; · rfl
    rcases hyx with rfl | hyx <;> omega

theorem le_def {p : Parity} {L : Type u} (x y : ExtCoord p L) :
    x ≤ y ↔ x = y ∨ x.grade < y.grade := Iff.rfl
theorem lt_def {p : Parity} {L : Type u} (x y : ExtCoord p L) : x < y ↔ x.grade < y.grade := Iff.rfl

@[simp] theorem inner_lt_inner_iff {p : Parity} {L : Type u} (a b : Layer p L) :
    ExtCoord.inner a < .inner b ↔ a < b := Iff.rfl
@[simp] theorem inner_le_inner_iff {p : Parity} {L : Type u} (a b : Layer p L) :
    ExtCoord.inner a ≤ .inner b ↔ a ≤ b := by simp [le_def, Layer.le_def]
@[simp] theorem neg_lt_neg_iff {p : Parity} {L : Type u} (x y : ExtCoord p L) :
    -x < -y ↔ y < x := by simp only [lt_def, grade_neg]; omega
@[simp] theorem neg_le_neg_ext_iff {p : Parity} {L : Type u} (x y : ExtCoord p L) :
    -x ≤ -y ↔ y ≤ x := by
  simp only [le_def, neg_inj, grade_neg, eq_comm]
  exact or_congr_right ⟨fun h => by omega, fun h => by omega⟩
@[simp] theorem negInf_lt_inner {p : Parity} {L : Type u} (a : Layer p L) :
    ExtCoord.negInf < .inner a := by
  have := a.grade_bounds; simp only [lt_def, grade_negInf, grade_inner]; omega
@[simp] theorem inner_lt_posInf {p : Parity} {L : Type u} (a : Layer p L) :
    ExtCoord.inner a < .posInf := by
  have := a.grade_bounds; simp only [lt_def, grade_inner, grade_posInf]; omega
@[simp] theorem negInf_lt_posInf {p : Parity} {L : Type u} :
    (ExtCoord.negInf : ExtCoord p L) < .posInf := by simp [lt_def]
@[simp] theorem negInf_le {p : Parity} {L : Type u} (x : ExtCoord p L) : .negInf ≤ x := by
  cases x with
  | negInf => exact le_rfl
  | inner a => exact (negInf_lt_inner a).le
  | posInf => exact negInf_lt_posInf.le
@[simp] theorem le_posInf {p : Parity} {L : Type u} (x : ExtCoord p L) : x ≤ .posInf := by
  cases x with
  | negInf => exact negInf_lt_posInf.le
  | inner a => exact (inner_lt_posInf a).le
  | posInf => exact le_rfl
@[simp] theorem zero_lt_odd_iff {L : Type u} (x : ExtCoord .odd L) : 0 < x ↔ x.IsPos := Iff.rfl
@[simp] theorem zero_le_odd_iff {L : Type u} (x : ExtCoord .odd L) : 0 ≤ x ↔ x.IsNonneg := by
  rw [le_def, isNonneg_def, grade_zero_odd, eq_comm, ← isZero_odd_iff, isZero_def]; omega

end ExtCoord

end Papers.arxiv_2502_01650

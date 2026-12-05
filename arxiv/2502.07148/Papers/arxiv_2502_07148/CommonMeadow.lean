module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan A Bergstra, John V Tucker, "Expressing
   entropy and cross-entropy in expansions of common meadows", arXiv:2502.07148 (v1),
   https://arxiv.org/abs/2502.07148. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common Meadows and Auxiliary Operators on Real Numbers

Formalizes the common meadow construction $K_\bot = K \cup \{\bot\}$ over a field $K$ (in
particular $\mathbb{R}_\bot$), its expansion with totalized binary logarithm $\log_2$, the
conditional operator $x \lhd y \rhd z$, left-sequential multiplication $x \leftmult y$, the sign
operator $\mathsf{s}(x)$, and the two-variable auxiliary operator $f(x, y)$ used to express
entropy and cross-entropy.

## Main declarations

- `CommonMeadow`: carrier $K \cup \{\bot\}$ represented as `Option K`, with absorptive arithmetic
  operations `0`, `1`, `+`, `-`, `*`, `/`, natural-number casts, and natural-number powers.
- `meadowLog2`: totalized binary logarithm on `CommonMeadow ℝ` sending $x > 0$ to
  $\mathrm{some}(\log_2 x)$ and $x \le 0$ or $\bot$ to $\bot$.
- `condOp`: ternary conditional operator $x \lhd y \rhd z$ branching on $y = 0$,
  $y \notin \{0, \bot\}$, and $y = \bot$.
- `leftSeqMul`: left-sequential multiplication $x \leftmult y = (x \cdot y) \lhd x \rhd 0$.
- `meadowSign`, `meadowSignSq`: sign operator $\mathsf{s}(x)$ and its square $\mathsf{s}^2(x)$.
- `logSqAux`: binary operator $f(x, y) = x \leftmult (\log_2(y^2)/2) + 0 \cdot y$ and its
  closed form in terms of $\mathsf{s}^2$ and $\log_2$.

## Source correspondence

In `main.tex` (`arXiv:2502.07148v1`):
- Section 2 (`\label{common_meadows}`): `CommonMeadow`, `CommonMeadow.bot`, `CommonMeadow.ofVal`,
  `meadowLog2`, and absorptive meadow laws.
- Section 3.2 (`\label{two_conditional_operators}`): `condOp`, `condOp_bot_zero_one`,
  `leftSeqMul`, `leftSeqMul_zero_left`, `leftSeqMul_bot_left`, `leftSeqMul_ofVal_of_ne_zero`.
- Section 5.3 (`\label{adding_sign}`): `meadowSign`, `meadowSignSq`,
  `meadowSignSq_eq_leftSeqMul_inv`, `condOp_eq_meadowSignSq`.
- Section 6 (`\label{observations}`, `\label{Prop-on-f}`): `logSqAux`, `logSqAux_bot_left`,
  `logSqAux_bot_right`, `logSqAux_eq_signSq_form`.
-/

@[expose] public section

namespace Papers.arxiv_2502_07148

/-- Carrier $K_\bot = K \cup \{\bot\}$ of a common meadow over $K$, with `none` representing the
absorptive default peripheral value $\bot$ and `some x` representing an ordinary element
$x \in K$. -/
abbrev CommonMeadow (K : Type*) := Option K

namespace CommonMeadow

section Core

variable {K : Type*}

/-- The default peripheral value $\bot$ of a common meadow. -/
def bot : CommonMeadow K := none

/-- Definitional unfolding of `CommonMeadow.bot`. -/
lemma bot_def : (bot : CommonMeadow K) = none := rfl

/-- Embed an ordinary element $x \in K$ into $K_\bot$. -/
def ofVal (x : K) : CommonMeadow K := some x

/-- Definitional unfolding of `CommonMeadow.ofVal`. -/
lemma ofVal_def (x : K) : ofVal x = some x := rfl

lemma none_eq_bot : (none : CommonMeadow K) = bot := rfl

lemma some_eq_ofVal (x : K) : (some x : CommonMeadow K) = ofVal x := rfl

@[simp]
lemma ofVal_ne_bot (x : K) : ofVal x ≠ (bot : CommonMeadow K) := Option.some_ne_none x

@[simp]
lemma bot_ne_ofVal (x : K) : (bot : CommonMeadow K) ≠ ofVal x := (ofVal_ne_bot x).symm

@[simp]
lemma ofVal_inj {x y : K} : ofVal x = ofVal y ↔ x = y := Option.some_inj

/-- Case analysis principle for elements of `CommonMeadow K`. -/
def casesOnVal {motive : CommonMeadow K → Sort*} (a : CommonMeadow K)
    (hbot : motive bot) (hval : ∀ x : K, motive (ofVal x)) : motive a :=
  Option.casesOn a hbot hval

end Core

section RingOps

variable {K : Type*}

/-- Additive identity $0$ in $K_\bot$. -/
def zero [Zero K] : CommonMeadow K := ofVal 0

/-- Multiplicative identity $1$ in $K_\bot$. -/
def one [One K] : CommonMeadow K := ofVal 1

/-- Natural number cast in $K_\bot$. -/
def natCast [NatCast K] (n : ℕ) : CommonMeadow K := ofVal (n : K)

/-- Absorptive addition in $K_\bot$. -/
def add [Add K] : CommonMeadow K → CommonMeadow K → CommonMeadow K
  | some x, some y => some (x + y)
  | _, _ => none

/-- Absorptive negation in $K_\bot$. -/
def neg [Neg K] : CommonMeadow K → CommonMeadow K
  | some x => some (-x)
  | none => none

/-- Absorptive subtraction in $K_\bot$. -/
def sub [Sub K] : CommonMeadow K → CommonMeadow K → CommonMeadow K
  | some x, some y => some (x - y)
  | _, _ => none

/-- Absorptive multiplication in $K_\bot$. -/
def mul [Mul K] : CommonMeadow K → CommonMeadow K → CommonMeadow K
  | some x, some y => some (x * y)
  | _, _ => none

/-- Absorptive natural-number power in $K_\bot$ with $x^0 = 1$ for $x \neq \bot$ and
$\bot^0 = \bot$. -/
def npow [One K] [Mul K] : ℕ → CommonMeadow K → CommonMeadow K
  | 0, some _ => some 1
  | 0, none => none
  | n + 1, a => mul (npow n a) a

/-- Totalized meadow division in $K_\bot$, returning $\bot$ when dividing by $0$ or when either
argument is $\bot$. -/
def div [Zero K] [Div K] [DecidableEq K] : CommonMeadow K → CommonMeadow K → CommonMeadow K
  | some x, some y => if y = 0 then none else some (x / y)
  | _, _ => none

/-- `Zero` instance for `CommonMeadow K`. -/
scoped instance instZero [Zero K] : Zero (CommonMeadow K) := ⟨zero⟩

/-- `One` instance for `CommonMeadow K`. -/
scoped instance instOne [One K] : One (CommonMeadow K) := ⟨one⟩

/-- `NatCast` instance for `CommonMeadow K`. -/
scoped instance instNatCast [NatCast K] : NatCast (CommonMeadow K) := ⟨natCast⟩

/-- `OfNat` instance for `CommonMeadow K` at numerals `n ≥ 2`. -/
scoped instance instOfNat [NatCast K] (n : ℕ) [h : n.AtLeastTwo] :
    OfNat (CommonMeadow K) n :=
  have : 2 ≤ n := h.prop
  ⟨natCast n⟩

/-- `Add` instance for `CommonMeadow K`. -/
scoped instance instAdd [Add K] : Add (CommonMeadow K) := ⟨add⟩

/-- `Neg` instance for `CommonMeadow K`. -/
scoped instance instNeg [Neg K] : Neg (CommonMeadow K) := ⟨neg⟩

/-- `Sub` instance for `CommonMeadow K`. -/
scoped instance instSub [Sub K] : Sub (CommonMeadow K) := ⟨sub⟩

/-- `Mul` instance for `CommonMeadow K`. -/
scoped instance instMul [Mul K] : Mul (CommonMeadow K) := ⟨mul⟩

/-- `Pow` instance for `CommonMeadow K` by natural numbers. -/
scoped instance instPow [One K] [Mul K] : Pow (CommonMeadow K) ℕ := ⟨fun a n ↦ npow n a⟩

/-- `Div` instance for `CommonMeadow K`. -/
scoped instance instDiv [Zero K] [Div K] [DecidableEq K] : Div (CommonMeadow K) := ⟨div⟩

@[simp] lemma zero_eq_ofVal [Zero K] : (0 : CommonMeadow K) = ofVal 0 := rfl
@[simp] lemma one_eq_ofVal [One K] : (1 : CommonMeadow K) = ofVal 1 := rfl
@[simp] lemma natCast_eq_ofVal [NatCast K] (n : ℕ) : (n : CommonMeadow K) = ofVal (n : K) := rfl
@[simp] lemma ofNat_eq_ofVal [NatCast K] (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : CommonMeadow K) = ofVal (OfNat.ofNat n : K) := rfl

@[simp] lemma add_bot_left [Add K] (a : CommonMeadow K) : bot + a = bot := by
  rcases a with _ | x <;> rfl

@[simp] lemma add_bot_right [Add K] (a : CommonMeadow K) : a + bot = bot := by
  rcases a with _ | x <;> rfl

@[simp] lemma add_ofVal [Add K] (x y : K) : ofVal x + ofVal y = ofVal (x + y) := rfl

@[simp] lemma neg_bot [Neg K] : -(bot : CommonMeadow K) = bot := rfl
@[simp] lemma neg_ofVal [Neg K] (x : K) : -(ofVal x) = ofVal (-x) := rfl

@[simp] lemma sub_bot_left [Sub K] (a : CommonMeadow K) : bot - a = bot := by
  rcases a with _ | x <;> rfl

@[simp] lemma sub_bot_right [Sub K] (a : CommonMeadow K) : a - bot = bot := by
  rcases a with _ | x <;> rfl

@[simp] lemma sub_ofVal [Sub K] (x y : K) : ofVal x - ofVal y = ofVal (x - y) := rfl

@[simp] lemma mul_bot_left [Mul K] (a : CommonMeadow K) : bot * a = bot := by
  rcases a with _ | x <;> rfl

@[simp] lemma mul_bot_right [Mul K] (a : CommonMeadow K) : a * bot = bot := by
  rcases a with _ | x <;> rfl

@[simp] lemma mul_ofVal [Mul K] (x y : K) : ofVal x * ofVal y = ofVal (x * y) := rfl

@[simp] lemma pow_zero_ofVal [One K] [Mul K] (x : K) : (ofVal x) ^ 0 = 1 := rfl
@[simp] lemma pow_zero_bot [One K] [Mul K] : (bot : CommonMeadow K) ^ 0 = bot := rfl
@[simp] lemma pow_succ_eq [One K] [Mul K] (a : CommonMeadow K) (n : ℕ) :
    a ^ (n + 1) = a ^ n * a := rfl

@[simp] lemma pow_ofVal [Monoid K] (x : K) (n : ℕ) : (ofVal x) ^ n = ofVal (x ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero_ofVal, _root_.pow_zero, one_eq_ofVal]
  | succ n ih =>
    rw [pow_succ_eq, ih, mul_ofVal, _root_.pow_succ]

lemma pow_bot_succ [One K] [Mul K] (n : ℕ) : (bot : CommonMeadow K) ^ (n + 1) = bot := by
  simp

@[simp] lemma div_bot_left [Zero K] [Div K] [DecidableEq K] (a : CommonMeadow K) :
    bot / a = bot := by
  rcases a with _ | x <;> rfl

@[simp] lemma div_bot_right [Zero K] [Div K] [DecidableEq K] (a : CommonMeadow K) :
    a / bot = bot := by
  rcases a with _ | x <;> rfl

lemma div_ofVal_zero [Zero K] [Div K] [DecidableEq K] (x : K) :
    ofVal x / ofVal 0 = bot := by
  change (if (0 : K) = 0 then none else some (x / 0)) = none
  simp

lemma div_zero_right [Zero K] [Div K] [DecidableEq K] (a : CommonMeadow K) :
    a / 0 = bot := by
  rcases a with _ | x
  · rfl
  · exact div_ofVal_zero x

@[simp] lemma div_ofVal_of_zero_right [Zero K] [Div K] [DecidableEq K] (a : CommonMeadow K) :
    a / ofVal 0 = bot :=
  div_zero_right a

@[simp] lemma div_ofVal_of_ne_zero [Zero K] [Div K] [DecidableEq K] (x : K) {y : K}
    (hy : y ≠ 0) : ofVal x / ofVal y = ofVal (x / y) := by
  change (if y = 0 then none else some (x / y)) = some (x / y)
  simp [hy]

end RingOps

section FieldLaws

variable {K : Type*} [Field K]

/-- Addition in `CommonMeadow K` is associative. -/
theorem add_assoc (a b c : CommonMeadow K) : a + b + c = a + (b + c) := by
  rcases a with _ | x <;> rcases b with _ | y <;> rcases c with _ | z <;>
    simp [none_eq_bot, some_eq_ofVal, _root_.add_assoc]

/-- Addition in `CommonMeadow K` is commutative. -/
theorem add_comm (a b : CommonMeadow K) : a + b = b + a := by
  rcases a with _ | x <;> rcases b with _ | y <;>
    simp [none_eq_bot, some_eq_ofVal, _root_.add_comm]

/-- Left additive identity in `CommonMeadow K`. -/
theorem zero_add (a : CommonMeadow K) : 0 + a = a := by
  rcases a with _ | x <;> simp [none_eq_bot, some_eq_ofVal]

@[simp]
theorem ofVal_zero_add (a : CommonMeadow K) : ofVal 0 + a = a :=
  zero_add a

/-- Right additive identity in `CommonMeadow K`. -/
theorem add_zero (a : CommonMeadow K) : a + 0 = a := by
  rcases a with _ | x <;> simp [none_eq_bot, some_eq_ofVal]

@[simp]
theorem add_ofVal_zero (a : CommonMeadow K) : a + ofVal 0 = a :=
  add_zero a

/-- Multiplication in `CommonMeadow K` is associative. -/
theorem mul_assoc (a b c : CommonMeadow K) : a * b * c = a * (b * c) := by
  rcases a with _ | x <;> rcases b with _ | y <;> rcases c with _ | z <;>
    simp [none_eq_bot, some_eq_ofVal, _root_.mul_assoc]

/-- Multiplication in `CommonMeadow K` is commutative. -/
theorem mul_comm (a b : CommonMeadow K) : a * b = b * a := by
  rcases a with _ | x <;> rcases b with _ | y <;>
    simp [none_eq_bot, some_eq_ofVal, _root_.mul_comm]

/-- Left multiplicative identity in `CommonMeadow K`. -/
theorem one_mul (a : CommonMeadow K) : 1 * a = a := by
  rcases a with _ | x <;> simp [none_eq_bot, some_eq_ofVal]

@[simp]
theorem ofVal_one_mul (a : CommonMeadow K) : ofVal 1 * a = a :=
  one_mul a

/-- Right multiplicative identity in `CommonMeadow K`. -/
theorem mul_one (a : CommonMeadow K) : a * 1 = a := by
  rcases a with _ | x <;> simp [none_eq_bot, some_eq_ofVal]

@[simp]
theorem mul_ofVal_one (a : CommonMeadow K) : a * ofVal 1 = a :=
  mul_one a

/-- Left distributivity holds unconditionally in `CommonMeadow K`. -/
theorem left_distrib (a b c : CommonMeadow K) : a * (b + c) = a * b + a * c := by
  rcases a with _ | x <;> rcases b with _ | y <;> rcases c with _ | z <;>
    simp [none_eq_bot, some_eq_ofVal, _root_.left_distrib]

/-- Right distributivity holds unconditionally in `CommonMeadow K`. -/
theorem right_distrib (a b c : CommonMeadow K) : (a + b) * c = a * c + b * c := by
  rcases a with _ | x <;> rcases b with _ | y <;> rcases c with _ | z <;>
    simp [none_eq_bot, some_eq_ofVal, _root_.right_distrib]

/-- Subtraction equals addition of the additive inverse in `CommonMeadow K`. -/
theorem sub_eq_add_neg (a b : CommonMeadow K) : a - b = a + -b := by
  rcases a with _ | x <;> rcases b with _ | y <;>
    simp [none_eq_bot, some_eq_ofVal, _root_.sub_eq_add_neg]

/-- `AddCommMonoid` instance for `CommonMeadow K`. -/
scoped instance instAddCommMonoid : AddCommMonoid (CommonMeadow K) where
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_comm := add_comm
  nsmul := nsmulRec

lemma bot_ne_zero : (bot : CommonMeadow K) ≠ 0 := bot_ne_ofVal 0

lemma zero_ne_bot : (0 : CommonMeadow K) ≠ bot := ofVal_ne_bot 0

lemma ofVal_eq_zero_iff {x : K} : (ofVal x : CommonMeadow K) = 0 ↔ x = 0 := ofVal_inj

lemma eq_zero_or_bot_or_ofVal_ne_zero (a : CommonMeadow K) :
    a = 0 ∨ a = bot ∨ ∃ x : K, x ≠ 0 ∧ a = ofVal x := by
  rcases a with _ | x
  · exact Or.inr (Or.inl rfl)
  · by_cases hx : x = 0
    · subst hx; exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)

/-- Double negation in `CommonMeadow K`. -/
@[simp]
theorem neg_neg (a : CommonMeadow K) : - -a = a := by
  rcases a with _ | x <;> simp [none_eq_bot, some_eq_ofVal]

/-- Characteristic common meadow identity $a + (-a) = 0 \cdot a$. -/
theorem add_neg_self (a : CommonMeadow K) : a + -a = 0 * a := by
  rcases a with _ | x <;> simp [none_eq_bot, some_eq_ofVal]

/-- Characteristic common meadow identity $(0 \cdot a) / a = 0 \cdot (a / a)$. -/
theorem zero_mul_div_self [DecidableEq K] (a : CommonMeadow K) :
    (0 * a) / a = 0 * (a / a) := by
  rcases a with _ | x
  · simp [none_eq_bot]
  · rw [some_eq_ofVal]
    by_cases hx : x = 0
    · subst hx; simp
    · simp [hx]

/-- Multiplicative inverse law $a \cdot (1 / a) = a / a$ in `CommonMeadow K`. -/
theorem mul_one_div (a : CommonMeadow K) [DecidableEq K] : a * (1 / a) = a / a := by
  rcases a with _ | x
  · simp [none_eq_bot]
  · rw [some_eq_ofVal]
    by_cases hx : x = 0
    · subst hx; simp
    · simp [hx, one_div]

/-- Division distributes over addition in `CommonMeadow K`: $(a + b) / c = a / c + b / c$. -/
theorem add_div [DecidableEq K] (a b c : CommonMeadow K) : (a + b) / c = a / c + b / c := by
  rcases a with _ | x <;> rcases b with _ | y <;> rcases c with _ | z <;>
    simp only [none_eq_bot, some_eq_ofVal, div_bot_left, div_bot_right, add_bot_left,
      add_bot_right]
  by_cases hz : z = 0
  · subst hz; simp
  · simp [hz, _root_.add_div]

/-- Product of quotients in `CommonMeadow K`:
$(a / b) \cdot (c / d) = (a \cdot c) / (b \cdot d)$. -/
theorem div_mul_div [DecidableEq K] (a b c d : CommonMeadow K) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rcases a with _ | x <;> rcases b with _ | y <;> rcases c with _ | z <;> rcases d with _ | w <;>
    simp only [none_eq_bot, some_eq_ofVal, div_bot_left, div_bot_right, mul_bot_left,
      mul_bot_right]
  by_cases hy : y = 0 <;> by_cases hw : w = 0
  · subst hy; subst hw; simp
  · subst hy; simp
  · subst hw; simp
  · simp [hy, hw, mul_eq_zero, _root_.div_mul_div_comm]

/-- Left nested division flattening in `CommonMeadow K`: $(a / b) / c = a / (b \cdot c)$. -/
theorem div_div_right [DecidableEq K] (a b c : CommonMeadow K) :
    (a / b) / c = a / (b * c) := by
  rcases a with _ | x <;> rcases b with _ | y <;> rcases c with _ | z <;>
    simp only [none_eq_bot, some_eq_ofVal, div_bot_left, div_bot_right, mul_bot_left,
      mul_bot_right]
  by_cases hy : y = 0 <;> by_cases hz : z = 0
  · subst hy; subst hz; simp
  · subst hy; simp
  · subst hz; rw [div_ofVal_of_ne_zero x hy, div_ofVal_zero, mul_ofVal, mul_zero, div_ofVal_zero]
  · simp [hy, hz, mul_eq_zero, _root_.div_div]

/-- Right nested division flattening in `CommonMeadow K`:
$a / (b / c) = (a \cdot c) / (b \cdot (c / c))$. -/
theorem div_div_left [DecidableEq K] (a b c : CommonMeadow K) :
    a / (b / c) = (a * c) / (b * (c / c)) := by
  rcases a with _ | x <;> rcases b with _ | y <;> rcases c with _ | z <;>
    simp only [none_eq_bot, some_eq_ofVal, div_bot_left, div_bot_right, mul_bot_left,
      mul_bot_right]
  by_cases hy : y = 0 <;> by_cases hz : z = 0
  · subst hy; subst hz; simp
  · subst hy; rw [div_ofVal_of_ne_zero 0 hz, div_ofVal_of_ne_zero z hz, div_self hz]; simp
  · subst hz; simp
  · rw [div_ofVal_of_ne_zero y hz, div_ofVal_of_ne_zero z hz, div_self hz, mul_ofVal_one,
      div_ofVal_of_ne_zero x (div_ne_zero hy hz), mul_ofVal, div_ofVal_of_ne_zero (x * z) hy,
      _root_.div_div_eq_mul_div]

end FieldLaws

section ExpandedOperators

/-- Totalized binary logarithm $\log_2$ on `CommonMeadow ℝ`, returning `ofVal (Real.logb 2 x)`
for $x > 0$ and `bot` for $x \le 0$ or $\bot$. -/
noncomputable def meadowLog2 : CommonMeadow ℝ → CommonMeadow ℝ
  | some x => by classical exact if 0 < x then ofVal (Real.logb 2 x) else bot
  | none => bot

/-- Definitional unfolding of `meadowLog2`. -/
lemma meadowLog2_def (a : CommonMeadow ℝ) :
    meadowLog2 a = match a with
      | some x => by classical exact if 0 < x then ofVal (Real.logb 2 x) else bot
      | none => bot := rfl

@[simp]
lemma meadowLog2_bot : meadowLog2 bot = bot := rfl

@[simp]
lemma meadowLog2_ofVal_of_pos {x : ℝ} (hx : 0 < x) :
    meadowLog2 (ofVal x) = ofVal (Real.logb 2 x) := by
  classical
  change (if 0 < x then ofVal (Real.logb 2 x) else bot) = ofVal (Real.logb 2 x)
  simp [hx]

@[simp]
lemma meadowLog2_ofVal_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    meadowLog2 (ofVal x) = bot := by
  classical
  change (if 0 < x then ofVal (Real.logb 2 x) else bot) = bot
  simp [not_lt.mpr hx]

lemma meadowLog2_zero : meadowLog2 0 = bot :=
  meadowLog2_ofVal_of_nonpos (le_refl (0 : ℝ))

/-- Ternary conditional operator $x \lhd y \rhd z$ (Definition 3.2 of `arXiv:2502.07148v1`):
returns $z$ when $y = 0$, $x$ when $y \notin \{0, \bot\}$, and $\bot$ when $y = \bot$. -/
def condOp {K : Type*} [Zero K] [DecidableEq K]
    (x y z : CommonMeadow K) : CommonMeadow K :=
  match y with
  | none => bot
  | some v => if v = 0 then z else x

/-- Definitional unfolding of `condOp`. -/
lemma condOp_def {K : Type*} [Zero K] [DecidableEq K] (x y z : CommonMeadow K) :
    condOp x y z = match y with
      | none => bot
      | some v => if v = 0 then z else x := rfl

@[inherit_doc condOp]
scoped notation:60 x " ◁ " y " ▷ " z => condOp x y z

@[simp]
lemma condOp_bot {K : Type*} [Zero K] [DecidableEq K] (x z : CommonMeadow K) :
    (x ◁ (bot : CommonMeadow K) ▷ z) = bot := rfl

@[simp]
lemma condOp_ofVal_zero {K : Type*} [Zero K] [DecidableEq K] (x z : CommonMeadow K) :
    (x ◁ ofVal (0 : K) ▷ z) = z := by
  change (if (0 : K) = 0 then z else x) = z
  simp

lemma condOp_zero {K : Type*} [Zero K] [DecidableEq K] (x z : CommonMeadow K) :
    (x ◁ (0 : CommonMeadow K) ▷ z) = z :=
  condOp_ofVal_zero x z

@[simp]
lemma condOp_ofVal_of_ne_zero {K : Type*} [Zero K] [DecidableEq K]
    (x z : CommonMeadow K) {v : K} (hv : v ≠ 0) :
    (x ◁ ofVal v ▷ z) = x := by
  change (if v = 0 then z else x) = x
  simp [hv]

/-- The conditional operator compromises $\bot$-absorptivity because $\bot \lhd 0 \rhd 1 = 1$. -/
theorem condOp_bot_zero_one {K : Type*} [Zero K] [One K] [DecidableEq K] :
    ((bot : CommonMeadow K) ◁ 0 ▷ 1) = 1 :=
  condOp_zero bot 1

/-- Left-sequential multiplication $x \leftmult y = (x \cdot y) \lhd x \rhd 0$
(Definition 3.3 of `arXiv:2502.07148v1`). -/
def leftSeqMul {K : Type*} [Zero K] [Mul K] [DecidableEq K]
    (x y : CommonMeadow K) : CommonMeadow K :=
  (x * y) ◁ x ▷ 0

/-- Definitional unfolding of `leftSeqMul`. -/
lemma leftSeqMul_def {K : Type*} [Zero K] [Mul K] [DecidableEq K] (x y : CommonMeadow K) :
    leftSeqMul x y = (x * y) ◁ x ▷ 0 := rfl

@[inherit_doc leftSeqMul]
scoped infixl:70 " ⋉ " => leftSeqMul

@[simp]
lemma leftSeqMul_ofVal_zero {K : Type*} [Zero K] [Mul K] [DecidableEq K] (y : CommonMeadow K) :
    ofVal (0 : K) ⋉ y = 0 :=
  condOp_ofVal_zero _ 0

lemma leftSeqMul_zero_left {K : Type*} [Zero K] [Mul K] [DecidableEq K] (y : CommonMeadow K) :
    (0 : CommonMeadow K) ⋉ y = 0 :=
  leftSeqMul_ofVal_zero y

@[simp]
lemma leftSeqMul_bot_left {K : Type*} [Zero K] [Mul K] [DecidableEq K] (y : CommonMeadow K) :
    (bot : CommonMeadow K) ⋉ y = bot :=
  condOp_bot _ 0

@[simp]
lemma leftSeqMul_ofVal_of_ne_zero {K : Type*} [Zero K] [Mul K] [DecidableEq K]
    {x : K} (hx : x ≠ 0) (y : CommonMeadow K) :
    ofVal x ⋉ y = ofVal x * y :=
  condOp_ofVal_of_ne_zero _ 0 hx

lemma leftSeqMul_bot_right_of_ne_zero {K : Type*} [Zero K] [Mul K] [DecidableEq K]
    {x : K} (hx : x ≠ 0) :
    ofVal x ⋉ (bot : CommonMeadow K) = bot := by
  simp [hx]

/-- For every $a \neq 0$ in `CommonMeadow K` (including $a = \bot$), $a \leftmult b = a \cdot b$. -/
lemma leftSeqMul_of_ne_zero {K : Type*} [Zero K] [Mul K] [DecidableEq K]
    {a : CommonMeadow K} (ha : a ≠ 0) (b : CommonMeadow K) :
    a ⋉ b = a * b := by
  rcases a with _ | x
  · rfl
  · have hx : x ≠ 0 := fun h ↦ ha (by simp [h, some_eq_ofVal])
    exact leftSeqMul_ofVal_of_ne_zero hx b

/-- Sign operator $\mathsf{s} : \mathbb{R}_\bot \to \mathbb{R}_\bot$
(Definition 5.3 of `arXiv:2502.07148v1`). -/
noncomputable def meadowSign : CommonMeadow ℝ → CommonMeadow ℝ
  | none => bot
  | some x => by
    classical exact if x = 0 then ofVal 0 else if 0 < x then ofVal 1 else ofVal (-1)

/-- Definitional unfolding of `meadowSign`. -/
lemma meadowSign_def (a : CommonMeadow ℝ) :
    meadowSign a = match a with
      | none => bot
      | some x => by
        classical exact if x = 0 then ofVal 0 else if 0 < x then ofVal 1 else ofVal (-1) := rfl

@[simp] lemma meadowSign_bot : meadowSign bot = bot := rfl

@[simp] lemma meadowSign_ofVal_zero : meadowSign (ofVal 0) = 0 := by
  classical
  change (if (0 : ℝ) = 0 then ofVal 0 else if (0 : ℝ) < 0 then ofVal 1 else ofVal (-1)) = 0
  simp

lemma meadowSign_zero : meadowSign 0 = 0 :=
  meadowSign_ofVal_zero

@[simp] lemma meadowSign_ofVal_of_pos {x : ℝ} (hx : 0 < x) :
    meadowSign (ofVal x) = 1 := by
  classical
  change (if x = 0 then ofVal 0 else if 0 < x then ofVal 1 else ofVal (-1)) = 1
  simp [hx.ne', hx]

@[simp] lemma meadowSign_ofVal_of_neg {x : ℝ} (hx : x < 0) :
    meadowSign (ofVal x) = -1 := by
  classical
  change (if x = 0 then ofVal 0 else if 0 < x then ofVal 1 else ofVal (-1)) = -1
  simp [hx.ne, not_lt.mpr hx.le]

/-- Squared sign operator $\mathsf{s}^2(x) = \mathsf{s}(x)^2$ on `CommonMeadow ℝ`. -/
noncomputable def meadowSignSq (a : CommonMeadow ℝ) : CommonMeadow ℝ :=
  meadowSign a ^ 2

/-- Definitional unfolding of `meadowSignSq`. -/
lemma meadowSignSq_def (a : CommonMeadow ℝ) : meadowSignSq a = meadowSign a ^ 2 := rfl

@[simp] lemma meadowSignSq_bot : meadowSignSq bot = bot := rfl

@[simp] lemma meadowSignSq_ofVal_zero : meadowSignSq (ofVal 0) = 0 := by
  rw [meadowSignSq_def, meadowSign_ofVal_zero]
  simp

lemma meadowSignSq_zero : meadowSignSq 0 = 0 :=
  meadowSignSq_ofVal_zero

@[simp] lemma meadowSignSq_ofVal_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    meadowSignSq (ofVal x) = 1 := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · simp [meadowSignSq_def, meadowSign_ofVal_of_neg hlt]
  · exact absurd rfl hx
  · simp [meadowSignSq_def, meadowSign_ofVal_of_pos hgt]

/-- Lemma 5.1 (first part): $\mathsf{s}^2(x) = x \leftmult \frac{1}{x}$ for all
$x \in \mathbb{R}_\bot$. -/
theorem meadowSignSq_eq_leftSeqMul_inv (a : CommonMeadow ℝ) :
    meadowSignSq a = a ⋉ (1 / a) := by
  rcases a with _ | x
  · simp [none_eq_bot]
  · rw [some_eq_ofVal]
    by_cases hx : x = 0
    · subst hx; simp
    · simp [hx]

/-- Lemma 5.2: The conditional operator is definable from $\mathsf{s}^2$ and $\leftmult$ via
$x \lhd y \rhd z = \mathsf{s}^2(y) \leftmult x + (1 - \mathsf{s}^2(y)) \leftmult z$. -/
theorem condOp_eq_meadowSignSq (x y z : CommonMeadow ℝ) :
    (x ◁ y ▷ z) = meadowSignSq y ⋉ x + (1 - meadowSignSq y) ⋉ z := by
  rcases y with _ | v
  · simp [none_eq_bot]
  · rw [some_eq_ofVal]
    by_cases hv : v = 0
    · subst hv; simp
    · simp [hv]

/-- Two-variable auxiliary operator $f(x, y) = x \leftmult (\log_2(y^2)/2) + 0 \cdot y$ from
Proposition 6.1 (`\label{Prop-on-f}`) of `arXiv:2502.07148v1`. -/
noncomputable def logSqAux (x y : CommonMeadow ℝ) : CommonMeadow ℝ :=
  x ⋉ (meadowLog2 (y ^ 2) / 2) + 0 * y

/-- Definitional unfolding of `logSqAux`. -/
lemma logSqAux_def (x y : CommonMeadow ℝ) :
    logSqAux x y = x ⋉ (meadowLog2 (y ^ 2) / 2) + 0 * y := rfl

@[simp]
lemma logSqAux_bot_left (y : CommonMeadow ℝ) : logSqAux bot y = bot := by
  simp [logSqAux_def]

@[simp]
lemma logSqAux_bot_right (x : CommonMeadow ℝ) : logSqAux x bot = bot := by
  simp [logSqAux_def]

/-- Evaluation of `logSqAux` at $x = 0$ and any ordinary real $y$. -/
lemma logSqAux_zero_ofVal (y : ℝ) : logSqAux 0 (ofVal y) = 0 := by
  simp [logSqAux_def]

/-- Evaluation of `logSqAux` at $x = \mathrm{ofVal}\,0$ and any ordinary real $y$. -/
@[simp]
lemma logSqAux_ofVal_zero_left (y : ℝ) : logSqAux (ofVal 0) (ofVal y) = 0 :=
  logSqAux_zero_ofVal y

/-- Evaluation of `logSqAux` at nonzero $x$ and $y = 0$. -/
lemma logSqAux_ofVal_zero {x : ℝ} (hx : x ≠ 0) : logSqAux (ofVal x) 0 = bot := by
  simp [logSqAux_def, hx]

/-- Evaluation of `logSqAux` at nonzero $x$ and $y = \mathrm{ofVal}\,0$. -/
@[simp]
lemma logSqAux_ofVal_ofVal_zero {x : ℝ} (hx : x ≠ 0) :
    logSqAux (ofVal x) (ofVal 0) = bot :=
  logSqAux_ofVal_zero hx

/-- Evaluation of `logSqAux` at nonzero ordinary reals $x, y$. -/
lemma logSqAux_ofVal_of_ne_zero {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logSqAux (ofVal x) (ofVal y) = ofVal (x * (Real.logb 2 (y ^ 2) / 2)) := by
  have hy2 : 0 < y * y := mul_self_pos.mpr hy
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [logSqAux_def, pow_ofVal, sq, meadowLog2_ofVal_of_pos hy2, ofNat_eq_ofVal 2,
    div_ofVal_of_ne_zero _ h2, leftSeqMul_ofVal_of_ne_zero hx, mul_ofVal, zero_eq_ofVal,
    mul_ofVal, zero_mul, add_ofVal, _root_.add_zero]

/-- Alternative expression for `logSqAux` in Section 6 (line 764 of `main.tex`):
$f(x, y) = x \cdot \frac{\log_2(y^2 + 1 - \mathsf{s}^2(x))}{2}$. -/
theorem logSqAux_eq_signSq_form (x y : CommonMeadow ℝ) :
    logSqAux x y = x * (meadowLog2 (y ^ 2 + 1 - meadowSignSq x) / 2) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rcases x with _ | u
  · simp [none_eq_bot]
  · rcases y with _ | v
    · simp [none_eq_bot]
    · rw [some_eq_ofVal u, some_eq_ofVal v]
      by_cases hu : u = 0
      · subst hu
        have hv1 : 0 < v ^ 2 + 1 := by
          have : 0 ≤ v ^ 2 := sq_nonneg v
          linarith
        rw [← zero_eq_ofVal, logSqAux_zero_ofVal, pow_ofVal, one_eq_ofVal, add_ofVal,
          meadowSignSq_zero, zero_eq_ofVal, sub_ofVal, sub_zero, meadowLog2_ofVal_of_pos hv1,
          ofNat_eq_ofVal 2, div_ofVal_of_ne_zero _ h2, mul_ofVal, zero_mul]
      · by_cases hv : v = 0
        · subst hv
          simp [logSqAux_def, hu]
        · have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
          rw [logSqAux_ofVal_of_ne_zero hu hv, pow_ofVal, one_eq_ofVal, add_ofVal,
            meadowSignSq_ofVal_of_ne_zero hu, one_eq_ofVal, sub_ofVal, add_sub_cancel_right,
            meadowLog2_ofVal_of_pos hv2, ofNat_eq_ofVal 2, div_ofVal_of_ne_zero _ h2, mul_ofVal]

end ExpandedOperators

end CommonMeadow

end Papers.arxiv_2502_07148

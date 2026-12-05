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

public import Mathlib.Order.BooleanAlgebra.Basic
public import Papers.arxiv_2502_07148.EntropyExpressions
public import Papers.arxiv_2502_07148.FractermFlattening

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed Infinities in Common Meadows and the Bayes–Price Theorem

Formalizes the infinite peripheral axioms (Section 8.2), the signed common meadow
$\mathbb{R}_{\bot, \infty_{\mathsf{cmp}}}$ and its logarithmic expansion
$\mathbb{R}_{\bot, \infty_{\mathsf{cmp}}, \log_2}$ (Section 8.3, Lemmas 8.1 and 8.2, fracterm
flattening, and Example 8.1), and conditional probability and the Bayes–Price theorem in
$\mathbb{R}_\bot$ over a Boolean algebra of events (Section 8.4, Proposition 8.1).

## Main declarations

- `IsInfinitePeripheral`, `commonMeadow_bot_isInfinitePeripheral`: characterization of an
  infinite peripheral element $\star$ and verification that $\bot = \infty_{\mathsf{cmu}}$ satisfies
  it in $\mathbb{R}_\bot$.
- `SignedCommonMeadow`: carrier $\mathbb{R} \cup \{\bot, \infty_{\mathsf{cmp}},
  -\infty_{\mathsf{cmp}}\}$ with absorptive $\bot$, signed infinities $\pm\infty_{\mathsf{cmp}}$,
  commutative and associative addition and multiplication (`add_comm`, `add_assoc`, `mul_comm`,
  `mul_assoc`), sign operator $\mathsf{s}$, and totalized binary logarithm $\log_2 0 =
  -\infty_{\mathsf{cmp}}$.
- `SignedCommonMeadow.distributivity_fails`: distributivity fails in
  $\mathbb{R}_{\bot, \infty_{\mathsf{cmp}}}$ because $\infty_{\mathsf{cmp}} \cdot (2 - 1) =
  \infty_{\mathsf{cmp}}$ whereas $\infty_{\mathsf{cmp}} \cdot 2 - \infty_{\mathsf{cmp}} \cdot 1 =
  \bot$.
- `SignedCommonMeadow.fracterm_flattening`: fracterm flattening holds in
  $\mathbb{R}_{\bot, \infty_{\mathsf{cmp}}}$.
- `SignedCommonMeadow.log2_div_zero_ne_neg_log2_zero`: $\log_2(1 / 0) = \bot \neq
  \infty_{\mathsf{cmp}} = -\log_2 0$ in $\mathbb{R}_{\bot, \infty_{\mathsf{cmp}}, \log_2}$.
- `SignedCommonMeadow.crossEntropy_term_half_zero`,
  `SignedCommonMeadow.crossEntropy_term_half_zero_ne_negInf`: evaluation of $-P(x) \cdot \log_2
  Q(x)$ when $P(x) = \tfrac{1}{2}$ and $Q(x) = 0$ in $\mathbb{R}_{\bot, \infty_{\mathsf{cmp}},
  \log_2}$, giving $\infty_{\mathsf{cmp}}$ (and refuting the sign typo $-\infty_{\mathsf{cmp}}$ in
  Example 8.1 of `arXiv:2502.07148v1`).
- `BooleanProbFunction`, `BooleanProbFunction.meadowProb`, `BooleanProbFunction.condProb`:
  probability functions and meadow-valued conditional probability on a Boolean algebra of events.
- `BooleanProbFunction.bayes_price_of_ne_zero_or_eq_zero`, `BooleanProbFunction.bayes_price_iff`,
  `exists_bool_bayes_price_fails`: Bayes–Price theorem $P(A) \neq 0 \vee P(B) = 0 \to P(A \mid B)
  = (P(B \mid A) \cdot P(A)) / P(B)$ in $\mathbb{R}_\bot$ and witness that the disjunctive
  condition is necessary.

## Source correspondence

In `main.tex` (`arXiv:2502.07148v1`):
- Section 8.2 (`\label{peripherals4infinity}`): `IsInfinitePeripheral`,
  `commonMeadow_bot_isInfinitePeripheral`.
- Section 8.3: `SignedCommonMeadow`, Lemma 8.1 (`SignedCommonMeadow.distributivity_fails`),
  line 1073 (`SignedCommonMeadow.fracterm_flattening`), Lemma 8.2
  (`SignedCommonMeadow.log2_div_zero_ne_neg_log2_zero`), and Example 8.1
  (`SignedCommonMeadow.crossEntropy_term_half_zero`,
  `SignedCommonMeadow.crossEntropy_term_half_zero_ne_negInf`).
- Section 8.4: `BooleanProbFunction`, `BooleanProbFunction.condProb`, Proposition 8.1
  (`BooleanProbFunction.bayes_price_of_ne_zero_or_eq_zero`, `BooleanProbFunction.bayes_price_iff`,
  `exists_bool_bayes_price_fails`).
-/

@[expose] public section

namespace Papers.arxiv_2502_07148

open scoped CommonMeadow
open PMF

section InfinitePeripheral

/-- Axioms (i)–(iii) of Section 8.2 (`\label{peripherals4infinity}`, lines 989–993) characterizing
an infinite peripheral value $\star$ relative to an embedding of $\mathbb{R}$ into `M`. -/
def IsInfinitePeripheral (M : Type*) [Add M] [Mul M] (star : M) (embed : ℝ → M) : Prop :=
  (∀ a : ℝ, embed a ≠ star) ∧
  (∀ a : ℝ, 0 < a → embed a + star = star) ∧
  (∀ a : ℝ, 0 < a → embed a * star = star)

/-- In the common meadow $\mathbb{R}_\bot$, the default peripheral value $\bot =
\infty_{\mathsf{cmu}}$ satisfies the infinite peripheral conditions (i)–(iii). -/
theorem commonMeadow_bot_isInfinitePeripheral :
    IsInfinitePeripheral (CommonMeadow ℝ) CommonMeadow.bot CommonMeadow.ofVal :=
  ⟨fun a ↦ CommonMeadow.ofVal_ne_bot a,
   fun _ _ ↦ CommonMeadow.add_bot_right _,
   fun _ _ ↦ CommonMeadow.mul_bot_right _⟩

end InfinitePeripheral

section SignedCommonMeadowSection

/-- Carrier $\mathbb{R}_{\bot, \infty_{\mathsf{cmp}}} = \mathbb{R} \cup \{\bot,
\infty_{\mathsf{cmp}}, -\infty_{\mathsf{cmp}}\}$ of a signed common meadow with absorptive
$\bot$ and signed infinities $\pm\infty_{\mathsf{cmp}}$ (Section 8.3 of `arXiv:2502.07148v1`). -/
inductive SignedCommonMeadow where
  /-- Ordinary real number $x \in \mathbb{R}$. -/
  | ofVal (x : ℝ) : SignedCommonMeadow
  /-- Absorptive default peripheral value $\bot$. -/
  | bot : SignedCommonMeadow
  /-- Positive signed infinity $\infty_{\mathsf{cmp}}$. -/
  | posInf : SignedCommonMeadow
  /-- Negative signed infinity $-\infty_{\mathsf{cmp}}$. -/
  | negInf : SignedCommonMeadow

namespace SignedCommonMeadow

/-- Additive identity `0` in `SignedCommonMeadow`. -/
def zero : SignedCommonMeadow := ofVal 0

/-- Multiplicative identity `1` in `SignedCommonMeadow`. -/
def one : SignedCommonMeadow := ofVal 1

/-- Natural number cast in `SignedCommonMeadow`. -/
def natCast (n : ℕ) : SignedCommonMeadow := ofVal (n : ℝ)

/-- Negation in `SignedCommonMeadow`, exchanging $\infty_{\mathsf{cmp}}$ and
$-\infty_{\mathsf{cmp}}$ and fixing $\bot$. -/
def neg : SignedCommonMeadow → SignedCommonMeadow
  | ofVal x => ofVal (-x)
  | bot => bot
  | posInf => negInf
  | negInf => posInf

/-- Addition in `SignedCommonMeadow` (Section 8.3, lines 1042–1050): $\bot$ is absorptive,
$\infty_{\mathsf{cmp}} + (-\infty_{\mathsf{cmp}}) = \bot$, and $\pm\infty_{\mathsf{cmp}} + a =
\pm\infty_{\mathsf{cmp}}$ for $a \in \mathbb{R}$. -/
def add : SignedCommonMeadow → SignedCommonMeadow → SignedCommonMeadow
  | bot, _ | _, bot => bot
  | ofVal x, ofVal y => ofVal (x + y)
  | posInf, posInf | posInf, ofVal _ | ofVal _, posInf => posInf
  | negInf, negInf | negInf, ofVal _ | ofVal _, negInf => negInf
  | posInf, negInf | negInf, posInf => bot

/-- Subtraction in `SignedCommonMeadow` defined as `a + neg b`. -/
def sub (a b : SignedCommonMeadow) : SignedCommonMeadow :=
  add a (neg b)

/-- Multiplication in `SignedCommonMeadow` (Section 8.3, lines 1042, 1048, 1052–1054): $\bot$ is
absorptive, $0 \cdot (\pm\infty_{\mathsf{cmp}}) = 0$, and real scalars act according to sign. -/
noncomputable def mul : SignedCommonMeadow → SignedCommonMeadow → SignedCommonMeadow
  | bot, _ | _, bot => bot
  | ofVal x, ofVal y => ofVal (x * y)
  | posInf, posInf | negInf, negInf => posInf
  | posInf, negInf | negInf, posInf => negInf
  | posInf, ofVal a | ofVal a, posInf => by
    classical exact if a = 0 then ofVal 0 else if 0 < a then posInf else negInf
  | negInf, ofVal a | ofVal a, negInf => by
    classical exact if a = 0 then ofVal 0 else if 0 < a then negInf else posInf

/-- Multiplicative inverse in `SignedCommonMeadow`, sending $0, \bot, \pm\infty_{\mathsf{cmp}}$
to $\bot$. -/
noncomputable def inv : SignedCommonMeadow → SignedCommonMeadow
  | ofVal y => by classical exact if y = 0 then bot else ofVal y⁻¹
  | bot | posInf | negInf => bot

/-- Division in `SignedCommonMeadow`, satisfying $x / 0 = x / \bot = x / (\pm\infty_{\mathsf{cmp}})
= \bot$. -/
noncomputable def div (a b : SignedCommonMeadow) : SignedCommonMeadow :=
  mul a (inv b)

/-- `Zero` instance for `SignedCommonMeadow`. -/
scoped instance instZero : Zero SignedCommonMeadow := ⟨zero⟩

/-- `One` instance for `SignedCommonMeadow`. -/
scoped instance instOne : One SignedCommonMeadow := ⟨one⟩

/-- `NatCast` instance for `SignedCommonMeadow`. -/
scoped instance instNatCast : NatCast SignedCommonMeadow := ⟨natCast⟩

/-- `OfNat` instance for `SignedCommonMeadow` at numerals `n ≥ 2`. -/
scoped instance instOfNat (n : ℕ) [h : n.AtLeastTwo] : OfNat SignedCommonMeadow n :=
  have : 2 ≤ n := h.prop
  ⟨natCast n⟩

/-- `Neg` instance for `SignedCommonMeadow`. -/
scoped instance instNeg : Neg SignedCommonMeadow := ⟨neg⟩

/-- `Add` instance for `SignedCommonMeadow`. -/
scoped instance instAdd : Add SignedCommonMeadow := ⟨add⟩

/-- `Sub` instance for `SignedCommonMeadow`. -/
scoped instance instSub : Sub SignedCommonMeadow := ⟨sub⟩

/-- `Mul` instance for `SignedCommonMeadow`. -/
noncomputable scoped instance instMul : Mul SignedCommonMeadow := ⟨mul⟩

/-- `Div` instance for `SignedCommonMeadow`. -/
noncomputable scoped instance instDiv : Div SignedCommonMeadow := ⟨div⟩

@[simp] lemma zero_eq_ofVal : (0 : SignedCommonMeadow) = ofVal 0 := rfl
@[simp] lemma one_eq_ofVal : (1 : SignedCommonMeadow) = ofVal 1 := rfl
@[simp] lemma natCast_eq_ofVal (n : ℕ) : (n : SignedCommonMeadow) = ofVal (n : ℝ) := rfl
@[simp] lemma ofNat_eq_ofVal (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : SignedCommonMeadow) = ofVal (OfNat.ofNat n : ℝ) := rfl

@[simp] lemma neg_ofVal (x : ℝ) : -(ofVal x) = ofVal (-x) := rfl
@[simp] lemma neg_bot : -bot = bot := rfl
@[simp] lemma neg_posInf : -posInf = negInf := rfl
@[simp] lemma neg_negInf : -negInf = posInf := rfl

@[simp] lemma neg_neg (a : SignedCommonMeadow) : - -a = a := by
  rcases a with x | _ | _ | _ <;> simp

@[simp] lemma add_bot_left (a : SignedCommonMeadow) : bot + a = bot := by
  rcases a with x | _ | _ | _ <;> rfl

@[simp] lemma add_bot_right (a : SignedCommonMeadow) : a + bot = bot := by
  rcases a with x | _ | _ | _ <;> rfl

@[simp] lemma add_ofVal (x y : ℝ) : ofVal x + ofVal y = ofVal (x + y) := rfl
@[simp] lemma posInf_add_posInf : posInf + posInf = posInf := rfl
@[simp] lemma negInf_add_negInf : negInf + negInf = negInf := rfl
@[simp] lemma posInf_add_negInf : posInf + negInf = bot := rfl
@[simp] lemma negInf_add_posInf : negInf + posInf = bot := rfl
@[simp] lemma posInf_add_ofVal (a : ℝ) : posInf + ofVal a = posInf := rfl
@[simp] lemma ofVal_add_posInf (a : ℝ) : ofVal a + posInf = posInf := rfl
@[simp] lemma negInf_add_ofVal (a : ℝ) : negInf + ofVal a = negInf := rfl
@[simp] lemma ofVal_add_negInf (a : ℝ) : ofVal a + negInf = negInf := rfl

lemma sub_eq_add_neg (a b : SignedCommonMeadow) : a - b = a + -b := rfl

/-- Addition in `SignedCommonMeadow` is commutative. -/
theorem add_comm (a b : SignedCommonMeadow) : a + b = b + a := by
  rcases a with x | _ | _ | _ <;> rcases b with y | _ | _ | _ <;> simp [_root_.add_comm]

/-- Addition in `SignedCommonMeadow` is associative. -/
theorem add_assoc (a b c : SignedCommonMeadow) : a + b + c = a + (b + c) := by
  rcases a with x | _ | _ | _ <;> rcases b with y | _ | _ | _ <;>
    rcases c with z | _ | _ | _ <;> simp [_root_.add_assoc]

@[simp] lemma mul_bot_left (a : SignedCommonMeadow) : bot * a = bot := by
  rcases a with x | _ | _ | _ <;> rfl

@[simp] lemma mul_bot_right (a : SignedCommonMeadow) : a * bot = bot := by
  rcases a with x | _ | _ | _ <;> rfl

@[simp] lemma mul_ofVal (x y : ℝ) : ofVal x * ofVal y = ofVal (x * y) := rfl
@[simp] lemma posInf_mul_posInf : posInf * posInf = posInf := rfl
@[simp] lemma negInf_mul_negInf : negInf * negInf = posInf := rfl
@[simp] lemma posInf_mul_negInf : posInf * negInf = negInf := rfl
@[simp] lemma negInf_mul_posInf : negInf * posInf = negInf := rfl

lemma zero_mul_posInf : (0 : SignedCommonMeadow) * posInf = 0 := by
  classical
  change (if (0 : ℝ) = 0 then ofVal 0 else if (0 : ℝ) < 0 then posInf else negInf) = 0
  simp

@[simp] lemma ofVal_zero_mul_posInf : ofVal 0 * posInf = 0 :=
  zero_mul_posInf

lemma posInf_mul_zero : posInf * (0 : SignedCommonMeadow) = 0 := by
  classical
  change (if (0 : ℝ) = 0 then ofVal 0 else if (0 : ℝ) < 0 then posInf else negInf) = 0
  simp

@[simp] lemma posInf_mul_ofVal_zero : posInf * ofVal 0 = 0 :=
  posInf_mul_zero

lemma zero_mul_negInf : (0 : SignedCommonMeadow) * negInf = 0 := by
  classical
  change (if (0 : ℝ) = 0 then ofVal 0 else if (0 : ℝ) < 0 then negInf else posInf) = 0
  simp

@[simp] lemma ofVal_zero_mul_negInf : ofVal 0 * negInf = 0 :=
  zero_mul_negInf

lemma negInf_mul_zero : negInf * (0 : SignedCommonMeadow) = 0 := by
  classical
  change (if (0 : ℝ) = 0 then ofVal 0 else if (0 : ℝ) < 0 then negInf else posInf) = 0
  simp

@[simp] lemma negInf_mul_ofVal_zero : negInf * ofVal 0 = 0 :=
  negInf_mul_zero

lemma posInf_mul_ofVal_of_pos {a : ℝ} (ha : 0 < a) : posInf * ofVal a = posInf := by
  classical
  change (if a = 0 then ofVal 0 else if 0 < a then posInf else negInf) = posInf
  simp [ha.ne', ha]

lemma posInf_mul_ofVal_of_neg {a : ℝ} (ha : a < 0) : posInf * ofVal a = negInf := by
  classical
  change (if a = 0 then ofVal 0 else if 0 < a then posInf else negInf) = negInf
  simp [ha.ne, not_lt.mpr ha.le]

lemma negInf_mul_ofVal_of_pos {a : ℝ} (ha : 0 < a) : negInf * ofVal a = negInf := by
  classical
  change (if a = 0 then ofVal 0 else if 0 < a then negInf else posInf) = negInf
  simp [ha.ne', ha]

lemma negInf_mul_ofVal_of_neg {a : ℝ} (ha : a < 0) : negInf * ofVal a = posInf := by
  classical
  change (if a = 0 then ofVal 0 else if 0 < a then negInf else posInf) = posInf
  simp [ha.ne, not_lt.mpr ha.le]

/-- Multiplication in `SignedCommonMeadow` is commutative. -/
theorem mul_comm (a b : SignedCommonMeadow) : a * b = b * a := by
  rcases a with x | _ | _ | _ <;> rcases b with y | _ | _ | _
  · exact congrArg ofVal (_root_.mul_comm x y)
  all_goals rfl

lemma one_mul (a : SignedCommonMeadow) : 1 * a = a := by
  rcases a with x | _ | _ | _
  · simp
  · rfl
  · exact (mul_comm _ _).trans (posInf_mul_ofVal_of_pos zero_lt_one)
  · exact (mul_comm _ _).trans (negInf_mul_ofVal_of_pos zero_lt_one)

@[simp] lemma ofVal_one_mul (a : SignedCommonMeadow) : ofVal 1 * a = a :=
  one_mul a

lemma mul_one (a : SignedCommonMeadow) : a * 1 = a :=
  (mul_comm a 1).trans (one_mul a)

@[simp] lemma mul_ofVal_one (a : SignedCommonMeadow) : a * ofVal 1 = a :=
  mul_one a

@[simp] lemma inv_bot : inv bot = bot := rfl
@[simp] lemma inv_posInf : inv posInf = bot := rfl
@[simp] lemma inv_negInf : inv negInf = bot := rfl

lemma inv_zero : inv (0 : SignedCommonMeadow) = bot := by
  classical
  change (if (0 : ℝ) = 0 then bot else ofVal (0 : ℝ)⁻¹) = bot
  simp

@[simp] lemma inv_ofVal_zero : inv (ofVal 0) = bot :=
  inv_zero

lemma inv_ofVal_of_ne_zero {y : ℝ} (hy : y ≠ 0) : inv (ofVal y) = ofVal y⁻¹ := by
  classical
  change (if y = 0 then bot else ofVal y⁻¹) = ofVal y⁻¹
  simp [hy]

lemma inv_one : inv (1 : SignedCommonMeadow) = 1 := by
  rw [one_eq_ofVal, inv_ofVal_of_ne_zero one_ne_zero, _root_.inv_one]

@[simp] lemma inv_ofVal_one : inv (ofVal 1) = 1 :=
  inv_one

lemma div_eq_mul_inv (a b : SignedCommonMeadow) : a / b = a * inv b := rfl

lemma div_one (a : SignedCommonMeadow) : a / 1 = a := by
  rw [div_eq_mul_inv, inv_one, mul_one]

@[simp] lemma div_ofVal_one (a : SignedCommonMeadow) : a / ofVal 1 = a :=
  div_one a

@[simp] lemma div_bot_left (a : SignedCommonMeadow) : bot / a = bot :=
  mul_bot_left (inv a)

@[simp] lemma div_bot_right (a : SignedCommonMeadow) : a / bot = bot :=
  mul_bot_right a

@[simp] lemma div_posInf (a : SignedCommonMeadow) : a / posInf = bot :=
  mul_bot_right a

@[simp] lemma div_negInf (a : SignedCommonMeadow) : a / negInf = bot :=
  mul_bot_right a

lemma div_zero (a : SignedCommonMeadow) : a / 0 = bot := by
  rw [div_eq_mul_inv, inv_zero, mul_bot_right]

@[simp] lemma div_ofVal_zero (a : SignedCommonMeadow) : a / ofVal 0 = bot :=
  div_zero a

lemma div_ofVal_of_ne_zero (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ofVal x / ofVal y = ofVal (x / y) := by
  rw [div_eq_mul_inv, inv_ofVal_of_ne_zero hy, mul_ofVal, _root_.div_eq_mul_inv]

/-- Section 8.3 (line 1013): unlike $\infty_{\mathsf{cmu}} = \bot = 1 / 0$, the positive signed
infinity $\infty_{\mathsf{cmp}}$ differs from $1 / 0$. -/
theorem posInf_ne_one_div_zero : posInf ≠ (1 : SignedCommonMeadow) / 0 := by
  rw [div_zero]
  intro h
  cases h

/-- Sign operator $\mathsf{s}$ on `SignedCommonMeadow` (Section 8.3, lines 1056–1058), sending
$\infty_{\mathsf{cmp}}$ to $1$ and $-\infty_{\mathsf{cmp}}$ to $-1$. -/
noncomputable def sign : SignedCommonMeadow → SignedCommonMeadow
  | ofVal x => by
    classical exact if x = 0 then ofVal 0 else if 0 < x then ofVal 1 else ofVal (-1)
  | bot => bot
  | posInf => ofVal 1
  | negInf => ofVal (-1)

@[simp] lemma sign_posInf : sign posInf = 1 := rfl
@[simp] lemma sign_negInf : sign negInf = -1 := rfl
@[simp] lemma sign_bot : sign bot = bot := rfl

lemma sign_zero : sign (0 : SignedCommonMeadow) = 0 := by
  classical
  change (if (0 : ℝ) = 0 then ofVal 0 else if (0 : ℝ) < 0 then ofVal 1 else ofVal (-1)) = 0
  simp

@[simp] lemma sign_ofVal_zero : sign (ofVal 0) = 0 :=
  sign_zero

lemma sign_ofVal_of_pos {x : ℝ} (hx : 0 < x) : sign (ofVal x) = 1 := by
  classical
  change (if x = 0 then ofVal 0 else if 0 < x then ofVal 1 else ofVal (-1)) = 1
  simp [hx.ne', hx]

lemma sign_ofVal_of_neg {x : ℝ} (hx : x < 0) : sign (ofVal x) = -1 := by
  classical
  change (if x = 0 then ofVal 0 else if 0 < x then ofVal 1 else ofVal (-1)) = -1
  simp [hx.ne, not_lt.mpr hx.le]

/-- Lemma 8.1 (`arXiv:2502.07148v1`): distributivity fails in
$\mathbb{R}_{\bot, \infty_{\mathsf{cmp}}}$. -/
theorem distributivity_fails :
    posInf * ((2 : SignedCommonMeadow) - 1) = posInf ∧
    posInf * (2 : SignedCommonMeadow) - posInf * 1 = bot ∧
    posInf * ((2 : SignedCommonMeadow) - 1) ≠
      posInf * (2 : SignedCommonMeadow) - posInf * 1 := by
  have h21 : (2 : SignedCommonMeadow) - 1 = 1 := by
    rw [sub_eq_add_neg, ofNat_eq_ofVal 2, one_eq_ofVal, neg_ofVal, add_ofVal]
    norm_num
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h1pos : (0 : ℝ) < 1 := by norm_num
  have hleft : posInf * ((2 : SignedCommonMeadow) - 1) = posInf := by
    rw [h21, mul_one]
  have hright : posInf * (2 : SignedCommonMeadow) - posInf * 1 = bot := by
    rw [sub_eq_add_neg, ofNat_eq_ofVal 2, one_eq_ofVal, posInf_mul_ofVal_of_pos h2pos,
      posInf_mul_ofVal_of_pos h1pos, neg_posInf, posInf_add_negInf]
  refine ⟨hleft, hright, ?_⟩
  rw [hleft, hright]
  intro h
  cases h

/-- Totalized binary logarithm $\log_2$ on $\mathbb{R}_{\bot, \infty_{\mathsf{cmp}}, \log_2}$
(Section 8.3, lines 1079–1083), setting $\log_2 0 = -\infty_{\mathsf{cmp}}$ and $\log_2 a =
\bot$ for $a < 0$. -/
noncomputable def log2 : SignedCommonMeadow → SignedCommonMeadow
  | ofVal x => by
    classical exact if x = 0 then negInf else if 0 < x then ofVal (Real.logb 2 x) else bot
  | bot | negInf => bot
  | posInf => posInf

@[simp] lemma log2_bot : log2 bot = bot := rfl
@[simp] lemma log2_posInf : log2 posInf = posInf := rfl
@[simp] lemma log2_negInf : log2 negInf = bot := rfl

lemma log2_zero : log2 0 = negInf := by
  classical
  change (if (0 : ℝ) = 0 then negInf else if (0 : ℝ) < 0 then ofVal (Real.logb 2 0) else bot) =
    negInf
  simp

@[simp] lemma log2_ofVal_zero : log2 (ofVal 0) = negInf :=
  log2_zero

lemma log2_ofVal_of_neg {a : ℝ} (ha : a < 0) : log2 (ofVal a) = bot := by
  classical
  change (if a = 0 then negInf else if 0 < a then ofVal (Real.logb 2 a) else bot) = bot
  simp [ha.ne, not_lt.mpr ha.le]

lemma log2_ofVal_of_pos {a : ℝ} (ha : 0 < a) : log2 (ofVal a) = ofVal (Real.logb 2 a) := by
  classical
  change (if a = 0 then negInf else if 0 < a then ofVal (Real.logb 2 a) else bot) =
    ofVal (Real.logb 2 a)
  simp [ha.ne', ha]

/-- Lemma 8.2 (`arXiv:2502.07148v1`): in $\mathbb{R}_{\bot, \infty_{\mathsf{cmp}}, \log_2}$,
$\log_2(1 / 0) = \bot$ whereas $-\log_2 0 = \infty_{\mathsf{cmp}}$, so $\log_2(1 / x) = -\log_2 x$
fails at $x = 0$. -/
theorem log2_div_zero_ne_neg_log2_zero :
    log2 ((1 : SignedCommonMeadow) / 0) = bot ∧
    -(log2 (0 : SignedCommonMeadow)) = posInf ∧
    log2 ((1 : SignedCommonMeadow) / 0) ≠ -(log2 (0 : SignedCommonMeadow)) := by
  refine ⟨by rw [div_zero, log2_bot], by rw [log2_zero, neg_negInf], ?_⟩
  rw [div_zero, log2_bot, log2_zero, neg_negInf]
  intro h
  cases h

/-- Example 8.1 (`arXiv:2502.07148v1`, corrected value): when $P(x) = \tfrac{1}{2}$ and
$Q(x) = 0$, the cross-entropy summand $-P(x) \cdot \log_2 Q(x)$ in $\mathbb{R}_{\bot,
\infty_{\mathsf{cmp}}, \log_2}$ evaluates to $+\infty_{\mathsf{cmp}}$. -/
theorem crossEntropy_term_half_zero {V : Type*} {p q : PMF V} {x : V}
    (hp : p x = 2⁻¹) (hq : q x = 0) :
    -(ofVal (p x).toReal) * log2 (ofVal (q x).toReal) = posInf := by
  have hpx : (p x).toReal = 2⁻¹ := by simp [hp]
  have hqx : (q x).toReal = 0 := by simp [hq]
  have hneg_half : -(2 : ℝ)⁻¹ < 0 := by norm_num
  rw [hpx, hqx, ← zero_eq_ofVal, log2_zero, neg_ofVal, mul_comm,
    negInf_mul_ofVal_of_neg hneg_half]

/-- Counterexample to the sign typo in Example 8.1 (line 1095 of `arXiv:2502.07148v1`), which
misprints the product $-\tfrac{1}{2} \cdot (-\infty_{\mathsf{cmp}})$ as $-\infty_{\mathsf{cmp}}$
rather than $\infty_{\mathsf{cmp}}$. -/
theorem crossEntropy_term_half_zero_ne_negInf {V : Type*} {p q : PMF V} {x : V}
    (hp : p x = 2⁻¹) (hq : q x = 0) :
    -(ofVal (p x).toReal) * log2 (ofVal (q x).toReal) ≠ negInf := by
  rw [crossEntropy_term_half_zero hp hq]
  intro h
  cases h

/-- Evaluation of a pure common meadow term inside `SignedCommonMeadow`. -/
noncomputable def evalTerm {α : Type*} (ρ : α → SignedCommonMeadow) :
    MeadowExpr Empty Empty α → SignedCommonMeadow
  | .zero => 0
  | .one => 1
  | .bot => bot
  | .var x => ρ x
  | .neg t => -(evalTerm ρ t)
  | .add t₁ t₂ => evalTerm ρ t₁ + evalTerm ρ t₂
  | .mul t₁ t₂ => evalTerm ρ t₁ * evalTerm ρ t₂
  | .div t₁ t₂ => evalTerm ρ t₁ / evalTerm ρ t₂
  | .ext1 op _ => Empty.elim op
  | .ext2 op _ _ => Empty.elim op

private lemma ofVal_mul_posInf_of_pos {x : ℝ} (hx : 0 < x) :
    ofVal x * posInf = posInf := (mul_comm _ _).trans (posInf_mul_ofVal_of_pos hx)

private lemma ofVal_mul_posInf_of_neg {x : ℝ} (hx : x < 0) :
    ofVal x * posInf = negInf := (mul_comm _ _).trans (posInf_mul_ofVal_of_neg hx)

private lemma ofVal_mul_negInf_of_pos {x : ℝ} (hx : 0 < x) :
    ofVal x * negInf = negInf := (mul_comm _ _).trans (negInf_mul_ofVal_of_pos hx)

private lemma ofVal_mul_negInf_of_neg {x : ℝ} (hx : x < 0) :
    ofVal x * negInf = posInf := (mul_comm _ _).trans (negInf_mul_ofVal_of_neg hx)

private inductive MulClass where
  | bot
  | zero
  | finPos
  | finNeg
  | posInf
  | negInf
  deriving DecidableEq

private noncomputable def classify : SignedCommonMeadow → MulClass
  | .bot => .bot
  | .posInf => .posInf
  | .negInf => .negInf
  | .ofVal x => by
    classical exact if x = 0 then .zero else if 0 < x then .finPos else .finNeg

private lemma classify_zero : classify 0 = .zero := by
  classical
  change (if (0 : ℝ) = 0 then MulClass.zero else _) = .zero
  simp

private def mulClassMul : MulClass → MulClass → MulClass
  | .bot, _ | _, .bot => .bot
  | .zero, _ | _, .zero => .zero
  | .finPos, .finPos | .finNeg, .finNeg => .finPos
  | .finPos, .finNeg | .finNeg, .finPos => .finNeg
  | .finPos, .posInf | .posInf, .finPos | .finNeg, .negInf | .negInf, .finNeg => .posInf
  | .finPos, .negInf | .negInf, .finPos | .finNeg, .posInf | .posInf, .finNeg => .negInf
  | .posInf, .posInf | .negInf, .negInf => .posInf
  | .posInf, .negInf | .negInf, .posInf => .negInf

private lemma mulClassMul_assoc (a b c : MulClass) :
    mulClassMul (mulClassMul a b) c = mulClassMul a (mulClassMul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma mulClassMul_zero_left (c : MulClass) :
    mulClassMul .zero c = if c = .bot then .bot else .zero := by
  cases c <;> rfl

private lemma mulClassMul_zero_right (c : MulClass) :
    mulClassMul c .zero = if c = .bot then .bot else .zero := by
  cases c <;> rfl

private lemma classify_mul (a b : SignedCommonMeadow) :
    classify (a * b) = mulClassMul (classify a) (classify b) := by
  classical
  rcases a with x | _ | _ | _ <;> rcases b with y | _ | _ | _
  · rcases lt_trichotomy x 0 with hx | rfl | hx <;>
      rcases lt_trichotomy y 0 with hy | rfl | hy
    · have hxy : 0 < x * y := mul_pos_of_neg_of_neg hx hy
      simp [classify, mulClassMul, hx.ne, hy.ne, hxy.ne', not_lt.mpr hx.le,
        not_lt.mpr hy.le, hxy]
    · simp [classify, mulClassMul, hx.ne, not_lt.mpr hx.le]
    · have hxy : x * y < 0 := mul_neg_of_neg_of_pos hx hy
      simp [classify, mulClassMul, hx.ne, hy.ne', hxy.ne, not_lt.mpr hx.le,
        hy, not_lt.mpr hxy.le]
    · simp [classify, mulClassMul, hy.ne, not_lt.mpr hy.le]
    · simp [classify, mulClassMul]
    · simp [classify, mulClassMul, hy.ne', hy]
    · have hxy : x * y < 0 := mul_neg_of_pos_of_neg hx hy
      simp [classify, mulClassMul, hx.ne', hy.ne, hxy.ne, hx,
        not_lt.mpr hy.le, not_lt.mpr hxy.le]
    · simp [classify, mulClassMul, hx.ne', hx]
    · have hxy : 0 < x * y := mul_pos hx hy
      simp [classify, mulClassMul, hx.ne', hy.ne', hxy.ne', hx, hy, hxy]
  · by_cases hx : x = 0 <;> by_cases hpos : 0 < x <;>
      simp [classify, mulClassMul, hx, hpos]
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [ofVal_mul_posInf_of_neg hx]
      simp [classify, mulClassMul, hx.ne, not_lt.mpr hx.le]
    · rw [← zero_eq_ofVal, zero_mul_posInf, classify_zero]; rfl
    · rw [ofVal_mul_posInf_of_pos hx]
      simp [classify, mulClassMul, hx.ne', hx]
  · rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [ofVal_mul_negInf_of_neg hx]
      simp [classify, mulClassMul, hx.ne, not_lt.mpr hx.le]
    · rw [← zero_eq_ofVal, zero_mul_negInf, classify_zero]; rfl
    · rw [ofVal_mul_negInf_of_pos hx]
      simp [classify, mulClassMul, hx.ne', hx]
  · by_cases hy : y = 0 <;> by_cases hpos : 0 < y <;>
      simp [classify, mulClassMul, hy, hpos]
  · rfl
  · rfl
  · rfl
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [posInf_mul_ofVal_of_neg hy]
      simp [classify, mulClassMul, hy.ne, not_lt.mpr hy.le]
    · rw [← zero_eq_ofVal, posInf_mul_zero, classify_zero]; rfl
    · rw [posInf_mul_ofVal_of_pos hy]
      simp [classify, mulClassMul, hy.ne', hy]
  · rfl
  · rfl
  · rfl
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [negInf_mul_ofVal_of_neg hy]
      simp [classify, mulClassMul, hy.ne, not_lt.mpr hy.le]
    · rw [← zero_eq_ofVal, negInf_mul_zero, classify_zero]; rfl
    · rw [negInf_mul_ofVal_of_pos hy]
      simp [classify, mulClassMul, hy.ne', hy]
  · rfl
  · rfl
  · rfl

private lemma eq_of_classify_eq_bot {a : SignedCommonMeadow} (h : classify a = .bot) :
    a = bot := by
  classical
  rcases a with x | _ | _ | _
  · by_cases hx : x = 0 <;> by_cases hpos : 0 < x <;> simp [classify, hx, hpos] at h
  · rfl
  · cases h
  · cases h

private lemma eq_of_classify_eq_zero {a : SignedCommonMeadow} (h : classify a = .zero) :
    a = 0 := by
  classical
  rcases a with x | _ | _ | _
  · by_cases hx : x = 0
    · subst hx; rfl
    · by_cases hpos : 0 < x <;> simp [classify, hx, hpos] at h
  · cases h
  · cases h
  · cases h

private lemma eq_of_classify_eq_posInf {a : SignedCommonMeadow} (h : classify a = .posInf) :
    a = posInf := by
  classical
  rcases a with x | _ | _ | _
  · by_cases hx : x = 0 <;> by_cases hpos : 0 < x <;> simp [classify, hx, hpos] at h
  · cases h
  · rfl
  · cases h

private lemma eq_of_classify_eq_negInf {a : SignedCommonMeadow} (h : classify a = .negInf) :
    a = negInf := by
  classical
  rcases a with x | _ | _ | _
  · by_cases hx : x = 0 <;> by_cases hpos : 0 < x <;> simp [classify, hx, hpos] at h
  · cases h
  · cases h
  · rfl

private lemma mul_assoc_of_classify_fin {a b c : SignedCommonMeadow}
    (ha : classify a = .finPos ∨ classify a = .finNeg)
    (hb : classify b = .finPos ∨ classify b = .finNeg)
    (hc : classify c = .finPos ∨ classify c = .finNeg) :
    a * b * c = a * (b * c) := by
  rcases a with x | _ | _ | _ <;> rcases b with y | _ | _ | _ <;> rcases c with z | _ | _ | _
  · simp [_root_.mul_assoc]
  all_goals
    simp [classify] at ha hb hc

private lemma mulClass_fin_of_mul_fin {a b c : MulClass}
    (h : mulClassMul (mulClassMul a b) c = .finPos ∨
      mulClassMul (mulClassMul a b) c = .finNeg) :
    (a = .finPos ∨ a = .finNeg) ∧ (b = .finPos ∨ b = .finNeg) ∧ (c = .finPos ∨ c = .finNeg) := by
  cases a <;> cases b <;> cases c <;> simp [mulClassMul] at h ⊢

/-- Multiplication in `SignedCommonMeadow` is associative. -/
theorem mul_assoc (a b c : SignedCommonMeadow) : a * b * c = a * (b * c) := by
  have hcl : classify (a * b * c) = classify (a * (b * c)) := by
    rw [classify_mul, classify_mul, mulClassMul_assoc, ← classify_mul, ← classify_mul]
  cases h : classify (a * b * c)
  · rw [eq_of_classify_eq_bot h, eq_of_classify_eq_bot (hcl.symm.trans h)]
  · rw [eq_of_classify_eq_zero h, eq_of_classify_eq_zero (hcl.symm.trans h)]
  · have hfin : mulClassMul (mulClassMul (classify a) (classify b)) (classify c) = .finPos ∨
        mulClassMul (mulClassMul (classify a) (classify b)) (classify c) = .finNeg := by
      rw [← classify_mul, ← classify_mul, h]
      exact Or.inl rfl
    rcases mulClass_fin_of_mul_fin hfin with ⟨ha, hb, hc⟩
    exact mul_assoc_of_classify_fin ha hb hc
  · have hfin : mulClassMul (mulClassMul (classify a) (classify b)) (classify c) = .finPos ∨
        mulClassMul (mulClassMul (classify a) (classify b)) (classify c) = .finNeg := by
      rw [← classify_mul, ← classify_mul, h]
      exact Or.inr rfl
    rcases mulClass_fin_of_mul_fin hfin with ⟨ha, hb, hc⟩
    exact mul_assoc_of_classify_fin ha hb hc
  · rw [eq_of_classify_eq_posInf h, eq_of_classify_eq_posInf (hcl.symm.trans h)]
  · rw [eq_of_classify_eq_negInf h, eq_of_classify_eq_negInf (hcl.symm.trans h)]

private lemma signed_neg_mul (a b : SignedCommonMeadow) : -(a * b) = (-a) * b := by
  rcases a with x | _ | _ | _ <;> rcases b with y | _ | _ | _
  · simp [neg_mul]
  · simp
  · rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
    · rw [ofVal_mul_posInf_of_neg hxlt, neg_ofVal, ofVal_mul_posInf_of_pos (neg_pos.mpr hxlt),
        neg_negInf]
    · rw [← zero_eq_ofVal, zero_mul_posInf, zero_eq_ofVal, neg_ofVal, neg_zero,
        ← zero_eq_ofVal, zero_mul_posInf]
    · rw [ofVal_mul_posInf_of_pos hxgt, neg_ofVal, ofVal_mul_posInf_of_neg (neg_lt_zero.mpr hxgt),
        neg_posInf]
  · rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
    · rw [ofVal_mul_negInf_of_neg hxlt, neg_ofVal, ofVal_mul_negInf_of_pos (neg_pos.mpr hxlt),
        neg_posInf]
    · rw [← zero_eq_ofVal, zero_mul_negInf, zero_eq_ofVal, neg_ofVal, neg_zero,
        ← zero_eq_ofVal, zero_mul_negInf]
    · rw [ofVal_mul_negInf_of_pos hxgt, neg_ofVal, ofVal_mul_negInf_of_neg (neg_lt_zero.mpr hxgt),
        neg_negInf]
  · simp
  · rfl
  · rfl
  · rfl
  · rcases lt_trichotomy y 0 with hylt | rfl | hygt
    · rw [posInf_mul_ofVal_of_neg hylt, neg_posInf, negInf_mul_ofVal_of_neg hylt, neg_negInf]
    · rw [← zero_eq_ofVal, posInf_mul_zero, neg_posInf, negInf_mul_zero, zero_eq_ofVal,
        neg_ofVal, neg_zero]
    · rw [posInf_mul_ofVal_of_pos hygt, neg_posInf, negInf_mul_ofVal_of_pos hygt]
  · rfl
  · rfl
  · rfl
  · rcases lt_trichotomy y 0 with hylt | rfl | hygt
    · rw [negInf_mul_ofVal_of_neg hylt, neg_negInf, posInf_mul_ofVal_of_neg hylt, neg_posInf]
    · rw [← zero_eq_ofVal, negInf_mul_zero, neg_negInf, posInf_mul_zero, zero_eq_ofVal,
        neg_ofVal, neg_zero]
    · rw [negInf_mul_ofVal_of_pos hygt, neg_negInf, posInf_mul_ofVal_of_pos hygt]
  · rfl
  · rfl
  · rfl

private lemma signed_inv_mul (a b : SignedCommonMeadow) : inv (a * b) = inv a * inv b := by
  rcases a with x | _ | _ | _ <;> rcases b with y | _ | _ | _
  · by_cases hx : x = 0 <;> by_cases hy : y = 0
    · subst hx; subst hy
      rw [mul_ofVal, mul_zero, ← zero_eq_ofVal, inv_zero, mul_bot_left]
    · subst hx
      rw [mul_ofVal, zero_mul, ← zero_eq_ofVal, inv_zero, mul_bot_left]
    · subst hy
      rw [mul_ofVal, mul_zero, ← zero_eq_ofVal, inv_zero, mul_bot_right]
    · rw [mul_ofVal, inv_ofVal_of_ne_zero (mul_ne_zero hx hy), inv_ofVal_of_ne_zero hx,
        inv_ofVal_of_ne_zero hy, mul_ofVal, mul_inv, _root_.mul_comm]
  · simp
  · rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
    · rw [ofVal_mul_posInf_of_neg hxlt, inv_negInf, inv_posInf, mul_bot_right]
    · rw [← zero_eq_ofVal, zero_mul_posInf, inv_zero, mul_bot_left]
    · rw [ofVal_mul_posInf_of_pos hxgt, inv_posInf, mul_bot_right]
  · rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
    · rw [ofVal_mul_negInf_of_neg hxlt, inv_posInf, inv_negInf, mul_bot_right]
    · rw [← zero_eq_ofVal, zero_mul_negInf, inv_zero, mul_bot_left]
    · rw [ofVal_mul_negInf_of_pos hxgt, inv_negInf, mul_bot_right]
  · simp
  · simp
  · simp
  · simp
  · rcases lt_trichotomy y 0 with hylt | rfl | hygt
    · rw [posInf_mul_ofVal_of_neg hylt, inv_negInf, inv_posInf, mul_bot_left]
    · rw [← zero_eq_ofVal, posInf_mul_zero, inv_zero, mul_bot_right]
    · rw [posInf_mul_ofVal_of_pos hygt, inv_posInf, mul_bot_left]
  · simp
  · rfl
  · rfl
  · rcases lt_trichotomy y 0 with hylt | rfl | hygt
    · rw [negInf_mul_ofVal_of_neg hylt, inv_posInf, inv_negInf, mul_bot_left]
    · rw [← zero_eq_ofVal, negInf_mul_zero, inv_zero, mul_bot_right]
    · rw [negInf_mul_ofVal_of_pos hygt, inv_negInf, mul_bot_left]
  · simp
  · rfl
  · rfl

private lemma signed_div_mul_div (a b c d : SignedCommonMeadow) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, signed_inv_mul,
    mul_assoc, ← mul_assoc (inv b) c (inv d), mul_comm (inv b) c,
    mul_assoc c (inv b) (inv d), ← mul_assoc]

private lemma signed_div_ofVal_of_ne_zero (a : SignedCommonMeadow) {y : ℝ} (hy : y ≠ 0) :
    a / ofVal y = a * ofVal y⁻¹ := by
  rw [div_eq_mul_inv, inv_ofVal_of_ne_zero hy]

private lemma signed_inv_non_ofVal_ne_zero {b : SignedCommonMeadow}
    (hb : ∀ y : ℝ, y ≠ 0 → b ≠ ofVal y) : inv b = bot := by
  rcases b with y | _ | _ | _
  · by_cases hy : y = 0
    · subst hy; exact inv_zero
    · exact absurd rfl (hb y hy)
  · exact inv_bot
  · exact inv_posInf
  · exact inv_negInf

private lemma signed_div_div_div (a b c d : SignedCommonMeadow) :
    (a / b) / (c / d) = (a * (d * d)) / ((b * c) * d) := by
  by_cases hb : ∃ y : ℝ, y ≠ 0 ∧ b = ofVal y
  · rcases hb with ⟨y, hy, rfl⟩
    by_cases hc : ∃ z : ℝ, z ≠ 0 ∧ c = ofVal z
    · rcases hc with ⟨z, hz, rfl⟩
      by_cases hd : ∃ w : ℝ, w ≠ 0 ∧ d = ofVal w
      · rcases hd with ⟨w, hw, rfl⟩
        have hyzw : (y * z) * w ≠ 0 := mul_ne_zero (mul_ne_zero hy hz) hw
        have hzw : z / w ≠ 0 := div_ne_zero hz hw
        rw [signed_div_ofVal_of_ne_zero a hy, div_ofVal_of_ne_zero z hw,
          signed_div_ofVal_of_ne_zero _ hzw, mul_ofVal, mul_ofVal, mul_ofVal,
          signed_div_ofVal_of_ne_zero _ hyzw, mul_assoc, mul_assoc, mul_ofVal, mul_ofVal]
        congr 2
        field_simp
      · push Not at hd
        have hid : inv d = bot := signed_inv_non_ofVal_ne_zero hd
        have hind : inv ((ofVal y * ofVal z) * d) = bot := by
          rw [mul_ofVal, signed_inv_mul, hid, mul_bot_right]
        rw [div_eq_mul_inv (ofVal z) d, hid, mul_bot_right, div_bot_right,
          div_eq_mul_inv _ ((ofVal y * ofVal z) * d), hind, mul_bot_right]
    · push Not at hc
      have hic : inv c = bot := signed_inv_non_ofVal_ne_zero hc
      have hcd : inv (c / d) = bot := by
        rw [div_eq_mul_inv, signed_inv_mul, hic, mul_bot_left]
      have hbcd : inv ((ofVal y * c) * d) = bot := by
        rw [signed_inv_mul, signed_inv_mul, hic, mul_bot_right, mul_bot_left]
      rw [div_eq_mul_inv (a / ofVal y) (c / d), hcd, mul_bot_right,
        div_eq_mul_inv _ ((ofVal y * c) * d), hbcd, mul_bot_right]
  · push Not at hb
    have hib : inv b = bot := signed_inv_non_ofVal_ne_zero hb
    have hbcd : inv ((b * c) * d) = bot := by
      rw [signed_inv_mul, signed_inv_mul, hib, mul_bot_left, mul_bot_left]
    rw [div_eq_mul_inv a b, hib, mul_bot_right, div_bot_left,
      div_eq_mul_inv _ ((b * c) * d), hbcd, mul_bot_right]

private lemma signed_posInf_add_mul_ofVal {z y : ℝ} : posInf + ofVal z * ofVal y = posInf := by
  rw [mul_ofVal, posInf_add_ofVal]

private lemma signed_negInf_add_mul_ofVal {z y : ℝ} : negInf + ofVal z * ofVal y = negInf := by
  rw [mul_ofVal, negInf_add_ofVal]

private lemma signed_inf_mul_add_mul (a c : SignedCommonMeadow) {y w : ℝ}
    (hy : y ≠ 0) (hw : w ≠ 0) (ha : a = posInf ∨ a = negInf) :
    (a * ofVal w + c * ofVal y) * ofVal (y * w)⁻¹ = a * ofVal y⁻¹ + c * ofVal w⁻¹ := by
  rcases lt_trichotomy y 0 with hylt | rfl | hygt <;>
    rcases lt_trichotomy w 0 with hwlt | rfl | hwgt
  all_goals
    try exact absurd rfl hy
    try exact absurd rfl hw
  · have hyw : 0 < y * w := mul_pos_of_neg_of_neg hylt hwlt
    rcases ha with rfl | rfl <;> rcases c with z | _ | _ | _
    · rw [posInf_mul_ofVal_of_neg hwlt, signed_negInf_add_mul_ofVal,
        negInf_mul_ofVal_of_pos (inv_pos.mpr hyw),
        posInf_mul_ofVal_of_neg (inv_lt_zero.mpr hylt), signed_negInf_add_mul_ofVal]
    · simp
    · rw [posInf_mul_ofVal_of_neg hwlt, posInf_mul_ofVal_of_neg hylt, negInf_add_negInf,
        negInf_mul_ofVal_of_pos (inv_pos.mpr hyw),
        posInf_mul_ofVal_of_neg (inv_lt_zero.mpr hylt),
        posInf_mul_ofVal_of_neg (inv_lt_zero.mpr hwlt), negInf_add_negInf]
    · rw [posInf_mul_ofVal_of_neg hwlt, negInf_mul_ofVal_of_neg hylt, negInf_add_posInf,
        mul_bot_left, posInf_mul_ofVal_of_neg (inv_lt_zero.mpr hylt),
        negInf_mul_ofVal_of_neg (inv_lt_zero.mpr hwlt), negInf_add_posInf]
    · rw [negInf_mul_ofVal_of_neg hwlt, signed_posInf_add_mul_ofVal,
        posInf_mul_ofVal_of_pos (inv_pos.mpr hyw),
        negInf_mul_ofVal_of_neg (inv_lt_zero.mpr hylt), signed_posInf_add_mul_ofVal]
    · simp
    · rw [negInf_mul_ofVal_of_neg hwlt, posInf_mul_ofVal_of_neg hylt, posInf_add_negInf,
        mul_bot_left, negInf_mul_ofVal_of_neg (inv_lt_zero.mpr hylt),
        posInf_mul_ofVal_of_neg (inv_lt_zero.mpr hwlt), posInf_add_negInf]
    · rw [negInf_mul_ofVal_of_neg hwlt, negInf_mul_ofVal_of_neg hylt, posInf_add_posInf,
        posInf_mul_ofVal_of_pos (inv_pos.mpr hyw),
        negInf_mul_ofVal_of_neg (inv_lt_zero.mpr hylt),
        negInf_mul_ofVal_of_neg (inv_lt_zero.mpr hwlt), posInf_add_posInf]
  · have hyw : y * w < 0 := mul_neg_of_neg_of_pos hylt hwgt
    rcases ha with rfl | rfl <;> rcases c with z | _ | _ | _
    · rw [posInf_mul_ofVal_of_pos hwgt, signed_posInf_add_mul_ofVal,
        posInf_mul_ofVal_of_neg (inv_lt_zero.mpr hyw),
        posInf_mul_ofVal_of_neg (inv_lt_zero.mpr hylt), signed_negInf_add_mul_ofVal]
    · simp
    · rw [posInf_mul_ofVal_of_pos hwgt, posInf_mul_ofVal_of_neg hylt, posInf_add_negInf,
        mul_bot_left, posInf_mul_ofVal_of_neg (inv_lt_zero.mpr hylt),
        posInf_mul_ofVal_of_pos (inv_pos.mpr hwgt), negInf_add_posInf]
    · rw [posInf_mul_ofVal_of_pos hwgt, negInf_mul_ofVal_of_neg hylt, posInf_add_posInf,
        posInf_mul_ofVal_of_neg (inv_lt_zero.mpr hyw),
        posInf_mul_ofVal_of_neg (inv_lt_zero.mpr hylt),
        negInf_mul_ofVal_of_pos (inv_pos.mpr hwgt), negInf_add_negInf]
    · rw [negInf_mul_ofVal_of_pos hwgt, signed_negInf_add_mul_ofVal,
        negInf_mul_ofVal_of_neg (inv_lt_zero.mpr hyw),
        negInf_mul_ofVal_of_neg (inv_lt_zero.mpr hylt), signed_posInf_add_mul_ofVal]
    · simp
    · rw [negInf_mul_ofVal_of_pos hwgt, posInf_mul_ofVal_of_neg hylt, negInf_add_negInf,
        negInf_mul_ofVal_of_neg (inv_lt_zero.mpr hyw),
        negInf_mul_ofVal_of_neg (inv_lt_zero.mpr hylt),
        posInf_mul_ofVal_of_pos (inv_pos.mpr hwgt), posInf_add_posInf]
    · rw [negInf_mul_ofVal_of_pos hwgt, negInf_mul_ofVal_of_neg hylt, negInf_add_posInf,
        mul_bot_left, negInf_mul_ofVal_of_neg (inv_lt_zero.mpr hylt),
        negInf_mul_ofVal_of_pos (inv_pos.mpr hwgt), posInf_add_negInf]
  · have hyw : y * w < 0 := mul_neg_of_pos_of_neg hygt hwlt
    rcases ha with rfl | rfl <;> rcases c with z | _ | _ | _
    · rw [posInf_mul_ofVal_of_neg hwlt, signed_negInf_add_mul_ofVal,
        negInf_mul_ofVal_of_neg (inv_lt_zero.mpr hyw),
        posInf_mul_ofVal_of_pos (inv_pos.mpr hygt), signed_posInf_add_mul_ofVal]
    · simp
    · rw [posInf_mul_ofVal_of_neg hwlt, posInf_mul_ofVal_of_pos hygt, negInf_add_posInf,
        mul_bot_left, posInf_mul_ofVal_of_pos (inv_pos.mpr hygt),
        posInf_mul_ofVal_of_neg (inv_lt_zero.mpr hwlt), posInf_add_negInf]
    · rw [posInf_mul_ofVal_of_neg hwlt, negInf_mul_ofVal_of_pos hygt, negInf_add_negInf,
        negInf_mul_ofVal_of_neg (inv_lt_zero.mpr hyw),
        posInf_mul_ofVal_of_pos (inv_pos.mpr hygt),
        negInf_mul_ofVal_of_neg (inv_lt_zero.mpr hwlt), posInf_add_posInf]
    · rw [negInf_mul_ofVal_of_neg hwlt, signed_posInf_add_mul_ofVal,
        posInf_mul_ofVal_of_neg (inv_lt_zero.mpr hyw),
        negInf_mul_ofVal_of_pos (inv_pos.mpr hygt), signed_negInf_add_mul_ofVal]
    · simp
    · rw [negInf_mul_ofVal_of_neg hwlt, posInf_mul_ofVal_of_pos hygt, posInf_add_posInf,
        posInf_mul_ofVal_of_neg (inv_lt_zero.mpr hyw),
        negInf_mul_ofVal_of_pos (inv_pos.mpr hygt),
        posInf_mul_ofVal_of_neg (inv_lt_zero.mpr hwlt), negInf_add_negInf]
    · rw [negInf_mul_ofVal_of_neg hwlt, negInf_mul_ofVal_of_pos hygt, posInf_add_negInf,
        mul_bot_left, negInf_mul_ofVal_of_pos (inv_pos.mpr hygt),
        negInf_mul_ofVal_of_neg (inv_lt_zero.mpr hwlt), negInf_add_posInf]
  · have hyw : 0 < y * w := mul_pos hygt hwgt
    rcases ha with rfl | rfl <;> rcases c with z | _ | _ | _
    · rw [posInf_mul_ofVal_of_pos hwgt, signed_posInf_add_mul_ofVal,
        posInf_mul_ofVal_of_pos (inv_pos.mpr hyw),
        posInf_mul_ofVal_of_pos (inv_pos.mpr hygt), signed_posInf_add_mul_ofVal]
    · simp
    · rw [posInf_mul_ofVal_of_pos hwgt, posInf_mul_ofVal_of_pos hygt, posInf_add_posInf,
        posInf_mul_ofVal_of_pos (inv_pos.mpr hyw),
        posInf_mul_ofVal_of_pos (inv_pos.mpr hygt),
        posInf_mul_ofVal_of_pos (inv_pos.mpr hwgt), posInf_add_posInf]
    · rw [posInf_mul_ofVal_of_pos hwgt, negInf_mul_ofVal_of_pos hygt, posInf_add_negInf,
        mul_bot_left, posInf_mul_ofVal_of_pos (inv_pos.mpr hygt),
        negInf_mul_ofVal_of_pos (inv_pos.mpr hwgt), posInf_add_negInf]
    · rw [negInf_mul_ofVal_of_pos hwgt, signed_negInf_add_mul_ofVal,
        negInf_mul_ofVal_of_pos (inv_pos.mpr hyw),
        negInf_mul_ofVal_of_pos (inv_pos.mpr hygt), signed_negInf_add_mul_ofVal]
    · simp
    · rw [negInf_mul_ofVal_of_pos hwgt, posInf_mul_ofVal_of_pos hygt, negInf_add_posInf,
        mul_bot_left, negInf_mul_ofVal_of_pos (inv_pos.mpr hygt),
        posInf_mul_ofVal_of_pos (inv_pos.mpr hwgt), negInf_add_posInf]
    · rw [negInf_mul_ofVal_of_pos hwgt, negInf_mul_ofVal_of_pos hygt, negInf_add_negInf,
        negInf_mul_ofVal_of_pos (inv_pos.mpr hyw),
        negInf_mul_ofVal_of_pos (inv_pos.mpr hygt),
        negInf_mul_ofVal_of_pos (inv_pos.mpr hwgt), negInf_add_negInf]

private lemma signed_div_add_div (a b c d : SignedCommonMeadow) :
    (a / b) + (c / d) = (a * d + c * b) / (b * d) := by
  by_cases hb : ∃ y : ℝ, y ≠ 0 ∧ b = ofVal y
  · rcases hb with ⟨y, hy, rfl⟩
    by_cases hd : ∃ w : ℝ, w ≠ 0 ∧ d = ofVal w
    · rcases hd with ⟨w, hw, rfl⟩
      have hyw : y * w ≠ 0 := mul_ne_zero hy hw
      rw [signed_div_ofVal_of_ne_zero a hy, signed_div_ofVal_of_ne_zero c hw, mul_ofVal,
        signed_div_ofVal_of_ne_zero _ hyw]
      rcases a with x | _ | _ | _
      · rcases c with z | _ | _ | _
        · rw [mul_ofVal, mul_ofVal, add_ofVal, mul_ofVal, mul_ofVal, add_ofVal, mul_ofVal,
            ofVal.injEq]
          field_simp
        · simp
        · rw [add_comm (ofVal x * ofVal w), add_comm (ofVal x * ofVal y⁻¹), _root_.mul_comm y w]
          exact (signed_inf_mul_add_mul posInf (ofVal x) hw hy (Or.inl rfl)).symm
        · rw [add_comm (ofVal x * ofVal w), add_comm (ofVal x * ofVal y⁻¹), _root_.mul_comm y w]
          exact (signed_inf_mul_add_mul negInf (ofVal x) hw hy (Or.inr rfl)).symm
      · simp
      · exact (signed_inf_mul_add_mul posInf c hy hw (Or.inl rfl)).symm
      · exact (signed_inf_mul_add_mul negInf c hy hw (Or.inr rfl)).symm
    · push Not at hd
      have hid : inv d = bot := signed_inv_non_ofVal_ne_zero hd
      have hibd : inv (ofVal y * d) = bot := by rw [signed_inv_mul, hid, mul_bot_right]
      rw [div_eq_mul_inv c d, hid, mul_bot_right, add_bot_right,
        div_eq_mul_inv _ (ofVal y * d), hibd, mul_bot_right]
  · push Not at hb
    have hib : inv b = bot := signed_inv_non_ofVal_ne_zero hb
    have hibd : inv (b * d) = bot := by rw [signed_inv_mul, hib, mul_bot_left]
    rw [div_eq_mul_inv a b, hib, mul_bot_right, add_bot_left,
      div_eq_mul_inv _ (b * d), hibd, mul_bot_right]

private lemma flattenCommonMeadow_isDivFree_isBotFree {α : Type*} (t : MeadowExpr Empty Empty α) :
    (flattenCommonMeadow t).1.isDivFree ∧ (flattenCommonMeadow t).1.isBotFree ∧
      (flattenCommonMeadow t).2.isDivFree ∧ (flattenCommonMeadow t).2.isBotFree := by
  induction t with
  | zero | one | bot | var _ => exact ⟨trivial, trivial, trivial, trivial⟩
  | neg t ih => exact ih
  | add t₁ t₂ ih₁ ih₂ =>
    exact ⟨⟨⟨ih₁.1, ih₂.2.2.1⟩, ⟨ih₂.1, ih₁.2.2.1⟩⟩,
      ⟨⟨ih₁.2.1, ih₂.2.2.2⟩, ⟨ih₂.2.1, ih₁.2.2.2⟩⟩,
      ⟨ih₁.2.2.1, ih₂.2.2.1⟩, ⟨ih₁.2.2.2, ih₂.2.2.2⟩⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    exact ⟨⟨ih₁.1, ih₂.1⟩, ⟨ih₁.2.1, ih₂.2.1⟩,
      ⟨ih₁.2.2.1, ih₂.2.2.1⟩, ⟨ih₁.2.2.2, ih₂.2.2.2⟩⟩
  | div t₁ t₂ ih₁ ih₂ =>
    exact ⟨⟨ih₁.1, ⟨ih₂.2.2.1, ih₂.2.2.1⟩⟩, ⟨ih₁.2.1, ⟨ih₂.2.2.2, ih₂.2.2.2⟩⟩,
      ⟨⟨ih₁.2.2.1, ih₂.1⟩, ih₂.2.2.1⟩, ⟨⟨ih₁.2.2.2, ih₂.2.1⟩, ih₂.2.2.2⟩⟩
  | ext1 op _ | ext2 op _ _ => exact Empty.elim op

private lemma evalTerm_flattenCommonMeadow {α : Type*} (ρ : α → SignedCommonMeadow)
    (t : MeadowExpr Empty Empty α) :
    evalTerm ρ t =
      evalTerm ρ (flattenCommonMeadow t).1 / evalTerm ρ (flattenCommonMeadow t).2 := by
  induction t with
  | zero =>
    rw [flattenCommonMeadow_zero]
    simp only [evalTerm, div_one]
  | one =>
    rw [flattenCommonMeadow_one]
    simp only [evalTerm, div_one]
  | bot =>
    rw [flattenCommonMeadow_bot]
    simp only [evalTerm, div_zero]
  | var x =>
    rw [flattenCommonMeadow_var]
    simp only [evalTerm, div_one]
  | neg t ih =>
    rw [flattenCommonMeadow_neg]
    simp only [evalTerm]
    rw [ih, div_eq_mul_inv, div_eq_mul_inv, signed_neg_mul]
  | add t₁ t₂ ih₁ ih₂ =>
    rw [flattenCommonMeadow_add]
    simp only [evalTerm]
    rw [ih₁, ih₂]
    exact signed_div_add_div _ _ _ _
  | mul t₁ t₂ ih₁ ih₂ =>
    rw [flattenCommonMeadow_mul]
    simp only [evalTerm]
    rw [ih₁, ih₂]
    exact signed_div_mul_div _ _ _ _
  | div t₁ t₂ ih₁ ih₂ =>
    rw [flattenCommonMeadow_div]
    simp only [evalTerm]
    rw [ih₁, ih₂]
    exact signed_div_div_div _ _ _ _
  | ext1 op _ | ext2 op _ _ => exact Empty.elim op

/-- Section 8.3 (line 1073): fracterm flattening is preserved in the signed common meadow
$\mathbb{R}_{\bot, \infty_{\mathsf{cmp}}}$. -/
theorem fracterm_flattening {α : Type*} (t : MeadowExpr Empty Empty α) :
    ∃ p q : MeadowExpr Empty Empty α,
      p.isDivFree ∧ p.isBotFree ∧ q.isDivFree ∧ q.isBotFree ∧
      ∀ ρ : α → SignedCommonMeadow,
        evalTerm ρ t = evalTerm ρ p / evalTerm ρ q :=
  let h := flattenCommonMeadow_isDivFree_isBotFree t
  ⟨(flattenCommonMeadow t).1, (flattenCommonMeadow t).2,
    h.1, h.2.1, h.2.2.1, h.2.2.2, fun ρ ↦ evalTerm_flattenCommonMeadow ρ t⟩

end SignedCommonMeadow

end SignedCommonMeadowSection

section BayesPriceTheorem

/-- Finitely additive probability function $P : S \to \mathbb{R}$ on a Boolean algebra `S` of
events (Section 8.4 of `arXiv:2502.07148v1`). -/
@[ext]
structure BooleanProbFunction (S : Type*) [BooleanAlgebra S] where
  /-- Probability mass assigned to each event. -/
  prob : S → ℝ
  /-- Nonnegativity of probabilities. -/
  nonneg : ∀ A : S, 0 ≤ prob A
  /-- Probability of the impossible event $\bot$ is `0`. -/
  prob_bot : prob ⊥ = 0
  /-- Probability of the sure event $\top$ is `1`. -/
  prob_top : prob ⊤ = 1
  /-- Finite additivity on disjoint events. -/
  additive : ∀ A B : S, Disjoint A B → prob (A ⊔ B) = prob A + prob B

namespace BooleanProbFunction

variable {S : Type*} [BooleanAlgebra S] (P : BooleanProbFunction S)

/-- Monotonicity of a probability function on a Boolean algebra. -/
lemma mono {A B : S} (hAB : A ≤ B) : P.prob A ≤ P.prob B := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  have hsup : A ⊔ (B \ A) = B := sup_sdiff_cancel_right hAB
  have hadd := P.additive A (B \ A) hdisj
  rw [hsup] at hadd
  linarith [P.nonneg (B \ A)]

/-- If $P(A) = 0$, then $P(A \wedge B) = 0$. -/
lemma prob_inf_eq_zero_of_left {A B : S} (hA : P.prob A = 0) : P.prob (A ⊓ B) = 0 :=
  le_antisymm (hA ▸ P.mono inf_le_left) (P.nonneg (A ⊓ B))

/-- Probability value $P(A)$ embedded into the common meadow $\mathbb{R}_\bot$. -/
def meadowProb (A : S) : CommonMeadow ℝ :=
  CommonMeadow.ofVal (P.prob A)

/-- Definitional unfolding of `meadowProb`. -/
lemma meadowProb_def (A : S) : P.meadowProb A = CommonMeadow.ofVal (P.prob A) := rfl

lemma meadowProb_eq_zero_iff (A : S) : P.meadowProb A = 0 ↔ P.prob A = 0 :=
  CommonMeadow.ofVal_eq_zero_iff

/-- Conditional probability $P(A \mid B) = \frac{P(A \wedge B)}{P(B)}$ in the common meadow
$\mathbb{R}_\bot$ (Section 8.4, line 1107). -/
noncomputable def condProb (A B : S) : CommonMeadow ℝ :=
  P.meadowProb (A ⊓ B) / P.meadowProb B

/-- Definitional unfolding of `condProb`. -/
lemma condProb_def (A B : S) : P.condProb A B = P.meadowProb (A ⊓ B) / P.meadowProb B := rfl

/-- Proposition 8.1 (`arXiv:2502.07148v1`, Bayes–Price Theorem in $\mathbb{R}_\bot$):
if $P(A) \neq 0 \vee P(B) = 0$, then $P(A \mid B) = \frac{P(B \mid A) \cdot P(A)}{P(B)}$. -/
theorem bayes_price_of_ne_zero_or_eq_zero (A B : S)
    (h : P.meadowProb A ≠ 0 ∨ P.meadowProb B = 0) :
    P.condProb A B = (P.condProb B A * P.meadowProb A) / P.meadowProb B := by
  rcases h with hA | hB
  · have hA_real : P.prob A ≠ 0 := fun h0 ↦ hA ((P.meadowProb_eq_zero_iff A).2 h0)
    by_cases hB0 : P.prob B = 0
    · have hB : P.meadowProb B = 0 := (P.meadowProb_eq_zero_iff B).2 hB0
      rw [condProb_def, condProb_def, hB, CommonMeadow.div_zero_right, CommonMeadow.div_zero_right]
    · rw [condProb_def, condProb_def, meadowProb_def, meadowProb_def, meadowProb_def,
        meadowProb_def, CommonMeadow.div_ofVal_of_ne_zero _ hB0,
        CommonMeadow.div_ofVal_of_ne_zero _ hA_real, CommonMeadow.mul_ofVal,
        CommonMeadow.div_ofVal_of_ne_zero _ hB0, CommonMeadow.ofVal_inj, inf_comm B A,
        div_mul_cancel₀ _ hA_real]
  · rw [condProb_def, condProb_def, hB, CommonMeadow.div_zero_right, CommonMeadow.div_zero_right]

/-- Complete characterization of the Bayes–Price identity in $\mathbb{R}_\bot$:
$P(A \mid B) = \frac{P(B \mid A) \cdot P(A)}{P(B)}$ holds if and only if
$P(A) \neq 0 \vee P(B) = 0$. -/
theorem bayes_price_iff (A B : S) :
    P.condProb A B = (P.condProb B A * P.meadowProb A) / P.meadowProb B ↔
      P.meadowProb A ≠ 0 ∨ P.meadowProb B = 0 := by
  refine ⟨fun heq ↦ ?_, P.bayes_price_of_ne_zero_or_eq_zero A B⟩
  by_cases hA : P.meadowProb A = 0
  · refine Or.inr ?_
    by_contra hB
    have hA_real : P.prob A = 0 := (P.meadowProb_eq_zero_iff A).1 hA
    have hB_real : P.prob B ≠ 0 := fun h0 ↦ hB ((P.meadowProb_eq_zero_iff B).2 h0)
    have hAB_real : P.prob (A ⊓ B) = 0 := P.prob_inf_eq_zero_of_left hA_real
    have hBA_real : P.prob (B ⊓ A) = 0 := by rw [inf_comm]; exact hAB_real
    rw [condProb_def, condProb_def, meadowProb_def, meadowProb_def, meadowProb_def,
      meadowProb_def, hAB_real, hBA_real, hA_real, CommonMeadow.div_ofVal_of_ne_zero 0 hB_real,
      zero_div, CommonMeadow.div_ofVal_zero, CommonMeadow.mul_bot_left,
      CommonMeadow.div_bot_left] at heq
    exact CommonMeadow.ofVal_ne_bot 0 heq
  · exact Or.inl hA

end BooleanProbFunction

/-- Concrete counterexample on the Boolean algebra `Set Bool` (with $P(\{\mathrm{false}\}) = 0$,
$P(\{\mathrm{true}\}) = 1$) showing that the Bayes–Price formula fails without the disjunctive
guard $P(A) \neq 0 \vee P(B) = 0$: $P(A \mid B) = 0$ whereas
$\frac{P(B \mid A) \cdot P(A)}{P(B)} = \bot$. -/
theorem exists_bool_bayes_price_fails :
    ∃ (P : BooleanProbFunction (Set Bool)) (A B : Set Bool),
      P.meadowProb A = 0 ∧ P.meadowProb B ≠ 0 ∧
      P.condProb A B = 0 ∧
      (P.condProb B A * P.meadowProb A) / P.meadowProb B = CommonMeadow.bot := by
  classical
  let P : BooleanProbFunction (Set Bool) :=
    { prob := fun s ↦ if true ∈ s then 1 else 0
      nonneg := fun s ↦ by split_ifs <;> norm_num
      prob_bot := by simp
      prob_top := by simp
      additive := fun A B hdisj ↦ by
        rw [Set.disjoint_left] at hdisj
        by_cases hA : true ∈ A <;> by_cases hB : true ∈ B
        · exact absurd hB (hdisj hA)
        · simp [hA, hB]
        · simp [hA, hB]
        · simp [hA, hB] }
  refine ⟨P, {false}, {true}, ?_, ?_, ?_, ?_⟩
  · simp [BooleanProbFunction.meadowProb, P]
  · simp [BooleanProbFunction.meadowProb, P]
  · have hinter : ({false} : Set Bool) ⊓ {true} = ∅ := by ext x; cases x <;> simp
    simp [BooleanProbFunction.condProb, BooleanProbFunction.meadowProb, hinter, P,
      CommonMeadow.zero_eq_ofVal]
  · have hinter : ({true} : Set Bool) ⊓ {false} = ∅ := by ext x; cases x <;> simp
    simp [BooleanProbFunction.condProb, BooleanProbFunction.meadowProb, hinter, P]

end BayesPriceTheorem

end Papers.arxiv_2502_07148

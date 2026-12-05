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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Papers.arxiv_2502_07148.CommonMeadow

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fracterm Flattening in Common Meadows and Their Expansions

Formalizes the syntactic framework of fracterms and flat fracterms over common meadows and
their expansions on $\mathbb{R}_\bot$, proving positive fracterm flattening theorems and the
negative counterexample for left-sequential multiplication alone.

## Main declarations

- `MeadowExpr`: inductive algebraic term syntax over common meadows extended with unary
  (`Op1`) and binary (`Op2`) extra operators and variables in `α`.
- `MeadowExpr.isDivFree`, `MeadowExpr.isBotFree`, `MeadowExpr.IsFlatFracterm`,
  `MeadowExpr.eval`: syntactic predicates for division-free terms, $\bot$-free terms, flat
  fracterms, and evaluation in `CommonMeadow ℝ`.
- `commonMeadow_fracterm_flattening`: every term over $\mathbb{R}_\bot$ is equivalent to a
  flat fracterm $p / q$ with $p, q$ both division-free and $\bot$-free.
- `condOp_div_left`, `condOp_div_middle`, `condOp_div_right`,
  `condOpMeadow_fracterm_flattening`, `condOpLogMeadow_fracterm_flattening`: flattening
  identities and fracterm flattening for $\mathbb{R}_{\bot, x \lhd y \rhd z}$ and
  $\mathbb{R}_{\bot, x \lhd y \rhd z, \log_2}$.
- `meadowLog2_div_eq`: logarithmic division flattening identity in $\mathbb{R}_{\bot, \log_2}$.
- `not_fracterm_flattening_leftSeqMul`: proof that fracterm flattening fails in
  $\mathbb{R}_{\bot, \leftmult}$ using the non-flattenable term $x \leftmult (1 / x)$.
- `meadowSignSq_div`, `leftSeqMul_div_left`, `leftSeqMul_div_right`,
  `signSqLogMeadow_fracterm_flattening`: flattening identities for $\mathsf{s}^2$ and
  $\leftmult$ and fracterm flattening in $\mathbb{R}_{\bot, \log_2, \mathsf{s}^2}$.

## Source correspondence

In `main.tex` (`arXiv:2502.07148v1`), Section 7
(`\label{flattening}`):
- Section 7.1, Definition 7.1 & Theorem 7.1 (`\label{FF}`): `MeadowExpr.IsFlatFracterm`,
  `flattenCommonMeadow`, `commonMeadow_fracterm_flattening`.
- Section 7.2, Proposition 7.1: `condOp_div_left`, `condOp_div_middle`, `condOp_div_right`,
  `CondMeadowExpr`, `condOpMeadow_fracterm_flattening`.
- Section 7.2, Lemma 7.1 (`\label{LogCase}`): `meadowLog2_div_eq`,
  `condOpLogMeadow_fracterm_flattening`.
- Section 7.2, Proposition 7.2: `not_fracterm_flattening_leftSeqMul`, `meadowSignSq_div`,
  `leftSeqMul_div_left`, `leftSeqMul_div_right`.
- Section 7.3, Proposition 7.3: `signSqLogMeadow_fracterm_flattening`.
-/

@[expose] public section

namespace Papers.arxiv_2502_07148

open scoped CommonMeadow

section AlgebraicIdentities

private lemma div_one_eq (a : CommonMeadow ℝ) : a / 1 = a := by
  rcases a with _ | x
  · rfl
  · rw [CommonMeadow.some_eq_ofVal, CommonMeadow.one_eq_ofVal,
      CommonMeadow.div_ofVal_of_ne_zero x one_ne_zero, _root_.div_one]

private lemma neg_div_eq (a b : CommonMeadow ℝ) : -(a / b) = (-a) / b := by
  rcases a with _ | x <;> rcases b with _ | y
  · rfl
  · rfl
  · rfl
  · rw [CommonMeadow.some_eq_ofVal, CommonMeadow.some_eq_ofVal]
    by_cases hy : y = 0
    · subst hy
      simp
    · simp [hy, _root_.neg_div]

private lemma div_add_div_eq (a b c d : CommonMeadow ℝ) :
    (a / b) + (c / d) = (a * d + c * b) / (b * d) := by
  rcases a with _ | x <;> rcases b with _ | y <;> rcases c with _ | z <;> rcases d with _ | w <;>
    simp only [CommonMeadow.none_eq_bot, CommonMeadow.some_eq_ofVal, CommonMeadow.div_bot_left,
      CommonMeadow.div_bot_right, CommonMeadow.add_bot_left, CommonMeadow.add_bot_right,
      CommonMeadow.mul_bot_left, CommonMeadow.mul_bot_right]
  by_cases hy : y = 0 <;> by_cases hw : w = 0
  · subst hy; subst hw; simp
  · subst hy; simp
  · subst hw; simp
  · simp [hy, hw, mul_eq_zero, _root_.div_add_div, mul_comm]

private lemma div_div_div_eq (a b c d : CommonMeadow ℝ) :
    (a / b) / (c / d) = (a * (d * d)) / ((b * c) * d) := by
  rcases a with _ | x <;> rcases b with _ | y <;> rcases c with _ | z <;> rcases d with _ | w <;>
    simp only [CommonMeadow.none_eq_bot, CommonMeadow.some_eq_ofVal, CommonMeadow.div_bot_left,
      CommonMeadow.div_bot_right, CommonMeadow.mul_bot_left, CommonMeadow.mul_bot_right]
  by_cases hy : y = 0 <;> by_cases hz : z = 0 <;> by_cases hw : w = 0
  · subst hy; subst hz; subst hw; simp
  · subst hy; subst hz; simp
  · subst hy; subst hw; simp
  · subst hy; simp [hw]
  · subst hz; subst hw; simp
  · subst hz; simp [hy, hw, zero_div]
  · subst hw; simp [hy]
  · have hyzw : (y * z) * w ≠ 0 := mul_ne_zero (mul_ne_zero hy hz) hw
    have hzw : z / w ≠ 0 := div_ne_zero hz hw
    simp only [CommonMeadow.div_ofVal_of_ne_zero _ hy, CommonMeadow.div_ofVal_of_ne_zero _ hw,
      CommonMeadow.div_ofVal_of_ne_zero _ hzw, CommonMeadow.mul_ofVal,
      CommonMeadow.div_ofVal_of_ne_zero _ hyzw, CommonMeadow.ofVal_inj]
    field_simp

private lemma div_mul_right_eq (a b c : CommonMeadow ℝ) : (a / b) * c = (a * c) / b := by
  rcases a with _ | x <;> rcases b with _ | y <;> rcases c with _ | z <;>
    simp only [CommonMeadow.none_eq_bot, CommonMeadow.some_eq_ofVal, CommonMeadow.div_bot_left,
      CommonMeadow.div_bot_right, CommonMeadow.mul_bot_left, CommonMeadow.mul_bot_right]
  by_cases hy : y = 0
  · subst hy; simp
  · simp [hy, _root_.div_mul_eq_mul_div]

private lemma mul_ofVal_div_ofVal_cancel {v : ℝ} (hv : v ≠ 0) (a : CommonMeadow ℝ) :
    (a * CommonMeadow.ofVal v) / CommonMeadow.ofVal v = a := by
  rcases a with _ | x
  · simp [CommonMeadow.none_eq_bot]
  · rw [CommonMeadow.some_eq_ofVal, CommonMeadow.mul_ofVal,
      CommonMeadow.div_ofVal_of_ne_zero _ hv, mul_div_cancel_right₀ x hv]

private lemma pow_two_eq_mul_self (a : CommonMeadow ℝ) : a ^ 2 = a * a := by
  rcases a with _ | x
  · rfl
  · simp [CommonMeadow.some_eq_ofVal]

private lemma one_add_one_eq_two : (1 : CommonMeadow ℝ) + 1 = 2 := by
  rw [CommonMeadow.one_eq_ofVal, CommonMeadow.add_ofVal, CommonMeadow.ofNat_eq_ofVal 2,
    CommonMeadow.ofVal_inj]
  norm_num

end AlgebraicIdentities

section TermSyntax

/-- Inductive algebraic term syntax over common meadows extended with unary (`Op1`) and binary
(`Op2`) extra operators and variables indexed by `α`. -/
inductive MeadowExpr (Op1 Op2 α : Type*) where
  /-- Constant `0`. -/
  | zero : MeadowExpr Op1 Op2 α
  /-- Constant `1`. -/
  | one : MeadowExpr Op1 Op2 α
  /-- Default peripheral constant $\bot$. -/
  | bot : MeadowExpr Op1 Op2 α
  /-- Variable `x : α`. -/
  | var (x : α) : MeadowExpr Op1 Op2 α
  /-- Additive inverse `-t`. -/
  | neg (t : MeadowExpr Op1 Op2 α) : MeadowExpr Op1 Op2 α
  /-- Addition `t₁ + t₂`. -/
  | add (t₁ t₂ : MeadowExpr Op1 Op2 α) : MeadowExpr Op1 Op2 α
  /-- Multiplication `t₁ * t₂`. -/
  | mul (t₁ t₂ : MeadowExpr Op1 Op2 α) : MeadowExpr Op1 Op2 α
  /-- Division `t₁ / t₂`. -/
  | div (t₁ t₂ : MeadowExpr Op1 Op2 α) : MeadowExpr Op1 Op2 α
  /-- Application of an extra unary operator `op : Op1`. -/
  | ext1 (op : Op1) (t : MeadowExpr Op1 Op2 α) : MeadowExpr Op1 Op2 α
  /-- Application of an extra binary operator `op : Op2`. -/
  | ext2 (op : Op2) (t₁ t₂ : MeadowExpr Op1 Op2 α) : MeadowExpr Op1 Op2 α

namespace MeadowExpr

variable {Op1 Op2 α : Type*}

/-- Predicate asserting that a term contains no occurrence of the division constructor `div`. -/
def isDivFree : MeadowExpr Op1 Op2 α → Prop
  | .zero | .one | .bot | .var _ => True
  | .neg t | .ext1 _ t => t.isDivFree
  | .add t₁ t₂ | .mul t₁ t₂ | .ext2 _ t₁ t₂ => t₁.isDivFree ∧ t₂.isDivFree
  | .div _ _ => False

/-- Predicate asserting that a term contains no occurrence of the peripheral constant `bot`. -/
def isBotFree : MeadowExpr Op1 Op2 α → Prop
  | .zero | .one | .var _ => True
  | .bot => False
  | .neg t | .ext1 _ t => t.isBotFree
  | .add t₁ t₂ | .mul t₁ t₂ | .div t₁ t₂ | .ext2 _ t₁ t₂ => t₁.isBotFree ∧ t₂.isBotFree

/-- Definition 7.1: a flat fracterm is a term of the form `p / q` whose numerator `p` and
denominator `q` are both division-free. -/
def IsFlatFracterm (t : MeadowExpr Op1 Op2 α) : Prop :=
  ∃ p q, p.isDivFree ∧ q.isDivFree ∧ t = .div p q

/-- Evaluation of a `MeadowExpr` in `CommonMeadow ℝ` relative to interpretations `i₁`, `i₂` of
the extra operators and a variable assignment `ρ`. -/
noncomputable def eval (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ)
    (ρ : α → CommonMeadow ℝ) : MeadowExpr Op1 Op2 α → CommonMeadow ℝ
  | .zero => 0
  | .one => 1
  | .bot => CommonMeadow.bot
  | .var x => ρ x
  | .neg t => -(t.eval i₁ i₂ ρ)
  | .add t₁ t₂ => t₁.eval i₁ i₂ ρ + t₂.eval i₁ i₂ ρ
  | .mul t₁ t₂ => t₁.eval i₁ i₂ ρ * t₂.eval i₁ i₂ ρ
  | .div t₁ t₂ => t₁.eval i₁ i₂ ρ / t₂.eval i₁ i₂ ρ
  | .ext1 op t => i₁ op (t.eval i₁ i₂ ρ)
  | .ext2 op t₁ t₂ => i₂ op (t₁.eval i₁ i₂ ρ) (t₂.eval i₁ i₂ ρ)

@[simp] lemma eval_zero (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ) :
    (zero : MeadowExpr Op1 Op2 α).eval i₁ i₂ ρ = 0 := rfl

@[simp] lemma eval_one (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ) :
    (one : MeadowExpr Op1 Op2 α).eval i₁ i₂ ρ = 1 := rfl

@[simp] lemma eval_bot (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ) :
    (bot : MeadowExpr Op1 Op2 α).eval i₁ i₂ ρ = CommonMeadow.bot := rfl

@[simp] lemma eval_var (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ)
    (x : α) : (var x : MeadowExpr Op1 Op2 α).eval i₁ i₂ ρ = ρ x := rfl

@[simp] lemma eval_neg (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ)
    (t : MeadowExpr Op1 Op2 α) : (neg t).eval i₁ i₂ ρ = -(t.eval i₁ i₂ ρ) := rfl

@[simp] lemma eval_add (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ)
    (t₁ t₂ : MeadowExpr Op1 Op2 α) :
    (add t₁ t₂).eval i₁ i₂ ρ = t₁.eval i₁ i₂ ρ + t₂.eval i₁ i₂ ρ := rfl

@[simp] lemma eval_mul (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ)
    (t₁ t₂ : MeadowExpr Op1 Op2 α) :
    (mul t₁ t₂).eval i₁ i₂ ρ = t₁.eval i₁ i₂ ρ * t₂.eval i₁ i₂ ρ := rfl

@[simp] lemma eval_div (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ)
    (t₁ t₂ : MeadowExpr Op1 Op2 α) :
    (div t₁ t₂).eval i₁ i₂ ρ = t₁.eval i₁ i₂ ρ / t₂.eval i₁ i₂ ρ := rfl

@[simp] lemma eval_ext1 (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ)
    (op : Op1) (t : MeadowExpr Op1 Op2 α) :
    (ext1 op t).eval i₁ i₂ ρ = i₁ op (t.eval i₁ i₂ ρ) := rfl

@[simp] lemma eval_ext2 (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (i₂ : Op2 → CommonMeadow ℝ → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ)
    (op : Op2) (t₁ t₂ : MeadowExpr Op1 Op2 α) :
    (ext2 op t₁ t₂).eval i₁ i₂ ρ = i₂ op (t₁.eval i₁ i₂ ρ) (t₂.eval i₁ i₂ ρ) := rfl

end MeadowExpr

end TermSyntax

section Section7_1

/-- Constructive numerator-denominator flattening transformation on pure common meadow terms. -/
def flattenCommonMeadow {α : Type*} :
    MeadowExpr Empty Empty α → MeadowExpr Empty Empty α × MeadowExpr Empty Empty α
  | .zero => (.zero, .one)
  | .one => (.one, .one)
  | .bot => (.zero, .zero)
  | .var x => (.var x, .one)
  | .neg t =>
    let pq := flattenCommonMeadow t
    (.neg pq.1, pq.2)
  | .add t₁ t₂ =>
    let pq₁ := flattenCommonMeadow t₁
    let pq₂ := flattenCommonMeadow t₂
    (.add (.mul pq₁.1 pq₂.2) (.mul pq₂.1 pq₁.2), .mul pq₁.2 pq₂.2)
  | .mul t₁ t₂ =>
    let pq₁ := flattenCommonMeadow t₁
    let pq₂ := flattenCommonMeadow t₂
    (.mul pq₁.1 pq₂.1, .mul pq₁.2 pq₂.2)
  | .div t₁ t₂ =>
    let pq₁ := flattenCommonMeadow t₁
    let pq₂ := flattenCommonMeadow t₂
    (.mul pq₁.1 (.mul pq₂.2 pq₂.2), .mul (.mul pq₁.2 pq₂.1) pq₂.2)
  | .ext1 op _ => Empty.elim op
  | .ext2 op _ _ => Empty.elim op

@[simp] lemma flattenCommonMeadow_zero {α : Type*} :
    flattenCommonMeadow (.zero : MeadowExpr Empty Empty α) = (.zero, .one) := rfl

@[simp] lemma flattenCommonMeadow_one {α : Type*} :
    flattenCommonMeadow (.one : MeadowExpr Empty Empty α) = (.one, .one) := rfl

@[simp] lemma flattenCommonMeadow_bot {α : Type*} :
    flattenCommonMeadow (.bot : MeadowExpr Empty Empty α) = (.zero, .zero) := rfl

@[simp] lemma flattenCommonMeadow_var {α : Type*} (x : α) :
    flattenCommonMeadow (.var x : MeadowExpr Empty Empty α) = (.var x, .one) := rfl

@[simp] lemma flattenCommonMeadow_neg {α : Type*} (t : MeadowExpr Empty Empty α) :
    flattenCommonMeadow (.neg t) =
      (.neg (flattenCommonMeadow t).1, (flattenCommonMeadow t).2) := rfl

@[simp] lemma flattenCommonMeadow_add {α : Type*} (t₁ t₂ : MeadowExpr Empty Empty α) :
    flattenCommonMeadow (.add t₁ t₂) =
      (.add (.mul (flattenCommonMeadow t₁).1 (flattenCommonMeadow t₂).2)
        (.mul (flattenCommonMeadow t₂).1 (flattenCommonMeadow t₁).2),
       .mul (flattenCommonMeadow t₁).2 (flattenCommonMeadow t₂).2) := rfl

@[simp] lemma flattenCommonMeadow_mul {α : Type*} (t₁ t₂ : MeadowExpr Empty Empty α) :
    flattenCommonMeadow (.mul t₁ t₂) =
      (.mul (flattenCommonMeadow t₁).1 (flattenCommonMeadow t₂).1,
       .mul (flattenCommonMeadow t₁).2 (flattenCommonMeadow t₂).2) := rfl

@[simp] lemma flattenCommonMeadow_div {α : Type*} (t₁ t₂ : MeadowExpr Empty Empty α) :
    flattenCommonMeadow (.div t₁ t₂) =
      (.mul (flattenCommonMeadow t₁).1 (.mul (flattenCommonMeadow t₂).2 (flattenCommonMeadow t₂).2),
       .mul (.mul (flattenCommonMeadow t₁).2 (flattenCommonMeadow t₂).1)
         (flattenCommonMeadow t₂).2) := rfl

private lemma flattenCommonMeadow_spec {α : Type*} (t : MeadowExpr Empty Empty α) :
    (flattenCommonMeadow t).1.isDivFree ∧
      (flattenCommonMeadow t).1.isBotFree ∧
      (flattenCommonMeadow t).2.isDivFree ∧
      (flattenCommonMeadow t).2.isBotFree ∧
      ∀ ρ : α → CommonMeadow ℝ,
        t.eval Empty.elim Empty.elim ρ =
          (flattenCommonMeadow t).1.eval Empty.elim Empty.elim ρ /
            (flattenCommonMeadow t).2.eval Empty.elim Empty.elim ρ := by
  induction t with
  | zero =>
    exact ⟨trivial, trivial, trivial, trivial, fun _ ↦ (div_one_eq (0 : CommonMeadow ℝ)).symm⟩
  | one =>
    exact ⟨trivial, trivial, trivial, trivial, fun _ ↦ (div_one_eq (1 : CommonMeadow ℝ)).symm⟩
  | bot =>
    refine ⟨trivial, trivial, trivial, trivial, fun _ ↦ ?_⟩
    simp [flattenCommonMeadow]
  | var x =>
    exact ⟨trivial, trivial, trivial, trivial, fun ρ ↦ (div_one_eq (ρ x)).symm⟩
  | neg t ih =>
    rcases ih with ⟨h1d, h1b, h2d, h2b, hev⟩
    refine ⟨h1d, h1b, h2d, h2b, fun ρ ↦ ?_⟩
    simp only [flattenCommonMeadow, MeadowExpr.eval_neg, hev ρ]
    exact neg_div_eq _ _
  | add t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨h1d, h1b, h2d, h2b, hev₁⟩
    rcases ih₂ with ⟨h3d, h3b, h4d, h4b, hev₂⟩
    refine ⟨⟨⟨h1d, h4d⟩, ⟨h3d, h2d⟩⟩, ⟨⟨h1b, h4b⟩, ⟨h3b, h2b⟩⟩, ⟨h2d, h4d⟩, ⟨h2b, h4b⟩, fun ρ ↦ ?_⟩
    simp only [flattenCommonMeadow, MeadowExpr.eval_add, MeadowExpr.eval_mul, hev₁ ρ, hev₂ ρ]
    exact div_add_div_eq _ _ _ _
  | mul t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨h1d, h1b, h2d, h2b, hev₁⟩
    rcases ih₂ with ⟨h3d, h3b, h4d, h4b, hev₂⟩
    refine ⟨⟨h1d, h3d⟩, ⟨h1b, h3b⟩, ⟨h2d, h4d⟩, ⟨h2b, h4b⟩, fun ρ ↦ ?_⟩
    simp only [flattenCommonMeadow, MeadowExpr.eval_mul, hev₁ ρ, hev₂ ρ]
    exact CommonMeadow.div_mul_div _ _ _ _
  | div t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨h1d, h1b, h2d, h2b, hev₁⟩
    rcases ih₂ with ⟨h3d, h3b, h4d, h4b, hev₂⟩
    refine ⟨⟨h1d, ⟨h4d, h4d⟩⟩, ⟨h1b, ⟨h4b, h4b⟩⟩, ⟨⟨h2d, h3d⟩, h4d⟩, ⟨⟨h2b, h3b⟩, h4b⟩,
      fun ρ ↦ ?_⟩
    simp only [flattenCommonMeadow, MeadowExpr.eval_div, MeadowExpr.eval_mul, hev₁ ρ, hev₂ ρ]
    exact div_div_div_eq _ _ _ _
  | ext1 op _ => exact Empty.elim op
  | ext2 op _ _ => exact Empty.elim op

/-- Theorem 7.1 (`\label{FF}`, fracterm flattening in $\mathbb{R}_\bot$): every term over the
signature of the common meadow $\mathbb{R}_\bot$ is equal in $\mathbb{R}_\bot$ to a flat
fracterm $p / q$ whose numerator $p$ and denominator $q$ involve neither division nor $\bot$. -/
theorem commonMeadow_fracterm_flattening {α : Type*} (t : MeadowExpr Empty Empty α) :
    ∃ p q : MeadowExpr Empty Empty α,
      p.isDivFree ∧ p.isBotFree ∧ q.isDivFree ∧ q.isBotFree ∧
      ∀ ρ : α → CommonMeadow ℝ,
        t.eval Empty.elim Empty.elim ρ =
          p.eval Empty.elim Empty.elim ρ / q.eval Empty.elim Empty.elim ρ :=
  ⟨(flattenCommonMeadow t).1, (flattenCommonMeadow t).2, flattenCommonMeadow_spec t⟩

end Section7_1

section Section7_2

/-- First conditional flattening identity (Proposition 7.1):
$(x / x') \lhd y \rhd z = (x \lhd y \rhd z) / (x' \lhd y \rhd 1)$. -/
theorem condOp_div_left (x x' y z : CommonMeadow ℝ) :
    ((x / x') ◁ y ▷ z) = (x ◁ y ▷ z) / (x' ◁ y ▷ 1) := by
  rcases y with _ | v
  · simp [CommonMeadow.none_eq_bot]
  · rw [CommonMeadow.some_eq_ofVal]
    by_cases hv : v = 0
    · subst hv
      simp [-CommonMeadow.one_eq_ofVal, div_one_eq]
    · simp [hv]

/-- Second conditional flattening identity (Proposition 7.1):
$x \lhd (y / y') \rhd z = ((x \lhd y \rhd z) \cdot y') / y'$. -/
theorem condOp_div_middle (x y y' z : CommonMeadow ℝ) :
    (x ◁ (y / y') ▷ z) = ((x ◁ y ▷ z) * y') / y' := by
  rcases y with _ | v <;> rcases y' with _ | v'
  · simp [CommonMeadow.none_eq_bot]
  · simp [CommonMeadow.none_eq_bot]
  · simp [CommonMeadow.none_eq_bot]
  · rw [CommonMeadow.some_eq_ofVal v, CommonMeadow.some_eq_ofVal v']
    by_cases hv' : v' = 0
    · subst hv'
      simp
    · rw [CommonMeadow.div_ofVal_of_ne_zero v hv', mul_ofVal_div_ofVal_cancel hv']
      by_cases hv : v = 0
      · subst hv
        simp [zero_div]
      · have hvv' : v / v' ≠ 0 := div_ne_zero hv hv'
        simp [hv, hvv']

/-- Third conditional flattening identity (Proposition 7.1):
$x \lhd y \rhd (z / z') = (x \lhd y \rhd z) / (1 \lhd y \rhd z')$. -/
theorem condOp_div_right (x y z z' : CommonMeadow ℝ) :
    (x ◁ y ▷ (z / z')) = (x ◁ y ▷ z) / (1 ◁ y ▷ z') := by
  rcases y with _ | v
  · simp [CommonMeadow.none_eq_bot]
  · rw [CommonMeadow.some_eq_ofVal]
    by_cases hv : v = 0
    · subst hv
      simp
    · simp [hv, -CommonMeadow.one_eq_ofVal, div_one_eq]

private lemma condOp_div_triple (p₁ q₁ p₂ q₂ p₃ q₃ : CommonMeadow ℝ) :
    ((p₁ / q₁) ◁ (p₂ / q₂) ▷ (p₃ / q₃)) =
      (((p₁ ◁ p₂ ▷ p₃) * q₂) * (q₂ * q₂)) /
        ((((1 ◁ p₂ ▷ q₃) * q₂) * ((q₁ ◁ p₂ ▷ 1) * q₂)) * q₂) := by
  rw [condOp_div_left, condOp_div_middle, condOp_div_middle, condOp_div_right,
    div_mul_right_eq, CommonMeadow.div_div_right ((p₁ ◁ p₂ ▷ p₃) * q₂), div_div_div_eq]

/-- Algebraic term syntax over common meadows extended with the ternary conditional operator
$x \lhd y \rhd z$ and unary extra operators `Op1`. -/
inductive CondMeadowExpr (Op1 α : Type*) where
  /-- Constant `0`. -/
  | zero : CondMeadowExpr Op1 α
  /-- Constant `1`. -/
  | one : CondMeadowExpr Op1 α
  /-- Default peripheral constant $\bot$. -/
  | bot : CondMeadowExpr Op1 α
  /-- Variable `x : α`. -/
  | var (x : α) : CondMeadowExpr Op1 α
  /-- Additive inverse `-t`. -/
  | neg (t : CondMeadowExpr Op1 α) : CondMeadowExpr Op1 α
  /-- Addition `t₁ + t₂`. -/
  | add (t₁ t₂ : CondMeadowExpr Op1 α) : CondMeadowExpr Op1 α
  /-- Multiplication `t₁ * t₂`. -/
  | mul (t₁ t₂ : CondMeadowExpr Op1 α) : CondMeadowExpr Op1 α
  /-- Division `t₁ / t₂`. -/
  | div (t₁ t₂ : CondMeadowExpr Op1 α) : CondMeadowExpr Op1 α
  /-- Ternary conditional `t₁ ◁ t₂ ▷ t₃`. -/
  | cond (t₁ t₂ t₃ : CondMeadowExpr Op1 α) : CondMeadowExpr Op1 α
  /-- Application of an extra unary operator `op : Op1`. -/
  | ext1 (op : Op1) (t : CondMeadowExpr Op1 α) : CondMeadowExpr Op1 α

namespace CondMeadowExpr

variable {Op1 α : Type*}

/-- Predicate asserting that a conditional meadow term contains no division `div`. -/
def isDivFree : CondMeadowExpr Op1 α → Prop
  | .zero | .one | .bot | .var _ => True
  | .neg t | .ext1 _ t => t.isDivFree
  | .add t₁ t₂ | .mul t₁ t₂ => t₁.isDivFree ∧ t₂.isDivFree
  | .cond t₁ t₂ t₃ => t₁.isDivFree ∧ t₂.isDivFree ∧ t₃.isDivFree
  | .div _ _ => False

/-- Predicate asserting that a conditional meadow term contains no `bot`. -/
def isBotFree : CondMeadowExpr Op1 α → Prop
  | .zero | .one | .var _ => True
  | .bot => False
  | .neg t | .ext1 _ t => t.isBotFree
  | .add t₁ t₂ | .mul t₁ t₂ | .div t₁ t₂ => t₁.isBotFree ∧ t₂.isBotFree
  | .cond t₁ t₂ t₃ => t₁.isBotFree ∧ t₂.isBotFree ∧ t₃.isBotFree

/-- Evaluation of a `CondMeadowExpr` in `CommonMeadow ℝ`. -/
noncomputable def eval (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (ρ : α → CommonMeadow ℝ) : CondMeadowExpr Op1 α → CommonMeadow ℝ
  | .zero => 0
  | .one => 1
  | .bot => CommonMeadow.bot
  | .var x => ρ x
  | .neg t => -(t.eval i₁ ρ)
  | .add t₁ t₂ => t₁.eval i₁ ρ + t₂.eval i₁ ρ
  | .mul t₁ t₂ => t₁.eval i₁ ρ * t₂.eval i₁ ρ
  | .div t₁ t₂ => t₁.eval i₁ ρ / t₂.eval i₁ ρ
  | .cond t₁ t₂ t₃ => t₁.eval i₁ ρ ◁ t₂.eval i₁ ρ ▷ t₃.eval i₁ ρ
  | .ext1 op t => i₁ op (t.eval i₁ ρ)

@[simp] lemma eval_zero (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ) :
    (zero : CondMeadowExpr Op1 α).eval i₁ ρ = 0 := rfl

@[simp] lemma eval_one (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ) :
    (one : CondMeadowExpr Op1 α).eval i₁ ρ = 1 := rfl

@[simp] lemma eval_bot (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ) :
    (bot : CondMeadowExpr Op1 α).eval i₁ ρ = CommonMeadow.bot := rfl

@[simp] lemma eval_var (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ)
    (x : α) : (var x : CondMeadowExpr Op1 α).eval i₁ ρ = ρ x := rfl

@[simp] lemma eval_neg (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ)
    (t : CondMeadowExpr Op1 α) : (neg t).eval i₁ ρ = -(t.eval i₁ ρ) := rfl

@[simp] lemma eval_add (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ)
    (t₁ t₂ : CondMeadowExpr Op1 α) :
    (add t₁ t₂).eval i₁ ρ = t₁.eval i₁ ρ + t₂.eval i₁ ρ := rfl

@[simp] lemma eval_mul (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ)
    (t₁ t₂ : CondMeadowExpr Op1 α) :
    (mul t₁ t₂).eval i₁ ρ = t₁.eval i₁ ρ * t₂.eval i₁ ρ := rfl

@[simp] lemma eval_div (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ)
    (t₁ t₂ : CondMeadowExpr Op1 α) :
    (div t₁ t₂).eval i₁ ρ = t₁.eval i₁ ρ / t₂.eval i₁ ρ := rfl

@[simp] lemma eval_cond (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ)
    (t₁ t₂ t₃ : CondMeadowExpr Op1 α) :
    (cond t₁ t₂ t₃).eval i₁ ρ = t₁.eval i₁ ρ ◁ t₂.eval i₁ ρ ▷ t₃.eval i₁ ρ := rfl

@[simp] lemma eval_ext1 (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ) (ρ : α → CommonMeadow ℝ)
    (op : Op1) (t : CondMeadowExpr Op1 α) :
    (ext1 op t).eval i₁ ρ = i₁ op (t.eval i₁ ρ) := rfl

end CondMeadowExpr

private lemma CondMeadowExpr.fracterm_flattening_gen {Op1 α : Type*}
    (i₁ : Op1 → CommonMeadow ℝ → CommonMeadow ℝ)
    (hExt : ∀ (op : Op1) (p q : CondMeadowExpr Op1 α),
      p.isDivFree → p.isBotFree → q.isDivFree → q.isBotFree →
      ∃ p' q' : CondMeadowExpr Op1 α,
        p'.isDivFree ∧ p'.isBotFree ∧ q'.isDivFree ∧ q'.isBotFree ∧
        ∀ ρ : α → CommonMeadow ℝ, i₁ op (p.eval i₁ ρ / q.eval i₁ ρ) = p'.eval i₁ ρ / q'.eval i₁ ρ)
    (t : CondMeadowExpr Op1 α) :
    ∃ p q : CondMeadowExpr Op1 α,
      p.isDivFree ∧ p.isBotFree ∧ q.isDivFree ∧ q.isBotFree ∧
      ∀ ρ : α → CommonMeadow ℝ, t.eval i₁ ρ = p.eval i₁ ρ / q.eval i₁ ρ := by
  induction t with
  | zero => exact ⟨.zero, .one, trivial, trivial, trivial, trivial, fun _ ↦ (div_one_eq 0).symm⟩
  | one => exact ⟨.one, .one, trivial, trivial, trivial, trivial, fun _ ↦ (div_one_eq 1).symm⟩
  | bot =>
    refine ⟨.zero, .zero, trivial, trivial, trivial, trivial, fun _ ↦ ?_⟩
    simp
  | var x =>
    exact ⟨.var x, .one, trivial, trivial, trivial, trivial, fun ρ ↦ (div_one_eq (ρ x)).symm⟩
  | neg t ih =>
    rcases ih with ⟨p, q, hpd, hpb, hqd, hqb, hev⟩
    refine ⟨.neg p, q, hpd, hpb, hqd, hqb, fun ρ ↦ ?_⟩
    simp only [CondMeadowExpr.eval_neg, hev ρ]
    exact neg_div_eq _ _
  | add t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨p₁, q₁, h1d, h1b, h2d, h2b, hev₁⟩
    rcases ih₂ with ⟨p₂, q₂, h3d, h3b, h4d, h4b, hev₂⟩
    refine ⟨.add (.mul p₁ q₂) (.mul p₂ q₁), .mul q₁ q₂,
      ⟨⟨h1d, h4d⟩, ⟨h3d, h2d⟩⟩, ⟨⟨h1b, h4b⟩, ⟨h3b, h2b⟩⟩, ⟨h2d, h4d⟩, ⟨h2b, h4b⟩, fun ρ ↦ ?_⟩
    simp only [CondMeadowExpr.eval_add, CondMeadowExpr.eval_mul, hev₁ ρ, hev₂ ρ]
    exact div_add_div_eq _ _ _ _
  | mul t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨p₁, q₁, h1d, h1b, h2d, h2b, hev₁⟩
    rcases ih₂ with ⟨p₂, q₂, h3d, h3b, h4d, h4b, hev₂⟩
    refine ⟨.mul p₁ p₂, .mul q₁ q₂, ⟨h1d, h3d⟩, ⟨h1b, h3b⟩, ⟨h2d, h4d⟩, ⟨h2b, h4b⟩, fun ρ ↦ ?_⟩
    simp only [CondMeadowExpr.eval_mul, hev₁ ρ, hev₂ ρ]
    exact CommonMeadow.div_mul_div _ _ _ _
  | div t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨p₁, q₁, h1d, h1b, h2d, h2b, hev₁⟩
    rcases ih₂ with ⟨p₂, q₂, h3d, h3b, h4d, h4b, hev₂⟩
    refine ⟨.mul p₁ (.mul q₂ q₂), .mul (.mul q₁ p₂) q₂,
      ⟨h1d, ⟨h4d, h4d⟩⟩, ⟨h1b, ⟨h4b, h4b⟩⟩, ⟨⟨h2d, h3d⟩, h4d⟩, ⟨⟨h2b, h3b⟩, h4b⟩, fun ρ ↦ ?_⟩
    simp only [CondMeadowExpr.eval_div, CondMeadowExpr.eval_mul, hev₁ ρ, hev₂ ρ]
    exact div_div_div_eq _ _ _ _
  | cond t₁ t₂ t₃ ih₁ ih₂ ih₃ =>
    rcases ih₁ with ⟨p₁, q₁, h1d, h1b, h2d, h2b, hev₁⟩
    rcases ih₂ with ⟨p₂, q₂, h3d, h3b, h4d, h4b, hev₂⟩
    rcases ih₃ with ⟨p₃, q₃, h5d, h5b, h6d, h6b, hev₃⟩
    refine ⟨.mul (.mul (.cond p₁ p₂ p₃) q₂) (.mul q₂ q₂),
      .mul (.mul (.mul (.cond .one p₂ q₃) q₂) (.mul (.cond q₁ p₂ .one) q₂)) q₂,
      ⟨⟨⟨h1d, h3d, h5d⟩, h4d⟩, ⟨h4d, h4d⟩⟩, ⟨⟨⟨h1b, h3b, h5b⟩, h4b⟩, ⟨h4b, h4b⟩⟩,
      ⟨⟨⟨⟨trivial, h3d, h6d⟩, h4d⟩, ⟨⟨h2d, h3d, trivial⟩, h4d⟩⟩, h4d⟩,
      ⟨⟨⟨⟨trivial, h3b, h6b⟩, h4b⟩, ⟨⟨h2b, h3b, trivial⟩, h4b⟩⟩, h4b⟩, fun ρ ↦ ?_⟩
    simp only [CondMeadowExpr.eval_cond, CondMeadowExpr.eval_mul, CondMeadowExpr.eval_one,
      hev₁ ρ, hev₂ ρ, hev₃ ρ]
    exact condOp_div_triple _ _ _ _ _ _
  | ext1 op t ih =>
    rcases ih with ⟨p, q, hpd, hpb, hqd, hqb, hev⟩
    rcases hExt op p q hpd hpb hqd hqb with ⟨p', q', hp'd, hp'b, hq'd, hq'b, hev'⟩
    refine ⟨p', q', hp'd, hp'b, hq'd, hq'b, fun ρ ↦ ?_⟩
    simp only [CondMeadowExpr.eval_ext1, hev ρ]
    exact hev' ρ

/-- Proposition 7.1: the algebra $\mathbb{R}_{\bot, x \lhd y \rhd z}$ extending $\mathbb{R}_\bot$
with the conditional operator satisfies fracterm flattening. -/
theorem condOpMeadow_fracterm_flattening {α : Type*} (t : CondMeadowExpr Empty α) :
    ∃ p q : CondMeadowExpr Empty α,
      p.isDivFree ∧ p.isBotFree ∧ q.isDivFree ∧ q.isBotFree ∧
      ∀ ρ : α → CommonMeadow ℝ,
        t.eval Empty.elim ρ = p.eval Empty.elim ρ / q.eval Empty.elim ρ :=
  CondMeadowExpr.fracterm_flattening_gen Empty.elim (fun op ↦ Empty.elim op) t

/-- Lemma 7.1 (`\label{LogCase}`): in $\mathbb{R}_{\bot, \log_2}$,
$\log_2(x / y) = (\log_2(x^2) - \log_2(y^2)) / (2 + 0 \cdot \log_2(x \cdot y))$. -/
theorem meadowLog2_div_eq (x y : CommonMeadow ℝ) :
    CommonMeadow.meadowLog2 (x / y) =
      (CommonMeadow.meadowLog2 (x ^ 2) - CommonMeadow.meadowLog2 (y ^ 2)) /
        (2 + 0 * CommonMeadow.meadowLog2 (x * y)) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rcases x with _ | u <;> rcases y with _ | v
  · simp [CommonMeadow.none_eq_bot]
  · simp [CommonMeadow.none_eq_bot]
  · simp [CommonMeadow.none_eq_bot]
  · rw [CommonMeadow.some_eq_ofVal u, CommonMeadow.some_eq_ofVal v]
    by_cases hu : u = 0
    · subst hu
      have h0v : CommonMeadow.ofVal (0 : ℝ) / CommonMeadow.ofVal v = CommonMeadow.bot ∨
          CommonMeadow.ofVal (0 : ℝ) / CommonMeadow.ofVal v = 0 := by
        by_cases hv : v = 0
        · subst hv; exact Or.inl (by simp)
        · exact Or.inr (by simp [hv])
      rcases h0v with hbot | hzero
      · simp [hbot]
      · simp [hzero]
    · by_cases hv : v = 0
      · subst hv
        simp
      · have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
        have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
        rcases lt_trichotomy u 0 with hult | rfl | hugt <;>
          rcases lt_trichotomy v 0 with hvlt | rfl | hvgt
        · have huv_pos : 0 < u / v := div_pos_of_neg_of_neg hult hvlt
          have hmul_pos : 0 < u * v := mul_pos_of_neg_of_neg hult hvlt
          have hnu : 0 < -u := neg_pos.mpr hult
          have hnv : 0 < -v := neg_pos.mpr hvlt
          rw [CommonMeadow.div_ofVal_of_ne_zero u hv,
            CommonMeadow.meadowLog2_ofVal_of_pos huv_pos,
            CommonMeadow.pow_ofVal, CommonMeadow.pow_ofVal,
            CommonMeadow.meadowLog2_ofVal_of_pos hu2,
            CommonMeadow.meadowLog2_ofVal_of_pos hv2,
            CommonMeadow.sub_ofVal, CommonMeadow.mul_ofVal,
            CommonMeadow.meadowLog2_ofVal_of_pos hmul_pos,
            CommonMeadow.zero_eq_ofVal, CommonMeadow.mul_ofVal, zero_mul,
            CommonMeadow.ofNat_eq_ofVal 2, CommonMeadow.add_ofVal, _root_.add_zero,
            CommonMeadow.div_ofVal_of_ne_zero _ h2, CommonMeadow.ofVal_inj]
          have hsq_u : u ^ 2 = (-u) * (-u) := by ring
          have hsq_v : v ^ 2 = (-v) * (-v) := by ring
          rw [← neg_div_neg_eq u v, Real.logb_div hnu.ne' hnv.ne', hsq_u, hsq_v,
            Real.logb_mul hnu.ne' hnu.ne', Real.logb_mul hnv.ne' hnv.ne']
          ring
        · exact absurd rfl hv
        · have huv_nonpos : u / v ≤ 0 := (div_neg_of_neg_of_pos hult hvgt).le
          have hmul_nonpos : u * v ≤ 0 := (mul_neg_of_neg_of_pos hult hvgt).le
          rw [CommonMeadow.div_ofVal_of_ne_zero u hv,
            CommonMeadow.meadowLog2_ofVal_of_nonpos huv_nonpos,
            CommonMeadow.mul_ofVal, CommonMeadow.meadowLog2_ofVal_of_nonpos hmul_nonpos,
            CommonMeadow.mul_bot_right, CommonMeadow.add_bot_right, CommonMeadow.div_bot_right]
        · exact absurd rfl hu
        · exact absurd rfl hu
        · exact absurd rfl hu
        · have huv_nonpos : u / v ≤ 0 := (div_neg_of_pos_of_neg hugt hvlt).le
          have hmul_nonpos : u * v ≤ 0 := (mul_neg_of_pos_of_neg hugt hvlt).le
          rw [CommonMeadow.div_ofVal_of_ne_zero u hv,
            CommonMeadow.meadowLog2_ofVal_of_nonpos huv_nonpos,
            CommonMeadow.mul_ofVal, CommonMeadow.meadowLog2_ofVal_of_nonpos hmul_nonpos,
            CommonMeadow.mul_bot_right, CommonMeadow.add_bot_right, CommonMeadow.div_bot_right]
        · exact absurd rfl hv
        · have huv_pos : 0 < u / v := div_pos hugt hvgt
          have hmul_pos : 0 < u * v := mul_pos hugt hvgt
          rw [CommonMeadow.div_ofVal_of_ne_zero u hv,
            CommonMeadow.meadowLog2_ofVal_of_pos huv_pos,
            CommonMeadow.pow_ofVal, CommonMeadow.pow_ofVal,
            CommonMeadow.meadowLog2_ofVal_of_pos hu2,
            CommonMeadow.meadowLog2_ofVal_of_pos hv2,
            CommonMeadow.sub_ofVal, CommonMeadow.mul_ofVal,
            CommonMeadow.meadowLog2_ofVal_of_pos hmul_pos,
            CommonMeadow.zero_eq_ofVal, CommonMeadow.mul_ofVal, zero_mul,
            CommonMeadow.ofNat_eq_ofVal 2, CommonMeadow.add_ofVal, _root_.add_zero,
            CommonMeadow.div_ofVal_of_ne_zero _ h2, CommonMeadow.ofVal_inj]
          rw [Real.logb_div hugt.ne' hvgt.ne', sq u, sq v,
            Real.logb_mul hugt.ne' hugt.ne', Real.logb_mul hvgt.ne' hvgt.ne']
          ring

/-- Fracterm flattening for $\mathbb{R}_{\bot, x \lhd y \rhd z, \log_2}$ (Section 7.2,
following Lemma 7.1). -/
theorem condOpLogMeadow_fracterm_flattening {α : Type*} (t : CondMeadowExpr Unit α) :
    ∃ p q : CondMeadowExpr Unit α,
      p.isDivFree ∧ p.isBotFree ∧ q.isDivFree ∧ q.isBotFree ∧
      ∀ ρ : α → CommonMeadow ℝ,
        t.eval (fun _ ↦ CommonMeadow.meadowLog2) ρ =
          p.eval (fun _ ↦ CommonMeadow.meadowLog2) ρ /
            q.eval (fun _ ↦ CommonMeadow.meadowLog2) ρ := by
  refine CondMeadowExpr.fracterm_flattening_gen (fun _ ↦ CommonMeadow.meadowLog2) ?_ t
  intro _ p q hpd hpb hqd hqb
  refine ⟨.add (.ext1 () (.mul p p)) (.neg (.ext1 () (.mul q q))),
    .add (.add .one .one) (.mul .zero (.ext1 () (.mul p q))),
    ⟨⟨hpd, hpd⟩, ⟨hqd, hqd⟩⟩, ⟨⟨hpb, hpb⟩, ⟨hqb, hqb⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨hpd, hqd⟩⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨hpb, hqb⟩⟩⟩, fun ρ ↦ ?_⟩
  simp only [CondMeadowExpr.eval_ext1, CondMeadowExpr.eval_add, CondMeadowExpr.eval_neg,
    CondMeadowExpr.eval_mul, CondMeadowExpr.eval_one, CondMeadowExpr.eval_zero,
    ← CommonMeadow.sub_eq_add_neg, ← pow_two_eq_mul_self, one_add_one_eq_two]
  exact meadowLog2_div_eq _ _

private noncomputable def evalLeftSeq (r : MeadowExpr Empty Unit Unit) (a : CommonMeadow ℝ) :
    CommonMeadow ℝ :=
  r.eval Empty.elim (fun _ ↦ (· ⋉ ·)) (fun _ ↦ a)

private lemma leftSeqMul_ofVal_ofVal (x y : ℝ) :
    CommonMeadow.ofVal x ⋉ CommonMeadow.ofVal y = CommonMeadow.ofVal (x * y) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · simp [hx]

private lemma divFree_leftSeqMul_finite_or_poly (r : MeadowExpr Empty Unit Unit)
    (hr : r.isDivFree) :
    {u : ℝ | evalLeftSeq r (CommonMeadow.ofVal u) ≠ CommonMeadow.bot}.Finite ∨
      ∃ P : Polynomial ℝ, ∀ u : ℝ,
        evalLeftSeq r (CommonMeadow.ofVal u) = CommonMeadow.ofVal (P.eval u) := by
  induction r with
  | zero => exact Or.inr ⟨0, fun _ ↦ by simp [evalLeftSeq]⟩
  | one => exact Or.inr ⟨1, fun _ ↦ by simp [evalLeftSeq]⟩
  | bot => exact Or.inl (by simp [evalLeftSeq])
  | var x =>
    rcases x with ⟨⟩
    exact Or.inr ⟨Polynomial.X, fun _ ↦ by simp [evalLeftSeq]⟩
  | neg r₁ ih =>
    rcases ih hr with hfin | ⟨P, hP⟩
    · refine Or.inl (hfin.subset fun u hu ↦ ?_)
      simp only [Set.mem_ofPred_eq, evalLeftSeq, MeadowExpr.eval_neg] at hu ⊢
      intro hbot
      exact hu (by rw [hbot, CommonMeadow.neg_bot])
    · refine Or.inr ⟨-P, fun u ↦ ?_⟩
      simp only [evalLeftSeq, MeadowExpr.eval_neg, Polynomial.eval_neg]
      rw [← evalLeftSeq, hP u, CommonMeadow.neg_ofVal]
  | add r₁ r₂ ih₁ ih₂ =>
    rcases ih₁ hr.1 with hfin₁ | ⟨P₁, hP₁⟩
    · refine Or.inl (hfin₁.subset fun u hu ↦ ?_)
      simp only [Set.mem_ofPred_eq, evalLeftSeq, MeadowExpr.eval_add] at hu ⊢
      intro hbot
      exact hu (by rw [hbot, CommonMeadow.add_bot_left])
    · rcases ih₂ hr.2 with hfin₂ | ⟨P₂, hP₂⟩
      · refine Or.inl (hfin₂.subset fun u hu ↦ ?_)
        simp only [Set.mem_ofPred_eq, evalLeftSeq, MeadowExpr.eval_add] at hu ⊢
        intro hbot
        exact hu (by rw [hbot, CommonMeadow.add_bot_right])
      · refine Or.inr ⟨P₁ + P₂, fun u ↦ ?_⟩
        simp only [evalLeftSeq, MeadowExpr.eval_add, Polynomial.eval_add]
        rw [← evalLeftSeq, hP₁ u, ← evalLeftSeq, hP₂ u, CommonMeadow.add_ofVal]
  | mul r₁ r₂ ih₁ ih₂ =>
    rcases ih₁ hr.1 with hfin₁ | ⟨P₁, hP₁⟩
    · refine Or.inl (hfin₁.subset fun u hu ↦ ?_)
      simp only [Set.mem_ofPred_eq, evalLeftSeq, MeadowExpr.eval_mul] at hu ⊢
      intro hbot
      exact hu (by rw [hbot, CommonMeadow.mul_bot_left])
    · rcases ih₂ hr.2 with hfin₂ | ⟨P₂, hP₂⟩
      · refine Or.inl (hfin₂.subset fun u hu ↦ ?_)
        simp only [Set.mem_ofPred_eq, evalLeftSeq, MeadowExpr.eval_mul] at hu ⊢
        intro hbot
        exact hu (by rw [hbot, CommonMeadow.mul_bot_right])
      · refine Or.inr ⟨P₁ * P₂, fun u ↦ ?_⟩
        simp only [evalLeftSeq, MeadowExpr.eval_mul, Polynomial.eval_mul]
        rw [← evalLeftSeq, hP₁ u, ← evalLeftSeq, hP₂ u, CommonMeadow.mul_ofVal]
  | div _ _ => exact False.elim hr
  | ext1 op _ => exact Empty.elim op
  | ext2 op r₁ r₂ ih₁ ih₂ =>
    rcases op with ⟨⟩
    rcases ih₁ hr.1 with hfin₁ | ⟨P₁, hP₁⟩
    · refine Or.inl (hfin₁.subset fun u hu ↦ ?_)
      simp only [Set.mem_ofPred_eq, evalLeftSeq, MeadowExpr.eval_ext2] at hu ⊢
      intro hbot
      exact hu (by rw [hbot, CommonMeadow.leftSeqMul_bot_left])
    · rcases ih₂ hr.2 with hfin₂ | ⟨P₂, hP₂⟩
      · by_cases hP1_zero : P₁ = 0
        · refine Or.inr ⟨0, fun u ↦ ?_⟩
          have h0 : evalLeftSeq r₁ (CommonMeadow.ofVal u) = 0 := by
            rw [hP₁ u, hP1_zero, Polynomial.eval_zero, CommonMeadow.zero_eq_ofVal]
          simp only [evalLeftSeq, MeadowExpr.eval_ext2, Polynomial.eval_zero,
            ← CommonMeadow.zero_eq_ofVal]
          rw [← evalLeftSeq, h0, CommonMeadow.leftSeqMul_zero_left]
        · have hroots : {u : ℝ | P₁.eval u = 0}.Finite := by
            refine (P₁.roots.toFinset.finite_toSet).subset fun u hu ↦ ?_
            simp only [Set.mem_ofPred_eq] at hu
            simp [Polynomial.mem_roots hP1_zero, hu]
          refine Or.inl ((hroots.union hfin₂).subset fun u hu ↦ ?_)
          simp only [Set.mem_ofPred_eq, evalLeftSeq, MeadowExpr.eval_ext2] at hu ⊢
          rw [← evalLeftSeq, hP₁ u] at hu
          by_cases hPu : P₁.eval u = 0
          · exact Or.inl hPu
          · refine Or.inr fun hbot ↦ hu ?_
            rw [hbot, CommonMeadow.leftSeqMul_bot_right_of_ne_zero hPu]
      · refine Or.inr ⟨P₁ * P₂, fun u ↦ ?_⟩
        simp only [evalLeftSeq, MeadowExpr.eval_ext2, Polynomial.eval_mul]
        rw [← evalLeftSeq, hP₁ u, ← evalLeftSeq, hP₂ u]
        exact leftSeqMul_ofVal_ofVal _ _

/-- Proposition 7.2: fracterm flattening fails in $\mathbb{R}_{\bot, \leftmult}$; specifically,
$a \leftmult (1 / a)$ cannot be expressed as a quotient $p(a) / q(a)$ of division-free terms in
$\mathbb{R}_{\bot, \leftmult}$. -/
theorem not_fracterm_flattening_leftSeqMul :
    ¬ ∃ p q : MeadowExpr Empty Unit Unit,
      p.isDivFree ∧ q.isDivFree ∧
      ∀ a : CommonMeadow ℝ,
        a ⋉ (1 / a) =
          p.eval Empty.elim (fun _ ↦ (· ⋉ ·)) (fun _ ↦ a) /
            q.eval Empty.elim (fun _ ↦ (· ⋉ ·)) (fun _ ↦ a) := by
  rintro ⟨p, q, hp, hq, heq⟩
  have hnonbot : ∀ u : ℝ,
      evalLeftSeq p (CommonMeadow.ofVal u) / evalLeftSeq q (CommonMeadow.ofVal u) ≠
        CommonMeadow.bot := by
    intro u
    have h1 := heq (CommonMeadow.ofVal u)
    change CommonMeadow.ofVal u ⋉ (1 / CommonMeadow.ofVal u) =
      evalLeftSeq p (CommonMeadow.ofVal u) / evalLeftSeq q (CommonMeadow.ofVal u) at h1
    rw [← h1, ← CommonMeadow.meadowSignSq_eq_leftSeqMul_inv]
    by_cases hu : u = 0
    · subst hu
      simp
    · simp [hu]
  have hp_univ : {u : ℝ | evalLeftSeq p (CommonMeadow.ofVal u) ≠ CommonMeadow.bot} = Set.univ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro hbot
    exact hnonbot u (by rw [hbot, CommonMeadow.div_bot_left])
  have hq_univ : {u : ℝ | evalLeftSeq q (CommonMeadow.ofVal u) ≠ CommonMeadow.bot} = Set.univ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro hbot
    exact hnonbot u (by rw [hbot, CommonMeadow.div_bot_right])
  obtain ⟨P, hP⟩ : ∃ P : Polynomial ℝ, ∀ u : ℝ,
      evalLeftSeq p (CommonMeadow.ofVal u) = CommonMeadow.ofVal (P.eval u) := by
    rcases divFree_leftSeqMul_finite_or_poly p hp with hfin | hpoly
    · rw [hp_univ] at hfin
      exact absurd hfin Set.infinite_univ
    · exact hpoly
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℝ, ∀ u : ℝ,
      evalLeftSeq q (CommonMeadow.ofVal u) = CommonMeadow.ofVal (Q.eval u) := by
    rcases divFree_leftSeqMul_finite_or_poly q hq with hfin | hpoly
    · rw [hq_univ] at hfin
      exact absurd hfin Set.infinite_univ
    · exact hpoly
  have hQ_ne : ∀ u : ℝ, Q.eval u ≠ 0 := by
    intro u hQu
    have hbot := hnonbot u
    rw [hP u, hQ u, hQu, CommonMeadow.div_ofVal_zero] at hbot
    exact hbot rfl
  have hratio : ∀ u : ℝ,
      CommonMeadow.meadowSignSq (CommonMeadow.ofVal u) =
        CommonMeadow.ofVal (P.eval u / Q.eval u) := by
    intro u
    have h1 := heq (CommonMeadow.ofVal u)
    change CommonMeadow.ofVal u ⋉ (1 / CommonMeadow.ofVal u) =
      evalLeftSeq p (CommonMeadow.ofVal u) / evalLeftSeq q (CommonMeadow.ofVal u) at h1
    rw [CommonMeadow.meadowSignSq_eq_leftSeqMul_inv, h1, hP u, hQ u,
      CommonMeadow.div_ofVal_of_ne_zero _ (hQ_ne u)]
  have hP0 : P.eval 0 = 0 := by
    have h0 := hratio 0
    rw [CommonMeadow.meadowSignSq_ofVal_zero, CommonMeadow.zero_eq_ofVal,
      CommonMeadow.ofVal_inj] at h0
    exact (div_eq_zero_iff.mp h0.symm).resolve_right (hQ_ne 0)
  have hPQ_ne : P - Q ≠ 0 := by
    intro hsub
    have hPQ : P = Q := sub_eq_zero.mp hsub
    have hQ0 : Q.eval 0 = 0 := by rw [← hPQ, hP0]
    exact hQ_ne 0 hQ0
  have huniv_sub : (Set.univ : Set ℝ) ⊆ insert 0 (P - Q).roots.toFinset := by
    intro u _
    by_cases hu : u = 0
    · exact Or.inl hu
    · refine Or.inr ?_
      have h1 := hratio u
      rw [CommonMeadow.meadowSignSq_ofVal_of_ne_zero hu, CommonMeadow.one_eq_ofVal,
        CommonMeadow.ofVal_inj] at h1
      have hPuQu : P.eval u = Q.eval u := (div_eq_one_iff_eq (hQ_ne u)).mp h1.symm
      simp [Polynomial.mem_roots hPQ_ne, sub_eq_zero.mpr hPuQu]
  exact Set.infinite_univ (((P - Q).roots.toFinset.finite_toSet.insert 0).subset huniv_sub)

/-- Flattening identity for $\mathsf{s}^2$ over division (Section 7.2, line 899):
$\mathsf{s}^2(x / y) = \mathsf{s}^2(x) / \mathsf{s}^2(y)$. -/
theorem meadowSignSq_div (x y : CommonMeadow ℝ) :
    CommonMeadow.meadowSignSq (x / y) =
      CommonMeadow.meadowSignSq x / CommonMeadow.meadowSignSq y := by
  rcases x with _ | u <;> rcases y with _ | v
  · simp [CommonMeadow.none_eq_bot]
  · simp [CommonMeadow.none_eq_bot]
  · simp [CommonMeadow.none_eq_bot]
  · rw [CommonMeadow.some_eq_ofVal u, CommonMeadow.some_eq_ofVal v]
    by_cases hv : v = 0
    · subst hv
      rw [CommonMeadow.div_ofVal_zero, CommonMeadow.meadowSignSq_bot,
        CommonMeadow.meadowSignSq_ofVal_zero, CommonMeadow.div_zero_right]
    · rw [CommonMeadow.div_ofVal_of_ne_zero u hv, CommonMeadow.meadowSignSq_ofVal_of_ne_zero hv]
      by_cases hu : u = 0
      · subst hu
        simp
      · have huv : u / v ≠ 0 := div_ne_zero hu hv
        simp [hu, huv]

/-- Left division flattening identity for $\leftmult$ (Section 7.2, line 900):
$(x / x') \leftmult y = (x \leftmult y) / x'$. -/
theorem leftSeqMul_div_left (x x' y : CommonMeadow ℝ) :
    (x / x') ⋉ y = (x ⋉ y) / x' := by
  rcases x with _ | u <;> rcases x' with _ | v <;> rcases y with _ | w
  · simp [CommonMeadow.none_eq_bot]
  · simp [CommonMeadow.none_eq_bot]
  · simp [CommonMeadow.none_eq_bot]
  · simp [CommonMeadow.none_eq_bot]
  · simp [CommonMeadow.none_eq_bot]
  · simp [CommonMeadow.none_eq_bot]
  · rw [CommonMeadow.some_eq_ofVal u, CommonMeadow.some_eq_ofVal v, CommonMeadow.none_eq_bot]
    by_cases hv : v = 0
    · subst hv
      rw [CommonMeadow.div_ofVal_zero, CommonMeadow.leftSeqMul_bot_left,
        ← CommonMeadow.zero_eq_ofVal, CommonMeadow.div_zero_right]
    · rw [CommonMeadow.div_ofVal_of_ne_zero u hv]
      by_cases hu : u = 0
      · subst hu
        rw [zero_div, ← CommonMeadow.zero_eq_ofVal, CommonMeadow.leftSeqMul_zero_left,
          CommonMeadow.zero_eq_ofVal, CommonMeadow.div_ofVal_of_ne_zero 0 hv, zero_div]
      · have huv : u / v ≠ 0 := div_ne_zero hu hv
        simp [hu, huv]
  · rw [CommonMeadow.some_eq_ofVal u, CommonMeadow.some_eq_ofVal v, CommonMeadow.some_eq_ofVal w]
    by_cases hv : v = 0
    · subst hv
      rw [CommonMeadow.div_ofVal_zero, CommonMeadow.leftSeqMul_bot_left,
        ← CommonMeadow.zero_eq_ofVal, CommonMeadow.div_zero_right]
    · rw [CommonMeadow.div_ofVal_of_ne_zero u hv]
      by_cases hu : u = 0
      · subst hu
        rw [zero_div, ← CommonMeadow.zero_eq_ofVal, CommonMeadow.leftSeqMul_zero_left,
          CommonMeadow.zero_eq_ofVal, CommonMeadow.div_ofVal_of_ne_zero 0 hv, zero_div]
      · have huv : u / v ≠ 0 := div_ne_zero hu hv
        rw [CommonMeadow.leftSeqMul_ofVal_of_ne_zero huv,
          CommonMeadow.leftSeqMul_ofVal_of_ne_zero hu, CommonMeadow.mul_ofVal,
          CommonMeadow.mul_ofVal, CommonMeadow.div_ofVal_of_ne_zero _ hv,
          CommonMeadow.ofVal_inj, _root_.div_mul_eq_mul_div]

/-- Right division flattening identity for $\leftmult$ in the presence of $\mathsf{s}^2$
(Section 7.2, lines 901–902):
$x \leftmult (y / y') = (x^3 \leftmult (y \cdot (y' + 1 - \mathsf{s}^2(x)))) /
((x \leftmult y')^2 + 1 - \mathsf{s}^2(x))$. -/
theorem leftSeqMul_div_right (x y y' : CommonMeadow ℝ) :
    x ⋉ (y / y') =
      (x ^ 3 ⋉ (y * (y' + 1 - CommonMeadow.meadowSignSq x))) /
        ((x ⋉ y') ^ 2 + 1 - CommonMeadow.meadowSignSq x) := by
  rcases x with _ | u <;> rcases y with _ | v <;> rcases y' with _ | w
  · simp [CommonMeadow.none_eq_bot]
  · simp [CommonMeadow.none_eq_bot]
  · simp [CommonMeadow.none_eq_bot]
  · simp [CommonMeadow.none_eq_bot]
  · rw [CommonMeadow.some_eq_ofVal u, CommonMeadow.none_eq_bot]
    by_cases hu : u = 0
    · subst hu; simp
    · simp [hu]
  · rw [CommonMeadow.some_eq_ofVal u, CommonMeadow.none_eq_bot, CommonMeadow.some_eq_ofVal w]
    by_cases hu : u = 0
    · subst hu; simp
    · simp [hu]
  · rw [CommonMeadow.some_eq_ofVal u, CommonMeadow.some_eq_ofVal v, CommonMeadow.none_eq_bot]
    by_cases hu : u = 0
    · subst hu; simp
    · simp [hu]
  · rw [CommonMeadow.some_eq_ofVal u, CommonMeadow.some_eq_ofVal v, CommonMeadow.some_eq_ofVal w]
    by_cases hu : u = 0
    · subst hu
      simp
    · by_cases hw : w = 0
      · subst hw
        simp [hu]
      · have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
        have huw2 : (u * w) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hu hw)
        rw [CommonMeadow.div_ofVal_of_ne_zero v hw, CommonMeadow.leftSeqMul_ofVal_of_ne_zero hu,
          CommonMeadow.mul_ofVal, CommonMeadow.pow_ofVal,
          CommonMeadow.leftSeqMul_ofVal_of_ne_zero hu3,
          CommonMeadow.leftSeqMul_ofVal_of_ne_zero hu, CommonMeadow.mul_ofVal,
          CommonMeadow.pow_ofVal, CommonMeadow.meadowSignSq_ofVal_of_ne_zero hu,
          CommonMeadow.one_eq_ofVal, CommonMeadow.add_ofVal, CommonMeadow.sub_ofVal,
          CommonMeadow.mul_ofVal, CommonMeadow.add_ofVal, CommonMeadow.sub_ofVal,
          CommonMeadow.mul_ofVal, add_sub_cancel_right ((u * w) ^ 2) 1,
          CommonMeadow.div_ofVal_of_ne_zero _ huw2, CommonMeadow.ofVal_inj]
        field_simp
        ring

end Section7_2

section Section7_3

/-- Proposition 7.3: the algebra $\mathbb{R}_{\bot, \log_2, \mathsf{s}^2}$ satisfies fracterm
flattening. -/
theorem signSqLogMeadow_fracterm_flattening {α : Type*} (t : MeadowExpr Bool Empty α) :
    ∃ p q : MeadowExpr Bool Empty α,
      p.isDivFree ∧ p.isBotFree ∧ q.isDivFree ∧ q.isBotFree ∧
      ∀ ρ : α → CommonMeadow ℝ,
        t.eval (fun b ↦ bif b then CommonMeadow.meadowLog2 else CommonMeadow.meadowSignSq)
          Empty.elim ρ =
          p.eval (fun b ↦ bif b then CommonMeadow.meadowLog2 else CommonMeadow.meadowSignSq)
            Empty.elim ρ /
            q.eval (fun b ↦ bif b then CommonMeadow.meadowLog2 else CommonMeadow.meadowSignSq)
              Empty.elim ρ := by
  let i₁ : Bool → CommonMeadow ℝ → CommonMeadow ℝ :=
    fun b ↦ bif b then CommonMeadow.meadowLog2 else CommonMeadow.meadowSignSq
  induction t with
  | zero => exact ⟨.zero, .one, trivial, trivial, trivial, trivial, fun _ ↦ (div_one_eq 0).symm⟩
  | one => exact ⟨.one, .one, trivial, trivial, trivial, trivial, fun _ ↦ (div_one_eq 1).symm⟩
  | bot =>
    refine ⟨.zero, .zero, trivial, trivial, trivial, trivial, fun _ ↦ ?_⟩
    simp
  | var x =>
    exact ⟨.var x, .one, trivial, trivial, trivial, trivial, fun ρ ↦ (div_one_eq (ρ x)).symm⟩
  | neg t ih =>
    rcases ih with ⟨p, q, hpd, hpb, hqd, hqb, hev⟩
    refine ⟨.neg p, q, hpd, hpb, hqd, hqb, fun ρ ↦ ?_⟩
    simp only [MeadowExpr.eval_neg, hev ρ]
    exact neg_div_eq _ _
  | add t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨p₁, q₁, h1d, h1b, h2d, h2b, hev₁⟩
    rcases ih₂ with ⟨p₂, q₂, h3d, h3b, h4d, h4b, hev₂⟩
    refine ⟨.add (.mul p₁ q₂) (.mul p₂ q₁), .mul q₁ q₂,
      ⟨⟨h1d, h4d⟩, ⟨h3d, h2d⟩⟩, ⟨⟨h1b, h4b⟩, ⟨h3b, h2b⟩⟩, ⟨h2d, h4d⟩, ⟨h2b, h4b⟩, fun ρ ↦ ?_⟩
    simp only [MeadowExpr.eval_add, MeadowExpr.eval_mul, hev₁ ρ, hev₂ ρ]
    exact div_add_div_eq _ _ _ _
  | mul t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨p₁, q₁, h1d, h1b, h2d, h2b, hev₁⟩
    rcases ih₂ with ⟨p₂, q₂, h3d, h3b, h4d, h4b, hev₂⟩
    refine ⟨.mul p₁ p₂, .mul q₁ q₂, ⟨h1d, h3d⟩, ⟨h1b, h3b⟩, ⟨h2d, h4d⟩, ⟨h2b, h4b⟩, fun ρ ↦ ?_⟩
    simp only [MeadowExpr.eval_mul, hev₁ ρ, hev₂ ρ]
    exact CommonMeadow.div_mul_div _ _ _ _
  | div t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨p₁, q₁, h1d, h1b, h2d, h2b, hev₁⟩
    rcases ih₂ with ⟨p₂, q₂, h3d, h3b, h4d, h4b, hev₂⟩
    refine ⟨.mul p₁ (.mul q₂ q₂), .mul (.mul q₁ p₂) q₂,
      ⟨h1d, ⟨h4d, h4d⟩⟩, ⟨h1b, ⟨h4b, h4b⟩⟩, ⟨⟨h2d, h3d⟩, h4d⟩, ⟨⟨h2b, h3b⟩, h4b⟩, fun ρ ↦ ?_⟩
    simp only [MeadowExpr.eval_div, MeadowExpr.eval_mul, hev₁ ρ, hev₂ ρ]
    exact div_div_div_eq _ _ _ _
  | ext1 b t ih =>
    rcases ih with ⟨p, q, hpd, hpb, hqd, hqb, hev⟩
    cases b
    · refine ⟨.ext1 false p, .ext1 false q, hpd, hpb, hqd, hqb, fun ρ ↦ ?_⟩
      simp only [MeadowExpr.eval_ext1, hev ρ, Bool.cond_false]
      exact meadowSignSq_div _ _
    · refine ⟨.add (.ext1 true (.mul p p)) (.neg (.ext1 true (.mul q q))),
        .add (.add .one .one) (.mul .zero (.ext1 true (.mul p q))),
        ⟨⟨hpd, hpd⟩, ⟨hqd, hqd⟩⟩, ⟨⟨hpb, hpb⟩, ⟨hqb, hqb⟩⟩,
        ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨hpd, hqd⟩⟩⟩,
        ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨hpb, hqb⟩⟩⟩, fun ρ ↦ ?_⟩
      simp only [MeadowExpr.eval_ext1, MeadowExpr.eval_add, MeadowExpr.eval_neg,
        MeadowExpr.eval_mul, MeadowExpr.eval_one, MeadowExpr.eval_zero, hev ρ, Bool.cond_true,
        ← CommonMeadow.sub_eq_add_neg, ← pow_two_eq_mul_self, one_add_one_eq_two]
      exact meadowLog2_div_eq _ _
  | ext2 op _ _ => exact Empty.elim op

end Section7_3

end Papers.arxiv_2502_07148

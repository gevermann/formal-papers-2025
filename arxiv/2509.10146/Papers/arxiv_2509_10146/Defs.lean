module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathijs van Noort, Femke Ongenae, Pieter
   Bonte, "On Syntactical Simplification of Temporal Operators in Negation-free MTL",
   arXiv:2509.10146, https://arxiv.org/abs/2509.10146. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Interval.Basic

import Mathlib.Tactic.Linarith

/-!
# Metric Temporal Logic over Rational Time: Syntax, Semantics, and Equivalence

Formalization of Section 2 (`Preliminaries`) of Mathijs van Noort, Femke Ongenae, and Pieter Bonte,
*On Syntactical Simplification of Temporal Operators in Negation-free MTL* (`arXiv:2509.10146`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2509_10146.mkInterval`: closed nonempty rational interval `[a, b]` as a
  `NonemptyInterval ℚ`.
* `Papers.arxiv_2509_10146.IsNonnegInterval`: predicate `0 ≤ I.fst` for non-negative bounded
  intervals (Definition 2, `def:MTLformula`).
* `Papers.arxiv_2509_10146.IsNonSingletonInterval`: predicate `I.fst < I.snd` for non-singleton
  bounded intervals (MITL fragment).
* `Papers.arxiv_2509_10146.Model`: rational-time MTL model `(ℚ, <, V)` (Definition 1,
  `def:MTLmodel`).
* `Papers.arxiv_2509_10146.Formula`: bounded MTL formula syntax over `NonemptyInterval ℚ`
  (Definition 2, `def:MTLformula`), together with syntactic fragment predicates `IsBMTL`, `IsBMITL`,
  `IsNegFree`, `IsBoxFree`, `IsDiamondFree`, and `IsSinceUntilOnly`.
* `Papers.arxiv_2509_10146.Model.Satisfies`: model-theoretic satisfaction `M, t ⊨ A` (Table 1,
  `tab:semantics`).
* `Papers.arxiv_2509_10146.Formula.Equiv`: semantic equivalence `A₁ ≡ A₂` (Definition 3,
  `def:equivalence_metric_atoms`).

## Main results

* Equivalence relation and structural congruence lemmas for `Formula.Equiv`.
* `Papers.arxiv_2509_10146.Formula.boxPlus_zero_equiv_until_singleton`: the introductory
  equivalence `⊞_{[0, i]} A ≡ A U_{[i, i]} ⊤` (`main.tex:244`).
* `Papers.arxiv_2509_10146.Formula.boxPlus_equiv_neg_diamondPlus_neg` and
  `Papers.arxiv_2509_10146.Formula.boxMinus_equiv_neg_diamondMinus_neg`: classical negation
  dualities (`main.tex:270`).
* `Papers.arxiv_2509_10146.Formula.IsNegFree.satisfies_mono`: monotonicity of negation-free
  formulae with respect to pointwise inclusion of valuations (`main.tex:152,175`).
-/

public section

namespace Papers.arxiv_2509_10146

/-! ### Bounded Rational Intervals -/

/-- Construct a closed nonempty bounded rational interval `[a, b]` from `a ≤ b`. -/
@[expose] def mkInterval (a b : ℚ) (h : a ≤ b) : NonemptyInterval ℚ :=
  ⟨(a, b), h⟩

/-- Lower endpoint of `mkInterval a b h`. -/
@[simp] theorem mkInterval_fst (a b : ℚ) (h : a ≤ b) :
    (mkInterval a b h).fst = a := rfl

/-- Upper endpoint of `mkInterval a b h`. -/
@[simp] theorem mkInterval_snd (a b : ℚ) (h : a ≤ b) :
    (mkInterval a b h).snd = b := rfl

/-- Membership characterization for `mkInterval a b h`. -/
theorem mem_mkInterval_iff {a b x : ℚ} (h : a ≤ b) :
    x ∈ mkInterval a b h ↔ a ≤ x ∧ x ≤ b :=
  Iff.rfl

/-- A bounded rational interval `I = [i₁, i₂]` is non-negative when `0 ≤ i₁` (Definition 2,
`main.tex:215`). -/
def IsNonnegInterval (I : NonemptyInterval ℚ) : Prop :=
  0 ≤ I.fst

/-- Characterization of `IsNonnegInterval`. -/
theorem isNonnegInterval_iff (I : NonemptyInterval ℚ) :
    IsNonnegInterval I ↔ 0 ≤ I.fst :=
  Iff.rfl

/-- The upper endpoint of a non-negative interval is non-negative. -/
theorem IsNonnegInterval.snd_nonneg {I : NonemptyInterval ℚ} (hI : IsNonnegInterval I) :
    0 ≤ I.snd :=
  le_trans hI I.fst_le_snd

/-- Every element of a non-negative interval is non-negative. -/
theorem IsNonnegInterval.nonneg_of_mem {I : NonemptyInterval ℚ} (hI : IsNonnegInterval I)
    {x : ℚ} (hx : x ∈ I) : 0 ≤ x :=
  le_trans hI hx.1

/-- `mkInterval a b h` is non-negative iff `0 ≤ a`. -/
@[simp] theorem isNonnegInterval_mkInterval_iff {a b : ℚ} (h : a ≤ b) :
    IsNonnegInterval (mkInterval a b h) ↔ 0 ≤ a :=
  Iff.rfl

/-- `NonemptyInterval.pure a` is non-negative iff `0 ≤ a`. -/
@[simp] theorem isNonnegInterval_pure_iff {a : ℚ} :
    IsNonnegInterval (NonemptyInterval.pure a) ↔ 0 ≤ a :=
  Iff.rfl

/-- A bounded rational interval `I = [i₁, i₂]` is non-singleton when `i₁ < i₂` (MITL restriction,
`main.tex:337`). -/
def IsNonSingletonInterval (I : NonemptyInterval ℚ) : Prop :=
  I.fst < I.snd

/-- Characterization of `IsNonSingletonInterval`. -/
theorem isNonSingletonInterval_iff (I : NonemptyInterval ℚ) :
    IsNonSingletonInterval I ↔ I.fst < I.snd :=
  Iff.rfl

/-- `mkInterval a b h` is non-singleton iff `a < b`. -/
@[simp] theorem isNonSingletonInterval_mkInterval_iff {a b : ℚ} (h : a ≤ b) :
    IsNonSingletonInterval (mkInterval a b h) ↔ a < b :=
  Iff.rfl

/-- No singleton interval `NonemptyInterval.pure a` is non-singleton. -/
@[simp] theorem not_isNonSingletonInterval_pure (a : ℚ) :
    ¬ IsNonSingletonInterval (NonemptyInterval.pure a) :=
  lt_irrefl a

/-! ### Models (Definition 1) -/

/-- An MTL model `M = (ℚ, <, V)` over a type `P` of predicate symbols, represented by its valuation
`val : ℚ → Set P` mapping each rational time point to the set of predicates true at that point
(Definition 1, `def:MTLmodel`, `main.tex:204-207`). -/
@[ext] structure Model (P : Type*) where
  /-- Valuation assigning to each time point `t ∈ ℚ` the subset of predicates holding at `t`. -/
  val : ℚ → Set P

/-- The constant MTL model in which the same set `S` of predicates holds at every time point. -/
def Model.const {P : Type*} (S : Set P) : Model P :=
  ⟨fun _ ↦ S⟩

/-- Valuation of the constant model `Model.const S`. -/
@[simp] theorem Model.const_val {P : Type*} (S : Set P) (t : ℚ) :
    (Model.const S).val t = S := by
  rfl

instance {P : Type*} : Inhabited (Model P) :=
  ⟨Model.const ∅⟩

/-! ### Temporal Formulae (Definition 2) -/

/-- Bounded Metric Temporal Logic (BMTL) formulae over predicate symbols `P` and closed nonempty
bounded rational intervals `NonemptyInterval ℚ` (Definition 2, `def:MTLformula`,
`main.tex:211-216`).

Using `NonemptyInterval ℚ` as the interval carrier allows both the strict non-negative fragment
(`Formula.IsBMTL`, where every interval satisfies `0 ≤ I.fst`) and the verbatim expressions of
Theorems 3 and 4 (`main.tex:420-434, 500-510`), whose outer subscript `[(3 i₁ - i₂) / 2, i₁]`
becomes negative when `i₂ > 3 i₁`. -/
inductive Formula (P : Type*) : Type _
  /-- Atomic predicate `p`. -/
  | atom (p : P) : Formula P
  /-- Truth constant `⊤`. -/
  | top : Formula P
  /-- Logical negation `¬ A`. -/
  | neg (A : Formula P) : Formula P
  /-- Conjunction `A₁ ∧ A₂`. -/
  | and (A₁ A₂ : Formula P) : Formula P
  /-- Future always `⊞_I A`. -/
  | boxPlus (I : NonemptyInterval ℚ) (A : Formula P) : Formula P
  /-- Past always `⊟_I A`. -/
  | boxMinus (I : NonemptyInterval ℚ) (A : Formula P) : Formula P
  /-- Future once `◇⁺_I A`. -/
  | diamondPlus (I : NonemptyInterval ℚ) (A : Formula P) : Formula P
  /-- Past once `◇⁻_I A`. -/
  | diamondMinus (I : NonemptyInterval ℚ) (A : Formula P) : Formula P
  /-- Metric since `A₁ S_I A₂`. -/
  | since (I : NonemptyInterval ℚ) (A₁ A₂ : Formula P) : Formula P
  /-- Metric until `A₁ U_I A₂`. -/
  | until (I : NonemptyInterval ℚ) (A₁ A₂ : Formula P) : Formula P

instance {P : Type*} : Inhabited (Formula P) :=
  ⟨.top⟩

namespace Formula

variable {P : Type*}

/-! ### Syntactic Fragments -/

/-- A formula belongs to Bounded MTL (BMTL) as defined in Definition 2 (`main.tex:215`) iff every
interval subscript `I = [i₁, i₂]` is non-negative (`0 ≤ i₁ ≤ i₂`). -/
def IsBMTL : Formula P → Prop
  | .atom _ => True
  | .top => True
  | .neg A => A.IsBMTL
  | .and A₁ A₂ => A₁.IsBMTL ∧ A₂.IsBMTL
  | .boxPlus I A => IsNonnegInterval I ∧ A.IsBMTL
  | .boxMinus I A => IsNonnegInterval I ∧ A.IsBMTL
  | .diamondPlus I A => IsNonnegInterval I ∧ A.IsBMTL
  | .diamondMinus I A => IsNonnegInterval I ∧ A.IsBMTL
  | .since I A₁ A₂ => IsNonnegInterval I ∧ A₁.IsBMTL ∧ A₂.IsBMTL
  | .until I A₁ A₂ => IsNonnegInterval I ∧ A₁.IsBMTL ∧ A₂.IsBMTL

/-- A formula belongs to Bounded MITL (`main.tex:337, 518`) iff every interval subscript
`I = [i₁, i₂]` is non-negative (`0 ≤ i₁`) and non-singleton (`i₁ < i₂`). -/
def IsBMITL : Formula P → Prop
  | .atom _ => True
  | .top => True
  | .neg A => A.IsBMITL
  | .and A₁ A₂ => A₁.IsBMITL ∧ A₂.IsBMITL
  | .boxPlus I A => IsNonnegInterval I ∧ IsNonSingletonInterval I ∧ A.IsBMITL
  | .boxMinus I A => IsNonnegInterval I ∧ IsNonSingletonInterval I ∧ A.IsBMITL
  | .diamondPlus I A => IsNonnegInterval I ∧ IsNonSingletonInterval I ∧ A.IsBMITL
  | .diamondMinus I A => IsNonnegInterval I ∧ IsNonSingletonInterval I ∧ A.IsBMITL
  | .since I A₁ A₂ => IsNonnegInterval I ∧ IsNonSingletonInterval I ∧ A₁.IsBMITL ∧ A₂.IsBMITL
  | .until I A₁ A₂ => IsNonnegInterval I ∧ IsNonSingletonInterval I ∧ A₁.IsBMITL ∧ A₂.IsBMITL

/-- A formula is negation-free iff it contains no `Formula.neg` constructor. -/
def IsNegFree : Formula P → Prop
  | .atom _ => True
  | .top => True
  | .neg _ => False
  | .and A₁ A₂ => A₁.IsNegFree ∧ A₂.IsNegFree
  | .boxPlus _ A => A.IsNegFree
  | .boxMinus _ A => A.IsNegFree
  | .diamondPlus _ A => A.IsNegFree
  | .diamondMinus _ A => A.IsNegFree
  | .since _ A₁ A₂ => A₁.IsNegFree ∧ A₂.IsNegFree
  | .until _ A₁ A₂ => A₁.IsNegFree ∧ A₂.IsNegFree

/-- A formula is box-free iff it contains neither `boxPlus` (`⊞`) nor `boxMinus` (`⊟`). -/
def IsBoxFree : Formula P → Prop
  | .atom _ => True
  | .top => True
  | .neg A => A.IsBoxFree
  | .and A₁ A₂ => A₁.IsBoxFree ∧ A₂.IsBoxFree
  | .boxPlus _ _ => False
  | .boxMinus _ _ => False
  | .diamondPlus _ A => A.IsBoxFree
  | .diamondMinus _ A => A.IsBoxFree
  | .since _ A₁ A₂ => A₁.IsBoxFree ∧ A₂.IsBoxFree
  | .until _ A₁ A₂ => A₁.IsBoxFree ∧ A₂.IsBoxFree

/-- A formula is diamond-free iff it contains neither `diamondPlus` (`◇⁺`) nor `diamondMinus`
(`◇⁻`). -/
def IsDiamondFree : Formula P → Prop
  | .atom _ => True
  | .top => True
  | .neg A => A.IsDiamondFree
  | .and A₁ A₂ => A₁.IsDiamondFree ∧ A₂.IsDiamondFree
  | .boxPlus _ A => A.IsDiamondFree
  | .boxMinus _ A => A.IsDiamondFree
  | .diamondPlus _ _ => False
  | .diamondMinus _ _ => False
  | .since _ A₁ A₂ => A₁.IsDiamondFree ∧ A₂.IsDiamondFree
  | .until _ A₁ A₂ => A₁.IsDiamondFree ∧ A₂.IsDiamondFree

/-- A formula lies in the negation-free `{S, U}`-only fragment
`A ::= p | ⊤ | A ∧ A | A S_I A | A U_I A` (`main.tex:326, 518`). -/
def IsSinceUntilOnly : Formula P → Prop
  | .atom _ => True
  | .top => True
  | .neg _ => False
  | .and A₁ A₂ => A₁.IsSinceUntilOnly ∧ A₂.IsSinceUntilOnly
  | .boxPlus _ _ => False
  | .boxMinus _ _ => False
  | .diamondPlus _ _ => False
  | .diamondMinus _ _ => False
  | .since _ A₁ A₂ => A₁.IsSinceUntilOnly ∧ A₂.IsSinceUntilOnly
  | .until _ A₁ A₂ => A₁.IsSinceUntilOnly ∧ A₂.IsSinceUntilOnly

@[simp] theorem isBMTL_atom (p : P) : (atom p).IsBMTL := trivial
@[simp] theorem isBMTL_top : (top : Formula P).IsBMTL := trivial
@[simp] theorem isBMTL_neg_iff (A : Formula P) : (neg A).IsBMTL ↔ A.IsBMTL := Iff.rfl

theorem isBMTL_and_iff (A₁ A₂ : Formula P) : (and A₁ A₂).IsBMTL ↔ A₁.IsBMTL ∧ A₂.IsBMTL := Iff.rfl
theorem isBMTL_boxPlus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxPlus I A).IsBMTL ↔ IsNonnegInterval I ∧ A.IsBMTL := Iff.rfl
theorem isBMTL_boxMinus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxMinus I A).IsBMTL ↔ IsNonnegInterval I ∧ A.IsBMTL := Iff.rfl
theorem isBMTL_diamondPlus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (diamondPlus I A).IsBMTL ↔ IsNonnegInterval I ∧ A.IsBMTL := Iff.rfl
theorem isBMTL_diamondMinus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (diamondMinus I A).IsBMTL ↔ IsNonnegInterval I ∧ A.IsBMTL := Iff.rfl
theorem isBMTL_since_iff (I : NonemptyInterval ℚ) (A₁ A₂ : Formula P) :
    (since I A₁ A₂).IsBMTL ↔ IsNonnegInterval I ∧ A₁.IsBMTL ∧ A₂.IsBMTL := Iff.rfl
theorem isBMTL_until_iff (I : NonemptyInterval ℚ) (A₁ A₂ : Formula P) :
    (Formula.until I A₁ A₂).IsBMTL ↔ IsNonnegInterval I ∧ A₁.IsBMTL ∧ A₂.IsBMTL := Iff.rfl

@[simp] theorem isBMITL_atom (p : P) : (atom p).IsBMITL := trivial
@[simp] theorem isBMITL_top : (top : Formula P).IsBMITL := trivial
@[simp] theorem isBMITL_neg_iff (A : Formula P) : (neg A).IsBMITL ↔ A.IsBMITL := Iff.rfl

theorem isBMITL_and_iff (A₁ A₂ : Formula P) :
    (and A₁ A₂).IsBMITL ↔ A₁.IsBMITL ∧ A₂.IsBMITL := Iff.rfl
theorem isBMITL_boxPlus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxPlus I A).IsBMITL ↔ IsNonnegInterval I ∧ IsNonSingletonInterval I ∧ A.IsBMITL := Iff.rfl
theorem isBMITL_boxMinus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxMinus I A).IsBMITL ↔ IsNonnegInterval I ∧ IsNonSingletonInterval I ∧ A.IsBMITL := Iff.rfl
theorem isBMITL_diamondPlus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (diamondPlus I A).IsBMITL ↔
      IsNonnegInterval I ∧ IsNonSingletonInterval I ∧ A.IsBMITL := Iff.rfl
theorem isBMITL_diamondMinus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (diamondMinus I A).IsBMITL ↔
      IsNonnegInterval I ∧ IsNonSingletonInterval I ∧ A.IsBMITL := Iff.rfl
theorem isBMITL_since_iff (I : NonemptyInterval ℚ) (A₁ A₂ : Formula P) :
    (since I A₁ A₂).IsBMITL ↔
      IsNonnegInterval I ∧ IsNonSingletonInterval I ∧ A₁.IsBMITL ∧ A₂.IsBMITL := Iff.rfl
theorem isBMITL_until_iff (I : NonemptyInterval ℚ) (A₁ A₂ : Formula P) :
    (Formula.until I A₁ A₂).IsBMITL ↔
      IsNonnegInterval I ∧ IsNonSingletonInterval I ∧ A₁.IsBMITL ∧ A₂.IsBMITL := Iff.rfl

/-- Every Bounded MITL formula is a Bounded MTL formula. -/
theorem IsBMITL.isBMTL {A : Formula P} (h : A.IsBMITL) : A.IsBMTL := by
  induction A with
  | atom _ | top => trivial
  | neg A ih => exact ih h
  | and A₁ A₂ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | boxPlus I A ih => exact ⟨h.1, ih h.2.2⟩
  | boxMinus I A ih => exact ⟨h.1, ih h.2.2⟩
  | diamondPlus I A ih => exact ⟨h.1, ih h.2.2⟩
  | diamondMinus I A ih => exact ⟨h.1, ih h.2.2⟩
  | since I A₁ A₂ ih₁ ih₂ => exact ⟨h.1, ih₁ h.2.2.1, ih₂ h.2.2.2⟩
  | «until» I A₁ A₂ ih₁ ih₂ => exact ⟨h.1, ih₁ h.2.2.1, ih₂ h.2.2.2⟩

/-- A formula is in the negation-free `{S, U}`-only fragment iff it is negation-free, box-free, and
diamond-free. -/
theorem isSinceUntilOnly_iff (A : Formula P) :
    A.IsSinceUntilOnly ↔ A.IsNegFree ∧ A.IsBoxFree ∧ A.IsDiamondFree := by
  induction A with
  | atom _ | top => simp [IsSinceUntilOnly, IsNegFree, IsBoxFree, IsDiamondFree]
  | neg _ => simp [IsSinceUntilOnly, IsNegFree]
  | and A₁ A₂ ih₁ ih₂ =>
    simp only [IsSinceUntilOnly, IsNegFree, IsBoxFree, IsDiamondFree, ih₁, ih₂]
    tauto
  | boxPlus _ _ | boxMinus _ _ => simp [IsSinceUntilOnly, IsBoxFree]
  | diamondPlus _ _ | diamondMinus _ _ => simp [IsSinceUntilOnly, IsDiamondFree]
  | since _ A₁ A₂ ih₁ ih₂ =>
    simp only [IsSinceUntilOnly, IsNegFree, IsBoxFree, IsDiamondFree, ih₁, ih₂]
    tauto
  | «until» _ A₁ A₂ ih₁ ih₂ =>
    simp only [IsSinceUntilOnly, IsNegFree, IsBoxFree, IsDiamondFree, ih₁, ih₂]
    tauto

/-- Any `{S, U}`-only formula is negation-free. -/
theorem IsSinceUntilOnly.isNegFree {A : Formula P} (h : A.IsSinceUntilOnly) : A.IsNegFree :=
  ((isSinceUntilOnly_iff A).mp h).1

/-- Any `{S, U}`-only formula is box-free. -/
theorem IsSinceUntilOnly.isBoxFree {A : Formula P} (h : A.IsSinceUntilOnly) : A.IsBoxFree :=
  ((isSinceUntilOnly_iff A).mp h).2.1

/-- Any `{S, U}`-only formula is diamond-free. -/
theorem IsSinceUntilOnly.isDiamondFree {A : Formula P} (h : A.IsSinceUntilOnly) :
    A.IsDiamondFree :=
  ((isSinceUntilOnly_iff A).mp h).2.2

/-- Atomic predicates are negation-free. -/
@[simp] theorem isNegFree_atom (p : P) : (atom p).IsNegFree := trivial
/-- `⊤` is negation-free. -/
@[simp] theorem isNegFree_top : (top : Formula P).IsNegFree := trivial
/-- No negated formula is negation-free. -/
@[simp] theorem not_isNegFree_neg (A : Formula P) : ¬ (neg A).IsNegFree := id
/-- Characterization of `IsNegFree` on conjunctions. -/
theorem isNegFree_and_iff (A₁ A₂ : Formula P) :
    (and A₁ A₂).IsNegFree ↔ A₁.IsNegFree ∧ A₂.IsNegFree := Iff.rfl
/-- Characterization of `IsNegFree` on `boxPlus`. -/
@[simp] theorem isNegFree_boxPlus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxPlus I A).IsNegFree ↔ A.IsNegFree := Iff.rfl
/-- Characterization of `IsNegFree` on `boxMinus`. -/
@[simp] theorem isNegFree_boxMinus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxMinus I A).IsNegFree ↔ A.IsNegFree := Iff.rfl
/-- Characterization of `IsNegFree` on `diamondPlus`. -/
@[simp] theorem isNegFree_diamondPlus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (diamondPlus I A).IsNegFree ↔ A.IsNegFree := Iff.rfl
/-- Characterization of `IsNegFree` on `diamondMinus`. -/
@[simp] theorem isNegFree_diamondMinus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (diamondMinus I A).IsNegFree ↔ A.IsNegFree := Iff.rfl
/-- Characterization of `IsNegFree` on `since`. -/
theorem isNegFree_since_iff (I : NonemptyInterval ℚ) (A₁ A₂ : Formula P) :
    (since I A₁ A₂).IsNegFree ↔ A₁.IsNegFree ∧ A₂.IsNegFree := Iff.rfl
/-- Characterization of `IsNegFree` on `until`. -/
theorem isNegFree_until_iff (I : NonemptyInterval ℚ) (A₁ A₂ : Formula P) :
    (Formula.until I A₁ A₂).IsNegFree ↔ A₁.IsNegFree ∧ A₂.IsNegFree := Iff.rfl

/-- Atomic predicates are box-free. -/
@[simp] theorem isBoxFree_atom (p : P) : (atom p).IsBoxFree := trivial
/-- `⊤` is box-free. -/
@[simp] theorem isBoxFree_top : (top : Formula P).IsBoxFree := trivial
/-- Characterization of `IsBoxFree` on `neg`. -/
@[simp] theorem isBoxFree_neg_iff (A : Formula P) : (neg A).IsBoxFree ↔ A.IsBoxFree := Iff.rfl
/-- Characterization of `IsBoxFree` on conjunctions. -/
theorem isBoxFree_and_iff (A₁ A₂ : Formula P) :
    (and A₁ A₂).IsBoxFree ↔ A₁.IsBoxFree ∧ A₂.IsBoxFree := Iff.rfl
/-- No `boxPlus` formula is box-free. -/
@[simp] theorem not_isBoxFree_boxPlus (I : NonemptyInterval ℚ) (A : Formula P) :
    ¬ (boxPlus I A).IsBoxFree := id
/-- No `boxMinus` formula is box-free. -/
@[simp] theorem not_isBoxFree_boxMinus (I : NonemptyInterval ℚ) (A : Formula P) :
    ¬ (boxMinus I A).IsBoxFree := id
/-- Characterization of `IsBoxFree` on `diamondPlus`. -/
@[simp] theorem isBoxFree_diamondPlus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (diamondPlus I A).IsBoxFree ↔ A.IsBoxFree := Iff.rfl
/-- Characterization of `IsBoxFree` on `diamondMinus`. -/
@[simp] theorem isBoxFree_diamondMinus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (diamondMinus I A).IsBoxFree ↔ A.IsBoxFree := Iff.rfl
/-- Characterization of `IsBoxFree` on `since`. -/
theorem isBoxFree_since_iff (I : NonemptyInterval ℚ) (A₁ A₂ : Formula P) :
    (since I A₁ A₂).IsBoxFree ↔ A₁.IsBoxFree ∧ A₂.IsBoxFree := Iff.rfl
/-- Characterization of `IsBoxFree` on `until`. -/
theorem isBoxFree_until_iff (I : NonemptyInterval ℚ) (A₁ A₂ : Formula P) :
    (Formula.until I A₁ A₂).IsBoxFree ↔ A₁.IsBoxFree ∧ A₂.IsBoxFree := Iff.rfl

/-- Atomic predicates are diamond-free. -/
@[simp] theorem isDiamondFree_atom (p : P) : (atom p).IsDiamondFree := trivial
/-- `⊤` is diamond-free. -/
@[simp] theorem isDiamondFree_top : (top : Formula P).IsDiamondFree := trivial
/-- Characterization of `IsDiamondFree` on `neg`. -/
@[simp] theorem isDiamondFree_neg_iff (A : Formula P) :
    (neg A).IsDiamondFree ↔ A.IsDiamondFree := Iff.rfl
/-- Characterization of `IsDiamondFree` on conjunctions. -/
theorem isDiamondFree_and_iff (A₁ A₂ : Formula P) :
    (and A₁ A₂).IsDiamondFree ↔ A₁.IsDiamondFree ∧ A₂.IsDiamondFree := Iff.rfl
/-- Characterization of `IsDiamondFree` on `boxPlus`. -/
@[simp] theorem isDiamondFree_boxPlus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxPlus I A).IsDiamondFree ↔ A.IsDiamondFree := Iff.rfl
/-- Characterization of `IsDiamondFree` on `boxMinus`. -/
@[simp] theorem isDiamondFree_boxMinus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxMinus I A).IsDiamondFree ↔ A.IsDiamondFree := Iff.rfl
/-- No `diamondPlus` formula is diamond-free. -/
@[simp] theorem not_isDiamondFree_diamondPlus (I : NonemptyInterval ℚ) (A : Formula P) :
    ¬ (diamondPlus I A).IsDiamondFree := id
/-- No `diamondMinus` formula is diamond-free. -/
@[simp] theorem not_isDiamondFree_diamondMinus (I : NonemptyInterval ℚ) (A : Formula P) :
    ¬ (diamondMinus I A).IsDiamondFree := id
/-- Characterization of `IsDiamondFree` on `since`. -/
theorem isDiamondFree_since_iff (I : NonemptyInterval ℚ) (A₁ A₂ : Formula P) :
    (since I A₁ A₂).IsDiamondFree ↔ A₁.IsDiamondFree ∧ A₂.IsDiamondFree := Iff.rfl
/-- Characterization of `IsDiamondFree` on `until`. -/
theorem isDiamondFree_until_iff (I : NonemptyInterval ℚ) (A₁ A₂ : Formula P) :
    (Formula.until I A₁ A₂).IsDiamondFree ↔ A₁.IsDiamondFree ∧ A₂.IsDiamondFree := Iff.rfl

end Formula

/-! ### Semantics (Table 1) -/

/-- Model-theoretic satisfaction `M, t ⊨ A` for a model `M`, rational time point `t`, and temporal
formula `A` (Table 1, `tab:semantics`, `main.tex:222-242`). -/
def Model.Satisfies {P : Type*} (M : Model P) : ℚ → Formula P → Prop
  | t, .atom p => p ∈ M.val t
  | _, .top => True
  | t, .neg A => ¬ M.Satisfies t A
  | t, .and A₁ A₂ => M.Satisfies t A₁ ∧ M.Satisfies t A₂
  | t, .boxPlus I A => ∀ t' : ℚ, t' - t ∈ I → M.Satisfies t' A
  | t, .boxMinus I A => ∀ t' : ℚ, t - t' ∈ I → M.Satisfies t' A
  | t, .diamondPlus I A => ∃ t' : ℚ, t' - t ∈ I ∧ M.Satisfies t' A
  | t, .diamondMinus I A => ∃ t' : ℚ, t - t' ∈ I ∧ M.Satisfies t' A
  | t, .since I A₁ A₂ =>
      ∃ t' : ℚ, t - t' ∈ I ∧ M.Satisfies t' A₂ ∧ ∀ t'' ∈ Set.Icc t' t, M.Satisfies t'' A₁
  | t, .until I A₁ A₂ =>
      ∃ t' : ℚ, t' - t ∈ I ∧ M.Satisfies t' A₂ ∧ ∀ t'' ∈ Set.Icc t t', M.Satisfies t'' A₁

namespace Model

variable {P : Type*} (M : Model P) (t : ℚ)

/-- Satisfaction of an atomic predicate `p`. -/
@[simp] theorem satisfies_atom_iff (p : P) :
    M.Satisfies t (.atom p) ↔ p ∈ M.val t :=
  Iff.rfl

/-- Satisfaction of `⊤`. -/
@[simp] theorem satisfies_top : M.Satisfies t .top :=
  trivial

/-- Satisfaction of negation `¬ A`. -/
@[simp] theorem satisfies_neg_iff (A : Formula P) :
    M.Satisfies t (.neg A) ↔ ¬ M.Satisfies t A :=
  Iff.rfl

/-- Satisfaction of conjunction `A₁ ∧ A₂`. -/
theorem satisfies_and_iff (A₁ A₂ : Formula P) :
    M.Satisfies t (.and A₁ A₂) ↔ M.Satisfies t A₁ ∧ M.Satisfies t A₂ :=
  Iff.rfl

/-- Satisfaction of future always `⊞_I A`. -/
theorem satisfies_boxPlus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    M.Satisfies t (.boxPlus I A) ↔ ∀ t' : ℚ, t' - t ∈ I → M.Satisfies t' A :=
  Iff.rfl

/-- Satisfaction of past always `⊟_I A`. -/
theorem satisfies_boxMinus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    M.Satisfies t (.boxMinus I A) ↔ ∀ t' : ℚ, t - t' ∈ I → M.Satisfies t' A :=
  Iff.rfl

/-- Satisfaction of future once `◇⁺_I A`. -/
theorem satisfies_diamondPlus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    M.Satisfies t (.diamondPlus I A) ↔ ∃ t' : ℚ, t' - t ∈ I ∧ M.Satisfies t' A :=
  Iff.rfl

/-- Satisfaction of past once `◇⁻_I A`. -/
theorem satisfies_diamondMinus_iff (I : NonemptyInterval ℚ) (A : Formula P) :
    M.Satisfies t (.diamondMinus I A) ↔ ∃ t' : ℚ, t - t' ∈ I ∧ M.Satisfies t' A :=
  Iff.rfl

/-- Satisfaction of metric since `A₁ S_I A₂`. -/
theorem satisfies_since_iff (I : NonemptyInterval ℚ) (A₁ A₂ : Formula P) :
    M.Satisfies t (.since I A₁ A₂) ↔
      ∃ t' : ℚ, t - t' ∈ I ∧ M.Satisfies t' A₂ ∧ ∀ t'' ∈ Set.Icc t' t, M.Satisfies t'' A₁ :=
  Iff.rfl

/-- Satisfaction of metric until `A₁ U_I A₂`. -/
theorem satisfies_until_iff (I : NonemptyInterval ℚ) (A₁ A₂ : Formula P) :
    M.Satisfies t (.until I A₁ A₂) ↔
      ∃ t' : ℚ, t' - t ∈ I ∧ M.Satisfies t' A₂ ∧ ∀ t'' ∈ Set.Icc t t', M.Satisfies t'' A₁ :=
  Iff.rfl

end Model

/-! ### Semantic Equivalence (Definition 3) and Congruences -/

namespace Formula

variable {P : Type*}

/-- Two temporal formulae `A₁` and `A₂` are semantically equivalent (`A₁ ≡ A₂`) iff they hold at
the exact same time points in every model (Definition 3, `def:equivalence_metric_atoms`,
`main.tex:247-249`). -/
def Equiv (A₁ A₂ : Formula P) : Prop :=
  ∀ (M : Model P) (t : ℚ), M.Satisfies t A₁ ↔ M.Satisfies t A₂

/-- Characterization of semantic equivalence. -/
theorem equiv_iff (A₁ A₂ : Formula P) :
    A₁.Equiv A₂ ↔ ∀ (M : Model P) (t : ℚ), M.Satisfies t A₁ ↔ M.Satisfies t A₂ :=
  Iff.rfl

/-- Semantic equivalence is reflexive. -/
theorem Equiv.refl (A : Formula P) : A.Equiv A :=
  fun _ _ ↦ Iff.rfl

/-- Semantic equivalence is symmetric. -/
theorem Equiv.symm {A₁ A₂ : Formula P} (h : A₁.Equiv A₂) : A₂.Equiv A₁ :=
  fun M t ↦ (h M t).symm

/-- Semantic equivalence is transitive. -/
theorem Equiv.trans {A₁ A₂ A₃ : Formula P} (h₁ : A₁.Equiv A₂) (h₂ : A₂.Equiv A₃) : A₁.Equiv A₃ :=
  fun M t ↦ (h₁ M t).trans (h₂ M t)

/-- Semantic equivalence is an equivalence relation on `Formula P`. -/
theorem equiv_equivalence : Equivalence (@Equiv P) :=
  ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- Congruence of `Formula.Equiv` under `neg`. -/
theorem Equiv.neg {A₁ A₂ : Formula P} (h : A₁.Equiv A₂) : (neg A₁).Equiv (neg A₂) :=
  fun M t ↦ not_congr (h M t)

/-- Congruence of `Formula.Equiv` under `and`. -/
theorem Equiv.and {A₁ A₂ B₁ B₂ : Formula P} (hA : A₁.Equiv A₂) (hB : B₁.Equiv B₂) :
    (and A₁ B₁).Equiv (and A₂ B₂) :=
  fun M t ↦ and_congr (hA M t) (hB M t)

/-- Congruence of `Formula.Equiv` under `boxPlus`. -/
theorem Equiv.boxPlus (I : NonemptyInterval ℚ) {A₁ A₂ : Formula P} (h : A₁.Equiv A₂) :
    (boxPlus I A₁).Equiv (boxPlus I A₂) :=
  fun M _ ↦ forall₂_congr fun t' _ ↦ h M t'

/-- Congruence of `Formula.Equiv` under `boxMinus`. -/
theorem Equiv.boxMinus (I : NonemptyInterval ℚ) {A₁ A₂ : Formula P} (h : A₁.Equiv A₂) :
    (boxMinus I A₁).Equiv (boxMinus I A₂) :=
  fun M _ ↦ forall₂_congr fun t' _ ↦ h M t'

/-- Congruence of `Formula.Equiv` under `diamondPlus`. -/
theorem Equiv.diamondPlus (I : NonemptyInterval ℚ) {A₁ A₂ : Formula P} (h : A₁.Equiv A₂) :
    (diamondPlus I A₁).Equiv (diamondPlus I A₂) :=
  fun M _ ↦ exists_congr fun t' ↦ and_congr_right fun _ ↦ h M t'

/-- Congruence of `Formula.Equiv` under `diamondMinus`. -/
theorem Equiv.diamondMinus (I : NonemptyInterval ℚ) {A₁ A₂ : Formula P} (h : A₁.Equiv A₂) :
    (diamondMinus I A₁).Equiv (diamondMinus I A₂) :=
  fun M _ ↦ exists_congr fun t' ↦ and_congr_right fun _ ↦ h M t'

/-- Congruence of `Formula.Equiv` under `since`. -/
theorem Equiv.since (I : NonemptyInterval ℚ) {A₁ A₂ B₁ B₂ : Formula P}
    (hA : A₁.Equiv A₂) (hB : B₁.Equiv B₂) :
    (since I A₁ B₁).Equiv (since I A₂ B₂) :=
  fun M _ ↦ exists_congr fun t' ↦
    and_congr_right fun _ ↦
      and_congr (hB M t') (forall₂_congr fun t'' _ ↦ hA M t'')

/-- Congruence of `Formula.Equiv` under `until`. -/
theorem Equiv.until (I : NonemptyInterval ℚ) {A₁ A₂ B₁ B₂ : Formula P}
    (hA : A₁.Equiv A₂) (hB : B₁.Equiv B₂) :
    (Formula.until I A₁ B₁).Equiv (Formula.until I A₂ B₂) :=
  fun M _ ↦ exists_congr fun t' ↦
    and_congr_right fun _ ↦
      and_congr (hB M t') (forall₂_congr fun t'' _ ↦ hA M t'')

/-! ### Introductory Examples, Negation Dualities, and Monotonicity -/

/-- Introductory equivalence from Section 2 (`main.tex:244`):
`⊞_{[0, i]} A ≡ A U_{[i, i]} ⊤` for every `0 ≤ i`. -/
theorem boxPlus_zero_equiv_until_singleton (i : ℚ) (hi : 0 ≤ i) (A : Formula P) :
    (boxPlus (mkInterval 0 i hi) A).Equiv (Formula.until (NonemptyInterval.pure i) A top) := by
  intro M t
  rw [Model.satisfies_boxPlus_iff, Model.satisfies_until_iff]
  constructor
  · intro h
    refine ⟨t + i, ?_, trivial, ?_⟩
    · simp only [NonemptyInterval.mem_def, NonemptyInterval.pure]
      constructor <;> linarith
    · intro t'' ht''
      apply h t''
      rw [mem_mkInterval_iff]
      constructor <;> linarith [ht''.1, ht''.2]
  · rintro ⟨t', ht', -, hall⟩ t'' ht''
    simp only [NonemptyInterval.mem_def, NonemptyInterval.pure] at ht'
    rw [mem_mkInterval_iff] at ht''
    apply hall t''
    constructor <;> linarith [ht'.1, ht'.2, ht''.1, ht''.2]

/-- Classical duality `⊞_I A ≡ ¬ ◇⁺_I (¬ A)` (`main.tex:270`). -/
theorem boxPlus_equiv_neg_diamondPlus_neg (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxPlus I A).Equiv (neg (diamondPlus I (neg A))) := by
  intro M t
  rw [Model.satisfies_boxPlus_iff, Model.satisfies_neg_iff, Model.satisfies_diamondPlus_iff]
  push Not
  simp only [Model.satisfies_neg_iff, Classical.not_not]

/-- Classical duality `⊟_I A ≡ ¬ ◇⁻_I (¬ A)` (past counterpart of `main.tex:270`). -/
theorem boxMinus_equiv_neg_diamondMinus_neg (I : NonemptyInterval ℚ) (A : Formula P) :
    (boxMinus I A).Equiv (neg (diamondMinus I (neg A))) := by
  intro M t
  rw [Model.satisfies_boxMinus_iff, Model.satisfies_neg_iff, Model.satisfies_diamondMinus_iff]
  push Not
  simp only [Model.satisfies_neg_iff, Classical.not_not]

/-- Monotonicity of negation-free MTL (`main.tex:152, 175`): enlarging the valuation at every time
point preserves satisfaction of any negation-free formula. -/
theorem IsNegFree.satisfies_mono {A : Formula P} (hA : A.IsNegFree) {M₁ M₂ : Model P}
    (hM : ∀ t, M₁.val t ⊆ M₂.val t) :
    ∀ t, M₁.Satisfies t A → M₂.Satisfies t A := by
  induction A with
  | atom p => exact fun t h ↦ hM t h
  | top => exact fun _ _ ↦ trivial
  | neg _ => exact False.elim hA
  | and A₁ A₂ ih₁ ih₂ =>
    exact fun t h ↦ ⟨ih₁ hA.1 t h.1, ih₂ hA.2 t h.2⟩
  | boxPlus I A ih =>
    exact fun t h t' ht' ↦ ih hA t' (h t' ht')
  | boxMinus I A ih =>
    exact fun t h t' ht' ↦ ih hA t' (h t' ht')
  | diamondPlus I A ih =>
    rintro t ⟨t', ht', hsat⟩
    exact ⟨t', ht', ih hA t' hsat⟩
  | diamondMinus I A ih =>
    rintro t ⟨t', ht', hsat⟩
    exact ⟨t', ht', ih hA t' hsat⟩
  | since I A₁ A₂ ih₁ ih₂ =>
    rintro t ⟨t', ht', hsat₂, hall₁⟩
    exact ⟨t', ht', ih₂ hA.2 t' hsat₂, fun t'' ht'' ↦ ih₁ hA.1 t'' (hall₁ t'' ht'')⟩
  | «until» I A₁ A₂ ih₁ ih₂ =>
    rintro t ⟨t', ht', hsat₂, hall₁⟩
    exact ⟨t', ht', ih₂ hA.2 t' hsat₂, fun t'' ht'' ↦ ih₁ hA.1 t'' (hall₁ t'' ht'')⟩

end Formula

end Papers.arxiv_2509_10146

end

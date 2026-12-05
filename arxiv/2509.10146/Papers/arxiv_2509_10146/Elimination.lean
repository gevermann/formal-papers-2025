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

public import Papers.arxiv_2509_10146.Rewriting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Global Syntactic Simplification, Disjunction Non-Expressibility, and Witnesses

Formalization of the syntactic elimination corollaries (`main.tex:323-330, 518`) of Mathijs van
Noort, Femke Ongenae, and Pieter Bonte, *On Syntactical Simplification of Temporal Operators in
Negation-free MTL* (`arXiv:2509.10146`, `main.tex`), together with a formal proof that
disjunction is not expressible in negation-free BMTL (`main.tex:330`) and intended-domain
non-vacuity witnesses.

## Main definitions

* `Papers.arxiv_2509_10146.Formula.elimDiamond`: recursive elimination of `◇⁺` and `◇⁻` via
  Proposition 1.
* `Papers.arxiv_2509_10146.Formula.elimAlwaysSingleton` and `toSinceUntilBMTL`: recursive
  elimination of `⊞`, `⊟`, `◇⁺`, `◇⁻` in Bounded MTL via Theorems 1–2 and Proposition 1.
* `Papers.arxiv_2509_10146.Formula.elimAlwaysBMITL` and `toSinceUntilBMITL`: recursive
  elimination of `⊞`, `⊟`, `◇⁺`, `◇⁻` in Bounded MITL preserving strictly non-negative,
  non-singleton interval subscripts.
* `Papers.arxiv_2509_10146.windowModel`: concrete non-constant rational-time model over `Fin 2`.

## Main results

* `Papers.arxiv_2509_10146.Formula.exists_equiv_sinceUntil_bmtl`: every negation-free BMTL
  formula is equivalent to a `{S, U}`-only BMTL formula (`main.tex:323-328`).
* `Papers.arxiv_2509_10146.Formula.exists_equiv_sinceUntil_bmitl`: every negation-free Bounded
  MITL formula is equivalent to a `{S, U}`-only Bounded MITL formula (`main.tex:518`).
* `Papers.arxiv_2509_10146.Formula.not_exists_negFree_equiv_or`: for distinct predicate symbols
  `p₁ ≠ p₂`, disjunction `p₁ ∨ p₂` (`¬(¬p₁ ∧ ¬p₂)`) is not expressible in negation-free BMTL
  (`main.tex:330`).
* `Papers.arxiv_2509_10146.windowModel_intended_domain_witness`: joint non-vacuity and
  positive/negative behavioral verification on a non-constant rational-time model.
-/

public section

namespace Papers.arxiv_2509_10146

namespace Formula

variable {P : Type*}

/-! ### Global Elimination of `◇⁺` and `◇⁻` (Proposition 1) -/

/-- Recursively eliminate all occurrences of `diamondPlus` and `diamondMinus` using Proposition 1.
-/
def elimDiamond : Formula P → Formula P
  | .atom p => .atom p
  | .top => .top
  | .neg A => .neg A.elimDiamond
  | .and A₁ A₂ => .and A₁.elimDiamond A₂.elimDiamond
  | .boxPlus I A => .boxPlus I A.elimDiamond
  | .boxMinus I A => .boxMinus I A.elimDiamond
  | .diamondPlus I A => .until I .top A.elimDiamond
  | .diamondMinus I A => .since I .top A.elimDiamond
  | .since I A₁ A₂ => .since I A₁.elimDiamond A₂.elimDiamond
  | .until I A₁ A₂ => .until I A₁.elimDiamond A₂.elimDiamond

/-- `elimDiamond` preserves semantic equivalence. -/
theorem elimDiamond_equiv (A : Formula P) : A.elimDiamond.Equiv A := by
  induction A with
  | atom _ | top => exact Equiv.refl _
  | neg A ih => exact ih.neg
  | and A₁ A₂ ih₁ ih₂ => exact ih₁.and ih₂
  | boxPlus I A ih => exact ih.boxPlus I
  | boxMinus I A ih => exact ih.boxMinus I
  | diamondPlus I A ih =>
    exact ((Equiv.refl top).until I ih).trans (diamondPlus_equiv_top_until I A).symm
  | diamondMinus I A ih =>
    exact ((Equiv.refl top).since I ih).trans (diamondMinus_equiv_top_since I A).symm
  | since I A₁ A₂ ih₁ ih₂ => exact ih₁.since I ih₂
  | «until» I A₁ A₂ ih₁ ih₂ => exact ih₁.until I ih₂

/-- `elimDiamond` always produces a diamond-free formula. -/
theorem elimDiamond_isDiamondFree (A : Formula P) : A.elimDiamond.IsDiamondFree := by
  induction A with
  | atom _ => exact isDiamondFree_atom _
  | top => exact isDiamondFree_top
  | neg A ih => exact (isDiamondFree_neg_iff _).mpr ih
  | and A₁ A₂ ih₁ ih₂ => exact (isDiamondFree_and_iff _ _).mpr ⟨ih₁, ih₂⟩
  | boxPlus I A ih => exact (isDiamondFree_boxPlus_iff I _).mpr ih
  | boxMinus I A ih => exact (isDiamondFree_boxMinus_iff I _).mpr ih
  | diamondPlus I A ih => exact (isDiamondFree_until_iff I _ _).mpr ⟨isDiamondFree_top, ih⟩
  | diamondMinus I A ih => exact (isDiamondFree_since_iff I _ _).mpr ⟨isDiamondFree_top, ih⟩
  | since I A₁ A₂ ih₁ ih₂ => exact (isDiamondFree_since_iff I _ _).mpr ⟨ih₁, ih₂⟩
  | «until» I A₁ A₂ ih₁ ih₂ => exact (isDiamondFree_until_iff I _ _).mpr ⟨ih₁, ih₂⟩

/-- `elimDiamond` preserves box-freeness. -/
theorem elimDiamond_isBoxFree {A : Formula P} (h : A.IsBoxFree) : A.elimDiamond.IsBoxFree := by
  induction A with
  | atom _ => exact isBoxFree_atom _
  | top => exact isBoxFree_top
  | neg A ih => exact (isBoxFree_neg_iff _).mpr (ih ((isBoxFree_neg_iff _).mp h))
  | and A₁ A₂ ih₁ ih₂ =>
    have h' := (isBoxFree_and_iff _ _).mp h
    exact (isBoxFree_and_iff _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩
  | boxPlus I A _ => exact False.elim (not_isBoxFree_boxPlus I A h)
  | boxMinus I A _ => exact False.elim (not_isBoxFree_boxMinus I A h)
  | diamondPlus I A ih =>
    exact (isBoxFree_until_iff I _ _).mpr ⟨isBoxFree_top, ih ((isBoxFree_diamondPlus_iff I _).mp h)⟩
  | diamondMinus I A ih =>
    exact (isBoxFree_since_iff I _ _).mpr
      ⟨isBoxFree_top, ih ((isBoxFree_diamondMinus_iff I _).mp h)⟩
  | since I A₁ A₂ ih₁ ih₂ =>
    have h' := (isBoxFree_since_iff I _ _).mp h
    exact (isBoxFree_since_iff I _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩
  | «until» I A₁ A₂ ih₁ ih₂ =>
    have h' := (isBoxFree_until_iff I _ _).mp h
    exact (isBoxFree_until_iff I _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩

/-- `elimDiamond` preserves negation-freeness. -/
theorem elimDiamond_isNegFree {A : Formula P} (h : A.IsNegFree) : A.elimDiamond.IsNegFree := by
  induction A with
  | atom _ => exact isNegFree_atom _
  | top => exact isNegFree_top
  | neg A _ => exact False.elim (not_isNegFree_neg A h)
  | and A₁ A₂ ih₁ ih₂ =>
    have h' := (isNegFree_and_iff _ _).mp h
    exact (isNegFree_and_iff _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩
  | boxPlus I A ih =>
    exact (isNegFree_boxPlus_iff I _).mpr (ih ((isNegFree_boxPlus_iff I _).mp h))
  | boxMinus I A ih =>
    exact (isNegFree_boxMinus_iff I _).mpr (ih ((isNegFree_boxMinus_iff I _).mp h))
  | diamondPlus I A ih =>
    exact (isNegFree_until_iff I _ _).mpr ⟨isNegFree_top, ih ((isNegFree_diamondPlus_iff I _).mp h)⟩
  | diamondMinus I A ih =>
    exact (isNegFree_since_iff I _ _).mpr
      ⟨isNegFree_top, ih ((isNegFree_diamondMinus_iff I _).mp h)⟩
  | since I A₁ A₂ ih₁ ih₂ =>
    have h' := (isNegFree_since_iff I _ _).mp h
    exact (isNegFree_since_iff I _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩
  | «until» I A₁ A₂ ih₁ ih₂ =>
    have h' := (isNegFree_until_iff I _ _).mp h
    exact (isNegFree_until_iff I _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩

/-- `elimDiamond` preserves membership in BMTL. -/
theorem elimDiamond_isBMTL {A : Formula P} (h : A.IsBMTL) : A.elimDiamond.IsBMTL := by
  induction A with
  | atom _ => exact isBMTL_atom _
  | top => exact isBMTL_top
  | neg A ih => exact (isBMTL_neg_iff _).mpr (ih ((isBMTL_neg_iff _).mp h))
  | and A₁ A₂ ih₁ ih₂ =>
    have h' := (isBMTL_and_iff _ _).mp h
    exact (isBMTL_and_iff _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩
  | boxPlus I A ih =>
    have h' := (isBMTL_boxPlus_iff I _).mp h
    exact (isBMTL_boxPlus_iff I _).mpr ⟨h'.1, ih h'.2⟩
  | boxMinus I A ih =>
    have h' := (isBMTL_boxMinus_iff I _).mp h
    exact (isBMTL_boxMinus_iff I _).mpr ⟨h'.1, ih h'.2⟩
  | diamondPlus I A ih =>
    have h' := (isBMTL_diamondPlus_iff I _).mp h
    exact (isBMTL_until_iff I _ _).mpr ⟨h'.1, isBMTL_top, ih h'.2⟩
  | diamondMinus I A ih =>
    have h' := (isBMTL_diamondMinus_iff I _).mp h
    exact (isBMTL_since_iff I _ _).mpr ⟨h'.1, isBMTL_top, ih h'.2⟩
  | since I A₁ A₂ ih₁ ih₂ =>
    have h' := (isBMTL_since_iff I _ _).mp h
    exact (isBMTL_since_iff I _ _).mpr ⟨h'.1, ih₁ h'.2.1, ih₂ h'.2.2⟩
  | «until» I A₁ A₂ ih₁ ih₂ =>
    have h' := (isBMTL_until_iff I _ _).mp h
    exact (isBMTL_until_iff I _ _).mpr ⟨h'.1, ih₁ h'.2.1, ih₂ h'.2.2⟩

/-- `elimDiamond` preserves membership in Bounded MITL. -/
theorem elimDiamond_isBMITL {A : Formula P} (h : A.IsBMITL) : A.elimDiamond.IsBMITL := by
  induction A with
  | atom _ => exact isBMITL_atom _
  | top => exact isBMITL_top
  | neg A ih => exact (isBMITL_neg_iff _).mpr (ih ((isBMITL_neg_iff _).mp h))
  | and A₁ A₂ ih₁ ih₂ =>
    have h' := (isBMITL_and_iff _ _).mp h
    exact (isBMITL_and_iff _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩
  | boxPlus I A ih =>
    have h' := (isBMITL_boxPlus_iff I _).mp h
    exact (isBMITL_boxPlus_iff I _).mpr ⟨h'.1, h'.2.1, ih h'.2.2⟩
  | boxMinus I A ih =>
    have h' := (isBMITL_boxMinus_iff I _).mp h
    exact (isBMITL_boxMinus_iff I _).mpr ⟨h'.1, h'.2.1, ih h'.2.2⟩
  | diamondPlus I A ih =>
    have h' := (isBMITL_diamondPlus_iff I _).mp h
    exact (isBMITL_until_iff I _ _).mpr ⟨h'.1, h'.2.1, isBMITL_top, ih h'.2.2⟩
  | diamondMinus I A ih =>
    have h' := (isBMITL_diamondMinus_iff I _).mp h
    exact (isBMITL_since_iff I _ _).mpr ⟨h'.1, h'.2.1, isBMITL_top, ih h'.2.2⟩
  | since I A₁ A₂ ih₁ ih₂ =>
    have h' := (isBMITL_since_iff I _ _).mp h
    exact (isBMITL_since_iff I _ _).mpr ⟨h'.1, h'.2.1, ih₁ h'.2.2.1, ih₂ h'.2.2.2⟩
  | «until» I A₁ A₂ ih₁ ih₂ =>
    have h' := (isBMITL_until_iff I _ _).mp h
    exact (isBMITL_until_iff I _ _).mpr ⟨h'.1, h'.2.1, ih₁ h'.2.2.1, ih₂ h'.2.2.2⟩

/-! ### Global Elimination in Bounded MTL (`main.tex:323-328`) -/

/-- Recursively eliminate `⊞` and `⊟` using singleton-interval rewritings (Theorems 1 and 2). -/
def elimAlwaysSingleton : Formula P → Formula P
  | .atom p => .atom p
  | .top => .top
  | .neg A => .neg A.elimAlwaysSingleton
  | .and A₁ A₂ => .and A₁.elimAlwaysSingleton A₂.elimAlwaysSingleton
  | .boxPlus I A =>
      .diamondPlus (NonemptyInterval.pure I.fst)
        (.until (NonemptyInterval.pure (I.snd - I.fst)) A.elimAlwaysSingleton .top)
  | .boxMinus I A =>
      .diamondMinus (NonemptyInterval.pure I.fst)
        (.since (NonemptyInterval.pure (I.snd - I.fst)) A.elimAlwaysSingleton .top)
  | .diamondPlus I A => .diamondPlus I A.elimAlwaysSingleton
  | .diamondMinus I A => .diamondMinus I A.elimAlwaysSingleton
  | .since I A₁ A₂ => .since I A₁.elimAlwaysSingleton A₂.elimAlwaysSingleton
  | .until I A₁ A₂ => .until I A₁.elimAlwaysSingleton A₂.elimAlwaysSingleton

/-- `elimAlwaysSingleton` preserves semantic equivalence. -/
theorem elimAlwaysSingleton_equiv (A : Formula P) : A.elimAlwaysSingleton.Equiv A := by
  induction A with
  | atom _ | top => exact Equiv.refl _
  | neg A ih => exact ih.neg
  | and A₁ A₂ ih₁ ih₂ => exact ih₁.and ih₂
  | boxPlus I A ih =>
    refine ((ih.until _ (Equiv.refl top)).diamondPlus _).trans ?_
    exact (boxPlus_equiv_diamondPlus_until I A).symm
  | boxMinus I A ih =>
    refine ((ih.since _ (Equiv.refl top)).diamondMinus _).trans ?_
    exact (boxMinus_equiv_diamondMinus_since I A).symm
  | diamondPlus I A ih => exact ih.diamondPlus I
  | diamondMinus I A ih => exact ih.diamondMinus I
  | since I A₁ A₂ ih₁ ih₂ => exact ih₁.since I ih₂
  | «until» I A₁ A₂ ih₁ ih₂ => exact ih₁.until I ih₂

/-- `elimAlwaysSingleton` always produces a box-free formula. -/
theorem elimAlwaysSingleton_isBoxFree (A : Formula P) : A.elimAlwaysSingleton.IsBoxFree := by
  induction A with
  | atom _ => exact isBoxFree_atom _
  | top => exact isBoxFree_top
  | neg A ih => exact (isBoxFree_neg_iff _).mpr ih
  | and A₁ A₂ ih₁ ih₂ => exact (isBoxFree_and_iff _ _).mpr ⟨ih₁, ih₂⟩
  | boxPlus I A ih =>
    exact (isBoxFree_diamondPlus_iff _ _).mpr ((isBoxFree_until_iff _ _ _).mpr ⟨ih, isBoxFree_top⟩)
  | boxMinus I A ih =>
    exact (isBoxFree_diamondMinus_iff _ _).mpr ((isBoxFree_since_iff _ _ _).mpr ⟨ih, isBoxFree_top⟩)
  | diamondPlus I A ih => exact (isBoxFree_diamondPlus_iff I _).mpr ih
  | diamondMinus I A ih => exact (isBoxFree_diamondMinus_iff I _).mpr ih
  | since I A₁ A₂ ih₁ ih₂ => exact (isBoxFree_since_iff I _ _).mpr ⟨ih₁, ih₂⟩
  | «until» I A₁ A₂ ih₁ ih₂ => exact (isBoxFree_until_iff I _ _).mpr ⟨ih₁, ih₂⟩

/-- `elimAlwaysSingleton` preserves negation-freeness. -/
theorem elimAlwaysSingleton_isNegFree {A : Formula P} (h : A.IsNegFree) :
    A.elimAlwaysSingleton.IsNegFree := by
  induction A with
  | atom _ => exact isNegFree_atom _
  | top => exact isNegFree_top
  | neg A _ => exact False.elim (not_isNegFree_neg A h)
  | and A₁ A₂ ih₁ ih₂ =>
    have h' := (isNegFree_and_iff _ _).mp h
    exact (isNegFree_and_iff _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩
  | boxPlus I A ih =>
    exact (isNegFree_diamondPlus_iff _ _).mpr
      ((isNegFree_until_iff _ _ _).mpr ⟨ih ((isNegFree_boxPlus_iff I _).mp h), isNegFree_top⟩)
  | boxMinus I A ih =>
    exact (isNegFree_diamondMinus_iff _ _).mpr
      ((isNegFree_since_iff _ _ _).mpr ⟨ih ((isNegFree_boxMinus_iff I _).mp h), isNegFree_top⟩)
  | diamondPlus I A ih =>
    exact (isNegFree_diamondPlus_iff I _).mpr (ih ((isNegFree_diamondPlus_iff I _).mp h))
  | diamondMinus I A ih =>
    exact (isNegFree_diamondMinus_iff I _).mpr (ih ((isNegFree_diamondMinus_iff I _).mp h))
  | since I A₁ A₂ ih₁ ih₂ =>
    have h' := (isNegFree_since_iff I _ _).mp h
    exact (isNegFree_since_iff I _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩
  | «until» I A₁ A₂ ih₁ ih₂ =>
    have h' := (isNegFree_until_iff I _ _).mp h
    exact (isNegFree_until_iff I _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩

/-- `elimAlwaysSingleton` preserves membership in BMTL. -/
theorem elimAlwaysSingleton_isBMTL {A : Formula P} (h : A.IsBMTL) :
    A.elimAlwaysSingleton.IsBMTL := by
  induction A with
  | atom _ => exact isBMTL_atom _
  | top => exact isBMTL_top
  | neg A ih => exact (isBMTL_neg_iff _).mpr (ih ((isBMTL_neg_iff _).mp h))
  | and A₁ A₂ ih₁ ih₂ =>
    have h' := (isBMTL_and_iff _ _).mp h
    exact (isBMTL_and_iff _ _).mpr ⟨ih₁ h'.1, ih₂ h'.2⟩
  | boxPlus I A ih =>
    have h' := (isBMTL_boxPlus_iff I _).mp h
    exact (thm_alwaysAfter_singleton_isBMTL h'.1 (ih h'.2)).1
  | boxMinus I A ih =>
    have h' := (isBMTL_boxMinus_iff I _).mp h
    exact (thm_alwaysBefore_singleton_isBMTL h'.1 (ih h'.2)).1
  | diamondPlus I A ih =>
    have h' := (isBMTL_diamondPlus_iff I _).mp h
    exact (isBMTL_diamondPlus_iff I _).mpr ⟨h'.1, ih h'.2⟩
  | diamondMinus I A ih =>
    have h' := (isBMTL_diamondMinus_iff I _).mp h
    exact (isBMTL_diamondMinus_iff I _).mpr ⟨h'.1, ih h'.2⟩
  | since I A₁ A₂ ih₁ ih₂ =>
    have h' := (isBMTL_since_iff I _ _).mp h
    exact (isBMTL_since_iff I _ _).mpr ⟨h'.1, ih₁ h'.2.1, ih₂ h'.2.2⟩
  | «until» I A₁ A₂ ih₁ ih₂ =>
    have h' := (isBMTL_until_iff I _ _).mp h
    exact (isBMTL_until_iff I _ _).mpr ⟨h'.1, ih₁ h'.2.1, ih₂ h'.2.2⟩

/-- Translate any BMTL formula to an equivalent box-free, diamond-free BMTL formula using
Theorems 1–2 and Proposition 1 (`main.tex:323-328`). -/
def toSinceUntilBMTL (A : Formula P) : Formula P :=
  A.elimAlwaysSingleton.elimDiamond

/-- `toSinceUntilBMTL` preserves semantic equivalence. -/
theorem toSinceUntilBMTL_equiv (A : Formula P) : A.toSinceUntilBMTL.Equiv A :=
  (elimDiamond_equiv _).trans (elimAlwaysSingleton_equiv A)

/-- `toSinceUntilBMTL` preserves membership in BMTL. -/
theorem toSinceUntilBMTL_isBMTL {A : Formula P} (h : A.IsBMTL) : A.toSinceUntilBMTL.IsBMTL :=
  elimDiamond_isBMTL (elimAlwaysSingleton_isBMTL h)

/-- `toSinceUntilBMTL` produces a `{S, U}`-only formula when `A` is negation-free. -/
theorem toSinceUntilBMTL_isSinceUntilOnly {A : Formula P} (h : A.IsNegFree) :
    A.toSinceUntilBMTL.IsSinceUntilOnly :=
  (isSinceUntilOnly_iff _).mpr
    ⟨elimDiamond_isNegFree (elimAlwaysSingleton_isNegFree h),
      elimDiamond_isBoxFree (elimAlwaysSingleton_isBoxFree A),
      elimDiamond_isDiamondFree _⟩

/-- **BMTL Expressivity Corollary** (`main.tex:323-328`): every negation-free BMTL formula is
semantically equivalent to a BMTL formula in the `{S, U}`-only fragment
`A ::= p | ⊤ | A ∧ A | A S_I A | A U_I A`. -/
theorem exists_equiv_sinceUntil_bmtl {A : Formula P} (hneg : A.IsNegFree) (hbmtl : A.IsBMTL) :
    ∃ B : Formula P, B.Equiv A ∧ B.IsBMTL ∧ B.IsSinceUntilOnly :=
  ⟨A.toSinceUntilBMTL, toSinceUntilBMTL_equiv A, toSinceUntilBMTL_isBMTL hbmtl,
    toSinceUntilBMTL_isSinceUntilOnly hneg⟩

/-! ### Global Elimination in Bounded MITL (`main.tex:518`) -/

/-- Recursively eliminate all `⊞` and `⊟` operators from a Bounded MITL formula while keeping
every interval subscript strictly non-negative and non-singleton. -/
def elimAlwaysBMITL (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l) :
    (A : Formula P) → A.IsBMITL → Formula P
  | .atom p, _ => .atom p
  | .top, _ => .top
  | .neg A, h => .neg (elimAlwaysBMITL κ l hκ hl A ((isBMITL_neg_iff A).mp h))
  | .and A₁ A₂, h =>
      let h' := (isBMITL_and_iff A₁ A₂).mp h
      .and (elimAlwaysBMITL κ l hκ hl A₁ h'.1) (elimAlwaysBMITL κ l hκ hl A₂ h'.2)
  | .boxPlus I A, h =>
      let h' := (isBMITL_boxPlus_iff I A).mp h
      boxPlusBMITL I h'.1 h'.2.1 κ l hκ hl (elimAlwaysBMITL κ l hκ hl A h'.2.2)
  | .boxMinus I A, h =>
      let h' := (isBMITL_boxMinus_iff I A).mp h
      boxMinusBMITL I h'.1 h'.2.1 κ l hκ hl (elimAlwaysBMITL κ l hκ hl A h'.2.2)
  | .diamondPlus I A, h =>
      let h' := (isBMITL_diamondPlus_iff I A).mp h
      .diamondPlus I (elimAlwaysBMITL κ l hκ hl A h'.2.2)
  | .diamondMinus I A, h =>
      let h' := (isBMITL_diamondMinus_iff I A).mp h
      .diamondMinus I (elimAlwaysBMITL κ l hκ hl A h'.2.2)
  | .since I A₁ A₂, h =>
      let h' := (isBMITL_since_iff I A₁ A₂).mp h
      .since I (elimAlwaysBMITL κ l hκ hl A₁ h'.2.2.1) (elimAlwaysBMITL κ l hκ hl A₂ h'.2.2.2)
  | .until I A₁ A₂, h =>
      let h' := (isBMITL_until_iff I A₁ A₂).mp h
      .until I (elimAlwaysBMITL κ l hκ hl A₁ h'.2.2.1) (elimAlwaysBMITL κ l hκ hl A₂ h'.2.2.2)

/-- `elimAlwaysBMITL` preserves semantic equivalence. -/
theorem elimAlwaysBMITL_equiv (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l) :
    ∀ (A : Formula P) (h : A.IsBMITL), (elimAlwaysBMITL κ l hκ hl A h).Equiv A
  | .atom _, _ => Equiv.refl _
  | .top, _ => Equiv.refl _
  | .neg A, h => (elimAlwaysBMITL_equiv κ l hκ hl A ((isBMITL_neg_iff A).mp h)).neg
  | .and A₁ A₂, h =>
      let h' := (isBMITL_and_iff A₁ A₂).mp h
      (elimAlwaysBMITL_equiv κ l hκ hl A₁ h'.1).and (elimAlwaysBMITL_equiv κ l hκ hl A₂ h'.2)
  | .boxPlus I A, h =>
      let h' := (isBMITL_boxPlus_iff I A).mp h
      (boxPlusBMITL_equiv I h'.1 h'.2.1 κ l hκ hl _).symm.trans
        ((elimAlwaysBMITL_equiv κ l hκ hl A h'.2.2).boxPlus I)
  | .boxMinus I A, h =>
      let h' := (isBMITL_boxMinus_iff I A).mp h
      (boxMinusBMITL_equiv I h'.1 h'.2.1 κ l hκ hl _).symm.trans
        ((elimAlwaysBMITL_equiv κ l hκ hl A h'.2.2).boxMinus I)
  | .diamondPlus I A, h =>
      let h' := (isBMITL_diamondPlus_iff I A).mp h
      (elimAlwaysBMITL_equiv κ l hκ hl A h'.2.2).diamondPlus I
  | .diamondMinus I A, h =>
      let h' := (isBMITL_diamondMinus_iff I A).mp h
      (elimAlwaysBMITL_equiv κ l hκ hl A h'.2.2).diamondMinus I
  | .since I A₁ A₂, h =>
      let h' := (isBMITL_since_iff I A₁ A₂).mp h
      (elimAlwaysBMITL_equiv κ l hκ hl A₁ h'.2.2.1).since I
        (elimAlwaysBMITL_equiv κ l hκ hl A₂ h'.2.2.2)
  | .until I A₁ A₂, h =>
      let h' := (isBMITL_until_iff I A₁ A₂).mp h
      (elimAlwaysBMITL_equiv κ l hκ hl A₁ h'.2.2.1).until I
        (elimAlwaysBMITL_equiv κ l hκ hl A₂ h'.2.2.2)

/-- `elimAlwaysBMITL` preserves membership in Bounded MITL. -/
theorem elimAlwaysBMITL_isBMITL (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l) :
    ∀ (A : Formula P) (h : A.IsBMITL), (elimAlwaysBMITL κ l hκ hl A h).IsBMITL
  | .atom _, _ => isBMITL_atom _
  | .top, _ => isBMITL_top
  | .neg A, h =>
      (isBMITL_neg_iff _).mpr (elimAlwaysBMITL_isBMITL κ l hκ hl A ((isBMITL_neg_iff A).mp h))
  | .and A₁ A₂, h =>
      let h' := (isBMITL_and_iff A₁ A₂).mp h
      (isBMITL_and_iff _ _).mpr
        ⟨elimAlwaysBMITL_isBMITL κ l hκ hl A₁ h'.1, elimAlwaysBMITL_isBMITL κ l hκ hl A₂ h'.2⟩
  | .boxPlus I A, h =>
      let h' := (isBMITL_boxPlus_iff I A).mp h
      boxPlusBMITL_isBMITL I h'.1 h'.2.1 κ l hκ hl (elimAlwaysBMITL_isBMITL κ l hκ hl A h'.2.2)
  | .boxMinus I A, h =>
      let h' := (isBMITL_boxMinus_iff I A).mp h
      boxMinusBMITL_isBMITL I h'.1 h'.2.1 κ l hκ hl (elimAlwaysBMITL_isBMITL κ l hκ hl A h'.2.2)
  | .diamondPlus I A, h =>
      let h' := (isBMITL_diamondPlus_iff I A).mp h
      (isBMITL_diamondPlus_iff I _).mpr
        ⟨h'.1, h'.2.1, elimAlwaysBMITL_isBMITL κ l hκ hl A h'.2.2⟩
  | .diamondMinus I A, h =>
      let h' := (isBMITL_diamondMinus_iff I A).mp h
      (isBMITL_diamondMinus_iff I _).mpr
        ⟨h'.1, h'.2.1, elimAlwaysBMITL_isBMITL κ l hκ hl A h'.2.2⟩
  | .since I A₁ A₂, h =>
      let h' := (isBMITL_since_iff I A₁ A₂).mp h
      (isBMITL_since_iff I _ _).mpr
        ⟨h'.1, h'.2.1, elimAlwaysBMITL_isBMITL κ l hκ hl A₁ h'.2.2.1,
          elimAlwaysBMITL_isBMITL κ l hκ hl A₂ h'.2.2.2⟩
  | .until I A₁ A₂, h =>
      let h' := (isBMITL_until_iff I A₁ A₂).mp h
      (isBMITL_until_iff I _ _).mpr
        ⟨h'.1, h'.2.1, elimAlwaysBMITL_isBMITL κ l hκ hl A₁ h'.2.2.1,
          elimAlwaysBMITL_isBMITL κ l hκ hl A₂ h'.2.2.2⟩

/-- `elimAlwaysBMITL` always produces a box-free formula. -/
theorem elimAlwaysBMITL_isBoxFree (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l) :
    ∀ (A : Formula P) (h : A.IsBMITL), (elimAlwaysBMITL κ l hκ hl A h).IsBoxFree
  | .atom _, _ => isBoxFree_atom _
  | .top, _ => isBoxFree_top
  | .neg A, h =>
      (isBoxFree_neg_iff _).mpr (elimAlwaysBMITL_isBoxFree κ l hκ hl A ((isBMITL_neg_iff A).mp h))
  | .and A₁ A₂, h =>
      let h' := (isBMITL_and_iff A₁ A₂).mp h
      (isBoxFree_and_iff _ _).mpr
        ⟨elimAlwaysBMITL_isBoxFree κ l hκ hl A₁ h'.1,
          elimAlwaysBMITL_isBoxFree κ l hκ hl A₂ h'.2⟩
  | .boxPlus I A, h =>
      let h' := (isBMITL_boxPlus_iff I A).mp h
      boxPlusBMITL_isBoxFree I h'.1 h'.2.1 κ l hκ hl (elimAlwaysBMITL_isBoxFree κ l hκ hl A h'.2.2)
  | .boxMinus I A, h =>
      let h' := (isBMITL_boxMinus_iff I A).mp h
      boxMinusBMITL_isBoxFree I h'.1 h'.2.1 κ l hκ hl (elimAlwaysBMITL_isBoxFree κ l hκ hl A h'.2.2)
  | .diamondPlus I A, h =>
      let h' := (isBMITL_diamondPlus_iff I A).mp h
      (isBoxFree_diamondPlus_iff I _).mpr (elimAlwaysBMITL_isBoxFree κ l hκ hl A h'.2.2)
  | .diamondMinus I A, h =>
      let h' := (isBMITL_diamondMinus_iff I A).mp h
      (isBoxFree_diamondMinus_iff I _).mpr (elimAlwaysBMITL_isBoxFree κ l hκ hl A h'.2.2)
  | .since I A₁ A₂, h =>
      let h' := (isBMITL_since_iff I A₁ A₂).mp h
      (isBoxFree_since_iff I _ _).mpr
        ⟨elimAlwaysBMITL_isBoxFree κ l hκ hl A₁ h'.2.2.1,
          elimAlwaysBMITL_isBoxFree κ l hκ hl A₂ h'.2.2.2⟩
  | .until I A₁ A₂, h =>
      let h' := (isBMITL_until_iff I A₁ A₂).mp h
      (isBoxFree_until_iff I _ _).mpr
        ⟨elimAlwaysBMITL_isBoxFree κ l hκ hl A₁ h'.2.2.1,
          elimAlwaysBMITL_isBoxFree κ l hκ hl A₂ h'.2.2.2⟩

/-- `elimAlwaysBMITL` preserves negation-freeness. -/
theorem elimAlwaysBMITL_isNegFree (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l) :
    ∀ (A : Formula P) (h : A.IsBMITL), A.IsNegFree → (elimAlwaysBMITL κ l hκ hl A h).IsNegFree
  | .atom _, _, _ => isNegFree_atom _
  | .top, _, _ => isNegFree_top
  | .neg A, _, hneg => False.elim (not_isNegFree_neg A hneg)
  | .and A₁ A₂, h, hneg =>
      let h' := (isBMITL_and_iff A₁ A₂).mp h
      let hn := (isNegFree_and_iff A₁ A₂).mp hneg
      (isNegFree_and_iff _ _).mpr
        ⟨elimAlwaysBMITL_isNegFree κ l hκ hl A₁ h'.1 hn.1,
          elimAlwaysBMITL_isNegFree κ l hκ hl A₂ h'.2 hn.2⟩
  | .boxPlus I A, h, hneg =>
      let h' := (isBMITL_boxPlus_iff I A).mp h
      boxPlusBMITL_isNegFree I h'.1 h'.2.1 κ l hκ hl
        (elimAlwaysBMITL_isNegFree κ l hκ hl A h'.2.2 ((isNegFree_boxPlus_iff I A).mp hneg))
  | .boxMinus I A, h, hneg =>
      let h' := (isBMITL_boxMinus_iff I A).mp h
      boxMinusBMITL_isNegFree I h'.1 h'.2.1 κ l hκ hl
        (elimAlwaysBMITL_isNegFree κ l hκ hl A h'.2.2 ((isNegFree_boxMinus_iff I A).mp hneg))
  | .diamondPlus I A, h, hneg =>
      let h' := (isBMITL_diamondPlus_iff I A).mp h
      (isNegFree_diamondPlus_iff I _).mpr
        (elimAlwaysBMITL_isNegFree κ l hκ hl A h'.2.2 ((isNegFree_diamondPlus_iff I A).mp hneg))
  | .diamondMinus I A, h, hneg =>
      let h' := (isBMITL_diamondMinus_iff I A).mp h
      (isNegFree_diamondMinus_iff I _).mpr
        (elimAlwaysBMITL_isNegFree κ l hκ hl A h'.2.2 ((isNegFree_diamondMinus_iff I A).mp hneg))
  | .since I A₁ A₂, h, hneg =>
      let h' := (isBMITL_since_iff I A₁ A₂).mp h
      let hn := (isNegFree_since_iff I A₁ A₂).mp hneg
      (isNegFree_since_iff I _ _).mpr
        ⟨elimAlwaysBMITL_isNegFree κ l hκ hl A₁ h'.2.2.1 hn.1,
          elimAlwaysBMITL_isNegFree κ l hκ hl A₂ h'.2.2.2 hn.2⟩
  | .until I A₁ A₂, h, hneg =>
      let h' := (isBMITL_until_iff I A₁ A₂).mp h
      let hn := (isNegFree_until_iff I A₁ A₂).mp hneg
      (isNegFree_until_iff I _ _).mpr
        ⟨elimAlwaysBMITL_isNegFree κ l hκ hl A₁ h'.2.2.1 hn.1,
          elimAlwaysBMITL_isNegFree κ l hκ hl A₂ h'.2.2.2 hn.2⟩

/-- Translate any Bounded MITL formula into an equivalent box-free, diamond-free Bounded MITL
formula with strictly non-negative, non-singleton interval subscripts. -/
def toSinceUntilBMITL (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    (A : Formula P) (h : A.IsBMITL) : Formula P :=
  (elimAlwaysBMITL κ l hκ hl A h).elimDiamond

/-- `toSinceUntilBMITL` preserves semantic equivalence. -/
theorem toSinceUntilBMITL_equiv (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    (A : Formula P) (h : A.IsBMITL) :
    (toSinceUntilBMITL κ l hκ hl A h).Equiv A :=
  (elimDiamond_equiv _).trans (elimAlwaysBMITL_equiv κ l hκ hl A h)

/-- `toSinceUntilBMITL` preserves membership in Bounded MITL. -/
theorem toSinceUntilBMITL_isBMITL (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    (A : Formula P) (h : A.IsBMITL) :
    (toSinceUntilBMITL κ l hκ hl A h).IsBMITL :=
  elimDiamond_isBMITL (elimAlwaysBMITL_isBMITL κ l hκ hl A h)

/-- `toSinceUntilBMITL` produces a `{S, U}`-only formula when `A` is negation-free. -/
theorem toSinceUntilBMITL_isSinceUntilOnly (κ l : ℚ) (hκ : 0 < κ) (hl : 0 < l)
    {A : Formula P} (hneg : A.IsNegFree) (h : A.IsBMITL) :
    (toSinceUntilBMITL κ l hκ hl A h).IsSinceUntilOnly :=
  (isSinceUntilOnly_iff _).mpr
    ⟨elimDiamond_isNegFree (elimAlwaysBMITL_isNegFree κ l hκ hl A h hneg),
      elimDiamond_isBoxFree (elimAlwaysBMITL_isBoxFree κ l hκ hl A h),
      elimDiamond_isDiamondFree _⟩

/-- **Bounded MITL Box-Elimination Corollary** (`main.tex:518`): every Bounded MITL formula
(possibly containing negation) is equivalent to a box-free, diamond-free Bounded MITL formula. -/
theorem exists_equiv_boxFree_diamondFree_bmitl {A : Formula P} (h : A.IsBMITL) :
    ∃ B : Formula P, B.Equiv A ∧ B.IsBMITL ∧ B.IsBoxFree ∧ B.IsDiamondFree :=
  ⟨toSinceUntilBMITL 1 1 (by norm_num) (by norm_num) A h,
    toSinceUntilBMITL_equiv 1 1 (by norm_num) (by norm_num) A h,
    toSinceUntilBMITL_isBMITL 1 1 (by norm_num) (by norm_num) A h,
    elimDiamond_isBoxFree (elimAlwaysBMITL_isBoxFree 1 1 (by norm_num) (by norm_num) A h),
    elimDiamond_isDiamondFree _⟩

/-- **Bounded MITL Expressivity Corollary** (`main.tex:518`): every negation-free Bounded MITL
formula is semantically equivalent to a Bounded MITL formula in the `{S, U}`-only fragment
`A ::= p | ⊤ | A ∧ A | A S_I A | A U_I A` with strictly non-negative, non-singleton intervals. -/
theorem exists_equiv_sinceUntil_bmitl {A : Formula P} (hneg : A.IsNegFree) (hbmitl : A.IsBMITL) :
    ∃ B : Formula P, B.Equiv A ∧ B.IsBMITL ∧ B.IsSinceUntilOnly :=
  ⟨toSinceUntilBMITL 1 1 (by norm_num) (by norm_num) A hbmitl,
    toSinceUntilBMITL_equiv 1 1 (by norm_num) (by norm_num) A hbmitl,
    toSinceUntilBMITL_isBMITL 1 1 (by norm_num) (by norm_num) A hbmitl,
    toSinceUntilBMITL_isSinceUntilOnly 1 1 (by norm_num) (by norm_num) hneg hbmitl⟩

/-! ### Non-Expressibility of Disjunction in Negation-Free BMTL (`main.tex:330`) -/

/-- On a constant model `Model.const S`, satisfaction of any formula is independent of the time
point. -/
theorem constModel_time_invariant (S : Set P) (A : Formula P) :
    ∀ t₁ t₂ : ℚ, (Model.const S).Satisfies t₁ A ↔ (Model.const S).Satisfies t₂ A := by
  induction A with
  | atom p =>
    intro t₁ t₂
    simp only [Model.satisfies_atom_iff, Model.const_val]
  | top =>
    intro t₁ t₂
    exact ⟨fun _ ↦ Model.satisfies_top _ _, fun _ ↦ Model.satisfies_top _ _⟩
  | neg A ih =>
    intro t₁ t₂
    simp only [Model.satisfies_neg_iff]
    exact not_congr (ih t₁ t₂)
  | and A₁ A₂ ih₁ ih₂ =>
    intro t₁ t₂
    simp only [Model.satisfies_and_iff]
    exact and_congr (ih₁ t₁ t₂) (ih₂ t₁ t₂)
  | boxPlus I A ih =>
    intro t₁ t₂
    simp only [Model.satisfies_boxPlus_iff]
    constructor
    · intro h t' ht'
      exact (ih (t₁ + (t' - t₂)) t').mp (h (t₁ + (t' - t₂)) (by simpa using ht'))
    · intro h t' ht'
      exact (ih (t₂ + (t' - t₁)) t').mp (h (t₂ + (t' - t₁)) (by simpa using ht'))
  | boxMinus I A ih =>
    intro t₁ t₂
    simp only [Model.satisfies_boxMinus_iff]
    constructor
    · intro h t' ht'
      exact (ih (t₁ - (t₂ - t')) t').mp (h (t₁ - (t₂ - t')) (by simpa using ht'))
    · intro h t' ht'
      exact (ih (t₂ - (t₁ - t')) t').mp (h (t₂ - (t₁ - t')) (by simpa using ht'))
  | diamondPlus I A ih =>
    intro t₁ t₂
    simp only [Model.satisfies_diamondPlus_iff]
    constructor
    · rintro ⟨t', ht', hsat⟩
      exact ⟨t₂ + (t' - t₁), by simpa using ht', (ih t' _).mp hsat⟩
    · rintro ⟨t', ht', hsat⟩
      exact ⟨t₁ + (t' - t₂), by simpa using ht', (ih t' _).mp hsat⟩
  | diamondMinus I A ih =>
    intro t₁ t₂
    simp only [Model.satisfies_diamondMinus_iff]
    constructor
    · rintro ⟨t', ht', hsat⟩
      exact ⟨t₂ - (t₁ - t'), by simpa using ht', (ih t' _).mp hsat⟩
    · rintro ⟨t', ht', hsat⟩
      exact ⟨t₁ - (t₂ - t'), by simpa using ht', (ih t' _).mp hsat⟩
  | since I A₁ A₂ ih₁ ih₂ =>
    intro t₁ t₂
    simp only [Model.satisfies_since_iff]
    constructor
    · rintro ⟨t', ht', hsat₂, hall₁⟩
      refine ⟨t₂ - (t₁ - t'), by simpa using ht', (ih₂ t' _).mp hsat₂, ?_⟩
      intro t'' ht''
      exact (ih₁ (t'' + (t₁ - t₂)) t'').mp
        (hall₁ (t'' + (t₁ - t₂)) ⟨by linarith [ht''.1], by linarith [ht''.2]⟩)
    · rintro ⟨t', ht', hsat₂, hall₁⟩
      refine ⟨t₁ - (t₂ - t'), by simpa using ht', (ih₂ t' _).mp hsat₂, ?_⟩
      intro t'' ht''
      exact (ih₁ (t'' + (t₂ - t₁)) t'').mp
        (hall₁ (t'' + (t₂ - t₁)) ⟨by linarith [ht''.1], by linarith [ht''.2]⟩)
  | «until» I A₁ A₂ ih₁ ih₂ =>
    intro t₁ t₂
    simp only [Model.satisfies_until_iff]
    constructor
    · rintro ⟨t', ht', hsat₂, hall₁⟩
      refine ⟨t₂ + (t' - t₁), by simpa using ht', (ih₂ t' _).mp hsat₂, ?_⟩
      intro t'' ht''
      exact (ih₁ (t'' + (t₁ - t₂)) t'').mp
        (hall₁ (t'' + (t₁ - t₂)) ⟨by linarith [ht''.1], by linarith [ht''.2]⟩)
    · rintro ⟨t', ht', hsat₂, hall₁⟩
      refine ⟨t₁ + (t' - t₂), by simpa using ht', (ih₂ t' _).mp hsat₂, ?_⟩
      intro t'' ht''
      exact (ih₁ (t'' + (t₂ - t₁)) t'').mp
        (hall₁ (t'' + (t₂ - t₁)) ⟨by linarith [ht''.1], by linarith [ht''.2]⟩)

/-- Satisfaction of any negation-free formula on constant models is closed under intersection of
predicate sets. -/
theorem IsNegFree.constModel_inter {A : Formula P} (hA : A.IsNegFree) (S₁ S₂ : Set P) :
    ∀ t : ℚ, (Model.const S₁).Satisfies t A → (Model.const S₂).Satisfies t A →
      (Model.const (S₁ ∩ S₂)).Satisfies t A := by
  induction A with
  | atom p =>
    intro t h₁ h₂
    rw [Model.satisfies_atom_iff, Model.const_val] at h₁ h₂ ⊢
    exact ⟨h₁, h₂⟩
  | top =>
    intro t _ _
    exact Model.satisfies_top _ t
  | neg A => exact False.elim (not_isNegFree_neg A hA)
  | and A₁ A₂ ih₁ ih₂ =>
    have h' := (isNegFree_and_iff A₁ A₂).mp hA
    intro t h₁ h₂
    rw [Model.satisfies_and_iff] at h₁ h₂ ⊢
    exact ⟨ih₁ h'.1 t h₁.1 h₂.1, ih₂ h'.2 t h₁.2 h₂.2⟩
  | boxPlus I A ih =>
    intro t h₁ h₂
    rw [Model.satisfies_boxPlus_iff] at h₁ h₂ ⊢
    intro t' ht'
    exact ih ((isNegFree_boxPlus_iff I A).mp hA) t' (h₁ t' ht') (h₂ t' ht')
  | boxMinus I A ih =>
    intro t h₁ h₂
    rw [Model.satisfies_boxMinus_iff] at h₁ h₂ ⊢
    intro t' ht'
    exact ih ((isNegFree_boxMinus_iff I A).mp hA) t' (h₁ t' ht') (h₂ t' ht')
  | diamondPlus I A ih =>
    intro t h₁ h₂
    rw [Model.satisfies_diamondPlus_iff] at h₁ h₂ ⊢
    rcases h₁ with ⟨t₁, _, hs₁⟩
    rcases h₂ with ⟨t₂, _, hs₂⟩
    refine ⟨t + I.fst, ?_, ?_⟩
    · rw [NonemptyInterval.mem_def]
      exact ⟨by linarith, by linarith [I.fst_le_snd]⟩
    · exact ih ((isNegFree_diamondPlus_iff I A).mp hA) (t + I.fst)
        ((constModel_time_invariant S₁ A t₁ (t + I.fst)).mp hs₁)
        ((constModel_time_invariant S₂ A t₂ (t + I.fst)).mp hs₂)
  | diamondMinus I A ih =>
    intro t h₁ h₂
    rw [Model.satisfies_diamondMinus_iff] at h₁ h₂ ⊢
    rcases h₁ with ⟨t₁, _, hs₁⟩
    rcases h₂ with ⟨t₂, _, hs₂⟩
    refine ⟨t - I.fst, ?_, ?_⟩
    · rw [NonemptyInterval.mem_def]
      exact ⟨by linarith, by linarith [I.fst_le_snd]⟩
    · exact ih ((isNegFree_diamondMinus_iff I A).mp hA) (t - I.fst)
        ((constModel_time_invariant S₁ A t₁ (t - I.fst)).mp hs₁)
        ((constModel_time_invariant S₂ A t₂ (t - I.fst)).mp hs₂)
  | since I A₁ A₂ ih₁ ih₂ =>
    have h' := (isNegFree_since_iff I A₁ A₂).mp hA
    intro t h₁ h₂
    rw [Model.satisfies_since_iff] at h₁ h₂ ⊢
    rcases h₁ with ⟨t₁, ht₁, hs₁, hall₁⟩
    rcases h₂ with ⟨t₂, ht₂, hs₂, hall₂⟩
    refine ⟨t - I.fst, ?_, ?_, ?_⟩
    · rw [NonemptyInterval.mem_def]
      exact ⟨by linarith, by linarith [I.fst_le_snd]⟩
    · exact ih₂ h'.2 (t - I.fst)
        ((constModel_time_invariant S₁ A₂ t₁ (t - I.fst)).mp hs₁)
        ((constModel_time_invariant S₂ A₂ t₂ (t - I.fst)).mp hs₂)
    · intro t'' ht''
      have hnonneg : 0 ≤ I.fst := by linarith [ht''.1, ht''.2]
      rw [NonemptyInterval.mem_def] at ht₁ ht₂
      have ht₁_le : t₁ ≤ t := by linarith
      have ht₂_le : t₂ ≤ t := by linarith
      exact ih₁ h'.1 t''
        ((constModel_time_invariant S₁ A₁ t t'').mp (hall₁ t ⟨ht₁_le, le_rfl⟩))
        ((constModel_time_invariant S₂ A₁ t t'').mp (hall₂ t ⟨ht₂_le, le_rfl⟩))
  | «until» I A₁ A₂ ih₁ ih₂ =>
    have h' := (isNegFree_until_iff I A₁ A₂).mp hA
    intro t h₁ h₂
    rw [Model.satisfies_until_iff] at h₁ h₂ ⊢
    rcases h₁ with ⟨t₁, ht₁, hs₁, hall₁⟩
    rcases h₂ with ⟨t₂, ht₂, hs₂, hall₂⟩
    refine ⟨t + I.fst, ?_, ?_, ?_⟩
    · rw [NonemptyInterval.mem_def]
      exact ⟨by linarith, by linarith [I.fst_le_snd]⟩
    · exact ih₂ h'.2 (t + I.fst)
        ((constModel_time_invariant S₁ A₂ t₁ (t + I.fst)).mp hs₁)
        ((constModel_time_invariant S₂ A₂ t₂ (t + I.fst)).mp hs₂)
    · intro t'' ht''
      have hnonneg : 0 ≤ I.fst := by linarith [ht''.1, ht''.2]
      rw [NonemptyInterval.mem_def] at ht₁ ht₂
      have hle_t₁ : t ≤ t₁ := by linarith
      have hle_t₂ : t ≤ t₂ := by linarith
      exact ih₁ h'.1 t''
        ((constModel_time_invariant S₁ A₁ t t'').mp (hall₁ t ⟨le_rfl, hle_t₁⟩))
        ((constModel_time_invariant S₂ A₁ t t'').mp (hall₂ t ⟨le_rfl, hle_t₂⟩))

/-- **Non-Expressibility of Disjunction** (`main.tex:330`): for any two distinct predicate symbols
`p₁ ≠ p₂`, no negation-free formula is semantically equivalent to the disjunction
`p₁ ∨ p₂ := ¬(¬p₁ ∧ ¬p₂)`. -/
theorem not_exists_negFree_equiv_or {p₁ p₂ : P} (hne : p₁ ≠ p₂) :
    ¬ ∃ B : Formula P, B.IsNegFree ∧ B.Equiv (neg (and (neg (atom p₁)) (neg (atom p₂)))) := by
  rintro ⟨B, hneg, heqv⟩
  have h1 : (Model.const ({p₁} : Set P)).Satisfies 0 B := by
    rw [(equiv_iff _ _).mp heqv]
    rw [Model.satisfies_neg_iff, Model.satisfies_and_iff, Model.satisfies_neg_iff,
      Model.satisfies_neg_iff, Model.satisfies_atom_iff, Model.satisfies_atom_iff, Model.const_val]
    intro h
    exact h.1 (Set.mem_singleton p₁)
  have h2 : (Model.const ({p₂} : Set P)).Satisfies 0 B := by
    rw [(equiv_iff _ _).mp heqv]
    rw [Model.satisfies_neg_iff, Model.satisfies_and_iff, Model.satisfies_neg_iff,
      Model.satisfies_neg_iff, Model.satisfies_atom_iff, Model.satisfies_atom_iff, Model.const_val]
    intro h
    exact h.2 (Set.mem_singleton p₂)
  have hinter : (Model.const (({p₁} : Set P) ∩ {p₂})).Satisfies 0 B :=
    hneg.constModel_inter {p₁} {p₂} 0 h1 h2
  rw [(equiv_iff _ _).mp heqv] at hinter
  rw [Model.satisfies_neg_iff, Model.satisfies_and_iff, Model.satisfies_neg_iff,
    Model.satisfies_neg_iff, Model.satisfies_atom_iff, Model.satisfies_atom_iff,
    Model.const_val] at hinter
  apply hinter
  constructor
  · rintro ⟨_, hmem₂⟩
    exact hne (Set.mem_singleton_iff.mp hmem₂)
  · rintro ⟨hmem₁, _⟩
    exact hne (Set.mem_singleton_iff.mp hmem₁).symm

end Formula

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- Concrete non-constant rational-time MTL model over `Fin 2`: predicate `0` holds on `[1, 4]` and
predicate `1` holds on `[2, 5]`. -/
def windowModel : Model (Fin 2) :=
  ⟨fun t ↦ { p | (p = 0 ∧ 1 ≤ t ∧ t ≤ 4) ∨ (p = 1 ∧ 2 ≤ t ∧ t ≤ 5) }⟩

/-- Joint intended-domain non-vacuity and behavioral sanity witness on `windowModel`:
1. `windowModel` is non-constant over a nontrivial predicate alphabet `Fin 2`.
2. `⊞_{[1, 3]} p₀` holds at `t = 0` while `⊞_{[1, 5]} p₀` fails at `t = 0`.
3. `⊞_{[0, 2]} p₀` (the `i₁ = 0` boundary case) and `⊞_{[1/2, 2]} p₀` (the `0 < 3 i₁ < i₂`
   geometric-splitting case) both hold at `t = 1`, fail at `t = 0`, and translate via
   `Formula.toSinceUntilBMITL` into equivalent strictly non-negative, non-singleton `{S, U}`-only
   Bounded MITL formulae. -/
theorem windowModel_intended_domain_witness :
    Nontrivial (Fin 2) ∧
    windowModel.val 1 ≠ windowModel.val 0 ∧
    windowModel.Satisfies 0 (.boxPlus (mkInterval 1 3 (by norm_num)) (.atom 0)) ∧
    ¬ windowModel.Satisfies 0 (.boxPlus (mkInterval 1 5 (by norm_num)) (.atom 0)) ∧
    windowModel.Satisfies 1 (.boxPlus (mkInterval 0 2 (by norm_num)) (.atom 0)) ∧
    ¬ windowModel.Satisfies 0 (.boxPlus (mkInterval 0 2 (by norm_num)) (.atom 0)) ∧
    windowModel.Satisfies 1 (.boxPlus (mkInterval (1 / 2) 2 (by norm_num)) (.atom 0)) ∧
    ¬ windowModel.Satisfies 0 (.boxPlus (mkInterval (1 / 2) 2 (by norm_num)) (.atom 0)) ∧
    (∃ B₀ : Formula (Fin 2),
      B₀.Equiv (.boxPlus (mkInterval 0 2 (by norm_num)) (.atom 0)) ∧
      B₀.IsBMITL ∧ B₀.IsSinceUntilOnly ∧
      windowModel.Satisfies 1 B₀ ∧ ¬ windowModel.Satisfies 0 B₀) ∧
    (∃ Bₛ : Formula (Fin 2),
      Bₛ.Equiv (.boxPlus (mkInterval (1 / 2) 2 (by norm_num)) (.atom 0)) ∧
      Bₛ.IsBMITL ∧ Bₛ.IsSinceUntilOnly ∧
      windowModel.Satisfies 1 Bₛ ∧ ¬ windowModel.Satisfies 0 Bₛ) := by
  refine ⟨⟨⟨0, 1, by decide⟩⟩, ?_, ?_⟩
  · intro heq
    have h0 : (0 : Fin 2) ∈ windowModel.val 1 := Or.inl ⟨rfl, by norm_num, by norm_num⟩
    rw [heq] at h0
    rcases h0 with ⟨_, hle, _⟩ | ⟨h01, _⟩
    · norm_num at hle
    · exact absurd h01 (by decide)
  · have hA₁ : windowModel.Satisfies 0 (.boxPlus (mkInterval 1 3 (by norm_num)) (.atom 0)) := by
      rw [Model.satisfies_boxPlus_iff]
      intro t' ht'
      rw [mem_mkInterval_iff] at ht'
      rw [Model.satisfies_atom_iff]
      exact Or.inl ⟨rfl, by linarith, by linarith⟩
    have hA₂ : ¬ windowModel.Satisfies 0 (.boxPlus (mkInterval 1 5 (by norm_num)) (.atom 0)) := by
      rw [Model.satisfies_boxPlus_iff]
      intro h
      have h5 := h 5 (by rw [mem_mkInterval_iff]; norm_num)
      rw [Model.satisfies_atom_iff] at h5
      rcases h5 with ⟨_, _, hle⟩ | ⟨h01, _⟩
      · norm_num at hle
      · exact absurd h01 (by decide)
    have hA₀_1 : windowModel.Satisfies 1 (.boxPlus (mkInterval 0 2 (by norm_num)) (.atom 0)) := by
      rw [Model.satisfies_boxPlus_iff]
      intro t' ht'
      rw [mem_mkInterval_iff] at ht'
      rw [Model.satisfies_atom_iff]
      exact Or.inl ⟨rfl, by linarith, by linarith⟩
    have hA₀_0 : ¬ windowModel.Satisfies 0 (.boxPlus (mkInterval 0 2 (by norm_num)) (.atom 0)) := by
      rw [Model.satisfies_boxPlus_iff]
      intro h
      have h0 := h 0 (by rw [mem_mkInterval_iff]; norm_num)
      rw [Model.satisfies_atom_iff] at h0
      rcases h0 with ⟨_, hge, _⟩ | ⟨h01, _⟩
      · norm_num at hge
      · exact absurd h01 (by decide)
    have hAₛ_1 :
        windowModel.Satisfies 1 (.boxPlus (mkInterval (1 / 2) 2 (by norm_num)) (.atom 0)) := by
      rw [Model.satisfies_boxPlus_iff]
      intro t' ht'
      rw [mem_mkInterval_iff] at ht'
      rw [Model.satisfies_atom_iff]
      exact Or.inl ⟨rfl, by linarith, by linarith⟩
    have hAₛ_0 :
        ¬ windowModel.Satisfies 0 (.boxPlus (mkInterval (1 / 2) 2 (by norm_num)) (.atom 0)) := by
      rw [Model.satisfies_boxPlus_iff]
      intro h
      have hhalf := h (1 / 2) (by rw [mem_mkInterval_iff]; norm_num)
      rw [Model.satisfies_atom_iff] at hhalf
      rcases hhalf with ⟨_, hge, _⟩ | ⟨h01, _⟩
      · norm_num at hge
      · exact absurd h01 (by decide)
    have hBMITL₀ :
        (Formula.boxPlus (mkInterval 0 2 (by norm_num)) (.atom (0 : Fin 2))).IsBMITL := by
      rw [Formula.isBMITL_boxPlus_iff, isNonnegInterval_mkInterval_iff,
        isNonSingletonInterval_mkInterval_iff]
      exact ⟨le_rfl, by norm_num, Formula.isBMITL_atom 0⟩
    have hBMITLₛ :
        (Formula.boxPlus (mkInterval (1 / 2) 2 (by norm_num)) (.atom (0 : Fin 2))).IsBMITL := by
      rw [Formula.isBMITL_boxPlus_iff, isNonnegInterval_mkInterval_iff,
        isNonSingletonInterval_mkInterval_iff]
      exact ⟨by norm_num, by norm_num, Formula.isBMITL_atom 0⟩
    rcases Formula.exists_equiv_sinceUntil_bmitl
      ((Formula.isNegFree_boxPlus_iff _ _).mpr (Formula.isNegFree_atom 0)) hBMITL₀ with
      ⟨B₀, hB₀_eq, hB₀_mitl, hB₀_su⟩
    rcases Formula.exists_equiv_sinceUntil_bmitl
      ((Formula.isNegFree_boxPlus_iff _ _).mpr (Formula.isNegFree_atom 0)) hBMITLₛ with
      ⟨Bₛ, hBₛ_eq, hBₛ_mitl, hBₛ_su⟩
    refine ⟨hA₁, hA₂, hA₀_1, hA₀_0, hAₛ_1, hAₛ_0, ?_, ?_⟩
    · refine ⟨B₀, hB₀_eq, hB₀_mitl, hB₀_su, ?_, ?_⟩
      · exact ((Formula.equiv_iff _ _).mp hB₀_eq windowModel 1).mpr hA₀_1
      · intro h
        exact hA₀_0 (((Formula.equiv_iff _ _).mp hB₀_eq windowModel 0).mp h)
    · refine ⟨Bₛ, hBₛ_eq, hBₛ_mitl, hBₛ_su, ?_, ?_⟩
      · exact ((Formula.equiv_iff _ _).mp hBₛ_eq windowModel 1).mpr hAₛ_1
      · intro h
        exact hAₛ_0 (((Formula.equiv_iff _ _).mp hBₛ_eq windowModel 0).mp h)

end Papers.arxiv_2509_10146

end

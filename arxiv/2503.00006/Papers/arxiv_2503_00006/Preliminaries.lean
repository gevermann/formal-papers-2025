module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Classification of
   states on certain orthomodular structures", arXiv:2503.00006,
   https://arxiv.org/abs/2503.00006. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_00006/README.md.
-/

public import PaperLib.Algebra.HopfAlgebra.FourElemNonReflLeL.Basic

/-!
# Preliminaries on Implicative Involutive BE Algebras

This module formalizes the first part of Section 2 of Lavinia Corina Ciungu's preprint
*Classification of states on certain orthomodular structures* (`arXiv:2503.00006`), recalling from
`PaperLib.Algebra.HopfAlgebra.FourElemNonReflLeL.Basic` the relation $\le_L$ on involutive BE
algebras, the 4-element counterexample showing that $\le_L$ need not be reflexive in general
involutive BE algebras, and implicative BE algebras and implicative involutive BE algebras together
with their axiomatic characterizations and basic $\le_L$-properties.

## Main declarations

- `Papers.arxiv_2503_00006.leL`, `Papers.arxiv_2503_00006.le_of_leL`,
  `Papers.arxiv_2503_00006.leL_antisymm`, `Papers.arxiv_2503_00006.leL_trans`,
  `Papers.arxiv_2503_00006.FourElemNonReflLeL`,
  `Papers.arxiv_2503_00006.not_leL_self_fourElemNonReflLeL`,
  `Papers.arxiv_2503_00006.not_forall_leL_refl_fourElemNonReflLeL`: the relation
  $x \le_L y \iff x = (x \to y^*)^*$ on involutive BE algebras, its implication $x \le y$,
  antisymmetry, transitivity, and the 4-element counterexample to general reflexivity.
- `Papers.arxiv_2503_00006.ImplicativeBEAlgebra`,
  `Papers.arxiv_2503_00006.ImplicativeBEAlgebra.ext`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.ext`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.leL_refl`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.leLPartialOrder`: implicative BE
  algebras, implicative involutive BE algebras, and the partial order $\le_L$.
- `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.bCompl_imp_self`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.imp_bCompl_self`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.imp_imp_imp_self`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.imp_imp_eq`,
  `Papers.arxiv_2503_00006.InvolutiveBEAlgebra.implicative_tfae`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.leL_iff_bCompl_leL_bCompl`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.leL_of_leQ`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.leL_imp_right`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.bCompl_leL_imp`,
  `Papers.arxiv_2503_00006.ImplicativeInvolutiveBEAlgebra.oplus_leL`: axiomatic equivalences and
  $\le_L$ arithmetic in implicative involutive BE algebras.

## Source correspondence

- Lemma `\ref{qbe-10}`: proved in `PaperLib.Logic.QuantumAlgebra.BEAlgebra` (`imp_imp_self`,
  `le_cup`, `imp_bCompl_comm`, `le_bCompl_bCompl`, `bCompl_imp_comm`, `bCompl_imp_bCompl`,
  `bCompl_imp_imp`, `imp_imp_eq_bCompl_imp_bCompl_imp`, `bCompl_imp_self_eq`).
- Proposition `\ref{qbe-20}`: items (1)–(5) in `PaperLib.Logic.QuantumAlgebra.BEAlgebra`;
  item (6) in `le_of_leL`; item (7) disproved on `FourElemNonReflLeL`
  (`not_leL_self_fourElemNonReflLeL`, `not_forall_leL_refl_fourElemNonReflLeL`) and repaired on
  implicative involutive BE algebras (`ImplicativeInvolutiveBEAlgebra.leLPartialOrder`).
- Lemmas `\ref{iol-30}`, `\ref{iol-30-10}`, `\ref{iol-30-20}`:
  `ImplicativeInvolutiveBEAlgebra.bCompl_imp_self`, `imp_bCompl_self`, `imp_imp_imp_self`,
  `imp_imp_eq`, `implicative_tfae`, `leL_iff_bCompl_leL_bCompl`, `leL_of_leQ`, `leL_imp_right`,
  `bCompl_leL_imp`.

## Formalization Notes

- Proposition `\ref{qbe-20}`(7): $\le_L$ is antisymmetric and transitive on every involutive BE
  algebra, but fails reflexivity in general (witnessed by `FourElemNonReflLeL`); it is a partial
  order on every implicative involutive BE algebra
  (`ImplicativeInvolutiveBEAlgebra.leLPartialOrder`).
-/

public section

namespace Papers.arxiv_2503_00006

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

section InvolutiveBERelations

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- The relation $x \le_L y \iff x = (x \to y^*)^*$ in an involutive BE algebra. -/
abbrev leL (x y : X) : Prop :=
  InvolutiveBEAlgebra.leL x y

/-- Definitional unfolding of `leL`. -/
lemma leL_def (x y : X) : leL x y = (x = bCompl (imp x (bCompl y))) :=
  InvolutiveBEAlgebra.leL_def x y

/-- Characterization of `leL x y`. -/
lemma leL_iff (x y : X) : leL x y ↔ x = bCompl (imp x (bCompl y)) :=
  InvolutiveBEAlgebra.leL_iff x y

/-- Equivalent form $x \le_L y \iff x^* = x \to y^*$. -/
lemma leL_iff_bCompl_imp_eq (x y : X) : leL x y ↔ bCompl x = imp x (bCompl y) :=
  InvolutiveBEAlgebra.leL_iff_bCompl_imp_eq x y

/-- Equivalent form $x \le_L y \iff x^* = y \to x^*$. -/
lemma leL_iff_bCompl_eq (x y : X) : leL x y ↔ bCompl x = imp y (bCompl x) :=
  InvolutiveBEAlgebra.leL_iff_bCompl_eq x y

/-- Expressing $x \le_L y$ via $\odot$: $x \le_L y \iff x = x \odot y$. -/
lemma leL_iff_odot (x y : X) : leL x y ↔ x = odot x y :=
  InvolutiveBEAlgebra.leL_iff_odot x y

/-- The relation $x \le_L y$ implies $x \le y$ in every involutive BE algebra. -/
lemma le_of_leL {x y : X} (h : leL x y) : x ≤ y :=
  InvolutiveBEAlgebra.le_of_leL h

/-- Antisymmetry of $\le_L$ in every involutive BE algebra. -/
lemma leL_antisymm {x y : X} (hxy : leL x y) (hyx : leL y x) : x = y :=
  InvolutiveBEAlgebra.leL_antisymm hxy hyx

/-- Transitivity of $\le_L$ in every involutive BE algebra. -/
lemma leL_trans {x y z : X} (hxy : leL x y) (hyz : leL y z) : leL x z :=
  InvolutiveBEAlgebra.leL_trans hxy hyz

/-- A 4-element involutive BE algebra in which $\le_L$ fails reflexivity. -/
abbrev FourElemNonReflLeL : Type :=
  QuantumAlgebra.FourElemNonReflLeL

namespace FourElemNonReflLeL

/-- Implication table of `FourElemNonReflLeL`. -/
abbrev impTable : FourElemNonReflLeL → FourElemNonReflLeL → FourElemNonReflLeL :=
  QuantumAlgebra.FourElemNonReflLeL.impTable

/-- Evaluation of `imp` on `FourElemNonReflLeL`. -/
lemma imp_eq (x y : FourElemNonReflLeL) : imp x y = impTable x y :=
  QuantumAlgebra.FourElemNonReflLeL.imp_eq x y

/-- Evaluation of `bCompl` on `FourElemNonReflLeL`. -/
lemma bCompl_eq (x : FourElemNonReflLeL) : bCompl x = impTable x .zero :=
  QuantumAlgebra.FourElemNonReflLeL.bCompl_eq x

end FourElemNonReflLeL

/-- In `FourElemNonReflLeL`, $\le_L$ fails reflexivity at `.a`. -/
lemma not_leL_self_fourElemNonReflLeL :
    ¬ leL (QuantumAlgebra.FourElemNonReflLeL.a) (QuantumAlgebra.FourElemNonReflLeL.a) :=
  QuantumAlgebra.FourElemNonReflLeL.not_leL_self

/-- The relation $\le_L$ is not reflexive (hence not an order relation) on general involutive BE
algebras, witnessed by `FourElemNonReflLeL`. -/
theorem not_forall_leL_refl_fourElemNonReflLeL :
    ¬ ∀ x : FourElemNonReflLeL, leL x x :=
  QuantumAlgebra.FourElemNonReflLeL.not_forall_leL_refl

end InvolutiveBERelations

section ImplicativeBEAlgebras

/-- An *implicative BE algebra* is a BE algebra satisfying `(Impl)`: $(x \to y) \to x = x$. -/
class ImplicativeBEAlgebra (X : Type*) extends BEAlgebra X where
  /-- Peirce / implicative axiom `(Impl)`: $(x \to y) \to x = x$. -/
  imp_imp_eq_self (x y : X) : imp (imp x y) x = x

/-- Extensionality for `ImplicativeBEAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ImplicativeBEAlgebra.ext {X : Type*} {A B : ImplicativeBEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact BEAlgebra.ext h1 himp

/-- An *implicative involutive BE algebra* is an involutive BE algebra satisfying `(Impl)`. -/
abbrev ImplicativeInvolutiveBEAlgebra (X : Type*) : Type _ :=
  QuantumAlgebra.ImplicativeInvolutiveBEAlgebra X

namespace ImplicativeInvolutiveBEAlgebra

/-- Every `ImplicativeInvolutiveBEAlgebra` is an `ImplicativeBEAlgebra`. -/
instance toImplicativeBEAlgebra {X : Type*} [A : ImplicativeInvolutiveBEAlgebra X] :
    ImplicativeBEAlgebra X where
  imp_imp_eq_self := A.imp_imp_eq_self

/-- Extensionality for `ImplicativeInvolutiveBEAlgebra` instances on the same carrier `X`. -/
theorem ext {X : Type*} {A B : ImplicativeInvolutiveBEAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B :=
  QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.ext h1 h0 himp

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- Identity `(iG)` ($x^* \to x = x$) in an implicative involutive BE algebra. -/
lemma bCompl_imp_self (x : X) : imp (bCompl x) x = x :=
  QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.bCompl_imp_self x

/-- Dual form of `(iG)` ($x \to x^* = x^*$) in an implicative involutive BE algebra. -/
lemma imp_bCompl_self (x : X) : imp x (bCompl x) = bCompl x :=
  QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.imp_bCompl_self x

/-- Absorption-implication identity `(Iabs-i)`: $(x \to (x \to y)) \to x = x$. -/
lemma imp_imp_imp_self (x y : X) : imp (imp x (imp x y)) x = x :=
  QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.imp_imp_imp_self x y

/-- Pseudo-contraction identity `(Pimpl)`: $x \to (x \to y) = x \to y$. -/
lemma imp_imp_eq (x y : X) : imp x (imp x y) = imp x y :=
  QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.imp_imp_eq x y

/-- Reflexivity of $\le_L$ in every implicative involutive BE algebra. -/
lemma leL_refl (x : X) : leL x x :=
  QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.leL_refl x

/-- Canonical partial order induced by $\le_L$ on an implicative involutive BE algebra. -/
abbrev leLPartialOrder : PartialOrder X :=
  QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.leLPartialOrder

/-- Contraposition equivalence $x \le_L y \iff y^* \le_L x^*$ in an implicative involutive BE
algebra. -/
lemma leL_iff_bCompl_leL_bCompl (x y : X) : leL x y ↔ leL (bCompl y) (bCompl x) :=
  QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.leL_iff_bCompl_leL_bCompl x y

/-- Order comparison: $x \le_Q y$ implies $x \le_L y$ in an implicative involutive BE algebra. -/
lemma leL_of_leQ {x y : X} (h : leQ x y) : leL x y :=
  QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.leL_of_leQ h

/-- Right implication monotonicity under $\le_L$: $x \le_L y \to x$ in an implicative involutive
BE algebra. -/
lemma leL_imp_right (x y : X) : leL x (imp y x) :=
  QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.leL_imp_right x y

/-- Dual implication monotonicity under $\le_L$: $x^* \le_L x \to y$ in an implicative involutive
BE algebra. -/
lemma bCompl_leL_imp (x y : X) : leL (bCompl x) (imp x y) :=
  QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.bCompl_leL_imp x y

/-- Join property of $\oplus$ under $\le_L$: $x \le_L z$ and $y \le_L z$ imply
$x \oplus y \le_L z$. -/
lemma oplus_leL {x y z : X} (hx : leL x z) (hy : leL y z) : leL (oplus x y) z :=
  QuantumAlgebra.ImplicativeInvolutiveBEAlgebra.oplus_leL hx hy

end ImplicativeInvolutiveBEAlgebra

section InvolutiveBEAxiomEquiv

open InvolutiveBEAlgebra renaming
  SatisfiesImpl → upstreamSatisfiesImpl,
  satisfiesImpl_iff → upstream_satisfiesImpl_iff,
  toImplicativeOfSatisfiesImpl → upstream_toImplicativeOfSatisfiesImpl,
  toImplicativeOfIGAndIAbs → upstream_toImplicativeOfIGAndIAbs,
  toImplicativeOfPimplAndIAbs → upstream_toImplicativeOfPimplAndIAbs,
  implicative_iff_iG_and_iabs → upstream_implicative_iff_iG_and_iabs,
  implicative_iff_pimpl_and_iabs → upstream_implicative_iff_pimpl_and_iabs,
  implicative_tfae → upstream_implicative_tfae

/-- The implicative condition `(Impl)`: $(x \to y) \to x = x$. -/
abbrev InvolutiveBEAlgebra.SatisfiesImpl (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  upstreamSatisfiesImpl X

/-- Definitional characterization of `SatisfiesImpl`. -/
lemma InvolutiveBEAlgebra.satisfiesImpl_iff {X : Type*} [InvolutiveBEAlgebra X] :
    InvolutiveBEAlgebra.SatisfiesImpl X ↔ ∀ x y : X, imp (imp x y) x = x :=
  upstream_satisfiesImpl_iff

/-- Upgrade an `InvolutiveBEAlgebra` satisfying `(Impl)` to `ImplicativeInvolutiveBEAlgebra`. -/
abbrev InvolutiveBEAlgebra.toImplicativeOfSatisfiesImpl {X : Type*} [InvolutiveBEAlgebra X]
    (h : InvolutiveBEAlgebra.SatisfiesImpl X) : ImplicativeInvolutiveBEAlgebra X :=
  upstream_toImplicativeOfSatisfiesImpl h

/-- Construct an `ImplicativeInvolutiveBEAlgebra` from `(iG)` and `(Iabs-i)`. -/
abbrev InvolutiveBEAlgebra.toImplicativeOfIGAndIAbs {X : Type*} [InvolutiveBEAlgebra X]
    (hiG : ∀ x : X, imp (bCompl x) x = x)
    (habs : ∀ x y : X, imp (imp x (imp x y)) x = x) : ImplicativeInvolutiveBEAlgebra X :=
  upstream_toImplicativeOfIGAndIAbs hiG habs

/-- Construct an `ImplicativeInvolutiveBEAlgebra` from `(Pimpl)` and `(Iabs-i)`. -/
abbrev InvolutiveBEAlgebra.toImplicativeOfPimplAndIAbs {X : Type*} [InvolutiveBEAlgebra X]
    (hpimpl : ∀ x y : X, imp x (imp x y) = imp x y)
    (habs : ∀ x y : X, imp (imp x (imp x y)) x = x) : ImplicativeInvolutiveBEAlgebra X :=
  upstream_toImplicativeOfPimplAndIAbs hpimpl habs

/-- An involutive BE algebra is implicative if and only if `(iG)` and `(Iabs-i)` hold. -/
theorem InvolutiveBEAlgebra.implicative_iff_iG_and_iabs {X : Type*} [InvolutiveBEAlgebra X] :
    InvolutiveBEAlgebra.SatisfiesImpl X ↔
      (∀ x : X, imp (bCompl x) x = x) ∧ (∀ x y : X, imp (imp x (imp x y)) x = x) :=
  upstream_implicative_iff_iG_and_iabs

/-- An involutive BE algebra is implicative if and only if `(Pimpl)` and `(Iabs-i)` hold. -/
theorem InvolutiveBEAlgebra.implicative_iff_pimpl_and_iabs {X : Type*} [InvolutiveBEAlgebra X] :
    InvolutiveBEAlgebra.SatisfiesImpl X ↔
      (∀ x y : X, imp x (imp x y) = imp x y) ∧ (∀ x y : X, imp (imp x (imp x y)) x = x) :=
  upstream_implicative_iff_pimpl_and_iabs

/-- TFAE characterization of implicative involutive BE algebras via `(Impl)`, `(iG)` and `(Iabs-i)`,
and `(Pimpl)` and `(Iabs-i)`. -/
theorem InvolutiveBEAlgebra.implicative_tfae {X : Type*} [InvolutiveBEAlgebra X] :
    List.TFAE
      [ InvolutiveBEAlgebra.SatisfiesImpl X,
        (∀ x : X, imp (bCompl x) x = x) ∧ (∀ x y : X, imp (imp x (imp x y)) x = x),
        (∀ x y : X, imp x (imp x y) = imp x y) ∧ (∀ x y : X, imp (imp x (imp x y)) x = x) ] :=
  upstream_implicative_tfae

end InvolutiveBEAxiomEquiv

end ImplicativeBEAlgebras

end Papers.arxiv_2503_00006

end

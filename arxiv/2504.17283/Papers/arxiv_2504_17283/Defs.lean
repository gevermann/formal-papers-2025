module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Commuting degree for
   BCK-algebras", arXiv:2504.17283v1, https://arxiv.org/abs/2504.17283v1. Original paper copyright
   (c) 2025 C. Matthew Evans, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.SubtractiveBCK
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

/-!
# Definitions and Preliminaries for Commuting Degrees of BCK-Algebras

This module formalizes Section 1 (Introduction) and the core definitions and small-order algebras of
Section 2 (Preliminaries) of C. Matthew Evans, *Commuting degrees for BCK-algebras*
(`arXiv:2504.17283v1`).

## Main definitions and results

- `satisfyingTuples`, `degreeOfSatisfiability`: Definition 1.1, the degree of
  satisfiability $\mathrm{ds}(\phi, M)$ of a $k$-variable first-order formula $\phi$ in a finite
  $\mathcal{L}$-structure $M$.
- `HasFiniteSatisfiabilityGap`, `HasSomeFiniteSatisfiabilityGap`: Definition 1.2, finite
  satisfiability gap $\epsilon > 0$ of a formula $\phi$ in a first-order theory $T$.
- `bckLanguage`, `bckTheory`, `bckCommFormula`: the first-order language
  $\mathcal{L}_{\mathrm{BCK}}$ of type $(2, 0)$, the first-order theory of BCK-algebras, and the
  two-variable commutativity formula $x_1 \wedge x_2 = x_2 \wedge x_1$.
- `BCKEquiv`: BCK-algebra isomorphisms on the canonical carrier `SubtractiveBCKAlgebra`.
- `IsBoundedBCK`, `BCKIncomparable`, `BCKCommutes`, `IsPositiveImplicativeBCK`, `IsChainBCK`:
  Section 2 structural properties and basic lemmas (including `isGLB_bckMeet_of_bckCommutes`).
- `BCK2` ($\mathbf{2}$), `BCK3p` ($\mathbf{3}^{\text{p}}$), `BCK3c` ($\mathbf{3}^{\text{c}}$):
  the small BCK-algebras of Table 1, together with their commutativity,
  positive implicativity, chain properties, and the uniqueness up to isomorphism of $\mathbf{2}$
  among BCK-algebras of order $2$.
-/

public section

namespace Papers.arxiv_2504_17283

open SubtractiveBCKAlgebra FirstOrder FirstOrder.Language

/-! ## Section 1: Degree of Satisfiability and Finite Satisfiability Gap -/

/-- The finite set of $k$-tuples $(a_1, \ldots, a_k) \in M^k$ satisfying a first-order formula
$\phi(x_1, \ldots, x_k)$ in a finite $\mathcal{L}$-structure $M$ (Definition 1.1,
`Commuting_degrees.tex:115-117`). -/
noncomputable def satisfyingTuples (L : FirstOrder.Language) (M : Type*) [L.Structure M]
    [Fintype M] {k : ℕ} (φ : L.Formula (Fin k)) : Finset (Fin k → M) := by
  classical
  exact Finset.univ.filter (fun v : Fin k → M => φ.Realize v)

@[simp]
theorem mem_satisfyingTuples {L : FirstOrder.Language} {M : Type*} [L.Structure M] [Fintype M]
    {k : ℕ} {φ : L.Formula (Fin k)} {v : Fin k → M} :
    v ∈ satisfyingTuples L M φ ↔ φ.Realize v := by
  classical
  simp [satisfyingTuples]

/-- Definition 1.1 (`\label{defn:ds}`, `Commuting_degrees.tex:115-117`): The *degree of
satisfiability* $\mathrm{ds}(\phi, M) = |\{v \in M^k \mid M \models \phi(v)\}| / |M|^k$ of an
$\mathcal{L}$-formula $\phi$ in $k$ free variables in a finite $\mathcal{L}$-structure $M$. -/
noncomputable def degreeOfSatisfiability (L : FirstOrder.Language) (M : Type*) [L.Structure M]
    [Fintype M] {k : ℕ} (φ : L.Formula (Fin k)) : ℚ :=
  ((satisfyingTuples L M φ).card : ℚ) / ((Fintype.card M : ℚ) ^ k)

theorem degreeOfSatisfiability_def (L : FirstOrder.Language) (M : Type*) [L.Structure M]
    [Fintype M] {k : ℕ} (φ : L.Formula (Fin k)) :
    degreeOfSatisfiability L M φ =
      ((satisfyingTuples L M φ).card : ℚ) / ((Fintype.card M : ℚ) ^ k) := by
  unfold degreeOfSatisfiability
  rfl

theorem degreeOfSatisfiability_nonneg (L : FirstOrder.Language) (M : Type*) [L.Structure M]
    [Fintype M] {k : ℕ} (φ : L.Formula (Fin k)) :
    0 ≤ degreeOfSatisfiability L M φ := by
  unfold degreeOfSatisfiability
  exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)

theorem card_satisfyingTuples_le (L : FirstOrder.Language) (M : Type*) [L.Structure M]
    [Fintype M] {k : ℕ} (φ : L.Formula (Fin k)) :
    (satisfyingTuples L M φ).card ≤ Fintype.card M ^ k := by
  classical
  unfold satisfyingTuples
  have hle :
      (Finset.univ.filter (fun v : Fin k → M => φ.Realize v)).card ≤
        (Finset.univ : Finset (Fin k → M)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  simpa [Fintype.card_pi] using hle

theorem degreeOfSatisfiability_le_one (L : FirstOrder.Language) (M : Type*) [L.Structure M]
    [Fintype M] [Nonempty M] {k : ℕ} (φ : L.Formula (Fin k)) :
    degreeOfSatisfiability L M φ ≤ 1 := by
  unfold degreeOfSatisfiability
  have hcard : (0 : ℚ) < (Fintype.card M : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : (0 : ℚ) < (Fintype.card M : ℚ) ^ k := pow_pos hcard k
  rw [div_le_one₀ hpos]
  exact_mod_cast card_satisfyingTuples_le L M φ

theorem degreeOfSatisfiability_eq_one_iff (L : FirstOrder.Language) (M : Type*) [L.Structure M]
    [Fintype M] [Nonempty M] {k : ℕ} (φ : L.Formula (Fin k)) :
    degreeOfSatisfiability L M φ = 1 ↔ ∀ v : Fin k → M, φ.Realize v := by
  classical
  unfold degreeOfSatisfiability
  have hcard : (0 : ℚ) < (Fintype.card M : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : ((Fintype.card M : ℚ) ^ k) ≠ 0 := ne_of_gt (pow_pos hcard k)
  rw [div_eq_one_iff_eq hpos]
  norm_cast
  have huniv : Fintype.card M ^ k = (Finset.univ : Finset (Fin k → M)).card := by
    simp [Fintype.card_pi]
  rw [huniv, satisfyingTuples, Finset.card_filter_eq_iff]
  simp

/-- Definition 1.2 (`Commuting_degrees.tex:119-120`): A formula $\phi$ in $k$ free variables has
*finite satisfiability gap* $\epsilon$ in a first-order theory $T$ if $\epsilon > 0$ and for every
finite nonempty model $M$ of $T$, either $\mathrm{ds}(\phi, M) = 1$ or
$\mathrm{ds}(\phi, M) \le 1 - \epsilon$. -/
def HasFiniteSatisfiabilityGap (L : FirstOrder.Language) (T : L.Theory) {k : ℕ}
    (φ : L.Formula (Fin k)) (ε : ℚ) : Prop :=
  0 < ε ∧ ∀ (M : Type) [L.Structure M] [Fintype M] [Nonempty M] [M ⊨ T],
    degreeOfSatisfiability L M φ = 1 ∨ degreeOfSatisfiability L M φ ≤ 1 - ε

theorem hasFiniteSatisfiabilityGap_def (L : FirstOrder.Language) (T : L.Theory) {k : ℕ}
    (φ : L.Formula (Fin k)) (ε : ℚ) :
    HasFiniteSatisfiabilityGap L T φ ε =
      (0 < ε ∧ ∀ (M : Type) [L.Structure M] [Fintype M] [Nonempty M] [M ⊨ T],
        degreeOfSatisfiability L M φ = 1 ∨ degreeOfSatisfiability L M φ ≤ 1 - ε) := by
  unfold HasFiniteSatisfiabilityGap
  rfl

/-- A formula $\phi$ has *a finite satisfiability gap* in $T$ if there exists some $\epsilon > 0$
such that `HasFiniteSatisfiabilityGap L T φ ε` holds (`Commuting_degrees.tex:119-129`). -/
def HasSomeFiniteSatisfiabilityGap (L : FirstOrder.Language) (T : L.Theory) {k : ℕ}
    (φ : L.Formula (Fin k)) : Prop :=
  ∃ ε : ℚ, HasFiniteSatisfiabilityGap L T φ ε

theorem hasSomeFiniteSatisfiabilityGap_def (L : FirstOrder.Language) (T : L.Theory) {k : ℕ}
    (φ : L.Formula (Fin k)) :
    HasSomeFiniteSatisfiabilityGap L T φ = ∃ ε : ℚ, HasFiniteSatisfiabilityGap L T φ ε := by
  unfold HasSomeFiniteSatisfiabilityGap
  rfl

/-! ### First-Order Language and Theory of BCK-Algebras -/

/-- Function symbols of the type-$(2, 0)$ first-order signature of BCK-algebras: a single nullary
constant symbol `0` and a single binary operation symbol `·`
(`Commuting_degrees.tex:139-147`). -/
inductive BCKFunc : ℕ → Type
  | zero : BCKFunc 0
  | sub : BCKFunc 2
  deriving DecidableEq

/-- The first-order language $\mathcal{L}_{\mathrm{BCK}}$ of type $(2, 0)$ for BCK-algebras. -/
@[expose] def bckLanguage : FirstOrder.Language where
  Functions := BCKFunc
  Relations := fun _ => Empty

/-- Every `SubtractiveBCKAlgebra` carries a canonical `bckLanguage.Structure` instance. -/
instance instBCKLanguageStructure (A : Type*) [SubtractiveBCKAlgebra A] :
    bckLanguage.Structure A where
  funMap
    | BCKFunc.zero, _ => 0
    | BCKFunc.sub, v => bckSub (v 0) (v 1)
  RelMap r := r.elim

/-- The constant term `0` in `bckLanguage`. -/
@[expose] def bckZeroTerm {α : Type*} : bckLanguage.Term α :=
  Term.func BCKFunc.zero Fin.elim0

/-- The binary subtraction term `t₁ · t₂` in `bckLanguage`. -/
@[expose] def bckSubTerm {α : Type*} (t₁ t₂ : bckLanguage.Term α) : bckLanguage.Term α :=
  Term.func BCKFunc.sub ![t₁, t₂]

/-- The derived meet term `t₁ ∧ t₂ := t₂ · (t₂ · t₁)` in `bckLanguage`
(`Commuting_degrees.tex:151`). -/
@[expose] def bckMeetTerm {α : Type*} (t₁ t₂ : bckLanguage.Term α) : bckLanguage.Term α :=
  bckSubTerm t₂ (bckSubTerm t₂ t₁)

@[simp]
theorem realize_bckZeroTerm {A : Type*} [SubtractiveBCKAlgebra A] {α : Type*} (v : α → A) :
    (bckZeroTerm : bckLanguage.Term α).realize v = 0 := by
  rfl

@[simp]
theorem realize_bckSubTerm {A : Type*} [SubtractiveBCKAlgebra A] {α : Type*}
    (t₁ t₂ : bckLanguage.Term α) (v : α → A) :
    (bckSubTerm t₁ t₂).realize v = bckSub (t₁.realize v) (t₂.realize v) := by
  rfl

@[simp]
theorem realize_bckMeetTerm {A : Type*} [SubtractiveBCKAlgebra A] {α : Type*}
    (t₁ t₂ : bckLanguage.Term α) (v : α → A) :
    (bckMeetTerm t₁ t₂).realize v = bckMeet (t₁.realize v) (t₂.realize v) := by
  simp [bckMeetTerm, bckMeet_def]

/-- The two-variable first-order formula $\phi_{\mathrm{comm}}(x_1, x_2)$ expressing commutativity
$x_1 \wedge x_2 = x_2 \wedge x_1$ in the language of BCK-algebras
(`Commuting_degrees.tex:128-129, 194-195`). -/
def bckCommFormula : bckLanguage.Formula (Fin 2) :=
  (bckMeetTerm (Term.var 0) (Term.var 1)).equal (bckMeetTerm (Term.var 1) (Term.var 0))

@[simp]
theorem realize_bckCommFormula {A : Type*} [SubtractiveBCKAlgebra A] (v : Fin 2 → A) :
    bckCommFormula.Realize v ↔ bckMeet (v 0) (v 1) = bckMeet (v 1) (v 0) := by
  simp [bckCommFormula]

/-- First-order sentence for (BCK1):
$\forall x y z,\; ((x \cdot y) \cdot (x \cdot z)) \cdot (z \cdot y) = 0$. -/
def bckAxiom1 : bckLanguage.Sentence :=
  BoundedFormula.alls
    ((bckSubTerm
        (bckSubTerm (bckSubTerm (Term.var (Sum.inr (0 : Fin 3))) (Term.var (Sum.inr 1)))
          (bckSubTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 2))))
        (bckSubTerm (Term.var (Sum.inr 2)) (Term.var (Sum.inr 1)))).bdEqual bckZeroTerm)

/-- First-order sentence for (BCK2): $\forall x y,\; (x \cdot (x \cdot y)) \cdot y = 0$. -/
def bckAxiom2 : bckLanguage.Sentence :=
  BoundedFormula.alls
    ((bckSubTerm
        (bckSubTerm (Term.var (Sum.inr (0 : Fin 2)))
          (bckSubTerm (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))))
        (Term.var (Sum.inr 1))).bdEqual bckZeroTerm)

/-- First-order sentence for (BCK3): $\forall x,\; x \cdot x = 0$. -/
def bckAxiom3 : bckLanguage.Sentence :=
  BoundedFormula.alls
    ((bckSubTerm (Term.var (Sum.inr (0 : Fin 1))) (Term.var (Sum.inr 0))).bdEqual bckZeroTerm)

/-- First-order sentence for (BCK4): $\forall x,\; 0 \cdot x = 0$. -/
def bckAxiom4 : bckLanguage.Sentence :=
  BoundedFormula.alls
    ((bckSubTerm bckZeroTerm (Term.var (Sum.inr (0 : Fin 1)))).bdEqual bckZeroTerm)

/-- First-order sentence for (BCK5): $\forall x y,\; x \cdot y = 0 \to y \cdot x = 0 \to x = y$. -/
def bckAxiom5 : bckLanguage.Sentence :=
  BoundedFormula.alls
    (((bckSubTerm (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inr 1))).bdEqual bckZeroTerm).imp
      (((bckSubTerm (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0))).bdEqual bckZeroTerm).imp
        ((Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inr 1)))))

/-- The first-order theory $T_{\mathrm{BCK}}$ axiomatized by (BCK1)–(BCK5)
(`Commuting_degrees.tex:139-147`). -/
def bckTheory : bckLanguage.Theory :=
  {bckAxiom1, bckAxiom2, bckAxiom3, bckAxiom4, bckAxiom5}

/-- Every `SubtractiveBCKAlgebra` is a model of the first-order theory `bckTheory`. -/
instance instModelBCKTheory (A : Type*) [SubtractiveBCKAlgebra A] : A ⊨ bckTheory := by
  refine ⟨fun φ hφ => ?_⟩
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · simp [Sentence.Realize, bckAxiom1]
  · simp [Sentence.Realize, bckAxiom2]
  · simp [Sentence.Realize, bckAxiom3]
  · simp [Sentence.Realize, bckAxiom4]
  · simp only [Sentence.Realize, bckAxiom5, BoundedFormula.realize_alls,
      BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_bckSubTerm,
      realize_bckZeroTerm, Term.realize_var, Sum.elim_inr]
    intro v h1 h2
    exact bckSub_antisymm h1 h2

/-! ## Section 2: Preliminaries on BCK-Algebras -/

/-- An isomorphism of subtractive BCK-algebras (`Commuting_degrees.tex:187-188, 286, 414`). -/
structure BCKEquiv (A B : Type*) [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    extends A ≃ B where
  /-- A BCK-algebra isomorphism preserves the BCK operation `·`. -/
  map_bckSub' (x y : A) : toFun (bckSub x y) = bckSub (toFun x) (toFun y)

namespace BCKEquiv

variable {A B C : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
  [SubtractiveBCKAlgebra C]

instance instEquivLike : EquivLike (BCKEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂
    congr
    exact Equiv.ext (congrFun h)

@[ext]
theorem ext {e₁ e₂ : BCKEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp]
theorem map_bckSub (e : BCKEquiv A B) (x y : A) :
    e (bckSub x y) = bckSub (e x) (e y) :=
  e.map_bckSub' x y

@[simp]
theorem map_zero (e : BCKEquiv A B) : e (0 : A) = (0 : B) := by
  have h := e.map_bckSub 0 0
  rw [bckSub_self, bckSub_self] at h
  exact h

/-- Coercion of a `BCKEquiv` to a `BCKHom`. -/
@[expose] def toBCKHom (e : BCKEquiv A B) : BCKHom A B where
  toFun := e
  map_zero' := e.map_zero
  map_bckSub' := e.map_bckSub

@[simp]
theorem toBCKHom_apply (e : BCKEquiv A B) (x : A) : e.toBCKHom x = e x := by
  rfl

@[simp]
theorem map_bckMeet (e : BCKEquiv A B) (x y : A) :
    e (bckMeet x y) = bckMeet (e x) (e y) := by
  simp [bckMeet_def]

@[simp]
theorem map_le_iff (e : BCKEquiv A B) {x y : A} :
    e x ≤ e y ↔ x ≤ y := by
  rw [le_iff_bckSub_eq_zero, le_iff_bckSub_eq_zero, ← e.map_bckSub, ← e.map_zero]
  exact EquivLike.apply_eq_iff_eq e

@[simp]
theorem apply_eq_zero_iff (e : BCKEquiv A B) {x : A} :
    e x = 0 ↔ x = 0 := by
  rw [← e.map_zero]
  exact EquivLike.apply_eq_iff_eq e

/-- Identity isomorphism of a BCK-algebra. -/
@[expose] def refl (X : Type*) [SubtractiveBCKAlgebra X] : BCKEquiv X X where
  toEquiv := Equiv.refl X
  map_bckSub' _ _ := rfl

@[simp]
theorem refl_apply (x : A) : refl A x = x := by
  rfl

/-- Inverse of a BCK-algebra isomorphism. -/
@[expose] def symm (e : BCKEquiv A B) : BCKEquiv B A where
  toEquiv := e.toEquiv.symm
  map_bckSub' x y := by
    apply EquivLike.injective e
    dsimp
    rw [e.map_bckSub]
    have h : ∀ z, e (e.toEquiv.symm z) = z := e.toEquiv.apply_symm_apply
    rw [h, h, h]

@[simp]
theorem symm_apply_apply (e : BCKEquiv A B) (x : A) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

@[simp]
theorem apply_symm_apply (e : BCKEquiv A B) (y : B) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

/-- Composition of BCK-algebra isomorphisms. -/
@[expose] def trans (e₁ : BCKEquiv A B) (e₂ : BCKEquiv B C) : BCKEquiv A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_bckSub' x y := by
    change e₂ (e₁ (bckSub x y)) = bckSub (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_bckSub, e₂.map_bckSub]

@[simp]
theorem trans_apply (e₁ : BCKEquiv A B) (e₂ : BCKEquiv B C) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by
  rfl

theorem isCommutative_iff (e : BCKEquiv A B) :
    IsCommutative A ↔ IsCommutative B := by
  rw [SubtractiveBCKAlgebra.isCommutative_iff, SubtractiveBCKAlgebra.isCommutative_iff]
  constructor
  · intro h x y
    have hxy := congrArg e (h (e.symm x) (e.symm y))
    simpa [map_bckMeet] using hxy
  · intro h x y
    apply EquivLike.injective e
    simpa [map_bckMeet] using h (e x) (e y)

end BCKEquiv

/-- A BCK-algebra $\mathbf{A}$ is *bounded* if there exists an element $\top \in \mathbf{A}$ such
that $x \cdot \top = 0$ for all $x \in \mathbf{A}$ (`Commuting_degrees.tex:149-150`). -/
def IsBoundedBCK (A : Type*) [SubtractiveBCKAlgebra A] : Prop :=
  ∃ top : A, ∀ x : A, bckSub x top = 0

theorem isBoundedBCK_def (A : Type*) [SubtractiveBCKAlgebra A] :
    IsBoundedBCK A = ∃ top : A, ∀ x : A, bckSub x top = 0 := by
  unfold IsBoundedBCK
  rfl

@[simp]
theorem isBoundedBCK_iff {A : Type*} [SubtractiveBCKAlgebra A] :
    IsBoundedBCK A ↔ ∃ top : A, ∀ x : A, x ≤ top := by
  simp [IsBoundedBCK, le_iff_bckSub_eq_zero]

/-- Two elements $a, b \in \mathbf{A}$ are *incomparable* ($a \perp b$) if $\neg(a \le b)$ and
$\neg(b \le a)$ (`Commuting_degrees.tex:150`). -/
def BCKIncomparable {A : Type*} [SubtractiveBCKAlgebra A] (a b : A) : Prop :=
  ¬(a ≤ b) ∧ ¬(b ≤ a)

theorem bckIncomparable_def {A : Type*} [SubtractiveBCKAlgebra A] (a b : A) :
    BCKIncomparable a b = (¬(a ≤ b) ∧ ¬(b ≤ a)) := by
  unfold BCKIncomparable
  rfl

@[simp]
theorem bckIncomparable_iff_bckSub_ne_zero {A : Type*} [SubtractiveBCKAlgebra A] {a b : A} :
    BCKIncomparable a b ↔ bckSub a b ≠ 0 ∧ bckSub b a ≠ 0 := by
  simp [BCKIncomparable, le_iff_bckSub_eq_zero]

/-- By (BCK5), if $a \perp b$, then $a \cdot b \ne 0$ or $b \cdot a \ne 0$ (in fact both are
non-zero; `Commuting_degrees.tex:150`). -/
theorem bckSub_ne_zero_or_of_bckIncomparable {A : Type*} [SubtractiveBCKAlgebra A] {a b : A}
    (h : BCKIncomparable a b) : bckSub a b ≠ 0 ∨ bckSub b a ≠ 0 :=
  Or.inl (bckIncomparable_iff_bckSub_ne_zero.mp h).1

/-- Two elements $x, y \in \mathbf{A}$ *commute* if $x \wedge y = y \wedge x$, where
$x \wedge y = y \cdot (y \cdot x)$ (`Commuting_degrees.tex:151`). -/
def BCKCommutes {A : Type*} [SubtractiveBCKAlgebra A] (x y : A) : Prop :=
  bckMeet x y = bckMeet y x

theorem bckCommutes_def {A : Type*} [SubtractiveBCKAlgebra A] (x y : A) :
    BCKCommutes x y = (bckMeet x y = bckMeet y x) := by
  unfold BCKCommutes
  rfl

@[simp]
theorem bckCommutes_iff {A : Type*} [SubtractiveBCKAlgebra A] {x y : A} :
    BCKCommutes x y ↔ bckMeet x y = bckMeet y x := by
  unfold BCKCommutes
  rfl

theorem bckCommutes_self {A : Type*} [SubtractiveBCKAlgebra A] (x : A) :
    BCKCommutes x x := by
  simp

theorem bckCommutes_zero_right {A : Type*} [SubtractiveBCKAlgebra A] (x : A) :
    BCKCommutes x 0 := by
  simp [BCKCommutes]

theorem bckCommutes_zero_left {A : Type*} [SubtractiveBCKAlgebra A] (x : A) :
    BCKCommutes 0 x := by
  simp [BCKCommutes]

theorem bckCommutes_symm {A : Type*} [SubtractiveBCKAlgebra A] {x y : A}
    (h : BCKCommutes x y) : BCKCommutes y x :=
  h.symm

theorem bckCommutes_comm {A : Type*} [SubtractiveBCKAlgebra A] (x y : A) :
    BCKCommutes x y ↔ BCKCommutes y x :=
  ⟨bckCommutes_symm, bckCommutes_symm⟩

/-- If $x \wedge y = y \wedge x$ and every common lower bound $z \le x, y$ commutes with $x$
(in particular, whenever $\mathbf{A}$ is commutative), then $x \wedge y$ is the greatest lower
bound of $x$ and $y$ in the BCK partial order (`Commuting_degrees.tex:151`). -/
theorem isGLB_bckMeet_of_bckCommutes {A : Type*} [SubtractiveBCKAlgebra A] {x y : A}
    (h : BCKCommutes x y) (hzcomm : ∀ z : A, z ≤ x → z ≤ y → BCKCommutes z x) :
    @IsGLB A (SubtractiveBCKAlgebra.toPartialOrder A).toLE {x, y} (bckMeet x y) := by
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with hax | hay
    · rw [hax]; exact bckMeet_le_left x y
    · rw [hay]; exact bckMeet_le_right x y
  · intro z hz
    have hzx : z ≤ x := hz (by simp)
    have hzy : z ≤ y := hz (by simp)
    have hz1 : bckMeet z x = z := by
      rw [bckCommutes_iff.mp (hzcomm z hzx hzy)]
      exact bckMeet_eq_right_of_le hzx
    have hle : bckMeet z x ≤ bckMeet y x := by
      rw [bckMeet_def, bckMeet_def]
      exact bckSub_anti_left (bckSub_anti_left hzy x) x
    rw [hz1, ← bckCommutes_iff.mp h] at hle
    exact hle

/-- In any commutative BCK-algebra, $x \wedge y$ is the greatest lower bound of $x$ and $y$
(`Commuting_degrees.tex:151`). -/
theorem isGLB_bckMeet_of_isCommutative {A : Type*} [SubtractiveBCKAlgebra A]
    (hA : IsCommutative A) (x y : A) :
    @IsGLB A (SubtractiveBCKAlgebra.toPartialOrder A).toLE {x, y} (bckMeet x y) :=
  (SubtractiveBCKAlgebra.isCommutative_iff_forall_isGLB A).mp hA x y

/-- Four-element Y-poset BCK-algebra $\{0 < 1 < a,\ 0 < 1 < b\}$ with $a \perp b$ and poset
subtraction ($u \cdot v = 0$ if $u \le v$, else $u$), serving as a counterexample to the
unqualified pointwise claim in `Commuting_degrees.tex:151` (`arXiv:2504.17283v1`) that
$x \wedge y = y \wedge x$ implies $x \wedge y = \inf\{x, y\}$. -/
inductive CounterexampleYBCK : Type
  | e0 : CounterexampleYBCK
  | e1 : CounterexampleYBCK
  | ea : CounterexampleYBCK
  | eb : CounterexampleYBCK
  deriving DecidableEq, Repr

namespace CounterexampleYBCK

instance instFintype : Fintype CounterexampleYBCK where
  elems := {.e0, .e1, .ea, .eb}
  complete x := by cases x <;> decide

instance instZero : Zero CounterexampleYBCK := ⟨.e0⟩

/-- Order relation on the 4-element Y-poset: $0 < 1 < a$, $0 < 1 < b$, with $a \perp b$. -/
@[expose] def leBool : CounterexampleYBCK → CounterexampleYBCK → Bool
  | .e0, _ => true
  | .e1, .e0 => false
  | .e1, _ => true
  | .ea, .ea => true
  | .ea, _ => false
  | .eb, .eb => true
  | .eb, _ => false

/-- Poset BCK-subtraction on the 4-element Y-poset: $u \cdot v = 0$ if $u \le v$, else $u$. -/
@[expose] def sub (u v : CounterexampleYBCK) : CounterexampleYBCK :=
  if leBool u v then .e0 else u

instance instSubtractiveBCKAlgebra : SubtractiveBCKAlgebra CounterexampleYBCK where
  bckSub := sub
  le u v := leBool u v = true
  bckSub_trans := by decide
  bckSub_bckSub_self := by decide
  bckSub_self := by decide
  zero_bckSub := by decide
  bckSub_antisymm := by decide
  le_iff_bckSub_eq_zero := by decide

end CounterexampleYBCK

/-- Counterexample to the literal pointwise claim in `Commuting_degrees.tex:151`
(`arXiv:2504.17283v1`, "if $x \wedge y = y \wedge x$, then $x \wedge y$ is the greatest lower
bound"): in the 4-element Y-poset BCK-algebra `CounterexampleYBCK`, the elements $a$ and $b$
commute ($a \wedge b = 0 = b \wedge a$), yet $a \wedge b = 0$ is not the greatest lower bound of
$\{a, b\}$ because $1 \le a$, $1 \le b$, and $1 \not\le 0$. See `README.md#formalization-notes`. -/
theorem counterexample_bckCommutes_not_isGLB :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (x y : A),
      BCKCommutes x y ∧
      ¬@IsGLB A (SubtractiveBCKAlgebra.toPartialOrder A).toLE {x, y} (bckMeet x y) := by
  refine ⟨CounterexampleYBCK, inferInstance, .ea, .eb, ?_, ?_⟩
  · rw [bckCommutes_iff]
    decide
  · intro hglb
    have h1_lb : CounterexampleYBCK.e1 ∈
        @lowerBounds CounterexampleYBCK
          (SubtractiveBCKAlgebra.toPartialOrder CounterexampleYBCK).toLE
          {.ea, .eb} := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;>
        exact (le_iff_bckSub_eq_zero _ _).mpr rfl
    have h1_le : CounterexampleYBCK.e1 ≤ bckMeet CounterexampleYBCK.ea CounterexampleYBCK.eb :=
      hglb.2 h1_lb
    have hsub0 : bckSub CounterexampleYBCK.e1
        (bckMeet CounterexampleYBCK.ea CounterexampleYBCK.eb) = 0 :=
      (le_iff_bckSub_eq_zero _ _).mp h1_le
    have hnot : bckSub CounterexampleYBCK.e1
        (bckMeet CounterexampleYBCK.ea CounterexampleYBCK.eb) ≠ 0 := by
      decide
    exact hnot hsub0

/-- A BCK-algebra $\mathbf{A}$ is *positive implicative* if $x \cdot y = (x \cdot y) \cdot y$ for
all $x, y \in \mathbf{A}$ (`Commuting_degrees.tex:187`). -/
def IsPositiveImplicativeBCK (A : Type*) [SubtractiveBCKAlgebra A] : Prop :=
  ∀ x y : A, bckSub x y = bckSub (bckSub x y) y

theorem isPositiveImplicativeBCK_def (A : Type*) [SubtractiveBCKAlgebra A] :
    IsPositiveImplicativeBCK A = ∀ x y : A, bckSub x y = bckSub (bckSub x y) y := by
  unfold IsPositiveImplicativeBCK
  rfl

@[simp]
theorem isPositiveImplicativeBCK_iff {A : Type*} [SubtractiveBCKAlgebra A] :
    IsPositiveImplicativeBCK A ↔ ∀ x y : A, bckSub x y = bckSub (bckSub x y) y := by
  unfold IsPositiveImplicativeBCK
  rfl

/-- A BCK-algebra $\mathbf{A}$ is a *chain* (linearly ordered) if every pair of elements is
comparable under the BCK order (`Commuting_degrees.tex:187, 274, 307`). -/
def IsChainBCK (A : Type*) [SubtractiveBCKAlgebra A] : Prop :=
  ∀ x y : A, x ≤ y ∨ y ≤ x

theorem isChainBCK_def (A : Type*) [SubtractiveBCKAlgebra A] :
    IsChainBCK A = ∀ x y : A, x ≤ y ∨ y ≤ x := by
  unfold IsChainBCK
  rfl

@[simp]
theorem isChainBCK_iff {A : Type*} [SubtractiveBCKAlgebra A] :
    IsChainBCK A ↔ ∀ x y : A, x ≤ y ∨ y ≤ x := by
  unfold IsChainBCK
  rfl

/-! ## Table 1: The Small BCK-Algebras $\mathbf{2}$, $\mathbf{3}^{\text{p}}$, and
$\mathbf{3}^{\text{c}}$ -/

/-- The 2-element BCK-algebra $\mathbf{2}$ of Table 1 (`\label{tab:algs}`,
`Commuting_degrees.tex:166-170`). -/
inductive BCK2 : Type
  | e0 : BCK2
  | e1 : BCK2
  deriving DecidableEq, Repr

namespace BCK2

instance instFintype : Fintype BCK2 where
  elems := {.e0, .e1}
  complete x := by cases x <;> decide

instance instZero : Zero BCK2 := ⟨.e0⟩

/-- Operation table for $\mathbf{2}$: $x \cdot y = 0$ if $x \le y$, and $1 \cdot 0 = 1$. -/
@[expose] def sub : BCK2 → BCK2 → BCK2
  | .e0, _ => .e0
  | .e1, .e0 => .e1
  | .e1, .e1 => .e0

instance instSubtractiveBCKAlgebra : SubtractiveBCKAlgebra BCK2 where
  bckSub := sub
  le x y := sub x y = .e0
  bckSub_trans := by decide
  bckSub_bckSub_self := by decide
  bckSub_self := by decide
  zero_bckSub := by decide
  bckSub_antisymm := by decide
  le_iff_bckSub_eq_zero _ _ := Iff.rfl

/-- Canonical equivalence between `BCK2` and `Fin 2`. -/
@[expose] def equivFin2 : BCK2 ≃ Fin 2 where
  toFun
    | .e0 => 0
    | .e1 => 1
  invFun
    | ⟨0, _⟩ => .e0
    | ⟨1, _⟩ => .e1
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨_ | _ | n, hn⟩
    · rfl
    · rfl
    · omega

end BCK2

@[simp]
theorem card_bck2 : Fintype.card BCK2 = 2 := by
  rfl

theorem isCommutative_bck2 : IsCommutative BCK2 := by
  rw [SubtractiveBCKAlgebra.isCommutative_iff]
  decide

theorem isPositiveImplicative_bck2 : IsPositiveImplicativeBCK BCK2 := by
  rw [isPositiveImplicativeBCK_iff]
  decide

theorem isChain_bck2 : IsChainBCK BCK2 := by
  rw [isChainBCK_iff]
  intro x y
  simp only [le_iff_bckSub_eq_zero]
  cases x <;> cases y <;> decide

/-- In any BCK-algebra, if $a \ne 0$, then $a \cdot a = 0$, $0 \cdot a = 0$, $0 \cdot 0 = 0$, and
$a \cdot 0 = a$. Thus $\mathbf{2}$ is the unique (up to isomorphism) BCK-algebra of order $2$, and
every BCK-algebra of order $2$ is commutative (`Commuting_degrees.tex:187`). -/
theorem nonempty_bckEquiv_bck2_of_card_eq_two (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    (hcard : Fintype.card A = 2) : Nonempty (BCKEquiv A BCK2) := by
  classical
  have h1 : 1 < Fintype.card A := by omega
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨a, ha⟩ : ∃ a : A, a ≠ 0 := exists_ne 0
  have huniv : (Finset.univ : Finset A) = {0, a} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard, Finset.card_pair ha.symm]
  have hmem : ∀ x : A, x = 0 ∨ x = a := by
    intro x
    have hx : x ∈ ({0, a} : Finset A) := huniv ▸ Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  refine ⟨{
    toFun := fun x => if x = 0 then .e0 else .e1
    invFun := fun i => match i with | .e0 => 0 | .e1 => a
    left_inv := fun x => by
      rcases hmem x with rfl | rfl
      · simp
      · simp [ha]
    right_inv := fun i => by
      cases i
      · simp
      · simp [ha]
    map_bckSub' := fun x y => by
      rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl
      · simp; rfl
      · simp; rfl
      · simp [ha]; rfl
      · simp; rfl
  }⟩

theorem isCommutative_of_card_eq_two (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    (hcard : Fintype.card A = 2) : IsCommutative A := by
  obtain ⟨e⟩ := nonempty_bckEquiv_bck2_of_card_eq_two A hcard
  exact e.isCommutative_iff.mpr isCommutative_bck2

/-- The 3-element positive implicative non-commutative BCK-algebra $\mathbf{3}^{\text{p}}$ of
Table 1 (`\label{tab:algs}`, `Commuting_degrees.tex:172-177, 187-188`). -/
inductive BCK3p : Type
  | e0 : BCK3p
  | e1 : BCK3p
  | e2 : BCK3p
  deriving DecidableEq, Repr

namespace BCK3p

instance instFintype : Fintype BCK3p where
  elems := {.e0, .e1, .e2}
  complete x := by cases x <;> decide

instance instZero : Zero BCK3p := ⟨.e0⟩

/-- Cayley table of $\mathbf{3}^{\text{p}}$ from Table 1 (`Commuting_degrees.tex:172-177`). -/
@[expose] def sub : BCK3p → BCK3p → BCK3p
  | .e0, _ => .e0
  | .e1, .e0 => .e1
  | .e1, .e1 => .e0
  | .e1, .e2 => .e0
  | .e2, .e0 => .e2
  | .e2, .e1 => .e2
  | .e2, .e2 => .e0

instance instSubtractiveBCKAlgebra : SubtractiveBCKAlgebra BCK3p where
  bckSub := sub
  le x y := sub x y = .e0
  bckSub_trans := by decide
  bckSub_bckSub_self := by decide
  bckSub_self := by decide
  zero_bckSub := by decide
  bckSub_antisymm := by decide
  le_iff_bckSub_eq_zero _ _ := Iff.rfl

@[simp]
theorem card : Fintype.card BCK3p = 3 := by
  rfl

theorem not_isCommutative : ¬IsCommutative BCK3p := by
  rw [SubtractiveBCKAlgebra.isCommutative_iff]
  decide

theorem isPositiveImplicative : IsPositiveImplicativeBCK BCK3p := by
  rw [isPositiveImplicativeBCK_iff]
  decide

theorem isChain : IsChainBCK BCK3p := by
  rw [isChainBCK_iff]
  intro x y
  simp only [le_iff_bckSub_eq_zero]
  cases x <;> cases y <;> decide

end BCK3p

/-- The 3-element commutative BCK-algebra $\mathbf{3}^{\text{c}}$ of Table 1 (`\label{tab:algs}`,
`Commuting_degrees.tex:179-188`). -/
inductive BCK3c : Type
  | e0 : BCK3c
  | e1 : BCK3c
  | e2 : BCK3c
  deriving DecidableEq, Repr

namespace BCK3c

instance instFintype : Fintype BCK3c where
  elems := {.e0, .e1, .e2}
  complete x := by cases x <;> decide

instance instZero : Zero BCK3c := ⟨.e0⟩

/-- Cayley table of $\mathbf{3}^{\text{c}}$ from Table 1 (`Commuting_degrees.tex:179-184`). -/
@[expose] def sub : BCK3c → BCK3c → BCK3c
  | .e0, _ => .e0
  | .e1, .e0 => .e1
  | .e1, .e1 => .e0
  | .e1, .e2 => .e0
  | .e2, .e0 => .e2
  | .e2, .e1 => .e1
  | .e2, .e2 => .e0

instance instSubtractiveBCKAlgebra : SubtractiveBCKAlgebra BCK3c where
  bckSub := sub
  le x y := sub x y = .e0
  bckSub_trans := by decide
  bckSub_bckSub_self := by decide
  bckSub_self := by decide
  zero_bckSub := by decide
  bckSub_antisymm := by decide
  le_iff_bckSub_eq_zero _ _ := Iff.rfl

@[simp]
theorem card : Fintype.card BCK3c = 3 := by
  rfl

theorem isCommutative : IsCommutative BCK3c := by
  rw [SubtractiveBCKAlgebra.isCommutative_iff]
  decide

theorem not_isPositiveImplicative : ¬IsPositiveImplicativeBCK BCK3c := by
  rw [isPositiveImplicativeBCK_iff]
  decide

theorem isChain : IsChainBCK BCK3c := by
  rw [isChainBCK_iff]
  intro x y
  simp only [le_iff_bckSub_eq_zero]
  cases x <;> cases y <;> decide

end BCK3c

end Papers.arxiv_2504_17283

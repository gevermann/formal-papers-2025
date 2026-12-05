module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chan, "Internalizing Extensions in
   Lattices of Type Theories", arXiv:2510.26839, https://arxiv.org/abs/2510.26839. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Basic
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Defs.LinearOrder

import Mathlib.Tactic.SplitIfs

/-!
# Dependent Calculus of Indistinguishability (DCOI) Core System

This module formalizes a deep-embedded core calculus for the Dependent Calculus of
Indistinguishability (DCOI) parameterized over an arbitrary meet-semilattice `(L, ≤, ⊓)`
(`SemilatticeInf L`), matching Section 3 (`\label{sec:dcoi}`, `main.tex:566-752`) of
Jonathan Chan, *"Internalizing Extensions in Lattices of Type Theories"* (`arXiv:2510.26839`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2510_26839.DcoiTerm`: level-annotated dependent term syntax with de Bruijn
  indices (`shift`, `subst`) and an extension constant type `Const`.
* `Papers.arxiv_2510_26839.ExtEnv`: level-indexed constants, value predicates, and extra
  definitional equalities (supporting both pure base DCOI and Section 4 extensions).
* `Papers.arxiv_2510_26839.AbsurdMode`: selects unrestricted DCOI falsehood elimination
  (`main.tex:700-707`), same-level elimination (`main.tex:825-826`), or value-restricted
  elimination (`main.tex:827-832`).
* `Papers.arxiv_2510_26839.Indist`: observer-indexed indistinguishability (`Γ ⊢ a =^{ℓ₀} b`)
  implementing `I-app-indist` and `I-app-dist` (`main.tex:647-661`).
* `Papers.arxiv_2510_26839.HasType`: level-annotated typing judgment (`Γ ⊢ a :^ℓ A`) with
  `refl` (`main.tex:680-684`), `absurd` (`main.tex:700-707`), dependent functions, and
  conversion.
* `Papers.arxiv_2510_26839.TwoLevel`, `Papers.arxiv_2510_26839.ThreeLevel`: the concrete
  dependency chains `L < H` (`main.tex:580`) and `L < H < S` (`main.tex:624`).

## Main results

* `Papers.arxiv_2510_26839.hasType_subsumption`: admissibility of subsumption
  (`main.tex:730-734`).
* `Papers.arxiv_2510_26839.indist_downgrade`,
  `Papers.arxiv_2510_26839.refl_propEq_downgrade`: admissibility of downgrading for
  indistinguishability and reflexivity equalities (`main.tex:736-740`).
* `Papers.arxiv_2510_26839.indist_sound_erase`,
  `Papers.arxiv_2510_26839.indist_downgrade_not_converse`: level-erasure soundness and proof
  that the converse of downgrading fails (`main.tex:1060-1061`).
* `Papers.arxiv_2510_26839.hasType_sound_at_level`,
  `Papers.arxiv_2510_26839.base_dcoi_consistent`: level-filtered semantic soundness and
  logical consistency of base DCOI (`main.tex:569-571`).
* `Papers.arxiv_2510_26839.constFn_hasType`, `Papers.arxiv_2510_26839.high_var_not_low`,
  `Papers.arxiv_2510_26839.constFn_indist_low`, `Papers.arxiv_2510_26839.constFn_refl_low`,
  `Papers.arxiv_2510_26839.relativeRelevance_hasType`: worked typing and indistinguishability
  examples from Section 3 (`main.tex:578-598, 628-636, 666-677`).
-/

public section

namespace Papers.arxiv_2510_26839

universe u v

/-! ### Syntax, shifting, and capture-avoiding de Bruijn substitution -/

/-- Deep-embedded terms and types of the core DCOI calculus parameterized by a dependency
semilattice `L` and an extension constant alphabet `Const` (`main.tex:568-752`). -/
inductive DcoiTerm (L : Type u) (Const : Type v) : Type (max u v) where
  /-- De Bruijn variable index. -/
  | var (x : ℕ) : DcoiTerm L Const
  /-- Predicative type universe `Type_i`. -/
  | sort (i : ℕ) : DcoiTerm L Const
  /-- Universe of propositions `Prop`. -/
  | prop : DcoiTerm L Const
  /-- Empty proposition `⊥`. -/
  | bot : DcoiTerm L Const
  /-- Natural numbers type `Nat`. -/
  | nat : DcoiTerm L Const
  /-- Zero natural number `0`. -/
  | zero : DcoiTerm L Const
  /-- Successor `n + 1`. -/
  | succ (n : DcoiTerm L Const) : DcoiTerm L Const
  /-- Polymorphic list type `List A`. -/
  | list (A : DcoiTerm L Const) : DcoiTerm L Const
  /-- Empty list `nil A`. -/
  | nil (A : DcoiTerm L Const) : DcoiTerm L Const
  /-- List constructor `cons A x xs`. -/
  | cons (A x xs : DcoiTerm L Const) : DcoiTerm L Const
  /-- Level-annotated dependent function type `Π (x :^ℓ A). B`. -/
  | pi (ℓ : L) (A B : DcoiTerm L Const) : DcoiTerm L Const
  /-- Level-annotated abstraction `λ x^ℓ. t`. -/
  | lam (ℓ : L) (t : DcoiTerm L Const) : DcoiTerm L Const
  /-- Level-annotated application `f a^ℓ`. -/
  | app (ℓ : L) (f a : DcoiTerm L Const) : DcoiTerm L Const
  /-- Observer-indexed propositional equality `a ≡^{ℓ₀} b` (`main.tex:671-677`). -/
  | eqTy (ℓ₀ : L) (a b : DcoiTerm L Const) : DcoiTerm L Const
  /-- Reflexivity witness `refl` (`main.tex:680-684`). -/
  | refl : DcoiTerm L Const
  /-- Falsehood eliminator `absurd b` (`main.tex:696-707`). -/
  | absurd (b : DcoiTerm L Const) : DcoiTerm L Const
  /-- Extension or library constant (`main.tex:761-769`). -/
  | const (c : Const) : DcoiTerm L Const
  deriving DecidableEq

/-- Shift free de Bruijn indices `≥ c` upward by `d`. -/
def DcoiTerm.shift {L : Type u} {Const : Type v} (d : ℕ) :
    ℕ → DcoiTerm L Const → DcoiTerm L Const
  | c, .var x => if c ≤ x then .var (x + d) else .var x
  | _, .sort i => .sort i
  | _, .prop => .prop
  | _, .bot => .bot
  | _, .nat => .nat
  | _, .zero => .zero
  | c, .succ n => .succ (n.shift d c)
  | c, .list A => .list (A.shift d c)
  | c, .nil A => .nil (A.shift d c)
  | c, .cons A x xs => .cons (A.shift d c) (x.shift d c) (xs.shift d c)
  | c, .pi ℓ A B => .pi ℓ (A.shift d c) (B.shift d (c + 1))
  | c, .lam ℓ t => .lam ℓ (t.shift d (c + 1))
  | c, .app ℓ f a => .app ℓ (f.shift d c) (a.shift d c)
  | c, .eqTy ℓ₀ a b => .eqTy ℓ₀ (a.shift d c) (b.shift d c)
  | _, .refl => .refl
  | c, .absurd b => .absurd (b.shift d c)
  | _, .const c₀ => .const c₀

/-- Capture-avoiding de Bruijn substitution `t.subst k s` (`t[k := s]`), shifting free
variables above `k` down by `1`. -/
def DcoiTerm.subst {L : Type u} {Const : Type v} :
    DcoiTerm L Const → ℕ → DcoiTerm L Const → DcoiTerm L Const
  | .var x, k, s =>
      if x = k then s else if k < x then .var (x - 1) else .var x
  | .sort i, _, _ => .sort i
  | .prop, _, _ => .prop
  | .bot, _, _ => .bot
  | .nat, _, _ => .nat
  | .zero, _, _ => .zero
  | .succ n, k, s => .succ (n.subst k s)
  | .list A, k, s => .list (A.subst k s)
  | .nil A, k, s => .nil (A.subst k s)
  | .cons A x xs, k, s => .cons (A.subst k s) (x.subst k s) (xs.subst k s)
  | .pi ℓ A B, k, s => .pi ℓ (A.subst k s) (B.subst (k + 1) (s.shift 1 0))
  | .lam ℓ t, k, s => .lam ℓ (t.subst (k + 1) (s.shift 1 0))
  | .app ℓ f a, k, s => .app ℓ (f.subst k s) (a.subst k s)
  | .eqTy ℓ₀ a b, k, s => .eqTy ℓ₀ (a.subst k s) (b.subst k s)
  | .refl, _, _ => .refl
  | .absurd b, k, s => .absurd (b.subst k s)
  | .const c₀, _, _ => .const c₀

/-- Non-dependent function arrow `A^ℓ → B` (shifting `B` past the unused binder). -/
def DcoiTerm.arrow {L : Type u} {Const : Type v} (ℓ : L)
    (A B : DcoiTerm L Const) : DcoiTerm L Const :=
  .pi ℓ A (B.shift 1 0)

private lemma DcoiTerm.subst_shift_cancel {L : Type u} {Const : Type v}
    (t : DcoiTerm L Const) :
    ∀ (k : ℕ) (s : DcoiTerm L Const), (t.shift 1 k).subst k s = t := by
  induction t with
  | var x =>
      intro k s
      simp only [DcoiTerm.shift]
      split_ifs with hkx
      · simp only [DcoiTerm.subst]
        have hne : x + 1 ≠ k := by omega
        have hlt : k < x + 1 := by omega
        simp [hne, hlt]
      · simp only [DcoiTerm.subst]
        have hne : x ≠ k := by omega
        have hnlt : ¬ (k < x) := by omega
        simp [hne, hnlt]
  | succ _ ih => intro k s; simp only [DcoiTerm.shift, DcoiTerm.subst, ih]
  | list _ ih => intro k s; simp only [DcoiTerm.shift, DcoiTerm.subst, ih]
  | nil _ ih => intro k s; simp only [DcoiTerm.shift, DcoiTerm.subst, ih]
  | cons _ _ _ ih₁ ih₂ ih₃ =>
      intro k s; simp only [DcoiTerm.shift, DcoiTerm.subst, ih₁, ih₂, ih₃]
  | pi _ _ _ ih₁ ih₂ =>
      intro k s; simp only [DcoiTerm.shift, DcoiTerm.subst, ih₁, ih₂]
  | lam _ _ ih =>
      intro k s; simp only [DcoiTerm.shift, DcoiTerm.subst, ih]
  | app _ _ _ ih₁ ih₂ =>
      intro k s; simp only [DcoiTerm.shift, DcoiTerm.subst, ih₁, ih₂]
  | eqTy _ _ _ ih₁ ih₂ =>
      intro k s; simp only [DcoiTerm.shift, DcoiTerm.subst, ih₁, ih₂]
  | absurd _ ih => intro k s; simp only [DcoiTerm.shift, DcoiTerm.subst, ih]
  | _ => intro _ _; rfl

/-- Typing context assigning a dependency level and type to each de Bruijn variable
(`main.tex:572-576`). -/
abbrev DcoiCtx (L : Type u) (Const : Type v) :=
  List (L × DcoiTerm L Const)

/-- Look up variable `x` in context `Γ`, shifting its type into the current scope. -/
def DcoiCtx.lookup {L : Type u} {Const : Type v} :
    DcoiCtx L Const → ℕ → Option (L × DcoiTerm L Const)
  | [], _ => none
  | (ℓ, A) :: _, 0 => some (ℓ, A.shift 1 0)
  | _ :: Γ, n + 1 => (DcoiCtx.lookup Γ n).map fun p ↦ (p.1, p.2.shift 1 0)

/-! ### Value predicate, extension environment, and falsehood-elimination policy -/

/-- Syntactic value predicate used for value-restricted falsehood elimination
(`main.tex:827-832`). -/
def DcoiTerm.IsValue {L : Type u} {Const : Type v} (constVal : Const → Prop) :
    DcoiTerm L Const → Prop
  | .var _ => False
  | .sort _ => True
  | .prop => True
  | .bot => True
  | .nat => True
  | .zero => True
  | .succ n => n.IsValue constVal
  | .list _ => True
  | .nil _ => True
  | .cons _ x xs => x.IsValue constVal ∧ xs.IsValue constVal
  | .pi _ _ _ => True
  | .lam _ _ => True
  | .app _ _ _ => False
  | .eqTy _ _ _ => True
  | .refl => True
  | .absurd _ => False
  | .const c => constVal c

@[simp]
theorem DcoiTerm.isValue_const {L : Type u} {Const : Type v}
    (constVal : Const → Prop) (c : Const) :
    (DcoiTerm.const (L := L) c).IsValue constVal = constVal c := by
  rfl

/-- Policy governing how falsehood elimination (`absurd`) interacts with dependency levels:
standard DCOI (`unrestricted`, `main.tex:700-707`), same-level only (`sameLevel`,
`main.tex:825-826`), or value-restricted (`valueRestricted`, `main.tex:827-832`). -/
inductive AbsurdMode : Type where
  /-- Unrestricted level elimination as in standard DCOI (`main.tex:700-707`). -/
  | unrestricted
  /-- Elimination allowed only at the same level as the falsehood (`main.tex:825-826`). -/
  | sameLevel
  /-- Elimination allowed at arbitrary levels only for syntactic values (`main.tex:827-832`). -/
  | valueRestricted
  deriving DecidableEq

/-- Extension environment specifying level-indexed constants, which constants count as values,
and any additional observer-indexed definitional equalities (`main.tex:761-769, 834-846`). -/
structure ExtEnv (L : Type u) (Const : Type v) where
  /-- Dependency level at which each constant is enabled. -/
  constLevel : Const → L
  /-- Type assigned to each constant. -/
  constType : Const → DcoiTerm L Const
  /-- Whether each constant is a syntactic value (false for diverging terms like `loop`). -/
  constVal : Const → Prop
  /-- Additional observer-indexed definitional equality rules. -/
  extEq : DcoiCtx L Const → L → DcoiTerm L Const → DcoiTerm L Const → Prop

/-- Empty extension environment corresponding to the pure base DCOI theory (`main.tex:759-760`). -/
def ExtEnv.empty (L : Type u) : ExtEnv L PEmpty where
  constLevel c := c.elim
  constType c := c.elim
  constVal c := c.elim
  extEq _ _ _ _ := False

/-! ### Indistinguishability (`main.tex:638-669`) and Typing (`main.tex:572-752`) -/

/-- Observer-indexed indistinguishability judgment `Γ ⊢ a =^{ℓ₀} b` implementing
`I-app-indist` and `I-app-dist` (`main.tex:647-661`) together with equivalence, structural
congruence, and extension rules. -/
inductive Indist {L : Type u} {Const : Type v} [PartialOrder L]
    (E : ExtEnv L Const) :
    DcoiCtx L Const → L → DcoiTerm L Const → DcoiTerm L Const → Prop where
  | refl (Γ : DcoiCtx L Const) (ℓ₀ : L) (a : DcoiTerm L Const) :
      Indist E Γ ℓ₀ a a
  | symm {Γ : DcoiCtx L Const} {ℓ₀ : L} {a b : DcoiTerm L Const} :
      Indist E Γ ℓ₀ a b → Indist E Γ ℓ₀ b a
  | trans {Γ : DcoiCtx L Const} {ℓ₀ : L} {a b c : DcoiTerm L Const} :
      Indist E Γ ℓ₀ a b → Indist E Γ ℓ₀ b c → Indist E Γ ℓ₀ a c
  | app_indist {Γ : DcoiCtx L Const} {ℓ₀ ℓ₁ : L} {f g a b : DcoiTerm L Const} :
      Indist E Γ ℓ₀ f g → ℓ₀ < ℓ₁ →
      Indist E Γ ℓ₀ (.app ℓ₁ f a) (.app ℓ₁ g b)
  | app_dist {Γ : DcoiCtx L Const} {ℓ₀ ℓ₁ : L} {f g a b : DcoiTerm L Const} :
      Indist E Γ ℓ₀ f g → Indist E Γ ℓ₁ a b → ¬ (ℓ₀ < ℓ₁) →
      Indist E Γ ℓ₀ (.app ℓ₁ f a) (.app ℓ₁ g b)
  | succ {Γ : DcoiCtx L Const} {ℓ₀ : L} {m n : DcoiTerm L Const} :
      Indist E Γ ℓ₀ m n → Indist E Γ ℓ₀ (.succ m) (.succ n)
  | list {Γ : DcoiCtx L Const} {ℓ₀ : L} {A B : DcoiTerm L Const} :
      Indist E Γ ℓ₀ A B → Indist E Γ ℓ₀ (.list A) (.list B)
  | nil {Γ : DcoiCtx L Const} {ℓ₀ : L} {A B : DcoiTerm L Const} :
      Indist E Γ ℓ₀ A B → Indist E Γ ℓ₀ (.nil A) (.nil B)
  | cons {Γ : DcoiCtx L Const} {ℓ₀ : L} {A B x y xs ys : DcoiTerm L Const} :
      Indist E Γ ℓ₀ A B → Indist E Γ ℓ₀ x y → Indist E Γ ℓ₀ xs ys →
      Indist E Γ ℓ₀ (.cons A x xs) (.cons B y ys)
  | pi {Γ : DcoiCtx L Const} {ℓ₀ ℓ_x : L} {A A' B B' : DcoiTerm L Const} :
      Indist E Γ ℓ₀ A A' → Indist E ((ℓ_x, A) :: Γ) ℓ₀ B B' →
      Indist E Γ ℓ₀ (.pi ℓ_x A B) (.pi ℓ_x A' B')
  | lam {Γ : DcoiCtx L Const} {ℓ₀ ℓ_x : L} {t t' : DcoiTerm L Const} {A : DcoiTerm L Const} :
      Indist E ((ℓ_x, A) :: Γ) ℓ₀ t t' →
      Indist E Γ ℓ₀ (.lam ℓ_x t) (.lam ℓ_x t')
  | eqTy {Γ : DcoiCtx L Const} {ℓ₀ ℓ_eq : L} {a a' b b' : DcoiTerm L Const} :
      Indist E Γ ℓ₀ a a' → Indist E Γ ℓ₀ b b' →
      Indist E Γ ℓ₀ (.eqTy ℓ_eq a b) (.eqTy ℓ_eq a' b')
  | absurd {Γ : DcoiCtx L Const} {ℓ₀ : L} {a b : DcoiTerm L Const} :
      Indist E Γ ℓ₀ a b → Indist E Γ ℓ₀ (.absurd a) (.absurd b)
  | ext_eq {Γ : DcoiCtx L Const} {ℓ₀ : L} {a b : DcoiTerm L Const} :
      E.extEq Γ ℓ₀ a b → Indist E Γ ℓ₀ a b

/-- Admissibility of downgrading for indistinguishability (`main.tex:736-745`): whenever the
extension equations are downward-closed, indistinguishability at a higher observer level `ℓ₁`
implies indistinguishability at any lower observer level `ℓ₀ ≤ ℓ₁`. -/
theorem indist_downgrade {L : Type u} {Const : Type v} [PartialOrder L]
    {E : ExtEnv L Const}
    (hExt : ∀ Γ ℓ₀ ℓ₁ a b, ℓ₀ ≤ ℓ₁ → E.extEq Γ ℓ₁ a b → E.extEq Γ ℓ₀ a b)
    {Γ : DcoiCtx L Const} {ℓ₀ ℓ₁ : L} {a b : DcoiTerm L Const}
    (h : Indist E Γ ℓ₁ a b) (hle : ℓ₀ ≤ ℓ₁) : Indist E Γ ℓ₀ a b := by
  induction h with
  | refl Γ _ a => exact .refl Γ ℓ₀ a
  | symm _ ih => exact .symm (ih hle)
  | trans _ _ ih₁ ih₂ => exact .trans (ih₁ hle) (ih₂ hle)
  | app_indist _ hlt ih =>
      exact .app_indist (ih hle) (lt_of_le_of_lt hle hlt)
  | @app_dist _ _ ℓ₁ _ _ _ _ _ ha _ ih₁ _ =>
      by_cases hlt' : ℓ₀ < ℓ₁
      · exact .app_indist (ih₁ hle) hlt'
      · exact .app_dist (ih₁ hle) ha hlt'
  | succ _ ih => exact .succ (ih hle)
  | list _ ih => exact .list (ih hle)
  | nil _ ih => exact .nil (ih hle)
  | cons _ _ _ ih₁ ih₂ ih₃ => exact .cons (ih₁ hle) (ih₂ hle) (ih₃ hle)
  | pi _ _ ih₁ ih₂ => exact .pi (ih₁ hle) (ih₂ hle)
  | lam _ ih => exact .lam (ih hle)
  | eqTy _ _ ih₁ ih₂ => exact .eqTy (ih₁ hle) (ih₂ hle)
  | absurd _ ih => exact .absurd (ih hle)
  | ext_eq he => exact .ext_eq (hExt _ _ _ _ _ hle he)

/-- Core DCOI typing judgment `Γ ⊢ a :^ℓ A` parameterized by falsehood-elimination mode
`mode` and extension environment `E` (`main.tex:572-752`). -/
inductive HasType {L : Type u} {Const : Type v} [PartialOrder L]
    (mode : AbsurdMode) (E : ExtEnv L Const) :
    DcoiCtx L Const → L → DcoiTerm L Const → DcoiTerm L Const → Prop where
  | var {Γ : DcoiCtx L Const} {ℓ_x ℓ : L} {x : ℕ} {A : DcoiTerm L Const} :
      DcoiCtx.lookup Γ x = some (ℓ_x, A) → ℓ_x ≤ ℓ →
      HasType mode E Γ ℓ (.var x) A
  | sort (Γ : DcoiCtx L Const) (ℓ : L) (i : ℕ) :
      HasType mode E Γ ℓ (.sort i) (.sort (i + 1))
  | prop (Γ : DcoiCtx L Const) (ℓ : L) :
      HasType mode E Γ ℓ .prop (.sort 0)
  | bot (Γ : DcoiCtx L Const) (ℓ : L) :
      HasType mode E Γ ℓ .bot .prop
  | nat (Γ : DcoiCtx L Const) (ℓ : L) :
      HasType mode E Γ ℓ .nat (.sort 0)
  | zero (Γ : DcoiCtx L Const) (ℓ : L) :
      HasType mode E Γ ℓ .zero .nat
  | succ {Γ : DcoiCtx L Const} {ℓ : L} {n : DcoiTerm L Const} :
      HasType mode E Γ ℓ n .nat → HasType mode E Γ ℓ (.succ n) .nat
  | list {Γ : DcoiCtx L Const} {ℓ ℓ_A : L} {A : DcoiTerm L Const} {i : ℕ} :
      HasType mode E Γ ℓ_A A (.sort i) → HasType mode E Γ ℓ (.list A) (.sort i)
  | nil {Γ : DcoiCtx L Const} {ℓ ℓ_A : L} {A : DcoiTerm L Const} {i : ℕ} :
      HasType mode E Γ ℓ_A A (.sort i) → HasType mode E Γ ℓ (.nil A) (.list A)
  | cons {Γ : DcoiCtx L Const} {ℓ : L} {A x xs : DcoiTerm L Const} :
      HasType mode E Γ ℓ x A → HasType mode E Γ ℓ xs (.list A) →
      HasType mode E Γ ℓ (.cons A x xs) (.list A)
  | pi {Γ : DcoiCtx L Const} {ℓ ℓ_A ℓ_B ℓ_x : L} {A B : DcoiTerm L Const} {i j : ℕ} :
      HasType mode E Γ ℓ_A A (.sort i) →
      HasType mode E ((ℓ_x, A) :: Γ) ℓ_B B (.sort j) →
      HasType mode E Γ ℓ (.pi ℓ_x A B) (.sort (max i j))
  | pi_prop {Γ : DcoiCtx L Const} {ℓ ℓ_A ℓ_B ℓ_x : L} {A B : DcoiTerm L Const} {i : ℕ} :
      HasType mode E Γ ℓ_A A (.sort i) →
      HasType mode E ((ℓ_x, A) :: Γ) ℓ_B B .prop →
      HasType mode E Γ ℓ (.pi ℓ_x A B) .prop
  | pi_prop_prop {Γ : DcoiCtx L Const} {ℓ ℓ_A ℓ_B ℓ_x : L} {A B : DcoiTerm L Const} :
      HasType mode E Γ ℓ_A A .prop →
      HasType mode E ((ℓ_x, A) :: Γ) ℓ_B B .prop →
      HasType mode E Γ ℓ (.pi ℓ_x A B) .prop
  | lam {Γ : DcoiCtx L Const} {ℓ ℓ_T ℓ_x : L} {A B t : DcoiTerm L Const} {i : ℕ} :
      HasType mode E ((ℓ_x, A) :: Γ) ℓ t B →
      HasType mode E Γ ℓ_T (.pi ℓ_x A B) (.sort i) →
      HasType mode E Γ ℓ (.lam ℓ_x t) (.pi ℓ_x A B)
  | lam_prop {Γ : DcoiCtx L Const} {ℓ ℓ_T ℓ_x : L} {A B t : DcoiTerm L Const} :
      HasType mode E ((ℓ_x, A) :: Γ) ℓ t B →
      HasType mode E Γ ℓ_T (.pi ℓ_x A B) .prop →
      HasType mode E Γ ℓ (.lam ℓ_x t) (.pi ℓ_x A B)
  | app {Γ : DcoiCtx L Const} {ℓ ℓ_x : L} {f a A B : DcoiTerm L Const} :
      HasType mode E Γ ℓ f (.pi ℓ_x A B) →
      HasType mode E Γ ℓ_x a A →
      HasType mode E Γ ℓ (.app ℓ_x f a) (B.subst 0 a)
  | eqTy {Γ : DcoiCtx L Const} {ℓ ℓ₀ ℓ_a ℓ_b : L} {a b A : DcoiTerm L Const} :
      HasType mode E Γ ℓ_a a A → HasType mode E Γ ℓ_b b A →
      HasType mode E Γ ℓ (.eqTy ℓ₀ a b) .prop
  | refl {Γ : DcoiCtx L Const} {ℓ ℓ₀ ℓ_a ℓ_b : L} {a b A : DcoiTerm L Const} :
      Indist E Γ ℓ₀ a b →
      HasType mode E Γ ℓ_a a A → HasType mode E Γ ℓ_b b A →
      HasType mode E Γ ℓ .refl (.eqTy ℓ₀ a b)
  | absurd_unrestricted {Γ : DcoiCtx L Const} {ℓ ℓ₀ ℓ₁ : L}
      {b A : DcoiTerm L Const} {i : ℕ} :
      mode = .unrestricted →
      HasType mode E Γ ℓ₀ b .bot →
      HasType mode E Γ ℓ₁ A (.sort i) →
      HasType mode E Γ ℓ (.absurd b) A
  | absurd_unrestricted_prop {Γ : DcoiCtx L Const} {ℓ ℓ₀ ℓ₁ : L}
      {b A : DcoiTerm L Const} :
      mode = .unrestricted →
      HasType mode E Γ ℓ₀ b .bot →
      HasType mode E Γ ℓ₁ A .prop →
      HasType mode E Γ ℓ (.absurd b) A
  | absurd_sameLevel {Γ : DcoiCtx L Const} {ℓ ℓ₁ : L}
      {b A : DcoiTerm L Const} {i : ℕ} :
      mode = .sameLevel →
      HasType mode E Γ ℓ b .bot →
      HasType mode E Γ ℓ₁ A (.sort i) →
      HasType mode E Γ ℓ (.absurd b) A
  | absurd_sameLevel_prop {Γ : DcoiCtx L Const} {ℓ ℓ₁ : L}
      {b A : DcoiTerm L Const} :
      mode = .sameLevel →
      HasType mode E Γ ℓ b .bot →
      HasType mode E Γ ℓ₁ A .prop →
      HasType mode E Γ ℓ (.absurd b) A
  | absurd_val {Γ : DcoiCtx L Const} {ℓ ℓ₀ ℓ₁ : L}
      {b A : DcoiTerm L Const} {i : ℕ} :
      mode = .valueRestricted →
      b.IsValue E.constVal →
      HasType mode E Γ ℓ₀ b .bot →
      HasType mode E Γ ℓ₁ A (.sort i) →
      HasType mode E Γ ℓ (.absurd b) A
  | absurd_val_prop {Γ : DcoiCtx L Const} {ℓ ℓ₀ ℓ₁ : L}
      {b A : DcoiTerm L Const} :
      mode = .valueRestricted →
      b.IsValue E.constVal →
      HasType mode E Γ ℓ₀ b .bot →
      HasType mode E Γ ℓ₁ A .prop →
      HasType mode E Γ ℓ (.absurd b) A
  | const {Γ : DcoiCtx L Const} {ℓ : L} (c : Const) :
      E.constLevel c ≤ ℓ → HasType mode E Γ ℓ (.const c) (E.constType c)
  | conv {Γ : DcoiCtx L Const} {ℓ ℓ_T : L} {a A B : DcoiTerm L Const} :
      HasType mode E Γ ℓ a A → Indist E Γ ℓ_T A B →
      HasType mode E Γ ℓ a B

/-- Non-dependent application rule for `DcoiTerm.arrow`: applying `f :^ℓ (A^{ℓ_x} → B)` to
`a :^{ℓ_x} A` yields `f a^{ℓ_x} :^ℓ B` without exposing de Bruijn substitution. -/
theorem hasType_app_arrow {L : Type u} {Const : Type v} [PartialOrder L]
    {mode : AbsurdMode} {E : ExtEnv L Const}
    {Γ : DcoiCtx L Const} {ℓ ℓ_x : L} {f a A B : DcoiTerm L Const}
    (hf : HasType mode E Γ ℓ f (.arrow ℓ_x A B))
    (ha : HasType mode E Γ ℓ_x a A) :
    HasType mode E Γ ℓ (.app ℓ_x f a) B := by
  have h := HasType.app hf ha
  rwa [DcoiTerm.subst_shift_cancel] at h

/-- Admissibility of subsumption (`main.tex:730-734`): any term well-typed at level `ℓ₀` is
also well-typed with the same type at any higher level `ℓ₁ ≥ ℓ₀`, uniformly across all
falsehood-elimination modes and extension environments. -/
theorem hasType_subsumption {L : Type u} {Const : Type v} [PartialOrder L]
    {mode : AbsurdMode} {E : ExtEnv L Const}
    {Γ : DcoiCtx L Const} {ℓ₀ ℓ₁ : L} {a A : DcoiTerm L Const}
    (h : HasType mode E Γ ℓ₀ a A) (hle : ℓ₀ ≤ ℓ₁) : HasType mode E Γ ℓ₁ a A := by
  induction h with
  | var hlook hle' => exact .var hlook (le_trans hle' hle)
  | sort Γ _ i => exact .sort Γ ℓ₁ i
  | prop Γ _ => exact .prop Γ ℓ₁
  | bot Γ _ => exact .bot Γ ℓ₁
  | nat Γ _ => exact .nat Γ ℓ₁
  | zero Γ _ => exact .zero Γ ℓ₁
  | succ _ ih => exact .succ (ih hle)
  | list hA => exact .list hA
  | nil hA => exact .nil hA
  | cons _ _ ih₁ ih₂ => exact .cons (ih₁ hle) (ih₂ hle)
  | pi hA hB => exact .pi hA hB
  | pi_prop hA hB => exact .pi_prop hA hB
  | pi_prop_prop hA hB => exact .pi_prop_prop hA hB
  | lam _ hT ih => exact .lam (ih hle) hT
  | lam_prop _ hT ih => exact .lam_prop (ih hle) hT
  | app _ ha ihf => exact .app (ihf hle) ha
  | eqTy ha hb => exact .eqTy ha hb
  | refl hind ha hb => exact .refl hind ha hb
  | absurd_unrestricted hm hb hA => exact .absurd_unrestricted hm hb hA
  | absurd_unrestricted_prop hm hb hA => exact .absurd_unrestricted_prop hm hb hA
  | absurd_sameLevel hm _ hA ih => exact .absurd_sameLevel hm (ih hle) hA
  | absurd_sameLevel_prop hm _ hA ih => exact .absurd_sameLevel_prop hm (ih hle) hA
  | absurd_val hm hv hb hA => exact .absurd_val hm hv hb hA
  | absurd_val_prop hm hv hb hA => exact .absurd_val_prop hm hv hb hA
  | const c hle' => exact .const c (le_trans hle' hle)
  | conv _ hind ih => exact .conv (ih hle) hind

/-- Downgrading of observer-indexed reflexivity equalities (`main.tex:736-740`): if `refl`
proves `a ≡^{ℓ₁} b` from `Γ ⊢ a =^{ℓ₁} b` and `ℓ₀ ≤ ℓ₁`, then `refl` proves `a ≡^{ℓ₀} b`. -/
theorem refl_propEq_downgrade {L : Type u} {Const : Type v} [PartialOrder L]
    {mode : AbsurdMode} {E : ExtEnv L Const}
    (hExt : ∀ Γ ℓ₀ ℓ₁ a b, ℓ₀ ≤ ℓ₁ → E.extEq Γ ℓ₁ a b → E.extEq Γ ℓ₀ a b)
    {Γ : DcoiCtx L Const} {ℓ ℓ₀ ℓ₁ ℓ_a ℓ_b : L} {a b A : DcoiTerm L Const}
    (hind : Indist E Γ ℓ₁ a b)
    (ha : HasType mode E Γ ℓ_a a A) (hb : HasType mode E Γ ℓ_b b A)
    (hle : ℓ₀ ≤ ℓ₁) :
    HasType mode E Γ ℓ .refl (.eqTy ℓ₀ a b) :=
  .refl (indist_downgrade hExt hind hle) ha hb

/-! ### Level-erasure semantics for pure indistinguishability (`main.tex:638-669, 1060-1061`) -/

/-- Erased terms replacing invisible (`ℓ₀ < ℓ₁`) function arguments with `.hole`. -/
inductive ErasedTerm (L : Type u) (Const : Type v) : Type (max u v) where
  | hole : ErasedTerm L Const
  | var (x : ℕ) : ErasedTerm L Const
  | sort (i : ℕ) : ErasedTerm L Const
  | prop : ErasedTerm L Const
  | bot : ErasedTerm L Const
  | nat : ErasedTerm L Const
  | zero : ErasedTerm L Const
  | succ (n : ErasedTerm L Const) : ErasedTerm L Const
  | list (A : ErasedTerm L Const) : ErasedTerm L Const
  | nil (A : ErasedTerm L Const) : ErasedTerm L Const
  | cons (A x xs : ErasedTerm L Const) : ErasedTerm L Const
  | pi (ℓ : L) (A B : ErasedTerm L Const) : ErasedTerm L Const
  | lam (ℓ : L) (t : ErasedTerm L Const) : ErasedTerm L Const
  | app (ℓ : L) (f a : ErasedTerm L Const) : ErasedTerm L Const
  | eqTy (ℓ₀ : L) (a b : ErasedTerm L Const) : ErasedTerm L Const
  | refl : ErasedTerm L Const
  | absurd (b : ErasedTerm L Const) : ErasedTerm L Const
  | const (c : Const) : ErasedTerm L Const

/-- Erase all arguments strictly above observer level `ℓ₀`. -/
noncomputable def DcoiTerm.eraseLevel {L : Type u} {Const : Type v} [PartialOrder L]
    (ℓ₀ : L) : DcoiTerm L Const → ErasedTerm L Const
  | .var x => .var x
  | .sort i => .sort i
  | .prop => .prop
  | .bot => .bot
  | .nat => .nat
  | .zero => .zero
  | .succ n => .succ (n.eraseLevel ℓ₀)
  | .list A => .list (A.eraseLevel ℓ₀)
  | .nil A => .nil (A.eraseLevel ℓ₀)
  | .cons A x xs => .cons (A.eraseLevel ℓ₀) (x.eraseLevel ℓ₀) (xs.eraseLevel ℓ₀)
  | .pi ℓ A B => .pi ℓ (A.eraseLevel ℓ₀) (B.eraseLevel ℓ₀)
  | .lam ℓ t => .lam ℓ (t.eraseLevel ℓ₀)
  | .app ℓ₁ f a => by
      classical
      exact if ℓ₀ < ℓ₁ then .app ℓ₁ (f.eraseLevel ℓ₀) .hole
            else .app ℓ₁ (f.eraseLevel ℓ₀) (a.eraseLevel ℓ₁)
  | .eqTy ℓ_eq a b => .eqTy ℓ_eq (a.eraseLevel ℓ₀) (b.eraseLevel ℓ₀)
  | .refl => .refl
  | .absurd b => .absurd (b.eraseLevel ℓ₀)
  | .const c => .const c

/-- Soundness of level erasure for pure indistinguishability: if `E.extEq` is empty, then
indistinguishable terms at observer level `ℓ₀` have identical `ℓ₀`-erasures. -/
theorem indist_sound_erase {L : Type u} {Const : Type v} [PartialOrder L]
    {E : ExtEnv L Const}
    (hExt : ∀ Γ ℓ a b, ¬ E.extEq Γ ℓ a b)
    {Γ : DcoiCtx L Const} {ℓ₀ : L} {a b : DcoiTerm L Const}
    (h : Indist E Γ ℓ₀ a b) : a.eraseLevel ℓ₀ = b.eraseLevel ℓ₀ := by
  induction h with
  | refl _ _ _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | app_indist _ hlt ih =>
      simp only [DcoiTerm.eraseLevel, hlt, ↓reduceIte, ih]
  | app_dist _ _ hnlt ih₁ ih₂ =>
      simp only [DcoiTerm.eraseLevel, hnlt, ↓reduceIte, ih₁, ih₂]
  | succ _ ih => simp only [DcoiTerm.eraseLevel, ih]
  | list _ ih => simp only [DcoiTerm.eraseLevel, ih]
  | nil _ ih => simp only [DcoiTerm.eraseLevel, ih]
  | cons _ _ _ ih₁ ih₂ ih₃ => simp only [DcoiTerm.eraseLevel, ih₁, ih₂, ih₃]
  | pi _ _ ih₁ ih₂ => simp only [DcoiTerm.eraseLevel, ih₁, ih₂]
  | lam _ ih => simp only [DcoiTerm.eraseLevel, ih]
  | eqTy _ _ ih₁ ih₂ => simp only [DcoiTerm.eraseLevel, ih₁, ih₂]
  | absurd _ ih => simp only [DcoiTerm.eraseLevel, ih]
  | ext_eq he => exact False.elim (hExt _ _ _ _ he)

/-! ### Level-filtered semantic model and logical consistency (`main.tex:569-571, 825-832`) -/

private def insertEnv (k : ℕ) (v : Prop) (ρ : ℕ → Prop) : ℕ → Prop :=
  fun x ↦ if x = k then v else if k < x then ρ (x - 1) else ρ x

/-- Level-filtered truth interpretation of DCOI types parameterized by an admissibility
predicate `allow : L → Prop` (instantiated at `fun _ ↦ True` for global soundness and at
`fun ℓ ↦ ℓ ≤ ℓ_target` for level-filtered containment). -/
noncomputable def interpType {L : Type u} {Const : Type v}
    (allow : L → Prop) (ρ : ℕ → Prop) : DcoiTerm L Const → Prop
  | .var x => ρ x
  | .bot => False
  | .pi ℓ_x A B => by
      classical
      exact if allow ℓ_x then
        interpType allow ρ A → ∀ v : Prop, interpType allow (insertEnv 0 v ρ) B
      else
        ∀ v : Prop, interpType allow (insertEnv 0 v ρ) B
  | _ => True

private lemma interpType_shift_one {L : Type u} {Const : Type v}
    (allow : L → Prop) (t : DcoiTerm L Const) :
    ∀ (c : ℕ) (v : Prop) (ρ : ℕ → Prop),
      interpType allow (insertEnv c v ρ) (t.shift 1 c) ↔ interpType allow ρ t := by
  induction t with
  | var x =>
      intro c v ρ
      simp only [DcoiTerm.shift]
      split_ifs with hcx
      · simp only [interpType, insertEnv]
        have hne : x + 1 ≠ c := by omega
        have hlt : c < x + 1 := by omega
        simp [hne, hlt]
      · simp only [interpType, insertEnv]
        have hne : x ≠ c := by omega
        have hnlt : ¬ (c < x) := by omega
        simp [hne, hnlt]
  | pi ℓ_x A B ihA ihB =>
      intro c v ρ
      simp only [DcoiTerm.shift, interpType]
      have hcomm : ∀ w : Prop,
          insertEnv 0 w (insertEnv c v ρ) = insertEnv (c + 1) v (insertEnv 0 w ρ) := by
        intro w
        funext x
        simp only [insertEnv]
        cases x with
        | zero => simp
        | succ n =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.zero_lt_succ, Nat.add_sub_cancel]
            by_cases hnc : n = c
            · subst hnc; simp
            · have hnc' : n + 1 ≠ c + 1 := by omega
              simp only [hnc, hnc', ↓reduceIte]
              by_cases hlt : c < n
              · have hlt' : c + 1 < n + 1 := by omega
                have hnz : n ≠ 0 := by omega
                have hgt : 0 < n := by omega
                simp [hlt, hlt', hnz, hgt]
              · have hnlt' : ¬ (c + 1 < n + 1) := by omega
                simp [hlt, hnlt']
      split_ifs with hallow
      · constructor
        · intro h hA w
          have hB := h ((ihA c v ρ).mpr hA) w
          rw [hcomm w] at hB
          exact (ihB (c + 1) v (insertEnv 0 w ρ)).mp hB
        · intro h hA w
          rw [hcomm w]
          exact (ihB (c + 1) v (insertEnv 0 w ρ)).mpr (h ((ihA c v ρ).mp hA) w)
      · constructor
        · intro h w
          have hB := h w
          rw [hcomm w] at hB
          exact (ihB (c + 1) v (insertEnv 0 w ρ)).mp hB
        · intro h w
          rw [hcomm w]
          exact (ihB (c + 1) v (insertEnv 0 w ρ)).mpr (h w)
  | _ =>
      intro _ _ _
      simp only [DcoiTerm.shift, interpType]

private lemma interpType_subst {L : Type u} {Const : Type v}
    (allow : L → Prop) (t : DcoiTerm L Const) :
    ∀ (k : ℕ) (s : DcoiTerm L Const) (ρ : ℕ → Prop),
      interpType allow ρ (t.subst k s) ↔
        interpType allow (insertEnv k (interpType allow ρ s) ρ) t := by
  induction t with
  | var x =>
      intro k s ρ
      simp only [DcoiTerm.subst]
      split_ifs with h1 h2
      · subst h1; simp [interpType, insertEnv]
      · simp [interpType, insertEnv, h1, h2]
      · simp [interpType, insertEnv, h1, h2]
  | pi ℓ_x A B ihA ihB =>
      intro k s ρ
      simp only [DcoiTerm.subst, interpType]
      have hcomm : ∀ w : Prop,
          insertEnv 0 w (insertEnv k (interpType allow ρ s) ρ) =
            insertEnv (k + 1) (interpType allow (insertEnv 0 w ρ) (s.shift 1 0))
              (insertEnv 0 w ρ) := by
        intro w
        have hs : interpType allow (insertEnv 0 w ρ) (s.shift 1 0) =
            interpType allow ρ s :=
          propext (interpType_shift_one allow s 0 w ρ)
        rw [hs]
        funext x
        simp only [insertEnv]
        cases x with
        | zero => simp
        | succ n =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.zero_lt_succ, Nat.add_sub_cancel]
            by_cases hnk : n = k
            · subst hnk; simp
            · have hnk' : n + 1 ≠ k + 1 := by omega
              simp only [hnk, hnk', ↓reduceIte]
              by_cases hlt : k < n
              · have hlt' : k + 1 < n + 1 := by omega
                have hnz : n ≠ 0 := by omega
                have hgt : 0 < n := by omega
                simp [hlt, hlt', hnz, hgt]
              · have hnlt' : ¬ (k + 1 < n + 1) := by omega
                simp [hlt, hnlt']
      split_ifs with hallow
      · constructor
        · intro h hA w
          rw [hcomm w]
          exact (ihB (k + 1) (s.shift 1 0) (insertEnv 0 w ρ)).mp
            (h ((ihA k s ρ).mpr hA) w)
        · intro h hA w
          have hB := h ((ihA k s ρ).mp hA) w
          rw [hcomm w] at hB
          exact (ihB (k + 1) (s.shift 1 0) (insertEnv 0 w ρ)).mpr hB
      · constructor
        · intro h w
          rw [hcomm w]
          exact (ihB (k + 1) (s.shift 1 0) (insertEnv 0 w ρ)).mp (h w)
        · intro h w
          have hB := h w
          rw [hcomm w] at hB
          exact (ihB (k + 1) (s.shift 1 0) (insertEnv 0 w ρ)).mpr hB
  | _ =>
      intro _ _ _
      simp only [DcoiTerm.subst, interpType]

/-- Context satisfaction under level admissibility `allow`: every variable bound at an
admissible level `allow ℓ_x` has a semantically inhabited type. -/
def CtxSat {L : Type u} {Const : Type v}
    (allow : L → Prop) (ρ : ℕ → Prop) (Γ : DcoiCtx L Const) : Prop :=
  ∀ (x : ℕ) (ℓ_x : L) (A : DcoiTerm L Const),
    DcoiCtx.lookup Γ x = some (ℓ_x, A) → allow ℓ_x → interpType allow ρ A

/-- The empty context satisfies `CtxSat` at every level predicate and environment. -/
theorem ctxSat_nil {L : Type u} {Const : Type v}
    (allow : L → Prop) (ρ : ℕ → Prop) : CtxSat allow ρ ([] : DcoiCtx L Const) :=
  fun _ _ _ h _ ↦ by simp [DcoiCtx.lookup] at h

private lemma ctxSat_cons {L : Type u} {Const : Type v}
    {allow : L → Prop} {ℓ_x : L} {ρ : ℕ → Prop} {Γ : DcoiCtx L Const}
    {A : DcoiTerm L Const} (v : Prop)
    (hΓ : CtxSat allow ρ Γ)
    (hA : allow ℓ_x → interpType allow ρ A) :
    CtxSat allow (insertEnv 0 v ρ) ((ℓ_x, A) :: Γ) := by
  intro x ℓ' B hlook hallow
  cases x with
  | zero =>
      simp only [DcoiCtx.lookup, Option.some.injEq, Prod.mk.injEq] at hlook
      obtain ⟨rfl, rfl⟩ := hlook
      exact (interpType_shift_one allow A 0 v ρ).mpr (hA hallow)
  | succ n =>
      simp only [DcoiCtx.lookup, Option.map_eq_some_iff] at hlook
      obtain ⟨⟨ℓ₁, A₁⟩, hlook₁, hEq⟩ := hlook
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact (interpType_shift_one allow A₁ 0 v ρ).mpr (hΓ n ℓ₁ A₁ hlook₁ hallow)

private lemma indist_preserves_interpType {L : Type u} {Const : Type v} [PartialOrder L]
    {E : ExtEnv L Const} (allow : L → Prop)
    (hExt : ∀ Γ ℓ a b, E.extEq Γ ℓ a b →
      ∀ ρ, interpType allow ρ a ↔ interpType allow ρ b)
    {Γ : DcoiCtx L Const} {ℓ : L} {a b : DcoiTerm L Const}
    (h : Indist E Γ ℓ a b) :
    ∀ ρ, interpType allow ρ a ↔ interpType allow ρ b := by
  induction h with
  | refl _ _ _ => intro _; exact Iff.rfl
  | symm _ ih => intro ρ; exact (ih ρ).symm
  | trans _ _ ih₁ ih₂ => intro ρ; exact (ih₁ ρ).trans (ih₂ ρ)
  | pi _ _ ihA ihB =>
      intro ρ
      simp only [interpType]
      split_ifs
      · constructor
        · intro h hA' v; exact (ihB (insertEnv 0 v ρ)).mp (h ((ihA ρ).mpr hA') v)
        · intro h hA v; exact (ihB (insertEnv 0 v ρ)).mpr (h ((ihA ρ).mp hA) v)
      · constructor
        · intro h v; exact (ihB (insertEnv 0 v ρ)).mp (h v)
        · intro h v; exact (ihB (insertEnv 0 v ρ)).mpr (h v)
  | ext_eq he => exact hExt _ _ _ _ he
  | _ => intro _; exact Iff.rfl

private lemma indist_preserves_ne_bot {L : Type u} {Const : Type v} [PartialOrder L]
    {E : ExtEnv L Const}
    (hExtBot : ∀ Γ ℓ a b, E.extEq Γ ℓ a b → (a = .bot ↔ b = .bot))
    {Γ : DcoiCtx L Const} {ℓ : L} {a b : DcoiTerm L Const}
    (h : Indist E Γ ℓ a b) : a = .bot ↔ b = .bot := by
  induction h with
  | refl _ _ _ => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | ext_eq he => exact hExtBot _ _ _ _ he
  | _ => simp

/-- No syntactic value can have type `⊥` in any context `Γ` when no value-constant has type
`⊥` and extension equations never equate `⊥` with a non-`⊥` term (`main.tex:827-832`). -/
theorem not_value_hasType_bot {L : Type u} {Const : Type v} [PartialOrder L]
    {mode : AbsurdMode} {E : ExtEnv L Const}
    (hConstVal : ∀ c : Const, E.constVal c → E.constType c ≠ .bot)
    (hExtBot : ∀ Γ ℓ a b, E.extEq Γ ℓ a b → (a = .bot ↔ b = .bot))
    {Γ : DcoiCtx L Const} {ℓ : L} {b A : DcoiTerm L Const}
    (hb : HasType mode E Γ ℓ b A) (hval : b.IsValue E.constVal) : A ≠ .bot := by
  induction hb with
  | var => simp [DcoiTerm.IsValue] at hval
  | app => simp [DcoiTerm.IsValue] at hval
  | absurd_unrestricted => simp [DcoiTerm.IsValue] at hval
  | absurd_unrestricted_prop => simp [DcoiTerm.IsValue] at hval
  | absurd_sameLevel => simp [DcoiTerm.IsValue] at hval
  | absurd_sameLevel_prop => simp [DcoiTerm.IsValue] at hval
  | absurd_val => simp [DcoiTerm.IsValue] at hval
  | absurd_val_prop => simp [DcoiTerm.IsValue] at hval
  | const c _ => exact hConstVal c hval
  | conv _ hind ih =>
      intro hB
      exact ih hval ((indist_preserves_ne_bot hExtBot hind).mpr hB)
  | _ => simp

/-- Unified level-filtered semantic soundness theorem for DCOI (`main.tex:569-571, 825-832`):
for any downward-closed admissible set of levels `allow : L → Prop`, if:
- either `mode = .unrestricted` and `allow` holds globally (`∀ ℓ, allow ℓ`),
- or `mode = .sameLevel`,
- or `mode = .valueRestricted` and no value-constant has type `⊥` (and `extEq` preserves `⊥`),
then every term typed at an admissible level `allow ℓ` has a semantically inhabited type. -/
theorem hasType_sound_at_level {L : Type u} {Const : Type v} [PartialOrder L]
    {mode : AbsurdMode} {E : ExtEnv L Const} (allow : L → Prop)
    (hDown : ∀ ℓ₀ ℓ₁, ℓ₀ ≤ ℓ₁ → allow ℓ₁ → allow ℓ₀)
    (hMode : (mode = .unrestricted ∧ ∀ ℓ, allow ℓ) ∨
      mode = .sameLevel ∨
      (mode = .valueRestricted ∧
        (∀ c : Const, E.constVal c → E.constType c ≠ .bot) ∧
        (∀ Γ ℓ a b, E.extEq Γ ℓ a b → (a = .bot ↔ b = .bot))))
    (hConst : ∀ c : Const, allow (E.constLevel c) →
      ∀ ρ, interpType allow ρ (E.constType c))
    (hExt : ∀ Γ ℓ a b, E.extEq Γ ℓ a b →
      ∀ ρ, interpType allow ρ a ↔ interpType allow ρ b)
    {Γ : DcoiCtx L Const} {ℓ : L} {a A : DcoiTerm L Const}
    (h : HasType mode E Γ ℓ a A)
    (hallow : allow ℓ) {ρ : ℕ → Prop} (hΓ : CtxSat allow ρ Γ) :
    interpType allow ρ A := by
  induction h generalizing ρ with
  | var hlook hle' => exact hΓ _ _ _ hlook (hDown _ _ hle' hallow)
  | sort => trivial
  | prop => trivial
  | bot => trivial
  | nat => trivial
  | zero => trivial
  | succ => trivial
  | list => trivial
  | nil => trivial
  | cons => trivial
  | pi => trivial
  | pi_prop => trivial
  | pi_prop_prop => trivial
  | lam _ _ ih =>
      simp only [interpType]
      split_ifs with hallow_x
      · intro hA v
        exact ih hallow (ctxSat_cons v hΓ fun _ ↦ hA)
      · intro v
        exact ih hallow (ctxSat_cons v hΓ fun h' ↦ False.elim (hallow_x h'))
  | lam_prop _ _ ih =>
      simp only [interpType]
      split_ifs with hallow_x
      · intro hA v
        exact ih hallow (ctxSat_cons v hΓ fun _ ↦ hA)
      · intro v
        exact ih hallow (ctxSat_cons v hΓ fun h' ↦ False.elim (hallow_x h'))
  | app _ _ ihf iha =>
      have hf := ihf hallow hΓ
      simp only [interpType] at hf
      split_ifs at hf with hallow_x
      · exact (interpType_subst allow _ 0 _ ρ).mpr
          (hf (iha hallow_x hΓ) (interpType allow ρ _))
      · exact (interpType_subst allow _ 0 _ ρ).mpr
          (hf (interpType allow ρ _))
  | eqTy => trivial
  | refl => trivial
  | absurd_unrestricted hm _ _ ihb _ =>
      rcases hMode with ⟨_, hall⟩ | h | ⟨h, _⟩
      · exact False.elim (ihb (hall _) hΓ)
      · exact False.elim (by rw [hm] at h; cases h)
      · exact False.elim (by rw [hm] at h; cases h)
  | absurd_unrestricted_prop hm _ _ ihb _ =>
      rcases hMode with ⟨_, hall⟩ | h | ⟨h, _⟩
      · exact False.elim (ihb (hall _) hΓ)
      · exact False.elim (by rw [hm] at h; cases h)
      · exact False.elim (by rw [hm] at h; cases h)
  | absurd_sameLevel _ _ _ ihb _ =>
      exact False.elim (ihb hallow hΓ)
  | absurd_sameLevel_prop _ _ _ ihb _ =>
      exact False.elim (ihb hallow hΓ)
  | absurd_val hm hv hb _ =>
      rcases hMode with ⟨h, _⟩ | h | ⟨_, hCV, hEB⟩
      · exact False.elim (by rw [hm] at h; cases h)
      · exact False.elim (by rw [hm] at h; cases h)
      · exact False.elim (not_value_hasType_bot hCV hEB hb hv rfl)
  | absurd_val_prop hm hv hb _ =>
      rcases hMode with ⟨h, _⟩ | h | ⟨_, hCV, hEB⟩
      · exact False.elim (by rw [hm] at h; cases h)
      · exact False.elim (by rw [hm] at h; cases h)
      · exact False.elim (not_value_hasType_bot hCV hEB hb hv rfl)
  | const c hle' => exact hConst c (hDown _ _ hle' hallow) ρ
  | conv _ hind ih => exact (indist_preserves_interpType allow hExt hind ρ).mp (ih hallow hΓ)

/-- Level-filtered logical consistency corollary (`main.tex:569-571, 825-832`): under the
hypotheses of `hasType_sound_at_level`, no closed term inhabits `⊥` at any admissible level
`allow ℓ`. -/
theorem hasType_consistent_at_level {L : Type u} {Const : Type v} [PartialOrder L]
    {mode : AbsurdMode} {E : ExtEnv L Const} (allow : L → Prop)
    (hDown : ∀ ℓ₀ ℓ₁, ℓ₀ ≤ ℓ₁ → allow ℓ₁ → allow ℓ₀)
    (hMode : (mode = .unrestricted ∧ ∀ ℓ, allow ℓ) ∨
      mode = .sameLevel ∨
      (mode = .valueRestricted ∧
        (∀ c : Const, E.constVal c → E.constType c ≠ .bot) ∧
        (∀ Γ ℓ a b, E.extEq Γ ℓ a b → (a = .bot ↔ b = .bot))))
    (hConst : ∀ c : Const, allow (E.constLevel c) →
      ∀ ρ, interpType allow ρ (E.constType c))
    (hExt : ∀ Γ ℓ a b, E.extEq Γ ℓ a b →
      ∀ ρ, interpType allow ρ a ↔ interpType allow ρ b)
    {ℓ : L} (hallow : allow ℓ) :
    ¬ ∃ b : DcoiTerm L Const, HasType mode E [] ℓ b .bot := by
  rintro ⟨b, hb⟩
  exact hasType_sound_at_level allow hDown hMode hConst hExt hb hallow (ρ := fun _ ↦ True)
    (fun _ _ _ h _ ↦ by simp [DcoiCtx.lookup] at h)

/-- Logical consistency of pure base DCOI over any partial order `L` under unrestricted
falsehood elimination (`main.tex:569-571`): no closed term inhabits `⊥` at any level `ℓ`. -/
theorem base_dcoi_consistent {L : Type u} [PartialOrder L] (ℓ : L) :
    ¬ ∃ b : DcoiTerm L PEmpty,
        HasType .unrestricted (ExtEnv.empty L) [] ℓ b .bot :=
  hasType_consistent_at_level (fun _ : L ↦ True) (fun _ _ _ _ ↦ trivial)
    (Or.inl ⟨rfl, fun _ ↦ trivial⟩) (fun c _ _ ↦ c.elim)
    (fun _ _ _ _ h ↦ False.elim h) trivial

/-! ### Concrete dependency chains and Section 3 worked examples (`main.tex:578-685, 1060-1061`) -/

/-- Two-level dependency chain `L < H` (`main.tex:580`). -/
inductive TwoLevel : Type where
  /-- Low (computationally relevant) level `L`. -/
  | L
  /-- High (computationally irrelevant) level `H`. -/
  | H
  deriving DecidableEq

/-- Rank embedding of `TwoLevel` into `ℕ`. -/
def TwoLevel.toNat : TwoLevel → ℕ
  | .L => 0
  | .H => 1

/-- Linear order on `TwoLevel` with `L < H`. -/
instance instLinearOrderTwoLevel : LinearOrder TwoLevel where
  le a b := a.toNat ≤ b.toNat
  lt a b := a.toNat < b.toNat
  le_refl a := Nat.le_refl a.toNat
  le_trans _ _ _ := Nat.le_trans
  le_antisymm a b h₁ h₂ := by
    cases a <;> cases b <;> simp_all [TwoLevel.toNat]
  lt_iff_le_not_ge _ _ := by omega
  le_total a b := Nat.le_total a.toNat b.toNat
  toDecidableLE a b := inferInstanceAs (Decidable (a.toNat ≤ b.toNat))
  toDecidableLT a b := inferInstanceAs (Decidable (a.toNat < b.toNat))
  toDecidableEq := inferInstance

/-- Strict inequality `L < H` in `TwoLevel` (`main.tex:580`). -/
theorem twoLevel_L_lt_H : TwoLevel.L < TwoLevel.H := by
  exact Nat.zero_lt_one

/-- Three-level dependency chain `L < H < S` (`main.tex:624`). -/
inductive ThreeLevel : Type where
  /-- Low level `L`. -/
  | L
  /-- High level `H`. -/
  | H
  /-- Super-high level `S`. -/
  | S
  deriving DecidableEq

/-- Rank embedding of `ThreeLevel` into `ℕ`. -/
def ThreeLevel.toNat : ThreeLevel → ℕ
  | .L => 0
  | .H => 1
  | .S => 2

/-- Linear order on `ThreeLevel` with `L < H < S`. -/
instance instLinearOrderThreeLevel : LinearOrder ThreeLevel where
  le a b := a.toNat ≤ b.toNat
  lt a b := a.toNat < b.toNat
  le_refl a := Nat.le_refl a.toNat
  le_trans _ _ _ := Nat.le_trans
  le_antisymm a b h₁ h₂ := by
    cases a <;> cases b <;> simp_all [ThreeLevel.toNat]
  lt_iff_le_not_ge _ _ := by omega
  le_total a b := Nat.le_total a.toNat b.toNat
  toDecidableLE a b := inferInstanceAs (Decidable (a.toNat ≤ b.toNat))
  toDecidableLT a b := inferInstanceAs (Decidable (a.toNat < b.toNat))
  toDecidableEq := inferInstance

/-- Strict inequality `L < H` in `ThreeLevel` (`main.tex:624`). -/
theorem threeLevel_L_lt_H : ThreeLevel.L < ThreeLevel.H := by
  exact Nat.zero_lt_one

/-- Strict inequality `H < S` in `ThreeLevel` (`main.tex:624`). -/
theorem threeLevel_H_lt_S : ThreeLevel.H < ThreeLevel.S := by
  exact Nat.lt_succ_self 1

/-- Worked example (`main.tex:578-579`): the constant function
`A :^H Type_0 ⊢ λ x^L. λ y^H. x :^L A^L → A^H → A` is well-typed at level `L` even though
its type mentions `A` at level `H`. -/
theorem constFn_hasType :
    HasType .unrestricted (ExtEnv.empty TwoLevel)
      [(TwoLevel.H, .sort 0)] TwoLevel.L
      (.lam .L (.lam .H (.var 1)))
      (.arrow .L (.var 0) (.arrow .H (.var 0) (.var 0))) := by
  have hA : HasType .unrestricted (ExtEnv.empty TwoLevel)
      [(TwoLevel.H, .sort 0)] TwoLevel.H (.var 0) (.sort 0) :=
    .var rfl le_rfl
  have hA1 : HasType .unrestricted (ExtEnv.empty TwoLevel)
      [(TwoLevel.L, .var 0), (TwoLevel.H, .sort 0)] TwoLevel.H (.var 1) (.sort 0) :=
    .var rfl le_rfl
  have hA2 : HasType .unrestricted (ExtEnv.empty TwoLevel)
      [(TwoLevel.H, .var 1), (TwoLevel.L, .var 0), (TwoLevel.H, .sort 0)]
      TwoLevel.H (.var 2) (.sort 0) :=
    .var rfl le_rfl
  have hInnerTy : HasType .unrestricted (ExtEnv.empty TwoLevel)
      [(TwoLevel.L, .var 0), (TwoLevel.H, .sort 0)] TwoLevel.H
      (.pi .H (.var 1) (.var 2)) (.sort 0) :=
    .pi hA1 hA2
  have hOuterTy : HasType .unrestricted (ExtEnv.empty TwoLevel)
      [(TwoLevel.H, .sort 0)] TwoLevel.H
      (.arrow .L (.var 0) (.arrow .H (.var 0) (.var 0))) (.sort 0) :=
    .pi hA hInnerTy
  have hBody : HasType .unrestricted (ExtEnv.empty TwoLevel)
      [(TwoLevel.H, .var 1), (TwoLevel.L, .var 0), (TwoLevel.H, .sort 0)]
      TwoLevel.L (.var 1) (.var 2) :=
    .var rfl le_rfl
  exact .lam (.lam hBody hInnerTy) hOuterTy

/-- Information-flow / irrelevance enforcement (`main.tex:592`): in the context
`A :^H Type_0, x :^L A, y :^H A`, the high argument `y` (`var 0`) cannot be returned at low
level `L` with type `A` (`var 2`). -/
theorem high_var_not_low :
    ¬ HasType .unrestricted (ExtEnv.empty TwoLevel)
        [(TwoLevel.H, .var 1), (TwoLevel.L, .var 0), (TwoLevel.H, .sort 0)]
        TwoLevel.L (.var 0) (.var 2) := by
  intro h
  have hgen : ∀ A, HasType .unrestricted (ExtEnv.empty TwoLevel)
      [(TwoLevel.H, .var 1), (TwoLevel.L, .var 0), (TwoLevel.H, .sort 0)]
      TwoLevel.L (.var 0) A → False := by
    intro A h'
    generalize hΓ : ([(TwoLevel.H, .var 1), (TwoLevel.L, .var 0), (TwoLevel.H, .sort 0)] :
      DcoiCtx TwoLevel PEmpty) = Γ at h'
    generalize hℓ : TwoLevel.L = ℓ at h'
    generalize ht : (DcoiTerm.var 0 : DcoiTerm TwoLevel PEmpty) = t at h'
    induction h' with
    | var hlook hle =>
        subst hΓ hℓ
        cases ht
        simp only [DcoiCtx.lookup, Option.some.injEq, Prod.mk.injEq] at hlook
        obtain ⟨rfl, _⟩ := hlook
        exact (not_le_of_gt twoLevel_L_lt_H) hle
    | conv _ _ ih => exact ih hΓ hℓ ht
    | _ => cases ht
  exact hgen (.var 2) h

/-- Worked indistinguishability example (`main.tex:668`): for any `k, x, y, z`,
`k x^L y^H =^L k x^L z^H` holds at observer level `L`. -/
theorem constFn_indist_low {Const : Type v} (E : ExtEnv TwoLevel Const)
    (Γ : DcoiCtx TwoLevel Const) (k x y z : DcoiTerm TwoLevel Const) :
    Indist E Γ TwoLevel.L
      (.app .H (.app .L k x) y) (.app .H (.app .L k x) z) :=
  .app_indist (.refl Γ .L (.app .L k x)) twoLevel_L_lt_H

/-- Worked propositional-equality example (`main.tex:674-677`): whenever `k x^L y^H` and
`k x^L z^H` are well-typed at type `A`, `refl` inhabits `k x^L y^H ≡^L k x^L z^H` at level `L`. -/
theorem constFn_refl_low {Const : Type v} {mode : AbsurdMode} (E : ExtEnv TwoLevel Const)
    {Γ : DcoiCtx TwoLevel Const} {ℓ_a ℓ_b : TwoLevel} {k x y z A : DcoiTerm TwoLevel Const}
    (h₁ : HasType mode E Γ ℓ_a (.app .H (.app .L k x) y) A)
    (h₂ : HasType mode E Γ ℓ_b (.app .H (.app .L k x) z) A) :
    HasType mode E Γ TwoLevel.L .refl
      (.eqTy .L (.app .H (.app .L k x) y) (.app .H (.app .L k x) z)) :=
  .refl (constFn_indist_low E Γ k x y z) h₁ h₂

/-- Relative relevance indistinguishability (`main.tex:666`): at observer level `H < S`,
`P n^S =^H P (n + 1)^S`. -/
theorem relativeRelevance_indist {Const : Type v} (E : ExtEnv ThreeLevel Const)
    (Γ : DcoiCtx ThreeLevel Const) (P n : DcoiTerm ThreeLevel Const) :
    Indist E Γ ThreeLevel.H (.app .S P n) (.app .S P (.succ n)) :=
  .app_indist (.refl Γ .H P) threeLevel_H_lt_S

/-- Worked relative-relevance typing example (`main.tex:628-629`):
`P :^H Nat^S → Prop, n :^S Nat ⊢ λ p^L. p :^L (P n^S)^L → P (n + 1)^S`, holding by conversion
along `P n^S =^H P (n + 1)^S`. -/
theorem relativeRelevance_hasType :
    HasType .unrestricted (ExtEnv.empty ThreeLevel)
      [(ThreeLevel.S, .nat), (ThreeLevel.H, .arrow .S .nat .prop)]
      ThreeLevel.L
      (.lam .L (.var 0))
      (.arrow .L (.app .S (.var 1) (.var 0)) (.app .S (.var 1) (.succ (.var 0)))) := by
  let Γ₀ : DcoiCtx ThreeLevel PEmpty :=
    [(ThreeLevel.S, .nat), (ThreeLevel.H, .arrow .S .nat .prop)]
  have hP : HasType .unrestricted (ExtEnv.empty ThreeLevel)
      Γ₀ ThreeLevel.H (.var 1) (.arrow .S .nat .prop) :=
    .var rfl le_rfl
  have hn : HasType .unrestricted (ExtEnv.empty ThreeLevel)
      Γ₀ ThreeLevel.S (.var 0) .nat :=
    .var rfl le_rfl
  have hPn : HasType .unrestricted (ExtEnv.empty ThreeLevel)
      Γ₀ ThreeLevel.H (.app .S (.var 1) (.var 0)) .prop :=
    .app hP hn
  have hPsucc : HasType .unrestricted (ExtEnv.empty ThreeLevel)
      Γ₀ ThreeLevel.H (.app .S (.var 1) (.succ (.var 0))) .prop :=
    .app hP (.succ hn)
  let Γ₁ : DcoiCtx ThreeLevel PEmpty :=
    (ThreeLevel.L, .app .S (.var 1) (.var 0)) :: Γ₀
  have hP1 : HasType .unrestricted (ExtEnv.empty ThreeLevel)
      Γ₁ ThreeLevel.H (.var 2) (.arrow .S .nat .prop) :=
    .var rfl le_rfl
  have hn1 : HasType .unrestricted (ExtEnv.empty ThreeLevel)
      Γ₁ ThreeLevel.S (.var 1) .nat :=
    .var rfl le_rfl
  have hPsucc1 : HasType .unrestricted (ExtEnv.empty ThreeLevel)
      Γ₁ ThreeLevel.H (.app .S (.var 2) (.succ (.var 1))) .prop :=
    .app hP1 (.succ hn1)
  have hArrTy : HasType .unrestricted (ExtEnv.empty ThreeLevel)
      Γ₀ ThreeLevel.H
      (.arrow .L (.app .S (.var 1) (.var 0)) (.app .S (.var 1) (.succ (.var 0)))) .prop :=
    .pi_prop_prop hPn hPsucc1
  have hBody : HasType .unrestricted (ExtEnv.empty ThreeLevel)
      Γ₁ ThreeLevel.L (.var 0) (.app .S (.var 2) (.succ (.var 1))) :=
    .conv (.var rfl le_rfl)
      (relativeRelevance_indist (ExtEnv.empty ThreeLevel) Γ₁ (.var 2) (.var 1))
  exact .lam_prop hBody hArrTy

/-- Non-converse of downgrading (`main.tex:1060-1061`): in pure DCOI over `L < H`,
`f 0^H` and `f (succ 0)^H` are indistinguishable at `L` yet distinguishable at `H`. -/
theorem indist_downgrade_not_converse (Γ : DcoiCtx TwoLevel PEmpty)
    (f : DcoiTerm TwoLevel PEmpty) :
    Indist (ExtEnv.empty TwoLevel) Γ TwoLevel.L (.app .H f .zero) (.app .H f (.succ .zero)) ∧
    ¬ Indist (ExtEnv.empty TwoLevel) Γ TwoLevel.H (.app .H f .zero) (.app .H f (.succ .zero)) := by
  refine ⟨.app_indist (.refl Γ .L f) twoLevel_L_lt_H, fun h ↦ ?_⟩
  have he := indist_sound_erase (fun _ _ _ _ hf ↦ hf) h
  simp [DcoiTerm.eraseLevel] at he

end Papers.arxiv_2510_26839

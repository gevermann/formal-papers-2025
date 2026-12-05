module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis, Hartonas, "Distribution-Free
   Modal Logics: Sahlqvist -- Van Benthem Correspondence", arXiv:2503.12523 (v1),
   https://arxiv.org/abs/2503.12523v1, DOI: https://doi.org/10.3390/logics3030010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Tactic.FinCases

/-!
# Implicative Modal Lattices, Syntax, and Proof System for DfML

This module formalizes Section 2.1 of *Distribution-Free Modal
Logics: Sahlqvist -- Van Benthem Correspondence* (`arXiv:2503.12523v1`), covering normal lattice
operators of distribution type $\delta \in \{1, \partial\}^{n+1}$, implicative modal lattices with
a quasi-complementation operator (`ModalLattice`), the propositional language
$\mathcal{L}_{\Box\Diamond}^{\tdown\ra}$ (`DfMLFormula`), algebraic evaluation, the minimal
sound sequent calculus (`DfMLProof`), the Lindenbaum--Tarski modal lattice quotient, and
algebraic completeness.

## Main declarations

- `Papers.arxiv_2503_12523.FrameSort`, `Papers.arxiv_2503_12523.DistType`,
  `Papers.arxiv_2503_12523.IsNormalLatticeOp`: two-sorted indices $\{1, \partial\}$ and normal
  additive operators of arbitrary distribution type $\delta = (j_1, \dots, j_n; j_{n+1})$.
- `Papers.arxiv_2503_12523.ModalLattice`: bounded lattices equipped with normal operators
  `box`, `dia`, `wn`, and `imp` of distribution types $(\partial; \partial)$, $(1; 1)$,
  $(1; \partial)$, and $(1, \partial; \partial)$.
- `Papers.arxiv_2503_12523.DfMLFormula`, `Papers.arxiv_2503_12523.DfMLSequent`,
  `Papers.arxiv_2503_12523.DfMLFormula.eval`, `Papers.arxiv_2503_12523.DfMLProof`,
  `Papers.arxiv_2503_12523.LindenbaumAlgebra`: DfML syntax, algebraic semantics, minimal sound
  proof system, Lindenbaum--Tarski modal lattice, and algebraic completeness.
- `Papers.arxiv_2503_12523.DfMLTable1RawProof`: literal transcription of Table 1 from the
  source for errata analysis.

## Source correspondence

- `main.tex`: normal lattice
  operators of distribution type $\delta$, modal lattices (axioms `D\Box`, `N\Box`, `D\Diamond`,
  `N\Diamond`, `N\tdown`, `D\tdown`, `A1`, `A2`, `N`), language
  $\mathcal{L}_{\Box\Diamond}^{\tdown\ra}$, proof system (Table 1 `\label{proof system}`), and
  Lindenbaum--Tarski modal lattice.

## Formalization Notes

Table 1 in `arXiv:2503.12523v1` includes the rule
$(\varphi \vdash \psi) / (\vdash \varphi \rightarrow \psi)$, which is unsound for arbitrary
modal lattices (and sorted frames without additional frame conditions), and writes
$(\varphi \vee \psi) \rightarrow \vartheta \vdash (\varphi \rightarrow \vartheta) \wedge
(\psi \rightarrow \vartheta)$ (already derivable from monotonicity/antitonicity of implication)
instead of the converse $(\varphi \rightarrow \vartheta) \wedge (\psi \rightarrow \vartheta)
\vdash (\varphi \vee \psi) \rightarrow \vartheta$ needed for axiom `(A1)` in the
Lindenbaum--Tarski algebra. `DfMLProof` repairs Table 1 by dropping the unsound rule and including
the `(A1)` converse rule; the literal Table 1 calculus is preserved in `DfMLTable1RawProof` for
counterexample verification.
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

section DistributionTypes

universe u v

/-- The two polarity sorts `1` (`one`) and `∂` (`dual`). -/
inductive FrameSort : Type
  | one : FrameSort
  | dual : FrameSort
  deriving DecidableEq, Repr, Inhabited

namespace FrameSort

/-- Involution swapping the two sorts `one` and `dual`. -/
def flip : FrameSort → FrameSort
  | .one => .dual
  | .dual => .one

/-- Flipping `one` gives `dual`. -/
@[simp, grind =] lemma flip_one : FrameSort.one.flip = .dual := rfl

/-- Flipping `dual` gives `one`. -/
@[simp, grind =] lemma flip_dual : FrameSort.dual.flip = .one := rfl

/-- Double sort flip equals the original sort. -/
@[simp, grind =] lemma flip_flip (s : FrameSort) : s.flip.flip = s := by
  cases s <;> rfl

/-- Sort flipping is injective. -/
lemma flip_injective : Function.Injective flip := fun a b h ↦ by
  cases a <;> cases b <;> simp_all

/-- Flipping a sort produces a distinct sort. -/
@[simp] lemma flip_ne_self (s : FrameSort) : s.flip ≠ s := by
  cases s <;> decide

/-- Explicit equivalence between `FrameSort` and `Bool`. -/
def equivBool : FrameSort ≃ Bool where
  toFun | .one => true | .dual => false
  invFun | true => .one | false => .dual
  left_inv s := by cases s <;> rfl
  right_inv b := by cases b <;> rfl

/-- `FrameSort` has exactly two inhabitants, hence is nontrivial. -/
instance instNontrivial : Nontrivial FrameSort :=
  ⟨⟨.one, .dual, fun h ↦ by cases h⟩⟩

/-- Canonical `Fintype` instance on `FrameSort` via `equivBool`. -/
instance instFintype : Fintype FrameSort :=
  Fintype.ofEquiv Bool equivBool.symm

end FrameSort

/-- Lattice assigned to sort `s`: `L` at sort `one`, and the order-dual `Lᵒᵈ` at sort `dual`. -/
@[simp] abbrev latticeAt (L : Type u) : FrameSort → Type u
  | .one => L
  | .dual => Lᵒᵈ

/-- Distribution type `δ = (j₁, …, jₙ; j_{n+1}) ∈ {1, ∂}^{n+1}` of an `n`-ary normal lattice
operator. -/
@[ext] structure DistType (n : ℕ) : Type where
  /-- Sorts of the `n` input arguments. -/
  inputs : Fin n → FrameSort
  /-- Output sort. -/
  output : FrameSort

namespace DistType

/-- Distribution type of a unary lattice operator `(s₁; s₂)`. -/
def of1 (s₁ s₂ : FrameSort) : DistType 1 where
  inputs _ := s₁
  output := s₂

/-- Distribution type of a binary lattice operator `(s₁, s₂; s₃)`. -/
def of2 (s₁ s₂ s₃ : FrameSort) : DistType 2 where
  inputs i := if i = 0 then s₁ else s₂
  output := s₃

end DistType

/-- Normal additive map between join-semilattices with bottom: preserves `⊥` and binary joins
`⊔`. -/
def IsNormalAdditive {A : Type u} {B : Type v} [SemilatticeSup A] [OrderBot A]
    [SemilatticeSup B] [OrderBot B] (f : A → B) : Prop :=
  f ⊥ = ⊥ ∧ ∀ a b : A, f (a ⊔ b) = f a ⊔ f b

/-- Unfolding characterization of `IsNormalAdditive`. -/
@[grind =] lemma isNormalAdditive_iff {A : Type u} {B : Type v} [SemilatticeSup A] [OrderBot A]
    [SemilatticeSup B] [OrderBot B] {f : A → B} :
    IsNormalAdditive f ↔ f ⊥ = ⊥ ∧ ∀ a b : A, f (a ⊔ b) = f a ⊔ f b := Iff.rfl

/-- Converting a map `f : L → L` into a map `latticeAt L s₁ → latticeAt L s₂`. -/
def asSortedMap {L : Type u} (s₁ s₂ : FrameSort) (f : L → L) :
    latticeAt L s₁ → latticeAt L s₂ :=
  match s₁, s₂ with
  | .one, .one => f
  | .one, .dual => fun x ↦ OrderDual.toDual (f x)
  | .dual, .one => fun x ↦ f (OrderDual.ofDual x)
  | .dual, .dual => fun x ↦ OrderDual.toDual (f (OrderDual.ofDual x))

/-- An `n`-ary operation `op : (Fin n → L) → L` on a bounded lattice `L` is a normal lattice
operator of distribution type `δ` iff holding any `n - 1` arguments fixed yields a normal additive
map `L^{inputs k} → L^{output}`. -/
def IsNormalLatticeOp {L : Type u} [Lattice L] [BoundedOrder L] {n : ℕ} (δ : DistType n)
    (op : (Fin n → L) → L) : Prop :=
  ∀ (k : Fin n) (args : Fin n → L),
    let f : L → L := fun x ↦ op (fun i ↦ if i = k then x else args i)
    match δ.inputs k, δ.output with
    | .one, .one => f ⊥ = ⊥ ∧ ∀ a b : L, f (a ⊔ b) = f a ⊔ f b
    | .one, .dual => f ⊥ = ⊤ ∧ ∀ a b : L, f (a ⊔ b) = f a ⊓ f b
    | .dual, .one => f ⊤ = ⊥ ∧ ∀ a b : L, f (a ⊓ b) = f a ⊔ f b
    | .dual, .dual => f ⊤ = ⊤ ∧ ∀ a b : L, f (a ⊓ b) = f a ⊓ f b

/-- Characterization of unary normal lattice operators of distribution type `(∂; ∂)` (`□`). -/
theorem isNormalLatticeOp_box_iff {L : Type u} [Lattice L] [BoundedOrder L] (box : L → L) :
    IsNormalLatticeOp (DistType.of1 .dual .dual) (fun xs ↦ box (xs 0)) ↔
      box ⊤ = ⊤ ∧ ∀ a b : L, box (a ⊓ b) = box a ⊓ box b := by
  constructor
  · intro h
    have h0 := h 0 (fun _ ↦ ⊥)
    simpa [DistType.of1] using h0
  · rintro ⟨htop, hinf⟩ k args
    fin_cases k
    simpa [DistType.of1] using ⟨htop, hinf⟩

/-- Characterization of unary normal lattice operators of distribution type `(1; 1)` (`◇`). -/
theorem isNormalLatticeOp_dia_iff {L : Type u} [Lattice L] [BoundedOrder L] (dia : L → L) :
    IsNormalLatticeOp (DistType.of1 .one .one) (fun xs ↦ dia (xs 0)) ↔
      dia ⊥ = ⊥ ∧ ∀ a b : L, dia (a ⊔ b) = dia a ⊔ dia b := by
  constructor
  · intro h
    have h0 := h 0 (fun _ ↦ ⊥)
    simpa [DistType.of1] using h0
  · rintro ⟨hbot, hsup⟩ k args
    fin_cases k
    simpa [DistType.of1] using ⟨hbot, hsup⟩

/-- Characterization of unary normal lattice operators of distribution type `(1; ∂)` (`▽`). -/
theorem isNormalLatticeOp_wn_iff {L : Type u} [Lattice L] [BoundedOrder L] (wn : L → L) :
    IsNormalLatticeOp (DistType.of1 .one .dual) (fun xs ↦ wn (xs 0)) ↔
      wn ⊥ = ⊤ ∧ ∀ a b : L, wn (a ⊔ b) = wn a ⊓ wn b := by
  constructor
  · intro h
    have h0 := h 0 (fun _ ↦ ⊥)
    simpa [DistType.of1] using h0
  · rintro ⟨htop, hsup⟩ k args
    fin_cases k
    simpa [DistType.of1] using ⟨htop, hsup⟩

/-- Characterization of binary normal lattice operators of distribution type `(1, ∂; ∂)` (`→`). -/
theorem isNormalLatticeOp_imp_iff {L : Type u} [Lattice L] [BoundedOrder L] (imp : L → L → L) :
    IsNormalLatticeOp (DistType.of2 .one .dual .dual) (fun xs ↦ imp (xs 0) (xs 1)) ↔
      (∀ b : L, imp ⊥ b = ⊤) ∧
      (∀ a : L, imp a ⊤ = ⊤) ∧
      (∀ a b c : L, imp (a ⊔ b) c = imp a c ⊓ imp b c) ∧
      (∀ a b c : L, imp a (b ⊓ c) = imp a b ⊓ imp a c) := by
  constructor
  · intro h
    have h0 (c : L) := h 0 (fun _ ↦ c)
    have h1 (a : L) := h 1 (fun _ ↦ a)
    simp only [DistType.of2, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Fin.reduceEq] at h0 h1
    exact ⟨fun b ↦ (h0 b).1, fun a ↦ (h1 a).1, fun a b c ↦ (h0 c).2 a b,
      fun a b c ↦ (h1 a).2 b c⟩
  · rintro ⟨hbot, htop, hsup, hinf⟩ k args
    fin_cases k
    · simpa [DistType.of2] using ⟨hbot (args 1), fun a b ↦ hsup a b (args 1)⟩
    · simpa [DistType.of2] using ⟨htop (args 0), fun b c ↦ hinf (args 0) b c⟩

end DistributionTypes

section ModalLatticeSection

universe u v

/-- Implicative modal lattice with a quasi-complementation operation: a bounded lattice equipped
with normal lattice operators `box` of type `(∂; ∂)`, `dia` of type `(1; 1)`, `wn` of type
`(1; ∂)`, and `imp` of type `(1, ∂; ∂)`. -/
class ModalLattice (L : Type u) extends Lattice L, BoundedOrder L where
  /-- Necessity operator `□` of distribution type `(∂; ∂)`. -/
  box : L → L
  /-- Possibility operator `◇` of distribution type `(1; 1)`. -/
  dia : L → L
  /-- Quasi-complementation (weak negation) operator `▽` of distribution type `(1; ∂)`. -/
  wn : L → L
  /-- Implication operator `→` of distribution type `(1, ∂; ∂)`. -/
  imp : L → L → L
  /-- `(D□)`: `box (a ⊓ b) = box a ⊓ box b`. -/
  box_inf : ∀ a b : L, box (a ⊓ b) = box a ⊓ box b
  /-- `(N□)`: `box ⊤ = ⊤`. -/
  box_top : box ⊤ = ⊤
  /-- `(D◇)`: `dia (a ⊔ b) = dia a ⊔ dia b`. -/
  dia_sup : ∀ a b : L, dia (a ⊔ b) = dia a ⊔ dia b
  /-- `(N◇)`: `dia ⊥ = ⊥`. -/
  dia_bot : dia ⊥ = ⊥
  /-- `(N▽)`: `wn ⊥ = ⊤`. -/
  wn_bot : wn ⊥ = ⊤
  /-- `(D▽)`: `wn (a ⊔ b) = wn a ⊓ wn b`. -/
  wn_sup : ∀ a b : L, wn (a ⊔ b) = wn a ⊓ wn b
  /-- `(A1)`: `(a ⊔ b) → c = (a → c) ⊓ (b → c)`. -/
  imp_sup_left : ∀ a b c : L, imp (a ⊔ b) c = imp a c ⊓ imp b c
  /-- `(A2)`: `a → (b ⊓ c) = (a → b) ⊓ (a → c)`. -/
  imp_inf_right : ∀ a b c : L, imp a (b ⊓ c) = imp a b ⊓ imp a c
  /-- `(N₁)`: `⊥ → a = ⊤`. -/
  bot_imp : ∀ a : L, imp ⊥ a = ⊤
  /-- `(N₂)`: `a → ⊤ = ⊤`. -/
  imp_top : ∀ a : L, imp a ⊤ = ⊤

namespace ModalLattice

attribute [simp] box_inf box_top dia_sup dia_bot wn_bot wn_sup
  imp_sup_left imp_inf_right bot_imp imp_top

variable {L : Type u} [ModalLattice L]

/-- Monotonicity of `box`. -/
theorem box_mono : Monotone (box : L → L) := by
  intro a b hab
  rw [← inf_eq_left.mpr hab, box_inf]
  exact inf_le_right

/-- Monotonicity of `dia`. -/
theorem dia_mono : Monotone (dia : L → L) := by
  intro a b hab
  rw [← sup_eq_right.mpr hab, dia_sup]
  exact le_sup_left

/-- Antitonicity of `wn`. -/
theorem wn_anti : Antitone (wn : L → L) := by
  intro a b hab
  rw [← sup_eq_right.mpr hab, wn_sup]
  exact inf_le_left

/-- Antitonicity of `imp` in its first argument. -/
theorem imp_anti_left (c : L) : Antitone (fun a : L ↦ imp a c) := by
  intro a b hab
  dsimp only
  rw [← sup_eq_right.mpr hab, imp_sup_left]
  exact inf_le_left

/-- Monotonicity of `imp` in its second argument. -/
theorem imp_mono_right (a : L) : Monotone (fun b : L ↦ imp a b) := by
  intro b c hbc
  dsimp only
  rw [← inf_eq_left.mpr hbc, imp_inf_right]
  exact inf_le_right

/-- Mixed variance monotonicity of `imp`. -/
theorem imp_le_imp {a b c d : L} (hab : b ≤ a) (hcd : c ≤ d) : imp a c ≤ imp b d :=
  (imp_anti_left c hab).trans (imp_mono_right b hcd)

/-- `box` is a normal lattice operator of distribution type `(∂; ∂)`. -/
theorem isNormalLatticeOp_box :
    IsNormalLatticeOp (DistType.of1 .dual .dual) (fun xs : Fin 1 → L ↦ box (xs 0)) :=
  (isNormalLatticeOp_box_iff box).mpr ⟨box_top, box_inf⟩

/-- `dia` is a normal lattice operator of distribution type `(1; 1)`. -/
theorem isNormalLatticeOp_dia :
    IsNormalLatticeOp (DistType.of1 .one .one) (fun xs : Fin 1 → L ↦ dia (xs 0)) :=
  (isNormalLatticeOp_dia_iff dia).mpr ⟨dia_bot, dia_sup⟩

/-- `wn` is a normal lattice operator of distribution type `(1; ∂)`. -/
theorem isNormalLatticeOp_wn :
    IsNormalLatticeOp (DistType.of1 .one .dual) (fun xs : Fin 1 → L ↦ wn (xs 0)) :=
  (isNormalLatticeOp_wn_iff wn).mpr ⟨wn_bot, wn_sup⟩

/-- `imp` is a normal lattice operator of distribution type `(1, ∂; ∂)`. -/
theorem isNormalLatticeOp_imp :
    IsNormalLatticeOp (DistType.of2 .one .dual .dual)
      (fun xs : Fin 2 → L ↦ imp (xs 0) (xs 1)) :=
  (isNormalLatticeOp_imp_iff imp).mpr ⟨bot_imp, imp_top, imp_sup_left, imp_inf_right⟩

/-- Constructing a `ModalLattice` directly from normal lattice operators of exact distribution
types. -/
@[instance_reducible]
def ofNormalLatticeOps {L₀ : Type u} [Lattice L₀] [BoundedOrder L₀]
    (box₀ : L₀ → L₀)
    (hbox : IsNormalLatticeOp (DistType.of1 .dual .dual) (fun xs ↦ box₀ (xs 0)))
    (dia₀ : L₀ → L₀)
    (hdia : IsNormalLatticeOp (DistType.of1 .one .one) (fun xs ↦ dia₀ (xs 0)))
    (wn₀ : L₀ → L₀)
    (hwn : IsNormalLatticeOp (DistType.of1 .one .dual) (fun xs ↦ wn₀ (xs 0)))
    (imp₀ : L₀ → L₀ → L₀)
    (himp : IsNormalLatticeOp (DistType.of2 .one .dual .dual) (fun xs ↦ imp₀ (xs 0) (xs 1))) :
    ModalLattice L₀ where
  box := box₀
  dia := dia₀
  wn := wn₀
  imp := imp₀
  box_inf := ((isNormalLatticeOp_box_iff box₀).mp hbox).2
  box_top := ((isNormalLatticeOp_box_iff box₀).mp hbox).1
  dia_sup := ((isNormalLatticeOp_dia_iff dia₀).mp hdia).2
  dia_bot := ((isNormalLatticeOp_dia_iff dia₀).mp hdia).1
  wn_bot := ((isNormalLatticeOp_wn_iff wn₀).mp hwn).1
  wn_sup := ((isNormalLatticeOp_wn_iff wn₀).mp hwn).2
  imp_sup_left := ((isNormalLatticeOp_imp_iff imp₀).mp himp).2.2.1
  imp_inf_right := ((isNormalLatticeOp_imp_iff imp₀).mp himp).2.2.2
  bot_imp := ((isNormalLatticeOp_imp_iff imp₀).mp himp).1
  imp_top := ((isNormalLatticeOp_imp_iff imp₀).mp himp).2.1

/-- Canonical `ModalLattice` structure on `ULift L` lifting `ModalLattice L` to any universe. -/
instance instULift {L₀ : Type u} [ModalLattice L₀] : ModalLattice (ULift.{v} L₀) where
  box x := ULift.up (box x.down)
  dia x := ULift.up (dia x.down)
  wn x := ULift.up (wn x.down)
  imp x y := ULift.up (imp x.down y.down)
  box_inf a b := congrArg ULift.up (box_inf a.down b.down)
  box_top := congrArg ULift.up box_top
  dia_sup a b := congrArg ULift.up (dia_sup a.down b.down)
  dia_bot := congrArg ULift.up dia_bot
  wn_bot := congrArg ULift.up wn_bot
  wn_sup a b := congrArg ULift.up (wn_sup a.down b.down)
  imp_sup_left a b c := congrArg ULift.up (imp_sup_left a.down b.down c.down)
  imp_inf_right a b c := congrArg ULift.up (imp_inf_right a.down b.down c.down)
  bot_imp a := congrArg ULift.up (bot_imp a.down)
  imp_top a := congrArg ULift.up (imp_top a.down)

end ModalLattice

end ModalLatticeSection

section SyntaxAndSemantics

universe u

/-- Propositional language `ℒ_{□◇}^{▽→}` of distribution-free modal logic (DfML). -/
inductive DfMLFormula : Type
  /-- Propositional variable `pᵢ` for `i : ℕ`. -/
  | var (i : ℕ) : DfMLFormula
  /-- Verum `⊤`. -/
  | top : DfMLFormula
  /-- Falsum `⊥`. -/
  | bot : DfMLFormula
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : DfMLFormula) : DfMLFormula
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : DfMLFormula) : DfMLFormula
  /-- Necessity `■ φ` (`\bb`). -/
  | box (φ : DfMLFormula) : DfMLFormula
  /-- Possibility `◆ φ` (`\dd`). -/
  | dia (φ : DfMLFormula) : DfMLFormula
  /-- Quasi-complementation / weak negation `▼ φ` (`\ttdown`). -/
  | wn (φ : DfMLFormula) : DfMLFormula
  /-- Implication `φ ↣ ψ` (`\rfspoon`). -/
  | imp (φ ψ : DfMLFormula) : DfMLFormula
  deriving DecidableEq, Repr, Inhabited

namespace DfMLFormula

/-- Fragment `ℒ_{□◇}` containing only necessity and possibility (no weak negation or implication).
-/
def IsBoxDia : DfMLFormula → Prop
  | .var _ => True
  | .top => True
  | .bot => True
  | .and φ ψ => φ.IsBoxDia ∧ ψ.IsBoxDia
  | .or φ ψ => φ.IsBoxDia ∧ ψ.IsBoxDia
  | .box φ => φ.IsBoxDia
  | .dia φ => φ.IsBoxDia
  | .wn _ => False
  | .imp _ _ => False

/-- Decidability of `IsBoxDia`. -/
instance instDecidablePredIsBoxDia : DecidablePred IsBoxDia
  | .var _ => inferInstanceAs (Decidable True)
  | .top => inferInstanceAs (Decidable True)
  | .bot => inferInstanceAs (Decidable True)
  | .and φ ψ =>
    @instDecidableAnd _ _ (instDecidablePredIsBoxDia φ) (instDecidablePredIsBoxDia ψ)
  | .or φ ψ =>
    @instDecidableAnd _ _ (instDecidablePredIsBoxDia φ) (instDecidablePredIsBoxDia ψ)
  | .box φ => instDecidablePredIsBoxDia φ
  | .dia φ => instDecidablePredIsBoxDia φ
  | .wn _ => inferInstanceAs (Decidable False)
  | .imp _ _ => inferInstanceAs (Decidable False)

/-- Implication-free fragment of DfML (including `■`, `◆`, and `▼`). -/
def IsImpFree : DfMLFormula → Prop
  | .var _ => True
  | .top => True
  | .bot => True
  | .and φ ψ => φ.IsImpFree ∧ ψ.IsImpFree
  | .or φ ψ => φ.IsImpFree ∧ ψ.IsImpFree
  | .box φ => φ.IsImpFree
  | .dia φ => φ.IsImpFree
  | .wn φ => φ.IsImpFree
  | .imp _ _ => False

/-- Decidability of `IsImpFree`. -/
instance instDecidablePredIsImpFree : DecidablePred IsImpFree
  | .var _ => inferInstanceAs (Decidable True)
  | .top => inferInstanceAs (Decidable True)
  | .bot => inferInstanceAs (Decidable True)
  | .and φ ψ =>
    @instDecidableAnd _ _ (instDecidablePredIsImpFree φ) (instDecidablePredIsImpFree ψ)
  | .or φ ψ =>
    @instDecidableAnd _ _ (instDecidablePredIsImpFree φ) (instDecidablePredIsImpFree ψ)
  | .box φ => instDecidablePredIsImpFree φ
  | .dia φ => instDecidablePredIsImpFree φ
  | .wn φ => instDecidablePredIsImpFree φ
  | .imp _ _ => inferInstanceAs (Decidable False)

/-- Every `IsBoxDia` formula is `IsImpFree`. -/
theorem IsBoxDia.isImpFree {φ : DfMLFormula} (h : φ.IsBoxDia) : φ.IsImpFree := by
  induction φ with
  | var _ | top | bot => trivial
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | box _ ih | dia _ ih => exact ih h
  | wn _ => exact False.elim h
  | imp _ _ => exact False.elim h

/-- Single-variable syntactic substitution `φ.subst θ p` (`φ[θ / p]`). -/
@[simp] def subst : DfMLFormula → DfMLFormula → ℕ → DfMLFormula
  | .var i, θ, p => if i = p then θ else .var i
  | .top, _, _ => .top
  | .bot, _, _ => .bot
  | .and φ ψ, θ, p => .and (φ.subst θ p) (ψ.subst θ p)
  | .or φ ψ, θ, p => .or (φ.subst θ p) (ψ.subst θ p)
  | .box φ, θ, p => .box (φ.subst θ p)
  | .dia φ, θ, p => .dia (φ.subst θ p)
  | .wn φ, θ, p => .wn (φ.subst θ p)
  | .imp φ ψ, θ, p => .imp (φ.subst θ p) (ψ.subst θ p)

/-- Algebraic evaluation of a DfML formula in a modal lattice `L` under valuation `v : ℕ → L`. -/
@[simp] def eval {L : Type u} [ModalLattice L] (v : ℕ → L) : DfMLFormula → L
  | .var i => v i
  | .top => ⊤
  | .bot => ⊥
  | .and φ ψ => φ.eval v ⊓ ψ.eval v
  | .or φ ψ => φ.eval v ⊔ ψ.eval v
  | .box φ => ModalLattice.box (φ.eval v)
  | .dia φ => ModalLattice.dia (φ.eval v)
  | .wn φ => ModalLattice.wn (φ.eval v)
  | .imp φ ψ => ModalLattice.imp (φ.eval v) (ψ.eval v)

/-- Evaluation of a substituted formula `φ.subst θ p` equals evaluation under the updated
valuation. -/
@[simp] theorem eval_subst {L : Type u} [ModalLattice L] (v : ℕ → L) (θ φ : DfMLFormula)
    (p : ℕ) :
    (φ.subst θ p).eval v = φ.eval (fun i ↦ if i = p then θ.eval v else v i) := by
  induction φ with
  | var i => by_cases hi : i = p <;> simp [hi]
  | top | bot => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ ih | dia _ ih | wn _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

end DfMLFormula

/-- Single-premiss single-conclusion DfML sequent `φ ⊢ ψ`. -/
@[ext] structure DfMLSequent : Type where
  /-- Antecedent formula. -/
  ant : DfMLFormula
  /-- Consequent formula. -/
  cons : DfMLFormula
  deriving DecidableEq, Repr, Inhabited

/-- Validity of a DfML sequent in a modal lattice `L`. -/
def DfMLSequent.ValidInModalLattice (s : DfMLSequent) (L : Type u) [ModalLattice L] : Prop :=
  ∀ v : ℕ → L, s.ant.eval v ≤ s.cons.eval v

/-- Unfolding characterization of `DfMLSequent.ValidInModalLattice`. -/
@[simp, grind =] lemma DfMLSequent.validInModalLattice_iff (s : DfMLSequent) (L : Type u)
    [ModalLattice L] :
    s.ValidInModalLattice L ↔ ∀ v : ℕ → L, s.ant.eval v ≤ s.cons.eval v := Iff.rfl

end SyntaxAndSemantics

section ProofSystemAndLindenbaumTarski

universe u

/-- Repaired minimal sound proof system for DfML (`Table 1` with the unsound deduction rule
`(φ ⊢ ψ) / (⊢ φ ↣ ψ)` removed and the missing `(A1)` converse rule
`(φ ↣ ϑ) ∧ (ψ ↣ ϑ) ⊢ (φ ∨ ψ) ↣ ϑ` included so that the Lindenbaum--Tarski algebra is a
`ModalLattice`). -/
inductive DfMLProof : DfMLFormula → DfMLFormula → Prop
  | refl (φ : DfMLFormula) : DfMLProof φ φ
  | or_inl (φ ψ : DfMLFormula) : DfMLProof φ (.or φ ψ)
  | or_inr (φ ψ : DfMLFormula) : DfMLProof ψ (.or φ ψ)
  | le_top (φ : DfMLFormula) : DfMLProof φ .top
  | and_inl (φ ψ : DfMLFormula) : DfMLProof (.and φ ψ) φ
  | and_inr (φ ψ : DfMLFormula) : DfMLProof (.and φ ψ) ψ
  | bot_le (φ : DfMLFormula) : DfMLProof .bot φ
  | subst {φ ψ : DfMLFormula} (θ : DfMLFormula) (p : ℕ) :
      DfMLProof φ ψ → DfMLProof (φ.subst θ p) (ψ.subst θ p)
  | cut {φ ψ ϑ : DfMLFormula} : DfMLProof φ ψ → DfMLProof ψ ϑ → DfMLProof φ ϑ
  | or_elim {φ ψ ϑ : DfMLFormula} :
      DfMLProof φ ϑ → DfMLProof ψ ϑ → DfMLProof (.or φ ψ) ϑ
  | and_intro {φ ψ ϑ : DfMLFormula} :
      DfMLProof φ ψ → DfMLProof φ ϑ → DfMLProof φ (.and ψ ϑ)
  | dia_bot : DfMLProof (.dia .bot) .bot
  | dia_or (φ ψ : DfMLFormula) : DfMLProof (.dia (.or φ ψ)) (.or (.dia φ) (.dia ψ))
  | dia_mono {φ ψ : DfMLFormula} : DfMLProof φ ψ → DfMLProof (.dia φ) (.dia ψ)
  | top_box : DfMLProof .top (.box .top)
  | box_and (φ ψ : DfMLFormula) : DfMLProof (.and (.box φ) (.box ψ)) (.box (.and φ ψ))
  | box_mono {φ ψ : DfMLFormula} : DfMLProof φ ψ → DfMLProof (.box φ) (.box ψ)
  | top_wn : DfMLProof .top (.wn .bot)
  | wn_or (φ ψ : DfMLFormula) : DfMLProof (.and (.wn φ) (.wn ψ)) (.wn (.or φ ψ))
  | wn_anti {φ ψ : DfMLFormula} : DfMLProof φ ψ → DfMLProof (.wn ψ) (.wn φ)
  | top_bot_imp (φ : DfMLFormula) : DfMLProof .top (.imp .bot φ)
  | top_imp_top (φ : DfMLFormula) : DfMLProof .top (.imp φ .top)
  | imp_or_left (φ ψ ϑ : DfMLFormula) :
      DfMLProof (.and (.imp φ ϑ) (.imp ψ ϑ)) (.imp (.or φ ψ) ϑ)
  | imp_and_right (ϑ φ ψ : DfMLFormula) :
      DfMLProof (.and (.imp ϑ φ) (.imp ϑ ψ)) (.imp ϑ (.and φ ψ))
  | imp_mono {φ ψ ϑ χ : DfMLFormula} :
      DfMLProof ψ φ → DfMLProof ϑ χ → DfMLProof (.imp φ ϑ) (.imp ψ χ)

/-- Literal Table 1 proof system from `arXiv:2503.12523v1`, recorded for
errata comparison (includes `(φ ⊢ ψ) / (⊤ ⊢ φ ↣ ψ)` and only `(φ ∨ ψ) ↣ ϑ ⊢ (φ ↣ ϑ) ∧ (ψ ↣ ϑ)`).
-/
inductive DfMLTable1RawProof : DfMLFormula → DfMLFormula → Prop
  | refl (φ : DfMLFormula) : DfMLTable1RawProof φ φ
  | or_inl (φ ψ : DfMLFormula) : DfMLTable1RawProof φ (.or φ ψ)
  | or_inr (φ ψ : DfMLFormula) : DfMLTable1RawProof ψ (.or φ ψ)
  | le_top (φ : DfMLFormula) : DfMLTable1RawProof φ .top
  | and_inl (φ ψ : DfMLFormula) : DfMLTable1RawProof (.and φ ψ) φ
  | and_inr (φ ψ : DfMLFormula) : DfMLTable1RawProof (.and φ ψ) ψ
  | bot_le (φ : DfMLFormula) : DfMLTable1RawProof .bot φ
  | subst {φ ψ : DfMLFormula} (θ : DfMLFormula) (p : ℕ) :
      DfMLTable1RawProof φ ψ → DfMLTable1RawProof (φ.subst θ p) (ψ.subst θ p)
  | cut {φ ψ ϑ : DfMLFormula} :
      DfMLTable1RawProof φ ψ → DfMLTable1RawProof ψ ϑ → DfMLTable1RawProof φ ϑ
  | or_elim {φ ψ ϑ : DfMLFormula} :
      DfMLTable1RawProof φ ϑ → DfMLTable1RawProof ψ ϑ → DfMLTable1RawProof (.or φ ψ) ϑ
  | and_intro {φ ψ ϑ : DfMLFormula} :
      DfMLTable1RawProof φ ψ → DfMLTable1RawProof φ ϑ → DfMLTable1RawProof φ (.and ψ ϑ)
  | dia_bot : DfMLTable1RawProof (.dia .bot) .bot
  | dia_or (φ ψ : DfMLFormula) :
      DfMLTable1RawProof (.dia (.or φ ψ)) (.or (.dia φ) (.dia ψ))
  | dia_mono {φ ψ : DfMLFormula} :
      DfMLTable1RawProof φ ψ → DfMLTable1RawProof (.dia φ) (.dia ψ)
  | top_box : DfMLTable1RawProof .top (.box .top)
  | box_and (φ ψ : DfMLFormula) :
      DfMLTable1RawProof (.and (.box φ) (.box ψ)) (.box (.and φ ψ))
  | box_mono {φ ψ : DfMLFormula} :
      DfMLTable1RawProof φ ψ → DfMLTable1RawProof (.box φ) (.box ψ)
  | top_wn : DfMLTable1RawProof .top (.wn .bot)
  | wn_or (φ ψ : DfMLFormula) :
      DfMLTable1RawProof (.and (.wn φ) (.wn ψ)) (.wn (.or φ ψ))
  | wn_anti {φ ψ : DfMLFormula} :
      DfMLTable1RawProof φ ψ → DfMLTable1RawProof (.wn ψ) (.wn φ)
  | top_bot_imp (φ : DfMLFormula) : DfMLTable1RawProof .top (.imp .bot φ)
  | top_imp_top (φ : DfMLFormula) : DfMLTable1RawProof .top (.imp φ .top)
  | imp_or_left_printed (φ ψ ϑ : DfMLFormula) :
      DfMLTable1RawProof (.imp (.or φ ψ) ϑ) (.and (.imp φ ϑ) (.imp ψ ϑ))
  | imp_and_right (ϑ φ ψ : DfMLFormula) :
      DfMLTable1RawProof (.and (.imp ϑ φ) (.imp ϑ ψ)) (.imp ϑ (.and φ ψ))
  | ded_imp {φ ψ : DfMLFormula} :
      DfMLTable1RawProof φ ψ → DfMLTable1RawProof .top (.imp φ ψ)
  | imp_mono {φ ψ ϑ χ : DfMLFormula} :
      DfMLTable1RawProof ψ φ → DfMLTable1RawProof ϑ χ → DfMLTable1RawProof (.imp φ ϑ) (.imp ψ χ)

namespace DfMLProof

/-- Algebraic soundness of `DfMLProof` in every `ModalLattice`. -/
theorem sound_modalLattice {φ ψ : DfMLFormula} (h : DfMLProof φ ψ)
    (L : Type u) [ModalLattice L] :
    (DfMLSequent.mk φ ψ).ValidInModalLattice L := by
  intro v
  induction h generalizing v with
  | refl => exact le_rfl
  | or_inl => exact le_sup_left
  | or_inr => exact le_sup_right
  | le_top => exact _root_.le_top
  | and_inl => exact inf_le_left
  | and_inr => exact inf_le_right
  | bot_le => exact _root_.bot_le
  | subst θ p _ ih =>
    simpa only [DfMLFormula.eval_subst] using ih (fun i ↦ if i = p then θ.eval v else v i)
  | cut _ _ ih₁ ih₂ => exact (ih₁ v).trans (ih₂ v)
  | or_elim _ _ ih₁ ih₂ => exact sup_le (ih₁ v) (ih₂ v)
  | and_intro _ _ ih₁ ih₂ => exact le_inf (ih₁ v) (ih₂ v)
  | dia_bot => simp
  | dia_or φ₁ φ₂ => simp
  | dia_mono _ ih => exact ModalLattice.dia_mono (ih v)
  | top_box => simp
  | box_and φ₁ φ₂ => simp
  | box_mono _ ih => exact ModalLattice.box_mono (ih v)
  | top_wn => simp
  | wn_or φ₁ φ₂ => simp
  | wn_anti _ ih => exact ModalLattice.wn_anti (ih v)
  | top_bot_imp φ₁ => simp
  | top_imp_top φ₁ => simp
  | imp_or_left φ₁ φ₂ φ₃ => simp
  | imp_and_right φ₁ φ₂ φ₃ => simp
  | imp_mono _ _ ih₁ ih₂ => exact ModalLattice.imp_le_imp (ih₁ v) (ih₂ v)

/-- Derivable reverse direction `(φ ∨ ψ) ↣ ϑ ⊢ (φ ↣ ϑ) ∧ (ψ ↣ ϑ)` in `DfMLProof`. -/
theorem imp_or_left_converse (φ ψ ϑ : DfMLFormula) :
    DfMLProof (.imp (.or φ ψ) ϑ) (.and (.imp φ ϑ) (.imp ψ ϑ)) :=
  .and_intro (.imp_mono (.or_inl φ ψ) (.refl ϑ)) (.imp_mono (.or_inr φ ψ) (.refl ϑ))

/-- Mutual provability relation `φ ≈ ψ ↔ (φ ⊢ ψ) ∧ (ψ ⊢ φ)`. -/
def equiv (φ ψ : DfMLFormula) : Prop :=
  DfMLProof φ ψ ∧ DfMLProof ψ φ

/-- Definitional expansion of `DfMLProof.equiv`. -/
lemma equiv_def (φ ψ : DfMLFormula) : equiv φ ψ = (DfMLProof φ ψ ∧ DfMLProof ψ φ) := rfl

/-- Reflexivity of mutual provability. -/
theorem equiv_refl (φ : DfMLFormula) : equiv φ φ := ⟨.refl φ, .refl φ⟩

/-- Symmetry of mutual provability. -/
theorem equiv_symm {φ ψ : DfMLFormula} (h : equiv φ ψ) : equiv ψ φ := ⟨h.2, h.1⟩

/-- Transitivity of mutual provability. -/
theorem equiv_trans {φ ψ ϑ : DfMLFormula} (h₁ : equiv φ ψ) (h₂ : equiv ψ ϑ) : equiv φ ϑ :=
  ⟨.cut h₁.1 h₂.1, .cut h₂.2 h₁.2⟩

end DfMLProof

/-- Equivalence relation `Setoid` of mutual provability on `DfMLFormula`. -/
def dfmlSetoid : Setoid DfMLFormula where
  r := DfMLProof.equiv
  iseqv := ⟨DfMLProof.equiv_refl, DfMLProof.equiv_symm, DfMLProof.equiv_trans⟩

/-- Lindenbaum--Tarski algebra of DfML: `DfMLFormula` modulo mutual provability. -/
abbrev LindenbaumAlgebra : Type := Quotient dfmlSetoid

namespace LindenbaumAlgebra

/-- Order relation on `LindenbaumAlgebra` induced by sequent derivability `φ ⊢ ψ`. -/
def le (a b : LindenbaumAlgebra) : Prop :=
  Quotient.liftOn₂ a b DfMLProof fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ .cut h₁.2 (.cut h h₂.1), fun h ↦ .cut h₁.1 (.cut h h₂.2)⟩

/-- Strict order relation on `LindenbaumAlgebra`. -/
def lt (a b : LindenbaumAlgebra) : Prop :=
  le a b ∧ ¬ le b a

/-- Meet operation on `LindenbaumAlgebra`. -/
def infOp (a b : LindenbaumAlgebra) : LindenbaumAlgebra :=
  Quotient.liftOn₂ a b (fun φ ψ ↦ ⟦.and φ ψ⟧) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound
      ⟨.and_intro (.cut (.and_inl _ _) h₁.1) (.cut (.and_inr _ _) h₂.1),
       .and_intro (.cut (.and_inl _ _) h₁.2) (.cut (.and_inr _ _) h₂.2)⟩

/-- Join operation on `LindenbaumAlgebra`. -/
def supOp (a b : LindenbaumAlgebra) : LindenbaumAlgebra :=
  Quotient.liftOn₂ a b (fun φ ψ ↦ ⟦.or φ ψ⟧) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound
      ⟨.or_elim (.cut h₁.1 (.or_inl _ _)) (.cut h₂.1 (.or_inr _ _)),
       .or_elim (.cut h₁.2 (.or_inl _ _)) (.cut h₂.2 (.or_inr _ _))⟩

/-- Box operation on `LindenbaumAlgebra`. -/
def boxOp (a : LindenbaumAlgebra) : LindenbaumAlgebra :=
  Quotient.liftOn a (fun φ ↦ ⟦.box φ⟧) fun _ _ h ↦
    Quotient.sound ⟨.box_mono h.1, .box_mono h.2⟩

/-- Diamond operation on `LindenbaumAlgebra`. -/
def diaOp (a : LindenbaumAlgebra) : LindenbaumAlgebra :=
  Quotient.liftOn a (fun φ ↦ ⟦.dia φ⟧) fun _ _ h ↦
    Quotient.sound ⟨.dia_mono h.1, .dia_mono h.2⟩

/-- Weak negation operation on `LindenbaumAlgebra`. -/
def wnOp (a : LindenbaumAlgebra) : LindenbaumAlgebra :=
  Quotient.liftOn a (fun φ ↦ ⟦.wn φ⟧) fun _ _ h ↦
    Quotient.sound ⟨.wn_anti h.2, .wn_anti h.1⟩

/-- Implication operation on `LindenbaumAlgebra`. -/
def impOp (a b : LindenbaumAlgebra) : LindenbaumAlgebra :=
  Quotient.liftOn₂ a b (fun φ ψ ↦ ⟦.imp φ ψ⟧) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound ⟨.imp_mono h₁.2 h₂.1, .imp_mono h₁.1 h₂.2⟩

/-- The Lindenbaum--Tarski algebra of DfML forms an implicative modal lattice with
quasi-complementation. -/
instance instModalLattice : ModalLattice LindenbaumAlgebra where
  le := le
  lt := lt
  le_refl a := Quotient.inductionOn a fun φ ↦ .refl φ
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ ↦ .cut h₁ h₂
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩
  lt_iff_le_not_ge _ _ := Iff.rfl
  inf := infOp
  sup := supOp
  top := ⟦.top⟧
  bot := ⟦.bot⟧
  inf_le_left a b := Quotient.inductionOn₂ a b fun φ ψ ↦ .and_inl φ ψ
  inf_le_right a b := Quotient.inductionOn₂ a b fun φ ψ ↦ .and_inr φ ψ
  le_inf a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ ↦ .and_intro h₁ h₂
  le_sup_left a b := Quotient.inductionOn₂ a b fun φ ψ ↦ .or_inl φ ψ
  le_sup_right a b := Quotient.inductionOn₂ a b fun φ ψ ↦ .or_inr φ ψ
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ ↦ .or_elim h₁ h₂
  le_top a := Quotient.inductionOn a fun φ ↦ .le_top φ
  bot_le a := Quotient.inductionOn a fun φ ↦ .bot_le φ
  box := boxOp
  dia := diaOp
  wn := wnOp
  imp := impOp
  box_inf a b := Quotient.inductionOn₂ a b fun φ ψ ↦ Quotient.sound
    ⟨.and_intro (.box_mono (.and_inl _ _)) (.box_mono (.and_inr _ _)), .box_and φ ψ⟩
  box_top := Quotient.sound ⟨.le_top _, .top_box⟩
  dia_sup a b := Quotient.inductionOn₂ a b fun φ ψ ↦ Quotient.sound
    ⟨.dia_or φ ψ, .or_elim (.dia_mono (.or_inl _ _)) (.dia_mono (.or_inr _ _))⟩
  dia_bot := Quotient.sound ⟨.dia_bot, .bot_le _⟩
  wn_bot := Quotient.sound ⟨.le_top _, .top_wn⟩
  wn_sup a b := Quotient.inductionOn₂ a b fun φ ψ ↦ Quotient.sound
    ⟨.and_intro (.wn_anti (.or_inl _ _)) (.wn_anti (.or_inr _ _)), .wn_or φ ψ⟩
  imp_sup_left a b c := Quotient.inductionOn₃ a b c fun φ ψ ϑ ↦ Quotient.sound
    ⟨DfMLProof.imp_or_left_converse φ ψ ϑ, .imp_or_left φ ψ ϑ⟩
  imp_inf_right a b c := Quotient.inductionOn₃ a b c fun ϑ φ ψ ↦ Quotient.sound
    ⟨.and_intro (.imp_mono (.refl ϑ) (.and_inl _ _)) (.imp_mono (.refl ϑ) (.and_inr _ _)),
     .imp_and_right ϑ φ ψ⟩
  bot_imp a := Quotient.inductionOn a fun φ ↦ Quotient.sound ⟨.le_top _, .top_bot_imp φ⟩
  imp_top a := Quotient.inductionOn a fun φ ↦ Quotient.sound ⟨.le_top _, .top_imp_top φ⟩

/-- Characterization of `≤` on `LindenbaumAlgebra` representatives. -/
@[simp, grind =] theorem mk_le_mk_iff (φ ψ : DfMLFormula) :
    (⟦φ⟧ : LindenbaumAlgebra) ≤ ⟦ψ⟧ ↔ DfMLProof φ ψ := Iff.rfl

/-- Canonical valuation sending `pᵢ` to `⟦.var i⟧` in `LindenbaumAlgebra`. -/
def canonicalVal (i : ℕ) : LindenbaumAlgebra := ⟦.var i⟧

/-- Under `canonicalVal`, every DfML formula evaluates to its own equivalence class. -/
@[simp] theorem eval_canonicalVal (φ : DfMLFormula) :
    φ.eval canonicalVal = (⟦φ⟧ : LindenbaumAlgebra) := by
  induction φ with
  | var => rfl
  | top => rfl
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact congrArg₂ (· ⊓ ·) ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact congrArg₂ (· ⊔ ·) ih₁ ih₂
  | box _ ih => exact congrArg ModalLattice.box ih
  | dia _ ih => exact congrArg ModalLattice.dia ih
  | wn _ ih => exact congrArg ModalLattice.wn ih
  | imp _ _ ih₁ ih₂ => exact congrArg₂ ModalLattice.imp ih₁ ih₂

/-- Completeness of `DfMLProof` with respect to all modal lattices. -/
theorem proof_iff_validInAllModalLattices (φ ψ : DfMLFormula) :
    DfMLProof φ ψ ↔
      ∀ (L : Type u) [ModalLattice L], (DfMLSequent.mk φ ψ).ValidInModalLattice L := by
  constructor
  · intro h L _
    exact h.sound_modalLattice L
  · intro h
    have hL := h (ULift.{u} LindenbaumAlgebra) (fun i ↦ ULift.up (canonicalVal i))
    have hval (χ : DfMLFormula) :
        χ.eval (fun i ↦ ULift.up.{u} (canonicalVal i)) = ULift.up (χ.eval canonicalVal) := by
      induction χ with
      | var => rfl
      | top => rfl
      | bot => rfl
      | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
      | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
      | box _ ih => simp [ih]; rfl
      | dia _ ih => simp [ih]; rfl
      | wn _ ih => simp [ih]; rfl
      | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]; rfl
    rw [hval, hval] at hL
    have hle : φ.eval canonicalVal ≤ ψ.eval canonicalVal := hL
    simpa [eval_canonicalVal] using hle

/-- Nontriviality of the Lindenbaum--Tarski modal lattice (`⊥ ≠ ⊤`), witnessed by evaluating
into `Bool`. -/
theorem nontrivial_lindenbaumAlgebra : Nontrivial LindenbaumAlgebra := by
  let _ : ModalLattice Bool := {
    box := id, dia := id, wn := (!·), imp := fun a b ↦ (!a) || b
    box_inf := fun _ _ ↦ rfl, box_top := rfl
    dia_sup := fun _ _ ↦ rfl, dia_bot := rfl
    wn_bot := rfl, wn_sup := fun a b ↦ by cases a <;> cases b <;> rfl
    imp_sup_left := fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl
    imp_inf_right := fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl
    bot_imp := fun _ ↦ rfl, imp_top := fun a ↦ by cases a <;> rfl
  }
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have hle : DfMLProof .top .bot := (mk_le_mk_iff .top .bot).mp (le_of_eq h.symm)
  have hbool : (true : Bool) ≤ false := hle.sound_modalLattice Bool (fun _ ↦ false)
  exact absurd hbool (by decide)

end LindenbaumAlgebra

section ConcreteExamples

private inductive Pentagon : Type
  | bot : Pentagon
  | a : Pentagon
  | b : Pentagon
  | c : Pentagon
  | top : Pentagon
  deriving DecidableEq, Repr

private def pentagonLE : Pentagon → Pentagon → Prop
  | .bot, _ => True
  | _, .top => True
  | .a, .a => True
  | .a, .c => True
  | .c, .c => True
  | .b, .b => True
  | _, _ => False

private instance instDecidableRelPentagonLE : DecidableRel pentagonLE := fun x y ↦ by
  cases x <;> cases y <;> dsimp [pentagonLE] <;> infer_instance

private def pentagonInf : Pentagon → Pentagon → Pentagon
  | .top, y => y
  | x, .top => x
  | .bot, _ => .bot
  | _, .bot => .bot
  | .c, .c => .c
  | .c, .a => .a
  | .a, .c => .a
  | .a, .a => .a
  | .b, .b => .b
  | _, _ => .bot

private def pentagonSup : Pentagon → Pentagon → Pentagon
  | .bot, y => y
  | x, .bot => x
  | .top, _ => .top
  | _, .top => .top
  | .a, .a => .a
  | .a, .c => .c
  | .c, .a => .c
  | .c, .c => .c
  | .b, .b => .b
  | _, _ => .top

private instance instLatticePentagon : Lattice Pentagon where
  le := pentagonLE
  lt x y := pentagonLE x y ∧ ¬ pentagonLE y x
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  inf := pentagonInf
  sup := pentagonSup
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide

private instance instBoundedOrderPentagon : BoundedOrder Pentagon where
  top := .top
  bot := .bot
  le_top x := show pentagonLE x .top by cases x <;> decide
  bot_le x := show pentagonLE .bot x by cases x <;> decide

/-- There exists a genuine non-distributive `ModalLattice` (`N₅` pentagon). -/
theorem exists_nonDistributive_modalLattice :
    ∃ (L : Type) (inst : ModalLattice L) (x y z : L),
      @Min.min L inst.toMin x (@Max.max L inst.toMax y z) ≠
        @Max.max L inst.toMax (@Min.min L inst.toMin x y) (@Min.min L inst.toMin x z) := by
  let inst : ModalLattice Pentagon := {
    box := id
    dia := id
    wn := fun | .bot => .top | _ => .bot
    imp := fun x y ↦ if x = .bot ∨ y = .top then .top else .bot
    box_inf := fun _ _ ↦ rfl
    box_top := rfl
    dia_sup := fun _ _ ↦ rfl
    dia_bot := rfl
    wn_bot := rfl
    wn_sup := fun x y ↦ by cases x <;> cases y <;> rfl
    imp_sup_left := fun x y z ↦ by cases x <;> cases y <;> cases z <;> decide
    imp_inf_right := fun x y z ↦ by cases x <;> cases y <;> cases z <;> decide
    bot_imp := fun _ ↦ rfl
    imp_top := fun x ↦ by cases x <;> rfl
  }
  refine ⟨Pentagon, inst, .c, .a, .b, ?_⟩
  decide

end ConcreteExamples

end ProofSystemAndLindenbaumTarski

end Papers.arxiv_2503_12523

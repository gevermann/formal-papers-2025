module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolai Sergeev, "Generative Logic: A
   Deterministic Reasoning Engine", arXiv:2508.00017, https://arxiv.org/abs/2508.00017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.BooleanClone.Post
public import Mathlib.ModelTheory.Semantics
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FinCases

/-!
# MPL: Definition-Set Types, Core Operators, and Expressive Completeness

This module formalizes the Mathematical Programming Language (MPL) described in Section 3.2
(`main.tex`, lines 224–248) of *Generative Logic: A Deterministic
Reasoning Engine* (`arXiv:2508.00017`).

## Main definitions

- `Papers.arxiv_2508_00017.DefSetType`: inductive grammar of MPL port definition-set types
  (type variables, base sets such as `ℕ`, binary Cartesian products `X × Y`, and powersets
  `𝒫(T)`).
- `Papers.arxiv_2508_00017.mplBoolOps`: the Boolean core operator family `{!, &, >}`
  corresponding to MPL negation, conjunction, and nullary-binder implication.
- `Papers.arxiv_2508_00017.LogicalEntity`: inductive syntax of MPL Logical Entities (LEs) built
  from equality/relation atoms via the three core operators `!` (`not`), `&` (`and`), and
  `>[k](A)(B)` (`qimp`, binding `k` universal variables, reducing to implication when `k = 0`).
- `Papers.arxiv_2508_00017.LogicalEntity.ofBoundedFormula` and
  `Papers.arxiv_2508_00017.LogicalEntity.toBoundedFormula`: semantics-preserving translations
  between Mathlib's `FirstOrder.Language.BoundedFormula` and MPL Logical Entities.

## Main results

- `Papers.arxiv_2508_00017.unify_ne_of_strictOccursIn` and
  `Papers.arxiv_2508_00017.no_unify_self_pow_prod`: syntactic occurs-check soundness for the MPL
  recursion constraint (`main.tex:246-248`), showing no finite type substitution can unify a port
  type `X` with a compound definition set containing `X` (in particular `𝒫(X × Y)`).
- `Papers.arxiv_2508_00017.no_surjection_to_pow_prod`: Cantor's theorem justification that no set
  `X` admits a surjection onto `𝒫(X × Y)` when `Y` is nonempty.
- `Papers.arxiv_2508_00017.mplBoolOps_functionallyComplete`: functional completeness of the three
  core MPL Boolean operators `{!, &, >}` via `Cslib.Logic.BooleanClone.FunctionallyComplete`.
- `Papers.arxiv_2508_00017.LogicalEntity.realize_existsLE`: quantifier duality
  `∃ x, P(x) ↔ ¬ ∀ x, ¬ P(x)` (`main.tex:244`).
- `Papers.arxiv_2508_00017.LogicalEntity.realize_ofBoundedFormula` and
  `Papers.arxiv_2508_00017.LogicalEntity.realize_toBoundedFormula`: full first-order expressive
  completeness of MPL's `{!, &, >}` core (`main.tex:233-245`).
-/

public section

namespace Papers.arxiv_2508_00017

open FirstOrder Language

/-! ### Section 3.2.1 & 3.2.3: Port Definition-Set Types and the Recursion Constraint -/

/-- Inductive syntax of MPL port definition-set types (`main.tex:231, 246-248`), combining type
variables, named base definition sets (such as `ℕ`), Cartesian products `X × Y`, and powersets
`𝒫(T)`. -/
inductive DefSetType (α : Type*) : Type _ where
  /-- A type variable representing an uninstantiated port definition set. -/
  | var (x : α)
  /-- A named atomic base definition set (e.g., `ℕ`). -/
  | base (b : α)
  /-- The Cartesian product `τ₁ × τ₂` of two definition sets. -/
  | prod (τ₁ τ₂ : DefSetType α)
  /-- The powerset `𝒫(τ)` of a definition set. -/
  | pow (τ : DefSetType α)
  deriving DecidableEq

/-- Structural size of an MPL definition-set type, strictly positive on every constructor. -/
def DefSetType.size {α : Type*} : DefSetType α → ℕ
  | .var _ => 1
  | .base _ => 1
  | .prod τ₁ τ₂ => 1 + τ₁.size + τ₂.size
  | .pow τ => 1 + τ.size

/-- Every MPL definition-set type has positive structural size. -/
theorem DefSetType.size_pos {α : Type*} (τ : DefSetType α) : 0 < τ.size := by
  cases τ <;> simp [DefSetType.size]

/-- Predicate expressing that type variable `x` occurs anywhere inside `τ`. -/
def DefSetType.occursIn {α : Type*} (x : α) : DefSetType α → Prop
  | .var y => x = y
  | .base _ => False
  | .prod τ₁ τ₂ => τ₁.occursIn x ∨ τ₂.occursIn x
  | .pow τ => τ.occursIn x

/-- A variable occurs in `DefSetType.var y` iff they are equal. -/
@[simp]
theorem DefSetType.occursIn_var {α : Type*} (x y : α) :
    (DefSetType.var y).occursIn x ↔ x = y := by
  rfl

/-- Predicate expressing that type variable `x` occurs as a proper subexpression of `τ`
(`main.tex:247`: a definition set that strictly contains `x`). -/
def DefSetType.strictOccursIn {α : Type*} (x : α) : DefSetType α → Prop
  | .var _ => False
  | .base _ => False
  | .prod τ₁ τ₂ => τ₁.occursIn x ∨ τ₂.occursIn x
  | .pow τ => τ.occursIn x

/-- Simultaneous substitution of definition-set types for type variables. -/
def DefSetType.subst {α : Type*} (σ : α → DefSetType α) : DefSetType α → DefSetType α
  | .var x => σ x
  | .base b => .base b
  | .prod τ₁ τ₂ => .prod (τ₁.subst σ) (τ₂.subst σ)
  | .pow τ => .pow (τ.subst σ)

/-- Substitution on a type variable applies `σ` directly. -/
@[simp]
theorem DefSetType.subst_var {α : Type*} (σ : α → DefSetType α) (x : α) :
    (DefSetType.var x).subst σ = σ x := by
  rfl

/-- If variable `x` occurs in `τ`, then `(σ x).size ≤ (τ.subst σ).size`. -/
theorem DefSetType.size_subst_le_of_occursIn {α : Type*}
    (σ : α → DefSetType α) {x : α} {τ : DefSetType α} (h : τ.occursIn x) :
    (σ x).size ≤ (τ.subst σ).size := by
  induction τ with
  | var y =>
    have hxy : x = y := h
    subst hxy
    exact le_rfl
  | base _ => exact False.elim h
  | prod τ₁ τ₂ ih₁ ih₂ =>
    rcases h with h₁ | h₂
    · have := ih₁ h₁
      simp only [DefSetType.subst, DefSetType.size]
      omega
    · have := ih₂ h₂
      simp only [DefSetType.subst, DefSetType.size]
      omega
  | pow τ ih =>
    have := ih h
    simp only [DefSetType.subst, DefSetType.size]
    omega

/-- If variable `x` occurs strictly inside `τ`, then `(σ x).size < (τ.subst σ).size` for every
substitution `σ`. -/
theorem DefSetType.size_subst_lt_of_strictOccursIn {α : Type*}
    (σ : α → DefSetType α) {x : α} {τ : DefSetType α} (h : τ.strictOccursIn x) :
    (σ x).size < (τ.subst σ).size := by
  cases τ with
  | var _ => exact False.elim h
  | base _ => exact False.elim h
  | prod τ₁ τ₂ =>
    rcases h with h₁ | h₂
    · have ih := DefSetType.size_subst_le_of_occursIn σ h₁
      have hpos := (τ₂.subst σ).size_pos
      simp only [DefSetType.subst, DefSetType.size]
      omega
    · have ih := DefSetType.size_subst_le_of_occursIn σ h₂
      have hpos := (τ₁.subst σ).size_pos
      simp only [DefSetType.subst, DefSetType.size]
      omega
  | pow τ =>
    have ih := DefSetType.size_subst_le_of_occursIn σ h
    simp only [DefSetType.subst, DefSetType.size]
    omega

/-- Occurs-check unsolvability (`main.tex:246-248`): no finite definition-set substitution can
unify a port type variable `x` with a compound definition set strictly containing `x`. -/
theorem unify_ne_of_strictOccursIn {α : Type*} (σ : α → DefSetType α)
    {x : α} {τ : DefSetType α} (h : τ.strictOccursIn x) :
    (DefSetType.var x).subst σ ≠ τ.subst σ := by
  intro heq
  have hlt := DefSetType.size_subst_lt_of_strictOccursIn σ h
  simp only [DefSetType.subst] at heq
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- The paper's explicit recursion-constraint example (`main.tex:247`): a port of type `X` cannot be
merged with a port of type `𝒫(X × Y)` under any definition-set substitution. -/
theorem no_unify_self_pow_prod {α : Type*} (σ : α → DefSetType α) (x y : α) :
    (DefSetType.var x).subst σ ≠
      (DefSetType.pow (DefSetType.prod (DefSetType.var x) (DefSetType.var y))).subst σ := by
  apply unify_ne_of_strictOccursIn σ
  exact Or.inl rfl

/-- Set-theoretic justification of the MPL recursion constraint (`main.tex:247`): for any type `X`
and nonempty type `Y`, there is no surjection from `X` onto `Set (X × Y)` (representing
`𝒫(X × Y)`), ruling out any self-containing set-theoretic model of `X = 𝒫(X × Y)`. -/
theorem no_surjection_to_pow_prod {X Y : Type*} (hY : Nonempty Y)
    (f : X → Set (X × Y)) : ¬ Function.Surjective f := by
  obtain ⟨y₀⟩ := hY
  intro hsurj
  let g : X → Set X := fun x ↦ {a | (a, y₀) ∈ f x}
  apply Function.cantor_surjective g
  intro S
  obtain ⟨x, hx⟩ := hsurj {p : X × Y | p.1 ∈ S}
  refine ⟨x, ?_⟩
  ext a
  simp [g, hx]

/-! ### Section 3.2.2: Boolean Functional Completeness of MPL Core Operators -/

/-- The Boolean implication operation `¬a ∨ b` corresponding to MPL's nullary-binder `>` operator
(`main.tex:241`). -/
def mplImpOp (a : Fin 2 → Bool) : Bool := !(a 0) || a 1

/-- The generating family of MPL's three core Boolean operators (`main.tex:233-242`): unary negation
`!`, binary conjunction `&`, and binary implication `>`. -/
def mplBoolOps : (n : ℕ) → Set ((Fin n → Bool) → Bool)
  | 1 => {Cslib.Logic.BooleanClone.notOp}
  | 2 => {Cslib.Logic.BooleanClone.andOp, mplImpOp}
  | _ => ∅

/-- Functional completeness of MPL's three core Boolean operators `{!, &, >}` (`main.tex:234`),
established directly via `Cslib.Logic.BooleanClone.FunctionallyComplete`. -/
theorem mplBoolOps_functionallyComplete :
    Cslib.Logic.BooleanClone.FunctionallyComplete mplBoolOps := by
  rw [Cslib.Logic.BooleanClone.functionallyComplete_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, by omega, Cslib.Logic.BooleanClone.notOp, rfl, ?_⟩
    decide
  · refine ⟨1, by omega, Cslib.Logic.BooleanClone.notOp, rfl, ?_⟩
    decide
  · refine ⟨1, by omega, Cslib.Logic.BooleanClone.notOp, rfl, ?_⟩
    intro hmono
    have hle : (fun _ : Fin 1 ↦ false) ≤ (fun _ : Fin 1 ↦ true) := fun _ ↦ Bool.false_le true
    have := hmono hle
    exact absurd this (by decide)
  · refine ⟨2, by omega, Cslib.Logic.BooleanClone.andOp, Or.inl rfl, ?_⟩
    intro hself
    have := hself ![true, false]
    exact absurd this (by decide)
  · refine ⟨2, by omega, Cslib.Logic.BooleanClone.andOp, Or.inl rfl, ?_⟩
    intro haff
    have h := haff ![false, false] ![true, false] ![false, true]
    have hsum :
        (![false, false] : Fin 2 → Bool) + ![true, false] + ![false, true] = ![true, true] := by
      funext i
      fin_cases i <;> rfl
    rw [hsum] at h
    exact absurd h (by decide)

/-- The paper's Boolean equivalence `(>[](A)(B)) ↔ (¬A ∨ B)` (`main.tex:241`). -/
theorem mplImpOp_eq_not_or (p q : Bool) :
    mplImpOp ![p, q] = (!p || q) := by
  rfl

/-! ### Section 3.2.2: First-Order MPL Logical Entities and Expressive Completeness -/

/-- First-order MPL Logical Entities (LEs) over a first-order language `L` with free variables in
`α` and `n` bound de Bruijn ports (`main.tex:228-245`). The non-atomic constructors are strictly
MPL's three core operators: negation `!`, conjunction `&`, and quantified implication `>[k](A)(B)`.
-/
inductive LogicalEntity (L : Language) (α : Type*) : ℕ → Type _ where
  /-- Equality atom `=[t₁, t₂]` (as used in Listings 1–2, `main.tex:277, 308`). -/
  | eq {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : LogicalEntity L α n
  /-- Relation atom `in[…]` / `in2[…]` / `in3[…]` (`main.tex:237-239, 256`). -/
  | rel {n k : ℕ} (R : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) : LogicalEntity L α n
  /-- Core operator `!`: Boolean negation (`main.tex:237`). -/
  | not {n : ℕ} (φ : LogicalEntity L α n) : LogicalEntity L α n
  /-- Core operator `&`: Boolean conjunction (`main.tex:239`). -/
  | and {n : ℕ} (φ ψ : LogicalEntity L α n) : LogicalEntity L α n
  /-- Core operator `>[k](φ)(ψ)`: universal implication binding `k` new ports; reduces to
  propositional implication `¬φ ∨ ψ` when `k = 0` (`main.tex:241`). -/
  | qimp {n : ℕ} (k : ℕ) (φ ψ : LogicalEntity L α (n + k)) : LogicalEntity L α n

/-- Tarski semantics of an MPL `LogicalEntity` in an `L`-structure `M` (`main.tex:236-242`). -/
def LogicalEntity.Realize {L : Language} {α : Type*} {M : Type*} [L.Structure M] :
    ∀ {n : ℕ}, LogicalEntity L α n → (α → M) → (Fin n → M) → Prop
  | _, .eq t₁ t₂, v, xs =>
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
  | _, .rel R ts, v, xs =>
      Structure.RelMap R (fun i ↦ (ts i).realize (Sum.elim v xs))
  | _, .not φ, v, xs => ¬ φ.Realize v xs
  | _, .and φ ψ, v, xs => φ.Realize v xs ∧ ψ.Realize v xs
  | _, .qimp k φ ψ, v, xs =>
      ∀ ys : Fin k → M, ¬ φ.Realize v (Fin.append xs ys) ∨ ψ.Realize v (Fin.append xs ys)

/-- Derived MPL propositional implication `(>[](φ)(ψ))` (`k = 0`, `main.tex:241`). -/
def LogicalEntity.imp {L : Language} {α : Type*} {n : ℕ}
    (φ ψ : LogicalEntity L α n) : LogicalEntity L α n :=
  .qimp 0 φ ψ

/-- Derived MPL truth constant `⊤` via `x = x` on an auxiliary bound port. -/
def LogicalEntity.verum {L : Language} {α : Type*} {n : ℕ} : LogicalEntity L α n :=
  .qimp 1 (.eq (.var (.inr (Fin.last n))) (.var (.inr (Fin.last n))))
    (.eq (.var (.inr (Fin.last n))) (.var (.inr (Fin.last n))))

/-- Derived MPL falsity constant `⊥ := !⊤`. -/
def LogicalEntity.falsum {L : Language} {α : Type*} {n : ℕ} : LogicalEntity L α n :=
  .not .verum

/-- Derived MPL universal quantifier `∀ x, φ` expressed via `(>[1](⊤)(φ))` (`main.tex:241`). -/
def LogicalEntity.forallLE {L : Language} {α : Type*} {n : ℕ}
    (φ : LogicalEntity L α (n + 1)) : LogicalEntity L α n :=
  .qimp 1 .verum φ

/-- Derived MPL existential quantifier `∃ x, φ` defined as `!(∀ x, !φ)` (`main.tex:244`). -/
def LogicalEntity.existsLE {L : Language} {α : Type*} {n : ℕ}
    (φ : LogicalEntity L α (n + 1)) : LogicalEntity L α n :=
  .not (.forallLE (.not φ))

/-- Derived MPL bounded existential quantifier `∃ x, A(x) ∧ B(x)` defined as `!(>[x](A)(!B))`
(as used in Listing 1 `fXY`, `main.tex:265-268`). -/
def LogicalEntity.boundedExists {L : Language} {α : Type*} {n : ℕ}
    (A B : LogicalEntity L α (n + 1)) : LogicalEntity L α n :=
  .not (.qimp 1 A (.not B))

/-- Derived MPL disjunction `φ ∨ ψ := !( (!φ) & (!ψ) )`. -/
def LogicalEntity.or {L : Language} {α : Type*} {n : ℕ}
    (φ ψ : LogicalEntity L α n) : LogicalEntity L α n :=
  .not (.and (.not φ) (.not ψ))

/-- Semantics of `verum`: always true. -/
@[simp]
theorem LogicalEntity.realize_verum {L : Language} {α M : Type*} [L.Structure M]
    {n : ℕ} (v : α → M) (xs : Fin n → M) :
    (LogicalEntity.verum : LogicalEntity L α n).Realize v xs ↔ True := by
  simp only [LogicalEntity.verum, LogicalEntity.Realize, iff_true]
  intro ys
  exact Or.inr trivial

/-- Semantics of `falsum`: always false. -/
@[simp]
theorem LogicalEntity.realize_falsum {L : Language} {α M : Type*} [L.Structure M]
    {n : ℕ} (v : α → M) (xs : Fin n → M) :
    (LogicalEntity.falsum : LogicalEntity L α n).Realize v xs ↔ False := by
  simp [LogicalEntity.falsum, LogicalEntity.Realize]

/-- Semantics of MPL nullary-binder implication `(>[](φ)(ψ))`: equivalent to `φ → ψ`
(`main.tex:241`). -/
theorem LogicalEntity.realize_imp {L : Language} {α M : Type*} [L.Structure M]
    {n : ℕ} (φ ψ : LogicalEntity L α n) (v : α → M) (xs : Fin n → M) :
    (φ.imp ψ).Realize v xs ↔ (φ.Realize v xs → ψ.Realize v xs) := by
  classical
  have happ : ∀ ys : Fin 0 → M, Fin.append xs ys = xs := by
    intro ys
    funext i
    simp only [Fin.append, Fin.addCases]
    split_ifs with h
    · exact congrArg xs (Fin.ext rfl)
    · exact absurd i.isLt h
  constructor
  · intro h hφ
    rcases h Fin.elim0 with hnot | hψ
    · rw [happ] at hnot
      exact absurd hφ hnot
    · rwa [happ] at hψ
  · intro h ys
    rw [happ]
    by_cases hφ : φ.Realize v xs
    · exact Or.inr (h hφ)
    · exact Or.inl hφ

/-- Semantics of derived `forallLE`: universal quantification over one fresh port. -/
theorem LogicalEntity.realize_forallLE {L : Language} {α M : Type*} [L.Structure M]
    {n : ℕ} (φ : LogicalEntity L α (n + 1)) (v : α → M) (xs : Fin n → M) :
    φ.forallLE.Realize v xs ↔ ∀ a : M, φ.Realize v (Fin.snoc xs a) := by
  have hsnoc : ∀ a : M, Fin.append xs (fun _ : Fin 1 ↦ a) = Fin.snoc xs a := by
    intro a
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.append, Fin.addCases, Fin.snoc]
    · intro j
      simp [Fin.append, Fin.addCases, Fin.snoc]
  constructor
  · intro h a
    rcases h (fun _ ↦ a) with hnot | hφ
    · exfalso
      exact hnot ((LogicalEntity.realize_verum v _).mpr trivial)
    · rwa [hsnoc] at hφ
  · intro h ys
    right
    have heq : ys = fun _ : Fin 1 ↦ ys 0 := by
      funext i
      rw [Fin.eq_zero i]
    rw [heq, hsnoc]
    exact h (ys 0)

/-- Quantifier duality in MPL (`main.tex:244`): `∃ x, P(x) ↔ ¬ ∀ x, ¬ P(x)`. -/
theorem LogicalEntity.realize_existsLE {L : Language} {α M : Type*} [L.Structure M]
    {n : ℕ} (φ : LogicalEntity L α (n + 1)) (v : α → M) (xs : Fin n → M) :
    φ.existsLE.Realize v xs ↔ ∃ a : M, φ.Realize v (Fin.snoc xs a) := by
  classical
  simp only [LogicalEntity.existsLE, LogicalEntity.Realize, LogicalEntity.realize_forallLE]
  push Not
  rfl

/-- Bounded existential encoding used in Listing 1 (`main.tex:265-268`):
`!(>[x](A)(!B))` holds iff `∃ x, A(x) ∧ B(x)`. -/
theorem LogicalEntity.realize_boundedExists {L : Language} {α M : Type*} [L.Structure M]
    {n : ℕ} (A B : LogicalEntity L α (n + 1)) (v : α → M) (xs : Fin n → M) :
    (LogicalEntity.boundedExists A B).Realize v xs ↔
      ∃ a : M, A.Realize v (Fin.snoc xs a) ∧ B.Realize v (Fin.snoc xs a) := by
  classical
  have hsnoc : ∀ a : M, Fin.append xs (fun _ : Fin 1 ↦ a) = Fin.snoc xs a := by
    intro a
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.append, Fin.addCases, Fin.snoc]
    · intro j
      simp [Fin.append, Fin.addCases, Fin.snoc]
  simp only [LogicalEntity.boundedExists, LogicalEntity.Realize]
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    apply h
    intro ys
    have heq : ys = fun _ : Fin 1 ↦ ys 0 := by
      funext i
      rw [Fin.eq_zero i]
    rw [heq, hsnoc]
    by_cases hA : A.Realize v (Fin.snoc xs (ys 0))
    · exact Or.inr (hnone (ys 0) hA)
    · exact Or.inl hA
  · rintro ⟨a, hA, hB⟩ hall
    rcases hall (fun _ ↦ a) with hnotA | hnotB
    · rw [hsnoc] at hnotA
      exact hnotA hA
    · rw [hsnoc] at hnotB
      exact hnotB hB

/-- Compilation of any Mathlib first-order `BoundedFormula` into an MPL `LogicalEntity` using only
`!`, `&`, and `>` (`main.tex:233-245`). -/
def LogicalEntity.ofBoundedFormula {L : Language} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → LogicalEntity L α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .eq t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .imp φ ψ => (ofBoundedFormula φ).imp (ofBoundedFormula ψ)
  | _, .all φ => (ofBoundedFormula φ).forallLE

/-- First-order expressive completeness of MPL (`main.tex:234, 241-245`): every Mathlib first-order
formula compiles to an MPL `LogicalEntity` with identical Tarski semantics in every `L`-structure.
-/
theorem LogicalEntity.realize_ofBoundedFormula {L : Language} {α M : Type*} [L.Structure M] :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (LogicalEntity.ofBoundedFormula φ).Realize v xs ↔ φ.Realize v xs
  | _, .falsum, v, xs => by
    simp [LogicalEntity.ofBoundedFormula, BoundedFormula.Realize]
  | _, .equal t₁ t₂, v, xs => by
    simp [LogicalEntity.ofBoundedFormula, LogicalEntity.Realize, BoundedFormula.Realize]
  | _, .rel R ts, v, xs => by
    simp [LogicalEntity.ofBoundedFormula, LogicalEntity.Realize, BoundedFormula.Realize]
  | _, .imp φ ψ, v, xs => by
    simp only [LogicalEntity.ofBoundedFormula, LogicalEntity.realize_imp,
      BoundedFormula.Realize]
    rw [realize_ofBoundedFormula φ v xs, realize_ofBoundedFormula ψ v xs]
  | _, .all φ, v, xs => by
    simp only [LogicalEntity.ofBoundedFormula, LogicalEntity.realize_forallLE,
      BoundedFormula.Realize]
    constructor
    · intro h a
      exact (realize_ofBoundedFormula φ v (Fin.snoc xs a)).mp (h a)
    · intro h a
      exact (realize_ofBoundedFormula φ v (Fin.snoc xs a)).mpr (h a)

/-- Helper closing the trailing `k` bound ports of a `BoundedFormula` with universal quantifiers. -/
def LogicalEntity.allsN {L : Language} {α : Type*} :
    ∀ {n : ℕ} (k : ℕ), L.BoundedFormula α (n + k) → L.BoundedFormula α n
  | _, 0, φ => φ
  | _, k + 1, φ => LogicalEntity.allsN k φ.all

/-- Reverse translation from an MPL `LogicalEntity` back into Mathlib's
`FirstOrder.Language.BoundedFormula`. -/
def LogicalEntity.toBoundedFormula {L : Language} {α : Type*} :
    ∀ {n : ℕ}, LogicalEntity L α n → L.BoundedFormula α n
  | _, .eq t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .not φ => (toBoundedFormula φ).not
  | _, .and φ ψ => (toBoundedFormula φ) ⊓ (toBoundedFormula ψ)
  | _, .qimp k φ ψ =>
      LogicalEntity.allsN k ((toBoundedFormula φ).imp (toBoundedFormula ψ))

private theorem fin_append_snoc {M : Type*} {n k : ℕ}
    (xs : Fin n → M) (ys : Fin k → M) (a : M) :
    Fin.snoc (Fin.append xs ys) a = Fin.append xs (Fin.snoc ys a) := by
  funext i
  refine Fin.addCases (m := n) (n := k + 1) ?_ ?_ i
  · intro j
    rw [Fin.append_left, ← Fin.castSucc_castAdd, Fin.snoc_castSucc, Fin.append_left]
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · have hlast : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := by
        ext
        simp
      rw [Fin.append_right, Fin.snoc_last, hlast]
      simp [Fin.snoc]
    · intro j'
      have hcast : Fin.natAdd n j'.castSucc = (Fin.natAdd n j').castSucc := by
        ext
        simp
      rw [Fin.append_right, Fin.snoc_castSucc, hcast, Fin.snoc_castSucc, Fin.append_right]

private theorem realize_allsN_append {L : Language} {α M : Type*} [L.Structure M] :
    ∀ {n k : ℕ} (φ : L.BoundedFormula α (n + k)) (v : α → M) (xs : Fin n → M),
      (LogicalEntity.allsN k φ).Realize v xs ↔
        ∀ ys : Fin k → M, φ.Realize v (Fin.append xs ys)
  | n, 0, φ, v, xs => by
    have happ : ∀ ys : Fin 0 → M, Fin.append xs ys = xs := by
      intro ys
      funext i
      simp only [Fin.append, Fin.addCases]
      split_ifs with h
      · exact congrArg xs (Fin.ext rfl)
      · exact absurd i.isLt h
    simp only [LogicalEntity.allsN, happ]
    exact ⟨fun h _ ↦ h, fun h ↦ h Fin.elim0⟩
  | n, k + 1, φ, v, xs => by
    simp only [LogicalEntity.allsN]
    rw [realize_allsN_append (n := n) (k := k) (BoundedFormula.all φ) v xs]
    constructor
    · intro h ys
      have h' := h (Fin.init ys) (ys (Fin.last k))
      have hsnoc : Fin.snoc (Fin.init ys) (ys (Fin.last k)) = ys := Fin.snoc_init_self ys
      have heq : Fin.snoc (Fin.append xs (Fin.init ys)) (ys (Fin.last k)) = Fin.append xs ys := by
        rw [fin_append_snoc, hsnoc]
      simpa only [BoundedFormula.realize_all, heq] using h'
    · intro h ys a
      have h' := h (Fin.snoc ys a)
      have heq : Fin.append xs (Fin.snoc ys a) = Fin.snoc (Fin.append xs ys) a :=
        (fin_append_snoc xs ys a).symm
      simpa only [BoundedFormula.realize_all, heq] using h'

/-- Soundness of the reverse translation `LogicalEntity.toBoundedFormula`: every MPL Logical Entity
denotes an equivalent Mathlib first-order `BoundedFormula`. -/
theorem LogicalEntity.realize_toBoundedFormula {L : Language} {α M : Type*} [L.Structure M] :
    ∀ {n : ℕ} (φ : LogicalEntity L α n) (v : α → M) (xs : Fin n → M),
      (φ.toBoundedFormula).Realize v xs ↔ φ.Realize v xs
  | _, .eq t₁ t₂, v, xs => by
    simp [LogicalEntity.toBoundedFormula, LogicalEntity.Realize, BoundedFormula.Realize]
  | _, .rel R ts, v, xs => by
    simp [LogicalEntity.toBoundedFormula, LogicalEntity.Realize, BoundedFormula.Realize]
  | _, .not φ, v, xs => by
    simp only [LogicalEntity.toBoundedFormula, LogicalEntity.Realize, BoundedFormula.realize_not]
    rw [realize_toBoundedFormula φ v xs]
  | _, .and φ ψ, v, xs => by
    simp only [LogicalEntity.toBoundedFormula, LogicalEntity.Realize, BoundedFormula.realize_inf]
    rw [realize_toBoundedFormula φ v xs, realize_toBoundedFormula ψ v xs]
  | _, .qimp k φ ψ, v, xs => by
    classical
    simp only [LogicalEntity.toBoundedFormula, LogicalEntity.Realize]
    rw [realize_allsN_append]
    constructor
    · intro h ys
      have h' := h ys
      simp only [BoundedFormula.realize_imp, realize_toBoundedFormula] at h'
      by_cases hφ : φ.Realize v (Fin.append xs ys)
      · exact Or.inr (h' hφ)
      · exact Or.inl hφ
    · intro h ys
      simp only [BoundedFormula.realize_imp, realize_toBoundedFormula]
      intro hφ
      rcases h ys with hnot | hψ
      · exact absurd hφ hnot
      · exact hψ

/-! ### Non-degenerate concrete witnesses -/

/-- Concrete witness for the MPL type system (`main.tex:231, 247`): the binary relation type
`𝒫(ℕ × ℕ)` has size 4, strictly contains variable `0` when parameterized as `𝒫(X × Y)`, and admits
no unifying substitution. -/
theorem mpl_type_nonvacuity_witness :
    let natRel : DefSetType String := .pow (.prod (.base "Nat") (.base "Nat"))
    natRel.size = 4 ∧
      (DefSetType.pow (.prod (.var 0) (.var 1))).strictOccursIn 0 ∧
      ∀ σ : ℕ → DefSetType ℕ,
        (DefSetType.var 0).subst σ ≠
          (DefSetType.pow (.prod (.var 0) (.var 1))).subst σ := by
  refine ⟨rfl, Or.inl rfl, fun σ ↦ no_unify_self_pow_prod σ 0 1⟩

end Papers.arxiv_2508_00017

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel Marcus, Frank Westers, Anne
   Nijsten, "Modelling Arbitrary Computations in the Symbolic Model using an Equational Theory
   for Bounded Binary Circuits", arXiv:2507.21731, https://arxiv.org/abs/2507.21731. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Defs.PartialOrder

import Mathlib.Data.Finset.Union

/-!
# Order-Sorted Bounded Binary Circuit Signature, Terms, and Semantics

This module formalizes the order-sorted signature `Σ = ((S, ≤), F)` with sorts
`bit ≤ circuit`, function symbols `⊤ : bit`, `¬ : bit → bit`, `¬ : circuit → circuit`,
and `∨ : circuit × circuit → circuit`, the term algebra `T_Σ(X)`, circuit size `|c|`,
bounded circuit languages `L_k = {c | |c| ≤ k}`, sort-preserving substitutions,
propositional semantics, and equations/rewrite rules from Sections 2 and 4.1 of
arXiv:2507.21731.

## Main definitions

- `SortSym`: the order-sorted sort poset `{bit, circuit}` with `bit ≤ circuit`.
- `Term`: terms of the order-sorted signature over bit variables `β` and circuit variables `γ`.
- `BitCircuit`: bit-defined circuits `Term β PEmpty` (no circuit variables).
- `Term.leastSort`, `Term.HasSort`: least sort and sort membership of a term.
- `Term.size`, `Lang`: circuit size (number of disjunctions) and bounded language `L_k`.
- `Subst`, `Subst.apply`: sort-preserving substitutions and homomorphic term extension.
- `Term.eval`, `LogEquiv`: Boolean valuation semantics and logical equivalence `c₁ ↔ c₂`.
- `Equation`: pairs of pattern terms `(lhs, rhs)` over bit and circuit variables `ℕ`.
- `Lit`: bit literals (`b` or `¬ b`) used in normal-form characterizations.
-/

public section

namespace Papers.arxiv_2507_21731

universe u v u' v'

/-! ### Sorts -/

/-- The two sorts `bit` and `circuit` of the bounded binary circuit signature `Σ`
(Section 4.1 of arXiv:2507.21731). -/
inductive SortSym : Type
  /-- The subsort of single bits (`⊤`, bit variables, and their negations). -/
  | bit : SortSym
  /-- The top sort of arbitrary binary circuits. -/
  | circuit : SortSym
  deriving DecidableEq, Repr

namespace SortSym

/-- Subsort ordering on `SortSym` with `bit ≤ circuit`. -/
def le : SortSym → SortSym → Prop
  | .bit, _ => True
  | .circuit, .circuit => True
  | .circuit, .bit => False

instance instPartialOrder : PartialOrder SortSym where
  le := SortSym.le
  le_refl a := by cases a <;> trivial
  le_trans a b c hab hbc := by cases a <;> cases b <;> cases c <;> simp_all [SortSym.le]
  le_antisymm a b hab hba := by cases a <;> cases b <;> simp_all [SortSym.le]

/-- `bit` is a subsort of every sort. -/
@[simp]
theorem bit_le (s : SortSym) : SortSym.bit ≤ s := by
  cases s <;> trivial

/-- Every sort is a subsort of `circuit`. -/
@[simp]
theorem le_circuit (s : SortSym) : s ≤ SortSym.circuit := by
  cases s <;> trivial

/-- `circuit` is not a subsort of `bit`. -/
@[simp]
theorem not_circuit_le_bit : ¬ (SortSym.circuit ≤ SortSym.bit) := id

/-- A sort is a top sort if no sort is strictly greater than it (Section 2.1.1). -/
def IsTopSort (s : SortSym) : Prop :=
  ∀ s' : SortSym, ¬ (s < s')

/-- `circuit` is a top sort. -/
theorem isTopSort_circuit : IsTopSort .circuit := by
  intro s' hs'
  exact hs'.2 (le_circuit s')

/-- `bit` is not a top sort. -/
theorem not_isTopSort_bit : ¬ IsTopSort .bit := by
  intro h
  exact h .circuit ⟨trivial, not_circuit_le_bit⟩

/-- Characterization of top sorts in `SortSym`. -/
theorem isTopSort_iff (s : SortSym) : IsTopSort s ↔ s = .circuit := by
  cases s
  · exact ⟨fun h => (not_isTopSort_bit h).elim, fun h => by cases h⟩
  · exact ⟨fun _ => rfl, fun _ => isTopSort_circuit⟩

end SortSym

/-! ### Terms of the Order-Sorted Signature `Σ` -/

/-- Terms of the order-sorted signature `Σ` with bit variables `β` and circuit variables `γ`.
The constructors correspond to `⊤ : → bit`, bit variables `X_bit`, circuit variables `X_circuit`,
overloaded negation `¬ : bit → bit` / `¬ : circuit → circuit`, and disjunction
`∨ : circuit × circuit → circuit`. -/
inductive Term (β : Type u) (γ : Type v) : Type (max u v)
  /-- Nullary truth constant `⊤ : bit`. -/
  | top : Term β γ
  /-- Bit variable `b ∈ X_bit`. -/
  | bvar : β → Term β γ
  /-- Circuit variable `c ∈ X_circuit`. -/
  | cvar : γ → Term β γ
  /-- Logical negation `¬ t`. -/
  | not : Term β γ → Term β γ
  /-- Logical disjunction `t₁ ∨ t₂`. -/
  | or : Term β γ → Term β γ → Term β γ
  deriving DecidableEq, Repr

/-- Circuits defined strictly in terms of bits (no circuit variables `X_circuit`),
matching Section 4.1 of arXiv:2507.21731. -/
abbrev BitCircuit (β : Type u) : Type u := Term β Empty

namespace Term

variable {β : Type u} {γ : Type v} {β' : Type u'} {γ' : Type v'}

/-- The least sort of a term in the order-sorted signature `Σ`. A term has least sort `bit`
iff it is built solely from `⊤`, bit variables, and `¬`. -/
def leastSort : Term β γ → SortSym
  | .top => .bit
  | .bvar _ => .bit
  | .cvar _ => .circuit
  | .not t => t.leastSort
  | .or _ _ => .circuit

@[simp] theorem leastSort_top : (Term.top : Term β γ).leastSort = .bit := by rfl
@[simp] theorem leastSort_bvar (b : β) : (Term.bvar b : Term β γ).leastSort = .bit := by rfl
@[simp] theorem leastSort_cvar (c : γ) : (Term.cvar c : Term β γ).leastSort = .circuit := by rfl
@[simp] theorem leastSort_not (t : Term β γ) : (Term.not t).leastSort = t.leastSort := by rfl
@[simp] theorem leastSort_or (t₁ t₂ : Term β γ) :
    (Term.or t₁ t₂).leastSort = .circuit := by rfl

/-- Sort membership in the order-sorted algebra: `t` has sort `s` iff `t.leastSort ≤ s`. -/
def HasSort (t : Term β γ) (s : SortSym) : Prop :=
  t.leastSort ≤ s

/-- Every term has the top sort `circuit`. -/
@[simp]
theorem hasSort_circuit (t : Term β γ) : t.HasSort .circuit :=
  SortSym.le_circuit t.leastSort

/-- A term has sort `bit` iff its least sort is `bit`. -/
theorem hasSort_bit_iff (t : Term β γ) : t.HasSort .bit ↔ t.leastSort = .bit := by
  unfold HasSort
  cases h : t.leastSort <;> simp

/-- Boolean predicate checking whether a term has sort `bit`. -/
def isBit (t : Term β γ) : Bool :=
  t.leastSort == .bit

@[simp] theorem isBit_top : (Term.top : Term β γ).isBit = true := by rfl
@[simp] theorem isBit_bvar (b : β) : (Term.bvar b : Term β γ).isBit = true := by rfl
@[simp] theorem isBit_cvar (c : γ) : (Term.cvar c : Term β γ).isBit = false := by rfl
@[simp] theorem isBit_not (t : Term β γ) : (Term.not t).isBit = t.isBit := by rfl
@[simp] theorem isBit_or (t₁ t₂ : Term β γ) : (Term.or t₁ t₂).isBit = false := by rfl

/-- `t.isBit = true` iff `t.leastSort = .bit`. -/
theorem isBit_eq_true_iff (t : Term β γ) : t.isBit = true ↔ t.leastSort = .bit := by
  simp [isBit]

/-- `t.isBit = false` iff `t.leastSort = .circuit`. -/
theorem isBit_eq_false_iff (t : Term β γ) : t.isBit = false ↔ t.leastSort = .circuit := by
  unfold isBit
  cases t.leastSort <;> simp

/-- Predicate identifying variable terms (`bvar` or `cvar`). -/
def isVar : Term β γ → Prop
  | .bvar _ => True
  | .cvar _ => True
  | _ => False

@[simp] theorem not_isVar_top : ¬ (Term.top : Term β γ).isVar := by simp [isVar]
@[simp] theorem isVar_bvar (b : β) : (Term.bvar b : Term β γ).isVar := by simp [isVar]
@[simp] theorem isVar_cvar (c : γ) : (Term.cvar c : Term β γ).isVar := by simp [isVar]
@[simp] theorem not_isVar_not (t : Term β γ) : ¬ (Term.not t).isVar := by simp [isVar]
@[simp] theorem not_isVar_or (t₁ t₂ : Term β γ) : ¬ (Term.or t₁ t₂).isVar := by simp [isVar]

/-- Circuit size `|c|`, defined as the number of disjunction gates `∨` (Section 4.1). -/
def size : Term β γ → ℕ
  | .top => 0
  | .bvar _ => 0
  | .cvar _ => 0
  | .not t => t.size
  | .or t₁ t₂ => t₁.size + t₂.size + 1

@[simp] theorem size_top : (Term.top : Term β γ).size = 0 := by rfl
@[simp] theorem size_bvar (b : β) : (Term.bvar b : Term β γ).size = 0 := by rfl
@[simp] theorem size_cvar (c : γ) : (Term.cvar c : Term β γ).size = 0 := by rfl
@[simp] theorem size_not (t : Term β γ) : (Term.not t).size = t.size := by rfl
@[simp] theorem size_or (t₁ t₂ : Term β γ) :
    (Term.or t₁ t₂).size = t₁.size + t₂.size + 1 := by rfl

/-- For bit-defined circuits, having sort `bit` is equivalent to having size `0`. -/
theorem leastSort_eq_bit_iff_size_eq_zero (c : BitCircuit β) :
    c.leastSort = .bit ↔ c.size = 0 := by
  induction c with
  | top => simp
  | bvar _ => simp
  | cvar e => exact Empty.elim e
  | not t ih => simpa using ih
  | or t₁ t₂ _ _ => simp

/-- The number of negation symbols `¬` occurring in a term. -/
def notCount : Term β γ → ℕ
  | .top => 0
  | .bvar _ => 0
  | .cvar _ => 0
  | .not t => t.notCount + 1
  | .or t₁ t₂ => t₁.notCount + t₂.notCount

@[simp] theorem notCount_top : (Term.top : Term β γ).notCount = 0 := by rfl
@[simp] theorem notCount_bvar (b : β) : (Term.bvar b : Term β γ).notCount = 0 := by rfl
@[simp] theorem notCount_cvar (c : γ) : (Term.cvar c : Term β γ).notCount = 0 := by rfl
@[simp] theorem notCount_not (t : Term β γ) : (Term.not t).notCount = t.notCount + 1 := by rfl
@[simp] theorem notCount_or (t₁ t₂ : Term β γ) :
    (Term.or t₁ t₂).notCount = t₁.notCount + t₂.notCount := by rfl

/-- The set of bit variables occurring in a term. -/
def bvars [DecidableEq β] : Term β γ → Finset β
  | .top => ∅
  | .bvar b => {b}
  | .cvar _ => ∅
  | .not t => t.bvars
  | .or t₁ t₂ => t₁.bvars ∪ t₂.bvars

@[simp] theorem bvars_top [DecidableEq β] : (Term.top : Term β γ).bvars = ∅ := by rfl
@[simp] theorem bvars_bvar [DecidableEq β] (b : β) :
    (Term.bvar b : Term β γ).bvars = {b} := by rfl
@[simp] theorem bvars_cvar [DecidableEq β] (c : γ) :
    (Term.cvar c : Term β γ).bvars = ∅ := by rfl
@[simp] theorem bvars_not [DecidableEq β] (t : Term β γ) :
    (Term.not t).bvars = t.bvars := by rfl
@[simp] theorem bvars_or [DecidableEq β] (t₁ t₂ : Term β γ) :
    (Term.or t₁ t₂).bvars = t₁.bvars ∪ t₂.bvars := by rfl

/-- The set of circuit variables occurring in a term. -/
def cvars [DecidableEq γ] : Term β γ → Finset γ
  | .top => ∅
  | .bvar _ => ∅
  | .cvar c => {c}
  | .not t => t.cvars
  | .or t₁ t₂ => t₁.cvars ∪ t₂.cvars

@[simp] theorem cvars_top [DecidableEq γ] : (Term.top : Term β γ).cvars = ∅ := by rfl
@[simp] theorem cvars_bvar [DecidableEq γ] (b : β) :
    (Term.bvar b : Term β γ).cvars = ∅ := by rfl
@[simp] theorem cvars_cvar [DecidableEq γ] (c : γ) :
    (Term.cvar c : Term β γ).cvars = {c} := by rfl
@[simp] theorem cvars_not [DecidableEq γ] (t : Term β γ) :
    (Term.not t).cvars = t.cvars := by rfl
@[simp] theorem cvars_or [DecidableEq γ] (t₁ t₂ : Term β γ) :
    (Term.or t₁ t₂).cvars = t₁.cvars ∪ t₂.cvars := by rfl

/-- Embed a bit-defined circuit into terms over any circuit variable type `γ`. -/
def embed : BitCircuit β → Term β γ
  | .top => .top
  | .bvar b => .bvar b
  | .cvar e => Empty.elim e
  | .not t => .not t.embed
  | .or t₁ t₂ => .or t₁.embed t₂.embed

@[simp] theorem embed_top : (Term.top : BitCircuit β).embed (γ := γ) = .top := by rfl
@[simp] theorem embed_bvar (b : β) :
    (Term.bvar b : BitCircuit β).embed (γ := γ) = .bvar b := by rfl
@[simp] theorem embed_not (t : BitCircuit β) :
    (Term.not t).embed (γ := γ) = .not t.embed := by rfl
@[simp] theorem embed_or (t₁ t₂ : BitCircuit β) :
    (Term.or t₁ t₂).embed (γ := γ) = .or t₁.embed t₂.embed := by rfl

/-- `Term.embed` preserves least sort. -/
@[simp]
theorem leastSort_embed (t : BitCircuit β) : (t.embed (γ := γ)).leastSort = t.leastSort := by
  induction t with
  | top => rfl
  | bvar _ => rfl
  | cvar e => exact Empty.elim e
  | not _ ih => exact ih
  | or _ _ _ _ => rfl

/-- `Term.embed` preserves circuit size. -/
@[simp]
theorem size_embed (t : BitCircuit β) : (t.embed (γ := γ)).size = t.size := by
  induction t with
  | top => rfl
  | bvar _ => rfl
  | cvar e => exact Empty.elim e
  | not _ ih => exact ih
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- `Term.embed` is injective. -/
theorem embed_injective : Function.Injective (Term.embed (β := β) (γ := γ)) := by
  intro t₁
  induction t₁ with
  | top =>
    intro t₂ h
    cases t₂ with
    | top => rfl
    | cvar e => exact Empty.elim e
    | _ => cases h
  | bvar b₁ =>
    intro t₂ h
    cases t₂ with
    | bvar b₂ => cases h; rfl
    | cvar e => exact Empty.elim e
    | _ => cases h
  | cvar e => exact Empty.elim e
  | not t₁ ih =>
    intro t₂ h
    cases t₂ with
    | not t₂ =>
      simp only [embed_not, Term.not.injEq] at h
      exact congrArg Term.not (ih h)
    | cvar e => exact Empty.elim e
    | _ => cases h
  | or a₁ b₁ ih₁ ih₂ =>
    intro t₂ h
    cases t₂ with
    | or a₂ b₂ =>
      simp only [embed_or, Term.or.injEq] at h
      exact congrArg₂ Term.or (ih₁ h.1) (ih₂ h.2)
    | cvar e => exact Empty.elim e
    | _ => cases h

/-- Rename bit variables along `f : β → β'`. -/
def mapBVar (f : β → β') : Term β γ → Term β' γ
  | .top => .top
  | .bvar b => .bvar (f b)
  | .cvar c => .cvar c
  | .not t => .not (t.mapBVar f)
  | .or t₁ t₂ => .or (t₁.mapBVar f) (t₂.mapBVar f)

@[simp] theorem mapBVar_top (f : β → β') :
    (Term.top : Term β γ).mapBVar f = .top := by rfl
@[simp] theorem mapBVar_bvar (f : β → β') (b : β) :
    (Term.bvar b : Term β γ).mapBVar f = .bvar (f b) := by rfl
@[simp] theorem mapBVar_cvar (f : β → β') (c : γ) :
    (Term.cvar c : Term β γ).mapBVar f = .cvar c := by rfl
@[simp] theorem mapBVar_not (f : β → β') (t : Term β γ) :
    (Term.not t).mapBVar f = .not (t.mapBVar f) := by rfl
@[simp] theorem mapBVar_or (f : β → β') (t₁ t₂ : Term β γ) :
    (Term.or t₁ t₂).mapBVar f = .or (t₁.mapBVar f) (t₂.mapBVar f) := by rfl

/-- `mapBVar` preserves least sort. -/
@[simp]
theorem leastSort_mapBVar (f : β → β') (t : Term β γ) :
    (t.mapBVar f).leastSort = t.leastSort := by
  induction t with
  | top | bvar _ | cvar _ | or _ _ => rfl
  | not _ ih => exact ih

/-- `mapBVar` preserves size. -/
@[simp]
theorem size_mapBVar (f : β → β') (t : Term β γ) :
    (t.mapBVar f).size = t.size := by
  induction t with
  | top | bvar _ | cvar _ => rfl
  | not _ ih => exact ih
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Boolean evaluation of a bit-defined circuit under valuation `V : β → Bool`
(Section 4.1 of arXiv:2507.21731). -/
def eval (V : β → Bool) : BitCircuit β → Bool
  | .top => true
  | .bvar b => V b
  | .cvar e => Empty.elim e
  | .not t => !(t.eval V)
  | .or t₁ t₂ => t₁.eval V || t₂.eval V

@[simp] theorem eval_top (V : β → Bool) : (Term.top : BitCircuit β).eval V = true := by rfl
@[simp] theorem eval_bvar (V : β → Bool) (b : β) :
    (Term.bvar b : BitCircuit β).eval V = V b := by rfl
@[simp] theorem eval_not (V : β → Bool) (t : BitCircuit β) :
    (Term.not t).eval V = !(t.eval V) := by rfl
@[simp] theorem eval_or (V : β → Bool) (t₁ t₂ : BitCircuit β) :
    (Term.or t₁ t₂).eval V = (t₁.eval V || t₂.eval V) := by rfl

/-- `eval` commutes with bit-variable renaming `mapBVar`. -/
@[simp]
theorem eval_mapBVar (V : β' → Bool) (f : β → β') (t : BitCircuit β) :
    (t.mapBVar f).eval V = t.eval (V ∘ f) := by
  induction t with
  | top | bvar _ => rfl
  | cvar e => exact Empty.elim e
  | not _ ih => simp [ih]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Evaluation depends only on the values of `V` on `t.bvars`. -/
theorem eval_congr_bvars [DecidableEq β] {V₁ V₂ : β → Bool} {t : BitCircuit β}
    (h : ∀ b ∈ t.bvars, V₁ b = V₂ b) : t.eval V₁ = t.eval V₂ := by
  induction t with
  | top => rfl
  | bvar b => exact h b (Finset.mem_singleton_self b)
  | cvar e => exact Empty.elim e
  | not _ ih => simp [ih h]
  | or _ _ ih₁ ih₂ =>
    simp only [eval_or]
    rw [ih₁ (fun b hb => h b (Finset.mem_union_left _ hb)),
      ih₂ (fun b hb => h b (Finset.mem_union_right _ hb))]

/-- Number of distinct bit variables occurring in `t` is at most `t.size + 1`. -/
theorem card_bvars_le_size_add_one [DecidableEq β] (t : BitCircuit β) :
    t.bvars.card ≤ t.size + 1 := by
  induction t with
  | top => simp
  | bvar _ => simp
  | cvar e => exact Empty.elim e
  | not _ ih => simpa using ih
  | or t₁ t₂ ih₁ ih₂ =>
    have hcard := Finset.card_union_le t₁.bvars t₂.bvars
    simp only [bvars_or, size_or]
    omega

end Term

/-! ### Bounded Circuit Languages `L_k` and Logical Equivalence -/

/-- The bounded circuit language `L_k = {c | |c| ≤ k}` (Section 4.1 of arXiv:2507.21731). -/
def Lang {β : Type u} (k : ℕ) : Set (BitCircuit β) :=
  { c | c.size ≤ k }

/-- Membership characterization of `Lang k`. -/
@[simp]
theorem mem_lang_iff {β : Type u} {k : ℕ} {c : BitCircuit β} :
    c ∈ Lang k ↔ c.size ≤ k := Iff.rfl

/-- Bounded languages are monotone in `k`. -/
theorem lang_mono {β : Type u} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (Lang k₁ : Set (BitCircuit β)) ⊆ Lang k₂ :=
  fun _ hc => le_trans hc h

/-- Logical equivalence `c₁ ↔ c₂`: `c₁` and `c₂` evaluate identically under every
Boolean valuation `V : β → Bool` (Section 4.1 of arXiv:2507.21731). -/
def LogEquiv {β : Type u} (c₁ c₂ : BitCircuit β) : Prop :=
  ∀ V : β → Bool, c₁.eval V = c₂.eval V

/-- Construct a `LogEquiv` proof from pointwise evaluation equality. -/
theorem LogEquiv.intro {β : Type u} {c₁ c₂ : BitCircuit β}
    (h : ∀ V : β → Bool, c₁.eval V = c₂.eval V) : LogEquiv c₁ c₂ :=
  h

/-- Reflexivity of `LogEquiv`. -/
@[refl]
theorem logEquiv_refl {β : Type u} (c : BitCircuit β) : LogEquiv c c :=
  fun _ => rfl

/-- Symmetry of `LogEquiv`. -/
@[symm]
theorem logEquiv_symm {β : Type u} {c₁ c₂ : BitCircuit β} (h : LogEquiv c₁ c₂) :
    LogEquiv c₂ c₁ :=
  fun V => (h V).symm

/-- Transitivity of `LogEquiv`. -/
@[trans]
theorem logEquiv_trans {β : Type u} {c₁ c₂ c₃ : BitCircuit β}
    (h₁ : LogEquiv c₁ c₂) (h₂ : LogEquiv c₂ c₃) : LogEquiv c₁ c₃ :=
  fun V => (h₁ V).trans (h₂ V)

/-- `LogEquiv` is an equivalence relation. -/
theorem equivalence_logEquiv {β : Type u} : Equivalence (LogEquiv (β := β)) :=
  ⟨logEquiv_refl, logEquiv_symm, logEquiv_trans⟩

/-- Negation preserves logical equivalence. -/
theorem logEquiv_not {β : Type u} {c₁ c₂ : BitCircuit β} (h : LogEquiv c₁ c₂) :
    LogEquiv (.not c₁) (.not c₂) :=
  fun V => congrArg (!·) (h V)

/-- Negation reflects logical equivalence. -/
theorem logEquiv_of_not {β : Type u} {c₁ c₂ : BitCircuit β}
    (h : LogEquiv (.not c₁) (.not c₂)) : LogEquiv c₁ c₂ := by
  intro V
  have hV := h V
  simp only [Term.eval_not, Bool.not_inj_iff] at hV
  exact hV

/-- Disjunction preserves logical equivalence. -/
theorem logEquiv_or {β : Type u} {a₁ a₂ b₁ b₂ : BitCircuit β}
    (ha : LogEquiv a₁ a₂) (hb : LogEquiv b₁ b₂) :
    LogEquiv (.or a₁ b₁) (.or a₂ b₂) :=
  fun V => congrArg₂ (· || ·) (ha V) (hb V)

/-! ### Sort-Preserving Substitutions -/

/-- A sort-preserving substitution from variables `(β, γ)` into terms `Term β' γ'`.
Bit variables are mapped strictly to terms of sort `bit`, while circuit variables may
be mapped to arbitrary terms of sort `circuit` (Section 2.1.2). -/
@[ext]
structure Subst (β : Type u) (γ : Type v) (β' : Type u') (γ' : Type v') :
    Type (max u v u' v') where
  /-- Image of bit variables. -/
  bit : β → Term β' γ'
  /-- Sort preservation on bit variables. -/
  bit_sort : ∀ b, (bit b).leastSort = .bit
  /-- Image of circuit variables. -/
  circ : γ → Term β' γ'

namespace Subst

variable {β : Type u} {γ : Type v} {β' : Type u'} {γ' : Type v'}

/-- Homomorphic extension of a substitution to `Term β γ`. -/
def apply (σ : Subst β γ β' γ') : Term β γ → Term β' γ'
  | .top => .top
  | .bvar b => σ.bit b
  | .cvar c => σ.circ c
  | .not t => .not (σ.apply t)
  | .or t₁ t₂ => .or (σ.apply t₁) (σ.apply t₂)

@[simp] theorem apply_top (σ : Subst β γ β' γ') : σ.apply .top = .top := by rfl
@[simp] theorem apply_bvar (σ : Subst β γ β' γ') (b : β) :
    σ.apply (.bvar b) = σ.bit b := by rfl
@[simp] theorem apply_cvar (σ : Subst β γ β' γ') (c : γ) :
    σ.apply (.cvar c) = σ.circ c := by rfl
@[simp] theorem apply_not (σ : Subst β γ β' γ') (t : Term β γ) :
    σ.apply (.not t) = .not (σ.apply t) := by rfl
@[simp] theorem apply_or (σ : Subst β γ β' γ') (t₁ t₂ : Term β γ) :
    σ.apply (.or t₁ t₂) = .or (σ.apply t₁) (σ.apply t₂) := by rfl

/-- Applying a sort-preserving substitution preserves `bit` sort. -/
theorem leastSort_apply_of_bit (σ : Subst β γ β' γ') {t : Term β γ}
    (ht : t.leastSort = .bit) : (σ.apply t).leastSort = .bit := by
  induction t with
  | top => rfl
  | bvar b => exact σ.bit_sort b
  | cvar _ => cases ht
  | not _ ih => exact ih ht
  | or _ _ _ _ => cases ht

/-- Applying a sort-preserving substitution decreases or preserves least sort. -/
theorem leastSort_apply_le (σ : Subst β γ β' γ') (t : Term β γ) :
    (σ.apply t).leastSort ≤ t.leastSort := by
  cases h : t.leastSort
  · rw [leastSort_apply_of_bit σ h]
  · exact SortSym.le_circuit _

/-- Identity substitution. -/
def id (β : Type u) (γ : Type v) : Subst β γ β γ where
  bit := Term.bvar
  bit_sort _ := rfl
  circ := Term.cvar

/-- Applying the identity substitution leaves every term unchanged. -/
@[simp]
theorem apply_id (t : Term β γ) : (Subst.id β γ).apply t = t := by
  induction t with
  | top | bvar _ | cvar _ => rfl
  | not _ ih => simp [ih]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Composition of substitutions `(σ₂ ∘ σ₁)(t) = σ₂(σ₁(t))`. -/
def comp {β'' : Type*} {γ'' : Type*}
    (σ₂ : Subst β' γ' β'' γ'') (σ₁ : Subst β γ β' γ') : Subst β γ β'' γ'' where
  bit b := σ₂.apply (σ₁.bit b)
  bit_sort b := σ₂.leastSort_apply_of_bit (σ₁.bit_sort b)
  circ c := σ₂.apply (σ₁.circ c)

/-- Applying a composed substitution equals sequential application. -/
@[simp]
theorem apply_comp {β'' : Type*} {γ'' : Type*}
    (σ₂ : Subst β' γ' β'' γ'') (σ₁ : Subst β γ β' γ') (t : Term β γ) :
    (σ₂.comp σ₁).apply t = σ₂.apply (σ₁.apply t) := by
  induction t with
  | top | bvar _ | cvar _ => rfl
  | not _ ih => simp [ih]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Lift a substitution into `BitCircuit β` to `Term β γ` via `Term.embed`. -/
def liftEmbed (σ : Subst β γ β' Empty) : Subst β γ β' γ' where
  bit b := (σ.bit b).embed
  bit_sort b := by rw [Term.leastSort_embed, σ.bit_sort b]
  circ c := (σ.circ c).embed

/-- `liftEmbed` commutes with `Term.embed`. -/
@[simp]
theorem apply_liftEmbed (σ : Subst β γ β' Empty) (t : Term β γ) :
    (σ.liftEmbed (γ' := γ')).apply t = (σ.apply t).embed := by
  induction t with
  | top | bvar _ | cvar _ => rfl
  | not _ ih => simp [ih]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Evaluate a substitution `σ` into `BitCircuit β'` at valuation `V : β' → Bool`:
the evaluation of `σ.apply t` depends only on the Boolean values of `σ.bit` and `σ.circ`. -/
theorem eval_apply_eq (σ₁ σ₂ : Subst β γ β' Empty) (V : β' → Bool) (t : Term β γ)
    (hb : ∀ b, (σ₁.bit b).eval V = (σ₂.bit b).eval V)
    (hc : ∀ c, (σ₁.circ c).eval V = (σ₂.circ c).eval V) :
    (σ₁.apply t).eval V = (σ₂.apply t).eval V := by
  induction t with
  | top => rfl
  | bvar b => exact hb b
  | cvar c => exact hc c
  | not _ ih => simp [ih]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

end Subst

/-! ### Equations and Rewrite Rules -/

/-- A pattern equation or rewrite rule `lhs = rhs` (or `lhs → rhs`) over the countable
pattern variable sets `X_bit = ℕ` and `X_circuit = ℕ` (Sections 2.1.2–2.1.3). -/
@[ext]
structure Equation : Type where
  /-- Left-hand side pattern term. -/
  lhs : Term ℕ ℕ
  /-- Right-hand side pattern term. -/
  rhs : Term ℕ ℕ
  deriving DecidableEq, Repr

/-- An equation is regular iff `vars(lhs) = vars(rhs)` (Section 2.1.2). -/
def Equation.IsRegular (eq : Equation) : Prop :=
  eq.lhs.bvars = eq.rhs.bvars ∧ eq.lhs.cvars = eq.rhs.cvars

/-- An equation is sort-preserving iff for every substitution `σ`, `σ(lhs)` and `σ(rhs)`
have the exact same sort (Section 2.1.2). -/
def Equation.IsSortPreserving (eq : Equation) : Prop :=
  ∀ (β γ : Type) (σ : Subst ℕ ℕ β γ), (σ.apply eq.lhs).leastSort = (σ.apply eq.rhs).leastSort

/-- An equation uses only top-sort (`circuit`) variables (Section 2.1.5). -/
def Equation.UsesTopSortVars (eq : Equation) : Prop :=
  eq.lhs.bvars = ∅ ∧ eq.rhs.bvars = ∅

/-- A valid rewrite rule satisfies `lhs ∉ X` and `vars(rhs) ⊆ vars(lhs)` (Section 2.1.3). -/
def Equation.IsValidRule (eq : Equation) : Prop :=
  ¬ eq.lhs.isVar ∧ eq.rhs.bvars ⊆ eq.lhs.bvars ∧ eq.rhs.cvars ⊆ eq.lhs.cvars

/-- A rewrite rule is sort-decreasing iff for every substitution `σ` and sort `s`,
if `σ(lhs)` has sort `s` then `σ(rhs)` has sort `s` (Section 2.1.3). -/
def Equation.IsSortDecreasing (eq : Equation) : Prop :=
  ∀ (β γ : Type) (σ : Subst ℕ ℕ β γ) (s : SortSym),
    (σ.apply eq.lhs).HasSort s → (σ.apply eq.rhs).HasSort s

/-- Boolean evaluation of a general term `Term β γ` given valuations on both bit and circuit
variables. -/
def Term.evalFull {β : Type u} {γ : Type v} (vb : β → Bool) (vc : γ → Bool) : Term β γ → Bool
  | .top => true
  | .bvar b => vb b
  | .cvar c => vc c
  | .not t => !(t.evalFull vb vc)
  | .or t₁ t₂ => t₁.evalFull vb vc || t₂.evalFull vb vc

@[simp] theorem Term.evalFull_top {β : Type u} {γ : Type v} (vb : β → Bool) (vc : γ → Bool) :
    (Term.top : Term β γ).evalFull vb vc = true := by rfl
@[simp] theorem Term.evalFull_bvar {β : Type u} {γ : Type v} (vb : β → Bool) (vc : γ → Bool)
    (b : β) : (Term.bvar b : Term β γ).evalFull vb vc = vb b := by rfl
@[simp] theorem Term.evalFull_cvar {β : Type u} {γ : Type v} (vb : β → Bool) (vc : γ → Bool)
    (c : γ) : (Term.cvar c : Term β γ).evalFull vb vc = vc c := by rfl
@[simp] theorem Term.evalFull_not {β : Type u} {γ : Type v} (vb : β → Bool) (vc : γ → Bool)
    (t : Term β γ) : (Term.not t).evalFull vb vc = !(t.evalFull vb vc) := by rfl
@[simp] theorem Term.evalFull_or {β : Type u} {γ : Type v} (vb : β → Bool) (vc : γ → Bool)
    (t₁ t₂ : Term β γ) :
    (Term.or t₁ t₂).evalFull vb vc = (t₁.evalFull vb vc || t₂.evalFull vb vc) := by rfl

/-- Evaluating a substituted pattern term on a bit-defined circuit equals `evalFull` with
the evaluated substitution. -/
theorem Term.eval_apply_eq_evalFull {β₀ γ₀ β : Type*} (σ : Subst β₀ γ₀ β Empty)
    (V : β → Bool) (t : Term β₀ γ₀) :
    (σ.apply t).eval V = t.evalFull (fun b => (σ.bit b).eval V) (fun c => (σ.circ c).eval V) := by
  induction t with
  | top | bvar _ | cvar _ => simp
  | not _ ih => simp [ih]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- An equation preserves logical equivalence iff `lhs` and `rhs` agree under every Boolean
assignment to their bit and circuit variables (equivalently, every bit-circuit instance is
logically equivalent; Section 4.2, Lemma 1). -/
def Equation.PreservesLogEquiv (eq : Equation) : Prop :=
  ∀ (vb vc : ℕ → Bool), eq.lhs.evalFull vb vc = eq.rhs.evalFull vb vc

/-- Apply logical-equivalence preservation of an equation to any universe-polymorphic
bit-circuit substitution. -/
theorem Equation.PreservesLogEquiv.apply {eq : Equation} (h : eq.PreservesLogEquiv)
    {β : Type u} (σ : Subst ℕ ℕ β Empty) : LogEquiv (σ.apply eq.lhs) (σ.apply eq.rhs) := by
  intro V
  rw [Term.eval_apply_eq_evalFull, Term.eval_apply_eq_evalFull]
  exact h _ _

/-- Construct `Equation.PreservesLogEquiv` from truth-table equality on pattern variables. -/
theorem Equation.preservesLogEquiv_of_evalFull {eq : Equation}
    (h : ∀ (vb vc : ℕ → Bool), eq.lhs.evalFull vb vc = eq.rhs.evalFull vb vc) :
    eq.PreservesLogEquiv :=
  h

/-- Equivalence between truth-table preservation and logical equivalence of all instances. -/
theorem Equation.preservesLogEquiv_iff_forall_subst (eq : Equation) :
    eq.PreservesLogEquiv ↔
      ∀ (σ : Subst ℕ ℕ ℕ Empty), LogEquiv (σ.apply eq.lhs) (σ.apply eq.rhs) := by
  constructor
  · intro h σ
    exact h.apply σ
  · intro h vb vc
    let σ : Subst ℕ ℕ ℕ Empty :=
      { bit := fun n => if vb n then .top else .not .top
        bit_sort := fun n => by split <;> simp
        circ := fun n => if vc n then .top else .not .top }
    have hinst := h σ (fun _ => false)
    rw [Term.eval_apply_eq_evalFull, Term.eval_apply_eq_evalFull] at hinst
    have hb : (fun n => (σ.bit n).eval (fun _ => false)) = vb := by
      funext n; dsimp [σ]; cases vb n <;> simp
    have hc : (fun n => (σ.circ n).eval (fun _ => false)) = vc := by
      funext n; dsimp [σ]; cases vc n <;> simp
    simpa [hb, hc] using hinst

/-- Evaluate `LogEquiv` at a specific valuation. -/
theorem LogEquiv.eval_eq {β : Type u} {c₁ c₂ : BitCircuit β}
    (h : LogEquiv c₁ c₂) (V : β → Bool) : c₁.eval V = c₂.eval V :=
  h V

/-- Construct `LogEquiv` from pointwise valuation equality. -/
theorem logEquiv_of_eval {β : Type u} {c₁ c₂ : BitCircuit β}
    (h : ∀ V : β → Bool, c₁.eval V = c₂.eval V) : LogEquiv c₁ c₂ :=
  h

/-- `Equation.IsRegular` constructor. -/
theorem Equation.isRegular_mk {eq : Equation}
    (hb : eq.lhs.bvars = eq.rhs.bvars) (hc : eq.lhs.cvars = eq.rhs.cvars) : eq.IsRegular :=
  ⟨hb, hc⟩

/-- `Equation.IsSortPreserving` constructor. -/
theorem Equation.isSortPreserving_mk {eq : Equation}
    (h : ∀ (β γ : Type) (σ : Subst ℕ ℕ β γ),
      (σ.apply eq.lhs).leastSort = (σ.apply eq.rhs).leastSort) : eq.IsSortPreserving :=
  h

/-- `Equation.UsesTopSortVars` constructor. -/
theorem Equation.usesTopSortVars_mk {eq : Equation}
    (h₁ : eq.lhs.bvars = ∅) (h₂ : eq.rhs.bvars = ∅) : eq.UsesTopSortVars :=
  ⟨h₁, h₂⟩

/-- `Equation.IsValidRule` constructor. -/
theorem Equation.isValidRule_mk {eq : Equation}
    (h₁ : ¬ eq.lhs.isVar) (h₂ : eq.rhs.bvars ⊆ eq.lhs.bvars)
    (h₃ : eq.rhs.cvars ⊆ eq.lhs.cvars) : eq.IsValidRule :=
  ⟨h₁, h₂, h₃⟩

/-- `Equation.IsSortDecreasing` constructor. -/
theorem Equation.isSortDecreasing_mk {eq : Equation}
    (h : ∀ (β γ : Type) (σ : Subst ℕ ℕ β γ) (s : SortSym),
      (σ.apply eq.lhs).HasSort s → (σ.apply eq.rhs).HasSort s) : eq.IsSortDecreasing :=
  h

/-- A set of equations is regular iff every equation in it is regular. -/
def IsRegularSet (E : Set Equation) : Prop :=
  ∀ eq ∈ E, eq.IsRegular

/-- Characterization of `IsRegularSet`. -/
theorem isRegularSet_iff (E : Set Equation) : IsRegularSet E ↔ ∀ eq ∈ E, eq.IsRegular := Iff.rfl

/-- Antitonicity of `IsRegularSet`. -/
theorem IsRegularSet.mono {E₁ E₂ : Set Equation} (h : IsRegularSet E₂) (hsub : E₁ ⊆ E₂) :
    IsRegularSet E₁ :=
  fun eq heq => h eq (hsub heq)

/-- A set of equations is sort-preserving iff every equation in it is sort-preserving. -/
def IsSortPreservingSet (E : Set Equation) : Prop :=
  ∀ eq ∈ E, eq.IsSortPreserving

/-- Characterization of `IsSortPreservingSet`. -/
theorem isSortPreservingSet_iff (E : Set Equation) :
    IsSortPreservingSet E ↔ ∀ eq ∈ E, eq.IsSortPreserving := Iff.rfl

/-- Antitonicity of `IsSortPreservingSet`. -/
theorem IsSortPreservingSet.mono {E₁ E₂ : Set Equation}
    (h : IsSortPreservingSet E₂) (hsub : E₁ ⊆ E₂) : IsSortPreservingSet E₁ :=
  fun eq heq => h eq (hsub heq)

/-- A set of equations uses only top-sort variables. -/
def UsesTopSortVarsSet (E : Set Equation) : Prop :=
  ∀ eq ∈ E, eq.UsesTopSortVars

/-- Characterization of `UsesTopSortVarsSet`. -/
theorem usesTopSortVarsSet_iff (E : Set Equation) :
    UsesTopSortVarsSet E ↔ ∀ eq ∈ E, eq.UsesTopSortVars := Iff.rfl

/-- Antitonicity of `UsesTopSortVarsSet`. -/
theorem UsesTopSortVarsSet.mono {E₁ E₂ : Set Equation}
    (h : UsesTopSortVarsSet E₂) (hsub : E₁ ⊆ E₂) : UsesTopSortVarsSet E₁ :=
  fun eq heq => h eq (hsub heq)

/-- A set of rewrite rules is valid iff every rule satisfies `l ∉ X` and `vars(r) ⊆ vars(l)`. -/
def IsValidRuleSet (R : Set Equation) : Prop :=
  ∀ eq ∈ R, eq.IsValidRule

/-- Characterization of `IsValidRuleSet`. -/
theorem isValidRuleSet_iff (R : Set Equation) :
    IsValidRuleSet R ↔ ∀ eq ∈ R, eq.IsValidRule := Iff.rfl

/-- Antitonicity of `IsValidRuleSet`. -/
theorem IsValidRuleSet.mono {R₁ R₂ : Set Equation} (h : IsValidRuleSet R₂) (hsub : R₁ ⊆ R₂) :
    IsValidRuleSet R₁ :=
  fun eq heq => h eq (hsub heq)

/-- A set of rewrite rules is sort-decreasing iff every rule in it is sort-decreasing. -/
def IsSortDecreasingSet (R : Set Equation) : Prop :=
  ∀ eq ∈ R, eq.IsSortDecreasing

/-- Characterization of `IsSortDecreasingSet`. -/
theorem isSortDecreasingSet_iff (R : Set Equation) :
    IsSortDecreasingSet R ↔ ∀ eq ∈ R, eq.IsSortDecreasing := Iff.rfl

/-- Antitonicity of `IsSortDecreasingSet`. -/
theorem IsSortDecreasingSet.mono {R₁ R₂ : Set Equation}
    (h : IsSortDecreasingSet R₂) (hsub : R₁ ⊆ R₂) : IsSortDecreasingSet R₁ :=
  fun eq heq => h eq (hsub heq)

/-! ### Bit Literals -/

/-- A signed bit variable literal (`b` or `¬ b`), representing normal forms of bit variables
in `L_0` through `L_3`. -/
inductive Lit (β : Type u) : Type u
  /-- Positive bit literal `b`. -/
  | pos (b : β) : Lit β
  /-- Negative bit literal `¬ b`. -/
  | neg (b : β) : Lit β
  deriving DecidableEq, Repr

namespace Lit

variable {β : Type u}

/-- Underlying bit variable of a literal. -/
@[expose] def var : Lit β → β
  | .pos b => b
  | .neg b => b

@[simp] theorem var_pos (b : β) : (Lit.pos b).var = b := rfl
@[simp] theorem var_neg (b : β) : (Lit.neg b).var = b := rfl

/-- Polarity of a literal (`true` for positive, `false` for negative). -/
@[expose] def pol : Lit β → Bool
  | .pos _ => true
  | .neg _ => false

@[simp] theorem pol_pos (b : β) : (Lit.pos b).pol = true := rfl
@[simp] theorem pol_neg (b : β) : (Lit.neg b).pol = false := rfl

/-- Complement (polarity flip) of a literal. -/
@[expose] def flip : Lit β → Lit β
  | .pos b => .neg b
  | .neg b => .pos b

@[simp] theorem flip_pos (b : β) : (Lit.pos b).flip = .neg b := rfl
@[simp] theorem flip_neg (b : β) : (Lit.neg b).flip = .pos b := rfl
@[simp] theorem flip_flip (l : Lit β) : l.flip.flip = l := by cases l <;> rfl
@[simp] theorem var_flip (l : Lit β) : l.flip.var = l.var := by cases l <;> rfl
@[simp] theorem pol_flip (l : Lit β) : l.flip.pol = !l.pol := by cases l <;> rfl

/-- Two literals are equal iff they share the same variable and polarity. -/
theorem eq_iff (l₁ l₂ : Lit β) : l₁ = l₂ ↔ l₁.var = l₂.var ∧ l₁.pol = l₂.pol := by
  cases l₁ <;> cases l₂ <;> simp

/-- If two literals have the same variable, they are either equal or complements. -/
theorem eq_or_eq_flip_of_var_eq {l₁ l₂ : Lit β} (h : l₁.var = l₂.var) :
    l₁ = l₂ ∨ l₁ = l₂.flip := by
  cases l₁ <;> cases l₂ <;> simp_all

/-- Convert a literal to a bit-defined circuit term (`b` or `¬ b`). -/
@[expose] def toTerm : Lit β → BitCircuit β
  | .pos b => .bvar b
  | .neg b => .not (.bvar b)

@[simp] theorem toTerm_pos (b : β) : (Lit.pos b).toTerm = .bvar b := rfl
@[simp] theorem toTerm_neg (b : β) : (Lit.neg b).toTerm = .not (.bvar b) := rfl
@[simp] theorem leastSort_toTerm (l : Lit β) : l.toTerm.leastSort = .bit := by
  cases l <;> rfl
@[simp] theorem size_toTerm (l : Lit β) : l.toTerm.size = 0 := by cases l <;> rfl

/-- `Lit.toTerm` is injective. -/
theorem toTerm_injective : Function.Injective (Lit.toTerm (β := β)) := by
  intro l₁ l₂ h
  cases l₁ <;> cases l₂ <;> cases h <;> rfl

/-- Boolean evaluation of a literal under valuation `V`. -/
@[expose] def eval (V : β → Bool) (l : Lit β) : Bool :=
  match l with
  | .pos b => V b
  | .neg b => !(V b)

@[simp] theorem eval_pos (V : β → Bool) (b : β) : (Lit.pos b).eval V = V b := rfl
@[simp] theorem eval_neg (V : β → Bool) (b : β) : (Lit.neg b).eval V = !(V b) := rfl
@[simp] theorem eval_toTerm (V : β → Bool) (l : Lit β) : l.toTerm.eval V = l.eval V := by
  cases l <;> rfl
@[simp] theorem eval_flip (V : β → Bool) (l : Lit β) : l.flip.eval V = !(l.eval V) := by
  cases l <;> simp

/-- A literal evaluates to `true` iff `V l.var = l.pol`. -/
theorem eval_eq_true_iff (V : β → Bool) (l : Lit β) : l.eval V = true ↔ V l.var = l.pol := by
  cases l <;> simp

/-- A literal evaluates to `false` iff `V l.var = !l.pol`. -/
theorem eval_eq_false_iff (V : β → Bool) (l : Lit β) : l.eval V = false ↔ V l.var = !l.pol := by
  cases l <;> simp

end Lit

end Papers.arxiv_2507_21731

end

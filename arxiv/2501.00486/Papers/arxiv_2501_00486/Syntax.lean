module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahiro Sawasaki, "Semantic Incompleteness
   of Liberman et al. (2020)'s Hilbert-style System for Term-modal Logic K with Equality and
   Non-rigid Terms", arXiv:2501.00486, https://arxiv.org/abs/2501.00486, DOI:
   https://doi.org/10.4204/EPTCS.415.9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Two-Sorted Term-Modal Syntax with Subtyping and Equality

This module formalizes under standard Lean axioms the amended two-sorted first-order term-modal
syntax introduced in Section 2 of Takahiro Sawasaki's paper (`arXiv:2501.00486`). Every symbol is
assigned sorts drawn from $\mathtt{TYPE} = \{\mathtt{agt}, \mathtt{obj}, \mathtt{agt\_or\_obj}\}$
ordered by $\tau_1 \preccurlyeq \tau_2 \iff \tau_1 = \tau_2 \lor \tau_2 = \mathtt{agt\_or\_obj}$,
so that variables, constants, and function return values take base sorts ($\mathtt{agt}$ or
$\mathtt{obj}$), function and relation arguments may accept $\mathtt{agt\_or\_obj}$ via subtyping,
equality $=$ has argument sorts $\langle \mathtt{agt\_or\_obj}, \mathtt{agt\_or\_obj} \rangle$, and
epistemic modal operators $K_s \varphi$ are indexed exclusively by agent-sorted terms
($\mathtt{t}(s) = \mathtt{agt}$).

Well-typed terms and formulas are encapsulated behind complete public constructor, dependent
eliminator, variable-set, length, sort-preserving substitution, and propositional-tautology APIs.

## Main declarations

* `Papers.arxiv_2501_00486.SortType`: The three-element type lattice
  $\{\mathtt{agt}, \mathtt{obj}, \mathtt{agt\_or\_obj}\}$ with its partial order, top element,
  and base-sort predicate `SortType.IsBase`.
* `Papers.arxiv_2501_00486.Signature`: Two-sorted signatures with countably infinite agent and
  object variable fibers, countable constant/function/relation sets, base-sort invariants, and a
  distinguished binary equality symbol `eqRel`.
* `Papers.arxiv_2501_00486.canonicalSignature`: Concrete benchmark signature witnessing
  `Nonempty Signature.{u}` across all universes and providing an agent variable, agent constant,
  and unary relation symbol of sort $\langle \mathtt{agt\_or\_obj} \rangle$.
* `Papers.arxiv_2501_00486.Term`: Well-typed terms over a signature `S`, equipped with
  constructors `var`, `const`, `app`, dependent recursor `recOnTerm`, `sort`, `vars`, `length`,
  and sort-preserving substitution `subst`.
* `Papers.arxiv_2501_00486.Formula`: Well-typed term-modal formulas over `S`, equipped with
  constructors `rel`, `neg`, `conj`, `knows`, `all`, dependent recursor `recOnFormula`, derived
  connectives (`eqTerm`, `neTerm`, `imp`, `ex`, `unaryRel`, `eqImpRelImpRel`), `freeVars`,
  `boundVars`, `length`, `subst`, and propositional tautologies `IsPropTautology`.
* `Papers.arxiv_2501_00486.PropForm`: Propositional formula skeletons with truth-table
  evaluation `eval`, `IsTautology`, `instantiate`, and equivalence
  `Formula.isPropTautology_iff_exists_propForm`.

## Source correspondence

* `SortType`, `SortType.IsBase`, `Signature` — `def:sig-type` (`arXiv:2501.00486`, Section 2).
* `Term`, `Term.sort`, `Term.vars`, `Term.length`, `Term.subst` — `def:term` and Section 2
  substitution conventions (`arXiv:2501.00486`, Section 2).
* `Formula`, `Formula.eqTerm`, `Formula.neTerm`, `Formula.imp`, `Formula.ex`,
  `Formula.freeVars`, `Formula.boundVars`, `Formula.length`, `Formula.subst` — `def:language`
  and Section 2 abbreviations (`arXiv:2501.00486`, Section 2).
* `Formula.evalProp`, `Formula.IsPropTautology`, `PropForm` — `table:logicK` propositional
  tautology axiom schema (`arXiv:2501.00486`, Section 2).
* `Formula.eqImpRelImpRel` — target formula $x = c \to (P(x) \to P(c))$ studied in
  `prop:validity-of-unprovable-formula`, `prop:invalidity-of-unprovable-formula`, and
  `thm:unprovability` (`arXiv:2501.00486`, Section 3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00486

universe u w

/-! ### Sort types and subtyping order -/

/-- The three syntactic sort labels $\mathtt{TYPE} = \{\mathtt{agt}, \mathtt{obj},
\mathtt{agt\_or\_obj}\}$ for two-sorted term-modal logic. -/
inductive SortType : Type where
  /-- Sort $\mathtt{agt}$ of epistemic agents. -/
  | agt : SortType
  /-- Sort $\mathtt{obj}$ of non-agent objects. -/
  | obj : SortType
  /-- Supertype sort $\mathtt{agt\_or\_obj}$ accepting both agents and objects. -/
  | agtOrObj : SortType
  deriving DecidableEq, Repr

namespace SortType

/-- Finite enumeration of the three syntactic sorts. -/
instance instFintype : Fintype SortType where
  elems := {.agt, .obj, .agtOrObj}
  complete τ := by cases τ <;> simp

/-- Subtyping partial order $\preccurlyeq$ on `SortType`, generated by reflexivity together with
$\mathtt{agt} \preccurlyeq \mathtt{agt\_or\_obj}$ and
$\mathtt{obj} \preccurlyeq \mathtt{agt\_or\_obj}$. -/
instance instPartialOrder : PartialOrder SortType where
  le τ₁ τ₂ := τ₁ = τ₂ ∨ τ₂ = .agtOrObj
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h₁₂ h₂₃ := by
    rcases h₁₂ with rfl | rfl <;> rcases h₂₃ with rfl | rfl <;> simp
  le_antisymm τ₁ τ₂ h₁₂ h₂₁ := by
    cases τ₁ <;> cases τ₂ <;> simp_all

/-- Decidability of the subtyping relation $\preccurlyeq$ on `SortType`. -/
instance instDecidableLE : DecidableLE SortType :=
  fun τ₁ τ₂ ↦ inferInstanceAs (Decidable (τ₁ = τ₂ ∨ τ₂ = .agtOrObj))

/-- Top element $\top = \mathtt{agt\_or\_obj}$ of `SortType`. -/
instance instOrderTop : OrderTop SortType where
  top := .agtOrObj
  le_top _ := Or.inr rfl

/-- Explicit unfolding of the subtyping relation $\tau_1 \preccurlyeq \tau_2$. -/
theorem le_def {τ₁ τ₂ : SortType} : τ₁ ≤ τ₂ ↔ τ₁ = τ₂ ∨ τ₂ = .agtOrObj := by rfl

@[simp] theorem top_eq_agtOrObj : (⊤ : SortType) = .agtOrObj := by rfl

/-- Predicate selecting the two base sorts $\mathtt{agt}$ and $\mathtt{obj}$ inhabited by
variables, constants, and function return values. -/
inductive IsBase : SortType → Prop where
  /-- The agent sort $\mathtt{agt}$ is a base sort. -/
  | agt : IsBase .agt
  /-- The object sort $\mathtt{obj}$ is a base sort. -/
  | obj : IsBase .obj

@[simp] theorem isBase_agt : IsBase .agt := .agt
@[simp] theorem isBase_obj : IsBase .obj := .obj
@[simp] theorem not_isBase_agtOrObj : ¬ IsBase .agtOrObj := fun h ↦ nomatch h

/-- Decidability of `SortType.IsBase`. -/
instance instDecidablePredIsBase : DecidablePred IsBase
  | .agt => isTrue .agt
  | .obj => isTrue .obj
  | .agtOrObj => isFalse not_isBase_agtOrObj

/-- A sort is a base sort if and only if it is $\mathtt{agt}$ or $\mathtt{obj}$. -/
theorem isBase_iff {τ : SortType} : τ.IsBase ↔ τ = .agt ∨ τ = .obj := by
  cases τ <;> decide

/-- A sort is a base sort if and only if it is distinct from $\mathtt{agt\_or\_obj}$. -/
theorem isBase_iff_ne_agtOrObj {τ : SortType} : τ.IsBase ↔ τ ≠ .agtOrObj := by
  cases τ <;> simp

@[simp] theorem le_agtOrObj (τ : SortType) : τ ≤ .agtOrObj := Or.inr rfl

@[simp] theorem agt_le_iff {τ : SortType} : .agt ≤ τ ↔ τ = .agt ∨ τ = .agtOrObj := by
  cases τ <;> decide

@[simp] theorem obj_le_iff {τ : SortType} : .obj ≤ τ ↔ τ = .obj ∨ τ = .agtOrObj := by
  cases τ <;> decide

@[simp] theorem agtOrObj_le_iff {τ : SortType} : .agtOrObj ≤ τ ↔ τ = .agtOrObj := by
  cases τ <;> decide

/-- The agent sort does not subtype into the object sort. -/
theorem not_agt_le_obj : ¬ (.agt : SortType) ≤ .obj := by simp

/-- The object sort does not subtype into the agent sort. -/
theorem not_obj_le_agt : ¬ (.obj : SortType) ≤ .agt := by simp

/-- Subtyping into a base sort holds if and only if the two sorts are equal. -/
theorem le_of_isBase_iff {τ₁ τ₂ : SortType} (hτ : τ₂.IsBase) : τ₁ ≤ τ₂ ↔ τ₁ = τ₂ := by
  cases hτ <;> cases τ₁ <;> decide

end SortType

/-! ### Two-sorted signatures -/

/-- A two-sorted term-modal signature $\Sigma = \langle \mathtt{Var}, \mathtt{Cn}, \mathtt{Fn},
\mathtt{Rel}, \mathtt{t} \rangle$ with countably infinite agent and object variable sets,
countable symbol sets, base-sorted variables/constants/function outputs, and a distinguished
binary equality symbol `eqRel` of sort $\langle \mathtt{agt\_or\_obj},
\mathtt{agt\_or\_obj} \rangle$. -/
structure Signature : Type (u + 1) where
  /-- Type of individual variables $\mathtt{Var}$. -/
  Var : Type u
  /-- Type of individual constants $\mathtt{Cn}$. -/
  Const : Type u
  /-- Type of function symbols $\mathtt{Fn}$. -/
  Func : Type u
  /-- Type of relation symbols $\mathtt{Rel}$. -/
  Rel : Type u
  /-- Distinguished equality symbol $=$ in $\mathtt{Rel}$. -/
  eqRel : Rel
  /-- Sort assignment $\mathtt{t}(x)$ on variables. -/
  varSort : Var → SortType
  /-- Sort assignment $\mathtt{t}(c)$ on constants. -/
  constSort : Const → SortType
  /-- Argument sort list $\langle \tau_1, \dots, \tau_n \rangle$ of a function symbol. -/
  funcArgSorts : Func → List SortType
  /-- Return sort $\tau_{n+1}$ of a function symbol. -/
  funcRetSort : Func → SortType
  /-- Argument sort list $\langle \tau_1, \dots, \tau_n \rangle$ of a relation symbol. -/
  relArgSorts : Rel → List SortType
  /-- Every variable has base sort $\mathtt{agt}$ or $\mathtt{obj}$. -/
  varSort_isBase : ∀ x : Var, (varSort x).IsBase
  /-- Countability of the fiber of agent variables. -/
  countable_var_agt : Countable { x : Var // varSort x = .agt }
  /-- Infinitude of the fiber of agent variables. -/
  infinite_var_agt : Infinite { x : Var // varSort x = .agt }
  /-- Countability of the fiber of object variables. -/
  countable_var_obj : Countable { x : Var // varSort x = .obj }
  /-- Infinitude of the fiber of object variables. -/
  infinite_var_obj : Infinite { x : Var // varSort x = .obj }
  /-- Countability of the set of constants. -/
  countable_const : Countable Const
  /-- Every constant has base sort $\mathtt{agt}$ or $\mathtt{obj}$. -/
  constSort_isBase : ∀ c : Const, (constSort c).IsBase
  /-- Countability of the set of function symbols. -/
  countable_func : Countable Func
  /-- Every function symbol has return sort $\mathtt{agt}$ or $\mathtt{obj}$. -/
  funcRetSort_isBase : ∀ f : Func, (funcRetSort f).IsBase
  /-- Countability of the set of relation symbols. -/
  countable_rel : Countable Rel
  /-- The equality symbol has argument sorts
  $\langle \mathtt{agt\_or\_obj}, \mathtt{agt\_or\_obj} \rangle$. -/
  relArgSorts_eqRel : relArgSorts eqRel = [.agtOrObj, .agtOrObj]

attribute [instance]
  Signature.countable_var_agt Signature.infinite_var_agt
  Signature.countable_var_obj Signature.infinite_var_obj
  Signature.countable_const Signature.countable_func Signature.countable_rel

attribute [simp] Signature.relArgSorts_eqRel

namespace Signature

/-- Arity of a function symbol $f \in \mathtt{Fn}$. -/
def funcArity (S : Signature.{u}) (f : S.Func) : ℕ := (S.funcArgSorts f).length

/-- Explicit unfolding of `Signature.funcArity`. -/
theorem funcArity_def (S : Signature.{u}) (f : S.Func) :
    S.funcArity f = (S.funcArgSorts f).length := by rfl

/-- Arity of a relation symbol $P \in \mathtt{Rel}$. -/
def relArity (S : Signature.{u}) (P : S.Rel) : ℕ := (S.relArgSorts P).length

/-- Explicit unfolding of `Signature.relArity`. -/
theorem relArity_def (S : Signature.{u}) (P : S.Rel) :
    S.relArity P = (S.relArgSorts P).length := by rfl

@[simp] theorem relArity_eqRel (S : Signature.{u}) : S.relArity S.eqRel = 2 := by
  simp [relArity, S.relArgSorts_eqRel]

/-- Every argument position of `eqRel` has sort $\mathtt{agt\_or\_obj}$. -/
theorem getElem_relArgSorts_eqRel (S : Signature.{u})
    (i : Fin (S.relArgSorts S.eqRel).length) :
    (S.relArgSorts S.eqRel)[i] = .agtOrObj := by
  rcases i with ⟨n, hn⟩
  simp only [S.relArgSorts_eqRel, List.length_cons, List.length_nil] at hn
  have h01 : n = 0 ∨ n = 1 := by omega
  rcases h01 with rfl | rfl <;> simp [S.relArgSorts_eqRel]

private def varToFiberSumAux {S : Signature.{u}} (x : S.Var) :
    (τ : SortType) → S.varSort x = τ →
      { y : S.Var // S.varSort y = .agt } ⊕ { y : S.Var // S.varSort y = .obj }
  | .agt, h => Sum.inl ⟨x, h⟩
  | .obj, h => Sum.inr ⟨x, h⟩
  | .agtOrObj, h => False.elim (SortType.not_isBase_agtOrObj (h ▸ S.varSort_isBase x))

private theorem varToFiberSumAux_inj {S : Signature.{u}} {x y : S.Var}
    (τx τy : SortType) (hx : S.varSort x = τx) (hy : S.varSort y = τy)
    (hxy : varToFiberSumAux x τx hx = varToFiberSumAux y τy hy) : x = y := by
  cases τx <;> cases τy
  · exact congrArg Subtype.val (Sum.inl.inj hxy)
  · nomatch hxy
  · exact False.elim (SortType.not_isBase_agtOrObj (hy ▸ S.varSort_isBase y))
  · nomatch hxy
  · exact congrArg Subtype.val (Sum.inr.inj hxy)
  · exact False.elim (SortType.not_isBase_agtOrObj (hy ▸ S.varSort_isBase y))
  · exact False.elim (SortType.not_isBase_agtOrObj (hx ▸ S.varSort_isBase x))
  · exact False.elim (SortType.not_isBase_agtOrObj (hx ▸ S.varSort_isBase x))
  · exact False.elim (SortType.not_isBase_agtOrObj (hx ▸ S.varSort_isBase x))

/-- The total variable set $\mathtt{Var}$ of any signature is countable. -/
instance instCountableVar (S : Signature.{u}) : Countable S.Var :=
  Function.Injective.countable
    (f := fun x : S.Var ↦ varToFiberSumAux x (S.varSort x) rfl)
    (fun x y hxy ↦ varToFiberSumAux_inj (S.varSort x) (S.varSort y) rfl rfl hxy)

/-- The total variable set $\mathtt{Var}$ of any signature is infinite. -/
instance instInfiniteVar (S : Signature.{u}) : Infinite S.Var :=
  Infinite.of_injective (Subtype.val : { x : S.Var // S.varSort x = .agt } → S.Var)
    Subtype.val_injective

/-- Outside any finite set of variables `s`, there exists a fresh variable of any given base sort
`τ`. -/
theorem exists_fresh_var (S : Signature.{u}) {τ : SortType} (hτ : τ.IsBase)
    (s : Finset S.Var) : ∃ x : S.Var, S.varSort x = τ ∧ x ∉ s := by
  classical
  cases hτ with
  | agt =>
    obtain ⟨⟨x, hx⟩, hmem⟩ :=
      Infinite.exists_notMem_finset (s.subtype fun y ↦ S.varSort y = .agt)
    exact ⟨x, hx, fun hxs ↦ hmem (Finset.mem_subtype.mpr hxs)⟩
  | obj =>
    obtain ⟨⟨x, hx⟩, hmem⟩ :=
      Infinite.exists_notMem_finset (s.subtype fun y ↦ S.varSort y = .obj)
    exact ⟨x, hx, fun hxs ↦ hmem (Finset.mem_subtype.mpr hxs)⟩

/-- Every base sort is inhabited by at least one variable in `S`. -/
theorem exists_var_of_isBase (S : Signature.{u}) {τ : SortType} (hτ : τ.IsBase) :
    ∃ x : S.Var, S.varSort x = τ := by
  obtain ⟨x, hx, _⟩ := S.exists_fresh_var hτ ∅
  exact ⟨x, hx⟩

/-- For every constant $c$, there exists a variable $x$ of the same sort $\mathtt{t}(x) =
\mathtt{t}(c)$. -/
theorem exists_var_varSort_eq_constSort (S : Signature.{u}) (c : S.Const) :
    ∃ x : S.Var, S.varSort x = S.constSort c :=
  S.exists_var_of_isBase (S.constSort_isBase c)

/-- Any relation symbol whose arity is not $2$ is distinct from the equality symbol `eqRel`. -/
theorem ne_eqRel_of_relArgSorts_length_ne_two {S : Signature.{u}} {P : S.Rel}
    (h : (S.relArgSorts P).length ≠ 2) : P ≠ S.eqRel := by
  rintro rfl; exact h (by simp)

/-- Any unary relation symbol is distinct from the equality symbol `eqRel`. -/
theorem ne_eqRel_of_relArgSorts_eq_singleton {S : Signature.{u}} {P : S.Rel} {τ : SortType}
    (hP : S.relArgSorts P = [τ]) : P ≠ S.eqRel :=
  ne_eqRel_of_relArgSorts_length_ne_two (by simp [hP])

end Signature

/-! ### Canonical benchmark signature -/

private def canonicalVarSort : ULift.{u} (ℕ ⊕ ℕ) → SortType
  | ⟨Sum.inl _⟩ => .agt
  | ⟨Sum.inr _⟩ => .obj

private def canonicalAgtEmb : ℕ ↪ { x : ULift.{u} (ℕ ⊕ ℕ) // canonicalVarSort x = .agt } where
  toFun n := ⟨⟨Sum.inl n⟩, rfl⟩
  inj' _ _ h := Sum.inl.inj (ULift.up.inj (Subtype.mk.inj h))

private def canonicalObjEmb : ℕ ↪ { x : ULift.{u} (ℕ ⊕ ℕ) // canonicalVarSort x = .obj } where
  toFun n := ⟨⟨Sum.inr n⟩, rfl⟩
  inj' _ _ h := Sum.inr.inj (ULift.up.inj (Subtype.mk.inj h))

/-- Concrete universe-polymorphic benchmark signature containing countably infinite agent and
object variables, an agent constant, an object constant, a unary function symbol, the binary
equality relation, and a unary relation of argument sort $\langle \mathtt{agt\_or\_obj} \rangle$. -/
def canonicalSignature : Signature.{u} where
  Var := ULift.{u} (ℕ ⊕ ℕ)
  Const := ULift.{u} Bool
  Func := ULift.{u} Unit
  Rel := ULift.{u} Bool
  eqRel := ⟨false⟩
  varSort := canonicalVarSort
  constSort c := if c.down then .agt else .obj
  funcArgSorts _ := [.agtOrObj]
  funcRetSort _ := .agt
  relArgSorts P := if P.down then [.agtOrObj] else [.agtOrObj, .agtOrObj]
  varSort_isBase := by rintro ⟨n | n⟩ <;> simp [canonicalVarSort]
  countable_var_agt := inferInstance
  infinite_var_agt := Infinite.of_injective canonicalAgtEmb canonicalAgtEmb.injective
  countable_var_obj := inferInstance
  infinite_var_obj := Infinite.of_injective canonicalObjEmb canonicalObjEmb.injective
  countable_const := inferInstance
  constSort_isBase := by rintro ⟨_ | _⟩ <;> simp
  countable_func := inferInstance
  funcRetSort_isBase _ := .agt
  countable_rel := inferInstance
  relArgSorts_eqRel := rfl

/-- `Signature.{u}` is nonempty in every universe `u`. -/
instance instNonemptySignature : Nonempty Signature.{u} := ⟨canonicalSignature.{u}⟩

/-- In `canonicalSignature`, there exist an agent variable $x$, an agent constant $c$, and a unary
relation symbol $P$ of argument sort $\langle \mathtt{agt\_or\_obj} \rangle$, witnessing joint
non-vacuity of the hypotheses of Sawasaki's unprovability and incompleteness theorems. -/
theorem exists_canonical_witness :
    ∃ (x : canonicalSignature.{u}.Var) (c : canonicalSignature.{u}.Const)
      (P : canonicalSignature.{u}.Rel),
      canonicalSignature.{u}.varSort x = .agt ∧
      canonicalSignature.{u}.constSort c = .agt ∧
      canonicalSignature.{u}.relArgSorts P = [.agtOrObj] :=
  ⟨⟨Sum.inl 0⟩, ⟨true⟩, ⟨true⟩, rfl, rfl, rfl⟩

/-! ### Encapsulated well-typed terms -/

private inductive PreTerm (S : Signature.{u}) : Type u where
  | var (x : S.Var) : PreTerm S
  | const (c : S.Const) : PreTerm S
  | app (f : S.Func) (args : Fin (S.funcArgSorts f).length → PreTerm S) : PreTerm S

private def PreTerm.sort {S : Signature.{u}} : PreTerm S → SortType
  | .var x => S.varSort x
  | .const c => S.constSort c
  | .app f _ => S.funcRetSort f

private def PreTerm.IsWellTyped {S : Signature.{u}} : PreTerm S → Prop
  | .var _ => True
  | .const _ => True
  | .app f args =>
      (∀ i, (args i).IsWellTyped) ∧
        ∀ i : Fin (S.funcArgSorts f).length, (args i).sort ≤ (S.funcArgSorts f)[i]

/-- A well-typed term over signature `S`, built inductively from variables, constants, and
sort-compatible function applications $f(t_1, \dots, t_n)$. -/
inductive Term (S : Signature.{u}) : Type u where
  | private mk (raw : PreTerm S) (wellTyped : raw.IsWellTyped) : Term S

namespace Term

section Core

variable {S : Signature.{u}}

private def raw : Term S → PreTerm S | .mk r _ => r
private theorem wellTyped : (t : Term S) → t.raw.IsWellTyped | .mk _ h => h

private theorem ext_raw {t₁ t₂ : Term S} (h : t₁.raw = t₂.raw) : t₁ = t₂ := by
  cases t₁; cases t₂; cases h; rfl

/-- Syntactic sort $\mathtt{t}(t)$ of a well-typed term $t$. -/
def sort (t : Term S) : SortType := t.raw.sort

/-- Variable term $x$ for $x \in \mathtt{Var}$. -/
def var (x : S.Var) : Term S := .mk (.var x) trivial

/-- Constant term $c$ for $c \in \mathtt{Cn}$. -/
def const (c : S.Const) : Term S := .mk (.const c) trivial

/-- Function application term $f(t_1, \dots, t_n)$ when each argument sort subtypes into the
corresponding parameter sort of $f$. -/
def app (f : S.Func) (args : Fin (S.funcArgSorts f).length → Term S)
    (hargs : ∀ i : Fin (S.funcArgSorts f).length, (args i).sort ≤ (S.funcArgSorts f)[i]) :
    Term S :=
  .mk (.app f (fun i ↦ (args i).raw)) ⟨fun i ↦ (args i).wellTyped, hargs⟩

/-- Dependent structural recursor on well-typed terms `Term S` into an arbitrary `Sort w`. -/
@[elab_as_elim]
def recOnTerm {motive : Term S → Sort w}
    (var : (x : S.Var) → motive (Term.var x))
    (const : (c : S.Const) → motive (Term.const c))
    (app : (f : S.Func) → (args : Fin (S.funcArgSorts f).length → Term S) →
      (hargs : ∀ i : Fin (S.funcArgSorts f).length, (args i).sort ≤ (S.funcArgSorts f)[i]) →
      ((i : Fin (S.funcArgSorts f).length) → motive (args i)) →
      motive (Term.app f args hargs))
    (t : Term S) : motive t :=
  let rec go : (raw : PreTerm S) → (h : raw.IsWellTyped) → motive (.mk raw h)
    | .var x, _ => var x
    | .const c, _ => const c
    | .app f rawArgs, h =>
        app f (fun i ↦ .mk (rawArgs i) (h.1 i)) h.2 (fun i ↦ go (rawArgs i) (h.1 i))
  match t with
  | .mk r h => go r h

section RecSimp

variable {motive : Term S → Sort w}
  (var : (x : S.Var) → motive (Term.var x))
  (const : (c : S.Const) → motive (Term.const c))
  (app : (f : S.Func) → (args : Fin (S.funcArgSorts f).length → Term S) →
    (hargs : ∀ i : Fin (S.funcArgSorts f).length, (args i).sort ≤ (S.funcArgSorts f)[i]) →
    ((i : Fin (S.funcArgSorts f).length) → motive (args i)) →
    motive (Term.app f args hargs))

@[simp] theorem recOnTerm_var (x : S.Var) :
    recOnTerm var const app (Term.var x) = var x := by rfl

@[simp] theorem recOnTerm_const (c : S.Const) :
    recOnTerm var const app (Term.const c) = const c := by rfl

private theorem app_congr_eta (f : S.Func) {args₁ args₂ : Fin (S.funcArgSorts f).length → Term S}
    (h : args₁ = args₂)
    (hargs₁ : ∀ i : Fin (S.funcArgSorts f).length, (args₁ i).sort ≤ (S.funcArgSorts f)[i])
    (hargs₂ : ∀ i : Fin (S.funcArgSorts f).length, (args₂ i).sort ≤ (S.funcArgSorts f)[i])
    (hm : motive (Term.app f args₁ hargs₁) = motive (Term.app f args₂ hargs₂) := by subst h; rfl) :
    cast hm (app f args₁ hargs₁ (fun i ↦ recOnTerm var const app (args₁ i))) =
      app f args₂ hargs₂ (fun i ↦ recOnTerm var const app (args₂ i)) := by
  subst h; rfl

@[simp] theorem recOnTerm_app (f : S.Func) (args : Fin (S.funcArgSorts f).length → Term S)
    (hargs : ∀ i : Fin (S.funcArgSorts f).length, (args i).sort ≤ (S.funcArgSorts f)[i]) :
    recOnTerm var const app (Term.app f args hargs) =
      app f args hargs (fun i ↦ recOnTerm var const app (args i)) := by
  have ha : (fun i ↦ Term.mk (args i).raw (args i).wellTyped) = args := by
    funext i; cases args i; rfl
  exact app_congr_eta var const app f ha hargs hargs rfl

end RecSimp

/-- Structural induction principle for propositions over `Term S`. -/
@[elab_as_elim]
theorem induction_on {motive : Term S → Prop} (t : Term S)
    (var : ∀ x : S.Var, motive (Term.var x))
    (const : ∀ c : S.Const, motive (Term.const c))
    (app : ∀ (f : S.Func) (args : Fin (S.funcArgSorts f).length → Term S)
      (hargs : ∀ i : Fin (S.funcArgSorts f).length, (args i).sort ≤ (S.funcArgSorts f)[i]),
      (∀ i, motive (args i)) → motive (Term.app f args hargs)) :
    motive t :=
  recOnTerm var const app t

@[simp] theorem var_inj {x y : S.Var} : Term.var x = Term.var y ↔ x = y :=
  ⟨fun h ↦ PreTerm.var.inj (congrArg Term.raw h), fun h ↦ h ▸ rfl⟩

@[simp] theorem const_inj {c d : S.Const} : Term.const c = Term.const d ↔ c = d :=
  ⟨fun h ↦ PreTerm.const.inj (congrArg Term.raw h), fun h ↦ h ▸ rfl⟩

@[simp] theorem var_ne_const (x : S.Var) (c : S.Const) : Term.var x ≠ Term.const c :=
  fun h ↦ by nomatch congrArg Term.raw h

@[simp] theorem var_ne_app (x : S.Var) (f : S.Func)
    (args : Fin (S.funcArgSorts f).length → Term S)
    (hargs : ∀ i, (args i).sort ≤ (S.funcArgSorts f)[i]) :
    Term.var x ≠ Term.app f args hargs := fun h ↦ by nomatch congrArg Term.raw h

@[simp] theorem const_ne_app (c : S.Const) (f : S.Func)
    (args : Fin (S.funcArgSorts f).length → Term S)
    (hargs : ∀ i, (args i).sort ≤ (S.funcArgSorts f)[i]) :
    Term.const c ≠ Term.app f args hargs := fun h ↦ by nomatch congrArg Term.raw h

@[simp] theorem sort_var (x : S.Var) : (Term.var x).sort = S.varSort x := by rfl
@[simp] theorem sort_const (c : S.Const) : (Term.const c).sort = S.constSort c := by rfl
@[simp] theorem sort_app (f : S.Func) (args : Fin (S.funcArgSorts f).length → Term S)
    (hargs : ∀ i : Fin (S.funcArgSorts f).length, (args i).sort ≤ (S.funcArgSorts f)[i]) :
    (Term.app f args hargs).sort = S.funcRetSort f := by rfl

/-- Every well-typed term has a base sort ($\mathtt{agt}$ or $\mathtt{obj}$). -/
theorem sort_isBase (t : Term S) : t.sort.IsBase := by
  induction t using Term.induction_on with
  | var x => exact S.varSort_isBase x
  | const c => exact S.constSort_isBase c
  | app f _ _ _ => exact S.funcRetSort_isBase f

/-- Every well-typed term sort subtypes into $\mathtt{agt\_or\_obj}$. -/
theorem sort_le_agtOrObj (t : Term S) : t.sort ≤ .agtOrObj := SortType.le_agtOrObj t.sort

/-- Finite set of variables occurring in a term `t`. -/
noncomputable def vars (t : Term S) : Finset S.Var := by
  classical
  exact recOnTerm (fun x ↦ {x}) (fun _ ↦ ∅) (fun _ _ _ ih ↦ Finset.univ.biUnion ih) t

@[simp] theorem vars_var (x : S.Var) : (Term.var x).vars = {x} := by classical rfl
@[simp] theorem vars_const (c : S.Const) : (Term.const c).vars = ∅ := by classical rfl

@[simp] theorem mem_vars_app {f : S.Func} {args : Fin (S.funcArgSorts f).length → Term S}
    {hargs : ∀ i : Fin (S.funcArgSorts f).length, (args i).sort ≤ (S.funcArgSorts f)[i]}
    {z : S.Var} :
    z ∈ (Term.app f args hargs).vars ↔ ∃ i, z ∈ (args i).vars := by
  classical
  conv_lhs => unfold vars; rw [recOnTerm_app]
  simp; rfl

@[simp] theorem coe_vars_app (f : S.Func) (args : Fin (S.funcArgSorts f).length → Term S)
    (hargs : ∀ i : Fin (S.funcArgSorts f).length, (args i).sort ≤ (S.funcArgSorts f)[i]) :
    ((Term.app f args hargs).vars : Set S.Var) = ⋃ i, ((args i).vars : Set S.Var) := by
  ext z; simp

/-- Syntactic symbol-count length of a term `t`. -/
def length (t : Term S) : ℕ :=
  recOnTerm (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ _ ih ↦ 1 + ∑ i, ih i) t

@[simp] theorem length_var (x : S.Var) : (Term.var x).length = 1 := by rfl
@[simp] theorem length_const (c : S.Const) : (Term.const c).length = 1 := by rfl
@[simp] theorem length_app (f : S.Func) (args : Fin (S.funcArgSorts f).length → Term S)
    (hargs : ∀ i : Fin (S.funcArgSorts f).length, (args i).sort ≤ (S.funcArgSorts f)[i]) :
    (Term.app f args hargs).length = 1 + ∑ i, (args i).length := by
  conv_lhs => unfold length; rw [recOnTerm_app]
  rfl

/-- Every term has positive syntactic length. -/
theorem length_pos (t : Term S) : 0 < t.length := by
  induction t using Term.induction_on <;> simp [Nat.succ_add]

private noncomputable def substAux (s : Term S) (x : S.Var) (hsort : S.varSort x = s.sort)
    (t : Term S) : { u : Term S // u.sort = t.sort } := by
  classical
  exact recOnTerm
    (motive := fun t ↦ { u : Term S // u.sort = t.sort })
    (fun y ↦ if h : y = x then ⟨s, by rw [sort_var, h, hsort]⟩ else ⟨Term.var y, rfl⟩)
    (fun c ↦ ⟨Term.const c, rfl⟩)
    (fun f _ hargs ih ↦
      ⟨Term.app f (fun i ↦ (ih i).1) (fun i ↦ (ih i).2.symm ▸ hargs i), rfl⟩)
    t

/-- Capture-free term substitution $t(s/x)$ replacing variable `x` by term `s` of matching sort
$\mathtt{t}(x) = \mathtt{t}(s)$. -/
noncomputable def subst (t s : Term S) (x : S.Var) (hsort : S.varSort x = s.sort) : Term S :=
  (substAux s x hsort t).1

@[simp] theorem sort_subst (t s : Term S) (x : S.Var) (hsort : S.varSort x = s.sort) :
    (t.subst s x hsort).sort = t.sort := (substAux s x hsort t).2

@[simp] theorem subst_var_same (s : Term S) (x : S.Var) (hsort : S.varSort x = s.sort) :
    (Term.var x).subst s x hsort = s := by
  classical
  change (if h : x = x then (⟨s, by rw [sort_var, h, hsort]⟩ :
    { u : Term S // u.sort = (Term.var x).sort }) else ⟨Term.var x, rfl⟩).1 = s
  simp

@[simp] theorem subst_var_of_ne {y x : S.Var} (hyx : y ≠ x) (s : Term S)
    (hsort : S.varSort x = s.sort) :
    (Term.var y).subst s x hsort = Term.var y := by
  classical
  change (if h : y = x then (⟨s, by rw [sort_var, h, hsort]⟩ :
    { u : Term S // u.sort = (Term.var y).sort }) else ⟨Term.var y, rfl⟩).1 = Term.var y
  split_ifs with h
  · exact absurd h hyx
  · rfl

@[simp] theorem subst_const (c : S.Const) (s : Term S) (x : S.Var)
    (hsort : S.varSort x = s.sort) :
    (Term.const c).subst s x hsort = Term.const c := by rfl

@[simp] theorem subst_app (f : S.Func) (args : Fin (S.funcArgSorts f).length → Term S)
    (hargs : ∀ i : Fin (S.funcArgSorts f).length, (args i).sort ≤ (S.funcArgSorts f)[i])
    (s : Term S) (x : S.Var) (hsort : S.varSort x = s.sort) :
    (Term.app f args hargs).subst s x hsort =
      Term.app f (fun i ↦ (args i).subst s x hsort)
        (fun i ↦ by rw [sort_subst]; exact hargs i) := by
  classical
  unfold subst substAux
  rw [recOnTerm_app]

@[simp] theorem subst_self (t : Term S) (x : S.Var)
    (hsort : S.varSort x = (Term.var x).sort := (sort_var x).symm) :
    t.subst (Term.var x) x hsort = t := by
  induction t using Term.induction_on with
  | var y => by_cases hyx : y = x <;> simp [hyx]
  | const _ => simp
  | app _ _ _ ih => simp only [subst_app]; congr; funext i; exact ih i

/-- Substituting for a variable `x` that does not occur in `t` leaves `t` unchanged. -/
theorem subst_of_not_mem_vars {t s : Term S} {x : S.Var}
    (hsort : S.varSort x = s.sort) (hx : x ∉ t.vars) :
    t.subst s x hsort = t := by
  induction t using Term.induction_on with
  | var y =>
    have hyx : y ≠ x := fun h ↦ hx (by simp [h])
    simp [hyx]
  | const _ => simp
  | app _ _ _ ih =>
    simp only [mem_vars_app, not_exists] at hx
    simp only [subst_app]; congr; funext i; exact ih i (hx i)

/-- Every variable occurring in $t(s/x)$ either occurred in $t$ (other than $x$) or occurs in
$s$. -/
theorem mem_vars_subst {t s : Term S} {x z : S.Var} (hsort : S.varSort x = s.sort)
    (hz : z ∈ (t.subst s x hsort).vars) :
    (z ≠ x ∧ z ∈ t.vars) ∨ z ∈ s.vars := by
  induction t using Term.induction_on with
  | var y =>
    by_cases hyx : y = x
    · subst hyx; simp only [subst_var_same] at hz; exact Or.inr hz
    · simp only [subst_var_of_ne hyx, vars_var, Finset.mem_singleton] at hz
      subst hz; exact Or.inl ⟨hyx, by simp⟩
  | const _ => simp at hz
  | app _ _ _ ih =>
    simp only [subst_app, mem_vars_app] at hz
    obtain ⟨i, hzi⟩ := hz
    exact (ih i hzi).imp_left fun ⟨hzx, hza⟩ ↦ ⟨hzx, by simp only [mem_vars_app]; exact ⟨i, hza⟩⟩

@[simp] theorem length_subst_var (t : Term S) (x y : S.Var)
    (hsort : S.varSort x = (Term.var y).sort) :
    (t.subst (Term.var y) x hsort).length = t.length := by
  induction t using Term.induction_on with
  | var z => by_cases hzx : z = x <;> simp [hzx]
  | const _ => simp
  | app _ _ _ ih => simp [ih]

end Core

end Term

/-! ### Encapsulated well-typed formulas -/

private inductive PreFormula (S : Signature.{u}) : Type u where
  | rel (P : S.Rel) (args : Fin (S.relArgSorts P).length → PreTerm S) : PreFormula S
  | neg (φ : PreFormula S) : PreFormula S
  | conj (φ ψ : PreFormula S) : PreFormula S
  | knows (s : PreTerm S) (φ : PreFormula S) : PreFormula S
  | all (x : S.Var) (φ : PreFormula S) : PreFormula S

private def PreFormula.IsWellTyped {S : Signature.{u}} : PreFormula S → Prop
  | .rel P args =>
      (∀ i, (args i).IsWellTyped) ∧
        ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]
  | .neg φ => φ.IsWellTyped
  | .conj φ ψ => φ.IsWellTyped ∧ ψ.IsWellTyped
  | .knows s φ => s.IsWellTyped ∧ s.sort = .agt ∧ φ.IsWellTyped
  | .all _ φ => φ.IsWellTyped

/-- A well-typed formula of two-sorted term-modal logic over signature `S`, generated by
sort-compatible atomic relations $P(t_1, \dots, t_n)$, negation $\neg \varphi$, conjunction
$\varphi \land \psi$, agent-indexed epistemic modality $K_s \varphi$ ($\mathtt{t}(s) =
\mathtt{agt}$), and universal quantification $\forall x \, \varphi$. -/
inductive Formula (S : Signature.{u}) : Type u where
  | private mk (raw : PreFormula S) (wellTyped : raw.IsWellTyped) : Formula S

namespace Formula

section Core

variable {S : Signature.{u}}

private def raw : Formula S → PreFormula S | .mk r _ => r
private theorem wellTyped : (φ : Formula S) → φ.raw.IsWellTyped | .mk _ h => h

private theorem ext_raw {φ ψ : Formula S} (h : φ.raw = ψ.raw) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

/-- Atomic relational formula $P(t_1, \dots, t_n)$ when each argument sort subtypes into the
corresponding parameter sort of $P$. -/
def rel (P : S.Rel) (args : Fin (S.relArgSorts P).length → Term S)
    (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]) :
    Formula S :=
  .mk (.rel P (fun i ↦ (args i).raw)) ⟨fun i ↦ (args i).wellTyped, hargs⟩

/-- Negated formula $\neg \varphi$. -/
def neg (φ : Formula S) : Formula S := .mk (.neg φ.raw) φ.wellTyped

/-- Conjunctive formula $\varphi \land \psi$. -/
def conj (φ ψ : Formula S) : Formula S := .mk (.conj φ.raw ψ.raw) ⟨φ.wellTyped, ψ.wellTyped⟩

/-- Agent-indexed epistemic formula $K_s \varphi$ requiring $\mathtt{t}(s) = \mathtt{agt}$. -/
def knows (s : Term S) (hs : s.sort = .agt) (φ : Formula S) : Formula S :=
  .mk (.knows s.raw φ.raw) ⟨s.wellTyped, hs, φ.wellTyped⟩

/-- Universally quantified formula $\forall x \, \varphi$. -/
def all (x : S.Var) (φ : Formula S) : Formula S := .mk (.all x φ.raw) φ.wellTyped

/-- Helper shifting `knows` across equal index terms without dependent-motive casts. -/
theorem knows_congr {s₁ s₂ : Term S} (hs : s₁ = s₂) (hs₁ : s₁.sort = .agt)
    {φ₁ φ₂ : Formula S} (hφ : φ₁ = φ₂) :
    Formula.knows s₁ hs₁ φ₁ = Formula.knows s₂ (hs ▸ hs₁) φ₂ := by
  subst hs; subst hφ; rfl

/-- Dependent structural recursor on well-typed formulas `Formula S` into an arbitrary `Sort w`. -/
@[elab_as_elim]
def recOnFormula {motive : Formula S → Sort w}
    (rel : (P : S.Rel) → (args : Fin (S.relArgSorts P).length → Term S) →
      (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]) →
      motive (Formula.rel P args hargs))
    (neg : (φ : Formula S) → motive φ → motive φ.neg)
    (conj : (φ ψ : Formula S) → motive φ → motive ψ → motive (φ.conj ψ))
    (knows : (s : Term S) → (hs : s.sort = .agt) → (φ : Formula S) → motive φ →
      motive (Formula.knows s hs φ))
    (all : (x : S.Var) → (φ : Formula S) → motive φ → motive (Formula.all x φ))
    (φ : Formula S) : motive φ :=
  let rec go : (raw : PreFormula S) → (h : raw.IsWellTyped) → motive (.mk raw h)
    | .rel P rawArgs, h => rel P (fun i ↦ .mk (rawArgs i) (h.1 i)) h.2
    | .neg rawΦ, h => neg (.mk rawΦ h) (go rawΦ h)
    | .conj rawΦ rawΨ, h => conj (.mk rawΦ h.1) (.mk rawΨ h.2) (go rawΦ h.1) (go rawΨ h.2)
    | .knows rawS rawΦ, h => knows (.mk rawS h.1) h.2.1 (.mk rawΦ h.2.2) (go rawΦ h.2.2)
    | .all x rawΦ, h => all x (.mk rawΦ h) (go rawΦ h)
  match φ with
  | .mk r h => go r h

section RecSimp

variable {motive : Formula S → Sort w}
  (rel : (P : S.Rel) → (args : Fin (S.relArgSorts P).length → Term S) →
    (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]) →
    motive (Formula.rel P args hargs))
  (neg : (φ : Formula S) → motive φ → motive φ.neg)
  (conj : (φ ψ : Formula S) → motive φ → motive ψ → motive (φ.conj ψ))
  (knows : (s : Term S) → (hs : s.sort = .agt) → (φ : Formula S) → motive φ →
    motive (Formula.knows s hs φ))
  (all : (x : S.Var) → (φ : Formula S) → motive φ → motive (Formula.all x φ))

private theorem rel_congr_eta (P : S.Rel) {args₁ args₂ : Fin (S.relArgSorts P).length → Term S}
    (h : args₁ = args₂)
    (hargs₁ : ∀ i : Fin (S.relArgSorts P).length, (args₁ i).sort ≤ (S.relArgSorts P)[i])
    (hargs₂ : ∀ i : Fin (S.relArgSorts P).length, (args₂ i).sort ≤ (S.relArgSorts P)[i])
    (hm : motive (Formula.rel P args₁ hargs₁) = motive (Formula.rel P args₂ hargs₂) :=
      by subst h; rfl) :
    cast hm (rel P args₁ hargs₁) = rel P args₂ hargs₂ := by
  subst h; rfl

@[simp] theorem recOnFormula_rel (P : S.Rel) (args : Fin (S.relArgSorts P).length → Term S)
    (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]) :
    recOnFormula rel neg conj knows all (Formula.rel P args hargs) = rel P args hargs := by
  have ha : (fun i ↦ Term.mk (args i).raw (args i).wellTyped) = args := by
    funext i; cases args i; rfl
  exact rel_congr_eta rel P ha hargs hargs rfl

@[simp] theorem recOnFormula_neg (φ : Formula S) :
    recOnFormula rel neg conj knows all φ.neg =
      neg φ (recOnFormula rel neg conj knows all φ) := by cases φ; rfl

@[simp] theorem recOnFormula_conj (φ ψ : Formula S) :
    recOnFormula rel neg conj knows all (φ.conj ψ) =
      conj φ ψ (recOnFormula rel neg conj knows all φ)
        (recOnFormula rel neg conj knows all ψ) := by cases φ; cases ψ; rfl

@[simp] theorem recOnFormula_knows (s : Term S) (hs : s.sort = .agt) (φ : Formula S) :
    recOnFormula rel neg conj knows all (Formula.knows s hs φ) =
      knows s hs φ (recOnFormula rel neg conj knows all φ) := by cases s; cases φ; rfl

@[simp] theorem recOnFormula_all (x : S.Var) (φ : Formula S) :
    recOnFormula rel neg conj knows all (Formula.all x φ) =
      all x φ (recOnFormula rel neg conj knows all φ) := by cases φ; rfl

end RecSimp

/-- Structural induction principle for propositions over `Formula S`. -/
@[elab_as_elim]
theorem induction_on {motive : Formula S → Prop} (φ : Formula S)
    (rel : ∀ (P : S.Rel) (args : Fin (S.relArgSorts P).length → Term S)
      (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]),
      motive (Formula.rel P args hargs))
    (neg : ∀ φ : Formula S, motive φ → motive φ.neg)
    (conj : ∀ φ ψ : Formula S, motive φ → motive ψ → motive (φ.conj ψ))
    (knows : ∀ (s : Term S) (hs : s.sort = .agt) (φ : Formula S),
      motive φ → motive (Formula.knows s hs φ))
    (all : ∀ (x : S.Var) (φ : Formula S), motive φ → motive (Formula.all x φ)) :
    motive φ :=
  recOnFormula rel neg conj knows all φ

@[simp] theorem neg_inj {φ ψ : Formula S} : φ.neg = ψ.neg ↔ φ = ψ :=
  ⟨fun h ↦ ext_raw (PreFormula.neg.inj (congrArg Formula.raw h)), fun h ↦ h ▸ rfl⟩

@[simp] theorem conj_inj {φ₁ ψ₁ φ₂ ψ₂ : Formula S} :
    φ₁.conj ψ₁ = φ₂.conj ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  obtain ⟨h₁, h₂⟩ := PreFormula.conj.inj (congrArg Formula.raw h)
  exact ⟨ext_raw h₁, ext_raw h₂⟩

@[simp] theorem knows_inj {s₁ s₂ : Term S} {hs₁ : s₁.sort = .agt} {hs₂ : s₂.sort = .agt}
    {φ₁ φ₂ : Formula S} :
    Formula.knows s₁ hs₁ φ₁ = Formula.knows s₂ hs₂ φ₂ ↔ s₁ = s₂ ∧ φ₁ = φ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hs, hφ⟩ ↦ ?_⟩
  · obtain ⟨hs, hφ⟩ := PreFormula.knows.inj (congrArg Formula.raw h)
    exact ⟨Term.ext_raw hs, ext_raw hφ⟩
  · subst hs; subst hφ; rfl

@[simp] theorem all_inj {x₁ x₂ : S.Var} {φ₁ φ₂ : Formula S} :
    Formula.all x₁ φ₁ = Formula.all x₂ φ₂ ↔ x₁ = x₂ ∧ φ₁ = φ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hφ⟩ ↦ hx ▸ hφ ▸ rfl⟩
  obtain ⟨hx, hφ⟩ := PreFormula.all.inj (congrArg Formula.raw h)
  exact ⟨hx, ext_raw hφ⟩

/-! ### Derived connectives and atomic helpers -/

/-- Atomic equality formula $t = s$, encoded via the signature's distinguished binary relation
`eqRel`. -/
def eqTerm (t s : Term S) : Formula S :=
  Formula.rel S.eqRel (fun i ↦ if (i : ℕ) = 0 then t else s)
    (fun i ↦ by rw [S.getElem_relArgSorts_eqRel]; exact Term.sort_le_agtOrObj _)

/-- Explicit unfolding of `Formula.eqTerm`. -/
theorem eqTerm_def (t s : Term S) :
    Formula.eqTerm t s =
      Formula.rel S.eqRel (fun i ↦ if (i : ℕ) = 0 then t else s)
        (fun i ↦ by rw [S.getElem_relArgSorts_eqRel]; exact Term.sort_le_agtOrObj _) := by rfl

@[simp] theorem eqTerm_inj {t₁ s₁ t₂ s₂ : Term S} :
    Formula.eqTerm t₁ s₁ = Formula.eqTerm t₂ s₂ ↔ t₁ = t₂ ∧ s₁ = s₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, hs⟩ ↦ ht ▸ hs ▸ rfl⟩
  have hraw := congrArg Formula.raw h
  injection hraw with _ hargs
  have hi0 : (0 : ℕ) < (S.relArgSorts S.eqRel).length := by simp
  have hi1 : (1 : ℕ) < (S.relArgSorts S.eqRel).length := by simp
  have h0 := congr_fun hargs ⟨0, hi0⟩
  have h1 := congr_fun hargs ⟨1, hi1⟩
  exact ⟨Term.ext_raw (by simpa using h0), Term.ext_raw (by simpa using h1)⟩

/-- Abbreviated inequality formula $t \neq s \coloneqq \neg (t = s)$. -/
def neTerm (t s : Term S) : Formula S := (Formula.eqTerm t s).neg

/-- Explicit unfolding of `Formula.neTerm`. -/
theorem neTerm_def (t s : Term S) : Formula.neTerm t s = (Formula.eqTerm t s).neg := by rfl

/-- Abbreviated implication $\varphi \to \psi \coloneqq \neg (\varphi \land \neg \psi)$. -/
def imp (φ ψ : Formula S) : Formula S := (φ.conj ψ.neg).neg

/-- Explicit unfolding of `Formula.imp`. -/
theorem imp_def (φ ψ : Formula S) : φ.imp ψ = (φ.conj ψ.neg).neg := by rfl

@[simp] theorem imp_inj {φ₁ ψ₁ φ₂ ψ₂ : Formula S} :
    φ₁.imp ψ₁ = φ₂.imp ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by simp [imp_def]

/-- Abbreviated existential quantification $\exists x \, \varphi \coloneqq \neg \forall x \,
\neg \varphi$. -/
def ex (x : S.Var) (φ : Formula S) : Formula S := (Formula.all x φ.neg).neg

/-- Explicit unfolding of `Formula.ex`. -/
theorem ex_def (x : S.Var) (φ : Formula S) : Formula.ex x φ = (Formula.all x φ.neg).neg := by rfl

/-- Unary relational formula $P(t)$ when `P` has single argument sort `τ` and $\mathtt{t}(t)
\preccurlyeq \tau$. -/
def unaryRel (P : S.Rel) (t : Term S) {τ : SortType}
    (hP : S.relArgSorts P = [τ]) (ht : t.sort ≤ τ) : Formula S :=
  Formula.rel P (fun _ ↦ t) (fun i ↦ by
    have hi : (i : ℕ) = 0 := by
      have hi' := i.2
      simp only [hP, List.length_cons, List.length_nil] at hi'
      omega
    simpa [hP, hi] using ht)

/-- Explicit unfolding of `Formula.unaryRel`. -/
theorem unaryRel_def (P : S.Rel) (t : Term S) {τ : SortType}
    (hP : S.relArgSorts P = [τ]) (ht : t.sort ≤ τ) :
    Formula.unaryRel P t hP ht =
      Formula.rel P (fun _ ↦ t) (fun i ↦ by
        have hi : (i : ℕ) = 0 := by
          have hi' := i.2
          simp only [hP, List.length_cons, List.length_nil] at hi'
          omega
        simpa [hP, hi] using ht) := by rfl

/-- The benchmark first-order formula $x = c \to (P(x) \to P(c))$ witnessing the semantic
incompleteness of $\mathsf{H}\mathbf{K}$ when $P$ has sort $\langle \mathtt{agt\_or\_obj}
\rangle$. -/
def eqImpRelImpRel (x : S.Var) (c : S.Const) (P : S.Rel)
    (hP : S.relArgSorts P = [.agtOrObj]) : Formula S :=
  (Formula.eqTerm (Term.var x) (Term.const c)).imp
    ((Formula.unaryRel P (Term.var x) hP (Term.sort_le_agtOrObj _)).imp
      (Formula.unaryRel P (Term.const c) hP (Term.sort_le_agtOrObj _)))

/-- Explicit unfolding of `Formula.eqImpRelImpRel`. -/
theorem eqImpRelImpRel_def (x : S.Var) (c : S.Const) (P : S.Rel)
    (hP : S.relArgSorts P = [.agtOrObj]) :
    Formula.eqImpRelImpRel x c P hP =
      (Formula.eqTerm (Term.var x) (Term.const c)).imp
        ((Formula.unaryRel P (Term.var x) hP (Term.sort_le_agtOrObj _)).imp
          (Formula.unaryRel P (Term.const c) hP (Term.sort_le_agtOrObj _))) := by rfl

/-! ### Free variables, bound variables, length, and substitution on formulas -/

/-- Finite set of free variables of a formula $\varphi$, where $\mathrm{FV}(K_s \varphi) =
\mathrm{Vars}(s) \cup \mathrm{FV}(\varphi)$. -/
noncomputable def freeVars (φ : Formula S) : Finset S.Var := by
  classical
  exact recOnFormula (fun _ args _ ↦ Finset.univ.biUnion (fun i ↦ (args i).vars))
    (fun _ ih ↦ ih) (fun _ _ ih₁ ih₂ ↦ ih₁ ∪ ih₂) (fun s _ _ ih ↦ s.vars ∪ ih)
    (fun x _ ih ↦ ih.erase x) φ

@[simp] theorem mem_freeVars_rel {P : S.Rel} {args : Fin (S.relArgSorts P).length → Term S}
    {hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]}
    {z : S.Var} :
    z ∈ (Formula.rel P args hargs).freeVars ↔ ∃ i, z ∈ (args i).vars := by
  classical rw [freeVars, recOnFormula_rel]; simp

@[simp] theorem freeVars_neg (φ : Formula S) : φ.neg.freeVars = φ.freeVars := by
  classical rw [freeVars, recOnFormula_neg]; rfl

@[simp] theorem mem_freeVars_conj {φ ψ : Formula S} {z : S.Var} :
    z ∈ (φ.conj ψ).freeVars ↔ z ∈ φ.freeVars ∨ z ∈ ψ.freeVars := by
  classical rw [freeVars, recOnFormula_conj]; exact Finset.mem_union

@[simp] theorem mem_freeVars_knows {s : Term S} {hs : s.sort = .agt} {φ : Formula S}
    {z : S.Var} :
    z ∈ (Formula.knows s hs φ).freeVars ↔ z ∈ s.vars ∨ z ∈ φ.freeVars := by
  classical rw [freeVars, recOnFormula_knows]; exact Finset.mem_union

@[simp] theorem mem_freeVars_all {x : S.Var} {φ : Formula S} {z : S.Var} :
    z ∈ (Formula.all x φ).freeVars ↔ z ≠ x ∧ z ∈ φ.freeVars := by
  classical rw [freeVars, recOnFormula_all]; exact Finset.mem_erase

@[simp] theorem coe_freeVars_rel (P : S.Rel) (args : Fin (S.relArgSorts P).length → Term S)
    (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]) :
    ((Formula.rel P args hargs).freeVars : Set S.Var) = ⋃ i, ((args i).vars : Set S.Var) := by
  ext z; simp

@[simp] theorem coe_freeVars_conj (φ ψ : Formula S) :
    ((φ.conj ψ).freeVars : Set S.Var) = (φ.freeVars : Set S.Var) ∪ ψ.freeVars := by ext z; simp

@[simp] theorem coe_freeVars_knows (s : Term S) (hs : s.sort = .agt) (φ : Formula S) :
    ((Formula.knows s hs φ).freeVars : Set S.Var) = (s.vars : Set S.Var) ∪ φ.freeVars := by
  ext z; simp

@[simp] theorem coe_freeVars_all (x : S.Var) (φ : Formula S) :
    ((Formula.all x φ).freeVars : Set S.Var) = (φ.freeVars : Set S.Var) \ {x} := by
  ext z; simp [and_comm]

@[simp] theorem mem_freeVars_eqTerm {t s : Term S} {z : S.Var} :
    z ∈ (Formula.eqTerm t s).freeVars ↔ z ∈ t.vars ∨ z ∈ s.vars := by
  rw [eqTerm_def, mem_freeVars_rel]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hi0 : (i : ℕ) = 0 <;> simp only [hi0, ↓reduceIte] at hi
    · exact Or.inl hi
    · exact Or.inr hi
  · rcases h with ht | hs
    · exact ⟨⟨0, by simp⟩, by simpa using ht⟩
    · exact ⟨⟨1, by simp⟩, by simpa using hs⟩

@[simp] theorem mem_freeVars_neTerm {t s : Term S} {z : S.Var} :
    z ∈ (Formula.neTerm t s).freeVars ↔ z ∈ t.vars ∨ z ∈ s.vars := by simp [neTerm_def]

@[simp] theorem mem_freeVars_imp {φ ψ : Formula S} {z : S.Var} :
    z ∈ (φ.imp ψ).freeVars ↔ z ∈ φ.freeVars ∨ z ∈ ψ.freeVars := by simp [imp_def]

@[simp] theorem mem_freeVars_ex {x : S.Var} {φ : Formula S} {z : S.Var} :
    z ∈ (Formula.ex x φ).freeVars ↔ z ≠ x ∧ z ∈ φ.freeVars := by simp [ex_def]

@[simp] theorem freeVars_unaryRel (P : S.Rel) (t : Term S) {τ : SortType}
    (hP : S.relArgSorts P = [τ]) (ht : t.sort ≤ τ) :
    (Formula.unaryRel P t hP ht).freeVars = t.vars := by
  ext z; simp only [unaryRel_def, mem_freeVars_rel]
  exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨⟨0, by simp [hP]⟩, hz⟩⟩

@[simp] theorem freeVars_eqImpRelImpRel (x : S.Var) (c : S.Const) (P : S.Rel)
    (hP : S.relArgSorts P = [.agtOrObj]) :
    (Formula.eqImpRelImpRel x c P hP).freeVars = {x} := by ext z; simp [eqImpRelImpRel_def]

/-- Finite set of bound variables occurring under quantifiers in a formula $\varphi$. -/
noncomputable def boundVars (φ : Formula S) : Finset S.Var := by
  classical
  exact recOnFormula (fun _ _ _ ↦ ∅) (fun _ ih ↦ ih) (fun _ _ ih₁ ih₂ ↦ ih₁ ∪ ih₂)
    (fun _ _ _ ih ↦ ih) (fun x _ ih ↦ insert x ih) φ

@[simp] theorem boundVars_rel (P : S.Rel) (args : Fin (S.relArgSorts P).length → Term S)
    (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]) :
    (Formula.rel P args hargs).boundVars = ∅ := by classical rw [boundVars, recOnFormula_rel]

@[simp] theorem boundVars_neg (φ : Formula S) : φ.neg.boundVars = φ.boundVars := by
  classical rw [boundVars, recOnFormula_neg]; rfl

@[simp] theorem mem_boundVars_conj {φ ψ : Formula S} {z : S.Var} :
    z ∈ (φ.conj ψ).boundVars ↔ z ∈ φ.boundVars ∨ z ∈ ψ.boundVars := by
  classical rw [boundVars, recOnFormula_conj]; exact Finset.mem_union

@[simp] theorem boundVars_knows (s : Term S) (hs : s.sort = .agt) (φ : Formula S) :
    (Formula.knows s hs φ).boundVars = φ.boundVars := by
  classical rw [boundVars, recOnFormula_knows]; rfl

@[simp] theorem mem_boundVars_all {x : S.Var} {φ : Formula S} {z : S.Var} :
    z ∈ (Formula.all x φ).boundVars ↔ z = x ∨ z ∈ φ.boundVars := by
  classical rw [boundVars, recOnFormula_all]; exact Finset.mem_insert

@[simp] theorem coe_boundVars_conj (φ ψ : Formula S) :
    ((φ.conj ψ).boundVars : Set S.Var) = (φ.boundVars : Set S.Var) ∪ ψ.boundVars := by ext z; simp

@[simp] theorem coe_boundVars_all (x : S.Var) (φ : Formula S) :
    ((Formula.all x φ).boundVars : Set S.Var) = insert x (φ.boundVars : Set S.Var) := by ext z; simp

@[simp] theorem boundVars_eqTerm (t s : Term S) : (Formula.eqTerm t s).boundVars = ∅ := by
  simp [eqTerm_def]

@[simp] theorem boundVars_neTerm (t s : Term S) : (Formula.neTerm t s).boundVars = ∅ := by
  simp [neTerm_def]

@[simp] theorem mem_boundVars_imp {φ ψ : Formula S} {z : S.Var} :
    z ∈ (φ.imp ψ).boundVars ↔ z ∈ φ.boundVars ∨ z ∈ ψ.boundVars := by simp [imp_def]

@[simp] theorem mem_boundVars_ex {x : S.Var} {φ : Formula S} {z : S.Var} :
    z ∈ (Formula.ex x φ).boundVars ↔ z = x ∨ z ∈ φ.boundVars := by simp [ex_def]

@[simp] theorem boundVars_unaryRel (P : S.Rel) (t : Term S) {τ : SortType}
    (hP : S.relArgSorts P = [τ]) (ht : t.sort ≤ τ) :
    (Formula.unaryRel P t hP ht).boundVars = ∅ := by simp [unaryRel_def]

@[simp] theorem boundVars_eqImpRelImpRel (x : S.Var) (c : S.Const) (P : S.Rel)
    (hP : S.relArgSorts P = [.agtOrObj]) :
    (Formula.eqImpRelImpRel x c P hP).boundVars = ∅ := by ext z; simp [eqImpRelImpRel_def]

/-- Syntactic symbol-count length of a formula $\varphi$. -/
def length (φ : Formula S) : ℕ :=
  recOnFormula (fun _ args _ ↦ 1 + ∑ i, (args i).length) (fun _ ih ↦ 1 + ih)
    (fun _ _ ih₁ ih₂ ↦ 1 + ih₁ + ih₂) (fun s _ _ ih ↦ 1 + s.length + ih)
    (fun _ _ ih ↦ 1 + ih) φ

@[simp] theorem length_rel (P : S.Rel) (args : Fin (S.relArgSorts P).length → Term S)
    (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]) :
    (Formula.rel P args hargs).length = 1 + ∑ i, (args i).length := by
  rw [length, recOnFormula_rel]

@[simp] theorem length_neg (φ : Formula S) : φ.neg.length = 1 + φ.length := by
  rw [length, recOnFormula_neg]; rfl

@[simp] theorem length_conj (φ ψ : Formula S) :
    (φ.conj ψ).length = 1 + φ.length + ψ.length := by rw [length, recOnFormula_conj]; rfl

@[simp] theorem length_knows (s : Term S) (hs : s.sort = .agt) (φ : Formula S) :
    (Formula.knows s hs φ).length = 1 + s.length + φ.length := by
  rw [length, recOnFormula_knows]; rfl

@[simp] theorem length_all (x : S.Var) (φ : Formula S) :
    (Formula.all x φ).length = 1 + φ.length := by rw [length, recOnFormula_all]; rfl

/-- Every formula has positive syntactic length. -/
theorem length_pos (φ : Formula S) : 0 < φ.length := by
  induction φ using Formula.induction_on <;> simp [Nat.succ_add]

/-- Substitution $\varphi(s/x)$ of term `s` for variable `x` of matching sort $\mathtt{t}(x) =
\mathtt{t}(s)$, substituting into modal indices via $(K_t \varphi)(s/x) =
K_{t(s/x)} \varphi(s/x)$ and respecting quantifier shadowing at `x`. -/
noncomputable def subst (φ : Formula S) (s : Term S) (x : S.Var)
    (hsort : S.varSort x = s.sort) : Formula S := by
  classical
  exact recOnFormula
    (fun P args hargs ↦
      Formula.rel P (fun i ↦ (args i).subst s x hsort)
        (fun i ↦ (Term.sort_subst (args i) s x hsort).symm ▸ hargs i))
    (fun _ ih ↦ ih.neg)
    (fun _ _ ih₁ ih₂ ↦ ih₁.conj ih₂)
    (fun t ht _ ih ↦ Formula.knows (t.subst s x hsort) ((Term.sort_subst t s x hsort).trans ht) ih)
    (fun z ψ ih ↦ if z = x then Formula.all z ψ else Formula.all z ih)
    φ

@[simp] theorem subst_rel (P : S.Rel) (args : Fin (S.relArgSorts P).length → Term S)
    (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i])
    (s : Term S) (x : S.Var) (hsort : S.varSort x = s.sort) :
    (Formula.rel P args hargs).subst s x hsort =
      Formula.rel P (fun i ↦ (args i).subst s x hsort)
        (fun i ↦ by rw [Term.sort_subst]; exact hargs i) := by
  classical unfold subst; rw [recOnFormula_rel]

@[simp] theorem subst_neg (φ : Formula S) (s : Term S) (x : S.Var)
    (hsort : S.varSort x = s.sort) :
    φ.neg.subst s x hsort = (φ.subst s x hsort).neg := by
  classical unfold subst; rw [recOnFormula_neg]

@[simp] theorem subst_conj (φ ψ : Formula S) (s : Term S) (x : S.Var)
    (hsort : S.varSort x = s.sort) :
    (φ.conj ψ).subst s x hsort = (φ.subst s x hsort).conj (ψ.subst s x hsort) := by
  classical unfold subst; rw [recOnFormula_conj]

@[simp] theorem subst_knows (t : Term S) (ht : t.sort = .agt) (φ : Formula S) (s : Term S)
    (x : S.Var) (hsort : S.varSort x = s.sort) :
    (Formula.knows t ht φ).subst s x hsort =
      Formula.knows (t.subst s x hsort) ((Term.sort_subst t s x hsort).trans ht)
        (φ.subst s x hsort) := by
  classical unfold subst; rw [recOnFormula_knows]

@[simp] theorem subst_all_same (x : S.Var) (φ : Formula S) (s : Term S)
    (hsort : S.varSort x = s.sort) :
    (Formula.all x φ).subst s x hsort = Formula.all x φ := by
  classical unfold subst; rw [recOnFormula_all]; simp

@[simp] theorem subst_all_of_ne {z x : S.Var} (hzx : z ≠ x) (φ : Formula S) (s : Term S)
    (hsort : S.varSort x = s.sort) :
    (Formula.all z φ).subst s x hsort = Formula.all z (φ.subst s x hsort) := by
  classical unfold subst; rw [recOnFormula_all]
  split_ifs with h
  · exact absurd h hzx
  · rfl

@[simp] theorem subst_eqTerm (t₁ t₂ s : Term S) (x : S.Var) (hsort : S.varSort x = s.sort) :
    (Formula.eqTerm t₁ t₂).subst s x hsort =
      Formula.eqTerm (t₁.subst s x hsort) (t₂.subst s x hsort) := by
  simp only [eqTerm_def, subst_rel]
  congr; funext i; split_ifs <;> rfl

@[simp] theorem subst_neTerm (t₁ t₂ s : Term S) (x : S.Var) (hsort : S.varSort x = s.sort) :
    (Formula.neTerm t₁ t₂).subst s x hsort =
      Formula.neTerm (t₁.subst s x hsort) (t₂.subst s x hsort) := by simp [neTerm_def]

@[simp] theorem subst_imp (φ ψ : Formula S) (s : Term S) (x : S.Var)
    (hsort : S.varSort x = s.sort) :
    (φ.imp ψ).subst s x hsort = (φ.subst s x hsort).imp (ψ.subst s x hsort) := by simp [imp_def]

@[simp] theorem subst_ex_same (x : S.Var) (φ : Formula S) (s : Term S)
    (hsort : S.varSort x = s.sort) :
    (Formula.ex x φ).subst s x hsort = Formula.ex x φ := by simp [ex_def]

@[simp] theorem subst_ex_of_ne {z x : S.Var} (hzx : z ≠ x) (φ : Formula S) (s : Term S)
    (hsort : S.varSort x = s.sort) :
    (Formula.ex z φ).subst s x hsort = Formula.ex z (φ.subst s x hsort) := by simp [ex_def, hzx]

@[simp] theorem subst_unaryRel (P : S.Rel) (t : Term S) {τ : SortType}
    (hP : S.relArgSorts P = [τ]) (ht : t.sort ≤ τ)
    (s : Term S) (x : S.Var) (hsort : S.varSort x = s.sort) :
    (Formula.unaryRel P t hP ht).subst s x hsort =
      Formula.unaryRel P (t.subst s x hsort) hP
        (by rw [Term.sort_subst]; exact ht) := by simp [unaryRel_def]

@[simp] theorem subst_self (φ : Formula S) (x : S.Var)
    (hsort : S.varSort x = (Term.var x).sort := (Term.sort_var x).symm) :
    φ.subst (Term.var x) x hsort = φ := by
  induction φ using Formula.induction_on with
  | rel _ args _ =>
    simp only [subst_rel]; congr; funext i; exact Term.subst_self (args i) x hsort
  | neg _ ih => simp [ih]
  | conj _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | knows t ht _ ih => rw [subst_knows]; exact knows_congr (Term.subst_self t x hsort) _ ih
  | all z _ ih => by_cases hzx : z = x <;> simp [hzx, ih]

/-- Substituting for a variable `x` that is not free in `φ` leaves `φ` unchanged. -/
theorem subst_of_not_mem_freeVars {φ : Formula S} {s : Term S} {x : S.Var}
    (hsort : S.varSort x = s.sort) (hx : x ∉ φ.freeVars) :
    φ.subst s x hsort = φ := by
  induction φ using Formula.induction_on with
  | rel _ args _ =>
    simp only [mem_freeVars_rel, not_exists] at hx
    simp only [subst_rel]; congr; funext i; exact Term.subst_of_not_mem_vars hsort (hx i)
  | neg _ ih => exact congrArg Formula.neg (ih hx)
  | conj _ _ ih₁ ih₂ =>
    simp only [mem_freeVars_conj, not_or] at hx; simp [ih₁ hx.1, ih₂ hx.2]
  | knows t ht _ ih =>
    simp only [mem_freeVars_knows, not_or] at hx
    rw [subst_knows]; exact knows_congr (Term.subst_of_not_mem_vars hsort hx.1) _ (ih hx.2)
  | all z _ ih =>
    by_cases hzx : z = x
    · subst hzx; simp
    · have hxz : x ≠ z := fun h ↦ hzx h.symm
      have hx' : x ∉ _ := fun hmem ↦ hx (mem_freeVars_all.mpr ⟨hxz, hmem⟩)
      simp [hzx, ih hx']

@[simp] theorem boundVars_subst (φ : Formula S) (s : Term S) (x : S.Var)
    (hsort : S.varSort x = s.sort) :
    (φ.subst s x hsort).boundVars = φ.boundVars := by
  induction φ using Formula.induction_on with
  | rel _ _ _ => simp
  | neg _ ih => simp [ih]
  | conj _ _ ih₁ ih₂ => ext w; simp [ih₁, ih₂]
  | knows _ _ _ ih => simp [ih]
  | all z _ ih =>
    by_cases hzx : z = x
    · subst hzx; simp
    · ext w; simp [hzx, ih]

@[simp] theorem length_subst_var (φ : Formula S) (x y : S.Var)
    (hsort : S.varSort x = (Term.var y).sort) :
    (φ.subst (Term.var y) x hsort).length = φ.length := by
  induction φ using Formula.induction_on with
  | rel _ _ _ => simp
  | neg _ ih => simp [ih]
  | conj _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | knows _ _ _ ih => simp [ih]
  | all z _ ih => by_cases hzx : z = x <;> simp [hzx, ih]

/-! ### Propositional evaluation and tautologies -/

/-- Truth-functional propositional evaluation of a formula $\varphi$ under a prime-formula truth
assignment `e : Formula S → Bool`, treating atomic, epistemic, and quantified formulas as
propositional atoms and evaluating $\neg$ and $\land$ truth-functionally. -/
def evalProp (e : Formula S → Bool) (φ : Formula S) : Bool :=
  recOnFormula (fun P args hargs ↦ e (Formula.rel P args hargs)) (fun _ ih ↦ !ih)
    (fun _ _ ih₁ ih₂ ↦ ih₁ && ih₂) (fun s hs ψ _ ↦ e (Formula.knows s hs ψ))
    (fun x ψ _ ↦ e (Formula.all x ψ)) φ

@[simp] theorem evalProp_rel (e : Formula S → Bool) (P : S.Rel)
    (args : Fin (S.relArgSorts P).length → Term S)
    (hargs : ∀ i : Fin (S.relArgSorts P).length, (args i).sort ≤ (S.relArgSorts P)[i]) :
    (Formula.rel P args hargs).evalProp e = e (Formula.rel P args hargs) := by
  rw [evalProp, recOnFormula_rel]

@[simp] theorem evalProp_knows (e : Formula S → Bool) (s : Term S) (hs : s.sort = .agt)
    (φ : Formula S) :
    (Formula.knows s hs φ).evalProp e = e (Formula.knows s hs φ) := by rfl

@[simp] theorem evalProp_all (e : Formula S → Bool) (x : S.Var) (φ : Formula S) :
    (Formula.all x φ).evalProp e = e (Formula.all x φ) := by rfl

@[simp] theorem evalProp_neg (e : Formula S → Bool) (φ : Formula S) :
    φ.neg.evalProp e = !φ.evalProp e := by rw [evalProp, recOnFormula_neg]; rfl

@[simp] theorem evalProp_conj (e : Formula S → Bool) (φ ψ : Formula S) :
    (φ.conj ψ).evalProp e = (φ.evalProp e && ψ.evalProp e) := by
  rw [evalProp, recOnFormula_conj]; rfl

@[simp] theorem evalProp_imp (e : Formula S → Bool) (φ ψ : Formula S) :
    (φ.imp ψ).evalProp e = !(φ.evalProp e && !ψ.evalProp e) := by simp [imp_def]

@[simp] theorem evalProp_eqTerm (e : Formula S → Bool) (t s : Term S) :
    (Formula.eqTerm t s).evalProp e = e (Formula.eqTerm t s) := by simp [eqTerm_def]

/-- A term-modal formula $\varphi$ is a propositional tautology if it evaluates to `true` under
every prime-formula Boolean assignment `e`. -/
def IsPropTautology (φ : Formula S) : Prop :=
  ∀ e : Formula S → Bool, φ.evalProp e = true

/-- Explicit unfolding of `Formula.IsPropTautology`. -/
theorem isPropTautology_def (φ : Formula S) :
    φ.IsPropTautology ↔ ∀ e : Formula S → Bool, φ.evalProp e = true := by rfl

/-- Reflexive implication $\varphi \to \varphi$ is a propositional tautology. -/
theorem isPropTautology_imp_self (φ : Formula S) : (φ.imp φ).IsPropTautology := by
  intro e; simp only [evalProp_imp]; cases φ.evalProp e <;> rfl

/-- Classical propositional axiom $\varphi \to (\psi \to \varphi)$ is a propositional tautology. -/
theorem isPropTautology_ax1 (φ ψ : Formula S) : (φ.imp (ψ.imp φ)).IsPropTautology := by
  intro e; simp only [evalProp_imp]; cases φ.evalProp e <;> cases ψ.evalProp e <;> rfl

/-- Frege distribution $(\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to
\chi))$ is a propositional tautology. -/
theorem isPropTautology_ax2 (φ ψ χ : Formula S) :
    ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).IsPropTautology := by
  intro e; simp only [evalProp_imp]
  cases φ.evalProp e <;> cases ψ.evalProp e <;> cases χ.evalProp e <;> rfl

/-- Classical contraposition $(\neg \varphi \to \neg \psi) \to (\psi \to \varphi)$ is a
propositional tautology. -/
theorem isPropTautology_ax3_contrapos (φ ψ : Formula S) :
    ((φ.neg.imp ψ.neg).imp (ψ.imp φ)).IsPropTautology := by
  intro e; simp only [evalProp_imp, evalProp_neg]
  cases φ.evalProp e <;> cases ψ.evalProp e <;> rfl

/-- Propositional tautologies are closed under modus ponens. -/
theorem IsPropTautology.mp {φ ψ : Formula S}
    (himp : (φ.imp ψ).IsPropTautology) (hφ : φ.IsPropTautology) :
    ψ.IsPropTautology := by
  intro e
  have h1 := himp e
  have h2 := hφ e
  simp only [evalProp_imp, h2, Bool.true_and, Bool.not_not] at h1
  exact h1

end Core

end Formula

/-! ### Propositional skeletons and substitution-instance equivalence -/

/-- Pure propositional formula skeletons built from `ℕ`-indexed propositional variables, negation,
and conjunction. -/
inductive PropForm : Type where
  /-- Propositional variable $p_n$. -/
  | var (n : ℕ) : PropForm
  /-- Propositional negation $\neg A$. -/
  | neg (A : PropForm) : PropForm
  /-- Propositional conjunction $A \land B$. -/
  | conj (A B : PropForm) : PropForm
  deriving DecidableEq, Repr

namespace PropForm

/-- Abbreviated propositional implication $A \to B \coloneqq \neg (A \land \neg B)$. -/
def imp (A B : PropForm) : PropForm := (A.conj B.neg).neg

/-- Explicit unfolding of `PropForm.imp`. -/
theorem imp_def (A B : PropForm) : A.imp B = (A.conj B.neg).neg := by rfl

/-- Truth-table evaluation of a propositional skeleton `A` under valuation `v : ℕ → Bool`. -/
def eval (v : ℕ → Bool) : PropForm → Bool
  | .var n => v n
  | .neg A => !A.eval v
  | .conj A B => A.eval v && B.eval v

@[simp] theorem eval_var (v : ℕ → Bool) (n : ℕ) : (PropForm.var n).eval v = v n := by rfl
@[simp] theorem eval_neg (v : ℕ → Bool) (A : PropForm) : A.neg.eval v = !A.eval v := by rfl

@[simp] theorem eval_conj (v : ℕ → Bool) (A B : PropForm) :
    (A.conj B).eval v = (A.eval v && B.eval v) := by rfl

@[simp] theorem eval_imp (v : ℕ → Bool) (A B : PropForm) :
    (A.imp B).eval v = !(A.eval v && !B.eval v) := by rfl

/-- A propositional skeleton `A` is a classical tautology if `A.eval v = true` for every Boolean
valuation `v`. -/
def IsTautology (A : PropForm) : Prop :=
  ∀ v : ℕ → Bool, A.eval v = true

/-- Explicit unfolding of `PropForm.IsTautology`. -/
theorem isTautology_def (A : PropForm) :
    A.IsTautology ↔ ∀ v : ℕ → Bool, A.eval v = true := by rfl

/-- Uniform instantiation of propositional variables in `A` by term-modal formulas `σ : ℕ →
Formula S`. -/
def instantiate {S : Signature.{u}} (σ : ℕ → Formula S) : PropForm → Formula S
  | .var n => σ n
  | .neg A => (A.instantiate σ).neg
  | .conj A B => (A.instantiate σ).conj (B.instantiate σ)

@[simp] theorem instantiate_var {S : Signature.{u}} (σ : ℕ → Formula S) (n : ℕ) :
    (PropForm.var n).instantiate σ = σ n := by rfl

@[simp] theorem instantiate_neg {S : Signature.{u}} (σ : ℕ → Formula S) (A : PropForm) :
    A.neg.instantiate σ = (A.instantiate σ).neg := by rfl

@[simp] theorem instantiate_conj {S : Signature.{u}} (σ : ℕ → Formula S) (A B : PropForm) :
    (A.conj B).instantiate σ = (A.instantiate σ).conj (B.instantiate σ) := by rfl

@[simp] theorem instantiate_imp {S : Signature.{u}} (σ : ℕ → Formula S) (A B : PropForm) :
    (A.imp B).instantiate σ = (A.instantiate σ).imp (B.instantiate σ) := by rfl

/-- Evaluating an instantiated propositional skeleton under `e` coincides with evaluating the
skeleton under the induced valuation `n ↦ (σ n).evalProp e`. -/
theorem evalProp_instantiate {S : Signature.{u}} (A : PropForm) (σ : ℕ → Formula S)
    (e : Formula S → Bool) :
    (A.instantiate σ).evalProp e = A.eval (fun n ↦ (σ n).evalProp e) := by
  induction A with
  | var _ => rfl
  | neg _ ih => simp [ih]
  | conj _ _ ihA ihB => simp [ihA, ihB]

end PropForm

namespace Formula

section TautologySkeleton

variable {S : Signature.{u}}

private def primeAtoms (φ : Formula S) : List (Formula S) :=
  recOnFormula (fun P args hargs ↦ [Formula.rel P args hargs]) (fun _ ih ↦ ih)
    (fun _ _ ih₁ ih₂ ↦ ih₁ ++ ih₂) (fun s hs ψ _ ↦ [Formula.knows s hs ψ])
    (fun x ψ _ ↦ [Formula.all x ψ]) φ

private def findAtomIdx (eqF : Formula S → Formula S → Bool) :
    List (Formula S) → Formula S → ℕ
  | [], _ => 0
  | a :: as, θ => if eqF a θ then 0 else findAtomIdx eqF as θ + 1

private theorem getD_findAtomIdx (eqF : Formula S → Formula S → Bool)
    (heq : ∀ a b, eqF a b = true ↔ a = b) (L : List (Formula S)) (dflt θ : Formula S)
    (hmem : θ ∈ L) : L.getD (findAtomIdx eqF L θ) dflt = θ := by
  induction L with
  | nil => nomatch hmem
  | cons a as ih =>
    simp only [findAtomIdx]
    cases h : eqF a θ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : θ ≠ a := fun hθa ↦ by
        have ht := (heq a θ).mpr hθa.symm; rw [h] at ht; nomatch ht
      rcases List.mem_cons.mp hmem with rfl | has
      · exact absurd rfl hne
      · exact ih has
    · simp only [↓reduceIte, List.getD_cons_zero]; exact (heq a θ).mp h

private def toPropFormAux (eqF : Formula S → Formula S → Bool) (L : List (Formula S))
    (φ : Formula S) : PropForm :=
  recOnFormula (fun P args hargs ↦ .var (findAtomIdx eqF L (Formula.rel P args hargs)))
    (fun _ ih ↦ .neg ih) (fun _ _ ih₁ ih₂ ↦ .conj ih₁ ih₂)
    (fun s hs ψ _ ↦ .var (findAtomIdx eqF L (Formula.knows s hs ψ)))
    (fun x ψ _ ↦ .var (findAtomIdx eqF L (Formula.all x ψ))) φ

private theorem eval_toPropFormAux (eqF : Formula S → Formula S → Bool)
    (L : List (Formula S)) (ψ : Formula S) (v : ℕ → Bool) :
    (toPropFormAux eqF L ψ).eval v = ψ.evalProp (fun θ ↦ v (findAtomIdx eqF L θ)) := by
  induction ψ using Formula.induction_on with
  | rel _ _ _ => simp [toPropFormAux]
  | neg _ ih => simp only [toPropFormAux, recOnFormula_neg, PropForm.eval_neg, evalProp_neg, ← ih]
  | conj _ _ ih₁ ih₂ =>
    simp only [toPropFormAux, recOnFormula_conj, PropForm.eval_conj, evalProp_conj, ← ih₁, ← ih₂]
  | knows _ _ _ _ => simp [toPropFormAux]
  | all _ _ _ => simp [toPropFormAux]

private theorem instantiate_toPropFormAux (eqF : Formula S → Formula S → Bool)
    (heq : ∀ a b, eqF a b = true ↔ a = b) (L : List (Formula S)) (dflt : Formula S)
    {ψ : Formula S} (hsub : ∀ θ ∈ primeAtoms ψ, θ ∈ L) :
    (toPropFormAux eqF L ψ).instantiate (fun n ↦ L.getD n dflt) = ψ := by
  induction ψ using Formula.induction_on with
  | rel _ _ _ =>
    simp only [toPropFormAux, recOnFormula_rel, PropForm.instantiate_var]
    exact getD_findAtomIdx eqF heq L dflt _ (hsub _ (by simp [primeAtoms]))
  | neg _ ih =>
    simp only [toPropFormAux, recOnFormula_neg, PropForm.instantiate_neg]
    exact congrArg Formula.neg (ih fun θ hθ ↦ hsub θ (by simpa [primeAtoms] using hθ))
  | conj _ _ ih₁ ih₂ =>
    simp only [toPropFormAux, recOnFormula_conj, PropForm.instantiate_conj]
    exact congrArg₂ Formula.conj
      (ih₁ fun θ hθ ↦ hsub θ
        (by simp only [primeAtoms, recOnFormula_conj, List.mem_append]; exact Or.inl hθ))
      (ih₂ fun θ hθ ↦ hsub θ
        (by simp only [primeAtoms, recOnFormula_conj, List.mem_append]; exact Or.inr hθ))
  | knows _ _ _ _ =>
    simp only [toPropFormAux, recOnFormula_knows, PropForm.instantiate_var]
    exact getD_findAtomIdx eqF heq L dflt _ (hsub _ (by simp [primeAtoms]))
  | all _ _ _ =>
    simp only [toPropFormAux, recOnFormula_all, PropForm.instantiate_var]
    exact getD_findAtomIdx eqF heq L dflt _ (hsub _ (by simp [primeAtoms]))

/-- A term-modal formula $\varphi$ is a propositional tautology under prime-formula Boolean
assignments if and only if $\varphi$ is a substitution instance $A[\sigma]$ of a classical
propositional tautology skeleton $A$. -/
theorem isPropTautology_iff_exists_propForm {φ : Formula S} :
    φ.IsPropTautology ↔
      ∃ (A : PropForm) (σ : ℕ → Formula S), A.IsTautology ∧ A.instantiate σ = φ := by
  constructor
  · intro hφ; classical
    let eqF : Formula S → Formula S → Bool := fun a b ↦ decide (a = b)
    have heq : ∀ a b, eqF a b = true ↔ a = b := fun a b ↦ decide_eq_true_iff
    refine ⟨toPropFormAux eqF (primeAtoms φ) φ, fun n ↦ (primeAtoms φ).getD n φ,
      fun v ↦ ?_, instantiate_toPropFormAux eqF heq (primeAtoms φ) φ (fun _ h ↦ h)⟩
    rw [eval_toPropFormAux]; exact hφ _
  · rintro ⟨A, σ, hA, rfl⟩ e
    rw [PropForm.evalProp_instantiate]; exact hA (fun n ↦ (σ n).evalProp e)

end TautologySkeleton

end Formula

end Papers.arxiv_2501_00486

end

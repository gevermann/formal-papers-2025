module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Rubbens, Petra van den Bos, Marieke
   Huisman, "Verified Parameterized Choreographies Technical Report", arXiv:2502.15382,
   https://arxiv.org/abs/2502.15382. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Union

/-!
# Complete Formal Syntax of PVL Choreographies and Auxiliary Definitions

Formalizes Sections 1 and 2 (`app:syntax`, Figure 1 `app:fig:syntax`, and Figure 2 `fig:aux`) of
*Verified Parameterized Choreographies Technical Report* (`arXiv:2502.15382`) by Robert Rubbens,
Petra van den Bos, and Marieke Huisman.

## Main definitions

- Core OOP PVL syntax (`PvlType`, `PureExpr`, `HeapExpr`, `ResExpr`, `PureContract`,
  `HeapContract`, `ResContract`, `Stmt`, `ClassMember`, `Decl`, `Program`).
- Choreographic PVL syntax (`SingularRef`, `EndpointTarget`, `ChorHeapExpr`, `ChorResExpr`,
  `ChanHeapExpr`, `ChanResExpr`, `EpStmt`, `ChorStmt`, `ChorDecl`, `Choreography`).
- Auxiliary definitions (`EndpointSort`, `RuntimeEndpoint`, `SingularRef.sort`,
  `EndpointTarget.sort`, `HeapExpr.substThis`, `ResExpr.substThis`, `ContractEnv`,
  `ContractEnv.preMethod`, `ContractEnv.postMethod`, `ContractEnv.preClass`,
  `ContractEnv.postClass`, `invertIndexExpr`).

## Main results

- `EndpointTarget.sort_singular`, `EndpointTarget.sort_famIdx`, `EndpointTarget.sort_range`:
  exact equations matching Figure 2 (`fig:aux`, `main.tex:851-859`).
- `PureExpr.substVar_of_not_mem_freeVars`: capture-avoiding invariance of variable substitution.
- `HeapExpr.substThis_pure` and `HeapExpr.substThis_this`: specification of `this`-substitution.
- `invertIndexExpr_add_const` and `invertIndexExpr_sub_const`: pattern-matching inversion of
  affine index expressions (`main.tex:960`).
-/

public section

namespace Papers.arxiv_2502_15382

/-! ## Identifier Types -/

/-- Field identifier (`x, y, z` in Figure 1, `main.tex:780`). -/
abbrev FieldName := String

/-- Local variable identifier (`v, u, w` in Figure 1, `main.tex:780`). -/
abbrev VarName := String

/-- Method identifier (`m` in Figure 1, `main.tex:780`). -/
abbrev MethodName := String

/-- Pure or heap-dependent function identifier (`f, f_H` in Figure 1, `main.tex:781`). -/
abbrev FunName := String

/-- Class identifier (`C` in Figure 1, `main.tex:781`). -/
abbrev ClassName := String

/-- Resource predicate identifier (`P` in Figure 1, `main.tex:781`). -/
abbrev PredName := String

/-- Singular endpoint identifier (`e, a, b` in Figure 1, `main.tex:804`). -/
abbrev EndpointName := String

/-- Endpoint family identifier (`F, G` in Figure 1, `main.tex:804`). -/
abbrev FamilyName := String

/-- Communication statement label (`L` in Section 4, `main.tex:586`). -/
abbrev CommLabel := String

/-! ## Types, Runtime Endpoints, and Endpoint Sorts -/

/-- PVL types (`T ::= int | boolean | seq<T> | C | ...`, Figure 1, `main.tex:782`). -/
inductive PvlType where
  /-- Built-in integer type `int`. -/
  | int
  /-- Built-in boolean type `boolean`. -/
  | boolean
  /-- Immutable sequence type `seq<T>`. -/
  | seq (elem : PvlType)
  /-- User-defined class type `C`. -/
  | cls (name : ClassName)
  /-- Fractional permission amount type. -/
  | frac
  /-- Communication channel type carrying values of type `elem`. -/
  | channel (elem : PvlType)
  deriving DecidableEq

/-- Runtime identity of an endpoint instance: either a singular endpoint `e` or an indexed member
`F[i]` of an endpoint family `F` (`main.tex:832-834`). -/
inductive RuntimeEndpoint where
  /-- A singular runtime endpoint `e`. -/
  | singular (e : EndpointName)
  /-- The `idx`-th runtime member `F[idx]` of endpoint family `F`. -/
  | familyMember (F : FamilyName) (idx : ℤ)
  deriving DecidableEq

/-- Static sort approximating runtime endpoint identity (Figure 2 `fig:aux`, `main.tex:851-859`). -/
inductive EndpointSort where
  /-- Sort of a singular endpoint `e`. -/
  | singular (e : EndpointName)
  /-- Sort of an endpoint family `F` (for both indexed `F[i]` and ranges `F[i := E_l .. E_h]`). -/
  | family (F : FamilyName)
  deriving DecidableEq

/-- Static sort of a runtime endpoint. -/
def RuntimeEndpoint.sort : RuntimeEndpoint → EndpointSort
  | .singular e => .singular e
  | .familyMember F _ => .family F

/-- Sort of a singular runtime endpoint `e` is `.singular e`. -/
@[simp]
theorem RuntimeEndpoint.sort_singular (e : EndpointName) :
    (RuntimeEndpoint.singular e).sort = .singular e := by
  rw [RuntimeEndpoint.sort]

/-- Sort of an indexed family runtime endpoint `F[i]` is `.family F`. -/
@[simp]
theorem RuntimeEndpoint.sort_familyMember (F : FamilyName) (i : ℤ) :
    (RuntimeEndpoint.familyMember F i).sort = .family F := by
  rw [RuntimeEndpoint.sort]

/-! ## Pure Expressions, Singular Endpoint References, and Endpoint Targets -/

/-- Pure PVL expressions `E` depending only on local variables and immutable values
(Figure 1, `main.tex:791, 830`). -/
inductive PureExpr where
  /-- Local variable reference `v`. -/
  | var (v : VarName)
  /-- Integer literal. -/
  | intLit (n : ℤ)
  /-- Boolean literal (`true` / `false`). -/
  | boolLit (b : Bool)
  /-- Fractional permission literal (e.g. `1`, `ε`). -/
  | fracLit (q : ℚ)
  /-- Singular endpoint reference `e`. -/
  | endpoint (e : EndpointName)
  /-- Endpoint family reference `F`. -/
  | family (F : FamilyName)
  /-- Indexed endpoint family member `F[idx]`. -/
  | famIdx (F : FamilyName) (idx : PureExpr)
  /-- Integer addition `e₁ + e₂`. -/
  | add (e₁ e₂ : PureExpr)
  /-- Integer subtraction `e₁ - e₂` (used e.g. for inverted index `i - 1`, `main.tex:960`). -/
  | sub (e₁ e₂ : PureExpr)
  /-- Equality comparison `e₁ == e₂`. -/
  | eq (e₁ e₂ : PureExpr)
  /-- Non-strict integer order `e₁ <= e₂`. -/
  | le (e₁ e₂ : PureExpr)
  /-- Strict integer order `e₁ < e₂`. -/
  | lt (e₁ e₂ : PureExpr)
  /-- Boolean conjunction `e₁ && e₂`. -/
  | and (e₁ e₂ : PureExpr)
  /-- Boolean implication `e₁ ==> e₂`. -/
  | imp (e₁ e₂ : PureExpr)
  /-- Pure function call `recv.f(args)`. -/
  | call (recv : PureExpr) (fn : FunName) (args : List PureExpr)

mutual
/-- Structural Boolean equality for `PureExpr`. -/
def PureExpr.beq : PureExpr → PureExpr → Bool
  | .var v₁, .var v₂ => decide (v₁ = v₂)
  | .intLit n₁, .intLit n₂ => decide (n₁ = n₂)
  | .boolLit b₁, .boolLit b₂ => decide (b₁ = b₂)
  | .fracLit q₁, .fracLit q₂ => decide (q₁ = q₂)
  | .endpoint e₁, .endpoint e₂ => decide (e₁ = e₂)
  | .family F₁, .family F₂ => decide (F₁ = F₂)
  | .famIdx F₁ i₁, .famIdx F₂ i₂ => decide (F₁ = F₂) && i₁.beq i₂
  | .add a₁ b₁, .add a₂ b₂ => a₁.beq a₂ && b₁.beq b₂
  | .sub a₁ b₁, .sub a₂ b₂ => a₁.beq a₂ && b₁.beq b₂
  | .eq a₁ b₁, .eq a₂ b₂ => a₁.beq a₂ && b₁.beq b₂
  | .le a₁ b₁, .le a₂ b₂ => a₁.beq a₂ && b₁.beq b₂
  | .lt a₁ b₁, .lt a₂ b₂ => a₁.beq a₂ && b₁.beq b₂
  | .and a₁ b₁, .and a₂ b₂ => a₁.beq a₂ && b₁.beq b₂
  | .imp a₁ b₁, .imp a₂ b₂ => a₁.beq a₂ && b₁.beq b₂
  | .call r₁ f₁ as₁, .call r₂ f₂ as₂ =>
      r₁.beq r₂ && decide (f₁ = f₂) && pureExprListBeq as₁ as₂
  | _, _ => false

/-- Structural Boolean equality for lists of `PureExpr`. -/
def pureExprListBeq : List PureExpr → List PureExpr → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && pureExprListBeq as bs
  | _, _ => false
end

mutual
/-- `PureExpr.beq` reflects propositional equality. -/
theorem PureExpr.beq_iff_eq : ∀ e₁ e₂ : PureExpr, e₁.beq e₂ = true ↔ e₁ = e₂
  | .var v₁, e₂ => by cases e₂ <;> simp [PureExpr.beq]
  | .intLit n₁, e₂ => by cases e₂ <;> simp [PureExpr.beq]
  | .boolLit b₁, e₂ => by cases e₂ <;> simp [PureExpr.beq]
  | .fracLit q₁, e₂ => by cases e₂ <;> simp [PureExpr.beq]
  | .endpoint e₁, e₂ => by cases e₂ <;> simp [PureExpr.beq]
  | .family F₁, e₂ => by cases e₂ <;> simp [PureExpr.beq]
  | .famIdx F₁ i₁, e₂ => by
      cases e₂
      case famIdx F₂ i₂ =>
        simp only [PureExpr.beq, Bool.and_eq_true, decide_eq_true_eq, PureExpr.famIdx.injEq]
        rw [PureExpr.beq_iff_eq i₁ i₂]
      all_goals simp [PureExpr.beq]
  | .add a₁ b₁, e₂ => by
      cases e₂
      case add a₂ b₂ =>
        simp only [PureExpr.beq, Bool.and_eq_true, PureExpr.add.injEq]
        rw [PureExpr.beq_iff_eq a₁ a₂, PureExpr.beq_iff_eq b₁ b₂]
      all_goals simp [PureExpr.beq]
  | .sub a₁ b₁, e₂ => by
      cases e₂
      case sub a₂ b₂ =>
        simp only [PureExpr.beq, Bool.and_eq_true, PureExpr.sub.injEq]
        rw [PureExpr.beq_iff_eq a₁ a₂, PureExpr.beq_iff_eq b₁ b₂]
      all_goals simp [PureExpr.beq]
  | .eq a₁ b₁, e₂ => by
      cases e₂
      case eq a₂ b₂ =>
        simp only [PureExpr.beq, Bool.and_eq_true, PureExpr.eq.injEq]
        rw [PureExpr.beq_iff_eq a₁ a₂, PureExpr.beq_iff_eq b₁ b₂]
      all_goals simp [PureExpr.beq]
  | .le a₁ b₁, e₂ => by
      cases e₂
      case le a₂ b₂ =>
        simp only [PureExpr.beq, Bool.and_eq_true, PureExpr.le.injEq]
        rw [PureExpr.beq_iff_eq a₁ a₂, PureExpr.beq_iff_eq b₁ b₂]
      all_goals simp [PureExpr.beq]
  | .lt a₁ b₁, e₂ => by
      cases e₂
      case lt a₂ b₂ =>
        simp only [PureExpr.beq, Bool.and_eq_true, PureExpr.lt.injEq]
        rw [PureExpr.beq_iff_eq a₁ a₂, PureExpr.beq_iff_eq b₁ b₂]
      all_goals simp [PureExpr.beq]
  | .and a₁ b₁, e₂ => by
      cases e₂
      case and a₂ b₂ =>
        simp only [PureExpr.beq, Bool.and_eq_true, PureExpr.and.injEq]
        rw [PureExpr.beq_iff_eq a₁ a₂, PureExpr.beq_iff_eq b₁ b₂]
      all_goals simp [PureExpr.beq]
  | .imp a₁ b₁, e₂ => by
      cases e₂
      case imp a₂ b₂ =>
        simp only [PureExpr.beq, Bool.and_eq_true, PureExpr.imp.injEq]
        rw [PureExpr.beq_iff_eq a₁ a₂, PureExpr.beq_iff_eq b₁ b₂]
      all_goals simp [PureExpr.beq]
  | .call r₁ f₁ as₁, e₂ => by
      cases e₂
      case call r₂ f₂ as₂ =>
        simp only [PureExpr.beq, Bool.and_eq_true, decide_eq_true_eq, PureExpr.call.injEq]
        rw [PureExpr.beq_iff_eq r₁ r₂, pureExprListBeq_iff_eq as₁ as₂, and_assoc]
      all_goals simp [PureExpr.beq]

/-- `pureExprListBeq` reflects list equality. -/
theorem pureExprListBeq_iff_eq : ∀ l₁ l₂ : List PureExpr, pureExprListBeq l₁ l₂ = true ↔ l₁ = l₂
  | [], l₂ => by cases l₂ <;> simp [pureExprListBeq]
  | a :: as, l₂ => by
      cases l₂
      case nil => simp [pureExprListBeq]
      case cons b bs =>
        simp only [pureExprListBeq, Bool.and_eq_true, List.cons.injEq]
        rw [PureExpr.beq_iff_eq a b, pureExprListBeq_iff_eq as bs]
end

instance : DecidableEq PureExpr :=
  fun a b => decidable_of_iff (a.beq b = true) (PureExpr.beq_iff_eq a b)

/-- Singular endpoint reference `r, p ::= e | F[E]` (Figure 1, `main.tex:817`). -/
inductive SingularRef where
  /-- Singular endpoint `e`. -/
  | singular (e : EndpointName)
  /-- Indexed family member `F[idx]`. -/
  | famIdx (F : FamilyName) (idx : PureExpr)

/-- Embed a singular endpoint reference as a pure expression. -/
def SingularRef.toPureExpr : SingularRef → PureExpr
  | .singular e => .endpoint e
  | .famIdx F idx => .famIdx F idx

/-- Embedding of a singular endpoint `e` into `PureExpr`. -/
@[simp]
theorem SingularRef.toPureExpr_singular (e : EndpointName) :
    (SingularRef.singular e).toPureExpr = .endpoint e := by
  rw [SingularRef.toPureExpr]

/-- Embedding of an indexed family reference `F[idx]` into `PureExpr`. -/
@[simp]
theorem SingularRef.toPureExpr_famIdx (F : FamilyName) (idx : PureExpr) :
    (SingularRef.famIdx F idx).toPureExpr = .famIdx F idx := by
  rw [SingularRef.toPureExpr]

/-- Endpoint target `α, β ::= r | F[v := E_l .. E_h]` (Figure 1, `main.tex:817`). -/
inductive EndpointTarget where
  /-- A singular endpoint reference `r`. -/
  | single (r : SingularRef)
  /-- A subrange `F[idxVar := lo .. hi]` of an endpoint family `F`. -/
  | range (F : FamilyName) (idxVar : VarName) (lo hi : PureExpr)

/-- Auxiliary function `sort(r)` for singular endpoint references (Figure 2, `main.tex:854-855`). -/
def SingularRef.sort : SingularRef → EndpointSort
  | .singular e => .singular e
  | .famIdx F _ => .family F

/-- `sort(e) = e` for a singular endpoint reference. -/
@[simp]
theorem SingularRef.sort_singular (e : EndpointName) :
    (SingularRef.singular e).sort = .singular e := by
  rw [SingularRef.sort]

/-- `sort(F[idx]) = F` for an indexed family reference. -/
@[simp]
theorem SingularRef.sort_famIdx (F : FamilyName) (idx : PureExpr) :
    (SingularRef.famIdx F idx).sort = .family F := by
  rw [SingularRef.sort]

/-- Auxiliary function `sort(α)` approximating inequality between endpoint targets
(Figure 2 `fig:aux`, `main.tex:851-859`). -/
def EndpointTarget.sort : EndpointTarget → EndpointSort
  | .single r => r.sort
  | .range F _ _ _ => .family F

/-- `sort(r)` for a singular target coincides with `SingularRef.sort r`. -/
@[simp]
theorem EndpointTarget.sort_single (r : SingularRef) :
    (EndpointTarget.single r).sort = r.sort := by
  rw [EndpointTarget.sort]

/-- `sort(e) = e` (Figure 2 `fig:aux`, `main.tex:854`). -/
theorem EndpointTarget.sort_singular (e : EndpointName) :
    (EndpointTarget.single (.singular e)).sort = .singular e := by
  simp only [EndpointTarget.sort_single, SingularRef.sort_singular]

/-- `sort(F[i]) = F` (Figure 2 `fig:aux`, `main.tex:855`). -/
theorem EndpointTarget.sort_famIdx (F : FamilyName) (idx : PureExpr) :
    (EndpointTarget.single (.famIdx F idx)).sort = .family F := by
  simp only [EndpointTarget.sort_single, SingularRef.sort_famIdx]

/-- `sort(F[i := E_low .. E_high]) = F` (Figure 2 `fig:aux`, `main.tex:856`). -/
@[simp]
theorem EndpointTarget.sort_range (F : FamilyName) (v : VarName) (lo hi : PureExpr) :
    (EndpointTarget.range F v lo hi).sort = .family F := by
  rw [EndpointTarget.sort]

/-! ## Heap-Dependent Expressions, Resource Expressions, Contracts, and Statements -/

/-- Heap-dependent PVL expressions `H`, extending `E` with field dereference, heap-reading calls,
indexed endpoint families, `this`, range quantifiers, and confined-memory expressions `⦃H⦄_r`
(Figure 1, `main.tex:792, 830` and Section 3). -/
inductive HeapExpr where
  /-- Pure subexpression `E`. -/
  | pure (e : PureExpr)
  /-- Receiver keyword `this`. -/
  | this
  /-- Field access `obj.fld`. -/
  | field (obj : HeapExpr) (fld : FieldName)
  /-- Heap-reading function call `obj.fn(args)`. -/
  | heapCall (obj : HeapExpr) (fn : FunName) (args : List HeapExpr)
  /-- Indexed family access `F[idx]` with a heap-dependent index expression. -/
  | famIdx (F : FamilyName) (idx : HeapExpr)
  /-- Integer addition `h₁ + h₂`. -/
  | add (h₁ h₂ : HeapExpr)
  /-- Integer subtraction `h₁ - h₂`. -/
  | sub (h₁ h₂ : HeapExpr)
  /-- Equality comparison `h₁ == h₂`. -/
  | eq (h₁ h₂ : HeapExpr)
  /-- Non-strict integer order `h₁ <= h₂`. -/
  | le (h₁ h₂ : HeapExpr)
  /-- Strict integer order `h₁ < h₂`. -/
  | lt (h₁ h₂ : HeapExpr)
  /-- Boolean conjunction `h₁ && h₂`. -/
  | and (h₁ h₂ : HeapExpr)
  /-- Boolean implication `h₁ ==> h₂`. -/
  | imp (h₁ h₂ : HeapExpr)
  /-- Bounded universal quantifier `(\forall int v = lo .. hi; body)` (Section 3). -/
  | forallRange (idxVar : VarName) (lo hi : PureExpr) (body : HeapExpr)
  /-- Confined-memory expression `⦃expr⦄_owner` evaluated in `owner`'s memory stratum
  (Section 3, `main.tex:416, 897`). -/
  | confined (owner : SingularRef) (expr : HeapExpr)

/-- Boolean constant `true` as a heap expression. -/
def HeapExpr.trueExpr : HeapExpr := .pure (.boolLit true)

/-- Embed a singular endpoint reference as a heap expression. -/
def HeapExpr.ofSingularRef (r : SingularRef) : HeapExpr := .pure r.toPureExpr

/-- Half-open range guard `lo <= idx && idx < hi` as a heap expression. -/
def HeapExpr.rangeGuard (lo hi idx : PureExpr) : HeapExpr :=
  .pure (.and (.le lo idx) (.lt idx hi))

/-- `HeapExpr.trueExpr` equals `.pure (.boolLit true)`. -/
theorem HeapExpr.trueExpr_eq : HeapExpr.trueExpr = .pure (.boolLit true) := by
  rw [HeapExpr.trueExpr]

/-- `HeapExpr.ofSingularRef r` equals `.pure r.toPureExpr`. -/
theorem HeapExpr.ofSingularRef_eq (r : SingularRef) :
    HeapExpr.ofSingularRef r = .pure r.toPureExpr := by
  rw [HeapExpr.ofSingularRef]

/-- `HeapExpr.rangeGuard lo hi idx` equals `.pure (.and (.le lo idx) (.lt idx hi))`. -/
theorem HeapExpr.rangeGuard_eq (lo hi idx : PureExpr) :
    HeapExpr.rangeGuard lo hi idx = .pure (.and (.le lo idx) (.lt idx hi)) := by
  rw [HeapExpr.rangeGuard]

/-- Resource expressions `R`, extending `H` with permissions `Perm`, separating conjunction `**`,
predicates `P`, implications `H ==> R`, quantified permissions `QP`, and confined resources `⦃R⦄_r`
(Figure 1, `main.tex:793-794, 830`). -/
inductive ResExpr where
  /-- Pure or heap boolean assertion `H`. -/
  | heap (h : HeapExpr)
  /-- Fractional field permission `Perm(obj.fld, amount)`. -/
  | perm (obj : HeapExpr) (fld : FieldName) (amount : HeapExpr)
  /-- Separating conjunction `r₁ ** r₂`. -/
  | star (r₁ r₂ : ResExpr)
  /-- Resource predicate invocation `P(args)`. -/
  | pred (name : PredName) (args : List HeapExpr)
  /-- Guarded resource `cond ==> body`. -/
  | imp (cond : HeapExpr) (body : ResExpr)
  /-- Quantified permission / universal resource `(\forall* int v = lo .. hi; body)`. -/
  | qp (idxVar : VarName) (lo hi : PureExpr) (body : ResExpr)
  /-- Confined-memory resource `⦃res⦄_owner` in `owner`'s permission stratum. -/
  | confined (owner : SingularRef) (res : ResExpr)

/-- Trivial resource `true`. -/
def ResExpr.trueRes : ResExpr := .heap HeapExpr.trueExpr

/-- `ResExpr.trueRes` equals `.heap HeapExpr.trueExpr`. -/
theorem ResExpr.trueRes_eq : ResExpr.trueRes = .heap HeapExpr.trueExpr := by
  rw [ResExpr.trueRes]

/-- Pure contract `K ::= requires E; ensures E;` (Figure 1, `main.tex:783`). -/
@[ext]
structure PureContract where
  /-- Pure precondition. -/
  req : PureExpr
  /-- Pure postcondition. -/
  ens : PureExpr

/-- Heap-reading contract `K_H ::= requires R; ensures H;` (Figure 1, `main.tex:784, 830`). -/
@[ext]
structure HeapContract where
  /-- Resource precondition granting read permissions. -/
  req : ResExpr
  /-- Heap-dependent postcondition. -/
  ens : HeapExpr

/-- Resource contract `K_R ::= requires R; ensures R;` (Figure 1, `main.tex:784, 830`). -/
@[ext]
structure ResContract where
  /-- Resource precondition. -/
  req : ResExpr
  /-- Resource postcondition. -/
  ens : ResExpr

/-- Desugar `context ctx; requires req; ensures ens;` into a `ResContract`
(used in `CpCommRange`, `main.tex:558-560`). -/
@[expose, simps]
def ResContract.withContext (ctx req ens : ResExpr) : ResContract :=
  ⟨.star ctx req, .star ctx ens⟩

/-- Core OOP PVL statements `S_m` (Figure 1, `main.tex:795-798`), including sequential blocks,
local declarations, confined method calls, and channel operations emitted by choreographic and
endpoint projections (Figures 3 and 4). -/
inductive Stmt where
  /-- Empty block `{}`. -/
  | skip
  /-- Sequential composition `s₁; s₂`. -/
  | seq (s₁ s₂ : Stmt)
  /-- Assertion `assert cond;`. -/
  | assertStmt (cond : HeapExpr)
  /-- Field or variable assignment `lhs = rhs;`. -/
  | assign (lhs rhs : HeapExpr)
  /-- Local variable initialization `ty var = rhs;` (used in `CpComm`/`CpCommRange`). -/
  | varDecl (ty : PvlType) (var : VarName) (rhs : HeapExpr)
  /-- Method invocation `obj.method(args)`. -/
  | methodCall (obj : HeapExpr) (method : MethodName) (args : List HeapExpr)
  /-- Confined stratified-permissions method call `⦃obj⦄_owner.⦃method(args)⦄_owner`
  (`CpMethodCall`, `main.tex:464, 905`). -/
  | confinedMethodCall (owner : SingularRef) (obj : HeapExpr)
      (method : MethodName) (args : List HeapExpr)
  /-- Permission/assertion inhale `inhale res;`. -/
  | inhale (res : ResExpr)
  /-- Permission/assertion exhale `exhale res;`. -/
  | exhale (res : ResExpr)
  /-- Conditional statement `if (cond) thenBranch elseBranch`. -/
  | ifStmt (cond : HeapExpr) (thenBranch elseBranch : Stmt)
  /-- Loop statement `loop_invariant inv; while (cond) body`. -/
  | whileStmt (inv : ResExpr) (cond : HeapExpr) (body : Stmt)
  /-- Parallel block `contract par (int idxVar = lo .. hi) body` (`main.tex:798`). -/
  | parBlock (contract : ResContract) (idxVar : VarName) (lo hi : HeapExpr) (body : Stmt)
  /-- Channel send `⟦label⟧_sender([chanIdx]).writeValue(msg) with { sender; receiver; }`
  (Figure 4, `main.tex:587-588, 710-711, 734-735`). -/
  | writeChannel (label : CommLabel) (chanIdx : Option PureExpr)
      (msg : HeapExpr) (sender receiver : SingularRef)
  /-- Channel receive `dst = ⟦label⟧_receiver([chanIdx]).readValue() with { sender; receiver; }`
  (Figure 4, `main.tex:599-600, 721-722, 747-748`). -/
  | readChannel (dst : HeapExpr) (label : CommLabel) (chanIdx : Option PureExpr)
      (sender receiver : SingularRef)

/-! ## Choreographic Expressions, Channel Invariants, Statements, and Programs -/

/-- Choreographic heap expressions `H_chor ::= (\endpoint α; H) | H_chor && H_chor`
(Figure 1, `main.tex:814`). -/
inductive ChorHeapExpr where
  /-- Endpoint-scoped expression `(\endpoint target; expr)`. -/
  | endpoint (target : EndpointTarget) (expr : HeapExpr)
  /-- Conjunction `h₁ && h₂`. -/
  | and (h₁ h₂ : ChorHeapExpr)

/-- Choreographic resource expressions `R_chor ::= (\endpoint α; R) | R_chor && R_chor | (\chor R)`
(Figure 1, `main.tex:815` and `main.tex:844`, allowing mixed permissions inside `\chor`). -/
inductive ChorResExpr where
  /-- Endpoint-scoped resource `(\endpoint target; res)`. -/
  | endpoint (target : EndpointTarget) (res : ResExpr)
  /-- Conjunction `r₁ && r₂`. -/
  | and (r₁ r₂ : ChorResExpr)
  /-- Choreography-only expression `(\chor res)`, omitted from endpoint projection
  (`EpChor`, `main.tex:681-686, 844`). -/
  | chor (res : ResExpr)

/-- Channel-invariant value expressions, extending `H` with placeholders `\msg`, `\sender`,
`\receiver` (`main.tex:816, 840, 907`). -/
inductive ChanHeapExpr where
  /-- Underlying heap expression `H`. -/
  | base (h : HeapExpr)
  /-- Symbolic message value placeholder `\msg`. -/
  | msg
  /-- Symbolic sender endpoint placeholder `\sender`. -/
  | sender
  /-- Symbolic receiver endpoint placeholder `\receiver`. -/
  | receiver
  /-- Field dereference `obj.fld`. -/
  | field (obj : ChanHeapExpr) (fld : FieldName)
  /-- Addition `c₁ + c₂`. -/
  | add (c₁ c₂ : ChanHeapExpr)
  /-- Subtraction `c₁ - c₂`. -/
  | sub (c₁ c₂ : ChanHeapExpr)
  /-- Equality `c₁ == c₂`. -/
  | eq (c₁ c₂ : ChanHeapExpr)
  /-- Non-strict inequality `c₁ <= c₂`. -/
  | le (c₁ c₂ : ChanHeapExpr)
  /-- Strict inequality `c₁ < c₂`. -/
  | lt (c₁ c₂ : ChanHeapExpr)
  /-- Boolean conjunction `c₁ && c₂`. -/
  | and (c₁ c₂ : ChanHeapExpr)
  /-- Boolean implication `c₁ ==> c₂`. -/
  | imp (c₁ c₂ : ChanHeapExpr)

/-- Channel invariant resource expressions `R_chan` (`main.tex:816, 840`). -/
inductive ChanResExpr where
  /-- Boolean/heap condition in channel invariant. -/
  | heap (h : ChanHeapExpr)
  /-- Fractional permission in channel invariant `Perm(obj.fld, amount)`. -/
  | perm (obj : ChanHeapExpr) (fld : FieldName) (amount : ChanHeapExpr)
  /-- Separating conjunction `r₁ ** r₂`. -/
  | star (r₁ r₂ : ChanResExpr)
  /-- Resource predicate `P(args)`. -/
  | pred (name : PredName) (args : List ChanHeapExpr)
  /-- Guarded channel resource `cond ==> body`. -/
  | imp (cond : ChanHeapExpr) (body : ChanResExpr)

/-- Instantiate `\msg`, `\sender`, and `\receiver` in a `ChanHeapExpr` (`main.tex:907`). -/
def ChanHeapExpr.instantiate (msgVal : HeapExpr) (s r : SingularRef) :
    ChanHeapExpr → HeapExpr
  | .base h => h
  | .msg => msgVal
  | .sender => HeapExpr.ofSingularRef s
  | .receiver => HeapExpr.ofSingularRef r
  | .field obj fld => .field (obj.instantiate msgVal s r) fld
  | .add c₁ c₂ => .add (c₁.instantiate msgVal s r) (c₂.instantiate msgVal s r)
  | .sub c₁ c₂ => .sub (c₁.instantiate msgVal s r) (c₂.instantiate msgVal s r)
  | .eq c₁ c₂ => .eq (c₁.instantiate msgVal s r) (c₂.instantiate msgVal s r)
  | .le c₁ c₂ => .le (c₁.instantiate msgVal s r) (c₂.instantiate msgVal s r)
  | .lt c₁ c₂ => .lt (c₁.instantiate msgVal s r) (c₂.instantiate msgVal s r)
  | .and c₁ c₂ => .and (c₁.instantiate msgVal s r) (c₂.instantiate msgVal s r)
  | .imp c₁ c₂ => .imp (c₁.instantiate msgVal s r) (c₂.instantiate msgVal s r)

/-- Instantiating `.msg` yields `msgVal`. -/
@[simp]
theorem ChanHeapExpr.instantiate_msg (msgVal : HeapExpr) (s r : SingularRef) :
    ChanHeapExpr.msg.instantiate msgVal s r = msgVal := by
  rw [ChanHeapExpr.instantiate]

/-- Instantiating `.sender` yields `HeapExpr.ofSingularRef s`. -/
@[simp]
theorem ChanHeapExpr.instantiate_sender (msgVal : HeapExpr) (s r : SingularRef) :
    ChanHeapExpr.sender.instantiate msgVal s r = HeapExpr.ofSingularRef s := by
  rw [ChanHeapExpr.instantiate]

/-- Instantiating `.receiver` yields `HeapExpr.ofSingularRef r`. -/
@[simp]
theorem ChanHeapExpr.instantiate_receiver (msgVal : HeapExpr) (s r : SingularRef) :
    ChanHeapExpr.receiver.instantiate msgVal s r = HeapExpr.ofSingularRef r := by
  rw [ChanHeapExpr.instantiate]

/-- Instantiating `.base h` leaves `h` unchanged. -/
@[simp]
theorem ChanHeapExpr.instantiate_base (msgVal : HeapExpr) (s r : SingularRef) (h : HeapExpr) :
    (ChanHeapExpr.base h).instantiate msgVal s r = h := by
  rw [ChanHeapExpr.instantiate]

/-- Instantiate `\msg`, `\sender`, and `\receiver` in a channel invariant `R_I(v, s, r)`
(`main.tex:484-485, 907`). -/
def ChanResExpr.instantiate (msgVal : HeapExpr) (s r : SingularRef) :
    ChanResExpr → ResExpr
  | .heap h => .heap (h.instantiate msgVal s r)
  | .perm obj fld amt =>
      .perm (obj.instantiate msgVal s r) fld (amt.instantiate msgVal s r)
  | .star r₁ r₂ => .star (r₁.instantiate msgVal s r) (r₂.instantiate msgVal s r)
  | .pred name args => .pred name (args.map (ChanHeapExpr.instantiate msgVal s r))
  | .imp cond body => .imp (cond.instantiate msgVal s r) (body.instantiate msgVal s r)

/-- Endpoint-local statement `S_ep ::= H.m(H*) | H := H;` (Figure 1, `main.tex:813`). -/
inductive EpStmt where
  /-- Endpoint method invocation `obj.method(args)`. -/
  | methodCall (obj : HeapExpr) (method : MethodName) (args : List HeapExpr)
  /-- Endpoint assignment `lhs := rhs;`. -/
  | assign (lhs rhs : HeapExpr)

/-- Choreographic statements `S_chor` (Figure 1, `main.tex:809-812`), including sequential
composition and labeled communications (`L: channel_invariant R_chan; communicate ...`). -/
inductive ChorStmt where
  /-- Empty choreographic statement. -/
  | skip
  /-- Sequential composition `s₁; s₂`. -/
  | seq (s₁ s₂ : ChorStmt)
  /-- Choreographic conditional `if (cond) thenBranch elseBranch`. -/
  | ifStmt (cond : ChorHeapExpr) (thenBranch elseBranch : ChorStmt)
  /-- Choreographic assertion `assert res;`. -/
  | assertStmt (res : ChorResExpr)
  /-- Choreographic loop `loop_invariant inv; while (cond) body`. -/
  | whileStmt (inv : ChorResExpr) (cond : ChorHeapExpr) (body : ChorStmt)
  /-- Endpoint action `endpoint target: stmt`. -/
  | endpointStmt (target : EndpointTarget) (stmt : EpStmt)
  /-- Labeled communication `L: channel_invariant inv; communicate sender: msg -> receiver: dst;`.
  `msgType` records the message type `T` used in `CpComm` / `CpCommRange`. -/
  | communicate (label : CommLabel) (msgType : PvlType) (inv : ChanResExpr)
      (sender : EndpointTarget) (msg : HeapExpr)
      (receiver : EndpointTarget) (dst : HeapExpr)

/-- Choreography member declarations `D_chor` (Figure 1, `main.tex:806-808`). -/
inductive ChorDecl where
  /-- Singular endpoint declaration `endpoint name = cls(args);`. -/
  | endpoint (name : EndpointName) (cls : ClassName) (args : List HeapExpr)
  /-- Endpoint family declaration `endpoint name[idxVar := 0 .. size] = cls(args);`. -/
  | endpointFamily (name : FamilyName) (idxVar : VarName) (size : HeapExpr)
      (cls : ClassName) (args : List PureExpr)
  /-- Main `K_R run { body }` declaration. -/
  | run (contract : ResContract) (body : ChorStmt)

/-- Choreography declaration `K_R choreography(params) { decls }` (Figure 1, `main.tex:805`). -/
@[ext]
structure Choreography where
  /-- Choreography resource contract `K_R`. -/
  contract : ResContract
  /-- Formal parameters `(T, v)`. -/
  params : List (PvlType × VarName)
  /-- Endpoint, endpoint-family, and `run` declarations. -/
  decls : List ChorDecl

/-- Class member declarations `D_cls ::= T x; | K_R T m(T v, ...) S_m`
(Figure 1, `main.tex:790`). -/
inductive ClassMember where
  /-- Field declaration `T x;`. -/
  | fieldDecl (ty : PvlType) (name : FieldName)
  /-- Method declaration `K_R T m(params) body`. -/
  | methodDecl (contract : ResContract) (retTy : PvlType) (name : MethodName)
      (params : List (PvlType × VarName)) (body : Stmt)
  /-- Class constructor declaration with resource contract `K_R` (`main.tex:869`). -/
  | constructorDecl (contract : ResContract)
      (params : List (PvlType × VarName)) (body : Stmt)

/-- Top-level PVL declarations `decl` (Figure 1, `main.tex:786-789`). -/
inductive Decl where
  /-- Class declaration `class name { members }`. -/
  | classDecl (name : ClassName) (members : List ClassMember)
  /-- Resource predicate declaration `resource name(params) = body;`. -/
  | resourceDecl (name : PredName) (params : List (PvlType × VarName)) (body : PureExpr)
  /-- Pure function declaration `K pure retTy name(params) = body;`. -/
  | pureFunDecl (contract : PureContract) (retTy : PvlType) (name : FunName)
      (params : List (PvlType × VarName)) (body : PureExpr)
  /-- Heap-reading pure function declaration `K_H pure retTy name(params) = body;`. -/
  | heapFunDecl (contract : HeapContract) (retTy : PvlType) (name : FunName)
      (params : List (PvlType × VarName)) (body : HeapExpr)
  /-- Choreography declaration. -/
  | chorDecl (chor : Choreography)

/-- A complete PVL program `prog ::= decl*` (Figure 1, `main.tex:785`). -/
@[ext]
structure Program where
  /-- Top-level declarations in the program. -/
  decls : List Decl

/-! ## Free Variables and Substitution -/

/-- Free variable set of a pure expression. -/
def PureExpr.freeVars : PureExpr → Finset VarName
  | .var v => {v}
  | .intLit _ | .boolLit _ | .fracLit _ | .endpoint _ | .family _ => ∅
  | .famIdx _ idx => idx.freeVars
  | .add e₁ e₂ | .sub e₁ e₂ | .eq e₁ e₂ | .le e₁ e₂ | .lt e₁ e₂
  | .and e₁ e₂ | .imp e₁ e₂ => e₁.freeVars ∪ e₂.freeVars
  | .call recv _ args => recv.freeVars ∪ (args.foldr (fun a acc => a.freeVars ∪ acc) ∅)

/-- Free variables of an integer literal are empty. -/
@[simp]
theorem PureExpr.freeVars_intLit (n : ℤ) : (PureExpr.intLit n).freeVars = ∅ := by
  rw [PureExpr.freeVars]

/-- Free variables of a boolean literal are empty. -/
@[simp]
theorem PureExpr.freeVars_boolLit (b : Bool) : (PureExpr.boolLit b).freeVars = ∅ := by
  rw [PureExpr.freeVars]

/-- Free variables of a fraction literal are empty. -/
@[simp]
theorem PureExpr.freeVars_fracLit (q : ℚ) : (PureExpr.fracLit q).freeVars = ∅ := by
  rw [PureExpr.freeVars]

/-- Free variables of an endpoint literal are empty. -/
@[simp]
theorem PureExpr.freeVars_endpoint (e : EndpointName) : (PureExpr.endpoint e).freeVars = ∅ := by
  rw [PureExpr.freeVars]

/-- Free variables of a family literal are empty. -/
@[simp]
theorem PureExpr.freeVars_family (F : FamilyName) : (PureExpr.family F).freeVars = ∅ := by
  rw [PureExpr.freeVars]

/-- Free variables of a variable `v` form the singleton `{v}`. -/
@[simp]
theorem PureExpr.freeVars_var (v : VarName) : (PureExpr.var v).freeVars = {v} := by
  rw [PureExpr.freeVars]

/-- Free variables of `F[idx]` equal those of `idx`. -/
@[simp]
theorem PureExpr.freeVars_famIdx (F : FamilyName) (idx : PureExpr) :
    (PureExpr.famIdx F idx).freeVars = idx.freeVars := by
  rw [PureExpr.freeVars]

/-- Free variables of `e₁ + e₂` are the union of their free variables. -/
@[simp]
theorem PureExpr.freeVars_add (e₁ e₂ : PureExpr) :
    (PureExpr.add e₁ e₂).freeVars = e₁.freeVars ∪ e₂.freeVars := by
  rw [PureExpr.freeVars]

/-- Free variables of `e₁ - e₂` are the union of their free variables. -/
@[simp]
theorem PureExpr.freeVars_sub (e₁ e₂ : PureExpr) :
    (PureExpr.sub e₁ e₂).freeVars = e₁.freeVars ∪ e₂.freeVars := by
  rw [PureExpr.freeVars]

/-- Free variables of `e₁ == e₂` are the union of their free variables. -/
@[simp]
theorem PureExpr.freeVars_eq (e₁ e₂ : PureExpr) :
    (PureExpr.eq e₁ e₂).freeVars = e₁.freeVars ∪ e₂.freeVars := by
  rw [PureExpr.freeVars]

/-- Free variables of `e₁ <= e₂` are the union of their free variables. -/
@[simp]
theorem PureExpr.freeVars_le (e₁ e₂ : PureExpr) :
    (PureExpr.le e₁ e₂).freeVars = e₁.freeVars ∪ e₂.freeVars := by
  rw [PureExpr.freeVars]

/-- Free variables of `e₁ < e₂` are the union of their free variables. -/
@[simp]
theorem PureExpr.freeVars_lt (e₁ e₂ : PureExpr) :
    (PureExpr.lt e₁ e₂).freeVars = e₁.freeVars ∪ e₂.freeVars := by
  rw [PureExpr.freeVars]

/-- Free variables of `e₁ && e₂` are the union of their free variables. -/
@[simp]
theorem PureExpr.freeVars_and (e₁ e₂ : PureExpr) :
    (PureExpr.and e₁ e₂).freeVars = e₁.freeVars ∪ e₂.freeVars := by
  rw [PureExpr.freeVars]

/-- Free variables of `e₁ ==> e₂` are the union of their free variables. -/
@[simp]
theorem PureExpr.freeVars_imp (e₁ e₂ : PureExpr) :
    (PureExpr.imp e₁ e₂).freeVars = e₁.freeVars ∪ e₂.freeVars := by
  rw [PureExpr.freeVars]

/-- Substitute `repl` for variable `v` in a pure expression. -/
def PureExpr.substVar (e : PureExpr) (v : VarName) (repl : PureExpr) : PureExpr :=
  match e with
  | .var w => if w = v then repl else .var w
  | .intLit n => .intLit n
  | .boolLit b => .boolLit b
  | .fracLit q => .fracLit q
  | .endpoint ep => .endpoint ep
  | .family F => .family F
  | .famIdx F idx => .famIdx F (idx.substVar v repl)
  | .add e₁ e₂ => .add (e₁.substVar v repl) (e₂.substVar v repl)
  | .sub e₁ e₂ => .sub (e₁.substVar v repl) (e₂.substVar v repl)
  | .eq e₁ e₂ => .eq (e₁.substVar v repl) (e₂.substVar v repl)
  | .le e₁ e₂ => .le (e₁.substVar v repl) (e₂.substVar v repl)
  | .lt e₁ e₂ => .lt (e₁.substVar v repl) (e₂.substVar v repl)
  | .and e₁ e₂ => .and (e₁.substVar v repl) (e₂.substVar v repl)
  | .imp e₁ e₂ => .imp (e₁.substVar v repl) (e₂.substVar v repl)
  | .call recv fn args => .call (recv.substVar v repl) fn (args.map (fun a => a.substVar v repl))

/-- Substituting `repl` for `v` in `.var v` returns `repl`. -/
@[simp]
theorem PureExpr.substVar_var_self (v : VarName) (repl : PureExpr) :
    (PureExpr.var v).substVar v repl = repl := by
  simp [PureExpr.substVar]

/-- Substituting `repl` for `v` in a distinct variable `w` leaves `.var w` unchanged. -/
theorem PureExpr.substVar_var_ne {v w : VarName} (hne : w ≠ v) (repl : PureExpr) :
    (PureExpr.var w).substVar v repl = .var w := by
  simp [PureExpr.substVar, hne]

/-- Substituting for `v` in an integer literal leaves it unchanged. -/
@[simp]
theorem PureExpr.substVar_intLit (v : VarName) (repl : PureExpr) (n : ℤ) :
    (PureExpr.intLit n).substVar v repl = .intLit n := by
  rw [PureExpr.substVar]

/-- Substituting for `v` in a boolean literal leaves it unchanged. -/
@[simp]
theorem PureExpr.substVar_boolLit (v : VarName) (repl : PureExpr) (b : Bool) :
    (PureExpr.boolLit b).substVar v repl = .boolLit b := by
  rw [PureExpr.substVar]

/-- Substituting for `v` in a fraction literal leaves it unchanged. -/
@[simp]
theorem PureExpr.substVar_fracLit (v : VarName) (repl : PureExpr) (q : ℚ) :
    (PureExpr.fracLit q).substVar v repl = .fracLit q := by
  rw [PureExpr.substVar]

/-- Substituting for `v` in an endpoint literal leaves it unchanged. -/
@[simp]
theorem PureExpr.substVar_endpoint (v : VarName) (repl : PureExpr) (e : EndpointName) :
    (PureExpr.endpoint e).substVar v repl = .endpoint e := by
  rw [PureExpr.substVar]

/-- Substituting for `v` in a family literal leaves it unchanged. -/
@[simp]
theorem PureExpr.substVar_family (v : VarName) (repl : PureExpr) (F : FamilyName) :
    (PureExpr.family F).substVar v repl = .family F := by
  rw [PureExpr.substVar]

/-- Substituting for `v` distributes over `PureExpr.add`. -/
@[simp]
theorem PureExpr.substVar_add (v : VarName) (repl e₁ e₂ : PureExpr) :
    (PureExpr.add e₁ e₂).substVar v repl = .add (e₁.substVar v repl) (e₂.substVar v repl) := by
  rw [PureExpr.substVar]

/-- Substituting for `v` distributes over `PureExpr.sub`. -/
@[simp]
theorem PureExpr.substVar_sub (v : VarName) (repl e₁ e₂ : PureExpr) :
    (PureExpr.sub e₁ e₂).substVar v repl = .sub (e₁.substVar v repl) (e₂.substVar v repl) := by
  rw [PureExpr.substVar]

/-- Substituting for `v` distributes over `PureExpr.eq`. -/
@[simp]
theorem PureExpr.substVar_eq (v : VarName) (repl e₁ e₂ : PureExpr) :
    (PureExpr.eq e₁ e₂).substVar v repl = .eq (e₁.substVar v repl) (e₂.substVar v repl) := by
  rw [PureExpr.substVar]

/-- Substituting for `v` distributes over `PureExpr.le`. -/
@[simp]
theorem PureExpr.substVar_le (v : VarName) (repl e₁ e₂ : PureExpr) :
    (PureExpr.le e₁ e₂).substVar v repl = .le (e₁.substVar v repl) (e₂.substVar v repl) := by
  rw [PureExpr.substVar]

/-- Substituting for `v` distributes over `PureExpr.lt`. -/
@[simp]
theorem PureExpr.substVar_lt (v : VarName) (repl e₁ e₂ : PureExpr) :
    (PureExpr.lt e₁ e₂).substVar v repl = .lt (e₁.substVar v repl) (e₂.substVar v repl) := by
  rw [PureExpr.substVar]

/-- Substituting for `v` distributes over `PureExpr.and`. -/
@[simp]
theorem PureExpr.substVar_and (v : VarName) (repl e₁ e₂ : PureExpr) :
    (PureExpr.and e₁ e₂).substVar v repl = .and (e₁.substVar v repl) (e₂.substVar v repl) := by
  rw [PureExpr.substVar]

/-- Substituting for `v` distributes over `PureExpr.imp`. -/
@[simp]
theorem PureExpr.substVar_imp (v : VarName) (repl e₁ e₂ : PureExpr) :
    (PureExpr.imp e₁ e₂).substVar v repl = .imp (e₁.substVar v repl) (e₂.substVar v repl) := by
  rw [PureExpr.substVar]

/-- Substituting for `v` distributes over `PureExpr.call`. -/
@[simp]
theorem PureExpr.substVar_call (v : VarName) (repl recv : PureExpr) (fn : FunName)
    (args : List PureExpr) :
    (PureExpr.call recv fn args).substVar v repl =
      .call (recv.substVar v repl) fn (args.map (fun a => a.substVar v repl)) := by
  rw [PureExpr.substVar]

/-- Substituting for `v` distributes over `PureExpr.famIdx`. -/
@[simp]
theorem PureExpr.substVar_famIdx (v : VarName) (repl : PureExpr) (F : FamilyName)
    (idx : PureExpr) :
    (PureExpr.famIdx F idx).substVar v repl = .famIdx F (idx.substVar v repl) := by
  rw [PureExpr.substVar]

private theorem foldr_union_mem {α : Type*} [DecidableEq α] {f : PureExpr → Finset α}
    {args : List PureExpr} {x : α} :
    x ∈ args.foldr (fun a acc => f a ∪ acc) ∅ ↔ ∃ a ∈ args, x ∈ f a := by
  induction args with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

private theorem list_map_eq_self {α : Type*} {f : α → α} :
    ∀ {l : List α}, (∀ a ∈ l, f a = a) → l.map f = l
  | [], _ => rfl
  | hd :: tl, h => by
      simp only [List.map_cons, h hd List.mem_cons_self,
        list_map_eq_self (fun a ha => h a (List.mem_cons_of_mem hd ha))]

/-- Variable substitution leaves pure expressions without free occurrences of `v` unchanged. -/
theorem PureExpr.substVar_of_not_mem_freeVars (v : VarName) (repl : PureExpr) :
    ∀ e : PureExpr, v ∉ e.freeVars → e.substVar v repl = e
  | .var w, hv => by
      have hne : w ≠ v := by
        intro h
        apply hv
        simp [h]
      exact substVar_var_ne hne repl
  | .intLit _, _ => by rw [PureExpr.substVar]
  | .boolLit _, _ => by rw [PureExpr.substVar]
  | .fracLit _, _ => by rw [PureExpr.substVar]
  | .endpoint _, _ => by rw [PureExpr.substVar]
  | .family _, _ => by rw [PureExpr.substVar]
  | .famIdx F idx, hv => by
      simp only [PureExpr.freeVars] at hv
      rw [PureExpr.substVar, substVar_of_not_mem_freeVars v repl idx hv]
  | .add e₁ e₂, hv => by
      simp only [PureExpr.freeVars, Finset.mem_union, not_or] at hv
      rw [PureExpr.substVar,
        substVar_of_not_mem_freeVars v repl e₁ hv.1,
        substVar_of_not_mem_freeVars v repl e₂ hv.2]
  | .sub e₁ e₂, hv => by
      simp only [PureExpr.freeVars, Finset.mem_union, not_or] at hv
      rw [PureExpr.substVar,
        substVar_of_not_mem_freeVars v repl e₁ hv.1,
        substVar_of_not_mem_freeVars v repl e₂ hv.2]
  | .eq e₁ e₂, hv => by
      simp only [PureExpr.freeVars, Finset.mem_union, not_or] at hv
      rw [PureExpr.substVar,
        substVar_of_not_mem_freeVars v repl e₁ hv.1,
        substVar_of_not_mem_freeVars v repl e₂ hv.2]
  | .le e₁ e₂, hv => by
      simp only [PureExpr.freeVars, Finset.mem_union, not_or] at hv
      rw [PureExpr.substVar,
        substVar_of_not_mem_freeVars v repl e₁ hv.1,
        substVar_of_not_mem_freeVars v repl e₂ hv.2]
  | .lt e₁ e₂, hv => by
      simp only [PureExpr.freeVars, Finset.mem_union, not_or] at hv
      rw [PureExpr.substVar,
        substVar_of_not_mem_freeVars v repl e₁ hv.1,
        substVar_of_not_mem_freeVars v repl e₂ hv.2]
  | .and e₁ e₂, hv => by
      simp only [PureExpr.freeVars, Finset.mem_union, not_or] at hv
      rw [PureExpr.substVar,
        substVar_of_not_mem_freeVars v repl e₁ hv.1,
        substVar_of_not_mem_freeVars v repl e₂ hv.2]
  | .imp e₁ e₂, hv => by
      simp only [PureExpr.freeVars, Finset.mem_union, not_or] at hv
      rw [PureExpr.substVar,
        substVar_of_not_mem_freeVars v repl e₁ hv.1,
        substVar_of_not_mem_freeVars v repl e₂ hv.2]
  | .call recv fn args, hv => by
      simp only [PureExpr.freeVars, Finset.mem_union, not_or] at hv
      have hrecv := substVar_of_not_mem_freeVars v repl recv hv.1
      have hargs : args.map (fun a => a.substVar v repl) = args := by
        apply list_map_eq_self
        intro a ha
        have hav : v ∉ a.freeVars := by
          intro hmem
          exact hv.2 (foldr_union_mem.mpr ⟨a, ha, hmem⟩)
        exact substVar_of_not_mem_freeVars v repl a hav
      rw [PureExpr.substVar, hrecv, hargs]

/-- Substitute `repl` for variable `v` in a singular endpoint reference. -/
def SingularRef.substVar (r : SingularRef) (v : VarName) (repl : PureExpr) : SingularRef :=
  match r with
  | .singular e => .singular e
  | .famIdx F idx => .famIdx F (idx.substVar v repl)

/-- Variable substitution leaves singular endpoint names unchanged. -/
@[simp]
theorem SingularRef.substVar_singular (v : VarName) (repl : PureExpr) (e : EndpointName) :
    (SingularRef.singular e).substVar v repl = .singular e := by
  rw [SingularRef.substVar]

/-- Variable substitution substitutes inside an indexed family reference. -/
@[simp]
theorem SingularRef.substVar_famIdx (v : VarName) (repl : PureExpr) (F : FamilyName)
    (idx : PureExpr) :
    (SingularRef.famIdx F idx).substVar v repl = .famIdx F (idx.substVar v repl) := by
  rw [SingularRef.substVar]

/-- Substitute `repl` for variable `v` in a heap expression (respecting quantifier binding). -/
def HeapExpr.substVar (h : HeapExpr) (v : VarName) (repl : PureExpr) : HeapExpr :=
  match h with
  | .pure e => .pure (e.substVar v repl)
  | .this => .this
  | .field obj fld => .field (obj.substVar v repl) fld
  | .heapCall obj fn args =>
      .heapCall (obj.substVar v repl) fn (args.map (fun a => a.substVar v repl))
  | .famIdx F idx => .famIdx F (idx.substVar v repl)
  | .add h₁ h₂ => .add (h₁.substVar v repl) (h₂.substVar v repl)
  | .sub h₁ h₂ => .sub (h₁.substVar v repl) (h₂.substVar v repl)
  | .eq h₁ h₂ => .eq (h₁.substVar v repl) (h₂.substVar v repl)
  | .le h₁ h₂ => .le (h₁.substVar v repl) (h₂.substVar v repl)
  | .lt h₁ h₂ => .lt (h₁.substVar v repl) (h₂.substVar v repl)
  | .and h₁ h₂ => .and (h₁.substVar v repl) (h₂.substVar v repl)
  | .imp h₁ h₂ => .imp (h₁.substVar v repl) (h₂.substVar v repl)
  | .forallRange w lo hi body =>
      .forallRange w (lo.substVar v repl) (hi.substVar v repl)
        (if w = v then body else body.substVar v repl)
  | .confined owner expr => .confined (owner.substVar v repl) (expr.substVar v repl)

/-- Variable substitution on `.pure e` lifts `PureExpr.substVar`. -/
@[simp]
theorem HeapExpr.substVar_pure (v : VarName) (repl e : PureExpr) :
    (HeapExpr.pure e).substVar v repl = .pure (e.substVar v repl) := by
  rw [HeapExpr.substVar]

/-- Variable substitution distributes over `.field`. -/
@[simp]
theorem HeapExpr.substVar_field (v : VarName) (repl : PureExpr) (obj : HeapExpr)
    (fld : FieldName) :
    (HeapExpr.field obj fld).substVar v repl = .field (obj.substVar v repl) fld := by
  rw [HeapExpr.substVar]

/-- Variable substitution leaves `.this` unchanged. -/
@[simp]
theorem HeapExpr.substVar_this (v : VarName) (repl : PureExpr) :
    HeapExpr.this.substVar v repl = .this := by
  rw [HeapExpr.substVar]

/-- Variable substitution distributes over `.heapCall`. -/
@[simp]
theorem HeapExpr.substVar_heapCall (v : VarName) (repl : PureExpr) (obj : HeapExpr)
    (fn : FunName) (args : List HeapExpr) :
    (HeapExpr.heapCall obj fn args).substVar v repl =
      .heapCall (obj.substVar v repl) fn (args.map (fun a => a.substVar v repl)) := by
  rw [HeapExpr.substVar]

/-- Variable substitution distributes over `.add`. -/
@[simp]
theorem HeapExpr.substVar_add (v : VarName) (repl : PureExpr) (h₁ h₂ : HeapExpr) :
    (HeapExpr.add h₁ h₂).substVar v repl = .add (h₁.substVar v repl) (h₂.substVar v repl) := by
  rw [HeapExpr.substVar]

/-- Variable substitution distributes over `.sub`. -/
@[simp]
theorem HeapExpr.substVar_sub (v : VarName) (repl : PureExpr) (h₁ h₂ : HeapExpr) :
    (HeapExpr.sub h₁ h₂).substVar v repl = .sub (h₁.substVar v repl) (h₂.substVar v repl) := by
  rw [HeapExpr.substVar]

/-- Variable substitution distributes over `.eq`. -/
@[simp]
theorem HeapExpr.substVar_eq (v : VarName) (repl : PureExpr) (h₁ h₂ : HeapExpr) :
    (HeapExpr.eq h₁ h₂).substVar v repl = .eq (h₁.substVar v repl) (h₂.substVar v repl) := by
  rw [HeapExpr.substVar]

/-- Variable substitution distributes over `.le`. -/
@[simp]
theorem HeapExpr.substVar_le (v : VarName) (repl : PureExpr) (h₁ h₂ : HeapExpr) :
    (HeapExpr.le h₁ h₂).substVar v repl = .le (h₁.substVar v repl) (h₂.substVar v repl) := by
  rw [HeapExpr.substVar]

/-- Variable substitution distributes over `.lt`. -/
@[simp]
theorem HeapExpr.substVar_lt (v : VarName) (repl : PureExpr) (h₁ h₂ : HeapExpr) :
    (HeapExpr.lt h₁ h₂).substVar v repl = .lt (h₁.substVar v repl) (h₂.substVar v repl) := by
  rw [HeapExpr.substVar]

/-- Variable substitution distributes over `.and`. -/
@[simp]
theorem HeapExpr.substVar_and (v : VarName) (repl : PureExpr) (h₁ h₂ : HeapExpr) :
    (HeapExpr.and h₁ h₂).substVar v repl = .and (h₁.substVar v repl) (h₂.substVar v repl) := by
  rw [HeapExpr.substVar]

/-- Variable substitution distributes over `.imp`. -/
@[simp]
theorem HeapExpr.substVar_imp (v : VarName) (repl : PureExpr) (h₁ h₂ : HeapExpr) :
    (HeapExpr.imp h₁ h₂).substVar v repl = .imp (h₁.substVar v repl) (h₂.substVar v repl) := by
  rw [HeapExpr.substVar]

/-- Variable substitution on `.forallRange` respects variable capture. -/
@[simp]
theorem HeapExpr.substVar_forallRange (v : VarName) (repl : PureExpr) (w : VarName)
    (lo hi : PureExpr) (body : HeapExpr) :
    (HeapExpr.forallRange w lo hi body).substVar v repl =
      .forallRange w (lo.substVar v repl) (hi.substVar v repl)
        (if w = v then body else body.substVar v repl) := by
  rw [HeapExpr.substVar]

/-- Variable substitution distributes over `.confined`. -/
@[simp]
theorem HeapExpr.substVar_confined (v : VarName) (repl : PureExpr) (owner : SingularRef)
    (expr : HeapExpr) :
    (HeapExpr.confined owner expr).substVar v repl =
      .confined (owner.substVar v repl) (expr.substVar v repl) := by
  rw [HeapExpr.substVar]

/-- Variable substitution distributes over `.famIdx`. -/
@[simp]
theorem HeapExpr.substVar_famIdx (v : VarName) (repl : PureExpr) (F : FamilyName)
    (idx : HeapExpr) :
    (HeapExpr.famIdx F idx).substVar v repl = .famIdx F (idx.substVar v repl) := by
  rw [HeapExpr.substVar]

/-- Substitute `repl` for variable `v` in a resource expression (respecting quantifier binding). -/
def ResExpr.substVar (r : ResExpr) (v : VarName) (repl : PureExpr) : ResExpr :=
  match r with
  | .heap h => .heap (h.substVar v repl)
  | .perm obj fld amt => .perm (obj.substVar v repl) fld (amt.substVar v repl)
  | .star r₁ r₂ => .star (r₁.substVar v repl) (r₂.substVar v repl)
  | .pred name args => .pred name (args.map (fun a => a.substVar v repl))
  | .imp cond body => .imp (cond.substVar v repl) (body.substVar v repl)
  | .qp w lo hi body =>
      .qp w (lo.substVar v repl) (hi.substVar v repl)
        (if w = v then body else body.substVar v repl)
  | .confined owner res => .confined (owner.substVar v repl) (res.substVar v repl)

/-! ## Substitution of `this` and Contract Lookup (`pre`, `post`, `main.tex:869`) -/

/-- Replace every occurrence of `this` in a heap expression with `repl` (`main.tex:869`). -/
def HeapExpr.substThis (h : HeapExpr) (repl : HeapExpr) : HeapExpr :=
  match h with
  | .pure e => .pure e
  | .this => repl
  | .field obj fld => .field (obj.substThis repl) fld
  | .heapCall obj fn args =>
      .heapCall (obj.substThis repl) fn (args.map (fun a => a.substThis repl))
  | .famIdx F idx => .famIdx F (idx.substThis repl)
  | .add h₁ h₂ => .add (h₁.substThis repl) (h₂.substThis repl)
  | .sub h₁ h₂ => .sub (h₁.substThis repl) (h₂.substThis repl)
  | .eq h₁ h₂ => .eq (h₁.substThis repl) (h₂.substThis repl)
  | .le h₁ h₂ => .le (h₁.substThis repl) (h₂.substThis repl)
  | .lt h₁ h₂ => .lt (h₁.substThis repl) (h₂.substThis repl)
  | .and h₁ h₂ => .and (h₁.substThis repl) (h₂.substThis repl)
  | .imp h₁ h₂ => .imp (h₁.substThis repl) (h₂.substThis repl)
  | .forallRange w lo hi body => .forallRange w lo hi (body.substThis repl)
  | .confined owner expr => .confined owner (expr.substThis repl)

/-- `substThis` leaves pure expressions unchanged. -/
@[simp]
theorem HeapExpr.substThis_pure (repl : HeapExpr) (e : PureExpr) :
    (HeapExpr.pure e).substThis repl = .pure e := by
  rw [HeapExpr.substThis]

/-- `substThis` replaces `this` with `repl`. -/
@[simp]
theorem HeapExpr.substThis_this (repl : HeapExpr) :
    HeapExpr.this.substThis repl = repl := by
  rw [HeapExpr.substThis]

/-- `substThis` distributes over `.field`. -/
@[simp]
theorem HeapExpr.substThis_field (repl obj : HeapExpr) (fld : FieldName) :
    (HeapExpr.field obj fld).substThis repl = .field (obj.substThis repl) fld := by
  rw [HeapExpr.substThis]

/-- Replace every occurrence of `this` in a resource expression with `repl` (`main.tex:869`). -/
def ResExpr.substThis (r : ResExpr) (repl : HeapExpr) : ResExpr :=
  match r with
  | .heap h => .heap (h.substThis repl)
  | .perm obj fld amt => .perm (obj.substThis repl) fld (amt.substThis repl)
  | .star r₁ r₂ => .star (r₁.substThis repl) (r₂.substThis repl)
  | .pred name args => .pred name (args.map (fun a => a.substThis repl))
  | .imp cond body => .imp (cond.substThis repl) (body.substThis repl)
  | .qp w lo hi body => .qp w lo hi (body.substThis repl)
  | .confined owner res => .confined owner (res.substThis repl)

/-- Contract environment mapping method and class constructor names to their resource contracts
(Section 2, `main.tex:869`). -/
@[ext]
structure ContractEnv where
  /-- Method contract lookup `m ↦ K_R`. -/
  methodContract : MethodName → ResContract
  /-- Class constructor contract lookup `C ↦ K_R`. -/
  ctorContract : ClassName → ResContract

/-- Default trivial contract (`requires true; ensures true;`). -/
def ResContract.trivial : ResContract := ⟨ResExpr.trueRes, ResExpr.trueRes⟩

private def findMethodInMembers (m : MethodName) : List ClassMember → Option ResContract
  | [] => none
  | .methodDecl k _ name _ _ :: tl => if name = m then some k else findMethodInMembers m tl
  | _ :: tl => findMethodInMembers m tl

private def findCtorInMembers : List ClassMember → Option ResContract
  | [] => none
  | .constructorDecl k _ _ :: _ => some k
  | _ :: tl => findCtorInMembers tl

private def findMethodInDecls (m : MethodName) : List Decl → Option ResContract
  | [] => none
  | .classDecl _ members :: tl =>
      match findMethodInMembers m members with
      | some k => some k
      | none => findMethodInDecls m tl
  | _ :: tl => findMethodInDecls m tl

private def findCtorInDecls (C : ClassName) : List Decl → Option ResContract
  | [] => none
  | .classDecl name members :: tl =>
      if name = C then findCtorInMembers members else findCtorInDecls C tl
  | _ :: tl => findCtorInDecls C tl

/-- Build a `ContractEnv` from a PVL `Program`, defaulting missing contracts to `true`. -/
def ContractEnv.ofProgram (prog : Program) : ContractEnv where
  methodContract m := (findMethodInDecls m prog.decls).getD ResContract.trivial
  ctorContract C := (findCtorInDecls C prog.decls).getD ResContract.trivial

/-- Auxiliary function `pre(m, E)`: precondition of method `m` with `this` replaced by `E`
(Section 2, `main.tex:869`). -/
def ContractEnv.preMethod (env : ContractEnv) (m : MethodName) (recv : HeapExpr) : ResExpr :=
  (env.methodContract m).req.substThis recv

/-- Auxiliary function `post(m, E)`: postcondition of method `m` with `this` replaced by `E`
(Section 2, `main.tex:869`). -/
def ContractEnv.postMethod (env : ContractEnv) (m : MethodName) (recv : HeapExpr) : ResExpr :=
  (env.methodContract m).ens.substThis recv

/-- Auxiliary function `pre(C, E)`: precondition of the constructor of class `C` with `this`
replaced by `E` (Section 2, `main.tex:869`). -/
def ContractEnv.preClass (env : ContractEnv) (C : ClassName) (recv : HeapExpr) : ResExpr :=
  (env.ctorContract C).req.substThis recv

/-- Auxiliary function `post(C, E)`: postcondition of the constructor of class `C` with `this`
replaced by `E` (Section 2, `main.tex:869`). -/
def ContractEnv.postClass (env : ContractEnv) (C : ClassName) (recv : HeapExpr) : ResExpr :=
  (env.ctorContract C).ens.substThis recv

/-- If a method precondition is `Perm(this.x, amt)`, `pre(m, E)` produces `Perm(E.x, amt')`. -/
theorem ContractEnv.preMethod_perm_this (env : ContractEnv) (m : MethodName)
    (fld : FieldName) (amt recv : HeapExpr)
    (hreq : (env.methodContract m).req = .perm .this fld amt) :
    env.preMethod m recv = .perm recv fld (amt.substThis recv) := by
  simp [ContractEnv.preMethod, hreq, ResExpr.substThis]

/-- If a method postcondition is `Perm(this.x, amt)`, `post(m, E)` produces `Perm(E.x, amt')`. -/
theorem ContractEnv.postMethod_perm_this (env : ContractEnv) (m : MethodName)
    (fld : FieldName) (amt recv : HeapExpr)
    (hens : (env.methodContract m).ens = .perm .this fld amt) :
    env.postMethod m recv = .perm recv fld (amt.substThis recv) := by
  simp [ContractEnv.postMethod, hens, ResExpr.substThis]

/-! ## Pattern-Matching Index Expression Inversion (`main.tex:960`) -/

/-- Pattern-matching inverter for parameterized communication destination expressions `d(v)`,
producing `d⁻¹(target)` for invertible shift and reflection forms (`v`, `v + c`, `c + v`,
`v - c`, `c - v` with `v ∉ c.freeVars`; Section 4, `main.tex:960`). -/
def invertIndexExpr (v : VarName) (d target : PureExpr) : Option PureExpr :=
  match d with
  | .var w => if w = v then some target else none
  | .add (.var w) c =>
      if w = v ∧ v ∉ c.freeVars then some (.sub target c) else none
  | .add c (.var w) =>
      if w = v ∧ v ∉ c.freeVars then some (.sub target c) else none
  | .sub (.var w) c =>
      if w = v ∧ v ∉ c.freeVars then some (.add target c) else none
  | .sub c (.var w) =>
      if w = v ∧ v ∉ c.freeVars then some (.sub c target) else none
  | _ => none

/-- Pattern matching inverts `v + c` to `target - c`
(`main.tex:960`: `i + 1` inverts to `i - 1`). -/
theorem invertIndexExpr_add_const (v : VarName) (c target : PureExpr) (hc : v ∉ c.freeVars) :
    invertIndexExpr v (.add (.var v) c) target = some (.sub target c) := by
  simp [invertIndexExpr, hc]

/-- Pattern matching inverts `v - c` to `target + c`. -/
theorem invertIndexExpr_sub_const (v : VarName) (c target : PureExpr) (hc : v ∉ c.freeVars) :
    invertIndexExpr v (.sub (.var v) c) target = some (.add target c) := by
  simp [invertIndexExpr, hc]

/-- Pattern matching inverts `c - v` to `c - target`. -/
theorem invertIndexExpr_const_sub (v : VarName) (c target : PureExpr)
    (hc : v ∉ c.freeVars) (hnc : ∀ w, c ≠ .var w) :
    invertIndexExpr v (.sub c (.var v)) target = some (.sub c target) := by
  cases c with
  | var w => exact absurd rfl (hnc w)
  | _ => simp only [invertIndexExpr, true_and, hc, not_false_eq_true, ↓reduceIte]

/-- Pattern matching inverts the identity index `v` to `target`. -/
theorem invertIndexExpr_id (v : VarName) (target : PureExpr) :
    invertIndexExpr v (.var v) target = some target := by
  simp [invertIndexExpr]

/-- Classification of all index expressions accepted by `invertIndexExpr`:
every successful match `invertIndexExpr v d target = some dInv` is one of the five invertible
affine/reflection patterns (`v`, `v + c`, `c + v`, `v - c`, `c - v` with `v ∉ c.freeVars`). -/
theorem invertIndexExpr_eq_some_cases {v : VarName} {d target dInv : PureExpr}
    (hinv : invertIndexExpr v d target = some dInv) :
    (d = .var v ∧ dInv = target) ∨
    (∃ c, v ∉ c.freeVars ∧ d = .add (.var v) c ∧ dInv = .sub target c) ∨
    (∃ c, v ∉ c.freeVars ∧ d = .add c (.var v) ∧ dInv = .sub target c) ∨
    (∃ c, v ∉ c.freeVars ∧ d = .sub (.var v) c ∧ dInv = .add target c) ∨
    (∃ c, v ∉ c.freeVars ∧ d = .sub c (.var v) ∧ dInv = .sub c target) := by
  cases d with
  | var w =>
      simp only [invertIndexExpr] at hinv
      split_ifs at hinv with hw
      subst hw
      simp only [Option.some.injEq] at hinv
      exact Or.inl ⟨rfl, hinv.symm⟩
  | add d₁ d₂ =>
      cases d₁ with
      | var w₁ =>
          simp only [invertIndexExpr] at hinv
          split_ifs at hinv with h₁
          rcases h₁ with ⟨rfl, hnot⟩
          simp only [Option.some.injEq] at hinv
          exact Or.inr (Or.inl ⟨d₂, hnot, rfl, hinv.symm⟩)
      | _ =>
          cases d₂ with
          | var w₂ =>
              simp only [invertIndexExpr] at hinv
              split_ifs at hinv with h₂
              rcases h₂ with ⟨rfl, hnot⟩
              simp only [Option.some.injEq] at hinv
              exact Or.inr (Or.inr (Or.inl ⟨_, hnot, rfl, hinv.symm⟩))
          | _ => simp [invertIndexExpr] at hinv
  | sub d₁ d₂ =>
      cases d₁ with
      | var w₁ =>
          simp only [invertIndexExpr] at hinv
          split_ifs at hinv with h₁
          rcases h₁ with ⟨rfl, hnot⟩
          simp only [Option.some.injEq] at hinv
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d₂, hnot, rfl, hinv.symm⟩)))
      | _ =>
          cases d₂ with
          | var w₂ =>
              simp only [invertIndexExpr] at hinv
              split_ifs at hinv with h₂
              rcases h₂ with ⟨rfl, hnot⟩
              simp only [Option.some.injEq] at hinv
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hnot, rfl, hinv.symm⟩)))
          | _ => simp [invertIndexExpr] at hinv
  | _ => simp [invertIndexExpr] at hinv

end Papers.arxiv_2502_15382

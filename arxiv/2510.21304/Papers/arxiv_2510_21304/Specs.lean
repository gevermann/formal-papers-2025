module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hagit Attiya, Constantin Enea, Enrique
   Román-Calvo, "Arbitration-Free Consistency is Available (and Vice Versa)", arXiv:2510.21304,
   https://arxiv.org/abs/2510.21304. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2510_21304.ConsistencyModels
public import Papers.arxiv_2510_21304.Executions
public import Papers.arxiv_2510_21304.Layers
public import Papers.arxiv_2510_21304.Visibility

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Push

/-!
# Operation Specifications, Execution Validity, Lemma 7.11, and Normal Forms

This module formalizes Section 6 (`def:normal-form`, `def:arbitration-free-model`, and
`app:finite-normal-consistency`) and Section 7 (Definitions 7.1, 7.4–7.8, Lemma 7.11) of Attiya,
Enea, and Román-Calvo, *Arbitration-Free Consistency is Available (and Vice Versa)*
(`arXiv:2510.21304`).

## Main definitions

- `LayerOrder`, `OpSpec`: maximally-layered operation specifications
  `(allowedOps, initVal, readsOp, layerOrder, layerBound, extract, wspec)` (Definitions 7.4–7.7).
- `OpSpec.IsValidExec`: validity of an abstract execution w.r.t. `(CMod, OpSpec)` (Definition 7.8).
- `OpSpec.IsBasicNormalForm` (`def:normal-form`, `main.tex:1139-1142`), `OpSpec.IsNormalForm`
  (Definition 7.1), `OpSpec.IsArbitrationFree` (`def:arbitration-free-model`,
  `main.tex:1150-1152`), and `OpSpec.IsBasicArbitrationFree`.

## Main results

- `OpSpec.IsValidExec.of_weaker`: Lemma 7.11 (monotonicity of execution validity under consistency
  model weakening for maximally-layered `OpSpec`).
- `OpSpec.isVacuous_of_layerBound_le_suffixes`: Step 6 of Lemma 8.2
  (`proposition:general-normal-form:layer-bound-implies-v-vacuous`).
- `OpSpec.conflictMaximal_exact_witness`: exact `x`-write footprint witness from
  conflict-maximality.
- `OpSpec.exists_normalForm`, `OpSpec.exists_basicNormalForm`: existence of conflict-maximal normal
  forms and basic normal forms preserving arbitration-freeness (`app:finite-normal-consistency`,
  `main.tex:1145`).
-/

public section

namespace Papers.arxiv_2510_21304

universe u₁ u₂ u₃ u₄ u₅

/-- The partial order with respect to which a maximally-layered `rspec` is stratified:
either transitive receive-before `rb⁺` or total arbitration `ar` (Section 7.2). -/
inductive LayerOrder where
  /-- Stratified by transitive receive-before `rb⁺` (e.g., Multi-Value Registers). -/
  | rbTrans
  /-- Stratified by strict total arbitration `ar` (e.g., LWW-KV, FAA, CAS). -/
  | ar
  deriving DecidableEq, Repr

namespace LayerOrder

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- The strict partial order induced by `LayerOrder` on a `Context`. -/
def rel (c : Context Id Rep Op Obj Val) :
    LayerOrder → Event Id Rep Op Obj Val → Event Id Rep Op Obj Val → Prop
  | .rbTrans => c.rbTrans
  | .ar => c.ar

/-- `lo.rel c` is always irreflexive. -/
theorem rel_irrefl (lo : LayerOrder) (c : Context Id Rep Op Obj Val)
    (a : Event Id Rep Op Obj Val) : ¬ lo.rel c a a := by
  cases lo with
  | rbTrans => exact c.rbTrans_irrefl a
  | ar => exact c.ar_irrefl a

/-- `lo.rel c` is always transitive. -/
theorem rel_trans (lo : LayerOrder) (c : Context Id Rep Op Obj Val)
    {a b d : Event Id Rep Op Obj Val} : lo.rel c a b → lo.rel c b d → lo.rel c a d := by
  cases lo with
  | rbTrans => exact c.rbTrans_trans a b d
  | ar => exact c.ar_trans a b d

end LayerOrder

/-- A maximally-layered operation specification `OpSpec = (E, rspec, extract, wspec)`
(Definitions 7.4–7.7 of `arXiv:2510.21304`). -/
structure OpSpec (Id : Type u₁) (Rep : Type u₂) (Op : Type u₃)
    (Obj : Type u₄) (Val : Type u₅) where
  /-- Allowed operation invocations (`Events[OpSpec]` consists of `Event.init` plus invocations
  with `op ∈ allowedOps`). -/
  allowedOps : Set Op
  /-- Initial value written to every object by `Event.init`. -/
  initVal : Obj → Val
  /-- Read footprint predicate: `readsOp op x` iff operation `op` reads object `x`
  (unconditional reading, Definition 7.4). -/
  readsOp : Op → Obj → Prop
  /-- Underlying strict order (`rb⁺` or `ar`) stratifying `rspec`. -/
  layerOrder : LayerOrder
  /-- Layer bound `k : ℕ∞` (`k = 1` for LWW/MVR/FAA, `k = ⊤` for Counters). -/
  layerBound : ℕ∞
  /-- Extraction function computing the read result from read-from `(event, value)` pairs
  (Definition 7.5). -/
  extract : Op → Obj → Set (Event Id Rep Op Obj Val × Val) → Option Val
  /-- Write specification determining the value (if any) written to object `x` from the extracted
  read result (Definition 7.6). -/
  wspec : Op → Obj → Option Val → Option Val

namespace OpSpec

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- Membership of an event in `Events[OpSpec]`. -/
def MemEvent (O : OpSpec Id Rep Op Obj Val) : Event Id Rep Op Obj Val → Prop
  | Event.init => True
  | Event.invoke _ _ op _ => op ∈ O.allowedOps

@[simp]
theorem memEvent_init (O : OpSpec Id Rep Op Obj Val) : O.MemEvent Event.init := by trivial

@[simp]
theorem memEvent_invoke (O : OpSpec Id Rep Op Obj Val) (i : Id) (r : Rep) (op : Op)
    (w : Obj → Option Val) : O.MemEvent (Event.invoke i r op w) ↔ op ∈ O.allowedOps := by rfl

/-- Read specification `rspec(e)(x, c)` determined by unconditional reading and `k`-maximal
layering (Definition 7.4 & Section 7.2). -/
def rspec (O : OpSpec Id Rep Op Obj Val) :
    Event Id Rep Op Obj Val → Obj → Context Id Rep Op Obj Val → Set (Event Id Rep Op Obj Val)
  | Event.init, _, _ => ∅
  | Event.invoke _ _ op _, x, c =>
    { w | O.readsOp op x ∧ w ∈ topLayers c.events (O.layerOrder.rel c) O.layerBound }

/-- `rspec` always returns a subset of the context's events (Definition 7.4 well-formedness). -/
theorem rspec_subset (O : OpSpec Id Rep Op Obj Val) (e : Event Id Rep Op Obj Val)
    (x : Obj) (c : Context Id Rep Op Obj Val) : O.rspec e x c ⊆ c.events := by
  cases e with
  | init => exact Set.empty_subset _
  | invoke i r op w => exact fun _ h ↦ topLayers_subset _ _ _ h.2

/-- `rspec` on `Event.init` is empty. -/
@[simp]
theorem rspec_init (O : OpSpec Id Rep Op Obj Val) (x : Obj) (c : Context Id Rep Op Obj Val) :
    O.rspec Event.init x c = ∅ := by rfl

/-- When `op` reads `x`, `rspec` equals `topLayers c.events (O.layerOrder.rel c) O.layerBound`. -/
theorem rspec_invoke_of_reads (O : OpSpec Id Rep Op Obj Val) {i : Id} {r : Rep} {op : Op}
    {w : Obj → Option Val} {x : Obj} (hr : O.readsOp op x) (c : Context Id Rep Op Obj Val) :
    O.rspec (Event.invoke i r op w) x c = topLayers c.events (O.layerOrder.rel c) O.layerBound := by
  ext e
  simp [rspec, hr]

/-- When `op` does not read `x`, `rspec` is empty. -/
theorem rspec_invoke_of_not_reads (O : OpSpec Id Rep Op Obj Val) {i : Id} {r : Rep} {op : Op}
    {w : Obj → Option Val} {x : Obj} (hr : ¬ O.readsOp op x) (c : Context Id Rep Op Obj Val) :
    O.rspec (Event.invoke i r op w) x c = ∅ := by
  ext e
  simp [rspec, hr]

/-- Set of `(event, written value)` pairs read by event `e` on object `x` in `ξ`. -/
def readPairs (O : OpSpec Id Rep Op Obj Val) (ξ : AbstractExecution Id Rep Op Obj Val)
    (x : Obj) (e : Event Id Rep Op Obj Val) : Set (Event Id Rep Op Obj Val × Val) :=
  { p | p.1 ∈ ξ.wr x e ∧ p.1.wvalOf O.initVal x = some p.2 }

/-- Characterization of membership in `OpSpec.readPairs`. -/
theorem mem_readPairs_iff {O : OpSpec Id Rep Op Obj Val}
    {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj} {e : Event Id Rep Op Obj Val}
    {p : Event Id Rep Op Obj Val × Val} :
    p ∈ O.readPairs ξ x e ↔ p.1 ∈ ξ.wr x e ∧ p.1.wvalOf O.initVal x = some p.2 := by rfl

/-- Compute the expected written value of `e` on object `x` given read pairs `P`. -/
def expectedWval (O : OpSpec Id Rep Op Obj Val) :
    Event Id Rep Op Obj Val → Obj → Set (Event Id Rep Op Obj Val × Val) → Option Val
  | Event.init, x, _ => some (O.initVal x)
  | Event.invoke _ _ op _, x, P => O.wspec op x (O.extract op x P)

@[simp]
theorem expectedWval_init (O : OpSpec Id Rep Op Obj Val) (x : Obj)
    (P : Set (Event Id Rep Op Obj Val × Val)) :
    O.expectedWval Event.init x P = some (O.initVal x) := by rfl

@[simp]
theorem expectedWval_invoke (O : OpSpec Id Rep Op Obj Val) (i : Id) (r : Rep) (op : Op)
    (w : Obj → Option Val) (x : Obj) (P : Set (Event Id Rep Op Obj Val × Val)) :
    O.expectedWval (Event.invoke i r op w) x P = O.wspec op x (O.extract op x P) := by rfl

/-- Validity of an abstract execution `ξ` w.r.t. storage specification `(CMod, OpSpec)`
(Definition 7.8 of `arXiv:2510.21304`). -/
def IsValidExec (C : ConsistencyModel) (O : OpSpec Id Rep Op Obj Val)
    (ξ : AbstractExecution Id Rep Op Obj Val) : Prop :=
  (∀ e ∈ ξ.events, O.MemEvent e) ∧
  (∀ e ∈ ξ.events, ∀ x, ξ.wr x e = O.rspec e x (ConsistencyModel.ctxt C ξ x e)) ∧
  (∀ e ∈ ξ.events, ∀ x, e.wvalOf O.initVal x = O.expectedWval e x (O.readPairs ξ x e))

/-- Characterization of `OpSpec.IsValidExec`. -/
theorem isValidExec_iff {C : ConsistencyModel} {O : OpSpec Id Rep Op Obj Val}
    {ξ : AbstractExecution Id Rep Op Obj Val} :
    IsValidExec C O ξ ↔
      (∀ e ∈ ξ.events, O.MemEvent e) ∧
      (∀ e ∈ ξ.events, ∀ x, ξ.wr x e = O.rspec e x (ConsistencyModel.ctxt C ξ x e)) ∧
      (∀ e ∈ ξ.events, ∀ x, e.wvalOf O.initVal x = O.expectedWval e x (O.readPairs ξ x e)) := by
  rfl

/-- Ambient order relation induced by `LayerOrder` on an abstract execution `ξ`. -/
def execRel (ξ : AbstractExecution Id Rep Op Obj Val) :
    LayerOrder → Event Id Rep Op Obj Val → Event Id Rep Op Obj Val → Prop
  | .rbTrans => Relation.TransGen ξ.rb
  | .ar => ξ.ar

@[simp]
theorem execRel_rbTrans (ξ : AbstractExecution Id Rep Op Obj Val) :
    execRel ξ LayerOrder.rbTrans = Relation.TransGen ξ.rb := by rfl

@[simp]
theorem execRel_ar (ξ : AbstractExecution Id Rep Op Obj Val) :
    execRel ξ LayerOrder.ar = ξ.ar := by rfl

/-- On `ConsistencyModel.ctxt C ξ x e`, `O.layerOrder.rel` coincides with
`execRel ξ O.layerOrder`. -/
theorem layerOrder_rel_ctxt (O : OpSpec Id Rep Op Obj Val) (C : ConsistencyModel)
    (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj) (e : Event Id Rep Op Obj Val) :
    O.layerOrder.rel (ConsistencyModel.ctxt C ξ x e) = execRel ξ O.layerOrder := by
  cases O.layerOrder <;> simp [LayerOrder.rel, execRel]

/-- **Lemma 7.11 (Local monotonicity of validity for maximally-layered `OpSpec`)**:
If `ξ` is valid w.r.t. `(C₂, O)`, `ctxt C₁ ξ ⊆ ctxt C₂ ξ`, and every write read in `ξ` lies in
`ctxt C₁ ξ`, then `ξ` is valid w.r.t. `(C₁, O)`. -/
theorem IsValidExec.of_weaker_local {C₁ C₂ : ConsistencyModel} {O : OpSpec Id Rep Op Obj Val}
    {ξ : AbstractExecution Id Rep Op Obj Val} (hValid : IsValidExec C₂ O ξ)
    (hSub : ∀ e ∈ ξ.events, ∀ x,
      ConsistencyModel.ctxtSet C₁ ξ x e ⊆ ConsistencyModel.ctxtSet C₂ ξ x e)
    (hWr : ∀ e ∈ ξ.events, ∀ x, ξ.wr x e ⊆ ConsistencyModel.ctxtSet C₁ ξ x e) :
    IsValidExec C₁ O ξ := by
  refine ⟨hValid.1, ?_, hValid.2.2⟩
  intro e he x
  have hwr₂ := hValid.2.1 e he x
  cases e with
  | init => simpa using hwr₂
  | invoke i r op w =>
    by_cases hread : O.readsOp op x
    · rw [rspec_invoke_of_reads O hread] at hwr₂ ⊢
      rw [layerOrder_rel_ctxt, ConsistencyModel.ctxt_events] at hwr₂ ⊢
      have hfin : (ConsistencyModel.ctxtSet C₂ ξ x (Event.invoke i r op w)).Finite := by
        rw [← ConsistencyModel.ctxt_events C₂]
        exact (ConsistencyModel.ctxt C₂ ξ x (Event.invoke i r op w)).events_finite
      have hIrrefl : ∀ a ∈ ConsistencyModel.ctxtSet C₂ ξ x (Event.invoke i r op w),
          ¬ execRel ξ O.layerOrder a a := by
        intro a _
        rw [← layerOrder_rel_ctxt O C₂ ξ x (Event.invoke i r op w)]
        exact O.layerOrder.rel_irrefl _ a
      have hTrans : ∀ a ∈ ConsistencyModel.ctxtSet C₂ ξ x (Event.invoke i r op w),
          ∀ b ∈ ConsistencyModel.ctxtSet C₂ ξ x (Event.invoke i r op w),
          ∀ c ∈ ConsistencyModel.ctxtSet C₂ ξ x (Event.invoke i r op w),
          execRel ξ O.layerOrder a b → execRel ξ O.layerOrder b c →
          execRel ξ O.layerOrder a c := by
        intro a _ b _ c _ h₁ h₂
        rw [← layerOrder_rel_ctxt O C₂ ξ x (Event.invoke i r op w)] at h₁ h₂ ⊢
        exact O.layerOrder.rel_trans _ h₁ h₂
      have hTop : topLayers (ConsistencyModel.ctxtSet C₂ ξ x (Event.invoke i r op w))
          (execRel ξ O.layerOrder) O.layerBound ⊆
          ConsistencyModel.ctxtSet C₁ ξ x (Event.invoke i r op w) := by
        rw [← hwr₂]
        exact hWr _ he x
      have hEq := topLayers_subset_eq hfin hIrrefl hTrans O.layerBound (hSub _ he x) hTop
      exact hwr₂.trans hEq.symm
    · rw [rspec_invoke_of_not_reads O hread] at hwr₂ ⊢
      exact hwr₂

/-- **Lemma 7.11 (Monotonicity of validity)**: Let `O` be a maximally-layered operation
specification and `C₁ ≼ C₂` with `IncludesRVC C₁`. Any abstract execution valid w.r.t. `(C₂, O)`
is also valid w.r.t. `(C₁, O)`. -/
theorem IsValidExec.of_weaker {C₁ C₂ : ConsistencyModel} {O : OpSpec Id Rep Op Obj Val}
    (hRVC : ConsistencyModel.IncludesRVC.{u₁, u₂, u₃, u₄, u₅} C₁)
    (hWeaker : ConsistencyModel.WeakerThan.{u₁, u₂, u₃, u₄, u₅} C₁ C₂)
    {ξ : AbstractExecution Id Rep Op Obj Val} (hValid : IsValidExec C₂ O ξ) :
    IsValidExec C₁ O ξ :=
  hValid.of_weaker_local (fun e _ x ↦ hWeaker.subset ξ x e)
    (fun e _ x ↦ ConsistencyModel.wr_subset_ctxtSet_of_includesRVC hRVC ξ x e)

/-- Two consistency models are equivalent w.r.t. `O` iff they validate the exact same abstract
executions. -/
def ModelEquiv (O : OpSpec Id Rep Op Obj Val) (C₁ C₂ : ConsistencyModel) : Prop :=
  ∀ ξ : AbstractExecution Id Rep Op Obj Val, IsValidExec C₁ O ξ ↔ IsValidExec C₂ O ξ

/-- Unfold `ModelEquiv` at an abstract execution `ξ`. -/
theorem ModelEquiv.iff {O : OpSpec Id Rep Op Obj Val} {C₁ C₂ : ConsistencyModel}
    (h : ModelEquiv O C₁ C₂) (ξ : AbstractExecution Id Rep Op Obj Val) :
    IsValidExec C₁ O ξ ↔ IsValidExec C₂ O ξ := h ξ

/-- Reflexivity of `ModelEquiv`. -/
theorem modelEquiv_refl (O : OpSpec Id Rep Op Obj Val) (C : ConsistencyModel) :
    ModelEquiv O C C := fun _ ↦ Iff.rfl

/-- Symmetry of `ModelEquiv`. -/
theorem modelEquiv_symm {O : OpSpec Id Rep Op Obj Val} {C₁ C₂ : ConsistencyModel}
    (h : ModelEquiv O C₁ C₂) : ModelEquiv O C₂ C₁ := fun ξ ↦ (h ξ).symm

/-- Transitivity of `ModelEquiv`. -/
theorem modelEquiv_trans {O : OpSpec Id Rep Op Obj Val} {C₁ C₂ C₃ : ConsistencyModel}
    (h₁₂ : ModelEquiv O C₁ C₂) (h₂₃ : ModelEquiv O C₂ C₃) : ModelEquiv O C₁ C₃ :=
  fun ξ ↦ (h₁₂ ξ).trans (h₂₃ ξ)

/-- Models with identical `ctxtSet` on every execution are `ModelEquiv`. -/
theorem modelEquiv_of_ctxtSet_eq (O : OpSpec Id Rep Op Obj Val) {C₁ C₂ : ConsistencyModel}
    (h : ∀ (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj) (e : Event Id Rep Op Obj Val),
      ConsistencyModel.ctxtSet C₁ ξ x e = ConsistencyModel.ctxtSet C₂ ξ x e) :
    ModelEquiv O C₁ C₂ := by
  intro ξ
  have hctxt : ∀ x e, ConsistencyModel.ctxt C₁ ξ x e = ConsistencyModel.ctxt C₂ ξ x e :=
    fun x e ↦ ConsistencyModel.ctxt_eq_of_ctxtSet_eq (h ξ x e)
  simp only [IsValidExec, hctxt]

/-- A visibility formula `v` in `C` is *vacuous* w.r.t. `O` (`main.tex:1136`) iff removing `v`
from `C` does not change the set of valid abstract executions. -/
def IsVacuous (O : OpSpec Id Rep Op Obj Val) (C : ConsistencyModel) (v : VisibilityFormula) :
    Prop :=
  ModelEquiv O C (C \ {v})

/-- Characterization of `OpSpec.IsVacuous`. -/
theorem isVacuous_iff {O : OpSpec Id Rep Op Obj Val} {C : ConsistencyModel}
    {v : VisibilityFormula} :
    IsVacuous O C v ↔ ModelEquiv O C (C \ {v}) := by rfl

/-- A simple visibility formula `v` in `C` is *conflict-maximal* w.r.t. `O` (Section 7.1) iff
replacing `v` by its strict `xConflict`-strengthenings alters the set of valid executions. -/
def IsConflictMaximal (O : OpSpec Id Rep Op Obj Val) (C : ConsistencyModel)
    (v : VisibilityFormula) : Prop :=
  ¬ ModelEquiv O C ((C \ {v}) ∪ v.strictXStrengthenings)

/-- Characterization of `OpSpec.IsConflictMaximal`. -/
theorem isConflictMaximal_iff {O : OpSpec Id Rep Op Obj Val} {C : ConsistencyModel}
    {v : VisibilityFormula} :
    IsConflictMaximal O C v ↔ ¬ ModelEquiv O C ((C \ {v}) ∪ v.strictXStrengthenings) := by rfl

/-- **Definition `def:normal-form` (`main.tex:1139-1142`)**: A basic consistency model `C` is in
*basic normal form* w.r.t. `O` iff it contains only basic simple visibility formulas and no
formula in `C` is vacuous w.r.t. `O`. -/
def IsBasicNormalForm (O : OpSpec Id Rep Op Obj Val) (C : ConsistencyModel) : Prop :=
  (∀ v ∈ C, v.IsBasic ∧ v.IsSimple) ∧ ∀ v ∈ C, ¬ IsVacuous O C v

/-- Characterization of `OpSpec.IsBasicNormalForm`. -/
theorem isBasicNormalForm_iff {O : OpSpec Id Rep Op Obj Val} {C : ConsistencyModel} :
    IsBasicNormalForm O C ↔
      (∀ v ∈ C, v.IsBasic ∧ v.IsSimple) ∧ ∀ v ∈ C, ¬ IsVacuous O C v := by rfl

/-- `C'` is a basic normal form of `C` w.r.t. `O` (`main.tex:1145`). -/
def IsBasicNormalFormOf (O : OpSpec Id Rep Op Obj Val) (C' C : ConsistencyModel) : Prop :=
  IsBasicNormalForm O C' ∧ ModelEquiv O C' C

/-- Characterization of `OpSpec.IsBasicNormalFormOf`. -/
theorem isBasicNormalFormOf_iff {O : OpSpec Id Rep Op Obj Val} {C' C : ConsistencyModel} :
    IsBasicNormalFormOf O C' C ↔ IsBasicNormalForm O C' ∧ ModelEquiv O C' C := by rfl

/-- **Definition 7.1 (Generalized Normal Form)**: A consistency model `C` is in *normal form*
w.r.t. `O` iff it contains only simple, conflict-maximal visibility formulas and no formula in `C`
is vacuous w.r.t. `O`. -/
def IsNormalForm (O : OpSpec Id Rep Op Obj Val) (C : ConsistencyModel) : Prop :=
  ∀ v ∈ C, v.IsSimple ∧ IsConflictMaximal O C v ∧ ¬ IsVacuous O C v

/-- Characterization of `OpSpec.IsNormalForm`. -/
theorem isNormalForm_iff {O : OpSpec Id Rep Op Obj Val} {C : ConsistencyModel} :
    IsNormalForm O C ↔ ∀ v ∈ C, v.IsSimple ∧ IsConflictMaximal O C v ∧ ¬ IsVacuous O C v := by rfl

/-- `C'` is a normal form of `C` w.r.t. `O`. -/
def IsNormalFormOf (O : OpSpec Id Rep Op Obj Val) (C' C : ConsistencyModel) : Prop :=
  IsNormalForm O C' ∧ ModelEquiv O C' C

/-- Characterization of `OpSpec.IsNormalFormOf`. -/
theorem isNormalFormOf_iff {O : OpSpec Id Rep Op Obj Val} {C' C : ConsistencyModel} :
    IsNormalFormOf O C' C ↔ IsNormalForm O C' ∧ ModelEquiv O C' C := by rfl

/-- **Definition `def:arbitration-free-model` (`main.tex:1150-1152`)**: A consistency model `C` is
*arbitration-free* w.r.t. `O` iff there exists a normal form `C'` of `C` w.r.t. `O` all of whose
visibility formulas are arbitration-free. -/
def IsArbitrationFree (O : OpSpec Id Rep Op Obj Val) (C : ConsistencyModel) : Prop :=
  ∃ C', IsNormalFormOf O C' C ∧ ∀ v ∈ C', v.IsArbitrationFree

/-- Characterization of `OpSpec.IsArbitrationFree`. -/
theorem isArbitrationFree_iff {O : OpSpec Id Rep Op Obj Val} {C : ConsistencyModel} :
    IsArbitrationFree O C ↔ ∃ C', IsNormalFormOf O C' C ∧ ∀ v ∈ C', v.IsArbitrationFree := by rfl

/-- Basic arbitration-freedom (`main.tex:1150-1152` for basic normal forms). -/
def IsBasicArbitrationFree (O : OpSpec Id Rep Op Obj Val) (C : ConsistencyModel) : Prop :=
  ∃ C', IsBasicNormalFormOf O C' C ∧ ∀ v ∈ C', v.IsArbitrationFree

/-- Characterization of `OpSpec.IsBasicArbitrationFree`. -/
theorem isBasicArbitrationFree_iff {O : OpSpec Id Rep Op Obj Val} {C : ConsistencyModel} :
    IsBasicArbitrationFree O C ↔
      ∃ C', IsBasicNormalFormOf O C' C ∧ ∀ v ∈ C', v.IsArbitrationFree := by rfl

/-- `WrCovered O C` asserts that on every execution with events in `O` satisfying `expectedWval`,
every read-from edge `w ∈ ξ.wr x e` lies in `ctxtSet C ξ x e`. -/
def WrCovered (O : OpSpec Id Rep Op Obj Val) (C : ConsistencyModel) : Prop :=
  ∀ (ξ : AbstractExecution Id Rep Op Obj Val),
    (∀ e ∈ ξ.events, O.MemEvent e) →
    (∀ e ∈ ξ.events, ∀ x, e.wvalOf O.initVal x = O.expectedWval e x (O.readPairs ξ x e)) →
    ∀ e ∈ ξ.events, ∀ x, ξ.wr x e ⊆ ConsistencyModel.ctxtSet C ξ x e

/-- Characterization of `OpSpec.WrCovered`. -/
theorem wrCovered_iff {O : OpSpec Id Rep Op Obj Val} {C : ConsistencyModel} :
    WrCovered O C ↔
      ∀ (ξ : AbstractExecution Id Rep Op Obj Val),
        (∀ e ∈ ξ.events, O.MemEvent e) →
        (∀ e ∈ ξ.events, ∀ x, e.wvalOf O.initVal x = O.expectedWval e x (O.readPairs ξ x e)) →
        ∀ e ∈ ξ.events, ∀ x, ξ.wr x e ⊆ ConsistencyModel.ctxtSet C ξ x e := by rfl

/-- Any consistency model including `RVC` automatically satisfies `WrCovered O C`. -/
theorem wrCovered_of_includesRVC (O : OpSpec Id Rep Op Obj Val) {C : ConsistencyModel}
    (hRVC : ConsistencyModel.IncludesRVC.{u₁, u₂, u₃, u₄, u₅} C) : WrCovered O C :=
  fun ξ _ _ e _ x ↦ ConsistencyModel.wr_subset_ctxtSet_of_includesRVC hRVC ξ x e

/-- **Step 6 of Lemma 8.2 (`proposition:general-normal-form:layer-bound-implies-v-vacuous`)**:
Suppose `O` is layered w.r.t. `ar`, `C` contains a simple non-arbitration-free formula `v` whose
arbitration-free suffix instances are semantically visible in `C \ {v}`, and
`O.layerBound ≤ numArFreeSuffixes v`. Then `v` is vacuous w.r.t. `O`. -/
theorem isVacuous_of_layerBound_le_suffixes {O : OpSpec Id Rep Op Obj Val}
    {C : ConsistencyModel} {v : VisibilityFormula}
    (hsimp : v.IsSimple) (har : ¬ v.IsArbitrationFree)
    (hClosed : ∀ (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj)
      (f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val),
      v.holdsAt ξ x f →
      ∀ (j : Fin (v.rels.length + 1)), j ∈ v.arFreeSuffixIndices hsimp har →
        f j ∈ ConsistencyModel.ctxtSet (C \ {v}) ξ x (f (Fin.last v.rels.length)))
    (hLayerAr : O.layerOrder = LayerOrder.ar)
    (hBound : O.layerBound ≤ (v.numArFreeSuffixes hsimp har : ℕ∞)) :
    IsVacuous O C v := by
  intro ξ
  suffices hrspec : ∀ e ∈ ξ.events, ∀ x,
      O.rspec e x (ConsistencyModel.ctxt C ξ x e) =
      O.rspec e x (ConsistencyModel.ctxt (C \ {v}) ξ x e) by
    simp only [IsValidExec]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun e he x ↦ (h2 e he x).trans (hrspec e he x), h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun e he x ↦ (h2 e he x).trans (hrspec e he x).symm, h3⟩
  intro e _ x
  cases e with
  | init => rfl
  | invoke i r op w =>
    by_cases hread : O.readsOp op x
    · rw [rspec_invoke_of_reads O hread, rspec_invoke_of_reads O hread]
      rw [layerOrder_rel_ctxt, layerOrder_rel_ctxt, hLayerAr,
        ConsistencyModel.ctxt_events, ConsistencyModel.ctxt_events]
      dsimp only [execRel]
      have hSub : ConsistencyModel.ctxtSet (C \ {v}) ξ x (Event.invoke i r op w) ⊆
          ConsistencyModel.ctxtSet C ξ x (Event.invoke i r op w) := by
        intro a ha
        rw [ConsistencyModel.mem_ctxtSet_iff] at ha ⊢
        rcases ha with ⟨hw, hinit | ⟨u, hu, hh⟩⟩
        · exact ⟨hw, Or.inl hinit⟩
        · exact ⟨hw, Or.inr ⟨u, hu.1, hh⟩⟩
      have hFin : (ConsistencyModel.ctxtSet C ξ x (Event.invoke i r op w)).Finite := by
        rw [← ConsistencyModel.ctxt_events C]
        exact (ConsistencyModel.ctxt C ξ x (Event.invoke i r op w)).events_finite
      apply topLayers_insert_eq_of_gt hFin
        (fun a _ ↦ ξ.ar_irrefl a)
        (fun a _ b _ c _ ↦ ξ.ar_trans a b c)
        (fun a ha b hb ↦ ξ.ar_total a (ConsistencyModel.mem_ctxtSet_iff.mp ha).1
          b (ConsistencyModel.mem_ctxtSet_iff.mp hb).1)
        O.layerBound hSub
      intro e₀ he₀ he₀_not
      rw [ConsistencyModel.mem_ctxtSet_iff] at he₀
      rcases he₀ with ⟨he₀E, hinit | ⟨u, huC, huHolds⟩⟩
      · exact (he₀_not (ConsistencyModel.mem_ctxtSet_iff.mpr ⟨he₀E, Or.inl hinit⟩)).elim
      · have huv : u = v := by
          by_contra hne
          exact he₀_not (ConsistencyModel.mem_ctxtSet_iff.mpr
            ⟨(VisibilityFormula.holds_basic_facts huHolds).1, Or.inr ⟨u, ⟨huC, hne⟩, huHolds⟩⟩)
        subst u
        rw [VisibilityFormula.holds_iff] at huHolds
        obtain ⟨f, hf0, hflast, hfAt⟩ := huHolds
        classical
        let Sidx := v.arFreeSuffixIndices hsimp har
        let S : Finset (Event Id Rep Op Obj Val) := Sidx.image f
        refine ⟨S, ?_, ?_, ?_⟩
        · intro y hy
          rw [Finset.mem_coe, Finset.mem_image] at hy
          obtain ⟨j, hj, rfl⟩ := hy
          simpa [hflast] using hClosed ξ x f hfAt j hj
        · intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨j, hj, rfl⟩ := hy
          have hjd : v.lastArIdx hsimp har ≤ j.val :=
            (VisibilityFormula.mem_arFreeSuffixIndices_iff.mp hj).2.1
          have hd1 : 1 ≤ v.lastArIdx hsimp har := VisibilityFormula.lastArIdx_pos hsimp har
          rw [← hf0]
          exact VisibilityFormula.holdsAt_ar_of_lt hfAt (by change 0 < j.val; omega)
        · have hcard : S.card = v.numArFreeSuffixes hsimp har :=
            (Finset.card_image_of_injective Sidx (VisibilityFormula.holdsAt_injective hfAt)).trans
              (VisibilityFormula.numArFreeSuffixes_eq_card v hsimp har).symm
          rw [hcard]
          exact hBound
    · rw [rspec_invoke_of_not_reads O hread, rspec_invoke_of_not_reads O hread]

/-- **Conflict-Maximal Exact Witness Lemma**:
If `v ∈ C` is conflict-maximal in `C` w.r.t. `O`, then `1 ≤ O.layerBound` and there exists an
execution `ξ*` (valid under either `C` or `(C \ {v}) ∪ v.strictXStrengthenings`), object `x*`,
and tuple `f` of non-initial events witnessing `v.holdsAt ξ* x* f` whose `x*`-writes match
`v.xConflict` exactly: `∀ i, (f i).writes x* ↔ i ∈ v.xConflict`. -/
theorem conflictMaximal_exact_witness {O : OpSpec Id Rep Op Obj Val}
    {C : ConsistencyModel} {v : VisibilityFormula}
    (hv : v ∈ C) (hcm : IsConflictMaximal O C v) :
    1 ≤ O.layerBound ∧
    ∃ (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj)
      (f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val),
      (IsValidExec C O ξ ∨ IsValidExec ((C \ {v}) ∪ v.strictXStrengthenings) O ξ) ∧
      v.holdsAt ξ x f ∧
      (∀ i : Fin (v.rels.length + 1), f i ≠ Event.init) ∧
      (∀ i : Fin (v.rels.length + 1), (f i).writes x ↔ i ∈ v.xConflict) ∧
      (∃ i r op w, f (Fin.last v.rels.length) = Event.invoke i r op w ∧ O.readsOp op x) := by
  let C' : ConsistencyModel := (C \ {v}) ∪ v.strictXStrengthenings
  have hSub : ∀ (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj) (e : Event Id Rep Op Obj Val),
      ConsistencyModel.ctxtSet C' ξ x e ⊆ ConsistencyModel.ctxtSet C ξ x e := by
    intro ξ x e w hw
    rw [ConsistencyModel.mem_ctxtSet_iff] at hw ⊢
    rcases hw with ⟨hwE, hinit | ⟨u, hu, huHolds⟩⟩
    · exact ⟨hwE, Or.inl hinit⟩
    · rcases hu with ⟨huC, _⟩ | huStr
      · exact ⟨hwE, Or.inr ⟨u, huC, huHolds⟩⟩
      · obtain ⟨j, _, rfl⟩ := VisibilityFormula.mem_strictXStrengthenings_iff.mp huStr
        exact ⟨hwE, Or.inr ⟨v, hv, VisibilityFormula.holds_of_addXConflict huHolds⟩⟩
  have hex : ∃ ξ : AbstractExecution Id Rep Op Obj Val,
      (IsValidExec C O ξ ∨ IsValidExec C' O ξ) ∧
      ∃ e ∈ ξ.events, ∃ x,
        O.rspec e x (ConsistencyModel.ctxt C ξ x e) ≠
        O.rspec e x (ConsistencyModel.ctxt C' ξ x e) := by
    unfold IsConflictMaximal ModelEquiv at hcm
    push Not at hcm
    obtain ⟨ξ, hneq⟩ := hcm
    rcases hneq with ⟨hC, hnC'⟩ | ⟨hnC, hC'⟩
    · refine ⟨ξ, Or.inl hC, ?_⟩
      by_contra hall
      push Not at hall
      apply hnC'
      exact ⟨hC.1, fun e he x ↦ (hC.2.1 e he x).trans (hall e he x), hC.2.2⟩
    · refine ⟨ξ, Or.inr hC', ?_⟩
      by_contra hall
      push Not at hall
      apply hnC
      exact ⟨hC'.1, fun e he x ↦ (hC'.2.1 e he x).trans (hall e he x).symm, hC'.2.2⟩
  obtain ⟨ξ, hValidDisj, e, heE, x, hrspecNe⟩ := hex
  cases e with
  | init =>
    rw [rspec_init, rspec_init] at hrspecNe
    exact (hrspecNe rfl).elim
  | invoke i r op w =>
    by_cases hread : O.readsOp op x
    · have hLayerPos : 1 ≤ O.layerBound := by
        by_contra hlt
        have hzero : O.layerBound = 0 := by
          cases hlb : O.layerBound with
          | top => rw [hlb] at hlt; exact (hlt le_top).elim
          | coe k =>
            rw [hlb] at hlt
            have hk0 : k = 0 := by
              by_contra hkne
              have h1 : (1 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast Nat.pos_of_ne_zero hkne
              exact hlt h1
            subst hk0; rfl
        rw [rspec_invoke_of_reads O hread, rspec_invoke_of_reads O hread, hzero,
          topLayers_zero (Context.events_finite _)
            (fun a _ ↦ O.layerOrder.rel_irrefl _ a)
            (fun _ _ _ _ _ _ ↦ O.layerOrder.rel_trans _),
          topLayers_zero (Context.events_finite _)
            (fun a _ ↦ O.layerOrder.rel_irrefl _ a)
            (fun _ _ _ _ _ _ ↦ O.layerOrder.rel_trans _)] at hrspecNe
        exact hrspecNe rfl
      have hdiff : ∃ e₀ ∈ ConsistencyModel.ctxtSet C ξ x (Event.invoke i r op w),
          e₀ ∉ ConsistencyModel.ctxtSet C' ξ x (Event.invoke i r op w) := by
        by_contra hall
        push Not at hall
        have hEq : ConsistencyModel.ctxtSet C' ξ x (Event.invoke i r op w) =
            ConsistencyModel.ctxtSet C ξ x (Event.invoke i r op w) :=
          Set.Subset.antisymm (hSub ξ x _) hall
        exact hrspecNe (congrArg (O.rspec _ x) (ConsistencyModel.ctxt_eq_of_ctxtSet_eq hEq.symm))
      obtain ⟨e₀, he₀, he₀Not⟩ := hdiff
      rw [ConsistencyModel.mem_ctxtSet_iff] at he₀
      rcases he₀ with ⟨he₀E, hinit | ⟨u, huC, huHolds⟩⟩
      · exact (he₀Not (ConsistencyModel.mem_ctxtSet_iff.mpr ⟨he₀E, Or.inl hinit⟩)).elim
      · have huv : u = v := by
          by_contra hne
          exact he₀Not (ConsistencyModel.mem_ctxtSet_iff.mpr
            ⟨(VisibilityFormula.holds_basic_facts huHolds).1,
              Or.inr ⟨u, Or.inl ⟨huC, hne⟩, huHolds⟩⟩)
        subst u
        have he₀NeInit : e₀ ≠ Event.init := by
          intro hEq
          subst hEq
          exact he₀Not (ConsistencyModel.init_mem_ctxtSet C' x heE (fun h ↦ by cases h))
        rw [VisibilityFormula.holds_iff] at huHolds
        obtain ⟨f, hf0, hflast, hfAt⟩ := huHolds
        refine ⟨hLayerPos, ξ, x, f, hValidDisj, hfAt, ?_, ?_, ⟨i, r, op, w, hflast, hread⟩⟩
        · intro k hkInit
          by_cases hk0 : k.val = 0
          · have hkEq : k = 0 := Fin.ext hk0
            subst hkEq
            exact he₀NeInit (hf0.symm.trans hkInit)
          · have har0k : ξ.ar (f 0) (f k) :=
              VisibilityFormula.holdsAt_ar_of_lt hfAt (by change 0 < k.val; omega)
            rw [hkInit] at har0k
            have harInit : ξ.ar Event.init (f 0) :=
              ξ.init_ar (VisibilityFormula.holdsAt_mem_events hfAt 0) (hf0.symm ▸ he₀NeInit)
            exact ξ.ar_irrefl Event.init (ξ.ar_trans _ _ _ harInit har0k)
        · rw [VisibilityFormula.holdsAt_iff] at hfAt
          intro j
          constructor
          · intro hjw
            by_contra hjNot
            have hstr : (v.addXConflict j).holds ξ x e₀ (Event.invoke i r op w) := by
              rw [VisibilityFormula.holds_iff]
              refine ⟨f, hf0, hflast, VisibilityFormula.holdsAt_iff.mpr ⟨hfAt.1, ?_, hfAt.2.2⟩⟩
              intro t ht
              rcases Finset.mem_insert.mp ht with htj | ht'
              · rw [htj]
                exact hjw
              · exact hfAt.2.1 t ht'
            exact he₀Not (ConsistencyModel.mem_ctxtSet_iff.mpr
              ⟨(VisibilityFormula.holds_basic_facts hstr).1, Or.inr ⟨v.addXConflict j,
                Or.inr (VisibilityFormula.mem_strictXStrengthenings_iff.mpr ⟨j, hjNot, rfl⟩),
                hstr⟩⟩)
          · exact hfAt.2.1 j
    · rw [rspec_invoke_of_not_reads O hread, rspec_invoke_of_not_reads O hread] at hrspecNe
      exact (hrspecNe rfl).elim

/-- Closure of a consistency model under enlarging `xConflict` sets. -/
private def enlargeClosure (S : ConsistencyModel) : ConsistencyModel :=
  { u | ∃ v ∈ S, ∃ E : Finset (Fin (v.rels.length + 1)), ∃ hE : v.xConflict ⊆ E,
      u = v.enlargeXConflict E hE }

private theorem subset_enlargeClosure (S : ConsistencyModel) : S ⊆ enlargeClosure S :=
  fun v hv ↦ ⟨v, hv, v.xConflict, Finset.Subset.refl _, by cases v; rfl⟩

private theorem ctxtSet_enlargeClosure (S : ConsistencyModel)
    (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj) (e : Event Id Rep Op Obj Val) :
    ConsistencyModel.ctxtSet (enlargeClosure S) ξ x e = ConsistencyModel.ctxtSet S ξ x e := by
  ext w
  simp only [ConsistencyModel.mem_ctxtSet_iff]
  constructor
  · rintro ⟨hw, hinit | ⟨u, ⟨v, hv, E, hE, rfl⟩, hholds⟩⟩
    · exact ⟨hw, Or.inl hinit⟩
    · exact ⟨hw, Or.inr ⟨v, hv, VisibilityFormula.holds_of_enlargeXConflict hE hholds⟩⟩
  · rintro ⟨hw, hinit | ⟨v, hv, hholds⟩⟩
    · exact ⟨hw, Or.inl hinit⟩
    · exact ⟨hw, Or.inr ⟨v, subset_enlargeClosure S hv, hholds⟩⟩

/-- Sandwich equivalence lemma: if `A ⊆ B ⊆ C`, `ModelEquiv O A C`, and `WrCovered O A`, then
`ModelEquiv O B C`. -/
private theorem modelEquiv_sandwich {O : OpSpec Id Rep Op Obj Val}
    {A B C : ConsistencyModel} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hAC : ModelEquiv O A C) (hWrA : WrCovered O A) : ModelEquiv O B C := by
  intro ξ
  constructor
  · intro hB
    have hA : IsValidExec A O ξ := hB.of_weaker_local
      (fun e _ x ↦ (ConsistencyModel.weakerThan_of_subset hAB).subset ξ x e)
      (fun e he x ↦ hWrA ξ hB.1 hB.2.2 e he x)
    exact (hAC ξ).mp hA
  · intro hC
    have hA : IsValidExec A O ξ := (hAC ξ).mpr hC
    exact hC.of_weaker_local
      (fun e _ x ↦ (ConsistencyModel.weakerThan_of_subset hBC).subset ξ x e)
      (fun e he x ↦ (hWrA ξ hA.1 hA.2.2 e he x).trans
        ((ConsistencyModel.weakerThan_of_subset hAB).subset ξ x e))

/-- Exponential conflict-preference weight on length-`n` simple formulas: strictly decreases both
upon removing a formula and upon replacing a formula by its `strictXStrengthenings`. -/
private def layerWeight (n : ℕ) (M : Finset VisibilityFormula) : ℕ :=
  M.sum (fun u ↦ (n + 2) ^ (n + 1 - u.xConflict.card))

private theorem layerWeight_erase_lt [DecidableEq VisibilityFormula]
    {n : ℕ} {M : Finset VisibilityFormula}
    {u : VisibilityFormula} (hu : u ∈ M) :
    layerWeight n (M.erase u) < layerWeight n M := by
  have hsum := Finset.add_sum_erase M (fun v ↦ (n + 2) ^ (n + 1 - v.xConflict.card)) hu
  have hpos : 0 < (n + 2) ^ (n + 1 - u.xConflict.card) := Nat.pow_pos (by omega)
  dsimp [layerWeight]
  omega

private theorem layerWeight_replace_lt [DecidableEq VisibilityFormula]
    {n : ℕ} {M K : Finset VisibilityFormula}
    {u : VisibilityFormula} (hu : u ∈ M) (hlen : u.rels.length = n)
    (hK : ∀ v ∈ K, v ∈ u.strictXStrengthenings) :
    layerWeight n (M.erase u ∪ K) < layerWeight n M := by
  have hle_union : layerWeight n (M.erase u ∪ K) ≤ layerWeight n (M.erase u) + layerWeight n K := by
    have hui := Finset.sum_union_inter (s₁ := M.erase u) (s₂ := K)
      (f := fun v ↦ (n + 2) ^ (n + 1 - v.xConflict.card))
    dsimp [layerWeight]
    omega
  have hsum := Finset.add_sum_erase M (fun v ↦ (n + 2) ^ (n + 1 - v.xConflict.card)) hu
  -- Bound `K.card ≤ n + 1` and each term in `K` by `(n + 2) ^ (n - u.xConflict.card)`.
  by_cases hKempty : K = ∅
  · subst hKempty
    simpa [layerWeight] using layerWeight_erase_lt hu
  · have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hKempty
    obtain ⟨v₀, hv₀K⟩ := hKne
    obtain ⟨j₀, hj₀not, _⟩ := VisibilityFormula.mem_strictXStrengthenings_iff.mp (hK v₀ hv₀K)
    -- Since `j₀ ∉ u.xConflict`, `u.xConflict.card < n + 1`.
    have hcard_lt : u.xConflict.card < n + 1 := by
      have hsub : insert j₀ u.xConflict ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hj₀not, Finset.card_univ, Fintype.card_fin] at hle
      omega
    -- Inject `K` into `Fin (n + 1)` via the newly inserted index.
    have hKcard : K.card ≤ n + 1 := by
      have hmap : ∀ v ∈ K, ∃ j : Fin (u.rels.length + 1),
          j ∉ u.xConflict ∧ v = u.addXConflict j :=
        fun v hv ↦ VisibilityFormula.mem_strictXStrengthenings_iff.mp (hK v hv)
      let g : VisibilityFormula → Option (Fin (u.rels.length + 1)) := fun v ↦
        if h : v ∈ K then some (hmap v h).choose else none
      have hsub : K.image g ⊆ (Finset.univ : Finset (Fin (u.rels.length + 1))).image some := by
        intro o ho
        rw [Finset.mem_image] at ho ⊢
        obtain ⟨v, hv, rfl⟩ := ho
        refine ⟨(hmap v hv).choose, Finset.mem_univ _, ?_⟩
        simp [g, hv]
      have hinj : Set.InjOn g (K : Set VisibilityFormula) := by
        intro v₁ hv₁ v₂ hv₂ heq
        have hv₁' : v₁ ∈ K := Finset.mem_coe.mp hv₁
        have hv₂' : v₂ ∈ K := Finset.mem_coe.mp hv₂
        have h1 : g v₁ = some (hmap v₁ hv₁').choose := by simp [g, hv₁']
        have h2 : g v₂ = some (hmap v₂ hv₂').choose := by simp [g, hv₂']
        rw [h1, h2] at heq
        have hj := Option.some.inj heq
        rw [(hmap v₁ hv₁').choose_spec.2, (hmap v₂ hv₂').choose_spec.2, hj]
      calc
        K.card = (K.image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.univ : Finset (Fin (u.rels.length + 1))).image some).card :=
          Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (u.rels.length + 1))).card := Finset.card_image_le
        _ = n + 1 := by rw [Finset.card_univ, Fintype.card_fin, hlen]
    have hKsum : layerWeight n K ≤ K.card * (n + 2) ^ (n - u.xConflict.card) := by
      dsimp [layerWeight]
      calc
        ∑ v ∈ K, (n + 2) ^ (n + 1 - v.xConflict.card)
            ≤ ∑ _v ∈ K, (n + 2) ^ (n - u.xConflict.card) := by
              apply Finset.sum_le_sum
              intro v hv
              obtain ⟨j, hjnot, rfl⟩ := VisibilityFormula.mem_strictXStrengthenings_iff.mp (hK v hv)
              have hc : (u.addXConflict j).xConflict.card = u.xConflict.card + 1 := by
                change (insert j u.xConflict).card = u.xConflict.card + 1
                exact Finset.card_insert_of_notMem hjnot
              rw [hc, show n + 1 - (u.xConflict.card + 1) = n - u.xConflict.card by omega]
        _ = K.card * (n + 2) ^ (n - u.xConflict.card) := by simp
    have hpow : (n + 2) ^ (n + 1 - u.xConflict.card) =
        (n + 2) * (n + 2) ^ (n - u.xConflict.card) := by
      have hexp : n + 1 - u.xConflict.card = (n - u.xConflict.card) + 1 := by omega
      rw [hexp, pow_succ']
    have hstrict : layerWeight n K < (n + 2) ^ (n + 1 - u.xConflict.card) := by
      rw [hpow]
      have hpos : 0 < (n + 2) ^ (n - u.xConflict.card) := Nat.pow_pos (by omega)
      have hlt : K.card < n + 2 := by omega
      exact lt_of_le_of_lt hKsum (Nat.mul_lt_mul_of_pos_right hlt hpos)
    dsimp [layerWeight] at hle_union hstrict hsum ⊢
    omega

/-- **Existence of Conflict-Maximal Normal Form (`app:finite-normal-consistency`,
`main.tex:1145`)**: For any consistency model `C` and operation specification `O` such that every
model `O`-equivalent to `C` satisfies `WrCovered O`, there exists a conflict-maximal normal form
`C'` of `C` w.r.t. `O`. Moreover, if every formula in `C` is arbitration-free, then every formula in
`C'` is arbitration-free. -/
theorem exists_normalForm {O : OpSpec Id Rep Op Obj Val} {C : ConsistencyModel}
    (hWrInv : ∀ C', ModelEquiv O C' C → WrCovered O C') :
    ∃ C' : ConsistencyModel, IsNormalFormOf O C' C ∧
      ((∀ v ∈ C, v.IsArbitrationFree) → ∀ u ∈ C', u.IsArbitrationFree) := by
  classical
  let S : ConsistencyModel := enlargeClosure (ConsistencyModel.unfoldAll C)
  have hS_simple : ∀ u ∈ S, u.IsSimple := by
    rintro u ⟨v, hv, E, hE, rfl⟩
    obtain ⟨w, _, hwu⟩ := ConsistencyModel.mem_unfoldAll_iff.mp hv
    have hvSimple := VisibilityFormula.isSimple_of_mem_unfoldSimple hwu
    exact VisibilityFormula.isSimple_iff.mpr (VisibilityFormula.isSimple_iff (v := v).mp hvSimple)
  have hS_equiv : ModelEquiv O S C :=
    modelEquiv_of_ctxtSet_eq O fun ξ x e ↦
      (ctxtSet_enlargeClosure _ ξ x e).trans (ConsistencyModel.ctxtSet_unfoldAll C ξ x e)
  have hS_closed : ∀ u ∈ S, u.strictXStrengthenings ⊆ S := by
    rintro u ⟨v, hv, E, hE, rfl⟩ w hw
    obtain ⟨j, _, rfl⟩ := VisibilityFormula.mem_strictXStrengthenings_iff.mp hw
    refine ⟨v, hv, insert j E, hE.trans (Finset.subset_insert j E), ?_⟩
    cases v; rfl
  let F : ℕ → Finset VisibilityFormula := fun n ↦
    ((VisibilityFormula.finite_simple_of_len n).subset
      (t := { u | u ∈ S ∧ u.rels.length = n }) (fun u hu ↦ ⟨hS_simple u hu.1, hu.2⟩)).toFinset
  have hF_mem : ∀ n u, u ∈ F n ↔ u ∈ S ∧ u.rels.length = n := by
    intro n u
    simp [F]
  -- Define step minimization producing `(T n, M n)` with `ModelEquiv O (T n) C` and `T n ⊆ S`.
  let step : (n : ℕ) → (prev : { T : ConsistencyModel // T ⊆ S ∧ ModelEquiv O T C }) →
      { p : ConsistencyModel × Finset VisibilityFormula //
        p.1 ⊆ S ∧ ModelEquiv O p.1 C ∧
        (p.2 : Set VisibilityFormula) ⊆ F n ∧
        p.1 = (prev.val \ (F n : Set VisibilityFormula)) ∪ (p.2 : Set VisibilityFormula) ∧
        p.1 = (p.1 \ (F n : Set VisibilityFormula)) ∪ (p.2 : Set VisibilityFormula) ∧
        ∀ M : Finset VisibilityFormula, M ⊆ F n →
          ModelEquiv O ((p.1 \ (F n : Set VisibilityFormula)) ∪ (M : Set VisibilityFormula)) C →
          layerWeight n p.2 ≤ layerWeight n M } := by
    intro n ⟨T, hTS, hTeq⟩
    let cands : Finset (Finset VisibilityFormula) :=
      (F n).powerset.filter (fun M ↦
        ModelEquiv O ((T \ (F n : Set VisibilityFormula)) ∪ (M : Set VisibilityFormula)) C)
    have hne : cands.Nonempty := by
      let M₀ : Finset VisibilityFormula := (F n).filter (· ∈ T)
      refine ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩⟩
      have hEq : (T \ (F n : Set VisibilityFormula)) ∪ (M₀ : Set VisibilityFormula) = T := by
        ext u
        simp only [Set.mem_union, Set.mem_sdiff, Finset.mem_coe, M₀, Finset.mem_filter]
        tauto
      rw [hEq]
      exact hTeq
    have hmin := Finset.exists_min_image cands (layerWeight n) hne
    let M : Finset VisibilityFormula := hmin.choose
    have hMcand : M ∈ cands := hmin.choose_spec.1
    have hMmin : ∀ M' ∈ cands, layerWeight n M ≤ layerWeight n M' := hmin.choose_spec.2
    have hMF : M ⊆ F n := Finset.mem_powerset.mp (Finset.mem_filter.mp hMcand).1
    have hMeq :
        ModelEquiv O ((T \ (F n : Set VisibilityFormula)) ∪ (M : Set VisibilityFormula)) C :=
      (Finset.mem_filter.mp hMcand).2
    let T' : ConsistencyModel := (T \ (F n : Set VisibilityFormula)) ∪ (M : Set VisibilityFormula)
    have hT'diff : T' \ (F n : Set VisibilityFormula) = T \ (F n : Set VisibilityFormula) := by
      ext u
      simp only [T', Set.mem_sdiff, Set.mem_union, Finset.mem_coe]
      constructor
      · rintro ⟨h1 | h2, hn⟩
        · exact h1
        · exact (hn (hMF h2)).elim
      · intro h
        exact ⟨Or.inl h, h.2⟩
    refine ⟨(T', M), ?_, hMeq, by exact_mod_cast hMF, rfl, ?_, ?_⟩
    · rintro u (h1 | h2)
      · exact hTS h1.1
      · exact ((hF_mem n u).mp (hMF h2)).1
    · rw [hT'diff]
    · intro M' hM'F hM'eq
      rw [hT'diff] at hM'eq
      exact hMmin M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'F, hM'eq⟩)
  let seq : ℕ → { T : ConsistencyModel // T ⊆ S ∧ ModelEquiv O T C } :=
    Nat.rec ⟨S, Set.Subset.refl S, hS_equiv⟩
      (fun n prev ↦
        let res := step n prev
        ⟨res.val.1, res.property.1, res.property.2.1⟩)
  let T : ℕ → ConsistencyModel := fun n ↦ (seq n).val
  have hT_zero : T 0 = S := rfl
  have hT_succ : ∀ n, T (n + 1) = (step n (seq n)).val.1 := fun _ ↦ rfl
  have hT_sub : ∀ n, T n ⊆ S := fun n ↦ (seq n).property.1
  have hT_equiv : ∀ n, ModelEquiv O (T n) C := fun n ↦ (seq n).property.2
  have hT_step_eq : ∀ n, T (n + 1) = (T n \ (F n : Set VisibilityFormula)) ∪
      ((step n (seq n)).val.2 : Set VisibilityFormula) :=
    fun n ↦ (step n (seq n)).property.2.2.2.1
  have hT_step_diff : ∀ n u, u.rels.length ≠ n → (u ∈ T (n + 1) ↔ u ∈ T n) := by
    intro n u hne
    have hnotF : u ∉ F n := fun h ↦ hne ((hF_mem n u).mp h).2
    have hMsub : ((step n (seq n)).val.2 : Set VisibilityFormula) ⊆ F n :=
      (step n (seq n)).property.2.2.1
    rw [hT_step_eq n]
    simp only [Set.mem_union, Set.mem_sdiff, Finset.mem_coe]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact (hnotF (hMsub h2)).elim
    · intro h
      exact Or.inl ⟨h, hnotF⟩
  have hT_stable : ∀ m n u, u.rels.length < m → m ≤ n → (u ∈ T n ↔ u ∈ T m) := by
    intro m n u hlt hle
    induction n with
    | zero =>
      have hm : m = 0 := by omega
      subst hm; exact Iff.rfl
    | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk; exact Iff.rfl
      · exact (hT_step_diff k u (by omega)).trans (ih (by omega))
  let N : ConsistencyModel := { u | u ∈ T (u.rels.length + 1) }
  have hN_agree : ∀ L u, u.rels.length < L → (u ∈ N ↔ u ∈ T L) := by
    intro L u hlt
    exact (hT_stable (u.rels.length + 1) L u (Nat.lt_succ_self _) hlt).symm
  have hN_sub_S : N ⊆ S := fun u hu ↦ hT_sub (u.rels.length + 1) hu
  have hN_equiv : ModelEquiv O N C := by
    intro ξ
    let L := ξ.events_finite.toFinset.card
    have hctxt : ∀ x e, ConsistencyModel.ctxtSet N ξ x e =
        ConsistencyModel.ctxtSet (T L) ξ x e := by
      intro x e
      ext w
      simp only [ConsistencyModel.mem_ctxtSet_iff]
      constructor
      · rintro ⟨hw, hinit | ⟨u, huN, hholds⟩⟩
        · exact ⟨hw, Or.inl hinit⟩
        · have hlt : u.rels.length < L := by
            simpa [VisibilityFormula.len_eq] using VisibilityFormula.len_lt_card_of_holds hholds
          exact ⟨hw, Or.inr ⟨u, (hN_agree L u hlt).mp huN, hholds⟩⟩
      · rintro ⟨hw, hinit | ⟨u, huT, hholds⟩⟩
        · exact ⟨hw, Or.inl hinit⟩
        · have hlt : u.rels.length < L := by
            simpa [VisibilityFormula.len_eq] using VisibilityFormula.len_lt_card_of_holds hholds
          exact ⟨hw, Or.inr ⟨u, (hN_agree L u hlt).mpr huT, hholds⟩⟩
    have hEq : IsValidExec N O ξ ↔ IsValidExec (T L) O ξ := by
      have hctxt' : ∀ x e, ConsistencyModel.ctxt N ξ x e = ConsistencyModel.ctxt (T L) ξ x e :=
        fun x e ↦ ConsistencyModel.ctxt_eq_of_ctxtSet_eq (hctxt x e)
      simp only [IsValidExec, hctxt']
    exact hEq.trans (hT_equiv L ξ)
  have hT_init_F : ∀ m n, m ≤ n → (F n : Set VisibilityFormula) ⊆ T m := by
    intro m n hle
    induction m with
    | zero =>
      intro u hu
      rw [hT_zero]
      exact ((hF_mem n u).mp hu).1
    | succ k ih =>
      intro u hu
      have hlen := ((hF_mem n u).mp hu).2
      exact (hT_step_diff k u (by omega)).mpr (ih (by omega) hu)
  have hT_antitone : ∀ m n, m ≤ n → T n ⊆ T m := by
    intro m n hle
    induction n with
    | zero =>
      have hm : m = 0 := by omega
      subst hm; exact Set.Subset.refl _
    | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk; exact Set.Subset.refl _
      · intro u hu
        apply ih (by omega)
        by_cases hlen : u.rels.length = k
        · have hMsub : ((step k (seq k)).val.2 : Set VisibilityFormula) ⊆ F k :=
            (step k (seq k)).property.2.2.1
          rw [hT_step_eq k] at hu
          rcases hu with ⟨h1, _⟩ | h2
          · exact h1
          · exact hT_init_F k k le_rfl (hMsub h2)
        · exact (hT_step_diff k u hlen).mp hu
  have hN_sub_Tn : ∀ n, N ⊆ T n := by
    intro n u hu
    by_cases hlt : u.rels.length < n
    · exact (hN_agree n u hlt).mp hu
    · exact hT_antitone n (u.rels.length + 1) (by omega) hu
  refine ⟨N, ⟨?_, hN_equiv⟩, ?_⟩
  · intro u huN
    have huS : u ∈ S := hN_sub_S huN
    let n := u.rels.length
    let res := step n (seq n)
    let M := res.val.2
    have hT_eq : T (n + 1) = (T (n + 1) \ (F n : Set VisibilityFormula)) ∪
        (M : Set VisibilityFormula) := res.property.2.2.2.2.1
    have hu_in_Tn1 : u ∈ T (n + 1) := huN
    have huF : u ∈ F n := (hF_mem n u).mpr ⟨huS, rfl⟩
    have huM : u ∈ M := by
      rw [hT_eq] at hu_in_Tn1
      rcases hu_in_Tn1 with ⟨_, hnotF⟩ | hM
      · exact (hnotF huF).elim
      · exact hM
    have hMsub : M ⊆ F n := by exact_mod_cast res.property.2.2.1
    refine ⟨hS_simple u huS, ?_, ?_⟩
    · -- Conflict-maximality of `u` in `N`.
      intro hNotCM
      have hEq1 : ModelEquiv O ((N \ {u}) ∪ u.strictXStrengthenings) C :=
        modelEquiv_trans (modelEquiv_symm hNotCM) hN_equiv
      have hWr1 : WrCovered O ((N \ {u}) ∪ u.strictXStrengthenings) := hWrInv _ hEq1
      let K : Finset VisibilityFormula := (F n).filter (· ∈ u.strictXStrengthenings)
      have hK_eq : (K : Set VisibilityFormula) = u.strictXStrengthenings := by
        ext v
        simp only [Finset.mem_coe, K, Finset.mem_filter, hF_mem]
        constructor
        · exact fun h ↦ h.2
        · intro hv
          obtain ⟨j, hj, rfl⟩ := VisibilityFormula.mem_strictXStrengthenings_iff.mp hv
          exact ⟨⟨hS_closed u huS (VisibilityFormula.mem_strictXStrengthenings_iff.mpr
            ⟨j, hj, rfl⟩), rfl⟩, VisibilityFormula.mem_strictXStrengthenings_iff.mpr ⟨j, hj, rfl⟩⟩
      let M' : Finset VisibilityFormula := M.erase u ∪ K
      have hM'sub : M' ⊆ F n := Finset.union_subset ((Finset.erase_subset u M).trans hMsub)
        (Finset.filter_subset _ _)
      let B : ConsistencyModel :=
        (T (n + 1) \ (F n : Set VisibilityFormula)) ∪ (M' : Set VisibilityFormula)
      have hAB : (N \ {u}) ∪ u.strictXStrengthenings ⊆ B := by
        rintro v (⟨hvN, hvne⟩ | hvStr)
        · have hvT : v ∈ T (n + 1) := hN_sub_Tn (n + 1) hvN
          by_cases hvF : v ∈ F n
          · right
            rw [Finset.coe_union, Finset.coe_erase]
            left
            have hvM : v ∈ M := by
              rw [hT_eq] at hvT
              rcases hvT with ⟨_, hn⟩ | hM
              · exact (hn hvF).elim
              · exact hM
            exact ⟨hvM, hvne⟩
          · exact Or.inl ⟨hvT, hvF⟩
        · right
          rw [Finset.coe_union, hK_eq]
          exact Or.inr hvStr
      have hBC : B ⊆ T (n + 1) ∪ u.strictXStrengthenings := by
        rintro v (⟨hvT, _⟩ | hvM')
        · exact Or.inl hvT
        · rw [Finset.coe_union, Finset.coe_erase, hK_eq] at hvM'
          rcases hvM' with ⟨hvM, _⟩ | hvStr
          · exact Or.inl (by rw [hT_eq]; exact Or.inr hvM)
          · exact Or.inr hvStr
      have hT_union_eq : ModelEquiv O (T (n + 1) ∪ u.strictXStrengthenings) C := by
        have hctxt : ∀ (ξ : AbstractExecution Id Rep Op Obj Val) x e,
            ConsistencyModel.ctxtSet (T (n + 1) ∪ u.strictXStrengthenings) ξ x e =
            ConsistencyModel.ctxtSet (T (n + 1)) ξ x e := by
          intro ξ x e
          ext w
          simp only [ConsistencyModel.mem_ctxtSet_iff]
          constructor
          · rintro ⟨hw, hinit | ⟨v, hvT | hvStr, hh⟩⟩
            · exact ⟨hw, Or.inl hinit⟩
            · exact ⟨hw, Or.inr ⟨v, hvT, hh⟩⟩
            · obtain ⟨j, _, rfl⟩ := VisibilityFormula.mem_strictXStrengthenings_iff.mp hvStr
              exact ⟨hw, Or.inr ⟨u, hu_in_Tn1, VisibilityFormula.holds_of_addXConflict hh⟩⟩
          · rintro ⟨hw, hinit | ⟨v, hvT, hh⟩⟩
            · exact ⟨hw, Or.inl hinit⟩
            · exact ⟨hw, Or.inr ⟨v, Or.inl hvT, hh⟩⟩
        exact modelEquiv_trans (modelEquiv_of_ctxtSet_eq O hctxt) (hT_equiv (n + 1))
      have hBeq : ModelEquiv O B C :=
        modelEquiv_trans (modelEquiv_sandwich hAB hBC
          (modelEquiv_trans hEq1 (modelEquiv_symm hT_union_eq)) hWr1) hT_union_eq
      have hle : layerWeight n M ≤ layerWeight n M' := res.property.2.2.2.2.2 M' hM'sub hBeq
      have hlt := layerWeight_replace_lt huM rfl (K := K) (fun v hv ↦ (Finset.mem_filter.mp hv).2)
      exact Nat.not_lt_of_ge hle hlt
    · -- Non-vacuity of `u` in `N`.
      intro hVac
      have hEq1 : ModelEquiv O (N \ {u}) C := modelEquiv_trans (modelEquiv_symm hVac) hN_equiv
      have hWr1 : WrCovered O (N \ {u}) := hWrInv _ hEq1
      let M' : Finset VisibilityFormula := M.erase u
      have hM'sub : M' ⊆ F n := (Finset.erase_subset u M).trans hMsub
      let B : ConsistencyModel :=
        (T (n + 1) \ (F n : Set VisibilityFormula)) ∪ (M' : Set VisibilityFormula)
      have hAB : N \ {u} ⊆ B := by
        rintro v ⟨hvN, hvne⟩
        have hvT : v ∈ T (n + 1) := hN_sub_Tn (n + 1) hvN
        by_cases hvF : v ∈ F n
        · right
          rw [Finset.coe_erase]
          have hvM : v ∈ M := by
            rw [hT_eq] at hvT
            rcases hvT with ⟨_, hn⟩ | hM
            · exact (hn hvF).elim
            · exact hM
          exact ⟨hvM, hvne⟩
        · exact Or.inl ⟨hvT, hvF⟩
      have hBC : B ⊆ T (n + 1) := by
        rintro v (⟨hvT, _⟩ | hvM')
        · exact hvT
        · rw [Finset.coe_erase] at hvM'
          rw [hT_eq]
          exact Or.inr hvM'.1
      have hBeq : ModelEquiv O B C :=
        modelEquiv_trans (modelEquiv_sandwich hAB hBC
          (modelEquiv_trans hEq1 (modelEquiv_symm (hT_equiv (n + 1)))) hWr1) (hT_equiv (n + 1))
      have hle : layerWeight n M ≤ layerWeight n M' := res.property.2.2.2.2.2 M' hM'sub hBeq
      have hlt := layerWeight_erase_lt (n := n) huM
      exact Nat.not_lt_of_ge hle hlt
  · intro haf u huN
    obtain ⟨v, hv, E, hE, rfl⟩ := hN_sub_S huN
    obtain ⟨w, hwC, hwu⟩ := ConsistencyModel.mem_unfoldAll_iff.mp hv
    have hvAf := VisibilityFormula.isArbitrationFree_of_mem_unfoldSimple (haf w hwC) hwu
    exact VisibilityFormula.isArbitrationFree_iff.mpr
      (VisibilityFormula.isArbitrationFree_iff (v := v).mp hvAf)

/-- **Existence of Basic Normal Form (`app:finite-normal-consistency`, `main.tex:1145`)**:
For any basic consistency model `C` and operation specification `O` such that every model
`O`-equivalent to `C` satisfies `WrCovered O`, there exists a basic normal form `C'` of `C`
w.r.t. `O`, preserving arbitration-freeness. -/
theorem exists_basicNormalForm {O : OpSpec Id Rep Op Obj Val} {C : ConsistencyModel}
    (hBasic : ∀ v ∈ C, v.IsBasic)
    (hWrInv : ∀ C', ModelEquiv O C' C → WrCovered O C') :
    ∃ C' : ConsistencyModel, IsBasicNormalFormOf O C' C ∧
      ((∀ v ∈ C, v.IsArbitrationFree) → ∀ u ∈ C', u.IsArbitrationFree) := by
  classical
  let S : ConsistencyModel := ConsistencyModel.unfoldAll C
  have hS_simple : ∀ u ∈ S, u.IsSimple := by
    intro u hu
    obtain ⟨w, _, hwu⟩ := ConsistencyModel.mem_unfoldAll_iff.mp hu
    exact VisibilityFormula.isSimple_of_mem_unfoldSimple hwu
  have hS_basic : ∀ u ∈ S, u.IsBasic := by
    intro u hu
    obtain ⟨w, hwC, hwu⟩ := ConsistencyModel.mem_unfoldAll_iff.mp hu
    exact VisibilityFormula.isBasic_of_mem_unfoldSimple (hBasic w hwC) hwu
  have hS_equiv : ModelEquiv O S C :=
    modelEquiv_of_ctxtSet_eq O (ConsistencyModel.ctxtSet_unfoldAll C)
  let F : ℕ → Finset VisibilityFormula := fun n ↦
    ((VisibilityFormula.finite_simple_of_len n).subset
      (t := { u | u ∈ S ∧ u.rels.length = n }) (fun u hu ↦ ⟨hS_simple u hu.1, hu.2⟩)).toFinset
  have hF_mem : ∀ n u, u ∈ F n ↔ u ∈ S ∧ u.rels.length = n := fun n u ↦ by simp [F]
  let step : (n : ℕ) → (prev : { T : ConsistencyModel // T ⊆ S ∧ ModelEquiv O T C }) →
      { p : ConsistencyModel × Finset VisibilityFormula //
        p.1 ⊆ S ∧ ModelEquiv O p.1 C ∧
        (p.2 : Set VisibilityFormula) ⊆ F n ∧
        p.1 = (prev.val \ (F n : Set VisibilityFormula)) ∪ (p.2 : Set VisibilityFormula) ∧
        p.1 = (p.1 \ (F n : Set VisibilityFormula)) ∪ (p.2 : Set VisibilityFormula) ∧
        ∀ M : Finset VisibilityFormula, M ⊆ F n →
          ModelEquiv O ((p.1 \ (F n : Set VisibilityFormula)) ∪ (M : Set VisibilityFormula)) C →
          p.2.card ≤ M.card } := by
    intro n ⟨T, hTS, hTeq⟩
    let cands : Finset (Finset VisibilityFormula) :=
      (F n).powerset.filter (fun M ↦
        ModelEquiv O ((T \ (F n : Set VisibilityFormula)) ∪ (M : Set VisibilityFormula)) C)
    have hne : cands.Nonempty := by
      let M₀ : Finset VisibilityFormula := (F n).filter (· ∈ T)
      refine ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩⟩
      have hEq : (T \ (F n : Set VisibilityFormula)) ∪ (M₀ : Set VisibilityFormula) = T := by
        ext u
        simp only [Set.mem_union, Set.mem_sdiff, Finset.mem_coe, M₀, Finset.mem_filter]
        tauto
      rw [hEq]
      exact hTeq
    have hmin := Finset.exists_min_image cands Finset.card hne
    let M : Finset VisibilityFormula := hmin.choose
    have hMcand : M ∈ cands := hmin.choose_spec.1
    have hMmin : ∀ M' ∈ cands, M.card ≤ M'.card := hmin.choose_spec.2
    have hMF : M ⊆ F n := Finset.mem_powerset.mp (Finset.mem_filter.mp hMcand).1
    have hMeq :
        ModelEquiv O ((T \ (F n : Set VisibilityFormula)) ∪ (M : Set VisibilityFormula)) C :=
      (Finset.mem_filter.mp hMcand).2
    let T' : ConsistencyModel := (T \ (F n : Set VisibilityFormula)) ∪ (M : Set VisibilityFormula)
    have hT'diff : T' \ (F n : Set VisibilityFormula) = T \ (F n : Set VisibilityFormula) := by
      ext u
      simp only [T', Set.mem_sdiff, Set.mem_union, Finset.mem_coe]
      constructor
      · rintro ⟨h1 | h2, hn⟩
        · exact h1
        · exact (hn (hMF h2)).elim
      · intro h
        exact ⟨Or.inl h, h.2⟩
    refine ⟨(T', M), ?_, hMeq, by exact_mod_cast hMF, rfl, ?_, ?_⟩
    · rintro u (h1 | h2)
      · exact hTS h1.1
      · exact ((hF_mem n u).mp (hMF h2)).1
    · rw [hT'diff]
    · intro M' hM'F hM'eq
      rw [hT'diff] at hM'eq
      exact hMmin M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'F, hM'eq⟩)
  let seq : ℕ → { T : ConsistencyModel // T ⊆ S ∧ ModelEquiv O T C } :=
    Nat.rec ⟨S, Set.Subset.refl S, hS_equiv⟩
      (fun n prev ↦
        let res := step n prev
        ⟨res.val.1, res.property.1, res.property.2.1⟩)
  let T : ℕ → ConsistencyModel := fun n ↦ (seq n).val
  have hT_zero : T 0 = S := rfl
  have hT_sub : ∀ n, T n ⊆ S := fun n ↦ (seq n).property.1
  have hT_equiv : ∀ n, ModelEquiv O (T n) C := fun n ↦ (seq n).property.2
  have hT_step_eq : ∀ n, T (n + 1) = (T n \ (F n : Set VisibilityFormula)) ∪
      ((step n (seq n)).val.2 : Set VisibilityFormula) :=
    fun n ↦ (step n (seq n)).property.2.2.2.1
  have hT_step_diff : ∀ n u, u.rels.length ≠ n → (u ∈ T (n + 1) ↔ u ∈ T n) := by
    intro n u hne
    have hnotF : u ∉ F n := fun h ↦ hne ((hF_mem n u).mp h).2
    have hMsub : ((step n (seq n)).val.2 : Set VisibilityFormula) ⊆ F n :=
      (step n (seq n)).property.2.2.1
    rw [hT_step_eq n]
    simp only [Set.mem_union, Set.mem_sdiff, Finset.mem_coe]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact (hnotF (hMsub h2)).elim
    · intro h
      exact Or.inl ⟨h, hnotF⟩
  have hT_stable : ∀ m n u, u.rels.length < m → m ≤ n → (u ∈ T n ↔ u ∈ T m) := by
    intro m n u hlt hle
    induction n with
    | zero =>
      have hm : m = 0 := by omega
      subst hm; exact Iff.rfl
    | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk; exact Iff.rfl
      · exact (hT_step_diff k u (by omega)).trans (ih (by omega))
  let N : ConsistencyModel := { u | u ∈ T (u.rels.length + 1) }
  have hN_agree : ∀ L u, u.rels.length < L → (u ∈ N ↔ u ∈ T L) :=
    fun L u hlt ↦ (hT_stable (u.rels.length + 1) L u (Nat.lt_succ_self _) hlt).symm
  have hN_sub_S : N ⊆ S := fun u hu ↦ hT_sub (u.rels.length + 1) hu
  have hT_init_F : ∀ m n, m ≤ n → (F n : Set VisibilityFormula) ⊆ T m := by
    intro m n hle
    induction m with
    | zero =>
      intro u hu
      rw [hT_zero]
      exact ((hF_mem n u).mp hu).1
    | succ k ih =>
      intro u hu
      have hlen := ((hF_mem n u).mp hu).2
      exact (hT_step_diff k u (by omega)).mpr (ih (by omega) hu)
  have hT_antitone : ∀ m n, m ≤ n → T n ⊆ T m := by
    intro m n hle
    induction n with
    | zero =>
      have hm : m = 0 := by omega
      subst hm; exact Set.Subset.refl _
    | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk; exact Set.Subset.refl _
      · intro u hu
        apply ih (by omega)
        by_cases hlen : u.rels.length = k
        · have hMsub : ((step k (seq k)).val.2 : Set VisibilityFormula) ⊆ F k :=
            (step k (seq k)).property.2.2.1
          rw [hT_step_eq k] at hu
          rcases hu with ⟨h1, _⟩ | h2
          · exact h1
          · exact hT_init_F k k le_rfl (hMsub h2)
        · exact (hT_step_diff k u hlen).mp hu
  have hN_sub_Tn : ∀ n, N ⊆ T n := by
    intro n u hu
    by_cases hlt : u.rels.length < n
    · exact (hN_agree n u hlt).mp hu
    · exact hT_antitone n (u.rels.length + 1) (by omega) hu
  have hN_equiv : ModelEquiv O N C := by
    intro ξ
    let L := ξ.events_finite.toFinset.card
    have hctxt : ∀ x e, ConsistencyModel.ctxtSet N ξ x e =
        ConsistencyModel.ctxtSet (T L) ξ x e := by
      intro x e
      ext w
      simp only [ConsistencyModel.mem_ctxtSet_iff]
      constructor
      · rintro ⟨hw, hinit | ⟨u, huN, hholds⟩⟩
        · exact ⟨hw, Or.inl hinit⟩
        · have hlt : u.rels.length < L := by
            simpa [VisibilityFormula.len_eq] using VisibilityFormula.len_lt_card_of_holds hholds
          exact ⟨hw, Or.inr ⟨u, (hN_agree L u hlt).mp huN, hholds⟩⟩
      · rintro ⟨hw, hinit | ⟨u, huT, hholds⟩⟩
        · exact ⟨hw, Or.inl hinit⟩
        · have hlt : u.rels.length < L := by
            simpa [VisibilityFormula.len_eq] using VisibilityFormula.len_lt_card_of_holds hholds
          exact ⟨hw, Or.inr ⟨u, (hN_agree L u hlt).mpr huT, hholds⟩⟩
    have hEq : IsValidExec N O ξ ↔ IsValidExec (T L) O ξ := by
      have hctxt' : ∀ x e, ConsistencyModel.ctxt N ξ x e = ConsistencyModel.ctxt (T L) ξ x e :=
        fun x e ↦ ConsistencyModel.ctxt_eq_of_ctxtSet_eq (hctxt x e)
      simp only [IsValidExec, hctxt']
    exact hEq.trans (hT_equiv L ξ)
  refine ⟨N, ⟨⟨fun u hu ↦ ⟨hS_basic u (hN_sub_S hu), hS_simple u (hN_sub_S hu)⟩, ?_⟩, hN_equiv⟩,
    ?_⟩
  · intro u huN hVac
    have huS : u ∈ S := hN_sub_S huN
    let n := u.rels.length
    let res := step n (seq n)
    let M := res.val.2
    have hT_eq : T (n + 1) = (T (n + 1) \ (F n : Set VisibilityFormula)) ∪
        (M : Set VisibilityFormula) := res.property.2.2.2.2.1
    have huF : u ∈ F n := (hF_mem n u).mpr ⟨huS, rfl⟩
    have huM : u ∈ M := by
      have hu_in_Tn1 : u ∈ T (n + 1) := huN
      rw [hT_eq] at hu_in_Tn1
      rcases hu_in_Tn1 with ⟨_, hnotF⟩ | hM
      · exact (hnotF huF).elim
      · exact hM
    have hMsub : M ⊆ F n := by exact_mod_cast res.property.2.2.1
    have hEq1 : ModelEquiv O (N \ {u}) C := modelEquiv_trans (modelEquiv_symm hVac) hN_equiv
    have hWr1 : WrCovered O (N \ {u}) := hWrInv _ hEq1
    let M' : Finset VisibilityFormula := M.erase u
    have hM'sub : M' ⊆ F n := (Finset.erase_subset u M).trans hMsub
    let B : ConsistencyModel :=
      (T (n + 1) \ (F n : Set VisibilityFormula)) ∪ (M' : Set VisibilityFormula)
    have hAB : N \ {u} ⊆ B := by
      rintro v ⟨hvN, hvne⟩
      have hvT : v ∈ T (n + 1) := hN_sub_Tn (n + 1) hvN
      by_cases hvF : v ∈ F n
      · right
        rw [Finset.coe_erase]
        have hvM : v ∈ M := by
          rw [hT_eq] at hvT
          rcases hvT with ⟨_, hn⟩ | hM
          · exact (hn hvF).elim
          · exact hM
        exact ⟨hvM, hvne⟩
      · exact Or.inl ⟨hvT, hvF⟩
    have hBC : B ⊆ T (n + 1) := by
      rintro v (⟨hvT, _⟩ | hvM')
      · exact hvT
      · rw [Finset.coe_erase] at hvM'
        rw [hT_eq]
        exact Or.inr hvM'.1
    have hBeq : ModelEquiv O B C :=
      modelEquiv_trans (modelEquiv_sandwich hAB hBC
        (modelEquiv_trans hEq1 (modelEquiv_symm (hT_equiv (n + 1)))) hWr1) (hT_equiv (n + 1))
    have hle : M.card ≤ M'.card := res.property.2.2.2.2.2 M' hM'sub hBeq
    have hlt : M'.card < M.card := Finset.card_erase_lt_of_mem huM
    omega
  · intro haf u huN
    have huS : u ∈ S := hN_sub_S huN
    obtain ⟨w, hwC, hwu⟩ := ConsistencyModel.mem_unfoldAll_iff.mp huS
    exact VisibilityFormula.isArbitrationFree_of_mem_unfoldSimple (haf w hwC) hwu

end OpSpec

end Papers.arxiv_2510_21304

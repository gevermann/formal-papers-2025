module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Adams, Jean-Philippe Bernardy,
   Lorenzo Perticone, Jeremy Pope, "A Graded Modal Type Theory for Pulse Schedules",
   arXiv:2510.03130, https://arxiv.org/abs/2510.03130. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Syntax.HasSubstitution
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Syntax, Typing, and Substitution for Pulse Schedule Type Theory (PSTT)

This module formalizes the syntax, typing rules, free-variable linearity, qubit conservation,
and substitution metatheory of PSTT from Section 2 of *A Graded Modal Type Theory for Pulse
Schedules* (`arXiv:2510.03130`).

## Main definitions

- `QuantumChip`: specification of a quantum chip (finite set of qubits and set of gates with
  nonempty tuples of distinct qubits and natural-number durations).
- `Ty`, `Ctx`, `Term`: types, graded typing contexts, and locally nameless terms of PSTT.
- `Deriv`, `HasType`: typing derivations and typing judgements `Γ ⊢ t : A` (Figure 1).
- `Term.subst`: capture-avoiding substitution `t[x := s]` (`Cslib.HasSubstitution`).

## Main results

- `HasType.fvMultiset_eq_ctxVars`: Proposition 1 (`main.tex:247-249`) — if `Γ ⊢ t : A`, the
  free variables of `t` are exactly the variables of `Γ`, each occurring free exactly once.
- `HasType.subst` and `HasType.subst_mid`: Proposition 2 (`main.tex:255-262`) — admissibility
  of graded substitution.
-/

public section

namespace Papers.arxiv_2510_03130

universe u

/-- A quantum chip specification (Section 2, `main.tex:55-59`): a finite set of qubit labels `Q`
and a set of gates `G`, each acting on a nonempty finite tuple of distinct qubits with a
natural-number duration (in nanoseconds). -/
structure QuantumChip : Type (u + 1) where
  /-- The type of qubit labels. -/
  Q : Type u
  /-- Finiteness of the set of qubits. -/
  [fintypeQ : Fintype Q]
  /-- Decidable equality on qubits. -/
  [decEqQ : DecidableEq Q]
  /-- The type of native gates. -/
  G : Type u
  /-- Decidable equality on gates. -/
  [decEqG : DecidableEq G]
  /-- Number of qubits each gate acts on. -/
  arity : G → ℕ
  /-- Every gate acts on at least one qubit (`q₁, ..., qₙ` with `n ≥ 1`). -/
  arity_pos : ∀ g, 0 < arity g
  /-- The tuple of distinct qubits each gate acts on. -/
  qubits : ∀ g, Fin (arity g) → Q
  /-- The qubits acted on by a gate are pairwise distinct. -/
  qubits_injective : ∀ g, Function.Injective (qubits g)
  /-- The duration of each gate in nanoseconds. -/
  duration : G → ℕ

/-- Finiteness instance on the qubits of a quantum chip. -/
instance instFintypeQuantumChipQ (chip : QuantumChip.{u}) : Fintype chip.Q :=
  chip.fintypeQ

/-- Decidable equality instance on the qubits of a quantum chip. -/
instance instDecidableEqQuantumChipQ (chip : QuantumChip.{u}) : DecidableEq chip.Q :=
  chip.decEqQ

/-- Decidable equality instance on the native gates of a quantum chip. -/
instance instDecidableEqQuantumChipG (chip : QuantumChip.{u}) : DecidableEq chip.G :=
  chip.decEqG

variable {chip : QuantumChip.{u}}

/-- Free variable identifiers (countably infinite, with computable `freshVar`). -/
public abbrev Var : Type := ℕ

/-- Computable fresh variable generator avoiding a finite set of variables. -/
@[expose] public def freshVar (s : Finset Var) : Var :=
  s.sum id + 1

lemma freshVar_notMem (s : Finset Var) : freshVar s ∉ s := by
  intro h
  have hle : s.sum id + 1 ≤ s.sum id :=
    Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) h
  exact Nat.not_succ_le_self (s.sum id) hle

@[gcongr]
lemma freshVar_mono {s t : Finset Var} (h : s ⊆ t) : freshVar s ≤ freshVar t :=
  Nat.add_le_add_right (Finset.sum_le_sum_of_subset h) 1

/-- Types of PSTT (`main.tex:73`): `1 | q | A ⊗ B | ⊞ d A`. -/
inductive Ty (chip : QuantumChip.{u}) : Type u
  | unit : Ty chip
  | qubit : chip.Q → Ty chip
  | tensor : Ty chip → Ty chip → Ty chip
  | box : ℤ → Ty chip → Ty chip

/-- Decidable equality on PSTT types. -/
def tyDecEq : DecidableEq (Ty chip)
  | .unit, .unit => isTrue rfl
  | .qubit q₁, .qubit q₂ =>
    if h : q₁ = q₂ then isTrue (congrArg Ty.qubit h)
    else isFalse fun heq ↦ h (by injection heq)
  | .tensor a₁ a₂, .tensor b₁ b₂ =>
    match tyDecEq a₁ b₁, tyDecEq a₂ b₂ with
    | isTrue h₁, isTrue h₂ => isTrue (by rw [h₁, h₂])
    | isFalse h, _ => isFalse fun heq ↦ h (by injection heq)
    | _, isFalse h => isFalse fun heq ↦ h (by injection heq)
  | .box d₁ a, .box d₂ b =>
    if hd : d₁ = d₂ then
      match tyDecEq a b with
      | isTrue ha => isTrue (by rw [hd, ha])
      | isFalse ha => isFalse fun heq ↦ ha (by injection heq)
    else isFalse fun heq ↦ hd (by injection heq)
  | .unit, .qubit _ | .unit, .tensor _ _ | .unit, .box _ _
  | .qubit _, .unit | .qubit _, .tensor _ _ | .qubit _, .box _ _
  | .tensor _ _, .unit | .tensor _ _, .qubit _ | .tensor _ _, .box _ _
  | .box _ _, .unit | .box _ _, .qubit _ | .box _ _, .tensor _ _ =>
    isFalse (by rintro ⟨⟩)

instance : DecidableEq (Ty chip) := tyDecEq

/-- Right-associated tensor product of a list of types, preserving singletons as themselves. -/
@[expose] public def tensorTyList : List (Ty chip) → Ty chip
  | [] => .unit
  | [A] => A
  | A :: B :: rest => .tensor A (tensorTyList (B :: rest))

@[simp] lemma tensorTyList_nil : tensorTyList ([] : List (Ty chip)) = .unit := rfl

@[simp] lemma tensorTyList_singleton (A : Ty chip) : tensorTyList [A] = A := rfl

@[simp] lemma tensorTyList_cons₂ (A B : Ty chip) (rest : List (Ty chip)) :
    tensorTyList (A :: B :: rest) = .tensor A (tensorTyList (B :: rest)) := rfl

/-- Output type `q₁ ⊗ ⋯ ⊗ qₙ` of a gate `g`. -/
@[expose] public def gateOutTy (g : chip.G) : Ty chip :=
  tensorTyList (List.ofFn fun i ↦ .qubit (chip.qubits g i))

lemma gateOutTy_eq_tensorTyList (g : chip.G) :
    gateOutTy g = tensorTyList (List.ofFn fun i ↦ .qubit (chip.qubits g i)) := rfl

/-- Multiset of qubit occurrences in a type. -/
@[expose] public def tyQubits : Ty chip → Multiset chip.Q
  | .unit => 0
  | .qubit q => {q}
  | .tensor A B => tyQubits A + tyQubits B
  | .box _ A => tyQubits A

@[simp] lemma tyQubits_unit : tyQubits (.unit : Ty chip) = 0 := rfl

@[simp] lemma tyQubits_qubit (q : chip.Q) : tyQubits (.qubit q : Ty chip) = {q} := rfl

@[simp] lemma tyQubits_tensor (A B : Ty chip) :
    tyQubits (.tensor A B) = tyQubits A + tyQubits B := rfl

@[simp] lemma tyQubits_box (d : ℤ) (A : Ty chip) : tyQubits (.box d A) = tyQubits A := rfl

/-- A type is unit-like if it contains no qubit atoms. -/
@[expose] public def IsUnitLike (A : Ty chip) : Prop :=
  tyQubits A = 0

lemma isUnitLike_iff {A : Ty chip} : IsUnitLike A ↔ tyQubits A = 0 := Iff.rfl

lemma isUnitLike_unit : IsUnitLike (.unit : Ty chip) := rfl

lemma not_isUnitLike_qubit (q : chip.Q) : ¬ IsUnitLike (.qubit q : Ty chip) := by
  simp [IsUnitLike, tyQubits]

lemma isUnitLike_tensor_iff {A B : Ty chip} :
    IsUnitLike (.tensor A B) ↔ IsUnitLike A ∧ IsUnitLike B := by
  simp [IsUnitLike, tyQubits, Multiset.eq_zero_iff_forall_notMem]

lemma isUnitLike_box_iff {d : ℤ} {A : Ty chip} :
    IsUnitLike (.box d A) ↔ IsUnitLike A := by
  simp [IsUnitLike, tyQubits]

lemma tyQubits_tensorTyList (As : List (Ty chip)) :
    tyQubits (tensorTyList As) = (As.map tyQubits).sum := by
  induction As with
  | nil => rfl
  | cons A rest ih =>
    cases rest with
    | nil => simp [tensorTyList]
    | cons B rest' =>
      simp only [tensorTyList, tyQubits, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

private lemma map_singleton_sum {α : Type*} (l : List α) :
    (l.map fun a ↦ ({a} : Multiset α)).sum = (l : Multiset α) := by
  induction l with
  | nil => simp
  | cons a l' ih => simp [ih]

lemma tyQubits_gateOutTy (g : chip.G) :
    tyQubits (gateOutTy g) = (List.ofFn fun i ↦ chip.qubits g i : Multiset chip.Q) := by
  rw [gateOutTy, tyQubits_tensorTyList]
  have h : (List.ofFn fun i ↦ (Ty.qubit (chip.qubits g i) : Ty chip)).map tyQubits =
      (List.ofFn fun i ↦ chip.qubits g i).map fun q ↦ ({q} : Multiset chip.Q) := by
    rw [List.map_ofFn, List.map_ofFn]
    rfl
  rw [h, map_singleton_sum]

lemma gateOutTy_not_isUnitLike (g : chip.G) : ¬ IsUnitLike (gateOutTy g) := by
  rw [IsUnitLike, tyQubits_gateOutTy]
  intro h
  have hmem : chip.qubits g ⟨0, chip.arity_pos g⟩ ∈
      (List.ofFn fun i ↦ chip.qubits g i : Multiset chip.Q) := by
    rw [Multiset.mem_coe, List.mem_ofFn]
    exact ⟨⟨0, chip.arity_pos g⟩, rfl⟩
  rw [h] at hmem
  exact Multiset.notMem_zero _ hmem

/-- A single graded variable binding `x :^d A`. -/
public abbrev CtxEntry (chip : QuantumChip.{u}) : Type u :=
  Var × ℤ × Ty chip

/-- A graded typing context `Γ` (`main.tex:74`). -/
public abbrev Ctx (chip : QuantumChip.{u}) : Type u :=
  List (CtxEntry chip)

/-- The list of variable names declared in a context. -/
@[expose] public def ctxVars (Γ : Ctx chip) : List Var :=
  Γ.map Prod.fst

/-- The finite set of variable names declared in a context. -/
@[expose] public def ctxVarSet (Γ : Ctx chip) : Finset Var :=
  (ctxVars Γ).toFinset

/-- A context is well-formed (disjoint variable names) when its variables are pairwise distinct. -/
@[expose] public def CtxValid (Γ : Ctx chip) : Prop :=
  (ctxVars Γ).Nodup

/-- Shift every grade in context `Γ` by `d` (`d + Γ` in `main.tex:81`). -/
@[expose] public def shiftCtx (d : ℤ) (Γ : Ctx chip) : Ctx chip :=
  Γ.map fun (x, e, A) ↦ (x, d + e, A)

/-- Rename every variable in a context via `σ : Var → Var`. -/
@[expose] public def renameCtx (σ : Var → Var) (Γ : Ctx chip) : Ctx chip :=
  Γ.map fun (x, e, A) ↦ (σ x, e, A)

/-- Multiset of qubit occurrences across all types in a context. -/
@[expose] public def ctxQubits (Γ : Ctx chip) : Multiset chip.Q :=
  (Γ.map fun e ↦ tyQubits e.2.2).sum

/-- Flatten a family of contexts indexed by `Fin n`. -/
@[expose] public def concatCtx {n : ℕ} (Γs : Fin n → Ctx chip) : Ctx chip :=
  (List.ofFn Γs).flatten

@[simp]
lemma ctxVars_nil : ctxVars ([] : Ctx chip) = [] := rfl

@[simp]
lemma ctxVars_cons (x : Var) (d : ℤ) (A : Ty chip) (Γ : Ctx chip) :
    ctxVars ((x, d, A) :: Γ) = x :: ctxVars Γ := rfl

@[simp]
lemma ctxVars_append (Γ Δ : Ctx chip) : ctxVars (Γ ++ Δ) = ctxVars Γ ++ ctxVars Δ :=
  List.map_append

lemma ctxVars_eq_map (Γ : Ctx chip) : ctxVars Γ = Γ.map Prod.fst := rfl

@[simp]
lemma ctxVars_shiftCtx (d : ℤ) (Γ : Ctx chip) : ctxVars (shiftCtx d Γ) = ctxVars Γ := by
  simp [ctxVars, shiftCtx]

@[simp]
lemma ctxVars_renameCtx (σ : Var → Var) (Γ : Ctx chip) :
    ctxVars (renameCtx σ Γ) = (ctxVars Γ).map σ := by
  simp [ctxVars, renameCtx, Function.comp_def]

@[simp]
lemma ctxVarSet_nil : ctxVarSet ([] : Ctx chip) = ∅ := rfl

@[simp]
lemma ctxVarSet_cons (x : Var) (d : ℤ) (A : Ty chip) (Γ : Ctx chip) :
    ctxVarSet ((x, d, A) :: Γ) = insert x (ctxVarSet Γ) := List.toFinset_cons

@[simp]
lemma ctxVarSet_append (Γ Δ : Ctx chip) :
    ctxVarSet (Γ ++ Δ) = ctxVarSet Γ ∪ ctxVarSet Δ := by
  simp [ctxVarSet]

lemma ctxVarSet_eq_toFinset (Γ : Ctx chip) : ctxVarSet Γ = (ctxVars Γ).toFinset := rfl

@[simp]
lemma ctxVarSet_shiftCtx (d : ℤ) (Γ : Ctx chip) : ctxVarSet (shiftCtx d Γ) = ctxVarSet Γ := by
  simp [ctxVarSet]

@[simp]
lemma mem_ctxVarSet_iff {x : Var} {Γ : Ctx chip} : x ∈ ctxVarSet Γ ↔ x ∈ ctxVars Γ := by
  simp [ctxVarSet]

@[simp]
lemma shiftCtx_nil (d : ℤ) : shiftCtx d ([] : Ctx chip) = [] := rfl

@[simp]
lemma shiftCtx_cons (d : ℤ) (x : Var) (e : ℤ) (A : Ty chip) (Γ : Ctx chip) :
    shiftCtx d ((x, e, A) :: Γ) = (x, d + e, A) :: shiftCtx d Γ := rfl

@[simp]
lemma shiftCtx_append (d : ℤ) (Γ Δ : Ctx chip) :
    shiftCtx d (Γ ++ Δ) = shiftCtx d Γ ++ shiftCtx d Δ :=
  List.map_append

@[simp]
lemma shiftCtx_zero (Γ : Ctx chip) : shiftCtx 0 Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons p Γ _ =>
    rcases p with ⟨x, e, A⟩
    simp [shiftCtx]

lemma shiftCtx_add (c d : ℤ) (Γ : Ctx chip) :
    shiftCtx c (shiftCtx d Γ) = shiftCtx (c + d) Γ := by
  induction Γ with
  | nil => rfl
  | cons p Γ _ =>
    rcases p with ⟨x, e, A⟩
    simp [shiftCtx, add_assoc]

lemma shiftCtx_concatCtx {n : ℕ} (d : ℤ) (Γs : Fin n → Ctx chip) :
    shiftCtx d (concatCtx Γs) = concatCtx (fun i ↦ shiftCtx d (Γs i)) := by
  simp [shiftCtx, concatCtx, List.map_flatten, List.map_ofFn, Function.comp_def]

@[simp]
lemma length_shiftCtx (d : ℤ) (Γ : Ctx chip) : (shiftCtx d Γ).length = Γ.length :=
  List.length_map _

lemma shiftCtx_take (d : ℤ) (n : ℕ) (Γ : Ctx chip) :
    shiftCtx d (Γ.take n) = (shiftCtx d Γ).take n :=
  List.map_take ..

lemma shiftCtx_drop (d : ℤ) (n : ℕ) (Γ : Ctx chip) :
    shiftCtx d (Γ.drop n) = (shiftCtx d Γ).drop n :=
  List.map_drop ..

lemma nodup_shiftCtx {d : ℤ} {Γ : Ctx chip} (h : Γ.Nodup) : (shiftCtx d Γ).Nodup :=
  h.map fun ⟨x₁, c₁, A₁⟩ ⟨x₂, c₂, A₂⟩ heq ↦ by
    rcases Prod.mk.inj heq with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨hc, rfl⟩
    exact congrArg (fun k ↦ (x₁, k, A₁)) (add_left_cancel hc)

lemma nodup_renameCtx {σ : Var → Var} (hσ : Function.Injective σ) {Γ : Ctx chip} (h : Γ.Nodup) :
    (renameCtx σ Γ).Nodup :=
  h.map fun ⟨x₁, c₁, A₁⟩ ⟨x₂, c₂, A₂⟩ heq ↦ by
    rcases Prod.mk.inj heq with ⟨hx, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact congrArg (fun y ↦ (y, c₁, A₁)) (hσ hx)

@[simp]
lemma renameCtx_nil (σ : Var → Var) : renameCtx σ ([] : Ctx chip) = [] := rfl

@[simp]
lemma renameCtx_cons (σ : Var → Var) (x : Var) (d : ℤ) (A : Ty chip) (Γ : Ctx chip) :
    renameCtx σ ((x, d, A) :: Γ) = (σ x, d, A) :: renameCtx σ Γ := rfl

@[simp]
lemma renameCtx_append (σ : Var → Var) (Γ Δ : Ctx chip) :
    renameCtx σ (Γ ++ Δ) = renameCtx σ Γ ++ renameCtx σ Δ :=
  List.map_append

lemma renameCtx_shiftCtx (σ : Var → Var) (d : ℤ) (Γ : Ctx chip) :
    renameCtx σ (shiftCtx d Γ) = shiftCtx d (renameCtx σ Γ) := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih => rcases p with ⟨x, e, A⟩; simp [ih]

lemma renameCtx_concatCtx {n : ℕ} (σ : Var → Var) (Γs : Fin n → Ctx chip) :
    renameCtx σ (concatCtx Γs) = concatCtx (fun i ↦ renameCtx σ (Γs i)) := by
  simp [renameCtx, concatCtx, List.map_flatten, List.map_ofFn, Function.comp_def]

lemma renameCtx_eq_self {σ : Var → Var} {Γ : Ctx chip} (h : ∀ x ∈ ctxVars Γ, σ x = x) :
    renameCtx σ Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons p Γ ih =>
    rcases p with ⟨x, d, A⟩
    simp only [renameCtx_cons, List.cons.injEq, Prod.mk.injEq, and_true]
    exact ⟨h x (by simp), ih fun y hy ↦ h y (by simp [hy])⟩

@[simp]
lemma ctxQubits_nil : ctxQubits ([] : Ctx chip) = 0 := rfl

@[simp]
lemma ctxQubits_cons (x : Var) (d : ℤ) (A : Ty chip) (Γ : Ctx chip) :
    ctxQubits ((x, d, A) :: Γ) = tyQubits A + ctxQubits Γ := rfl

@[simp]
lemma ctxQubits_append (Γ Δ : Ctx chip) : ctxQubits (Γ ++ Δ) = ctxQubits Γ + ctxQubits Δ := by
  simp [ctxQubits]

@[simp]
lemma ctxQubits_shiftCtx (d : ℤ) (Γ : Ctx chip) : ctxQubits (shiftCtx d Γ) = ctxQubits Γ := by
  simp [ctxQubits, shiftCtx, Function.comp_def]

lemma ctxQubits_of_perm {Γ Δ : Ctx chip} (h : Γ.Perm Δ) : ctxQubits Γ = ctxQubits Δ :=
  (h.map fun e : CtxEntry chip ↦ tyQubits e.2.2).sum_eq

@[simp]
lemma ctxValid_nil : CtxValid ([] : Ctx chip) := List.nodup_nil

lemma ctxValid_singleton (x : Var) (d : ℤ) (A : Ty chip) :
    CtxValid [(x, d, A)] := List.nodup_singleton x

lemma ctxValid_iff_nodup {Γ : Ctx chip} : CtxValid Γ ↔ (ctxVars Γ).Nodup := Iff.rfl

lemma ctxValid_shiftCtx_iff (d : ℤ) (Γ : Ctx chip) : CtxValid (shiftCtx d Γ) ↔ CtxValid Γ := by
  simp [CtxValid]

lemma ctxValid_of_perm {Γ Δ : Ctx chip} (h : Γ.Perm Δ) (hv : CtxValid Γ) : CtxValid Δ :=
  (h.map Prod.fst).nodup_iff.mp hv

lemma ctxValid_renameCtx_of_injective {σ : Var → Var} (hσ : Function.Injective σ)
    {Γ : Ctx chip} (hv : CtxValid Γ) : CtxValid (renameCtx σ Γ) := by
  rw [CtxValid, ctxVars_renameCtx]
  exact hv.map hσ

lemma ctxValid_cons_iff {x : Var} {d : ℤ} {A : Ty chip} {Γ : Ctx chip} :
    CtxValid ((x, d, A) :: Γ) ↔ x ∉ ctxVars Γ ∧ CtxValid Γ :=
  List.nodup_cons

lemma ctxValid_append_iff {Γ Δ : Ctx chip} :
    CtxValid (Γ ++ Δ) ↔ CtxValid Γ ∧ CtxValid Δ ∧ ∀ x ∈ ctxVars Γ, x ∉ ctxVars Δ := by
  rw [CtxValid, ctxVars_append, List.nodup_append]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x hx hy ↦ h3 x hx x hy rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun a ha b hb hab ↦ h3 a ha (hab ▸ hb)⟩

lemma ctxValid_append_left {Γ Δ : Ctx chip} (h : CtxValid (Γ ++ Δ)) : CtxValid Γ :=
  (ctxValid_append_iff.mp h).1

lemma ctxValid_append_right {Γ Δ : Ctx chip} (h : CtxValid (Γ ++ Δ)) : CtxValid Δ :=
  (ctxValid_append_iff.mp h).2.1

@[simp]
lemma concatCtx_zero (Γs : Fin 0 → Ctx chip) : concatCtx Γs = [] := rfl

@[simp]
lemma concatCtx_one (Γs : Fin 1 → Ctx chip) : concatCtx Γs = Γs 0 := by
  simp [concatCtx]

lemma concatCtx_succ {n : ℕ} (Γs : Fin (n + 1) → Ctx chip) :
    concatCtx Γs = Γs 0 ++ concatCtx (fun i ↦ Γs i.succ) := by
  simp [concatCtx, List.ofFn_succ]

lemma concatCtx_eq_flatten {n : ℕ} (Γs : Fin n → Ctx chip) :
    concatCtx Γs = (List.ofFn Γs).flatten := rfl

lemma mem_concatCtx_iff {n : ℕ} {Γs : Fin n → Ctx chip} {e : CtxEntry chip} :
    e ∈ concatCtx Γs ↔ ∃ i, e ∈ Γs i := by
  simp [concatCtx, List.mem_flatten, List.mem_ofFn]

lemma ctxVars_concatCtx {n : ℕ} (Γs : Fin n → Ctx chip) :
    ctxVars (concatCtx Γs) = (List.ofFn fun i ↦ ctxVars (Γs i)).flatten := by
  simp [ctxVars, concatCtx, List.map_flatten, List.map_ofFn, Function.comp_def]

lemma ctxVars_concatCtx_coe {n : ℕ} (Γs : Fin n → Ctx chip) :
    (ctxVars (concatCtx Γs) : Multiset Var) = ∑ i : Fin n, (ctxVars (Γs i) : Multiset Var) := by
  induction n with
  | zero => simp [concatCtx]
  | succ m ih =>
    simp only [concatCtx, List.ofFn_succ, List.flatten_cons, ctxVars_append,
      Fin.sum_univ_succ]
    rw [← Multiset.coe_add]
    congr 1
    exact ih fun i ↦ Γs i.succ

lemma ctxQubits_concatCtx {n : ℕ} (Γs : Fin n → Ctx chip) :
    ctxQubits (concatCtx Γs) = ∑ i : Fin n, ctxQubits (Γs i) := by
  induction n with
  | zero => simp [concatCtx]
  | succ m ih =>
    simp only [concatCtx, List.ofFn_succ, List.flatten_cons, ctxQubits_append, Fin.sum_univ_succ]
    congr 1
    exact ih fun i ↦ Γs i.succ

/-- Locally nameless terms of PSTT (`main.tex:75-76`). Free variables are named (`fvar x`) and
bound variables inside `letPair` (2 binders: indices `0`, `1`) and `letBox` (1 binder: index `0`)
use de Bruijn indices (`bvar k`), making α-equivalent terms syntactically identical. -/
inductive Term (chip : QuantumChip.{u}) : Type u
  | bvar : ℕ → Term chip
  | fvar : Var → Term chip
  | unit : Term chip
  | letUnit : Term chip → Term chip → Term chip
  | gate : (g : chip.G) → (Fin (chip.arity g) → Term chip) → Term chip
  | pair : Term chip → Term chip → Term chip
  | letPair : Term chip → Term chip → Term chip
  | box : ℤ → Term chip → Term chip
  | letBox : ℤ → Term chip → Term chip → Term chip

namespace Term

/-- Open bound variable index `k` with term `u`. -/
@[expose] public def openRec (k : ℕ) (u : Term chip) : Term chip → Term chip
  | .bvar i => if i = k then u else .bvar i
  | .fvar x => .fvar x
  | .unit => .unit
  | .letUnit s t => .letUnit (openRec k u s) (openRec k u t)
  | .gate g ts => .gate g (fun i ↦ openRec k u (ts i))
  | .pair s t => .pair (openRec k u s) (openRec k u t)
  | .letPair s t => .letPair (openRec k u s) (openRec (k + 2) u t)
  | .box d t => .box d (openRec k u t)
  | .letBox d s t => .letBox d (openRec k u s) (openRec (k + 1) u t)

/-- Close free variable `x` into bound variable index `k`. -/
@[expose] public def closeRec (k : ℕ) (x : Var) : Term chip → Term chip
  | .bvar i => .bvar i
  | .fvar y => if y = x then .bvar k else .fvar y
  | .unit => .unit
  | .letUnit s t => .letUnit (closeRec k x s) (closeRec k x t)
  | .gate g ts => .gate g (fun i ↦ closeRec k x (ts i))
  | .pair s t => .pair (closeRec k x s) (closeRec k x t)
  | .letPair s t => .letPair (closeRec k x s) (closeRec (k + 2) x t)
  | .box d t => .box d (closeRec k x t)
  | .letBox d s t => .letBox d (closeRec k x s) (closeRec (k + 1) x t)

/-- Open the single binder of `letBox` with term `u`. -/
@[expose] public def open1 (t u : Term chip) : Term chip :=
  openRec 0 u t

/-- Open the two binders `(0, 1)` of `letPair` with `(u₁, u₂)`. -/
@[expose] public def open2 (t u₁ u₂ : Term chip) : Term chip :=
  openRec 0 u₁ (openRec 1 u₂ t)

/-- Named-binder smart constructor for `let (x, y) = s in t`. -/
@[expose] public def mkLetPair (x y : Var) (s t : Term chip) : Term chip :=
  .letPair s (closeRec 1 y (closeRec 0 x t))

/-- Named-binder smart constructor for `let box d x = s in t`. -/
@[expose] public def mkLetBox (d : ℤ) (x : Var) (s t : Term chip) : Term chip :=
  .letBox d s (closeRec 0 x t)

/-- Multiset of free variable occurrences in a term (counting multiplicity). -/
@[expose] public def fvMultiset : Term chip → Multiset Var
  | .bvar _ => 0
  | .fvar x => {x}
  | .unit => 0
  | .letUnit s t => fvMultiset s + fvMultiset t
  | .gate _ ts => ∑ i, fvMultiset (ts i)
  | .pair s t => fvMultiset s + fvMultiset t
  | .letPair s t => fvMultiset s + fvMultiset t
  | .box _ t => fvMultiset t
  | .letBox _ s t => fvMultiset s + fvMultiset t

/-- Finite set of free variables in a term. -/
@[expose] public def fvSet : Term chip → Finset Var
  | .bvar _ => ∅
  | .fvar x => {x}
  | .unit => ∅
  | .letUnit s t => fvSet s ∪ fvSet t
  | .gate _ ts => Finset.univ.biUnion fun i ↦ fvSet (ts i)
  | .pair s t => fvSet s ∪ fvSet t
  | .letPair s t => fvSet s ∪ fvSet t
  | .box _ t => fvSet t
  | .letBox _ s t => fvSet s ∪ fvSet t

/-- Number of occurrences of bound variable index `k` in a term. -/
@[expose] public def bvarCount (k : ℕ) : Term chip → ℕ
  | .bvar i => if i = k then 1 else 0
  | .fvar _ => 0
  | .unit => 0
  | .letUnit s t => bvarCount k s + bvarCount k t
  | .gate _ ts => ∑ i, bvarCount k (ts i)
  | .pair s t => bvarCount k s + bvarCount k t
  | .letPair s t => bvarCount k s + bvarCount (k + 2) t
  | .box _ t => bvarCount k t
  | .letBox _ s t => bvarCount k s + bvarCount (k + 1) t

/-- Local closure at depth `k`: every `bvar i` satisfies `i < k`. -/
@[expose] public def LCAt (k : ℕ) : Term chip → Prop
  | .bvar i => i < k
  | .fvar _ => True
  | .unit => True
  | .letUnit s t => LCAt k s ∧ LCAt k t
  | .gate _ ts => ∀ i, LCAt k (ts i)
  | .pair s t => LCAt k s ∧ LCAt k t
  | .letPair s t => LCAt k s ∧ LCAt (k + 2) t
  | .box _ t => LCAt k t
  | .letBox _ s t => LCAt k s ∧ LCAt (k + 1) t

/-- A term is locally closed (`LCAt 0`, i.e., has no dangling bound variables). -/
@[expose] public def LC (t : Term chip) : Prop :=
  LCAt 0 t

/-- Capture-avoiding substitution `t[x := s]` of a term for a free variable. -/
@[expose] public def subst (t : Term chip) (x : Var) (s : Term chip) : Term chip :=
  match t with
  | .bvar i => .bvar i
  | .fvar y => if y = x then s else .fvar y
  | .unit => .unit
  | .letUnit t₁ t₂ => .letUnit (subst t₁ x s) (subst t₂ x s)
  | .gate g ts => .gate g (fun i ↦ subst (ts i) x s)
  | .pair t₁ t₂ => .pair (subst t₁ x s) (subst t₂ x s)
  | .letPair t₁ t₂ => .letPair (subst t₁ x s) (subst t₂ x s)
  | .box d t₁ => .box d (subst t₁ x s)
  | .letBox d t₁ t₂ => .letBox d (subst t₁ x s) (subst t₂ x s)

instance : Cslib.HasSubstitution (Term chip) Var (Term chip) where
  subst := Term.subst

/-- Apply a free-variable renaming `σ : Var → Var` to a term. -/
@[expose] public def rename (σ : Var → Var) : Term chip → Term chip
  | .bvar i => .bvar i
  | .fvar x => .fvar (σ x)
  | .unit => .unit
  | .letUnit s t => .letUnit (rename σ s) (rename σ t)
  | .gate g ts => .gate g (fun i ↦ rename σ (ts i))
  | .pair s t => .pair (rename σ s) (rename σ t)
  | .letPair s t => .letPair (rename σ s) (rename σ t)
  | .box d t => .box d (rename σ t)
  | .letBox d s t => .letBox d (rename σ s) (rename σ t)

@[simp] lemma openRec_bvar (k i : ℕ) (u : Term chip) :
    openRec k u (.bvar i) = if i = k then u else .bvar i := rfl
@[simp] lemma openRec_fvar (k : ℕ) (u : Term chip) (x : Var) :
    openRec k u (.fvar x) = .fvar x := rfl
@[simp] lemma openRec_unit (k : ℕ) (u : Term chip) : openRec k u .unit = .unit := rfl
@[simp] lemma openRec_letUnit (k : ℕ) (u s t : Term chip) :
    openRec k u (.letUnit s t) = .letUnit (openRec k u s) (openRec k u t) := rfl
@[simp] lemma openRec_gate (k : ℕ) (u : Term chip) (g : chip.G)
    (ts : Fin (chip.arity g) → Term chip) :
    openRec k u (.gate g ts) = .gate g (fun i ↦ openRec k u (ts i)) := rfl
@[simp] lemma openRec_pair (k : ℕ) (u s t : Term chip) :
    openRec k u (.pair s t) = .pair (openRec k u s) (openRec k u t) := rfl
@[simp] lemma openRec_letPair (k : ℕ) (u s t : Term chip) :
    openRec k u (.letPair s t) = .letPair (openRec k u s) (openRec (k + 2) u t) := rfl
@[simp] lemma openRec_box (k : ℕ) (u : Term chip) (d : ℤ) (t : Term chip) :
    openRec k u (.box d t) = .box d (openRec k u t) := rfl
@[simp] lemma openRec_letBox (k : ℕ) (u : Term chip) (d : ℤ) (s t : Term chip) :
    openRec k u (.letBox d s t) = .letBox d (openRec k u s) (openRec (k + 1) u t) := rfl

@[simp] lemma closeRec_bvar (k i : ℕ) (x : Var) :
    closeRec k x (.bvar i : Term chip) = .bvar i := rfl
@[simp] lemma closeRec_fvar (k : ℕ) (x y : Var) :
    closeRec k x (.fvar y : Term chip) = if y = x then .bvar k else .fvar y := rfl
@[simp] lemma closeRec_unit (k : ℕ) (x : Var) : closeRec k x (.unit : Term chip) = .unit := rfl
@[simp] lemma closeRec_letUnit (k : ℕ) (x : Var) (s t : Term chip) :
    closeRec k x (.letUnit s t) = .letUnit (closeRec k x s) (closeRec k x t) := rfl
@[simp] lemma closeRec_gate (k : ℕ) (x : Var) (g : chip.G) (ts : Fin (chip.arity g) → Term chip) :
    closeRec k x (.gate g ts) = .gate g (fun i ↦ closeRec k x (ts i)) := rfl
@[simp] lemma closeRec_pair (k : ℕ) (x : Var) (s t : Term chip) :
    closeRec k x (.pair s t) = .pair (closeRec k x s) (closeRec k x t) := rfl
@[simp] lemma closeRec_letPair (k : ℕ) (x : Var) (s t : Term chip) :
    closeRec k x (.letPair s t) = .letPair (closeRec k x s) (closeRec (k + 2) x t) := rfl
@[simp] lemma closeRec_box (k : ℕ) (x : Var) (d : ℤ) (t : Term chip) :
    closeRec k x (.box d t) = .box d (closeRec k x t) := rfl
@[simp] lemma closeRec_letBox (k : ℕ) (x : Var) (d : ℤ) (s t : Term chip) :
    closeRec k x (.letBox d s t) = .letBox d (closeRec k x s) (closeRec (k + 1) x t) := rfl

lemma open1_eq (t u : Term chip) : open1 t u = openRec 0 u t := rfl
lemma open2_eq (t u₁ u₂ : Term chip) : open2 t u₁ u₂ = openRec 0 u₁ (openRec 1 u₂ t) := rfl
lemma mkLetPair_eq (x y : Var) (s t : Term chip) :
    mkLetPair x y s t = .letPair s (closeRec 1 y (closeRec 0 x t)) := rfl
lemma mkLetBox_eq (d : ℤ) (x : Var) (s t : Term chip) :
    mkLetBox d x s t = .letBox d s (closeRec 0 x t) := rfl

@[simp] lemma fvMultiset_bvar (i : ℕ) : fvMultiset (.bvar i : Term chip) = 0 := rfl
@[simp] lemma fvMultiset_fvar (x : Var) : fvMultiset (.fvar x : Term chip) = {x} := rfl
@[simp] lemma fvMultiset_unit : fvMultiset (.unit : Term chip) = 0 := rfl
@[simp] lemma fvMultiset_letUnit (s t : Term chip) :
    fvMultiset (.letUnit s t) = fvMultiset s + fvMultiset t := rfl
@[simp] lemma fvMultiset_gate (g : chip.G) (ts : Fin (chip.arity g) → Term chip) :
    fvMultiset (.gate g ts) = ∑ i, fvMultiset (ts i) := rfl
@[simp] lemma fvMultiset_pair (s t : Term chip) :
    fvMultiset (.pair s t) = fvMultiset s + fvMultiset t := rfl
@[simp] lemma fvMultiset_letPair (s t : Term chip) :
    fvMultiset (.letPair s t) = fvMultiset s + fvMultiset t := rfl
@[simp] lemma fvMultiset_box (d : ℤ) (t : Term chip) :
    fvMultiset (.box d t) = fvMultiset t := rfl
@[simp] lemma fvMultiset_letBox (d : ℤ) (s t : Term chip) :
    fvMultiset (.letBox d s t) = fvMultiset s + fvMultiset t := rfl

@[simp] lemma fvSet_bvar (i : ℕ) : fvSet (.bvar i : Term chip) = ∅ := rfl
@[simp] lemma fvSet_fvar (x : Var) : fvSet (.fvar x : Term chip) = {x} := rfl
@[simp] lemma fvSet_unit : fvSet (.unit : Term chip) = ∅ := rfl
@[simp] lemma fvSet_letUnit (s t : Term chip) : fvSet (.letUnit s t) = fvSet s ∪ fvSet t := rfl
@[simp] lemma fvSet_gate (g : chip.G) (ts : Fin (chip.arity g) → Term chip) :
    fvSet (.gate g ts) = Finset.univ.biUnion fun i ↦ fvSet (ts i) := rfl
@[simp] lemma fvSet_pair (s t : Term chip) : fvSet (.pair s t) = fvSet s ∪ fvSet t := rfl
@[simp] lemma fvSet_letPair (s t : Term chip) : fvSet (.letPair s t) = fvSet s ∪ fvSet t := rfl
@[simp] lemma fvSet_box (d : ℤ) (t : Term chip) : fvSet (.box d t) = fvSet t := rfl
@[simp] lemma fvSet_letBox (d : ℤ) (s t : Term chip) :
    fvSet (.letBox d s t) = fvSet s ∪ fvSet t := rfl

@[simp] lemma subst_bvar (i : ℕ) (x : Var) (s : Term chip) :
    subst (.bvar i) x s = .bvar i := rfl
@[simp] lemma subst_fvar (y x : Var) (s : Term chip) :
    subst (.fvar y) x s = if y = x then s else .fvar y := rfl
@[simp] lemma subst_unit (x : Var) (s : Term chip) : subst .unit x s = .unit := rfl
@[simp] lemma subst_letUnit (t₁ t₂ : Term chip) (x : Var) (s : Term chip) :
    subst (.letUnit t₁ t₂) x s = .letUnit (subst t₁ x s) (subst t₂ x s) := rfl
@[simp] lemma subst_gate (g : chip.G) (ts : Fin (chip.arity g) → Term chip) (x : Var)
    (s : Term chip) :
    subst (.gate g ts) x s = .gate g (fun i ↦ subst (ts i) x s) := rfl
@[simp] lemma subst_pair (t₁ t₂ : Term chip) (x : Var) (s : Term chip) :
    subst (.pair t₁ t₂) x s = .pair (subst t₁ x s) (subst t₂ x s) := rfl
@[simp] lemma subst_letPair (t₁ t₂ : Term chip) (x : Var) (s : Term chip) :
    subst (.letPair t₁ t₂) x s = .letPair (subst t₁ x s) (subst t₂ x s) := rfl
@[simp] lemma subst_box (d : ℤ) (t₁ : Term chip) (x : Var) (s : Term chip) :
    subst (.box d t₁) x s = .box d (subst t₁ x s) := rfl
@[simp] lemma subst_letBox (d : ℤ) (t₁ t₂ : Term chip) (x : Var) (s : Term chip) :
    subst (.letBox d t₁ t₂) x s = .letBox d (subst t₁ x s) (subst t₂ x s) := rfl

@[simp] lemma rename_bvar (σ : Var → Var) (i : ℕ) :
    rename σ (.bvar i : Term chip) = .bvar i := rfl
@[simp] lemma rename_fvar (σ : Var → Var) (x : Var) :
    rename σ (.fvar x : Term chip) = .fvar (σ x) := rfl
@[simp] lemma rename_unit (σ : Var → Var) : rename σ (.unit : Term chip) = .unit := rfl
@[simp] lemma rename_letUnit (σ : Var → Var) (s t : Term chip) :
    rename σ (.letUnit s t) = .letUnit (rename σ s) (rename σ t) := rfl
@[simp] lemma rename_gate (σ : Var → Var) (g : chip.G) (ts : Fin (chip.arity g) → Term chip) :
    rename σ (.gate g ts) = .gate g (fun i ↦ rename σ (ts i)) := rfl
@[simp] lemma rename_pair (σ : Var → Var) (s t : Term chip) :
    rename σ (.pair s t) = .pair (rename σ s) (rename σ t) := rfl
@[simp] lemma rename_letPair (σ : Var → Var) (s t : Term chip) :
    rename σ (.letPair s t) = .letPair (rename σ s) (rename σ t) := rfl
@[simp] lemma rename_box (σ : Var → Var) (d : ℤ) (t : Term chip) :
    rename σ (.box d t) = .box d (rename σ t) := rfl
@[simp] lemma rename_letBox (σ : Var → Var) (d : ℤ) (s t : Term chip) :
    rename σ (.letBox d s t) = .letBox d (rename σ s) (rename σ t) := rfl

lemma mem_fvMultiset_iff {x : Var} {t : Term chip} : x ∈ fvMultiset t ↔ x ∈ fvSet t := by
  induction t with
  | bvar _ | unit => simp [fvMultiset, fvSet]
  | fvar y => simp [fvMultiset, fvSet]
  | letUnit _ _ ihs iht | pair _ _ ihs iht | letPair _ _ ihs iht | letBox _ _ _ ihs iht =>
    simp [fvMultiset, fvSet, ihs, iht]
  | gate g ts ih =>
    simp only [fvMultiset, fvSet, Finset.mem_biUnion, Finset.mem_univ, true_and]
    rw [Multiset.mem_sum]
    constructor
    · rintro ⟨i, _, hxi⟩
      exact ⟨i, (ih i).mp hxi⟩
    · rintro ⟨i, hxi⟩
      exact ⟨i, Finset.mem_univ i, (ih i).mpr hxi⟩
  | box _ _ iht => exact iht

lemma fvMultiset_openRec_fvar (k : ℕ) (x : Var) (t : Term chip) :
    fvMultiset (openRec k (.fvar x) t) = fvMultiset t + Multiset.replicate (bvarCount k t) x := by
  induction t generalizing k with
  | bvar i =>
    by_cases h : i = k <;> simp [openRec, fvMultiset, bvarCount, h]
  | fvar y => simp [openRec, fvMultiset, bvarCount]
  | unit => simp [openRec, fvMultiset, bvarCount]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ =>
    simp only [openRec, fvMultiset, bvarCount, ih₁, ih₂, Multiset.replicate_add]
    abel
  | gate g ts ih =>
    simp only [openRec, fvMultiset, bvarCount]
    have hsum : ∀ i, fvMultiset (openRec k (.fvar x) (ts i)) =
        fvMultiset (ts i) + Multiset.replicate (bvarCount k (ts i)) x := fun i ↦ ih i k
    simp only [hsum, Finset.sum_add_distrib]
    congr 1
    clear hsum ih
    induction (Finset.univ : Finset (Fin (chip.arity g))) using Finset.cons_induction with
    | empty => simp
    | cons a s ha ihs =>
      rw [Finset.sum_cons, Finset.sum_cons, ihs, Multiset.replicate_add]
  | letPair _ _ ih₁ ih₂ =>
    simp only [openRec, fvMultiset, bvarCount, ih₁, ih₂, Multiset.replicate_add]
    abel
  | box _ _ ih => exact ih k
  | letBox _ _ _ ih₁ ih₂ =>
    simp only [openRec, fvMultiset, bvarCount, ih₁, ih₂, Multiset.replicate_add]
    abel

lemma bvarCount_openRec_ne {k j : ℕ} (hkj : k ≠ j) (x : Var) (t : Term chip) :
    bvarCount k (openRec j (.fvar x) t) = bvarCount k t := by
  induction t generalizing k j with
  | bvar i =>
    by_cases hij : i = j
    · subst hij
      have hne : i ≠ k := Ne.symm hkj
      simp [openRec, bvarCount, hne]
    · simp [openRec, bvarCount, hij]
  | fvar _ | unit => rfl
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ => simp [openRec, bvarCount, ih₁ hkj, ih₂ hkj]
  | gate _ _ ih => simp [openRec, bvarCount, fun i ↦ ih i hkj]
  | letPair _ _ ih₁ ih₂ =>
    have h2 : k + 2 ≠ j + 2 := by omega
    simp [openRec, bvarCount, ih₁ hkj, ih₂ h2]
  | box _ _ ih => exact ih hkj
  | letBox _ _ _ ih₁ ih₂ =>
    have h1 : k + 1 ≠ j + 1 := by omega
    simp [openRec, bvarCount, ih₁ hkj, ih₂ h1]

lemma lcAt_mono {k m : ℕ} (hkm : k ≤ m) {t : Term chip} (h : LCAt k t) : LCAt m t := by
  induction t generalizing k m with
  | bvar i => exact lt_of_lt_of_le h hkm
  | fvar _ | unit => trivial
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ => exact ⟨ih₁ hkm h.1, ih₂ hkm h.2⟩
  | gate _ _ ih => exact fun i ↦ ih i hkm (h i)
  | letPair _ _ ih₁ ih₂ => exact ⟨ih₁ hkm h.1, ih₂ (Nat.add_le_add_right hkm 2) h.2⟩
  | box _ _ ih => exact ih hkm h
  | letBox _ _ _ ih₁ ih₂ => exact ⟨ih₁ hkm h.1, ih₂ (Nat.add_le_add_right hkm 1) h.2⟩

lemma openRec_eq_of_lcAt {k m : ℕ} (hkm : m ≤ k) {u t : Term chip} (ht : LCAt m t) :
    openRec k u t = t := by
  induction t generalizing k m with
  | bvar i =>
    have hne : i ≠ k := Nat.ne_of_lt (lt_of_lt_of_le ht hkm)
    simp [openRec, hne]
  | fvar _ | unit => rfl
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ =>
    simp [openRec, ih₁ hkm ht.1, ih₂ hkm ht.2]
  | gate g ts ih =>
    simp only [openRec]
    congr 1; funext i; exact ih i hkm (ht i)
  | letPair _ _ ih₁ ih₂ =>
    simp [openRec, ih₁ hkm ht.1, ih₂ (Nat.add_le_add_right hkm 2) ht.2]
  | box _ _ ih => simp [openRec, ih hkm ht]
  | letBox _ _ _ ih₁ ih₂ =>
    simp [openRec, ih₁ hkm ht.1, ih₂ (Nat.add_le_add_right hkm 1) ht.2]

lemma openRec_eq_of_lc {k : ℕ} {u t : Term chip} (ht : LC t) : openRec k u t = t :=
  openRec_eq_of_lcAt (Nat.zero_le k) ht

lemma openRec_comm {k j : ℕ} (hkj : k ≠ j) {u v t : Term chip} (hu : LC u) (hv : LC v) :
    openRec k u (openRec j v t) = openRec j v (openRec k u t) := by
  induction t generalizing k j with
  | bvar i =>
    by_cases hj : i = j
    · subst hj
      have hne : i ≠ k := Ne.symm hkj
      simp [openRec, hne, openRec_eq_of_lc hv]
    · by_cases hk : i = k
      · subst hk
        simp [openRec, hj, openRec_eq_of_lc hu]
      · simp [openRec, hj, hk]
  | fvar _ | unit => rfl
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ => simp [openRec, ih₁ hkj, ih₂ hkj]
  | gate _ _ ih => simp only [openRec]; congr 1; funext i; exact ih i hkj
  | letPair _ _ ih₁ ih₂ =>
    have h2 : k + 2 ≠ j + 2 := by omega
    simp [openRec, ih₁ hkj, ih₂ h2]
  | box _ _ ih => simp [openRec, ih hkj]
  | letBox _ _ _ ih₁ ih₂ =>
    have h1 : k + 1 ≠ j + 1 := by omega
    simp [openRec, ih₁ hkj, ih₂ h1]

lemma lcAt_of_openRec {k : ℕ} {u t : Term chip} (h : LCAt k (openRec k u t)) :
    LCAt (k + 1) t := by
  induction t generalizing k with
  | bvar i =>
    by_cases hik : i = k
    · subst hik; exact Nat.lt_succ_self i
    · simp only [openRec, hik, ↓reduceIte, LCAt] at h
      exact Nat.lt_succ_of_lt h
  | fvar _ | unit => trivial
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | gate _ _ ih => exact fun i ↦ ih i (h i)
  | letPair _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | box _ _ ih => exact ih h
  | letBox _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

lemma lcAt_openRec {k : ℕ} {u t : Term chip} (ht : LCAt (k + 1) t) (hu : LC u) :
    LCAt k (openRec k u t) := by
  induction t generalizing k with
  | bvar i =>
    by_cases hik : i = k
    · subst hik
      simpa [openRec] using lcAt_mono (Nat.zero_le i) hu
    · simp only [openRec, hik, ↓reduceIte, LCAt]
      exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) hik
  | fvar _ | unit => trivial
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | gate _ _ ih => exact fun i ↦ ih i (ht i)
  | letPair _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | box _ _ ih => exact ih ht
  | letBox _ _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩

lemma lcAt_closeRec {k : ℕ} {x : Var} {t : Term chip} (ht : LCAt k t) :
    LCAt (k + 1) (closeRec k x t) := by
  induction t generalizing k with
  | bvar i => exact Nat.lt_succ_of_lt ht
  | fvar y =>
    by_cases h : y = x
    · simp [closeRec, h, LCAt]
    · simp [closeRec, h, LCAt]
  | unit => trivial
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | gate _ _ ih => exact fun i ↦ ih i (ht i)
  | letPair _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | box _ _ ih => exact ih ht
  | letBox _ _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩

lemma closeRec_eq_of_notMem {k : ℕ} {x : Var} {t : Term chip} (hx : x ∉ fvSet t) :
    closeRec k x t = t := by
  induction t generalizing k with
  | bvar _ | unit => rfl
  | fvar y =>
    have hne : y ≠ x := Ne.symm (by simpa [fvSet] using hx)
    simp [closeRec, hne]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp only [fvSet, Finset.mem_union, not_or] at hx
    simp [closeRec, ih₁ hx.1, ih₂ hx.2]
  | gate _ _ ih =>
    simp only [fvSet, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hx
    simp only [closeRec]; congr 1; funext i; exact ih i (hx i)
  | box _ _ ih => simp [closeRec, ih hx]

lemma notMem_fvSet_closeRec (k : ℕ) (x : Var) (t : Term chip) :
    x ∉ fvSet (closeRec k x t) := by
  induction t generalizing k with
  | bvar _ | unit => simp
  | fvar y =>
    by_cases h : y = x <;> simp [h, Ne.symm]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [ih₁, ih₂]
  | gate _ _ ih => simp [ih]
  | box _ _ ih => exact ih k

lemma fvSet_closeRec_subset (k : ℕ) (x : Var) (t : Term chip) :
    fvSet (closeRec k x t) ⊆ fvSet t := by
  induction t generalizing k with
  | bvar _ | unit => simp [closeRec, fvSet]
  | fvar y =>
    by_cases h : y = x <;> simp [closeRec, fvSet, h]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    exact Finset.union_subset_union (ih₁ _) (ih₂ _)
  | gate _ _ ih =>
    intro y hy
    simp only [closeRec, fvSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at hy ⊢
    rcases hy with ⟨i, hi⟩
    exact ⟨i, ih i k hi⟩
  | box _ _ ih => exact ih k

lemma openRec_closeRec_of_lcAt {k : ℕ} {x : Var} {u t : Term chip} (ht : LCAt k t) :
    openRec k u (closeRec k x t) = subst t x u := by
  induction t generalizing k with
  | bvar i =>
    have hne : i ≠ k := Nat.ne_of_lt ht
    simp [hne]
  | fvar y =>
    by_cases h : y = x <;> simp [h]
  | unit => rfl
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [ih₁ ht.1, ih₂ ht.2]
  | gate _ _ ih =>
    simp only [closeRec, openRec, subst]; congr 1; funext i; exact ih i (ht i)
  | box _ _ ih => simp [ih ht]

lemma subst_self (t : Term chip) (x : Var) : subst t x (.fvar x) = t := by
  induction t with
  | bvar _ | unit => rfl
  | fvar y => by_cases h : y = x <;> simp [subst, h]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [subst, ih₁, ih₂]
  | gate _ _ ih => simp only [subst]; congr 1; funext i; exact ih i
  | box _ _ ih => simp [subst, ih]

lemma subst_eq_of_notMem {t s : Term chip} {x : Var} (hx : x ∉ fvSet t) :
    subst t x s = t := by
  induction t with
  | bvar _ | unit => rfl
  | fvar y =>
    have hne : y ≠ x := Ne.symm (by simpa [fvSet] using hx)
    simp [subst, hne]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp only [fvSet, Finset.mem_union, not_or] at hx
    simp [subst, ih₁ hx.1, ih₂ hx.2]
  | gate _ _ ih =>
    simp only [fvSet, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hx
    simp only [subst]; congr 1; funext i; exact ih i (hx i)
  | box _ _ ih => simp [subst, ih hx]

lemma openRec_closeRec_self {k : ℕ} {x : Var} {t : Term chip} (ht : LCAt k t) :
    openRec k (.fvar x) (closeRec k x t) = t := by
  rw [openRec_closeRec_of_lcAt ht, subst_self]

lemma closeRec_openRec_fvar {k : ℕ} {x : Var} {t : Term chip} (hx : x ∉ fvSet t) :
    closeRec k x (openRec k (.fvar x) t) = t := by
  induction t generalizing k with
  | bvar i => by_cases h : i = k <;> simp [h]
  | fvar y =>
    have hne : y ≠ x := Ne.symm (by simpa [fvSet] using hx)
    simp [hne]
  | unit => rfl
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp only [fvSet, Finset.mem_union, not_or] at hx
    simp [ih₁ hx.1, ih₂ hx.2]
  | gate _ _ ih =>
    simp only [fvSet, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hx
    simp only [openRec, closeRec]; congr 1; funext i; exact ih i (hx i)
  | box _ _ ih => simp [ih hx]

lemma subst_openRec {k : ℕ} {x : Var} {u s t : Term chip} (hs : LC s) :
    subst (openRec k u t) x s = openRec k (subst u x s) (subst t x s) := by
  induction t generalizing k with
  | bvar i => by_cases h : i = k <;> simp [openRec, subst, h]
  | fvar y =>
    by_cases h : y = x
    · subst h; simp [openRec, subst, openRec_eq_of_lc hs]
    · simp [openRec, subst, h]
  | unit => rfl
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [openRec, subst, ih₁, ih₂]
  | gate _ _ ih => simp only [openRec, subst]; congr 1; funext i; exact ih i
  | box _ _ ih => simp [openRec, subst, ih]

lemma subst_open1 {x : Var} {u s t : Term chip} (hs : LC s) :
    subst (open1 t u) x s = open1 (subst t x s) (subst u x s) :=
  subst_openRec hs

lemma subst_open2 {x : Var} {u₁ u₂ s t : Term chip} (hs : LC s) :
    subst (open2 t u₁ u₂) x s = open2 (subst t x s) (subst u₁ x s) (subst u₂ x s) := by
  simp [open2, subst_openRec hs]

lemma subst_open1_var {x y : Var} (hxy : x ≠ y) {s t : Term chip} (hs : LC s) :
    subst (open1 t (.fvar y)) x s = open1 (subst t x s) (.fvar y) := by
  rw [subst_open1 hs]
  simp [subst, Ne.symm hxy]

lemma subst_open2_var {x y z : Var} (hxy : x ≠ y) (hxz : x ≠ z) {s t : Term chip} (hs : LC s) :
    subst (open2 t (.fvar y) (.fvar z)) x s = open2 (subst t x s) (.fvar y) (.fvar z) := by
  rw [subst_open2 hs]
  simp [subst, Ne.symm hxy, Ne.symm hxz]

lemma subst_open1_eq {x : Var} {s t : Term chip} (hx : x ∉ fvSet t) (hs : LC s) :
    subst (open1 t (.fvar x)) x s = open1 t s := by
  rw [subst_open1 hs, subst_eq_of_notMem hx]
  simp [subst]

lemma subst_open2_eq {x y : Var} (hxy : x ≠ y) {s₁ s₂ t : Term chip}
    (hx : x ∉ fvSet t) (hy : y ∉ fvSet t) (hys₁ : y ∉ fvSet s₁) (hs₁ : LC s₁) (hs₂ : LC s₂) :
    subst (subst (open2 t (.fvar x) (.fvar y)) x s₁) y s₂ = open2 t s₁ s₂ := by
  rw [subst_open2 hs₁, subst_open2 hs₂]
  rw [subst_eq_of_notMem hx, subst_eq_of_notMem hy]
  simp only [subst, ↓reduceIte, Ne.symm hxy, subst_eq_of_notMem hys₁]

lemma subst_closeRec {k : ℕ} {x y : Var} (hxy : x ≠ y) {s t : Term chip} (hy : y ∉ fvSet s) :
    subst (closeRec k y t) x s = closeRec k y (subst t x s) := by
  induction t generalizing k with
  | bvar _ | unit => rfl
  | fvar z =>
    by_cases hzy : z = y
    · subst hzy
      simp [closeRec, subst, Ne.symm hxy]
    · by_cases hzx : z = x
      · subst hzx
        simp [closeRec, subst, hxy, closeRec_eq_of_notMem hy]
      · simp [closeRec, subst, hzy, hzx]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [closeRec, subst, ih₁, ih₂]
  | gate _ _ ih => simp only [closeRec, subst]; congr 1; funext i; exact ih i
  | box _ _ ih => simp [closeRec, subst, ih]

lemma subst_subst {x y : Var} (hxy : x ≠ y) {r s t : Term chip} (hx : x ∉ fvSet r) :
    subst (subst t x s) y r = subst (subst t y r) x (subst s y r) := by
  induction t with
  | bvar _ | unit => rfl
  | fvar z =>
    by_cases hzx : z = x
    · subst hzx; simp [subst, hxy]
    · by_cases hzy : z = y
      · subst hzy; simp [subst, hzx, subst_eq_of_notMem hx]
      · simp [subst, hzx, hzy]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [subst, ih₁, ih₂]
  | gate _ _ ih => simp only [subst]; congr 1; funext i; exact ih i
  | box _ _ ih => simp [subst, ih]

lemma subst_subst_self {x : Var} {r s t : Term chip} :
    subst (subst t x s) x r = subst t x (subst s x r) := by
  induction t with
  | bvar _ | unit => rfl
  | fvar z => by_cases h : z = x <;> simp [subst, h]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [subst, ih₁, ih₂]
  | gate _ _ ih => simp only [subst]; congr 1; funext i; exact ih i
  | box _ _ ih => simp [subst, ih]

lemma subst_comm {x y : Var} (hxy : x ≠ y) {r s t : Term chip}
    (hx : x ∉ fvSet r) (hy : y ∉ fvSet s) :
    subst (subst t x s) y r = subst (subst t y r) x s := by
  rw [subst_subst hxy hx, subst_eq_of_notMem hy]

lemma subst_mkLetPair {x y z : Var} (hxz : x ≠ z) (hyz : y ≠ z) {r s t : Term chip}
    (hx : x ∉ fvSet r) (hy : y ∉ fvSet r) :
    subst (mkLetPair x y s t) z r = mkLetPair x y (subst s z r) (subst t z r) := by
  simp only [mkLetPair, subst]
  rw [subst_closeRec (Ne.symm hyz) hy, subst_closeRec (Ne.symm hxz) hx]

lemma subst_mkLetBox {d : ℤ} {x z : Var} (hxz : x ≠ z) {r s t : Term chip}
    (hx : x ∉ fvSet r) :
    subst (mkLetBox d x s t) z r = mkLetBox d x (subst s z r) (subst t z r) := by
  simp only [mkLetBox, subst]
  rw [subst_closeRec (Ne.symm hxz) hx]

lemma rename_id (t : Term chip) : rename id t = t := by
  induction t with
  | bvar _ | fvar _ | unit => rfl
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [rename, ih₁, ih₂]
  | gate _ _ ih => simp only [rename]; congr 1; funext i; exact ih i
  | box _ _ ih => simp [rename, ih]

lemma rename_comp (σ τ : Var → Var) (t : Term chip) :
    rename (σ ∘ τ) t = rename σ (rename τ t) := by
  induction t with
  | bvar _ | fvar _ | unit => rfl
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [rename, ih₁, ih₂]
  | gate _ _ ih => simp only [rename]; congr 1; funext i; exact ih i
  | box _ _ ih => simp [rename, ih]

lemma rename_eq_self {σ : Var → Var} {t : Term chip} (h : ∀ x ∈ fvSet t, σ x = x) :
    rename σ t = t := by
  induction t with
  | bvar _ | unit => rfl
  | fvar x => simp [rename, h x (by simp [fvSet])]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp only [fvSet, Finset.mem_union] at h
    simp [rename, ih₁ fun x hx ↦ h x (Or.inl hx), ih₂ fun x hx ↦ h x (Or.inr hx)]
  | gate _ _ ih =>
    simp only [fvSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at h
    simp only [rename]; congr 1; funext i; exact ih i fun x hx ↦ h x ⟨i, hx⟩
  | box _ _ ih => simp [rename, ih h]

lemma rename_openRec (σ : Var → Var) (k : ℕ) (u t : Term chip) :
    rename σ (openRec k u t) = openRec k (rename σ u) (rename σ t) := by
  induction t generalizing k with
  | bvar i => by_cases h : i = k <;> simp [openRec, rename, h]
  | fvar _ | unit => rfl
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [openRec, rename, ih₁, ih₂]
  | gate _ _ ih => simp only [openRec, rename]; congr 1; funext i; exact ih i k
  | box _ _ ih => simp [openRec, rename, ih]

lemma rename_open1 (σ : Var → Var) (t u : Term chip) :
    rename σ (open1 t u) = open1 (rename σ t) (rename σ u) :=
  rename_openRec σ 0 u t

lemma rename_open2 (σ : Var → Var) (t u₁ u₂ : Term chip) :
    rename σ (open2 t u₁ u₂) = open2 (rename σ t) (rename σ u₁) (rename σ u₂) := by
  simp [open2, rename_openRec]

lemma fvSet_rename (σ : Var → Var) (t : Term chip) :
    fvSet (rename σ t) = (fvSet t).image σ := by
  classical
  induction t with
  | bvar _ | unit => simp [rename, fvSet]
  | fvar x => simp [rename, fvSet]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [rename, fvSet, ih₁, ih₂, Finset.image_union]
  | gate _ _ ih =>
    ext y
    simp only [rename, fvSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, ih]
    constructor
    · rintro ⟨i, x, hxi, rfl⟩; exact ⟨x, ⟨i, hxi⟩, rfl⟩
    · rintro ⟨x, ⟨i, hxi⟩, rfl⟩; exact ⟨i, x, hxi, rfl⟩
  | box _ _ ih => exact ih

lemma notMem_fvSet_rename_of_injective {σ : Var → Var} (hσ : Function.Injective σ)
    {x : Var} {t : Term chip} (hx : x ∉ fvSet t) : σ x ∉ fvSet (rename σ t) := by
  rw [fvSet_rename, Finset.mem_image]
  rintro ⟨y, hy, heq⟩
  exact hx (hσ heq ▸ hy)

lemma rename_swap_eq_subst {x y : Var} {t : Term chip} (hy : y ∉ fvSet t) :
    rename (Equiv.swap x y) t = subst t x (.fvar y) := by
  induction t with
  | bvar _ | unit => rfl
  | fvar z =>
    have hzy : z ≠ y := Ne.symm (by simpa [fvSet] using hy)
    by_cases hzx : z = x
    · subst hzx; simp [rename, subst]
    · simp [rename, subst, hzx, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp only [fvSet, Finset.mem_union, not_or] at hy
    simp [rename, subst, ih₁ hy.1, ih₂ hy.2]
  | gate _ _ ih =>
    simp only [fvSet, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hy
    simp only [rename, subst]; congr 1; funext i; exact ih i (hy i)
  | box _ _ ih => simp [rename, subst, ih hy]

lemma rename_subst_of_perm (σ : Equiv.Perm Var) (t s : Term chip) (x : Var) :
    rename σ (subst t x s) = subst (rename σ t) (σ x) (rename σ s) := by
  induction t with
  | bvar _ | unit => rfl
  | fvar y =>
    by_cases h : y = x
    · subst h; simp [rename, subst]
    · have hne : σ y ≠ σ x := fun heq ↦ h (σ.injective heq)
      simp [rename, subst, h, hne]
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp [rename, subst, ih₁, ih₂]
  | gate _ _ ih => simp only [rename, subst]; congr 1; funext i; exact ih i
  | box _ _ ih => simp [rename, subst, ih]

lemma open2_close2_self {x y : Var} {t : Term chip} (ht : LC t) :
    open2 (closeRec 1 y (closeRec 0 x t)) (.fvar x) (.fvar y) = t := by
  unfold open2
  have h0 : LCAt 1 (closeRec 0 x t) := lcAt_closeRec ht
  rw [openRec_closeRec_self h0, openRec_closeRec_self ht]

lemma open2_close2 {x y : Var} {u₁ u₂ t : Term chip}
    (ht : LC t) (hu₂ : LC u₂) (hyu₁ : y ∉ fvSet u₁) :
    open2 (closeRec 1 y (closeRec 0 x t)) u₁ u₂ = subst (subst t x u₁) y u₂ := by
  unfold open2
  have h0 : LCAt 1 (closeRec 0 x t) := lcAt_closeRec ht
  rw [openRec_closeRec_of_lcAt h0]
  have hsub := subst_openRec (k := 0) (x := y) (u := u₁) (s := u₂) (t := closeRec 0 x t) hu₂
  rw [openRec_closeRec_of_lcAt ht, subst_eq_of_notMem hyu₁] at hsub
  exact hsub.symm

lemma notMem_fvSet_subst {x y : Var} {t s : Term chip}
    (hx : x ≠ y → x ∉ fvSet t) (hs : x ∉ fvSet s) : x ∉ fvSet (subst t y s) := by
  induction t with
  | bvar _ | unit => simp
  | fvar z =>
    by_cases hzy : z = y
    · subst hzy; simpa [subst] using hs
    · simp only [subst, hzy, ↓reduceIte, fvSet, Finset.mem_singleton]
      intro hxz
      subst hxz
      exact hx hzy (by simp [fvSet])
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | letPair _ _ ih₁ ih₂ | letBox _ _ _ ih₁ ih₂ =>
    simp only [subst, fvSet, Finset.mem_union, not_or]
    exact ⟨ih₁ fun h ↦ (Finset.notMem_union.mp (hx h)).1,
      ih₂ fun h ↦ (Finset.notMem_union.mp (hx h)).2⟩
  | gate _ _ ih =>
    simp only [subst, fvSet, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    intro i
    exact ih i fun h hi ↦ hx h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  | box _ _ ih => exact ih hx

lemma lcAt_subst {k : ℕ} {x : Var} {t s : Term chip} (ht : LCAt k t) (hs : LC s) :
    LCAt k (subst t x s) := by
  induction t generalizing k with
  | bvar i => exact ht
  | fvar y =>
    by_cases h : y = x
    · subst h; simpa [subst] using lcAt_mono (Nat.zero_le k) hs
    · simp [subst, h, LCAt]
  | unit => trivial
  | letUnit _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | gate _ _ ih => exact fun i ↦ ih i (ht i)
  | letPair _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩
  | box _ _ ih => exact ih ht
  | letBox _ _ _ ih₁ ih₂ => exact ⟨ih₁ ht.1, ih₂ ht.2⟩

end Term

/-- Pure list helper: if an entry `e` appears inside `concatCtx Γs`, it appears in a unique
slot `i₀`, and replacing it inside `Γs i₀` replaces it at the same position in `concatCtx Γs`. -/
lemma split_concatCtx {n : ℕ} {Γs : Fin n → Ctx chip} {Δ₁ Δ₂ : Ctx chip} {e : CtxEntry chip}
    (h : concatCtx Γs = Δ₁ ++ e :: Δ₂) :
    ∃ (i₀ : Fin n) (L₁ L₂ : Ctx chip),
      Γs i₀ = L₁ ++ e :: L₂ ∧
      ∀ (Θ : Ctx chip),
        concatCtx (Function.update Γs i₀ (L₁ ++ Θ ++ L₂)) = Δ₁ ++ Θ ++ Δ₂ := by
  induction n generalizing Δ₁ Δ₂ with
  | zero => simp [concatCtx] at h
  | succ m ih =>
    simp only [concatCtx, List.ofFn_succ, List.flatten_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
    · have h2' : concatCtx (fun i : Fin m ↦ Γs i.succ) = as ++ e :: Δ₂ := by
        simpa [concatCtx] using h2
      rcases ih h2' with ⟨i₀, L₁, L₂, hi₀, hupd⟩
      refine ⟨i₀.succ, L₁, L₂, hi₀, fun Θ ↦ ?_⟩
      simp only [concatCtx, List.ofFn_succ, List.flatten_cons, Function.update_of_ne
        (Fin.succ_ne_zero i₀).symm]
      have hcomp : (fun i : Fin m ↦ Function.update Γs i₀.succ (L₁ ++ Θ ++ L₂) i.succ) =
          Function.update (fun i : Fin m ↦ Γs i.succ) i₀ (L₁ ++ Θ ++ L₂) := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp
        · have hne : i.succ ≠ i₀.succ := fun heq ↦ hi (Fin.succ_injective _ heq)
          simp [Function.update_of_ne hi, Function.update_of_ne hne]
      rw [hcomp]
      have hres := congrArg (Γs 0 ++ ·) (hupd Θ)
      simpa [concatCtx, h1, List.append_assoc] using hres
    · cases bs with
      | nil =>
        simp only [List.append_nil] at h1
        have h2' : concatCtx (fun i : Fin m ↦ Γs i.succ) = [] ++ e :: Δ₂ := by
          simpa [concatCtx] using h2.symm
        rcases ih h2' with ⟨i₀, L₁, L₂, hi₀, hupd⟩
        refine ⟨i₀.succ, L₁, L₂, hi₀, fun Θ ↦ ?_⟩
        simp only [concatCtx, List.ofFn_succ, List.flatten_cons, Function.update_of_ne
          (Fin.succ_ne_zero i₀).symm]
        have hcomp : (fun i : Fin m ↦ Function.update Γs i₀.succ (L₁ ++ Θ ++ L₂) i.succ) =
            Function.update (fun i : Fin m ↦ Γs i.succ) i₀ (L₁ ++ Θ ++ L₂) := by
          funext i
          by_cases hi : i = i₀
          · subst hi; simp
          · have hne : i.succ ≠ i₀.succ := fun heq ↦ hi (Fin.succ_injective _ heq)
            simp [Function.update_of_ne hi, Function.update_of_ne hne]
        rw [hcomp]
        have hres := congrArg (Γs 0 ++ ·) (hupd Θ)
        simpa [concatCtx, h1] using hres
      | cons b bs' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        rcases h2 with ⟨rfl, hΔ₂⟩
        refine ⟨0, Δ₁, bs', h1, fun Θ ↦ ?_⟩
        simp only [concatCtx, List.ofFn_succ, List.flatten_cons, Function.update_self]
        have hcomp : (fun i : Fin m ↦ Function.update Γs 0 (Δ₁ ++ Θ ++ bs') i.succ) =
            fun i : Fin m ↦ Γs i.succ := by
          funext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
        rw [hcomp, List.append_assoc, List.append_assoc, ← hΔ₂, ← List.append_assoc]


end Papers.arxiv_2510_03130

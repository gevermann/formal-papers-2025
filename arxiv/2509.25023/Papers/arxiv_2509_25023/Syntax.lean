module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Baumgartner, Temur Kutsia,
   "Generalization of Variadic Structures with Binders: A Tool for Structural Code Comparison",
   arXiv:2509.25023, https://arxiv.org/abs/2509.25023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.Basic
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm

import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.Perm.Support

/-!
# Variadic Nominal Syntax, Permutations, and Substitutions

This module formalizes the syntactic foundations of Section 3 of
Baumgartner and Kutsia, *Generalization of Variadic Structures with Binders:
A Tool for Structural Code Comparison* (`arXiv:2509.25023`):

- finite-support atom permutations (`AtomPerm`), reusing `Equiv.Perm.finitary` from `TauCeti`,
  together with swap lists, finite support, difference sets (`ds`), and $A$-based finiteness;
- variadic nominal terms (`Term`), hedge elements (`HedgeElem`), flat hedges (`Hedge`),
  head symbols (`HeadSym`, `hseq`), and permutation actions;
- finite-domain well-sorted substitutions (`Subst`), mapping individual variables to individual
  terms and hedge variables to hedges, along with composition and equivariance properties.

## Main definitions

- `AtomPerm`: finite-support permutations of atoms (`Equiv.Perm.finitary`).
- `AtomPerm.supp`, `AtomPerm.ds`, `AtomPerm.swap`, `AtomPerm.ofSwapList`.
- `Var`, `HedgeElem`, `Term`, `Hedge`, `HeadSym`, `headElem`, `hseq`.
- `permActTerm`, `permActElem`, `permActHedge`.
- `Subst`, `Subst.id`, `Subst.singleIVar`, `Subst.singleHVar`, `Subst.comp`,
  `Subst.applyTerm`, `Subst.applyElem`, `Subst.applyHedge`.
-/

public section

namespace Papers.arxiv_2509_25023

/-! ### Finite-support atom permutations -/

/-- Finite-support permutations of atoms, reusing `Equiv.Perm.finitary` from `TauCeti`. -/
public abbrev AtomPerm (Atom : Type*) := ↥(Equiv.Perm.finitary Atom)

namespace AtomPerm

section Basic

variable {Atom : Type*}

/-- Coerce a finite-support atom permutation to its underlying bijection `Equiv.Perm Atom`. -/
@[expose] public def toPerm (π : AtomPerm Atom) : Equiv.Perm Atom := π.1

/-- Apply a finite-support permutation to an atom. -/
@[expose] public def apply (π : AtomPerm Atom) (a : Atom) : Atom := π.1 a

@[simp] public theorem apply_one (a : Atom) : apply (1 : AtomPerm Atom) a = a := rfl

@[simp] public theorem apply_mul (π₁ π₂ : AtomPerm Atom) (a : Atom) :
    apply (π₁ * π₂) a = apply π₁ (apply π₂ a) := rfl

@[simp] public theorem apply_inv_apply (π : AtomPerm Atom) (a : Atom) :
    apply π⁻¹ (apply π a) = a :=
  π.1.symm_apply_apply a

@[simp] public theorem apply_apply_inv (π : AtomPerm Atom) (a : Atom) :
    apply π (apply π⁻¹ a) = a :=
  π.1.apply_symm_apply a

public theorem apply_injective (π : AtomPerm Atom) : Function.Injective (apply π) :=
  π.1.injective

/-- Extensionality for finite-support atom permutations. -/
public theorem ext_apply {π₁ π₂ : AtomPerm Atom} (h : ∀ a, apply π₁ a = apply π₂ a) :
    π₁ = π₂ :=
  Subtype.ext (Equiv.ext h)

/-- The finite support `{a | π a ≠ a}` of a finite-support atom permutation. -/
public noncomputable def supp (π : AtomPerm Atom) : Finset Atom :=
  (Equiv.Perm.mem_finitary.mp π.2).toFinset

@[simp] public theorem mem_supp {π : AtomPerm Atom} {a : Atom} :
    a ∈ supp π ↔ apply π a ≠ a := by simp [supp, apply, MulAction.mem_fixedBy]

public theorem apply_eq_self_of_notMem_supp {π : AtomPerm Atom} {a : Atom}
    (ha : a ∉ supp π) : apply π a = a := by simpa [mem_supp] using ha

@[simp] public theorem supp_one : supp (1 : AtomPerm Atom) = ∅ := by
  ext a
  simp

@[simp] public theorem supp_inv (π : AtomPerm Atom) : supp π⁻¹ = supp π := by
  ext a
  simp only [mem_supp, ne_eq]
  constructor <;> intro h heq
  · exact h (by simpa using congrArg (apply π⁻¹) heq.symm)
  · exact h (by simpa using congrArg (apply π) heq.symm)

public theorem supp_mul_subset [DecidableEq Atom] (π₁ π₂ : AtomPerm Atom) :
    supp (π₁ * π₂) ⊆ supp π₁ ∪ supp π₂ := by
  intro a ha
  rw [mem_supp] at ha
  rw [Finset.mem_union, mem_supp, mem_supp]
  by_contra h
  push Not at h
  exact ha (by simp [h.2, h.1])

public theorem apply_mem_supp_iff {π : AtomPerm Atom} {a : Atom} :
    apply π a ∈ supp π ↔ a ∈ supp π := by
  simp only [mem_supp, ne_eq]
  constructor <;> intro h heq
  · exact h (congrArg (apply π) heq)
  · exact h (apply_injective π heq)

/-- The swapping `(a b)` as a finite-support atom permutation. -/
public def swap [DecidableEq Atom] (a b : Atom) : AtomPerm Atom :=
  ⟨Equiv.swap a b, by
    rw [Equiv.Perm.mem_finitary]
    refine (Set.Finite.insert a (Set.finite_singleton b)).subset ?_
    intro x hx
    simp only [Set.mem_compl_iff, MulAction.mem_fixedBy, Equiv.Perm.smul_def] at hx
    by_contra hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
    exact hx (Equiv.swap_apply_of_ne_of_ne hmem.1 hmem.2)⟩

@[simp] public theorem apply_swap_left [DecidableEq Atom] (a b : Atom) :
    apply (swap a b) a = b :=
  Equiv.swap_apply_left a b

@[simp] public theorem apply_swap_right [DecidableEq Atom] (a b : Atom) :
    apply (swap a b) b = a :=
  Equiv.swap_apply_right a b

public theorem apply_swap_of_ne [DecidableEq Atom] {a b c : Atom}
    (hca : c ≠ a) (hcb : c ≠ b) : apply (swap a b) c = c :=
  Equiv.swap_apply_of_ne_of_ne hca hcb

@[simp] public theorem swap_self [DecidableEq Atom] (a : Atom) :
    swap a a = 1 :=
  Subtype.ext (Equiv.swap_self a)

public theorem swap_comm [DecidableEq Atom] (a b : Atom) :
    swap a b = swap b a :=
  Subtype.ext (Equiv.swap_comm a b)

@[simp] public theorem swap_inv [DecidableEq Atom] (a b : Atom) :
    (swap a b)⁻¹ = swap a b :=
  Subtype.ext (Equiv.swap_inv a b)

@[simp] public theorem swap_mul_self [DecidableEq Atom] (a b : Atom) :
    swap a b * swap a b = 1 :=
  Subtype.ext (Equiv.swap_mul_self a b)

public theorem mul_swap_eq_swap_mul [DecidableEq Atom] (π : AtomPerm Atom) (a b : Atom) :
    π * swap a b = swap (apply π a) (apply π b) * π := by
  apply ext_apply
  intro c
  simp only [apply_mul]
  by_cases hca : c = a
  · subst hca; simp
  · by_cases hcb : c = b
    · subst hcb; simp
    · rw [apply_swap_of_ne hca hcb,
        apply_swap_of_ne (fun h ↦ hca (apply_injective π h))
          (fun h ↦ hcb (apply_injective π h))]

public theorem supp_swap_subset [DecidableEq Atom] (a b : Atom) :
    supp (swap a b) ⊆ {a, b} := by
  intro c hc
  rw [mem_supp] at hc
  by_contra h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  exact hc (apply_swap_of_ne h.1 h.2)

public theorem supp_swap_of_ne [DecidableEq Atom] {a b : Atom} (hab : a ≠ b) :
    supp (swap a b) = {a, b} := by
  apply Finset.Subset.antisymm (supp_swap_subset a b)
  intro c hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · simp [hab.symm]
  · simp [hab]

/-- Evaluate a finite list of atom swappings as a finite-support permutation. -/
public def ofSwapList [DecidableEq Atom] : List (Atom × Atom) → AtomPerm Atom
  | [] => 1
  | (a, b) :: rest => swap a b * ofSwapList rest

@[simp] public theorem ofSwapList_nil [DecidableEq Atom] :
    ofSwapList ([] : List (Atom × Atom)) = 1 := by rfl

@[simp] public theorem ofSwapList_cons [DecidableEq Atom] (a b : Atom)
    (rest : List (Atom × Atom)) :
    ofSwapList ((a, b) :: rest) = swap a b * ofSwapList rest := by rfl

/-- Permutation composition corresponds to swap-list concatenation. -/
public theorem ofSwapList_append [DecidableEq Atom] (l₁ l₂ : List (Atom × Atom)) :
    ofSwapList (l₁ ++ l₂) = ofSwapList l₁ * ofSwapList l₂ := by
  induction l₁ with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp [ih, mul_assoc]

/-- Permutation inversion corresponds to reversing a swap list. -/
public theorem ofSwapList_reverse [DecidableEq Atom] (l : List (Atom × Atom)) :
    ofSwapList l.reverse = (ofSwapList l)⁻¹ := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp [ofSwapList_append, ih, mul_inv_rev]

/-- The difference set `ds(π₁, π₂) = {a | π₁ a ≠ π₂ a}` of two permutations. -/
public noncomputable def ds (π₁ π₂ : AtomPerm Atom) : Finset Atom :=
  supp (π₁⁻¹ * π₂)

@[simp] public theorem mem_ds {π₁ π₂ : AtomPerm Atom} {a : Atom} :
    a ∈ ds π₁ π₂ ↔ apply π₁ a ≠ apply π₂ a := by
  simp only [ds, mem_supp, apply_mul, ne_eq]
  constructor <;> intro h heq
  · exact h (by simpa using congrArg (apply π₁⁻¹) heq.symm)
  · exact h (by simpa using congrArg (apply π₁) heq.symm)

@[simp] public theorem ds_self (π : AtomPerm Atom) : ds π π = ∅ := by
  ext a
  simp

public theorem ds_comm (π₁ π₂ : AtomPerm Atom) : ds π₁ π₂ = ds π₂ π₁ := by
  ext a
  simp [ne_comm]

@[simp] public theorem ds_mul_left (π π₁ π₂ : AtomPerm Atom) :
    ds (π * π₁) (π * π₂) = ds π₁ π₂ := by
  ext a
  simp only [mem_ds, apply_mul, ne_eq]
  exact not_congr ⟨fun h ↦ apply_injective π h, congrArg (apply π)⟩

public theorem ds_mul_right (π₁ π₂ π : AtomPerm Atom) (a : Atom) :
    a ∈ ds (π₁ * π) (π₂ * π) ↔ apply π a ∈ ds π₁ π₂ := by simp [mem_ds]

public theorem ds_subset_supp_union [DecidableEq Atom] (π₁ π₂ : AtomPerm Atom) :
    ds π₁ π₂ ⊆ supp π₁ ∪ supp π₂ := by simpa [ds, supp_inv] using supp_mul_subset π₁⁻¹ π₂

public theorem ds_triangle [DecidableEq Atom] (π₁ π₂ π₃ : AtomPerm Atom) :
    ds π₁ π₃ ⊆ ds π₁ π₂ ∪ ds π₂ π₃ := by
  intro a ha
  rw [mem_ds] at ha
  rw [Finset.mem_union, mem_ds, mem_ds]
  by_contra h
  push Not at h
  exact ha (h.1.trans h.2)

/-- A permutation `π` is `A`-based iff its support is contained in `A`. -/
public def IsBasedOn (A : Finset Atom) (π : AtomPerm Atom) : Prop :=
  supp π ⊆ A

public theorem isBasedOn_iff {A : Finset Atom} {π : AtomPerm Atom} :
    IsBasedOn A π ↔ supp π ⊆ A := Iff.rfl

public theorem isBasedOn_one (A : Finset Atom) : IsBasedOn A (1 : AtomPerm Atom) := by
  simp [IsBasedOn]

public theorem isBasedOn_inv {A : Finset Atom} {π : AtomPerm Atom}
    (h : IsBasedOn A π) : IsBasedOn A π⁻¹ := by simpa [IsBasedOn] using h

public theorem isBasedOn_mul {A : Finset Atom} {π₁ π₂ : AtomPerm Atom}
    (h₁ : IsBasedOn A π₁) (h₂ : IsBasedOn A π₂) : IsBasedOn A (π₁ * π₂) := by
  classical
  exact (supp_mul_subset π₁ π₂).trans (Finset.union_subset h₁ h₂)

public theorem isBasedOn_swap [DecidableEq Atom] {A : Finset Atom} {a b : Atom}
    (ha : a ∈ A) (hb : b ∈ A) : IsBasedOn A (swap a b) := by
  refine (supp_swap_subset a b).trans ?_
  intro c hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> assumption

public theorem apply_mem_of_isBasedOn {A : Finset Atom} {π : AtomPerm Atom}
    (hπ : IsBasedOn A π) {a : Atom} (ha : a ∈ A) : apply π a ∈ A := by
  by_cases h : a ∈ supp π
  · exact hπ (apply_mem_supp_iff.mpr h)
  · rwa [apply_eq_self_of_notMem_supp h]

/-- For a finite set of atoms `A`, only finitely many permutations are `A`-based. -/
public theorem finite_isBasedOn (A : Finset Atom) :
    {π : AtomPerm Atom | IsBasedOn A π}.Finite := by
  classical
  let f : {π : AtomPerm Atom // IsBasedOn A π} → Equiv.Perm {a : Atom // a ∈ A} := fun ⟨π, hπ⟩ ↦
    { toFun := fun ⟨a, ha⟩ ↦ ⟨apply π a, apply_mem_of_isBasedOn hπ ha⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨apply π⁻¹ a, apply_mem_of_isBasedOn (isBasedOn_inv hπ) ha⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (apply_inv_apply π a)
      right_inv := fun ⟨a, _⟩ ↦ Subtype.ext (apply_apply_inv π a) }
  have hf : Function.Injective f := by
    intro ⟨π₁, h₁⟩ ⟨π₂, h₂⟩ heq
    apply Subtype.ext
    apply ext_apply
    intro a
    by_cases ha : a ∈ A
    · exact congrArg (fun e ↦ (e ⟨a, ha⟩).1) heq
    · have h1 : a ∉ supp π₁ := fun hs ↦ ha (h₁ hs)
      have h2 : a ∉ supp π₂ := fun hs ↦ ha (h₂ hs)
      rw [apply_eq_self_of_notMem_supp h1, apply_eq_self_of_notMem_supp h2]
  have : Finite {π : AtomPerm Atom // IsBasedOn A π} := Finite.of_injective f hf
  exact Set.toFinite _

end Basic

end AtomPerm

/-! ### Variables, variadic nominal terms, hedges, and head symbols -/

/-- Variables are partitioned into individual variables (`ivar`) and hedge variables (`hvar`). -/
public inductive Var (IVar HVar : Type*) : Type _
  | ivar (x : IVar)
  | hvar (X : HVar)
  deriving DecidableEq

/-- A hedge element is either a hedge suspension `π · X` or an individual term `t`. -/
public inductive HedgeElem (Atom HVar α : Type*) : Type _
  | hvar (π : AtomPerm Atom) (X : HVar)
  | term (t : α)

/-- Individual variadic nominal terms: atoms, individual suspensions, abstractions, and
variadic function applications to flat hedges. -/
public inductive Term (Atom Func IVar HVar : Type*) : Type _
  | atom (a : Atom)
  | ivar (π : AtomPerm Atom) (x : IVar)
  | abs (a : Atom) (body : Term Atom Func IVar HVar)
  | app (f : Func) (args : List (HedgeElem Atom HVar (Term Atom Func IVar HVar)))

/-- A flat hedge (finite sequence of hedge elements). -/
public abbrev Hedge (Atom Func IVar HVar : Type*) :=
  List (HedgeElem Atom HVar (Term Atom Func IVar HVar))

/-- Head symbols of hedge elements, used by `Sol-T` and rigidity alignments. -/
public inductive HeadSym (Atom Func IVar HVar : Type*) : Type _
  | atom (a : Atom)
  | func (f : Func)
  | abs
  | ivar (x : IVar)
  | hvar (X : HVar)
  deriving DecidableEq

section TermBasics

variable {Atom Func IVar HVar : Type*}

/-- Embed an individual term as a singleton hedge. -/
@[expose] public def Hedge.ofTerm (t : Term Atom Func IVar HVar) :
    Hedge Atom Func IVar HVar :=
  [HedgeElem.term t]

/-- Construct a singleton hedge consisting of a hedge suspension `π · X`. -/
@[expose] public def Hedge.ofHVar (π : AtomPerm Atom) (X : HVar) :
    Hedge Atom Func IVar HVar :=
  [HedgeElem.hvar π X]

/-- Construct a singleton hedge consisting of a variable suspension `π · χ`. -/
@[expose] public def Hedge.ofVar (π : AtomPerm Atom) :
    Var IVar HVar → Hedge Atom Func IVar HVar
  | .ivar x => [HedgeElem.term (Term.ivar π x)]
  | .hvar X => [HedgeElem.hvar π X]

@[simp] public theorem Hedge.ofVar_ivar (π : AtomPerm Atom) (x : IVar) :
    Hedge.ofVar (Func := Func) (HVar := HVar) π (.ivar x) = [HedgeElem.term (Term.ivar π x)] := rfl

@[simp] public theorem Hedge.ofVar_hvar (π : AtomPerm Atom) (X : HVar) :
    Hedge.ofVar (Func := Func) (IVar := IVar) π (.hvar X) = [HedgeElem.hvar π X] := rfl

/-- Structural induction principle for variadic nominal terms, hedge elements, and hedges. -/
public theorem term_hedge_ind
    {P : Term Atom Func IVar HVar → Prop}
    {Q : HedgeElem Atom HVar (Term Atom Func IVar HVar) → Prop}
    {R : Hedge Atom Func IVar HVar → Prop}
    (hatom : ∀ a, P (.atom a))
    (hivar : ∀ π x, P (.ivar π x))
    (habs : ∀ a t, P t → P (.abs a t))
    (happ : ∀ f s, R s → P (.app f s))
    (hhvar : ∀ π X, Q (.hvar π X))
    (hterm : ∀ t, P t → Q (.term t))
    (hnil : R [])
    (hcons : ∀ r s, Q r → R s → R (r :: s)) :
    (∀ t, P t) ∧ (∀ r, Q r) ∧ (∀ s, R s) := by
  have hP_sz : ∀ n (t : Term Atom Func IVar HVar), sizeOf t ≤ n → P t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      cases t <;> simp at ht
    | succ n ih =>
      intro t ht
      cases t with
      | atom a => exact hatom a
      | ivar π x => exact hivar π x
      | abs a body =>
        apply habs
        apply ih
        simp only [Term.abs.sizeOf_spec] at ht
        omega
      | app f args =>
        apply happ
        have hR : ∀ s : Hedge Atom Func IVar HVar, sizeOf s ≤ n → R s := by
          intro s hs
          induction s with
          | nil => exact hnil
          | cons r rest ihs =>
            apply hcons
            · cases r with
              | hvar π X => exact hhvar π X
              | term u =>
                apply hterm
                apply ih
                simp only [List.cons.sizeOf_spec, HedgeElem.term.sizeOf_spec] at hs
                omega
            · apply ihs
              simp only [List.cons.sizeOf_spec] at hs
              omega
        apply hR
        simp only [Term.app.sizeOf_spec] at ht
        omega
  have hP : ∀ t, P t := fun t ↦ hP_sz (sizeOf t) t le_rfl
  have hQ : ∀ r, Q r := by
    intro r
    cases r with
    | hvar π X => exact hhvar π X
    | term t => exact hterm t (hP t)
  have hR : ∀ s, R s := by
    intro s
    induction s with
    | nil => exact hnil
    | cons r rest ih => exact hcons r rest (hQ r) ih
  exact ⟨hP, hQ, hR⟩

/-- Head symbol of an individual term. -/
@[expose] public def headTerm : Term Atom Func IVar HVar → HeadSym Atom Func IVar HVar
  | .atom a => .atom a
  | .ivar _ x => .ivar x
  | .abs _ _ => .abs
  | .app f _ => .func f

@[simp] public theorem headTerm_atom (a : Atom) :
    headTerm (Term.atom (Func := Func) (IVar := IVar) (HVar := HVar) a) = .atom a := rfl

@[simp] public theorem headTerm_ivar (π : AtomPerm Atom) (x : IVar) :
    headTerm (Term.ivar (Func := Func) (HVar := HVar) π x) = .ivar x := rfl

@[simp] public theorem headTerm_abs (a : Atom) (t : Term Atom Func IVar HVar) :
    headTerm (.abs a t) = .abs := rfl

@[simp] public theorem headTerm_app (f : Func) (s : Hedge Atom Func IVar HVar) :
    headTerm (.app f s) = .func f := rfl

/-- Head symbol of a hedge element. -/
@[expose] public def headElem :
    HedgeElem Atom HVar (Term Atom Func IVar HVar) → HeadSym Atom Func IVar HVar
  | .hvar _ X => .hvar X
  | .term t => headTerm t

@[simp] public theorem headElem_hvar (π : AtomPerm Atom) (X : HVar) :
    headElem (HedgeElem.hvar (α := Term Atom Func IVar HVar) π X) = .hvar X := rfl

@[simp] public theorem headElem_term (t : Term Atom Func IVar HVar) :
    headElem (.term t) = headTerm t := rfl

/-- The word of head symbols `H(s̃)` of a hedge. -/
public def hseq (s : Hedge Atom Func IVar HVar) : List (HeadSym Atom Func IVar HVar) :=
  s.map headElem

/-- A head symbol is rigid (eligible for alignment) iff it is not a variable. -/
@[expose] public def HeadSym.isRigid : HeadSym Atom Func IVar HVar → Prop
  | .atom _ => True
  | .func _ => True
  | .abs => True
  | .ivar _ => False
  | .hvar _ => False

@[simp] public theorem HeadSym.isRigid_atom (a : Atom) :
    HeadSym.isRigid (HeadSym.atom (Func := Func) (IVar := IVar) (HVar := HVar) a) := trivial

@[simp] public theorem HeadSym.isRigid_func (f : Func) :
    HeadSym.isRigid (HeadSym.func (Atom := Atom) (IVar := IVar) (HVar := HVar) f) := trivial

@[simp] public theorem HeadSym.isRigid_abs :
    HeadSym.isRigid (HeadSym.abs (Atom := Atom) (Func := Func) (IVar := IVar) (HVar := HVar)) :=
  trivial

@[simp] public theorem HeadSym.not_isRigid_ivar (x : IVar) :
    ¬ HeadSym.isRigid (HeadSym.ivar (Atom := Atom) (Func := Func) (HVar := HVar) x) := id

@[simp] public theorem HeadSym.not_isRigid_hvar (X : HVar) :
    ¬ HeadSym.isRigid (HeadSym.hvar (Atom := Atom) (Func := Func) (IVar := IVar) X) := id

public instance instDecidablePredHeadSymIsRigid :
    DecidablePred (HeadSym.isRigid (Atom := Atom) (Func := Func) (IVar := IVar) (HVar := HVar)) :=
  fun h ↦ by cases h <;> unfold HeadSym.isRigid <;> infer_instance

/-- Predicate characterizing individual or hedge suspensions. -/
@[expose] public def HedgeElem.isSuspension :
    HedgeElem Atom HVar (Term Atom Func IVar HVar) → Prop
  | .hvar _ _ => True
  | .term (.ivar _ _) => True
  | .term _ => False

@[simp] public theorem HedgeElem.isSuspension_hvar (π : AtomPerm Atom) (X : HVar) :
    HedgeElem.isSuspension (HedgeElem.hvar (α := Term Atom Func IVar HVar) π X) := trivial

@[simp] public theorem HedgeElem.isSuspension_term_ivar (π : AtomPerm Atom) (x : IVar) :
    HedgeElem.isSuspension (HedgeElem.term (Term.ivar (Func := Func) (HVar := HVar) π x)) :=
  trivial

@[simp] public theorem HedgeElem.not_isSuspension_term_atom (a : Atom) :
    ¬ HedgeElem.isSuspension (HedgeElem.term (Term.atom (Func := Func) (IVar := IVar) (HVar := HVar)
      a)) := id

@[simp] public theorem HedgeElem.not_isSuspension_term_abs (a : Atom)
    (t : Term Atom Func IVar HVar) :
    ¬ HedgeElem.isSuspension (HedgeElem.term (.abs a t)) := id

@[simp] public theorem HedgeElem.not_isSuspension_term_app (f : Func)
    (s : Hedge Atom Func IVar HVar) :
    ¬ HedgeElem.isSuspension (HedgeElem.term (.app f s)) := id

public instance instDecidablePredIsSuspension :
    DecidablePred (HedgeElem.isSuspension
      (Atom := Atom) (Func := Func) (IVar := IVar) (HVar := HVar)) :=
  fun r ↦ by
    cases r with
    | hvar _ _ => exact isTrue trivial
    | term t => cases t <;> unfold HedgeElem.isSuspension <;> infer_instance

/-- Predicate characterizing hedge suspensions `π · X`. -/
@[expose] public def HedgeElem.isHVarSuspension :
    HedgeElem Atom HVar (Term Atom Func IVar HVar) → Prop
  | .hvar _ _ => True
  | .term _ => False

@[simp] public theorem HedgeElem.isHVarSuspension_hvar (π : AtomPerm Atom) (X : HVar) :
    HedgeElem.isHVarSuspension (HedgeElem.hvar (α := Term Atom Func IVar HVar) π X) := trivial

@[simp] public theorem HedgeElem.not_isHVarSuspension_term (t : Term Atom Func IVar HVar) :
    ¬ HedgeElem.isHVarSuspension (HedgeElem.term t) := id

/-- Predicate characterizing individual terms (non-hedge-suspension elements). -/
@[expose] public def HedgeElem.isTerm :
    HedgeElem Atom HVar (Term Atom Func IVar HVar) → Prop
  | .hvar _ _ => False
  | .term _ => True

/-- Extract the underlying individual term when a hedge is a singleton individual term. -/
@[expose] public def Hedge.asTerm? :
    Hedge Atom Func IVar HVar → Option (Term Atom Func IVar HVar)
  | [.term t] => some t
  | _ => none

/-! ### Permutation action on terms and hedges -/

mutual
  /-- Left action of a finite-support atom permutation on an individual term. -/
  public def permActTerm (π : AtomPerm Atom) :
      Term Atom Func IVar HVar → Term Atom Func IVar HVar
    | .atom a => .atom (AtomPerm.apply π a)
    | .ivar π' x => .ivar (π * π') x
    | .abs a t => .abs (AtomPerm.apply π a) (permActTerm π t)
    | .app f args => .app f (permActHedge π args)

  /-- Left action of an atom permutation on a hedge element. -/
  public def permActElem (π : AtomPerm Atom) :
      HedgeElem Atom HVar (Term Atom Func IVar HVar) →
      HedgeElem Atom HVar (Term Atom Func IVar HVar)
    | .hvar π' X => .hvar (π * π') X
    | .term t => .term (permActTerm π t)

  /-- Left action of an atom permutation on a flat hedge. -/
  public def permActHedge (π : AtomPerm Atom) :
      Hedge Atom Func IVar HVar → Hedge Atom Func IVar HVar
    | [] => []
    | r :: s => permActElem π r :: permActHedge π s
end

@[simp] public theorem permActTerm_atom (π : AtomPerm Atom) (a : Atom) :
    permActTerm π (Term.atom (Func := Func) (IVar := IVar) (HVar := HVar) a) =
      .atom (AtomPerm.apply π a) := by rw [permActTerm]

@[simp] public theorem permActTerm_ivar (π π' : AtomPerm Atom) (x : IVar) :
    permActTerm π (Term.ivar (Func := Func) (HVar := HVar) π' x) = .ivar (π * π') x := by
  rw [permActTerm]

@[simp] public theorem permActTerm_abs (π : AtomPerm Atom) (a : Atom)
    (t : Term Atom Func IVar HVar) :
    permActTerm π (.abs a t) = .abs (AtomPerm.apply π a) (permActTerm π t) := by rw [permActTerm]

@[simp] public theorem permActTerm_app (π : AtomPerm Atom) (f : Func)
    (s : Hedge Atom Func IVar HVar) :
    permActTerm π (.app f s) = .app f (permActHedge π s) := by rw [permActTerm]

@[simp] public theorem permActElem_hvar (π π' : AtomPerm Atom) (X : HVar) :
    permActElem π (HedgeElem.hvar (α := Term Atom Func IVar HVar) π' X) =
      .hvar (π * π') X := by rw [permActElem]

@[simp] public theorem permActElem_term (π : AtomPerm Atom) (t : Term Atom Func IVar HVar) :
    permActElem π (.term t) = .term (permActTerm π t) := by rw [permActElem]

@[simp] public theorem permActHedge_nil (π : AtomPerm Atom) :
    permActHedge π ([] : Hedge Atom Func IVar HVar) = [] := by rw [permActHedge]

@[simp] public theorem permActHedge_cons (π : AtomPerm Atom)
    (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) (s : Hedge Atom Func IVar HVar) :
    permActHedge π (r :: s) = permActElem π r :: permActHedge π s := by rw [permActHedge]

public theorem permActHedge_eq_map (π : AtomPerm Atom) (s : Hedge Atom Func IVar HVar) :
    permActHedge π s = s.map (permActElem π) := by
  induction s with
  | nil => simp
  | cons r rest ih => simp [ih]

@[simp] public theorem permActHedge_append (π : AtomPerm Atom)
    (s₁ s₂ : Hedge Atom Func IVar HVar) :
    permActHedge π (s₁ ++ s₂) = permActHedge π s₁ ++ permActHedge π s₂ := by
  simp [permActHedge_eq_map]

@[simp] public theorem length_permActHedge (π : AtomPerm Atom) (s : Hedge Atom Func IVar HVar) :
    (permActHedge π s).length = s.length := by simp [permActHedge_eq_map]

public theorem permAct_one_all :
    (∀ t : Term Atom Func IVar HVar, permActTerm 1 t = t) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar), permActElem 1 r = r) ∧
    (∀ s : Hedge Atom Func IVar HVar, permActHedge 1 s = s) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp_all

@[simp] public theorem permActTerm_one (t : Term Atom Func IVar HVar) :
    permActTerm 1 t = t := permAct_one_all.1 t

@[simp] public theorem permActElem_one (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) :
    permActElem 1 r = r := permAct_one_all.2.1 r

@[simp] public theorem permActHedge_one (s : Hedge Atom Func IVar HVar) :
    permActHedge 1 s = s := permAct_one_all.2.2 s

public theorem permAct_mul_all (π₁ π₂ : AtomPerm Atom) :
    (∀ t : Term Atom Func IVar HVar,
      permActTerm (π₁ * π₂) t = permActTerm π₁ (permActTerm π₂ t)) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      permActElem (π₁ * π₂) r = permActElem π₁ (permActElem π₂ r)) ∧
    (∀ s : Hedge Atom Func IVar HVar,
      permActHedge (π₁ * π₂) s = permActHedge π₁ (permActHedge π₂ s)) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp_all [mul_assoc]

public theorem permActTerm_mul (π₁ π₂ : AtomPerm Atom) (t : Term Atom Func IVar HVar) :
    permActTerm (π₁ * π₂) t = permActTerm π₁ (permActTerm π₂ t) :=
  (permAct_mul_all π₁ π₂).1 t

public theorem permActElem_mul (π₁ π₂ : AtomPerm Atom)
    (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) :
    permActElem (π₁ * π₂) r = permActElem π₁ (permActElem π₂ r) :=
  (permAct_mul_all π₁ π₂).2.1 r

public theorem permActHedge_mul (π₁ π₂ : AtomPerm Atom) (s : Hedge Atom Func IVar HVar) :
    permActHedge (π₁ * π₂) s = permActHedge π₁ (permActHedge π₂ s) :=
  (permAct_mul_all π₁ π₂).2.2 s

@[simp] public theorem permActTerm_inv_self (π : AtomPerm Atom) (t : Term Atom Func IVar HVar) :
    permActTerm π⁻¹ (permActTerm π t) = t := by
  rw [← permActTerm_mul, inv_mul_cancel, permActTerm_one]

@[simp] public theorem permActTerm_self_inv (π : AtomPerm Atom) (t : Term Atom Func IVar HVar) :
    permActTerm π (permActTerm π⁻¹ t) = t := by
  rw [← permActTerm_mul, mul_inv_cancel, permActTerm_one]

@[simp] public theorem permActElem_inv_self (π : AtomPerm Atom)
    (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) :
    permActElem π⁻¹ (permActElem π r) = r := by
  rw [← permActElem_mul, inv_mul_cancel, permActElem_one]

@[simp] public theorem permActHedge_inv_self (π : AtomPerm Atom) (s : Hedge Atom Func IVar HVar) :
    permActHedge π⁻¹ (permActHedge π s) = s := by
  rw [← permActHedge_mul, inv_mul_cancel, permActHedge_one]

@[simp] public theorem permActHedge_self_inv (π : AtomPerm Atom) (s : Hedge Atom Func IVar HVar) :
    permActHedge π (permActHedge π⁻¹ s) = s := by
  rw [← permActHedge_mul, mul_inv_cancel, permActHedge_one]

/-- Permutation action on head symbols (renaming atom heads, fixing all other heads). -/
public def permActHeadSym (π : AtomPerm Atom) :
    HeadSym Atom Func IVar HVar → HeadSym Atom Func IVar HVar
  | .atom a => .atom (AtomPerm.apply π a)
  | .func f => .func f
  | .abs => .abs
  | .ivar x => .ivar x
  | .hvar X => .hvar X

public theorem headElem_permAct (π : AtomPerm Atom)
    (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) :
    headElem (permActElem π r) = permActHeadSym π (headElem r) := by
  cases r with
  | hvar π' X => simp [permActElem, headElem, permActHeadSym]
  | term t => cases t <;> simp [permActElem, permActTerm, headElem, headTerm, permActHeadSym]

public theorem permActHeadSym_injective (π : AtomPerm Atom) :
    Function.Injective (permActHeadSym (Func := Func) (IVar := IVar) (HVar := HVar) π) := by
  intro h₁ h₂ heq
  cases h₁ <;> cases h₂ <;> simp only [permActHeadSym, HeadSym.atom.injEq, HeadSym.func.injEq,
    HeadSym.ivar.injEq, HeadSym.hvar.injEq, reduceCtorEq] at heq ⊢
  · exact AtomPerm.apply_injective π heq
  · exact heq
  · exact heq
  · exact heq

public theorem permActHeadSym_isRigid (π : AtomPerm Atom) (c : HeadSym Atom Func IVar HVar) :
    (permActHeadSym π c).isRigid ↔ c.isRigid := by
  cases c <;> simp [permActHeadSym, HeadSym.isRigid]

public theorem hseq_eq_map (s : Hedge Atom Func IVar HVar) :
    hseq s = s.map headElem := by rfl

@[simp] public theorem hseq_nil :
    hseq ([] : Hedge Atom Func IVar HVar) = [] := by rfl

@[simp] public theorem hseq_cons (r : HedgeElem Atom HVar (Term Atom Func IVar HVar))
    (s : Hedge Atom Func IVar HVar) :
    hseq (r :: s) = headElem r :: hseq s := by rfl

@[simp] public theorem hseq_append (s₁ s₂ : Hedge Atom Func IVar HVar) :
    hseq (s₁ ++ s₂) = hseq s₁ ++ hseq s₂ := by simp [hseq]

@[simp] public theorem length_hseq (s : Hedge Atom Func IVar HVar) :
    (hseq s).length = s.length := by simp [hseq]

public theorem hseq_permActHedge (π : AtomPerm Atom) (s : Hedge Atom Func IVar HVar) :
    hseq (permActHedge π s) = (hseq s).map (permActHeadSym π) := by
  induction s with
  | nil => simp
  | cons r rest ih => simp [headElem_permAct, ih]

/-! ### Syntactic counts, atoms, and variables -/

mutual
  /-- Count of function symbol and abstraction occurrences in an individual term. -/
  public def funcAbsCountTerm : Term Atom Func IVar HVar → ℕ
    | .atom _ => 0
    | .ivar _ _ => 0
    | .abs _ t => 1 + funcAbsCountTerm t
    | .app _ args => 1 + funcAbsCountHedge args

  /-- Count of function symbol and abstraction occurrences in a hedge element. -/
  public def funcAbsCountElem : HedgeElem Atom HVar (Term Atom Func IVar HVar) → ℕ
    | .hvar _ _ => 0
    | .term t => funcAbsCountTerm t

  /-- Count of function symbol and abstraction occurrences in a hedge. -/
  public def funcAbsCountHedge : Hedge Atom Func IVar HVar → ℕ
    | [] => 0
    | r :: s => funcAbsCountElem r + funcAbsCountHedge s
end

@[simp] public theorem funcAbsCountTerm_atom (a : Atom) :
    funcAbsCountTerm (Term.atom (Func := Func) (IVar := IVar) (HVar := HVar) a) = 0 := by
  rw [funcAbsCountTerm]

@[simp] public theorem funcAbsCountTerm_ivar (π : AtomPerm Atom) (x : IVar) :
    funcAbsCountTerm (Term.ivar (Func := Func) (HVar := HVar) π x) = 0 := by rw [funcAbsCountTerm]

@[simp] public theorem funcAbsCountTerm_abs (a : Atom) (t : Term Atom Func IVar HVar) :
    funcAbsCountTerm (.abs a t) = 1 + funcAbsCountTerm t := by rw [funcAbsCountTerm]

@[simp] public theorem funcAbsCountTerm_app (f : Func) (s : Hedge Atom Func IVar HVar) :
    funcAbsCountTerm (.app f s) = 1 + funcAbsCountHedge s := by rw [funcAbsCountTerm]

@[simp] public theorem funcAbsCountElem_hvar (π : AtomPerm Atom) (X : HVar) :
    funcAbsCountElem (HedgeElem.hvar (α := Term Atom Func IVar HVar) π X) = 0 := by
  rw [funcAbsCountElem]

@[simp] public theorem funcAbsCountElem_term (t : Term Atom Func IVar HVar) :
    funcAbsCountElem (.term t) = funcAbsCountTerm t := by rw [funcAbsCountElem]

@[simp] public theorem funcAbsCountHedge_nil :
    funcAbsCountHedge ([] : Hedge Atom Func IVar HVar) = 0 := by rw [funcAbsCountHedge]

@[simp] public theorem funcAbsCountHedge_cons
    (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) (s : Hedge Atom Func IVar HVar) :
    funcAbsCountHedge (r :: s) = funcAbsCountElem r + funcAbsCountHedge s := by
  rw [funcAbsCountHedge]

@[simp] public theorem funcAbsCountHedge_append (s₁ s₂ : Hedge Atom Func IVar HVar) :
    funcAbsCountHedge (s₁ ++ s₂) = funcAbsCountHedge s₁ + funcAbsCountHedge s₂ := by
  induction s₁ with
  | nil => simp
  | cons r rest ih => simp [ih, Nat.add_assoc]

public theorem funcAbsCount_permAct_all (π : AtomPerm Atom) :
    (∀ t : Term Atom Func IVar HVar, funcAbsCountTerm (permActTerm π t) = funcAbsCountTerm t) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      funcAbsCountElem (permActElem π r) = funcAbsCountElem r) ∧
    (∀ s : Hedge Atom Func IVar HVar,
      funcAbsCountHedge (permActHedge π s) = funcAbsCountHedge s) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp_all

@[simp] public theorem funcAbsCountTerm_permAct (π : AtomPerm Atom)
    (t : Term Atom Func IVar HVar) :
    funcAbsCountTerm (permActTerm π t) = funcAbsCountTerm t :=
  (funcAbsCount_permAct_all π).1 t

mutual
  /-- Count of hedge variable occurrences inside an individual term. -/
  public def hvarCountTerm : Term Atom Func IVar HVar → ℕ
    | .atom _ => 0
    | .ivar _ _ => 0
    | .abs _ t => hvarCountTerm t
    | .app _ args => hvarCountHedge args

  /-- Count of hedge variable occurrences inside a hedge element. -/
  public def hvarCountElem : HedgeElem Atom HVar (Term Atom Func IVar HVar) → ℕ
    | .hvar _ _ => 1
    | .term t => hvarCountTerm t

  /-- Count of hedge variable occurrences inside a hedge. -/
  public def hvarCountHedge : Hedge Atom Func IVar HVar → ℕ
    | [] => 0
    | r :: s => hvarCountElem r + hvarCountHedge s
end

@[simp] public theorem hvarCountElem_hvar (π : AtomPerm Atom) (X : HVar) :
    hvarCountElem (Func := Func) (IVar := IVar) (.hvar π X) = 1 := by rw [hvarCountElem]

@[simp] public theorem hvarCountElem_term (t : Term Atom Func IVar HVar) :
    hvarCountElem (.term t) = hvarCountTerm t := by rw [hvarCountElem]

@[simp] public theorem hvarCountHedge_nil :
    hvarCountHedge ([] : Hedge Atom Func IVar HVar) = 0 := by rw [hvarCountHedge]

@[simp] public theorem hvarCountHedge_cons
    (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) (s : Hedge Atom Func IVar HVar) :
    hvarCountHedge (r :: s) = hvarCountElem r + hvarCountHedge s := by rw [hvarCountHedge]

@[simp] public theorem hvarCountHedge_append (s₁ s₂ : Hedge Atom Func IVar HVar) :
    hvarCountHedge (s₁ ++ s₂) = hvarCountHedge s₁ + hvarCountHedge s₂ := by
  induction s₁ with
  | nil => simp
  | cons r rest ih => simp [ih, Nat.add_assoc]

mutual
  /-- Set of atoms occurring in an individual term (`Atoms(t)`). -/
  public noncomputable def atomsTerm [DecidableEq Atom] :
      Term Atom Func IVar HVar → Finset Atom
    | .atom a => {a}
    | .ivar π _ => AtomPerm.supp π
    | .abs a t => insert a (atomsTerm t)
    | .app _ args => atomsHedge args

  /-- Set of atoms occurring in a hedge element. -/
  public noncomputable def atomsElem [DecidableEq Atom] :
      HedgeElem Atom HVar (Term Atom Func IVar HVar) → Finset Atom
    | .hvar π _ => AtomPerm.supp π
    | .term t => atomsTerm t

  /-- Set of atoms occurring in a hedge (`Atoms(s̃)`). -/
  public noncomputable def atomsHedge [DecidableEq Atom] :
      Hedge Atom Func IVar HVar → Finset Atom
    | [] => ∅
    | r :: s => atomsElem r ∪ atomsHedge s
end

@[simp] public theorem atomsTerm_atom [DecidableEq Atom] (a : Atom) :
    atomsTerm (Term.atom (Func := Func) (IVar := IVar) (HVar := HVar) a) = {a} := by rw [atomsTerm]

@[simp] public theorem atomsTerm_ivar [DecidableEq Atom] (π : AtomPerm Atom) (x : IVar) :
    atomsTerm (Term.ivar (Func := Func) (HVar := HVar) π x) = AtomPerm.supp π := by rw [atomsTerm]

@[simp] public theorem atomsTerm_abs [DecidableEq Atom] (a : Atom)
    (t : Term Atom Func IVar HVar) :
    atomsTerm (.abs a t) = insert a (atomsTerm t) := by rw [atomsTerm]

@[simp] public theorem atomsTerm_app [DecidableEq Atom] (f : Func)
    (s : Hedge Atom Func IVar HVar) :
    atomsTerm (.app f s) = atomsHedge s := by rw [atomsTerm]

@[simp] public theorem atomsElem_hvar [DecidableEq Atom] (π : AtomPerm Atom) (X : HVar) :
    atomsElem (HedgeElem.hvar (α := Term Atom Func IVar HVar) π X) = AtomPerm.supp π := by
  rw [atomsElem]

@[simp] public theorem atomsElem_term [DecidableEq Atom] (t : Term Atom Func IVar HVar) :
    atomsElem (.term t) = atomsTerm t := by rw [atomsElem]

@[simp] public theorem atomsHedge_nil [DecidableEq Atom] :
    atomsHedge ([] : Hedge Atom Func IVar HVar) = ∅ := by rw [atomsHedge]

@[simp] public theorem atomsHedge_cons [DecidableEq Atom]
    (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) (s : Hedge Atom Func IVar HVar) :
    atomsHedge (r :: s) = atomsElem r ∪ atomsHedge s := by rw [atomsHedge]

@[simp] public theorem atomsHedge_append [DecidableEq Atom] (s₁ s₂ : Hedge Atom Func IVar HVar) :
    atomsHedge (s₁ ++ s₂) = atomsHedge s₁ ∪ atomsHedge s₂ := by
  induction s₁ with
  | nil => simp
  | cons r rest ih => simp [ih, Finset.union_assoc]

public theorem atoms_permAct_subset_all [DecidableEq Atom] {A : Finset Atom}
    {π : AtomPerm Atom} (hπ : AtomPerm.IsBasedOn A π) :
    (∀ t : Term Atom Func IVar HVar, atomsTerm t ⊆ A → atomsTerm (permActTerm π t) ⊆ A) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      atomsElem r ⊆ A → atomsElem (permActElem π r) ⊆ A) ∧
    (∀ s : Hedge Atom Func IVar HVar,
      atomsHedge s ⊆ A → atomsHedge (permActHedge π s) ⊆ A) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a ha
    have haA : a ∈ A := ha (Finset.mem_singleton_self a)
    simpa using AtomPerm.apply_mem_of_isBasedOn hπ haA
  · intro π' x hπ'
    exact AtomPerm.isBasedOn_mul hπ hπ'
  · intro a t ih h
    simp only [permActTerm_abs, atomsTerm_abs, Finset.insert_subset_iff] at h ⊢
    exact ⟨AtomPerm.apply_mem_of_isBasedOn hπ h.1, ih h.2⟩
  · intro f s ih hs
    exact ih hs
  · intro π' X hπ'
    exact AtomPerm.isBasedOn_mul hπ hπ'
  · intro t ih ht
    exact ih ht
  · intro _
    simp
  · intro r s ihr ihs hrs
    simp only [permActHedge_cons, atomsHedge_cons, Finset.union_subset_iff] at hrs ⊢
    exact ⟨ihr hrs.1, ihs hrs.2⟩

mutual
  /-- Set of variables occurring in an individual term. -/
  public def varsTerm [DecidableEq IVar] [DecidableEq HVar] :
      Term Atom Func IVar HVar → Finset (Var IVar HVar)
    | .atom _ => ∅
    | .ivar _ x => {.ivar x}
    | .abs _ t => varsTerm t
    | .app _ args => varsHedge args

  /-- Set of variables occurring in a hedge element. -/
  public def varsElem [DecidableEq IVar] [DecidableEq HVar] :
      HedgeElem Atom HVar (Term Atom Func IVar HVar) → Finset (Var IVar HVar)
    | .hvar _ X => {.hvar X}
    | .term t => varsTerm t

  /-- Set of variables occurring in a hedge. -/
  public def varsHedge [DecidableEq IVar] [DecidableEq HVar] :
      Hedge Atom Func IVar HVar → Finset (Var IVar HVar)
    | [] => ∅
    | r :: s => varsElem r ∪ varsHedge s
end

@[simp] public theorem varsTerm_atom [DecidableEq IVar] [DecidableEq HVar] (a : Atom) :
    varsTerm (Term.atom (Func := Func) (IVar := IVar) (HVar := HVar) a) = ∅ := by rw [varsTerm]

@[simp] public theorem varsTerm_ivar [DecidableEq IVar] [DecidableEq HVar]
    (π : AtomPerm Atom) (x : IVar) :
    varsTerm (Term.ivar (Func := Func) (HVar := HVar) π x) = {.ivar x} := by rw [varsTerm]

@[simp] public theorem varsTerm_abs [DecidableEq IVar] [DecidableEq HVar]
    (a : Atom) (t : Term Atom Func IVar HVar) :
    varsTerm (.abs a t) = varsTerm t := by rw [varsTerm]

@[simp] public theorem varsTerm_app [DecidableEq IVar] [DecidableEq HVar]
    (f : Func) (s : Hedge Atom Func IVar HVar) :
    varsTerm (.app f s) = varsHedge s := by rw [varsTerm]

@[simp] public theorem varsElem_hvar [DecidableEq IVar] [DecidableEq HVar]
    (π : AtomPerm Atom) (X : HVar) :
    varsElem (HedgeElem.hvar (α := Term Atom Func IVar HVar) π X) = {.hvar X} := by rw [varsElem]

@[simp] public theorem varsElem_term [DecidableEq IVar] [DecidableEq HVar]
    (t : Term Atom Func IVar HVar) :
    varsElem (.term t) = varsTerm t := by rw [varsElem]

@[simp] public theorem varsHedge_nil [DecidableEq IVar] [DecidableEq HVar] :
    varsHedge ([] : Hedge Atom Func IVar HVar) = ∅ := by rw [varsHedge]

@[simp] public theorem varsHedge_cons [DecidableEq IVar] [DecidableEq HVar]
    (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) (s : Hedge Atom Func IVar HVar) :
    varsHedge (r :: s) = varsElem r ∪ varsHedge s := by rw [varsHedge]

@[simp] public theorem varsHedge_append [DecidableEq IVar] [DecidableEq HVar]
    (s₁ s₂ : Hedge Atom Func IVar HVar) :
    varsHedge (s₁ ++ s₂) = varsHedge s₁ ∪ varsHedge s₂ := by
  induction s₁ with
  | nil => simp
  | cons r rest ih => simp [ih, Finset.union_assoc]

public theorem vars_permAct_all [DecidableEq IVar] [DecidableEq HVar] (π : AtomPerm Atom) :
    (∀ t : Term Atom Func IVar HVar, varsTerm (permActTerm π t) = varsTerm t) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      varsElem (permActElem π r) = varsElem r) ∧
    (∀ s : Hedge Atom Func IVar HVar, varsHedge (permActHedge π s) = varsHedge s) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp_all

@[simp] public theorem varsTerm_permAct [DecidableEq IVar] [DecidableEq HVar]
    (π : AtomPerm Atom) (t : Term Atom Func IVar HVar) :
    varsTerm (permActTerm π t) = varsTerm t := (vars_permAct_all π).1 t

@[simp] public theorem varsHedge_permAct [DecidableEq IVar] [DecidableEq HVar]
    (π : AtomPerm Atom) (s : Hedge Atom Func IVar HVar) :
    varsHedge (permActHedge π s) = varsHedge s := (vars_permAct_all π).2.2 s

/-- A hedge is `A`-based iff all atoms occurring in it belong to `A`. -/
public def Hedge.IsBasedOn [DecidableEq Atom] (A : Finset Atom)
    (s : Hedge Atom Func IVar HVar) : Prop :=
  atomsHedge s ⊆ A

public theorem Hedge.isBasedOn_iff [DecidableEq Atom] {A : Finset Atom}
    {s : Hedge Atom Func IVar HVar} : Hedge.IsBasedOn A s ↔ atomsHedge s ⊆ A := Iff.rfl

/-- An individual term is `A`-based iff all atoms occurring in it belong to `A`. -/
public def Term.IsBasedOn [DecidableEq Atom] (A : Finset Atom)
    (t : Term Atom Func IVar HVar) : Prop :=
  atomsTerm t ⊆ A

public theorem Term.isBasedOn_iff [DecidableEq Atom] {A : Finset Atom}
    {t : Term Atom Func IVar HVar} : Term.IsBasedOn A t ↔ atomsTerm t ⊆ A := Iff.rfl

end TermBasics

/-! ### Finite-domain well-sorted substitutions -/

/-- Well-sorted finite-domain substitutions: individual variables map to individual terms
and hedge variables map to hedges, with all but finitely many variables mapped to their
identity suspension. -/
@[ext] public structure Subst (Atom Func IVar HVar : Type*) where
  /-- Assignment for individual variables. -/
  ivarMap : IVar → Term Atom Func IVar HVar
  /-- Assignment for hedge variables. -/
  hvarMap : HVar → Hedge Atom Func IVar HVar
  /-- Only finitely many individual variables are instantiated non-trivially. -/
  finDomIVar : {x : IVar | ivarMap x ≠ Term.ivar 1 x}.Finite
  /-- Only finitely many hedge variables are instantiated non-trivially. -/
  finDomHVar : {X : HVar | hvarMap X ≠ [HedgeElem.hvar 1 X]}.Finite

namespace Subst

section Basic

variable {Atom Func IVar HVar : Type*}

/-- The identity substitution (`id`). -/
public def id : Subst Atom Func IVar HVar where
  ivarMap x := Term.ivar 1 x
  hvarMap X := [HedgeElem.hvar 1 X]
  finDomIVar := by simp
  finDomHVar := by simp

@[simp] public theorem id_ivarMap (x : IVar) :
    (Subst.id (Atom := Atom) (Func := Func) (IVar := IVar) (HVar := HVar)).ivarMap x =
      Term.ivar 1 x := by rfl

@[simp] public theorem id_hvarMap (X : HVar) :
    (Subst.id (Atom := Atom) (Func := Func) (IVar := IVar) (HVar := HVar)).hvarMap X =
      [HedgeElem.hvar 1 X] := by rfl

/-- Single-variable substitution `{x ↦ t}` for an individual variable. -/
public def singleIVar [DecidableEq IVar] (x : IVar) (t : Term Atom Func IVar HVar) :
    Subst Atom Func IVar HVar where
  ivarMap y := if y = x then t else Term.ivar 1 y
  hvarMap X := [HedgeElem.hvar 1 X]
  finDomIVar := by
    refine (Set.finite_singleton x).subset ?_
    intro y hy
    simp only [Set.mem_ofPred_eq, ne_eq] at hy
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    exact hy (by simp [hne])
  finDomHVar := by simp

@[simp] public theorem singleIVar_ivarMap [DecidableEq IVar]
    (x y : IVar) (t : Term Atom Func IVar HVar) :
    (singleIVar x t).ivarMap y = if y = x then t else Term.ivar 1 y := by rfl

@[simp] public theorem singleIVar_hvarMap [DecidableEq IVar]
    (x : IVar) (t : Term Atom Func IVar HVar) (X : HVar) :
    (singleIVar x t).hvarMap X = [HedgeElem.hvar 1 X] := by rfl

/-- Single-variable substitution `{X ↦ s}` for a hedge variable. -/
public def singleHVar [DecidableEq HVar] (X : HVar) (s : Hedge Atom Func IVar HVar) :
    Subst Atom Func IVar HVar where
  ivarMap x := Term.ivar 1 x
  hvarMap Y := if Y = X then s else [HedgeElem.hvar 1 Y]
  finDomIVar := by simp
  finDomHVar := by
    refine (Set.finite_singleton X).subset ?_
    intro Y hY
    simp only [Set.mem_ofPred_eq, ne_eq] at hY
    by_contra hne
    rw [Set.mem_singleton_iff] at hne
    exact hY (by simp [hne])

@[simp] public theorem singleHVar_ivarMap [DecidableEq HVar]
    (X : HVar) (s : Hedge Atom Func IVar HVar) (x : IVar) :
    (singleHVar X s).ivarMap x = Term.ivar 1 x := by rfl

@[simp] public theorem singleHVar_hvarMap [DecidableEq HVar]
    (X Y : HVar) (s : Hedge Atom Func IVar HVar) :
    (singleHVar X s).hvarMap Y = if Y = X then s else [HedgeElem.hvar 1 Y] := by rfl

/-- Apply a substitution to an arbitrary variable `χ`, returning a hedge. -/
public def applyVar (σ : Subst Atom Func IVar HVar) :
    Var IVar HVar → Hedge Atom Func IVar HVar
  | .ivar x => [HedgeElem.term (σ.ivarMap x)]
  | .hvar X => σ.hvarMap X

@[simp] public theorem applyVar_ivar (σ : Subst Atom Func IVar HVar) (x : IVar) :
    σ.applyVar (.ivar x) = [HedgeElem.term (σ.ivarMap x)] := by rfl

@[simp] public theorem applyVar_hvar (σ : Subst Atom Func IVar HVar) (X : HVar) :
    σ.applyVar (.hvar X) = σ.hvarMap X := by rfl

mutual
  /-- Apply a substitution to an individual term (`t σ`). -/
  public def applyTerm (σ : Subst Atom Func IVar HVar) :
      Term Atom Func IVar HVar → Term Atom Func IVar HVar
    | .atom a => .atom a
    | .ivar π x => permActTerm π (σ.ivarMap x)
    | .abs a t => .abs a (applyTerm σ t)
    | .app f args => .app f (applyHedge σ args)

  /-- Apply a substitution to a hedge element (`r σ`), flattening hedge suspensions. -/
  public def applyElem (σ : Subst Atom Func IVar HVar) :
      HedgeElem Atom HVar (Term Atom Func IVar HVar) → Hedge Atom Func IVar HVar
    | .hvar π X => permActHedge π (σ.hvarMap X)
    | .term t => [.term (applyTerm σ t)]

  /-- Apply a substitution to a flat hedge (`s̃ σ`). -/
  public def applyHedge (σ : Subst Atom Func IVar HVar) :
      Hedge Atom Func IVar HVar → Hedge Atom Func IVar HVar
    | [] => []
    | r :: s => applyElem σ r ++ applyHedge σ s
end

@[simp] public theorem applyTerm_atom (σ : Subst Atom Func IVar HVar) (a : Atom) :
    σ.applyTerm (.atom a) = .atom a := by rw [applyTerm]

@[simp] public theorem applyTerm_ivar (σ : Subst Atom Func IVar HVar)
    (π : AtomPerm Atom) (x : IVar) :
    σ.applyTerm (.ivar π x) = permActTerm π (σ.ivarMap x) := by rw [applyTerm]

@[simp] public theorem applyTerm_abs (σ : Subst Atom Func IVar HVar) (a : Atom)
    (t : Term Atom Func IVar HVar) :
    σ.applyTerm (.abs a t) = .abs a (σ.applyTerm t) := by rw [applyTerm]

@[simp] public theorem applyTerm_app (σ : Subst Atom Func IVar HVar) (f : Func)
    (s : Hedge Atom Func IVar HVar) :
    σ.applyTerm (.app f s) = .app f (σ.applyHedge s) := by rw [applyTerm]

@[simp] public theorem applyElem_hvar (σ : Subst Atom Func IVar HVar)
    (π : AtomPerm Atom) (X : HVar) :
    σ.applyElem (.hvar π X) = permActHedge π (σ.hvarMap X) := by rw [applyElem]

@[simp] public theorem applyElem_term (σ : Subst Atom Func IVar HVar)
    (t : Term Atom Func IVar HVar) :
    σ.applyElem (.term t) = [.term (σ.applyTerm t)] := by rw [applyElem]

@[simp] public theorem applyHedge_nil (σ : Subst Atom Func IVar HVar) :
    σ.applyHedge [] = [] := by rw [applyHedge]

@[simp] public theorem applyHedge_cons (σ : Subst Atom Func IVar HVar)
    (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) (s : Hedge Atom Func IVar HVar) :
    σ.applyHedge (r :: s) = σ.applyElem r ++ σ.applyHedge s := by rw [applyHedge]

@[simp] public theorem applyHedge_append (σ : Subst Atom Func IVar HVar)
    (s₁ s₂ : Hedge Atom Func IVar HVar) :
    σ.applyHedge (s₁ ++ s₂) = σ.applyHedge s₁ ++ σ.applyHedge s₂ := by
  induction s₁ with
  | nil => simp
  | cons r rest ih => simp [ih, List.append_assoc]

public theorem apply_id_all :
    (∀ t : Term Atom Func IVar HVar, Subst.id.applyTerm t = t) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar), Subst.id.applyElem r = [r]) ∧
    (∀ s : Hedge Atom Func IVar HVar, Subst.id.applyHedge s = s) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp_all

@[simp] public theorem applyTerm_id (t : Term Atom Func IVar HVar) :
    Subst.id.applyTerm t = t := apply_id_all.1 t

@[simp] public theorem applyElem_id (r : HedgeElem Atom HVar (Term Atom Func IVar HVar)) :
    Subst.id.applyElem r = [r] := apply_id_all.2.1 r

@[simp] public theorem applyHedge_id (s : Hedge Atom Func IVar HVar) :
    Subst.id.applyHedge s = s := apply_id_all.2.2 s

/-- Permutations commute with substitution application. -/
public theorem apply_permAct_all (σ : Subst Atom Func IVar HVar) (π : AtomPerm Atom) :
    (∀ t : Term Atom Func IVar HVar,
      σ.applyTerm (permActTerm π t) = permActTerm π (σ.applyTerm t)) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      σ.applyElem (permActElem π r) = permActHedge π (σ.applyElem r)) ∧
    (∀ s : Hedge Atom Func IVar HVar,
      σ.applyHedge (permActHedge π s) = permActHedge π (σ.applyHedge s)) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a; simp
  · intro π' x; simp [permActTerm_mul]
  · intro a t ih; simp [ih]
  · intro f s ih; simp [ih]
  · intro π' X; simp [permActHedge_mul]
  · intro t ih; simp [ih]
  · simp
  · intro r s ihr ihs; simp [ihr, ihs]

public theorem applyTerm_permAct (σ : Subst Atom Func IVar HVar) (π : AtomPerm Atom)
    (t : Term Atom Func IVar HVar) :
    σ.applyTerm (permActTerm π t) = permActTerm π (σ.applyTerm t) :=
  (apply_permAct_all σ π).1 t

public theorem applyHedge_permAct (σ : Subst Atom Func IVar HVar) (π : AtomPerm Atom)
    (s : Hedge Atom Func IVar HVar) :
    σ.applyHedge (permActHedge π s) = permActHedge π (σ.applyHedge s) :=
  (apply_permAct_all σ π).2.2 s

/-- Composition of substitutions `(σ.comp τ)`, applying `σ` first and then `τ`. -/
public def comp (σ τ : Subst Atom Func IVar HVar) : Subst Atom Func IVar HVar where
  ivarMap x := τ.applyTerm (σ.ivarMap x)
  hvarMap X := τ.applyHedge (σ.hvarMap X)
  finDomIVar := by
    refine (σ.finDomIVar.union τ.finDomIVar).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, ne_eq] at hx
    by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
    exact hx (by simp [hmem.1, hmem.2])
  finDomHVar := by
    refine (σ.finDomHVar.union τ.finDomHVar).subset ?_
    intro X hX
    simp only [Set.mem_ofPred_eq, ne_eq] at hX
    by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
    exact hX (by simp [hmem.1, hmem.2])

@[simp] public theorem comp_ivarMap (σ τ : Subst Atom Func IVar HVar) (x : IVar) :
    (σ.comp τ).ivarMap x = τ.applyTerm (σ.ivarMap x) := by rfl

@[simp] public theorem comp_hvarMap (σ τ : Subst Atom Func IVar HVar) (X : HVar) :
    (σ.comp τ).hvarMap X = τ.applyHedge (σ.hvarMap X) := by rfl

public theorem applyVar_comp (σ τ : Subst Atom Func IVar HVar) (χ : Var IVar HVar) :
    (σ.comp τ).applyVar χ = τ.applyHedge (σ.applyVar χ) := by cases χ <;> simp

public theorem apply_comp_all (σ τ : Subst Atom Func IVar HVar) :
    (∀ t : Term Atom Func IVar HVar,
      (σ.comp τ).applyTerm t = τ.applyTerm (σ.applyTerm t)) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      (σ.comp τ).applyElem r = τ.applyHedge (σ.applyElem r)) ∧
    (∀ s : Hedge Atom Func IVar HVar,
      (σ.comp τ).applyHedge s = τ.applyHedge (σ.applyHedge s)) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a; simp
  · intro π x; simp [applyTerm_permAct]
  · intro a t ih; simp [ih]
  · intro f s ih; simp [ih]
  · intro π X; simp [applyHedge_permAct]
  · intro t ih; simp [ih]
  · simp
  · intro r s ihr ihs; simp [ihr, ihs]

public theorem applyTerm_comp (σ τ : Subst Atom Func IVar HVar) (t : Term Atom Func IVar HVar) :
    (σ.comp τ).applyTerm t = τ.applyTerm (σ.applyTerm t) := (apply_comp_all σ τ).1 t

public theorem applyHedge_comp (σ τ : Subst Atom Func IVar HVar) (s : Hedge Atom Func IVar HVar) :
    (σ.comp τ).applyHedge s = τ.applyHedge (σ.applyHedge s) := (apply_comp_all σ τ).2.2 s

@[simp] public theorem comp_id (σ : Subst Atom Func IVar HVar) : σ.comp Subst.id = σ := by
  ext x <;> simp

@[simp] public theorem id_comp (σ : Subst Atom Func IVar HVar) : Subst.id.comp σ = σ := by
  ext x <;> simp

public theorem comp_assoc (σ₁ σ₂ σ₃ : Subst Atom Func IVar HVar) :
    (σ₁.comp σ₂).comp σ₃ = σ₁.comp (σ₂.comp σ₃) := by
  ext x
  · simp [applyTerm_comp]
  · simp [applyHedge_comp]

/-- Finite domain `Dom(σ)` of a substitution. -/
public noncomputable def dom (σ : Subst Atom Func IVar HVar) : Finset (Var IVar HVar) := by
  classical
  exact σ.finDomIVar.toFinset.image Var.ivar ∪ σ.finDomHVar.toFinset.image Var.hvar

public theorem mem_dom_ivar {σ : Subst Atom Func IVar HVar} {x : IVar} :
    Var.ivar x ∈ σ.dom ↔ σ.ivarMap x ≠ Term.ivar 1 x := by
  classical
  simp [dom]

public theorem mem_dom_hvar {σ : Subst Atom Func IVar HVar} {X : HVar} :
    Var.hvar X ∈ σ.dom ↔ σ.hvarMap X ≠ [HedgeElem.hvar 1 X] := by
  classical
  simp [dom]

public theorem applyVar_eq_of_notMem_dom {σ : Subst Atom Func IVar HVar} {χ : Var IVar HVar}
    (h : χ ∉ σ.dom) : σ.applyVar χ = Hedge.ofVar 1 χ := by
  cases χ with
  | ivar x =>
    have hx : σ.ivarMap x = Term.ivar 1 x := by
      by_contra hne; exact h (mem_dom_ivar.mpr hne)
    simp [Hedge.ofVar, hx]
  | hvar X =>
    have hX : σ.hvarMap X = [HedgeElem.hvar 1 X] := by
      by_contra hne; exact h (mem_dom_hvar.mpr hne)
    simp [Hedge.ofVar, hX]

/-- Two substitutions agreeing on all variables occurring in a term or hedge have the
same effect on it. -/
public theorem apply_eq_of_eq_on_vars_all [DecidableEq IVar] [DecidableEq HVar]
    {σ₁ σ₂ : Subst Atom Func IVar HVar} :
    (∀ t : Term Atom Func IVar HVar,
      (∀ x, Var.ivar x ∈ varsTerm t → σ₁.ivarMap x = σ₂.ivarMap x) →
      (∀ X, Var.hvar X ∈ varsTerm t → σ₁.hvarMap X = σ₂.hvarMap X) →
      σ₁.applyTerm t = σ₂.applyTerm t) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      (∀ x, Var.ivar x ∈ varsElem r → σ₁.ivarMap x = σ₂.ivarMap x) →
      (∀ X, Var.hvar X ∈ varsElem r → σ₁.hvarMap X = σ₂.hvarMap X) →
      σ₁.applyElem r = σ₂.applyElem r) ∧
    (∀ s : Hedge Atom Func IVar HVar,
      (∀ x, Var.ivar x ∈ varsHedge s → σ₁.ivarMap x = σ₂.ivarMap x) →
      (∀ X, Var.hvar X ∈ varsHedge s → σ₁.hvarMap X = σ₂.hvarMap X) →
      σ₁.applyHedge s = σ₂.applyHedge s) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a _ _; rfl
  · intro π x hx _; simp [hx x (by simp)]
  · intro a t ih hx hX; simp [ih hx hX]
  · intro f s ih hx hX; simp [ih hx hX]
  · intro π X _ hX; simp [hX X (by simp)]
  · intro t ih hx hX; simp [ih hx hX]
  · intro _ _; rfl
  · intro r s ihr ihs hx hX
    simp only [applyHedge_cons]
    rw [ihr (fun x h ↦ hx x (by simp [h])) (fun X h ↦ hX X (by simp [h])),
      ihs (fun x h ↦ hx x (by simp [h])) (fun X h ↦ hX X (by simp [h]))]

public theorem applyHedge_eq_of_eq_on_vars [DecidableEq IVar] [DecidableEq HVar]
    {σ₁ σ₂ : Subst Atom Func IVar HVar} {s : Hedge Atom Func IVar HVar}
    (hx : ∀ x, Var.ivar x ∈ varsHedge s → σ₁.ivarMap x = σ₂.ivarMap x)
    (hX : ∀ X, Var.hvar X ∈ varsHedge s → σ₁.hvarMap X = σ₂.hvarMap X) :
    σ₁.applyHedge s = σ₂.applyHedge s :=
  apply_eq_of_eq_on_vars_all.2.2 s hx hX

public theorem applyHedge_eq_self_of_disjoint_dom [DecidableEq IVar] [DecidableEq HVar]
    {σ : Subst Atom Func IVar HVar} {s : Hedge Atom Func IVar HVar}
    (hdisj : Disjoint (varsHedge s) σ.dom) : σ.applyHedge s = s := by
  conv_rhs => rw [← applyHedge_id s]
  apply applyHedge_eq_of_eq_on_vars
  · intro x hx
    have hnot : Var.ivar x ∉ σ.dom := Finset.disjoint_left.mp hdisj hx
    by_contra hne; exact hnot (mem_dom_ivar.mpr hne)
  · intro X hX
    have hnot : Var.hvar X ∉ σ.dom := Finset.disjoint_left.mp hdisj hX
    by_contra hne; exact hnot (mem_dom_hvar.mpr hne)

/-- A substitution is `A`-based iff every term or hedge in its range is `A`-based. -/
public def IsBasedOn [DecidableEq Atom] (A : Finset Atom)
    (σ : Subst Atom Func IVar HVar) : Prop :=
  (∀ x, atomsTerm (σ.ivarMap x) ⊆ A) ∧ (∀ X, atomsHedge (σ.hvarMap X) ⊆ A)

public theorem isBasedOn_iff [DecidableEq Atom] {A : Finset Atom}
    {σ : Subst Atom Func IVar HVar} :
    σ.IsBasedOn A ↔ (∀ x, atomsTerm (σ.ivarMap x) ⊆ A) ∧ (∀ X, atomsHedge (σ.hvarMap X) ⊆ A) :=
  Iff.rfl

public theorem isBasedOn_applyVar [DecidableEq Atom] {A : Finset Atom}
    {σ : Subst Atom Func IVar HVar} (hσ : σ.IsBasedOn A) (χ : Var IVar HVar) :
    atomsHedge (σ.applyVar χ) ⊆ A := by
  cases χ with
  | ivar x => simpa using hσ.1 x
  | hvar X => exact hσ.2 X

public theorem isBasedOn_id [DecidableEq Atom] (A : Finset Atom) :
    (Subst.id (Atom := Atom) (Func := Func) (IVar := IVar) (HVar := HVar)).IsBasedOn A := by
  constructor <;> intro _ <;> simp

public theorem isBasedOn_singleIVar [DecidableEq Atom] [DecidableEq IVar]
    {A : Finset Atom} {x : IVar} {t : Term Atom Func IVar HVar} (ht : atomsTerm t ⊆ A) :
    (singleIVar x t).IsBasedOn A := by
  constructor
  · intro y; by_cases h : y = x <;> simp [h, ht]
  · intro X; simp

public theorem isBasedOn_singleHVar [DecidableEq Atom] [DecidableEq HVar]
    {A : Finset Atom} {X : HVar} {s : Hedge Atom Func IVar HVar} (hs : atomsHedge s ⊆ A) :
    (singleHVar X s).IsBasedOn A := by
  constructor
  · intro y; simp
  · intro Y; by_cases h : Y = X <;> simp [h, hs]

public theorem atoms_apply_subset_all [DecidableEq Atom] {A : Finset Atom}
    {σ : Subst Atom Func IVar HVar} (hσ : σ.IsBasedOn A) :
    (∀ t : Term Atom Func IVar HVar, atomsTerm t ⊆ A → atomsTerm (σ.applyTerm t) ⊆ A) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      atomsElem r ⊆ A → atomsHedge (σ.applyElem r) ⊆ A) ∧
    (∀ s : Hedge Atom Func IVar HVar,
      atomsHedge s ⊆ A → atomsHedge (σ.applyHedge s) ⊆ A) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a ha; exact ha
  · intro π x hπ; exact (atoms_permAct_subset_all hπ).1 (σ.ivarMap x) (hσ.1 x)
  · intro a t ih h
    simp only [applyTerm_abs, atomsTerm_abs, Finset.insert_subset_iff] at h ⊢
    exact ⟨h.1, ih h.2⟩
  · intro f s ih hs; exact ih hs
  · intro π X hπ; exact (atoms_permAct_subset_all hπ).2.2 (σ.hvarMap X) (hσ.2 X)
  · intro t ih ht; simp [ih ht]
  · intro _; simp
  · intro r s ihr ihs hrs
    simp only [atomsHedge_cons, Finset.union_subset_iff] at hrs
    simp [Finset.union_subset_iff, ihr hrs.1, ihs hrs.2]

public theorem isBasedOn_comp [DecidableEq Atom] {A : Finset Atom}
    {σ τ : Subst Atom Func IVar HVar} (hσ : σ.IsBasedOn A) (hτ : τ.IsBasedOn A) :
    (σ.comp τ).IsBasedOn A :=
  ⟨fun x ↦ (atoms_apply_subset_all hτ).1 _ (hσ.1 x),
   fun X ↦ (atoms_apply_subset_all hτ).2.2 _ (hσ.2 X)⟩

/-- All variables occurring in the range of a substitution (plus its domain). -/
public noncomputable def usedVars [DecidableEq IVar] [DecidableEq HVar]
    (σ : Subst Atom Func IVar HVar) : Finset (Var IVar HVar) :=
  σ.dom ∪ σ.dom.biUnion (fun χ ↦ varsHedge (σ.applyVar χ))

public theorem dom_subset_usedVars [DecidableEq IVar] [DecidableEq HVar]
    (σ : Subst Atom Func IVar HVar) : σ.dom ⊆ σ.usedVars :=
  Finset.subset_union_left

public theorem vars_apply_subset_all [DecidableEq IVar] [DecidableEq HVar]
    (σ : Subst Atom Func IVar HVar) :
    (∀ t : Term Atom Func IVar HVar, varsTerm (σ.applyTerm t) ⊆ varsTerm t ∪ σ.usedVars) ∧
    (∀ r : HedgeElem Atom HVar (Term Atom Func IVar HVar),
      varsHedge (σ.applyElem r) ⊆ varsElem r ∪ σ.usedVars) ∧
    (∀ s : Hedge Atom Func IVar HVar, varsHedge (σ.applyHedge s) ⊆ varsHedge s ∪ σ.usedVars) := by
  refine term_hedge_ind ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a; simp
  · intro π x
    by_cases hx : Var.ivar x ∈ σ.dom
    · intro v hv
      rw [applyTerm_ivar, varsTerm_permAct] at hv
      refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨.ivar x, hx, by simp [hv]⟩
    · have hEq : σ.ivarMap x = Term.ivar 1 x := by
        by_contra hne; exact hx (mem_dom_ivar.mpr hne)
      simp [hEq]
  · intro a t ih; simpa using ih
  · intro f s ih; simpa using ih
  · intro π X
    by_cases hX : Var.hvar X ∈ σ.dom
    · intro v hv
      rw [applyElem_hvar, varsHedge_permAct] at hv
      refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨.hvar X, hX, by simpa using hv⟩
    · have hEq : σ.hvarMap X = [HedgeElem.hvar 1 X] := by
        by_contra hne; exact hX (mem_dom_hvar.mpr hne)
      simp [hEq]
  · intro t ih; simpa using ih
  · simp
  · intro r s ihr ihs v hv
    simp only [applyHedge_cons, varsHedge_append, Finset.mem_union] at hv
    rcases hv with h | h
    · have := ihr h
      simp only [Finset.mem_union] at this ⊢
      rcases this with h1 | h2
      · exact Or.inl (Finset.mem_union_left _ h1)
      · exact Or.inr h2
    · have := ihs h
      simp only [Finset.mem_union] at this ⊢
      rcases this with h1 | h2
      · exact Or.inl (Finset.mem_union_right _ h1)
      · exact Or.inr h2

end Basic

end Subst

end Papers.arxiv_2509_25023

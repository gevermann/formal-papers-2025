module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.List.FinRange
import Mathlib.Data.ZMod.Basic

/-!
# State Transition Systems and Commutative STSs

Formalization of state transition systems (STSs), commutative STSs (CSTSs), one-sided STSs,
the reachable-state commutative monoid, partial-assignment evaluation (`δ^c[τ]`), literal-flipping
symmetry, concrete 1-only CSTSs (XOR, OR, cardinality thresholds, and modulo constraints), and the
product monoid isomorphism `group-lemma` from de Colnet, Szeider, and Zhang (`arXiv:2502.00434`).

## Main declarations

- `Papers.«arxiv-2502.00434».STS`: deterministic state transition system over a state type `S`, with
  `STS.delta`, `STS.IsCommutative`, `STS.IsOneOnly`, `STS.IsZeroOnly`, `STS.IsOneSided`,
  `STS.IsOneSided.isCommutative`, and state-equivalence transport `STS.equiv`.
- `Papers.«arxiv-2502.00434».exists_noncomm_sts_delta_append_ne`: 3-state non-commutative STS
  counterexample to concatenation congruence without commutativity.
- `Papers.«arxiv-2502.00434».STS.IsCommutative.delta_append_eq`, `delta_comm_append`, `delta_perm`,
  `delta_eq_iterate`: concatenation congruence, permutation invariance, and count formula for CSTSs.
- `Papers.«arxiv-2502.00434».STS.Reachable`, `STS.addState`, `STS.reachableAddCommMonoid`,
  `STS.deltaPartial`: commutative monoid on reachable states and partial-assignment evaluation.
- `Papers.«arxiv-2502.00434».flipAssignment`, `STS.Describes`, `STS.DescribesModFlip`,
  `IsSymmetric`,
  `IsLiteralSymmetric`, `HasStateSizeLe`, `HasOneSidedStateSizeLe`.
- `Papers.«arxiv-2502.00434».xorCSTS`, `orCSTS`, `cardGeCSTS`, `modCSTS`, `modCSTSAddEquiv`,
  `modCSTSFamilyAddEquiv`: concrete 1-only CSTSs and the product monoid isomorphism for modulo
  constraints.

## Source correspondence

- `section:STS` (`arXiv:2502.00434`): `STS`, `STS.delta`, `STS.IsCommutative`,
  `STS.IsCommutative.delta_append_eq`, `STS.Reachable`, `STS.addState`, `STS.Describes`,
  `STS.DescribesModFlip`, `HasStateSizeLe`.
- `STS-example` and Table 1: `xorCSTS`, `orCSTS`, `cardGeCSTS`, `modCSTS`.
- `N-def` and Section 5.1: `STS.q0`, `STS.q1`, `STS.deltaPartial`, `deltaPartial_union_disjoint`.
- `group-lemma`: `modCSTSAddEquiv`, `modCSTSFamilyAddEquiv`.

## Formalization notes

- In `section:STS` (`arXiv:2502.00434`), the concatenation-congruence lemma omits the
  assumption that the STS is commutative; `exists_noncomm_sts_delta_append_ne` refutes the
  unrestricted statement on a 3-state STS, and `STS.IsCommutative.delta_append_eq` proves the
  commutative version.
-/

public section

namespace Papers.arxiv_2502_00434

/-! ## Section 1: State Transition Systems and Commutativity -/

/-- A deterministic state transition system (STS) over a state type `S` with Boolean transition
maps `f0`, `f1`, start state `start`, and accepting set `accepting`. -/
@[ext]
structure STS (S : Type*) where
  /-- Transition function on input bit `false` (`0`). -/
  f0 : S → S
  /-- Transition function on input bit `true` (`1`). -/
  f1 : S → S
  /-- Initial state. -/
  start : S
  /-- Set of accepting states. -/
  accepting : Set S

section STSBasic

variable {S : Type*}

/-- Single-bit transition of an STS `A` from state `s` on bit `b`. -/
@[expose] def STS.step (A : STS S) (s : S) (b : Bool) : S :=
  if b then A.f1 s else A.f0 s

lemma STS.step_def (A : STS S) (s : S) (b : Bool) :
    A.step s b = if b then A.f1 s else A.f0 s := by rfl

@[simp, grind =]
lemma STS.step_false (A : STS S) (s : S) : A.step s false = A.f0 s := by rfl

@[simp, grind =]
lemma STS.step_true (A : STS S) (s : S) : A.step s true = A.f1 s := by rfl

/-- Extended transition function of an STS `A` starting from an arbitrary state `s`. -/
@[expose] def STS.deltaFrom (A : STS S) (s : S) (l : List Bool) : S :=
  l.foldl A.step s

lemma STS.deltaFrom_def (A : STS S) (s : S) (l : List Bool) :
    A.deltaFrom s l = l.foldl A.step s := by rfl

lemma STS.deltaFrom_nil (A : STS S) (s : S) : A.deltaFrom s [] = s := by rfl

lemma STS.deltaFrom_cons (A : STS S) (s : S) (b : Bool) (l : List Bool) :
    A.deltaFrom s (b :: l) = A.deltaFrom (A.step s b) l := by rfl

lemma STS.deltaFrom_append (A : STS S) (s : S) (l₁ l₂ : List Bool) :
    A.deltaFrom s (l₁ ++ l₂) = A.deltaFrom (A.deltaFrom s l₁) l₂ :=
  List.foldl_append

/-- Extended transition function `δ_A : List Bool → S` starting from `A.start`. -/
@[expose] def STS.delta (A : STS S) (l : List Bool) : S :=
  l.foldl (fun s b ↦ if b then A.f1 s else A.f0 s) A.start

lemma STS.delta_def (A : STS S) (l : List Bool) :
    A.delta l = l.foldl (fun s b ↦ if b then A.f1 s else A.f0 s) A.start := by rfl

lemma STS.delta_eq_deltaFrom (A : STS S) (l : List Bool) :
    A.delta l = A.deltaFrom A.start l := by rfl

@[simp, grind =]
lemma STS.delta_nil (A : STS S) : A.delta [] = A.start := by rfl

@[simp, grind =]
lemma STS.delta_append (A : STS S) (l₁ l₂ : List Bool) :
    A.delta (l₁ ++ l₂) = A.deltaFrom (A.delta l₁) l₂ :=
  List.foldl_append

@[grind =]
lemma STS.delta_append_singleton_false (A : STS S) (l : List Bool) :
    A.delta (l ++ [false]) = A.f0 (A.delta l) := by
  simp only [STS.delta_eq_deltaFrom, STS.deltaFrom_append, STS.deltaFrom_cons, STS.deltaFrom_nil,
    STS.step_false]

@[grind =]
lemma STS.delta_append_singleton_true (A : STS S) (l : List Bool) :
    A.delta (l ++ [true]) = A.f1 (A.delta l) := by
  simp only [STS.delta_eq_deltaFrom, STS.deltaFrom_append, STS.deltaFrom_cons, STS.deltaFrom_nil,
    STS.step_true]

/-- An STS `A` is commutative (a CSTS) when `f0` and `f1` commute at every state. -/
@[expose] def STS.IsCommutative (A : STS S) : Prop :=
  ∀ s, A.f0 (A.f1 s) = A.f1 (A.f0 s)

@[simp, grind =]
lemma STS.isCommutative_iff (A : STS S) :
    A.IsCommutative ↔ ∀ s, A.f0 (A.f1 s) = A.f1 (A.f0 s) := by rfl

/-- An STS `A` is `1`-only when `f0` acts as the identity on all states. -/
@[expose] def STS.IsOneOnly (A : STS S) : Prop :=
  ∀ s, A.f0 s = s

@[simp, grind =]
lemma STS.isOneOnly_iff (A : STS S) : A.IsOneOnly ↔ ∀ s, A.f0 s = s := by rfl

/-- An STS `A` is `0`-only when `f1` acts as the identity on all states. -/
@[expose] def STS.IsZeroOnly (A : STS S) : Prop :=
  ∀ s, A.f1 s = s

@[simp, grind =]
lemma STS.isZeroOnly_iff (A : STS S) : A.IsZeroOnly ↔ ∀ s, A.f1 s = s := by rfl

/-- An STS `A` is one-sided when it is either `1`-only or `0`-only. -/
@[expose] def STS.IsOneSided (A : STS S) : Prop :=
  A.IsOneOnly ∨ A.IsZeroOnly

@[simp, grind =]
lemma STS.isOneSided_iff (A : STS S) :
    A.IsOneSided ↔ A.IsOneOnly ∨ A.IsZeroOnly := by rfl

/-- Every one-sided STS is commutative. -/
theorem STS.IsOneSided.isCommutative {A : STS S} (h : A.IsOneSided) : A.IsCommutative := by
  rcases h with h1 | h0 <;> intro s
  · rw [h1 (A.f1 s), h1 s]
  · rw [h0 s, h0 (A.f0 s)]

/-- Transport of an STS along an equivalence `e : S ≃ T` on states. -/
def STS.equiv {T : Type*} (e : S ≃ T) (A : STS S) : STS T where
  f0 t := e (A.f0 (e.symm t))
  f1 t := e (A.f1 (e.symm t))
  start := e A.start
  accepting := e.symm ⁻¹' A.accepting

lemma STS.equiv_deltaFrom {T : Type*} (e : S ≃ T) (A : STS S) (s : S) (l : List Bool) :
    (A.equiv e).deltaFrom (e s) l = e (A.deltaFrom s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    cases b <;>
      simpa only [STS.deltaFrom_cons, STS.step_false, STS.step_true, STS.equiv,
        Equiv.symm_apply_apply] using ih _

@[simp]
lemma STS.equiv_delta {T : Type*} (e : S ≃ T) (A : STS S) (l : List Bool) :
    (A.equiv e).delta l = e (A.delta l) :=
  A.equiv_deltaFrom e A.start l

lemma STS.equiv_isCommutative {T : Type*} (e : S ≃ T) {A : STS S}
    (h : A.IsCommutative) : (A.equiv e).IsCommutative := by
  intro t
  dsimp only [STS.equiv]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, h]

lemma STS.equiv_isOneOnly {T : Type*} (e : S ≃ T) {A : STS S}
    (h : A.IsOneOnly) : (A.equiv e).IsOneOnly := by
  intro t
  dsimp only [STS.equiv]
  rw [h, Equiv.apply_symm_apply]

lemma STS.equiv_isZeroOnly {T : Type*} (e : S ≃ T) {A : STS S}
    (h : A.IsZeroOnly) : (A.equiv e).IsZeroOnly := by
  intro t
  dsimp only [STS.equiv]
  rw [h, Equiv.apply_symm_apply]

lemma STS.equiv_isOneSided {T : Type*} (e : S ≃ T) {A : STS S}
    (h : A.IsOneSided) : (A.equiv e).IsOneSided :=
  h.elim (fun h1 ↦ Or.inl (A.equiv_isOneOnly e h1))
    (fun h0 ↦ Or.inr (A.equiv_isZeroOnly e h0))

end STSBasic

/-- Counterexample showing that concatenation congruence fails for general non-commutative STSs:
there exists a 3-state non-commutative STS and strings `l₁, l₁', l₂, l₂'` with matching `delta`
values whose concatenations land in distinct states. -/
theorem exists_noncomm_sts_delta_append_ne :
    ∃ (A : STS (Fin 3)) (l₁ l₁' l₂ l₂' : List Bool),
      ¬ A.IsCommutative ∧
      A.delta l₁ = A.delta l₁' ∧
      A.delta l₂ = A.delta l₂' ∧
      A.delta (l₁ ++ l₂) ≠ A.delta (l₁' ++ l₂') := by
  let A : STS (Fin 3) :=
    { f0 := fun
        | 0 => 1
        | 1 => 1
        | 2 => 0
      f1 := fun
        | 0 => 1
        | 1 => 2
        | 2 => 2
      start := 0
      accepting := {2} }
  refine ⟨A, [false], [true], [false], [true], ?_, rfl, rfl, ?_⟩
  · intro h
    have h0 := h 0
    simp [A] at h0
  · simp [A, STS.delta]

section CSTSProperties

variable {S : Type*} {A : STS S}

lemma STS.IsCommutative.step_comm (hcomm : A.IsCommutative) (s : S) (b₁ b₂ : Bool) :
    A.step (A.step s b₁) b₂ = A.step (A.step s b₂) b₁ := by
  cases b₁ <;> cases b₂
  · rfl
  · exact (hcomm s).symm
  · exact hcomm s
  · rfl

lemma STS.IsCommutative.deltaFrom_step_comm (hcomm : A.IsCommutative) (s : S) (b : Bool)
    (l : List Bool) :
    A.deltaFrom (A.step s b) l = A.step (A.deltaFrom s l) b := by
  induction l generalizing s with
  | nil => rfl
  | cons b' l ih =>
    rw [STS.deltaFrom_cons, hcomm.step_comm, ih, ← STS.deltaFrom_cons]

/-- In a commutative STS, `deltaFrom` is invariant under list permutations. -/
theorem STS.IsCommutative.deltaFrom_perm (hcomm : A.IsCommutative) {l₁ l₂ : List Bool}
    (hp : l₁.Perm l₂) (s : S) :
    A.deltaFrom s l₁ = A.deltaFrom s l₂ := by
  induction hp generalizing s with
  | nil => rfl
  | cons b _ ih => exact ih (A.step s b)
  | swap _ _ _ =>
    simp only [STS.deltaFrom_cons]
    rw [hcomm.step_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ s).trans (ih₂ s)

/-- In a commutative STS, `delta` is invariant under list permutations. -/
theorem STS.IsCommutative.delta_perm (hcomm : A.IsCommutative) {l₁ l₂ : List Bool}
    (hp : l₁.Perm l₂) :
    A.delta l₁ = A.delta l₂ :=
  hcomm.deltaFrom_perm hp A.start

/-- In a commutative STS, `delta` commutes on list concatenation. -/
theorem STS.IsCommutative.delta_comm_append (hcomm : A.IsCommutative) (l₁ l₂ : List Bool) :
    A.delta (l₁ ++ l₂) = A.delta (l₂ ++ l₁) :=
  hcomm.delta_perm List.perm_append_comm

/-- Repaired concatenation congruence lemma for commutative STSs: if `δ(l₁) = δ(l₁')` and
`δ(l₂) = δ(l₂')`, then `δ(l₁ ++ l₂) = δ(l₁' ++ l₂')`. -/
theorem STS.IsCommutative.delta_append_eq (hcomm : A.IsCommutative)
    {l₁ l₁' l₂ l₂' : List Bool} (h₁ : A.delta l₁ = A.delta l₁')
    (h₂ : A.delta l₂ = A.delta l₂') :
    A.delta (l₁ ++ l₂) = A.delta (l₁' ++ l₂') := by
  calc
    A.delta (l₁ ++ l₂) = A.deltaFrom (A.delta l₁) l₂ := A.delta_append l₁ l₂
    _ = A.deltaFrom (A.delta l₁') l₂ := by rw [h₁]
    _ = A.delta (l₁' ++ l₂) := (A.delta_append l₁' l₂).symm
    _ = A.delta (l₂ ++ l₁') := hcomm.delta_comm_append l₁' l₂
    _ = A.deltaFrom (A.delta l₂) l₁' := A.delta_append l₂ l₁'
    _ = A.deltaFrom (A.delta l₂') l₁' := by rw [h₂]
    _ = A.delta (l₂' ++ l₁') := (A.delta_append l₂' l₁').symm
    _ = A.delta (l₁' ++ l₂') := hcomm.delta_comm_append l₂' l₁'

/-- In a commutative STS, `deltaFrom` iterates `f0` by the count of `false` and `f1` by the
count of `true`. -/
theorem STS.IsCommutative.deltaFrom_eq_iterate (hcomm : A.IsCommutative) (s : S)
    (l : List Bool) :
    A.deltaFrom s l = A.f1^[l.count true] (A.f0^[l.count false] s) := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    cases b
    · rw [STS.deltaFrom_cons, STS.step_false, ih, List.count_cons_of_ne (by decide),
        List.count_cons_self, Function.iterate_succ_apply]
    · rw [STS.deltaFrom_cons, hcomm.deltaFrom_step_comm, STS.step_true, ih,
        List.count_cons_self, List.count_cons_of_ne (by decide), Function.iterate_succ_apply']

/-- In a commutative STS, `delta` depends only on the counts of `false` and `true`. -/
theorem STS.IsCommutative.delta_eq_iterate (hcomm : A.IsCommutative) (l : List Bool) :
    A.delta l = A.f1^[l.count true] (A.f0^[l.count false] A.start) :=
  hcomm.deltaFrom_eq_iterate A.start l

lemma STS.IsOneOnly.delta_eq_iterate {A : STS S} (h : A.IsOneOnly) (l : List Bool) :
    A.delta l = A.f1^[l.count true] A.start := by
  rw [(STS.IsOneSided.isCommutative (Or.inl h)).delta_eq_iterate]
  have hf0 : ∀ k, A.f0^[k] A.start = A.start := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, h]
  rw [hf0]

lemma STS.IsZeroOnly.delta_eq_iterate {A : STS S} (h : A.IsZeroOnly) (l : List Bool) :
    A.delta l = A.f0^[l.count false] A.start := by
  rw [(STS.IsOneSided.isCommutative (Or.inr h)).delta_eq_iterate]
  have hf1 : ∀ k s, A.f1^[k] s = s := by
    intro k s
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, h]
  rw [hf1]

end CSTSProperties

/-! ## Section 2: Reachable-State Commutative Monoid and Partial Evaluation -/

section ReachableMonoid

variable {S : Type*}

/-- The set of states of `A` reachable from `A.start` by finite Boolean strings. -/
@[expose] def STS.Reachable (A : STS S) : Set S :=
  Set.range A.delta

@[simp]
lemma STS.mem_reachable_iff (A : STS S) (s : S) :
    s ∈ A.Reachable ↔ ∃ l : List Bool, A.delta l = s := by rfl

lemma STS.delta_mem_reachable (A : STS S) (l : List Bool) :
    A.delta l ∈ A.Reachable := ⟨l, rfl⟩

lemma STS.start_mem_reachable (A : STS S) : A.start ∈ A.Reachable :=
  ⟨[], rfl⟩

/-- The initial state bundled as a reachable state. -/
@[expose] def STS.startReachable (A : STS S) : {s // s ∈ A.Reachable} :=
  ⟨A.start, A.start_mem_reachable⟩

/-- Commutative monoid addition on reachable states of a commutative STS, induced by string
concatenation via `STS.IsCommutative.delta_append_eq`. -/
noncomputable def STS.addState {A : STS S} (hcomm : A.IsCommutative)
    (x y : {s // s ∈ A.Reachable}) : {s // s ∈ A.Reachable} :=
  Quot.liftOn₂
    (Quot.mk (fun l₁ l₂ : List Bool ↦ A.delta l₁ = A.delta l₂) x.2.choose)
    (Quot.mk (fun l₁ l₂ : List Bool ↦ A.delta l₁ = A.delta l₂) y.2.choose)
    (fun l₁ l₂ ↦ ⟨A.delta (l₁ ++ l₂), A.delta_mem_reachable _⟩)
    (fun _ _ _ h ↦ Subtype.ext (hcomm.delta_append_eq rfl h))
    (fun _ _ _ h ↦ Subtype.ext (hcomm.delta_append_eq h rfl))

@[simp, grind =]
theorem STS.addState_delta {A : STS S} (hcomm : A.IsCommutative) (l₁ l₂ : List Bool)
    {h₁ : A.delta l₁ ∈ A.Reachable} {h₂ : A.delta l₂ ∈ A.Reachable} :
    A.addState hcomm ⟨A.delta l₁, h₁⟩ ⟨A.delta l₂, h₂⟩ =
      ⟨A.delta (l₁ ++ l₂), A.delta_mem_reachable _⟩ := by
  dsimp only [STS.addState]
  exact Subtype.ext (hcomm.delta_append_eq h₁.choose_spec h₂.choose_spec)

theorem STS.addState_assoc {A : STS S} (hcomm : A.IsCommutative)
    (x y z : {s // s ∈ A.Reachable}) :
    A.addState hcomm (A.addState hcomm x y) z =
      A.addState hcomm x (A.addState hcomm y z) := by
  obtain ⟨l₁, hl₁⟩ := x.2
  obtain ⟨l₂, hl₂⟩ := y.2
  obtain ⟨l₃, hl₃⟩ := z.2
  have hx : x = ⟨A.delta l₁, A.delta_mem_reachable l₁⟩ := Subtype.ext hl₁.symm
  have hy : y = ⟨A.delta l₂, A.delta_mem_reachable l₂⟩ := Subtype.ext hl₂.symm
  have hz : z = ⟨A.delta l₃, A.delta_mem_reachable l₃⟩ := Subtype.ext hl₃.symm
  rw [hx, hy, hz, STS.addState_delta, STS.addState_delta, STS.addState_delta, STS.addState_delta]
  simp only [List.append_assoc]

theorem STS.addState_comm {A : STS S} (hcomm : A.IsCommutative)
    (x y : {s // s ∈ A.Reachable}) :
    A.addState hcomm x y = A.addState hcomm y x := by
  obtain ⟨l₁, hl₁⟩ := x.2
  obtain ⟨l₂, hl₂⟩ := y.2
  have hx : x = ⟨A.delta l₁, A.delta_mem_reachable l₁⟩ := Subtype.ext hl₁.symm
  have hy : y = ⟨A.delta l₂, A.delta_mem_reachable l₂⟩ := Subtype.ext hl₂.symm
  rw [hx, hy, STS.addState_delta, STS.addState_delta]
  exact Subtype.ext (hcomm.delta_comm_append l₁ l₂)

theorem STS.addState_start_left {A : STS S} (hcomm : A.IsCommutative)
    (x : {s // s ∈ A.Reachable}) :
    A.addState hcomm A.startReachable x = x := by
  obtain ⟨l, hl⟩ := x.2
  have hx : x = ⟨A.delta l, A.delta_mem_reachable l⟩ := Subtype.ext hl.symm
  have hs : A.startReachable = ⟨A.delta [], A.delta_mem_reachable []⟩ := by rfl
  rw [hx, hs, STS.addState_delta]
  rfl

theorem STS.addState_start_right {A : STS S} (hcomm : A.IsCommutative)
    (x : {s // s ∈ A.Reachable}) :
    A.addState hcomm x A.startReachable = x := by
  rw [A.addState_comm hcomm, A.addState_start_left hcomm]

/-- `AddCommMonoid` structure on reachable states of a commutative STS. -/
@[instance_reducible]
noncomputable def STS.reachableAddCommMonoid {A : STS S} (hcomm : A.IsCommutative) :
    AddCommMonoid {s // s ∈ A.Reachable} where
  add := A.addState hcomm
  add_assoc := A.addState_assoc hcomm
  zero := A.startReachable
  zero_add := A.addState_start_left hcomm
  add_zero := A.addState_start_right hcomm
  nsmul k x := Nat.rec A.startReachable (fun _ acc ↦ A.addState hcomm acc x) k
  nsmul_zero _ := by rfl
  nsmul_succ _ _ := by rfl
  add_comm := A.addState_comm hcomm

/-- Typeclass `AddCommMonoid` instance on reachable states when `Fact A.IsCommutative` holds. -/
noncomputable instance STS.instAddCommMonoidReachable {A : STS S} [h : Fact A.IsCommutative] :
    AddCommMonoid {s // s ∈ A.Reachable} :=
  A.reachableAddCommMonoid h.out

@[simp]
lemma STS.reachable_add_eq {A : STS S} [h : Fact A.IsCommutative]
    (x y : {s // s ∈ A.Reachable}) :
    x + y = A.addState h.out x y := by rfl

@[simp]
lemma STS.reachable_zero_eq {A : STS S} [h : Fact A.IsCommutative] :
    (0 : {s // s ∈ A.Reachable}) = A.startReachable := by rfl

section PartialEval

variable {V : Type*} [DecidableEq V]

/-- Number of variables in `sc ∩ U` whose literal-flipped value under `α` and `φ` is `0`. -/
@[expose] def STS.q0 (sc : Finset V) (φ α : V → Bool) (U : Finset V) : ℕ :=
  ((sc ∩ U).filter fun v ↦ xor (α v) (φ v) = false).card

/-- Number of variables in `sc ∩ U` whose literal-flipped value under `α` and `φ` is `1`. -/
@[expose] def STS.q1 (sc : Finset V) (φ α : V → Bool) (U : Finset V) : ℕ :=
  ((sc ∩ U).filter fun v ↦ xor (α v) (φ v) = true).card

/-- Partial-assignment evaluation `δ^c[τ]` of an STS `A` on scope `sc`, literal-flipping `φ`,
and assignment `α` restricted to `U`. -/
@[expose] def STS.deltaPartial (A : STS S) (sc : Finset V) (φ α : V → Bool) (U : Finset V) : S :=
  A.delta (List.replicate (STS.q1 sc φ α U) true ++ List.replicate (STS.q0 sc φ α U) false)

lemma STS.deltaPartial_def (A : STS S) (sc : Finset V) (φ α : V → Bool) (U : Finset V) :
    A.deltaPartial sc φ α U =
      A.delta (List.replicate (STS.q1 sc φ α U) true ++
        List.replicate (STS.q0 sc φ α U) false) := by rfl

@[simp]
lemma STS.q0_empty (sc : Finset V) (φ α : V → Bool) :
    STS.q0 sc φ α ∅ = 0 := by simp [STS.q0]

@[simp]
lemma STS.q1_empty (sc : Finset V) (φ α : V → Bool) :
    STS.q1 sc φ α ∅ = 0 := by simp [STS.q1]

@[simp, grind =]
lemma STS.deltaPartial_empty (A : STS S) (sc : Finset V) (φ α : V → Bool) :
    A.deltaPartial sc φ α ∅ = A.start := by simp [STS.deltaPartial]

lemma STS.q0_singleton (sc : Finset V) (φ α : V → Bool) (v : V) :
    STS.q0 sc φ α {v} = if v ∈ sc ∧ xor (α v) (φ v) = false then 1 else 0 := by
  by_cases hv : v ∈ sc
  · have hsub : sc ∩ {v} = {v} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hv)
    rw [STS.q0, hsub, Finset.filter_singleton]
    cases hbit : xor (α v) (φ v) <;> simp [hv]
  · have hsub : sc ∩ {v} = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr hv)
    simp [STS.q0, hsub, hv]

lemma STS.q1_singleton (sc : Finset V) (φ α : V → Bool) (v : V) :
    STS.q1 sc φ α {v} = if v ∈ sc ∧ xor (α v) (φ v) = true then 1 else 0 := by
  by_cases hv : v ∈ sc
  · have hsub : sc ∩ {v} = {v} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hv)
    rw [STS.q1, hsub, Finset.filter_singleton]
    cases hbit : xor (α v) (φ v) <;> simp [hv]
  · have hsub : sc ∩ {v} = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_right.mpr hv)
    simp [STS.q1, hsub, hv]

/-- Evaluation of `deltaPartial` on a singleton subset `{v}`. -/
theorem STS.deltaPartial_singleton (A : STS S) (sc : Finset V) (φ α : V → Bool) (v : V) :
    A.deltaPartial sc φ α {v} =
      if v ∈ sc then (if xor (α v) (φ v) then A.f1 A.start else A.f0 A.start) else A.start := by
  rw [STS.deltaPartial_def, STS.q0_singleton, STS.q1_singleton]
  by_cases hv : v ∈ sc
  · cases hbit : xor (α v) (φ v) <;> simp [hv, STS.delta]
  · simp [hv]

private lemma filter_inter_union_disjoint (sc U₁ U₂ : Finset V) (p : V → Prop)
    [DecidablePred p] (hdisj : Disjoint U₁ U₂) :
    ((sc ∩ (U₁ ∪ U₂)).filter p).card =
      ((sc ∩ U₁).filter p).card + ((sc ∩ U₂).filter p).card := by
  rw [Finset.inter_union_distrib_left, Finset.filter_union]
  refine Finset.card_union_of_disjoint ?_
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [Finset.mem_filter, Finset.mem_inter] at hv1 hv2
  exact Finset.disjoint_left.mp hdisj hv1.1.2 hv2.1.2

lemma STS.q0_union_disjoint (sc : Finset V) (φ α : V → Bool) {U₁ U₂ : Finset V}
    (hdisj : Disjoint U₁ U₂) :
    STS.q0 sc φ α (U₁ ∪ U₂) = STS.q0 sc φ α U₁ + STS.q0 sc φ α U₂ :=
  filter_inter_union_disjoint sc U₁ U₂ _ hdisj

lemma STS.q1_union_disjoint (sc : Finset V) (φ α : V → Bool) {U₁ U₂ : Finset V}
    (hdisj : Disjoint U₁ U₂) :
    STS.q1 sc φ α (U₁ ∪ U₂) = STS.q1 sc φ α U₁ + STS.q1 sc φ α U₂ :=
  filter_inter_union_disjoint sc U₁ U₂ _ hdisj

lemma STS.deltaPartial_mem_reachable (A : STS S) (sc : Finset V) (φ α : V → Bool)
    (U : Finset V) :
    A.deltaPartial sc φ α U ∈ A.Reachable :=
  A.delta_mem_reachable _

/-- Additivity of `deltaPartial` over disjoint variable sets in the reachable-state monoid. -/
theorem STS.deltaPartial_union_disjoint {A : STS S} (hcomm : A.IsCommutative) (sc : Finset V)
    (φ α : V → Bool) {U₁ U₂ : Finset V} (hdisj : Disjoint U₁ U₂) :
    (⟨A.deltaPartial sc φ α (U₁ ∪ U₂), A.deltaPartial_mem_reachable sc φ α (U₁ ∪ U₂)⟩ :
        {s // s ∈ A.Reachable}) =
      A.addState hcomm
        ⟨A.deltaPartial sc φ α U₁, A.deltaPartial_mem_reachable sc φ α U₁⟩
        ⟨A.deltaPartial sc φ α U₂, A.deltaPartial_mem_reachable sc φ α U₂⟩ := by
  let l₁ := List.replicate (STS.q1 sc φ α U₁) true ++ List.replicate (STS.q0 sc φ α U₁) false
  let l₂ := List.replicate (STS.q1 sc φ α U₂) true ++ List.replicate (STS.q0 sc φ α U₂) false
  have eq₁ : (⟨A.deltaPartial sc φ α U₁, A.deltaPartial_mem_reachable sc φ α U₁⟩ :
      {s // s ∈ A.Reachable}) = ⟨A.delta l₁, A.delta_mem_reachable l₁⟩ := by rfl
  have eq₂ : (⟨A.deltaPartial sc φ α U₂, A.deltaPartial_mem_reachable sc φ α U₂⟩ :
      {s // s ∈ A.Reachable}) = ⟨A.delta l₂, A.delta_mem_reachable l₂⟩ := by rfl
  rw [eq₁, eq₂, STS.addState_delta]
  refine Subtype.ext ?_
  dsimp only [STS.deltaPartial]
  rw [STS.q1_union_disjoint sc φ α hdisj, STS.q0_union_disjoint sc φ α hdisj]
  have hperm :
      (List.replicate (STS.q1 sc φ α U₁ + STS.q1 sc φ α U₂) true ++
        List.replicate (STS.q0 sc φ α U₁ + STS.q0 sc φ α U₂) false).Perm (l₁ ++ l₂) := by
    dsimp only [l₁, l₂]
    rw [List.replicate_add, List.replicate_add, List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)
  exact hcomm.delta_perm hperm

end PartialEval

end ReachableMonoid

/-! ## Section 3: Boolean Functions, Literal-Flipping, Symmetry, and State Size -/

section BooleanFunctions

/-- Literal-flipping involution on `Fin n → Bool` given flip mask `φ`. -/
@[expose] def flipAssignment {n : ℕ} (φ x : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ xor (x i) (φ i)

@[simp, grind =]
lemma flipAssignment_apply {n : ℕ} (φ x : Fin n → Bool) (i : Fin n) :
    flipAssignment φ x i = xor (x i) (φ i) := by rfl

@[simp, grind =]
lemma flipAssignment_involutive {n : ℕ} (φ : Fin n → Bool) :
    Function.Involutive (flipAssignment φ) := by
  intro x
  ext i
  simp [flipAssignment]

@[simp]
lemma flipAssignment_flipAssignment {n : ℕ} (φ x : Fin n → Bool) :
    flipAssignment φ (flipAssignment φ x) = x :=
  flipAssignment_involutive φ x

@[simp]
lemma flipAssignment_false {n : ℕ} (x : Fin n → Bool) :
    flipAssignment (fun _ ↦ false) x = x := by
  ext i
  simp

/-- An STS `A` describes `f : (Fin n → Bool) → Bool` when `A.delta (List.ofFn x) ∈ A.accepting`
matches `f x = true` on all `x`. -/
@[expose] def STS.Describes {S : Type*} (A : STS S) {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, A.delta (List.ofFn x) ∈ A.accepting ↔ f x = true

lemma STS.describes_iff {S : Type*} (A : STS S) {n : ℕ} (f : (Fin n → Bool) → Bool) :
    A.Describes f ↔ ∀ x : Fin n → Bool, A.delta (List.ofFn x) ∈ A.accepting ↔ f x = true := by rfl

/-- An STS `A` describes `f` modulo literal-flipping when some flip mask `φ` makes `A` describe
`fun x ↦ f (flipAssignment φ x)`. -/
@[expose] def STS.DescribesModFlip {S : Type*} (A : STS S) {n : ℕ}
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ φ : Fin n → Bool, A.Describes (fun x ↦ f (flipAssignment φ x))

lemma STS.describesModFlip_iff {S : Type*} (A : STS S) {n : ℕ} (f : (Fin n → Bool) → Bool) :
    A.DescribesModFlip f ↔ ∃ φ : Fin n → Bool, A.Describes (fun x ↦ f (flipAssignment φ x)) := by
      rfl

lemma STS.Describes.describesModFlip {S : Type*} {A : STS S} {n : ℕ}
    {f : (Fin n → Bool) → Bool} (h : A.Describes f) : A.DescribesModFlip f :=
  ⟨fun _ ↦ false, by simpa only [flipAssignment_false] using h⟩

lemma STS.equiv_describes {S T : Type*} (e : S ≃ T) {A : STS S} {n : ℕ}
    {f : (Fin n → Bool) → Bool} (h : A.Describes f) : (A.equiv e).Describes f := by
  intro x
  rw [STS.equiv_delta]
  dsimp only [STS.equiv]
  simp only [Set.mem_preimage, Equiv.symm_apply_apply]
  exact h x

lemma STS.equiv_describesModFlip {S T : Type*} (e : S ≃ T) {A : STS S} {n : ℕ}
    {f : (Fin n → Bool) → Bool} (h : A.DescribesModFlip f) : (A.equiv e).DescribesModFlip f :=
  let ⟨φ, hφ⟩ := h
  ⟨φ, A.equiv_describes e hφ⟩

/-- A Boolean function `f : (Fin n → Bool) → Bool` is symmetric if it is invariant under all
variable permutations. -/
@[expose] def IsSymmetric {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), f (x ∘ σ) = f x

lemma isSymmetric_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsSymmetric f ↔ ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), f (x ∘ σ) = f x := by rfl

/-- A Boolean function `f` is literal-symmetric if `fun x ↦ f (flipAssignment φ x)` is symmetric
for some flip mask `φ`. -/
@[expose] def IsLiteralSymmetric {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ φ : Fin n → Bool, IsSymmetric (fun x ↦ f (flipAssignment φ x))

lemma isLiteralSymmetric_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsLiteralSymmetric f ↔ ∃ φ : Fin n → Bool, IsSymmetric (fun x ↦ f (flipAssignment φ x)) := by
      rfl

lemma IsSymmetric.isLiteralSymmetric {n : ℕ} {f : (Fin n → Bool) → Bool} (h : IsSymmetric f) :
    IsLiteralSymmetric f :=
  ⟨fun _ ↦ false, by simpa only [flipAssignment_false] using h⟩

/-- Sum of `true` and `false` counts in `List.ofFn x` equals `n`. -/
lemma count_ofFn_true_add_false {n : ℕ} (x : Fin n → Bool) :
    (List.ofFn x).count true + (List.ofFn x).count false = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ]
    cases hx : x 0 <;>
      simp [List.count_cons_of_ne, List.count_cons_self] <;>
      have := ih (fun i ↦ x i.succ) <;>
      omega

/-- Count of `true` entries in `List.ofFn x` equals the filtered Finset cardinality. -/
lemma count_ofFn_true_eq_card {n : ℕ} (x : Fin n → Bool) :
    (List.ofFn x).count true = (Finset.univ.filter fun i : Fin n ↦ x i = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.univ_succ, Finset.filter_cons]
    have ih' := ih (fun i ↦ x i.succ)
    cases hx : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.filter_map, Finset.card_map,
        List.count_cons_of_ne, ne_eq, not_false_eq_true]
      simpa [Function.comp_def] using ih'
    · simp only [↓reduceIte, Finset.filter_map, Finset.card_cons, Finset.card_map,
        List.count_cons_self]
      simpa [Function.comp_def] using ih'

private lemma count_ofFn_false_eq_card {n : ℕ} (x : Fin n → Bool) :
    (List.ofFn x).count false = (Finset.univ.filter fun i : Fin n ↦ x i = false).card := by
  have h1 := count_ofFn_true_add_false x
  have h2 := count_ofFn_true_eq_card x
  have hpart :
      (Finset.univ.filter fun i : Fin n ↦ x i = true).card +
        (Finset.univ.filter fun i : Fin n ↦ x i = false).card = n := by
    have hu :
        (Finset.univ.filter fun i : Fin n ↦ x i = true) ∪
          (Finset.univ.filter fun i : Fin n ↦ x i = false) = Finset.univ := by
      ext i; simp
    have hd :
        Disjoint (Finset.univ.filter fun i : Fin n ↦ x i = true)
          (Finset.univ.filter fun i : Fin n ↦ x i = false) := by
      rw [Finset.disjoint_left]
      intro i hT hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT hF
      rw [hT] at hF
      contradiction
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
  omega

private def boolSplit {n : ℕ} (z : Fin n → Bool) :
    Fin n ≃ {i : Fin n // z i = true} ⊕ {i : Fin n // z i = false} where
  toFun i := if h : z i = true then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, Bool.eq_false_iff.mpr h⟩
  invFun
    | Sum.inl ⟨i, _⟩ => i
    | Sum.inr ⟨i, _⟩ => i
  left_inv i := by by_cases h : z i = true <;> simp [h]
  right_inv s := by rcases s with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi]

/-- A symmetric Boolean function takes the same value on any two inputs with equal numbers of
`true` entries. -/
theorem IsSymmetric.eq_of_count_eq {n : ℕ} {f : (Fin n → Bool) → Bool} (hsym : IsSymmetric f)
    {x y : Fin n → Bool} (hcount : (List.ofFn x).count true = (List.ofFn y).count true) :
    f x = f y := by
  classical
  have hfc : (List.ofFn x).count false = (List.ofFn y).count false := by
    have hx := count_ofFn_true_add_false x
    have hy := count_ofFn_true_add_false y
    omega
  have hcardT :
      Fintype.card {i : Fin n // x i = true} = Fintype.card {i : Fin n // y i = true} := by
    simp only [Fintype.card_subtype, ← count_ofFn_true_eq_card, hcount]
  have hcardF :
      Fintype.card {i : Fin n // x i = false} = Fintype.card {i : Fin n // y i = false} := by
    simp only [Fintype.card_subtype, ← count_ofFn_false_eq_card, hfc]
  let eT : {i : Fin n // x i = true} ≃ {i : Fin n // y i = true} := Fintype.equivOfCardEq hcardT
  let eF : {i : Fin n // x i = false} ≃ {i : Fin n // y i = false} := Fintype.equivOfCardEq hcardF
  let σ : Equiv.Perm (Fin n) :=
    (boolSplit y).trans ((Equiv.sumCongr eT.symm eF.symm).trans (boolSplit x).symm)
  have hcomp : x ∘ σ = y := by
    ext i
    simp only [Function.comp_apply, σ, Equiv.trans_apply]
    by_cases hy : y i = true
    · have h1 : boolSplit y i = Sum.inl ⟨i, hy⟩ := by simp [boolSplit, hy]
      rw [h1, Equiv.sumCongr_apply, Sum.map_inl]
      exact (eT.symm ⟨i, hy⟩).2.trans hy.symm
    · have hyF : y i = false := Bool.eq_false_iff.mpr hy
      have h1 : boolSplit y i = Sum.inr ⟨i, hyF⟩ := by simp [boolSplit, hy]
      rw [h1, Equiv.sumCongr_apply, Sum.map_inr]
      exact (eF.symm ⟨i, hyF⟩).2.trans hyF.symm
  rw [← hcomp]
  exact (hsym σ x).symm

/-- Any function described by a commutative STS is symmetric. -/
theorem STS.IsCommutative.isSymmetric_of_describes {S : Type*} {A : STS S}
    (hcomm : A.IsCommutative) {n : ℕ} {f : (Fin n → Bool) → Bool} (hdesc : A.Describes f) :
    IsSymmetric f := by
  intro σ x
  have hperm : (List.ofFn (x ∘ σ)).Perm (List.ofFn x) := Equiv.Perm.ofFn_comp_perm σ x
  have hdelta : A.delta (List.ofFn (x ∘ σ)) = A.delta (List.ofFn x) := hcomm.delta_perm hperm
  have hiff : f (x ∘ σ) = true ↔ f x = true := by
    rw [← hdesc (x ∘ σ), ← hdesc x, hdelta]
  cases h1 : f (x ∘ σ) <;> cases h2 : f x <;> simp_all

/-- Any function described modulo literal-flipping by a commutative STS is literal-symmetric. -/
theorem STS.IsCommutative.isLiteralSymmetric_of_describesModFlip {S : Type*} {A : STS S}
    (hcomm : A.IsCommutative) {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hdesc : A.DescribesModFlip f) : IsLiteralSymmetric f :=
  let ⟨φ, hφ⟩ := hdesc
  ⟨φ, hcomm.isSymmetric_of_describes hφ⟩

/-- `HasStateSizeLe f w` asserts that `f` is described modulo literal-flipping by a commutative STS
with at most `w` states. -/
@[expose] def HasStateSizeLe {n : ℕ} (f : (Fin n → Bool) → Bool) (w : ℕ) : Prop :=
  ∃ (m : ℕ) (A : STS (Fin m)), m ≤ w ∧ A.IsCommutative ∧ A.DescribesModFlip f

lemma hasStateSizeLe_iff {n : ℕ} (f : (Fin n → Bool) → Bool) (w : ℕ) :
    HasStateSizeLe f w ↔
      ∃ (m : ℕ) (A : STS (Fin m)), m ≤ w ∧ A.IsCommutative ∧ A.DescribesModFlip f := by rfl

/-- `HasOneSidedStateSizeLe f w` asserts that `f` is described modulo literal-flipping by a
one-sided STS with at most `w` states. -/
@[expose] def HasOneSidedStateSizeLe {n : ℕ} (f : (Fin n → Bool) → Bool) (w : ℕ) : Prop :=
  ∃ (m : ℕ) (A : STS (Fin m)), m ≤ w ∧ A.IsOneSided ∧ A.DescribesModFlip f

lemma HasOneSidedStateSizeLe.hasStateSizeLe {n : ℕ} {f : (Fin n → Bool) → Bool} {w : ℕ}
    (h : HasOneSidedStateSizeLe f w) : HasStateSizeLe f w :=
  let ⟨m, A, hm, h1, hd⟩ := h
  ⟨m, A, hm, h1.isCommutative, hd⟩

end BooleanFunctions

/-! ## Section 4: Concrete CSTSs and `group-lemma` -/

section ConcreteCSTSs

/-- The 2-state `1`-only CSTS for an XOR (parity) constraint with target `parity : Bool`. -/
def xorCSTS (parity : Bool) : STS (Fin 2) where
  f0 := id
  f1 s := if s = 0 then 1 else 0
  start := 0
  accepting := {if parity then 1 else 0}

lemma xorCSTS_isOneOnly (parity : Bool) : (xorCSTS parity).IsOneOnly := fun _ ↦ rfl

lemma xorCSTS_isOneSided (parity : Bool) : (xorCSTS parity).IsOneSided :=
  Or.inl (xorCSTS_isOneOnly parity)

lemma xorCSTS_isCommutative (parity : Bool) : (xorCSTS parity).IsCommutative :=
  (xorCSTS_isOneSided parity).isCommutative

@[simp]
lemma xorCSTS_mem_accepting_iff (parity : Bool) (s : Fin 2) :
    s ∈ (xorCSTS parity).accepting ↔ s = if parity then 1 else 0 := by rfl

lemma xorCSTS_delta (parity : Bool) (l : List Bool) :
    (xorCSTS parity).delta l = if l.count true % 2 = 1 then 1 else 0 := by
  rw [(xorCSTS_isOneOnly parity).delta_eq_iterate]
  have hiter : ∀ k : ℕ, (xorCSTS parity).f1^[k] 0 = if k % 2 = 1 then 1 else 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        simp [xorCSTS, hk, Nat.add_mod]
  exact hiter (l.count true)

/-- `xorCSTS parity` describes the parity constraint `(number of true inputs) % 2 = parity`. -/
theorem xorCSTS_describes (parity : Bool) (n : ℕ) :
    (xorCSTS parity).Describes
      (fun x : Fin n → Bool ↦
        decide ((Finset.univ.filter fun i ↦ x i = true).card % 2 = if parity then 1 else 0)) := by
  intro x
  rw [xorCSTS_delta, count_ofFn_true_eq_card, xorCSTS_mem_accepting_iff]
  cases parity <;>
    rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter fun i ↦ x i = true).card with h | h <;>
    simp [h]

/-- The 2-state `1`-only CSTS for a disjunctive clause constraint (`∨`). -/
def orCSTS : STS (Fin 2) where
  f0 := id
  f1 _ := 1
  start := 0
  accepting := {1}

lemma orCSTS_isOneOnly : orCSTS.IsOneOnly := fun _ ↦ rfl

lemma orCSTS_isOneSided : orCSTS.IsOneSided := Or.inl orCSTS_isOneOnly

lemma orCSTS_isCommutative : orCSTS.IsCommutative := orCSTS_isOneSided.isCommutative

lemma orCSTS_delta (l : List Bool) :
    orCSTS.delta l = if l.count true = 0 then 0 else 1 := by
  rw [orCSTS_isOneOnly.delta_eq_iterate]
  cases hc : l.count true with
  | zero => rfl
  | succ _ =>
    rw [Function.iterate_succ_apply']
    rfl

/-- `orCSTS` describes the disjunction `∃ i, x i = true`. -/
theorem orCSTS_describes (n : ℕ) :
    orCSTS.Describes (fun x : Fin n → Bool ↦ decide (∃ i : Fin n, x i = true)) := by
  intro x
  rw [orCSTS_delta, count_ofFn_true_eq_card]
  simp only [orCSTS, Set.mem_singleton_iff, decide_eq_true_eq]
  by_cases h : (Finset.univ.filter fun i : Fin n ↦ x i = true).card = 0
  · simp only [h, ↓reduceIte, zero_ne_one, false_iff, not_exists]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    intro i hi
    exact absurd hi (by simpa using h (Finset.mem_univ i))
  · simp only [h, ↓reduceIte, true_iff]
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

/-- The `(k + 1)`-state `1`-only CSTS for the cardinality constraint `x_1 + ... + x_n ≥ k`. -/
def cardGeCSTS (k : ℕ) : STS (Fin (k + 1)) where
  f0 := id
  f1 s := ⟨min (s.val + 1) k, Nat.lt_succ_of_le (min_le_right _ _)⟩
  start := 0
  accepting := {⟨k, Nat.lt_succ_self k⟩}

lemma cardGeCSTS_isOneOnly (k : ℕ) : (cardGeCSTS k).IsOneOnly := fun _ ↦ rfl

lemma cardGeCSTS_isOneSided (k : ℕ) : (cardGeCSTS k).IsOneSided :=
  Or.inl (cardGeCSTS_isOneOnly k)

lemma cardGeCSTS_isCommutative (k : ℕ) : (cardGeCSTS k).IsCommutative :=
  (cardGeCSTS_isOneSided k).isCommutative

@[simp]
lemma cardGeCSTS_mem_accepting_iff (k : ℕ) (s : Fin (k + 1)) :
    s ∈ (cardGeCSTS k).accepting ↔ s = ⟨k, Nat.lt_succ_self k⟩ := by rfl

lemma cardGeCSTS_delta (k : ℕ) (l : List Bool) :
    ((cardGeCSTS k).delta l).val = min (l.count true) k := by
  rw [(cardGeCSTS_isOneOnly k).delta_eq_iterate]
  have hiter : ∀ m : ℕ, ((cardGeCSTS k).f1^[m] 0).val = min m k := by
    intro m
    induction m with
    | zero => simp [cardGeCSTS]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      change min (((cardGeCSTS k).f1^[m] 0).val + 1) k = min (m + 1) k
      rw [ih]
      omega
  exact hiter (l.count true)

private lemma sum_ite_one_zero_eq_card {n : ℕ} (x : Fin n → Bool) :
    (∑ i : Fin n, if x i then 1 else 0) = (Finset.univ.filter fun i : Fin n ↦ x i = true).card := by
  simp [Finset.card_filter]

/-- `cardGeCSTS k` describes the cardinality constraint `∑ i, x_i ≥ k`. -/
theorem cardGeCSTS_describes (k n : ℕ) :
    (cardGeCSTS k).Describes
      (fun x : Fin n → Bool ↦ decide (k ≤ ∑ i : Fin n, if x i then 1 else 0)) := by
  intro x
  rw [cardGeCSTS_mem_accepting_iff, Fin.ext_iff, cardGeCSTS_delta, count_ofFn_true_eq_card,
    ← sum_ite_one_zero_eq_card]
  simp only [decide_eq_true_eq]
  exact min_eq_right_iff (a := ∑ i : Fin n, if x i then 1 else 0) (b := k)

/-- The `m`-state `1`-only CSTS over `ZMod m` for an `m`-modulo constraint with accepting `T`. -/
def modCSTS (m : ℕ) (T : Set (ZMod m)) : STS (ZMod m) where
  f0 := id
  f1 s := s + 1
  start := 0
  accepting := T

lemma modCSTS_isOneOnly (m : ℕ) (T : Set (ZMod m)) :
    (modCSTS m T).IsOneOnly := fun _ ↦ rfl

lemma modCSTS_isOneSided (m : ℕ) (T : Set (ZMod m)) :
    (modCSTS m T).IsOneSided := Or.inl (modCSTS_isOneOnly m T)

lemma modCSTS_isCommutative (m : ℕ) (T : Set (ZMod m)) :
    (modCSTS m T).IsCommutative := (modCSTS_isOneSided m T).isCommutative

instance modCSTS_isCommutative_fact (m : ℕ) (T : Set (ZMod m)) :
    Fact (modCSTS m T).IsCommutative :=
  ⟨modCSTS_isCommutative m T⟩

lemma modCSTS_delta (m : ℕ) (T : Set (ZMod m)) (l : List Bool) :
    (modCSTS m T).delta l = (l.count true : ZMod m) := by
  rw [(modCSTS_isOneOnly m T).delta_eq_iterate]
  have hiter : ∀ k : ℕ, (modCSTS m T).f1^[k] 0 = (k : ZMod m) := by
    intro k
    induction k with
    | zero => exact Nat.cast_zero.symm
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Nat.cast_succ]
      rfl
  exact hiter (l.count true)

private lemma sum_zmod_eq_natCast_count {m n : ℕ} (x : Fin n → Bool) :
    (∑ i : Fin n, if x i then (1 : ZMod m) else 0) = ((List.ofFn x).count true : ZMod m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.univ_succ, Finset.sum_cons, Finset.sum_map, List.ofFn_succ,
      ← Function.comp_def (fun i : Fin (n + 1) ↦ if x i then (1 : ZMod m) else 0)]
    have ih' := ih (fun i ↦ x i.succ)
    change (if x 0 then (1 : ZMod m) else 0) +
        (∑ i : Fin n, if x i.succ then (1 : ZMod m) else 0) = _
    rw [ih']
    cases hx : x 0 <;> simp [List.count_cons_self, List.count_cons_of_ne, add_comm]

/-- `modCSTS m T` describes any Boolean function `f` matching `(∑ x_i : ZMod m) ∈ T`. -/
theorem modCSTS_describes_iff (m : ℕ) (T : Set (ZMod m)) {n : ℕ}
    (f : (Fin n → Bool) → Bool)
    (hf : ∀ x : Fin n → Bool,
      f x = true ↔ (∑ i : Fin n, if x i then (1 : ZMod m) else 0) ∈ T) :
    (modCSTS m T).Describes f := by
  intro x
  rw [modCSTS_delta, ← sum_zmod_eq_natCast_count]
  exact (hf x).symm

/-- `modCSTS m T` describes `decide ((∑ x_i : ZMod m) ∈ T)`. -/
theorem modCSTS_describes (m : ℕ) (T : Set (ZMod m)) [DecidablePred (· ∈ T)]
    (n : ℕ) :
    (modCSTS m T).Describes
      (fun x : Fin n → Bool ↦
        decide ((∑ i : Fin n, if x i then (1 : ZMod m) else 0) ∈ T)) :=
  modCSTS_describes_iff m T _ fun x ↦ by simp

/-- Every `m`-modulo constraint has one-sided state size at most `m`. -/
theorem modCSTS_hasOneSidedStateSizeLe (m : ℕ) [NeZero m] (T : Set (ZMod m))
    [DecidablePred (· ∈ T)] (n : ℕ) :
    HasOneSidedStateSizeLe
      (fun x : Fin n → Bool ↦
        decide ((∑ i : Fin n, if x i then (1 : ZMod m) else 0) ∈ T)) m := by
  let e : ZMod m ≃ Fin m := (ZMod.finEquiv m).toEquiv.symm
  refine ⟨m, (modCSTS m T).equiv e, le_rfl, ?_, ?_⟩
  · exact (modCSTS m T).equiv_isOneSided e (modCSTS_isOneSided m T)
  · exact ((modCSTS m T).equiv_describes e (modCSTS_describes m T n)).describesModFlip

/-! ### Lemma `group-lemma`: Reachable Monoid of Modulo Constraints -/

lemma modCSTS_mem_reachable (m : ℕ) [NeZero m] (T : Set (ZMod m)) (z : ZMod m) :
    z ∈ (modCSTS m T).Reachable :=
  ⟨List.replicate z.val true,
    by rw [modCSTS_delta, List.count_replicate_self, ZMod.natCast_zmod_val]⟩

@[simp]
theorem modCSTS_reachable (m : ℕ) [NeZero m] (T : Set (ZMod m)) :
    (modCSTS m T).Reachable = Set.univ :=
  Set.eq_univ_iff_forall.mpr (modCSTS_mem_reachable m T)

@[simp]
theorem modCSTS_addState_val (m : ℕ) (T : Set (ZMod m))
    (hcomm : (modCSTS m T).IsCommutative) (x y : {s // s ∈ (modCSTS m T).Reachable}) :
    ((modCSTS m T).addState hcomm x y).1 = x.1 + y.1 := by
  obtain ⟨l₁, hl₁⟩ := x.2
  obtain ⟨l₂, hl₂⟩ := y.2
  have hx : x = ⟨(modCSTS m T).delta l₁, (modCSTS m T).delta_mem_reachable l₁⟩ :=
    Subtype.ext hl₁.symm
  have hy : y = ⟨(modCSTS m T).delta l₂, (modCSTS m T).delta_mem_reachable l₂⟩ :=
    Subtype.ext hl₂.symm
  rw [hx, hy, STS.addState_delta]
  dsimp only
  rw [modCSTS_delta, modCSTS_delta, modCSTS_delta, List.count_append, Nat.cast_add]

/-- The reachable-state monoid of `modCSTS m T` is additively isomorphic to `ZMod m`. -/
noncomputable def modCSTSAddEquiv (m : ℕ) [NeZero m] (T : Set (ZMod m)) :
    {s // s ∈ (modCSTS m T).Reachable} ≃+ ZMod m where
  toFun x := x.1
  invFun z := ⟨z, modCSTS_mem_reachable m T z⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv _ := by rfl
  map_add' x y := by rw [STS.reachable_add_eq, modCSTS_addState_val]

/-- `group-lemma`: for any family of `n_i`-modulo constraints (`i : D`), the product of their
reachable-state monoids is additively isomorphic to `∀ i : D, ZMod (n i)`. -/
noncomputable def modCSTSFamilyAddEquiv (D : Type*) (n : D → ℕ) [∀ i, NeZero (n i)]
    (T : ∀ i, Set (ZMod (n i))) :
    (∀ i : D, {s // s ∈ (modCSTS (n i) (T i)).Reachable}) ≃+ (∀ i : D, ZMod (n i)) where
  toFun x i := (x i).1
  invFun z i := ⟨z i, modCSTS_mem_reachable (n i) (T i) (z i)⟩
  left_inv x := by ext i; rfl
  right_inv z := by ext i; rfl
  map_add' x y := by
    ext i
    rw [Pi.add_apply, Pi.add_apply, STS.reachable_add_eq, modCSTS_addState_val]

end ConcreteCSTSs

/-! ## Section 5: Concrete Nontrivial Witnesses -/

section STSWitnesses

/-- Concrete 4-variable cardinality-threshold witness: `cardGeCSTS 2` has 3 states, is `1`-only
(hence commutative), and accepts assignments of weight `≥ 2`. -/
theorem witness_cardGeCSTS_four :
    let f : (Fin 4 → Bool) → Bool := fun x ↦ decide (2 ≤ ∑ i : Fin 4, if x i then 1 else 0)
    (cardGeCSTS 2).IsOneSided ∧ (cardGeCSTS 2).Describes f ∧
      (cardGeCSTS 2).delta [true, false, true, false] ∈ (cardGeCSTS 2).accepting ∧
      (cardGeCSTS 2).delta [true, false, false, false] ∉ (cardGeCSTS 2).accepting := by
  refine ⟨cardGeCSTS_isOneSided 2, cardGeCSTS_describes 2 4, ?_, ?_⟩
  · rw [cardGeCSTS_mem_accepting_iff, Fin.ext_iff, cardGeCSTS_delta]; decide
  · rw [cardGeCSTS_mem_accepting_iff, Fin.ext_iff, cardGeCSTS_delta]; decide

/-- Concrete `group-lemma` witness: product of reachable-state monoids for `ZMod 2` and `ZMod 3`
constraints is additively isomorphic to `∀ i : Fin 2, ZMod (i.val + 2)` and preserves addition. -/
theorem witness_modCSTSFamilyAddEquiv :
    let n : Fin 2 → ℕ := fun i ↦ i.val + 2
    let T : ∀ i : Fin 2, Set (ZMod (n i)) := fun
      | 0 => {1}
      | 1 => {1, 2}
    let e := modCSTSFamilyAddEquiv (Fin 2) n T
    let x : ∀ i : Fin 2, {s // s ∈ (modCSTS (n i) (T i)).Reachable} := fun
      | 0 => ⟨1, modCSTS_mem_reachable 2 {1} 1⟩
      | 1 => ⟨2, modCSTS_mem_reachable 3 {1, 2} 2⟩
    e (x + x) = e x + e x ∧ (e (x + x)) 0 = 0 ∧ (e (x + x)) 1 = 1 := by
  let n : Fin 2 → ℕ := fun i ↦ i.val + 2
  let T : ∀ i : Fin 2, Set (ZMod (n i)) := fun
    | 0 => {1}
    | 1 => {1, 2}
  let e := modCSTSFamilyAddEquiv (Fin 2) n T
  let x : ∀ i : Fin 2, {s // s ∈ (modCSTS (n i) (T i)).Reachable} := fun
    | 0 => ⟨1, modCSTS_mem_reachable 2 {1} 1⟩
    | 1 => ⟨2, modCSTS_mem_reachable 3 {1, 2} 2⟩
  refine ⟨map_add e x x, ?_, ?_⟩
  · change ((x + x) 0).1 = 0
    rw [Pi.add_apply, STS.reachable_add_eq, modCSTS_addState_val]
    decide
  · change ((x + x) 1).1 = 1
    rw [Pi.add_apply, STS.reachable_add_eq, modCSTS_addState_val]
    decide

/-- Concrete `deltaPartial` witness on `cardGeCSTS 2` over a 4-variable scope with literal-flipping
mask `φ`: splitting `{0, 1, 2, 3}` into disjoint `{0, 1}` and `{2, 3}` yields the monoid sum. -/
theorem witness_deltaPartial_cardGe :
    let sc : Finset (Fin 4) := Finset.univ
    let φ : Fin 4 → Bool := fun i ↦ i = 1
    let α : Fin 4 → Bool := fun i ↦ i = 0 ∨ i = 2
    let U₁ : Finset (Fin 4) := {0, 1}
    let U₂ : Finset (Fin 4) := {2, 3}
    ((cardGeCSTS 2).deltaPartial sc φ α (U₁ ∪ U₂) = (2 : Fin 3)) ∧
    (⟨(cardGeCSTS 2).deltaPartial sc φ α (U₁ ∪ U₂),
        (cardGeCSTS 2).deltaPartial_mem_reachable sc φ α (U₁ ∪ U₂)⟩ :
        {s // s ∈ (cardGeCSTS 2).Reachable}) =
      (cardGeCSTS 2).addState (cardGeCSTS_isCommutative 2)
        ⟨(cardGeCSTS 2).deltaPartial sc φ α U₁,
          (cardGeCSTS 2).deltaPartial_mem_reachable sc φ α U₁⟩
        ⟨(cardGeCSTS 2).deltaPartial sc φ α U₂,
          (cardGeCSTS 2).deltaPartial_mem_reachable sc φ α U₂⟩ := by
  have hdisj : Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} := by decide
  refine ⟨?_, (cardGeCSTS 2).deltaPartial_union_disjoint (cardGeCSTS_isCommutative 2)
    Finset.univ (fun i ↦ i = 1) (fun i ↦ i = 0 ∨ i = 2) hdisj⟩
  decide

end STSWitnesses

end Papers.arxiv_2502_00434

end

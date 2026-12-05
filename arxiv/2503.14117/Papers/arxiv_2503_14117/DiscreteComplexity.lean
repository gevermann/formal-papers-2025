module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno P. Cavalar, Igor C. Oliveira,
   "Boolean Circuit Complexity and Two-Dimensional Cover Problems", arXiv:2503.14117,
   https://arxiv.org/abs/2503.14117, DOI: https://doi.org/10.1145/3718746. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Tactic.Linarith

/-!
# Discrete Complexity: Foundations, Basic Facts, Duality, and Finiteness Test

This module formalizes Section 2.1 (`ss:disc_defin_notat`) and the core lemmas of
Section 2.3 (`ss:basic_results`) of Bruno P. Cavalar and Igor C. Oliveira, *"Boolean
Circuit Complexity and Two-Dimensional Cover Problems"* (`arXiv:2503.14117`).

## Main definitions

* `Papers.arxiv_2503_14117.GateOp`, `GenStep`, `ValidSteps`, `endPool`,
  `GeneratesFrom`, `GeneratesAllFrom`, `ReachableFrom`: finite set-generation
  sequences using pairwise union and intersection.
* `Papers.arxiv_2503_14117.discComp`, `interComp`, `unionComp`: `ℕ∞`-valued
  discrete complexity `D(A | B)`, intersection complexity `D_∩(A | B)`, and union
  complexity `D_∪(A | B)` (plus simultaneous variants `multiDiscComp`,
  `multiInterComp`, `multiUnionComp`).
* `Papers.arxiv_2503_14117.complSet`, `GenStep.dual`: De Morgan complementation.
* `Papers.arxiv_2503_14117.charVec`: incidence vector `vec(w)`.

## Main results

* Fact 4 (`f:first_trivial_fact`): `discComp_of_mem`, `interComp_of_mem`, `unionComp_of_mem`.
* Fact 5 (`f:additivity`): `interComp_add_unionComp_le_discComp`.
* Fact 6 (`f:chain_rule`): `discComp_chain_rule`, `interComp_chain_rule`,
  `unionComp_chain_rule`.
* Fact 7 (relativization, `main.tex:523`): `discComp_restrict_le`, `interComp_restrict_le`,
  `unionComp_restrict_le`.
* Fact 8 (`f:use_empty`): `interComp_insert_empty` (and dual `interComp_insert_univ`).
* De Morgan duality: `interComp_compl_eq_unionComp`.
* Proposition 10 (`prop:finite`): `discComp_ne_top_iff_of_nonempty`,
  `discComp_ne_top_iff_of_isNontrivial`, `discComp_empty_ne_top_iff`, and
  `prop_finite_empty_counterexample`.
-/

public section

namespace Papers.arxiv_2503_14117

/-! ## 1. Non-trivial Subsets and Set-Generation Sequences -/

/-- A subset `A` of a finite ground set `Γ` is non-trivial if both `A` and its
complement `Finset.univ \ A` are non-empty (`A ≠ ∅` and `A ≠ Finset.univ`). -/
def IsNontrivial {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (A : Finset Γ) : Prop :=
  A.Nonempty ∧ (Finset.univ \ A).Nonempty

/-- Characterization of `IsNontrivial` in terms of inequality with `∅` and `Finset.univ`. -/
theorem isNontrivial_iff {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (A : Finset Γ) :
    IsNontrivial A ↔ A ≠ ∅ ∧ A ≠ Finset.univ := by
  constructor
  · rintro ⟨hA, hU⟩
    refine ⟨Finset.nonempty_iff_ne_empty.mp hA, ?_⟩
    intro huniv
    subst huniv
    simp at hU
  · rintro ⟨hA, hU⟩
    refine ⟨Finset.nonempty_iff_ne_empty.mpr hA, ?_⟩
    rw [Finset.sdiff_nonempty]
    intro hsub
    apply hU
    exact Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (Finset.mem_univ x)

/-- A non-trivial set is non-empty. -/
theorem IsNontrivial.nonempty {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {A : Finset Γ}
    (hA : IsNontrivial A) : A.Nonempty := hA.1

/-- A non-trivial set is not equal to `Finset.univ`. -/
theorem IsNontrivial.ne_univ {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {A : Finset Γ}
    (hA : IsNontrivial A) : A ≠ Finset.univ := ((isNontrivial_iff A).mp hA).2

/-- Elementary set operations in discrete complexity: pairwise union and intersection. -/
inductive GateOp : Type
  /-- Binary set union `∪`. -/
  | union : GateOp
  /-- Binary set intersection `∩`. -/
  | inter : GateOp
  deriving DecidableEq, Repr

/-- Dual operation under set complementation (De Morgan's law). -/
def GateOp.dual : GateOp → GateOp
  | .union => .inter
  | .inter => .union

/-- Dualization of `GateOp` is involutive. -/
@[simp] theorem GateOp.dual_involutive (op : GateOp) : op.dual.dual = op := by
  cases op <;> rfl

/-- One elementary set construction step `lhs ⋆ rhs`. -/
@[ext] structure GenStep (Γ : Type*) where
  /-- Binary set operation applied in this step. -/
  op : GateOp
  /-- Left operand set. -/
  lhs : Finset Γ
  /-- Right operand set. -/
  rhs : Finset Γ
  deriving DecidableEq

/-- The set computed by a single construction step `s`. -/
def GenStep.eval {Γ : Type*} [DecidableEq Γ] (s : GenStep Γ) : Finset Γ :=
  match s.op with
  | .union => s.lhs ∪ s.rhs
  | .inter => s.lhs ∩ s.rhs

/-- Evaluation of a union step. -/
@[simp] theorem GenStep.eval_union {Γ : Type*} [DecidableEq Γ] (A B : Finset Γ) :
    (GenStep.mk .union A B).eval = A ∪ B := by rfl

/-- Evaluation of an intersection step. -/
@[simp] theorem GenStep.eval_inter {Γ : Type*} [DecidableEq Γ] (A B : Finset Γ) :
    (GenStep.mk .inter A B).eval = A ∩ B := by rfl

/-- Validity of a step sequence `P` relative to an initial pool `avail`: every step draws
both operands from `avail` together with all previously constructed sets. -/
def ValidSteps {Γ : Type*} [DecidableEq Γ]
    (avail : Finset (Finset Γ)) : List (GenStep Γ) → Prop
  | [] => True
  | s :: rest => s.lhs ∈ avail ∧ s.rhs ∈ avail ∧ ValidSteps (insert s.eval avail) rest

/-- Empty step sequences are always valid. -/
@[simp] theorem validSteps_nil {Γ : Type*} [DecidableEq Γ] (avail : Finset (Finset Γ)) :
    ValidSteps avail [] ↔ True := by rfl

/-- Cons characterization of `ValidSteps`. -/
theorem validSteps_cons {Γ : Type*} [DecidableEq Γ] (avail : Finset (Finset Γ))
    (s : GenStep Γ) (rest : List (GenStep Γ)) :
    ValidSteps avail (s :: rest) ↔
      s.lhs ∈ avail ∧ s.rhs ∈ avail ∧ ValidSteps (insert s.eval avail) rest := by rfl

/-- Singleton characterization of `ValidSteps`. -/
theorem validSteps_singleton {Γ : Type*} [DecidableEq Γ] (avail : Finset (Finset Γ))
    (s : GenStep Γ) :
    ValidSteps avail [s] ↔ s.lhs ∈ avail ∧ s.rhs ∈ avail := by
  simp [validSteps_cons]

/-- The pool of available sets after executing `P` starting from `avail`. -/
def endPool {Γ : Type*} [DecidableEq Γ]
    (avail : Finset (Finset Γ)) : List (GenStep Γ) → Finset (Finset Γ)
  | [] => avail
  | s :: rest => endPool (insert s.eval avail) rest

/-- Executing the empty sequence leaves the pool unchanged. -/
@[simp] theorem endPool_nil {Γ : Type*} [DecidableEq Γ] (avail : Finset (Finset Γ)) :
    endPool avail ([] : List (GenStep Γ)) = avail := by rfl

/-- Executing `s :: rest` inserts `s.eval` into the pool before executing `rest`. -/
@[simp] theorem endPool_cons {Γ : Type*} [DecidableEq Γ]
    (avail : Finset (Finset Γ)) (s : GenStep Γ) (rest : List (GenStep Γ)) :
    endPool avail (s :: rest) = endPool (insert s.eval avail) rest := by rfl

/-- The initial pool is always contained in `endPool avail P`. -/
theorem subset_endPool {Γ : Type*} [DecidableEq Γ]
    (avail : Finset (Finset Γ)) (P : List (GenStep Γ)) :
    avail ⊆ endPool avail P := by
  induction P generalizing avail with
  | nil => exact Finset.Subset.refl _
  | cons s rest ih =>
    exact Finset.Subset.trans (Finset.subset_insert _ _) (ih (insert s.eval avail))

/-- `endPool` is monotone in the initial pool. -/
@[gcongr] theorem endPool_mono {Γ : Type*} [DecidableEq Γ]
    {avail₁ avail₂ : Finset (Finset Γ)} (h : avail₁ ⊆ avail₂) (P : List (GenStep Γ)) :
    endPool avail₁ P ⊆ endPool avail₂ P := by
  induction P generalizing avail₁ avail₂ with
  | nil => exact h
  | cons s rest ih =>
    exact ih (Finset.insert_subset_insert s.eval h)

/-- Validity of a step sequence is monotone in the initial pool. -/
theorem validSteps_mono {Γ : Type*} [DecidableEq Γ]
    {avail₁ avail₂ : Finset (Finset Γ)} (h : avail₁ ⊆ avail₂) {P : List (GenStep Γ)}
    (hv : ValidSteps avail₁ P) : ValidSteps avail₂ P := by
  induction P generalizing avail₁ avail₂ with
  | nil => trivial
  | cons s rest ih =>
    rcases hv with ⟨hl, hr, hrest⟩
    exact ⟨h hl, h hr, ih (Finset.insert_subset_insert s.eval h) hrest⟩

/-- Concatenating step sequences composes `endPool`. -/
theorem endPool_append {Γ : Type*} [DecidableEq Γ]
    (avail : Finset (Finset Γ)) (P₁ P₂ : List (GenStep Γ)) :
    endPool avail (P₁ ++ P₂) = endPool (endPool avail P₁) P₂ := by
  induction P₁ generalizing avail with
  | nil => rfl
  | cons s rest ih => exact ih (insert s.eval avail)

/-- Validity of a concatenated step sequence splits across the intermediate pool. -/
theorem validSteps_append {Γ : Type*} [DecidableEq Γ]
    (avail : Finset (Finset Γ)) (P₁ P₂ : List (GenStep Γ)) :
    ValidSteps avail (P₁ ++ P₂) ↔
      ValidSteps avail P₁ ∧ ValidSteps (endPool avail P₁) P₂ := by
  induction P₁ generalizing avail with
  | nil => simp only [List.nil_append, validSteps_nil, endPool_nil, true_and]
  | cons s rest ih =>
    simp only [List.cons_append, validSteps_cons, endPool_cons]
    rw [ih]
    tauto

/-- Every step executed in `P` lands in `endPool avail P`. -/
theorem mem_endPool_of_mem_steps {Γ : Type*} [DecidableEq Γ]
    (avail : Finset (Finset Γ)) {P : List (GenStep Γ)} {s : GenStep Γ} (hs : s ∈ P) :
    s.eval ∈ endPool avail P := by
  induction P generalizing avail with
  | nil => cases hs
  | cons hd tl ih =>
    rcases List.mem_cons.mp hs with rfl | htl
    · exact subset_endPool (insert s.eval avail) tl (Finset.mem_insert_self _ _)
    · exact ih (insert hd.eval avail) htl

/-- Every element of `endPool avail P` comes either from `avail` or from a step of `P`. -/
theorem mem_endPool_iff {Γ : Type*} [DecidableEq Γ]
    (avail : Finset (Finset Γ)) (P : List (GenStep Γ)) (X : Finset Γ) :
    X ∈ endPool avail P ↔ X ∈ avail ∨ ∃ s ∈ P, s.eval = X := by
  induction P generalizing avail with
  | nil => simp
  | cons hd tl ih =>
    rw [endPool_cons, ih]
    simp only [Finset.mem_insert, List.mem_cons, exists_eq_or_imp]
    tauto

/-- The last element of `L₁ ++ L₂` equals the last element of non-empty `L₂`. -/
theorem getLast_append_right {α : Type*} (L₁ : List α) {L₂ : List α}
    (hne : L₁ ++ L₂ ≠ []) (hne₂ : L₂ ≠ []) :
    (L₁ ++ L₂).getLast hne = L₂.getLast hne₂ := by
  induction L₁ with
  | nil => rfl
  | cons a tl ih =>
    have htl : tl ++ L₂ ≠ [] := List.append_ne_nil_of_right_ne_nil tl hne₂
    exact (List.getLast_cons htl).trans (ih htl)

/-- A non-empty step sequence `P` generates `A` from `B` if all operands are valid
and the final step evaluates to `A`. -/
def GeneratesFrom {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (A : Finset Γ) (P : List (GenStep Γ)) : Prop :=
  ∃ hne : P ≠ [], ValidSteps B P ∧ (P.getLast hne).eval = A

/-- Unfolding characterization of `GeneratesFrom`. -/
theorem generatesFrom_iff {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (A : Finset Γ) (P : List (GenStep Γ)) :
    GeneratesFrom B A P ↔ ∃ hne : P ≠ [], ValidSteps B P ∧ (P.getLast hne).eval = A := by rfl

/-- A generating sequence is valid. -/
theorem GeneratesFrom.validSteps {Γ : Type*} [DecidableEq Γ]
    {B : Finset (Finset Γ)} {A : Finset Γ} {P : List (GenStep Γ)}
    (hP : GeneratesFrom B A P) : ValidSteps B P := hP.choose_spec.1

/-- Simultaneous generation of a family `T` of target sets from `B`: every `A ∈ T`
appears as the output of some step in `P`. -/
def GeneratesAllFrom {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (T : Finset (Finset Γ)) (P : List (GenStep Γ)) : Prop :=
  ValidSteps B P ∧ ∀ A ∈ T, ∃ s ∈ P, s.eval = A

/-- Unfolding characterization of `GeneratesAllFrom`. -/
theorem generatesAllFrom_iff {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) (T : Finset (Finset Γ)) (P : List (GenStep Γ)) :
    GeneratesAllFrom B T P ↔ ValidSteps B P ∧ ∀ A ∈ T, ∃ s ∈ P, s.eval = A := by rfl

/-- Number of intersection steps in `P`. -/
def interCount {Γ : Type*} (P : List (GenStep Γ)) : ℕ :=
  (P.filter fun s ↦ s.op == .inter).length

/-- Number of union steps in `P`. -/
def unionCount {Γ : Type*} (P : List (GenStep Γ)) : ℕ :=
  (P.filter fun s ↦ s.op == .union).length

/-- An empty sequence has zero intersections. -/
@[simp] theorem interCount_nil {Γ : Type*} : interCount ([] : List (GenStep Γ)) = 0 := by rfl

/-- An empty sequence has zero unions. -/
@[simp] theorem unionCount_nil {Γ : Type*} : unionCount ([] : List (GenStep Γ)) = 0 := by rfl

/-- Cons formula for `interCount`. -/
@[simp] theorem interCount_cons {Γ : Type*} (s : GenStep Γ) (rest : List (GenStep Γ)) :
    interCount (s :: rest) = (if s.op == .inter then 1 else 0) + interCount rest := by
  cases h : s.op <;> simp [interCount, h, Nat.add_comm]

/-- Cons formula for `unionCount`. -/
@[simp] theorem unionCount_cons {Γ : Type*} (s : GenStep Γ) (rest : List (GenStep Γ)) :
    unionCount (s :: rest) = (if s.op == .union then 1 else 0) + unionCount rest := by
  cases h : s.op <;> simp [unionCount, h, Nat.add_comm]

/-- `interCount` is additive under list concatenation. -/
@[simp] theorem interCount_append {Γ : Type*} (P₁ P₂ : List (GenStep Γ)) :
    interCount (P₁ ++ P₂) = interCount P₁ + interCount P₂ := by
  simp [interCount, List.filter_append]

/-- `unionCount` is additive under list concatenation. -/
@[simp] theorem unionCount_append {Γ : Type*} (P₁ P₂ : List (GenStep Γ)) :
    unionCount (P₁ ++ P₂) = unionCount P₁ + unionCount P₂ := by
  simp [unionCount, List.filter_append]

/-- Every step is either an intersection or a union, so their counts sum to `P.length`. -/
theorem interCount_add_unionCount {Γ : Type*} (P : List (GenStep Γ)) :
    interCount P + unionCount P = P.length := by
  induction P with
  | nil => rfl
  | cons s rest ih =>
    rw [interCount_cons, unionCount_cons, List.length_cons]
    cases s.op <;> dsimp <;> omega

/-- The last step of a non-empty sequence belongs to `endPool`. -/
theorem getLast_eval_mem_endPool {Γ : Type*} [DecidableEq Γ]
    (avail : Finset (Finset Γ)) {P : List (GenStep Γ)} (hne : P ≠ []) :
    (P.getLast hne).eval ∈ endPool avail P :=
  mem_endPool_of_mem_steps avail (List.getLast_mem hne)

/-- If `P` generates `A` from `B`, then `A ∈ endPool B P`. -/
theorem mem_endPool_of_generatesFrom {Γ : Type*} [DecidableEq Γ]
    {B : Finset (Finset Γ)} {A : Finset Γ} {P : List (GenStep Γ)}
    (hP : GeneratesFrom B A P) : A ∈ endPool B P := by
  rcases hP with ⟨hne, _, hlast⟩
  rw [← hlast]
  exact getLast_eval_mem_endPool B hne

/-- Any set in `endPool B P` can be emitted as the final step with one extra union step. -/
theorem generatesFrom_of_mem_endPool {Γ : Type*} [DecidableEq Γ]
    {B : Finset (Finset Γ)} {A : Finset Γ} {P : List (GenStep Γ)}
    (hv : ValidSteps B P) (hA : A ∈ endPool B P) :
    GeneratesFrom B A (P ++ [⟨.union, A, A⟩]) := by
  have hne₂ : ([⟨.union, A, A⟩] : List (GenStep Γ)) ≠ [] := List.cons_ne_nil _ _
  have hne : P ++ [⟨.union, A, A⟩] ≠ [] := List.append_ne_nil_of_right_ne_nil P hne₂
  refine ⟨hne, ?_, ?_⟩
  · rw [validSteps_append]
    exact ⟨hv, hA, hA, trivial⟩
  · rw [getLast_append_right P hne hne₂]
    simp

/-- Any set in `endPool B P` can be emitted as the final step with one extra intersection step. -/
theorem generatesFrom_of_mem_endPool_inter {Γ : Type*} [DecidableEq Γ]
    {B : Finset (Finset Γ)} {A : Finset Γ} {P : List (GenStep Γ)}
    (hv : ValidSteps B P) (hA : A ∈ endPool B P) :
    GeneratesFrom B A (P ++ [⟨.inter, A, A⟩]) := by
  have hne₂ : ([⟨.inter, A, A⟩] : List (GenStep Γ)) ≠ [] := List.cons_ne_nil _ _
  have hne : P ++ [⟨.inter, A, A⟩] ≠ [] := List.append_ne_nil_of_right_ne_nil P hne₂
  refine ⟨hne, ?_, ?_⟩
  · rw [validSteps_append]
    exact ⟨hv, hA, hA, trivial⟩
  · rw [getLast_append_right P hne hne₂]
    simp

/-- `A` is finitely constructible from `B` by pairwise unions and intersections. -/
def ReachableFrom {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) : Prop :=
  ∃ P : List (GenStep Γ), GeneratesFrom B A P

/-- Unfolding characterization of `ReachableFrom`. -/
theorem reachableFrom_iff {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) :
    ReachableFrom A B ↔ ∃ P : List (GenStep Γ), GeneratesFrom B A P := by rfl

/-- `ReachableFrom A B` holds iff some valid sequence places `A` in `endPool B P`. -/
theorem reachableFrom_iff_mem_endPool {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) :
    ReachableFrom A B ↔ ∃ P : List (GenStep Γ), ValidSteps B P ∧ A ∈ endPool B P := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P, hP.choose_spec.1, mem_endPool_of_generatesFrom hP⟩
  · rintro ⟨P, hv, hA⟩
    exact ⟨P ++ [⟨.union, A, A⟩], generatesFrom_of_mem_endPool hv hA⟩

/-- Every generator `A ∈ B` is reachable from `B`. -/
theorem reachableFrom_of_mem {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} (hA : A ∈ B) :
    ReachableFrom A B :=
  ⟨[⟨.union, A, A⟩], List.cons_ne_nil _ _, ⟨hA, hA, trivial⟩, by simp⟩

/-! ## 2. Discrete, Intersection, and Union Complexity in `ℕ∞` -/

/-- Discrete complexity `D(A | B) ∈ ℕ⁺ ∪ {∞}`: minimum length `t ≥ 1` of a sequence
generating `A` from `B`, or `⊤` if `A` is unreachable from `B`. -/
noncomputable def discComp {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) : ℕ∞ :=
  ⨅ P : {P : List (GenStep Γ) // GeneratesFrom B A P}, (P.1.length : ℕ∞)

/-- Intersection complexity `D_∩(A | B) ∈ ℕ ∪ {∞}`: minimum number of intersections
in any sequence generating `A` from `B`, or `⊤` if unreachable. -/
noncomputable def interComp {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) : ℕ∞ :=
  ⨅ P : {P : List (GenStep Γ) // GeneratesFrom B A P}, (interCount P.1 : ℕ∞)

/-- Union complexity `D_∪(A | B) ∈ ℕ ∪ {∞}`: minimum number of unions in any
sequence generating `A` from `B`, or `⊤` if unreachable. -/
noncomputable def unionComp {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) : ℕ∞ :=
  ⨅ P : {P : List (GenStep Γ) // GeneratesFrom B A P}, (unionCount P.1 : ℕ∞)

/-- Simultaneous discrete complexity `D(T | B)`: minimum length of a valid sequence
from `B` in which every target `A ∈ T` appears. -/
noncomputable def multiDiscComp {Γ : Type*} [DecidableEq Γ]
    (T : Finset (Finset Γ)) (B : Finset (Finset Γ)) : ℕ∞ :=
  ⨅ P : {P : List (GenStep Γ) // GeneratesAllFrom B T P}, (P.1.length : ℕ∞)

/-- Simultaneous intersection complexity `D_∩(T | B)`. -/
noncomputable def multiInterComp {Γ : Type*} [DecidableEq Γ]
    (T : Finset (Finset Γ)) (B : Finset (Finset Γ)) : ℕ∞ :=
  ⨅ P : {P : List (GenStep Γ) // GeneratesAllFrom B T P}, (interCount P.1 : ℕ∞)

/-- Simultaneous union complexity `D_∪(T | B)`. -/
noncomputable def multiUnionComp {Γ : Type*} [DecidableEq Γ]
    (T : Finset (Finset Γ)) (B : Finset (Finset Γ)) : ℕ∞ :=
  ⨅ P : {P : List (GenStep Γ) // GeneratesAllFrom B T P}, (unionCount P.1 : ℕ∞)

/-- Any generating sequence gives an upper bound on `discComp`. -/
theorem discComp_le {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {P : List (GenStep Γ)}
    (hP : GeneratesFrom B A P) : discComp A B ≤ P.length :=
  iInf_le (fun Q : {Q // GeneratesFrom B A Q} ↦ (Q.1.length : ℕ∞)) ⟨P, hP⟩

/-- A lower bound on `discComp` holds iff it bounds every generating sequence. -/
theorem le_discComp_iff {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {m : ℕ∞} :
    m ≤ discComp A B ↔ ∀ P : List (GenStep Γ), GeneratesFrom B A P → m ≤ P.length := by
  simp only [discComp, le_iInf_iff, Subtype.forall]

/-- Every finite upper bound on `discComp` is witnessed by a generating sequence. -/
theorem discComp_le_iff {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {t : ℕ} :
    discComp A B ≤ t ↔ ∃ P : List (GenStep Γ), GeneratesFrom B A P ∧ P.length ≤ t := by
  simp only [discComp, ENat.iInf_natCast_le_natCast_iff, Subtype.exists, exists_prop]

/-- `discComp A B` is finite iff `A` is reachable from `B`. -/
theorem discComp_ne_top_iff {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} :
    discComp A B ≠ ⊤ ↔ ReachableFrom A B := by
  rw [discComp, ENat.iInf_natCast_ne_top, nonempty_subtype]
  rfl

/-- Every reachable target attains its minimum discrete complexity. -/
theorem exists_generatesFrom_length_eq_discComp {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} (h : ReachableFrom A B) :
    ∃ P : List (GenStep Γ), GeneratesFrom B A P ∧ (P.length : ℕ∞) = discComp A B := by
  have : Nonempty {P : List (GenStep Γ) // GeneratesFrom B A P} := nonempty_subtype.mpr h
  obtain ⟨⟨P, hP⟩, hmin⟩ :=
    ENat.exists_eq_iInf (fun Q : {Q // GeneratesFrom B A Q} ↦ (Q.1.length : ℕ∞))
  exact ⟨P, hP, hmin⟩

/-- Every generating sequence has length at least `1`, so `1 ≤ D(A | B)`. -/
theorem one_le_discComp {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) : (1 : ℕ∞) ≤ discComp A B := by
  rw [le_discComp_iff]
  intro P ⟨hne, _, _⟩
  exact_mod_cast List.length_pos_iff_ne_nil.mpr hne

/-- Any generating sequence gives an upper bound on `interComp`. -/
theorem interComp_le {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {P : List (GenStep Γ)}
    (hP : GeneratesFrom B A P) : interComp A B ≤ interCount P :=
  iInf_le (fun Q : {Q // GeneratesFrom B A Q} ↦ (interCount Q.1 : ℕ∞)) ⟨P, hP⟩

/-- A valid sequence placing `A` in `endPool B P` bounds `interComp A B` by `interCount P`. -/
theorem interComp_le_of_mem_endPool {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {P : List (GenStep Γ)}
    (hv : ValidSteps B P) (hA : A ∈ endPool B P) :
    interComp A B ≤ interCount P := by
  simpa using interComp_le (generatesFrom_of_mem_endPool hv hA)

/-- A lower bound on `interComp` holds iff it bounds every generating sequence. -/
theorem le_interComp_iff {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {m : ℕ∞} :
    m ≤ interComp A B ↔ ∀ P : List (GenStep Γ), GeneratesFrom B A P → m ≤ interCount P := by
  simp only [interComp, le_iInf_iff, Subtype.forall]

/-- Every finite upper bound on `interComp` is witnessed by a generating sequence. -/
theorem interComp_le_iff {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {k : ℕ} :
    interComp A B ≤ k ↔ ∃ P : List (GenStep Γ), GeneratesFrom B A P ∧ interCount P ≤ k := by
  simp only [interComp, ENat.iInf_natCast_le_natCast_iff, Subtype.exists, exists_prop]

/-- `interComp A B` is finite iff `A` is reachable from `B`. -/
theorem interComp_ne_top_iff {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} :
    interComp A B ≠ ⊤ ↔ ReachableFrom A B := by
  rw [interComp, ENat.iInf_natCast_ne_top, nonempty_subtype]
  rfl

/-- Every reachable target attains its minimum intersection complexity. -/
theorem exists_generatesFrom_interCount_eq_interComp {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} (h : ReachableFrom A B) :
    ∃ P : List (GenStep Γ), GeneratesFrom B A P ∧ (interCount P : ℕ∞) = interComp A B := by
  have : Nonempty {P : List (GenStep Γ) // GeneratesFrom B A P} := nonempty_subtype.mpr h
  obtain ⟨⟨P, hP⟩, hmin⟩ :=
    ENat.exists_eq_iInf (fun Q : {Q // GeneratesFrom B A Q} ↦ (interCount Q.1 : ℕ∞))
  exact ⟨P, hP, hmin⟩

/-- Any generating sequence gives an upper bound on `unionComp`. -/
theorem unionComp_le {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {P : List (GenStep Γ)}
    (hP : GeneratesFrom B A P) : unionComp A B ≤ unionCount P :=
  iInf_le (fun Q : {Q // GeneratesFrom B A Q} ↦ (unionCount Q.1 : ℕ∞)) ⟨P, hP⟩

/-- A valid sequence placing `A` in `endPool B P` bounds `unionComp A B` by `unionCount P`. -/
theorem unionComp_le_of_mem_endPool {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {P : List (GenStep Γ)}
    (hv : ValidSteps B P) (hA : A ∈ endPool B P) :
    unionComp A B ≤ unionCount P := by
  simpa using unionComp_le (generatesFrom_of_mem_endPool_inter hv hA)

/-- A lower bound on `unionComp` holds iff it bounds every generating sequence. -/
theorem le_unionComp_iff {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} {m : ℕ∞} :
    m ≤ unionComp A B ↔ ∀ P : List (GenStep Γ), GeneratesFrom B A P → m ≤ unionCount P := by
  simp only [unionComp, le_iInf_iff, Subtype.forall]

/-- `unionComp A B` is finite iff `A` is reachable from `B`. -/
theorem unionComp_ne_top_iff {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} :
    unionComp A B ≠ ⊤ ↔ ReachableFrom A B := by
  rw [unionComp, ENat.iInf_natCast_ne_top, nonempty_subtype]
  rfl

/-- Every reachable target attains its minimum union complexity. -/
theorem exists_generatesFrom_unionCount_eq_unionComp {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} (h : ReachableFrom A B) :
    ∃ P : List (GenStep Γ), GeneratesFrom B A P ∧ (unionCount P : ℕ∞) = unionComp A B := by
  have : Nonempty {P : List (GenStep Γ) // GeneratesFrom B A P} := nonempty_subtype.mpr h
  obtain ⟨⟨P, hP⟩, hmin⟩ :=
    ENat.exists_eq_iInf (fun Q : {Q // GeneratesFrom B A Q} ↦ (unionCount Q.1 : ℕ∞))
  exact ⟨P, hP, hmin⟩

/-- Upper bound on `multiDiscComp` from a witness sequence. -/
theorem multiDiscComp_le {Γ : Type*} [DecidableEq Γ]
    {T B : Finset (Finset Γ)} {P : List (GenStep Γ)}
    (hP : GeneratesAllFrom B T P) : multiDiscComp T B ≤ P.length :=
  iInf_le (fun Q : {Q // GeneratesAllFrom B T Q} ↦ (Q.1.length : ℕ∞)) ⟨P, hP⟩

/-- Upper bound on `multiInterComp` from a witness sequence. -/
theorem multiInterComp_le {Γ : Type*} [DecidableEq Γ]
    {T B : Finset (Finset Γ)} {P : List (GenStep Γ)}
    (hP : GeneratesAllFrom B T P) : multiInterComp T B ≤ interCount P :=
  iInf_le (fun Q : {Q // GeneratesAllFrom B T Q} ↦ (interCount Q.1 : ℕ∞)) ⟨P, hP⟩

/-- Upper bound on `multiUnionComp` from a witness sequence. -/
theorem multiUnionComp_le {Γ : Type*} [DecidableEq Γ]
    {T B : Finset (Finset Γ)} {P : List (GenStep Γ)}
    (hP : GeneratesAllFrom B T P) : multiUnionComp T B ≤ unionCount P :=
  iInf_le (fun Q : {Q // GeneratesAllFrom B T Q} ↦ (unionCount Q.1 : ℕ∞)) ⟨P, hP⟩

/-- Every finite simultaneous discrete complexity is attained by a witness sequence. -/
theorem exists_generatesAllFrom_length_eq_multiDiscComp {Γ : Type*} [DecidableEq Γ]
    {T B : Finset (Finset Γ)} (h : multiDiscComp T B ≠ ⊤) :
    ∃ P : List (GenStep Γ), GeneratesAllFrom B T P ∧ (P.length : ℕ∞) = multiDiscComp T B := by
  have : Nonempty {P : List (GenStep Γ) // GeneratesAllFrom B T P} := by
    rw [multiDiscComp, ENat.iInf_natCast_ne_top] at h
    exact h
  obtain ⟨⟨P, hP⟩, hmin⟩ :=
    ENat.exists_eq_iInf (fun Q : {Q // GeneratesAllFrom B T Q} ↦ (Q.1.length : ℕ∞))
  exact ⟨P, hP, hmin⟩

/-- Every finite simultaneous intersection complexity is attained by a witness sequence. -/
theorem exists_generatesAllFrom_interCount_eq_multiInterComp {Γ : Type*} [DecidableEq Γ]
    {T B : Finset (Finset Γ)} (h : multiInterComp T B ≠ ⊤) :
    ∃ P : List (GenStep Γ), GeneratesAllFrom B T P ∧ (interCount P : ℕ∞) = multiInterComp T B := by
  have : Nonempty {P : List (GenStep Γ) // GeneratesAllFrom B T P} := by
    rw [multiInterComp, ENat.iInf_natCast_ne_top] at h
    exact h
  obtain ⟨⟨P, hP⟩, hmin⟩ :=
    ENat.exists_eq_iInf (fun Q : {Q // GeneratesAllFrom B T Q} ↦ (interCount Q.1 : ℕ∞))
  exact ⟨P, hP, hmin⟩

/-- Every finite simultaneous union complexity is attained by a witness sequence. -/
theorem exists_generatesAllFrom_unionCount_eq_multiUnionComp {Γ : Type*} [DecidableEq Γ]
    {T B : Finset (Finset Γ)} (h : multiUnionComp T B ≠ ⊤) :
    ∃ P : List (GenStep Γ), GeneratesAllFrom B T P ∧ (unionCount P : ℕ∞) = multiUnionComp T B := by
  have : Nonempty {P : List (GenStep Γ) // GeneratesAllFrom B T P} := by
    rw [multiUnionComp, ENat.iInf_natCast_ne_top] at h
    exact h
  obtain ⟨⟨P, hP⟩, hmin⟩ :=
    ENat.exists_eq_iInf (fun Q : {Q // GeneratesAllFrom B T Q} ↦ (unionCount Q.1 : ℕ∞))
  exact ⟨P, hP, hmin⟩

/-- `discComp` is antitone in the generator family `B`. -/
theorem discComp_mono_gens {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) {B₁ B₂ : Finset (Finset Γ)} (h : B₁ ⊆ B₂) :
    discComp A B₂ ≤ discComp A B₁ :=
  le_discComp_iff.mpr fun _ ⟨hne, hv, hlast⟩ ↦
    discComp_le ⟨hne, validSteps_mono h hv, hlast⟩

/-- `interComp` is antitone in the generator family `B`. -/
theorem interComp_mono_gens {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) {B₁ B₂ : Finset (Finset Γ)} (h : B₁ ⊆ B₂) :
    interComp A B₂ ≤ interComp A B₁ :=
  le_interComp_iff.mpr fun _ ⟨hne, hv, hlast⟩ ↦
    interComp_le ⟨hne, validSteps_mono h hv, hlast⟩

/-- `unionComp` is antitone in the generator family `B`. -/
theorem unionComp_mono_gens {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) {B₁ B₂ : Finset (Finset Γ)} (h : B₁ ⊆ B₂) :
    unionComp A B₂ ≤ unionComp A B₁ :=
  le_unionComp_iff.mpr fun _ ⟨hne, hv, hlast⟩ ↦
    unionComp_le ⟨hne, validSteps_mono h hv, hlast⟩

/-! ## 3. Facts 4–8 (Trivial Bounds, Additivity, Chain Rule, Relativization, Empty Set) -/

/-- **Fact 4 (`f:first_trivial_fact`, part 1)**: If `A ∈ B`, then `D(A | B) = 1`. -/
theorem discComp_of_mem {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} (hA : A ∈ B) :
    discComp A B = 1 := by
  apply le_antisymm
  · exact discComp_le (P := [⟨.union, A, A⟩])
      ⟨List.cons_ne_nil _ _, ⟨hA, hA, trivial⟩, by simp⟩
  · exact one_le_discComp A B

/-- **Fact 4 (`f:first_trivial_fact`, part 2)**: If `A ∈ B`, then `D_∩(A | B) = 0`. -/
theorem interComp_of_mem {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} (hA : A ∈ B) :
    interComp A B = 0 :=
  nonpos_iff_eq_zero.mp <| interComp_le (P := [⟨.union, A, A⟩])
    ⟨List.cons_ne_nil _ _, ⟨hA, hA, trivial⟩, by simp⟩

/-- **Fact 4 (`f:first_trivial_fact`, part 3)**: If `A ∈ B`, then `D_∪(A | B) = 0`. -/
theorem unionComp_of_mem {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} (hA : A ∈ B) :
    unionComp A B = 0 :=
  nonpos_iff_eq_zero.mp <| unionComp_le (P := [⟨.inter, A, A⟩])
    ⟨List.cons_ne_nil _ _, ⟨hA, hA, trivial⟩, by simp⟩

/-- **Fact 5 (`f:additivity`)**: `D_∩(A | B) + D_∪(A | B) ≤ D(A | B)` in `ℕ∞`. -/
theorem interComp_add_unionComp_le_discComp {Γ : Type*} [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) :
    interComp A B + unionComp A B ≤ discComp A B := by
  rw [le_discComp_iff]
  intro P hP
  calc
    interComp A B + unionComp A B ≤ (interCount P : ℕ∞) + (unionCount P : ℕ∞) :=
      add_le_add (interComp_le hP) (unionComp_le hP)
    _ = ((interCount P + unionCount P : ℕ) : ℕ∞) := by norm_cast
    _ = (P.length : ℕ∞) := by rw [interCount_add_unionCount]

/-- Helper concatenating a construction of `E` from `B` with a construction of `A` from
`insert E B`. -/
private theorem generatesFrom_chain {Γ : Type*} [DecidableEq Γ]
    {A E : Finset Γ} {B : Finset (Finset Γ)} {P₁ P₂ : List (GenStep Γ)}
    (hE : GeneratesFrom B E P₁) (hA : GeneratesFrom (insert E B) A P₂) :
    GeneratesFrom B A (P₁ ++ P₂) := by
  rcases hA with ⟨hne₂, hv₂, hlast₂⟩
  have hsub : insert E B ⊆ endPool B P₁ :=
    Finset.insert_subset (mem_endPool_of_generatesFrom hE) (subset_endPool B P₁)
  have hne : P₁ ++ P₂ ≠ [] := List.append_ne_nil_of_right_ne_nil P₁ hne₂
  refine ⟨hne, (validSteps_append B P₁ P₂).mpr ⟨hE.choose_spec.1, validSteps_mono hsub hv₂⟩, ?_⟩
  rw [getLast_append_right P₁ hne hne₂, hlast₂]

/-- **Fact 6 (`f:chain_rule`, total length)**: `D(A | B) ≤ D(A | E, B) + D(E | B)`. -/
theorem discComp_chain_rule {Γ : Type*} [DecidableEq Γ]
    (A E : Finset Γ) (B : Finset (Finset Γ)) :
    discComp A B ≤ discComp A (insert E B) + discComp E B := by
  by_cases hA : ReachableFrom A (insert E B)
  · by_cases hE : ReachableFrom E B
    · obtain ⟨P₁, hP₁, hlen₁⟩ := exists_generatesFrom_length_eq_discComp hE
      obtain ⟨P₂, hP₂, hlen₂⟩ := exists_generatesFrom_length_eq_discComp hA
      rw [← hlen₁, ← hlen₂]
      exact (discComp_le (generatesFrom_chain hP₁ hP₂)).trans_eq (by simp [add_comm])
    · have ht : discComp E B = ⊤ := not_not.mp (mt discComp_ne_top_iff.mp hE)
      simp [ht]
  · have ht : discComp A (insert E B) = ⊤ := not_not.mp (mt discComp_ne_top_iff.mp hA)
    simp [ht]

/-- **Fact 6 (`f:chain_rule`, intersections)**: `D_∩(A | B) ≤ D_∩(A | E, B) + D_∩(E | B)`. -/
theorem interComp_chain_rule {Γ : Type*} [DecidableEq Γ]
    (A E : Finset Γ) (B : Finset (Finset Γ)) :
    interComp A B ≤ interComp A (insert E B) + interComp E B := by
  by_cases hA : ReachableFrom A (insert E B)
  · by_cases hE : ReachableFrom E B
    · obtain ⟨P₁, hP₁, hcnt₁⟩ := exists_generatesFrom_interCount_eq_interComp hE
      obtain ⟨P₂, hP₂, hcnt₂⟩ := exists_generatesFrom_interCount_eq_interComp hA
      rw [← hcnt₁, ← hcnt₂]
      exact (interComp_le (generatesFrom_chain hP₁ hP₂)).trans_eq (by simp [add_comm])
    · have ht : interComp E B = ⊤ := not_not.mp (mt interComp_ne_top_iff.mp hE)
      simp [ht]
  · have ht : interComp A (insert E B) = ⊤ := not_not.mp (mt interComp_ne_top_iff.mp hA)
    simp [ht]

/-- **Fact 6 (`f:chain_rule`, unions)**: `D_∪(A | B) ≤ D_∪(A | E, B) + D_∪(E | B)`. -/
theorem unionComp_chain_rule {Γ : Type*} [DecidableEq Γ]
    (A E : Finset Γ) (B : Finset (Finset Γ)) :
    unionComp A B ≤ unionComp A (insert E B) + unionComp E B := by
  by_cases hA : ReachableFrom A (insert E B)
  · by_cases hE : ReachableFrom E B
    · obtain ⟨P₁, hP₁, hcnt₁⟩ := exists_generatesFrom_unionCount_eq_unionComp hE
      obtain ⟨P₂, hP₂, hcnt₂⟩ := exists_generatesFrom_unionCount_eq_unionComp hA
      rw [← hcnt₁, ← hcnt₂]
      exact (unionComp_le (generatesFrom_chain hP₁ hP₂)).trans_eq (by simp [add_comm])
    · have ht : unionComp E B = ⊤ := not_not.mp (mt unionComp_ne_top_iff.mp hE)
      simp [ht]
  · have ht : unionComp A (insert E B) = ⊤ := not_not.mp (mt unionComp_ne_top_iff.mp hA)
    simp [ht]

/-- Relativize a single construction step by intersecting both operands with `U`. -/
def GenStep.restrict {Γ : Type*} [DecidableEq Γ] (U : Finset Γ) (s : GenStep Γ) : GenStep Γ :=
  ⟨s.op, s.lhs ∩ U, s.rhs ∩ U⟩

/-- Relativization commutes with `GenStep.eval`. -/
@[simp] theorem GenStep.eval_restrict {Γ : Type*} [DecidableEq Γ]
    (U : Finset Γ) (s : GenStep Γ) :
    (s.restrict U).eval = s.eval ∩ U := by
  cases hop : s.op <;> simp only [GenStep.restrict, GenStep.eval, hop]
  · exact (Finset.union_inter_distrib_right _ _ _).symm
  · ext x; simp only [Finset.mem_inter]; tauto

/-- Relativizing a valid step sequence yields a valid step sequence on the restricted pool. -/
theorem validSteps_restrict {Γ : Type*} [DecidableEq Γ]
    (U : Finset Γ) (avail : Finset (Finset Γ)) {P : List (GenStep Γ)}
    (hv : ValidSteps avail P) :
    ValidSteps (avail.image (· ∩ U)) (P.map (GenStep.restrict U)) := by
  induction P generalizing avail with
  | nil => trivial
  | cons s rest ih =>
    rcases hv with ⟨hl, hr, hrest⟩
    refine ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hr, ?_⟩
    have himg : (insert s.eval avail).image (· ∩ U) =
        insert (s.restrict U).eval (avail.image (· ∩ U)) := by
      rw [Finset.image_insert, GenStep.eval_restrict]
    rw [← himg]
    exact ih (insert s.eval avail) hrest

/-- Relativizing a generating sequence generates `A ∩ U` from `B_U`. -/
theorem generatesFrom_restrict {Γ : Type*} [DecidableEq Γ]
    (U : Finset Γ) {B : Finset (Finset Γ)} {A : Finset Γ} {P : List (GenStep Γ)}
    (hP : GeneratesFrom B A P) :
    GeneratesFrom (B.image (· ∩ U)) (A ∩ U) (P.map (GenStep.restrict U)) := by
  rcases hP with ⟨hne, hv, hlast⟩
  have hne' : P.map (GenStep.restrict U) ≠ [] := fun hnil ↦ hne (List.map_eq_nil_iff.mp hnil)
  refine ⟨hne', validSteps_restrict U B hv, ?_⟩
  rw [List.getLast_map hne', GenStep.eval_restrict, hlast]

/-- Relativization preserves `interCount`. -/
@[simp] theorem interCount_restrict {Γ : Type*} [DecidableEq Γ]
    (U : Finset Γ) (P : List (GenStep Γ)) :
    interCount (P.map (GenStep.restrict U)) = interCount P := by
  induction P with
  | nil => rfl
  | cons s rest ih => simp [GenStep.restrict, ih]

/-- Relativization preserves `unionCount`. -/
@[simp] theorem unionCount_restrict {Γ : Type*} [DecidableEq Γ]
    (U : Finset Γ) (P : List (GenStep Γ)) :
    unionCount (P.map (GenStep.restrict U)) = unionCount P := by
  induction P with
  | nil => rfl
  | cons s rest ih => simp [GenStep.restrict, ih]

/-- **Fact 7 (`main.tex:523`, Relativization)**: `D(A_U | B_U) ≤ D(A | B)`. -/
theorem discComp_restrict_le {Γ : Type*} [DecidableEq Γ]
    (U A : Finset Γ) (B : Finset (Finset Γ)) :
    discComp (A ∩ U) (B.image (· ∩ U)) ≤ discComp A B :=
  le_discComp_iff.mpr fun _ hP ↦ by
    simpa [List.length_map] using discComp_le (generatesFrom_restrict U hP)

/-- Relativization inequality for intersection complexity: `D_∩(A_U | B_U) ≤ D_∩(A | B)`. -/
theorem interComp_restrict_le {Γ : Type*} [DecidableEq Γ]
    (U A : Finset Γ) (B : Finset (Finset Γ)) :
    interComp (A ∩ U) (B.image (· ∩ U)) ≤ interComp A B :=
  le_interComp_iff.mpr fun _ hP ↦ by
    simpa [interCount_restrict] using interComp_le (generatesFrom_restrict U hP)

/-- Relativization inequality for union complexity: `D_∪(A_U | B_U) ≤ D_∪(A | B)`. -/
theorem unionComp_restrict_le {Γ : Type*} [DecidableEq Γ]
    (U A : Finset Γ) (B : Finset (Finset Γ)) :
    unionComp (A ∩ U) (B.image (· ∩ U)) ≤ unionComp A B :=
  le_unionComp_iff.mpr fun _ hP ↦ by
    simpa [unionCount_restrict] using unionComp_le (generatesFrom_restrict U hP)

/-- Helper eliminating `∅` from a step sequence without increasing `interCount`. -/
theorem stripEmpty_endPool {Γ : Type*} [DecidableEq Γ]
    (avail : Finset (Finset Γ)) (P : List (GenStep Γ))
    (hv : ValidSteps (insert ∅ avail) P) :
    ∃ P' : List (GenStep Γ),
      ValidSteps avail P' ∧
      interCount P' ≤ interCount P ∧
      ∀ X ∈ endPool (insert ∅ avail) P, X.Nonempty → X ∈ endPool avail P' := by
  induction P generalizing avail with
  | nil =>
    refine ⟨[], trivial, le_refl 0, fun X hX hne ↦ ?_⟩
    rcases Finset.mem_insert.mp hX with rfl | hmem
    · exact absurd hne Finset.not_nonempty_empty
    · exact hmem
  | cons s rest ih =>
    rcases hv with ⟨hl, hr, hrest⟩
    have hpool_of_mem : ∀ {Y : Finset Γ}, Y ∈ avail →
        insert Y (insert ∅ avail) = insert ∅ avail := fun hY ↦ by
      ext Z; simp only [Finset.mem_insert]; constructor
      · rintro (rfl | rfl | hZ)
        · exact Or.inr hY
        · exact Or.inl rfl
        · exact Or.inr hZ
      · rintro (rfl | hZ)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hZ)
    by_cases hse : s.eval = ∅
    · have hpool : insert s.eval (insert ∅ avail) = insert ∅ avail := by
        rw [hse, Finset.insert_idem]
      rw [hpool] at hrest
      obtain ⟨P', hv', hcnt', hmem'⟩ := ih avail hrest
      refine ⟨P', hv', le_trans hcnt' (by rw [interCount_cons]; omega), fun X hX hne ↦ ?_⟩
      rw [endPool_cons, hpool] at hX
      exact hmem' X hX hne
    · cases hop : s.op with
      | union =>
        by_cases hle : s.lhs = ∅
        · have hre : s.rhs ≠ ∅ := fun h0 ↦ hse (by simp [GenStep.eval, hop, hle, h0])
          have heval : s.eval = s.rhs := by simp [GenStep.eval, hop, hle]
          have hr_avail : s.rhs ∈ avail := (Finset.mem_insert.mp hr).resolve_left hre
          have hpool : insert s.eval (insert ∅ avail) = insert ∅ avail :=
            heval ▸ hpool_of_mem hr_avail
          rw [hpool] at hrest
          obtain ⟨P', hv', hcnt', hmem'⟩ := ih avail hrest
          refine ⟨P', hv', by rw [interCount_cons, hop]; dsimp; omega, fun X hX hne ↦ ?_⟩
          rw [endPool_cons, hpool] at hX
          exact hmem' X hX hne
        · by_cases hre : s.rhs = ∅
          · have heval : s.eval = s.lhs := by simp [GenStep.eval, hop, hre]
            have hl_avail : s.lhs ∈ avail := (Finset.mem_insert.mp hl).resolve_left hle
            have hpool : insert s.eval (insert ∅ avail) = insert ∅ avail :=
              heval ▸ hpool_of_mem hl_avail
            rw [hpool] at hrest
            obtain ⟨P', hv', hcnt', hmem'⟩ := ih avail hrest
            refine ⟨P', hv', by rw [interCount_cons, hop]; dsimp; omega, fun X hX hne ↦ ?_⟩
            rw [endPool_cons, hpool] at hX
            exact hmem' X hX hne
          · have hl_avail : s.lhs ∈ avail := (Finset.mem_insert.mp hl).resolve_left hle
            have hr_avail : s.rhs ∈ avail := (Finset.mem_insert.mp hr).resolve_left hre
            have hswap : insert s.eval (insert ∅ avail) = insert ∅ (insert s.eval avail) := by
              ext Z; simp only [Finset.mem_insert]; tauto
            rw [hswap] at hrest
            obtain ⟨P', hv', hcnt', hmem'⟩ := ih (insert s.eval avail) hrest
            refine ⟨s :: P', ⟨hl_avail, hr_avail, hv'⟩,
              by rw [interCount_cons, interCount_cons, hop]; dsimp; omega, fun X hX hne ↦ ?_⟩
            rw [endPool_cons, hswap] at hX
            exact hmem' X hX hne
      | inter =>
        have hle : s.lhs ≠ ∅ := fun h0 ↦ hse (by simp [GenStep.eval, hop, h0])
        have hre : s.rhs ≠ ∅ := fun h0 ↦ hse (by simp [GenStep.eval, hop, h0])
        have hl_avail : s.lhs ∈ avail := (Finset.mem_insert.mp hl).resolve_left hle
        have hr_avail : s.rhs ∈ avail := (Finset.mem_insert.mp hr).resolve_left hre
        have hswap : insert s.eval (insert ∅ avail) = insert ∅ (insert s.eval avail) := by
          ext Z; simp only [Finset.mem_insert]; tauto
        rw [hswap] at hrest
        obtain ⟨P', hv', hcnt', hmem'⟩ := ih (insert s.eval avail) hrest
        refine ⟨s :: P', ⟨hl_avail, hr_avail, hv'⟩,
          by rw [interCount_cons, interCount_cons, hop]; dsimp; omega, fun X hX hne ↦ ?_⟩
        rw [endPool_cons, hswap] at hX
        exact hmem' X hX hne

/-- Adjoining `∅` does not change reachability of a non-empty target `A`. -/
theorem reachableFrom_insert_empty_iff {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} (hA : A.Nonempty) :
    ReachableFrom A (insert ∅ B) ↔ ReachableFrom A B := by
  constructor
  · rw [reachableFrom_iff_mem_endPool, reachableFrom_iff_mem_endPool]
    rintro ⟨P, hv, hmem⟩
    obtain ⟨P', hv', _, hmem'⟩ := stripEmpty_endPool B P hv
    exact ⟨P', hv', hmem' A hmem hA⟩
  · rintro ⟨P, hne, hv, hlast⟩
    exact ⟨P, hne, validSteps_mono (Finset.subset_insert ∅ B) hv, hlast⟩

/-- **Fact 8 (`f:use_empty`)**: If `A` is non-empty, `D_∩(A | B) = D_∩(A | B ∪ {∅})`. -/
theorem interComp_insert_empty {Γ : Type*} [DecidableEq Γ]
    {A : Finset Γ} (B : Finset (Finset Γ)) (hA : A.Nonempty) :
    interComp A (insert ∅ B) = interComp A B := by
  apply le_antisymm
  · exact interComp_mono_gens A (Finset.subset_insert ∅ B)
  · rw [le_interComp_iff]
    intro P hP
    obtain ⟨P', hv', hle', hmem'⟩ := stripEmpty_endPool B P hP.choose_spec.1
    exact (interComp_le_of_mem_endPool hv' (hmem' A (mem_endPool_of_generatesFrom hP) hA)).trans
      (by exact_mod_cast hle')

/-- Dual helper eliminating `Finset.univ` from a step sequence without increasing `interCount`. -/
theorem stripUniv_endPool {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (avail : Finset (Finset Γ)) (P : List (GenStep Γ))
    (hv : ValidSteps (insert Finset.univ avail) P) :
    ∃ P' : List (GenStep Γ),
      ValidSteps avail P' ∧
      interCount P' ≤ interCount P ∧
      ∀ X ∈ endPool (insert Finset.univ avail) P, X ≠ Finset.univ → X ∈ endPool avail P' := by
  induction P generalizing avail with
  | nil =>
    refine ⟨[], trivial, le_refl 0, fun X hX hne ↦ ?_⟩
    rcases Finset.mem_insert.mp hX with rfl | hmem
    · exact absurd rfl hne
    · exact hmem
  | cons s rest ih =>
    rcases hv with ⟨hl, hr, hrest⟩
    have hpool_of_mem : ∀ {Y : Finset Γ}, Y ∈ avail →
        insert Y (insert Finset.univ avail) = insert Finset.univ avail := fun hY ↦ by
      ext Z; simp only [Finset.mem_insert]; constructor
      · rintro (rfl | rfl | hZ)
        · exact Or.inr hY
        · exact Or.inl rfl
        · exact Or.inr hZ
      · rintro (rfl | hZ)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hZ)
    by_cases hsu : s.eval = Finset.univ
    · have hpool : insert s.eval (insert Finset.univ avail) = insert Finset.univ avail := by
        rw [hsu, Finset.insert_idem]
      rw [hpool] at hrest
      obtain ⟨P', hv', hcnt', hmem'⟩ := ih avail hrest
      refine ⟨P', hv', le_trans hcnt' (by rw [interCount_cons]; omega), fun X hX hne ↦ ?_⟩
      rw [endPool_cons, hpool] at hX
      exact hmem' X hX hne
    · cases hop : s.op with
      | inter =>
        by_cases hlu : s.lhs = Finset.univ
        · have hru : s.rhs ≠ Finset.univ := fun h0 ↦ hsu (by simp [GenStep.eval, hop, hlu, h0])
          have heval : s.eval = s.rhs := by simp [GenStep.eval, hop, hlu]
          have hr_avail : s.rhs ∈ avail := (Finset.mem_insert.mp hr).resolve_left hru
          have hpool : insert s.eval (insert Finset.univ avail) = insert Finset.univ avail :=
            heval ▸ hpool_of_mem hr_avail
          rw [hpool] at hrest
          obtain ⟨P', hv', hcnt', hmem'⟩ := ih avail hrest
          refine ⟨P', hv', by rw [interCount_cons, hop]; dsimp; omega, fun X hX hne ↦ ?_⟩
          rw [endPool_cons, hpool] at hX
          exact hmem' X hX hne
        · by_cases hru : s.rhs = Finset.univ
          · have heval : s.eval = s.lhs := by simp [GenStep.eval, hop, hru]
            have hl_avail : s.lhs ∈ avail := (Finset.mem_insert.mp hl).resolve_left hlu
            have hpool : insert s.eval (insert Finset.univ avail) = insert Finset.univ avail :=
              heval ▸ hpool_of_mem hl_avail
            rw [hpool] at hrest
            obtain ⟨P', hv', hcnt', hmem'⟩ := ih avail hrest
            refine ⟨P', hv', by rw [interCount_cons, hop]; dsimp; omega, fun X hX hne ↦ ?_⟩
            rw [endPool_cons, hpool] at hX
            exact hmem' X hX hne
          · have hl_avail : s.lhs ∈ avail := (Finset.mem_insert.mp hl).resolve_left hlu
            have hr_avail : s.rhs ∈ avail := (Finset.mem_insert.mp hr).resolve_left hru
            have hswap : insert s.eval (insert Finset.univ avail) =
                insert Finset.univ (insert s.eval avail) := by
              ext Z; simp only [Finset.mem_insert]; tauto
            rw [hswap] at hrest
            obtain ⟨P', hv', hcnt', hmem'⟩ := ih (insert s.eval avail) hrest
            refine ⟨s :: P', ⟨hl_avail, hr_avail, hv'⟩,
              by rw [interCount_cons, interCount_cons, hop]; dsimp; omega, fun X hX hne ↦ ?_⟩
            rw [endPool_cons, hswap] at hX
            exact hmem' X hX hne
      | union =>
        have hlu : s.lhs ≠ Finset.univ := fun h0 ↦ hsu (by simp [GenStep.eval, hop, h0])
        have hru : s.rhs ≠ Finset.univ := fun h0 ↦ hsu (by simp [GenStep.eval, hop, h0])
        have hl_avail : s.lhs ∈ avail := (Finset.mem_insert.mp hl).resolve_left hlu
        have hr_avail : s.rhs ∈ avail := (Finset.mem_insert.mp hr).resolve_left hru
        have hswap : insert s.eval (insert Finset.univ avail) =
            insert Finset.univ (insert s.eval avail) := by
          ext Z; simp only [Finset.mem_insert]; tauto
        rw [hswap] at hrest
        obtain ⟨P', hv', hcnt', hmem'⟩ := ih (insert s.eval avail) hrest
        refine ⟨s :: P', ⟨hl_avail, hr_avail, hv'⟩,
          by rw [interCount_cons, interCount_cons, hop]; dsimp; omega, fun X hX hne ↦ ?_⟩
        rw [endPool_cons, hswap] at hX
        exact hmem' X hX hne

/-- Dual of Fact 8: for `A ≠ Finset.univ`, adjoining `Finset.univ` leaves `D_∩(A | B)` unchanged. -/
theorem interComp_insert_univ {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} (B : Finset (Finset Γ)) (hA : A ≠ Finset.univ) :
    interComp A (insert Finset.univ B) = interComp A B := by
  apply le_antisymm
  · exact interComp_mono_gens A (Finset.subset_insert Finset.univ B)
  · rw [le_interComp_iff]
    intro P hP
    obtain ⟨P', hv', hle', hmem'⟩ := stripUniv_endPool B P hP.choose_spec.1
    exact (interComp_le_of_mem_endPool hv' (hmem' A (mem_endPool_of_generatesFrom hP) hA)).trans
      (by exact_mod_cast hle')

/-! ## 4. De Morgan Duality for Discrete Complexity -/

/-- Set complementation `Xᶜ = Finset.univ \ X` on a finite ground set `Γ`. -/
def complSet {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (X : Finset Γ) : Finset Γ :=
  Finset.univ \ X

/-- Membership characterization of `complSet`. -/
@[simp] theorem mem_complSet {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (X : Finset Γ) (x : Γ) :
    x ∈ complSet X ↔ x ∉ X := by
  simp [complSet]

/-- `complSet` is involutive. -/
@[simp] theorem complSet_involutive {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (X : Finset Γ) :
    complSet (complSet X) = X := by
  ext x; simp [complSet]

/-- De Morgan law for `complSet` of a union. -/
@[simp] theorem complSet_union {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (X Y : Finset Γ) :
    complSet (X ∪ Y) = complSet X ∩ complSet Y := by
  ext x; simp [complSet]

/-- De Morgan law for `complSet` of an intersection. -/
@[simp] theorem complSet_inter {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (X Y : Finset Γ) :
    complSet (X ∩ Y) = complSet X ∪ complSet Y := by
  ext x
  simp only [complSet, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union,
    Finset.mem_univ, true_and]
  tauto

/-- De Morgan dual of a single step `s`. -/
def GenStep.dual {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (s : GenStep Γ) : GenStep Γ :=
  ⟨s.op.dual, complSet s.lhs, complSet s.rhs⟩

/-- `GenStep.dual` is involutive. -/
@[simp] theorem GenStep.dual_involutive {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (s : GenStep Γ) : s.dual.dual = s := by
  cases s; simp [GenStep.dual]

/-- Evaluation of the dual step equals the complement of the original evaluation. -/
@[simp] theorem GenStep.eval_dual {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (s : GenStep Γ) :
    s.dual.eval = complSet s.eval := by
  cases hop : s.op <;> simp [GenStep.dual, GenStep.eval, GateOp.dual, hop]

/-- Dualizing preserves validity relative to the complemented pool. -/
theorem validSteps_dual {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (avail : Finset (Finset Γ)) {P : List (GenStep Γ)} (hv : ValidSteps avail P) :
    ValidSteps (avail.image complSet) (P.map GenStep.dual) := by
  induction P generalizing avail with
  | nil => trivial
  | cons s rest ih =>
    rcases hv with ⟨hl, hr, hrest⟩
    refine ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hr, ?_⟩
    have himg : (insert s.eval avail).image complSet =
        insert s.dual.eval (avail.image complSet) := by
      rw [Finset.image_insert, GenStep.eval_dual]
    rw [← himg]
    exact ih (insert s.eval avail) hrest

/-- Dualizing converts union steps into intersection steps. -/
@[simp] theorem interCount_map_dual {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (P : List (GenStep Γ)) :
    interCount (P.map GenStep.dual) = unionCount P := by
  induction P with
  | nil => rfl
  | cons s rest ih => cases hs : s.op <;> simp [GenStep.dual, GateOp.dual, hs, ih]

/-- Dualizing converts intersection steps into union steps. -/
@[simp] theorem unionCount_map_dual {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (P : List (GenStep Γ)) :
    unionCount (P.map GenStep.dual) = interCount P := by
  induction P with
  | nil => rfl
  | cons s rest ih => cases hs : s.op <;> simp [GenStep.dual, GateOp.dual, hs, ih]

/-- Dualizing a generating sequence generates `Aᶜ` from `Bᶜ`. -/
theorem generatesFrom_dual {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {B : Finset (Finset Γ)} {A : Finset Γ} {P : List (GenStep Γ)}
    (hP : GeneratesFrom B A P) :
    GeneratesFrom (B.image complSet) (complSet A) (P.map GenStep.dual) := by
  rcases hP with ⟨hne, hv, hlast⟩
  have hne' : P.map GenStep.dual ≠ [] := fun hnil ↦ hne (List.map_eq_nil_iff.mp hnil)
  refine ⟨hne', validSteps_dual B hv, ?_⟩
  rw [List.getLast_map hne', GenStep.eval_dual, hlast]

/-- Exact De Morgan duality between intersection complexity and union complexity:
`D_∩(Aᶜ | Bᶜ) = D_∪(A | B)`. -/
theorem interComp_compl_eq_unionComp {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (A : Finset Γ) (B : Finset (Finset Γ)) :
    interComp (complSet A) (B.image complSet) = unionComp A B := by
  have hinv_gens : (B.image complSet).image complSet = B := by
    ext X
    simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨Z, hZB, rfl⟩, h⟩ ↦ by simpa [← h] using hZB,
      fun hXB ↦ ⟨complSet X, ⟨X, hXB, rfl⟩, complSet_involutive X⟩⟩
  apply le_antisymm
  · exact le_unionComp_iff.mpr fun _ hP ↦ by
      simpa [interCount_map_dual] using interComp_le (generatesFrom_dual hP)
  · exact le_interComp_iff.mpr fun _ hP ↦ by
      have hPd := generatesFrom_dual hP
      rw [hinv_gens, complSet_involutive] at hPd
      simpa [unionCount_map_dual] using unionComp_le hPd

/-! ## 5. Folding Unions and Intersections; Proposition 10 (Finiteness Test) -/

/-- Build the union of a non-empty list of available sets using zero intersections. -/
def foldUnionSteps {Γ : Type*} [DecidableEq Γ] :
    (L : List (Finset Γ)) → L ≠ [] → List (GenStep Γ) × Finset Γ
  | [], h => absurd rfl h
  | [X], _ => ([], X)
  | X :: Y :: rest, _ =>
    let (steps, acc) := foldUnionSteps (Y :: rest) (List.cons_ne_nil _ _)
    (steps ++ [⟨.union, X, acc⟩], X ∪ acc)

/-- Specification of `foldUnionSteps`: valid, zero intersections, and exact length bound. -/
theorem foldUnionSteps_spec {Γ : Type*} [DecidableEq Γ]
    (avail : Finset (Finset Γ)) (L : List (Finset Γ)) (hne : L ≠ [])
    (hsub : ∀ X ∈ L, X ∈ avail) :
    let res := foldUnionSteps L hne
    ValidSteps avail res.1 ∧
    res.2 ∈ endPool avail res.1 ∧
    interCount res.1 = 0 ∧
    res.1.length = L.length - 1 ∧
    (∀ x : Γ, x ∈ res.2 ↔ ∃ X ∈ L, x ∈ X) := by
  induction L with
  | nil => exact absurd rfl hne
  | cons X tl ih =>
    cases tl with
    | nil =>
      simp [foldUnionSteps, hsub X (by simp)]
    | cons Y rest =>
      have hne' : Y :: rest ≠ [] := List.cons_ne_nil _ _
      have hsub' : ∀ Z ∈ Y :: rest, Z ∈ avail := fun Z hZ ↦ hsub Z (List.mem_cons_of_mem X hZ)
      obtain ⟨hv, hmem, hcnt, hlen, hex⟩ := ih hne' hsub'
      dsimp only [foldUnionSteps]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [validSteps_append]
        exact ⟨hv, subset_endPool avail _ (hsub X (by simp)), hmem, trivial⟩
      · rw [endPool_append]
        simp
      · rw [interCount_append, hcnt, interCount_cons, interCount_nil]
        rfl
      · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      · intro x
        rw [Finset.mem_union, hex]
        constructor
        · rintro (hxX | ⟨Z, hZ, hxZ⟩)
          · exact ⟨X, List.mem_cons_self, hxX⟩
          · exact ⟨Z, List.mem_cons_of_mem X hZ, hxZ⟩
        · rintro ⟨Z, hZ, hxZ⟩
          rcases List.mem_cons.mp hZ with rfl | hZ'
          · exact Or.inl hxZ
          · exact Or.inr ⟨Z, hZ', hxZ⟩

/-- Any non-empty union `S.biUnion f` of available sets can be constructed with zero intersections
and at most `S.card - 1` union steps. -/
theorem mem_endPool_biUnion_zero_inter {Γ α : Type*} [DecidableEq Γ]
    (avail : Finset (Finset Γ)) (S : Finset α) (f : α → Finset Γ)
    (hS : S.Nonempty) (hf : ∀ a ∈ S, f a ∈ avail) :
    ∃ P : List (GenStep Γ),
      ValidSteps avail P ∧ S.biUnion f ∈ endPool avail P ∧
      interCount P = 0 ∧ P.length = S.card - 1 := by
  classical
  have hLne : (S.toList.map f) ≠ [] := by
    simp [Finset.nonempty_iff_ne_empty.mp hS]
  have hsub : ∀ X ∈ S.toList.map f, X ∈ avail := by
    intro X hX
    rcases List.mem_map.mp hX with ⟨a, ha, rfl⟩
    exact hf a (Finset.mem_toList.mp ha)
  obtain ⟨hv, hmem, hcnt, hlen, hex⟩ := foldUnionSteps_spec avail (S.toList.map f) hLne hsub
  have heq : (foldUnionSteps (S.toList.map f) hLne).2 = S.biUnion f := by
    ext x
    rw [hex, Finset.mem_biUnion]
    simp
  rw [heq] at hmem
  refine ⟨(foldUnionSteps (S.toList.map f) hLne).1, hv, hmem, hcnt, ?_⟩
  simpa [List.length_map, Finset.length_toList] using hlen

/-- If `∅ ∈ avail`, every `S.biUnion f` (even `S = ∅`) can be constructed with zero intersections
and at most `S.card` steps. -/
theorem mem_endPool_biUnion_zero_inter_of_empty {Γ α : Type*} [DecidableEq Γ]
    (avail : Finset (Finset Γ)) (hemp : ∅ ∈ avail) (S : Finset α) (f : α → Finset Γ)
    (hf : ∀ a ∈ S, f a ∈ avail) :
    ∃ P : List (GenStep Γ),
      ValidSteps avail P ∧ S.biUnion f ∈ endPool avail P ∧
      interCount P = 0 ∧ P.length ≤ S.card := by
  by_cases hS : S.Nonempty
  · obtain ⟨P, hv, hmem, hcnt, hlen⟩ := mem_endPool_biUnion_zero_inter avail S f hS hf
    exact ⟨P, hv, hmem, hcnt, by omega⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    exact ⟨[], trivial, by simpa using hemp, rfl, Nat.zero_le _⟩

/-- Build the intersection of a non-empty list of available sets using zero unions. -/
def foldInterSteps {Γ : Type*} [DecidableEq Γ] :
    (L : List (Finset Γ)) → L ≠ [] → List (GenStep Γ) × Finset Γ
  | [], h => absurd rfl h
  | [X], _ => ([], X)
  | X :: Y :: rest, _ =>
    let (steps, acc) := foldInterSteps (Y :: rest) (List.cons_ne_nil _ _)
    (steps ++ [⟨.inter, X, acc⟩], X ∩ acc)

/-- Specification of `foldInterSteps`: valid, zero unions, and exact length bound. -/
theorem foldInterSteps_valid {Γ : Type*} [DecidableEq Γ]
    (avail : Finset (Finset Γ)) (L : List (Finset Γ)) (hne : L ≠ [])
    (hsub : ∀ X ∈ L, X ∈ avail) :
    let res := foldInterSteps L hne
    ValidSteps avail res.1 ∧
    res.2 ∈ endPool avail res.1 ∧
    unionCount res.1 = 0 ∧
    res.1.length = L.length - 1 ∧
    (∀ x : Γ, x ∈ res.2 ↔ ∀ X ∈ L, x ∈ X) := by
  induction L with
  | nil => exact absurd rfl hne
  | cons X tl ih =>
    cases tl with
    | nil =>
      simp [foldInterSteps, hsub X (by simp)]
    | cons Y rest =>
      have hne' : Y :: rest ≠ [] := List.cons_ne_nil _ _
      have hsub' : ∀ Z ∈ Y :: rest, Z ∈ avail := fun Z hZ ↦ hsub Z (List.mem_cons_of_mem X hZ)
      obtain ⟨hv, hmem, hcnt, hlen, hall⟩ := ih hne' hsub'
      dsimp only [foldInterSteps]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [validSteps_append]
        exact ⟨hv, subset_endPool avail _ (hsub X (by simp)), hmem, trivial⟩
      · rw [endPool_append]
        simp
      · rw [unionCount_append, hcnt, unionCount_cons, unionCount_nil]
        rfl
      · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      · intro x
        simp only [Finset.mem_inter, hall, List.mem_cons]
        constructor
        · rintro ⟨hx, hrest⟩ Z (rfl | hZ)
          · exact hx
          · exact hrest Z hZ
        · intro hZ
          exact ⟨hZ X (Or.inl rfl), fun Z hZm ↦ hZ Z (Or.inr hZm)⟩

/-- Every valid step preserves pointwise implication `a ∈ G → b ∈ G`. -/
theorem mem_endPool_mono_imp {Γ : Type*} [DecidableEq Γ]
    {avail : Finset (Finset Γ)} {P : List (GenStep Γ)} (hv : ValidSteps avail P)
    {a b : Γ} (hab : ∀ G ∈ avail, a ∈ G → b ∈ G) :
    ∀ X ∈ endPool avail P, a ∈ X → b ∈ X := by
  induction P generalizing avail with
  | nil => exact hab
  | cons s rest ih =>
    rcases hv with ⟨hl, hr, hrest⟩
    apply ih hrest
    intro G hG ha
    rcases Finset.mem_insert.mp hG with rfl | hmem
    · cases hop : s.op <;>
        simp only [GenStep.eval, hop, Finset.mem_union, Finset.mem_inter] at ha ⊢
      · exact ha.imp (hab s.lhs hl) (hab s.rhs hr)
      · exact ⟨hab s.lhs hl ha.1, hab s.rhs hr ha.2⟩
    · exact hab G hmem ha

/-- Every set in `endPool B P` is contained in the union of `B`. -/
theorem mem_endPool_subset_biUnion {Γ : Type*} [DecidableEq Γ]
    {B : Finset (Finset Γ)} {P : List (GenStep Γ)} (hv : ValidSteps B P) :
    ∀ X ∈ endPool B P, X ⊆ B.biUnion id := by
  induction P generalizing B with
  | nil =>
    intro X hX x hx
    exact Finset.mem_biUnion.mpr ⟨X, hX, hx⟩
  | cons s rest ih =>
    rcases hv with ⟨hl, hr, hrest⟩
    have hsub : (insert s.eval B).biUnion id ⊆ B.biUnion id := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨G, hG, hxG⟩
      rcases Finset.mem_insert.mp hG with rfl | hGB
      · cases hop : s.op <;>
          simp only [GenStep.eval, hop, Finset.mem_union, Finset.mem_inter, id] at hxG
        · rcases hxG with hxl | hxr
          · exact Finset.mem_biUnion.mpr ⟨s.lhs, hl, hxl⟩
          · exact Finset.mem_biUnion.mpr ⟨s.rhs, hr, hxr⟩
        · exact Finset.mem_biUnion.mpr ⟨s.lhs, hl, hxG.1⟩
      · exact Finset.mem_biUnion.mpr ⟨G, hGB, hxG⟩
    intro X hX
    exact Finset.Subset.trans (ih hrest X hX) hsub

/-- Every set in `endPool B P` contains the intersection of all sets in `B`. -/
theorem biInter_subset_mem_endPool {Γ : Type*} [DecidableEq Γ]
    {B : Finset (Finset Γ)} {P : List (GenStep Γ)} (hv : ValidSteps B P)
    {x : Γ} (hx : ∀ G ∈ B, x ∈ G) :
    ∀ X ∈ endPool B P, x ∈ X := by
  induction P generalizing B with
  | nil => exact hx
  | cons s rest ih =>
    rcases hv with ⟨hl, hr, hrest⟩
    apply ih hrest
    intro G hG
    rcases Finset.mem_insert.mp hG with rfl | hGB
    · cases hop : s.op <;> simp only [GenStep.eval, hop, Finset.mem_union, Finset.mem_inter]
      · exact Or.inl (hx s.lhs hl)
      · exact ⟨hx s.lhs hl, hx s.rhs hr⟩
    · exact hx G hGB

/-- Characteristic incidence vector `vec(w) : {G // G ∈ B} → Bool` (`main.tex:550`). -/
def charVec {Γ : Type*} [DecidableEq Γ] (B : Finset (Finset Γ)) (w : Γ) :
    {G : Finset Γ // G ∈ B} → Bool :=
  fun G ↦ decide (w ∈ G.1)

/-- Componentwise inequality `vec(a) ⪯ vec(b)` is equivalent to `∀ G ∈ B, a ∈ G → b ∈ G`. -/
theorem charVec_le_iff {Γ : Type*} [DecidableEq Γ] (B : Finset (Finset Γ)) (a b : Γ) :
    charVec B a ≤ charVec B b ↔ ∀ G ∈ B, a ∈ G → b ∈ G := by
  simp only [Pi.le_def, charVec, Subtype.forall]
  constructor
  · intro h G hGB ha
    have := h G hGB
    simp only [decide_eq_true ha] at this
    exact of_decide_eq_true (Bool.eq_true_of_true_le this)
  · intro h G hGB
    by_cases ha : a ∈ G
    · simp [ha, h G hGB ha]
    · simp [ha]

/-- **Proposition 10 (`prop:finite`, Finiteness test for non-empty `A`)**:
For non-empty `A ⊆ Γ`, `D(A | B) < ∞` iff `A ⊆ ⋃ B` and no `a ∈ A`, `b ∈ Aᶜ` satisfy
`vec(a) ⪯ vec(b)`. -/
theorem reachableFrom_iff_of_nonempty {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} (hA : A.Nonempty) :
    ReachableFrom A B ↔
      (∀ a ∈ A, ∃ G ∈ B, a ∈ G) ∧
      (∀ a ∈ A, ∀ b ∈ Finset.univ \ A, ¬ charVec B a ≤ charVec B b) := by
  constructor
  · rintro ⟨P, hP⟩
    have hv := hP.choose_spec.1
    have hAmem := mem_endPool_of_generatesFrom hP
    refine ⟨?_, ?_⟩
    · intro a ha
      rcases Finset.mem_biUnion.mp (mem_endPool_subset_biUnion hv A hAmem ha) with ⟨G, hGB, haG⟩
      exact ⟨G, hGB, haG⟩
    · intro a ha b hb hle
      have hab : ∀ G ∈ B, a ∈ G → b ∈ G := (charVec_le_iff B a b).mp hle
      exact (Finset.mem_sdiff.mp hb).2 (mem_endPool_mono_imp hv hab A hAmem ha)
  · rintro ⟨hcov, hsep⟩
    rw [reachableFrom_iff_mem_endPool]
    have hsep' : ∀ a ∈ A, ∀ b ∈ Finset.univ \ A, ∃ G ∈ B, a ∈ G ∧ b ∉ G := by
      intro a ha b hb
      by_contra hno
      apply hsep a ha b hb
      rw [charVec_le_iff]
      intro G hG haG
      by_contra hbG
      exact hno ⟨G, hG, haG, hbG⟩
    have build_all : ∀ L : List Γ, (∀ a ∈ L, a ∈ A) →
        ∃ P : List (GenStep Γ), ValidSteps B P ∧
          ∀ a ∈ L, (Finset.univ.filter fun x : Γ ↦ ∀ G ∈ B, a ∈ G → x ∈ G) ∈ endPool B P := by
      intro L hLA
      induction L with
      | nil => exact ⟨[], trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
      | cons a tl ih =>
        obtain ⟨P₁, hv₁, hmem₁⟩ := ih (fun z hz ↦ hLA z (List.mem_cons_of_mem a hz))
        have haA : a ∈ A := hLA a (by simp)
        let Sa := B.filter fun G ↦ a ∈ G
        have hSa : Sa.Nonempty := by
          obtain ⟨G, hGB, haG⟩ := hcov a haA
          exact ⟨G, Finset.mem_filter.mpr ⟨hGB, haG⟩⟩
        have hLne : Sa.toList ≠ [] :=
          Finset.nonempty_iff_ne_empty.mp hSa |> mt Finset.toList_eq_nil.mp
        have hsub : ∀ X ∈ Sa.toList, X ∈ endPool B P₁ := fun X hX ↦
          subset_endPool B P₁ (Finset.mem_filter.mp (Finset.mem_toList.mp hX)).1
        obtain ⟨hv₂, hmem₂, _, _, hall₂⟩ := foldInterSteps_valid (endPool B P₁) Sa.toList hLne hsub
        have heq : (foldInterSteps Sa.toList hLne).2 =
            Finset.univ.filter fun x : Γ ↦ ∀ G ∈ B, a ∈ G → x ∈ G := by
          ext x
          rw [hall₂]
          simp [Sa]
        rw [heq] at hmem₂
        refine ⟨P₁ ++ (foldInterSteps Sa.toList hLne).1,
          (validSteps_append B _ _).mpr ⟨hv₁, hv₂⟩, ?_⟩
        intro z hz
        rw [endPool_append]
        rcases List.mem_cons.mp hz with rfl | hztl
        · exact hmem₂
        · exact subset_endPool (endPool B P₁) _ (hmem₁ z hztl)
    obtain ⟨P₁, hv₁, hmem₁⟩ := build_all A.toList (fun a ha ↦ Finset.mem_toList.mp ha)
    let Ca : Γ → Finset Γ := fun a ↦ Finset.univ.filter fun x : Γ ↦ ∀ G ∈ B, a ∈ G → x ∈ G
    obtain ⟨P₂, hv₂, hmem₂, _, _⟩ := mem_endPool_biUnion_zero_inter (endPool B P₁) A Ca hA
      (fun a ha ↦ hmem₁ a (Finset.mem_toList.mpr ha))
    have hbiEq : A.biUnion Ca = A := by
      ext x
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨a, haA, hxCa⟩
        by_contra hxA
        have hxU : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩
        obtain ⟨G, hGB, haG, hxG⟩ := hsep' a haA x hxU
        exact hxG ((Finset.mem_filter.mp hxCa).2 G hGB haG)
      · intro hxA
        exact ⟨x, hxA, Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun _ _ h ↦ h⟩⟩
    rw [hbiEq] at hmem₂
    exact ⟨P₁ ++ P₂, (validSteps_append B P₁ P₂).mpr ⟨hv₁, hv₂⟩,
      by simpa [endPool_append] using hmem₂⟩

/-- **Proposition 10 (`prop:finite`, finiteness test for non-empty `A` under `Γ = ⋃ B`)**:
`D(A | B) ≠ ⊤` iff no `a ∈ A` and `b ∈ Aᶜ` satisfy `vec(a) ⪯ vec(b)`. -/
theorem discComp_ne_top_iff_of_nonempty {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} {B : Finset (Finset Γ)} (hA : A.Nonempty)
    (hcov : B.biUnion id = Finset.univ) :
    discComp A B ≠ ⊤ ↔ ∀ a ∈ A, ∀ b ∈ Finset.univ \ A, ¬ charVec B a ≤ charVec B b := by
  rw [discComp_ne_top_iff, reachableFrom_iff_of_nonempty hA]
  refine ⟨And.right, fun hsep ↦ ⟨fun a _ ↦ ?_, hsep⟩⟩
  have hmem : a ∈ B.biUnion id := hcov.symm ▸ Finset.mem_univ a
  simpa using Finset.mem_biUnion.mp hmem

/-- **Proposition 10 (`prop:finite`, finiteness test for non-trivial `A`, no `Γ = ⋃ B` needed)**:
`D(A | B) ≠ ⊤` iff no `a ∈ A` and `b ∈ Aᶜ` satisfy `vec(a) ⪯ vec(b)`. -/
theorem discComp_ne_top_iff_of_isNontrivial {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    {A : Finset Γ} (B : Finset (Finset Γ)) (hA : IsNontrivial A) :
    discComp A B ≠ ⊤ ↔ ∀ a ∈ A, ∀ b ∈ Finset.univ \ A, ¬ charVec B a ≤ charVec B b := by
  rw [discComp_ne_top_iff, reachableFrom_iff_of_nonempty hA.1]
  refine ⟨And.right, fun hsep ↦ ⟨fun a ha ↦ ?_, hsep⟩⟩
  obtain ⟨b₀, hb₀⟩ := hA.2
  have hnot := hsep a ha b₀ hb₀
  rw [charVec_le_iff] at hnot
  push Not at hnot
  obtain ⟨G, hGB, haG, _⟩ := hnot
  exact ⟨G, hGB, haG⟩

/-- Exact reachability test for the empty set `A = ∅`: `D(∅ | B) < ∞` iff `B` is non-empty
and `⋂_{G ∈ B} G = ∅`. -/
theorem discComp_empty_ne_top_iff {Γ : Type*} [DecidableEq Γ]
    (B : Finset (Finset Γ)) :
    discComp (∅ : Finset Γ) B ≠ ⊤ ↔ B.Nonempty ∧ ∀ x : Γ, ∃ G ∈ B, x ∉ G := by
  rw [discComp_ne_top_iff, reachableFrom_iff_mem_endPool]
  constructor
  · rintro ⟨P, hv, hmem⟩
    have hBne : B.Nonempty := by
      by_contra hBe
      rw [Finset.not_nonempty_iff_eq_empty] at hBe
      subst hBe
      cases P with
      | nil => simp at hmem
      | cons s _ => exact Finset.notMem_empty _ hv.1
    refine ⟨hBne, fun x ↦ ?_⟩
    by_contra hx
    push Not at hx
    exact Finset.notMem_empty x (biInter_subset_mem_endPool hv hx ∅ hmem)
  · rintro ⟨hBne, hall⟩
    have hLne : B.toList ≠ [] := Finset.nonempty_iff_ne_empty.mp hBne |> mt Finset.toList_eq_nil.mp
    obtain ⟨hv, hmem, _, _, hinter⟩ :=
      foldInterSteps_valid B B.toList hLne (fun X hX ↦ Finset.mem_toList.mp hX)
    have heq : (foldInterSteps B.toList hLne).2 = ∅ := by
      ext x
      rw [hinter]
      simp only [Finset.mem_toList, Finset.notMem_empty, iff_false]
      push Not
      exact hall x
    rw [heq] at hmem
    exact ⟨(foldInterSteps B.toList hLne).1, hv, hmem⟩

/-- Formalization note witness for Proposition 10 (`prop:finite`, `main.tex:561`):
on the non-empty ambient space `Γ = Fin 1` with `B = {Finset.univ}` (satisfying `⋃ B = Γ`),
the empty set `A = ∅` vacuously satisfies the vector-separation test yet has `D(∅ | B) = ⊤`. -/
theorem prop_finite_empty_counterexample :
    let B : Finset (Finset (Fin 1)) := {Finset.univ}
    B.biUnion id = Finset.univ ∧
    (∀ a ∈ (∅ : Finset (Fin 1)), ∀ b ∈ Finset.univ \ (∅ : Finset (Fin 1)),
      ¬ charVec B a ≤ charVec B b) ∧
    discComp (∅ : Finset (Fin 1)) B = ⊤ := by
  refine ⟨by ext x; simp, fun a ha ↦ absurd ha (Finset.notMem_empty a), ?_⟩
  by_contra hne
  have ⟨_, hall⟩ := (discComp_empty_ne_top_iff ({Finset.univ} : Finset (Finset (Fin 1)))).mp hne
  obtain ⟨G, hG, hnot⟩ := hall 0
  rw [Finset.mem_singleton.mp hG] at hnot
  exact hnot (Finset.mem_univ 0)

end Papers.arxiv_2503_14117

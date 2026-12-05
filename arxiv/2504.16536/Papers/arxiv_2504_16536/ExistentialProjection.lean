module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Hozzová, Nikolaj Bjørner, "Synthesiz3
   This: an SMT-Based Approach for Synthesis with Uncomputable Symbols", arXiv:2504.16536,
   https://arxiv.org/abs/2504.16536. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16536.Defs
public import Mathlib.Order.Setoid.Partition

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Existential Model-Based Projection with Realizers for EUF and EUF+LIA (Section 4.1)

This module formalizes Section 4.1 of Hozzová and Bjørner (arXiv:2504.16536):

* **Definition 4** (`def:cpp`, Congruence Preserving Partition): formalized on Mathlib's
  `Setoid.IsPartition` and subterm-closed sets of `FirstOrder.Language.Term`, together with
  model-induced partitions and existence/uniqueness of the minimal congruence closure.
* **Definition 5** (`def:egraph`, E-graph): congruence-preserving partition with `root` map and
  sound equality justifications `J(t, t')`.
* **Definition 6** (`def:reprc`, Representative function `rep_c`): specification, constructive
  least-fixed-point existence theorem (`exists_isComputableRep`), and semantic soundness
  (`isComputableRep_realize`).
* **Algorithm 2** (`alg:embpr-euf`) and **Proposition 2** (`prop:embpr-euf`): soundness and
  completeness of candidate-set search `C` on the minimal congruence closure of `L`'s equalities
  in single-sorted EUF, plus a compiling counterexample showing incompleteness if `P` is taken to
  be the coarse model partition `ker(M)` (`proposition_2_coarse_partition_counterexample`).
* **Remark `remark:embpr-euf`**: witness that a single `∃MBPR` need not be equivalent to
  `∃ y, L[y]` (`remark_embpr_not_equiv_exists`).
* **Example 6** (unrealizable constraints `y ≄ a` and `f(a) ≃ a ∧ y ≄ a`) and **Example 7**
  (`ex:workshop-embpr`).
* **Definition 7** (`∃MBPR` for LIA + EUF): Ackermann closure with respect to `y` and soundness
  of arithmetic projection on Ackermann-closed EUF+LIA literal sets.

## Main definitions

* `Papers.arxiv_2504_16536.SubtermClosed`
* `Papers.arxiv_2504_16536.IsCongruencePreservingPartition`
* `Papers.arxiv_2504_16536.CongClosure` and `Papers.arxiv_2504_16536.congClosureSetoid`
* `Papers.arxiv_2504_16536.EGraph`
* `Papers.arxiv_2504_16536.IsComputableRep`
* `Papers.arxiv_2504_16536.embprCandidates`
* `Papers.arxiv_2504_16536.IsAckermannClosed`

## Main results

* `Papers.arxiv_2504_16536.congClosurePartition_isCongruencePreserving`
* `Papers.arxiv_2504_16536.congClosureSetoid_le` — minimality / uniqueness of congruence closure.
* `Papers.arxiv_2504_16536.exists_isComputableRep` — existence of `rep_c` for every CPP.
* `Papers.arxiv_2504_16536.proposition_2_embpr_euf` — Proposition 2 (soundness & completeness).
* `Papers.arxiv_2504_16536.proposition_2_coarse_partition_counterexample` — counterexample for
  coarse model partitions `ker(M)`.
* `Papers.arxiv_2504_16536.remark_embpr_not_equiv_exists`,
  `Papers.arxiv_2504_16536.example_6_1_no_realizer`,
  `Papers.arxiv_2504_16536.example_6_2_no_realizer`,
  `Papers.arxiv_2504_16536.ackermann_lia_embpr_sound`.

## References

* Petra Hozzová, Nikolaj Bjørner, *Synthesiz3 This: an SMT-Based Approach for Synthesis with
  Uncomputable Symbols*, arXiv:2504.16536 (2025).
-/

public section

namespace Papers.arxiv_2504_16536

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Subterm-Closed Term Sets and Congruence Preserving Partitions (Definition 4) -/

/-- A set `T` of terms over `L_c` (with variable `y : Unit`) is closed under subterms. -/
structure SubtermClosed {L_c : Language.{u, v}} (T : Set (L_c.Term Unit)) : Prop where
  /-- Every immediate argument of a function application in `T` lies in `T`. -/
  mem_arg : ∀ {n : ℕ} {f : L_c.Functions n} {ts : Fin n → L_c.Term Unit},
    Term.func f ts ∈ T → ∀ i : Fin n, ts i ∈ T

/-- Set of all subterms of a term `t : L_c.Term Unit`. -/
def termSubterms {L_c : Language.{u, v}} : L_c.Term Unit → Set (L_c.Term Unit)
  | .var a => {Term.var a}
  | .func f ts => insert (Term.func f ts) (⋃ i, termSubterms (ts i))

theorem mem_termSubterms_self {L_c : Language.{u, v}} (t : L_c.Term Unit) :
    t ∈ termSubterms t := by
  cases t with
  | var _ => exact Set.mem_singleton _
  | func _ _ => exact Set.mem_insert _ _

theorem subtermClosed_termSubterms {L_c : Language.{u, v}} (t : L_c.Term Unit) :
    SubtermClosed (termSubterms t) := by
  refine ⟨?_⟩
  induction t with
  | var _ =>
      intro n f ts hmem
      simp only [termSubterms, Set.mem_singleton_iff] at hmem
      cases hmem
  | func g us ih =>
      intro n f ts hmem i
      simp only [termSubterms, Set.mem_insert_iff, Set.mem_iUnion] at hmem
      rcases hmem with hEq | ⟨j, hj⟩
      · cases hEq
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, mem_termSubterms_self _⟩)
      · exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j, ih j hj i⟩)

/-- Set of all subterms occurring in a literal `ℓ`. -/
def literalSubtermsOne {L_c : Language.{u, v}} : Literal L_c Unit → Set (L_c.Term Unit)
  | .eq t₁ t₂ => termSubterms t₁ ∪ termSubterms t₂
  | .neq t₁ t₂ => termSubterms t₁ ∪ termSubterms t₂
  | .rel _ ts => ⋃ i, termSubterms (ts i)
  | .nrel _ ts => ⋃ i, termSubterms (ts i)

/-- Subterm-closed set of terms associated with a list of literals `ls` (always including `y`). -/
def literalSubterms {L_c : Language.{u, v}} (ls : List (Literal L_c Unit)) : Set (L_c.Term Unit) :=
  insert (Term.var ()) (⋃ ℓ ∈ ls, literalSubtermsOne ℓ)

theorem var_mem_literalSubterms {L_c : Language.{u, v}} (ls : List (Literal L_c Unit)) :
    Term.var () ∈ literalSubterms ls :=
  Set.mem_insert _ _

theorem subtermClosed_literalSubterms {L_c : Language.{u, v}} (ls : List (Literal L_c Unit)) :
    SubtermClosed (literalSubterms ls) := by
  refine ⟨?_⟩
  intro n f ts hmem i
  simp only [literalSubterms, Set.mem_insert_iff, Set.mem_iUnion] at hmem ⊢
  rcases hmem with hEq | ⟨ℓ, hℓ, hsub⟩
  · cases hEq
  · right
    refine ⟨ℓ, hℓ, ?_⟩
    cases ℓ with
    | eq t₁ t₂ | neq t₁ t₂ =>
        rcases hsub with h1 | h2
        · exact Or.inl ((subtermClosed_termSubterms t₁).mem_arg h1 i)
        · exact Or.inr ((subtermClosed_termSubterms t₂).mem_arg h2 i)
    | rel _ us | nrel _ us =>
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hsub
        exact Set.mem_iUnion.mpr ⟨j, (subtermClosed_termSubterms (us j)).mem_arg hj i⟩

/-- **Definition 4 (`def:cpp`, Congruence Preserving Partition)**:
a partition `P` of a subterm-closed set of terms `T` (in the sense of `Setoid.IsPartition`) such
that whenever `f(s), f(t) ∈ T` and each pair `(s i, t i)` lies in a common block of `P`, then
`f(s)` and `f(t)` lie in a common block of `P`. -/
def IsCongruencePreservingPartition {L_c : Language.{u, v}}
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) (P : Set (Set T)) : Prop :=
  Setoid.IsPartition P ∧
    ∀ {n : ℕ} (f : L_c.Functions n) (s t : Fin n → L_c.Term Unit)
      (hs : Term.func f s ∈ T) (ht : Term.func f t ∈ T),
      (∀ i : Fin n, ∃ C ∈ P, (⟨s i, hT.mem_arg hs i⟩ : T) ∈ C ∧
        (⟨t i, hT.mem_arg ht i⟩ : T) ∈ C) →
      ∃ C' ∈ P, (⟨Term.func f s, hs⟩ : T) ∈ C' ∧ (⟨Term.func f t, ht⟩ : T) ∈ C'

/-- Equivalence-relation formulation of a congruence preserving partition on `T`. -/
def IsCongruenceRel {L_c : Language.{u, v}}
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) (r : Setoid T) : Prop :=
  ∀ {n : ℕ} (f : L_c.Functions n) (s t : Fin n → L_c.Term Unit)
    (hs : Term.func f s ∈ T) (ht : Term.func f t ∈ T),
    (∀ i : Fin n, r ⟨s i, hT.mem_arg hs i⟩ ⟨t i, hT.mem_arg ht i⟩) →
    r ⟨Term.func f s, hs⟩ ⟨Term.func f t, ht⟩

theorem isCongruenceRel_ker_id {L_c : Language.{u, v}}
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) :
    IsCongruenceRel T hT (Setoid.ker id) :=
  fun f _ _ _ _ hargs =>
    Subtype.ext (congrArg (Term.func f) (funext fun i => congrArg Subtype.val (hargs i)))

theorem isCongruencePreservingPartition_classes_iff {L_c : Language.{u, v}}
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) (r : Setoid T) :
    IsCongruencePreservingPartition T hT r.classes ↔ IsCongruenceRel T hT r := by
  have hmem : ∀ (x y : T), (∃ C ∈ r.classes, x ∈ C ∧ y ∈ C) ↔ r x y := by
    intro x y
    constructor
    · rintro ⟨C, ⟨z, rfl⟩, hx, hy⟩
      exact r.trans hx (r.symm hy)
    · intro hxy
      exact ⟨{w | r w y}, ⟨y, rfl⟩, hxy, r.refl y⟩
  constructor
  · rintro ⟨_, hcong⟩ n f s t hs ht hargs
    exact (hmem _ _).mp (hcong f s t hs ht (fun i => (hmem _ _).mpr (hargs i)))
  · intro hcong
    refine ⟨Setoid.isPartition_classes r, fun f s t hs ht hargs => ?_⟩
    exact (hmem _ _).mpr (hcong f s t hs ht (fun i => (hmem _ _).mp (hargs i)))

/-- The equivalence relation induced on `T` by a model `M` and assignment `y ↦ a`
(lines 539–540). -/
def modelSetoid {L_c : Language.{u, v}} (M : CompModel.{u, v, w} L_c) (a : M.carrier)
    (T : Set (L_c.Term Unit)) : Setoid T where
  r x y := x.1.realize (fun _ => a) = y.1.realize (fun _ => a)
  iseqv :=
    { refl := fun _ => rfl
      symm := Eq.symm
      trans := Eq.trans }

theorem modelSetoid_isCongruenceRel {L_c : Language.{u, v}}
    (M : CompModel.{u, v, w} L_c) (a : M.carrier)
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) :
    IsCongruenceRel T hT (modelSetoid M a T) := by
  intro n f s t _ _ hargs
  change M.struc.funMap f (fun i => (s i).realize (fun _ => a)) =
    M.struc.funMap f (fun i => (t i).realize (fun _ => a))
  congr 1
  funext i
  exact hargs i

/-- Every interpretation `(M, a)` induces a congruence preserving partition of `T` (line 539). -/
theorem modelPartition_isCongruencePreserving {L_c : Language.{u, v}}
    (M : CompModel.{u, v, w} L_c) (a : M.carrier)
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) :
    IsCongruencePreservingPartition T hT (modelSetoid M a T).classes :=
  (isCongruencePreservingPartition_classes_iff T hT (modelSetoid M a T)).mpr
    (modelSetoid_isCongruenceRel M a T hT)

/-- Inductive congruence closure of a set of base equalities `E` on a subterm-closed set `T`. -/
inductive CongClosure {L_c : Language.{u, v}} (T : Set (L_c.Term Unit)) (hT : SubtermClosed T)
    (E : Set (T × T)) : T → T → Prop
  | of_mem {x y : T} (h : (x, y) ∈ E) : CongClosure T hT E x y
  | refl (x : T) : CongClosure T hT E x x
  | symm {x y : T} (h : CongClosure T hT E x y) : CongClosure T hT E y x
  | trans {x y z : T} (h₁ : CongClosure T hT E x y) (h₂ : CongClosure T hT E y z) :
      CongClosure T hT E x z
  | cong {n : ℕ} (f : L_c.Functions n) (s t : Fin n → L_c.Term Unit)
      (hs : Term.func f s ∈ T) (ht : Term.func f t ∈ T)
      (hargs : ∀ i : Fin n,
        CongClosure T hT E ⟨s i, hT.mem_arg hs i⟩ ⟨t i, hT.mem_arg ht i⟩) :
      CongClosure T hT E ⟨Term.func f s, hs⟩ ⟨Term.func f t, ht⟩

/-- Congruence closure setoid on `T`. -/
def congClosureSetoid {L_c : Language.{u, v}} (T : Set (L_c.Term Unit)) (hT : SubtermClosed T)
    (E : Set (T × T)) : Setoid T where
  r := CongClosure T hT E
  iseqv :=
    { refl := CongClosure.refl
      symm := CongClosure.symm
      trans := CongClosure.trans }

theorem congClosureSetoid_isCongruenceRel {L_c : Language.{u, v}}
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) (E : Set (T × T)) :
    IsCongruenceRel T hT (congClosureSetoid T hT E) :=
  fun f s t hs ht hargs => CongClosure.cong f s t hs ht hargs

/-- **Minimal Congruence Preserving Partition (lines 540–544)**:
`congClosureSetoid` yields a congruence preserving partition equating all pairs in `E`. -/
theorem congClosurePartition_isCongruencePreserving {L_c : Language.{u, v}}
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) (E : Set (T × T)) :
    IsCongruencePreservingPartition T hT (congClosureSetoid T hT E).classes :=
  (isCongruencePreservingPartition_classes_iff T hT (congClosureSetoid T hT E)).mpr
    (congClosureSetoid_isCongruenceRel T hT E)

/-- **Uniqueness / Fineness of Congruence Closure (lines 540–544)**:
every congruence preserving equivalence relation `r` equating all pairs in `E` refines
`congClosureSetoid` (so every block of `r.classes` is a union of blocks of
`(congClosureSetoid T hT E).classes`). -/
theorem congClosureSetoid_le {L_c : Language.{u, v}}
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) (E : Set (T × T))
    (r : Setoid T) (hr : IsCongruenceRel T hT r) (hE : ∀ p ∈ E, r p.1 p.2) :
    ∀ x y : T, congClosureSetoid T hT E x y → r x y := by
  intro x y hxy
  induction hxy with
  | of_mem h => exact hE _ h
  | refl z => exact r.refl z
  | symm _ ih => exact r.symm ih
  | trans _ _ ih₁ ih₂ => exact r.trans ih₁ ih₂
  | cong f s t hs ht _ ih => exact hr f s t hs ht ih

theorem congClosure_sound_model {L_c : Language.{u, v}}
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) (E : Set (T × T))
    (M : CompModel.{u, v, w} L_c) (a : M.carrier)
    (hE : ∀ p ∈ E, p.1.1.realize (fun _ => a) = p.2.1.realize (fun _ => a))
    {x y : T} (hxy : CongClosure T hT E x y) :
    x.1.realize (fun _ => a) = y.1.realize (fun _ => a) :=
  congClosureSetoid_le T hT E (modelSetoid M a T) (modelSetoid_isCongruenceRel M a T hT) hE x y hxy

/-! ### Definition 5 (`def:egraph`): E-graphs and Justifications -/

/-- **Definition 5 (`def:egraph`, E-graph `E`, lines 532–550)**:
a congruence-preserving partition over a subterm-closed term set `T`, exposing `root(t)`
(the partition class of `t`) and sound equality justifications `J(t, t')` drawn from a list of
asserted literals. -/
structure EGraph {L_c : Language.{u, v}} (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) where
  /-- Asserted literals justifying equalities in the E-graph. -/
  asserted : List (Literal L_c Unit)
  /-- Underlying congruence equivalence relation. -/
  rel : Setoid T
  /-- Congruence preservation of `rel`. -/
  cong : IsCongruenceRel T hT rel
  /-- Justification function `J(t₁, t₂)` returning a subset of asserted equality literals
  that semantically entails `t₁ ≃ t₂` in every model. -/
  justify : ∀ (t₁ t₂ : T), rel t₁ t₂ → List (Literal L_c Unit)
  /-- Every literal returned by `justify` comes from `asserted`. -/
  justify_subset : ∀ (t₁ t₂ : T) (h : rel t₁ t₂), ∀ ℓ ∈ justify t₁ t₂ h, ℓ ∈ asserted
  /-- Semantic soundness of `justify`: every model satisfying `J(t₁, t₂)` satisfies `t₁ ≃ t₂`. -/
  justify_sound : ∀ (t₁ t₂ : T) (h : rel t₁ t₂) (M : CompModel.{u, v, u} L_c) (a : M.carrier),
    M.ModelsAt (conjLiterals (justify t₁ t₂ h)) a →
      t₁.1.realize (fun _ => a) = t₂.1.realize (fun _ => a)

/-- The `root(t)` map sending each term `t ∈ T` to its equivalence class in `E` (line 535). -/
def EGraph.root {L_c : Language.{u, v}} {T : Set (L_c.Term Unit)} {hT : SubtermClosed T}
    (E : EGraph T hT) (t : T) : Set T :=
  {s : T | E.rel s t}

theorem EGraph.root_eq_iff {L_c : Language.{u, v}} {T : Set (L_c.Term Unit)} {hT : SubtermClosed T}
    (E : EGraph T hT) (t₁ t₂ : T) :
    E.root t₁ = E.root t₂ ↔ E.rel t₁ t₂ := by
  constructor
  · intro h
    have hmem : t₁ ∈ E.root t₁ := E.rel.refl t₁
    rw [h] at hmem
    exact hmem
  · intro h
    ext s
    exact ⟨fun hs => E.rel.trans hs h, fun hs => E.rel.trans hs (E.rel.symm h)⟩

/-- Equality pairs induced by the positive equality literals in `ls`. -/
def literalEqPairs {L_c : Language.{u, v}} (ls : List (Literal L_c Unit)) :
    Set (literalSubterms ls × literalSubterms ls) :=
  {p | Literal.eq p.1.1 p.2.1 ∈ ls}

theorem mem_literalEqPairs_iff {L_c : Language.{u, v}} (ls : List (Literal L_c Unit))
    (p : literalSubterms ls × literalSubterms ls) :
    p ∈ literalEqPairs ls ↔ Literal.eq p.1.1 p.2.1 ∈ ls := Iff.rfl

/-- Proof-tree justification extraction for `CongClosure` (lines 545–549). -/
private theorem congClosure_exists_justify {L_c : Language.{u, v}}
    (ls : List (Literal L_c Unit))
    {x y : literalSubterms ls}
    (h : CongClosure (literalSubterms ls) (subtermClosed_literalSubterms ls) (literalEqPairs ls)
      x y) :
    ∃ J : List (Literal L_c Unit), (∀ ℓ ∈ J, ℓ ∈ ls) ∧
      ∀ (M : CompModel.{u, v, u} L_c) (a : M.carrier),
        M.ModelsAt (conjLiterals J) a → x.1.realize (fun _ => a) = y.1.realize (fun _ => a) := by
  induction h with
  | @of_mem x y hmem =>
      refine ⟨[Literal.eq x.1 y.1], fun ℓ hℓ => ?_, fun M a hM => ?_⟩
      · rw [List.mem_singleton] at hℓ
        rw [hℓ]
        exact hmem
      · rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hM
        have heq := hM (Literal.eq x.1 y.1) (List.mem_singleton_self _)
        exact (Literal.realize_eq_iff x.1 y.1 (fun _ => a)).mp heq
  | refl _ =>
      refine ⟨[], fun _ h => ?_, fun _ _ _ => rfl⟩
      cases h
  | symm _ ih =>
      obtain ⟨J, hsub, hsound⟩ := ih
      exact ⟨J, hsub, fun M a hM => (hsound M a hM).symm⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨J₁, hsub₁, hsound₁⟩ := ih₁
      obtain ⟨J₂, hsub₂, hsound₂⟩ := ih₂
      refine ⟨J₁ ++ J₂, fun ℓ hℓ => ?_, fun M a hM => ?_⟩
      · rcases List.mem_append.mp hℓ with h1 | h2
        · exact hsub₁ ℓ h1
        · exact hsub₂ ℓ h2
      · rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hM
        have hM₁ : M.ModelsAt (conjLiterals J₁) a := by
          rw [CompModel.modelsAt_iff, realize_conjLiterals_iff]
          exact fun ℓ hℓ => hM ℓ (List.mem_append_left _ hℓ)
        have hM₂ : M.ModelsAt (conjLiterals J₂) a := by
          rw [CompModel.modelsAt_iff, realize_conjLiterals_iff]
          exact fun ℓ hℓ => hM ℓ (List.mem_append_right _ hℓ)
        exact (hsound₁ M a hM₁).trans (hsound₂ M a hM₂)
  | cong f s t hs ht _ ih =>
      choose J hsub hsound using ih
      let Jall : List (Literal L_c Unit) := (List.finRange _).flatMap J
      refine ⟨Jall, fun ℓ hℓ => ?_, fun M a hM => ?_⟩
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hℓ
        exact hsub i ℓ hi
      · rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hM
        change M.struc.funMap f (fun i => (s i).realize (fun _ => a)) =
          M.struc.funMap f (fun i => (t i).realize (fun _ => a))
        congr 1
        funext i
        apply hsound i M a
        rw [CompModel.modelsAt_iff, realize_conjLiterals_iff]
        intro ℓ hℓ
        exact hM ℓ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hℓ⟩)

/-- Canonical E-graph constructed from a list of literals `ls` via congruence closure. -/
noncomputable def egraphOfLiterals {L_c : Language.{u, v}} (ls : List (Literal L_c Unit)) :
    EGraph (literalSubterms ls) (subtermClosed_literalSubterms ls) where
  asserted := ls
  rel := congClosureSetoid (literalSubterms ls) (subtermClosed_literalSubterms ls)
    (literalEqPairs ls)
  cong := congClosureSetoid_isCongruenceRel (literalSubterms ls)
    (subtermClosed_literalSubterms ls) (literalEqPairs ls)
  justify _ _ h := (congClosure_exists_justify ls h).choose
  justify_subset _ _ h := (congClosure_exists_justify ls h).choose_spec.1
  justify_sound _ _ h := (congClosure_exists_justify ls h).choose_spec.2

/-! ### Definition 6 (`def:reprc`): Computable Representative Function `rep_c` -/

/-- **Definition 6 (`def:reprc`, lines 554–569)**:
given a congruence-preserving equivalence relation `r` on a subterm-closed set `T`, a
representative function `rep : T → Option (L_c.Term Empty)` satisfies:
1. Class invariance: `r t₁ t₂ → rep t₁ = rep t₂`.
2. Structural witness: if `rep t = some c`, then `c = f(rep(t₁), …, rep(tₙ))` for some
   `f(t₁, …, tₙ) ∈ T` in the same class as `t` whose arguments all have representatives.
3. Maximality: if `rep t = none`, then every `f(t₁, …, tₙ) ∈ T` in the same class as `t` has
   some argument `tᵢ` with `rep(tᵢ) = none`. -/
structure IsComputableRep {L_c : Language.{u, v}}
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) (r : Setoid T)
    (rep : T → Option (L_c.Term Empty)) : Prop where
  /-- Condition 1: constant on equivalence classes of `r`. -/
  class_invariant : ∀ t₁ t₂ : T, r t₁ t₂ → rep t₁ = rep t₂
  /-- Condition 2: every non-`⊥` representative has the form `f(rep(ts))` for `f(ts) ∼ t`. -/
  witness : ∀ (t : T) (c : L_c.Term Empty), rep t = some c →
    ∃ (n : ℕ) (f : L_c.Functions n) (ts : Fin n → L_c.Term Unit) (hts : Term.func f ts ∈ T)
      (cs : Fin n → L_c.Term Empty),
      r t ⟨Term.func f ts, hts⟩ ∧
      (∀ i : Fin n, rep ⟨ts i, hT.mem_arg hts i⟩ = some (cs i)) ∧
      c = Term.func f cs
  /-- Condition 3 (Maximality): if `rep t = none`, no `f(ts) ∼ t` has all arguments represented. -/
  maximal : ∀ (t : T), rep t = none →
    ∀ {n : ℕ} (f : L_c.Functions n) (ts : Fin n → L_c.Term Unit) (hts : Term.func f ts ∈ T),
      r t ⟨Term.func f ts, hts⟩ → ∃ i : Fin n, rep ⟨ts i, hT.mem_arg hts i⟩ = none

/-- Semantic soundness of `rep_c`: in every model `(M, a)` respecting `r`, every represented
term `t ∈ T` evaluates to the same value as `rep(t)`. -/
theorem isComputableRep_realize {L_c : Language.{u, v}}
    {T : Set (L_c.Term Unit)} {hT : SubtermClosed T} {r : Setoid T}
    {rep : T → Option (L_c.Term Empty)} (hrep : IsComputableRep T hT r rep)
    (M : CompModel.{u, v, w} L_c) (a : M.carrier)
    (hrespect : ∀ x y : T, r x y → x.1.realize (fun _ => a) = y.1.realize (fun _ => a))
    {t : T} {c : L_c.Term Empty} (ht : rep t = some c) :
    M.evalTerm c = t.1.realize (fun _ => a) := by
  induction c generalizing t with
  | var e => exact Empty.elim e
  | func g cs ih =>
      obtain ⟨n, f, ts, hts, cs', hrt, hargs, hEq⟩ := hrep.witness t (Term.func g cs) ht
      cases hEq
      rw [hrespect t ⟨Term.func g ts, hts⟩ hrt, CompModel.evalTerm_eq]
      change M.struc.funMap g (fun i => (cs i).realize Empty.elim) =
        M.struc.funMap g (fun i => (ts i).realize (fun _ => a))
      congr 1
      funext i
      simpa [CompModel.evalTerm_eq] using ih i (hargs i)

/-- Bottom-up staged construction proving existence of `rep_c` for ANY congruence preserving
partition on ANY subterm-closed set `T`. -/
private noncomputable def repStage {L_c : Language.{u, v}}
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) (r : Setoid T) :
    ℕ → Quotient r → Option (L_c.Term Empty)
  | 0, _ => none
  | k + 1, q =>
      match repStage T hT r k q with
      | some c => some c
      | none =>
          have _ := Classical.dec
          if h : ∃ (n : ℕ) (f : L_c.Functions n) (ts : Fin n → L_c.Term Unit)
              (hts : Term.func f ts ∈ T),
              Quotient.mk r ⟨Term.func f ts, hts⟩ = q ∧
              ∀ i : Fin n, (repStage T hT r k (Quotient.mk r ⟨ts i, hT.mem_arg hts i⟩)).isSome then
            let f := h.choose_spec.choose
            let ts := h.choose_spec.choose_spec.choose
            let hts := h.choose_spec.choose_spec.choose_spec.choose
            let hspec := h.choose_spec.choose_spec.choose_spec.choose_spec
            some (Term.func f fun i =>
              (repStage T hT r k (Quotient.mk r ⟨ts i, hT.mem_arg hts i⟩)).get (hspec.2 i))
          else none

private theorem repStage_mono {L_c : Language.{u, v}}
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) (r : Setoid T)
    {k : ℕ} {q : Quotient r} {c : L_c.Term Empty}
    (h : repStage T hT r k q = some c) :
    ∀ m ≥ k, repStage T hT r m q = some c := by
  intro m hm
  induction hm with
  | refl => exact h
  | @step m _ ih =>
      simp only [repStage, ih]

/-- **Existence of `rep_c` (Definition 6, `def:reprc`)**:
every congruence-preserving equivalence relation `r` on a subterm-closed term set `T` admits a
computable representative function `rep_c` satisfying all three axioms of Definition 6. -/
theorem exists_isComputableRep {L_c : Language.{u, v}}
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) (r : Setoid T) :
    ∃ rep : T → Option (L_c.Term Empty), IsComputableRep T hT r rep := by
  classical
  let repQ (q : Quotient r) : Option (L_c.Term Empty) :=
    if h : ∃ k, (repStage T hT r k q).isSome then
      repStage T hT r (Nat.find h) q
    else none
  let rep (t : T) : Option (L_c.Term Empty) := repQ (Quotient.mk r t)
  have hrepQ_eq : ∀ {k q c}, repStage T hT r k q = some c → repQ q = some c := by
    intro k q c hk
    have hex : ∃ m, (repStage T hT r m q).isSome := ⟨k, by simp [hk]⟩
    simp only [repQ, dite_eq_left hex]
    have hle : Nat.find hex ≤ k := Nat.find_min' hex (by simp [hk])
    have hsome : (repStage T hT r (Nat.find hex) q).isSome := Nat.find_spec hex
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hsome
    have hEq := (repStage_mono T hT r hc' k hle).symm.trans hk
    cases hEq
    exact hc'
  refine ⟨rep, ?_, ?_, ?_⟩
  · intro t₁ t₂ h12
    simp only [rep, Quotient.sound h12]
  · intro t c htc
    have hex : ∃ k, (repStage T hT r k (Quotient.mk r t)).isSome := by
      by_contra hno
      simp only [rep, repQ, dite_eq_right hno] at htc
      cases htc
    have hfind : repStage T hT r (Nat.find hex) (Quotient.mk r t) = some c := by
      simpa only [rep, repQ, dite_eq_left hex] using htc
    cases hk : Nat.find hex with
    | zero =>
        rw [hk] at hfind
        simp [repStage] at hfind
    | succ k =>
        have hprev : repStage T hT r k (Quotient.mk r t) = none := by
          have hlt : k < Nat.find hex := by omega
          have hnot := Nat.find_min hex hlt
          simpa [Option.not_isSome_iff_eq_none] using hnot
        rw [hk] at hfind
        simp only [repStage, hprev] at hfind
        split_ifs at hfind with hwit
        · refine ⟨hwit.choose, hwit.choose_spec.choose, hwit.choose_spec.choose_spec.choose,
            hwit.choose_spec.choose_spec.choose_spec.choose,
            fun i => (repStage T hT r k
              (Quotient.mk r ⟨hwit.choose_spec.choose_spec.choose i,
                hT.mem_arg hwit.choose_spec.choose_spec.choose_spec.choose i⟩)).get
              (hwit.choose_spec.choose_spec.choose_spec.choose_spec.2 i),
            ?_, ?_, ?_⟩
          · exact Quotient.exact hwit.choose_spec.choose_spec.choose_spec.choose_spec.1.symm
          · intro i
            apply hrepQ_eq (k := k)
            exact (Option.some_get _).symm
          · exact (Option.some.inj hfind).symm
  · intro t hnone n f ts hts hrt
    by_contra hall
    push Not at hall
    have hsome :
        ∀ i : Fin n, ∃ k,
          (repStage T hT r k (Quotient.mk r ⟨ts i, hT.mem_arg hts i⟩)).isSome := by
      intro i
      have hne : rep ⟨ts i, hT.mem_arg hts i⟩ ≠ none := hall i
      by_contra hno
      simp only [rep, repQ, dite_eq_right hno] at hne
      exact hne rfl
    choose k hk using hsome
    let K : ℕ := Finset.univ.sup k
    have hallK : ∀ i : Fin n,
        (repStage T hT r K (Quotient.mk r ⟨ts i, hT.mem_arg hts i⟩)).isSome := by
      intro i
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hk i)
      have hle : k i ≤ K := Finset.le_sup (Finset.mem_univ i)
      rw [repStage_mono T hT r hc K hle]
      rfl
    have hK1 : (repStage T hT r (K + 1) (Quotient.mk r t)).isSome := by
      simp only [repStage]
      cases hprev : repStage T hT r K (Quotient.mk r t) with
      | some c => rfl
      | none =>
          have hwit : ∃ (m : ℕ) (g : L_c.Functions m) (us : Fin m → L_c.Term Unit)
              (hus : Term.func g us ∈ T),
              Quotient.mk r ⟨Term.func g us, hus⟩ = Quotient.mk r t ∧
              ∀ i : Fin m,
                (repStage T hT r K (Quotient.mk r ⟨us i, hT.mem_arg hus i⟩)).isSome :=
            ⟨n, f, ts, hts, Quotient.sound (r.symm hrt), hallK⟩
          rw [dite_eq_left hwit]
          rfl
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hK1
    have hrep_some := hrepQ_eq hc
    simp only [rep] at hnone
    rw [hrep_some] at hnone
    cases hnone

/-! ### Algorithm 2 (`alg:embpr-euf`) and Proposition 2 (`prop:embpr-euf`) -/

/-- Step 2 of Algorithm 2 (`alg:embpr-euf`): the candidate realizer set
`C := { rep_c(P) | P ∈ P, rep_c(P) ≠ ⊥ } ∪ { f(t₁, …, tₙ) | f ∈ c, tᵢ = rep_c(Pᵢ) ≠ ⊥ }`. -/
def embprCandidates {L_c : Language.{u, v}}
    (T : Set (L_c.Term Unit)) (_hT : SubtermClosed T) (_r : Setoid T)
    (rep : T → Option (L_c.Term Empty)) : Set (L_c.Term Empty) :=
  {c | ∃ t : T, rep t = some c} ∪
  {c | ∃ (n : ℕ) (f : L_c.Functions n) (ts : Fin n → T) (cs : Fin n → L_c.Term Empty),
    (∀ i, rep (ts i) = some (cs i)) ∧ c = Term.func f cs}

/-- Inductive relation capturing when a closed computable term `s : L_c.Term Empty` is already
represented inside `(T, r)` (i.e., `s` evaluates to a class of `T` modulo `r`). -/
private inductive TermInPartition (L_c : Language.{u, v})
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) (r : Setoid T) :
    L_c.Term Empty → T → Prop
  | func {n : ℕ} (f : L_c.Functions n) (ss : Fin n → L_c.Term Empty)
      (us : Fin n → L_c.Term Unit) (hus : Term.func f us ∈ T)
      (hargs : ∀ i : Fin n, TermInPartition L_c T hT r (ss i) ⟨us i, hT.mem_arg hus i⟩)
      (t : T) (hrt : r t ⟨Term.func f us, hus⟩) :
      TermInPartition L_c T hT r (Term.func f ss) t

private theorem termInPartition_rep_isSome {L_c : Language.{u, v}}
    {T : Set (L_c.Term Unit)} {hT : SubtermClosed T} {r : Setoid T}
    {rep : T → Option (L_c.Term Empty)} (hrep : IsComputableRep T hT r rep)
    {s : L_c.Term Empty} {t : T} (hs : TermInPartition L_c T hT r s t) :
    ∃ c : L_c.Term Empty, rep t = some c := by
  induction hs with
  | func f ss us hus _ t hrt ih =>
      by_cases hnone : rep t = none
      · obtain ⟨i, hi⟩ := hrep.maximal t hnone f us hus hrt
        obtain ⟨ci, hci⟩ := ih i
        rw [hci] at hi
        cases hi
      · exact Option.ne_none_iff_exists'.mp hnone

private theorem termInPartition_realize {L_c : Language.{u, v}}
    {T : Set (L_c.Term Unit)} {hT : SubtermClosed T} {r : Setoid T}
    (M : CompModel.{u, v, w} L_c) (a : M.carrier)
    (hrespect : ∀ x y : T, r x y → x.1.realize (fun _ => a) = y.1.realize (fun _ => a))
    {s : L_c.Term Empty} {t : T} (hs : TermInPartition L_c T hT r s t) :
    M.evalTerm s = t.1.realize (fun _ => a) := by
  induction hs with
  | func f ss us hus _ t hrt ih =>
      rw [hrespect t ⟨Term.func f us, hus⟩ hrt, CompModel.evalTerm_eq]
      change M.struc.funMap f (fun i => (ss i).realize Empty.elim) =
        M.struc.funMap f (fun i => (us i).realize (fun _ => a))
      congr 1
      funext i
      simpa [CompModel.evalTerm_eq] using ih i

private theorem termInPartition_of_rel {L_c : Language.{u, v}}
    {T : Set (L_c.Term Unit)} {hT : SubtermClosed T} {r : Setoid T}
    {s : L_c.Term Empty} {t₁ t₂ : T}
    (hs : TermInPartition L_c T hT r s t₁) (hr : r t₂ t₁) :
    TermInPartition L_c T hT r s t₂ := by
  cases hs with
  | func g ss' us' hus' hargs' _ hrt' =>
      exact TermInPartition.func g ss' us' hus' hargs' t₂ (r.trans hr hrt')

/-- Either a closed term `s` is represented in `(T, r)`, or it contains a minimal unrepresented
subterm `f(ss)` whose immediate children `ss i` are all represented by classes `ts i ∈ T` and no
`f(us) ∈ T` has arguments equivalent to `ts`. -/
private theorem termInPartition_or_minimal_frontier {L_c : Language.{u, v}}
    (T : Set (L_c.Term Unit)) (hT : SubtermClosed T) (r : Setoid T) (s : L_c.Term Empty) :
    (∃ t : T, TermInPartition L_c T hT r s t) ∨
      ∃ (n : ℕ) (f : L_c.Functions n) (ts : Fin n → T),
        (∀ i : Fin n, ∃ si : L_c.Term Empty, TermInPartition L_c T hT r si (ts i)) ∧
        ∀ (us : Fin n → L_c.Term Unit) (hus : Term.func f us ∈ T),
          ¬ (∀ i : Fin n, r ⟨us i, hT.mem_arg hus i⟩ (ts i)) := by
  induction s with
  | var e => exact Empty.elim e
  | func f ss ih =>
      by_cases hall : ∀ i, ∃ t : T, TermInPartition L_c T hT r (ss i) t
      · choose ts hts using hall
        by_cases hmatch : ∃ (us : Fin _ → L_c.Term Unit) (hus : Term.func f us ∈ T),
            ∀ i, r ⟨us i, hT.mem_arg hus i⟩ (ts i)
        · obtain ⟨us, hus, hru⟩ := hmatch
          left
          refine ⟨⟨Term.func f us, hus⟩, TermInPartition.func f ss us hus ?_ _ (r.refl _)⟩
          intro i
          exact termInPartition_of_rel (hts i) (hru i)
        · right
          exact ⟨_, f, ts, fun i => ⟨ss i, hts i⟩, fun us hus h => hmatch ⟨us, hus, h⟩⟩
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        rcases ih i with ⟨t, ht⟩ | hfront
        · exact absurd ht (hi t)
        · exact Or.inr hfront

/-- Quotient-model construction for Case 2 of Proposition 2: given a satisfiable literal list `ls`,
its minimal congruence closure `r`, and a frontier symbol `f` with argument classes `ts` not
matching any `f(us) ∈ T`, build a model `M*` on `ULift (Quotient r)` satisfying `ls` and
`y ≃ f(rep(ts))`. -/
private theorem quotient_model_frontier_sat {L_c : Language.{u, v}}
    (ls : List (Literal L_c Unit))
    (M : CompModel.{u, v, w} L_c) (a : M.carrier) (hMa : M.ModelsAt (conjLiterals ls) a)
    {rep : literalSubterms ls → Option (L_c.Term Empty)}
    (hrep : IsComputableRep (literalSubterms ls) (subtermClosed_literalSubterms ls)
      (congClosureSetoid (literalSubterms ls) (subtermClosed_literalSubterms ls)
        (literalEqPairs ls)) rep)
    {n : ℕ} (f : L_c.Functions n) (ts : Fin n → literalSubterms ls)
    (cs : Fin n → L_c.Term Empty) (hcs : ∀ i, rep (ts i) = some (cs i))
    (hfresh : ∀ (us : Fin n → L_c.Term Unit) (hus : Term.func f us ∈ literalSubterms ls),
      ¬ (∀ i : Fin n, congClosureSetoid (literalSubterms ls) (subtermClosed_literalSubterms ls)
          (literalEqPairs ls)
          ⟨us i, (subtermClosed_literalSubterms ls).mem_arg hus i⟩ (ts i))) :
    IsSatSentence (allModels.{u, v, max u w} L_c)
      (substYComp (conjLiterals ls) (Term.func f cs)) := by
  classical
  let T := literalSubterms ls
  let hT := subtermClosed_literalSubterms ls
  let r := congClosureSetoid T hT (literalEqPairs ls)
  let Q := ULift.{w} (Quotient r)
  let yElem : T := ⟨Term.var (), var_mem_literalSubterms ls⟩
  let qY : Q := ULift.up (Quotient.mk r yElem)
  -- Respect of `(M, a)` for `r`.
  have hM_respect : ∀ x y : T, r x y → x.1.realize (fun _ => a) = y.1.realize (fun _ => a) := by
    intro x y hxy
    apply congClosure_sound_model T hT (literalEqPairs ls) M a _ hxy
    intro p hp
    rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hMa
    exact (Literal.realize_eq_iff p.1.1 p.2.1 (fun _ => a)).mp (hMa (Literal.eq p.1.1 p.2.1) hp)
  -- Define `L_c.Structure Q`.
  let strucQ : L_c.Structure Q :=
    { funMap := fun {k} g qs =>
        if h : ∃ (us : Fin k → L_c.Term Unit) (hus : Term.func g us ∈ T),
            ∀ i, ULift.up (Quotient.mk r ⟨us i, hT.mem_arg hus i⟩) = qs i then
          ULift.up (Quotient.mk r ⟨Term.func g h.choose, h.choose_spec.choose⟩)
        else qY
      RelMap := fun {k} R qs =>
        ∃ (us : Fin k → L_c.Term Unit), Literal.rel R us ∈ ls ∧
          ∀ i, ∃ husi : us i ∈ T, ULift.up (Quotient.mk r ⟨us i, husi⟩) = qs i }
  let MQ : CompModel.{u, v, max u w} L_c :=
    { carrier := Q, nonempty := ⟨qY⟩, struc := strucQ }
  -- Every `t ∈ T` evaluates to `ULift.up (Quotient.mk r t)` in `(MQ, qY)`.
  have hevalT : ∀ (t : L_c.Term Unit) (ht : t ∈ T),
      @Term.realize L_c Q strucQ Unit (fun _ => qY) t = ULift.up (Quotient.mk r ⟨t, ht⟩) := by
    intro t
    induction t with
    | var u =>
        cases u
        intro ht
        rfl
    | func g us ih =>
        intro ht
        change strucQ.funMap g (fun i => @Term.realize L_c Q strucQ Unit (fun _ => qY) (us i)) = _
        have hargs : (fun i => @Term.realize L_c Q strucQ Unit (fun _ => qY) (us i)) =
            fun i => ULift.up (Quotient.mk r ⟨us i, hT.mem_arg ht i⟩) := by
          funext i
          exact ih i (hT.mem_arg ht i)
        rw [hargs]
        have hwit : ∃ (ws : Fin _ → L_c.Term Unit) (hws : Term.func g ws ∈ T),
            ∀ i, ULift.up (Quotient.mk r ⟨ws i, hT.mem_arg hws i⟩) =
              ULift.up (Quotient.mk r ⟨us i, hT.mem_arg ht i⟩) :=
          ⟨us, ht, fun _ => rfl⟩
        change (if h : ∃ (ws : Fin _ → L_c.Term Unit) (hws : Term.func g ws ∈ T),
            ∀ i, ULift.up (Quotient.mk r ⟨ws i, hT.mem_arg hws i⟩) =
              ULift.up (Quotient.mk r ⟨us i, hT.mem_arg ht i⟩) then
          ULift.up (Quotient.mk r ⟨Term.func g h.choose, h.choose_spec.choose⟩)
        else qY) = _
        rw [dite_eq_left hwit]
        congr 1
        apply Quotient.sound
        apply CongClosure.cong g hwit.choose us hwit.choose_spec.choose ht
        intro i
        exact Quotient.exact (ULift.up.inj (hwit.choose_spec.choose_spec i))
  -- Every `(MQ, qY)` respects `r` on `T`.
  have hMQ_respect : ∀ x y : T, r x y →
      @Term.realize L_c Q strucQ Unit (fun _ => qY) x.1 =
        @Term.realize L_c Q strucQ Unit (fun _ => qY) y.1 := by
    intro x y hxy
    rw [hevalT x.1 x.2, hevalT y.1 y.2, Quotient.sound hxy]
  -- Evaluate `Term.func f cs` in `MQ`: hits the `else qY` branch by `hfresh`!
  have heval_cand : MQ.evalTerm (Term.func f cs) = qY := by
    rw [CompModel.evalTerm_eq]
    change strucQ.funMap f (fun i => (cs i).realize Empty.elim) = qY
    have hci : (fun i => @Term.realize L_c Q strucQ Empty Empty.elim (cs i)) =
        fun i => ULift.up (Quotient.mk r (ts i)) := by
      funext i
      have h1 := isComputableRep_realize hrep MQ qY hMQ_respect (hcs i)
      rw [CompModel.evalTerm_eq] at h1
      rw [h1, hevalT (ts i).1 (ts i).2]
    rw [hci]
    have hnot : ¬ ∃ (us : Fin n → L_c.Term Unit) (hus : Term.func f us ∈ T),
        ∀ i, ULift.up (Quotient.mk r ⟨us i, hT.mem_arg hus i⟩) =
          ULift.up (Quotient.mk r (ts i)) := by
      rintro ⟨us, hus, hmatch⟩
      exact hfresh us hus (fun i => Quotient.exact (ULift.up.inj (hmatch i)))
    change (if h : ∃ (us : Fin n → L_c.Term Unit) (hus : Term.func f us ∈ T),
        ∀ i, ULift.up (Quotient.mk r ⟨us i, hT.mem_arg hus i⟩) =
          ULift.up (Quotient.mk r (ts i)) then
      ULift.up (Quotient.mk r ⟨Term.func f h.choose, h.choose_spec.choose⟩)
    else qY) = qY
    exact dite_eq_right hnot
  -- Verify `MQ.ModelsAt (conjLiterals ls) qY`.
  have hMQ_sat : MQ.ModelsAt (conjLiterals ls) qY := by
    rw [CompModel.modelsAt_iff, realize_conjLiterals_iff]
    intro ℓ hℓ
    rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hMa
    have hMℓ := hMa ℓ hℓ
    have hsub_of : ∀ {t}, t ∈ literalSubtermsOne ℓ → t ∈ T := fun ht =>
      Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr ⟨ℓ, hℓ, ht⟩)
    cases ℓ with
    | eq t₁ t₂ =>
        have ht₁ : t₁ ∈ T := hsub_of (Or.inl (mem_termSubterms_self t₁))
        have ht₂ : t₂ ∈ T := hsub_of (Or.inr (mem_termSubterms_self t₂))
        rw [Literal.realize_eq_iff, hevalT t₁ ht₁, hevalT t₂ ht₂]
        congr 1
        exact Quotient.sound (CongClosure.of_mem (by exact hℓ))
    | neq t₁ t₂ =>
        have ht₁ : t₁ ∈ T := hsub_of (Or.inl (mem_termSubterms_self t₁))
        have ht₂ : t₂ ∈ T := hsub_of (Or.inr (mem_termSubterms_self t₂))
        rw [Literal.realize_neq_iff] at hMℓ ⊢
        rw [hevalT t₁ ht₁, hevalT t₂ ht₂]
        intro hEq
        exact hMℓ (hM_respect ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ (Quotient.exact (ULift.up.inj hEq)))
    | rel R us =>
        rw [Literal.realize_rel_iff]
        refine ⟨us, hℓ, fun i => ?_⟩
        have hui : us i ∈ T := hsub_of (Set.mem_iUnion.mpr ⟨i, mem_termSubterms_self (us i)⟩)
        exact ⟨hui, (hevalT (us i) hui).symm⟩
    | nrel R us =>
        rw [Literal.realize_nrel_iff] at hMℓ ⊢
        rintro ⟨ws, hws_mem, hws_eq⟩
        have hMws := (Literal.realize_rel_iff R ws (fun _ => a)).mp
          (hMa (Literal.rel R ws) hws_mem)
        have hvec : (fun i => (ws i).realize (fun _ => a)) =
            (fun i => (us i).realize (fun _ => a)) := by
          funext i
          obtain ⟨hwi, hq⟩ := hws_eq i
          have hui : us i ∈ T := hsub_of (Set.mem_iUnion.mpr ⟨i, mem_termSubterms_self (us i)⟩)
          dsimp only at hq
          rw [hevalT (us i) hui] at hq
          exact hM_respect ⟨ws i, hwi⟩ ⟨us i, hui⟩ (Quotient.exact (ULift.up.inj hq))
        rw [hvec] at hMws
        exact hMℓ hMws
  rw [isSatSentence_iff]
  refine ⟨MQ, mem_allModels MQ, (modelsSentence_substYComp_iff MQ _ _).mpr ?_⟩
  rw [heval_cand]
  exact hMQ_sat

/-- **Proposition 2 (Correctness and Completeness of Algorithm 2, `prop:embpr-euf`)**:
for a satisfiable literal conjunction `L[y]` over single-sorted EUF
(`allModels.{u, v, max u w} L_c`), using the minimal congruence-preserving partition `P` of
`literalSubterms L` generated by the equalities in `L` and any computable representative function
`rep_c` (Definition 6):
1. **(Soundness)** Every `r ∈ C` (`embprCandidates`) with `L[r]` satisfiable yields a valid
   `∃MBPR` `⟨L[r], r⟩`.
2. **(Completeness)** An `∃MBPR` for `L[y]` exists **if and only if** some `r ∈ C` satisfies
   `L[r]` is satisfiable (equivalently `L[y] ∧ y ≃ r` is satisfiable). -/
theorem proposition_2_embpr_euf {L_c : Language.{u, v}}
    (ls : List (Literal L_c Unit))
    (M : CompModel.{u, v, max u w} L_c) (a : M.carrier) (hMa : M.ModelsAt (conjLiterals ls) a)
    {rep : literalSubterms ls → Option (L_c.Term Empty)}
    (hrep : IsComputableRep (literalSubterms ls) (subtermClosed_literalSubterms ls)
      (congClosureSetoid (literalSubterms ls) (subtermClosed_literalSubterms ls)
        (literalEqPairs ls)) rep) :
    (∀ r ∈ embprCandidates (literalSubterms ls) (subtermClosed_literalSubterms ls)
        (congClosureSetoid (literalSubterms ls) (subtermClosed_literalSubterms ls)
          (literalEqPairs ls)) rep,
      IsSatSentence (allModels.{u, v, max u w} L_c) (substYComp (conjLiterals ls) r) →
      IsEMBPR (allModels.{u, v, max u w} L_c) (conjLiterals ls)
        (substYComp (conjLiterals ls) r) r) ∧
    ((∃ π r, IsEMBPR (allModels.{u, v, max u w} L_c) (conjLiterals ls) π r) ↔
      ∃ r ∈ embprCandidates (literalSubterms ls) (subtermClosed_literalSubterms ls)
        (congClosureSetoid (literalSubterms ls) (subtermClosed_literalSubterms ls)
          (literalEqPairs ls)) rep,
        IsSatSentence (allModels.{u, v, max u w} L_c) (substYComp (conjLiterals ls) r)) := by
  let T := literalSubterms ls
  let hT := subtermClosed_literalSubterms ls
  let r := congClosureSetoid T hT (literalEqPairs ls)
  have hsound : ∀ c ∈ embprCandidates T hT r rep,
      IsSatSentence (allModels.{u, v, max u w} L_c) (substYComp (conjLiterals ls) c) →
      IsEMBPR (allModels.{u, v, max u w} L_c) (conjLiterals ls)
        (substYComp (conjLiterals ls) c) c := by
    intro c _ hsat
    rw [isEMBPR_iff]
    exact ⟨isQF_substYComp (isQF_conjLiterals ls) c, hsat,
      fun N _ hN => (modelsSentence_substYComp_iff N _ c).mp hN⟩
  refine ⟨hsound, ?_⟩
  constructor
  · intro hex
    obtain ⟨s₀, hsat₀⟩ :=
      (isEMBPR_exists_iff_exists_sat_subst (allModels.{u, v, max u w} L_c)
        (isQF_conjLiterals ls)).mp hex
    rw [isSatSentence_iff] at hsat₀
    obtain ⟨N, _, hNs₀⟩ := hsat₀
    have hN_at : N.ModelsAt (conjLiterals ls) (N.evalTerm s₀) :=
      (modelsSentence_substYComp_iff N _ s₀).mp hNs₀
    rcases termInPartition_or_minimal_frontier T hT r s₀ with ⟨t, htip⟩ | ⟨n, f, ts, hts, hfresh⟩
    · -- Case 1: `s₀` is already represented in `(T, r)` by class `t`.
      obtain ⟨c, hc⟩ := termInPartition_rep_isSome hrep htip
      have hN_respect : ∀ x y : T, r x y →
          x.1.realize (fun _ => N.evalTerm s₀) = y.1.realize (fun _ => N.evalTerm s₀) := by
        intro x y hxy
        apply congClosure_sound_model T hT (literalEqPairs ls) N (N.evalTerm s₀) _ hxy
        intro p hp
        rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hN_at
        exact (Literal.realize_eq_iff p.1.1 p.2.1 (fun _ => N.evalTerm s₀)).mp
          (hN_at (Literal.eq p.1.1 p.2.1) hp)
      have hc_eq : N.evalTerm c = N.evalTerm s₀ :=
        (isComputableRep_realize hrep N (N.evalTerm s₀) hN_respect hc).trans
          (termInPartition_realize N (N.evalTerm s₀) hN_respect htip).symm
      refine ⟨c, Or.inl ⟨t, hc⟩, ?_⟩
      rw [isSatSentence_iff]
      refine ⟨N, mem_allModels N, (modelsSentence_substYComp_iff N _ c).mpr ?_⟩
      rw [hc_eq]
      exact hN_at
    · -- Case 2: minimal frontier subterm `f(ts)` not matching any `f(us) ∈ T`.
      have hrep_i : ∀ i : Fin n, ∃ ci : L_c.Term Empty, rep (ts i) = some ci := by
        intro i
        obtain ⟨si, hsi⟩ := hts i
        exact termInPartition_rep_isSome hrep hsi
      choose cs hcs using hrep_i
      refine ⟨Term.func f cs, Or.inr ⟨n, f, ts, cs, hcs, rfl⟩, ?_⟩
      exact quotient_model_frontier_sat ls M a hMa hrep f ts cs hcs hfresh
  · rintro ⟨c, hc_mem, hsat⟩
    exact ⟨substYComp (conjLiterals ls) c, c, hsound c hc_mem hsat⟩

/-! ### Counterexample for Coarse Model Partitions (`ker(M)`) & Examples 6–7 -/

/-- Signature `{a, f}` (`a` constant, `f` unary function) used for Example 6(2) and the
coarse-partition counterexample to Algorithm 2. -/
@[expose]
def afLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | 1 => Unit
    | _ + 2 => PEmpty
  Relations _ := PEmpty

/-- Constant `a` in `afLang`. -/
def afTermA : afLang.Term Empty := Term.func (l := 0) () Fin.elim0

/-- Unary application `f(t)` in `afLang`. -/
def afAppF {α : Type*} (t : afLang.Term α) : afLang.Term α :=
  Term.func (l := 1) () ![t]

/-- **Counterexample for coarse model partitions in Algorithm 2 (`alg:embpr-euf`, Step 1)**:
for `L_c = {a, f}`, `L[y] := { y ≄ a, y ≄ f(a) }`, and the model `M` on `Fin 2` with
`a = 0, f(0) = 0, f(1) = 1, y = 1`:
1. `M ⊨ L[y]`;
2. using the model-induced partition `modelSetoid M 1` (`P = {{a, f(a)}, {y}}`), the unique
   `rep_c` yields candidate set `C ⊆ {a, f(a)}`, none of which satisfies `L[r]`;
3. yet `r = f(f(a))` IS a valid computable realizer yielding an `∃MBPR` for `L[y]`. -/
theorem proposition_2_coarse_partition_counterexample :
    let aU : afLang.Term Unit := afTermA.relabel Empty.elim
    let faU : afLang.Term Unit := afAppF aU
    let ls : List (Literal afLang Unit) :=
      [Literal.neq (Term.var ()) aU, Literal.neq (Term.var ()) faU]
    let M : CompModel.{0, 0, 0} afLang :=
      { carrier := Fin 2
        nonempty := ⟨0⟩
        struc :=
          { funMap := fun {n} fn xs =>
              match n, fn with
              | 0, () => (0 : Fin 2)
              | 1, () => xs 0
            RelMap := fun r => PEmpty.elim r } }
    let rModel := modelSetoid M (1 : Fin 2) (literalSubterms ls)
    M.ModelsAt (conjLiterals ls) (1 : Fin 2) ∧
    (∃ rep : literalSubterms ls → Option (afLang.Term Empty),
      IsComputableRep (literalSubterms ls) (subtermClosed_literalSubterms ls) rModel rep ∧
      ∀ c ∈ embprCandidates (literalSubterms ls) (subtermClosed_literalSubterms ls) rModel rep,
        ¬ IsSatSentence (allModels.{0, 0, 0} afLang) (substYComp (conjLiterals ls) c)) ∧
    IsEMBPR (allModels.{0, 0, 0} afLang) (conjLiterals ls)
      (substYComp (conjLiterals ls) (afAppF (afAppF afTermA))) (afAppF (afAppF afTermA)) := by
  intro aU faU ls M rModel
  have hreal_aU : ∀ (N : CompModel.{0, 0, 0} afLang) (x : N.carrier),
      aU.realize (fun _ => x) = N.evalTerm afTermA := by
    intro N x
    rw [CompModel.evalTerm_eq]
    simp only [aU, Term.realize_relabel]
    congr 1; funext e; exact Empty.elim e
  have hreal_faU : ∀ (N : CompModel.{0, 0, 0} afLang) (x : N.carrier),
      faU.realize (fun _ => x) = N.evalTerm (afAppF afTermA) := by
    intro N x
    rw [CompModel.evalTerm_eq]
    change N.struc.funMap (n := 1) () _ = N.struc.funMap (n := 1) () _
    congr 1; funext i; fin_cases i
    simpa [CompModel.evalTerm_eq] using hreal_aU N x
  have hls_iff : ∀ (N : CompModel.{0, 0, 0} afLang) (x : N.carrier),
      N.ModelsAt (conjLiterals ls) x ↔
        x ≠ N.evalTerm afTermA ∧ x ≠ N.evalTerm (afAppF afTermA) := by
    intro N x
    rw [CompModel.modelsAt_iff, realize_conjLiterals_iff]
    simp only [ls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Literal.realize_neq_iff, hreal_aU N x, hreal_faU N x]
    rfl
  -- Part 1: `M ⊨ ls[1]`
  have hM_sat : M.ModelsAt (conjLiterals ls) (1 : Fin 2) := by
    rw [hls_iff]
    refine ⟨?_, ?_⟩
    · rw [CompModel.evalTerm_eq]; change (1 : Fin 2) ≠ 0; decide
    · rw [CompModel.evalTerm_eq]; change (1 : Fin 2) ≠ 0; decide
  -- Helper: classify elements of `literalSubterms ls` as `Term.var ()`, `aU`, or `faU`.
  have hT_mem : ∀ t : afLang.Term Unit, t ∈ literalSubterms ls →
      t = Term.var () ∨ t = aU ∨ t = faU := by
    intro t ht
    simp only [literalSubterms, ls, Set.mem_insert_iff, Set.mem_iUnion, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with rfl | ⟨ℓ, rfl | rfl, hsub⟩
    · exact Or.inl rfl
    · rcases hsub with h1 | h2
      · simp only [termSubterms, Set.mem_singleton_iff] at h1
        exact Or.inl h1
      · simp only [aU, afTermA, Term.relabel, termSubterms, Set.mem_insert_iff,
          Set.mem_iUnion] at h2
        rcases h2 with hEq | ⟨i, _⟩
        · exact Or.inr (Or.inl hEq)
        · exact Fin.elim0 i
    · rcases hsub with h1 | h2
      · simp only [termSubterms, Set.mem_singleton_iff] at h1
        exact Or.inl h1
      · rcases Set.mem_insert_iff.mp h2 with rfl | hi
        · exact Or.inr (Or.inr rfl)
        · obtain ⟨i, hi'⟩ := Set.mem_iUnion.mp hi
          fin_cases i
          have hsubA : t ∈ termSubterms aU := hi'
          rcases Set.mem_insert_iff.mp hsubA with rfl | hj
          · exact Or.inr (Or.inl rfl)
          · obtain ⟨j, _⟩ := Set.mem_iUnion.mp hj
            exact Fin.elim0 j
  -- Define explicit `rep` on `rModel`: maps elements with M-value 0 to `some afTermA`, else `none`.
  let : afLang.Structure (Fin 2) := M.struc
  let rep : literalSubterms ls → Option (afLang.Term Empty) :=
    fun t => if t.1.realize (fun _ => (1 : Fin 2)) = 0 then some afTermA else none
  have hrep_ok : IsComputableRep (literalSubterms ls) (subtermClosed_literalSubterms ls)
      rModel rep := by
    have ha_mem : aU ∈ literalSubterms ls :=
      Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr
        ⟨Literal.neq (Term.var ()) aU, List.mem_cons_self, Or.inr (mem_termSubterms_self aU)⟩)
    refine ⟨?_, ?_, ?_⟩
    · intro t₁ t₂ h12
      simp only [rep]
      change (if t₁.1.realize (fun _ => (1 : Fin 2)) = 0 then some afTermA else none) =
        (if t₂.1.realize (fun _ => (1 : Fin 2)) = 0 then some afTermA else none)
      have heq : t₁.1.realize (fun _ => (1 : Fin 2)) = t₂.1.realize (fun _ => (1 : Fin 2)) := h12
      rw [heq]
    · intro t c htc
      simp only [rep] at htc
      split_ifs at htc with h0
      cases htc
      refine ⟨0, (), Fin.elim0, ?_, Fin.elim0, ?_, fun i => Fin.elim0 i, rfl⟩
      · convert ha_mem using 1
        simp only [aU, afTermA, Term.relabel]
        congr 1; funext k; exact Fin.elim0 k
      · exact h0
    · intro t hnone n fn us hus hrt
      rcases hT_mem (Term.func fn us) hus with hvar | ha | hfa
      · cases hvar
      · have hval0 : (Term.func fn us).realize (fun _ => (1 : Fin 2)) = 0 := by
          rw [ha, hreal_aU M 1, CompModel.evalTerm_eq]
          rfl
        have ht0 : t.1.realize (fun _ => (1 : Fin 2)) = 0 := hrt.trans hval0
        simp only [rep, ht0, ↓reduceIte] at hnone
        cases hnone
      · have hval0 : (Term.func fn us).realize (fun _ => (1 : Fin 2)) = 0 := by
          rw [hfa, hreal_faU M 1, CompModel.evalTerm_eq]
          rfl
        have ht0 : t.1.realize (fun _ => (1 : Fin 2)) = 0 := hrt.trans hval0
        simp only [rep, ht0, ↓reduceIte] at hnone
        cases hnone
  -- Every candidate in `embprCandidates` for `rep` is either `afTermA` or `afAppF afTermA`.
  have hno_cand : ∀ c ∈ embprCandidates (literalSubterms ls) (subtermClosed_literalSubterms ls)
      rModel rep,
      ¬ IsSatSentence (allModels.{0, 0, 0} afLang) (substYComp (conjLiterals ls) c) := by
    intro c hc hsat
    rw [isSatSentence_iff] at hsat
    obtain ⟨N, _, hNc⟩ := hsat
    have hNat := (hls_iff N (N.evalTerm c)).mp ((modelsSentence_substYComp_iff N _ c).mp hNc)
    rcases hc with ⟨t, ht⟩ | ⟨n, fn, ts, cs, hcs, rfl⟩
    · simp only [rep] at ht
      split_ifs at ht
      cases ht
      exact hNat.1 rfl
    · cases n with
      | zero =>
          cases fn
          have hcs0 : cs = Fin.elim0 := by funext i; exact Fin.elim0 i
          subst hcs0
          exact hNat.1 rfl
      | succ k =>
          cases k with
          | zero =>
              cases fn
              have hc0 : cs 0 = afTermA := by
                have h0 := hcs 0
                simp only [rep] at h0
                split_ifs at h0
                exact (Option.some.inj h0).symm
              have hvec : cs = ![afTermA] := by funext i; fin_cases i; exact hc0
              subst hvec
              exact hNat.2 rfl
          | succ _ => exact PEmpty.elim fn
  -- Part 3: `f(f(a))` IS a valid `∃MBPR` (witnessed on `Fin 3` with `a = 0, f(0) = 1, f(1) = 2`).
  have hffa_embpr : IsEMBPR (allModels.{0, 0, 0} afLang) (conjLiterals ls)
      (substYComp (conjLiterals ls) (afAppF (afAppF afTermA))) (afAppF (afAppF afTermA)) := by
    rw [isEMBPR_iff]
    refine ⟨isQF_substYComp (isQF_conjLiterals ls) _, ?_,
      fun N _ hN => (modelsSentence_substYComp_iff N _ _).mp hN⟩
    rw [isSatSentence_iff]
    let M3 : CompModel.{0, 0, 0} afLang :=
      { carrier := Fin 3
        nonempty := ⟨0⟩
        struc :=
          { funMap := fun {n} fn xs =>
              match n, fn with
              | 0, () => (0 : Fin 3)
              | 1, () => if xs 0 = 0 then 1 else 2
            RelMap := fun {n} r => PEmpty.elim r } }
    refine ⟨M3, mem_allModels M3, (modelsSentence_substYComp_iff M3 _ _).mpr ?_⟩
    rw [hls_iff]
    refine ⟨?_, ?_⟩
    · rw [CompModel.evalTerm_eq, CompModel.evalTerm_eq]
      change (2 : Fin 3) ≠ 0; decide
    · rw [CompModel.evalTerm_eq, CompModel.evalTerm_eq]
      change (2 : Fin 3) ≠ 1; decide
  exact ⟨hM_sat, ⟨rep, hrep_ok, hno_cand⟩, hffa_embpr⟩

/-- **Remark `remark:embpr-euf` (lines 610–613)**:
a single invocation of `∃MBPR` does not necessarily produce a formula equivalent to `∃ y, L[y]`,
so `L[y] ∧ ¬L[r]` can remain satisfiable (witnessed by `c = {a, b}`, `L[y] = {y ≄ b}`, `r = a`). -/
theorem remark_embpr_not_equiv_exists :
    let L_c : Language.{0, 0} :=
      { Functions := fun | 0 => Bool | _ + 1 => PEmpty
        Relations := fun _ => PEmpty }
    let aT : L_c.Term Empty := Term.func (l := 0) false Fin.elim0
    let bT : L_c.Term Empty := Term.func (l := 0) true Fin.elim0
    let ls : List (Literal L_c Unit) := [Literal.neq (Term.var ()) (bT.relabel Empty.elim)]
    IsEMBPR (allModels.{0, 0, 0} L_c) (conjLiterals ls) (substYComp (conjLiterals ls) aT) aT ∧
      ∃ (M : CompModel.{0, 0, 0} L_c) (y : M.carrier),
        M.ModelsAt (conjLiterals ls) y ∧ ¬ M.ModelsSentence (substYComp (conjLiterals ls) aT) := by
  intro L_c aT bT ls
  have hls_iff : ∀ (M : CompModel.{0, 0, 0} L_c) (y : M.carrier),
      M.ModelsAt (conjLiterals ls) y ↔ y ≠ M.evalTerm bT := by
    intro M y
    rw [CompModel.modelsAt_iff, realize_conjLiterals_iff, CompModel.evalTerm_eq]
    simp only [ls, List.mem_singleton, forall_eq, Literal.realize_neq_iff]
    have hb : (Term.relabel (Empty.elim : Empty → Unit) bT).realize (fun _ : Unit => y) =
        bT.realize Empty.elim := by
      rw [Term.realize_relabel]; congr 1; funext e; exact Empty.elim e
    change y ≠ (Term.relabel (Empty.elim : Empty → Unit) bT).realize (fun _ : Unit => y) ↔ _
    rw [hb]
  -- Model 1: `a = false, b = true` shows `ls[a]` is sat.
  let M1 : CompModel.{0, 0, 0} L_c :=
    { carrier := Bool
      nonempty := ⟨false⟩
      struc :=
        { funMap := fun {n} fn _ => match n, fn with | 0, b => b
          RelMap := fun {n} r => PEmpty.elim r } }
  -- Model 2: `a = b = false`, `y = true` satisfies `ls[y] ∧ ¬ls[a]`.
  let M2 : CompModel.{0, 0, 0} L_c :=
    { carrier := Bool
      nonempty := ⟨false⟩
      struc :=
        { funMap := fun {n} fn _ => match n, fn with | 0, _ => false
          RelMap := fun {n} r => PEmpty.elim r } }
  refine ⟨?_, M2, true, ?_, ?_⟩
  · rw [isEMBPR_iff]
    refine ⟨isQF_substYComp (isQF_conjLiterals ls) aT, ?_,
      fun N _ hN => (modelsSentence_substYComp_iff N _ aT).mp hN⟩
    rw [isSatSentence_iff]
    refine ⟨M1, mem_allModels M1, (modelsSentence_substYComp_iff M1 _ aT).mpr ?_⟩
    rw [hls_iff, CompModel.evalTerm_eq, CompModel.evalTerm_eq]
    change false ≠ true
    decide
  · rw [hls_iff, CompModel.evalTerm_eq]
    change true ≠ false
    decide
  · intro hsat
    have h := (hls_iff M2 (M2.evalTerm aT)).mp ((modelsSentence_substYComp_iff M2 _ aT).mp hsat)
    rw [CompModel.evalTerm_eq, CompModel.evalTerm_eq] at h
    exact h rfl

/-- **Example 6(1) (line 618)**:
for `c = {a}` and `L = { y ≄ a }`, there is no computable realizer `r ∈ T_c`. -/
theorem example_6_1_no_realizer :
    let L_c : Language.{0, 0} :=
      { Functions := fun | 0 => Unit | _ + 1 => PEmpty
        Relations := fun _ => PEmpty }
    let aT : L_c.Term Empty := Term.func (l := 0) () Fin.elim0
    let ls : List (Literal L_c Unit) := [Literal.neq (Term.var ()) (aT.relabel Empty.elim)]
    ¬ ∃ π r, IsEMBPR (allModels.{0, 0, 0} L_c) (conjLiterals ls) π r := by
  intro L_c aT ls hex
  obtain ⟨r, hsat⟩ :=
    (isEMBPR_exists_iff_exists_sat_subst (allModels.{0, 0, 0} L_c) (isQF_conjLiterals ls)).mp hex
  rw [isSatSentence_iff] at hsat
  obtain ⟨M, _, hMr⟩ := hsat
  have hr : r = aT := by
    cases r with
    | var e => exact Empty.elim e
    | func fn ts =>
        cases ‹ℕ› with
        | zero =>
            cases fn
            have hts : ts = Fin.elim0 := by funext i; exact Fin.elim0 i
            subst hts; rfl
        | succ _ => exact PEmpty.elim fn
  subst hr
  have hAt := (modelsSentence_substYComp_iff M _ aT).mp hMr
  rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hAt
  have hneq := (Literal.realize_neq_iff _ _ _).mp (hAt _ (List.mem_singleton_self _))
  apply hneq
  rw [CompModel.evalTerm_eq]
  change aT.realize Empty.elim = (aT.relabel Empty.elim).realize _
  rw [Term.realize_relabel]
  congr 1; funext e; exact Empty.elim e

/-- **Example 6(2) (line 619)**:
for `c = {f, a}` and `L = { f(a) ≃ a, y ≄ a }`, there is no computable realizer `r ∈ T_c`. -/
theorem example_6_2_no_realizer :
    let aU : afLang.Term Unit := afTermA.relabel Empty.elim
    let ls : List (Literal afLang Unit) :=
      [Literal.eq (afAppF aU) aU, Literal.neq (Term.var ()) aU]
    ¬ ∃ π r, IsEMBPR (allModels.{0, 0, 0} afLang) (conjLiterals ls) π r := by
  intro aU ls hex
  obtain ⟨r, hsat⟩ :=
    (isEMBPR_exists_iff_exists_sat_subst (allModels.{0, 0, 0} afLang)
      (isQF_conjLiterals ls)).mp hex
  rw [isSatSentence_iff] at hsat
  obtain ⟨M, _, hMr⟩ := hsat
  have hAt := (modelsSentence_substYComp_iff M _ r).mp hMr
  rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hAt
  have hfa : M.evalTerm (afAppF afTermA) = M.evalTerm afTermA := by
    have h1 := (Literal.realize_eq_iff _ _ _).mp
      (hAt (Literal.eq (afAppF aU) aU) List.mem_cons_self)
    rw [CompModel.evalTerm_eq, CompModel.evalTerm_eq]
    convert h1 using 1
    · change M.struc.funMap (n := 1) () (fun i => (![afTermA] i).realize Empty.elim) =
        M.struc.funMap (n := 1) () (fun i => (![aU] i).realize (fun _ => M.evalTerm r))
      congr 1; funext i; fin_cases i
      change afTermA.realize Empty.elim = (afTermA.relabel Empty.elim).realize _
      rw [Term.realize_relabel]; congr 1; funext e; exact Empty.elim e
    · rw [Term.realize_relabel]; congr 1; funext e; exact Empty.elim e
  have hall_eq : ∀ s : afLang.Term Empty, M.evalTerm s = M.evalTerm afTermA := by
    intro s
    induction s with
    | var e => exact Empty.elim e
    | func fn ts ih =>
        cases ‹ℕ› with
        | zero =>
            cases fn
            rw [CompModel.evalTerm_eq, CompModel.evalTerm_eq]
            have hts : ts = Fin.elim0 := by funext i; exact Fin.elim0 i
            subst hts; rfl
        | succ k =>
            cases k with
            | zero =>
                cases fn
                have h0 := ih 0
                rw [CompModel.evalTerm_eq, CompModel.evalTerm_eq] at h0 hfa ⊢
                change M.struc.funMap (n := 1) () (fun i => (ts i).realize Empty.elim) = _
                have hvec : (fun i : Fin 1 => ((ts i).realize Empty.elim : M.carrier)) =
                    ![(afTermA.realize Empty.elim : M.carrier)] := by
                  funext i; fin_cases i
                  exact h0
                rw [hvec]
                have hfa' : M.struc.funMap (n := 1) ()
                    ![(afTermA.realize Empty.elim : M.carrier)] =
                    afTermA.realize Empty.elim := by
                  convert hfa using 1
                  change M.struc.funMap (n := 1) () _ = M.struc.funMap (n := 1) () _
                  congr 1; funext i; fin_cases i; rfl
                exact hfa'
            | succ _ => exact PEmpty.elim fn
  have hr_eq : M.evalTerm r = M.evalTerm afTermA := hall_eq r
  have hneq := (Literal.realize_neq_iff _ _ _).mp
    (hAt (Literal.neq (Term.var ()) aU) (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  apply hneq
  change M.evalTerm r = (afTermA.relabel Empty.elim).realize _
  rw [hr_eq, CompModel.evalTerm_eq, Term.realize_relabel]
  congr 1; funext e; exact Empty.elim e

/-! ### Definition 7: `∃MBPR` for LIA + EUF via Ackermann Closure (lines 633–642) -/

/-- A linear integer arithmetic term over computable integer variables `ι` and synthesis variable
`y` (`Option ι`, where `none` is `y` and `some i` is the `i`-th computable integer variable). -/
structure LIATerm (ι : Type*) where
  /-- Constant offset. -/
  const : ℤ
  /-- Coefficient of the synthesis variable `y`. -/
  yCoeff : ℤ
  /-- Coefficients of computable variables. -/
  varCoeffs : List (ι × ℤ)

/-- Evaluate an `LIATerm` at computable assignment `ρ : ι → ℤ` and `yVal : ℤ`. -/
def LIATerm.eval {ι : Type*} (t : LIATerm ι) (ρ : ι → ℤ) (yVal : ℤ) : ℤ :=
  t.const + t.yCoeff * yVal + (t.varCoeffs.map (fun p => p.2 * ρ p.1)).sum

/-- Whether an `LIATerm` mentions `y` (nonzero coefficient). -/
def LIATerm.hasY {ι : Type*} (t : LIATerm ι) : Prop :=
  t.yCoeff ≠ 0

/-- An EUF + LIA literal over uninterpreted unary functions `F` and integer variables `ι` + `y`. -/
inductive EUFLIALiteral (F ι : Type*) where
  /-- Linear inequality `t ≤ 0`. -/
  | le (t : LIATerm ι) : EUFLIALiteral F ι
  /-- Equality `s = t` between arithmetic terms. -/
  | eqArith (s t : LIATerm ι) : EUFLIALiteral F ι
  /-- Disequality `s ≠ t` between arithmetic terms. -/
  | neqArith (s t : LIATerm ι) : EUFLIALiteral F ι
  /-- Equality `f(s) = f(t)` between uninterpreted function applications. -/
  | eqApp (f : F) (s t : LIATerm ι) : EUFLIALiteral F ι
  /-- Disequality `f(s) ≠ f(t)` between uninterpreted function applications. -/
  | neqApp (f : F) (s t : LIATerm ι) : EUFLIALiteral F ι

/-- Evaluation of an `EUFLIALiteral` at `(ρ, yVal)` and function interpretation `I`. -/
def EUFLIALiteral.eval {F ι : Type*} (I : F → ℤ → ℤ) (ρ : ι → ℤ) (yVal : ℤ) :
    EUFLIALiteral F ι → Prop
  | .le t => t.eval ρ yVal ≤ 0
  | .eqArith s t => s.eval ρ yVal = t.eval ρ yVal
  | .neqArith s t => s.eval ρ yVal ≠ t.eval ρ yVal
  | .eqApp f s t => I f (s.eval ρ yVal) = I f (t.eval ρ yVal)
  | .neqApp f s t => I f (s.eval ρ yVal) ≠ I f (t.eval ρ yVal)

/-- Pure arithmetic restriction of a literal list (keeping only `le`, `eqArith`, `neqArith`). -/
def EUFLIALiteral.isArith {F ι : Type*} : EUFLIALiteral F ι → Prop
  | .le _ | .eqArith _ _ | .neqArith _ _ => True
  | .eqApp _ _ _ | .neqApp _ _ _ => False

/-- Set of pairs `(f, s)` occurring as uninterpreted applications `f(s)` in a literal list. -/
def appOccurrences {F ι : Type*} (ls : List (EUFLIALiteral F ι)) : Set (F × LIATerm ι) :=
  {p | ∃ t, EUFLIALiteral.eqApp p.1 p.2 t ∈ ls ∨ EUFLIALiteral.eqApp p.1 t p.2 ∈ ls ∨
    EUFLIALiteral.neqApp p.1 p.2 t ∈ ls ∨ EUFLIALiteral.neqApp p.1 t p.2 ∈ ls}

/-- **Definition 7 (Ackermann Closure wrt `y`, lines 633–642)**:
for every pair of occurrences `f(s)` and `f(t)` in `ls` where `s, t` contain `y`, either
`(s ≠ t) ∈ ls` or `(f(s) = f(t)) ∈ ls`. -/
def IsAckermannClosed {F ι : Type*} (ls : List (EUFLIALiteral F ι)) : Prop :=
  ∀ (f : F) (s t : LIATerm ι),
    (f, s) ∈ appOccurrences ls → (f, t) ∈ appOccurrences ls → s.hasY → t.hasY →
    EUFLIALiteral.neqArith s t ∈ ls ∨ EUFLIALiteral.eqApp f s t ∈ ls

/-- **Soundness of Definition 7 (`∃MBPR` for LIA + EUF, lines 633–642)**:
suppose `ls` is satisfiable in `(I₀, ρ₀, y₀)`, every uninterpreted application `f(s)` occurring in
`ls` has `s` containing `y`, and `ls` is closed under Ackermann reductions (`IsAckermannClosed ls`).
Then ANY `(ρ, yVal)` satisfying the pure arithmetic literals of `ls` automatically admits an
interpretation `I : F → ℤ → ℤ` of the uninterpreted functions satisfying ALL literals of `ls`!
In particular, any LIA `∃MBPR` `⟨π, r⟩` for the arithmetic literals of `ls` is sound for the
combined EUF + LIA constraints. -/
theorem ackermann_closed_lia_model_extension {F ι : Type*}
    (ls : List (EUFLIALiteral F ι))
    (I₀ : F → ℤ → ℤ) (ρ₀ : ι → ℤ) (y₀ : ℤ)
    (hM₀ : ∀ ℓ ∈ ls, ℓ.eval I₀ ρ₀ y₀)
    (hhasY : ∀ f s, (f, s) ∈ appOccurrences ls → s.hasY)
    (hack : IsAckermannClosed ls)
    (ρ : ι → ℤ) (yVal : ℤ)
    (harith : ∀ ℓ ∈ ls, ℓ.isArith → ℓ.eval (fun _ _ => 0) ρ yVal) :
    ∃ I : F → ℤ → ℤ, ∀ ℓ ∈ ls, ℓ.eval I ρ yVal := by
  classical
  -- Equivalence relation on `ℤ` generated by the `eqApp f` literals evaluated at `(ρ, yVal)`.
  let stepRel (f : F) (a b : ℤ) : Prop :=
    ∃ s' t' : LIATerm ι, EUFLIALiteral.eqApp f s' t' ∈ ls ∧
      s'.eval ρ yVal = a ∧ t'.eval ρ yVal = b
  let eqRel (f : F) : ℤ → ℤ → Prop := Relation.EqvGen (stepRel f)
  -- Helper: any nontrivial `eqRel f a b` (`a ≠ b`) means both `a` and `b` are realized by
  -- occurrences in `appOccurrences ls`.
  have hendpoints : ∀ (f : F) (a b : ℤ), eqRel f a b → a ≠ b →
      (∃ u : LIATerm ι, (f, u) ∈ appOccurrences ls ∧ u.eval ρ yVal = a) ∧
      (∃ v : LIATerm ι, (f, v) ∈ appOccurrences ls ∧ v.eval ρ yVal = b) := by
    intro f a b hab
    induction hab with
    | rel _ _ hstep =>
        intro _
        obtain ⟨s', t', hmem, hs', ht'⟩ := hstep
        exact ⟨⟨s', ⟨t', Or.inl hmem⟩, hs'⟩, ⟨t', ⟨s', Or.inr (Or.inl hmem)⟩, ht'⟩⟩
    | refl _ => intro hne; exact absurd rfl hne
    | symm _ _ _ ih => intro hne; exact (ih hne.symm).symm
    | trans x y z _ _ ih1 ih2 =>
        intro hne
        by_cases hxy : x = y
        · subst hxy; exact ih2 hne
        · by_cases hyz : y = z
          · subst hyz; exact ih1 hxy
          · exact ⟨(ih1 hxy).1, (ih2 hyz).2⟩
  have hchain : ∀ (f : F) (a b : ℤ), eqRel f a b →
      ∀ (s t : LIATerm ι), (f, s) ∈ appOccurrences ls → (f, t) ∈ appOccurrences ls →
        s.eval ρ yVal = a → t.eval ρ yVal = b →
        I₀ f (s.eval ρ₀ y₀) = I₀ f (t.eval ρ₀ y₀) := by
    intro f a b hab
    induction hab with
    | rel a b hstep =>
        obtain ⟨s', t', hmem, hs', ht'⟩ := hstep
        intro s t hs_occ ht_occ hsa htb
        have hs'_occ : (f, s') ∈ appOccurrences ls := ⟨t', Or.inl hmem⟩
        have ht'_occ : (f, t') ∈ appOccurrences ls := ⟨s', Or.inr (Or.inl hmem)⟩
        have heq1 : I₀ f (s.eval ρ₀ y₀) = I₀ f (s'.eval ρ₀ y₀) := by
          rcases hack f s s' hs_occ hs'_occ (hhasY f s hs_occ) (hhasY f s' hs'_occ) with
            hneq | heq
          · exact absurd (hsa.trans hs'.symm) (harith (.neqArith s s') hneq trivial)
          · exact hM₀ (.eqApp f s s') heq
        have heq2 : I₀ f (s'.eval ρ₀ y₀) = I₀ f (t'.eval ρ₀ y₀) := hM₀ (.eqApp f s' t') hmem
        have heq3 : I₀ f (t'.eval ρ₀ y₀) = I₀ f (t.eval ρ₀ y₀) := by
          rcases hack f t' t ht'_occ ht_occ (hhasY f t' ht'_occ) (hhasY f t ht_occ) with
            hneq | heq
          · exact absurd (ht'.trans htb.symm) (harith (.neqArith t' t) hneq trivial)
          · exact hM₀ (.eqApp f t' t) heq
        exact heq1.trans (heq2.trans heq3)
    | refl a =>
        intro s t hs_occ ht_occ hsa hta
        rcases hack f s t hs_occ ht_occ (hhasY f s hs_occ) (hhasY f t ht_occ) with hneq | heq
        · exact absurd (hsa.trans hta.symm) (harith (.neqArith s t) hneq trivial)
        · exact hM₀ (.eqApp f s t) heq
    | symm a b _ ih =>
        intro s t hs_occ ht_occ hsa htb
        exact (ih t s ht_occ hs_occ htb hsa).symm
    | trans a b c hab _ ih₁ ih₂ =>
        intro s t hs_occ ht_occ hsa htc
        by_cases hab_eq : a = b
        · subst hab_eq
          exact ih₂ s t hs_occ ht_occ hsa htc
        · obtain ⟨u, hu_occ, hub⟩ := (hendpoints f a b hab hab_eq).2
          exact (ih₁ s u hs_occ hu_occ hsa hub).trans (ih₂ u t hu_occ ht_occ hub htc)
  -- Build `I` using the quotient of `ℤ` by `eqRel f`.
  let setoidF (f : F) : Setoid ℤ := ⟨eqRel f, Relation.EqvGen.is_equivalence _⟩
  let I : F → ℤ → ℤ := fun f z => Quotient.out (Quotient.mk (setoidF f) z)
  refine ⟨I, fun ℓ hℓ => ?_⟩
  cases ℓ with
  | le t => exact harith (.le t) hℓ trivial
  | eqArith s t => exact harith (.eqArith s t) hℓ trivial
  | neqArith s t => exact harith (.neqArith s t) hℓ trivial
  | eqApp f s t =>
      change Quotient.out (Quotient.mk (setoidF f) (s.eval ρ yVal)) =
        Quotient.out (Quotient.mk (setoidF f) (t.eval ρ yVal))
      congr 1
      apply Quotient.sound
      exact Relation.EqvGen.rel _ _ ⟨s, t, hℓ, rfl, rfl⟩
  | neqApp f s t =>
      intro hEq
      have hEq' : Quotient.out (Quotient.mk (setoidF f) (s.eval ρ yVal)) =
          Quotient.out (Quotient.mk (setoidF f) (t.eval ρ yVal)) := hEq
      have hq : Quotient.mk (setoidF f) (s.eval ρ yVal) =
          Quotient.mk (setoidF f) (t.eval ρ yVal) := by
        have h1 : Quotient.mk (setoidF f)
            (Quotient.out (Quotient.mk (setoidF f) (s.eval ρ yVal))) =
            Quotient.mk (setoidF f) (s.eval ρ yVal) := Quotient.out_eq _
        have h2 : Quotient.mk (setoidF f)
            (Quotient.out (Quotient.mk (setoidF f) (t.eval ρ yVal))) =
            Quotient.mk (setoidF f) (t.eval ρ yVal) := Quotient.out_eq _
        rw [← h1, ← h2, hEq']
      have hrel : eqRel f (s.eval ρ yVal) (t.eval ρ yVal) := Quotient.exact hq
      have hs_occ : (f, s) ∈ appOccurrences ls := ⟨t, Or.inr (Or.inr (Or.inl hℓ))⟩
      have ht_occ : (f, t) ∈ appOccurrences ls := ⟨s, Or.inr (Or.inr (Or.inr hℓ))⟩
      have hM₀_eq := hchain f _ _ hrel s t hs_occ ht_occ rfl rfl
      exact hM₀ (.neqApp f s t) hℓ hM₀_eq

/-- **Corollary (Definition 7 `∃MBPR` for LIA + EUF, lines 633–642)**:
if `⟨π, r⟩` is a sound arithmetic projection with realizer for the arithmetic literals of an
Ackermann-closed satisfiable EUF+LIA literal list `ls`, then for every computable assignment `ρ`
satisfying `π ρ`, there exists an interpretation `I` of the uninterpreted functions such that
`(I, ρ, r ρ)` satisfies all of `ls`. -/
theorem ackermann_lia_embpr_sound {F ι : Type*}
    (ls : List (EUFLIALiteral F ι))
    (I₀ : F → ℤ → ℤ) (ρ₀ : ι → ℤ) (y₀ : ℤ)
    (hM₀ : ∀ ℓ ∈ ls, ℓ.eval I₀ ρ₀ y₀)
    (hhasY : ∀ f s, (f, s) ∈ appOccurrences ls → s.hasY)
    (hack : IsAckermannClosed ls)
    (π : (ι → ℤ) → Prop) (r : (ι → ℤ) → ℤ)
    (hπ_arith : ∀ ρ, π ρ → ∀ ℓ ∈ ls, ℓ.isArith → ℓ.eval (fun _ _ => 0) ρ (r ρ)) :
    ∀ ρ, π ρ → ∃ I : F → ℤ → ℤ, ∀ ℓ ∈ ls, ℓ.eval I ρ (r ρ) :=
  fun ρ hπ =>
    ackermann_closed_lia_model_extension ls I₀ ρ₀ y₀ hM₀ hhasY hack ρ (r ρ) (hπ_arith ρ hπ)

/-- **Example 7 (`ex:workshop-embpr`, lines 622–628)**:
for `L[y] = { A ≃ y, Sun }` over the Workshop signature `{A, V, Sun, Mon}`, candidate `A` yields
the `∃MBPR` `⟨(A ≃ A) ∧ Sun, A⟩`, equivalent to `⟨Sun, A⟩`. -/
theorem example_7_workshop_embpr :
    let L_c : Language.{0, 0} :=
      { Functions := fun | 0 => Bool | _ + 1 => PEmpty
        Relations := fun | 0 => Unit | _ + 1 => PEmpty }
    let aT : L_c.Term Empty := Term.func (l := 0) false Fin.elim0
    let sunLit : Literal L_c Unit := Literal.rel (n := 0) () Fin.elim0
    let ls : List (Literal L_c Unit) :=
      [Literal.eq (aT.relabel Empty.elim) (Term.var ()), sunLit]
    let sunSent : L_c.Sentence := Relations.formula (n := 0) () Fin.elim0
    IsEMBPR (allModels.{0, 0, 0} L_c) (conjLiterals ls)
      (substYComp (conjLiterals ls) aT) aT ∧
    ∀ M : CompModel.{0, 0, 0} L_c,
      M.ModelsSentence (substYComp (conjLiterals ls) aT) ↔ M.ModelsSentence sunSent := by
  intro L_c aT sunLit ls sunSent
  have hequiv : ∀ M : CompModel.{0, 0, 0} L_c,
      M.ModelsSentence (substYComp (conjLiterals ls) aT) ↔ M.ModelsSentence sunSent := by
    intro M
    rw [modelsSentence_substYComp_iff, CompModel.modelsAt_iff, realize_conjLiterals_iff,
      CompModel.modelsSentence_iff]
    simp only [ls, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Literal.realize_eq_iff, Literal.realize_rel_iff, sunLit, sunSent]
    have ha : (Term.relabel (Empty.elim : Empty → Unit) aT).realize
        (fun _ : Unit => M.evalTerm aT) = M.evalTerm aT := by
      rw [CompModel.evalTerm_eq, Term.realize_relabel]
      congr 1; funext e; exact Empty.elim e
    change ((Term.relabel (Empty.elim : Empty → Unit) aT).realize
        (fun _ : Unit => M.evalTerm aT) = M.evalTerm aT ∧ M.struc.RelMap (n := 0) () _) ↔
      M.struc.RelMap (n := 0) () _
    rw [ha]
    simp only [true_and]
    apply iff_of_eq; congr 1; funext i; exact Fin.elim0 i
  refine ⟨?_, hequiv⟩
  rw [isEMBPR_iff]
  refine ⟨isQF_substYComp (isQF_conjLiterals ls) aT, ?_,
    fun N _ hN => (modelsSentence_substYComp_iff N _ aT).mp hN⟩
  rw [isSatSentence_iff]
  let M : CompModel.{0, 0, 0} L_c :=
    { carrier := Unit
      nonempty := ⟨()⟩
      struc :=
        { funMap := fun {n} fn _ => match n, fn with | 0, _ => ()
          RelMap := fun {n} r _ => match n, r with | 0, () => True } }
  refine ⟨M, mem_allModels M, (hequiv M).mpr ?_⟩
  rw [CompModel.modelsSentence_iff]
  trivial

end Papers.arxiv_2504_16536

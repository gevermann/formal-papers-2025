module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Montemanni, Derek H. Smith, "On
   Solving the Maximum Flow Problem with Conflict Constraints", arXiv:2503.19685 (v1),
   https://arxiv.org/abs/2503.19685v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.Combinatorics.Network.ShortestAugmentation
public import TauCeti.Combinatorics.Network.Termination

/-!
# Maximum Flow Problem with Conflict Constraints: Core Definitions and Duality

This module formalizes the core mathematical carriers, feasibility predicates, optimality theory,
and structural reductions for the Maximum Flow Problem with Conflict Constraints (MFPC) introduced
by Montemanni and Smith (`arXiv:2503.19685v1`), under standard Lean axioms.

Given a finite directed graph $G = (V, A)$ with source $s \in V$, sink $t \in V$, arc capacities
$u_{ij} \in \mathbb{N}$ (positive integers $u_{ij} \in \mathbb{N}^+$ in the problem specification),
and conflict neighborhoods $\delta(i, j) \subseteq A$, a feasible conflict-free $s$–$t$ flow is an
integer $s$–$t$ flow $f$ satisfying $0 \le f_{ij} \le u_{ij}$ on every arc, flow conservation at
all non-terminal vertices, nonnegative net flow into $t$, and the conflict condition that no two
conflicting arcs $(k, l) \in \delta(i, j)$ simultaneously carry positive flow.

## Main declarations

* `Papers.arxiv_2503_19685.Arc`: the subtype `{p : V × V // G.Adj p.1 p.2}` of directed arcs of
  a digraph `G`.
* `Papers.arxiv_2503_19685.arcFlow`, `Papers.arxiv_2503_19685.assignmentEquivArcFun`:
  evaluation of an arrow assignment on `Arc G` and the equivalence between
  `TauCeti.Assignment G.AdjHom R` and `Arc G → R`.
* `Papers.arxiv_2503_19685.capAssignment`: conversion of arc capacities `u : Arc G → ℕ` into an
  integer arrow assignment on `G.AdjHom`.
* `Papers.arxiv_2503_19685.excessAt_eq_sum_incoming_sub_outgoing`: explicit identification of
  `TauCeti.excessAt f i` with $\sum_{(j,i) \in A} f_{ji} - \sum_{(i,j) \in A} f_{ij}$.
* `Papers.arxiv_2503_19685.IsConflictFree`: the conflict-freeness predicate requiring that no
  arc `a` and conflicting arc `b ∈ δ a` simultaneously carry positive flow.
* `Papers.arxiv_2503_19685.ConflictFlow`: feasible integer $s$–$t$ flows respecting both arc
  capacities and conflict constraints, with value `ConflictFlow.val`.
* `Papers.arxiv_2503_19685.ConflictFlow.IsOptimal`,
  `Papers.arxiv_2503_19685.ConflictFlow.exists_isOptimal`,
  `Papers.arxiv_2503_19685.maxConflictFlowVal`: optimality predicate, unconditional existence of
  optimal conflict-free flows on finite networks, and the optimal MFPC objective value.
* `Papers.arxiv_2503_19685.maxConflictFlowVal_le_cut_arrowSum`,
  `Papers.arxiv_2503_19685.maxConflictFlowVal_anti_conflict`,
  `Papers.arxiv_2503_19685.conflictFlowEmptyEquivFlow`,
  `Papers.arxiv_2503_19685.exists_cut_eq_maxConflictFlowVal_empty`: weak min-cut duality,
  antitonicity in the conflict relation, equivalence with classical flows when conflicts are empty,
  and max-flow/min-cut attainment in the conflict-free limit.
* `Papers.arxiv_2503_19685.IsSymmetricIrreflConflict`,
  `Papers.arxiv_2503_19685.conflictSimpleGraph`,
  `Papers.arxiv_2503_19685.isConflictFree_iff_isIndepSet_support`: conflict simple graph on
  `Arc G` and independent-set characterization of positive-flow supports.
* `Papers.arxiv_2503_19685.IsConflictFreeArcSet`, `Papers.arxiv_2503_19685.maskedCap`,
  `Papers.arxiv_2503_19685.exists_conflictFreeArcSet_classicalMaxFlow_eq_maxConflictFlowVal`:
  active-arc subnetwork capacity masking and reduction of `maxConflictFlowVal` to classical maximum
  flows over conflict-free arc subsets.

## Source correspondence

* Introduction and Problem Description of `arXiv:2503.19685v1`: directed network $G = (V, A)$,
  source $s$, sink $t$, capacities $u_{ij} \in \mathbb{N}^+$, conflict sets
  $\delta(i, j) \subseteq A$, and the MFPC objective.
* Mixed Integer Linear Programming Model of `arXiv:2503.19685v1`: nodal flow-balance expression
  $\sum_{(j,i) \in A} f_{ji} - \sum_{(i,j) \in A} f_{ij}$ and active-arc conflict constraints.

## Formalization Notes

None in the combinatorial MFPC specification formalized in this module (see `MILP` and
`Benchmarks` for the typographical discrepancies in the printed nodal flow-balance equation and
benchmark density formulas).
-/

public section

namespace Papers.arxiv_2503_19685

open Finset

/-! ### Arcs, capacities, and flow conservation sum identity -/

section Arcs

variable {V : Type*}

/-- The directed arcs of a digraph `G`, represented as ordered vertex pairs `(i, j)` satisfying
`G.Adj i j`. -/
abbrev Arc (G : Digraph V) : Type _ :=
  {p : V × V // G.Adj p.1 p.2}

/-- Construct an arc of `G` from endpoints `i, j` and an adjacency proof `h : G.Adj i j`. -/
def Arc.mk' {G : Digraph V} (i j : V) (h : G.Adj i j) : Arc G :=
  ⟨(i, j), h⟩

/-- The tail (source endpoint) of a directed arc. -/
def Arc.src {G : Digraph V} (a : Arc G) : V :=
  a.1.1

/-- The head (target endpoint) of a directed arc. -/
def Arc.dst {G : Digraph V} (a : Arc G) : V :=
  a.1.2

@[simp, grind =]
theorem Arc.src_mk {G : Digraph V} (p : V × V) (h : G.Adj p.1 p.2) :
    Arc.src (⟨p, h⟩ : Arc G) = p.1 := by
  rfl

@[simp, grind =]
theorem Arc.dst_mk {G : Digraph V} (p : V × V) (h : G.Adj p.1 p.2) :
    Arc.dst (⟨p, h⟩ : Arc G) = p.2 := by
  rfl

@[simp, grind =]
theorem Arc.mk'_coe {G : Digraph V} (i j : V) (h : G.Adj i j) :
    (Arc.mk' i j h : V × V) = (i, j) := by
  rfl

theorem Arc.adj {G : Digraph V} (a : Arc G) : G.Adj a.src a.dst :=
  a.2

/-- Evaluate an integer arrow assignment on `G.AdjHom` at an arc `a : Arc G`. -/
def arcFlow {G : Digraph V} (f : TauCeti.Assignment G.AdjHom ℤ) (a : Arc G) : ℤ :=
  f ⟨a.2⟩

theorem arcFlow_def {G : Digraph V} (f : TauCeti.Assignment G.AdjHom ℤ) (a : Arc G) :
    arcFlow f a = f ⟨a.2⟩ := by
  rfl

@[simp, grind =]
theorem arcFlow_mk {G : Digraph V} (f : TauCeti.Assignment G.AdjHom ℤ) (i j : V)
    (h : G.Adj i j) : arcFlow f ⟨(i, j), h⟩ = f (⟨h⟩ : G.AdjHom i j) := by
  rfl

@[simp, grind =]
theorem arcFlow_zero {G : Digraph V} (a : Arc G) :
    arcFlow (0 : TauCeti.Assignment G.AdjHom ℤ) a = 0 := by
  rfl

@[simp, grind =]
theorem arcFlow_add {G : Digraph V} (f g : TauCeti.Assignment G.AdjHom ℤ) (a : Arc G) :
    arcFlow (f + g) a = arcFlow f a + arcFlow g a := by
  rfl

@[simp, grind =]
theorem arcFlow_neg {G : Digraph V} (f : TauCeti.Assignment G.AdjHom ℤ) (a : Arc G) :
    arcFlow (-f) a = -arcFlow f a := by
  rfl

@[simp, grind =]
theorem arcFlow_sub {G : Digraph V} (f g : TauCeti.Assignment G.AdjHom ℤ) (a : Arc G) :
    arcFlow (f - g) a = arcFlow f a - arcFlow g a := by
  rfl

@[simp, grind =]
theorem arcFlow_mul {G : Digraph V} (f g : TauCeti.Assignment G.AdjHom ℤ) (a : Arc G) :
    arcFlow (f * g) a = arcFlow f a * arcFlow g a := by
  rfl

theorem arcFlow_smul {G : Digraph V} (c : ℤ) (f : TauCeti.Assignment G.AdjHom ℤ) (a : Arc G) :
    arcFlow (c • f) a = c * arcFlow f a := by
  rfl

theorem assignment_ext_arcFlow {G : Digraph V} {f g : TauCeti.Assignment G.AdjHom ℤ}
    (h : ∀ a : Arc G, arcFlow f a = arcFlow g a) : f = g := by
  funext i j e
  exact h ⟨(i, j), e.down⟩

/-- Equivalence between arrow assignments on `G.AdjHom` with values in `R` and functions
`Arc G → R`. -/
def assignmentEquivArcFun (G : Digraph V) (R : Type*) :
    TauCeti.Assignment G.AdjHom R ≃ (Arc G → R) where
  toFun f a := f ⟨a.2⟩
  invFun g _ _ e := g ⟨(_, _), e.down⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem assignmentEquivArcFun_apply {G : Digraph V} {R : Type*}
    (f : TauCeti.Assignment G.AdjHom R) (a : Arc G) :
    assignmentEquivArcFun G R f a = f ⟨a.2⟩ := by
  rfl

@[simp, grind =]
theorem assignmentEquivArcFun_symm_apply {G : Digraph V} {R : Type*}
    (g : Arc G → R) {i j : V} (e : G.AdjHom i j) :
    (assignmentEquivArcFun G R).symm g e = g ⟨(i, j), e.down⟩ := by
  rfl

theorem assignmentEquivArcFun_int_apply {G : Digraph V}
    (f : TauCeti.Assignment G.AdjHom ℤ) (a : Arc G) :
    assignmentEquivArcFun G ℤ f a = arcFlow f a := by
  rfl

@[simp, grind =]
theorem arcFlow_assignmentEquivArcFun_symm {G : Digraph V} (g : Arc G → ℤ) (a : Arc G) :
    arcFlow ((assignmentEquivArcFun G ℤ).symm g) a = g a := by
  rfl

/-- Convert natural-number arc capacities `u : Arc G → ℕ` into an integer-valued arrow assignment
on `G.AdjHom`. -/
def capAssignment {G : Digraph V} (u : Arc G → ℕ) : TauCeti.Assignment G.AdjHom ℤ :=
  fun i j e ↦ (u ⟨(i, j), e.down⟩ : ℤ)

theorem capAssignment_def {G : Digraph V} (u : Arc G → ℕ) {i j : V} (e : G.AdjHom i j) :
    capAssignment u e = (u ⟨(i, j), e.down⟩ : ℤ) := by
  rfl

@[simp, grind =]
theorem capAssignment_apply {G : Digraph V} (u : Arc G → ℕ) {i j : V} (e : G.AdjHom i j) :
    capAssignment u e = (u ⟨(i, j), e.down⟩ : ℤ) := by
  rfl

@[simp, grind =]
theorem arcFlow_capAssignment {G : Digraph V} (u : Arc G → ℕ) (a : Arc G) :
    arcFlow (capAssignment u) a = (u a : ℤ) := by
  rfl

theorem capAssignment_nonneg {G : Digraph V} (u : Arc G → ℕ) :
    0 ≤ capAssignment u :=
  fun _ _ _ ↦ Nat.cast_nonneg _

theorem capAssignment_pos {G : Digraph V} {u : Arc G → ℕ} (hu : ∀ a : Arc G, 0 < u a)
    {i j : V} (e : G.AdjHom i j) : 0 < capAssignment u e :=
  Nat.cast_pos.mpr (hu ⟨(i, j), e.down⟩)

theorem capAssignment_mono {G : Digraph V} {u₁ u₂ : Arc G → ℕ}
    (h : ∀ a : Arc G, u₁ a ≤ u₂ a) : capAssignment u₁ ≤ capAssignment u₂ :=
  fun i j e ↦ Nat.cast_le.mpr (h ⟨(i, j), e.down⟩)

@[simp]
theorem capAssignment_zero {G : Digraph V} :
    capAssignment (fun _ : Arc G ↦ 0) = 0 := by
  rfl

private theorem sigmaAdjHomEquiv_arcFlow {G : Digraph V} (f : TauCeti.Assignment G.AdjHom ℤ)
    (x : Σ v w, G.AdjHom v w) :
    arcFlow f (G.sigmaAdjHomEquiv x) = f x.2.2 := by
  obtain ⟨v, w, ⟨h⟩⟩ := x
  have hcoe : (G.sigmaAdjHomEquiv ⟨v, w, ⟨h⟩⟩ : V × V) = (v, w) :=
    G.sigmaAdjHomEquiv_apply_coe ⟨v, w, ⟨h⟩⟩
  have heq : G.sigmaAdjHomEquiv ⟨v, w, ⟨h⟩⟩ = (⟨(v, w), h⟩ : Arc G) :=
    Subtype.ext hcoe
  rw [heq, arcFlow_mk]

private theorem sum_filter_sigmaAdjHom_eq_filter_arc {G : Digraph V} [Fintype V]
    [DecidableRel G.Adj] (f : TauCeti.Assignment G.AdjHom ℤ) (P : V × V → Prop)
    [DecidablePred P] :
    (∑ x ∈ Finset.univ.filter (fun x : Σ v w, G.AdjHom v w ↦ P (x.1, x.2.1)), f x.2.2) =
      ∑ a ∈ Finset.univ.filter (fun a : Arc G ↦ P a.1), arcFlow f a := by
  refine Finset.sum_bij (fun x _ ↦ G.sigmaAdjHomEquiv x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rwa [G.sigmaAdjHomEquiv_apply_coe]
  · intro x₁ _ x₂ _ hEq
    exact G.sigmaAdjHomEquiv.injective hEq
  · intro a ha
    refine ⟨G.sigmaAdjHomEquiv.symm a, ?_, G.sigmaAdjHomEquiv.apply_symm_apply a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.sigmaAdjHomEquiv_symm_apply]
      at ha ⊢
    exact ha
  · intro x _
    exact (sigmaAdjHomEquiv_arcFlow f x).symm

private theorem sum_incoming_adjHom_eq_filter {G : Digraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (f : TauCeti.Assignment G.AdjHom ℤ) (i : V) :
    (∑ j : V, ∑ e : G.AdjHom j i, f e) =
      ∑ a ∈ Finset.univ.filter (fun a : Arc G ↦ a.1.2 = i), arcFlow f a := by
  rw [← sum_filter_sigmaAdjHom_eq_filter_arc f (fun p ↦ p.2 = i), Finset.sum_filter,
    Fintype.sum_sigma (f := fun x : Σ v : V, Σ w : V, G.AdjHom v w ↦
      if x.2.1 = i then f x.2.2 else 0)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_sigma (f := fun y : Σ w : V, G.AdjHom j w ↦
    if y.1 = i then f y.2 else 0)]
  simp

private theorem sum_outgoing_adjHom_eq_filter {G : Digraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (f : TauCeti.Assignment G.AdjHom ℤ) (i : V) :
    (∑ j : V, ∑ e : G.AdjHom i j, f e) =
      ∑ a ∈ Finset.univ.filter (fun a : Arc G ↦ a.1.1 = i), arcFlow f a := by
  rw [← sum_filter_sigmaAdjHom_eq_filter_arc f (fun p ↦ p.1 = i), Finset.sum_filter,
    Fintype.sum_sigma (f := fun x : Σ v : V, Σ w : V, G.AdjHom v w ↦
      if x.1 = i then f x.2.2 else 0)]
  have h2 : (∑ v : V, ∑ y : Σ w : V, G.AdjHom v w, if v = i then f y.2 else 0) =
      ∑ y : Σ w : V, G.AdjHom i w, if i = i then f y.2 else 0 :=
    Fintype.sum_eq_single i fun v hvi ↦ by simp [hvi]
  rw [h2, Fintype.sum_sigma (f := fun y : Σ w : V, G.AdjHom i w ↦ if i = i then f y.2 else 0)]
  simp

/-- The nodal excess `TauCeti.excessAt f i` equals the total flow on incoming arcs `(j, i) ∈ A`
minus the total flow on outgoing arcs `(i, j) ∈ A`. -/
theorem excessAt_eq_sum_incoming_sub_outgoing {G : Digraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (f : TauCeti.Assignment G.AdjHom ℤ) (i : V) :
    TauCeti.excessAt f i =
      (∑ a ∈ Finset.univ.filter (fun a : Arc G ↦ a.1.2 = i), arcFlow f a) -
        (∑ a ∈ Finset.univ.filter (fun a : Arc G ↦ a.1.1 = i), arcFlow f a) := by
  rw [TauCeti.excessAt_def, sum_incoming_adjHom_eq_filter, sum_outgoing_adjHom_eq_filter]

/-- Cut capacity `TauCeti.arrowSum` expressed as a sum over arcs crossing from `S` to `T`. -/
theorem arrowSum_eq_sum_arcFlow {G : Digraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (f : TauCeti.Assignment G.AdjHom ℤ) (S T : Finset V) :
    TauCeti.arrowSum f S T =
      ∑ a ∈ Finset.univ.filter (fun a : Arc G ↦ a.1.1 ∈ S ∧ a.1.2 ∈ T), arcFlow f a := by
  rw [TauCeti.arrowSum_eq_sum_ite, ← sum_filter_sigmaAdjHom_eq_filter_arc f
    (fun p ↦ p.1 ∈ S ∧ p.2 ∈ T), Finset.sum_filter,
    Fintype.sum_sigma (f := fun x : Σ v : V, Σ w : V, G.AdjHom v w ↦
      if x.1 ∈ S ∧ x.2.1 ∈ T then f x.2.2 else 0)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.sum_sigma (f := fun y : Σ w : V, G.AdjHom v w ↦
    if v ∈ S ∧ y.1 ∈ T then f y.2 else 0)]

end Arcs

/-! ### Conflict constraints and feasible conflict-free flows -/

section ConflictFlow

variable {V : Type*}

/-- An integer arrow assignment `f` is conflict-free with respect to conflict sets
`δ : Arc G → Set (Arc G)` when no arc `a` and conflicting arc `b ∈ δ a` simultaneously carry
strictly positive flow. -/
def IsConflictFree {G : Digraph V} (δ : Arc G → Set (Arc G))
    (f : TauCeti.Assignment G.AdjHom ℤ) : Prop :=
  ∀ ⦃a b : Arc G⦄, b ∈ δ a → ¬(0 < arcFlow f a ∧ 0 < arcFlow f b)

theorem isConflictFree_def {G : Digraph V} (δ : Arc G → Set (Arc G))
    (f : TauCeti.Assignment G.AdjHom ℤ) :
    IsConflictFree δ f ↔ ∀ ⦃a b : Arc G⦄, b ∈ δ a → ¬(0 < arcFlow f a ∧ 0 < arcFlow f b) :=
  Iff.rfl

/-- For a nonnegative assignment `f`, conflict-freeness is equivalent to requiring that for every
conflicting pair `b ∈ δ a`, at least one of `arcFlow f a` and `arcFlow f b` equals zero. -/
theorem isConflictFree_iff_eq_zero_or_eq_zero {G : Digraph V} {δ : Arc G → Set (Arc G)}
    {f : TauCeti.Assignment G.AdjHom ℤ} (hf : 0 ≤ f) :
    IsConflictFree δ f ↔ ∀ ⦃a b : Arc G⦄, b ∈ δ a → arcFlow f a = 0 ∨ arcFlow f b = 0 := by
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ⟨ha, hb⟩ ↦ ?_⟩
  · have ha₀ : 0 ≤ arcFlow f a := hf a.1.1 a.1.2 ⟨a.2⟩
    have hb₀ : 0 ≤ arcFlow f b := hf b.1.1 b.1.2 ⟨b.2⟩
    by_contra hne
    push Not at hne
    exact h hab ⟨lt_of_le_of_ne ha₀ hne.1.symm, lt_of_le_of_ne hb₀ hne.2.symm⟩
  · rcases h hab with ha₀ | hb₀
    · exact ha.ne' ha₀
    · exact hb.ne' hb₀

@[simp]
theorem isConflictFree_zero {G : Digraph V} (δ : Arc G → Set (Arc G)) :
    IsConflictFree δ (0 : TauCeti.Assignment G.AdjHom ℤ) :=
  fun _ _ _ ⟨ha, _⟩ ↦ lt_irrefl 0 ha

@[simp]
theorem isConflictFree_empty {G : Digraph V} (f : TauCeti.Assignment G.AdjHom ℤ) :
    IsConflictFree (fun _ : Arc G ↦ (∅ : Set (Arc G))) f :=
  fun _ _ hab ↦ False.elim hab

theorem isConflictFree_anti {G : Digraph V} {δ₁ δ₂ : Arc G → Set (Arc G)}
    (hδ : ∀ a : Arc G, δ₁ a ⊆ δ₂ a) {f : TauCeti.Assignment G.AdjHom ℤ}
    (hf : IsConflictFree δ₂ f) : IsConflictFree δ₁ f :=
  fun a _ hab ↦ hf (hδ a hab)

/-- If an arc `a` belongs to its own conflict set `δ a`, then any conflict-free assignment gives
nonpositive flow to `a`. -/
theorem IsConflictFree.arcFlow_nonpos_of_mem_self {G : Digraph V} {δ : Arc G → Set (Arc G)}
    {f : TauCeti.Assignment G.AdjHom ℤ} (hf : IsConflictFree δ f) {a : Arc G} (ha : a ∈ δ a) :
    arcFlow f a ≤ 0 := by
  by_contra hpos
  push Not at hpos
  exact hf ha ⟨hpos, hpos⟩

/-- If an arc `a` belongs to its own conflict set `δ a`, then any nonnegative conflict-free
assignment gives zero flow to `a`. -/
theorem IsConflictFree.arcFlow_eq_zero_of_mem_self {G : Digraph V} {δ : Arc G → Set (Arc G)}
    {f : TauCeti.Assignment G.AdjHom ℤ} (hf : IsConflictFree δ f) (hnonneg : 0 ≤ f)
    {a : Arc G} (ha : a ∈ δ a) : arcFlow f a = 0 :=
  le_antisymm (hf.arcFlow_nonpos_of_mem_self ha) (hnonneg a.1.1 a.1.2 ⟨a.2⟩)

/-- A feasible integer $s$–$t$ flow for the Maximum Flow Problem with Conflict Constraints (MFPC)
on a finite digraph `G` with capacities `u : Arc G → ℕ` and conflict sets `δ : Arc G → Set (Arc G)`:
an ordinary integer $s$–$t$ flow bounded by `capAssignment u` whose positive-flow arcs violate no
conflict constraint. -/
@[ext]
structure ConflictFlow (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V) extends
    TauCeti.Flow (capAssignment u) s t where
  /-- Conflicting arcs never simultaneously carry positive flow. -/
  conflictFree : ∀ ⦃a b : Arc G⦄, b ∈ δ a → ¬(0 < arcFlow toFun a ∧ 0 < arcFlow toFun b)

namespace ConflictFlow

section Basic

variable {G : Digraph V} [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
variable {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t : V}

/-- The total $s$–$t$ flow value routed by a conflict-free flow, equal to the sink excess
`TauCeti.excessAt cf.toFun t`. -/
def val (cf : ConflictFlow G u δ s t) : ℤ :=
  cf.toFlow.val

theorem val_def (cf : ConflictFlow G u δ s t) :
    cf.val = cf.toFlow.val := by
  rfl

/-- The value of a conflict-free flow equals its excess at the sink `t`. -/
theorem val_eq_excessAt_sink (cf : ConflictFlow G u δ s t) :
    cf.val = TauCeti.excessAt cf.toFun t := by
  rw [val_def, TauCeti.BoundedFlow.val_def]

theorem isConflictFree (cf : ConflictFlow G u δ s t) :
    IsConflictFree δ cf.toFun :=
  cf.conflictFree

/-- Two conflict-free flows are equal if and only if their underlying arrow assignments agree. -/
theorem ext_toFun {cf₁ cf₂ : ConflictFlow G u δ s t} (h : cf₁.toFun = cf₂.toFun) :
    cf₁ = cf₂ :=
  ConflictFlow.ext h

/-- Two conflict-free flows are equal if and only if they assign the same flow to every arc. -/
theorem ext_arcFlow {cf₁ cf₂ : ConflictFlow G u δ s t}
    (h : ∀ a : Arc G, arcFlow cf₁.toFun a = arcFlow cf₂.toFun a) :
    cf₁ = cf₂ :=
  ConflictFlow.ext (assignment_ext_arcFlow h)

end Basic

/-- The zero flow is always a feasible conflict-free $s$–$t$ flow. -/
def zero (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V) : ConflictFlow G u δ s t where
  toFlow := TauCeti.Flow.zero (capAssignment_nonneg u)
  conflictFree := by
    rw [TauCeti.Flow.zero_toFun]
    exact isConflictFree_zero δ

/-- Every finite network admits at least one feasible conflict-free flow, namely `zero`. -/
instance instInhabited (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V) :
    Inhabited (ConflictFlow G u δ s t) :=
  ⟨zero G u δ s t⟩

section Properties

variable {G : Digraph V} [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
variable {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t : V}

@[simp, grind =]
theorem zero_toFlow : (zero G u δ s t).toFlow = TauCeti.Flow.zero (capAssignment_nonneg u) := by
  rfl

theorem zero_toFun : (zero G u δ s t).toFun = 0 := by
  rw [zero_toFlow, TauCeti.Flow.zero_toFun]

@[simp, grind =]
theorem val_zero : (zero G u δ s t).val = 0 := by
  rw [val_def, zero_toFlow, TauCeti.Flow.val_zero]

theorem toFun_nonneg (cf : ConflictFlow G u δ s t) : 0 ≤ cf.toFun :=
  cf.mem_Icc.1

theorem arcFlow_nonneg (cf : ConflictFlow G u δ s t) (a : Arc G) :
    0 ≤ arcFlow cf.toFun a :=
  cf.toFlow.nonneg ⟨a.2⟩

theorem arcFlow_le_cap (cf : ConflictFlow G u δ s t) (a : Arc G) :
    arcFlow cf.toFun a ≤ (u a : ℤ) :=
  cf.toFlow.le_upper ⟨a.2⟩

theorem arcFlow_eq_zero_or_eq_zero (cf : ConflictFlow G u δ s t) {a b : Arc G} (hab : b ∈ δ a) :
    arcFlow cf.toFun a = 0 ∨ arcFlow cf.toFun b = 0 :=
  (isConflictFree_iff_eq_zero_or_eq_zero cf.toFun_nonneg).1 cf.isConflictFree hab

theorem excessAt_sink (cf : ConflictFlow G u δ s t) :
    TauCeti.excessAt cf.toFun t = cf.val :=
  (val_eq_excessAt_sink cf).symm

theorem excessAt_source (cf : ConflictFlow G u δ s t) :
    TauCeti.excessAt cf.toFun s = -cf.val :=
  cf.toFlow.excessAt_source

theorem conserve_nonterminal (cf : ConflictFlow G u δ s t) (v : V) (hvs : v ≠ s) (hvt : v ≠ t) :
    TauCeti.excessAt cf.toFun v = 0 :=
  cf.conserve v hvs hvt

theorem val_nonneg (cf : ConflictFlow G u δ s t) : 0 ≤ cf.val :=
  cf.toFlow.val_nonneg

theorem val_eq_zero_of_eq (hst : s = t) (cf : ConflictFlow G u δ s t) : cf.val = 0 :=
  cf.toFlow.val_eq_zero_of_eq hst

/-- Weak duality for conflict-free flows: the value of any feasible conflict-free $s$–$t$ flow is
bounded above by the capacity of every $s$–$t$ cut. -/
theorem val_le_cut_arrowSum [DecidableEq V] (cf : ConflictFlow G u δ s t) {S : Finset V}
    (hs : s ∈ S) (ht : t ∉ S) :
    cf.val ≤ TauCeti.arrowSum (capAssignment u) S Sᶜ :=
  cf.toFlow.val_le_arrowSum hs ht

/-- Weakening the conflict sets preserves feasibility and flow value. -/
def ofConflictSubset {δ₁ δ₂ : Arc G → Set (Arc G)} (hδ : ∀ a : Arc G, δ₁ a ⊆ δ₂ a)
    (cf : ConflictFlow G u δ₂ s t) : ConflictFlow G u δ₁ s t where
  toFlow := cf.toFlow
  conflictFree := isConflictFree_anti hδ cf.conflictFree

@[simp, grind =]
theorem ofConflictSubset_toFlow {δ₁ δ₂ : Arc G → Set (Arc G)} (hδ : ∀ a : Arc G, δ₁ a ⊆ δ₂ a)
    (cf : ConflictFlow G u δ₂ s t) : (cf.ofConflictSubset hδ).toFlow = cf.toFlow := by
  rfl

@[simp, grind =]
theorem val_ofConflictSubset {δ₁ δ₂ : Arc G → Set (Arc G)} (hδ : ∀ a : Arc G, δ₁ a ⊆ δ₂ a)
    (cf : ConflictFlow G u δ₂ s t) : (cf.ofConflictSubset hδ).val = cf.val := by
  rfl

/-- Increasing arc capacities preserves feasibility and flow value. -/
def ofCapLe {u₁ u₂ : Arc G → ℕ} (hu : ∀ a : Arc G, u₁ a ≤ u₂ a)
    (cf : ConflictFlow G u₁ δ s t) : ConflictFlow G u₂ δ s t where
  toFun := cf.toFun
  mem_Icc := ⟨cf.mem_Icc.1, cf.mem_Icc.2.trans (capAssignment_mono hu)⟩
  conserve := cf.conserve
  excessAt_sink_nonneg := cf.excessAt_sink_nonneg
  conflictFree := cf.conflictFree

@[simp, grind =]
theorem ofCapLe_toFun {u₁ u₂ : Arc G → ℕ} (hu : ∀ a : Arc G, u₁ a ≤ u₂ a)
    (cf : ConflictFlow G u₁ δ s t) : (cf.ofCapLe hu).toFun = cf.toFun := by
  rfl

@[simp, grind =]
theorem val_ofCapLe {u₁ u₂ : Arc G → ℕ} (hu : ∀ a : Arc G, u₁ a ≤ u₂ a)
    (cf : ConflictFlow G u₁ δ s t) : (cf.ofCapLe hu).val = cf.val := by
  rw [val_eq_excessAt_sink, val_eq_excessAt_sink, ofCapLe_toFun]

/-! ### Optimality and existence of maximum conflict-free flows -/

/-- A conflict-free $s$–$t$ flow is optimal when its value is at least that of every feasible
conflict-free $s$–$t$ flow. -/
def IsOptimal (cf : ConflictFlow G u δ s t) : Prop :=
  ∀ cf' : ConflictFlow G u δ s t, cf'.val ≤ cf.val

theorem isOptimal_def (cf : ConflictFlow G u δ s t) :
    cf.IsOptimal ↔ ∀ cf' : ConflictFlow G u δ s t, cf'.val ≤ cf.val :=
  Iff.rfl

theorem isOptimal_iff {cf : ConflictFlow G u δ s t} :
    cf.IsOptimal ↔ ∀ cf' : ConflictFlow G u δ s t, cf'.val ≤ cf.val :=
  Iff.rfl

theorem IsOptimal.val_eq {cf₁ cf₂ : ConflictFlow G u δ s t}
    (h₁ : cf₁.IsOptimal) (h₂ : cf₂.IsOptimal) : cf₁.val = cf₂.val :=
  le_antisymm (h₂ cf₁) (h₁ cf₂)

theorem isOptimal_of_eq (hst : s = t) (cf : ConflictFlow G u δ s t) : cf.IsOptimal :=
  fun cf' ↦ (cf'.val_eq_zero_of_eq hst).trans_le (cf.val_eq_zero_of_eq hst).ge

end Properties

/-- Unconditional existence of an optimal conflict-free $s$–$t$ flow on every finite network:
the zero flow witnesses feasibility, and strict increase of integer flow values is well-founded by
`TauCeti.Flow.wellFounded_val_lt_int`. -/
theorem exists_isOptimal (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V) :
    ∃ cf : ConflictFlow G u δ s t, cf.IsOptimal := by
  have hwf : WellFounded (fun cf' cf : ConflictFlow G u δ s t ↦ cf.val < cf'.val) :=
    InvImage.wf (fun cf : ConflictFlow G u δ s t ↦ cf.toFlow) TauCeti.Flow.wellFounded_val_lt_int
  obtain ⟨cf, -, hmax⟩ := hwf.has_min Set.univ ⟨zero G u δ s t, Set.mem_univ _⟩
  exact ⟨cf, fun cf' ↦ le_of_not_gt (hmax cf' (Set.mem_univ _))⟩

end ConflictFlow

/-- The optimal objective value of the Maximum Flow Problem with Conflict Constraints (MFPC) on
`(G, u, δ, s, t)`. -/
noncomputable def maxConflictFlowVal (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V) : ℤ :=
  (Classical.choose (ConflictFlow.exists_isOptimal G u δ s t)).val

/-- The optimal conflict-free flow value is always nonnegative. -/
theorem maxConflictFlowVal_nonneg (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V) :
    0 ≤ maxConflictFlowVal G u δ s t := by
  have hle : (ConflictFlow.zero G u δ s t).val ≤ maxConflictFlowVal G u δ s t :=
    (Classical.choose_spec (ConflictFlow.exists_isOptimal G u δ s t)) (ConflictFlow.zero G u δ s t)
  rwa [ConflictFlow.val_zero] at hle

/-- When the source and sink coincide, the optimal conflict-free flow value is zero. -/
@[simp]
theorem maxConflictFlowVal_self (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s : V) :
    maxConflictFlowVal G u δ s s = 0 :=
  (Classical.choose (ConflictFlow.exists_isOptimal G u δ s s)).val_eq_zero_of_eq rfl

/-- With empty conflict sets, conflict-free flows are canonically equivalent to classical
integer $s$–$t$ flows. -/
def conflictFlowEmptyEquivFlow (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (s t : V) :
    ConflictFlow G u (fun _ ↦ ∅) s t ≃ TauCeti.Flow (capAssignment u) s t where
  toFun cf := cf.toFlow
  invFun f := ⟨f, isConflictFree_empty f.toFun⟩
  left_inv _ := rfl
  right_inv _ := rfl

section MaxConflictFlowVal

variable {G : Digraph V} [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
variable {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t : V}

/-- Some optimal conflict-free $s$–$t$ flow attains `maxConflictFlowVal G u δ s t`. -/
theorem exists_isOptimal_val_eq_maxConflictFlowVal :
    ∃ cf : ConflictFlow G u δ s t, cf.IsOptimal ∧ cf.val = maxConflictFlowVal G u δ s t :=
  ⟨Classical.choose (ConflictFlow.exists_isOptimal G u δ s t),
    Classical.choose_spec (ConflictFlow.exists_isOptimal G u δ s t), rfl⟩

/-- Every feasible conflict-free $s$–$t$ flow has value at most `maxConflictFlowVal G u δ s t`. -/
theorem ConflictFlow.val_le_maxConflictFlowVal (cf : ConflictFlow G u δ s t) :
    cf.val ≤ maxConflictFlowVal G u δ s t :=
  (Classical.choose_spec (ConflictFlow.exists_isOptimal G u δ s t)) cf

/-- A conflict-free $s$–$t$ flow is optimal if and only if its value equals
`maxConflictFlowVal G u δ s t`. -/
theorem ConflictFlow.isOptimal_iff_val_eq_maxConflictFlowVal (cf : ConflictFlow G u δ s t) :
    cf.IsOptimal ↔ cf.val = maxConflictFlowVal G u δ s t := by
  obtain ⟨cf₀, hopt₀, hval₀⟩ :=
    exists_isOptimal_val_eq_maxConflictFlowVal (G := G) (u := u) (δ := δ) (s := s) (t := t)
  refine ⟨fun h ↦ hval₀ ▸ h.val_eq hopt₀, fun h cf' ↦ ?_⟩
  rw [h]
  exact cf'.val_le_maxConflictFlowVal

/-! ### Comparison with classical max-flow / min-cut and conflict monotonicity -/

/-- Weak min-cut bound for MFPC: for every $s$–$t$ cut `(S, Sᶜ)`, the maximum conflict-free flow
value is at most the cut capacity `TauCeti.arrowSum (capAssignment u) S Sᶜ`. -/
theorem maxConflictFlowVal_le_cut_arrowSum [DecidableEq V] {S : Finset V}
    (hs : s ∈ S) (ht : t ∉ S) :
    maxConflictFlowVal G u δ s t ≤ TauCeti.arrowSum (capAssignment u) S Sᶜ := by
  obtain ⟨cf, -, hval⟩ :=
    exists_isOptimal_val_eq_maxConflictFlowVal (G := G) (u := u) (δ := δ) (s := s) (t := t)
  rw [← hval]
  exact cf.val_le_cut_arrowSum hs ht

/-- Conflict antitonicity: enlarging conflict sets can only decrease or preserve the maximum
conflict-free flow value. -/
theorem maxConflictFlowVal_anti_conflict {δ₁ δ₂ : Arc G → Set (Arc G)}
    (hδ : ∀ a : Arc G, δ₁ a ⊆ δ₂ a) :
    maxConflictFlowVal G u δ₂ s t ≤ maxConflictFlowVal G u δ₁ s t := by
  obtain ⟨cf, -, hval⟩ :=
    exists_isOptimal_val_eq_maxConflictFlowVal (G := G) (u := u) (δ := δ₂) (s := s) (t := t)
  rw [← hval, ← cf.val_ofConflictSubset hδ]
  exact (cf.ofConflictSubset hδ).val_le_maxConflictFlowVal

/-- Capacity monotonicity: increasing arc capacities can only increase or preserve the maximum
conflict-free flow value. -/
theorem maxConflictFlowVal_mono_cap {u₁ u₂ : Arc G → ℕ} (hu : ∀ a : Arc G, u₁ a ≤ u₂ a) :
    maxConflictFlowVal G u₁ δ s t ≤ maxConflictFlowVal G u₂ δ s t := by
  obtain ⟨cf, -, hval⟩ :=
    exists_isOptimal_val_eq_maxConflictFlowVal (G := G) (u := u₁) (δ := δ) (s := s) (t := t)
  rw [← hval, ← cf.val_ofCapLe hu]
  exact (cf.ofCapLe hu).val_le_maxConflictFlowVal

@[simp, grind =]
theorem conflictFlowEmptyEquivFlow_apply (cf : ConflictFlow G u (fun _ ↦ ∅) s t) :
    conflictFlowEmptyEquivFlow G u s t cf = cf.toFlow := by
  rfl

@[simp, grind =]
theorem conflictFlowEmptyEquivFlow_symm_toFlow (f : TauCeti.Flow (capAssignment u) s t) :
    ((conflictFlowEmptyEquivFlow G u s t).symm f).toFlow = f := by
  rfl

@[simp, grind =]
theorem val_conflictFlowEmptyEquivFlow_symm (f : TauCeti.Flow (capAssignment u) s t) :
    ((conflictFlowEmptyEquivFlow G u s t).symm f).val = f.val := by
  rw [ConflictFlow.val_def, conflictFlowEmptyEquivFlow_symm_toFlow]

@[simp]
theorem isOptimal_conflictFlowEmptyEquivFlow_symm_iff (f : TauCeti.Flow (capAssignment u) s t) :
    ((conflictFlowEmptyEquivFlow G u s t).symm f).IsOptimal ↔ f.IsMaximum := by
  rw [ConflictFlow.isOptimal_iff, TauCeti.Flow.isMaximum_iff]
  refine ⟨fun h g ↦ ?_, fun h cf ↦ ?_⟩
  · simpa only [val_conflictFlowEmptyEquivFlow_symm] using
      h ((conflictFlowEmptyEquivFlow G u s t).symm g)
  · rw [val_conflictFlowEmptyEquivFlow_symm]
    exact h cf.toFlow

/-- A classical maximum flow `f` has value equal to `maxConflictFlowVal G u (fun _ ↦ ∅) s t`. -/
theorem classicalMaxFlow_val_eq_maxConflictFlowVal_empty
    {f : TauCeti.Flow (capAssignment u) s t} (hf : f.IsMaximum) :
    f.val = maxConflictFlowVal G u (fun _ ↦ ∅) s t := by
  have hopt : ((conflictFlowEmptyEquivFlow G u s t).symm f).IsOptimal :=
    (isOptimal_conflictFlowEmptyEquivFlow_symm_iff f).2 hf
  have hval := (ConflictFlow.isOptimal_iff_val_eq_maxConflictFlowVal _).1 hopt
  rwa [val_conflictFlowEmptyEquivFlow_symm] at hval

/-- Adding conflict constraints never increases the maximum flow value beyond any classical
maximum flow `f` on the underlying network. -/
theorem maxConflictFlowVal_le_classicalMaxFlow
    {f : TauCeti.Flow (capAssignment u) s t} (hf : f.IsMaximum) :
    maxConflictFlowVal G u δ s t ≤ f.val := by
  rw [classicalMaxFlow_val_eq_maxConflictFlowVal_empty hf]
  exact maxConflictFlowVal_anti_conflict fun _ ↦ Set.empty_subset _

/-- With empty conflicts and distinct terminals `s ≠ t`, `maxConflictFlowVal` equals the minimum
$s$–$t$ cut capacity by the classical Ford–Fulkerson max-flow/min-cut theorem. -/
theorem exists_cut_eq_maxConflictFlowVal_empty [DecidableEq V] (hst : s ≠ t) :
    ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧
      maxConflictFlowVal G u (fun _ ↦ ∅) s t = TauCeti.arrowSum (capAssignment u) S Sᶜ := by
  obtain ⟨f, S, hs, ht, hfval⟩ :=
    TauCeti.Flow.exists_val_eq_arrowSum (s := s) (t := t) hst (capAssignment_nonneg u)
  have hfmax : f.IsMaximum :=
    (TauCeti.Flow.isMaximum_toBoundedFlow f).1
      (f.toBoundedFlow.isMaximum_of_val_eq_cutBound hs ht (by simpa using hfval))
  refine ⟨S, hs, ht, ?_⟩
  rw [← classicalMaxFlow_val_eq_maxConflictFlowVal_empty hfmax, hfval]

end MaxConflictFlowVal

end ConflictFlow

/-! ### Conflict graph (`SimpleGraph (Arc G)`) and active-arc subnetwork reduction -/

section ConflictGraphAndReduction

variable {V : Type*}

/-- A conflict neighborhood map `δ : Arc G → Set (Arc G)` is symmetric and irreflexive when
`b ∈ δ a ↔ a ∈ δ b` for all arcs `a, b` and no arc conflicts with itself (`a ∉ δ a`). -/
def IsSymmetricIrreflConflict {G : Digraph V} (δ : Arc G → Set (Arc G)) : Prop :=
  (∀ a b : Arc G, b ∈ δ a ↔ a ∈ δ b) ∧ ∀ a : Arc G, a ∉ δ a

theorem isSymmetricIrreflConflict_def {G : Digraph V} (δ : Arc G → Set (Arc G)) :
    IsSymmetricIrreflConflict δ ↔
      (∀ a b : Arc G, b ∈ δ a ↔ a ∈ δ b) ∧ ∀ a : Arc G, a ∉ δ a :=
  Iff.rfl

theorem IsSymmetricIrreflConflict.symm {G : Digraph V} {δ : Arc G → Set (Arc G)}
    (hδ : IsSymmetricIrreflConflict δ) {a b : Arc G} : b ∈ δ a ↔ a ∈ δ b :=
  hδ.1 a b

theorem IsSymmetricIrreflConflict.irrefl {G : Digraph V} {δ : Arc G → Set (Arc G)}
    (hδ : IsSymmetricIrreflConflict δ) (a : Arc G) : a ∉ δ a :=
  hδ.2 a

theorem isSymmetricIrreflConflict_empty (G : Digraph V) :
    IsSymmetricIrreflConflict (fun _ : Arc G ↦ (∅ : Set (Arc G))) :=
  ⟨fun _ _ ↦ Iff.rfl, fun _ h ↦ h⟩

/-- The undirected conflict graph on `Arc G` induced by a symmetric, irreflexive conflict map `δ`,
where two arcs are adjacent precisely when they are in conflict. -/
def conflictSimpleGraph {G : Digraph V} (δ : Arc G → Set (Arc G))
    (hδ : IsSymmetricIrreflConflict δ) : SimpleGraph (Arc G) where
  Adj a b := b ∈ δ a
  symm := ⟨fun _ _ hab ↦ (hδ.symm).1 hab⟩
  loopless := ⟨hδ.irrefl⟩

@[simp, grind =]
theorem conflictSimpleGraph_adj {G : Digraph V} (δ : Arc G → Set (Arc G))
    (hδ : IsSymmetricIrreflConflict δ) (a b : Arc G) :
    (conflictSimpleGraph δ hδ).Adj a b ↔ b ∈ δ a := by
  rfl

/-- Under a symmetric, irreflexive conflict relation `δ`, an assignment `f` is conflict-free if and
only if its positive-flow support `{a : Arc G | 0 < arcFlow f a}` is an independent set in
`conflictSimpleGraph δ hδ`. -/
theorem isConflictFree_iff_isIndepSet_support {G : Digraph V} {δ : Arc G → Set (Arc G)}
    (hδ : IsSymmetricIrreflConflict δ) (f : TauCeti.Assignment G.AdjHom ℤ) :
    IsConflictFree δ f ↔
      (conflictSimpleGraph δ hδ).IsIndepSet {a : Arc G | 0 < arcFlow f a} := by
  rw [IsConflictFree, SimpleGraph.isIndepSet_iff, Set.Pairwise]
  refine ⟨fun h a ha b hb _ hab ↦ h (by simpa using hab) ⟨ha, hb⟩, fun h a b hab ⟨ha, hb⟩ ↦ ?_⟩
  have hne : a ≠ b := by
    rintro rfl
    exact hδ.irrefl a hab
  exact h ha hb hne (by simpa using hab)

/-- A subset `S : Set (Arc G)` of arcs is conflict-free with respect to `δ` when no two arcs in `S`
(including possibly equal arcs if `a ∈ δ a`) lie in conflict. -/
def IsConflictFreeArcSet {G : Digraph V} (δ : Arc G → Set (Arc G)) (S : Set (Arc G)) : Prop :=
  ∀ ⦃a : Arc G⦄, a ∈ S → ∀ ⦃b : Arc G⦄, b ∈ S → b ∉ δ a

theorem isConflictFreeArcSet_def {G : Digraph V} (δ : Arc G → Set (Arc G)) (S : Set (Arc G)) :
    IsConflictFreeArcSet δ S ↔ ∀ ⦃a : Arc G⦄, a ∈ S → ∀ ⦃b : Arc G⦄, b ∈ S → b ∉ δ a :=
  Iff.rfl

@[simp]
theorem isConflictFreeArcSet_empty {G : Digraph V} (δ : Arc G → Set (Arc G)) :
    IsConflictFreeArcSet δ ∅ :=
  fun _ ha ↦ False.elim ha

theorem IsConflictFreeArcSet.subset {G : Digraph V} {δ : Arc G → Set (Arc G)}
    {S T : Set (Arc G)} (hT : IsConflictFreeArcSet δ T) (hST : S ⊆ T) :
    IsConflictFreeArcSet δ S :=
  fun _ ha _ hb ↦ hT (hST ha) (hST hb)

/-- For a symmetric, irreflexive conflict relation `δ`, `IsConflictFreeArcSet δ S` coincides with
`S` being an independent set in `conflictSimpleGraph δ hδ`. -/
theorem isConflictFreeArcSet_iff_isIndepSet {G : Digraph V} {δ : Arc G → Set (Arc G)}
    (hδ : IsSymmetricIrreflConflict δ) (S : Set (Arc G)) :
    IsConflictFreeArcSet δ S ↔ (conflictSimpleGraph δ hδ).IsIndepSet S := by
  rw [IsConflictFreeArcSet, SimpleGraph.isIndepSet_iff, Set.Pairwise]
  refine ⟨fun h a ha b hb _ hab ↦ h ha hb (by simpa using hab), fun h a ha b hb hab ↦ ?_⟩
  have hne : a ≠ b := by
    rintro rfl
    exact hδ.irrefl a hab
  exact h ha hb hne (by simpa using hab)

/-- An assignment `f` is conflict-free if and only if its positive-flow support
`{a : Arc G | 0 < arcFlow f a}` is a conflict-free arc set. -/
theorem isConflictFree_iff_isConflictFreeArcSet_support {G : Digraph V}
    (δ : Arc G → Set (Arc G)) (f : TauCeti.Assignment G.AdjHom ℤ) :
    IsConflictFree δ f ↔ IsConflictFreeArcSet δ {a : Arc G | 0 < arcFlow f a} := by
  rw [IsConflictFree, IsConflictFreeArcSet]
  exact ⟨fun h a ha b hb hab ↦ h hab ⟨ha, hb⟩, fun h a b hab ⟨ha, hb⟩ ↦ h ha hb hab⟩

/-- Masked arc capacities retaining `u a` on arcs in `S` and setting capacities outside `S` to `0`.
Restricting to `maskedCap u S` models routing flow exclusively through the active arc subset `S`. -/
noncomputable def maskedCap {G : Digraph V} (u : Arc G → ℕ) (S : Set (Arc G)) (a : Arc G) : ℕ :=
  @ite _ (a ∈ S) (Classical.dec _) (u a) 0

theorem maskedCap_def {G : Digraph V} (u : Arc G → ℕ) (S : Set (Arc G)) (a : Arc G) :
    maskedCap u S a = @ite _ (a ∈ S) (Classical.dec _) (u a) 0 := by
  rfl

@[simp]
theorem maskedCap_of_mem {G : Digraph V} (u : Arc G → ℕ) {S : Set (Arc G)} {a : Arc G}
    (ha : a ∈ S) : maskedCap u S a = u a := by
  classical
  simp [maskedCap_def, ha]

@[simp]
theorem maskedCap_of_notMem {G : Digraph V} (u : Arc G → ℕ) {S : Set (Arc G)} {a : Arc G}
    (ha : a ∉ S) : maskedCap u S a = 0 := by
  classical
  simp [maskedCap_def, ha]

theorem maskedCap_le {G : Digraph V} (u : Arc G → ℕ) (S : Set (Arc G)) (a : Arc G) :
    maskedCap u S a ≤ u a := by
  classical
  rw [maskedCap_def]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

@[simp]
theorem maskedCap_univ {G : Digraph V} (u : Arc G → ℕ) :
    maskedCap u Set.univ = u := by
  funext a
  simp

@[simp]
theorem maskedCap_empty {G : Digraph V} (u : Arc G → ℕ) :
    maskedCap u ∅ = fun _ ↦ 0 := by
  funext a
  simp

section MaskedFlowReduction

variable {G : Digraph V} [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
variable {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t : V}

/-- Every classical flow on `maskedCap u S` has positive-flow support contained in `S`. -/
theorem mem_of_pos_arcFlow_maskedCap {S : Set (Arc G)}
    (f : TauCeti.Flow (capAssignment (maskedCap u S)) s t) {a : Arc G}
    (ha : 0 < arcFlow f.toFun a) : a ∈ S := by
  by_contra hnot
  have hle : arcFlow f.toFun a ≤ (maskedCap u S a : ℤ) := f.le_upper ⟨a.2⟩
  rw [maskedCap_of_notMem u hnot, Nat.cast_zero] at hle
  exact ha.not_ge hle

/-- If `S` is a conflict-free arc set, every classical flow on `maskedCap u S` satisfies the
conflict constraints `IsConflictFree δ`. -/
theorem isConflictFree_of_flow_maskedCap {S : Set (Arc G)} (hS : IsConflictFreeArcSet δ S)
    (f : TauCeti.Flow (capAssignment (maskedCap u S)) s t) :
    IsConflictFree δ f.toFun :=
  fun _ _ hab ⟨ha, hb⟩ ↦
    hS (mem_of_pos_arcFlow_maskedCap f ha) (mem_of_pos_arcFlow_maskedCap f hb) hab

/-- Lift any classical flow on `maskedCap u S` for a conflict-free arc set `S` to a feasible
`ConflictFlow G u δ s t` with identical arrow assignment and flow value. -/
def ConflictFlow.ofMaskedFlow {S : Set (Arc G)} (hS : IsConflictFreeArcSet δ S)
    (f : TauCeti.Flow (capAssignment (maskedCap u S)) s t) :
    ConflictFlow G u δ s t where
  toFun := f.toFun
  mem_Icc := ⟨f.mem_Icc.1, f.mem_Icc.2.trans (capAssignment_mono (maskedCap_le u S))⟩
  conserve := f.conserve
  excessAt_sink_nonneg := f.excessAt_sink_nonneg
  conflictFree := isConflictFree_of_flow_maskedCap hS f

@[simp, grind =]
theorem ConflictFlow.ofMaskedFlow_toFun {S : Set (Arc G)} (hS : IsConflictFreeArcSet δ S)
    (f : TauCeti.Flow (capAssignment (maskedCap u S)) s t) :
    (ConflictFlow.ofMaskedFlow hS f).toFun = f.toFun := by
  rfl

@[simp, grind =]
theorem ConflictFlow.val_ofMaskedFlow {S : Set (Arc G)} (hS : IsConflictFreeArcSet δ S)
    (f : TauCeti.Flow (capAssignment (maskedCap u S)) s t) :
    (ConflictFlow.ofMaskedFlow hS f).val = f.val := by
  rw [ConflictFlow.val_eq_excessAt_sink, ConflictFlow.ofMaskedFlow_toFun,
    TauCeti.BoundedFlow.val_def]

/-- Every classical flow on `maskedCap u S` for a conflict-free arc set `S` has value at most
`maxConflictFlowVal G u δ s t`. -/
theorem flow_maskedCap_val_le_maxConflictFlowVal {S : Set (Arc G)} (hS : IsConflictFreeArcSet δ S)
    (f : TauCeti.Flow (capAssignment (maskedCap u S)) s t) :
    f.val ≤ maxConflictFlowVal G u δ s t := by
  rw [← ConflictFlow.val_ofMaskedFlow hS f]
  exact (ConflictFlow.ofMaskedFlow hS f).val_le_maxConflictFlowVal

/-- The positive-flow support `{a : Arc G | 0 < arcFlow cf.toFun a}` of a feasible conflict-free
flow. -/
def ConflictFlow.support (cf : ConflictFlow G u δ s t) : Set (Arc G) :=
  {a : Arc G | 0 < arcFlow cf.toFun a}

@[simp, grind =]
theorem ConflictFlow.mem_support_iff (cf : ConflictFlow G u δ s t) (a : Arc G) :
    a ∈ cf.support ↔ 0 < arcFlow cf.toFun a :=
  Iff.rfl

theorem ConflictFlow.isConflictFreeArcSet_support (cf : ConflictFlow G u δ s t) :
    IsConflictFreeArcSet δ cf.support :=
  (isConflictFree_iff_isConflictFreeArcSet_support δ cf.toFun).1 cf.isConflictFree

/-- Restrict a conflict-free flow `cf` to a classical flow on `maskedCap u S` whenever `S` contains
`cf.support`. -/
def ConflictFlow.toMaskedFlow (cf : ConflictFlow G u δ s t) {S : Set (Arc G)}
    (hsupp : cf.support ⊆ S) :
    TauCeti.Flow (capAssignment (maskedCap u S)) s t where
  toFun := cf.toFun
  mem_Icc := ⟨cf.mem_Icc.1, fun i j e ↦ by
    let a : Arc G := ⟨(i, j), e.down⟩
    by_cases ha : a ∈ S
    · have hcap : capAssignment (maskedCap u S) e = (u a : ℤ) := by
        rw [capAssignment_apply, maskedCap_of_mem u ha]
      rw [hcap]
      exact cf.arcFlow_le_cap a
    · have hcap : capAssignment (maskedCap u S) e = 0 := by
        rw [capAssignment_apply, maskedCap_of_notMem u ha, Nat.cast_zero]
      rw [hcap]
      exact le_of_not_gt fun hpos ↦ ha (hsupp ((cf.mem_support_iff a).2 hpos))⟩
  conserve := cf.conserve
  excessAt_sink_nonneg := cf.excessAt_sink_nonneg

@[simp, grind =]
theorem ConflictFlow.toMaskedFlow_toFun (cf : ConflictFlow G u δ s t) {S : Set (Arc G)}
    (hsupp : cf.support ⊆ S) : (cf.toMaskedFlow hsupp).toFun = cf.toFun := by
  rfl

@[simp, grind =]
theorem ConflictFlow.val_toMaskedFlow (cf : ConflictFlow G u δ s t) {S : Set (Arc G)}
    (hsupp : cf.support ⊆ S) : (cf.toMaskedFlow hsupp).val = cf.val := by
  rw [TauCeti.BoundedFlow.val_def, ConflictFlow.toMaskedFlow_toFun,
    ConflictFlow.val_eq_excessAt_sink]

/-- Active-arc subnetwork characterization of MFPC: `maxConflictFlowVal G u δ s t` is attained as
the classical maximum flow value on `maskedCap u S` for some conflict-free arc subset `S`
(specifically, the positive-flow support of an optimal conflict-free flow). -/
theorem exists_conflictFreeArcSet_classicalMaxFlow_eq_maxConflictFlowVal :
    ∃ S : Set (Arc G), IsConflictFreeArcSet δ S ∧
      ∃ f : TauCeti.Flow (capAssignment (maskedCap u S)) s t,
        f.IsMaximum ∧ f.val = maxConflictFlowVal G u δ s t := by
  obtain ⟨cf, -, hval⟩ :=
    exists_isOptimal_val_eq_maxConflictFlowVal (G := G) (u := u) (δ := δ) (s := s) (t := t)
  refine ⟨cf.support, cf.isConflictFreeArcSet_support, cf.toMaskedFlow Set.Subset.rfl, ?_, ?_⟩
  · rw [TauCeti.Flow.isMaximum_iff]
    intro g
    rw [cf.val_toMaskedFlow Set.Subset.rfl, hval]
    exact flow_maskedCap_val_le_maxConflictFlowVal cf.isConflictFreeArcSet_support g
  · rw [cf.val_toMaskedFlow Set.Subset.rfl, hval]

end MaskedFlowReduction

end ConflictGraphAndReduction

end Papers.arxiv_2503_19685

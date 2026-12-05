module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anubhav Dhar, Ashlesha Hota, Palash Dey,
   Sudeshna Kolay, "Minimizing Envy and Maximizing Happiness in Graphical House Allocation",
   arXiv:2505.00296, https://arxiv.org/abs/2505.00296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graphical House Allocation: Core Definitions and Encoded Instances

This module formalizes the mathematical model of Graphical House Allocation from Section 4
(`preliminaries.tex`) and Section 6 (`exact.tex`) of Dhar–Hota–Dey–Kolay (arXiv:2505.00296):

* House allocations (`IsAllocation`), local envy sets (`envySet`), envious and happy agents
  (`IsEnvious`, `IsHappy`), total envy (`envy`), total happiness (`happiness`), dummy houses
  (`IsDummyHouse`), and the two optimization objectives **OHAAN** (`IsMinEnvy`) and **OHHAAN**
  (`IsOptimallyHappy`).
* Annotated Graphical House Allocation (**OHAANR**): feasibility constraints and angry agents
  (`IsFeasibleAllocation`, `IsAnnotatedEnvious`, `annotatedEnvy`, `IsAnnotatedMinEnvy`,
  `IsAnnotatedOptimallyHappy`).
* Graph-class predicates: complete bipartite graphs (`IsCompleteBipartite`), split graphs
  (`IsSplitGraph`), and `f`-balanced-separable graph classes (`IsBalancedSeparator`,
  `IsBalancedSeparable`).
* Canonical binary/unary-encoded computational carriers (`GHAInstance`, `encGHAInstance`,
  `OHAANDecisionInstance`, `encOHAANDecision`, `OHAAN`, `AnnotatedGHAInstance`,
  `encAnnotatedGHAInstance`) for Turing-machine complexity statements.
-/

public section

namespace Papers.arxiv_2505_00296

open Turing.MultiTapeTM

/-! ## Helper Lemma for Flat Row-Major Matrix Access -/

/-- Element `(i, j)` of a flat row-major list obtained by `l.flatMap f` when every row `f a`
has constant length `k`. -/
theorem getElem_flatMap_const_len {α β : Type*} {l : List α} {f : α → List β} {k : ℕ}
    (hlen : ∀ a ∈ l, (f a).length = k) {i j : ℕ} (hi : i < l.length) (hj : j < k) :
    (l.flatMap f)[i * k + j]'(by
      have hfl : (l.flatMap f).length = l.length * k := by
        rw [List.length_flatMap]
        have : (l.map fun a => (f a).length) = List.replicate l.length k :=
          List.eq_replicate_iff.mpr ⟨by simp, fun x hx => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
            exact hlen a ha⟩
        rw [this, List.sum_replicate, smul_eq_mul]
      rw [hfl]
      have : (i + 1) * k ≤ l.length * k := Nat.mul_le_mul_right k hi
      nlinarith) = (f l[i])[j]'(by rw [hlen l[i] (List.getElem_mem hi)]; exact hj) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hlen a (List.mem_cons_self ..)]; exact hj)]
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have ha : (f a).length = k := hlen a (List.mem_cons_self ..)
      have hge : (f a).length ≤ (i + 1) * k + j := by rw [ha]; nlinarith
      rw [List.getElem_append_right hge]
      have hsub : (i + 1) * k + j - (f a).length = i * k + j := by
        rw [ha, Nat.add_mul, Nat.one_mul]; omega
      simp_rw [hsub]
      exact ih (fun b hb => hlen b (List.mem_cons_of_mem a hb)) (Nat.lt_of_succ_lt_succ hi)

/-! ## Pure Mathematical Definitions (Section 4) -/

section PureModel

/-- A house allocation assigns each agent a distinct house (an injective function `A → H`). -/
@[expose] def IsAllocation {A H : Type*} (φ : A → H) : Prop :=
  Function.Injective φ

/-- The set of neighbors of agent `a` in `G` whom `a` envies under allocation `φ`:
`E_A^φ(a) = { a' ∈ N_G(a) | φ(a) ∉ P_a ∧ φ(a') ∈ P_a }`. -/
@[expose] def envySet {A H : Type*} [Fintype A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H)
    (φ : A → H) (a : A) : Finset A :=
  Finset.univ.filter fun a' => G.Adj a a' ∧ φ a ∉ P a ∧ φ a' ∈ P a

/-- Agent `a` is envious under allocation `φ` iff `envySet G P φ a` is nonempty. -/
@[expose] def IsEnvious {A H : Type*} [Fintype A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H)
    (φ : A → H) (a : A) : Prop :=
  (envySet G P φ a).Nonempty

instance instDecidableIsEnvious {A H : Type*} [Fintype A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (φ : A → H) (a : A) :
    Decidable (IsEnvious G P φ a) :=
  inferInstanceAs (Decidable (envySet G P φ a).Nonempty)

theorem isEnvious_iff {A H : Type*} [Fintype A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H)
    (φ : A → H) (a : A) :
    IsEnvious G P φ a ↔ φ a ∉ P a ∧ ∃ a' : A, G.Adj a a' ∧ φ a' ∈ P a := by
  simp only [IsEnvious, envySet, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a', hadj, hna, ha'⟩ => ⟨hna, a', hadj, ha'⟩,
    fun ⟨hna, a', hadj, ha'⟩ => ⟨a', hadj, hna, ha'⟩⟩

/-- Agent `a` is happy under allocation `φ` iff `φ(a) ∈ P_a`. -/
@[expose] def IsHappy {A H : Type*} (P : A → Finset H) (φ : A → H) (a : A) : Prop :=
  φ a ∈ P a

instance instDecidableIsHappy {A H : Type*} [DecidableEq H]
    (P : A → Finset H) (φ : A → H) (a : A) : Decidable (IsHappy P φ a) :=
  inferInstanceAs (Decidable (φ a ∈ P a))

/-- The total envy of an allocation `φ`: the number of envious agents. -/
@[expose] def envy {A H : Type*} [Fintype A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (φ : A → H) : ℕ :=
  (Finset.univ.filter fun a => IsEnvious G P φ a).card

/-- The total happiness of an allocation `φ`: the number of happy agents. -/
@[expose] def happiness {A H : Type*} [Fintype A] [DecidableEq H]
    (P : A → Finset H) (φ : A → H) : ℕ :=
  (Finset.univ.filter fun a => IsHappy P φ a).card

/-- A house `h` is a dummy house iff no agent prefers it. -/
@[expose] def IsDummyHouse {A H : Type*} (P : A → Finset H) (h : H) : Prop :=
  ∀ a : A, h ∉ P a

/-- Maximum preference-set size `d = max_{a ∈ A} |P_a|`. -/
@[expose] def maxPrefSize {A H : Type*} [Fintype A] (P : A → Finset H) : ℕ :=
  Finset.univ.sup fun a => (P a).card

/-- An allocation `φ` is zero-envy iff no agent is envious. -/
@[expose] def IsZeroEnvy {A H : Type*} [Fintype A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (φ : A → H) : Prop :=
  ∀ a : A, envySet G P φ a = ∅

/-- `φ` is an optimal solution to **OHAAN**: an allocation minimizing total envy. -/
@[expose] def IsMinEnvy {A H : Type*} [Fintype A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (φ : A → H) : Prop :=
  IsAllocation φ ∧ ∀ ψ : A → H, IsAllocation ψ → envy G P φ ≤ envy G P ψ

/-- `φ` is an optimal solution to **OHHAAN**: a minimum-envy allocation maximizing happiness
among all minimum-envy allocations. -/
@[expose] def IsOptimallyHappy {A H : Type*} [Fintype A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (φ : A → H) : Prop :=
  IsMinEnvy G P φ ∧ ∀ ψ : A → H, IsMinEnvy G P ψ → happiness P ψ ≤ happiness P φ

theorem envy_le_card {A H : Type*} [Fintype A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (φ : A → H) :
    envy G P φ ≤ Fintype.card A :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

theorem happiness_le_card {A H : Type*} [Fintype A] [DecidableEq H]
    (P : A → Finset H) (φ : A → H) : happiness P φ ≤ Fintype.card A :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

theorem not_isEnvious_of_isHappy {A H : Type*} [Fintype A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (φ : A → H)
    {a : A} (h : IsHappy P φ a) : ¬ IsEnvious G P φ a := by
  rw [isEnvious_iff]
  exact fun ⟨hna, _⟩ => hna h

theorem isZeroEnvy_iff_envy_eq_zero {A H : Type*} [Fintype A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (φ : A → H) :
    IsZeroEnvy G P φ ↔ envy G P φ = 0 := by
  rw [IsZeroEnvy, envy, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, IsEnvious, Finset.not_nonempty_iff_eq_empty]

/-! ### Annotated Graphical House Allocation (OHAANR, Section 6.2) -/

/-- A feasible allocation respects the per-agent feasibility sets `F_a`. -/
@[expose] def IsFeasibleAllocation {A H : Type*} (F : A → Finset H) (φ : A → H) : Prop :=
  IsAllocation φ ∧ ∀ a : A, φ a ∈ F a

/-- Under annotated envy with angry set `B`, an agent `a` is envious iff `φ(a) ∉ P_a` and
either `a ∈ B` (angry) or some neighbor `a'` of `a` receives a house in `P_a`. -/
@[expose] def IsAnnotatedEnvious {A H : Type*} (G : SimpleGraph A) (P : A → Finset H)
    (B : Finset A) (φ : A → H) (a : A) : Prop :=
  φ a ∉ P a ∧ (a ∈ B ∨ ∃ a' : A, G.Adj a a' ∧ φ a' ∈ P a)

instance instDecidableIsAnnotatedEnvious {A H : Type*} [Fintype A] [DecidableEq A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (B : Finset A)
    (φ : A → H) (a : A) : Decidable (IsAnnotatedEnvious G P B φ a) :=
  inferInstanceAs (Decidable (φ a ∉ P a ∧ (a ∈ B ∨ ∃ a' : A, G.Adj a a' ∧ φ a' ∈ P a)))

/-- Total annotated envy: number of agents envious under `IsAnnotatedEnvious`. -/
@[expose] def annotatedEnvy {A H : Type*} [Fintype A] [DecidableEq A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (B : Finset A)
    (φ : A → H) : ℕ :=
  (Finset.univ.filter fun a => IsAnnotatedEnvious G P B φ a).card

/-- `φ` solves **OHAANR**: a feasible allocation minimizing annotated envy. -/
@[expose] def IsAnnotatedMinEnvy {A H : Type*} [Fintype A] [DecidableEq A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (F : A → Finset H)
    (B : Finset A) (φ : A → H) : Prop :=
  IsFeasibleAllocation F φ ∧
    ∀ ψ : A → H, IsFeasibleAllocation F ψ → annotatedEnvy G P B φ ≤ annotatedEnvy G P B ψ

/-- `φ` solves **OHAANR-H**: an annotated minimum-envy allocation maximizing happiness. -/
@[expose] def IsAnnotatedOptimallyHappy {A H : Type*} [Fintype A] [DecidableEq A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (F : A → Finset H)
    (B : Finset A) (φ : A → H) : Prop :=
  IsAnnotatedMinEnvy G P F B φ ∧
    ∀ ψ : A → H, IsAnnotatedMinEnvy G P F B ψ → happiness P ψ ≤ happiness P φ

theorem envySet_eq_filter {A H : Type*} [Fintype A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (φ : A → H) (a : A) :
    envySet G P φ a = Finset.univ.filter fun a' => G.Adj a a' ∧ φ a ∉ P a ∧ φ a' ∈ P a :=
  rfl

theorem isHappy_iff {A H : Type*} (P : A → Finset H) (φ : A → H) (a : A) :
    IsHappy P φ a ↔ φ a ∈ P a :=
  Iff.rfl

theorem envy_eq_card {A H : Type*} [Fintype A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (φ : A → H) :
    envy G P φ = (Finset.univ.filter fun a => IsEnvious G P φ a).card :=
  rfl

theorem happiness_eq_card {A H : Type*} [Fintype A] [DecidableEq H]
    (P : A → Finset H) (φ : A → H) :
    happiness P φ = (Finset.univ.filter fun a => IsHappy P φ a).card :=
  rfl

theorem isAnnotatedEnvious_iff {A H : Type*} (G : SimpleGraph A) (P : A → Finset H)
    (B : Finset A) (φ : A → H) (a : A) :
    IsAnnotatedEnvious G P B φ a ↔ φ a ∉ P a ∧ (a ∈ B ∨ ∃ a' : A, G.Adj a a' ∧ φ a' ∈ P a) :=
  Iff.rfl

theorem annotatedEnvy_eq_card {A H : Type*} [Fintype A] [DecidableEq A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (B : Finset A)
    (φ : A → H) :
    annotatedEnvy G P B φ = (Finset.univ.filter fun a => IsAnnotatedEnvious G P B φ a).card :=
  rfl

/-- Remark (Section 6.2, `exact.tex:124`): when `B = ∅` and `F_a = H` for all `a`,
**OHAANR** coincides identically with **OHAAN**. -/
theorem annotatedEnvy_empty_eq_envy {A H : Type*} [Fintype A] [DecidableEq A] [DecidableEq H]
    (G : SimpleGraph A) [DecidableRel G.Adj] (P : A → Finset H) (φ : A → H) :
    annotatedEnvy G P ∅ φ = envy G P φ := by
  unfold annotatedEnvy envy
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsAnnotatedEnvious,
    Finset.notMem_empty, false_or, isEnvious_iff]

theorem isAnnotatedMinEnvy_univ_empty_iff {A H : Type*} [Fintype A] [Fintype H]
    [DecidableEq A] [DecidableEq H] (G : SimpleGraph A) [DecidableRel G.Adj]
    (P : A → Finset H) (φ : A → H) :
    IsAnnotatedMinEnvy G P (fun _ => Finset.univ) ∅ φ ↔ IsMinEnvy G P φ := by
  simp only [IsAnnotatedMinEnvy, IsFeasibleAllocation, Finset.mem_univ, implies_true, and_true,
    annotatedEnvy_empty_eq_envy, IsMinEnvy]

theorem isAnnotatedOptimallyHappy_univ_empty_iff {A H : Type*} [Fintype A] [Fintype H]
    [DecidableEq A] [DecidableEq H] (G : SimpleGraph A) [DecidableRel G.Adj]
    (P : A → Finset H) (φ : A → H) :
    IsAnnotatedOptimallyHappy G P (fun _ => Finset.univ) ∅ φ ↔ IsOptimallyHappy G P φ := by
  simp only [IsAnnotatedOptimallyHappy, isAnnotatedMinEnvy_univ_empty_iff, IsOptimallyHappy]

end PureModel

/-! ## Graph Class Predicates -/

section GraphClasses

/-- A simple graph `G` is a complete bipartite graph with bipartition `(L, R)` iff `L` and `R`
partition the vertex set and adjacency holds precisely between `L` and `R`. -/
@[expose] def IsCompleteBipartiteWith {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L R : Finset V) : Prop :=
  Disjoint L R ∧ L ∪ R = Finset.univ ∧
    ∀ u v : V, G.Adj u v ↔ (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L)

/-- A simple graph `G` is a complete bipartite graph iff it admits a complete bipartition. -/
@[expose] def IsCompleteBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∃ L R : Finset V, IsCompleteBipartiteWith G L R

/-- A simple graph `G` is a split graph iff its vertex set can be partitioned into a clique `C`
and an independent set `I`. -/
@[expose] def IsSplitGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∃ C I : Finset V, Disjoint C I ∧ C ∪ I = Finset.univ ∧
    G.IsClique (C : Set V) ∧ G.IsIndepSet (I : Set V)

/-- A triple `(S, V₁, V₂)` is a `k`-balanced separator of `G` (Section 6.2, `exact.tex:107`):
`S, V₁, V₂` partition the vertex set, `|S| ≤ k`, `|V₁|, |V₂| ≤ 2n/3`, and no edge joins
`V₁` to `V₂`. -/
@[expose] def IsBalancedSeparator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (S V₁ V₂ : Finset V) : Prop :=
  Disjoint S V₁ ∧ Disjoint S V₂ ∧ Disjoint V₁ V₂ ∧
    S ∪ V₁ ∪ V₂ = Finset.univ ∧
    S.card ≤ k ∧
    3 * V₁.card ≤ 2 * Fintype.card V ∧
    3 * V₂.card ≤ 2 * Fintype.card V ∧
    ∀ u ∈ V₁, ∀ v ∈ V₂, ¬ G.Adj u v

/-- A hereditary class of finite simple graphs is `f`-balanced-separable (`exact.tex:107`) if it
is closed under isomorphism and induced subgraphs, and every `n`-vertex graph in the class
admits a balanced separator of size at most `f(n)`. -/
@[expose] def IsBalancedSeparable (GClass : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop)
    (f : ℕ → ℕ) : Prop :=
  (∀ {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
    GClass G → (∃ e : Fin m ↪ Fin n, ∀ u v, H.Adj u v ↔ G.Adj (e u) (e v)) → GClass H) ∧
  (∀ {n : ℕ} (G : SimpleGraph (Fin n)), GClass G →
    ∃ S V₁ V₂ : Finset (Fin n), IsBalancedSeparator G (f n) S V₁ V₂)

end GraphClasses

/-! ## Canonical Encoded Computational Carriers -/

/-- A finite Graphical House Allocation instance `(A, H, G_A, (P_a)_{a ∈ A})` with
`A = Fin numAgents` and `H = Fin numHouses`. -/
structure GHAInstance where
  /-- Number of agents `n = |A|`. -/
  numAgents : ℕ
  /-- Number of houses `m = |H|`. -/
  numHouses : ℕ
  /-- Adjacency matrix of the agent graph `G_A`. -/
  adj : Fin numAgents → Fin numAgents → Bool
  /-- Symmetry of `adj`. -/
  adj_symm : ∀ u v, adj u v = adj v u
  /-- Irreflexivity (looplessness) of `adj`. -/
  adj_loopless : ∀ u, adj u u = false
  /-- Extensional preference matrix: `pref a h = true` iff `h ∈ P_a`. -/
  pref : Fin numAgents → Fin numHouses → Bool

namespace GHAInstance

/-- The Mathlib `SimpleGraph` on `Fin x.numAgents` associated with `x`. -/
@[expose] def graph (x : GHAInstance) : SimpleGraph (Fin x.numAgents) where
  Adj u v := x.adj u v = true
  symm := ⟨fun u v h => by rw [x.adj_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [x.adj_loopless] at h; exact Bool.false_ne_true h⟩

instance instDecidableRelGraphAdj (x : GHAInstance) : DecidableRel x.graph.Adj :=
  fun u v => inferInstanceAs (Decidable (x.adj u v = true))

/-- The preferred house set `P_a ⊆ Fin x.numHouses` for agent `a`. -/
@[expose] def prefs (x : GHAInstance) (a : Fin x.numAgents) : Finset (Fin x.numHouses) :=
  Finset.univ.filter fun h => x.pref a h = true

@[simp]
theorem mem_prefs_iff (x : GHAInstance) (a : Fin x.numAgents) (h : Fin x.numHouses) :
    h ∈ x.prefs a ↔ x.pref a h = true := by
  simp [prefs]

/-- Number of edges `|E_A|` of the agent graph. -/
@[expose] noncomputable def numEdges (x : GHAInstance) : ℕ :=
  x.graph.edgeFinset.card

/-- Row-major flat bit-vector of the `n × n` adjacency matrix. -/
@[expose] def adjBits (x : GHAInstance) : List Bool :=
  (List.finRange x.numAgents).flatMap fun u =>
    (List.finRange x.numAgents).map fun v => x.adj u v

/-- Row-major flat bit-vector of the `n × m` preference matrix. -/
@[expose] def prefBits (x : GHAInstance) : List Bool :=
  (List.finRange x.numAgents).flatMap fun a =>
    (List.finRange x.numHouses).map fun h => x.pref a h

@[simp]
theorem length_adjBits (x : GHAInstance) : x.adjBits.length = x.numAgents * x.numAgents := by
  simp [adjBits, List.length_flatMap]

@[simp]
theorem length_prefBits (x : GHAInstance) : x.prefBits.length = x.numAgents * x.numHouses := by
  simp [prefBits, List.length_flatMap]

theorem getElem_adjBits (x : GHAInstance) (u v : Fin x.numAgents) :
    x.adjBits[u.val * x.numAgents + v.val]'(by
      rw [length_adjBits]
      have h1 : (u.val + 1) * x.numAgents ≤ x.numAgents * x.numAgents :=
        Nat.mul_le_mul_right _ u.isLt
      nlinarith [v.isLt]) = x.adj u v := by
  have hlen : ∀ a ∈ List.finRange x.numAgents,
      ((List.finRange x.numAgents).map fun b => x.adj a b).length = x.numAgents := by
    intro a _; simp
  have hflat := getElem_flatMap_const_len (l := List.finRange x.numAgents)
    (f := fun a => (List.finRange x.numAgents).map fun b => x.adj a b)
    (k := x.numAgents) hlen (i := u.val) (j := v.val) (by simp) v.isLt
  simpa [adjBits] using hflat

theorem getElem_prefBits (x : GHAInstance) (a : Fin x.numAgents) (h : Fin x.numHouses) :
    x.prefBits[a.val * x.numHouses + h.val]'(by
      rw [length_prefBits]
      have h1 : (a.val + 1) * x.numHouses ≤ x.numAgents * x.numHouses :=
        Nat.mul_le_mul_right _ a.isLt
      nlinarith [h.isLt]) = x.pref a h := by
  have hlen : ∀ u ∈ List.finRange x.numAgents,
      ((List.finRange x.numHouses).map fun v => x.pref u v).length = x.numHouses := by
    intro u _; simp
  have hflat := getElem_flatMap_const_len (l := List.finRange x.numAgents)
    (f := fun u => (List.finRange x.numHouses).map fun v => x.pref u v)
    (k := x.numHouses) hlen (i := a.val) (j := h.val) (by simp) h.isLt
  simpa [prefBits] using hflat

theorem getD_adjBits (x : GHAInstance) (u v : Fin x.numAgents) :
    x.adjBits.getD (u.val * x.numAgents + v.val) false = x.adj u v := by
  have hlt : u.val * x.numAgents + v.val < x.adjBits.length := by
    rw [length_adjBits]
    have h1 : (u.val + 1) * x.numAgents ≤ x.numAgents * x.numAgents :=
      Nat.mul_le_mul_right _ u.isLt
    nlinarith [v.isLt]
  rw [List.getD_eq_getElem _ _ hlt, getElem_adjBits]

theorem getD_prefBits (x : GHAInstance) (a : Fin x.numAgents) (h : Fin x.numHouses) :
    x.prefBits.getD (a.val * x.numHouses + h.val) false = x.pref a h := by
  have hlt : a.val * x.numHouses + h.val < x.prefBits.length := by
    rw [length_prefBits]
    have h1 : (a.val + 1) * x.numHouses ≤ x.numAgents * x.numHouses :=
      Nat.mul_le_mul_right _ a.isLt
    nlinarith [h.isLt]
  rw [List.getD_eq_getElem _ _ hlt, getElem_prefBits]

/-- Raw unbundled tuple `((n, m), (adjBits, prefBits))` for polynomial-time manipulation. -/
abbrev RawGHA := (ℕ × ℕ) × (List Bool × List Bool)

/-- Encoding of `RawGHA`: unary `n, m` and flat boolean matrices `adjBits, prefBits`. -/
@[expose] def encRawGHA : RawGHA ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encBits encBits)

/-- Forgetful map from `GHAInstance` to `RawGHA`. -/
@[expose] def toRaw (x : GHAInstance) : RawGHA :=
  ((x.numAgents, x.numHouses), (x.adjBits, x.prefBits))

theorem toRaw_injective : Function.Injective toRaw := by
  intro x y h
  simp only [toRaw, Prod.mk.injEq] at h
  obtain ⟨⟨hn, hm⟩, hadj, hpref⟩ := h
  cases x with | mk nx mx ax asx alx px =>
  cases y with | mk ny my ay asy aly py =>
  dsimp only at hn hm hadj hpref
  subst hn; subst hm
  have hax : ax = ay := by
    funext u v
    have hu := getD_adjBits ⟨nx, mx, ax, asx, alx, px⟩ u v
    have hv := getD_adjBits ⟨nx, mx, ay, asy, aly, py⟩ u v
    dsimp only at hu hv
    rw [← hu, ← hv, hadj]
  have hpx : px = py := by
    funext a h
    have ha := getD_prefBits ⟨nx, mx, ax, asx, alx, px⟩ a h
    have hb := getD_prefBits ⟨nx, mx, ay, asy, aly, py⟩ a h
    dsimp only at ha hb
    rw [← ha, ← hb, hpref]
  subst hax; subst hpx
  rfl

/-- Canonical bit-string encoding of `GHAInstance`. -/
@[expose] def encGHAInstance : GHAInstance ↪ List Bool :=
  ⟨fun x => encRawGHA x.toRaw, encRawGHA.injective.comp toRaw_injective⟩

theorem length_encGHAInstance_le (x : GHAInstance) :
    (encGHAInstance x).length ≤ 6 * (x.numAgents + x.numHouses + 1) ^ 2 := by
  simp only [encGHAInstance, Function.Embedding.coeFn_mk, encRawGHA, toRaw,
    length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
    length_adjBits, length_prefBits]
  nlinarith

theorem numAgents_add_numHouses_le_enc (x : GHAInstance) :
    x.numAgents + x.numHouses ≤ (encGHAInstance x).length := by
  simp only [encGHAInstance, Function.Embedding.coeFn_mk, encRawGHA, toRaw,
    length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
  omega

/-- Interpret a list `l : List ℕ` as an allocation `Fin x.numAgents → Fin x.numHouses` when
`l.length = x.numAgents` and all entries are `< x.numHouses`. -/
@[expose] def ListIsAllocation (x : GHAInstance) (l : List ℕ) : Prop :=
  l.length = x.numAgents ∧ (∀ i (hi : i < l.length), l[i] < x.numHouses) ∧ l.Nodup

/-- Convert a valid allocation list into a function `Fin x.numAgents → Fin x.numHouses`. -/
@[expose] def listToAlloc (x : GHAInstance) (l : List ℕ) (hl : x.ListIsAllocation l) :
    Fin x.numAgents → Fin x.numHouses :=
  fun a => ⟨l[a.val]'(hl.1.symm ▸ a.isLt), hl.2.1 a.val (hl.1.symm ▸ a.isLt)⟩

theorem listToAlloc_injective (x : GHAInstance) (l : List ℕ) (hl : x.ListIsAllocation l) :
    IsAllocation (x.listToAlloc l hl) := by
  intro a b hab
  have ha : a.val < l.length := hl.1.symm ▸ a.isLt
  have hb : b.val < l.length := hl.1.symm ▸ b.isLt
  have hval : l[a.val]'ha = l[b.val]'hb := congrArg Fin.val hab
  have heq : (⟨a.val, ha⟩ : Fin l.length) = ⟨b.val, hb⟩ :=
    (List.nodup_iff_injective_getElem.mp hl.2.2) hval
  exact Fin.ext (Fin.mk.inj heq)

theorem toRaw_eq (x : GHAInstance) :
    x.toRaw = ((x.numAgents, x.numHouses), (x.adjBits, x.prefBits)) :=
  rfl

theorem adjBits_eq (x : GHAInstance) :
    x.adjBits = (List.finRange x.numAgents).flatMap fun u =>
      (List.finRange x.numAgents).map fun v => x.adj u v :=
  rfl

theorem prefBits_eq (x : GHAInstance) :
    x.prefBits = (List.finRange x.numAgents).flatMap fun a =>
      (List.finRange x.numHouses).map fun h => x.pref a h :=
  rfl

end GHAInstance

/-- Decision instance `(inst, target)` of **OHAAN**: does `inst` admit a house allocation with
at most `target` envious agents? -/
@[ext]
structure OHAANDecisionInstance where
  /-- The graphical house allocation instance. -/
  inst : GHAInstance
  /-- The upper bound on the number of envious agents. -/
  target : ℕ

/-- Canonical bit-string encoding of `OHAANDecisionInstance`. -/
@[expose] def encOHAANDecision : OHAANDecisionInstance ↪ List Bool :=
  ⟨fun x => encPair GHAInstance.encGHAInstance encNat (x.inst, x.target), by
    intro a b h
    have h' := (encPair GHAInstance.encGHAInstance encNat).injective h
    simp only [Prod.mk.injEq] at h'
    exact OHAANDecisionInstance.ext h'.1 h'.2⟩

/-- The decision problem **OHAAN**: instances admitting an allocation with at most `target`
envious agents. -/
@[expose] def OHAAN : Set OHAANDecisionInstance :=
  {x | ∃ φ : Fin x.inst.numAgents → Fin x.inst.numHouses,
    IsAllocation φ ∧ envy x.inst.graph x.inst.prefs φ ≤ x.target}

/-- **OHAAN** restricted to instances whose underlying `GHAInstance` satisfies predicate `C`. -/
@[expose] def OHAANRestricted (C : GHAInstance → Prop) : Set OHAANDecisionInstance :=
  {x | C x.inst ∧ x ∈ OHAAN}

theorem mem_OHAANRestricted_iff (C : GHAInstance → Prop) (x : OHAANDecisionInstance) :
    x ∈ OHAANRestricted C ↔ C x.inst ∧ x ∈ OHAAN :=
  Iff.rfl

/-- An instance of **Annotated Optimal House Allocation of Agent Network (OHAANR)**
(`exact.tex:121`). -/
structure AnnotatedGHAInstance where
  /-- Underlying graphical house allocation instance. -/
  base : GHAInstance
  /-- Feasibility matrix: `feas a h = true` iff `h ∈ F_a`. -/
  feas : Fin base.numAgents → Fin base.numHouses → Bool
  /-- Angry-agent indicator: `angry a = true` iff `a ∈ B`. -/
  angry : Fin base.numAgents → Bool

namespace AnnotatedGHAInstance

/-- The feasibility set `F_a ⊆ Fin x.base.numHouses` for agent `a`. -/
@[expose] def feasSet (x : AnnotatedGHAInstance) (a : Fin x.base.numAgents) :
    Finset (Fin x.base.numHouses) :=
  Finset.univ.filter fun h => x.feas a h = true

/-- The angry agent set `B ⊆ Fin x.base.numAgents`. -/
@[expose] def angrySet (x : AnnotatedGHAInstance) : Finset (Fin x.base.numAgents) :=
  Finset.univ.filter fun a => x.angry a = true

@[simp]
theorem mem_feasSet_iff (x : AnnotatedGHAInstance) (a : Fin x.base.numAgents)
    (h : Fin x.base.numHouses) : h ∈ x.feasSet a ↔ x.feas a h = true := by
  simp [feasSet]

@[simp]
theorem mem_angrySet_iff (x : AnnotatedGHAInstance) (a : Fin x.base.numAgents) :
    a ∈ x.angrySet ↔ x.angry a = true := by
  simp [angrySet]

/-- Embed a plain `GHAInstance` as an `AnnotatedGHAInstance` with `F_a = H` and `B = ∅`. -/
@[expose] def ofGHA (x : GHAInstance) : AnnotatedGHAInstance where
  base := x
  feas _ _ := true
  angry _ := false

/-- Row-major bit-vector of `feas`. -/
@[expose] def feasBits (x : AnnotatedGHAInstance) : List Bool :=
  (List.finRange x.base.numAgents).flatMap fun a =>
    (List.finRange x.base.numHouses).map fun h => x.feas a h

/-- Bit-vector of `angry`. -/
@[expose] def angryBits (x : AnnotatedGHAInstance) : List Bool :=
  (List.finRange x.base.numAgents).map fun a => x.angry a

@[simp]
theorem length_feasBits (x : AnnotatedGHAInstance) :
    x.feasBits.length = x.base.numAgents * x.base.numHouses := by
  simp [feasBits, List.length_flatMap]

@[simp]
theorem length_angryBits (x : AnnotatedGHAInstance) :
    x.angryBits.length = x.base.numAgents := by
  simp [angryBits]

theorem getD_feasBits (x : AnnotatedGHAInstance) (a : Fin x.base.numAgents)
    (h : Fin x.base.numHouses) :
    x.feasBits.getD (a.val * x.base.numHouses + h.val) false = x.feas a h := by
  have hlt : a.val * x.base.numHouses + h.val < x.feasBits.length := by
    rw [length_feasBits]
    have h1 : (a.val + 1) * x.base.numHouses ≤ x.base.numAgents * x.base.numHouses :=
      Nat.mul_le_mul_right _ a.isLt
    nlinarith [h.isLt]
  rw [List.getD_eq_getElem _ _ hlt]
  have hlen : ∀ u ∈ List.finRange x.base.numAgents,
      ((List.finRange x.base.numHouses).map fun v => x.feas u v).length = x.base.numHouses := by
    intro u _; simp
  have hflat := getElem_flatMap_const_len (l := List.finRange x.base.numAgents)
    (f := fun u => (List.finRange x.base.numHouses).map fun v => x.feas u v)
    (k := x.base.numHouses) hlen (i := a.val) (j := h.val) (by simp) h.isLt
  simpa [feasBits] using hflat

theorem getD_angryBits (x : AnnotatedGHAInstance) (a : Fin x.base.numAgents) :
    x.angryBits.getD a.val false = x.angry a := by
  have hlt : a.val < x.angryBits.length := by simp [length_angryBits]
  rw [List.getD_eq_getElem _ _ hlt]
  simp [angryBits]

/-- Raw tuple representation of `AnnotatedGHAInstance`. -/
abbrev RawAnnotatedGHA := GHAInstance.RawGHA × (List Bool × List Bool)

/-- Encoding of `RawAnnotatedGHA`. -/
@[expose] def encRawAnnotatedGHA : RawAnnotatedGHA ↪ List Bool :=
  encPair GHAInstance.encRawGHA (encPair encBits encBits)

/-- Forgetful map from `AnnotatedGHAInstance` to `RawAnnotatedGHA`. -/
@[expose] def toRaw (x : AnnotatedGHAInstance) : RawAnnotatedGHA :=
  (x.base.toRaw, (x.feasBits, x.angryBits))

theorem toRaw_injective : Function.Injective toRaw := by
  intro x y h
  simp only [toRaw, Prod.mk.injEq] at h
  obtain ⟨hbase, hfeas, hangry⟩ := h
  have hbeq : x.base = y.base := GHAInstance.toRaw_injective hbase
  cases x with | mk bx fx ax =>
  cases y with | mk by_ fy ay =>
  dsimp only at hbeq hfeas hangry
  subst hbeq
  have hfeq : fx = fy := by
    funext a h
    have ha := getD_feasBits ⟨bx, fx, ax⟩ a h
    have hb := getD_feasBits ⟨bx, fy, ay⟩ a h
    dsimp only at ha hb
    rw [← ha, ← hb, hfeas]
  have haeq : ax = ay := by
    funext a
    have ha := getD_angryBits ⟨bx, fx, ax⟩ a
    have hb := getD_angryBits ⟨bx, fy, ay⟩ a
    dsimp only at ha hb
    rw [← ha, ← hb, hangry]
  subst hfeq; subst haeq
  rfl

/-- Canonical bit-string encoding of `AnnotatedGHAInstance`. -/
@[expose] def encAnnotatedGHAInstance : AnnotatedGHAInstance ↪ List Bool :=
  ⟨fun x => encRawAnnotatedGHA x.toRaw, encRawAnnotatedGHA.injective.comp toRaw_injective⟩

theorem length_encAnnotatedGHAInstance_le (x : AnnotatedGHAInstance) :
    (encAnnotatedGHAInstance x).length ≤ 16 * (x.base.numAgents + x.base.numHouses + 1) ^ 2 := by
  have h1 := x.base.length_encGHAInstance_le
  simp only [encAnnotatedGHAInstance, Function.Embedding.coeFn_mk, encRawAnnotatedGHA, toRaw,
    length_encPair, encBits_apply, length_feasBits, length_angryBits] at *
  simp only [GHAInstance.encGHAInstance, Function.Embedding.coeFn_mk] at h1
  nlinarith

theorem ofGHA_base (x : GHAInstance) : (ofGHA x).base = x :=
  rfl

theorem angryBits_eq (x : AnnotatedGHAInstance) :
    x.angryBits = (List.finRange x.base.numAgents).map fun a => x.angry a :=
  rfl

theorem ofGHA_angryBits (x : GHAInstance) :
    (ofGHA x).angryBits = List.replicate x.numAgents false := by
  simp [angryBits, ofGHA]

theorem toRaw_eq (x : AnnotatedGHAInstance) :
    x.toRaw = (x.base.toRaw, (x.feasBits, x.angryBits)) :=
  rfl

end AnnotatedGHAInstance

end Papers.arxiv_2505_00296

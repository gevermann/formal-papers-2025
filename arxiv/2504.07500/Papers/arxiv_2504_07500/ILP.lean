module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javad-Kalbasi, Shahrokh Valaee,
   "Energy-Efficient UAV Replacement in Software-Defined UAV Networks", arXiv:2504.07500 (v1),
   https://arxiv.org/abs/2504.07500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07500.Basic
public import Papers.arxiv_2504_07500.StrictOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Integer Linear Program Formulation and Optimality Equivalence for UAV Replacement

This module formalizes the combined flow-UAV vertex set $\mathcal{K} = F \cup U$, the bipartite
dependency relation $\mathbb{D}$ and its directed graph, the exact four-constraint integer linear
program on binary ordering variables $x_{uv} \in \{0, 1\}$, the exact correspondence between
feasible ILP solutions and strict total ordering relations extending $\mathbb{D}$, and the global
optimality equivalence between the ILP and hovering-energy-minimizing flow handover schedules from
Section III of Mohammad Javad-Kalbasi and Shahrokh Valaee, *"Energy-Efficient UAV Replacement in
Software-Defined UAV Networks"*, arXiv:2504.07500v1.

All proofs are carried out under standard Lean axioms.

## Main declarations

* `flowNode`, `uavNode`, `flowOrUavEquiv`, `dependencyRel`, `dependencyDigraph`,
  `dependencyRel_bipartite`, `dependencyRel_irrefl`, `dependencyRel_asymm`, `dependencyRel_trans`:
  the combined flow-UAV vertex set $\mathcal{K} = \mathrm{Fin}\,(n + m)$, its bipartite dependency
  relation $\mathbb{D}$, and its directed graph representation.
* `IsFeasibleILP`, `ilpObjective`, `relOfILP`, `ilpOfRel`, `isStrictTotalOrderRel_relOfILP`,
  `isFeasibleILP_ilpOfRel`, `relOfILP_ilpOfRel`, `ilpOfRel_relOfILP_of_ne`,
  `ilpObjective_ilpOfRel_relOfILP`:
  the exact four-constraint integer linear program on binary variables $x_{uv} \in \{0, 1\}$ for
  $u \neq v$, and the exact correspondence between feasible solutions and strict total orderings
  extending $\mathbb{D}$.
* `uavRank`, `nodeKey`, `canonicalOrderOfSchedule`, `canonicalILPOfSchedule`,
  `isFeasibleILP_canonicalILPOfSchedule`, `ilpObjective_canonicalILPOfSchedule`,
  `inducedScheduleOfILP`, `inducedScheduleOfILP_spec`,
  `scheduleHoveringEnergy_inducedScheduleOfILP_le`, `exists_schedule_le_ilpObjective`:
  the canonical embedding of flow handover schedules into feasible ILP solutions and the extraction
  of an induced flow handover schedule from any feasible ILP solution.
* `IsOptimalILP`, `IsOptimalSchedule`, `exists_isOptimalSchedule`, `exists_isOptimalILP`,
  `isOptimalILP_canonicalILPOfSchedule_iff`,
  `isOptimalSchedule_inducedScheduleOfILP_of_isOptimalILP`,
  `ilpObjective_eq_scheduleHoveringEnergy_of_isOptimal`,
  `sInf_ilpObjective_eq_sInf_scheduleHoveringEnergy`:
  existence and exact optimality equivalence between optimal ILP solutions and optimal flow
  handover schedules.

## Source correspondence

* Section III (`\label{formsec}`), Definition 3 & Fig. 4 (`\label{Dependencii}`): `flowNode`,
  `uavNode`, `flowOrUavEquiv`, `dependencyRel`, `dependencyDigraph`, `dependencyRel_bipartite`.
* Section III, Equation (1) (`\label{goaloptima}`): `IsFeasibleILP`, `ilpObjective`, `relOfILP`,
  `ilpOfRel`, `isStrictTotalOrderRel_relOfILP`, `isFeasibleILP_ilpOfRel`,
  `canonicalILPOfSchedule`, `inducedScheduleOfILP`, `IsOptimalILP`, `IsOptimalSchedule`,
  `isOptimalILP_canonicalILPOfSchedule_iff`,
  `isOptimalSchedule_inducedScheduleOfILP_of_isOptimalILP`,
  `ilpObjective_eq_scheduleHoveringEnergy_of_isOptimal`,
  `sInf_ilpObjective_eq_sInf_scheduleHoveringEnergy`.
-/

public section

namespace Papers.arxiv_2504_07500

/-! ### Combined Vertex Set $\mathcal{K} = F \cup U$ and Dependency Relation $\mathbb{D}$ -/

/-- Embedding of flow index `i : Fin n` ($F_i$) as vertex $K_i$ in the combined flow-UAV set
$\mathcal{K} = \mathrm{Fin}\,(n + m)$. -/
@[expose] def flowNode {n m : ℕ} (i : Fin n) : Fin (n + m) :=
  Fin.castAdd m i

/-- Embedding of UAV index `j : Fin m` ($U_j$) as vertex $K_{n+j}$ in the combined flow-UAV set
$\mathcal{K} = \mathrm{Fin}\,(n + m)$. -/
@[expose] def uavNode {n m : ℕ} (j : Fin m) : Fin (n + m) :=
  Fin.natAdd n j

/-- Unfolding lemma for `flowNode`. -/
theorem flowNode_def {n m : ℕ} (i : Fin n) : flowNode (m := m) i = Fin.castAdd m i := by
  rfl

/-- Unfolding lemma for `uavNode`. -/
theorem uavNode_def {n m : ℕ} (j : Fin m) : uavNode (n := n) j = Fin.natAdd n j := by
  rfl

/-- Underlying natural number index of `flowNode i`. -/
@[simp, grind =]
theorem flowNode_val {n m : ℕ} (i : Fin n) : (flowNode (m := m) i).val = i.val := by
  rfl

/-- Underlying natural number index of `uavNode j`. -/
@[simp, grind =]
theorem uavNode_val {n m : ℕ} (j : Fin m) : (uavNode (n := n) j).val = n + j.val := by
  rfl

/-- The flow embedding `flowNode` is injective. -/
theorem flowNode_injective {n m : ℕ} : Function.Injective (@flowNode n m) :=
  Fin.castAdd_injective n m

/-- Equality of flow nodes reduces to equality of flow indices. -/
@[simp, grind =]
theorem flowNode_inj {n m : ℕ} {i₁ i₂ : Fin n} :
    flowNode (m := m) i₁ = flowNode (m := m) i₂ ↔ i₁ = i₂ :=
  flowNode_injective.eq_iff

/-- The UAV embedding `uavNode` is injective. -/
theorem uavNode_injective {n m : ℕ} : Function.Injective (@uavNode n m) :=
  Fin.natAdd_injective m n

/-- Equality of UAV nodes reduces to equality of UAV indices. -/
@[simp, grind =]
theorem uavNode_inj {n m : ℕ} {j₁ j₂ : Fin m} :
    uavNode (n := n) j₁ = uavNode (n := n) j₂ ↔ j₁ = j₂ :=
  uavNode_injective.eq_iff

/-- Flow vertices and UAV vertices in $\mathcal{K} = \mathrm{Fin}\,(n + m)$ are disjoint. -/
@[simp]
theorem flowNode_ne_uavNode {n m : ℕ} (i : Fin n) (j : Fin m) :
    flowNode (m := m) i ≠ uavNode (n := n) j := by
  intro h
  have hval : i.val = n + j.val := by
    simpa using congrArg Fin.val h
  omega

/-- UAV vertices and flow vertices in $\mathcal{K} = \mathrm{Fin}\,(n + m)$ are disjoint. -/
@[simp]
theorem uavNode_ne_flowNode {n m : ℕ} (j : Fin m) (i : Fin n) :
    uavNode (n := n) j ≠ flowNode (m := m) i :=
  (flowNode_ne_uavNode i j).symm

/-- Canonical equivalence partitioning the combined vertex set $\mathcal{K} = \mathrm{Fin}\,(n + m)$
into flow vertices `Fin n` and UAV vertices `Fin m`. -/
def flowOrUavEquiv {n m : ℕ} : Fin n ⊕ Fin m ≃ Fin (n + m) :=
  finSumFinEquiv

/-- `flowOrUavEquiv` maps `Sum.inl i` to `flowNode i`. -/
@[simp, grind =]
theorem flowOrUavEquiv_inl {n m : ℕ} (i : Fin n) :
    flowOrUavEquiv (m := m) (Sum.inl i) = flowNode i := by
  rfl

/-- `flowOrUavEquiv` maps `Sum.inr j` to `uavNode j`. -/
@[simp, grind =]
theorem flowOrUavEquiv_inr {n m : ℕ} (j : Fin m) :
    flowOrUavEquiv (n := n) (Sum.inr j) = uavNode j := by
  rfl

/-- Inverse of `flowOrUavEquiv` on `flowNode i`. -/
@[simp, grind =]
theorem flowOrUavEquiv_symm_flowNode {n m : ℕ} (i : Fin n) :
    flowOrUavEquiv.symm (flowNode (m := m) i) = Sum.inl i :=
  flowOrUavEquiv.symm_apply_apply (Sum.inl i)

/-- Inverse of `flowOrUavEquiv` on `uavNode j`. -/
@[simp, grind =]
theorem flowOrUavEquiv_symm_uavNode {n m : ℕ} (j : Fin m) :
    flowOrUavEquiv.symm (uavNode (n := n) j) = Sum.inr j :=
  flowOrUavEquiv.symm_apply_apply (Sum.inr j)

/-- Every vertex in $\mathcal{K} = \mathrm{Fin}\,(n + m)$ is either a flow vertex or a UAV
vertex. -/
theorem eq_flowNode_or_eq_uavNode {n m : ℕ} (u : Fin (n + m)) :
    (∃ i : Fin n, u = flowNode i) ∨ (∃ j : Fin m, u = uavNode j) := by
  obtain ⟨i | j, rfl⟩ := flowOrUavEquiv.surjective u
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨j, rfl⟩

/-- The dependency relation $\mathbb{D}$ on the combined vertex set
$\mathcal{K} = \mathrm{Fin}\,(n + m)$, where $(K_i, K_{n+j}) \in \mathbb{D}$ if and only if flow
$F_i$ passes through UAV $U_j$. -/
@[expose] def dependencyRel {n m : ℕ} (passesThrough : Fin n → Fin m → Prop) :
    Set (Fin (n + m) × Fin (n + m)) :=
  {p | ∃ (i : Fin n) (j : Fin m), p.1 = flowNode i ∧ p.2 = uavNode j ∧ passesThrough i j}

/-- Decidability of membership in `dependencyRel` when `passesThrough` is decidable. -/
instance instDecidableMemDependencyRel {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (p : Fin (n + m) × Fin (n + m)) :
    Decidable (p ∈ dependencyRel passesThrough) :=
  inferInstanceAs
    (Decidable (∃ (i : Fin n) (j : Fin m), p.1 = flowNode i ∧ p.2 = uavNode j ∧ passesThrough i j))

/-- Unfolding equivalence for membership in `dependencyRel`. -/
theorem mem_dependencyRel_iff {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    (u v : Fin (n + m)) :
    (u, v) ∈ dependencyRel passesThrough ↔
      ∃ (i : Fin n) (j : Fin m), u = flowNode i ∧ v = uavNode j ∧ passesThrough i j :=
  Iff.rfl

/-- A flow-to-UAV pair `(flowNode i, uavNode j)` lies in `dependencyRel passesThrough` if and only
if flow `i` passes through UAV `j`. -/
@[simp, grind =]
theorem flowNode_uavNode_mem_dependencyRel_iff {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    (i : Fin n) (j : Fin m) :
    (flowNode i, uavNode j) ∈ dependencyRel passesThrough ↔ passesThrough i j := by
  simp [mem_dependencyRel_iff]

/-- The directed graph representation of the dependency relation $\mathbb{D}$ on
$\mathcal{K} = \mathrm{Fin}\,(n + m)$. -/
def dependencyDigraph {n m : ℕ} (passesThrough : Fin n → Fin m → Prop) : Digraph (Fin (n + m)) :=
  relDigraph (dependencyRel passesThrough)

/-- Unfolding lemma for `dependencyDigraph`. -/
theorem dependencyDigraph_def {n m : ℕ} (passesThrough : Fin n → Fin m → Prop) :
    dependencyDigraph passesThrough = relDigraph (dependencyRel passesThrough) := by
  rfl

/-- Adjacency in `dependencyDigraph` coincides with membership in `dependencyRel`. -/
@[simp, grind =]
theorem dependencyDigraph_adj {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    (u v : Fin (n + m)) :
    (dependencyDigraph passesThrough).Adj u v ↔ (u, v) ∈ dependencyRel passesThrough :=
  Iff.rfl

/-- Bipartiteness of the dependency relation $\mathbb{D}$: every edge in `dependencyRel` is
directed from a flow vertex `flowNode i` to a UAV vertex `uavNode j`. -/
theorem dependencyRel_bipartite {n m : ℕ} {passesThrough : Fin n → Fin m → Prop}
    {p : Fin (n + m) × Fin (n + m)} (hp : p ∈ dependencyRel passesThrough) :
    (∃ i : Fin n, p.1 = flowNode i) ∧ (∃ j : Fin m, p.2 = uavNode j) := by
  rcases hp with ⟨i, j, hi, hj, _⟩
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩

/-- No edge in `dependencyRel` connects two flow vertices. -/
@[simp]
theorem flowNode_flowNode_not_mem_dependencyRel {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    (i₁ i₂ : Fin n) :
    (flowNode i₁, flowNode i₂) ∉ dependencyRel passesThrough := by
  rintro ⟨i, j, _, h₂, _⟩
  exact flowNode_ne_uavNode i₂ j h₂

/-- No edge in `dependencyRel` connects two UAV vertices. -/
@[simp]
theorem uavNode_uavNode_not_mem_dependencyRel {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    (j₁ j₂ : Fin m) :
    (uavNode j₁, uavNode j₂) ∉ dependencyRel passesThrough := by
  rintro ⟨i, j, h₁, _, _⟩
  exact uavNode_ne_flowNode j₁ i h₁

/-- No edge in `dependencyRel` is directed from a UAV vertex to a flow vertex. -/
@[simp]
theorem uavNode_flowNode_not_mem_dependencyRel {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    (j : Fin m) (i : Fin n) :
    (uavNode j, flowNode i) ∉ dependencyRel passesThrough := by
  rintro ⟨i', j', h₁, _, _⟩
  exact uavNode_ne_flowNode j i' h₁

/-- The dependency relation $\mathbb{D}$ is irreflexive. -/
theorem dependencyRel_irrefl {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    (u : Fin (n + m)) :
    (u, u) ∉ dependencyRel passesThrough := by
  rintro ⟨i, j, h₁, h₂, _⟩
  exact flowNode_ne_uavNode i j (h₁.symm.trans h₂)

/-- The dependency relation $\mathbb{D}$ is asymmetric. -/
theorem dependencyRel_asymm {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    {u v : Fin (n + m)} (h : (u, v) ∈ dependencyRel passesThrough) :
    (v, u) ∉ dependencyRel passesThrough := by
  rcases h with ⟨i, j, rfl, rfl, _⟩
  exact uavNode_flowNode_not_mem_dependencyRel passesThrough j i

/-- The dependency relation $\mathbb{D}$ is vacuously transitive because its directed graph is
bipartite from flow vertices to UAV vertices. -/
theorem dependencyRel_trans {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    {u v w : Fin (n + m)} (huv : (u, v) ∈ dependencyRel passesThrough)
    (hvw : (v, w) ∈ dependencyRel passesThrough) :
    (u, w) ∈ dependencyRel passesThrough := by
  rcases huv with ⟨i, j, _, hv₁, _⟩
  rcases hvw with ⟨i', j', hv₂, _, _⟩
  exact absurd (hv₂.symm.trans hv₁) (flowNode_ne_uavNode i' j)

/-! ### Exact Four-Constraint Integer Linear Program -/

/-- Feasibility constraints of the integer linear program for UAV replacement on a matrix of
binary ordering variables `x : Fin (n + m) → Fin (n + m) → ℝ`:
1. Binary off-diagonal variables: $x_{uv} \in \{0, 1\}$ for all distinct $u, v \in \mathcal{K}$,
2. Dependency preservation: $x_{uv} = 1$ for all $(u, v) \in \mathbb{D}$,
3. Comparability and asymmetry: $x_{uv} + x_{vu} = 1$ for all distinct $u, v \in \mathcal{K}$,
4. Transitivity inequality: $x_{uv} + x_{vw} \le 1 + x_{uw}$ for all pairwise distinct
   $u, v, w \in \mathcal{K}$. -/
structure IsFeasibleILP {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    (x : Fin (n + m) → Fin (n + m) → ℝ) : Prop where
  /-- Binary off-diagonal indicator constraints $x_{uv} \in \{0, 1\}$ for $u \neq v$. -/
  binary : ∀ u v : Fin (n + m), u ≠ v → x u v = 0 ∨ x u v = 1
  /-- Dependency constraints $x_{uv} = 1$ for $(u, v) \in \mathbb{D}$. -/
  dep_one : ∀ u v : Fin (n + m), (u, v) ∈ dependencyRel passesThrough → x u v = 1
  /-- Comparability and asymmetry constraints $x_{uv} + x_{vu} = 1$ for $u \neq v$. -/
  comparable_asymm : ∀ u v : Fin (n + m), u ≠ v → x u v + x v u = 1
  /-- Transitivity linear inequalities $x_{uv} + x_{vw} \le 1 + x_{uw}$ for distinct $u, v, w$. -/
  trans_ineq : ∀ u v w : Fin (n + m), u ≠ v → v ≠ w → u ≠ w → x u v + x v w ≤ 1 + x u w

/-- Characterization of `IsFeasibleILP` in terms of its four defining constraints. -/
theorem isFeasibleILP_iff {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    (x : Fin (n + m) → Fin (n + m) → ℝ) :
    IsFeasibleILP passesThrough x ↔
      (∀ u v : Fin (n + m), u ≠ v → x u v = 0 ∨ x u v = 1) ∧
      (∀ u v : Fin (n + m), (u, v) ∈ dependencyRel passesThrough → x u v = 1) ∧
      (∀ u v : Fin (n + m), u ≠ v → x u v + x v u = 1) ∧
      (∀ u v w : Fin (n + m), u ≠ v → v ≠ w → u ≠ w → x u v + x v w ≤ 1 + x u w) :=
  ⟨fun h ↦ ⟨h.binary, h.dep_one, h.comparable_asymm, h.trans_ineq⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- The objective function of the integer linear program:
$\sum_{i=1}^n \sum_{j=n+1}^{n+m} T_i x_{ij} P_{j-n}$. -/
def ilpObjective {n m : ℕ} (T : Fin n → ℝ) (P : Fin m → ℝ)
    (x : Fin (n + m) → Fin (n + m) → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin m, T i * x (flowNode i) (uavNode j) * P j

/-- Unfolding lemma for `ilpObjective`. -/
theorem ilpObjective_def {n m : ℕ} (T : Fin n → ℝ) (P : Fin m → ℝ)
    (x : Fin (n + m) → Fin (n + m) → ℝ) :
    ilpObjective T P x = ∑ i : Fin n, ∑ j : Fin m, T i * x (flowNode i) (uavNode j) * P j := by
  rfl

/-- Nonnegativity of `ilpObjective` for any feasible ILP solution when flow handover durations and
UAV hovering powers are nonnegative. -/
theorem ilpObjective_nonneg {n m : ℕ} {passesThrough : Fin n → Fin m → Prop}
    {T : Fin n → ℝ} {P : Fin m → ℝ} {x : Fin (n + m) → Fin (n + m) → ℝ}
    (hx : IsFeasibleILP passesThrough x)
    (hT : ∀ i : Fin n, 0 ≤ T i) (hP : ∀ j : Fin m, 0 ≤ P j) :
    0 ≤ ilpObjective T P x := by
  rw [ilpObjective_def]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have hxNonneg : 0 ≤ x (flowNode i) (uavNode j) := by
    rcases hx.binary (flowNode i) (uavNode j) (flowNode_ne_uavNode i j) with h0 | h1
    · linarith
    · linarith
  exact mul_nonneg (mul_nonneg (hT i) hxNonneg) (hP j)

/-- The irreflexive binary relation on $\mathcal{K} = \mathrm{Fin}\,(n + m)$ associated with an ILP
variable matrix `x`, consisting of all distinct pairs `(u, v)` with `x u v = 1`. -/
def relOfILP {n m : ℕ} (x : Fin (n + m) → Fin (n + m) → ℝ) :
    Set (Fin (n + m) × Fin (n + m)) :=
  {p | p.1 ≠ p.2 ∧ x p.1 p.2 = 1}

/-- Membership in `relOfILP x`. -/
@[simp, grind =]
theorem mem_relOfILP_iff {n m : ℕ} (x : Fin (n + m) → Fin (n + m) → ℝ) (u v : Fin (n + m)) :
    (u, v) ∈ relOfILP x ↔ u ≠ v ∧ x u v = 1 :=
  Iff.rfl

/-- The $\{0, 1\}$-indicator matrix associated with a binary relation `R` on
$\mathcal{K} = \mathrm{Fin}\,(n + m)$. -/
def ilpOfRel {n m : ℕ} (R : Set (Fin (n + m) × Fin (n + m))) [DecidablePred (· ∈ R)]
    (u v : Fin (n + m)) : ℝ :=
  if (u, v) ∈ R then 1 else 0

/-- Evaluation lemma for `ilpOfRel`. -/
theorem ilpOfRel_apply {n m : ℕ} (R : Set (Fin (n + m) × Fin (n + m))) [DecidablePred (· ∈ R)]
    (u v : Fin (n + m)) :
    ilpOfRel R u v = if (u, v) ∈ R then 1 else 0 := by
  rfl

/-- Every feasible solution `x` to the integer linear program induces a strict total ordering
relation `relOfILP x` on $\mathcal{K}$ containing the dependency relation $\mathbb{D}$. -/
theorem isStrictTotalOrderRel_relOfILP {n m : ℕ} {passesThrough : Fin n → Fin m → Prop}
    {x : Fin (n + m) → Fin (n + m) → ℝ} (hx : IsFeasibleILP passesThrough x) :
    IsStrictTotalOrderRel (relOfILP x) ∧ dependencyRel passesThrough ⊆ relOfILP x := by
  refine ⟨?_, fun ⟨u, v⟩ hp ↦ ?_⟩
  · refine
      { irrefl := fun a ha ↦ ha.1 rfl
        comparable := fun a b hab ↦ ?_
        asymm := fun a b hab hba ↦ ?_
        trans := fun a b c hab hbc ↦ ?_ }
    · rcases hx.binary a b hab with h0 | h1
      · right
        have hsum := hx.comparable_asymm a b hab
        refine ⟨hab.symm, ?_⟩
        linarith
      · exact Or.inl ⟨hab, h1⟩
    · have hsum := hx.comparable_asymm a b hab.1
      have h1 : x a b = 1 := hab.2
      have h2 : x b a = 1 := hba.2
      linarith
    · have hab_ne : a ≠ b := hab.1
      have hbc_ne : b ≠ c := hbc.1
      have hab1 : x a b = 1 := hab.2
      have hbc1 : x b c = 1 := hbc.2
      have hac_ne : a ≠ c := by
        rintro rfl
        have hsum := hx.comparable_asymm a b hab_ne
        linarith
      have hineq := hx.trans_ineq a b c hab_ne hbc_ne hac_ne
      rcases hx.binary a c hac_ne with h0 | h1
      · linarith
      · exact ⟨hac_ne, h1⟩
  · have hne : u ≠ v := by
      rintro rfl
      exact dependencyRel_irrefl passesThrough u hp
    exact ⟨hne, hx.dep_one u v hp⟩

/-- Conversely, the indicator matrix `ilpOfRel R` of any strict total ordering relation `R` on
$\mathcal{K}$ containing $\mathbb{D}$ is a feasible solution to the integer linear program. -/
theorem isFeasibleILP_ilpOfRel {n m : ℕ} {passesThrough : Fin n → Fin m → Prop}
    {R : Set (Fin (n + m) × Fin (n + m))} [DecidablePred (· ∈ R)]
    (hR : IsStrictTotalOrderRel R) (hD : dependencyRel passesThrough ⊆ R) :
    IsFeasibleILP passesThrough (ilpOfRel R) where
  binary u v _ := by
    rw [ilpOfRel_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  dep_one u v huv := by
    rw [ilpOfRel_apply]
    exact ite_eq_left_iff.mpr fun h ↦ (h (hD huv)).elim
  comparable_asymm u v huv := by
    rw [ilpOfRel_apply, ilpOfRel_apply]
    rcases hR.exactly_one_edge huv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simp [h₁, h₂]
    · simp [h₁, h₂]
  trans_ineq u v w _ _ _ := by
    rw [ilpOfRel_apply, ilpOfRel_apply, ilpOfRel_apply]
    by_cases huv : (u, v) ∈ R <;> by_cases hvw : (v, w) ∈ R
    · have huw : (u, w) ∈ R := hR.trans u v w huv hvw
      simp [huv, hvw, huw]
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num
    · split_ifs <;> norm_num

/-- Recovering the relation from `ilpOfRel R` yields `R` whenever `R` is irreflexive. -/
@[simp, grind =]
theorem relOfILP_ilpOfRel {n m : ℕ} (R : Set (Fin (n + m) × Fin (n + m)))
    [DecidablePred (· ∈ R)] (hR : ∀ u : Fin (n + m), (u, u) ∉ R) :
    relOfILP (ilpOfRel R) = R := by
  ext ⟨u, v⟩
  rw [mem_relOfILP_iff, ilpOfRel_apply]
  constructor
  · rintro ⟨_, h1⟩
    by_contra hnot
    have h0 : (if (u, v) ∈ R then (1 : ℝ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
    linarith
  · intro huv
    have hne : u ≠ v := by
      rintro rfl
      exact hR u huv
    exact ⟨hne, ite_eq_left_iff.mpr fun h ↦ (h huv).elim⟩

/-- On every off-diagonal pair `(u, v)` (`u ≠ v`), the indicator matrix of `relOfILP x` agrees
with any feasible ILP solution `x`. -/
theorem ilpOfRel_relOfILP_of_ne {n m : ℕ} {passesThrough : Fin n → Fin m → Prop}
    {x : Fin (n + m) → Fin (n + m) → ℝ} (hx : IsFeasibleILP passesThrough x)
    [DecidablePred (· ∈ relOfILP x)] {u v : Fin (n + m)} (huv : u ≠ v) :
    ilpOfRel (relOfILP x) u v = x u v := by
  rw [ilpOfRel_apply]
  rcases hx.binary u v huv with h0 | h1
  · have hnot : (u, v) ∉ relOfILP x := by
      rw [mem_relOfILP_iff]
      rintro ⟨_, h1⟩
      linarith
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, h0]
  · have hmem : (u, v) ∈ relOfILP x := ⟨huv, h1⟩
    rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim, h1]

/-- Replacing a feasible ILP solution `x` by the indicator matrix `ilpOfRel (relOfILP x)` leaves
the ILP objective value unchanged. -/
theorem ilpObjective_ilpOfRel_relOfILP {n m : ℕ} {passesThrough : Fin n → Fin m → Prop}
    (T : Fin n → ℝ) (P : Fin m → ℝ) {x : Fin (n + m) → Fin (n + m) → ℝ}
    (hx : IsFeasibleILP passesThrough x) [DecidablePred (· ∈ relOfILP x)] :
    ilpObjective T P (ilpOfRel (relOfILP x)) = ilpObjective T P x := by
  rw [ilpObjective_def, ilpObjective_def]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ilpOfRel_relOfILP_of_ne hx (flowNode_ne_uavNode i j)]

/-! ### Schedule–ILP Correspondence -/

/-- For a flow handover schedule `σ : Equiv.Perm (Fin n)`, the active rank of UAV `j` is the
number of flows during which UAV `j` remains in service. -/
def uavRank {n m : ℕ} (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (σ : Equiv.Perm (Fin n)) (j : Fin m) : ℕ :=
  (Finset.univ.filter (fun i : Fin n ↦ uavActiveAtFlow passesThrough σ i j)).card

/-- Unfolding lemma for `uavRank`. -/
theorem uavRank_def {n m : ℕ} (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (σ : Equiv.Perm (Fin n)) (j : Fin m) :
    uavRank passesThrough σ j =
      (Finset.univ.filter (fun i : Fin n ↦ uavActiveAtFlow passesThrough σ i j)).card := by
  rfl

/-- Under schedule `σ`, the set of flows at which UAV `j` is active is an initial segment of `σ`:
UAV `j` is active at flow `i` if and only if the schedule index `(σ.symm i).val` is strictly less
than `uavRank passesThrough σ j`. -/
theorem uavActiveAtFlow_iff_lt_uavRank {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (σ : Equiv.Perm (Fin n)) (i : Fin n) (j : Fin m) :
    uavActiveAtFlow passesThrough σ i j ↔ (σ.symm i).val < uavRank passesThrough σ j := by
  rw [uavRank_def]
  constructor
  · intro hActive
    have hSub :
        (Finset.Iic (σ.symm i)).map σ.toEmbedding ⊆
          Finset.univ.filter (fun i' : Fin n ↦ uavActiveAtFlow passesThrough σ i' j) := by
      intro i' hi'
      simp only [Finset.mem_map, Finset.mem_Iic, Equiv.toEmbedding_apply] at hi'
      rcases hi' with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, uavActiveAtFlow_antitone σ ?_ hActive⟩
      simpa using hk
    have hCard := Finset.card_le_card hSub
    simpa [Fin.card_Iic, Nat.succ_le_iff] using hCard
  · intro hlt
    by_contra hNotActive
    have hSub :
        (Finset.univ.filter (fun i' : Fin n ↦ uavActiveAtFlow passesThrough σ i' j)).map
            σ.symm.toEmbedding ⊆
          Finset.Iio (σ.symm i) := by
      intro k hk
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply] at hk
      rcases hk with ⟨i', hi', rfl⟩
      rw [Finset.mem_Iio]
      by_contra hNotLt
      have hle : σ.symm i ≤ σ.symm i' := le_of_not_gt hNotLt
      exact hNotActive (uavActiveAtFlow_antitone σ hle hi')
    have hCard := Finset.card_le_card hSub
    rw [Finset.card_map, Fin.card_Iio] at hCard
    exact not_lt_of_ge hCard hlt

/-- Lexicographic key assigning every combined node $u \in \mathcal{K} = \mathrm{Fin}\,(n + m)$ an
integer pair in $\mathbb{N} \times \mathbb{N}$: flow `i` receives `(2 * (σ.symm i).val + 1, i.val)`
and UAV `j` receives `(2 * uavRank passesThrough σ j, j.val)`. -/
def nodeKey {n m : ℕ} (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (σ : Equiv.Perm (Fin n)) (u : Fin (n + m)) : ℕ × ℕ :=
  match flowOrUavEquiv.symm u with
  | Sum.inl i => (2 * (σ.symm i).val + 1, i.val)
  | Sum.inr j => (2 * uavRank passesThrough σ j, j.val)

/-- Value of `nodeKey` on a flow vertex `flowNode i`. -/
@[simp, grind =]
theorem nodeKey_flowNode {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    nodeKey passesThrough σ (flowNode i) = (2 * (σ.symm i).val + 1, i.val) := by
  simp [nodeKey]

/-- Value of `nodeKey` on a UAV vertex `uavNode j`. -/
@[simp, grind =]
theorem nodeKey_uavNode {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (σ : Equiv.Perm (Fin n)) (j : Fin m) :
    nodeKey passesThrough σ (uavNode j) = (2 * uavRank passesThrough σ j, j.val) := by
  simp [nodeKey]

/-- The key assignment `nodeKey passesThrough σ` is injective on $\mathcal{K}$. -/
theorem nodeKey_injective {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (σ : Equiv.Perm (Fin n)) :
    Function.Injective (nodeKey passesThrough σ) := by
  intro u v huv
  obtain ⟨i₁ | j₁, rfl⟩ := flowOrUavEquiv.surjective u <;>
    obtain ⟨i₂ | j₂, rfl⟩ := flowOrUavEquiv.surjective v
  · simp only [flowOrUavEquiv_inl, nodeKey_flowNode, Prod.mk.injEq] at huv
    exact congrArg flowNode (Fin.ext huv.2)
  · simp only [flowOrUavEquiv_inl, flowOrUavEquiv_inr, nodeKey_flowNode, nodeKey_uavNode,
      Prod.mk.injEq] at huv
    omega
  · simp only [flowOrUavEquiv_inl, flowOrUavEquiv_inr, nodeKey_flowNode, nodeKey_uavNode,
      Prod.mk.injEq] at huv
    omega
  · simp only [flowOrUavEquiv_inr, nodeKey_uavNode, Prod.mk.injEq] at huv
    exact congrArg uavNode (Fin.ext huv.2)

/-- Canonical strict total ordering relation on $\mathcal{K} = \mathrm{Fin}\,(n + m)$ extending a
flow handover schedule `σ : Equiv.Perm (Fin n)`, defined by lexicographic comparison of
`nodeKey passesThrough σ`. -/
def canonicalOrderOfSchedule {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (σ : Equiv.Perm (Fin n)) :
    Set (Fin (n + m) × Fin (n + m)) :=
  {p |
    (nodeKey passesThrough σ p.1).1 < (nodeKey passesThrough σ p.2).1 ∨
      ((nodeKey passesThrough σ p.1).1 = (nodeKey passesThrough σ p.2).1 ∧
        (nodeKey passesThrough σ p.1).2 < (nodeKey passesThrough σ p.2).2)}

/-- Decidability of membership in `canonicalOrderOfSchedule`. -/
instance instDecidableMemCanonicalOrderOfSchedule {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (σ : Equiv.Perm (Fin n)) (p : Fin (n + m) × Fin (n + m)) :
    Decidable (p ∈ canonicalOrderOfSchedule passesThrough σ) :=
  inferInstanceAs
    (Decidable
      ((nodeKey passesThrough σ p.1).1 < (nodeKey passesThrough σ p.2).1 ∨
        ((nodeKey passesThrough σ p.1).1 = (nodeKey passesThrough σ p.2).1 ∧
          (nodeKey passesThrough σ p.1).2 < (nodeKey passesThrough σ p.2).2)))

/-- Unfolding equivalence for membership in `canonicalOrderOfSchedule`. -/
theorem mem_canonicalOrderOfSchedule_iff {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (σ : Equiv.Perm (Fin n)) (u v : Fin (n + m)) :
    (u, v) ∈ canonicalOrderOfSchedule passesThrough σ ↔
      (nodeKey passesThrough σ u).1 < (nodeKey passesThrough σ v).1 ∨
        ((nodeKey passesThrough σ u).1 = (nodeKey passesThrough σ v).1 ∧
          (nodeKey passesThrough σ u).2 < (nodeKey passesThrough σ v).2) :=
  Iff.rfl

/-- Between a flow vertex `flowNode i` and a UAV vertex `uavNode j`, the canonical ordering places
`flowNode i` before `uavNode j` if and only if UAV `j` is active during the handover of flow `i`
under schedule `σ`. -/
@[simp, grind =]
theorem flowNode_uavNode_mem_canonicalOrderOfSchedule_iff {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (σ : Equiv.Perm (Fin n)) (i : Fin n) (j : Fin m) :
    (flowNode i, uavNode j) ∈ canonicalOrderOfSchedule passesThrough σ ↔
      uavActiveAtFlow passesThrough σ i j := by
  rw [uavActiveAtFlow_iff_lt_uavRank, mem_canonicalOrderOfSchedule_iff]
  simp only [nodeKey_flowNode, nodeKey_uavNode]
  omega

/-- Between two flow vertices `flowNode i₁` and `flowNode i₂`, the canonical ordering agrees with
the schedule order `σ.symm i₁ < σ.symm i₂`. -/
@[simp, grind =]
theorem flowNode_flowNode_mem_canonicalOrderOfSchedule_iff {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (σ : Equiv.Perm (Fin n)) (i₁ i₂ : Fin n) :
    (flowNode i₁, flowNode i₂) ∈ canonicalOrderOfSchedule passesThrough σ ↔
      σ.symm i₁ < σ.symm i₂ := by
  rw [mem_canonicalOrderOfSchedule_iff]
  simp only [nodeKey_flowNode, Fin.lt_def]
  constructor
  · rintro (h | ⟨h, h₂⟩)
    · omega
    · have hEq : σ.symm i₁ = σ.symm i₂ := Fin.ext (by omega)
      have hi : i₁ = i₂ := σ.symm.injective hEq
      subst hi
      omega
  · intro h
    left
    omega

/-- For every schedule `σ : Equiv.Perm (Fin n)`, `canonicalOrderOfSchedule passesThrough σ` is a
strict total ordering relation on $\mathcal{K}$. -/
theorem isStrictTotalOrderRel_canonicalOrderOfSchedule {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (σ : Equiv.Perm (Fin n)) :
    IsStrictTotalOrderRel (canonicalOrderOfSchedule passesThrough σ) where
  irrefl a := by
    rw [mem_canonicalOrderOfSchedule_iff]
    omega
  comparable a b hab := by
    have hne : nodeKey passesThrough σ a ≠ nodeKey passesThrough σ b :=
      (nodeKey_injective passesThrough σ).ne hab
    have hne' :
        (nodeKey passesThrough σ a).1 ≠ (nodeKey passesThrough σ b).1 ∨
          (nodeKey passesThrough σ a).2 ≠ (nodeKey passesThrough σ b).2 := by
      by_contra h
      push Not at h
      exact hne (Prod.ext h.1 h.2)
    rw [mem_canonicalOrderOfSchedule_iff, mem_canonicalOrderOfSchedule_iff]
    omega
  asymm a b := by
    rw [mem_canonicalOrderOfSchedule_iff, mem_canonicalOrderOfSchedule_iff]
    omega
  trans a b c := by
    rw [mem_canonicalOrderOfSchedule_iff, mem_canonicalOrderOfSchedule_iff,
      mem_canonicalOrderOfSchedule_iff]
    omega

/-- The canonical ordering `canonicalOrderOfSchedule passesThrough σ` contains the dependency
relation $\mathbb{D}$. -/
theorem dependencyRel_subset_canonicalOrderOfSchedule {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (σ : Equiv.Perm (Fin n)) :
    dependencyRel passesThrough ⊆ canonicalOrderOfSchedule passesThrough σ := by
  rintro ⟨u, v⟩ ⟨i, j, rfl, rfl, hij⟩
  rw [flowNode_uavNode_mem_canonicalOrderOfSchedule_iff]
  exact uavActiveAtFlow_of_passesThrough σ hij

/-- Canonical feasible ILP solution matrix associated with a flow handover schedule
`σ : Equiv.Perm (Fin n)`. -/
def canonicalILPOfSchedule {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (σ : Equiv.Perm (Fin n)) :
    Fin (n + m) → Fin (n + m) → ℝ :=
  ilpOfRel (canonicalOrderOfSchedule passesThrough σ)

/-- Unfolding lemma for `canonicalILPOfSchedule`. -/
theorem canonicalILPOfSchedule_def {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (σ : Equiv.Perm (Fin n)) :
    canonicalILPOfSchedule passesThrough σ =
      ilpOfRel (canonicalOrderOfSchedule passesThrough σ) := by
  rfl

/-- For every flow handover schedule `σ : Equiv.Perm (Fin n)`, `canonicalILPOfSchedule` is a
feasible solution to the integer linear program. -/
theorem isFeasibleILP_canonicalILPOfSchedule {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (σ : Equiv.Perm (Fin n)) :
    IsFeasibleILP passesThrough (canonicalILPOfSchedule passesThrough σ) :=
  isFeasibleILP_ilpOfRel
    (isStrictTotalOrderRel_canonicalOrderOfSchedule passesThrough σ)
    (dependencyRel_subset_canonicalOrderOfSchedule passesThrough σ)

/-- The ILP objective value of `canonicalILPOfSchedule passesThrough σ` equals the total hovering
energy consumption `scheduleHoveringEnergy passesThrough T P σ` of schedule `σ`. -/
@[simp]
theorem ilpObjective_canonicalILPOfSchedule {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    (T : Fin n → ℝ) (P : Fin m → ℝ) (σ : Equiv.Perm (Fin n)) :
    ilpObjective T P (canonicalILPOfSchedule passesThrough σ) =
      scheduleHoveringEnergy passesThrough T P σ := by
  rw [ilpObjective_def, scheduleHoveringEnergy_eq_sum_flows]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [canonicalILPOfSchedule_def, ilpOfRel_apply,
    flowNode_uavNode_mem_canonicalOrderOfSchedule_iff]
  split_ifs <;> ring

/-- Restriction of the strict total ordering `relOfILP x` of a feasible ILP solution `x` to the
flow vertex subset `Fin n`. -/
private theorem isStrictTotalOrderRel_flowRestriction {n m : ℕ}
    {passesThrough : Fin n → Fin m → Prop} {x : Fin (n + m) → Fin (n + m) → ℝ}
    (hx : IsFeasibleILP passesThrough x) :
    IsStrictTotalOrderRel
      {p : Fin n × Fin n | (flowNode (m := m) p.1, flowNode (m := m) p.2) ∈ relOfILP x} := by
  have hR : IsStrictTotalOrderRel (relOfILP x) := (isStrictTotalOrderRel_relOfILP hx).1
  exact
    { irrefl := fun i hi ↦ hR.irrefl (flowNode i) hi
      comparable := fun i₁ i₂ hne ↦
        hR.comparable (flowNode i₁) (flowNode i₂) (flowNode_injective.ne hne)
      asymm := fun i₁ i₂ h₁₂ ↦ hR.asymm (flowNode i₁) (flowNode i₂) h₁₂
      trans := fun i₁ i₂ i₃ h₁₂ h₂₃ ↦
        hR.trans (flowNode i₁) (flowNode i₂) (flowNode i₃) h₁₂ h₂₃ }

/-- The unique flow handover schedule `σ : Equiv.Perm (Fin n)` induced by restricting the strict
total ordering `relOfILP x` of a feasible ILP solution `x` to the flow vertices. -/
noncomputable def inducedScheduleOfILP {n m : ℕ} {passesThrough : Fin n → Fin m → Prop}
    {x : Fin (n + m) → Fin (n + m) → ℝ} (hx : IsFeasibleILP passesThrough x) :
    Equiv.Perm (Fin n) :=
  Classical.choose
    (exists_perm_of_isStrictTotalOrderRel (isStrictTotalOrderRel_flowRestriction hx))

/-- Specification of `inducedScheduleOfILP`: flow `i₁` precedes flow `i₂` in `relOfILP x` if and
only if `i₁` is scheduled strictly before `i₂` in `inducedScheduleOfILP hx`. -/
theorem inducedScheduleOfILP_spec {n m : ℕ} {passesThrough : Fin n → Fin m → Prop}
    {x : Fin (n + m) → Fin (n + m) → ℝ} (hx : IsFeasibleILP passesThrough x)
    (i₁ i₂ : Fin n) :
    (flowNode (m := m) i₁, flowNode (m := m) i₂) ∈ relOfILP x ↔
      (inducedScheduleOfILP hx).symm i₁ < (inducedScheduleOfILP hx).symm i₂ := by
  have hσ :
      {p : Fin n × Fin n | (flowNode (m := m) p.1, flowNode (m := m) p.2) ∈ relOfILP x} =
        strictOrderOfPerm (inducedScheduleOfILP hx) :=
    Classical.choose_spec
      (exists_perm_of_isStrictTotalOrderRel (isStrictTotalOrderRel_flowRestriction hx))
  have hmem :
      (i₁, i₂) ∈
        {p : Fin n × Fin n | (flowNode (m := m) p.1, flowNode (m := m) p.2) ∈ relOfILP x} ↔
      (i₁, i₂) ∈ strictOrderOfPerm (inducedScheduleOfILP hx) := by
    rw [hσ]
  simpa using hmem

/-- For any feasible ILP solution `x` (with nonnegative flow handover durations `T` and UAV
hovering powers `P`), the induced handover schedule `inducedScheduleOfILP hx` achieves total
hovering energy at most `ilpObjective T P x`. -/
theorem scheduleHoveringEnergy_inducedScheduleOfILP_le {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    {T : Fin n → ℝ} {P : Fin m → ℝ} {x : Fin (n + m) → Fin (n + m) → ℝ}
    (hx : IsFeasibleILP passesThrough x)
    (hT : ∀ i : Fin n, 0 ≤ T i) (hP : ∀ j : Fin m, 0 ≤ P j) :
    scheduleHoveringEnergy passesThrough T P (inducedScheduleOfILP hx) ≤ ilpObjective T P x := by
  obtain ⟨hR, hD⟩ := isStrictTotalOrderRel_relOfILP hx
  rw [scheduleHoveringEnergy_eq_sum_flows, ilpObjective_def]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hActive
  · rcases hActive with ⟨i', hi', hle⟩
    have hDep : (flowNode (m := m) i', uavNode (n := n) j) ∈ relOfILP x :=
      hD ((flowNode_uavNode_mem_dependencyRel_iff passesThrough i' j).mpr hi')
    have hMem : (flowNode (m := m) i, uavNode (n := n) j) ∈ relOfILP x := by
      rcases lt_or_eq_of_le hle with hlt | hEq
      · have hFlow : (flowNode (m := m) i, flowNode (m := m) i') ∈ relOfILP x :=
          (inducedScheduleOfILP_spec hx i i').mpr hlt
        exact hR.trans (flowNode i) (flowNode i') (uavNode j) hFlow hDep
      · have hi : i = i' := (inducedScheduleOfILP hx).symm.injective hEq
        subst hi
        exact hDep
    have hOne : x (flowNode i) (uavNode j) = 1 := ((mem_relOfILP_iff x _ _).mp hMem).2
    rw [hOne, mul_one]
  · have hNonneg : 0 ≤ x (flowNode i) (uavNode j) := by
      rcases hx.binary (flowNode i) (uavNode j) (flowNode_ne_uavNode i j) with h0 | h1
      · linarith
      · linarith
    exact mul_nonneg (mul_nonneg (hT i) hNonneg) (hP j)

/-- For any feasible ILP solution `x` (with nonnegative flow handover durations `T` and UAV
hovering powers `P`), there exists a flow handover schedule `σ : Equiv.Perm (Fin n)` whose
hovering energy consumption is at most `ilpObjective T P x`. -/
theorem exists_schedule_le_ilpObjective {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    {T : Fin n → ℝ} {P : Fin m → ℝ} {x : Fin (n + m) → Fin (n + m) → ℝ}
    (hx : IsFeasibleILP passesThrough x)
    (hT : ∀ i : Fin n, 0 ≤ T i) (hP : ∀ j : Fin m, 0 ≤ P j) :
    ∃ σ : Equiv.Perm (Fin n),
      scheduleHoveringEnergy passesThrough T P σ ≤ ilpObjective T P x :=
  ⟨inducedScheduleOfILP hx, scheduleHoveringEnergy_inducedScheduleOfILP_le passesThrough hx hT hP⟩

/-! ### Optimality Equivalence Between the ILP and Handover Scheduling -/

/-- A variable matrix `x` is an optimal solution to the integer linear program if it is feasible
and minimizes `ilpObjective T P` over all feasible solutions. -/
def IsOptimalILP {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    (T : Fin n → ℝ) (P : Fin m → ℝ) (x : Fin (n + m) → Fin (n + m) → ℝ) : Prop :=
  IsFeasibleILP passesThrough x ∧
    ∀ y : Fin (n + m) → Fin (n + m) → ℝ,
      IsFeasibleILP passesThrough y → ilpObjective T P x ≤ ilpObjective T P y

/-- Characterization of `IsOptimalILP`. -/
theorem isOptimalILP_iff {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    (T : Fin n → ℝ) (P : Fin m → ℝ) (x : Fin (n + m) → Fin (n + m) → ℝ) :
    IsOptimalILP passesThrough T P x ↔
      IsFeasibleILP passesThrough x ∧
        ∀ y : Fin (n + m) → Fin (n + m) → ℝ,
          IsFeasibleILP passesThrough y → ilpObjective T P x ≤ ilpObjective T P y :=
  Iff.rfl

/-- Every optimal ILP solution is feasible. -/
theorem IsOptimalILP.feasible {n m : ℕ} {passesThrough : Fin n → Fin m → Prop}
    {T : Fin n → ℝ} {P : Fin m → ℝ} {x : Fin (n + m) → Fin (n + m) → ℝ}
    (hOpt : IsOptimalILP passesThrough T P x) :
    IsFeasibleILP passesThrough x :=
  ((isOptimalILP_iff passesThrough T P x).mp hOpt).1

/-- An optimal ILP solution has objective value at most that of any feasible ILP solution. -/
theorem IsOptimalILP.le_of_feasible {n m : ℕ} {passesThrough : Fin n → Fin m → Prop}
    {T : Fin n → ℝ} {P : Fin m → ℝ} {x : Fin (n + m) → Fin (n + m) → ℝ}
    (hOpt : IsOptimalILP passesThrough T P x) {y : Fin (n + m) → Fin (n + m) → ℝ}
    (hy : IsFeasibleILP passesThrough y) :
    ilpObjective T P x ≤ ilpObjective T P y :=
  ((isOptimalILP_iff passesThrough T P x).mp hOpt).2 y hy

/-- A flow handover schedule `σ : Equiv.Perm (Fin n)` is optimal if it minimizes
`scheduleHoveringEnergy passesThrough T P` over all permutations of `Fin n`. -/
def IsOptimalSchedule {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ τ : Equiv.Perm (Fin n),
    scheduleHoveringEnergy passesThrough T P σ ≤ scheduleHoveringEnergy passesThrough T P τ

/-- Characterization of `IsOptimalSchedule`. -/
theorem isOptimalSchedule_iff {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    IsOptimalSchedule passesThrough T P σ ↔
      ∀ τ : Equiv.Perm (Fin n),
        scheduleHoveringEnergy passesThrough T P σ ≤ scheduleHoveringEnergy passesThrough T P τ :=
  Iff.rfl

/-- Since `Equiv.Perm (Fin n)` is finite and nonempty, an optimal flow handover schedule always
exists. -/
theorem exists_isOptimalSchedule {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    [DecidableRel passesThrough] (T : Fin n → ℝ) (P : Fin m → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), IsOptimalSchedule passesThrough T P σ := by
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty :=
    ⟨Equiv.refl (Fin n), Finset.mem_univ _⟩
  obtain ⟨σ, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ (scheduleHoveringEnergy passesThrough T P) hne
  exact ⟨σ, fun τ ↦ hmin τ (Finset.mem_univ τ)⟩

/-- Under nonnegative handover durations `T` and UAV hovering powers `P`, the canonical ILP
solution associated with a schedule `σ` is ILP-optimal if and only if `σ` is an optimal flow
handover schedule. -/
theorem isOptimalILP_canonicalILPOfSchedule_iff {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    {T : Fin n → ℝ} {P : Fin m → ℝ}
    (hT : ∀ i : Fin n, 0 ≤ T i) (hP : ∀ j : Fin m, 0 ≤ P j)
    (σ : Equiv.Perm (Fin n)) :
    IsOptimalILP passesThrough T P (canonicalILPOfSchedule passesThrough σ) ↔
      IsOptimalSchedule passesThrough T P σ := by
  rw [isOptimalILP_iff, isOptimalSchedule_iff]
  constructor
  · rintro ⟨_, hmin⟩ τ
    have hle := hmin (canonicalILPOfSchedule passesThrough τ)
      (isFeasibleILP_canonicalILPOfSchedule passesThrough τ)
    simpa [ilpObjective_canonicalILPOfSchedule] using hle
  · intro hOpt
    refine ⟨isFeasibleILP_canonicalILPOfSchedule passesThrough σ, fun y hy ↦ ?_⟩
    rw [ilpObjective_canonicalILPOfSchedule]
    exact le_trans (hOpt (inducedScheduleOfILP hy))
      (scheduleHoveringEnergy_inducedScheduleOfILP_le passesThrough hy hT hP)

/-- Under nonnegative handover durations `T` and UAV hovering powers `P`, an optimal solution to
the integer linear program always exists. -/
theorem exists_isOptimalILP {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    {T : Fin n → ℝ} {P : Fin m → ℝ}
    (hT : ∀ i : Fin n, 0 ≤ T i) (hP : ∀ j : Fin m, 0 ≤ P j) :
    ∃ x : Fin (n + m) → Fin (n + m) → ℝ, IsOptimalILP passesThrough T P x := by
  classical
  obtain ⟨σ, hσ⟩ := exists_isOptimalSchedule passesThrough T P
  exact ⟨canonicalILPOfSchedule passesThrough σ,
    (isOptimalILP_canonicalILPOfSchedule_iff passesThrough hT hP σ).mpr hσ⟩

/-- Under nonnegative handover durations `T` and UAV hovering powers `P`, every optimal ILP
solution `x` induces an optimal flow handover schedule `inducedScheduleOfILP hOpt.feasible`. -/
theorem isOptimalSchedule_inducedScheduleOfILP_of_isOptimalILP {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    {T : Fin n → ℝ} {P : Fin m → ℝ} {x : Fin (n + m) → Fin (n + m) → ℝ}
    (hT : ∀ i : Fin n, 0 ≤ T i) (hP : ∀ j : Fin m, 0 ≤ P j)
    (hOpt : IsOptimalILP passesThrough T P x) :
    IsOptimalSchedule passesThrough T P (inducedScheduleOfILP hOpt.feasible) := by
  intro τ
  calc
    scheduleHoveringEnergy passesThrough T P (inducedScheduleOfILP hOpt.feasible)
        ≤ ilpObjective T P x :=
      scheduleHoveringEnergy_inducedScheduleOfILP_le passesThrough hOpt.feasible hT hP
    _ ≤ ilpObjective T P (canonicalILPOfSchedule passesThrough τ) :=
      hOpt.le_of_feasible (isFeasibleILP_canonicalILPOfSchedule passesThrough τ)
    _ = scheduleHoveringEnergy passesThrough T P τ :=
      ilpObjective_canonicalILPOfSchedule passesThrough T P τ

/-- Under nonnegative handover durations `T` and UAV hovering powers `P`, every optimal ILP
solution and every optimal flow handover schedule attain the exact same objective value. -/
theorem ilpObjective_eq_scheduleHoveringEnergy_of_isOptimal {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    {T : Fin n → ℝ} {P : Fin m → ℝ}
    {x : Fin (n + m) → Fin (n + m) → ℝ} {σ : Equiv.Perm (Fin n)}
    (hT : ∀ i : Fin n, 0 ≤ T i) (hP : ∀ j : Fin m, 0 ≤ P j)
    (hOptX : IsOptimalILP passesThrough T P x)
    (hOptS : IsOptimalSchedule passesThrough T P σ) :
    ilpObjective T P x = scheduleHoveringEnergy passesThrough T P σ := by
  apply le_antisymm
  · calc
      ilpObjective T P x ≤ ilpObjective T P (canonicalILPOfSchedule passesThrough σ) :=
        hOptX.le_of_feasible (isFeasibleILP_canonicalILPOfSchedule passesThrough σ)
      _ = scheduleHoveringEnergy passesThrough T P σ :=
        ilpObjective_canonicalILPOfSchedule passesThrough T P σ
  · exact le_trans (hOptS (inducedScheduleOfILP hOptX.feasible))
      (scheduleHoveringEnergy_inducedScheduleOfILP_le passesThrough hOptX.feasible hT hP)

/-- The image of `ilpObjective T P` over all feasible ILP solutions is nonempty. -/
theorem nonempty_ilpObjective_image {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    (T : Fin n → ℝ) (P : Fin m → ℝ) :
    (ilpObjective T P '' {x | IsFeasibleILP passesThrough x}).Nonempty := by
  classical
  exact ⟨ilpObjective T P (canonicalILPOfSchedule passesThrough (Equiv.refl (Fin n))),
    canonicalILPOfSchedule passesThrough (Equiv.refl (Fin n)),
    isFeasibleILP_canonicalILPOfSchedule passesThrough (Equiv.refl (Fin n)), rfl⟩

/-- Under nonnegative handover durations `T` and UAV hovering powers `P`, the image of
`ilpObjective T P` over all feasible ILP solutions is bounded below by `0`. -/
theorem bddBelow_ilpObjective_image {n m : ℕ} (passesThrough : Fin n → Fin m → Prop)
    {T : Fin n → ℝ} {P : Fin m → ℝ}
    (hT : ∀ i : Fin n, 0 ≤ T i) (hP : ∀ j : Fin m, 0 ≤ P j) :
    BddBelow (ilpObjective T P '' {x | IsFeasibleILP passesThrough x}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ilpObjective_nonneg hx hT hP

/-- Exact global optimality equivalence between the integer linear program and flow handover
scheduling: the infimum of `ilpObjective T P` over all feasible ILP solutions equals the infimum
of `scheduleHoveringEnergy passesThrough T P` over all schedules `σ : Equiv.Perm (Fin n)`. -/
theorem sInf_ilpObjective_eq_sInf_scheduleHoveringEnergy {n m : ℕ}
    (passesThrough : Fin n → Fin m → Prop) [DecidableRel passesThrough]
    {T : Fin n → ℝ} {P : Fin m → ℝ}
    (hT : ∀ i : Fin n, 0 ≤ T i) (hP : ∀ j : Fin m, 0 ≤ P j) :
    sInf (ilpObjective T P '' {x | IsFeasibleILP passesThrough x}) =
      sInf (Set.range (scheduleHoveringEnergy passesThrough T P)) := by
  obtain ⟨σ, hσ⟩ := exists_isOptimalSchedule passesThrough T P
  have hOptILP : IsOptimalILP passesThrough T P (canonicalILPOfSchedule passesThrough σ) :=
    (isOptimalILP_canonicalILPOfSchedule_iff passesThrough hT hP σ).mpr hσ
  have hLeastILP :
      IsLeast (ilpObjective T P '' {x | IsFeasibleILP passesThrough x})
        (ilpObjective T P (canonicalILPOfSchedule passesThrough σ)) := by
    refine ⟨⟨canonicalILPOfSchedule passesThrough σ, hOptILP.feasible, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hOptILP.le_of_feasible hy
  have hLeastSched :
      IsLeast (Set.range (scheduleHoveringEnergy passesThrough T P))
        (scheduleHoveringEnergy passesThrough T P σ) := by
    refine ⟨⟨σ, rfl⟩, ?_⟩
    rintro _ ⟨τ, rfl⟩
    exact hσ τ
  rw [hLeastILP.csInf_eq, hLeastSched.csInf_eq, ilpObjective_canonicalILPOfSchedule]

end Papers.arxiv_2504_07500

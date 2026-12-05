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

public import Papers.arxiv_2503_19685.Defs

/-!
# Mixed Integer Linear Programming Model for Maximum Flow with Conflicts

This module formalizes the Mixed Integer Linear Programming (MILP) formulation for the Maximum Flow
Problem with Conflict Constraints (MFPC) studied by Montemanni and Smith (`arXiv:2503.19685v1`),
proves its exact equivalence with the combinatorial `ConflictFlow` formulation, establishes
optimality robustness when the variable domain condition $z \ge 0$ is omitted from the linear
constraints, and analyzes the sink-variable discrepancy in the printed nodal flow-balance equation,
all under standard Lean axioms.

Given a finite directed graph $G = (V, A)$ with source $s \in V$, sink $t \in V$, arc capacities
$u_{ij} \in \mathbb{N}$, and conflict neighborhoods $\delta(i, j) \subseteq A$, the repaired MILP
introduces integer arc-flow variables $f_{ij} \ge 0$, binary arc-activation variables
$x_{ij} \in \{0, 1\}$, and a nonnegative total-flow variable $z \ge 0$, maximizing $z$ subject to:
1. Nodal flow balance $\sum_{(j,i) \in A} f_{ji} - \sum_{(i,j) \in A} f_{ij} = -z$ at $i = s$,
   $+z$ at $i = t$ (for $s \ne t$), and $0$ at all non-terminal vertices
   $i \in V \setminus \{s,t\}$;
2. Capacity-activation coupling $f_{ij} \le u_{ij} x_{ij}$ for all $(i, j) \in A$;
3. Pairwise conflict exclusion $x_{ij} + x_{kl} \le 1$ for all $(i, j) \in A$ and
   $(k, l) \in \delta(i, j)$;
4. Variable domains $f_{ij} \ge 0$, $x_{ij} \in \{0, 1\}$, and $z \ge 0$.

## Main declarations

* `Papers.arxiv_2503_19685.flowBalanceRHS`: right-hand side of the repaired nodal flow-balance
  equation (`-z` at `s`, `+z` at `t` when `t ≠ s`, and `0` elsewhere), together with its finite-sum
  identities `sum_flowBalanceRHS_of_ne` and `sum_flowBalanceRHS_self`.
* `Papers.arxiv_2503_19685.MILPSolution`: feasible solutions `(f, x, z)` of the repaired MILP
  formulation on canonical network carriers (`TauCeti.Assignment G.AdjHom ℤ`, `Arc G → ℤ`, `ℤ`).
* `Papers.arxiv_2503_19685.flow_balance_iff_arc_sums`: identification of the nodal flow-balance
  constraint with the explicit incoming-minus-outgoing arc-sum equation.
* `Papers.arxiv_2503_19685.MILPSolution.toConflictFlow`,
  `Papers.arxiv_2503_19685.ConflictFlow.toMILPSolution`,
  `Papers.arxiv_2503_19685.MILPSolution.IsStrictIndicator`,
  `Papers.arxiv_2503_19685.MILPSolution.tighten`,
  `Papers.arxiv_2503_19685.strictIndicatorMILPEquivConflictFlow`: two-way objective-preserving
  translations between MILP solutions and feasible conflict-free flows, indicator tightening, and
  the bijection between strict-indicator MILP solutions and `ConflictFlow`.
* `Papers.arxiv_2503_19685.MILPSolution.fixedIndicatorFlowEquiv`: for any fixed conflict-feasible
  binary indicator vector `x`, equivalence between MILP completions of `x` and classical flows on
  the active-arc subnetwork `maskedCap u {a | x a = 1}`.
* `Papers.arxiv_2503_19685.MILPSolution.IsOptimal`, `Papers.arxiv_2503_19685.maxMILPVal`,
  `Papers.arxiv_2503_19685.maxMILPVal_eq_maxConflictFlowVal`,
  `Papers.arxiv_2503_19685.MILPSolution.isOptimal_iff_toConflictFlow_isOptimal`: MILP optimality,
  unconditional attainment on finite networks, and equality of the optimal MILP and MFPC values.
* `Papers.arxiv_2503_19685.IsRawMILPFeasible`, `Papers.arxiv_2503_19685.IsRawMILPOptimal`,
  `Papers.arxiv_2503_19685.z_le_maxMILPVal_of_isRawMILPFeasible`: robustness of the MILP
  maximum when `0 ≤ z` is omitted from the constraint list.
* `Papers.arxiv_2503_19685.z_eq_zero_of_missing_sink_branch`,
  `Papers.arxiv_2503_19685.ConflictFlow.excessAt_sink_ne_flowBalanceRHS_of_ne`,
  `Papers.arxiv_2503_19685.erratumDigraph`: formal analysis and concrete counterexample for the
  printed sink-variable discrepancy.

## Source correspondence

* Section III ("A Mixed Integer Linear Programming Model"), Equations `(1)`–`(6)`
  of `arXiv:2503.19685v1`: objective `\max z`, nodal flow conservation, capacity-activation
  inequalities, pairwise conflict constraints, nonnegativity, and binary indicator integrality.

## Formalization Notes

* In `arXiv:2503.19685v1`, Section III, Equation `(2)`, the second branch of the piecewise nodal
  flow-balance right-hand side is printed as `+z` if `i = r`, where `r` is undeclared in the
  network `(V, A, s, t)` (whose sink is `t`). If `r ∉ V` so that `i = r` never holds on `V`, summing
  nodal excesses over `V` forces `z = 0` (`z_eq_zero_of_missing_sink_branch`); if `r ∈ V` is a
  vertex distinct from `t` (with `s ≠ t`), no positive-value feasible $s$–$t$ conflict-free flow
  satisfies the printed balance equation at `t`
  (`ConflictFlow.excessAt_sink_ne_flowBalanceRHS_of_ne`), and the resulting MILP maximizes $s$–$r$
  flow rather than $s$–$t$ flow (`erratumDigraph`). Replacing `i = r` by `i = t` in
  `flowBalanceRHS` restores exact equivalence with `ConflictFlow`.
-/

public section

namespace Papers.arxiv_2503_19685

open Finset

/-! ### Nodal flow-balance right-hand side -/

section FlowBalanceRHS

variable {V : Type*}

/-- The right-hand side of the nodal flow-balance equation for source `s`, sink `t`, and total flow
value `z`: equal to `-z` at `s`, `+z` at `t` when `t ≠ s`, and `0` at every other vertex. When
`s = t`, the source branch takes precedence and yields `-z` at `s` (forcing `z = 0` for any
balanced assignment). -/
noncomputable def flowBalanceRHS (s t : V) (z : ℤ) (i : V) : ℤ :=
  @ite _ (i = s) (Classical.dec _) (-z) (@ite _ (i = t) (Classical.dec _) z 0)

/-- Unfolding lemma for `flowBalanceRHS`. -/
theorem flowBalanceRHS_def (s t : V) (z : ℤ) (i : V) :
    flowBalanceRHS s t z i =
      @ite _ (i = s) (Classical.dec _) (-z) (@ite _ (i = t) (Classical.dec _) z 0) := by
  rfl

/-- With decidable vertex equality, `flowBalanceRHS` agrees with the standard nested conditional. -/
theorem flowBalanceRHS_eq_ite [DecidableEq V] (s t : V) (z : ℤ) (i : V) :
    flowBalanceRHS s t z i = if i = s then -z else if i = t then z else 0 := by
  by_cases his : i = s <;> by_cases hit : i = t <;> simp [flowBalanceRHS_def, his, hit]

/-- At the source vertex `s`, `flowBalanceRHS s t z s` equals `-z`. -/
@[simp, grind =]
theorem flowBalanceRHS_source (s t : V) (z : ℤ) :
    flowBalanceRHS s t z s = -z := by
  simp [flowBalanceRHS_def]

/-- When `s ≠ t`, at the sink vertex `t`, `flowBalanceRHS s t z t` equals `z`. -/
@[simp, grind =]
theorem flowBalanceRHS_sink {s t : V} (hst : s ≠ t) (z : ℤ) :
    flowBalanceRHS s t z t = z := by
  simp [flowBalanceRHS_def, hst.symm]

/-- At every non-terminal vertex `i` (`i ≠ s` and `i ≠ t`), `flowBalanceRHS s t z i` vanishes. -/
@[simp, grind =]
theorem flowBalanceRHS_other {s t i : V} (his : i ≠ s) (hit : i ≠ t) (z : ℤ) :
    flowBalanceRHS s t z i = 0 := by
  simp [flowBalanceRHS_def, his, hit]

/-- For zero flow value `z = 0`, `flowBalanceRHS s t 0` vanishes identically. -/
@[simp, grind =]
theorem flowBalanceRHS_zero (s t : V) (i : V) :
    flowBalanceRHS s t 0 i = 0 := by
  classical
  rw [flowBalanceRHS_def]
  split_ifs <;> simp

/-- Negating the flow parameter `z` negates `flowBalanceRHS` pointwise. -/
theorem flowBalanceRHS_neg (s t : V) (z : ℤ) (i : V) :
    flowBalanceRHS s t (-z) i = -flowBalanceRHS s t z i := by
  classical
  simp only [flowBalanceRHS_def]
  split_ifs <;> simp

/-- `flowBalanceRHS` is additive in the flow parameter `z`. -/
theorem flowBalanceRHS_add (s t : V) (z₁ z₂ : ℤ) (i : V) :
    flowBalanceRHS s t (z₁ + z₂) i = flowBalanceRHS s t z₁ i + flowBalanceRHS s t z₂ i := by
  classical
  simp only [flowBalanceRHS_def]
  split_ifs <;> omega

/-- When source and sink coincide, `flowBalanceRHS s s z i` equals `-z` at `s` and `0` elsewhere. -/
theorem flowBalanceRHS_self (s : V) (z : ℤ) (i : V) :
    flowBalanceRHS s s z i = @ite _ (i = s) (Classical.dec _) (-z) 0 := by
  by_cases his : i = s <;> simp [his]

/-- When `s ≠ t` on a finite vertex type, the sum of `flowBalanceRHS s t z i` over all vertices is
zero, matching global conservation of nodal excess. -/
theorem sum_flowBalanceRHS_of_ne [Fintype V] {s t : V} (hst : s ≠ t) (z : ℤ) :
    ∑ i : V, flowBalanceRHS s t z i = 0 := by
  classical
  rw [Fintype.sum_eq_add s t hst (fun i hi ↦ flowBalanceRHS_other hi.1 hi.2 z),
    flowBalanceRHS_source, flowBalanceRHS_sink hst, neg_add_cancel]

/-- When `s = t` on a finite vertex type, the sum of `flowBalanceRHS s s z i` over all vertices
equals `-z`. -/
@[simp]
theorem sum_flowBalanceRHS_self [Fintype V] (s : V) (z : ℤ) :
    ∑ i : V, flowBalanceRHS s s z i = -z := by
  rw [Fintype.sum_eq_single s (fun i his ↦ flowBalanceRHS_other his his z),
    flowBalanceRHS_source]

/-- Unified finite-sum formula for `flowBalanceRHS`: equal to `-z` if `s = t` and `0` if `s ≠ t`. -/
theorem sum_flowBalanceRHS [Fintype V] (s t : V) (z : ℤ) :
    ∑ i : V, flowBalanceRHS s t z i = @ite _ (s = t) (Classical.dec _) (-z) 0 := by
  by_cases hst : s = t
  · subst hst
    simp
  · simp [hst, sum_flowBalanceRHS_of_ne hst]

end FlowBalanceRHS

/-! ### Repaired MILP feasible solutions and structural properties -/

section MILPSolution

variable {V : Type*}

/-- Nodal flow balance `∀ i, TauCeti.excessAt f i = flowBalanceRHS s t z i` is equivalent to the
explicit incoming-minus-outgoing arc-sum equation at every vertex `i : V`. -/
theorem flow_balance_iff_arc_sums {G : Digraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (f : TauCeti.Assignment G.AdjHom ℤ) (s t : V) (z : ℤ) :
    (∀ i : V, TauCeti.excessAt f i = flowBalanceRHS s t z i) ↔
      ∀ i : V,
        (∑ a ∈ Finset.univ.filter (fun a : Arc G ↦ a.1.2 = i), arcFlow f a) -
          (∑ a ∈ Finset.univ.filter (fun a : Arc G ↦ a.1.1 = i), arcFlow f a) =
          if i = s then -z else if i = t then z else 0 := by
  refine forall_congr' fun i ↦ ?_
  rw [excessAt_eq_sum_incoming_sub_outgoing, flowBalanceRHS_eq_ite]

/-- A feasible solution `(f, x, z)` of the repaired Mixed Integer Linear Programming (MILP) model
for the Maximum Flow Problem with Conflict Constraints on a finite digraph `G` with capacities
`u : Arc G → ℕ`, conflict sets `δ : Arc G → Set (Arc G)`, source `s`, and sink `t`. -/
@[ext]
structure MILPSolution (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V) where
  /-- Integer flow assignment on the directed arcs of `G`. -/
  f : TauCeti.Assignment G.AdjHom ℤ
  /-- Binary arc-activation variables indexed by `Arc G`. -/
  x : Arc G → ℤ
  /-- Total $s$–$t$ flow value routed through the network. -/
  z : ℤ
  /-- Nodal flow conservation and terminal balance at every vertex `i : V`. -/
  flow_balance : ∀ i : V, TauCeti.excessAt f i = flowBalanceRHS s t z i
  /-- Capacity-activation coupling bounding arc flow by capacity times indicator. -/
  cap_activation : ∀ a : Arc G, arcFlow f a ≤ (u a : ℤ) * x a
  /-- Pairwise conflict exclusion forbidding simultaneous activation of conflicting arcs. -/
  conflict_le_one : ∀ ⦃a b : Arc G⦄, b ∈ δ a → x a + x b ≤ 1
  /-- Nonnegativity of flow on every arc. -/
  flow_nonneg : ∀ a : Arc G, 0 ≤ arcFlow f a
  /-- Binary integrality domain `x a ∈ {0, 1}` for every arc indicator variable. -/
  bin_var : ∀ a : Arc G, x a = 0 ∨ x a = 1
  /-- Nonnegativity of the total flow variable `z`. -/
  z_nonneg : 0 ≤ z

namespace MILPSolution

/-- The trivial MILP solution `(0, 0, 0)` with zero flow, zero arc indicators, and zero value. -/
def zero (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V) : MILPSolution G u δ s t where
  f := 0
  x := fun _ ↦ 0
  z := 0
  flow_balance i := by simp
  cap_activation a := by simp
  conflict_le_one _ _ _ := by omega
  flow_nonneg a := by simp
  bin_var _ := Or.inl rfl
  z_nonneg := le_rfl

section Basic

variable {G : Digraph V} [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
variable {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t : V}

/-- The flow assignment of `MILPSolution.zero` is `0`. -/
@[simp, grind =]
theorem zero_f : (zero G u δ s t).f = 0 := by
  rfl

/-- The indicator vector of `MILPSolution.zero` is identically `0`. -/
@[simp, grind =]
theorem zero_x : (zero G u δ s t).x = fun _ ↦ 0 := by
  rfl

/-- Evaluation of the indicator vector of `MILPSolution.zero` at an arc `a`. -/
theorem zero_x_apply (a : Arc G) : (zero G u δ s t).x a = 0 := by
  rfl

/-- The objective value of `MILPSolution.zero` is `0`. -/
@[simp, grind =]
theorem zero_z : (zero G u δ s t).z = 0 := by
  rfl

/-- Every feasible MILP solution satisfies the explicit incoming-minus-outgoing arc-sum balance
equation at each vertex `i : V`. -/
theorem flow_balance_arc_sums [DecidableEq V] [DecidableRel G.Adj]
    (sol : MILPSolution G u δ s t) (i : V) :
    (∑ a ∈ Finset.univ.filter (fun a : Arc G ↦ a.1.2 = i), arcFlow sol.f a) -
      (∑ a ∈ Finset.univ.filter (fun a : Arc G ↦ a.1.1 = i), arcFlow sol.f a) =
      if i = s then -sol.z else if i = t then sol.z else 0 := by
  have hinst :
      (fun v w ↦ PLift.fintypeProp (G.Adj v w)) = ‹∀ v w, Fintype (G.AdjHom v w)› := by
    funext v w
    exact Subsingleton.elim _ _
  have hbal : ∀ j : V,
      @TauCeti.excessAt V G.AdjHom ℤ _ (fun v w ↦ PLift.fintypeProp (G.Adj v w)) _ sol.f j =
        flowBalanceRHS s t sol.z j := by
    rw [hinst]
    exact sol.flow_balance
  exact (flow_balance_iff_arc_sums sol.f s t sol.z).1 hbal i

/-- The underlying arrow assignment of a feasible MILP solution is nonnegative. -/
theorem f_nonneg (sol : MILPSolution G u δ s t) : 0 ≤ sol.f := by
  intro i j e
  change 0 ≤ sol.f e
  rw [← arcFlow_mk sol.f i j e.down]
  exact sol.flow_nonneg ⟨(i, j), e.down⟩

/-- Every binary indicator variable `sol.x a` is nonnegative. -/
theorem x_nonneg (sol : MILPSolution G u δ s t) (a : Arc G) : 0 ≤ sol.x a := by
  rcases sol.bin_var a with h | h <;> omega

/-- Every binary indicator variable `sol.x a` is at most `1`. -/
theorem x_le_one (sol : MILPSolution G u δ s t) (a : Arc G) : sol.x a ≤ 1 := by
  rcases sol.bin_var a with h | h <;> omega

/-- Every binary indicator variable `sol.x a` lies in `Set.Icc 0 1`. -/
theorem x_mem_Icc (sol : MILPSolution G u δ s t) (a : Arc G) : sol.x a ∈ Set.Icc 0 1 :=
  ⟨sol.x_nonneg a, sol.x_le_one a⟩

/-- Any arc carrying strictly positive flow in a feasible MILP solution has active indicator
`sol.x a = 1`. -/
theorem x_eq_one_of_arcFlow_pos (sol : MILPSolution G u δ s t) {a : Arc G}
    (hpos : 0 < arcFlow sol.f a) : sol.x a = 1 := by
  rcases sol.bin_var a with hx0 | hx1
  · have hle := sol.cap_activation a
    rw [hx0, mul_zero] at hle
    exact False.elim (hpos.not_ge hle)
  · exact hx1

/-- Any arc carrying strictly positive flow in a feasible MILP solution must have strictly positive
capacity `0 < u a`. -/
theorem cap_pos_of_arcFlow_pos (sol : MILPSolution G u δ s t) {a : Arc G}
    (hpos : 0 < arcFlow sol.f a) : 0 < u a := by
  by_contra hcap
  have hu0 : u a = 0 := Nat.eq_zero_of_not_pos hcap
  have hle := sol.cap_activation a
  rw [hu0, Nat.cast_zero, zero_mul] at hle
  exact hpos.not_ge hle

/-- Any arc whose binary indicator vanishes (`sol.x a = 0`) carries zero flow. -/
theorem arcFlow_eq_zero_of_x_eq_zero (sol : MILPSolution G u δ s t) {a : Arc G}
    (hx : sol.x a = 0) : arcFlow sol.f a = 0 := by
  have hle := sol.cap_activation a
  rw [hx, mul_zero] at hle
  exact le_antisymm hle (sol.flow_nonneg a)

/-- On every arc `a`, the MILP flow is bounded above by the arc capacity `(u a : ℤ)`. -/
theorem arcFlow_le_cap (sol : MILPSolution G u δ s t) (a : Arc G) :
    arcFlow sol.f a ≤ (u a : ℤ) :=
  calc arcFlow sol.f a ≤ (u a : ℤ) * sol.x a := sol.cap_activation a
    _ ≤ (u a : ℤ) * 1 := mul_le_mul_of_nonneg_left (sol.x_le_one a) (Nat.cast_nonneg (u a))
    _ = (u a : ℤ) := mul_one _

/-- The arrow assignment `sol.f` is bounded above by `capAssignment u`. -/
theorem f_le_capAssignment (sol : MILPSolution G u δ s t) : sol.f ≤ capAssignment u := by
  intro i j e
  change sol.f e ≤ capAssignment u e
  rw [capAssignment_apply, ← arcFlow_mk sol.f i j e.down]
  exact sol.arcFlow_le_cap ⟨(i, j), e.down⟩

/-- If an arc `a` conflicts with itself (`a ∈ δ a`), its binary indicator in any feasible MILP
solution must be `0`. -/
theorem x_eq_zero_of_mem_self (sol : MILPSolution G u δ s t) {a : Arc G} (ha : a ∈ δ a) :
    sol.x a = 0 := by
  have hconf := sol.conflict_le_one ha
  rcases sol.bin_var a with hx0 | hx1 <;> omega

/-- The flow assignment of every feasible MILP solution is conflict-free with respect to `δ`. -/
theorem isConflictFree (sol : MILPSolution G u δ s t) : IsConflictFree δ sol.f := by
  rw [isConflictFree_def]
  intro a b hab ⟨ha, hb⟩
  have hxa := sol.x_eq_one_of_arcFlow_pos ha
  have hxb := sol.x_eq_one_of_arcFlow_pos hb
  have hle := sol.conflict_le_one hab
  omega

/-- When source and sink coincide (`s = t`), global excess conservation forces `sol.z = 0`. -/
theorem z_eq_zero_of_eq (sol : MILPSolution G u δ s t) (hst : s = t) : sol.z = 0 := by
  subst hst
  have hsum : ∑ i : V, TauCeti.excessAt sol.f i = -sol.z := by
    simp only [sol.flow_balance, sum_flowBalanceRHS_self]
  rw [TauCeti.sum_excessAt] at hsum
  omega

/-- For every feasible MILP solution (whether `s ≠ t` or `s = t`), the objective variable `sol.z`
equals the nodal excess `TauCeti.excessAt sol.f t` at the sink `t`. -/
theorem z_eq_excessAt_sink (sol : MILPSolution G u δ s t) :
    sol.z = TauCeti.excessAt sol.f t := by
  by_cases hst : s = t
  · subst hst
    rw [sol.flow_balance s, flowBalanceRHS_source, sol.z_eq_zero_of_eq rfl, neg_zero]
  · rw [sol.flow_balance t, flowBalanceRHS_sink hst]

/-- The nodal excess of `sol.f` at the sink `t` equals `sol.z`. -/
theorem excessAt_sink (sol : MILPSolution G u δ s t) :
    TauCeti.excessAt sol.f t = sol.z :=
  sol.z_eq_excessAt_sink.symm

/-- The nodal excess of `sol.f` at the source `s` equals `-sol.z`. -/
theorem excessAt_source (sol : MILPSolution G u δ s t) :
    TauCeti.excessAt sol.f s = -sol.z := by
  rw [sol.flow_balance s, flowBalanceRHS_source]

/-- At every non-terminal vertex `i` (`i ≠ s` and `i ≠ t`), the nodal excess of `sol.f` vanishes. -/
theorem conserve_nonterminal (sol : MILPSolution G u δ s t) (i : V) (his : i ≠ s) (hit : i ≠ t) :
    TauCeti.excessAt sol.f i = 0 := by
  rw [sol.flow_balance i, flowBalanceRHS_other his hit]

/-- Two feasible MILP solutions with identical flow assignment `f` and indicator vector `x` are
equal, because `z` is uniquely determined by `f` via `z_eq_excessAt_sink`. -/
theorem ext_f_x {sol₁ sol₂ : MILPSolution G u δ s t} (hf : sol₁.f = sol₂.f)
    (hx : sol₁.x = sol₂.x) : sol₁ = sol₂ := by
  refine MILPSolution.ext hf hx ?_
  rw [sol₁.z_eq_excessAt_sink, sol₂.z_eq_excessAt_sink, hf]

/-- The set `{a : Arc G | sol.x a = 1}` of arcs activated by the binary indicator variables of a
MILP solution. -/
def activeArcSet (sol : MILPSolution G u δ s t) : Set (Arc G) :=
  {a : Arc G | sol.x a = 1}

/-- Membership in `sol.activeArcSet` is equivalent to `sol.x a = 1`. -/
@[simp, grind =]
theorem mem_activeArcSet_iff (sol : MILPSolution G u δ s t) (a : Arc G) :
    a ∈ sol.activeArcSet ↔ sol.x a = 1 :=
  Iff.rfl

/-- The set of arcs with `sol.x a = 1` in any feasible MILP solution is a conflict-free arc set. -/
theorem isConflictFreeArcSet_activeArcSet (sol : MILPSolution G u δ s t) :
    IsConflictFreeArcSet δ sol.activeArcSet := by
  rw [isConflictFreeArcSet_def]
  intro a ha b hb hab
  have hle := sol.conflict_le_one hab
  rw [(sol.mem_activeArcSet_iff a).1 ha, (sol.mem_activeArcSet_iff b).1 hb] at hle
  omega

end Basic

end MILPSolution

/-- Every finite network admits at least the zero MILP solution `MILPSolution.zero`. -/
instance instInhabitedMILPSolution (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V) :
    Inhabited (MILPSolution G u δ s t) :=
  ⟨MILPSolution.zero G u δ s t⟩

end MILPSolution

/-! ### Two-way equivalence between `MILPSolution` and `ConflictFlow` -/

section Equivalence

variable {V : Type*}
variable {G : Digraph V} [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
variable {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t : V}

/-- Forget the binary indicator vector `x` of a feasible MILP solution to obtain a feasible
conflict-free $s$–$t$ flow with the same arrow assignment and total flow value `sol.z`. -/
def MILPSolution.toConflictFlow (sol : MILPSolution G u δ s t) : ConflictFlow G u δ s t where
  toFun := sol.f
  mem_Icc := ⟨sol.f_nonneg, sol.f_le_capAssignment⟩
  conserve v hvs hvt := sol.conserve_nonterminal v hvs hvt
  excessAt_sink_nonneg := by
    rw [sol.excessAt_sink]
    exact sol.z_nonneg
  conflictFree := by
    rw [← isConflictFree_def]
    exact sol.isConflictFree

/-- The underlying arrow assignment of `sol.toConflictFlow` is `sol.f`. -/
@[simp, grind =]
theorem MILPSolution.toConflictFlow_toFun (sol : MILPSolution G u δ s t) :
    sol.toConflictFlow.toFun = sol.f := by
  rfl

/-- The flow value of `sol.toConflictFlow` equals the MILP objective variable `sol.z`. -/
@[simp, grind =]
theorem MILPSolution.val_toConflictFlow (sol : MILPSolution G u δ s t) :
    sol.toConflictFlow.val = sol.z := by
  rw [ConflictFlow.val_eq_excessAt_sink, toConflictFlow_toFun, sol.excessAt_sink]

/-- Converting `MILPSolution.zero` to `ConflictFlow` yields `ConflictFlow.zero`. -/
@[simp]
theorem MILPSolution.toConflictFlow_zero :
    (MILPSolution.zero G u δ s t).toConflictFlow = ConflictFlow.zero G u δ s t := by
  ext : 1
  rw [toConflictFlow_toFun, zero_f, ConflictFlow.zero_toFun]

/-- Weak duality for MILP solutions: the objective value `sol.z` of any feasible MILP solution is
at most the capacity of every $s$–$t$ cut. -/
theorem MILPSolution.z_le_cut_arrowSum [DecidableEq V] (sol : MILPSolution G u δ s t)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    sol.z ≤ TauCeti.arrowSum (capAssignment u) S Sᶜ := by
  rw [← sol.val_toConflictFlow]
  exact sol.toConflictFlow.val_le_cut_arrowSum hs ht

/-- The positive-flow support of `sol.toConflictFlow` is contained in `sol.activeArcSet`. -/
theorem MILPSolution.support_subset_activeArcSet (sol : MILPSolution G u δ s t) :
    sol.toConflictFlow.support ⊆ sol.activeArcSet :=
  fun _ ha ↦ sol.x_eq_one_of_arcFlow_pos ((sol.toConflictFlow.mem_support_iff _).1 ha)

/-- A MILP solution satisfies the strict indicator property when `sol.x a` equals `1` if
`0 < arcFlow sol.f a` and `0` otherwise, matching the exact support indicator of positive flow. -/
def MILPSolution.IsStrictIndicator (sol : MILPSolution G u δ s t) : Prop :=
  ∀ a : Arc G, sol.x a = @ite _ (0 < arcFlow sol.f a) (Classical.dec _) 1 0

/-- Unfolding lemma for `MILPSolution.IsStrictIndicator`. -/
theorem MILPSolution.isStrictIndicator_def (sol : MILPSolution G u δ s t) :
    sol.IsStrictIndicator ↔
      ∀ a : Arc G, sol.x a = @ite _ (0 < arcFlow sol.f a) (Classical.dec _) 1 0 :=
  Iff.rfl

/-- Characterization of `IsStrictIndicator`: a feasible MILP solution has strict binary indicators
if and only if `sol.x a = 1 ↔ 0 < arcFlow sol.f a` holds for every arc `a`. -/
theorem MILPSolution.isStrictIndicator_iff (sol : MILPSolution G u δ s t) :
    sol.IsStrictIndicator ↔ ∀ a : Arc G, sol.x a = 1 ↔ 0 < arcFlow sol.f a := by
  classical
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · rw [h a]
    split_ifs with hpos <;> simp [hpos]
  · split_ifs with hpos
    · exact (h a).2 hpos
    · rcases sol.bin_var a with hx0 | hx1
      · exact hx0
      · exact False.elim (hpos ((h a).1 hx1))

/-- Under `IsStrictIndicator`, `sol.x a = 1` holds precisely when `0 < arcFlow sol.f a`. -/
theorem MILPSolution.IsStrictIndicator.x_eq_one_iff {sol : MILPSolution G u δ s t}
    (h : sol.IsStrictIndicator) (a : Arc G) :
    sol.x a = 1 ↔ 0 < arcFlow sol.f a :=
  (sol.isStrictIndicator_iff.1 h) a

/-- Under `IsStrictIndicator`, `sol.x a = 0` holds precisely when `arcFlow sol.f a = 0`. -/
theorem MILPSolution.IsStrictIndicator.x_eq_zero_iff {sol : MILPSolution G u δ s t}
    (h : sol.IsStrictIndicator) (a : Arc G) :
    sol.x a = 0 ↔ arcFlow sol.f a = 0 := by
  have hnonneg := sol.flow_nonneg a
  have h1 := h.x_eq_one_iff a
  rcases sol.bin_var a with hx0 | hx1 <;> omega

/-- Under `IsStrictIndicator`, `sol.activeArcSet` coincides with the positive-flow support
`sol.toConflictFlow.support`. -/
theorem MILPSolution.IsStrictIndicator.activeArcSet_eq_support {sol : MILPSolution G u δ s t}
    (h : sol.IsStrictIndicator) :
    sol.activeArcSet = sol.toConflictFlow.support := by
  ext a
  rw [MILPSolution.mem_activeArcSet_iff, ConflictFlow.mem_support_iff,
    MILPSolution.toConflictFlow_toFun]
  exact h.x_eq_one_iff a

/-- Two strict-indicator MILP solutions with the same flow assignment are equal. -/
theorem MILPSolution.ext_of_isStrictIndicator {sol₁ sol₂ : MILPSolution G u δ s t}
    (h₁ : sol₁.IsStrictIndicator) (h₂ : sol₂.IsStrictIndicator) (hf : sol₁.f = sol₂.f) :
    sol₁ = sol₂ := by
  refine MILPSolution.ext_f_x hf ?_
  funext a
  rw [h₁ a, h₂ a, hf]

/-- The zero MILP solution satisfies `IsStrictIndicator`. -/
@[simp]
theorem MILPSolution.isStrictIndicator_zero :
    (MILPSolution.zero G u δ s t).IsStrictIndicator := by
  intro a
  simp

/-- Lift any feasible conflict-free $s$–$t$ flow `cf` to a feasible MILP solution by setting
`f := cf.toFun`, `x a := if 0 < arcFlow cf.toFun a then 1 else 0`, and `z := cf.val`. This
construction requires no symmetry, irreflexivity, or positivity assumptions on `δ`, `u`, or
`s, t`. -/
noncomputable def ConflictFlow.toMILPSolution (cf : ConflictFlow G u δ s t) :
    MILPSolution G u δ s t where
  f := cf.toFun
  x a := @ite _ (0 < arcFlow cf.toFun a) (Classical.dec _) 1 0
  z := cf.val
  flow_balance i := by
    by_cases his : i = s
    · subst his
      rw [cf.excessAt_source, flowBalanceRHS_source]
    · by_cases hit : i = t
      · subst hit
        rw [cf.excessAt_sink, flowBalanceRHS_sink ( Ne.symm his )]
      · rw [cf.conserve_nonterminal i his hit, flowBalanceRHS_other his hit]
  cap_activation a := by
    classical
    split_ifs with hpos
    · rw [mul_one]
      exact cf.arcFlow_le_cap a
    · rw [mul_zero]
      exact not_lt.mp hpos
  conflict_le_one a b hab := by
    classical
    split_ifs with ha hb
    · exact False.elim (cf.conflictFree hab ⟨ha, hb⟩)
    · omega
    · omega
    · omega
  flow_nonneg a := cf.arcFlow_nonneg a
  bin_var a := by
    classical
    split_ifs <;> simp
  z_nonneg := cf.val_nonneg

/-- The flow assignment of `cf.toMILPSolution` is `cf.toFun`. -/
@[simp, grind =]
theorem ConflictFlow.toMILPSolution_f (cf : ConflictFlow G u δ s t) :
    cf.toMILPSolution.f = cf.toFun := by
  rfl

/-- Evaluation of the indicator vector of `cf.toMILPSolution` at an arc `a`. -/
theorem ConflictFlow.toMILPSolution_x (cf : ConflictFlow G u δ s t) (a : Arc G) :
    cf.toMILPSolution.x a = @ite _ (0 < arcFlow cf.toFun a) (Classical.dec _) 1 0 := by
  rfl

/-- The objective value of `cf.toMILPSolution` equals `cf.val`. -/
@[simp, grind =]
theorem ConflictFlow.toMILPSolution_z (cf : ConflictFlow G u δ s t) :
    cf.toMILPSolution.z = cf.val := by
  rfl

/-- Projecting `cf.toMILPSolution` back to `ConflictFlow` recovers `cf` identically. -/
@[simp, grind =]
theorem ConflictFlow.toConflictFlow_toMILPSolution (cf : ConflictFlow G u δ s t) :
    cf.toMILPSolution.toConflictFlow = cf := by
  ext : 1
  rfl

/-- Every MILP solution built via `ConflictFlow.toMILPSolution` satisfies `IsStrictIndicator`. -/
@[simp]
theorem ConflictFlow.isStrictIndicator_toMILPSolution (cf : ConflictFlow G u δ s t) :
    cf.toMILPSolution.IsStrictIndicator :=
  fun _ ↦ rfl

/-- Tighten the binary indicators of a MILP solution `sol` by zeroing out `x a` on every arc with
zero flow (`sol.toConflictFlow.toMILPSolution`), preserving both `f` and `z`. -/
noncomputable def MILPSolution.tighten (sol : MILPSolution G u δ s t) :
    MILPSolution G u δ s t :=
  sol.toConflictFlow.toMILPSolution

/-- Unfolding lemma for `MILPSolution.tighten`. -/
theorem MILPSolution.tighten_def (sol : MILPSolution G u δ s t) :
    sol.tighten = sol.toConflictFlow.toMILPSolution := by
  rfl

/-- Indicator tightening preserves the flow assignment `sol.f`. -/
@[simp, grind =]
theorem MILPSolution.tighten_f (sol : MILPSolution G u δ s t) :
    sol.tighten.f = sol.f := by
  rfl

/-- Indicator tightening preserves the objective value `sol.z`. -/
@[simp, grind =]
theorem MILPSolution.tighten_z (sol : MILPSolution G u δ s t) :
    sol.tighten.z = sol.z := by
  exact sol.val_toConflictFlow

/-- Indicator tightening preserves the induced `ConflictFlow`. -/
@[simp, grind =]
theorem MILPSolution.toConflictFlow_tighten (sol : MILPSolution G u δ s t) :
    sol.tighten.toConflictFlow = sol.toConflictFlow := by
  exact sol.toConflictFlow.toConflictFlow_toMILPSolution

/-- The tightened MILP solution always satisfies `IsStrictIndicator`. -/
@[simp]
theorem MILPSolution.isStrictIndicator_tighten (sol : MILPSolution G u δ s t) :
    sol.tighten.IsStrictIndicator :=
  sol.toConflictFlow.isStrictIndicator_toMILPSolution

/-- Tightening never increases any binary arc-indicator variable: `sol.tighten.x a ≤ sol.x a`. -/
theorem MILPSolution.tighten_x_le_apply (sol : MILPSolution G u δ s t) (a : Arc G) :
    sol.tighten.x a ≤ sol.x a := by
  classical
  change (@ite _ (0 < arcFlow sol.f a) (Classical.dec _) 1 0) ≤ sol.x a
  split_ifs with hpos
  · exact (sol.x_eq_one_of_arcFlow_pos hpos).ge
  · exact sol.x_nonneg a

/-- Pointwise inequality `sol.tighten.x ≤ sol.x` between the tightened and original indicators. -/
theorem MILPSolution.tighten_x_le (sol : MILPSolution G u δ s t) :
    sol.tighten.x ≤ sol.x :=
  fun a ↦ sol.tighten_x_le_apply a

/-- A MILP solution equals its tightening if and only if it satisfies `IsStrictIndicator`. -/
theorem MILPSolution.tighten_eq_self_iff (sol : MILPSolution G u δ s t) :
    sol.tighten = sol ↔ sol.IsStrictIndicator := by
  refine ⟨fun h ↦ h ▸ sol.isStrictIndicator_tighten, fun h ↦ ?_⟩
  exact MILPSolution.ext_of_isStrictIndicator sol.isStrictIndicator_tighten h rfl

end Equivalence

/-- Canonical equivalence between strict-indicator MILP solutions and feasible conflict-free
$s$–$t$ flows, preserving underlying arrow assignments and flow values in both directions. -/
noncomputable def strictIndicatorMILPEquivConflictFlow {V : Type*}
    (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V) :
    {sol : MILPSolution G u δ s t // sol.IsStrictIndicator} ≃ ConflictFlow G u δ s t where
  toFun sol := sol.1.toConflictFlow
  invFun cf := ⟨cf.toMILPSolution, cf.isStrictIndicator_toMILPSolution⟩
  left_inv sol := Subtype.ext (MILPSolution.ext_of_isStrictIndicator
    sol.1.toConflictFlow.isStrictIndicator_toMILPSolution sol.2 rfl)
  right_inv cf := cf.toConflictFlow_toMILPSolution

section EquivalenceAPI

variable {V : Type*}
variable {G : Digraph V} [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
variable {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t : V}

/-- Forward evaluation of `strictIndicatorMILPEquivConflictFlow` is
`MILPSolution.toConflictFlow`. -/
@[simp, grind =]
theorem strictIndicatorMILPEquivConflictFlow_apply
    (sol : {sol : MILPSolution G u δ s t // sol.IsStrictIndicator}) :
    strictIndicatorMILPEquivConflictFlow G u δ s t sol = sol.1.toConflictFlow := by
  rfl

/-- Inverse evaluation of `strictIndicatorMILPEquivConflictFlow` lifts `cf` via
`ConflictFlow.toMILPSolution`. -/
@[simp, grind =]
theorem strictIndicatorMILPEquivConflictFlow_symm_apply (cf : ConflictFlow G u δ s t) :
    (strictIndicatorMILPEquivConflictFlow G u δ s t).symm cf =
      ⟨cf.toMILPSolution, cf.isStrictIndicator_toMILPSolution⟩ := by
  rfl

/-- Underlying `MILPSolution` of `(strictIndicatorMILPEquivConflictFlow G u δ s t).symm cf`. -/
theorem coe_strictIndicatorMILPEquivConflictFlow_symm_apply (cf : ConflictFlow G u δ s t) :
    ((strictIndicatorMILPEquivConflictFlow G u δ s t).symm cf : MILPSolution G u δ s t) =
      cf.toMILPSolution := by
  rfl

/-! ### Fixed-indicator fiber equivalence (classical max-flow subproblem) -/

/-- Restrict a feasible MILP solution `sol` to a classical $s$–$t$ flow on the active-arc
subnetwork `maskedCap u sol.activeArcSet`. -/
noncomputable def MILPSolution.toMaskedFlow (sol : MILPSolution G u δ s t) :
    TauCeti.Flow (capAssignment (maskedCap u sol.activeArcSet)) s t :=
  sol.toConflictFlow.toMaskedFlow sol.support_subset_activeArcSet

/-- For any fixed binary vector `x : Arc G → ℤ` satisfying the pairwise conflict inequalities,
completing `x` to a feasible `MILPSolution G u δ s t` is canonically equivalent to choosing a
classical integer $s$–$t$ flow on the capacity-masked subnetwork `maskedCap u {a | x a = 1}`. -/
noncomputable def MILPSolution.fixedIndicatorFlowEquiv {x : Arc G → ℤ}
    (hx_bin : ∀ a : Arc G, x a = 0 ∨ x a = 1)
    (hx_conf : ∀ ⦃a b : Arc G⦄, b ∈ δ a → x a + x b ≤ 1) :
    {sol : MILPSolution G u δ s t // sol.x = x} ≃
      TauCeti.Flow (capAssignment (maskedCap u {a : Arc G | x a = 1})) s t where
  toFun sol := {
    toFun := sol.1.f
    mem_Icc := ⟨sol.1.f_nonneg, fun i j e ↦ by
      let a : Arc G := ⟨(i, j), e.down⟩
      change sol.1.f e ≤ capAssignment (maskedCap u {b : Arc G | x b = 1}) e
      rw [← arcFlow_mk sol.1.f i j e.down]
      by_cases ha : x a = 1
      · rw [capAssignment_apply, maskedCap_of_mem u ha]
        exact sol.1.arcFlow_le_cap a
      · have hx0 : sol.1.x a = 0 := by
          rw [sol.2]
          rcases hx_bin a with h0 | h1
          · exact h0
          · exact False.elim (ha h1)
        rw [capAssignment_apply, maskedCap_of_notMem u ha, Nat.cast_zero]
        exact (sol.1.arcFlow_eq_zero_of_x_eq_zero hx0).le⟩
    conserve := sol.1.conserve_nonterminal
    excessAt_sink_nonneg := by
      rw [sol.1.excessAt_sink]
      exact sol.1.z_nonneg }
  invFun fl := ⟨{
    f := fl.toFun
    x := x
    z := fl.val
    flow_balance := fun i ↦ by
      by_cases his : i = s
      · subst his
        rw [fl.excessAt_source, flowBalanceRHS_source]
      · by_cases hit : i = t
        · subst hit
          rw [TauCeti.BoundedFlow.val_def, flowBalanceRHS_sink (Ne.symm his)]
        · rw [fl.conserve i his hit, flowBalanceRHS_other his hit]
    cap_activation := fun a ↦ by
      have hle : arcFlow fl.toFun a ≤ (maskedCap u {b : Arc G | x b = 1} a : ℤ) := by
        rw [arcFlow_def, ← capAssignment_apply]
        exact fl.le_upper ⟨a.2⟩
      rcases hx_bin a with hx0 | hx1
      · have hnot : a ∉ ({b : Arc G | x b = 1} : Set (Arc G)) := by simp [hx0]
        rw [maskedCap_of_notMem u hnot, Nat.cast_zero] at hle
        rw [hx0, mul_zero]
        exact hle
      · have hmem : a ∈ ({b : Arc G | x b = 1} : Set (Arc G)) := hx1
        rw [maskedCap_of_mem u hmem] at hle
        rw [hx1, mul_one]
        exact hle
    conflict_le_one := hx_conf
    flow_nonneg := fun a ↦ by
      rw [arcFlow_def]
      exact fl.nonneg ⟨a.2⟩
    bin_var := hx_bin
    z_nonneg := fl.val_nonneg }, rfl⟩
  left_inv sol := Subtype.ext (MILPSolution.ext_f_x rfl sol.2.symm)
  right_inv fl := TauCeti.Flow.ext rfl

end EquivalenceAPI

/-! ### MILP optimality (`max z`), MFPC equivalence, and unguarded-`z` robustness -/

section Optimality

variable {V : Type*}

/-- A feasible MILP solution is optimal when its objective value `sol.z` is at least `sol'.z` for
every feasible `sol' : MILPSolution G u δ s t`. -/
def MILPSolution.IsOptimal {G : Digraph V} [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t : V}
    (sol : MILPSolution G u δ s t) : Prop :=
  ∀ sol' : MILPSolution G u δ s t, sol'.z ≤ sol.z

section OptimalAPI

variable {G : Digraph V} [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
variable {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t : V}

/-- Unfolding lemma for `MILPSolution.IsOptimal`. -/
theorem MILPSolution.isOptimal_def (sol : MILPSolution G u δ s t) :
    sol.IsOptimal ↔ ∀ sol' : MILPSolution G u δ s t, sol'.z ≤ sol.z :=
  Iff.rfl

/-- Characterization of `MILPSolution.IsOptimal`. -/
theorem MILPSolution.isOptimal_iff {sol : MILPSolution G u δ s t} :
    sol.IsOptimal ↔ ∀ sol' : MILPSolution G u δ s t, sol'.z ≤ sol.z :=
  Iff.rfl

/-- Any two optimal MILP solutions attain the same objective value `z`. -/
theorem MILPSolution.IsOptimal.z_eq {sol₁ sol₂ : MILPSolution G u δ s t}
    (h₁ : sol₁.IsOptimal) (h₂ : sol₂.IsOptimal) : sol₁.z = sol₂.z :=
  le_antisymm (h₂ sol₁) (h₁ sol₂)

/-- When source and sink coincide (`s = t`), every feasible MILP solution is optimal (with value
zero). -/
theorem MILPSolution.isOptimal_of_eq (hst : s = t) (sol : MILPSolution G u δ s t) :
    sol.IsOptimal :=
  fun sol' ↦ (sol'.z_eq_zero_of_eq hst).trans_le (sol.z_eq_zero_of_eq hst).ge

/-- A feasible MILP solution `sol` is optimal if and only if its induced conflict-free flow
`sol.toConflictFlow` is optimal for MFPC. -/
theorem MILPSolution.isOptimal_iff_toConflictFlow_isOptimal (sol : MILPSolution G u δ s t) :
    sol.IsOptimal ↔ sol.toConflictFlow.IsOptimal := by
  rw [MILPSolution.isOptimal_iff, ConflictFlow.isOptimal_iff]
  refine ⟨fun h cf' ↦ ?_, fun h sol' ↦ ?_⟩
  · rw [sol.val_toConflictFlow, ← cf'.toMILPSolution_z]
    exact h cf'.toMILPSolution
  · rw [← sol'.val_toConflictFlow, ← sol.val_toConflictFlow]
    exact h sol'.toConflictFlow

/-- A lifted conflict-free flow `cf.toMILPSolution` is MILP-optimal if and only if `cf` is optimal
for MFPC. -/
@[simp]
theorem ConflictFlow.isOptimal_toMILPSolution_iff (cf : ConflictFlow G u δ s t) :
    cf.toMILPSolution.IsOptimal ↔ cf.IsOptimal := by
  rw [MILPSolution.isOptimal_iff_toConflictFlow_isOptimal, cf.toConflictFlow_toMILPSolution]

/-- Indicator tightening preserves MILP optimality. -/
@[simp]
theorem MILPSolution.isOptimal_tighten_iff (sol : MILPSolution G u δ s t) :
    sol.tighten.IsOptimal ↔ sol.IsOptimal := by
  rw [isOptimal_iff_toConflictFlow_isOptimal, toConflictFlow_tighten,
    ← isOptimal_iff_toConflictFlow_isOptimal]

end OptimalAPI

/-- Unconditional existence of an optimal MILP solution on every finite network. -/
theorem MILPSolution.exists_isOptimal (G : Digraph V) [Fintype V]
    [∀ v w, Fintype (G.AdjHom v w)] (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V) :
    ∃ sol : MILPSolution G u δ s t, sol.IsOptimal := by
  obtain ⟨cf, hcf⟩ := ConflictFlow.exists_isOptimal G u δ s t
  exact ⟨cf.toMILPSolution, cf.isOptimal_toMILPSolution_iff.2 hcf⟩

/-- Unconditional existence of an optimal MILP solution that also satisfies the strict binary
indicator property `IsStrictIndicator`. -/
theorem MILPSolution.exists_isOptimal_and_isStrictIndicator (G : Digraph V) [Fintype V]
    [∀ v w, Fintype (G.AdjHom v w)] (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V) :
    ∃ sol : MILPSolution G u δ s t, sol.IsOptimal ∧ sol.IsStrictIndicator := by
  obtain ⟨cf, hcf⟩ := ConflictFlow.exists_isOptimal G u δ s t
  exact ⟨cf.toMILPSolution, cf.isOptimal_toMILPSolution_iff.2 hcf,
    cf.isStrictIndicator_toMILPSolution⟩

/-- The optimal objective value `\max z` of the repaired MILP formulation on `(G, u, δ, s, t)`. -/
noncomputable def maxMILPVal (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V) : ℤ :=
  (Classical.choose (MILPSolution.exists_isOptimal G u δ s t)).z

/-- When source and sink coincide, `maxMILPVal G u δ s s = 0`. -/
@[simp]
theorem maxMILPVal_self (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s : V) :
    maxMILPVal G u δ s s = 0 :=
  (Classical.choose (MILPSolution.exists_isOptimal G u δ s s)).z_eq_zero_of_eq rfl

section MaxMILPVal

variable {G : Digraph V} [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
variable {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t : V}

/-- Some optimal MILP solution attains `maxMILPVal G u δ s t`. -/
theorem exists_isOptimal_z_eq_maxMILPVal :
    ∃ sol : MILPSolution G u δ s t, sol.IsOptimal ∧ sol.z = maxMILPVal G u δ s t :=
  ⟨Classical.choose (MILPSolution.exists_isOptimal G u δ s t),
    Classical.choose_spec (MILPSolution.exists_isOptimal G u δ s t), rfl⟩

/-- Every feasible MILP solution has objective value at most `maxMILPVal G u δ s t`. -/
theorem MILPSolution.z_le_maxMILPVal (sol : MILPSolution G u δ s t) :
    sol.z ≤ maxMILPVal G u δ s t :=
  (Classical.choose_spec (MILPSolution.exists_isOptimal G u δ s t)) sol

/-- A feasible MILP solution is optimal if and only if its objective value equals
`maxMILPVal G u δ s t`. -/
theorem MILPSolution.isOptimal_iff_z_eq_maxMILPVal (sol : MILPSolution G u δ s t) :
    sol.IsOptimal ↔ sol.z = maxMILPVal G u δ s t := by
  obtain ⟨sol₀, hopt₀, hz₀⟩ :=
    exists_isOptimal_z_eq_maxMILPVal (G := G) (u := u) (δ := δ) (s := s) (t := t)
  refine ⟨fun h ↦ hz₀ ▸ h.z_eq hopt₀, fun h sol' ↦ ?_⟩
  rw [h]
  exact sol'.z_le_maxMILPVal

/-- The optimal MILP value `maxMILPVal G u δ s t` is always nonnegative. -/
theorem maxMILPVal_nonneg : 0 ≤ maxMILPVal G u δ s t := by
  have hle := (MILPSolution.zero G u δ s t).z_le_maxMILPVal
  rwa [MILPSolution.zero_z] at hle

end MaxMILPVal

/-- Fundamental equivalence of optimal values: the maximum objective value `maxMILPVal` of the
repaired MILP equals the maximum conflict-free $s$–$t$ flow value `maxConflictFlowVal`. -/
theorem maxMILPVal_eq_maxConflictFlowVal (G : Digraph V) [Fintype V]
    [∀ v w, Fintype (G.AdjHom v w)] (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V) :
    maxMILPVal G u δ s t = maxConflictFlowVal G u δ s t := by
  obtain ⟨sol, hopt, hz⟩ :=
    exists_isOptimal_z_eq_maxMILPVal (G := G) (u := u) (δ := δ) (s := s) (t := t)
  have hcf_opt : sol.toConflictFlow.IsOptimal :=
    sol.isOptimal_iff_toConflictFlow_isOptimal.1 hopt
  have hcf_val : sol.toConflictFlow.val = maxConflictFlowVal G u δ s t :=
    (ConflictFlow.isOptimal_iff_val_eq_maxConflictFlowVal sol.toConflictFlow).1 hcf_opt
  rw [← hz, ← sol.val_toConflictFlow, hcf_val]

section MaxMILPValBounds

variable {G : Digraph V} [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
variable {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t : V}

/-- Weak min-cut bound for the MILP optimum: `maxMILPVal G u δ s t` is bounded above by the
capacity of every $s$–$t$ cut. -/
theorem maxMILPVal_le_cut_arrowSum [DecidableEq V] {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    maxMILPVal G u δ s t ≤ TauCeti.arrowSum (capAssignment u) S Sᶜ := by
  rw [maxMILPVal_eq_maxConflictFlowVal]
  exact maxConflictFlowVal_le_cut_arrowSum hs ht

/-- Antitonicity of `maxMILPVal` with respect to conflict neighborhoods. -/
theorem maxMILPVal_anti_conflict {δ₁ δ₂ : Arc G → Set (Arc G)}
    (hδ : ∀ a : Arc G, δ₁ a ⊆ δ₂ a) :
    maxMILPVal G u δ₂ s t ≤ maxMILPVal G u δ₁ s t := by
  rw [maxMILPVal_eq_maxConflictFlowVal, maxMILPVal_eq_maxConflictFlowVal]
  exact maxConflictFlowVal_anti_conflict hδ

/-- Monotonicity of `maxMILPVal` with respect to arc capacities. -/
theorem maxMILPVal_mono_cap {u₁ u₂ : Arc G → ℕ} (hu : ∀ a : Arc G, u₁ a ≤ u₂ a) :
    maxMILPVal G u₁ δ s t ≤ maxMILPVal G u₂ δ s t := by
  rw [maxMILPVal_eq_maxConflictFlowVal, maxMILPVal_eq_maxConflictFlowVal]
  exact maxConflictFlowVal_mono_cap hu

end MaxMILPValBounds

/-! ### Robustness without explicit `0 ≤ z` (`IsRawMILPFeasible`) -/

/-- Raw linear-integer feasibility of `(f, x, z)` imposing only nodal flow balance, capacity
activation, pairwise conflict exclusion, arc-flow nonnegativity, and binary indicator integrality,
with arbitrary signed `z : ℤ` (omitting `0 ≤ z`). -/
def IsRawMILPFeasible (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V)
    (f : TauCeti.Assignment G.AdjHom ℤ) (x : Arc G → ℤ) (z : ℤ) : Prop :=
  (∀ i : V, TauCeti.excessAt f i = flowBalanceRHS s t z i) ∧
    (∀ a : Arc G, arcFlow f a ≤ (u a : ℤ) * x a) ∧
    (∀ ⦃a b : Arc G⦄, b ∈ δ a → x a + x b ≤ 1) ∧
    (∀ a : Arc G, 0 ≤ arcFlow f a) ∧
    (∀ a : Arc G, x a = 0 ∨ x a = 1)

/-- Optimality of a raw-feasible triple `(f, x, z)` maximizing `z` over all triples satisfying
`IsRawMILPFeasible` without an explicit `0 ≤ z` hypothesis. -/
def IsRawMILPOptimal (G : Digraph V) [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
    (u : Arc G → ℕ) (δ : Arc G → Set (Arc G)) (s t : V)
    (f : TauCeti.Assignment G.AdjHom ℤ) (x : Arc G → ℤ) (z : ℤ) : Prop :=
  IsRawMILPFeasible G u δ s t f x z ∧
    ∀ (f' : TauCeti.Assignment G.AdjHom ℤ) (x' : Arc G → ℤ) (z' : ℤ),
      IsRawMILPFeasible G u δ s t f' x' z' → z' ≤ z

section RawMILP

variable {G : Digraph V} [Fintype V] [∀ v w, Fintype (G.AdjHom v w)]
variable {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t : V}

/-- Unfolding lemma for `IsRawMILPFeasible`. -/
theorem isRawMILPFeasible_def (f : TauCeti.Assignment G.AdjHom ℤ) (x : Arc G → ℤ) (z : ℤ) :
    IsRawMILPFeasible G u δ s t f x z ↔
      (∀ i : V, TauCeti.excessAt f i = flowBalanceRHS s t z i) ∧
        (∀ a : Arc G, arcFlow f a ≤ (u a : ℤ) * x a) ∧
        (∀ ⦃a b : Arc G⦄, b ∈ δ a → x a + x b ≤ 1) ∧
        (∀ a : Arc G, 0 ≤ arcFlow f a) ∧
        (∀ a : Arc G, x a = 0 ∨ x a = 1) :=
  Iff.rfl

/-- Every `MILPSolution` satisfies `IsRawMILPFeasible`. -/
theorem MILPSolution.isRawMILPFeasible (sol : MILPSolution G u δ s t) :
    IsRawMILPFeasible G u δ s t sol.f sol.x sol.z :=
  ⟨sol.flow_balance, sol.cap_activation, sol.conflict_le_one, sol.flow_nonneg, sol.bin_var⟩

/-- Bundle a raw-feasible triple `(f, x, z)` with `0 ≤ z` into a `MILPSolution`. -/
def MILPSolution.ofIsRawMILPFeasible {f : TauCeti.Assignment G.AdjHom ℤ} {x : Arc G → ℤ} {z : ℤ}
    (hraw : IsRawMILPFeasible G u δ s t f x z) (hz : 0 ≤ z) :
    MILPSolution G u δ s t where
  f := f
  x := x
  z := z
  flow_balance := hraw.1
  cap_activation := hraw.2.1
  conflict_le_one := hraw.2.2.1
  flow_nonneg := hraw.2.2.2.1
  bin_var := hraw.2.2.2.2
  z_nonneg := hz

/-- The zero triple `(0, 0, 0)` satisfies `IsRawMILPFeasible` on every finite network. -/
theorem isRawMILPFeasible_zero :
    IsRawMILPFeasible G u δ s t 0 (fun _ ↦ 0) 0 :=
  (MILPSolution.zero G u δ s t).isRawMILPFeasible

/-- Every raw-feasible triple `(f, x, z)` (even without assuming `0 ≤ z`) has `z` bounded above by
`maxMILPVal G u δ s t`. -/
theorem z_le_maxMILPVal_of_isRawMILPFeasible {f : TauCeti.Assignment G.AdjHom ℤ}
    {x : Arc G → ℤ} {z : ℤ} (hraw : IsRawMILPFeasible G u δ s t f x z) :
    z ≤ maxMILPVal G u δ s t := by
  by_cases hz : 0 ≤ z
  · exact (MILPSolution.ofIsRawMILPFeasible hraw hz).z_le_maxMILPVal
  · exact (le_of_not_ge hz).trans maxMILPVal_nonneg

/-- Unfolding lemma for `IsRawMILPOptimal`. -/
theorem isRawMILPOptimal_def (f : TauCeti.Assignment G.AdjHom ℤ) (x : Arc G → ℤ) (z : ℤ) :
    IsRawMILPOptimal G u δ s t f x z ↔
      IsRawMILPFeasible G u δ s t f x z ∧
        ∀ (f' : TauCeti.Assignment G.AdjHom ℤ) (x' : Arc G → ℤ) (z' : ℤ),
          IsRawMILPFeasible G u δ s t f' x' z' → z' ≤ z :=
  Iff.rfl

/-- Any triple `(f, x, z)` maximizing `z` over `IsRawMILPFeasible` automatically satisfies `0 ≤ z`,
because `(0, 0, 0)` is raw-feasible. -/
theorem IsRawMILPOptimal.z_nonneg {f : TauCeti.Assignment G.AdjHom ℤ} {x : Arc G → ℤ} {z : ℤ}
    (hopt : IsRawMILPOptimal G u δ s t f x z) : 0 ≤ z :=
  hopt.2 0 (fun _ ↦ 0) 0 isRawMILPFeasible_zero

/-- Lift any raw-optimal triple `(f, x, z)` to a `MILPSolution G u δ s t`. -/
def IsRawMILPOptimal.toMILPSolution {f : TauCeti.Assignment G.AdjHom ℤ} {x : Arc G → ℤ} {z : ℤ}
    (hopt : IsRawMILPOptimal G u δ s t f x z) : MILPSolution G u δ s t :=
  MILPSolution.ofIsRawMILPFeasible hopt.1 hopt.z_nonneg

/-- Any raw-optimal triple `(f, x, z)` has `z = maxMILPVal G u δ s t`. -/
theorem IsRawMILPOptimal.z_eq_maxMILPVal {f : TauCeti.Assignment G.AdjHom ℤ} {x : Arc G → ℤ}
    {z : ℤ} (hopt : IsRawMILPOptimal G u δ s t f x z) :
    z = maxMILPVal G u δ s t := by
  obtain ⟨sol, -, hz⟩ :=
    exists_isOptimal_z_eq_maxMILPVal (G := G) (u := u) (δ := δ) (s := s) (t := t)
  refine le_antisymm (z_le_maxMILPVal_of_isRawMILPFeasible hopt.1) ?_
  rw [← hz]
  exact hopt.2 sol.f sol.x sol.z sol.isRawMILPFeasible

/-- Any raw-optimal triple `(f, x, z)` attains `z = maxConflictFlowVal G u δ s t`. -/
theorem IsRawMILPOptimal.z_eq_maxConflictFlowVal {f : TauCeti.Assignment G.AdjHom ℤ}
    {x : Arc G → ℤ} {z : ℤ} (hopt : IsRawMILPOptimal G u δ s t f x z) :
    z = maxConflictFlowVal G u δ s t := by
  rw [hopt.z_eq_maxMILPVal, maxMILPVal_eq_maxConflictFlowVal]

/-- The `MILPSolution` lifted from a raw-optimal triple is optimal in `MILPSolution`. -/
theorem IsRawMILPOptimal.isOptimal_toMILPSolution {f : TauCeti.Assignment G.AdjHom ℤ}
    {x : Arc G → ℤ} {z : ℤ} (hopt : IsRawMILPOptimal G u δ s t f x z) :
    hopt.toMILPSolution.IsOptimal :=
  (MILPSolution.isOptimal_iff_z_eq_maxMILPVal hopt.toMILPSolution).2 hopt.z_eq_maxMILPVal

/-- Conversely, every optimal `MILPSolution` is also optimal over all raw-feasible triples. -/
theorem MILPSolution.IsOptimal.isRawMILPOptimal {sol : MILPSolution G u δ s t}
    (hopt : sol.IsOptimal) : IsRawMILPOptimal G u δ s t sol.f sol.x sol.z := by
  refine ⟨sol.isRawMILPFeasible, fun f' x' z' hraw ↦ ?_⟩
  rw [(MILPSolution.isOptimal_iff_z_eq_maxMILPVal sol).1 hopt]
  exact z_le_maxMILPVal_of_isRawMILPFeasible hraw

/-- Unconditional existence of a raw-optimal triple `(f, x, z)` on every finite network. -/
theorem exists_isRawMILPOptimal :
    ∃ (f : TauCeti.Assignment G.AdjHom ℤ) (x : Arc G → ℤ) (z : ℤ),
      IsRawMILPOptimal G u δ s t f x z := by
  obtain ⟨sol, hopt⟩ := MILPSolution.exists_isOptimal G u δ s t
  exact ⟨sol.f, sol.x, sol.z, hopt.isRawMILPOptimal⟩

end RawMILP

end Optimality

/-! ### Formal erratum analysis and counterexample for the printed sink-variable condition -/

section ErratumAnalysis

variable {V : Type*}

/-- Missing-sink-branch analysis: if the sink branch of the nodal flow-balance equation is absent on
`V` (so that `TauCeti.excessAt f i = -z` at `i = s` and `0` at all `i ≠ s`), summing nodal excesses
over `V` forces `z = 0`. -/
theorem z_eq_zero_of_missing_sink_branch {G : Digraph V} [Fintype V]
    [∀ v w, Fintype (G.AdjHom v w)] (f : TauCeti.Assignment G.AdjHom ℤ) (s : V) (z : ℤ)
    (hbal : ∀ i : V, TauCeti.excessAt f i = @ite _ (i = s) (Classical.dec _) (-z) 0) :
    z = 0 := by
  have hsum : ∑ i : V, TauCeti.excessAt f i = -z := by
    rw [Fintype.sum_eq_single s (fun i his ↦ by simp [hbal i, his]), hbal s]
    simp
  rw [TauCeti.sum_excessAt] at hsum
  omega

/-- Under the missing-sink-branch balance equation, every vertex has zero nodal excess. -/
theorem excessAt_eq_zero_of_missing_sink_branch {G : Digraph V} [Fintype V]
    [∀ v w, Fintype (G.AdjHom v w)] (f : TauCeti.Assignment G.AdjHom ℤ) (s : V) (z : ℤ)
    (hbal : ∀ i : V, TauCeti.excessAt f i = @ite _ (i = s) (Classical.dec _) (-z) 0) (i : V) :
    TauCeti.excessAt f i = 0 := by
  have hz : z = 0 := z_eq_zero_of_missing_sink_branch f s z hbal
  rw [hbal i, hz, neg_zero]
  classical
  split_ifs <;> rfl

/-- Whenever a network admits a strictly positive conflict-free $s$–$t$ flow
(`0 < maxConflictFlowVal G u δ s t`), no arrow assignment satisfying the missing-sink-branch
equation can attain `maxConflictFlowVal G u δ s t`. -/
theorem not_exists_missing_sink_branch_eq_maxConflictFlowVal {G : Digraph V} [Fintype V]
    [∀ v w, Fintype (G.AdjHom v w)] {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t : V}
    (hpos : 0 < maxConflictFlowVal G u δ s t) :
    ¬ ∃ f : TauCeti.Assignment G.AdjHom ℤ,
        ∀ i : V, TauCeti.excessAt f i =
          @ite _ (i = s) (Classical.dec _) (-maxConflictFlowVal G u δ s t) 0 := by
  rintro ⟨f, hf⟩
  have hz := z_eq_zero_of_missing_sink_branch f s (maxConflictFlowVal G u δ s t) hf
  exact hpos.ne' hz

/-- Misdirected-sink analysis: if `s ≠ t` and `r ∈ V` satisfies `r ≠ t`, then for every feasible
conflict-free $s$–$t$ flow `cf` of strictly positive value `0 < cf.val`, the excess at `t` disagrees
with `flowBalanceRHS s r cf.val t`. -/
theorem ConflictFlow.excessAt_sink_ne_flowBalanceRHS_of_ne {G : Digraph V} [Fintype V]
    [∀ v w, Fintype (G.AdjHom v w)] {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t r : V}
    (hst : s ≠ t) (hrt : r ≠ t) {cf : ConflictFlow G u δ s t} (hpos : 0 < cf.val) :
    TauCeti.excessAt cf.toFun t ≠ flowBalanceRHS s r cf.val t := by
  rw [cf.excessAt_sink, flowBalanceRHS_other hst.symm hrt.symm]
  exact hpos.ne'

/-- Consequently, when `s ≠ t` and `r ≠ t`, no positive-value feasible $s$–$t$ conflict-free flow
satisfies the nodal flow-balance system with sink vertex `r` in place of `t`. -/
theorem ConflictFlow.not_forall_excessAt_eq_flowBalanceRHS_of_ne {G : Digraph V} [Fintype V]
    [∀ v w, Fintype (G.AdjHom v w)] {u : Arc G → ℕ} {δ : Arc G → Set (Arc G)} {s t r : V}
    (hst : s ≠ t) (hrt : r ≠ t) {cf : ConflictFlow G u δ s t} (hpos : 0 < cf.val) :
    ¬ ∀ i : V, TauCeti.excessAt cf.toFun i = flowBalanceRHS s r cf.val i :=
  fun h ↦ cf.excessAt_sink_ne_flowBalanceRHS_of_ne hst hrt hpos (h t)

/-! #### Concrete three-vertex counterexample satisfying all standing network hypotheses -/

/-- Three-vertex loopless, weakly connected digraph on `Fin 3` with source `0`, non-sink vertex `1`,
and sink `2`, having directed arcs `0 → 2` and `0 → 1`. -/
def erratumDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 1)

/-- Decidable adjacency on `erratumDigraph`. -/
instance instDecidableRelErratumDigraphAdj : DecidableRel erratumDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 1)))

/-- Strictly positive integer arc capacities on `erratumDigraph`: capacity `5` on `0 → 2` and
capacity `2` on `0 → 1`. -/
def erratumCap (a : Arc erratumDigraph) : ℕ :=
  if a.1.2 = 2 then 5 else 2

/-- Every arc of `erratumDigraph` has strictly positive capacity (`0 < erratumCap a`). -/
theorem erratumCap_pos (a : Arc erratumDigraph) : 0 < erratumCap a := by
  unfold erratumCap
  split_ifs <;> omega

/-- Nonempty symmetric, irreflexive conflict relation on `erratumDigraph` placing the two distinct
arcs `0 → 2` and `0 → 1` in mutual conflict. -/
def erratumConflict (a : Arc erratumDigraph) : Set (Arc erratumDigraph) :=
  {b : Arc erratumDigraph | b ≠ a}

/-- `erratumConflict` is symmetric and irreflexive. -/
theorem isSymmetricIrreflConflict_erratumConflict :
    IsSymmetricIrreflConflict erratumConflict := by
  rw [isSymmetricIrreflConflict_def]
  exact ⟨fun _ _ ↦ ne_comm, fun _ h ↦ h rfl⟩

/-- Feasible conflict-free flow on `erratumDigraph` from `s = 0` to `t = 2` sending `5` units along
the arc `0 → 2` and `0` units along `0 → 1`. -/
noncomputable def erratumOptConflictFlow :
    ConflictFlow erratumDigraph erratumCap erratumConflict 0 2 where
  toFun := TauCeti.Assignment.single (⟨Or.inl ⟨rfl, rfl⟩⟩ : erratumDigraph.AdjHom 0 2) 5
  mem_Icc := ⟨fun u v e ↦ by
      by_cases h : (⟨u, v, e⟩ : Σ a b, erratumDigraph.AdjHom a b) =
          ⟨0, 2, ⟨Or.inl ⟨rfl, rfl⟩⟩⟩
      · cases h
        simp
      · simp [TauCeti.Assignment.single_apply_of_ne _ _ h],
    fun u v e ↦ by
      by_cases h : (⟨u, v, e⟩ : Σ a b, erratumDigraph.AdjHom a b) =
          ⟨0, 2, ⟨Or.inl ⟨rfl, rfl⟩⟩⟩
      · cases h
        simp [capAssignment_apply, erratumCap]
      · rw [TauCeti.Assignment.single_apply_of_ne _ _ h]
        exact capAssignment_nonneg erratumCap u v e⟩
  conserve v hv0 hv2 := by
    rw [TauCeti.excessAt_def, TauCeti.sum_sum_single_in, TauCeti.sum_sum_single_out]
    simp [hv0, hv2]
  excessAt_sink_nonneg := by
    rw [TauCeti.excessAt_def, TauCeti.sum_sum_single_in, TauCeti.sum_sum_single_out]
    decide
  conflictFree a b hab := by
    rintro ⟨ha, hb⟩
    rcases a with ⟨⟨ua, va⟩, ha_adj⟩
    rcases b with ⟨⟨ub, vb⟩, hb_adj⟩
    dsimp only [erratumDigraph] at ha_adj hb_adj
    rcases ha_adj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hb_adj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab rfl
    · rw [arcFlow_def, TauCeti.Assignment.single_apply_of_ne _ _ (by decide)] at hb
      exact lt_irrefl 0 hb
    · rw [arcFlow_def, TauCeti.Assignment.single_apply_of_ne _ _ (by decide)] at ha
      exact lt_irrefl 0 ha
    · exact hab rfl

/-- `erratumOptConflictFlow` routes flow value `5` from `s = 0` to `t = 2`. -/
@[simp]
theorem val_erratumOptConflictFlow : erratumOptConflictFlow.val = 5 := by
  rw [ConflictFlow.val_eq_excessAt_sink, erratumOptConflictFlow, TauCeti.excessAt_def,
    TauCeti.sum_sum_single_in, TauCeti.sum_sum_single_out]
  decide

/-- On `(erratumDigraph, erratumCap, erratumConflict)` with source `0` and sink `2`, the maximum
conflict-free flow value (and repaired MILP optimal value) equals `5`. -/
theorem maxConflictFlowVal_erratum_eq_five :
    maxConflictFlowVal erratumDigraph erratumCap erratumConflict 0 2 = 5 := by
  refine le_antisymm ?_ ?_
  · have hcut := maxConflictFlowVal_le_cut_arrowSum
      (G := erratumDigraph) (u := erratumCap) (δ := erratumConflict) (s := 0) (t := 2)
      (S := ({0, 1} : Finset (Fin 3))) (by decide) (by decide)
    have hsum : TauCeti.arrowSum (capAssignment erratumCap)
        ({0, 1} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3))ᶜ = 5 := by
      simp only [arrowSum_eq_sum_arcFlow, arcFlow_capAssignment]
      decide
    rwa [hsum] at hcut
  · rw [← val_erratumOptConflictFlow]
    exact erratumOptConflictFlow.val_le_maxConflictFlowVal

/-- If the sink vertex in `flowBalanceRHS` is replaced by the non-sink vertex `r = 1`, the resulting
MILP maximum on `erratumDigraph` is at most `2`, strictly below the true $0$–$2$ optimum `5`. -/
theorem maxMILPVal_erratum_misdirected_ne :
    maxMILPVal erratumDigraph erratumCap erratumConflict 0 1 ≠
      maxConflictFlowVal erratumDigraph erratumCap erratumConflict 0 2 := by
  have hle : maxMILPVal erratumDigraph erratumCap erratumConflict 0 1 ≤ 2 := by
    have hcut := maxMILPVal_le_cut_arrowSum
      (G := erratumDigraph) (u := erratumCap) (δ := erratumConflict) (s := 0) (t := 1)
      (S := ({0, 2} : Finset (Fin 3))) (by decide) (by decide)
    have hsum : TauCeti.arrowSum (capAssignment erratumCap)
        ({0, 2} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3))ᶜ = 2 := by
      simp only [arrowSum_eq_sum_arcFlow, arcFlow_capAssignment]
      decide
    rwa [hsum] at hcut
  rw [maxConflictFlowVal_erratum_eq_five]
  omega

/-- Complete counterexample summary on `erratumDigraph`: all standing network hypotheses hold
(`0 ≠ 2`, positive capacities on every arc, symmetric irreflexive conflicts), the repaired MILP has
optimal value `5 = maxConflictFlowVal`, the missing-sink-branch balance equation forces `z = 0 ≠ 5`,
and the misdirected-sink (`r = 1`) balance equation both rejects the optimal $0$–$2$ flow and yields
a strictly different MILP maximum. -/
theorem erratum_sink_discrepancy_summary :
    (∀ a : Arc erratumDigraph, 0 < erratumCap a) ∧
      IsSymmetricIrreflConflict erratumConflict ∧
      maxMILPVal erratumDigraph erratumCap erratumConflict 0 2 = 5 ∧
      (¬ ∃ f : TauCeti.Assignment erratumDigraph.AdjHom ℤ,
          ∀ i : Fin 3, TauCeti.excessAt f i =
            @ite _ (i = 0) (Classical.dec _) (-5) 0) ∧
      (¬ ∀ i : Fin 3,
          TauCeti.excessAt erratumOptConflictFlow.toFun i =
            flowBalanceRHS 0 1 erratumOptConflictFlow.val i) ∧
      maxMILPVal erratumDigraph erratumCap erratumConflict 0 1 ≠
        maxConflictFlowVal erratumDigraph erratumCap erratumConflict 0 2 := by
  refine ⟨erratumCap_pos, isSymmetricIrreflConflict_erratumConflict, ?_, ?_, ?_,
    maxMILPVal_erratum_misdirected_ne⟩
  · rw [maxMILPVal_eq_maxConflictFlowVal, maxConflictFlowVal_erratum_eq_five]
  · have h5 := maxConflictFlowVal_erratum_eq_five
    have hnot := not_exists_missing_sink_branch_eq_maxConflictFlowVal
      (G := erratumDigraph) (u := erratumCap) (δ := erratumConflict) (s := 0) (t := 2)
      (by rw [h5]; decide)
    rwa [h5] at hnot
  · exact erratumOptConflictFlow.not_forall_excessAt_eq_flowBalanceRHS_of_ne
      (by decide) (by decide) (by rw [val_erratumOptConflictFlow]; decide)

end ErratumAnalysis

end Papers.arxiv_2503_19685

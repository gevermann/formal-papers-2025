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

public import Papers.arxiv_2503_19685.MILP

/-!
# Illustrative Seven-Vertex Network, Optimal Conflict-Free Flow, and MILP Witness

This module formalizes the seven-vertex, twelve-arc Maximum Flow Problem with Conflict Constraints
(MFPC) network depicted in Figure 1 of Montemanni and Smith (`arXiv:2503.19685v1`),
proves that the feasible routing shown in the right-hand diagram achieves the exact optimal
conflict-free flow value `5`, establishes that the classical conflict-free-empty maximum flow and
minimum cut value on the same network equals `9` (`5 < 9`), instantiates the repaired MILP model
with optimal objective value `maxMILPVal = 5`, and verifies the Section III Equation `(2)`
sink-variable discrepancy directly on this benchmark network, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_19685.fig1S` .. `Papers.arxiv_2503_19685.fig1T`,
  `Papers.arxiv_2503_19685.fig1Digraph`, `Papers.arxiv_2503_19685.fig1ArcSA` ..
  `Papers.arxiv_2503_19685.fig1ArcET`, `Papers.arxiv_2503_19685.fig1Cap`: the seven vertices
  `s, a, b, c, d, e, t` on `Fin 7`, the loopless twelve-arc directed network, its named arcs, and
  its strictly positive integer arc capacities (`fig1Cap_pos`).
* `Papers.arxiv_2503_19685.fig1ColorGroup`, `Papers.arxiv_2503_19685.fig1Conflict`,
  `Papers.arxiv_2503_19685.isSymmetricIrreflConflict_fig1Conflict`,
  `Papers.arxiv_2503_19685.fig1ConflictGraph`,
  `Papers.arxiv_2503_19685.card_fig1ConflictGraph_edgeFinset`: the three color-clique conflict
  classes (green `{(s,b), (c,d), (e,t)}`, blue `{(a,c), (a,d), (b,e)}`, red `{(b,c), (c,e)}`) and
  four conflict-free black arcs, inducing a symmetric irreflexive conflict graph with `7` edges.
* `Papers.arxiv_2503_19685.fig1OptFlow`, `Papers.arxiv_2503_19685.fig1OptFlow_val`,
  `Papers.arxiv_2503_19685.fig1_val_le_five`, `Papers.arxiv_2503_19685.fig1OptFlow_isOptimal`,
  `Papers.arxiv_2503_19685.maxConflictFlowVal_fig1`: the feasible conflict-free routing of value
  `5` and the two-case structural proof (`0 < f_{sb}` vs `f_{sb} = 0`) that every feasible
  conflict-free flow on `fig1Digraph` has value at most `5`.
* `Papers.arxiv_2503_19685.fig1ClassicalFlow`,
  `Papers.arxiv_2503_19685.arrowSum_fig1_singleton_source`,
  `Papers.arxiv_2503_19685.fig1ClassicalFlow_isMaximum`,
  `Papers.arxiv_2503_19685.maxConflictFlowVal_fig1_empty`,
  `Papers.arxiv_2503_19685.maxConflictFlowVal_fig1_lt_empty`: classical maximum flow and minimum
  cut of value `9` when conflict constraints are removed, proving the strict conflict gap `5 < 9`.
* `Papers.arxiv_2503_19685.fig1OptMILP`, `Papers.arxiv_2503_19685.fig1OptMILP_isOptimal`,
  `Papers.arxiv_2503_19685.maxMILPVal_fig1`,
  `Papers.arxiv_2503_19685.fig1_missing_sink_erratum`,
  `Papers.arxiv_2503_19685.fig1_misdirected_sink_erratum`: optimal strict-indicator MILP witness
  of value `5` and concrete verification of the nodal flow-balance sink-variable discrepancy on
  `fig1Digraph`.

## Source correspondence

* Section II ("Problem Description"), Figure 1 (`\label{figu}`, lines 71–121) of
  `arXiv:2503.19685v1`: left TikZ network diagram specifying the seven vertices, twelve directed
  arcs, positive capacities, and green/blue/red color conflict cliques, and right TikZ diagram
  displaying the optimal conflict-free $s$–$t$ flow of value `5`.
* Section III ("A Mixed Integer Linear Programming Model"), Equations `(1)`–`(6)`
  of `arXiv:2503.19685v1`: MILP optimality and nodal flow-balance evaluation on the Figure 1
  instance.

## Formalization Notes

* Section III, Equation `(2)` of `arXiv:2503.19685v1` writes `+z` if `i = r` rather than `i = t` in
  the nodal flow-balance right-hand side. The Figure 1 instance (`fig1Digraph`, `fig1Cap`,
  `fig1Conflict`, `fig1S`, `fig1T`) satisfies every standing assumption of Section II (finite
  loopless digraph, `fig1S ≠ fig1T`, strictly positive integer capacities on all 12 arcs, symmetric
  irreflexive conflict relation, and positive optimal flow value `5`), yet the missing-sink balance
  equation forces `z = 0 ≠ 5` (`fig1_missing_sink_erratum`) and every choice of vertex `r ≠ fig1T`
  in `Fin 7` causes `fig1OptFlow` to violate `flowBalanceRHS fig1S r 5` at the sink `fig1T`
  (`fig1_misdirected_sink_erratum`).
-/

public section

namespace Papers.arxiv_2503_19685

open Finset

/-! ### Seven-vertex network, twelve directed arcs, nodal excesses, and capacities -/

/-- Source vertex `s` (`0 : Fin 7`) of the seven-vertex illustrative network. -/
abbrev fig1S : Fin 7 := 0

/-- Intermediate vertex `a` (`1 : Fin 7`) of the seven-vertex illustrative network. -/
abbrev fig1A : Fin 7 := 1

/-- Intermediate vertex `b` (`2 : Fin 7`) of the seven-vertex illustrative network. -/
abbrev fig1B : Fin 7 := 2

/-- Intermediate vertex `c` (`3 : Fin 7`) of the seven-vertex illustrative network. -/
abbrev fig1C : Fin 7 := 3

/-- Intermediate vertex `d` (`4 : Fin 7`) of the seven-vertex illustrative network. -/
abbrev fig1D : Fin 7 := 4

/-- Intermediate vertex `e` (`5 : Fin 7`) of the seven-vertex illustrative network. -/
abbrev fig1E : Fin 7 := 5

/-- Sink vertex `t` (`6 : Fin 7`) of the seven-vertex illustrative network. -/
abbrev fig1T : Fin 7 := 6

/-- The source vertex `fig1S` and sink vertex `fig1T` are distinct. -/
theorem fig1S_ne_fig1T : fig1S ≠ fig1T := by
  decide

/-- The seven-vertex, twelve-arc directed network on `Fin 7` (`s, a, b, c, d, e, t`) with directed
arcs `(s,a)`, `(s,b)`, `(a,c)`, `(a,d)`, `(b,a)`, `(b,c)`, `(b,e)`, `(c,d)`, `(c,e)`, `(c,t)`,
`(d,t)`, and `(e,t)`. -/
def fig1Digraph : Digraph (Fin 7) where
  Adj u v :=
    (u = fig1S ∧ v = fig1A) ∨ (u = fig1S ∧ v = fig1B) ∨
    (u = fig1A ∧ v = fig1C) ∨ (u = fig1A ∧ v = fig1D) ∨
    (u = fig1B ∧ v = fig1A) ∨ (u = fig1B ∧ v = fig1C) ∨ (u = fig1B ∧ v = fig1E) ∨
    (u = fig1C ∧ v = fig1D) ∨ (u = fig1C ∧ v = fig1E) ∨ (u = fig1C ∧ v = fig1T) ∨
    (u = fig1D ∧ v = fig1T) ∨
    (u = fig1E ∧ v = fig1T)

/-- Explicit adjacency characterization for `fig1Digraph`. -/
theorem fig1Digraph_adj_iff (u v : Fin 7) :
    fig1Digraph.Adj u v ↔
      (u = fig1S ∧ v = fig1A) ∨ (u = fig1S ∧ v = fig1B) ∨
      (u = fig1A ∧ v = fig1C) ∨ (u = fig1A ∧ v = fig1D) ∨
      (u = fig1B ∧ v = fig1A) ∨ (u = fig1B ∧ v = fig1C) ∨ (u = fig1B ∧ v = fig1E) ∨
      (u = fig1C ∧ v = fig1D) ∨ (u = fig1C ∧ v = fig1E) ∨ (u = fig1C ∧ v = fig1T) ∨
      (u = fig1D ∧ v = fig1T) ∨
      (u = fig1E ∧ v = fig1T) :=
  Iff.rfl

/-- Decidable adjacency relation on `fig1Digraph`. -/
instance instDecidableRelFig1DigraphAdj : DecidableRel fig1Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u = fig1S ∧ v = fig1A) ∨ (u = fig1S ∧ v = fig1B) ∨
    (u = fig1A ∧ v = fig1C) ∨ (u = fig1A ∧ v = fig1D) ∨
    (u = fig1B ∧ v = fig1A) ∨ (u = fig1B ∧ v = fig1C) ∨ (u = fig1B ∧ v = fig1E) ∨
    (u = fig1C ∧ v = fig1D) ∨ (u = fig1C ∧ v = fig1E) ∨ (u = fig1C ∧ v = fig1T) ∨
    (u = fig1D ∧ v = fig1T) ∨
    (u = fig1E ∧ v = fig1T)))

/-- `fig1Digraph` is loopless (`Std.Irrefl fig1Digraph.Adj`). -/
instance instIrreflFig1DigraphAdj : Std.Irrefl fig1Digraph.Adj where
  irrefl := by decide

/-- Directed arc `(s, a)` in `fig1Digraph`. -/
def fig1ArcSA : Arc fig1Digraph := ⟨(fig1S, fig1A), by decide⟩

/-- Directed arc `(s, b)` in `fig1Digraph`. -/
def fig1ArcSB : Arc fig1Digraph := ⟨(fig1S, fig1B), by decide⟩

/-- Directed arc `(a, c)` in `fig1Digraph`. -/
def fig1ArcAC : Arc fig1Digraph := ⟨(fig1A, fig1C), by decide⟩

/-- Directed arc `(a, d)` in `fig1Digraph`. -/
def fig1ArcAD : Arc fig1Digraph := ⟨(fig1A, fig1D), by decide⟩

/-- Directed arc `(b, a)` in `fig1Digraph`. -/
def fig1ArcBA : Arc fig1Digraph := ⟨(fig1B, fig1A), by decide⟩

/-- Directed arc `(b, c)` in `fig1Digraph`. -/
def fig1ArcBC : Arc fig1Digraph := ⟨(fig1B, fig1C), by decide⟩

/-- Directed arc `(b, e)` in `fig1Digraph`. -/
def fig1ArcBE : Arc fig1Digraph := ⟨(fig1B, fig1E), by decide⟩

/-- Directed arc `(c, d)` in `fig1Digraph`. -/
def fig1ArcCD : Arc fig1Digraph := ⟨(fig1C, fig1D), by decide⟩

/-- Directed arc `(c, e)` in `fig1Digraph`. -/
def fig1ArcCE : Arc fig1Digraph := ⟨(fig1C, fig1E), by decide⟩

/-- Directed arc `(c, t)` in `fig1Digraph`. -/
def fig1ArcCT : Arc fig1Digraph := ⟨(fig1C, fig1T), by decide⟩

/-- Directed arc `(d, t)` in `fig1Digraph`. -/
def fig1ArcDT : Arc fig1Digraph := ⟨(fig1D, fig1T), by decide⟩

/-- Directed arc `(e, t)` in `fig1Digraph`. -/
def fig1ArcET : Arc fig1Digraph := ⟨(fig1E, fig1T), by decide⟩

/-- Complete enumeration of the twelve directed arcs of `fig1Digraph`. -/
theorem univ_arc_fig1Digraph :
    (Finset.univ : Finset (Arc fig1Digraph)) =
      {fig1ArcSA, fig1ArcSB, fig1ArcAC, fig1ArcAD, fig1ArcBA, fig1ArcBC,
       fig1ArcBE, fig1ArcCD, fig1ArcCE, fig1ArcCT, fig1ArcDT, fig1ArcET} := by
  decide

/-- The seven-vertex illustrative network has exactly `12` directed arcs. -/
@[simp]
theorem card_arc_fig1Digraph : Fintype.card (Arc fig1Digraph) = 12 := by
  decide

/-- Nodal excess at the source vertex `fig1S`: `fig1S` has no incoming arcs and outgoing arcs
`(s, a)` and `(s, b)`. -/
theorem excessAt_fig1S (f : TauCeti.Assignment fig1Digraph.AdjHom ℤ) :
    TauCeti.excessAt f fig1S = -(arcFlow f fig1ArcSA + arcFlow f fig1ArcSB) := by
  have hin : Finset.univ.filter (fun a : Arc fig1Digraph ↦ a.1.2 = fig1S) = ∅ := by decide
  have hout : Finset.univ.filter (fun a : Arc fig1Digraph ↦ a.1.1 = fig1S) =
      {fig1ArcSA, fig1ArcSB} := by decide
  rw [excessAt_eq_sum_incoming_sub_outgoing, hin, hout, Finset.sum_empty,
    Finset.sum_pair (by decide), zero_sub]

/-- Nodal excess at vertex `fig1A`: incoming `(s, a), (b, a)` minus outgoing `(a, c), (a, d)`. -/
theorem excessAt_fig1A (f : TauCeti.Assignment fig1Digraph.AdjHom ℤ) :
    TauCeti.excessAt f fig1A =
      (arcFlow f fig1ArcSA + arcFlow f fig1ArcBA) -
        (arcFlow f fig1ArcAC + arcFlow f fig1ArcAD) := by
  have hin : Finset.univ.filter (fun a : Arc fig1Digraph ↦ a.1.2 = fig1A) =
      {fig1ArcSA, fig1ArcBA} := by decide
  have hout : Finset.univ.filter (fun a : Arc fig1Digraph ↦ a.1.1 = fig1A) =
      {fig1ArcAC, fig1ArcAD} := by decide
  rw [excessAt_eq_sum_incoming_sub_outgoing, hin, hout, Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)]

/-- Nodal excess at vertex `fig1B`: incoming `(s, b)` minus outgoing `(b, a), (b, c), (b, e)`. -/
theorem excessAt_fig1B (f : TauCeti.Assignment fig1Digraph.AdjHom ℤ) :
    TauCeti.excessAt f fig1B =
      arcFlow f fig1ArcSB -
        (arcFlow f fig1ArcBA + arcFlow f fig1ArcBC + arcFlow f fig1ArcBE) := by
  have hin : Finset.univ.filter (fun a : Arc fig1Digraph ↦ a.1.2 = fig1B) =
      {fig1ArcSB} := by decide
  have hout : Finset.univ.filter (fun a : Arc fig1Digraph ↦ a.1.1 = fig1B) =
      {fig1ArcBA, fig1ArcBC, fig1ArcBE} := by decide
  rw [excessAt_eq_sum_incoming_sub_outgoing, hin, hout, Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- Nodal excess at vertex `fig1C`: incoming `(a, c), (b, c)` minus outgoing
`(c, d), (c, e), (c, t)`. -/
theorem excessAt_fig1C (f : TauCeti.Assignment fig1Digraph.AdjHom ℤ) :
    TauCeti.excessAt f fig1C =
      (arcFlow f fig1ArcAC + arcFlow f fig1ArcBC) -
        (arcFlow f fig1ArcCD + arcFlow f fig1ArcCE + arcFlow f fig1ArcCT) := by
  have hin : Finset.univ.filter (fun a : Arc fig1Digraph ↦ a.1.2 = fig1C) =
      {fig1ArcAC, fig1ArcBC} := by decide
  have hout : Finset.univ.filter (fun a : Arc fig1Digraph ↦ a.1.1 = fig1C) =
      {fig1ArcCD, fig1ArcCE, fig1ArcCT} := by decide
  rw [excessAt_eq_sum_incoming_sub_outgoing, hin, hout, Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- Nodal excess at vertex `fig1D`: incoming `(a, d), (c, d)` minus outgoing `(d, t)`. -/
theorem excessAt_fig1D (f : TauCeti.Assignment fig1Digraph.AdjHom ℤ) :
    TauCeti.excessAt f fig1D =
      arcFlow f fig1ArcAD + arcFlow f fig1ArcCD - arcFlow f fig1ArcDT := by
  have hin : Finset.univ.filter (fun a : Arc fig1Digraph ↦ a.1.2 = fig1D) =
      {fig1ArcAD, fig1ArcCD} := by decide
  have hout : Finset.univ.filter (fun a : Arc fig1Digraph ↦ a.1.1 = fig1D) =
      {fig1ArcDT} := by decide
  rw [excessAt_eq_sum_incoming_sub_outgoing, hin, hout, Finset.sum_pair (by decide),
    Finset.sum_singleton]

/-- Nodal excess at vertex `fig1E`: incoming `(b, e), (c, e)` minus outgoing `(e, t)`. -/
theorem excessAt_fig1E (f : TauCeti.Assignment fig1Digraph.AdjHom ℤ) :
    TauCeti.excessAt f fig1E =
      arcFlow f fig1ArcBE + arcFlow f fig1ArcCE - arcFlow f fig1ArcET := by
  have hin : Finset.univ.filter (fun a : Arc fig1Digraph ↦ a.1.2 = fig1E) =
      {fig1ArcBE, fig1ArcCE} := by decide
  have hout : Finset.univ.filter (fun a : Arc fig1Digraph ↦ a.1.1 = fig1E) =
      {fig1ArcET} := by decide
  rw [excessAt_eq_sum_incoming_sub_outgoing, hin, hout, Finset.sum_pair (by decide),
    Finset.sum_singleton]

/-- Nodal excess at the sink vertex `fig1T`: `fig1T` has incoming arcs `(c, t), (d, t), (e, t)` and
no outgoing arcs. -/
theorem excessAt_fig1T (f : TauCeti.Assignment fig1Digraph.AdjHom ℤ) :
    TauCeti.excessAt f fig1T =
      arcFlow f fig1ArcCT + arcFlow f fig1ArcDT + arcFlow f fig1ArcET := by
  have hin : Finset.univ.filter (fun a : Arc fig1Digraph ↦ a.1.2 = fig1T) =
      {fig1ArcCT, fig1ArcDT, fig1ArcET} := by decide
  have hout : Finset.univ.filter (fun a : Arc fig1Digraph ↦ a.1.1 = fig1T) = ∅ := by decide
  rw [excessAt_eq_sum_incoming_sub_outgoing, hin, hout, Finset.sum_empty, sub_zero,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

/-- Positive integer arc capacities `u : Arc fig1Digraph → ℕ` of the seven-vertex illustrative
network: `(s,a) ↦ 3`, `(s,b) ↦ 6`, `(a,c) ↦ 1`, `(a,d) ↦ 2`, `(b,a) ↦ 1`, `(b,c) ↦ 4`,
`(b,e) ↦ 3`, `(c,d) ↦ 2`, `(c,e) ↦ 4`, `(c,t) ↦ 3`, `(d,t) ↦ 5`, and `(e,t) ↦ 7`. -/
def fig1Cap (a : Arc fig1Digraph) : ℕ :=
  if a = fig1ArcSA then 3
  else if a = fig1ArcSB then 6
  else if a = fig1ArcAC then 1
  else if a = fig1ArcAD then 2
  else if a = fig1ArcBA then 1
  else if a = fig1ArcBC then 4
  else if a = fig1ArcBE then 3
  else if a = fig1ArcCD then 2
  else if a = fig1ArcCE then 4
  else if a = fig1ArcCT then 3
  else if a = fig1ArcDT then 5
  else 7

/-- Capacity of arc `(s, a)` is `3`. -/
@[simp, grind =]
theorem fig1Cap_arcSA : fig1Cap fig1ArcSA = 3 := by decide

/-- Capacity of arc `(s, b)` is `6`. -/
@[simp, grind =]
theorem fig1Cap_arcSB : fig1Cap fig1ArcSB = 6 := by decide

/-- Capacity of arc `(a, c)` is `1`. -/
@[simp, grind =]
theorem fig1Cap_arcAC : fig1Cap fig1ArcAC = 1 := by decide

/-- Capacity of arc `(a, d)` is `2`. -/
@[simp, grind =]
theorem fig1Cap_arcAD : fig1Cap fig1ArcAD = 2 := by decide

/-- Capacity of arc `(b, a)` is `1`. -/
@[simp, grind =]
theorem fig1Cap_arcBA : fig1Cap fig1ArcBA = 1 := by decide

/-- Capacity of arc `(b, c)` is `4`. -/
@[simp, grind =]
theorem fig1Cap_arcBC : fig1Cap fig1ArcBC = 4 := by decide

/-- Capacity of arc `(b, e)` is `3`. -/
@[simp, grind =]
theorem fig1Cap_arcBE : fig1Cap fig1ArcBE = 3 := by decide

/-- Capacity of arc `(c, d)` is `2`. -/
@[simp, grind =]
theorem fig1Cap_arcCD : fig1Cap fig1ArcCD = 2 := by decide

/-- Capacity of arc `(c, e)` is `4`. -/
@[simp, grind =]
theorem fig1Cap_arcCE : fig1Cap fig1ArcCE = 4 := by decide

/-- Capacity of arc `(c, t)` is `3`. -/
@[simp, grind =]
theorem fig1Cap_arcCT : fig1Cap fig1ArcCT = 3 := by decide

/-- Capacity of arc `(d, t)` is `5`. -/
@[simp, grind =]
theorem fig1Cap_arcDT : fig1Cap fig1ArcDT = 5 := by decide

/-- Capacity of arc `(e, t)` is `7`. -/
@[simp, grind =]
theorem fig1Cap_arcET : fig1Cap fig1ArcET = 7 := by decide

/-- Every directed arc of `fig1Digraph` has strictly positive integer capacity (`0 < fig1Cap a`). -/
theorem fig1Cap_pos (a : Arc fig1Digraph) : 0 < fig1Cap a := by
  revert a
  decide

/-! ### Color-clique conflict structure and conflict graph -/

/-- Color-based conflict group assignment on `Arc fig1Digraph`: `none` for conflict-free black arcs
(`(s,a)`, `(b,a)`, `(c,t)`, `(d,t)`), `some 0` for the green conflict clique
(`(s,b)`, `(c,d)`, `(e,t)`), `some 1` for the blue conflict clique (`(a,c)`, `(a,d)`, `(b,e)`), and
`some 2` for the red conflict clique (`(b,c)`, `(c,e)`). -/
def fig1ColorGroup (a : Arc fig1Digraph) : Option (Fin 3) :=
  if a = fig1ArcSB ∨ a = fig1ArcCD ∨ a = fig1ArcET then some 0
  else if a = fig1ArcAC ∨ a = fig1ArcAD ∨ a = fig1ArcBE then some 1
  else if a = fig1ArcBC ∨ a = fig1ArcCE then some 2
  else none

/-- Arc `(s, a)` is black (`none`, conflict-free). -/
@[simp, grind =]
theorem fig1ColorGroup_arcSA : fig1ColorGroup fig1ArcSA = none := by decide

/-- Arc `(s, b)` belongs to the green conflict group (`some 0`). -/
@[simp, grind =]
theorem fig1ColorGroup_arcSB : fig1ColorGroup fig1ArcSB = some 0 := by decide

/-- Arc `(a, c)` belongs to the blue conflict group (`some 1`). -/
@[simp, grind =]
theorem fig1ColorGroup_arcAC : fig1ColorGroup fig1ArcAC = some 1 := by decide

/-- Arc `(a, d)` belongs to the blue conflict group (`some 1`). -/
@[simp, grind =]
theorem fig1ColorGroup_arcAD : fig1ColorGroup fig1ArcAD = some 1 := by decide

/-- Arc `(b, a)` is black (`none`, conflict-free). -/
@[simp, grind =]
theorem fig1ColorGroup_arcBA : fig1ColorGroup fig1ArcBA = none := by decide

/-- Arc `(b, c)` belongs to the red conflict group (`some 2`). -/
@[simp, grind =]
theorem fig1ColorGroup_arcBC : fig1ColorGroup fig1ArcBC = some 2 := by decide

/-- Arc `(b, e)` belongs to the blue conflict group (`some 1`). -/
@[simp, grind =]
theorem fig1ColorGroup_arcBE : fig1ColorGroup fig1ArcBE = some 1 := by decide

/-- Arc `(c, d)` belongs to the green conflict group (`some 0`). -/
@[simp, grind =]
theorem fig1ColorGroup_arcCD : fig1ColorGroup fig1ArcCD = some 0 := by decide

/-- Arc `(c, e)` belongs to the red conflict group (`some 2`). -/
@[simp, grind =]
theorem fig1ColorGroup_arcCE : fig1ColorGroup fig1ArcCE = some 2 := by decide

/-- Arc `(c, t)` is black (`none`, conflict-free). -/
@[simp, grind =]
theorem fig1ColorGroup_arcCT : fig1ColorGroup fig1ArcCT = none := by decide

/-- Arc `(d, t)` is black (`none`, conflict-free). -/
@[simp, grind =]
theorem fig1ColorGroup_arcDT : fig1ColorGroup fig1ArcDT = none := by decide

/-- Arc `(e, t)` belongs to the green conflict group (`some 0`). -/
@[simp, grind =]
theorem fig1ColorGroup_arcET : fig1ColorGroup fig1ArcET = some 0 := by decide

/-- Conflict neighborhood map on `Arc fig1Digraph`: two distinct arcs are in conflict precisely when
they share the same non-black color group `some c` (`c : Fin 3`). -/
def fig1Conflict (a : Arc fig1Digraph) : Set (Arc fig1Digraph) :=
  {b | a ≠ b ∧ ∃ c : Fin 3, fig1ColorGroup a = some c ∧ fig1ColorGroup b = some c}

/-- Unfolding lemma for `fig1Conflict`. -/
theorem fig1Conflict_def (a : Arc fig1Digraph) :
    fig1Conflict a =
      {b | a ≠ b ∧ ∃ c : Fin 3, fig1ColorGroup a = some c ∧ fig1ColorGroup b = some c} := by
  rfl

/-- Membership characterization for `fig1Conflict`. -/
@[simp, grind =]
theorem mem_fig1Conflict_iff (a b : Arc fig1Digraph) :
    b ∈ fig1Conflict a ↔
      a ≠ b ∧ ∃ c : Fin 3, fig1ColorGroup a = some c ∧ fig1ColorGroup b = some c :=
  Iff.rfl

/-- Decidable membership in `fig1Conflict a`. -/
instance instDecidableMemFig1Conflict (a b : Arc fig1Digraph) : Decidable (b ∈ fig1Conflict a) :=
  inferInstanceAs
    (Decidable (a ≠ b ∧ ∃ c : Fin 3, fig1ColorGroup a = some c ∧ fig1ColorGroup b = some c))

/-- Any arc with `fig1ColorGroup a = none` (black arc) has an empty conflict neighborhood. -/
theorem fig1Conflict_eq_empty_of_colorGroup_eq_none {a : Arc fig1Digraph}
    (ha : fig1ColorGroup a = none) : fig1Conflict a = ∅ := by
  ext b
  simp [ha]

/-- The color-clique conflict map `fig1Conflict` is symmetric and irreflexive. -/
theorem isSymmetricIrreflConflict_fig1Conflict : IsSymmetricIrreflConflict fig1Conflict := by
  rw [isSymmetricIrreflConflict_def]
  refine ⟨fun a b ↦ ?_, fun a ha ↦ ha.1 rfl⟩
  simp only [mem_fig1Conflict_iff]
  exact ⟨fun ⟨hne, c, ha, hb⟩ ↦ ⟨hne.symm, c, hb, ha⟩,
    fun ⟨hne, c, hb, ha⟩ ↦ ⟨hne.symm, c, ha, hb⟩⟩

/-- The undirected conflict graph on `Arc fig1Digraph` induced by `fig1Conflict`, consisting of
disjoint green (`K₃`), blue (`K₃`), and red (`K₂`) conflict cliques together with four isolated
black arcs. -/
def fig1ConflictGraph : SimpleGraph (Arc fig1Digraph) :=
  conflictSimpleGraph fig1Conflict isSymmetricIrreflConflict_fig1Conflict

/-- Adjacency in `fig1ConflictGraph` coincides with membership in `fig1Conflict`. -/
@[simp, grind =]
theorem fig1ConflictGraph_adj (a b : Arc fig1Digraph) :
    fig1ConflictGraph.Adj a b ↔ b ∈ fig1Conflict a := by
  rw [fig1ConflictGraph, conflictSimpleGraph_adj]

/-- Decidable adjacency relation on `fig1ConflictGraph`. -/
instance instDecidableRelFig1ConflictGraphAdj : DecidableRel fig1ConflictGraph.Adj :=
  fun a b ↦ decidable_of_iff (b ∈ fig1Conflict a) (fig1ConflictGraph_adj a b).symm

/-- The three green arcs `{(s,b), (c,d), (e,t)}` form a `3`-clique in `fig1ConflictGraph`. -/
theorem isNClique_green_fig1ConflictGraph :
    fig1ConflictGraph.IsNClique 3 {fig1ArcSB, fig1ArcCD, fig1ArcET} := by
  decide

/-- The three blue arcs `{(a,c), (a,d), (b,e)}` form a `3`-clique in `fig1ConflictGraph`. -/
theorem isNClique_blue_fig1ConflictGraph :
    fig1ConflictGraph.IsNClique 3 {fig1ArcAC, fig1ArcAD, fig1ArcBE} := by
  decide

/-- The two red arcs `{(b,c), (c,e)}` form a `2`-clique in `fig1ConflictGraph`. -/
theorem isNClique_red_fig1ConflictGraph :
    fig1ConflictGraph.IsNClique 2 {fig1ArcBC, fig1ArcCE} := by
  decide

/-- The conflict graph `fig1ConflictGraph` has exactly `7` undirected conflict edges (`3` green,
`3` blue, and `1` red). -/
@[simp]
theorem card_fig1ConflictGraph_edgeFinset : fig1ConflictGraph.edgeFinset.card = 7 := by
  decide

/-! ### Feasible conflict-free flow of value `5` and proof of exact optimality -/

/-- Arc-level integer flow values for the optimal conflict-free routing on `fig1Digraph`:
`(s,a) ↦ 2`, `(s,b) ↦ 3`, `(a,d) ↦ 2`, `(b,c) ↦ 3`, `(c,t) ↦ 3`, `(d,t) ↦ 2`, and `0` on the
remaining six arcs `(a,c)`, `(b,a)`, `(b,e)`, `(c,d)`, `(c,e)`, `(e,t)`. -/
def fig1OptArcFlow (a : Arc fig1Digraph) : ℤ :=
  if a = fig1ArcSA then 2
  else if a = fig1ArcSB then 3
  else if a = fig1ArcAD then 2
  else if a = fig1ArcBC then 3
  else if a = fig1ArcCT then 3
  else if a = fig1ArcDT then 2
  else 0

private theorem fig1OptArcFlow_nonneg : ∀ a : Arc fig1Digraph, 0 ≤ fig1OptArcFlow a := by
  decide

private theorem fig1OptArcFlow_le_cap :
    ∀ a : Arc fig1Digraph, fig1OptArcFlow a ≤ (fig1Cap a : ℤ) := by
  decide

/-- Feasible conflict-free $s$–$t$ flow of value `5` on `fig1Digraph`, routing `2` units along
`s → a → d → t` and `3` units along `s → b → c → t`, activating at most one arc in each color
conflict clique. -/
def fig1OptFlow : ConflictFlow fig1Digraph fig1Cap fig1Conflict fig1S fig1T where
  toFun := (assignmentEquivArcFun fig1Digraph ℤ).symm fig1OptArcFlow
  mem_Icc := ⟨fun i j e ↦ by
      change 0 ≤ (assignmentEquivArcFun fig1Digraph ℤ).symm fig1OptArcFlow e
      rw [assignmentEquivArcFun_symm_apply]
      exact fig1OptArcFlow_nonneg ⟨(i, j), e.down⟩,
    fun i j e ↦ by
      change (assignmentEquivArcFun fig1Digraph ℤ).symm fig1OptArcFlow e ≤ capAssignment fig1Cap e
      rw [assignmentEquivArcFun_symm_apply, capAssignment_apply]
      exact fig1OptArcFlow_le_cap ⟨(i, j), e.down⟩⟩
  conserve v hvs hvt := by
    rw [excessAt_eq_sum_incoming_sub_outgoing]
    simp only [arcFlow_assignmentEquivArcFun_symm]
    revert v hvs hvt
    decide
  excessAt_sink_nonneg := by
    rw [excessAt_eq_sum_incoming_sub_outgoing]
    simp only [arcFlow_assignmentEquivArcFun_symm]
    decide
  conflictFree a b hab := by
    simp only [arcFlow_assignmentEquivArcFun_symm]
    revert a b hab
    decide

private theorem arcFlow_fig1OptFlow (a : Arc fig1Digraph) :
    arcFlow fig1OptFlow.toFun a = fig1OptArcFlow a :=
  arcFlow_assignmentEquivArcFun_symm fig1OptArcFlow a

/-- Flow carried by `fig1OptFlow` on `(s, a)` is `2`. -/
@[simp, grind =]
theorem arcFlow_fig1OptFlow_arcSA : arcFlow fig1OptFlow.toFun fig1ArcSA = 2 := by
  rw [arcFlow_fig1OptFlow]; decide

/-- Flow carried by `fig1OptFlow` on `(s, b)` is `3`. -/
@[simp, grind =]
theorem arcFlow_fig1OptFlow_arcSB : arcFlow fig1OptFlow.toFun fig1ArcSB = 3 := by
  rw [arcFlow_fig1OptFlow]; decide

/-- Flow carried by `fig1OptFlow` on `(a, c)` is `0`. -/
@[simp, grind =]
theorem arcFlow_fig1OptFlow_arcAC : arcFlow fig1OptFlow.toFun fig1ArcAC = 0 := by
  rw [arcFlow_fig1OptFlow]; decide

/-- Flow carried by `fig1OptFlow` on `(a, d)` is `2`. -/
@[simp, grind =]
theorem arcFlow_fig1OptFlow_arcAD : arcFlow fig1OptFlow.toFun fig1ArcAD = 2 := by
  rw [arcFlow_fig1OptFlow]; decide

/-- Flow carried by `fig1OptFlow` on `(b, a)` is `0`. -/
@[simp, grind =]
theorem arcFlow_fig1OptFlow_arcBA : arcFlow fig1OptFlow.toFun fig1ArcBA = 0 := by
  rw [arcFlow_fig1OptFlow]; decide

/-- Flow carried by `fig1OptFlow` on `(b, c)` is `3`. -/
@[simp, grind =]
theorem arcFlow_fig1OptFlow_arcBC : arcFlow fig1OptFlow.toFun fig1ArcBC = 3 := by
  rw [arcFlow_fig1OptFlow]; decide

/-- Flow carried by `fig1OptFlow` on `(b, e)` is `0`. -/
@[simp, grind =]
theorem arcFlow_fig1OptFlow_arcBE : arcFlow fig1OptFlow.toFun fig1ArcBE = 0 := by
  rw [arcFlow_fig1OptFlow]; decide

/-- Flow carried by `fig1OptFlow` on `(c, d)` is `0`. -/
@[simp, grind =]
theorem arcFlow_fig1OptFlow_arcCD : arcFlow fig1OptFlow.toFun fig1ArcCD = 0 := by
  rw [arcFlow_fig1OptFlow]; decide

/-- Flow carried by `fig1OptFlow` on `(c, e)` is `0`. -/
@[simp, grind =]
theorem arcFlow_fig1OptFlow_arcCE : arcFlow fig1OptFlow.toFun fig1ArcCE = 0 := by
  rw [arcFlow_fig1OptFlow]; decide

/-- Flow carried by `fig1OptFlow` on `(c, t)` is `3`. -/
@[simp, grind =]
theorem arcFlow_fig1OptFlow_arcCT : arcFlow fig1OptFlow.toFun fig1ArcCT = 3 := by
  rw [arcFlow_fig1OptFlow]; decide

/-- Flow carried by `fig1OptFlow` on `(d, t)` is `2`. -/
@[simp, grind =]
theorem arcFlow_fig1OptFlow_arcDT : arcFlow fig1OptFlow.toFun fig1ArcDT = 2 := by
  rw [arcFlow_fig1OptFlow]; decide

/-- Flow carried by `fig1OptFlow` on `(e, t)` is `0`. -/
@[simp, grind =]
theorem arcFlow_fig1OptFlow_arcET : arcFlow fig1OptFlow.toFun fig1ArcET = 0 := by
  rw [arcFlow_fig1OptFlow]; decide

/-- The conflict-free flow `fig1OptFlow` routes total $s$–$t$ flow value `5`. -/
@[simp, grind =]
theorem fig1OptFlow_val : fig1OptFlow.val = 5 := by
  rw [ConflictFlow.val_eq_excessAt_sink, excessAt_fig1T]
  simp

/-- The positive-flow support of `fig1OptFlow` consists of the six arcs
`(s,a)`, `(s,b)`, `(a,d)`, `(b,c)`, `(c,t)`, and `(d,t)`. -/
theorem support_fig1OptFlow :
    fig1OptFlow.support =
      ({fig1ArcSA, fig1ArcSB, fig1ArcAD, fig1ArcBC, fig1ArcCT, fig1ArcDT} :
        Set (Arc fig1Digraph)) := by
  ext a
  simp only [ConflictFlow.mem_support_iff, arcFlow_fig1OptFlow, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  revert a
  decide

/-- Every feasible conflict-free $s$–$t$ flow on `(fig1Digraph, fig1Cap, fig1Conflict)` has value at
most `5`.

* If `(s, b)` carries positive flow, its green conflict clique forces zero flow on both `(c, d)` and
  `(e, t)`; flow conservation at `d` then gives `f_{dt} = f_{ad} ≤ 2`, while `f_{ct} ≤ 3`, so the
  sink inflow is `f_{ct} + f_{dt} + f_{et} ≤ 3 + 2 + 0 = 5`.
* Otherwise `f_{sb} = 0`, so all flow leaving `s` exits via `(s, a)` of capacity `3 ≤ 5`. -/
theorem fig1_val_le_five
    (cf : ConflictFlow fig1Digraph fig1Cap fig1Conflict fig1S fig1T) :
    cf.val ≤ 5 := by
  by_cases hSB : 0 < arcFlow cf.toFun fig1ArcSB
  · have hCD_conf : fig1ArcCD ∈ fig1Conflict fig1ArcSB := by decide
    have hET_conf : fig1ArcET ∈ fig1Conflict fig1ArcSB := by decide
    have hCD_zero : arcFlow cf.toFun fig1ArcCD = 0 := by
      rcases cf.arcFlow_eq_zero_or_eq_zero hCD_conf with h0 | h0
      · omega
      · exact h0
    have hET_zero : arcFlow cf.toFun fig1ArcET = 0 := by
      rcases cf.arcFlow_eq_zero_or_eq_zero hET_conf with h0 | h0
      · omega
      · exact h0
    have hD_cons : TauCeti.excessAt cf.toFun fig1D = 0 :=
      cf.conserve_nonterminal fig1D (by decide) (by decide)
    rw [excessAt_fig1D] at hD_cons
    have hAD_cap : arcFlow cf.toFun fig1ArcAD ≤ 2 := by
      simpa using cf.arcFlow_le_cap fig1ArcAD
    have hCT_cap : arcFlow cf.toFun fig1ArcCT ≤ 3 := by
      simpa using cf.arcFlow_le_cap fig1ArcCT
    have hT_val : cf.val =
        arcFlow cf.toFun fig1ArcCT + arcFlow cf.toFun fig1ArcDT +
          arcFlow cf.toFun fig1ArcET := by
      rw [cf.val_eq_excessAt_sink, excessAt_fig1T]
    omega
  · have hSB_nonneg : 0 ≤ arcFlow cf.toFun fig1ArcSB := cf.arcFlow_nonneg fig1ArcSB
    have hSB_zero : arcFlow cf.toFun fig1ArcSB = 0 := by omega
    have hS_bal : TauCeti.excessAt cf.toFun fig1S = -cf.val := cf.excessAt_source
    rw [excessAt_fig1S] at hS_bal
    have hSA_cap : arcFlow cf.toFun fig1ArcSA ≤ 3 := by
      simpa using cf.arcFlow_le_cap fig1ArcSA
    omega

/-- `fig1OptFlow` is an optimal conflict-free $s$–$t$ flow on `fig1Digraph`. -/
theorem fig1OptFlow_isOptimal : fig1OptFlow.IsOptimal :=
  ConflictFlow.isOptimal_iff.2 fun cf ↦ (fig1_val_le_five cf).trans_eq fig1OptFlow_val.symm

/-- The maximum conflict-free $s$–$t$ flow value on `(fig1Digraph, fig1Cap, fig1Conflict)` equals
`5`. -/
@[simp]
theorem maxConflictFlowVal_fig1 :
    maxConflictFlowVal fig1Digraph fig1Cap fig1Conflict fig1S fig1T = 5 := by
  rw [← fig1OptFlow_val]
  exact ((ConflictFlow.isOptimal_iff_val_eq_maxConflictFlowVal fig1OptFlow).1
    fig1OptFlow_isOptimal).symm

/-! ### Classical max-flow / min-cut without conflicts (`= 9`) and strict conflict gap (`5 < 9`) -/

/-- Arc-level integer flow values for a classical (conflict-unconstrained) maximum $s$–$t$ flow of
value `9` on `fig1Digraph`:
`(s,a) ↦ 3`, `(s,b) ↦ 6`, `(a,c) ↦ 1`, `(a,d) ↦ 2`, `(b,a) ↦ 0`, `(b,c) ↦ 3`, `(b,e) ↦ 3`,
`(c,d) ↦ 1`, `(c,e) ↦ 0`, `(c,t) ↦ 3`, `(d,t) ↦ 3`, and `(e,t) ↦ 3`. -/
def fig1ClassicalArcFlow (a : Arc fig1Digraph) : ℤ :=
  if a = fig1ArcSA then 3
  else if a = fig1ArcSB then 6
  else if a = fig1ArcAC then 1
  else if a = fig1ArcAD then 2
  else if a = fig1ArcBC then 3
  else if a = fig1ArcBE then 3
  else if a = fig1ArcCD then 1
  else if a = fig1ArcCT then 3
  else if a = fig1ArcDT then 3
  else if a = fig1ArcET then 3
  else 0

private theorem fig1ClassicalArcFlow_nonneg :
    ∀ a : Arc fig1Digraph, 0 ≤ fig1ClassicalArcFlow a := by
  decide

private theorem fig1ClassicalArcFlow_le_cap :
    ∀ a : Arc fig1Digraph, fig1ClassicalArcFlow a ≤ (fig1Cap a : ℤ) := by
  decide

/-- Classical integer $s$–$t$ flow of value `9` on `(fig1Digraph, fig1Cap)` saturating both source
arcs `(s, a)` and `(s, b)`. -/
def fig1ClassicalFlow : TauCeti.Flow (capAssignment fig1Cap) fig1S fig1T where
  toFun := (assignmentEquivArcFun fig1Digraph ℤ).symm fig1ClassicalArcFlow
  mem_Icc := ⟨fun i j e ↦ by
      change 0 ≤ (assignmentEquivArcFun fig1Digraph ℤ).symm fig1ClassicalArcFlow e
      rw [assignmentEquivArcFun_symm_apply]
      exact fig1ClassicalArcFlow_nonneg ⟨(i, j), e.down⟩,
    fun i j e ↦ by
      change (assignmentEquivArcFun fig1Digraph ℤ).symm fig1ClassicalArcFlow e ≤
        capAssignment fig1Cap e
      rw [assignmentEquivArcFun_symm_apply, capAssignment_apply]
      exact fig1ClassicalArcFlow_le_cap ⟨(i, j), e.down⟩⟩
  conserve v hvs hvt := by
    rw [excessAt_eq_sum_incoming_sub_outgoing]
    simp only [arcFlow_assignmentEquivArcFun_symm]
    revert v hvs hvt
    decide
  excessAt_sink_nonneg := by
    rw [excessAt_eq_sum_incoming_sub_outgoing]
    simp only [arcFlow_assignmentEquivArcFun_symm]
    decide

private theorem arcFlow_fig1ClassicalFlow (a : Arc fig1Digraph) :
    arcFlow fig1ClassicalFlow.toFun a = fig1ClassicalArcFlow a :=
  arcFlow_assignmentEquivArcFun_symm fig1ClassicalArcFlow a

/-- Flow carried by `fig1ClassicalFlow` on `(s, a)` is `3`. -/
@[simp, grind =]
theorem arcFlow_fig1ClassicalFlow_arcSA : arcFlow fig1ClassicalFlow.toFun fig1ArcSA = 3 := by
  rw [arcFlow_fig1ClassicalFlow]; decide

/-- Flow carried by `fig1ClassicalFlow` on `(s, b)` is `6`. -/
@[simp, grind =]
theorem arcFlow_fig1ClassicalFlow_arcSB : arcFlow fig1ClassicalFlow.toFun fig1ArcSB = 6 := by
  rw [arcFlow_fig1ClassicalFlow]; decide

/-- Flow carried by `fig1ClassicalFlow` on `(a, c)` is `1`. -/
@[simp, grind =]
theorem arcFlow_fig1ClassicalFlow_arcAC : arcFlow fig1ClassicalFlow.toFun fig1ArcAC = 1 := by
  rw [arcFlow_fig1ClassicalFlow]; decide

/-- Flow carried by `fig1ClassicalFlow` on `(a, d)` is `2`. -/
@[simp, grind =]
theorem arcFlow_fig1ClassicalFlow_arcAD : arcFlow fig1ClassicalFlow.toFun fig1ArcAD = 2 := by
  rw [arcFlow_fig1ClassicalFlow]; decide

/-- Flow carried by `fig1ClassicalFlow` on `(b, a)` is `0`. -/
@[simp, grind =]
theorem arcFlow_fig1ClassicalFlow_arcBA : arcFlow fig1ClassicalFlow.toFun fig1ArcBA = 0 := by
  rw [arcFlow_fig1ClassicalFlow]; decide

/-- Flow carried by `fig1ClassicalFlow` on `(b, c)` is `3`. -/
@[simp, grind =]
theorem arcFlow_fig1ClassicalFlow_arcBC : arcFlow fig1ClassicalFlow.toFun fig1ArcBC = 3 := by
  rw [arcFlow_fig1ClassicalFlow]; decide

/-- Flow carried by `fig1ClassicalFlow` on `(b, e)` is `3`. -/
@[simp, grind =]
theorem arcFlow_fig1ClassicalFlow_arcBE : arcFlow fig1ClassicalFlow.toFun fig1ArcBE = 3 := by
  rw [arcFlow_fig1ClassicalFlow]; decide

/-- Flow carried by `fig1ClassicalFlow` on `(c, d)` is `1`. -/
@[simp, grind =]
theorem arcFlow_fig1ClassicalFlow_arcCD : arcFlow fig1ClassicalFlow.toFun fig1ArcCD = 1 := by
  rw [arcFlow_fig1ClassicalFlow]; decide

/-- Flow carried by `fig1ClassicalFlow` on `(c, e)` is `0`. -/
@[simp, grind =]
theorem arcFlow_fig1ClassicalFlow_arcCE : arcFlow fig1ClassicalFlow.toFun fig1ArcCE = 0 := by
  rw [arcFlow_fig1ClassicalFlow]; decide

/-- Flow carried by `fig1ClassicalFlow` on `(c, t)` is `3`. -/
@[simp, grind =]
theorem arcFlow_fig1ClassicalFlow_arcCT : arcFlow fig1ClassicalFlow.toFun fig1ArcCT = 3 := by
  rw [arcFlow_fig1ClassicalFlow]; decide

/-- Flow carried by `fig1ClassicalFlow` on `(d, t)` is `3`. -/
@[simp, grind =]
theorem arcFlow_fig1ClassicalFlow_arcDT : arcFlow fig1ClassicalFlow.toFun fig1ArcDT = 3 := by
  rw [arcFlow_fig1ClassicalFlow]; decide

/-- Flow carried by `fig1ClassicalFlow` on `(e, t)` is `3`. -/
@[simp, grind =]
theorem arcFlow_fig1ClassicalFlow_arcET : arcFlow fig1ClassicalFlow.toFun fig1ArcET = 3 := by
  rw [arcFlow_fig1ClassicalFlow]; decide

/-- The classical maximum flow `fig1ClassicalFlow` violates the conflict constraints `fig1Conflict`
(for example, green arcs `(s, b)` and `(e, t)` both carry positive flow). -/
theorem not_isConflictFree_fig1ClassicalFlow :
    ¬ IsConflictFree fig1Conflict fig1ClassicalFlow.toFun := by
  rw [isConflictFree_def]
  intro hcf
  exact hcf (a := fig1ArcSB) (b := fig1ArcET) (by decide) ⟨by simp, by simp⟩

/-- The classical flow `fig1ClassicalFlow` routes total $s$–$t$ flow value `9`. -/
@[simp, grind =]
theorem fig1ClassicalFlow_val : fig1ClassicalFlow.val = 9 := by
  rw [TauCeti.BoundedFlow.val_def, excessAt_fig1T]
  simp

/-- The singleton source cut `({fig1S}, {fig1S}ᶜ)` on `(fig1Digraph, fig1Cap)` has capacity
`3 + 6 = 9`. -/
theorem arrowSum_fig1_singleton_source :
    TauCeti.arrowSum (capAssignment fig1Cap) ({fig1S} : Finset (Fin 7))
      ({fig1S} : Finset (Fin 7))ᶜ = 9 := by
  rw [arrowSum_eq_sum_arcFlow]
  simp only [arcFlow_capAssignment]
  decide

/-- Every $s$–$t$ cut `(S, Sᶜ)` on `(fig1Digraph, fig1Cap)` has capacity at least `9`, establishing
that `9` is the exact minimum $s$–$t$ cut capacity of the underlying network. -/
theorem arrowSum_fig1_ge_nine {S : Finset (Fin 7)} (hs : fig1S ∈ S) (ht : fig1T ∉ S) :
    9 ≤ TauCeti.arrowSum (capAssignment fig1Cap) S Sᶜ := by
  rw [← fig1ClassicalFlow_val]
  exact fig1ClassicalFlow.val_le_arrowSum hs ht

/-- `fig1ClassicalFlow` is a maximum classical $s$–$t$ flow on `(fig1Digraph, fig1Cap)`, certified
by matching the singleton source cut capacity `9`. -/
theorem fig1ClassicalFlow_isMaximum : fig1ClassicalFlow.IsMaximum := by
  rw [TauCeti.Flow.isMaximum_iff]
  intro g
  have hcut : g.val ≤
      TauCeti.arrowSum (capAssignment fig1Cap) ({fig1S} : Finset (Fin 7))
        ({fig1S} : Finset (Fin 7))ᶜ :=
    g.val_le_arrowSum (Finset.mem_singleton_self fig1S) (by decide)
  rw [arrowSum_fig1_singleton_source] at hcut
  rwa [fig1ClassicalFlow_val]

/-- Without conflict constraints (`δ = fun _ ↦ ∅`), the maximum $s$–$t$ flow value on
`(fig1Digraph, fig1Cap)` equals `9`. -/
theorem maxConflictFlowVal_fig1_empty :
    maxConflictFlowVal fig1Digraph fig1Cap (fun _ ↦ ∅) fig1S fig1T = 9 := by
  rw [← classicalMaxFlow_val_eq_maxConflictFlowVal_empty fig1ClassicalFlow_isMaximum,
    fig1ClassicalFlow_val]

/-- Imposing `fig1Conflict` strictly reduces the maximum $s$–$t$ flow value on `fig1Digraph` from
the classical max-flow/min-cut value `9` down to `5`. -/
theorem maxConflictFlowVal_fig1_lt_empty :
    maxConflictFlowVal fig1Digraph fig1Cap fig1Conflict fig1S fig1T <
      maxConflictFlowVal fig1Digraph fig1Cap (fun _ ↦ ∅) fig1S fig1T := by
  rw [maxConflictFlowVal_fig1, maxConflictFlowVal_fig1_empty]
  decide

/-! ### MILP optimality witness and nodal flow-balance sink-variable discrepancy check -/

/-- Optimal strict-indicator MILP solution on `(fig1Digraph, fig1Cap, fig1Conflict, fig1S, fig1T)`
obtained by lifting `fig1OptFlow`. -/
noncomputable def fig1OptMILP :
    MILPSolution fig1Digraph fig1Cap fig1Conflict fig1S fig1T :=
  fig1OptFlow.toMILPSolution

/-- The flow assignment of `fig1OptMILP` equals `fig1OptFlow.toFun`. -/
theorem fig1OptMILP_f : fig1OptMILP.f = fig1OptFlow.toFun := by
  rw [fig1OptMILP, ConflictFlow.toMILPSolution_f]

/-- The MILP objective value of `fig1OptMILP` is `5`. -/
@[simp, grind =]
theorem fig1OptMILP_z : fig1OptMILP.z = 5 := by
  rw [fig1OptMILP, ConflictFlow.toMILPSolution_z, fig1OptFlow_val]

/-- `fig1OptMILP` satisfies the strict binary arc-indicator property `x_{ij} = 1 ↔ 0 < f_{ij}`. -/
theorem fig1OptMILP_isStrictIndicator : fig1OptMILP.IsStrictIndicator :=
  fig1OptFlow.isStrictIndicator_toMILPSolution

/-- The set of active indicator arcs `{a | fig1OptMILP.x a = 1}` equals the six-arc support
`{(s,a), (s,b), (a,d), (b,c), (c,t), (d,t)}`. -/
theorem activeArcSet_fig1OptMILP :
    fig1OptMILP.activeArcSet =
      ({fig1ArcSA, fig1ArcSB, fig1ArcAD, fig1ArcBC, fig1ArcCT, fig1ArcDT} :
        Set (Arc fig1Digraph)) := by
  rw [fig1OptMILP_isStrictIndicator.activeArcSet_eq_support, fig1OptMILP,
    ConflictFlow.toConflictFlow_toMILPSolution, support_fig1OptFlow]

/-- `fig1OptMILP` is an optimal solution of the repaired MILP on `fig1Digraph`. -/
theorem fig1OptMILP_isOptimal : fig1OptMILP.IsOptimal :=
  fig1OptFlow.isOptimal_toMILPSolution_iff.2 fig1OptFlow_isOptimal

/-- `fig1OptMILP` is also optimal over all raw-feasible MILP triples `(f, x, z)` without an explicit
`0 ≤ z` constraint. -/
theorem fig1OptMILP_isRawMILPOptimal :
    IsRawMILPOptimal fig1Digraph fig1Cap fig1Conflict fig1S fig1T
      fig1OptMILP.f fig1OptMILP.x fig1OptMILP.z :=
  fig1OptMILP_isOptimal.isRawMILPOptimal

/-- The optimal objective value `maxMILPVal` of the repaired MILP on
`(fig1Digraph, fig1Cap, fig1Conflict, fig1S, fig1T)` equals `5`. -/
@[simp]
theorem maxMILPVal_fig1 :
    maxMILPVal fig1Digraph fig1Cap fig1Conflict fig1S fig1T = 5 := by
  rw [maxMILPVal_eq_maxConflictFlowVal, maxConflictFlowVal_fig1]

/-- Missing-sink-branch verification on `fig1Digraph`: if the sink branch of the nodal flow-balance
equation is absent on `Fin 7` (leaving `-z` at `fig1S` and `0` elsewhere), every balanced assignment
forces `z = 0 ≠ 5`, and no assignment can attain the optimal flow value `5`. -/
theorem fig1_missing_sink_erratum :
    (∀ (f : TauCeti.Assignment fig1Digraph.AdjHom ℤ) (z : ℤ),
      (∀ i : Fin 7,
        TauCeti.excessAt f i = @ite _ (i = fig1S) (Classical.dec _) (-z) 0) →
      z = 0 ∧ z ≠ maxConflictFlowVal fig1Digraph fig1Cap fig1Conflict fig1S fig1T) ∧
    ¬ ∃ f : TauCeti.Assignment fig1Digraph.AdjHom ℤ,
        ∀ i : Fin 7,
          TauCeti.excessAt f i = @ite _ (i = fig1S) (Classical.dec _) (-5) 0 := by
  refine ⟨fun f z hbal ↦ ?_, ?_⟩
  · have hz : z = 0 := z_eq_zero_of_missing_sink_branch f fig1S z hbal
    rw [maxConflictFlowVal_fig1]
    exact ⟨hz, by omega⟩
  · rintro ⟨f, hbal⟩
    have hz : (5 : ℤ) = 0 := z_eq_zero_of_missing_sink_branch f fig1S 5 hbal
    omega

/-- Misdirected-sink verification on `fig1Digraph`: for every vertex `r : Fin 7` with `r ≠ fig1T`,
the optimal conflict-free flow `fig1OptFlow` of value `5` violates `flowBalanceRHS fig1S r 5` at the
sink vertex `fig1T` (and hence fails the nodal flow-balance system with `r` in place of `fig1T`). -/
theorem fig1_misdirected_sink_erratum (r : Fin 7) (hr : r ≠ fig1T) :
    TauCeti.excessAt fig1OptFlow.toFun fig1T ≠ flowBalanceRHS fig1S r 5 fig1T ∧
      ¬ ∀ i : Fin 7, TauCeti.excessAt fig1OptFlow.toFun i = flowBalanceRHS fig1S r 5 i := by
  have hne : TauCeti.excessAt fig1OptFlow.toFun fig1T ≠ flowBalanceRHS fig1S r 5 fig1T := by
    rw [← fig1OptFlow_val]
    exact fig1OptFlow.excessAt_sink_ne_flowBalanceRHS_of_ne fig1S_ne_fig1T hr
      (by rw [fig1OptFlow_val]; decide)
  exact ⟨hne, fun hall ↦ hne (hall fig1T)⟩

/-- Consolidated verification on the seven-vertex illustrative network: `fig1Digraph` is finite and
loopless with distinct terminals `fig1S ≠ fig1T`, strictly positive arc capacities on all 12 arcs,
symmetric irreflexive conflicts, exact MFPC and repaired MILP optimal value `5` (strictly below the
classical conflict-free-empty max-flow/min-cut value `9`), while both interpretations of an
unrepaired sink-variable condition fail on `fig1Digraph`. -/
theorem fig1_standing_assumptions_and_erratum_summary :
    Std.Irrefl fig1Digraph.Adj ∧
      fig1S ≠ fig1T ∧
      (∀ a : Arc fig1Digraph, 0 < fig1Cap a) ∧
      IsSymmetricIrreflConflict fig1Conflict ∧
      maxConflictFlowVal fig1Digraph fig1Cap fig1Conflict fig1S fig1T = 5 ∧
      maxMILPVal fig1Digraph fig1Cap fig1Conflict fig1S fig1T = 5 ∧
      maxConflictFlowVal fig1Digraph fig1Cap (fun _ ↦ ∅) fig1S fig1T = 9 ∧
      (¬ ∃ f : TauCeti.Assignment fig1Digraph.AdjHom ℤ,
          ∀ i : Fin 7,
            TauCeti.excessAt f i = @ite _ (i = fig1S) (Classical.dec _) (-5) 0) ∧
      ∀ r : Fin 7, r ≠ fig1T →
        TauCeti.excessAt fig1OptFlow.toFun fig1T ≠ flowBalanceRHS fig1S r 5 fig1T :=
  ⟨instIrreflFig1DigraphAdj, fig1S_ne_fig1T, fig1Cap_pos, isSymmetricIrreflConflict_fig1Conflict,
    maxConflictFlowVal_fig1, maxMILPVal_fig1, maxConflictFlowVal_fig1_empty,
    fig1_missing_sink_erratum.2, fun r hr ↦ (fig1_misdirected_sink_erratum r hr).1⟩

end Papers.arxiv_2503_19685

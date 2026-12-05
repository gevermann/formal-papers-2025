module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikky Avila, Hank He, Reza Rastegar, Jamie
   Tolan, Tobias Tiecke, and Brian White, "Catalyzing System-level Decarbonization: An Analysis
   of Carbon Matching As An Accounting Framework", arXiv:2511.19666 (v1),
   https://arxiv.org/abs/2511.19666v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19666.Defs

/-!
# DC Optimal Power Flow Formulation and Value Functions

Finite-grid DC Optimal Power Flow (DC OPF) network and dispatch structures, directed branch power
flows, nodal Kirchhoff power conservation, global generation cost optimality, and optimal emissions
and cost value functions over `ElectricalNetwork.lineSusceptanceMatrix` and
`ElectricalNetwork.busSusceptanceMatrix`, formalizing Sections 3.1--3.3 of `arXiv:2511.19666v1`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_19666.DCOPFNetwork`, `Papers.arxiv_2511_19666.DCOPFDispatch`,
  `Papers.arxiv_2511_19666.DCOPFNetwork.branchFlow`,
  `Papers.arxiv_2511_19666.DCOPFNetwork.dispatchCost`,
  `Papers.arxiv_2511_19666.DCOPFNetwork.dispatchEmissions`: finite DC OPF network and dispatch
  carriers, directed branch flows, total generation cost, and physical Scope 1 generation
  emissions.
- `Papers.arxiv_2511_19666.DCOPFNetwork.IsDCOPFFeasible`,
  `Papers.arxiv_2511_19666.DCOPFNetwork.IsDCOPFFeasible.isNodalPowerBalanced`,
  `Papers.arxiv_2511_19666.DCOPFNetwork.IsDCOPFOptimal`: DC OPF feasibility, bridge to
  incidence-matrix nodal Kirchhoff power balance (`IsNodalPowerBalanced`), and global cost
  optimality.
- `Papers.arxiv_2511_19666.dcopfOptimalEmissions`,
  `Papers.arxiv_2511_19666.dcopfOptimalEmissions_eq_of_unique`,
  `Papers.arxiv_2511_19666.dcopfOptimalCost`,
  `Papers.arxiv_2511_19666.dcopfOptimalCost_eq_of_isDCOPFOptimal`: optimization-induced
  system-wide Scope 1 emissions and minimum generation cost value functions together with unique
  and optimal-dispatch evaluation lemmas.

## Source correspondence

Compiled `main.tex` (`arXiv:2511.19666v1`):
- `\label{sec:simple_grids}`, `\label{table:variables}` (Sections 3.1--3.3):
  `Papers.arxiv_2511_19666.DCOPFNetwork`, `Papers.arxiv_2511_19666.DCOPFDispatch`,
  `Papers.arxiv_2511_19666.DCOPFNetwork.branchFlow`,
  `Papers.arxiv_2511_19666.DCOPFNetwork.dispatchCost`,
  `Papers.arxiv_2511_19666.DCOPFNetwork.dispatchEmissions`,
  `Papers.arxiv_2511_19666.DCOPFNetwork.IsDCOPFFeasible`,
  `Papers.arxiv_2511_19666.DCOPFNetwork.IsDCOPFFeasible.isNodalPowerBalanced`,
  `Papers.arxiv_2511_19666.DCOPFNetwork.IsDCOPFOptimal`,
  `Papers.arxiv_2511_19666.dcopfOptimalEmissions`,
  `Papers.arxiv_2511_19666.dcopfOptimalCost`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_19666

/-! ### DC Optimal Power Flow Carrier and Optimization Value Functions -/

section DCOPF

/-- Finite DC Optimal Power Flow (DC OPF) network on bus type `V` and directed transmission line
type `E_line`, specifying branch topology, susceptances, thermal capacities, and nodal generation
capacities, marginal generation costs, and Scope 1 emission rates. -/
@[ext]
structure DCOPFNetwork (V E_line : Type*) where
  /-- Source (tail) bus of each directed transmission line. -/
  fromNode : E_line → V
  /-- Sink (head) bus of each directed transmission line. -/
  toNode : E_line → V
  /-- Electrical susceptance of each transmission line. -/
  susceptance : E_line → ℝ
  /-- Thermal power flow capacity limit (MW) of each transmission line. -/
  lineCap : E_line → ℝ
  /-- Maximum generation capacity (MW) at each bus. -/
  genCap : V → ℝ
  /-- Unit generation cost (\$/MWh) at each bus. -/
  genCost : V → ℝ
  /-- Unit Scope 1 carbon emissions intensity rate (tons $\mathrm{CO_2e}$/MWh) at each bus. -/
  emissionRate : V → ℝ

/-- Nodal DC power flow dispatch on bus type `V`, consisting of nodal power generation `gen` and
nodal voltage phase angles `angle`. -/
@[ext]
structure DCOPFDispatch (V : Type*) where
  /-- Power generated (MW) at each bus. -/
  gen : V → ℝ
  /-- Voltage phase angle at each bus. -/
  angle : V → ℝ

/-- Directed DC branch power flows `B_line *ᵥ d.angle` induced by dispatch `d` on `net`. -/
@[expose] def DCOPFNetwork.branchFlow {V E_line : Type*} [Fintype V] [Fintype E_line]
    [DecidableEq V] [DecidableEq E_line] (net : DCOPFNetwork V E_line) (d : DCOPFDispatch V) :
    E_line → ℝ :=
  Matrix.mulVec (ElectricalNetwork.lineSusceptanceMatrix net.fromNode net.toNode net.susceptance)
    d.angle

theorem DCOPFNetwork.branchFlow_def {V E_line : Type*} [Fintype V] [Fintype E_line] [DecidableEq V]
    [DecidableEq E_line] (net : DCOPFNetwork V E_line) (d : DCOPFDispatch V) :
    net.branchFlow d =
      Matrix.mulVec
        (ElectricalNetwork.lineSusceptanceMatrix net.fromNode net.toNode net.susceptance)
        d.angle := rfl

@[simp, grind =]
theorem DCOPFNetwork.branchFlow_apply {V E_line : Type*} [Fintype V] [Fintype E_line]
    [DecidableEq V] [DecidableEq E_line] (net : DCOPFNetwork V E_line) (d : DCOPFDispatch V)
    (e : E_line) :
    net.branchFlow d e =
      net.susceptance e * (d.angle (net.fromNode e) - d.angle (net.toNode e)) := by
  rw [branchFlow_def, ElectricalNetwork.lineSusceptanceMatrix_mulVec_apply]

/-- Total system generation cost `∑ i, net.genCost i * d.gen i` of dispatch `d` on `net`. -/
@[expose] def DCOPFNetwork.dispatchCost {V E_line : Type*} [Fintype V]
    (net : DCOPFNetwork V E_line) (d : DCOPFDispatch V) : ℝ :=
  ∑ i : V, net.genCost i * d.gen i

theorem DCOPFNetwork.dispatchCost_def {V E_line : Type*} [Fintype V] (net : DCOPFNetwork V E_line)
    (d : DCOPFDispatch V) :
    net.dispatchCost d = ∑ i : V, net.genCost i * d.gen i := rfl

/-- Total physical Scope 1 generation emissions `systemEmissions net.emissionRate d.gen` of
dispatch `d` on `net`. -/
@[expose] def DCOPFNetwork.dispatchEmissions {V E_line : Type*} [Fintype V]
    (net : DCOPFNetwork V E_line) (d : DCOPFDispatch V) : ℝ :=
  systemEmissions net.emissionRate d.gen

theorem DCOPFNetwork.dispatchEmissions_def {V E_line : Type*} [Fintype V]
    (net : DCOPFNetwork V E_line) (d : DCOPFDispatch V) :
    net.dispatchEmissions d = systemEmissions net.emissionRate d.gen := rfl

/-- Feasibility of dispatch `d` for nodal demand profile `load` on `net`: nodal generation bounds
`0 ≤ d.gen i ≤ net.genCap i`, thermal branch flow limits `|net.branchFlow d e| ≤ net.lineCap e`,
and nodal DC Kirchhoff power balance `B_bus *ᵥ d.angle = d.gen - load`. -/
@[expose] def DCOPFNetwork.IsDCOPFFeasible {V E_line : Type*} [Fintype V] [Fintype E_line]
    [DecidableEq V] [DecidableEq E_line] (net : DCOPFNetwork V E_line) (load : V → ℝ)
    (d : DCOPFDispatch V) : Prop :=
  (∀ i : V, 0 ≤ d.gen i ∧ d.gen i ≤ net.genCap i) ∧
    (∀ e : E_line, |net.branchFlow d e| ≤ net.lineCap e) ∧
    Matrix.mulVec (ElectricalNetwork.busSusceptanceMatrix net.fromNode net.toNode net.susceptance)
      d.angle = d.gen - load

theorem DCOPFNetwork.isDCOPFFeasible_def {V E_line : Type*} [Fintype V] [Fintype E_line]
    [DecidableEq V] [DecidableEq E_line] (net : DCOPFNetwork V E_line) (load : V → ℝ)
    (d : DCOPFDispatch V) :
    net.IsDCOPFFeasible load d =
      ((∀ i : V, 0 ≤ d.gen i ∧ d.gen i ≤ net.genCap i) ∧
        (∀ e : E_line, |net.branchFlow d e| ≤ net.lineCap e) ∧
        Matrix.mulVec
          (ElectricalNetwork.busSusceptanceMatrix net.fromNode net.toNode net.susceptance)
          d.angle = d.gen - load) := rfl

@[simp, grind =]
theorem DCOPFNetwork.isDCOPFFeasible_iff {V E_line : Type*} [Fintype V] [Fintype E_line]
    [DecidableEq V] [DecidableEq E_line] (net : DCOPFNetwork V E_line) (load : V → ℝ)
    (d : DCOPFDispatch V) :
    net.IsDCOPFFeasible load d ↔
      (∀ i : V, 0 ≤ d.gen i ∧ d.gen i ≤ net.genCap i) ∧
        (∀ e : E_line, |net.branchFlow d e| ≤ net.lineCap e) ∧
        Matrix.mulVec
          (ElectricalNetwork.busSusceptanceMatrix net.fromNode net.toNode net.susceptance)
          d.angle = d.gen - load := Iff.rfl

/-- Every DC OPF feasible dispatch satisfies incidence-matrix nodal Kirchhoff power conservation
`IsNodalPowerBalanced net.fromNode net.toNode (net.branchFlow d) d.gen load`. -/
theorem DCOPFNetwork.IsDCOPFFeasible.isNodalPowerBalanced {V E_line : Type*} [Fintype V]
    [Fintype E_line] [DecidableEq V] [DecidableEq E_line] {net : DCOPFNetwork V E_line}
    {load : V → ℝ} {d : DCOPFDispatch V} (h : net.IsDCOPFFeasible load d) :
    IsNodalPowerBalanced net.fromNode net.toNode (net.branchFlow d) d.gen load := by
  have hbal := ((net.isDCOPFFeasible_iff load d).mp h).2.2
  rw [ElectricalNetwork.busSusceptanceMatrix_def, ← Matrix.mulVec_mulVec, ← net.branchFlow_def,
    Matrix.neg_mulVec] at hbal
  rw [isNodalPowerBalanced_iff]
  intro i
  have hi := congrFun hbal i
  simp only [Pi.neg_apply, Pi.sub_apply] at hi
  rw [netTransmissionIn_def]
  linarith

/-- Global cost optimality of dispatch `d` for nodal demand profile `load` on `net`: `d` is DC OPF
feasible and minimizes `net.dispatchCost` over all feasible dispatches. -/
@[expose] def DCOPFNetwork.IsDCOPFOptimal {V E_line : Type*} [Fintype V] [Fintype E_line]
    [DecidableEq V] [DecidableEq E_line] (net : DCOPFNetwork V E_line) (load : V → ℝ)
    (d : DCOPFDispatch V) : Prop :=
  net.IsDCOPFFeasible load d ∧
    ∀ d' : DCOPFDispatch V, net.IsDCOPFFeasible load d' → net.dispatchCost d ≤ net.dispatchCost d'

theorem DCOPFNetwork.isDCOPFOptimal_def {V E_line : Type*} [Fintype V] [Fintype E_line]
    [DecidableEq V] [DecidableEq E_line] (net : DCOPFNetwork V E_line) (load : V → ℝ)
    (d : DCOPFDispatch V) :
    net.IsDCOPFOptimal load d =
      (net.IsDCOPFFeasible load d ∧
        ∀ d' : DCOPFDispatch V, net.IsDCOPFFeasible load d' →
          net.dispatchCost d ≤ net.dispatchCost d') := rfl

@[simp, grind =]
theorem DCOPFNetwork.isDCOPFOptimal_iff {V E_line : Type*} [Fintype V] [Fintype E_line]
    [DecidableEq V] [DecidableEq E_line] (net : DCOPFNetwork V E_line) (load : V → ℝ)
    (d : DCOPFDispatch V) :
    net.IsDCOPFOptimal load d ↔
      net.IsDCOPFFeasible load d ∧
        ∀ d' : DCOPFDispatch V, net.IsDCOPFFeasible load d' →
          net.dispatchCost d ≤ net.dispatchCost d' := Iff.rfl

/-- System-wide Scope 1 emissions Value Function `sInf (net.dispatchEmissions '' {d | Optimal d})`
induced by cost-minimizing DC OPF dispatch at nodal demand profile `load`. -/
@[expose] noncomputable def dcopfOptimalEmissions {V E_line : Type*} [Fintype V] [Fintype E_line]
    [DecidableEq V] [DecidableEq E_line] (net : DCOPFNetwork V E_line) (load : V → ℝ) : ℝ :=
  sInf (net.dispatchEmissions '' {d | net.IsDCOPFOptimal load d})

theorem dcopfOptimalEmissions_def {V E_line : Type*} [Fintype V] [Fintype E_line] [DecidableEq V]
    [DecidableEq E_line] (net : DCOPFNetwork V E_line) (load : V → ℝ) :
    dcopfOptimalEmissions net load =
      sInf (net.dispatchEmissions '' {d | net.IsDCOPFOptimal load d}) := rfl

/-- Whenever an optimal DC OPF dispatch exists and every optimal dispatch achieves Scope 1
emissions `v`, `dcopfOptimalEmissions net load` equals `v`. -/
theorem dcopfOptimalEmissions_eq_of_unique {V E_line : Type*} [Fintype V] [Fintype E_line]
    [DecidableEq V] [DecidableEq E_line] {net : DCOPFNetwork V E_line} {load : V → ℝ} {v : ℝ}
    (hex : ∃ d₀, net.IsDCOPFOptimal load d₀)
    (huniq : ∀ d, net.IsDCOPFOptimal load d → net.dispatchEmissions d = v) :
    dcopfOptimalEmissions net load = v := by
  obtain ⟨d₀, hd₀⟩ := hex
  have himg : net.dispatchEmissions '' {d | net.IsDCOPFOptimal load d} = {v} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨d, hd, hy⟩ ↦ hy.symm.trans (huniq d hd), fun hy ↦ ⟨d₀, hd₀, hy ▸ huniq d₀ hd₀⟩⟩
  rw [dcopfOptimalEmissions_def, himg, csInf_singleton]

/-- Minimum total generation cost `sInf (net.dispatchCost '' {d | Feasible d})` of DC OPF at nodal
demand profile `load`. -/
@[expose] noncomputable def dcopfOptimalCost {V E_line : Type*} [Fintype V] [Fintype E_line]
    [DecidableEq V] [DecidableEq E_line] (net : DCOPFNetwork V E_line) (load : V → ℝ) : ℝ :=
  sInf (net.dispatchCost '' {d | net.IsDCOPFFeasible load d})

theorem dcopfOptimalCost_def {V E_line : Type*} [Fintype V] [Fintype E_line] [DecidableEq V]
    [DecidableEq E_line] (net : DCOPFNetwork V E_line) (load : V → ℝ) :
    dcopfOptimalCost net load = sInf (net.dispatchCost '' {d | net.IsDCOPFFeasible load d}) := rfl

/-- If `d₀` is an optimal DC OPF dispatch for `load`, then `dcopfOptimalCost net load` equals
`net.dispatchCost d₀`. -/
theorem dcopfOptimalCost_eq_of_isDCOPFOptimal {V E_line : Type*} [Fintype V] [Fintype E_line]
    [DecidableEq V] [DecidableEq E_line] {net : DCOPFNetwork V E_line} {load : V → ℝ}
    {d₀ : DCOPFDispatch V} (hopt : net.IsDCOPFOptimal load d₀) :
    dcopfOptimalCost net load = net.dispatchCost d₀ := by
  rw [dcopfOptimalCost_def]
  refine IsLeast.csInf_eq ⟨⟨d₀, hopt.1, rfl⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  exact hopt.2 d hd

end DCOPF

end Papers.arxiv_2511_19666

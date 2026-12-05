module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Lo Bianco, Willem van Jaarsveld,
   Jeroen Middelhuis, Luca Begnardi, Remco Dijkman, "Automated decision-making for dynamic task
   assignment at scale", arXiv:2504.19933 (v1), https://arxiv.org/abs/2504.19933. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19933.Transitions
public import Papers.arxiv_2504_19933.Observation
public import Papers.arxiv_2504_19933.Agent

/-!
# Actor-Critic Readouts, Baseline Policies, and Worked Observation MDP Verification

Formalizes the actor-critic readouts of Section 4.3, the baseline assignment heuristics of
Section 6.1, and the worked 3-resource, 2-activity example of `arXiv:2504.19933v1` under standard
Lean axioms:

- **Masked actor policy and critic readout**: feasibility predicate `AssignmentNode.IsFeasible`,
  masked Boltzmann/softmax probabilities `maskedPolicyProb`, `maskedPolicyPMF`, stationary policy
  lift `maskedStationaryPolicy`, masked log-softmax identity, uniform `randomPolicyPMF`
  specialization (`z = 0`), and affine critic readout `criticValueReadout`.
- **Baseline assignment heuristics**: `IsFIFOCaseSelection` and `IsSPTAssignment` with existence
  theorems on every feasible DTAP state and realization as a valid `IsFeasibleCaseAssignment`.
- **Worked 3-resource, 2-activity example**: `fig4DTAP`, `fig4InitialState`, `fig4PostAssignState`,
  `fig4Transition`, joint verification of `\cref{fig:bipartite_graph}` and
  `\cref{fig:assignment_graph}` (showing `(c, β)` drops from `bipartiteObsGraph` and is isolated
  to its self-loop in `observationDigraph`), and `fig4ObservationMDP` verifying the Bellman
  expectation equation under `maskedStationaryPolicy`.

## Main declarations

- `Papers.«arxiv-2504.19933».AssignmentNode.IsFeasible`,
  `Papers.«arxiv-2504.19933».feasibleAssignmentFinset`.
- `Papers.«arxiv-2504.19933».maskedPolicyProb`, `Papers.«arxiv-2504.19933».maskedPolicyPMF`,
  `Papers.«arxiv-2504.19933».maskedStationaryPolicy`,
  `Papers.«arxiv-2504.19933».randomPolicyPMF`,
  `Papers.«arxiv-2504.19933».criticValueReadout`.
- `Papers.«arxiv-2504.19933».IsFIFOCaseSelection`, `Papers.«arxiv-2504.19933».IsSPTAssignment`,
  `Papers.«arxiv-2504.19933».IsSPTAssignment.exists_fifo_feasibleCaseAssignment`.
- `Papers.«arxiv-2504.19933».fig4DTAP`, `Papers.«arxiv-2504.19933».fig4Transition`,
  `Papers.«arxiv-2504.19933».fig4_observation_ratios_and_transitions`,
  `Papers.«arxiv-2504.19933».fig4_bipartiteObsGraph_transitions`,
  `Papers.«arxiv-2504.19933».fig4ObservationMDP`,
  `Papers.«arxiv-2504.19933».fig4ObservationMDP_valueFunction_maskedStationaryPolicy`.

## Source correspondence

Corresponds to `04_method.tex` (L67–79, L104–134) and
`06_results.tex` (L1–4) (`arXiv:2504.19933v1`):
- Actor-critic readouts & baselines (`04_method.tex:68, 131-133`, `06_results.tex:3`):
  `maskedPolicyProb`, `maskedPolicyPMF`, `maskedStationaryPolicy`, `randomPolicyPMF`,
  `criticValueReadout`, `IsFIFOCaseSelection`, `IsSPTAssignment`.
- Worked diagrams (`\cref{fig:bipartite_graph}`, `\cref{fig:assignment_graph}`): `fig4DTAP`,
  `fig4Transition`, `fig4_bipartiteObsGraph_transitions`, `fig4_observation_ratios_and_transitions`,
  `fig4ObservationMDP`.

## Formalization notes

In `\cref{fig:assignment_graph}`, node `(β, c)` is printed with feature `1`, whereas
`04_method.tex:67` and `\cref{fig:bipartite_graph}` state average completion time `2`; `fig4DTAP`
follows `04_method.tex:67` and `\cref{fig:bipartite_graph}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_19933

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal

universe u v

/-! ### 1. Masked Actor Policy, Critic Readout, and Baseline Heuristics
(`04_method.tex:68, 131-133`, `06_results.tex:3`) -/

section PolicyAndHeuristics

variable {M : Type u} {L : Type v} [Fintype M] [Fintype L]

/-- Feasibility predicate on an assignment node `j_{(l,m)} ∈ J` in state `s`. -/
def AssignmentNode.IsFeasible (P : DTAPInstance M L) (s : DTAPState M L)
    (j : AssignmentNode P.resourcePairs) : Prop :=
  s.IsFeasiblePair P j.pair.1.1 j.pair.1.2

@[simp, grind =] lemma AssignmentNode.isFeasible_iff (P : DTAPInstance M L) (s : DTAPState M L)
    (j : AssignmentNode P.resourcePairs) :
    j.IsFeasible P s ↔ s.IsFeasiblePair P j.pair.1.1 j.pair.1.2 := (Iff.rfl)

/-- Finite subset of selectable (feasible) assignment nodes in state `s`. -/
def feasibleAssignmentFinset (P : DTAPInstance M L) (s : DTAPState M L) :
    Finset (AssignmentNode P.resourcePairs) := by
  classical exact Finset.univ.filter (fun j ↦ j.IsFeasible P s)

@[simp, grind =] lemma mem_feasibleAssignmentFinset_iff (P : DTAPInstance M L)
    (s : DTAPState M L) (j : AssignmentNode P.resourcePairs) :
    j ∈ feasibleAssignmentFinset P s ↔ j.IsFeasible P s := by
  classical
  change j ∈ Finset.univ.filter (fun j ↦ j.IsFeasible P s) ↔ _
  simp

/-- `feasibleAssignmentFinset P s` is nonempty iff `s.HasFeasibleAssignment P`. -/
theorem feasibleAssignmentFinset_nonempty_iff (P : DTAPInstance M L) (s : DTAPState M L) :
    (feasibleAssignmentFinset P s).Nonempty ↔ s.HasFeasibleAssignment P := by
  rw [Finset.Nonempty, s.hasFeasibleAssignment_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j.pair.1.1, j.pair.1.2, (mem_feasibleAssignmentFinset_iff P s j).mp hj⟩,
    fun ⟨l, m, hfeas⟩ ↦ ?_⟩
  have hmem : (l, m) ∈ P.resourcePairs := ((s.isFeasiblePair_iff P l m).mp hfeas).1
  exact ⟨⟨⟨(l, m), hmem⟩⟩, (mem_feasibleAssignmentFinset_iff P s _).mpr hfeas⟩

/-- Masked softmax action-selection probability over `AssignmentNode P.resourcePairs` induced by
raw HAN logits `z`, assigning zero mass to unfeasible assignment nodes (`-∞` mask). -/
def maskedPolicyProb (P : DTAPInstance M L) (s : DTAPState M L)
    (z : AssignmentNode P.resourcePairs → ℝ) (j : AssignmentNode P.resourcePairs) : ℝ := by
  classical exact if j.IsFeasible P s then
    Real.exp (z j) / ∑ j' ∈ feasibleAssignmentFinset P s, Real.exp (z j')
  else 0

/-- Unfeasible assignment nodes receive selection probability `0` under `maskedPolicyProb`. -/
theorem maskedPolicyProb_of_not_isFeasible (P : DTAPInstance M L) (s : DTAPState M L)
    (z : AssignmentNode P.resourcePairs → ℝ) {j : AssignmentNode P.resourcePairs}
    (hj : ¬ j.IsFeasible P s) :
    maskedPolicyProb P s z j = 0 := by
  classical
  change (if j.IsFeasible P s then _ else 0) = 0
  exact ite_eq_right_iff.mpr fun h ↦ (hj h).elim

/-- On any feasible assignment node `j`, `maskedPolicyProb` evaluates to the masked Boltzmann
ratio `exp(z_j) / ∑_{j' feasible} exp(z_{j'})`. -/
theorem maskedPolicyProb_of_isFeasible (P : DTAPInstance M L) (s : DTAPState M L)
    (z : AssignmentNode P.resourcePairs → ℝ) {j : AssignmentNode P.resourcePairs}
    (hj : j.IsFeasible P s) :
    maskedPolicyProb P s z j =
      Real.exp (z j) / ∑ j' ∈ feasibleAssignmentFinset P s, Real.exp (z j') := by
  classical
  change (if j.IsFeasible P s then _ else 0) = _
  exact ite_eq_left_iff.mpr fun h ↦ (h hj).elim

/-- Every coordinate of `maskedPolicyProb P s z` is nonnegative. -/
theorem maskedPolicyProb_nonneg (P : DTAPInstance M L) (s : DTAPState M L)
    (z : AssignmentNode P.resourcePairs → ℝ) (j : AssignmentNode P.resourcePairs) :
    0 ≤ maskedPolicyProb P s z j := by
  by_cases hj : j.IsFeasible P s
  · rw [maskedPolicyProb_of_isFeasible P s z hj]
    exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  · rw [maskedPolicyProb_of_not_isFeasible P s z hj]

/-- `maskedPolicyProb P s z j` is strictly positive iff `j` is feasible in `s`. -/
theorem maskedPolicyProb_pos_iff (P : DTAPInstance M L) (s : DTAPState M L)
    (z : AssignmentNode P.resourcePairs → ℝ) (j : AssignmentNode P.resourcePairs) :
    0 < maskedPolicyProb P s z j ↔ j.IsFeasible P s := by
  refine ⟨fun hpos ↦ ?_, fun hj ↦ ?_⟩
  · by_contra hj
    rw [maskedPolicyProb_of_not_isFeasible P s z hj] at hpos
    exact lt_irrefl 0 hpos
  · rw [maskedPolicyProb_of_isFeasible P s z hj]
    exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _)
      ⟨j, (mem_feasibleAssignmentFinset_iff P s j).mpr hj⟩)

/-- Whenever `s.HasFeasibleAssignment P`, `maskedPolicyProb P s z` is a probability distribution
on `AssignmentNode P.resourcePairs`. -/
theorem isProbDist_maskedPolicyProb (P : DTAPInstance M L) {s : DTAPState M L}
    (hs : s.HasFeasibleAssignment P) (z : AssignmentNode P.resourcePairs → ℝ) :
    IsProbDist (maskedPolicyProb P s z) := by
  classical
  rw [isProbDist_iff]
  refine ⟨maskedPolicyProb_nonneg P s z, ?_⟩
  have hden_pos : 0 < ∑ j' ∈ feasibleAssignmentFinset P s, Real.exp (z j') :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ((feasibleAssignmentFinset_nonempty_iff P s).mpr hs)
  have hsum : (∑ j : AssignmentNode P.resourcePairs, maskedPolicyProb P s z j) =
      ∑ j ∈ feasibleAssignmentFinset P s,
        Real.exp (z j) / ∑ j' ∈ feasibleAssignmentFinset P s, Real.exp (z j') := by
    rw [← Finset.sum_subset (Finset.subset_univ (feasibleAssignmentFinset P s))]
    · exact Finset.sum_congr rfl fun j hj ↦
        maskedPolicyProb_of_isFeasible P s z ((mem_feasibleAssignmentFinset_iff P s j).mp hj)
    · intro j _ hj
      exact maskedPolicyProb_of_not_isFeasible P s z
        (fun h ↦ hj ((mem_feasibleAssignmentFinset_iff P s j).mpr h))
  rw [hsum, ← Finset.sum_div]
  exact div_self hden_pos.ne'

/-- Masked policy `PMF` over `AssignmentNode P.resourcePairs` when `s.HasFeasibleAssignment P`. -/
def maskedPolicyPMF (P : DTAPInstance M L) {s : DTAPState M L}
    (hs : s.HasFeasibleAssignment P) (z : AssignmentNode P.resourcePairs → ℝ) :
    PMF (AssignmentNode P.resourcePairs) :=
  (isProbDist_maskedPolicyProb P hs z).toPMF

@[simp, grind =] lemma toReal_maskedPolicyPMF_apply (P : DTAPInstance M L) {s : DTAPState M L}
    (hs : s.HasFeasibleAssignment P) (z : AssignmentNode P.resourcePairs → ℝ)
    (j : AssignmentNode P.resourcePairs) :
    (maskedPolicyPMF P hs z j).toReal = maskedPolicyProb P s z j :=
  (isProbDist_maskedPolicyProb P hs z).toReal_toPMF_apply j

/-- Uniform **Random** baseline policy `PMF` selecting uniformly among feasible assignment nodes
(`06_results.tex:3`). -/
def randomPolicyPMF (P : DTAPInstance M L) {s : DTAPState M L}
    (hs : s.HasFeasibleAssignment P) : PMF (AssignmentNode P.resourcePairs) :=
  maskedPolicyPMF P hs 0

/-- Stationary MDP policy `O → PMF (AssignmentNode P.resourcePairs)` induced by a GNN logit head
`logits : O → AssignmentNode P.resourcePairs → ℝ` over any observation space `O` representing
feasible DTAP states `stateOf : O → DTAPState M L`. -/
def maskedStationaryPolicy {O : Type*} (P : DTAPInstance M L)
    (stateOf : O → DTAPState M L) (hfeas : ∀ o : O, (stateOf o).HasFeasibleAssignment P)
    (logits : O → AssignmentNode P.resourcePairs → ℝ) :
    MDP.StationaryPolicy O (AssignmentNode P.resourcePairs) :=
  fun o ↦ maskedPolicyPMF P (hfeas o) (logits o)

@[simp, grind =] lemma toReal_maskedStationaryPolicy_apply {O : Type*}
    (P : DTAPInstance M L) (stateOf : O → DTAPState M L)
    (hfeas : ∀ o : O, (stateOf o).HasFeasibleAssignment P)
    (logits : O → AssignmentNode P.resourcePairs → ℝ)
    (o : O) (j : AssignmentNode P.resourcePairs) :
    (maskedStationaryPolicy P stateOf hfeas logits o j).toReal =
      maskedPolicyProb P (stateOf o) (logits o) j :=
  toReal_maskedPolicyPMF_apply P (hfeas o) (logits o) j

/-- Unfeasible assignment nodes have selection probability `0` under `maskedStationaryPolicy`. -/
theorem maskedStationaryPolicy_apply_eq_zero_of_not_isFeasible {O : Type*}
    (P : DTAPInstance M L) (stateOf : O → DTAPState M L)
    (hfeas : ∀ o : O, (stateOf o).HasFeasibleAssignment P)
    (logits : O → AssignmentNode P.resourcePairs → ℝ)
    (o : O) {j : AssignmentNode P.resourcePairs} (hj : ¬ j.IsFeasible P (stateOf o)) :
    maskedStationaryPolicy P stateOf hfeas logits o j = 0 := by
  have hreal := toReal_maskedStationaryPolicy_apply P stateOf hfeas logits o j
  rw [maskedPolicyProb_of_not_isFeasible P (stateOf o) (logits o) hj] at hreal
  exact (ENNReal.toReal_eq_zero_iff _).mp hreal |>.resolve_right
    ((maskedStationaryPolicy P stateOf hfeas logits o).apply_ne_top j)

/-- Masked log-softmax identity on feasible assignment nodes:
`log π_z(j) = z_j - log ∑_{j' feasible} exp(z_{j'})`. -/
theorem log_maskedPolicyProb_of_isFeasible (P : DTAPInstance M L) (s : DTAPState M L)
    (z : AssignmentNode P.resourcePairs → ℝ) {j : AssignmentNode P.resourcePairs}
    (hj : j.IsFeasible P s) :
    Real.log (maskedPolicyProb P s z j) =
      z j - Real.log (∑ j' ∈ feasibleAssignmentFinset P s, Real.exp (z j')) := by
  have hden_pos : 0 < ∑ j' ∈ feasibleAssignmentFinset P s, Real.exp (z j') :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, (mem_feasibleAssignmentFinset_iff P s j).mpr hj⟩
  rw [maskedPolicyProb_of_isFeasible P s z hj,
    Real.log_div (Real.exp_pos (z j)).ne' hden_pos.ne', Real.log_exp]

/-- Uniform Random baseline specialization: at zero logits `z = 0`, `maskedPolicyProb` assigns
uniform probability `1 / |feasibleAssignmentFinset P s|` to each feasible assignment node. -/
theorem maskedPolicyProb_zero_of_isFeasible (P : DTAPInstance M L) (s : DTAPState M L)
    {j : AssignmentNode P.resourcePairs} (hj : j.IsFeasible P s) :
    maskedPolicyProb P s 0 j = 1 / ((feasibleAssignmentFinset P s).card : ℝ) := by
  rw [maskedPolicyProb_of_isFeasible P s 0 hj]; simp

/-- `randomPolicyPMF` assigns equal probability `1 / |feasibleAssignmentFinset P s|` to each
feasible assignment node. -/
theorem toReal_randomPolicyPMF_of_isFeasible (P : DTAPInstance M L)
    {s : DTAPState M L} (hs : s.HasFeasibleAssignment P) {j : AssignmentNode P.resourcePairs}
    (hj : j.IsFeasible P s) :
    (randomPolicyPMF P hs j).toReal = 1 / ((feasibleAssignmentFinset P s).card : ℝ) := by
  rw [randomPolicyPMF, toReal_maskedPolicyPMF_apply, maskedPolicyProb_zero_of_isFeasible P s hj]

/-- Value-network critic readout summing `d`-dimensional assignment-node embeddings pointwise
and applying a scalar affine layer `readout : (Fin d → ℝ) →ᵃ[ℝ] ℝ`. -/
def criticValueReadout {P : DTAPInstance M L} {d : ℕ}
    (emb : AssignmentNode P.resourcePairs → (Fin d → ℝ))
    (readout : (Fin d → ℝ) →ᵃ[ℝ] ℝ) : ℝ :=
  readout (∑ j : AssignmentNode P.resourcePairs, emb j)

@[simp, grind =] lemma criticValueReadout_apply {P : DTAPInstance M L} {d : ℕ}
    (emb : AssignmentNode P.resourcePairs → (Fin d → ℝ))
    (readout : (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    criticValueReadout emb readout = readout (∑ j : AssignmentNode P.resourcePairs, emb j) := (rfl)

/-- Linear-plus-bias decomposition of `criticValueReadout` across assignment nodes. -/
theorem criticValueReadout_eq_sum_linear_add_const {P : DTAPInstance M L} {d : ℕ}
    (emb : AssignmentNode P.resourcePairs → (Fin d → ℝ))
    (readout : (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    criticValueReadout emb readout =
      (∑ j : AssignmentNode P.resourcePairs, readout.linear (emb j)) + readout 0 := by
  have hvadd : (∑ j : AssignmentNode P.resourcePairs, emb j) =
      (∑ j : AssignmentNode P.resourcePairs, emb j) +ᵥ (0 : Fin d → ℝ) := by simp
  rw [criticValueReadout_apply, hvadd, AffineMap.map_vadd, map_sum, vadd_eq_add]

/-- First-In-First-Out (FIFO) case selection for activity `l`: selects an active case `c ∈ C^a_τ`
with `c.activity = l` minimizing `arrivalTime` among all active cases at activity `l`. -/
def IsFIFOCaseSelection {M : Type u} {L : Type v}
    (s : DTAPState M L) (l : L) (c : DTAPCase L) : Prop :=
  c ∈ s.activeCases ∧ c.activity = l ∧
    ∀ c' ∈ s.activeCases, c'.activity = l → c.arrivalTime ≤ c'.arrivalTime

@[simp, grind =] lemma isFIFOCaseSelection_iff {M : Type u} {L : Type v}
    (s : DTAPState M L) (l : L) (c : DTAPCase L) :
    IsFIFOCaseSelection s l c ↔
      c ∈ s.activeCases ∧ c.activity = l ∧
        ∀ c' ∈ s.activeCases, c'.activity = l → c.arrivalTime ≤ c'.arrivalTime := (Iff.rfl)

/-- Existence of a FIFO-selected active case whenever `C^a_τ` contains a case at activity `l`. -/
theorem exists_isFIFOCaseSelection {M : Type u} {L : Type v}
    (s : DTAPState M L) (l : L) (hex : ∃ c ∈ s.activeCases, c.activity = l) :
    ∃ c : DTAPCase L, IsFIFOCaseSelection s l c := by
  classical
  let S : Finset (DTAPCase L) := (s.activeCases.filter (fun c ↦ c.activity = l)).toFinset
  obtain ⟨c₀, hc₀_mem, hc₀_act⟩ := hex
  have hS : S.Nonempty :=
    ⟨c₀, Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hc₀_mem, hc₀_act⟩)⟩
  obtain ⟨c, hcS, hcmin⟩ := Finset.exists_min_image S DTAPCase.arrivalTime hS
  obtain ⟨hc_mem, hc_act⟩ := Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hcS)
  exact ⟨c, hc_mem, hc_act, fun c' hc'_mem hc'_act ↦
    hcmin c' (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hc'_mem, hc'_act⟩))⟩

/-- Shortest Processing Time (SPT) assignment heuristic: selects a feasible assignment node
`j ∈ J` minimizing `assignmentFeature P j = μ_{(l,m)}` over all feasible assignments. -/
def IsSPTAssignment (P : DTAPInstance M L) (s : DTAPState M L)
    (j : AssignmentNode P.resourcePairs) : Prop :=
  j.IsFeasible P s ∧
    ∀ j' : AssignmentNode P.resourcePairs, j'.IsFeasible P s →
      assignmentFeature P j ≤ assignmentFeature P j'

@[simp, grind =] lemma isSPTAssignment_iff (P : DTAPInstance M L) (s : DTAPState M L)
    (j : AssignmentNode P.resourcePairs) :
    IsSPTAssignment P s j ↔
      j.IsFeasible P s ∧
        ∀ j' : AssignmentNode P.resourcePairs, j'.IsFeasible P s →
          assignmentFeature P j ≤ assignmentFeature P j' := (Iff.rfl)

/-- Existence of an SPT assignment node whenever `s.HasFeasibleAssignment P`. -/
theorem exists_isSPTAssignment (P : DTAPInstance M L) {s : DTAPState M L}
    (hs : s.HasFeasibleAssignment P) :
    ∃ j : AssignmentNode P.resourcePairs, IsSPTAssignment P s j := by
  obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image (feasibleAssignmentFinset P s)
    (assignmentFeature P) ((feasibleAssignmentFinset_nonempty_iff P s).mpr hs)
  exact ⟨j, (mem_feasibleAssignmentFinset_iff P s j).mp hj_mem,
    fun j' hj' ↦ hj_min j' ((mem_feasibleAssignmentFinset_iff P s j').mpr hj')⟩

/-- Every SPT assignment node `j = (l, m)` pairs with a FIFO-selected active case `c` to yield
a feasible case assignment `(m, c)` in `s`. -/
theorem IsSPTAssignment.exists_fifo_feasibleCaseAssignment {P : DTAPInstance M L}
    {s : DTAPState M L} {j : AssignmentNode P.resourcePairs} (hj : IsSPTAssignment P s j) :
    ∃ c : DTAPCase L,
      IsFIFOCaseSelection s j.pair.1.1 c ∧ s.IsFeasibleCaseAssignment P j.pair.1.2 c := by
  obtain ⟨hlm, hm, hex⟩ := (s.isFeasiblePair_iff P j.pair.1.1 j.pair.1.2).mp hj.1
  obtain ⟨c, hfifo⟩ := exists_isFIFOCaseSelection s j.pair.1.1 hex
  exact ⟨c, hfifo, (s.isFeasibleCaseAssignment_iff P j.pair.1.2 c).mpr
    ⟨hm, hfifo.1, hfifo.2.1.symm ▸ hlm⟩⟩

end PolicyAndHeuristics

/-! ### 2. Worked Three-Resource, Two-Activity Example and Concrete `ObservationMDP`
(`04_method.tex:67-68`, `\cref{fig:bipartite_graph}`, `\cref{fig:assignment_graph}`) -/

/-- Worked 3-resource (`0 = a`, `1 = b`, `2 = c`), 2-activity (`0 = α`, `1 = β`) DTAP instance:
`b` serves both `α` and `β` with mean `1`, `a` serves `α` with mean `2`, and `c` serves `β`
with mean `2`. -/
def fig4DTAP : DTAPInstance (Fin 3) (Fin 2) where
  startAct := 0
  endAct := 1
  startAct_ne_endAct := by decide
  resourcePairs := { p : Fin 2 × Fin 3 |
    (p.1 = 0 ∧ (p.2 = 0 ∨ p.2 = 1)) ∨ (p.1 = 1 ∧ (p.2 = 1 ∨ p.2 = 2)) }
  fComp := fun g ↦ if g.1.2 = 1 then (1, 1) else (2, 1)
  fComp_mean_pos := fun _ ↦ by split_ifs <;> norm_num
  fComp_std_pos := fun _ ↦ by split_ifs <;> norm_num
  fTrans := fun _ ↦ PMF.pure 1
  exists_end_reachable := ⟨0, by simp⟩
  calendarPeriod := 1
  calendarPeriod_pos := by decide
  calendar := fun _ ↦ 3
  resourceWeight := fun _ ↦ 1
  sum_resourceWeight_pos := by decide
  arrivalRate := 1
  arrivalRate_pos := by norm_num
  horizon := 10
  horizon_pos := by norm_num

/-- Unique active case at activity `β = 1` in the initial worked observation `o_0`. -/
def fig4BetaCase : DTAPCase (Fin 2) :=
  { caseId := 3, arrivalTime := 4, activity := 1 }

/-- Initial state `s_0` of the worked observation example: all three resources `a, b, c` are
active, three active cases have activity `α = 0`, and one active case has activity `β = 1`. -/
def fig4InitialState : DTAPState (Fin 3) (Fin 2) where
  activeResources := Set.univ
  busyResources := ∅
  activeCases :=
    ({ caseId := 0, arrivalTime := 1, activity := 0 } : DTAPCase (Fin 2)) ::ₘ
      ({ caseId := 1, arrivalTime := 2, activity := 0 } : DTAPCase (Fin 2)) ::ₘ
        ({ caseId := 2, arrivalTime := 3, activity := 0 } : DTAPCase (Fin 2)) ::ₘ
          {fig4BetaCase}
  busyCases := 0
  assignments := ∅
  decisionStep := 0

/-- Post-decision state `s_1` obtained by assigning resource `b = 1` to `fig4BetaCase` via
`DTAPState.planActivity`. -/
def fig4PostAssignState : DTAPState (Fin 3) (Fin 2) :=
  fig4InitialState.planActivity 1 fig4BetaCase

/-- Both `fig4InitialState` and `fig4PostAssignState` satisfy `DTAPState.WellFormed`. -/
theorem wellFormed_fig4InitialState_and_postAssignState :
    fig4InitialState.WellFormed ∧ fig4PostAssignState.WellFormed := by
  have hinit : fig4InitialState.WellFormed :=
    { disjoint_resources := Set.disjoint_empty _
      assignment_resource_mem := by simp [fig4InitialState]
      assignment_case_mem := by simp [fig4InitialState] }
  exact ⟨hinit, hinit.planActivity 1 fig4BetaCase⟩

@[simp, grind =] lemma mem_fig4DTAP_resourcePairs_iff (p : Fin 2 × Fin 3) :
    p ∈ fig4DTAP.resourcePairs ↔
      (p.1 = 0 ∧ (p.2 = 0 ∨ p.2 = 1)) ∨ (p.1 = 1 ∧ (p.2 = 1 ∨ p.2 = 2)) := (Iff.rfl)

/-- The `PlanActivity` step from `fig4InitialState` to `fig4PostAssignState` is a valid
`DTAPTransition` of `fig4DTAP`. -/
theorem fig4Transition :
    DTAPTransition fig4DTAP 4 fig4InitialState 4 fig4PostAssignState :=
  DTAPTransition.planActivity 1 fig4BetaCase
    ((fig4InitialState.isFeasibleCaseAssignment_iff fig4DTAP 1 fig4BetaCase).mpr
      ⟨by simp [fig4InitialState], by simp [fig4InitialState], by simp [fig4BetaCase]⟩)

/-- Distinguished assignment node `(β, c) = (1, 2)` of `fig4DTAP`. -/
def fig4AssignBetaC : AssignmentNode fig4DTAP.resourcePairs :=
  ⟨⟨(1, 2), by simp⟩⟩

@[simp, grind =] lemma fig4AssignBetaC_pair_val :
    fig4AssignBetaC.pair.1 = (1, 2) := (rfl)

private lemma fig4PostAssignState_activeCases :
    fig4PostAssignState.activeCases =
      ({ caseId := 0, arrivalTime := 1, activity := 0 } : DTAPCase (Fin 2)) ::ₘ
        ({ caseId := 1, arrivalTime := 2, activity := 0 } : DTAPCase (Fin 2)) ::ₘ
          {({ caseId := 2, arrivalTime := 3, activity := 0 } : DTAPCase (Fin 2))} := by
  rw [fig4PostAssignState, DTAPState.planActivity_activeCases, fig4InitialState]
  have h0 : ({ caseId := 0, arrivalTime := 1, activity := 0 } : DTAPCase (Fin 2)) ≠
      fig4BetaCase := fun h ↦ by injection h with hc _ _; exact absurd hc (by decide)
  have h1 : ({ caseId := 1, arrivalTime := 2, activity := 0 } : DTAPCase (Fin 2)) ≠
      fig4BetaCase := fun h ↦ by injection h with hc _ _; exact absurd hc (by decide)
  have h2 : ({ caseId := 2, arrivalTime := 3, activity := 0 } : DTAPCase (Fin 2)) ≠
      fig4BetaCase := fun h ↦ by injection h with hc _ _; exact absurd hc (by decide)
  rw [Multiset.erase_cons_tail _ h0, Multiset.erase_cons_tail _ h1,
    Multiset.erase_cons_tail _ h2, Multiset.erase_singleton]
  rfl

/-- Verification of the worked observation features, feasibility transitions, and post-assignment
arc isolation before and after assigning resource `b` (`1`) to `fig4BetaCase`
(`\cref{fig:assignment_graph}`). -/
theorem fig4_observation_ratios_and_transitions :
    (fig4DTAP.observation fig4InitialState).actFeat ⟨0⟩ = 3 / 4 ∧
      (fig4DTAP.observation fig4InitialState).actFeat ⟨1⟩ = 1 / 4 ∧
      (∀ m : Fin 3, (fig4DTAP.observation fig4InitialState).resFeat ⟨m⟩ = 0) ∧
      fig4InitialState.IsFeasiblePair fig4DTAP 1 1 ∧
      (fig4DTAP.observation fig4PostAssignState).resFeat ⟨1⟩ = 1 ∧
      (fig4DTAP.observation fig4PostAssignState).actFeat ⟨0⟩ = 1 ∧
      (fig4DTAP.observation fig4PostAssignState).actFeat ⟨1⟩ = 0 ∧
      fig4PostAssignState.IsFeasiblePair fig4DTAP 0 0 ∧
      ¬ fig4PostAssignState.IsFeasiblePair fig4DTAP 1 2 ∧
      ((fig4DTAP.observation fig4PostAssignState).toDigraph).inNeighborSet
        (Sum.inr (Sum.inr fig4AssignBetaC)) = {Sum.inr (Sum.inr fig4AssignBetaC)} := by
  have hc_erase := fig4PostAssignState_activeCases
  have hres_post : fig4PostAssignState.activeResources = Set.univ \ {1} :=
    DTAPState.planActivity_activeResources fig4InitialState 1 fig4BetaCase
  have hunf_βc : ¬ fig4PostAssignState.IsFeasiblePair fig4DTAP 1 2 := by
    rw [DTAPState.isFeasiblePair_iff]
    rintro ⟨_, _, c, hc, hact⟩
    rw [hc_erase] at hc
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> exact absurd hact (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hunf_βc, ?_⟩
  · simp [fig4InitialState, fig4BetaCase, Multiset.filter_singleton]
  · simp [fig4InitialState, fig4BetaCase, Multiset.filter_singleton]
  · intro m; simp [fig4InitialState]
  · rw [DTAPState.isFeasiblePair_iff]
    exact ⟨by simp, by simp [fig4InitialState], fig4BetaCase, by simp [fig4InitialState], rfl⟩
  · simp [hres_post]
  · simp [hc_erase, Multiset.filter_singleton]
  · simp [hc_erase, Multiset.filter_singleton]
  · rw [DTAPState.isFeasiblePair_iff]
    exact ⟨by simp, by simp [hres_post],
      { caseId := 0, arrivalTime := 1, activity := 0 }, by simp [hc_erase], rfl⟩
  · simp only [DTAPInstance.toDigraph_observation]
    exact inNeighborSet_observationDigraph_of_not_isFeasiblePair fig4DTAP fig4PostAssignState
      fig4AssignBetaC hunf_βc

/-- Verification of both panels of `\cref{fig:bipartite_graph}`: initially all four pairs
`(a, α)`, `(b, α)`, `(b, β)`, `(c, β)` are adjacent in `bipartiteObsGraph`; after assigning
`(b, β)`, only `(a, α)` remains adjacent while `(c, β)` is disconnected because no `β`-case
remains. -/
theorem fig4_bipartiteObsGraph_transitions :
    (bipartiteObsGraph fig4DTAP fig4InitialState).Adj (Sum.inl 0) (Sum.inr 0) ∧
      (bipartiteObsGraph fig4DTAP fig4InitialState).Adj (Sum.inl 1) (Sum.inr 0) ∧
      (bipartiteObsGraph fig4DTAP fig4InitialState).Adj (Sum.inl 1) (Sum.inr 1) ∧
      (bipartiteObsGraph fig4DTAP fig4InitialState).Adj (Sum.inl 2) (Sum.inr 1) ∧
      (bipartiteObsGraph fig4DTAP fig4PostAssignState).Adj (Sum.inl 0) (Sum.inr 0) ∧
      ¬ (bipartiteObsGraph fig4DTAP fig4PostAssignState).Adj (Sum.inl 1) (Sum.inr 0) ∧
      ¬ (bipartiteObsGraph fig4DTAP fig4PostAssignState).Adj (Sum.inl 2) (Sum.inr 1) := by
  have hc_erase := fig4PostAssignState_activeCases
  have hres_post : fig4PostAssignState.activeResources = Set.univ \ {1} :=
    DTAPState.planActivity_activeResources fig4InitialState 1 fig4BetaCase
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bipartiteObsGraph_adj_inl_inr, DTAPState.isFeasiblePair_iff]
    exact ⟨by simp, by simp [fig4InitialState],
      { caseId := 0, arrivalTime := 1, activity := 0 }, by simp [fig4InitialState], rfl⟩
  · rw [bipartiteObsGraph_adj_inl_inr, DTAPState.isFeasiblePair_iff]
    exact ⟨by simp, by simp [fig4InitialState],
      { caseId := 0, arrivalTime := 1, activity := 0 }, by simp [fig4InitialState], rfl⟩
  · rw [bipartiteObsGraph_adj_inl_inr, DTAPState.isFeasiblePair_iff]
    exact ⟨by simp, by simp [fig4InitialState], fig4BetaCase, by simp [fig4InitialState], rfl⟩
  · rw [bipartiteObsGraph_adj_inl_inr, DTAPState.isFeasiblePair_iff]
    exact ⟨by simp, by simp [fig4InitialState], fig4BetaCase, by simp [fig4InitialState], rfl⟩
  · rw [bipartiteObsGraph_adj_inl_inr, DTAPState.isFeasiblePair_iff]
    exact ⟨by simp, by simp [hres_post],
      { caseId := 0, arrivalTime := 1, activity := 0 }, by simp [hc_erase], rfl⟩
  · rw [bipartiteObsGraph_adj_inl_inr, DTAPState.isFeasiblePair_iff]
    rintro ⟨_, hm, _⟩; simp [hres_post] at hm
  · rw [bipartiteObsGraph_adj_inl_inr, DTAPState.isFeasiblePair_iff]
    rintro ⟨_, _, c, hc, hact⟩
    rw [hc_erase] at hc
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> exact absurd hact (by decide)

/-- Discrete measurable-space structure on `AssignmentNode G` for MDP trajectory integration. -/
instance instMeasurableSpaceAssignmentNode {L : Type v} {M : Type u} (G : Set (L × M)) :
    MeasurableSpace (AssignmentNode G) := ⊤

/-- Discrete measurable-singleton structure on `AssignmentNode G`. -/
instance instDiscreteMeasurableSpaceAssignmentNode {L : Type v} {M : Type u}
    (G : Set (L × M)) : DiscreteMeasurableSpace (AssignmentNode G) := ⟨fun _ ↦ trivial⟩

/-- Two-state observation indexing (`false` = `fig4InitialState`, `true` = `fig4PostAssignState`)
for the worked 3-resource, 2-activity DTAP example `fig4DTAP`. -/
def fig4StateOfObs : Bool → DTAPState (Fin 3) (Fin 2)
  | false => fig4InitialState
  | true => fig4PostAssignState

/-- Every observation in `fig4StateOfObs` admits a feasible assignment in `fig4DTAP`. -/
theorem fig4StateOfObs_hasFeasibleAssignment (o : Bool) :
    (fig4StateOfObs o).HasFeasibleAssignment fig4DTAP := by
  obtain ⟨_, _, _, h0, _, _, _, h1, _, _⟩ := fig4_observation_ratios_and_transitions
  cases o with
  | false => exact ((fig4StateOfObs false).hasFeasibleAssignment_iff fig4DTAP).mpr ⟨1, 1, h0⟩
  | true => exact ((fig4StateOfObs true).hasFeasibleAssignment_iff fig4DTAP).mpr ⟨0, 0, h1⟩

/-- Concrete non-degenerate `ObservationMDP` over the `fig4DTAP` observation pair `Bool` and
4-element assignment-node action space `AssignmentNode fig4DTAP.resourcePairs`, transitioning
from `o_0 = false` (`fig4InitialState`) to `o_1 = true` (`fig4PostAssignState`) with negative
mean completion-time stage reward and discount factor `γ = 1 / 2`. -/
def fig4ObservationMDP : ObservationMDP Bool (AssignmentNode fig4DTAP.resourcePairs) where
  trans o j :=
    if !o && (j.pair.1 == ((1 : Fin 2), (1 : Fin 3))) then PMF.pure true else PMF.pure o
  reward _ j := - assignmentFeature fig4DTAP j
  discount := 1 / 2
  discount_nonneg := by norm_num
  discount_le_one := by norm_num

/-- Verification of the Bellman state-action identity on `fig4ObservationMDP` under the masked
GNN stationary policy `maskedStationaryPolicy fig4DTAP fig4StateOfObs ... logits`, with unfeasible
post-assignment action `fig4AssignBetaC = (β, c)` receiving zero policy probability at
`o_1 = true`. -/
theorem fig4ObservationMDP_valueFunction_maskedStationaryPolicy
    (logits : Bool → AssignmentNode fig4DTAP.resourcePairs → ℝ) :
    let π := maskedStationaryPolicy fig4DTAP fig4StateOfObs fig4StateOfObs_hasFeasibleAssignment
      logits
    fig4ObservationMDP.valueFunction π false =
      ∑ j : AssignmentNode fig4DTAP.resourcePairs,
        maskedPolicyProb fig4DTAP fig4InitialState (logits false) j *
          fig4ObservationMDP.actionValueFunction π false j ∧
      π true fig4AssignBetaC = 0 := by
  have hγ : fig4ObservationMDP.discount < 1 := by norm_num [fig4ObservationMDP]
  obtain ⟨_, _, _, _, _, _, _, _, hunf, _⟩ := fig4_observation_ratios_and_transitions
  have hjβc : ¬ fig4AssignBetaC.IsFeasible fig4DTAP (fig4StateOfObs true) := by
    rw [AssignmentNode.isFeasible_iff, show fig4StateOfObs true = fig4PostAssignState from rfl,
      fig4AssignBetaC_pair_val]
    exact hunf
  refine ⟨?_, maskedStationaryPolicy_apply_eq_zero_of_not_isFeasible fig4DTAP fig4StateOfObs
    fig4StateOfObs_hasFeasibleAssignment logits true hjβc⟩
  rw [fig4ObservationMDP.valueFunction_eq_sum_actionValueFunction hγ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toReal_maskedStationaryPolicy_apply]
  rfl

end Papers.arxiv_2504_19933

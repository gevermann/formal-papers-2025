module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Mohammad
   Pirani, "On the Design of Resilient Distributed Single Time-Scale Estimators: A
   Graph-Theoretic Approach", arXiv:2505.01757 (v1), https://arxiv.org/abs/2505.01757. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import Papers.arxiv_2505_01757.Connectivity
public import Papers.arxiv_2505_01757.LinObservability
public import Papers.arxiv_2505_01757.StructuralObservability
public import Papers.arxiv_2505_01757.ResilientEstimator

/-!
# Resilient Estimator Complexity Comparisons and Benchmarks (`arXiv:2505.01757v1`)

This module formalizes the complexity comparisons and deterministic simulation benchmarks of
Section 3.3 and Section 4 of `arXiv:2505.01757v1` under standard Lean axioms:

* **Table 1 Complexity Comparison** (`\label{tab_compare}`, `link-rev3.tex:387-413`): per-sample
  consensus steps and communication loads (`singleTimeScaleConsensusSteps`,
  `singleTimeScaleCommLoad`, `localObsSingleTimeScaleCommLoad`, `doubleTimeScaleCommLoad`,
  `table_one_comm_load_comparison`).
* **Figure 4 & Remark 1** (`\label{fig_graph_net}`, `link-rev3.tex:424-454`): the 7-state system
  digraph `fig4SystemDigraph`, 6-sensor measurement family `fig4SensorSets`, concrete `6 × 7`
  output matrix `fig4OutputMatrix`, structural observability (`isStructurallyObservable_fig4`),
  Definition-2 structural observational equivalence of the three pairs
  `areStructurallyObsEquivalent_fig4_pairs`, Assumption 1/2 verification
  `fig4_satisfies_assumptions`, Remark 1 (`remark_one_fig4`), and `q = 2` Assumption 2 sharpness
  (`not_assumptionTwo_two_fig4`).
* **Section 4 Large-Scale Benchmark** (`link-rev3.tex:464-466`): 10-fold replicated 70-state
  system `largeScaleSystemDigraph` with 30 parent SCCs (`largeScaleSystemDigraph_parentSCC_count`),
  60 sensors over `K_{20,20,20}` (`largeScaleSensorNetwork`), concrete `60 × 70` output matrix
  `largeScaleOutputMatrix`, structural observability (`isStructurallyObservable_largeScale`), and
  Assumption 1/2 and `1`-node-failure survival verification (`largeScale_satisfies_assumptions`,
  `largeScale_nodeFailure_structuralObservability`).
-/

public section

namespace Papers.arxiv_2505_01757

open Relation

section TableOneComplexityComparison

/-- Per-sample consensus iteration count of the proposed single time-scale estimator (Table 1,
`link-rev3.tex:387-408`): `1` step. -/
def singleTimeScaleConsensusSteps : ℕ := 1

lemma singleTimeScaleConsensusSteps_def : singleTimeScaleConsensusSteps = 1 := by
  rw [singleTimeScaleConsensusSteps]

/-- Per-sample communication load of the proposed single time-scale estimator on a network of `m`
sensors (Table 1, `link-rev3.tex:395`): `m * 1`. -/
def singleTimeScaleCommLoad (m_sensors : ℕ) : ℕ := m_sensors * 1

lemma singleTimeScaleCommLoad_def (m_sensors : ℕ) :
    singleTimeScaleCommLoad m_sensors = m_sensors * 1 := by
  rw [singleTimeScaleCommLoad]

@[simp]
theorem singleTimeScaleCommLoad_eq (m_sensors : ℕ) :
    singleTimeScaleCommLoad m_sensors = m_sensors := by
  rw [singleTimeScaleCommLoad_def, Nat.mul_one]

/-- Per-sample communication load of single time-scale estimators requiring local neighborhood
observability and measurement sharing (Table 1, row 2, `link-rev3.tex:398`): `3 * m * 1`. -/
def localObsSingleTimeScaleCommLoad (m_sensors : ℕ) : ℕ := 3 * m_sensors * 1

lemma localObsSingleTimeScaleCommLoad_def (m_sensors : ℕ) :
    localObsSingleTimeScaleCommLoad m_sensors = 3 * m_sensors * 1 := by
  rw [localObsSingleTimeScaleCommLoad]

/-- Per-sample communication load of double time-scale estimators with an inner consensus loop of
`L` iterations per system step (Table 1, rows 3–4, `link-rev3.tex:401-405`): `m * L`. -/
def doubleTimeScaleCommLoad (m_sensors L : ℕ) : ℕ := m_sensors * L

lemma doubleTimeScaleCommLoad_def (m_sensors L : ℕ) :
    doubleTimeScaleCommLoad m_sensors L = m_sensors * L := by
  rw [doubleTimeScaleCommLoad]

/-- **Table 1 Communication Load Reduction (`\label{tab_compare}`, `link-rev3.tex:387-413`)**:
For any positive number of sensors `0 < m_sensors` and inner consensus loop length `1 < L`
(e.g., `L` exceeding a positive network diameter), the proposed single time-scale estimator has
strictly smaller communication load than both local-observability single time-scale estimators
(`m < 3m`) and double time-scale estimators (`m < m * L`). -/
theorem table_one_comm_load_comparison {m_sensors L : ℕ} (hm : 0 < m_sensors) (hL : 1 < L) :
    singleTimeScaleCommLoad m_sensors < localObsSingleTimeScaleCommLoad m_sensors ∧
      singleTimeScaleCommLoad m_sensors < doubleTimeScaleCommLoad m_sensors L := by
  rw [singleTimeScaleCommLoad_def, localObsSingleTimeScaleCommLoad_def, doubleTimeScaleCommLoad_def]
  refine ⟨by omega, ?_⟩
  simpa [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hL hm

end TableOneComplexityComparison

section FigureFourAndRemarkOne

/-- The 7-state system digraph `𝒜` from Figure 4-(Left) (`\label{fig_graph_net}`,
`link-rev3.tex:425-433`):
- Every state node `0..6 : Fin 7` (`x₁..x₇`) has a self-loop;
- State node `0` (`x₁`) has outgoing links to `{1, 2}` (`x₂, x₃`), `{3, 4}` (`x₄, x₅`), and
  `{5, 6}` (`x₆, x₇`);
- `{1, 2}`, `{3, 4}`, and `{5, 6}` are three 2-node mutually connected parent SCCs. -/
def fig4SystemDigraph : Digraph (Fin 7) where
  Adj u v :=
    u = v ∨
      (u = 0 ∧ v ≠ 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5)

lemma fig4SystemDigraph_def :
    fig4SystemDigraph =
      ⟨fun u v ↦
        u = v ∨
          (u = 0 ∧ v ≠ 0) ∨
          (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
          (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
          (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5)⟩ := by
  unfold fig4SystemDigraph; rfl

@[simp]
theorem fig4SystemDigraph_adj (u v : Fin 7) :
    fig4SystemDigraph.Adj u v ↔
      u = v ∨
        (u = 0 ∧ v ≠ 0) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
        (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5) := by
  rw [fig4SystemDigraph_def]

theorem fig4SystemDigraph_adj_self (v : Fin 7) : fig4SystemDigraph.Adj v v :=
  (fig4SystemDigraph_adj v v).mpr (Or.inl rfl)

theorem isStructurallyFullRank_fig4SystemDigraph :
    IsStructurallyFullRank fig4SystemDigraph :=
  isStructurallyFullRank_of_isReflexive
    (Digraph.isReflexive_iff.mpr fig4SystemDigraph_adj_self)

/-- The 6 sensor measurement sets in Figure 4-(Left) (`link-rev3.tex:425-433`):
sensors `0, 1` (`y₁, y₂`) measure `{1}, {2}` in parent SCC 1;
sensors `2, 3` (`y₃, y₄`) measure `{3}, {4}` in parent SCC 2;
sensors `4, 5` (`y₅, y₆`) measure `{5}, {6}` in parent SCC 3. -/
def fig4SensorSets : Fin 6 → Set (Fin 7)
  | 0 => {1}
  | 1 => {2}
  | 2 => {3}
  | 3 => {4}
  | 4 => {5}
  | 5 => {6}

lemma fig4SensorSets_def (i : Fin 6) :
    fig4SensorSets i =
      match i with
      | 0 => {1} | 1 => {2} | 2 => {3} | 3 => {4} | 4 => {5} | 5 => {6} := by
  unfold fig4SensorSets; rfl

@[simp] theorem fig4SensorSets_zero : fig4SensorSets 0 = ({1} : Set (Fin 7)) := by
  rw [fig4SensorSets_def]
@[simp] theorem fig4SensorSets_one : fig4SensorSets 1 = ({2} : Set (Fin 7)) := by
  rw [fig4SensorSets_def]
@[simp] theorem fig4SensorSets_two : fig4SensorSets 2 = ({3} : Set (Fin 7)) := by
  rw [fig4SensorSets_def]
@[simp] theorem fig4SensorSets_three : fig4SensorSets 3 = ({4} : Set (Fin 7)) := by
  rw [fig4SensorSets_def]
@[simp] theorem fig4SensorSets_four : fig4SensorSets 4 = ({5} : Set (Fin 7)) := by
  rw [fig4SensorSets_def]
@[simp] theorem fig4SensorSets_five : fig4SensorSets 5 = ({6} : Set (Fin 7)) := by
  rw [fig4SensorSets_def]

/-- Concrete `6 × 7` output matrix `C` for Figure 4-(Left) (`link-rev3.tex:425-433`), where
sensor `i : Fin 6` directly measures state `i.val + 1 : Fin 7`. -/
def fig4OutputMatrix : Matrix (Fin 6) (Fin 7) ℝ :=
  Matrix.of fun i v ↦ if v.val = i.val + 1 then 1 else 0

lemma fig4OutputMatrix_def :
    fig4OutputMatrix = Matrix.of fun i v ↦ if v.val = i.val + 1 then (1 : ℝ) else 0 := by
  rw [fig4OutputMatrix]

@[simp]
theorem fig4OutputMatrix_apply (i : Fin 6) (v : Fin 7) :
    fig4OutputMatrix i v = if v.val = i.val + 1 then 1 else 0 := by
  rw [fig4OutputMatrix_def, Matrix.of_apply]

@[simp]
theorem sensorRowSensed_fig4OutputMatrix (i : Fin 6) :
    sensorRowSensed fig4OutputMatrix i = fig4SensorSets i := by
  ext v
  rw [mem_sensorRowSensed_iff, fig4OutputMatrix_apply]
  fin_cases i <;> fin_cases v <;> simp

@[simp]
theorem sensedVertices_fig4OutputMatrix :
    sensedVertices fig4OutputMatrix = ({0}ᶜ : Set (Fin 7)) := by
  ext v
  rw [mem_sensedVertices_iff, Set.mem_compl_singleton_iff]
  constructor
  · rintro ⟨i, hne⟩ hv0
    rw [hv0, fig4OutputMatrix_apply] at hne
    simp at hne
  · intro hv0
    have hpos : 0 < v.val := Nat.pos_of_ne_zero fun hval ↦ hv0 (Fin.ext hval)
    have hlt : v.val - 1 < 6 := by omega
    refine ⟨⟨v.val - 1, hlt⟩, ?_⟩
    rw [fig4OutputMatrix_apply]
    have hval : v.val = (⟨v.val - 1, hlt⟩ : Fin 6).val + 1 := by dsimp; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hval h]
    exact one_ne_zero

/-- Any path in `fig4SystemDigraph` starting at `1` (`x₂`) remains in `{1, 2}`. -/
theorem fig4_stay_in_first_parentSCC {x : Fin 7}
    (h1x : ReflTransGen fig4SystemDigraph.Adj 1 x) : x = 1 ∨ x = 2 := by
  induction h1x with
  | refl => exact Or.inl rfl
  | @tail a b _ hab ih =>
    rw [fig4SystemDigraph_adj] at hab
    rcases ih with rfl | rfl <;> fin_cases b <;> revert hab <;> decide

/-- Any path in `fig4SystemDigraph` starting at `3` (`x₄`) remains in `{3, 4}`. -/
theorem fig4_stay_in_second_parentSCC {x : Fin 7}
    (h3x : ReflTransGen fig4SystemDigraph.Adj 3 x) : x = 3 ∨ x = 4 := by
  induction h3x with
  | refl => exact Or.inl rfl
  | @tail a b _ hab ih =>
    rw [fig4SystemDigraph_adj] at hab
    rcases ih with rfl | rfl <;> fin_cases b <;> revert hab <;> decide

/-- Any path in `fig4SystemDigraph` starting at `5` (`x₆`) remains in `{5, 6}`. -/
theorem fig4_stay_in_third_parentSCC {x : Fin 7}
    (h5x : ReflTransGen fig4SystemDigraph.Adj 5 x) : x = 5 ∨ x = 6 := by
  induction h5x with
  | refl => exact Or.inl rfl
  | @tail a b _ hab ih =>
    rw [fig4SystemDigraph_adj] at hab
    rcases ih with rfl | rfl <;> fin_cases b <;> revert hab <;> decide

/-- Helper: every parent SCC of `fig4SystemDigraph` contains one of the three 2-element pairs
`{1, 2}`, `{3, 4}`, or `{5, 6}`. -/
theorem fig4_parentSCC_contains_pair {S : fig4SystemDigraph.SCC}
    (hS : IsParentSCC fig4SystemDigraph S) :
    (1 ∈ S.carrier ∧ 2 ∈ S.carrier) ∨
      (3 ∈ S.carrier ∧ 4 ∈ S.carrier) ∨
      (5 ∈ S.carrier ∧ 6 ∈ S.carrier) := by
  obtain ⟨u, hu⟩ := S.carrier_nonempty
  have hclosed : ∀ a ∈ S.carrier, ∀ b : Fin 7, fig4SystemDigraph.Adj a b → b ∈ S.carrier :=
    isParentSCC_iff_forall_adj.mp hS
  have h0_not : (0 : Fin 7) ∉ S.carrier := by
    intro h0
    have h1 : (1 : Fin 7) ∈ S.carrier :=
      hclosed 0 h0 1 ((fig4SystemDigraph_adj 0 1).mpr (by decide))
    have hpath : ReflTransGen fig4SystemDigraph.Adj 1 0 :=
      Digraph.SCC.reflTransGen_of_mem_carrier h1 h0
    rcases fig4_stay_in_first_parentSCC hpath with h | h <;> revert h <;> decide
  fin_cases u
  · exact (h0_not hu).elim
  · exact Or.inl ⟨hu, hclosed 1 hu 2 ((fig4SystemDigraph_adj 1 2).mpr (by decide))⟩
  · exact Or.inl ⟨hclosed 2 hu 1 ((fig4SystemDigraph_adj 2 1).mpr (by decide)), hu⟩
  · exact Or.inr (Or.inl ⟨hu, hclosed 3 hu 4 ((fig4SystemDigraph_adj 3 4).mpr (by decide))⟩)
  · exact Or.inr (Or.inl ⟨hclosed 4 hu 3 ((fig4SystemDigraph_adj 4 3).mpr (by decide)), hu⟩)
  · exact Or.inr (Or.inr ⟨hu, hclosed 5 hu 6 ((fig4SystemDigraph_adj 5 6).mpr (by decide))⟩)
  · exact Or.inr (Or.inr ⟨hclosed 6 hu 5 ((fig4SystemDigraph_adj 6 5).mpr (by decide)), hu⟩)

/-- Every parent SCC of `fig4SystemDigraph` is observed by at least `2` sensors in
`fig4SensorSets` (`q + 1 = 2` for `q = 1`). -/
theorem two_le_card_observingSensors_fig4 {S : fig4SystemDigraph.SCC}
    (hS : IsParentSCC fig4SystemDigraph S) :
    2 ≤ (observingSensors fig4SensorSets S.carrier).card := by
  rcases fig4_parentSCC_contains_pair hS with ⟨h1, h2⟩ | ⟨h3, h4⟩ | ⟨h5, h6⟩
  · have hsub : ({0, 1} : Finset (Fin 6)) ⊆ observingSensors fig4SensorSets S.carrier := by
      intro i hi
      rw [mem_observingSensors_iff]
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact ⟨1, h1, by simp⟩
      · rw [Finset.mem_singleton.mp hi']
        exact ⟨2, h2, by simp⟩
    exact le_trans (by decide) (Finset.card_le_card hsub)
  · have hsub : ({2, 3} : Finset (Fin 6)) ⊆ observingSensors fig4SensorSets S.carrier := by
      intro i hi
      rw [mem_observingSensors_iff]
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact ⟨3, h3, by simp⟩
      · rw [Finset.mem_singleton.mp hi']
        exact ⟨4, h4, by simp⟩
    exact le_trans (by decide) (Finset.card_le_card hsub)
  · have hsub : ({4, 5} : Finset (Fin 6)) ⊆ observingSensors fig4SensorSets S.carrier := by
      intro i hi
      rw [mem_observingSensors_iff]
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact ⟨5, h5, by simp⟩
      · rw [Finset.mem_singleton.mp hi']
        exact ⟨6, h6, by simp⟩
    exact le_trans (by decide) (Finset.card_le_card hsub)

/-- `(fig4SystemDigraph, fig4OutputMatrix)` is genuinely structurally observable. -/
theorem isStructurallyObservable_fig4 :
    IsStructurallyObservable fig4SystemDigraph fig4OutputMatrix := by
  rw [isStructurallyObservable_iff_isOutputConnected isStructurallyFullRank_fig4SystemDigraph,
    sensedVertices_fig4OutputMatrix, isOutputConnected_iff]
  intro v
  by_cases hv : v = 0
  · subst hv
    exact ⟨1, by decide, .single ((fig4SystemDigraph_adj 0 1).mpr (by decide))⟩
  · exact ⟨v, hv, .refl⟩

private lemma fig4_sobs_of_pairs {U : Set (Fin 6)}
    (h01 : (0 : Fin 6) ∈ U ∨ (1 : Fin 6) ∈ U)
    (h23 : (2 : Fin 6) ∈ U ∨ (3 : Fin 6) ∈ U)
    (h45 : (4 : Fin 6) ∈ U ∨ (5 : Fin 6) ∈ U) :
    IsStructurallyObservable fig4SystemDigraph (restrictSensors fig4OutputMatrix U) := by
  rw [← lemma_one_part_i isStructurallyFullRank_fig4SystemDigraph,
    sensedVertices_restrictSensors, funext sensorRowSensed_fig4OutputMatrix]
  intro S hS
  rcases fig4_parentSCC_contains_pair hS with ⟨h1, h2⟩ | ⟨h3, h4⟩ | ⟨h5, h6⟩
  · rcases h01 with h0 | h1'
    · exact ⟨1, h1, (mem_activeMeasuredStates_iff _ _ _).mpr ⟨0, h0, by simp⟩⟩
    · exact ⟨2, h2, (mem_activeMeasuredStates_iff _ _ _).mpr ⟨1, h1', by simp⟩⟩
  · rcases h23 with h2' | h3'
    · exact ⟨3, h3, (mem_activeMeasuredStates_iff _ _ _).mpr ⟨2, h2', by simp⟩⟩
    · exact ⟨4, h4, (mem_activeMeasuredStates_iff _ _ _).mpr ⟨3, h3', by simp⟩⟩
  · rcases h45 with h4' | h5'
    · exact ⟨5, h5, (mem_activeMeasuredStates_iff _ _ _).mpr ⟨4, h4', by simp⟩⟩
    · exact ⟨6, h6, (mem_activeMeasuredStates_iff _ _ _).mpr ⟨5, h5', by simp⟩⟩

private lemma fig4_not_sobs_of_pair_compl {v₀ : Fin 7} {i j : Fin 6}
    (hstay : ∀ w : Fin 7, ReflTransGen fig4SystemDigraph.Adj v₀ w →
      ∀ k : Fin 6, w ∈ fig4SensorSets k → k = i ∨ k = j) :
    ¬ IsStructurallyObservable fig4SystemDigraph
      (restrictSensors fig4OutputMatrix ({i, j}ᶜ : Set (Fin 6))) := by
  rw [isStructurallyObservable_iff_isOutputConnected isStructurallyFullRank_fig4SystemDigraph,
    sensedVertices_restrictSensors, isOutputConnected_iff]
  intro hconn
  obtain ⟨w, hw, hpath⟩ := hconn v₀
  rw [mem_activeMeasuredStates_iff] at hw
  rcases hw with ⟨k, hk, hkw⟩
  rw [sensorRowSensed_fig4OutputMatrix] at hkw
  rcases hstay w hpath k hkw with rfl | rfl <;> exact hk (by simp)

/-- The three sensor pairs `(0, 1)`, `(2, 3)`, and `(4, 5)` in Figure 4-(Left) are structurally
observationally equivalent (`AreStructurallyObsEquivalent`). -/
theorem areStructurallyObsEquivalent_fig4_pairs :
    AreStructurallyObsEquivalent fig4SystemDigraph fig4OutputMatrix 0 1 ∧
      AreStructurallyObsEquivalent fig4SystemDigraph fig4OutputMatrix 2 3 ∧
      AreStructurallyObsEquivalent fig4SystemDigraph fig4OutputMatrix 4 5 := by
  simp only [areStructurallyObsEquivalent_iff]
  refine ⟨⟨fig4_sobs_of_pairs (Or.inr (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      fig4_sobs_of_pairs (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      fig4_not_sobs_of_pair_compl (v₀ := 1) fun w hw k hwk ↦ ?_⟩,
    ⟨fig4_sobs_of_pairs (Or.inl (by decide)) (Or.inr (by decide)) (Or.inl (by decide)),
      fig4_sobs_of_pairs (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      fig4_not_sobs_of_pair_compl (v₀ := 3) fun w hw k hwk ↦ ?_⟩,
    ⟨fig4_sobs_of_pairs (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide)),
      fig4_sobs_of_pairs (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide)),
      fig4_not_sobs_of_pair_compl (v₀ := 5) fun w hw k hwk ↦ ?_⟩⟩
  · rcases fig4_stay_in_first_parentSCC hw with rfl | rfl <;> fin_cases k <;> simp at hwk ⊢
  · rcases fig4_stay_in_second_parentSCC hw with rfl | rfl <;> fin_cases k <;> simp at hwk ⊢
  · rcases fig4_stay_in_third_parentSCC hw with rfl | rfl <;> fin_cases k <;> simp at hwk ⊢

/-- The Figure 4 benchmark satisfies **Assumption 1** for `q = 3` link failures and **Assumption 2**
for `q = 1` sensor node failure (`link-rev3.tex:428, 451-455`). -/
theorem fig4_satisfies_assumptions :
    AssumptionOne sensorNetworkFinSix 3 ∧
      AssumptionTwo sensorNetworkFinSix fig4SystemDigraph fig4SensorSets 1 := by
  rw [assumptionOne_iff, assumptionTwo_iff]
  exact ⟨isQLinkConnected_three_sensorNetworkFinSix,
    ⟨fun _ hS ↦ two_le_card_observingSensors_fig4 hS,
      isQNodeConnected_three_sensorNetworkFinSix.anti_q (by decide)⟩⟩

/-- **Remark 1 (`link-rev3.tex:452-454`)**: Although `sensorNetworkFinSix` is `3`-node-connected
(and resilient to the removal of any `1` sensor node or any `3` communication links), removing the
`2` observationally equivalent sensors `{0, 1}` (`y₁` and `y₂`) from the first parent SCC `{1, 2}`
leaves the remaining 4-sensor network strongly connected yet destroys centralized `(A, C)`
structural observability and output connectivity. -/
theorem remark_one_fig4 :
    IsQNodeConnected sensorNetworkFinSix 3 ∧
      AssumptionTwo sensorNetworkFinSix fig4SystemDigraph fig4SensorSets 1 ∧
      (sensorNetworkFinSix.induce (({0, 1} : Finset (Fin 6)) : Set (Fin 6))ᶜ).IsStronglyConnected ∧
      ¬ IsStructurallyObservable fig4SystemDigraph
          (restrictSensors fig4OutputMatrix (({0, 1} : Finset (Fin 6)) : Set (Fin 6))ᶜ) ∧
      ¬ IsOutputConnected fig4SystemDigraph
          (activeMeasuredStates fig4SensorSets (({0, 1} : Finset (Fin 6)) : Set (Fin 6))ᶜ) := by
  have hnot_out : ¬ IsOutputConnected fig4SystemDigraph
      (activeMeasuredStates fig4SensorSets (({0, 1} : Finset (Fin 6)) : Set (Fin 6))ᶜ) := by
    intro hconn
    obtain ⟨w, hw_mem, h1w⟩ := (isOutputConnected_iff.mp hconn) 1
    have hw12 : w = 1 ∨ w = 2 := fig4_stay_in_first_parentSCC h1w
    rw [mem_activeMeasuredStates_iff] at hw_mem
    rcases hw_mem with ⟨i, hi_not, hwi⟩
    rcases hw12 with rfl | rfl <;> fin_cases i <;> simp at hi_not hwi
  have hnot_sobs : ¬ IsStructurallyObservable fig4SystemDigraph
      (restrictSensors fig4OutputMatrix (({0, 1} : Finset (Fin 6)) : Set (Fin 6))ᶜ) := by
    rw [isStructurallyObservable_iff_isOutputConnected isStructurallyFullRank_fig4SystemDigraph,
      sensedVertices_restrictSensors, funext sensorRowSensed_fig4OutputMatrix]
    exact hnot_out
  exact ⟨isQNodeConnected_three_sensorNetworkFinSix, fig4_satisfies_assumptions.2,
    isQNodeConnected_three_sensorNetworkFinSix.isStronglyConnected_induce (by decide),
    hnot_sobs, hnot_out⟩

/-- Sharpness of Remark 1 (`link-rev3.tex:452-454`): despite `sensorNetworkFinSix` being
`3`-node-connected, the Figure 4 sensor assignment fails `AssumptionTwo` for `q = 2` because the
parent SCC `{1, 2}` is observed by only `2 < 3` sensors. -/
theorem not_assumptionTwo_two_fig4 :
    ¬ AssumptionTwo sensorNetworkFinSix fig4SystemDigraph fig4SensorSets 2 := by
  intro h
  rw [assumptionTwo_iff] at h
  have hS : IsParentSCC fig4SystemDigraph (fig4SystemDigraph.toSCC 1) := by
    rw [isParentSCC_iff_forall_reflTransGen]
    intro u hu v huv
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff] at hu ⊢
    have h1v : ReflTransGen fig4SystemDigraph.Adj 1 v := hu.2.trans huv
    refine ⟨?_, h1v⟩
    rcases fig4_stay_in_first_parentSCC h1v with rfl | rfl
    · exact .refl
    · exact .single ((fig4SystemDigraph_adj 2 1).mpr (by decide))
  have hcard := h.1 (fig4SystemDigraph.toSCC 1) hS
  have hsub : observingSensors fig4SensorSets (fig4SystemDigraph.toSCC 1).carrier ⊆
      ({0, 1} : Finset (Fin 6)) := by
    intro i hi
    obtain ⟨x, hx_mem, hxi⟩ := (mem_observingSensors_iff _ _ _).mp hi
    rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff] at hx_mem
    rcases fig4_stay_in_first_parentSCC hx_mem.2 with rfl | rfl <;>
      fin_cases i <;> simp at hxi ⊢
  have hle := Finset.card_le_card hsub
  have hcard2 : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
  omega

end FigureFourAndRemarkOne

section LargeScaleExample

/-- **Section 4 Large-Scale 10-Fold System Digraph (`link-rev3.tex:464-466`)**:
`10` disjoint replications of `fig4SystemDigraph`, on `10 * 7 = 70` state nodes (`Fin 10 × Fin 7`)
with `30` parent SCCs. -/
def largeScaleSystemDigraph : Digraph (Fin 10 × Fin 7) where
  Adj u v := u.1 = v.1 ∧ fig4SystemDigraph.Adj u.2 v.2

lemma largeScaleSystemDigraph_def :
    largeScaleSystemDigraph = ⟨fun u v ↦ u.1 = v.1 ∧ fig4SystemDigraph.Adj u.2 v.2⟩ := by
  unfold largeScaleSystemDigraph; rfl

@[simp]
theorem largeScaleSystemDigraph_adj (u v : Fin 10 × Fin 7) :
    largeScaleSystemDigraph.Adj u v ↔ u.1 = v.1 ∧ fig4SystemDigraph.Adj u.2 v.2 := by
  rw [largeScaleSystemDigraph_def]

theorem largeScaleSystemDigraph_adj_self (v : Fin 10 × Fin 7) :
    largeScaleSystemDigraph.Adj v v :=
  (largeScaleSystemDigraph_adj v v).mpr ⟨rfl, fig4SystemDigraph_adj_self v.2⟩

theorem isStructurallyFullRank_largeScaleSystemDigraph :
    IsStructurallyFullRank largeScaleSystemDigraph :=
  isStructurallyFullRank_of_isReflexive
    (Digraph.isReflexive_iff.mpr largeScaleSystemDigraph_adj_self)

/-- State dimension of the Section 4 large-scale system (`n = 70`, `link-rev3.tex:466`). -/
private lemma largeScaleSystemDigraph_state_count : Fintype.card (Fin 10 × Fin 7) = 70 := by
  decide

private lemma reflTransGen_largeScaleSystemDigraph_of_eq (r : Fin 10) {a b : Fin 7}
    (h : ReflTransGen fig4SystemDigraph.Adj a b) :
    ReflTransGen largeScaleSystemDigraph.Adj (r, a) (r, b) := by
  induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact ih.tail ((largeScaleSystemDigraph_adj _ _).mpr ⟨rfl, hxy⟩)

private lemma reflTransGen_largeScaleSystemDigraph_iff {u v : Fin 10 × Fin 7} :
    ReflTransGen largeScaleSystemDigraph.Adj u v ↔
      u.1 = v.1 ∧ ReflTransGen fig4SystemDigraph.Adj u.2 v.2 := by
  refine ⟨fun h ↦ ?_, fun ⟨hr, hpath⟩ ↦ ?_⟩
  · induction h with
    | refl => exact ⟨rfl, .refl⟩
    | tail _ hxy ih =>
      rw [largeScaleSystemDigraph_adj] at hxy
      exact ⟨ih.1.trans hxy.1, ih.2.tail hxy.2⟩
  · rcases u with ⟨r₁, u₂⟩
    rcases v with ⟨r₂, v₂⟩
    dsimp only at hr hpath
    subst hr
    exact reflTransGen_largeScaleSystemDigraph_of_eq r₁ hpath

/-- Representative state node `(r, rep k)` for each of the `10 × 3 = 30` parent SCCs of
`largeScaleSystemDigraph`. -/
def largeScaleParentSCCRep : Fin 10 × Fin 3 → Fin 10 × Fin 7
  | (r, 0) => (r, 1)
  | (r, 1) => (r, 3)
  | (r, 2) => (r, 5)

lemma largeScaleParentSCCRep_def (x : Fin 10 × Fin 3) :
    largeScaleParentSCCRep x =
      match x with
      | (r, 0) => (r, 1) | (r, 1) => (r, 3) | (r, 2) => (r, 5) := by
  unfold largeScaleParentSCCRep; rfl

@[simp]
theorem largeScaleParentSCCRep_zero (r : Fin 10) : largeScaleParentSCCRep (r, 0) = (r, 1) := by
  rw [largeScaleParentSCCRep_def]
@[simp]
theorem largeScaleParentSCCRep_one (r : Fin 10) : largeScaleParentSCCRep (r, 1) = (r, 3) := by
  rw [largeScaleParentSCCRep_def]
@[simp]
theorem largeScaleParentSCCRep_two (r : Fin 10) : largeScaleParentSCCRep (r, 2) = (r, 5) := by
  rw [largeScaleParentSCCRep_def]

@[simp]
theorem largeScaleParentSCCRep_fst (r : Fin 10) (k : Fin 3) :
    (largeScaleParentSCCRep (r, k)).1 = r := by
  fin_cases k <;> simp

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> decide

private lemma fin7_cases (u : Fin 7) :
    u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by
  fin_cases u <;> decide

private theorem isParentSCC_largeScaleParentSCCRep (x : Fin 10 × Fin 3) :
    IsParentSCC largeScaleSystemDigraph
      (largeScaleSystemDigraph.toSCC (largeScaleParentSCCRep x)) := by
  rw [isParentSCC_iff_forall_reflTransGen]
  rcases x with ⟨r, k⟩
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ haa'
  rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff,
    reflTransGen_largeScaleSystemDigraph_iff, reflTransGen_largeScaleSystemDigraph_iff] at hab ⊢
  rw [reflTransGen_largeScaleSystemDigraph_iff] at haa'
  dsimp only at hab haa' ⊢
  simp only [largeScaleParentSCCRep_fst] at hab ⊢
  have hr : a = r := hab.1.1
  have hr' : a' = r := haa'.1.symm.trans hr
  have hreach : ReflTransGen fig4SystemDigraph.Adj (largeScaleParentSCCRep (r, k)).2 b' :=
    hab.2.2.trans haa'.2
  have hpair : ∀ u v : Fin 7, fig4SystemDigraph.Adj v u →
      (largeScaleParentSCCRep (r, k)).2 = u → (b' = u ∨ b' = v) →
      ReflTransGen fig4SystemDigraph.Adj b' (largeScaleParentSCCRep (r, k)).2 := by
    intro u v hvu hu hbv
    rw [hu]
    rcases hbv with rfl | rfl
    · exact .refl
    · exact .single hvu
  rcases fin3_cases k with rfl | rfl | rfl
  · refine ⟨⟨hr', hpair 1 2 ((fig4SystemDigraph_adj 2 1).mpr (by decide))
      (congrArg Prod.snd (largeScaleParentSCCRep_zero r))
      (fig4_stay_in_first_parentSCC hreach)⟩, ⟨hr'.symm, hreach⟩⟩
  · refine ⟨⟨hr', hpair 3 4 ((fig4SystemDigraph_adj 4 3).mpr (by decide))
      (congrArg Prod.snd (largeScaleParentSCCRep_one r))
      (fig4_stay_in_second_parentSCC hreach)⟩, ⟨hr'.symm, hreach⟩⟩
  · refine ⟨⟨hr', hpair 5 6 ((fig4SystemDigraph_adj 6 5).mpr (by decide))
      (congrArg Prod.snd (largeScaleParentSCCRep_two r))
      (fig4_stay_in_third_parentSCC hreach)⟩, ⟨hr'.symm, hreach⟩⟩

/-- Explicit bijection between `Fin 10 × Fin 3` and the `30` parent SCCs of
`largeScaleSystemDigraph` (`link-rev3.tex:465`). -/
noncomputable def largeScaleParentSCCEquiv :
    Fin 10 × Fin 3 ≃
      { S : largeScaleSystemDigraph.SCC // IsParentSCC largeScaleSystemDigraph S } :=
  Equiv.ofBijective
    (fun x ↦ ⟨largeScaleSystemDigraph.toSCC (largeScaleParentSCCRep x),
      isParentSCC_largeScaleParentSCCRep x⟩)
    (by
      refine ⟨fun ⟨r₁, k₁⟩ ⟨r₂, k₂⟩ heq ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
      · have hscc := congrArg Subtype.val heq
        dsimp only at hscc
        rw [Digraph.toSCC_eq_iff, reflTransGen_largeScaleSystemDigraph_iff] at hscc
        simp only [largeScaleParentSCCRep_fst] at hscc
        have hr : r₁ = r₂ := hscc.1.1
        subst hr
        congr 1
        have hreach := hscc.1.2
        rcases fin3_cases k₁ with rfl | rfl | rfl <;>
          rcases fin3_cases k₂ with rfl | rfl | rfl
        · rfl
        · rw [largeScaleParentSCCRep_zero, largeScaleParentSCCRep_one] at hreach
          dsimp only at hreach
          rcases fig4_stay_in_first_parentSCC hreach with h | h <;> revert h <;> decide
        · rw [largeScaleParentSCCRep_zero, largeScaleParentSCCRep_two] at hreach
          dsimp only at hreach
          rcases fig4_stay_in_first_parentSCC hreach with h | h <;> revert h <;> decide
        · rw [largeScaleParentSCCRep_one, largeScaleParentSCCRep_zero] at hreach
          dsimp only at hreach
          rcases fig4_stay_in_second_parentSCC hreach with h | h <;> revert h <;> decide
        · rfl
        · rw [largeScaleParentSCCRep_one, largeScaleParentSCCRep_two] at hreach
          dsimp only at hreach
          rcases fig4_stay_in_second_parentSCC hreach with h | h <;> revert h <;> decide
        · rw [largeScaleParentSCCRep_two, largeScaleParentSCCRep_zero] at hreach
          dsimp only at hreach
          rcases fig4_stay_in_third_parentSCC hreach with h | h <;> revert h <;> decide
        · rw [largeScaleParentSCCRep_two, largeScaleParentSCCRep_one] at hreach
          dsimp only at hreach
          rcases fig4_stay_in_third_parentSCC hreach with h | h <;> revert h <;> decide
        · rfl
      · obtain ⟨⟨r, u⟩, hu⟩ := S.carrier_nonempty
        have hclosed : ∀ a ∈ S.carrier, ∀ b : Fin 10 × Fin 7,
            largeScaleSystemDigraph.Adj a b → b ∈ S.carrier :=
          isParentSCC_iff_forall_adj.mp hS
        have hadj_r : ∀ a b : Fin 7, fig4SystemDigraph.Adj a b →
            largeScaleSystemDigraph.Adj (r, a) (r, b) :=
          fun a b hab ↦ (largeScaleSystemDigraph_adj (r, a) (r, b)).mpr ⟨rfl, hab⟩
        have h0_not : (r, (0 : Fin 7)) ∉ S.carrier := by
          intro h0
          have h1 : (r, (1 : Fin 7)) ∈ S.carrier :=
            hclosed (r, 0) h0 (r, 1) (hadj_r 0 1 ((fig4SystemDigraph_adj 0 1).mpr (by decide)))
          have hpath := Digraph.SCC.reflTransGen_of_mem_carrier h1 h0
          rw [reflTransGen_largeScaleSystemDigraph_iff] at hpath
          dsimp only at hpath
          rcases fig4_stay_in_first_parentSCC hpath.2 with h | h <;> revert h <;> decide
        rcases fin7_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (h0_not hu).elim
        · exact ⟨(r, 0), Subtype.ext (by dsimp only; rw [largeScaleParentSCCRep_zero]; exact hu)⟩
        · have h1 : (r, (1 : Fin 7)) ∈ S.carrier :=
            hclosed (r, 2) hu (r, 1) (hadj_r 2 1 ((fig4SystemDigraph_adj 2 1).mpr (by decide)))
          exact ⟨(r, 0), Subtype.ext (by dsimp only; rw [largeScaleParentSCCRep_zero]; exact h1)⟩
        · exact ⟨(r, 1), Subtype.ext (by dsimp only; rw [largeScaleParentSCCRep_one]; exact hu)⟩
        · have h3 : (r, (3 : Fin 7)) ∈ S.carrier :=
            hclosed (r, 4) hu (r, 3) (hadj_r 4 3 ((fig4SystemDigraph_adj 4 3).mpr (by decide)))
          exact ⟨(r, 1), Subtype.ext (by dsimp only; rw [largeScaleParentSCCRep_one]; exact h3)⟩
        · exact ⟨(r, 2), Subtype.ext (by dsimp only; rw [largeScaleParentSCCRep_two]; exact hu)⟩
        · have h5 : (r, (5 : Fin 7)) ∈ S.carrier :=
            hclosed (r, 6) hu (r, 5) (hadj_r 6 5 ((fig4SystemDigraph_adj 6 5).mpr (by decide)))
          exact ⟨(r, 2), Subtype.ext (by dsimp only; rw [largeScaleParentSCCRep_two]; exact h5)⟩)

/-- **Section 4 Parent SCC Count (`link-rev3.tex:465`)**: `largeScaleSystemDigraph` has exact parent
SCC count `30`. -/
theorem largeScaleSystemDigraph_parentSCC_count :
    Nat.card { S : largeScaleSystemDigraph.SCC // IsParentSCC largeScaleSystemDigraph S } = 30 := by
  rw [← Nat.card_congr largeScaleParentSCCEquiv, Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- Complete tripartite `3`-node- and `3`-link-connected sensor network `K_{20, 20, 20}` on `m = 60`
sensors (`Fin 3 × Fin 20`) for the Section 4 large-scale benchmark (`link-rev3.tex:465`). -/
def largeScaleSensorNetwork : Digraph (Fin 3 × Fin 20) where
  Adj u v := u.1 ≠ v.1

lemma largeScaleSensorNetwork_def :
    largeScaleSensorNetwork = ⟨fun u v ↦ u.1 ≠ v.1⟩ := by
  unfold largeScaleSensorNetwork; rfl

@[simp]
theorem largeScaleSensorNetwork_adj (u v : Fin 3 × Fin 20) :
    largeScaleSensorNetwork.Adj u v ↔ u.1 ≠ v.1 := by
  rw [largeScaleSensorNetwork_def]

/-- Sensor count of the Section 4 large-scale network (`m = 60`, `link-rev3.tex:465`). -/
private lemma largeScaleSensorNetwork_sensor_count : Fintype.card (Fin 3 × Fin 20) = 60 := by
  decide

private lemma exists_third_color (c₁ c₂ : Fin 3) : ∃ c₃ : Fin 3, c₃ ≠ c₁ ∧ c₃ ≠ c₂ := by
  fin_cases c₁ <;> fin_cases c₂
  all_goals
    first
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

/-- `largeScaleSensorNetwork` (`K_{20,20,20}`) is `3`-node-connected (`link-rev3.tex:465`). -/
theorem isQNodeConnected_largeScaleSensorNetwork :
    IsQNodeConnected largeScaleSensorNetwork 3 := by
  rw [isQNodeConnected_iff]
  refine ⟨by decide, fun R hR ↦ ?_⟩
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨c₃, hc₃u, hc₃v⟩ := exists_third_color u.1 v.1
  let fiber : Finset (Fin 3 × Fin 20) := Finset.univ.image fun k : Fin 20 ↦ (c₃, k)
  have hfiber_card : fiber.card = 20 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2), Finset.card_univ,
      Fintype.card_fin]
  have hdiff : (fiber \ R).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.le_card_sdiff R fiber
    omega
  obtain ⟨w, hw⟩ := hdiff
  rw [Finset.mem_sdiff, Finset.mem_image] at hw
  obtain ⟨⟨k, -, rfl⟩, hwR⟩ := hw
  have h1 : (largeScaleSensorNetwork.induce (R : Set (Fin 3 × Fin 20))ᶜ).Adj
      ⟨u, hu⟩ ⟨(c₃, k), hwR⟩ :=
    Digraph.induce_adj.mpr ((largeScaleSensorNetwork_adj _ _).mpr hc₃u.symm)
  have h2 : (largeScaleSensorNetwork.induce (R : Set (Fin 3 × Fin 20))ᶜ).Adj
      ⟨(c₃, k), hwR⟩ ⟨v, hv⟩ :=
    Digraph.induce_adj.mpr ((largeScaleSensorNetwork_adj _ _).mpr hc₃v)
  exact (ReflTransGen.single h1).tail h2

/-- `largeScaleSensorNetwork` (`K_{20,20,20}`) is `3`-link-connected (`AssumptionOne ... 3`,
`link-rev3.tex:465`). -/
theorem isQLinkConnected_largeScaleSensorNetwork :
    AssumptionOne largeScaleSensorNetwork 3 := by
  rw [assumptionOne_iff, isQLinkConnected_iff]
  intro F hF
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  intro u v
  obtain ⟨c₃, hc₃u, hc₃v⟩ := exists_third_color u.1 v.1
  let bad : Finset (Fin 20) :=
    (F.image fun e ↦ e.2.2) ∪ (F.image fun e ↦ e.1.2)
  have hbad_card : bad.card ≤ 6 := by
    calc bad.card
      _ ≤ (F.image fun e ↦ e.2.2).card + (F.image fun e ↦ e.1.2).card :=
          Finset.card_union_le _ _
      _ ≤ F.card + F.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 6 := by omega
  have hgood : (Finset.univ \ bad).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.le_card_sdiff bad Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨k, hk⟩ := hgood
  rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hk
  have hk_not : ∀ e ∈ F, e.2.2 ≠ k ∧ e.1.2 ≠ k := by
    intro e he
    refine ⟨fun h ↦ hk.2 (Or.inl ⟨e, he, h⟩), fun h ↦ hk.2 (Or.inr ⟨e, he, h⟩)⟩
  have he1 : (u, (c₃, k)) ∉ F := fun h ↦ (hk_not _ h).1 rfl
  have he2 : ((c₃, k), v) ∉ F := fun h ↦ (hk_not _ h).2 rfl
  have h1 : (deleteArcs largeScaleSensorNetwork F).Adj u (c₃, k) :=
    (deleteArcs_adj largeScaleSensorNetwork F u (c₃, k)).mpr
      ⟨(largeScaleSensorNetwork_adj _ _).mpr hc₃u.symm, he1⟩
  have h2 : (deleteArcs largeScaleSensorNetwork F).Adj (c₃, k) v :=
    (deleteArcs_adj largeScaleSensorNetwork F (c₃, k) v).mpr
      ⟨(largeScaleSensorNetwork_adj _ _).mpr hc₃v, he2⟩
  exact (ReflTransGen.single h1).tail h2

/-- Equivalence between the `60` sensors `Fin 3 × Fin 20` and the `10` replications × `6` Figure 4
sensor indices `Fin 10 × Fin 6`. -/
def largeScaleSensorEquiv : Fin 3 × Fin 20 ≃ Fin 10 × Fin 6 :=
  (finProdFinEquiv : Fin 3 × Fin 20 ≃ Fin 60).trans
    (finProdFinEquiv : Fin 10 × Fin 6 ≃ Fin 60).symm

lemma largeScaleSensorEquiv_def :
    largeScaleSensorEquiv =
      (finProdFinEquiv : Fin 3 × Fin 20 ≃ Fin 60).trans
        (finProdFinEquiv : Fin 10 × Fin 6 ≃ Fin 60).symm := by
  unfold largeScaleSensorEquiv; rfl

/-- Local measurement sets of the `60` sensors in the Section 4 large-scale benchmark, assigning one
pair of Figure 4 sensor measurements to each of the `10` replicated `7`-state blocks. -/
def largeScaleSensorSets (idx : Fin 3 × Fin 20) : Set (Fin 10 × Fin 7) :=
  let p := largeScaleSensorEquiv idx
  Prod.mk p.1 '' fig4SensorSets p.2

lemma largeScaleSensorSets_def (idx : Fin 3 × Fin 20) :
    largeScaleSensorSets idx =
      Prod.mk (largeScaleSensorEquiv idx).1 '' fig4SensorSets (largeScaleSensorEquiv idx).2 := by
  unfold largeScaleSensorSets; rfl

/-- Concrete `60 × 70` output matrix `C` for the Section 4 large-scale benchmark
(`link-rev3.tex:464-466`), pairing each sensor `idx : Fin 3 × Fin 20` via `largeScaleSensorEquiv`
with its replicated Figure 4 sensor `(p.1, p.2)` measuring state `(p.1, p.2.val + 1)`. -/
def largeScaleOutputMatrix : Matrix (Fin 3 × Fin 20) (Fin 10 × Fin 7) ℝ :=
  Matrix.of fun idx v ↦
    let p := largeScaleSensorEquiv idx
    if p.1 = v.1 ∧ v.2.val = p.2.val + 1 then 1 else 0

lemma largeScaleOutputMatrix_def :
    largeScaleOutputMatrix =
      Matrix.of fun idx v ↦
        let p := largeScaleSensorEquiv idx
        if p.1 = v.1 ∧ v.2.val = p.2.val + 1 then (1 : ℝ) else 0 := by
  rw [largeScaleOutputMatrix]

@[simp]
theorem largeScaleOutputMatrix_apply (idx : Fin 3 × Fin 20) (v : Fin 10 × Fin 7) :
    largeScaleOutputMatrix idx v =
      if (largeScaleSensorEquiv idx).1 = v.1 ∧ v.2.val = (largeScaleSensorEquiv idx).2.val + 1
      then 1 else 0 := by
  rw [largeScaleOutputMatrix_def, Matrix.of_apply]

@[simp]
theorem sensorRowSensed_largeScaleOutputMatrix (idx : Fin 3 × Fin 20) :
    sensorRowSensed largeScaleOutputMatrix idx = largeScaleSensorSets idx := by
  ext ⟨r, u⟩
  rw [mem_sensorRowSensed_iff, largeScaleOutputMatrix_apply, largeScaleSensorSets_def]
  have hmem : ∀ (q : Fin 6) (w : Fin 7), w ∈ fig4SensorSets q ↔ w.val = q.val + 1 := by
    intro q w
    fin_cases q <;> fin_cases w <;> simp
  constructor
  · intro hne
    split_ifs at hne with h
    · exact ⟨u, (hmem _ u).mpr h.2, Prod.ext h.1 rfl⟩
    · exact absurd rfl hne
  · rintro ⟨w, hw, hpair⟩
    have hr : (largeScaleSensorEquiv idx).1 = r := (Prod.ext_iff.mp hpair).1
    have hwu : w = u := (Prod.ext_iff.mp hpair).2
    rw [hwu] at hw
    simp [hr, (hmem _ u).mp hw]

@[simp]
theorem sensedVertices_largeScaleOutputMatrix :
    sensedVertices largeScaleOutputMatrix = {v : Fin 10 × Fin 7 | v.2 ≠ 0} := by
  ext ⟨r, u⟩
  rw [mem_sensedVertices_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨idx, hne⟩
    rw [largeScaleOutputMatrix_apply] at hne
    split_ifs at hne with h
    · intro hu0
      rw [hu0] at h
      omega
    · exact absurd rfl hne
  · intro hu0
    have hpos : 0 < u.val := Nat.pos_of_ne_zero fun hval ↦ hu0 (Fin.ext hval)
    have hlt : u.val - 1 < 6 := by omega
    let q : Fin 6 := ⟨u.val - 1, hlt⟩
    refine ⟨largeScaleSensorEquiv.symm (r, q), ?_⟩
    rw [largeScaleOutputMatrix_apply, Equiv.apply_symm_apply]
    have hval : u.val = q.val + 1 := by dsimp [q]; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hval⟩ h]
    exact one_ne_zero

private def largeScalePairSensors : Fin 3 → Fin 6 × Fin 6
  | 0 => (0, 1)
  | 1 => (2, 3)
  | 2 => (4, 5)

/-- Every parent SCC of `largeScaleSystemDigraph` is observed by at least `2` distinct sensors in
`largeScaleSensorSets`. -/
theorem two_le_card_observingSensors_largeScale {S : largeScaleSystemDigraph.SCC}
    (hS : IsParentSCC largeScaleSystemDigraph S) :
    2 ≤ (observingSensors largeScaleSensorSets S.carrier).card := by
  obtain ⟨⟨r, k⟩, hrk⟩ := largeScaleParentSCCEquiv.surjective ⟨S, hS⟩
  have hSeq : S = largeScaleSystemDigraph.toSCC (largeScaleParentSCCRep (r, k)) :=
    (congrArg Subtype.val hrk).symm
  subst hSeq
  let p := largeScalePairSensors k
  let i₁ : Fin 3 × Fin 20 := largeScaleSensorEquiv.symm (r, p.1)
  let i₂ : Fin 3 × Fin 20 := largeScaleSensorEquiv.symm (r, p.2)
  have hp_ne : p.1 ≠ p.2 := by fin_cases k <;> decide
  have hi_ne : i₁ ≠ i₂ := fun h ↦
    hp_ne (Prod.ext_iff.mp (largeScaleSensorEquiv.symm.injective h)).2
  have hmem_of : ∀ (q : Fin 6) (v : Fin 7),
      ReflTransGen fig4SystemDigraph.Adj v (largeScaleParentSCCRep (r, k)).2 →
      ReflTransGen fig4SystemDigraph.Adj (largeScaleParentSCCRep (r, k)).2 v →
      v ∈ fig4SensorSets q →
      largeScaleSensorEquiv.symm (r, q) ∈ observingSensors largeScaleSensorSets
        (largeScaleSystemDigraph.toSCC (largeScaleParentSCCRep (r, k))).carrier := by
    intro q v h21 h12 hv
    refine (mem_observingSensors_iff _ _ _).mpr ⟨(r, v), ?_, ?_⟩
    · rw [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff,
        reflTransGen_largeScaleSystemDigraph_iff, reflTransGen_largeScaleSystemDigraph_iff]
      exact ⟨⟨(largeScaleParentSCCRep_fst r k).symm, h21⟩, ⟨largeScaleParentSCCRep_fst r k, h12⟩⟩
    · rw [largeScaleSensorSets_def, Equiv.apply_symm_apply]
      exact ⟨v, hv, rfl⟩
  have hi₁_mem : i₁ ∈ observingSensors largeScaleSensorSets
      (largeScaleSystemDigraph.toSCC (largeScaleParentSCCRep (r, k))).carrier := by
    rcases fin3_cases k with rfl | rfl | rfl <;>
      exact hmem_of p.1 _ .refl .refl (by simp [p, largeScalePairSensors])
  have hi₂_mem : i₂ ∈ observingSensors largeScaleSensorSets
      (largeScaleSystemDigraph.toSCC (largeScaleParentSCCRep (r, k))).carrier := by
    rcases fin3_cases k with rfl | rfl | rfl
    · exact hmem_of p.2 2 (.single ((fig4SystemDigraph_adj 2 1).mpr (by decide)))
        (.single ((fig4SystemDigraph_adj 1 2).mpr (by decide))) (by simp [p, largeScalePairSensors])
    · exact hmem_of p.2 4 (.single ((fig4SystemDigraph_adj 4 3).mpr (by decide)))
        (.single ((fig4SystemDigraph_adj 3 4).mpr (by decide))) (by simp [p, largeScalePairSensors])
    · exact hmem_of p.2 6 (.single ((fig4SystemDigraph_adj 6 5).mpr (by decide)))
        (.single ((fig4SystemDigraph_adj 5 6).mpr (by decide))) (by simp [p, largeScalePairSensors])
  have hsub : ({i₁, i₂} : Finset (Fin 3 × Fin 20)) ⊆
      observingSensors largeScaleSensorSets
        (largeScaleSystemDigraph.toSCC (largeScaleParentSCCRep (r, k))).carrier := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hi₁_mem
    · rw [Finset.mem_singleton.mp hi']; exact hi₂_mem
  exact le_trans (by rw [Finset.card_pair hi_ne]) (Finset.card_le_card hsub)

/-- `(largeScaleSystemDigraph, largeScaleOutputMatrix)` is genuinely structurally observable. -/
theorem isStructurallyObservable_largeScale :
    IsStructurallyObservable largeScaleSystemDigraph largeScaleOutputMatrix := by
  rw [isStructurallyObservable_iff_isOutputConnected isStructurallyFullRank_largeScaleSystemDigraph,
    sensedVertices_largeScaleOutputMatrix, isOutputConnected_iff]
  rintro ⟨r, u⟩
  by_cases hu : u = 0
  · subst hu
    refine ⟨(r, 1), by simp, .single ?_⟩
    exact (largeScaleSystemDigraph_adj (r, 0) (r, 1)).mpr
      ⟨rfl, (fig4SystemDigraph_adj 0 1).mpr (by decide)⟩
  · exact ⟨(r, u), hu, .refl⟩

/-- Centralized structural observability of `(largeScaleSystemDigraph, largeScaleOutputMatrix)`
survives the removal of any `1` sensor node (`q = 1`) via
`nodeFailure_centralized_structuralObservability`. -/
theorem largeScale_nodeFailure_structuralObservability
    (R : Finset (Fin 3 × Fin 20)) (hR : R.card ≤ 1) :
    IsStructurallyObservable largeScaleSystemDigraph
      (restrictSensors largeScaleOutputMatrix (R : Set (Fin 3 × Fin 20))ᶜ) := by
  refine nodeFailure_centralized_structuralObservability
    isStructurallyFullRank_largeScaleSystemDigraph ?_ R hR
  intro S hS
  have hfun : sensorRowSensed largeScaleOutputMatrix = largeScaleSensorSets :=
    funext sensorRowSensed_largeScaleOutputMatrix
  rw [hfun]
  exact two_le_card_observingSensors_largeScale hS

/-- **Section 4 Large-Scale Benchmark Verification (`link-rev3.tex:464-466`)**:
On the `10`-fold replicated `70`-state system with `30` parent SCCs and `60` sensors over
`K_{20,20,20}`, `AssumptionOne` (`3`-link-connectivity), `3`-node-connectivity,
`AssumptionTwo` (`q = 1`), and structural observability of `largeScaleOutputMatrix` hold
simultaneously. -/
theorem largeScale_satisfies_assumptions :
    Fintype.card (Fin 10 × Fin 7) = 70 ∧
      Fintype.card (Fin 3 × Fin 20) = 60 ∧
      Nat.card { S : largeScaleSystemDigraph.SCC // IsParentSCC largeScaleSystemDigraph S } = 30 ∧
      AssumptionOne largeScaleSensorNetwork 3 ∧
      IsQNodeConnected largeScaleSensorNetwork 3 ∧
      AssumptionTwo largeScaleSensorNetwork largeScaleSystemDigraph largeScaleSensorSets 1 ∧
      IsStructurallyObservable largeScaleSystemDigraph largeScaleOutputMatrix := by
  rw [assumptionTwo_iff]
  exact ⟨largeScaleSystemDigraph_state_count,
    largeScaleSensorNetwork_sensor_count,
    largeScaleSystemDigraph_parentSCC_count,
    isQLinkConnected_largeScaleSensorNetwork,
    isQNodeConnected_largeScaleSensorNetwork,
    ⟨fun _ hS ↦ two_le_card_observingSensors_largeScale hS,
      isQNodeConnected_largeScaleSensorNetwork.anti_q (by decide)⟩,
    isStructurallyObservable_largeScale⟩

end LargeScaleExample

end Papers.arxiv_2505_01757

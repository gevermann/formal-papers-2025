/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. M. D. Chan, D. T. Crommelin, M. R. H.
   Mandjes, "Asymptotic behavior for a general class of spreading models", arXiv:2511.02437
   (v1), https://arxiv.org/abs/2511.02437v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02437.CompleteCharacterization

/-!
# Canonical Spreading Models, Graph Representations, and Complete Characterizations

This module formalizes Section 2.3, Appendix D.2, Section 3.2.2, Section 3.2.3 (Figure 3),
Section 3.2.5, and Section 3.2.6 of K. M. D. Chan, D. T. Crommelin, and M. R. H. Mandjes,
*"Asymptotic behavior for a general class of spreading models"* (`arXiv:2511.02437v1`):
natural-recovery compatibility with `DispersionModel.IsDagMinus`, the classical SIR and
Daley–Kendall (DK) models, the symmetric and asymmetric 9-state DAG interdependence examples, and
the 5-state rumor model of Chen & Wang (2020).

## Main declarations

- Inside `Papers.arxiv_2511_02437.DispersionModel.IsSolution`:
  `hasPersistentDependencySuccessor_of_forall_adj`,
  `isDagMinus_of_forall_cycle_exists_forall_adj`
- `Papers.arxiv_2511_02437.sirModel`, `Papers.arxiv_2511_02437.sirModel_netFlow_of_sum_eq_one`,
  `Papers.arxiv_2511_02437.sirModel_rateMatrix_zero`,
  `Papers.arxiv_2511_02437.sirModel_rateMatrix_one`,
  `Papers.arxiv_2511_02437.sirModel_rateMatrix_two`,
  `Papers.arxiv_2511_02437.sirModel_complete_characterization`
- `Papers.arxiv_2511_02437.dkModel`, `Papers.arxiv_2511_02437.dkModel_netFlow`,
  `Papers.arxiv_2511_02437.dkModel_rateMatrix_zero`,
  `Papers.arxiv_2511_02437.dkModel_rateMatrix_one`,
  `Papers.arxiv_2511_02437.dkModel_rateMatrix_two`,
  `Papers.arxiv_2511_02437.dkModel_complete_characterization`
- `Papers.arxiv_2511_02437.modelOfIrreflDigraph`,
  `Papers.arxiv_2511_02437.symmetricNineDigraph`, `Papers.arxiv_2511_02437.symmetricNineModel`,
  `Papers.arxiv_2511_02437.asymmetricNineDigraph`,
  `Papers.arxiv_2511_02437.asymmetricNineModel`
- `Papers.arxiv_2511_02437.chenWangTransitionDigraph`,
  `Papers.arxiv_2511_02437.chenWangDependencyDigraph`,
  `Papers.arxiv_2511_02437.chenWangModifiedDigraph`, `Papers.arxiv_2511_02437.chenWangModel`,
  `Papers.arxiv_2511_02437.chenWang_complete_characterization`

## Source correspondence

- `main.tex`:
  - Section 2.3 (`\label{subsect:example_sir_dk}`, `\label{eq:y1}`–`\label{eq:sir_natur_recov}`,
    lines 239–379) & Appendix D.2 (lines 2027–2069):
    `sirModel`, `sirModel_outflow_one`, `sirModel_outflow_one_of_sum_eq_one`,
    `sirModel_netFlow_of_sum_eq_one`, `sirModel_rateMatrix_zero`, `sirModel_rateMatrix_one`,
    `sirModel_rateMatrix_two`, `dkModel`, `dkModel_netFlow`, `dkModel_rateMatrix_zero`,
    `dkModel_rateMatrix_one`, `dkModel_rateMatrix_two`,
    `sirModel_and_dkModel_dependencyGraph_adj_one_zero`.
  - Section 3.2.2 (`\label{subsubsect:sir_dk_dag-}`, lines 536–609)
    & Section 3.2.5 (`\label{subsubsect:three_step_sir_dk}`, lines 883–893):
    `DispersionModel.IsSolution.hasPersistentDependencySuccessor_of_forall_adj`,
    `DispersionModel.IsSolution.isDagMinus_of_forall_cycle_exists_forall_adj`,
    `sirModel_dependencyGraph_cycles`, `isDagMinus_sirModel`,
    `sirModel_sinkReducedDependencyGraph_eq_transitionGraph`, `sirModel_complete_characterization`,
    `dkModel_dependencyGraph_selfLoop_and_not_isAcyclic`, `isDagMinus_dkModel`,
    `dkModel_sinkReducedDependencyGraph_eq_transitionGraph`, `dkModel_complete_characterization`,
    `sirModel_and_dkModel_asymptotic_characterization_eq`.
  - Section 3.2.3, Figure 3 (`\label{fig:example_theorem_interdependence}`, lines 715–830):
    `modelOfIrreflDigraph`, `symmetricNineDigraph`, `symmetricNineModel`,
    `symmetricNine_complete_characterization`, `asymmetricNineDigraph`, `asymmetricNineModel`,
    `asymmetricNine_complete_characterization`.
  - Section 3.2.6 (`\label{subsubsect:example_chen}`, lines 894–1071): `chenWangTransitionDigraph`,
    `chenWangDependencyDigraph`, `chenWangModifiedDigraph`, `chenWangModel`,
    `sinkReducedDependencyGraph_eq_chenWangModifiedDigraph`, `exists_chenWang_equivalent_dag_model`,
    `chenWang_complete_characterization`, `chenWangModel_complete_characterization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02437

open Digraph Filter Finset Function Matrix MeasureTheory Relation Topology

/-! ### Natural-recovery compatibility with `IsDagMinus` and finite DAG kernel helpers -/

namespace DispersionModel
variable {V : Type*} [Fintype V] [DecidableEq V]

namespace IsSolution
variable {M : DispersionModel V} {y : ℝ → V → ℝ}

/-- When `M.transitionGraph` is acyclic, any state `j` with outgoing dependency edges to all states
in `V` carries a dependency self-loop and has a persistent dependency successor along `y`. -/
theorem hasPersistentDependencySuccessor_of_forall_adj (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) {j : V} (hrec : ∀ w : V, M.dependencyGraph.Adj j w) :
    IsSelfLoop M.dependencyGraph j ∧ M.HasPersistentDependencySuccessor y j := by
  have : Nonempty V := ⟨j⟩
  obtain ⟨s, hs⟩ := hacyc.exists_isSink
  exact ⟨isSelfLoop_iff.mpr (hrec j),
    hy.hasPersistentDependencySuccessor_of_adj_isSink hacyc (hrec s) hs⟩

/-- When `M.transitionGraph` is acyclic, if every directed cycle in `M.dependencyGraph` contains a
state having outgoing dependency edges to all states in `V`, then `M.IsDagMinus y` holds. -/
theorem isDagMinus_of_forall_cycle_exists_forall_adj (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic)
    (hcyc : ∀ (C : Set V) (v : C), TransGen (M.dependencyGraph.induce C).Adj v v →
      ∃ j ∈ C, ∀ w : V, M.dependencyGraph.Adj j w) : M.IsDagMinus y := by
  rw [isDagMinus_iff]; intro C v hv
  obtain ⟨j, hjC, hrec⟩ := hcyc C v hv
  exact ⟨j, hjC, (hy.hasPersistentDependencySuccessor_of_forall_adj hacyc hrec).2⟩

end IsSolution
end DispersionModel

private lemma characterization_of_acyclic_digraph_finset {V : Type*} [Fintype V] [DecidableEq V]
    {M : DispersionModel V} {y : ℝ → V → ℝ} {D : Digraph V} {P V_set : Finset V}
    (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic) (hD : D.IsAcyclic)
    (hrec : ∀ i : V, IsPersistent y i ↔ ∀ j : V, D.Adj i j → IsVanishing y j)
    (hP : ∀ i : V, i ∈ P ↔ ∀ j : V, D.Adj i j → j ∉ P) (hV : ∀ i : V, i ∉ P ↔ i ∈ V_set) :
    (∀ i : V, IsPersistent y i ↔ i ∈ P) ∧ (∀ i : V, IsVanishing y i ↔ i ∈ V_set) := by
  have hk : ∀ i : V, IsPersistent y i ↔ ∀ j : V, D.Adj i j → ¬ IsPersistent y j := fun i ↦
    (hrec i).trans (forall_congr' fun j ↦ imp_congr_right fun _ ↦
      (hy.not_isPersistent_iff_isVanishing hacyc j).symm)
  have hpers : ∀ i : V, IsPersistent y i ↔ i ∈ P :=
    fun i ↦ (congrFun (eq_of_forall_iff_forall_adj_not hD hk hP) i).to_iff
  exact ⟨hpers, fun i ↦ by rw [← hy.not_isPersistent_iff_isVanishing hacyc i, hpers i, hV i]⟩

private lemma characterization_of_dependencyGraph_eq_acyclic {V : Type*} [Fintype V] [DecidableEq V]
    {M : DispersionModel V} {y : ℝ → V → ℝ} {D : Digraph V} {P V_set : Finset V}
    (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic)
    (hdep : M.dependencyGraph = D) (hD : D.IsAcyclic)
    (hP : ∀ i : V, i ∈ P ↔ ∀ j : V, D.Adj i j → j ∉ P) (hV : ∀ i : V, i ∉ P ↔ i ∈ V_set) :
    M.IsDagMinus y ∧ (∀ i : V, IsPersistent y i ↔ i ∈ P) ∧ (∀ i : V, IsVanishing y i ↔ i ∈ V_set) ∧
      (∀ i ∈ V_set, IntegrableOn (fun t ↦ y t i) (Set.Ici 0)) := by
  have hdagm := M.isDagMinus_of_isAcyclic_dependencyGraph y (hdep.symm ▸ hD)
  have hrec : ∀ i : V, IsPersistent y i ↔ ∀ j : V, D.Adj i j → IsVanishing y j := fun i ↦ by
    rw [← hdep]; exact hy.isPersistent_iff_forall_dependencyGraph_adj_isVanishing hacyc hdagm i
  have hchar := characterization_of_acyclic_digraph_finset hy hacyc hD hrec hP hV
  exact ⟨hdagm, hchar.1, hchar.2,
    fun i hi ↦ hy.integrableOn_of_isVanishing hacyc hdagm ((hchar.2 i).mpr hi)⟩

/-! ### Classical SIR model (Section 2.3, Appendix D.2, Section 3.2.2, Section 3.2.5) -/

/-- Three-state SIR dispersion model on `Fin 3` (`0` = susceptible, `1` = infectious,
`2` = recovered) with infection rate `β > 0` and uniform-mixing recovery rate `γ > 0`. -/
def sirModel (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) : DispersionModel (Fin 3) :=
  DispersionModel.ofOffDiag
    (fun k i m ↦ if k = 1 ∧ i = 0 ∧ m = 1 then β else if k = 2 ∧ i = 1 then γ else 0)
    fun _ _ _ _ ↦ by split_ifs <;> [exact hβ.le; exact hγ.le; exact le_rfl]

@[simp] theorem sirModel_rate (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) (k i m : Fin 3) :
    (sirModel β γ hβ hγ).rate k i m = if (k = 0 ∨ k = 1) ∧ i = 0 ∧ m = 1 then β
      else if (k = 1 ∨ k = 2) ∧ i = 1 then γ else 0 := by
  dsimp [sirModel]; by_cases hki : k = i
  · subst hki; rw [DispersionModel.ofOffDiag_rate_self,
      Finset.sum_erase_eq_sub (Finset.mem_univ k), Fin.sum_univ_three]
    fin_cases k <;> fin_cases m <;> simp
  · rw [DispersionModel.ofOffDiag_rate_of_ne _ _ m hki]
    fin_cases k <;> fin_cases i <;> fin_cases m <;> simp at hki ⊢

/-- In `sirModel`, the outflow from state `1` factors as `γ * (y 0 + y 1 + y 2) * y 1`. -/
theorem sirModel_outflow_one (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) (y : Fin 3 → ℝ) :
    (sirModel β γ hβ hγ).outflow y 1 = γ * (y 0 + y 1 + y 2) * y 1 := by
  rw [DispersionModel.outflow_apply, Fin.sum_univ_three]; simp only [sirModel_rate]; norm_num; ring

/-- On the unit-sum hyperplane `∑ i, y i = 1`, the outflow from state `1` in `sirModel` reduces to
linear spontaneous recovery `γ * y 1`. -/
theorem sirModel_outflow_one_of_sum_eq_one (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) {y : Fin 3 → ℝ}
    (hsum : ∑ i : Fin 3, y i = 1) : (sirModel β γ hβ hγ).outflow y 1 = γ * y 1 := by
  rw [Fin.sum_univ_three] at hsum; rw [sirModel_outflow_one, hsum, mul_one]

/-- On the unit-sum hyperplane `∑ i, y i = 1`, the net flows of `sirModel` match the classical SIR
differential equations `-β y₀ y₁`, `β y₀ y₁ - γ y₁`, and `γ y₁`. -/
theorem sirModel_netFlow_of_sum_eq_one (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) {y : Fin 3 → ℝ}
    (hsum : ∑ i : Fin 3, y i = 1) :
    (sirModel β γ hβ hγ).netFlow y 0 = -β * y 0 * y 1 ∧
      (sirModel β γ hβ hγ).netFlow y 1 = β * y 0 * y 1 - γ * y 1 ∧
      (sirModel β γ hβ hγ).netFlow y 2 = γ * y 1 := by
  have hsum' : y 0 + y 1 + y 2 = 1 := by simpa [Fin.sum_univ_three] using hsum
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [DispersionModel.netFlow_def, DispersionModel.inflow_def, DispersionModel.outflow_apply,
      Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three] <;>
    simp only [Fin.sum_univ_three, sirModel_rate] <;> norm_num <;>
    linarith [congrArg (fun s ↦ γ * y 1 * s) hsum']

/-- Explicit matrix representation of `(sirModel β γ hβ hγ).rateMatrix 0`. -/
theorem sirModel_rateMatrix_zero (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
    (sirModel β γ hβ hγ).rateMatrix 0 = Matrix.of ![![0, -β, 0], ![0, 0, 0], ![0, 0, 0]] := by
  ext n k; fin_cases n <;> fin_cases k <;> simp

/-- Explicit matrix representation of `(sirModel β γ hβ hγ).rateMatrix 1`. -/
theorem sirModel_rateMatrix_one (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
    (sirModel β γ hβ hγ).rateMatrix 1 = Matrix.of ![![0, β, 0], ![-γ, -γ, -γ], ![0, 0, 0]] := by
  ext n k; fin_cases n <;> fin_cases k <;> simp

/-- Explicit matrix representation of `(sirModel β γ hβ hγ).rateMatrix 2`. -/
theorem sirModel_rateMatrix_two (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
    (sirModel β γ hβ hγ).rateMatrix 2 = Matrix.of ![![0, 0, 0], ![γ, γ, γ], ![0, 0, 0]] := by
  ext n k; fin_cases n <;> fin_cases k <;> simp

/-- The transition graph of `sirModel` consists of the directed chain `0 → 1 → 2`. -/
theorem sirModel_transitionGraph_adj (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) (u v : Fin 3) :
    (sirModel β γ hβ hγ).transitionGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
  rw [DispersionModel.transitionGraph_adj]
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, sirModel_rate]
  fin_cases u <;> fin_cases v <;> simp [hβ, hγ]

/-- The transition graph of `sirModel` is acyclic. -/
theorem isAcyclic_transitionGraph_sirModel (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
    (sirModel β γ hβ hγ).transitionGraph.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun u v huv ↦ by
    rcases (sirModel_transitionGraph_adj β γ hβ hγ u v).mp huv with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide⟩

/-- The dependency graph of `sirModel` has arcs `0 → 1`, `1 → 0`, `1 → 1`, and `1 → 2`. -/
theorem sirModel_dependencyGraph_adj (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) (u v : Fin 3) :
    (sirModel β γ hβ hγ).dependencyGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ u = 1 := by
  rw [DispersionModel.dependencyGraph_adj, sirModel_rate]
  fin_cases u <;> fin_cases v <;> simp [hβ, hγ]

/-- The dependency graph of `sirModel` contains both `1 → 1` and `1 ↔ 0`, hence is not acyclic. -/
theorem sirModel_dependencyGraph_cycles (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) :
    IsSelfLoop (sirModel β γ hβ hγ).dependencyGraph 1 ∧
      (sirModel β γ hβ hγ).dependencyGraph.Adj 1 0 ∧
      (sirModel β γ hβ hγ).dependencyGraph.Adj 0 1 ∧
      ¬ (sirModel β γ hβ hγ).dependencyGraph.IsAcyclic := by
  have h11 := (sirModel_dependencyGraph_adj β γ hβ hγ 1 1).mpr (.inr rfl)
  exact ⟨isSelfLoop_iff.mpr h11, (sirModel_dependencyGraph_adj β γ hβ hγ 1 0).mpr (.inr rfl),
    (sirModel_dependencyGraph_adj β γ hβ hγ 0 1).mpr (.inl ⟨rfl, rfl⟩),
    fun hacyc ↦ hacyc 1 (.single h11)⟩

/-- Every solution of `sirModel` satisfies `DispersionModel.IsDagMinus`, since every dependency
cycle passes through the natural-recovery state `1`. -/
theorem isDagMinus_sirModel {β γ : ℝ} {hβ : 0 < β} {hγ : 0 < γ} {y : ℝ → Fin 3 → ℝ}
    (hy : (sirModel β γ hβ hγ).IsSolution y) : (sirModel β γ hβ hγ).IsDagMinus y := by
  refine hy.isDagMinus_of_forall_cycle_exists_forall_adj
    (isAcyclic_transitionGraph_sirModel β γ hβ hγ) fun C v hv ↦ ?_
  by_cases h1 : (1 : Fin 3) ∈ C
  · exact ⟨1, h1, fun w ↦ (sirModel_dependencyGraph_adj β γ hβ hγ 1 w).mpr (.inr rfl)⟩
  · obtain ⟨w, hvw, _⟩ := TransGen.head'_iff.mp hv
    rcases (sirModel_dependencyGraph_adj β γ hβ hγ v.1 w.1).mp (Digraph.induce_adj.mp hvw) with
      ⟨_, hw1⟩ | hv1 <;> [exact (h1 (hw1 ▸ w.2)).elim; exact (h1 (hv1 ▸ v.2)).elim]

/-- Sink-based dependency edge removal on `sirModel` recovers its transition graph. -/
@[simp] theorem sirModel_sinkReducedDependencyGraph_eq_transitionGraph (β γ : ℝ) (hβ : 0 < β)
    (hγ : 0 < γ) :
    (sirModel β γ hβ hγ).sinkReducedDependencyGraph = (sirModel β γ hβ hγ).transitionGraph := by
  ext u v; simp only [DispersionModel.sinkReducedDependencyGraph_adj, Digraph.isSink_iff,
    sirModel_dependencyGraph_adj, sirModel_transitionGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- Global forward existence of solutions for `sirModel` on the open 3-simplex. -/
theorem exists_sirModel_isSolution_of_init (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) {y₀ : Fin 3 → ℝ}
    (hpos : ∀ i : Fin 3, 0 < y₀ i) (hlt : ∀ i : Fin 3, y₀ i < 1) (hsum : ∑ i : Fin 3, y₀ i = 1) :
    ∃ y : ℝ → Fin 3 → ℝ, (sirModel β γ hβ hγ).IsSolution y ∧ y 0 = y₀ :=
  (sirModel β γ hβ hγ).exists_isSolution_of_init hpos hlt hsum

/-- Asymptotic stability of `sirModel` along every solution trajectory. -/
theorem sirModel_asymptotic_stability {β γ : ℝ} {hβ : 0 < β} {hγ : 0 < γ} {y : ℝ → Fin 3 → ℝ}
    (hy : (sirModel β γ hβ hγ).IsSolution y) (i : Fin 3) :
    asymptoticLimit y i ∈ Set.Icc 0 1 ∧
      Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i)) ∧
      Tendsto (deriv fun t ↦ y t i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (sirModel β γ hβ hγ).netFlow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (sirModel β γ hβ hγ).outflow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (sirModel β γ hβ hγ).inflow (y t) i) atTop (𝓝 0) :=
  hy.asymptotic_stability (isAcyclic_transitionGraph_sirModel β γ hβ hγ) i

/-- Complete asymptotic characterization of `sirModel`: states `0` and `2` are persistent, while
state `1` is vanishing and integrable on `[0, ∞)`, independent of `β, γ > 0` and `y 0`. -/
theorem sirModel_complete_characterization {β γ : ℝ} {hβ : 0 < β} {hγ : 0 < γ}
    {y : ℝ → Fin 3 → ℝ} (hy : (sirModel β γ hβ hγ).IsSolution y) :
    IsPersistent y 0 ∧ IsVanishing y 1 ∧ IntegrableOn (fun t ↦ y t 1) (Set.Ici 0) ∧
      IsPersistent y 2 ∧ (∀ i : Fin 3, IsPersistent y i ↔ i ∈ ({0, 2} : Finset (Fin 3))) ∧
      (∀ i : Fin 3, IsVanishing y i ↔ i = 1) := by
  have hacyc := isAcyclic_transitionGraph_sirModel β γ hβ hγ
  have hsink_eq := sirModel_sinkReducedDependencyGraph_eq_transitionGraph β γ hβ hγ
  have hrec := hy.isPersistent_iff_forall_sinkReducedDependencyGraph_adj_isVanishing hacyc
    (hsink_eq.symm ▸ hacyc)
  simp only [hsink_eq] at hrec
  have hchar := characterization_of_acyclic_digraph_finset (P := {0, 2}) (V_set := {1})
    hy hacyc hacyc hrec (by simp only [sirModel_transitionGraph_adj]; decide) (by decide)
  have hv1 : IsVanishing y 1 := (hchar.2 1).mpr (by decide)
  exact ⟨(hchar.1 0).mpr (by decide), hv1,
    hy.integrableOn_of_isVanishing hacyc (isDagMinus_sirModel hy) hv1,
    (hchar.1 2).mpr (by decide), hchar.1, fun i ↦ (hchar.2 i).trans Finset.mem_singleton⟩

/-! ### Daley–Kendall rumor model (Section 2.3, Appendix D.2, Section 3.2.2, Section 3.2.5) -/

/-- Three-state rumor dispersion model on `Fin 3` (`0` = ignorant, `1` = spreader, `2` = stifler)
with spreading rate `θ > 0` and stifling rate `α > 0`. -/
def dkModel (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < α) : DispersionModel (Fin 3) :=
  DispersionModel.ofOffDiag
    (fun k i m ↦ if k = 1 ∧ i = 0 ∧ m = 1 then θ
      else if k = 2 ∧ i = 1 ∧ (m = 1 ∨ m = 2) then α else 0)
    fun _ _ _ _ ↦ by split_ifs <;> [exact hθ.le; exact hα.le; exact le_rfl]

@[simp] theorem dkModel_rate (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < α) (k i m : Fin 3) :
    (dkModel θ α hθ hα).rate k i m = if (k = 0 ∨ k = 1) ∧ i = 0 ∧ m = 1 then θ
      else if (k = 1 ∨ k = 2) ∧ i = 1 ∧ (m = 1 ∨ m = 2) then α else 0 := by
  dsimp [dkModel]; by_cases hki : k = i
  · subst hki; rw [DispersionModel.ofOffDiag_rate_self,
      Finset.sum_erase_eq_sub (Finset.mem_univ k), Fin.sum_univ_three]
    fin_cases k <;> fin_cases m <;> simp
  · rw [DispersionModel.ofOffDiag_rate_of_ne _ _ m hki]
    fin_cases k <;> fin_cases i <;> fin_cases m <;> simp at hki ⊢

/-- Exact net-flow right-hand sides of `dkModel`: `-θ y₀ y₁`, `θ y₀ y₁ - α y₁ (y₁ + y₂)`, and
`α y₁ (y₁ + y₂)`. -/
theorem dkModel_netFlow (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < α) (y : Fin 3 → ℝ) :
    (dkModel θ α hθ hα).netFlow y 0 = -θ * y 0 * y 1 ∧
      (dkModel θ α hθ hα).netFlow y 1 = θ * y 0 * y 1 - α * y 1 * (y 1 + y 2) ∧
      (dkModel θ α hθ hα).netFlow y 2 = α * y 1 * (y 1 + y 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [DispersionModel.netFlow_def, DispersionModel.inflow_def, DispersionModel.outflow_apply,
      Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three] <;>
    simp only [Fin.sum_univ_three, dkModel_rate] <;> norm_num <;> ring

/-- Explicit matrix representation of `(dkModel θ α hθ hα).rateMatrix 0`. -/
theorem dkModel_rateMatrix_zero (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < α) :
    (dkModel θ α hθ hα).rateMatrix 0 = Matrix.of ![![0, -θ, 0], ![0, 0, 0], ![0, 0, 0]] := by
  ext n k; fin_cases n <;> fin_cases k <;> simp

/-- Explicit matrix representation of `(dkModel θ α hθ hα).rateMatrix 1`. -/
theorem dkModel_rateMatrix_one (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < α) :
    (dkModel θ α hθ hα).rateMatrix 1 = Matrix.of ![![0, θ, 0], ![0, -α, -α], ![0, 0, 0]] := by
  ext n k; fin_cases n <;> fin_cases k <;> simp

/-- Explicit matrix representation of `(dkModel θ α hθ hα).rateMatrix 2`. -/
theorem dkModel_rateMatrix_two (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < α) :
    (dkModel θ α hθ hα).rateMatrix 2 = Matrix.of ![![0, 0, 0], ![0, α, α], ![0, 0, 0]] := by
  ext n k; fin_cases n <;> fin_cases k <;> simp

/-- The transition graph of `dkModel` consists of the directed chain `0 → 1 → 2`. -/
theorem dkModel_transitionGraph_adj (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < α) (u v : Fin 3) :
    (dkModel θ α hθ hα).transitionGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
  rw [DispersionModel.transitionGraph_adj]
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, dkModel_rate]
  fin_cases u <;> fin_cases v <;> simp [hθ, hα]

/-- `dkModel` and `sirModel` have identical transition graphs. -/
theorem dkModel_transitionGraph_eq_sirModel_transitionGraph (θ α β γ : ℝ) (hθ : 0 < θ)
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    (dkModel θ α hθ hα).transitionGraph = (sirModel β γ hβ hγ).transitionGraph := by
  ext u v; rw [dkModel_transitionGraph_adj, sirModel_transitionGraph_adj]

/-- The transition graph of `dkModel` is acyclic. -/
theorem isAcyclic_transitionGraph_dkModel (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < α) :
    (dkModel θ α hθ hα).transitionGraph.IsAcyclic := by
  rw [dkModel_transitionGraph_eq_sirModel_transitionGraph θ α 1 1 hθ hα zero_lt_one zero_lt_one]
  exact isAcyclic_transitionGraph_sirModel 1 1 zero_lt_one zero_lt_one

/-- The dependency graph of `dkModel` has arcs `0 → 1`, `1 → 1`, and `1 → 2`. -/
theorem dkModel_dependencyGraph_adj (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < α) (u v : Fin 3) :
    (dkModel θ α hθ hα).dependencyGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ (v = 1 ∨ v = 2)) := by
  rw [DispersionModel.dependencyGraph_adj, dkModel_rate]
  fin_cases u <;> fin_cases v <;> simp [hθ, hα]

/-- Graphical distinction between `sirModel` and `dkModel`: the dependency arc `1 → 0` is present
in `sirModel` and absent in `dkModel`. -/
theorem sirModel_and_dkModel_dependencyGraph_adj_one_zero (β γ θ α : ℝ) (hβ : 0 < β) (hγ : 0 < γ)
    (hθ : 0 < θ) (hα : 0 < α) :
    (sirModel β γ hβ hγ).dependencyGraph.Adj 1 0 ∧
      ¬ (dkModel θ α hθ hα).dependencyGraph.Adj 1 0 := by
  rw [sirModel_dependencyGraph_adj, dkModel_dependencyGraph_adj]; decide

/-- The dependency graph of `dkModel` carries the self-loop `1 → 1` and hence is not acyclic. -/
theorem dkModel_dependencyGraph_selfLoop_and_not_isAcyclic (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < α) :
    IsSelfLoop (dkModel θ α hθ hα).dependencyGraph 1 ∧
      ¬ (dkModel θ α hθ hα).dependencyGraph.IsAcyclic := by
  have h11 := (dkModel_dependencyGraph_adj θ α hθ hα 1 1).mpr (.inr ⟨rfl, .inl rfl⟩)
  exact ⟨isSelfLoop_iff.mpr h11, fun hacyc ↦ hacyc 1 (.single h11)⟩

/-- Sink-based dependency edge removal on `dkModel` recovers its transition graph. -/
@[simp] theorem dkModel_sinkReducedDependencyGraph_eq_transitionGraph (θ α : ℝ) (hθ : 0 < θ)
    (hα : 0 < α) :
    (dkModel θ α hθ hα).sinkReducedDependencyGraph = (dkModel θ α hθ hα).transitionGraph := by
  ext u v; simp only [DispersionModel.sinkReducedDependencyGraph_adj, Digraph.isSink_iff,
    dkModel_dependencyGraph_adj, dkModel_transitionGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- Every solution of `dkModel` satisfies `DispersionModel.IsDagMinus`. -/
theorem isDagMinus_dkModel {θ α : ℝ} {hθ : 0 < θ} {hα : 0 < α} {y : ℝ → Fin 3 → ℝ}
    (hy : (dkModel θ α hθ hα).IsSolution y) : (dkModel θ α hθ hα).IsDagMinus y := by
  have hacyc := isAcyclic_transitionGraph_dkModel θ α hθ hα
  have hsink : (dkModel θ α hθ hα).sinkReducedDependencyGraph.IsAcyclic := by
    rw [dkModel_sinkReducedDependencyGraph_eq_transitionGraph]; exact hacyc
  exact hy.isDagMinus_of_isAcyclic_induce_not_adj_isSink hacyc
    ((dkModel θ α hθ hα).isAcyclic_sinkReducedDependencyGraph_iff.mp hsink)

/-- Global forward existence of solutions for `dkModel` on the open 3-simplex. -/
theorem exists_dkModel_isSolution_of_init (θ α : ℝ) (hθ : 0 < θ) (hα : 0 < α) {y₀ : Fin 3 → ℝ}
    (hpos : ∀ i : Fin 3, 0 < y₀ i) (hlt : ∀ i : Fin 3, y₀ i < 1) (hsum : ∑ i : Fin 3, y₀ i = 1) :
    ∃ y : ℝ → Fin 3 → ℝ, (dkModel θ α hθ hα).IsSolution y ∧ y 0 = y₀ :=
  (dkModel θ α hθ hα).exists_isSolution_of_init hpos hlt hsum

/-- Asymptotic stability of `dkModel` along every solution trajectory. -/
theorem dkModel_asymptotic_stability {θ α : ℝ} {hθ : 0 < θ} {hα : 0 < α} {y : ℝ → Fin 3 → ℝ}
    (hy : (dkModel θ α hθ hα).IsSolution y) (i : Fin 3) :
    asymptoticLimit y i ∈ Set.Icc 0 1 ∧
      Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i)) ∧
      Tendsto (deriv fun t ↦ y t i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (dkModel θ α hθ hα).netFlow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (dkModel θ α hθ hα).outflow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ (dkModel θ α hθ hα).inflow (y t) i) atTop (𝓝 0) :=
  hy.asymptotic_stability (isAcyclic_transitionGraph_dkModel θ α hθ hα) i

/-- Every solution of `sirModel` and every solution of `dkModel` share identical persistent and
vanishing state sets because their sink-reduced dependency graphs coincide. -/
theorem sirModel_and_dkModel_asymptotic_characterization_eq {β γ θ α : ℝ} {hβ : 0 < β}
    {hγ : 0 < γ} {hθ : 0 < θ} {hα : 0 < α} {y₁ y₂ : ℝ → Fin 3 → ℝ}
    (hy₁ : (sirModel β γ hβ hγ).IsSolution y₁) (hy₂ : (dkModel θ α hθ hα).IsSolution y₂) :
    (∀ i : Fin 3, IsPersistent y₁ i ↔ IsPersistent y₂ i) ∧
      (∀ i : Fin 3, IsVanishing y₁ i ↔ IsVanishing y₂ i) := by
  have hacyc₁ := isAcyclic_transitionGraph_sirModel β γ hβ hγ
  have hsink_eq : (sirModel β γ hβ hγ).sinkReducedDependencyGraph =
      (dkModel θ α hθ hα).sinkReducedDependencyGraph := by
    rw [sirModel_sinkReducedDependencyGraph_eq_transitionGraph,
      dkModel_sinkReducedDependencyGraph_eq_transitionGraph,
      dkModel_transitionGraph_eq_sirModel_transitionGraph θ α β γ hθ hα hβ hγ]
  exact asymptotic_characterization_eq_of_sinkReducedDependencyGraph_eq hy₁ hacyc₁ hy₂
    (isAcyclic_transitionGraph_dkModel θ α hθ hα) hsink_eq
    (by rw [sirModel_sinkReducedDependencyGraph_eq_transitionGraph]; exact hacyc₁)

/-- Complete asymptotic characterization of `dkModel`: states `0` and `2` are persistent, while
state `1` is vanishing and integrable on `[0, ∞)`. -/
theorem dkModel_complete_characterization {θ α : ℝ} {hθ : 0 < θ} {hα : 0 < α}
    {y : ℝ → Fin 3 → ℝ} (hy : (dkModel θ α hθ hα).IsSolution y) :
    IsPersistent y 0 ∧ IsVanishing y 1 ∧ IntegrableOn (fun t ↦ y t 1) (Set.Ici 0) ∧
      IsPersistent y 2 ∧ (∀ i : Fin 3, IsPersistent y i ↔ i ∈ ({0, 2} : Finset (Fin 3))) ∧
      (∀ i : Fin 3, IsVanishing y i ↔ i = 1) := by
  obtain ⟨y_sir, hy_sir, -⟩ := exists_sirModel_isSolution_of_init 1 1 zero_lt_one zero_lt_one
    (y₀ := fun _ ↦ 1 / 3) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (by norm_num)
  obtain ⟨hp_eq, hv_eq⟩ := sirModel_and_dkModel_asymptotic_characterization_eq hy_sir hy
  obtain ⟨hp0, hv1, -, hp2, hp_iff, hv_iff⟩ := sirModel_complete_characterization hy_sir
  have hv1' : IsVanishing y 1 := (hv_eq 1).mp hv1
  exact ⟨(hp_eq 0).mp hp0, hv1', hy.integrableOn_of_isVanishing
    (isAcyclic_transitionGraph_dkModel θ α hθ hα) (isDagMinus_dkModel hy) hv1',
    (hp_eq 2).mp hp2, fun i ↦ (hp_eq i).symm.trans (hp_iff i),
    fun i ↦ (hv_eq i).symm.trans (hv_iff i)⟩

/-! ### Symmetric and asymmetric 9-state DAG interdependence examples (Section 3.2.3, Figure 3) -/

/-- Canonical unit-rate dispersion model realizing any loopless digraph `G` simultaneously as its
transition graph and its dependency graph via `rate v u m = 1` when `G.Adj u v ∧ m = v`. -/
noncomputable def modelOfIrreflDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) : DispersionModel V :=
  have : DecidableRel G.Adj := Classical.decRel G.Adj
  DispersionModel.ofOffDiag (fun v u m ↦ if G.Adj u v ∧ m = v then 1 else 0)
    fun _ _ _ _ ↦ by split_ifs <;> norm_num

@[simp] theorem transitionGraph_modelOfIrreflDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hG : G.IsLoopless) :
    (modelOfIrreflDigraph G).transitionGraph = G := by
  classical ext u v; rw [DispersionModel.transitionGraph_adj]
  refine ⟨fun ⟨huv, m, hpos⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · dsimp [modelOfIrreflDigraph] at hpos
    rw [DispersionModel.ofOffDiag_rate_of_ne _ _ m huv.symm] at hpos
    split_ifs at hpos with h <;> [exact h.1; exact (lt_irrefl 0 hpos).elim]
  · have huv : u ≠ v := fun h ↦ hG u (h ▸ hadj)
    refine ⟨huv, v, ?_⟩; dsimp [modelOfIrreflDigraph]
    rw [DispersionModel.ofOffDiag_rate_of_ne _ _ v huv.symm]; simp [hadj]

@[simp] theorem dependencyGraph_modelOfIrreflDigraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hG : G.IsLoopless) :
    (modelOfIrreflDigraph G).dependencyGraph = G := by
  classical ext u m
  rw [DispersionModel.dependencyGraph_adj, (modelOfIrreflDigraph G).diag_rate_pos_iff]
  refine ⟨fun ⟨v, hvu, hpos⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · dsimp [modelOfIrreflDigraph] at hpos
    rw [DispersionModel.ofOffDiag_rate_of_ne _ _ m hvu] at hpos
    split_ifs at hpos with h <;> [exact h.2 ▸ h.1; exact (lt_irrefl 0 hpos).elim]
  · have hmu : m ≠ u := fun h ↦ hG u (h ▸ hadj)
    refine ⟨m, hmu, ?_⟩; dsimp [modelOfIrreflDigraph]
    rw [DispersionModel.ofOffDiag_rate_of_ne _ _ m hmu]; simp [hadj]

/-- Symmetric five-layer directed acyclic graph on `Fin 9` with directed edges `(0, 1)`, `(0, 2)`,
`(1, 3)`, `(1, 4)`, `(2, 4)`, `(2, 5)`, `(3, 6)`, `(4, 6)`, `(4, 7)`, `(5, 7)`, `(6, 8)`, `(7, 8)`.
-/
def symmetricNineDigraph : Digraph (Fin 9) where
  Adj u v := (u, v) ∈ ({(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 5),
    (3, 6), (4, 6), (4, 7), (5, 7), (6, 8), (7, 8)} : Finset (Fin 9 × Fin 9))

@[simp, grind =] theorem symmetricNineDigraph_adj (u v : Fin 9) :
    symmetricNineDigraph.Adj u v ↔ (u, v) ∈ ({(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 5),
      (3, 6), (4, 6), (4, 7), (5, 7), (6, 8), (7, 8)} : Finset (Fin 9 × Fin 9)) := by rfl

/-- `symmetricNineDigraph` is acyclic, as every arc satisfies `u < v`. -/
theorem isAcyclic_symmetricNineDigraph : symmetricNineDigraph.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, by simp only [symmetricNineDigraph_adj]; decide⟩

/-- Canonical unit-rate dispersion model on `Fin 9` realizing `symmetricNineDigraph`. -/
noncomputable def symmetricNineModel : DispersionModel (Fin 9) :=
  modelOfIrreflDigraph symmetricNineDigraph

@[simp] theorem transitionGraph_symmetricNineModel :
    symmetricNineModel.transitionGraph = symmetricNineDigraph :=
  transitionGraph_modelOfIrreflDigraph symmetricNineDigraph
    isAcyclic_symmetricNineDigraph.isLoopless

@[simp] theorem dependencyGraph_symmetricNineModel :
    symmetricNineModel.dependencyGraph = symmetricNineDigraph :=
  dependencyGraph_modelOfIrreflDigraph symmetricNineDigraph
    isAcyclic_symmetricNineDigraph.isLoopless

/-- The transition graph of `symmetricNineModel` is acyclic. -/
theorem isAcyclic_transitionGraph_symmetricNineModel :
    symmetricNineModel.transitionGraph.IsAcyclic :=
  transitionGraph_symmetricNineModel.symm ▸ isAcyclic_symmetricNineDigraph

/-- Global forward existence of solutions for `symmetricNineModel` on the open 9-simplex. -/
theorem exists_symmetricNineModel_isSolution_of_init {y₀ : Fin 9 → ℝ}
    (hpos : ∀ i : Fin 9, 0 < y₀ i) (hlt : ∀ i : Fin 9, y₀ i < 1) (hsum : ∑ i : Fin 9, y₀ i = 1) :
    ∃ y : ℝ → Fin 9 → ℝ, symmetricNineModel.IsSolution y ∧ y 0 = y₀ :=
  symmetricNineModel.exists_isSolution_of_init hpos hlt hsum

/-- Alternating layer characterization for any dispersion model `M` on `Fin 9` with acyclic
transition graph and `M.dependencyGraph = symmetricNineDigraph`: `{0, 3, 4, 5, 8}` are persistent,
while `{1, 2, 6, 7}` are vanishing and integrable on `[0, ∞)`. -/
theorem symmetricNine_complete_characterization {M : DispersionModel (Fin 9)}
    {y : ℝ → Fin 9 → ℝ} (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic)
    (hdep : M.dependencyGraph = symmetricNineDigraph) :
    M.IsDagMinus y ∧ (∀ i : Fin 9, IsPersistent y i ↔ i ∈ ({0, 3, 4, 5, 8} : Finset (Fin 9))) ∧
      (∀ i : Fin 9, IsVanishing y i ↔ i ∈ ({1, 2, 6, 7} : Finset (Fin 9))) ∧
      (∀ i ∈ ({1, 2, 6, 7} : Finset (Fin 9)), IntegrableOn (fun t ↦ y t i) (Set.Ici 0)) :=
  characterization_of_dependencyGraph_eq_acyclic hy hacyc hdep isAcyclic_symmetricNineDigraph
    (by simp only [symmetricNineDigraph_adj]; decide) (by decide)

/-- Asymptotic stability and alternating persistent/vanishing characterization for every solution
of `symmetricNineModel`. -/
theorem symmetricNineModel_complete_characterization {y : ℝ → Fin 9 → ℝ}
    (hy : symmetricNineModel.IsSolution y) :
    (∀ i : Fin 9, Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i)) ∧
      Tendsto (deriv fun t ↦ y t i) atTop (𝓝 0)) ∧ symmetricNineModel.IsDagMinus y ∧
      (∀ i : Fin 9, IsPersistent y i ↔ i ∈ ({0, 3, 4, 5, 8} : Finset (Fin 9))) ∧
      (∀ i : Fin 9, IsVanishing y i ↔ i ∈ ({1, 2, 6, 7} : Finset (Fin 9))) ∧
      (∀ i ∈ ({1, 2, 6, 7} : Finset (Fin 9)), IntegrableOn (fun t ↦ y t i) (Set.Ici 0)) := by
  have hacyc := isAcyclic_transitionGraph_symmetricNineModel
  exact ⟨fun i ↦ ⟨hy.tendsto_asymptoticLimit hacyc i, hy.tendsto_deriv_zero hacyc i⟩,
    symmetricNine_complete_characterization hy hacyc dependencyGraph_symmetricNineModel⟩

/-- Asymmetric nine-state directed acyclic graph on `Fin 9` obtained from `symmetricNineDigraph` by
deleting the directed edge `6 → 8`. -/
def asymmetricNineDigraph : Digraph (Fin 9) where
  Adj u v := (u, v) ∈ ({(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 5),
    (3, 6), (4, 6), (4, 7), (5, 7), (7, 8)} : Finset (Fin 9 × Fin 9))

@[simp, grind =] theorem asymmetricNineDigraph_adj (u v : Fin 9) :
    asymmetricNineDigraph.Adj u v ↔ (u, v) ∈ ({(0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (2, 5),
      (3, 6), (4, 6), (4, 7), (5, 7), (7, 8)} : Finset (Fin 9 × Fin 9)) := by rfl

/-- `asymmetricNineDigraph` has the exact edge set of `symmetricNineDigraph` minus `(6, 8)`. -/
theorem asymmetricNineDigraph_adj_iff_symmetricNineDigraph (u v : Fin 9) :
    asymmetricNineDigraph.Adj u v ↔ symmetricNineDigraph.Adj u v ∧ ¬ (u = 6 ∧ v = 8) := by
  simp only [asymmetricNineDigraph_adj, symmetricNineDigraph_adj]; revert u v; decide

/-- `asymmetricNineDigraph` is acyclic. -/
theorem isAcyclic_asymmetricNineDigraph : asymmetricNineDigraph.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, by simp only [asymmetricNineDigraph_adj]; decide⟩

/-- Canonical unit-rate dispersion model on `Fin 9` realizing `asymmetricNineDigraph`. -/
noncomputable def asymmetricNineModel : DispersionModel (Fin 9) :=
  modelOfIrreflDigraph asymmetricNineDigraph

@[simp] theorem transitionGraph_asymmetricNineModel :
    asymmetricNineModel.transitionGraph = asymmetricNineDigraph :=
  transitionGraph_modelOfIrreflDigraph asymmetricNineDigraph
    isAcyclic_asymmetricNineDigraph.isLoopless

@[simp] theorem dependencyGraph_asymmetricNineModel :
    asymmetricNineModel.dependencyGraph = asymmetricNineDigraph :=
  dependencyGraph_modelOfIrreflDigraph asymmetricNineDigraph
    isAcyclic_asymmetricNineDigraph.isLoopless

/-- The transition graph of `asymmetricNineModel` is acyclic. -/
theorem isAcyclic_transitionGraph_asymmetricNineModel :
    asymmetricNineModel.transitionGraph.IsAcyclic :=
  transitionGraph_asymmetricNineModel.symm ▸ isAcyclic_asymmetricNineDigraph

/-- Global forward existence of solutions for `asymmetricNineModel` on the open 9-simplex. -/
theorem exists_asymmetricNineModel_isSolution_of_init {y₀ : Fin 9 → ℝ}
    (hpos : ∀ i : Fin 9, 0 < y₀ i) (hlt : ∀ i : Fin 9, y₀ i < 1) (hsum : ∑ i : Fin 9, y₀ i = 1) :
    ∃ y : ℝ → Fin 9 → ℝ, asymmetricNineModel.IsSolution y ∧ y 0 = y₀ :=
  asymmetricNineModel.exists_isSolution_of_init hpos hlt hsum

/-- Rearranged asymptotic characterization for any dispersion model `M` on `Fin 9` with acyclic
transition graph and `M.dependencyGraph = asymmetricNineDigraph`: `{1, 5, 6, 8}` are persistent,
while `{0, 2, 3, 4, 7}` are vanishing and integrable on `[0, ∞)`. -/
theorem asymmetricNine_complete_characterization {M : DispersionModel (Fin 9)}
    {y : ℝ → Fin 9 → ℝ} (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic)
    (hdep : M.dependencyGraph = asymmetricNineDigraph) :
    M.IsDagMinus y ∧ (∀ i : Fin 9, IsPersistent y i ↔ i ∈ ({1, 5, 6, 8} : Finset (Fin 9))) ∧
      (∀ i : Fin 9, IsVanishing y i ↔ i ∈ ({0, 2, 3, 4, 7} : Finset (Fin 9))) ∧
      (∀ i ∈ ({0, 2, 3, 4, 7} : Finset (Fin 9)), IntegrableOn (fun t ↦ y t i) (Set.Ici 0)) :=
  characterization_of_dependencyGraph_eq_acyclic hy hacyc hdep isAcyclic_asymmetricNineDigraph
    (by simp only [asymmetricNineDigraph_adj]; decide) (by decide)

/-- Asymptotic stability and rearranged persistent/vanishing characterization for every solution of
`asymmetricNineModel`. -/
theorem asymmetricNineModel_complete_characterization {y : ℝ → Fin 9 → ℝ}
    (hy : asymmetricNineModel.IsSolution y) :
    (∀ i : Fin 9, Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i)) ∧
      Tendsto (deriv fun t ↦ y t i) atTop (𝓝 0)) ∧ asymmetricNineModel.IsDagMinus y ∧
      (∀ i : Fin 9, IsPersistent y i ↔ i ∈ ({1, 5, 6, 8} : Finset (Fin 9))) ∧
      (∀ i : Fin 9, IsVanishing y i ↔ i ∈ ({0, 2, 3, 4, 7} : Finset (Fin 9))) ∧
      (∀ i ∈ ({0, 2, 3, 4, 7} : Finset (Fin 9)), IntegrableOn (fun t ↦ y t i) (Set.Ici 0)) := by
  have hacyc := isAcyclic_transitionGraph_asymmetricNineModel
  exact ⟨fun i ↦ ⟨hy.tendsto_asymptoticLimit hacyc i, hy.tendsto_deriv_zero hacyc i⟩,
    asymmetricNine_complete_characterization hy hacyc dependencyGraph_asymmetricNineModel⟩

/-! ### Five-state rumor model of Chen & Wang (2020) (Section 3.2.6, Figures 4–5) -/

/-- Transition digraph on `Fin 5` (`0` = steady ignorant, `1` = radical ignorant, `2` = exposed,
`3` = spreader, `4` = stifler) with arcs `0 → 2`, `0 → 3`, `1 → 3`, `2 → 4`, and `3 → 4`. -/
def chenWangTransitionDigraph : Digraph (Fin 5) where
  Adj u v := (u, v) ∈ ({(0, 2), (0, 3), (1, 3), (2, 4), (3, 4)} : Finset (Fin 5 × Fin 5))

@[simp, grind =] theorem chenWangTransitionDigraph_adj (u v : Fin 5) :
    chenWangTransitionDigraph.Adj u v ↔
      (u, v) ∈ ({(0, 2), (0, 3), (1, 3), (2, 4), (3, 4)} : Finset (Fin 5 × Fin 5)) := by rfl

/-- `chenWangTransitionDigraph` is acyclic. -/
theorem isAcyclic_chenWangTransitionDigraph : chenWangTransitionDigraph.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, by simp only [chenWangTransitionDigraph_adj]; decide⟩

/-- Outflow dependency digraph on `Fin 5` with arcs `0 → 3`, `1 → 3`, `2 → 3`, `2 → 4`, `3 → 2`,
`3 → 3`, and `3 → 4`. -/
def chenWangDependencyDigraph : Digraph (Fin 5) where
  Adj u v := (u, v) ∈
    ({(0, 3), (1, 3), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)} : Finset (Fin 5 × Fin 5))

@[simp, grind =] theorem chenWangDependencyDigraph_adj (u v : Fin 5) :
    chenWangDependencyDigraph.Adj u v ↔ (u, v) ∈
      ({(0, 3), (1, 3), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4)} : Finset (Fin 5 × Fin 5)) := by
  rfl

/-- `chenWangDependencyDigraph` contains both `3 → 3` and `2 ↔ 3`, hence is not acyclic. -/
theorem chenWangDependencyDigraph_cycles :
    IsSelfLoop chenWangDependencyDigraph 3 ∧ chenWangDependencyDigraph.Adj 2 3 ∧
      chenWangDependencyDigraph.Adj 3 2 ∧ ¬ chenWangDependencyDigraph.IsAcyclic := by
  have h33 : chenWangDependencyDigraph.Adj 3 3 := by rw [chenWangDependencyDigraph_adj]; decide
  exact ⟨isSelfLoop_iff.mpr h33, by rw [chenWangDependencyDigraph_adj]; decide,
    by rw [chenWangDependencyDigraph_adj]; decide, fun hacyc ↦ hacyc 3 (.single h33)⟩

/-- Modified acyclic dependency digraph on `Fin 5` obtained by deleting the cycle arcs `2 → 3`,
`3 → 2`, and `3 → 3`, retaining `0 → 3`, `1 → 3`, `2 → 4`, and `3 → 4`. -/
def chenWangModifiedDigraph : Digraph (Fin 5) where
  Adj u v := (u, v) ∈ ({(0, 3), (1, 3), (2, 4), (3, 4)} : Finset (Fin 5 × Fin 5))

@[simp, grind =] theorem chenWangModifiedDigraph_adj (u v : Fin 5) :
    chenWangModifiedDigraph.Adj u v ↔
      (u, v) ∈ ({(0, 3), (1, 3), (2, 4), (3, 4)} : Finset (Fin 5 × Fin 5)) := by rfl

/-- `chenWangModifiedDigraph` is acyclic. -/
theorem isAcyclic_chenWangModifiedDigraph : chenWangModifiedDigraph.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, by simp only [chenWangModifiedDigraph_adj]; decide⟩

/-- Concrete five-state rumor dispersion model on `Fin 5` realizing `chenWangTransitionDigraph` and
`chenWangDependencyDigraph` with unit positive interaction rates. -/
def chenWangModel : DispersionModel (Fin 5) :=
  DispersionModel.ofOffDiag
    (fun v u m ↦ if (v, u, m) ∈ ({(2, 0, 3), (3, 0, 3), (3, 1, 3), (4, 2, 3), (4, 2, 4),
        (4, 3, 2), (4, 3, 3), (4, 3, 4)} : Finset (Fin 5 × Fin 5 × Fin 5)) then 1 else 0)
    fun _ _ _ _ ↦ by split_ifs <;> norm_num

@[simp] theorem transitionGraph_chenWangModel :
    chenWangModel.transitionGraph = chenWangTransitionDigraph := by
  ext u v; rw [DispersionModel.transitionGraph_adj, chenWangTransitionDigraph_adj]
  dsimp [chenWangModel]; by_cases huv : u = v
  · subst huv; fin_cases u <;> simp
  · simp only [DispersionModel.ofOffDiag_rate_of_ne _ _ _ (Ne.symm huv), Fin.exists_fin_succ,
      Fin.exists_fin_zero]
    fin_cases u <;> fin_cases v <;> simp at huv ⊢

@[simp] theorem dependencyGraph_chenWangModel :
    chenWangModel.dependencyGraph = chenWangDependencyDigraph := by
  ext u m; rw [DispersionModel.dependencyGraph_adj, chenWangModel.diag_rate_pos_iff,
    chenWangDependencyDigraph_adj]
  dsimp [chenWangModel]; simp only [Fin.exists_fin_succ, Fin.exists_fin_zero]
  fin_cases u <;> fin_cases m <;> simp

/-- Global forward existence of solutions for `chenWangModel` on the open 5-simplex. -/
theorem exists_chenWangModel_isSolution_of_init {y₀ : Fin 5 → ℝ}
    (hpos : ∀ i : Fin 5, 0 < y₀ i) (hlt : ∀ i : Fin 5, y₀ i < 1) (hsum : ∑ i : Fin 5, y₀ i = 1) :
    ∃ y : ℝ → Fin 5 → ℝ, chenWangModel.IsSolution y ∧ y 0 = y₀ :=
  chenWangModel.exists_isSolution_of_init hpos hlt hsum

/-- For any dispersion model `M` on `Fin 5` with `M.dependencyGraph = chenWangDependencyDigraph`,
sink-based dependency edge removal produces `chenWangModifiedDigraph`. -/
theorem sinkReducedDependencyGraph_eq_chenWangModifiedDigraph
    {M : DispersionModel (Fin 5)} (hdep : M.dependencyGraph = chenWangDependencyDigraph) :
    M.sinkReducedDependencyGraph = chenWangModifiedDigraph := by
  ext u v; simp only [DispersionModel.sinkReducedDependencyGraph_adj, hdep, Digraph.isSink_iff,
    chenWangDependencyDigraph_adj, chenWangModifiedDigraph_adj]; revert u v; decide

/-- For any dispersion model `M` on `Fin 5` with `M.transitionGraph = chenWangTransitionDigraph` and
`M.dependencyGraph = chenWangDependencyDigraph`, every solution `y` satisfies `M.IsDagMinus y`. -/
theorem isDagMinus_of_chenWangGraphs {M : DispersionModel (Fin 5)} {y : ℝ → Fin 5 → ℝ}
    (hy : M.IsSolution y) (htrans : M.transitionGraph = chenWangTransitionDigraph)
    (hdep : M.dependencyGraph = chenWangDependencyDigraph) : M.IsDagMinus y := by
  have hsink : M.sinkReducedDependencyGraph.IsAcyclic :=
    (sinkReducedDependencyGraph_eq_chenWangModifiedDigraph hdep).symm ▸
      isAcyclic_chenWangModifiedDigraph
  exact hy.isDagMinus_of_isAcyclic_induce_not_adj_isSink
    (htrans.symm ▸ isAcyclic_chenWangTransitionDigraph)
    (M.isAcyclic_sinkReducedDependencyGraph_iff.mp hsink)

/-- Asymptotic stability for any dispersion model `M` on `Fin 5` with transition graph
`chenWangTransitionDigraph`. -/
theorem chenWang_asymptotic_stability {M : DispersionModel (Fin 5)} {y : ℝ → Fin 5 → ℝ}
    (hy : M.IsSolution y) (htrans : M.transitionGraph = chenWangTransitionDigraph) (i : Fin 5) :
    asymptoticLimit y i ∈ Set.Icc 0 1 ∧
      Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i)) ∧
      Tendsto (deriv fun t ↦ y t i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ M.netFlow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ M.outflow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ M.inflow (y t) i) atTop (𝓝 0) :=
  hy.asymptotic_stability (htrans.symm ▸ isAcyclic_chenWangTransitionDigraph) i

/-- Equivalent acyclic-dependency-graph dispersion model `M'` for any five-state rumor model `M`
realizing `chenWangTransitionDigraph` and `chenWangDependencyDigraph`. -/
theorem exists_chenWang_equivalent_dag_model {M : DispersionModel (Fin 5)} {y : ℝ → Fin 5 → ℝ}
    (hy : M.IsSolution y) (htrans : M.transitionGraph = chenWangTransitionDigraph)
    (hdep : M.dependencyGraph = chenWangDependencyDigraph) :
    ∃ M' : DispersionModel (Fin 5), M'.transitionGraph = chenWangTransitionDigraph ∧
      M'.dependencyGraph = chenWangModifiedDigraph ∧ M'.dependencyGraph.IsAcyclic ∧
      ∀ (y' : ℝ → Fin 5 → ℝ), M'.IsSolution y' →
        (∀ i : Fin 5, IsPersistent y' i ↔ IsPersistent y i) ∧
          (∀ i : Fin 5, IsVanishing y' i ↔ IsVanishing y i) := by
  have hacyc : M.transitionGraph.IsAcyclic := htrans.symm ▸ isAcyclic_chenWangTransitionDigraph
  have hsink_eq := sinkReducedDependencyGraph_eq_chenWangModifiedDigraph hdep
  have hsink_acyc : M.sinkReducedDependencyGraph.IsAcyclic :=
    hsink_eq.symm ▸ isAcyclic_chenWangModifiedDigraph
  obtain ⟨M', htr', hdep', hacyc', heq⟩ := hy.exists_equivalent_dag_model_of_acyclic_subdigraph
    hacyc M.sinkReducedDependencyGraph_le hsink_acyc
    (fun u hu ↦ (M.isSink_sinkReducedDependencyGraph_iff u).mp hu)
    (hy.isPersistent_iff_forall_sinkReducedDependencyGraph_adj_isVanishing hacyc hsink_acyc)
  exact ⟨M', htr'.trans htrans, hdep'.trans hsink_eq, hacyc', heq⟩

/-- Complete asymptotic characterization for any dispersion model `M` on `Fin 5` having transition
graph `chenWangTransitionDigraph` and dependency graph `chenWangDependencyDigraph`: states `0`, `1`,
and `4` are persistent, while states `2` and `3` are vanishing and integrable on `[0, ∞)`. -/
theorem chenWang_complete_characterization {M : DispersionModel (Fin 5)} {y : ℝ → Fin 5 → ℝ}
    (hy : M.IsSolution y) (htrans : M.transitionGraph = chenWangTransitionDigraph)
    (hdep : M.dependencyGraph = chenWangDependencyDigraph) :
    M.IsDagMinus y ∧ (∀ i : Fin 5, IsPersistent y i ↔ i ∈ ({0, 1, 4} : Finset (Fin 5))) ∧
      (∀ i : Fin 5, IsVanishing y i ↔ i ∈ ({2, 3} : Finset (Fin 5))) ∧
      (∀ i ∈ ({2, 3} : Finset (Fin 5)), IntegrableOn (fun t ↦ y t i) (Set.Ici 0)) := by
  have hacyc : M.transitionGraph.IsAcyclic := htrans.symm ▸ isAcyclic_chenWangTransitionDigraph
  have hdagm := isDagMinus_of_chenWangGraphs hy htrans hdep
  have hsink_eq := sinkReducedDependencyGraph_eq_chenWangModifiedDigraph hdep
  have hrec := hy.isPersistent_iff_forall_sinkReducedDependencyGraph_adj_isVanishing hacyc
    (hsink_eq.symm ▸ isAcyclic_chenWangModifiedDigraph)
  rw [hsink_eq] at hrec
  have hchar := characterization_of_acyclic_digraph_finset (P := {0, 1, 4}) (V_set := {2, 3})
    hy hacyc isAcyclic_chenWangModifiedDigraph hrec
    (by simp only [chenWangModifiedDigraph_adj]; decide) (by decide)
  exact ⟨hdagm, hchar.1, hchar.2,
    fun i hi ↦ hy.integrableOn_of_isVanishing hacyc hdagm ((hchar.2 i).mpr hi)⟩

/-- Asymptotic stability and complete asymptotic characterization instantiated on every solution of
`chenWangModel`. -/
theorem chenWangModel_complete_characterization {y : ℝ → Fin 5 → ℝ}
    (hy : chenWangModel.IsSolution y) :
    (∀ i : Fin 5, Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i)) ∧
      Tendsto (deriv fun t ↦ y t i) atTop (𝓝 0)) ∧ chenWangModel.IsDagMinus y ∧
      (∀ i : Fin 5, IsPersistent y i ↔ i ∈ ({0, 1, 4} : Finset (Fin 5))) ∧
      (∀ i : Fin 5, IsVanishing y i ↔ i ∈ ({2, 3} : Finset (Fin 5))) ∧
      (∀ i ∈ ({2, 3} : Finset (Fin 5)), IntegrableOn (fun t ↦ y t i) (Set.Ici 0)) :=
  ⟨fun i ↦ ⟨(chenWang_asymptotic_stability hy transitionGraph_chenWangModel i).2.1,
      (chenWang_asymptotic_stability hy transitionGraph_chenWangModel i).2.2.1⟩,
    chenWang_complete_characterization hy transitionGraph_chenWangModel
      dependencyGraph_chenWangModel⟩

end Papers.arxiv_2511_02437

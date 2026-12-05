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

public import PaperLib.Combinatorics.Digraph.TensorProduct
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2505_01757.Connectivity
public import Papers.arxiv_2505_01757.LinObservability
public import Papers.arxiv_2505_01757.StructuralObservability
public import Papers.arxiv_2505_01757.EstimatorDesign
public import Papers.arxiv_2505_01757.KroneckerObservability

import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Resilient Distributed Estimator Properties and Refutations (`arXiv:2505.01757v1`)

This module formalizes the link-failure and node-failure resilience properties and Case-2
closed-loop refutations of Section 3.1–3.2 of `arXiv:2505.01757v1`:

* **Assumption 1** (`\label{ass_ql}`, `link-rev3.tex:333-335`) & sound topological, structural, and
  generic Kalman link-failure survival (`linkFailure_preserves_tensorProd_structuralObservability`,
  `linkFailure_preserves_metropolis_influenceDigraph_structuralObservability`): under
  `q`-link-connectivity of `𝒢`, deleting any `F` of at most `q` links preserves strong connectivity
  of `𝒢`, Kronecker structural observability, and generic Kalman observability of `(W ⊗ₖ A,
  sharedMeasurementMatrix C_loc)` (including
  `influenceDigraph (metropolisHastingsMatrix (deleteArcs 𝒢 F) ⊗ₖ A)`).
* **Assumption 2** (`\label{ass_qn}`, `link-rev3.tex:349-355`), Algorithm 2 noiseless recurrence and
  Schur convergence (`algorithm_two_noiseless_error_pow`,
  `algorithm_two_noiseless_tendsto_zero_of_isSchurStable`), and sound topological, structural, and
  generic Kalman node-failure survival (`nodeFailure_centralized_outputConnected`,
  `nodeFailure_centralized_structuralObservability`,
  `nodeFailure_preserves_tensorProd_structuralObservability`,
  `nodeFailure_preserves_metropolis_influenceDigraph_structuralObservability`): deleting any `R` of
  at most `q` sensors preserves centralized `(A, C)` structural observability and distributed
  Kronecker structural and generic Kalman observability (including
  `influenceDigraph (metropolisHastingsMatrix (𝒢.induce (R : Set m)ᶜ) ⊗ₖ A)`).
* **Case-2 Refutation of Closed-Loop Stabilizability in Theorems 1 & 2 / Algorithm 2**
  (`resilient_mh_assumption_one_two_not_schurStabilizable`, `resilient_mh_C4_obs_equivalent`,
  `link-rev3.tex:273-278, 338-344, 358-384`): because Theorems 1 and 2 rely on the refuted Lemma
  2 for closed-loop Schur stabilizability, full closed-loop Theorems 1 and 2 are
  omitted and jointly refuted on `C₄` with Footnote 2 Metropolis–Hastings weights,
  `AssumptionOne 𝒢 1`, `AssumptionTwo 𝒢 (influenceDigraph A) O_loc 1`, and strict Definition-2
  observational equivalence on `(0, 2)` and `(1, 3)`.
-/

public section

namespace Papers.arxiv_2505_01757

open Filter Matrix Relation
open scoped Kronecker Topology

variable {m n : Type*}

section LinkFailureResilience

/-- **Assumption 1 (`\label{ass_ql}`, `link-rev3.tex:333-335`)**: The sensor network `𝒢` is
`q`-link-connected. -/
def AssumptionOne (𝒢 : Digraph m) (q : ℕ) : Prop :=
  IsQLinkConnected 𝒢 q

lemma assumptionOne_def (𝒢 : Digraph m) (q : ℕ) :
    AssumptionOne 𝒢 q = IsQLinkConnected 𝒢 q := by
  rw [AssumptionOne]

@[simp]
theorem assumptionOne_iff {𝒢 : Digraph m} {q : ℕ} :
    AssumptionOne 𝒢 q ↔ IsQLinkConnected 𝒢 q := by
  rw [assumptionOne_def]

/-- In any strongly connected digraph `𝒢` on a nontrivial vertex type `m`, every vertex `i` has at
least one outgoing arc. -/
theorem exists_adj_of_isStronglyConnected [Nontrivial m] {𝒢 : Digraph m}
    (h : 𝒢.IsStronglyConnected) (i : m) : ∃ j : m, 𝒢.Adj i j := by
  obtain ⟨w, hw⟩ := exists_ne i
  have haux : ∀ u : m, ReflTransGen 𝒢.Adj u w → u ≠ w → ∃ j : m, 𝒢.Adj u j := by
    intro u huw
    refine ReflTransGen.head_induction_on huw (fun hne ↦ (hne rfl).elim) ?_
    intro a b hab _ _ _
    exact ⟨b, hab⟩
  exact haux i (h.reflTransGen i w) hw.symm

/-- Adding self-loops `Digraph.diagDigraph m` to any sensor digraph `𝒢` yields a structurally
full-rank digraph while preserving strong connectivity. -/
theorem isStructurallyFullRank_sup_diagDigraph (𝒢 : Digraph m) :
    IsStructurallyFullRank (𝒢 ⊔ Digraph.diagDigraph m) :=
  isStructurallyFullRank_of_isReflexive
    (Digraph.isReflexive_iff.mpr fun _ ↦ Or.inr rfl)

/-- **Topological, Structural, and Generic Kalman Observability Survival under Link Failures
(`link-rev3.tex:338-344`)**: This captures the sound graph-theoretic and generic observability
content of Theorem 1 under Assumption 1 (`AssumptionOne 𝒢 q`): removing any set `F` of up to `q`
communication links preserves strong connectivity of `𝒢`, output connectivity of
`(deleteArcs 𝒢 F).tensorProd 𝒜`, Kronecker structural observability with sensor self-loops, and
existence of nonsingular supported realizations `(W, A)` making `(W ⊗ₖ A, sharedMeasurementMatrix
C_loc)` genuinely Kalman observable. Closed-loop Schur stabilizability of Equation (9) is NOT
claimed here and is refuted in `resilient_mh_assumption_one_two_not_schurStabilizable`. -/
theorem linkFailure_preserves_tensorProd_structuralObservability
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Nontrivial m]
    {p : Type*} [Fintype p]
    {𝒢 : Digraph m} {𝒜 : Digraph n} (C_loc : m → Matrix p n ℝ) {q : ℕ}
    (hass : AssumptionOne 𝒢 q) (hA_refl : 𝒜.IsReflexive)
    (hparent : ∀ S : 𝒜.SCC, IsParentSCC 𝒜 S →
      (S.carrier ∩ activeMeasuredStates (fun i ↦ sensedVertices (C_loc i)) Set.univ).Nonempty)
    (F : Finset (m × m)) (hF : F.card ≤ q) :
    (deleteArcs 𝒢 F).IsStronglyConnected ∧
      IsOutputConnected ((deleteArcs 𝒢 F).tensorProd 𝒜)
        (distributedMeasuredStates fun i ↦ sensedVertices (C_loc i)) ∧
      IsStructurallyObservable
        ((deleteArcs 𝒢 F ⊔ Digraph.diagDigraph m).tensorProd 𝒜)
        (sharedMeasurementMatrix C_loc) ∧
      ∃ (W : Matrix m m ℝ) (A : Matrix n n ℝ),
        IsSupportedOnDigraph (deleteArcs 𝒢 F ⊔ Digraph.diagDigraph m) W ∧ W.det ≠ 0 ∧
          IsSupportedOnDigraph 𝒜 A ∧ A.det ≠ 0 ∧
          Matrix.IsObservable (W ⊗ₖ A) (sharedMeasurementMatrix C_loc) := by
  rw [assumptionOne_iff, isQLinkConnected_iff] at hass
  have hsc : (deleteArcs 𝒢 F).IsStronglyConnected := hass F hF
  have hout : ∀ i : m, ∃ j : m, (deleteArcs 𝒢 F).Adj i j :=
    exists_adj_of_isStronglyConnected hsc
  have hA_obs : IsOutputConnected 𝒜
      (activeMeasuredStates (fun i ↦ sensedVertices (C_loc i)) Set.univ) :=
    isOutputConnected_iff_forall_isParentSCC.mpr hparent
  have hkr_out :
      IsOutputConnected ((deleteArcs 𝒢 F).tensorProd 𝒜)
        (distributedMeasuredStates fun i ↦ sensedVertices (C_loc i)) :=
    isOutputConnected_tensorProd hsc hout hA_refl hA_obs
  have hsc_self : (deleteArcs 𝒢 F ⊔ Digraph.diagDigraph m).IsStronglyConnected :=
    hsc.mono le_sup_left
  have hfull_self : IsStructurallyFullRank (deleteArcs 𝒢 F ⊔ Digraph.diagDigraph m) :=
    isStructurallyFullRank_sup_diagDigraph (deleteArcs 𝒢 F)
  have hkr_obs :
      IsStructurallyObservable
        ((deleteArcs 𝒢 F ⊔ Digraph.diagDigraph m).tensorProd 𝒜)
        (sharedMeasurementMatrix C_loc) :=
    lemma_two_kronecker_structurallyObservable hsc_self hfull_self hA_refl hparent
  have hkr_gen :=
    lemma_two_kronecker_generic_observable hsc_self hfull_self hA_refl hparent
  exact ⟨hsc, hkr_out, hkr_obs, hkr_gen⟩

/-- **Metropolis–Hastings Kronecker Influence Digraph Structural Observability under Link
Failures (`link-rev3.tex:338-344`)**: Under `AssumptionOne 𝒢 q`, nonzero system diagonal entries
`∀ v : n, A v v ≠ 0`, and parent-SCC measurement coverage of `influenceDigraph A`, deleting any
set `F` of at most `q` links and forming the Metropolis–Hastings consensus matrix
`W := metropolisHastingsMatrix (deleteArcs 𝒢 F)` yields a structurally observable Kronecker
influence digraph `influenceDigraph (W ⊗ₖ A)` with respect to `sharedMeasurementMatrix C_loc`. -/
theorem linkFailure_preserves_metropolis_influenceDigraph_structuralObservability
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {p : Type*} [Fintype p]
    {𝒢 : Digraph m} {A : Matrix n n ℝ} {C_loc : m → Matrix p n ℝ} {q : ℕ}
    (hass : AssumptionOne 𝒢 q) (hA_diag : ∀ v : n, A v v ≠ 0)
    (hparent : ∀ S : (influenceDigraph A).SCC, IsParentSCC (influenceDigraph A) S →
      (S.carrier ∩ activeMeasuredStates (fun i ↦ sensedVertices (C_loc i)) Set.univ).Nonempty)
    (F : Finset (m × m)) (hF : F.card ≤ q) :
    let 𝒢' := deleteArcs 𝒢 F
    let W := metropolisHastingsMatrix 𝒢'
    IsStructurallyObservable (influenceDigraph (W ⊗ₖ A)) (sharedMeasurementMatrix C_loc) := by
  intro 𝒢' W
  rw [assumptionOne_iff, isQLinkConnected_iff] at hass
  have hsc : 𝒢'.IsStronglyConnected := hass F hF
  have hW_inf : influenceDigraph W = (𝒢' ⊔ Digraph.diagDigraph m).reverse :=
    influenceDigraph_metropolisHastingsMatrix 𝒢'
  have hW_sc : (influenceDigraph W).IsStronglyConnected := by
    rw [hW_inf, Digraph.isStronglyConnected_reverse_iff]
    exact hsc.mono le_sup_left
  have hW_full : IsStructurallyFullRank (influenceDigraph W) :=
    isStructurallyFullRank_of_isReflexive (Digraph.isReflexive_iff.mpr fun i ↦ by
      rw [hW_inf, Digraph.reverse_adj, Digraph.sup_adj, Digraph.diagDigraph_adj]
      exact Or.inr rfl)
  have hA_refl : (influenceDigraph A).IsReflexive :=
    Digraph.isReflexive_iff.mpr fun v ↦ (influenceDigraph_adj A v v).mpr (hA_diag v)
  rw [influenceDigraph_kronecker]
  exact lemma_two_kronecker_structurallyObservable hW_sc hW_full hA_refl hparent

end LinkFailureResilience

section NodeFailureResilience

/-- Restriction of local measurement sets `O_loc : m → Set n` to the surviving sensor subtype
`U : Set m`. -/
def survivingSensorSets (O_loc : m → Set n) (U : Set m) : U → Set n :=
  fun i ↦ O_loc i.1

lemma survivingSensorSets_def (O_loc : m → Set n) (U : Set m) :
    survivingSensorSets O_loc U = fun i ↦ O_loc i.1 := by
  unfold survivingSensorSets; rfl

@[simp]
theorem survivingSensorSets_apply (O_loc : m → Set n) (U : Set m) (i : U) :
    survivingSensorSets O_loc U i = O_loc i.1 := by
  rw [survivingSensorSets_def]

@[simp]
theorem activeMeasuredStates_survivingSensorSets_univ (O_loc : m → Set n) (U : Set m) :
    activeMeasuredStates (survivingSensorSets O_loc U) Set.univ = activeMeasuredStates O_loc U := by
  ext v
  simp [mem_activeMeasuredStates_iff, survivingSensorSets]

variable [Fintype m]

/-- The finite set of sensors `i : m` whose local measurement set `O_loc i` intersects a state set
`C : Set n` (used to count how many sensors observe a given parent SCC of `𝒜`,
`link-rev3.tex:347-355`). -/
noncomputable def observingSensors (O_loc : m → Set n) (C : Set n) : Finset m := by
  classical
  exact Finset.univ.filter fun i ↦ (C ∩ O_loc i).Nonempty

lemma observingSensors_def (O_loc : m → Set n) (C : Set n)
    [DecidablePred fun i : m ↦ (C ∩ O_loc i).Nonempty] :
    observingSensors O_loc C = Finset.univ.filter fun i ↦ (C ∩ O_loc i).Nonempty := by
  ext i
  simp [observingSensors]

@[simp]
theorem mem_observingSensors_iff (O_loc : m → Set n) (C : Set n) (i : m) :
    i ∈ observingSensors O_loc C ↔ (C ∩ O_loc i).Nonempty := by
  classical
  simp [observingSensors]

/-- **Assumption 2 (`\label{ass_qn}`, `link-rev3.tex:349-355`)**:
(i) The sensor network includes at least `q + 1` sensor measurements from every parent SCC in `𝒜`;
(ii) The sensor network `𝒢` is `q`-node-connected. -/
def AssumptionTwo (𝒢 : Digraph m) (𝒜 : Digraph n) (O_loc : m → Set n) (q : ℕ) : Prop :=
  (∀ S : 𝒜.SCC, IsParentSCC 𝒜 S → q + 1 ≤ (observingSensors O_loc S.carrier).card) ∧
    IsQNodeConnected 𝒢 q

lemma assumptionTwo_def (𝒢 : Digraph m) (𝒜 : Digraph n) (O_loc : m → Set n) (q : ℕ) :
    AssumptionTwo 𝒢 𝒜 O_loc q =
      ((∀ S : 𝒜.SCC, IsParentSCC 𝒜 S → q + 1 ≤ (observingSensors O_loc S.carrier).card) ∧
        IsQNodeConnected 𝒢 q) := by
  rw [AssumptionTwo]

@[simp]
theorem assumptionTwo_iff {𝒢 : Digraph m} {𝒜 : Digraph n} {O_loc : m → Set n} {q : ℕ} :
    AssumptionTwo 𝒢 𝒜 O_loc q ↔
      (∀ S : 𝒜.SCC, IsParentSCC 𝒜 S → q + 1 ≤ (observingSensors O_loc S.carrier).card) ∧
        IsQNodeConnected 𝒢 q := by
  rw [assumptionTwo_def]

/-- **Pigeonhole Survival Lemma for Assumption 2(i) (`link-rev3.tex:382-383`)**: If at least `q + 1`
sensors observe a parent SCC `S` and at most `q` sensors `R` are removed, at least one surviving
sensor `i ∉ R` still observes `S`. -/
theorem exists_surviving_sensor_of_card_le {O_loc : m → Set n} {C : Set n} {q : ℕ}
    (hobs : q + 1 ≤ (observingSensors O_loc C).card) {R : Finset m} (hR : R.card ≤ q) :
    ∃ i ∈ (R : Set m)ᶜ, (C ∩ O_loc i).Nonempty := by
  classical
  have hpos : 0 < (observingSensors O_loc C \ R).card := by
    have hle := Finset.le_card_sdiff R (observingSensors O_loc C)
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff, mem_observingSensors_iff] at hi
  exact ⟨i, hi.2, hi.1⟩

/-- **Centralized Output-Connectivity Survival (`link-rev3.tex:381-383`)**: Under Assumption 2(i)
for a family of local measurement sets `O_loc : m → Set n`, removing any set `R` of at most `q`
sensor nodes preserves output connectivity `IsOutputConnected 𝒜 (activeMeasuredStates O_loc Rᶜ)`.
-/
theorem nodeFailure_centralized_outputConnected [Finite n] {𝒜 : Digraph n}
    {O_loc : m → Set n} {q : ℕ}
    (hparent : ∀ S : 𝒜.SCC, IsParentSCC 𝒜 S → q + 1 ≤ (observingSensors O_loc S.carrier).card)
    (R : Finset m) (hR : R.card ≤ q) :
    IsOutputConnected 𝒜 (activeMeasuredStates O_loc (R : Set m)ᶜ) := by
  rw [isOutputConnected_iff_forall_isParentSCC]
  intro S hS
  obtain ⟨i, hiR, w, hwS, hwi⟩ :=
    exists_surviving_sensor_of_card_le (hparent S hS) hR
  exact ⟨w, hwS, mem_activeMeasuredStates_iff _ _ _ |>.mpr ⟨i, hiR, hwi⟩⟩

/-- **Centralized `(A, C)` Structural Observability Survival (`link-rev3.tex:381-383`)**: Under
Assumption 2(i), for any structurally full-rank system digraph `𝒜` on a finite state space `n`,
removing any set `R` of at most `q` sensor nodes preserves centralized structural observability
`IsStructurallyObservable 𝒜 (restrictSensors C (R : Set m)ᶜ)`. -/
theorem nodeFailure_centralized_structuralObservability [Fintype n] [DecidableEq n]
    {𝒜 : Digraph n} (hfull : IsStructurallyFullRank 𝒜) {C : Matrix m n ℝ} {q : ℕ}
    (hparent : ∀ S : 𝒜.SCC, IsParentSCC 𝒜 S →
      q + 1 ≤ (observingSensors (sensorRowSensed C) S.carrier).card)
    (R : Finset m) (hR : R.card ≤ q) :
    IsStructurallyObservable 𝒜 (restrictSensors C (R : Set m)ᶜ) := by
  rw [isStructurallyObservable_iff_isOutputConnected hfull, sensedVertices_restrictSensors]
  exact nodeFailure_centralized_outputConnected hparent R hR

private lemma sensedVertices_concatOutputMatrix {U p n : Type*} (C_sub : U → Matrix p n ℝ) :
    sensedVertices (concatOutputMatrix C_sub) =
      activeMeasuredStates (fun i : U ↦ sensedVertices (C_sub i)) Set.univ := by
  ext v
  simp only [mem_sensedVertices_iff, concatOutputMatrix_apply, mem_activeMeasuredStates_iff,
    Set.mem_univ, true_and, Prod.exists]

/-- **Topological, Structural, and Generic Kalman Observability Survival under Node Failures
(`link-rev3.tex:378-384`)**: This captures the sound graph-theoretic and generic observability
content of Theorem 2 under Assumption 2 (`AssumptionTwo 𝒢 𝒜 (fun i ↦ sensedVertices (C_loc i))
q`): removing any set `R` of up to `q` sensor nodes preserves a nonempty surviving sensor set,
centralized structural observability, strong connectivity of the induced surviving sensor digraph,
Kronecker structural observability with local self-loops, and existence of nonsingular supported
realizations `(W, A)` making `(W ⊗ₖ A, sharedMeasurementMatrix (fun i : (R : Set m)ᶜ ↦ C_loc
i.1))` genuinely Kalman observable. Closed-loop Schur stabilizability of Equation (9) is NOT
claimed here and is refuted in `resilient_mh_assumption_one_two_not_schurStabilizable`. -/
theorem nodeFailure_preserves_tensorProd_structuralObservability
    [Fintype n] [DecidableEq n] [DecidableEq m] {p : Type*} [Fintype p]
    {𝒢 : Digraph m} {𝒜 : Digraph n} (C_loc : m → Matrix p n ℝ) {q : ℕ}
    (hass : AssumptionTwo 𝒢 𝒜 (fun i ↦ sensedVertices (C_loc i)) q)
    (hA_refl : 𝒜.IsReflexive) (R : Finset m) (hR : R.card ≤ q) :
    Nonempty ((R : Set m)ᶜ : Set m) ∧
      IsStructurallyObservable 𝒜
        (concatOutputMatrix (fun i : ((R : Set m)ᶜ : Set m) ↦ C_loc i.1)) ∧
      (𝒢.induce (R : Set m)ᶜ).IsStronglyConnected ∧
      IsStructurallyObservable
        ((𝒢.induce (R : Set m)ᶜ ⊔
          Digraph.diagDigraph ((R : Set m)ᶜ : Set m)).tensorProd 𝒜)
        (sharedMeasurementMatrix (fun i : ((R : Set m)ᶜ : Set m) ↦ C_loc i.1)) ∧
      ∃ (W : Matrix ((R : Set m)ᶜ : Set m) ((R : Set m)ᶜ : Set m) ℝ) (A : Matrix n n ℝ),
        IsSupportedOnDigraph
          (𝒢.induce (R : Set m)ᶜ ⊔ Digraph.diagDigraph ((R : Set m)ᶜ : Set m)) W ∧
          W.det ≠ 0 ∧ IsSupportedOnDigraph 𝒜 A ∧ A.det ≠ 0 ∧
          Matrix.IsObservable (W ⊗ₖ A)
            (sharedMeasurementMatrix (fun i : ((R : Set m)ᶜ : Set m) ↦ C_loc i.1)) := by
  classical
  rw [assumptionTwo_iff] at hass
  have hne : Nonempty ((R : Set m)ᶜ : Set m) := nonempty_compl_of_card_le hass.2.card_lt hR
  have hA_full : IsStructurallyFullRank 𝒜 := isStructurallyFullRank_of_isReflexive hA_refl
  have hcent_out :
      IsOutputConnected 𝒜
        (activeMeasuredStates (fun i ↦ sensedVertices (C_loc i)) (R : Set m)ᶜ) :=
    nodeFailure_centralized_outputConnected hass.1 R hR
  have hparent_surv :
      ∀ S : 𝒜.SCC, IsParentSCC 𝒜 S →
        (S.carrier ∩
          activeMeasuredStates (fun i : ((R : Set m)ᶜ : Set m) ↦ sensedVertices (C_loc i.1))
            Set.univ).Nonempty := by
    have hsurv :
        activeMeasuredStates (fun i : ((R : Set m)ᶜ : Set m) ↦ sensedVertices (C_loc i.1))
            Set.univ =
          activeMeasuredStates (fun i ↦ sensedVertices (C_loc i)) (R : Set m)ᶜ :=
      activeMeasuredStates_survivingSensorSets_univ (fun i ↦ sensedVertices (C_loc i)) (R : Set m)ᶜ
    rw [hsurv]
    exact isOutputConnected_iff_forall_isParentSCC.mp hcent_out
  have hcent :
      IsStructurallyObservable 𝒜
        (concatOutputMatrix (fun i : ((R : Set m)ᶜ : Set m) ↦ C_loc i.1)) := by
    rw [isStructurallyObservable_iff_isOutputConnected hA_full, sensedVertices_concatOutputMatrix]
    exact isOutputConnected_iff_forall_isParentSCC.mpr hparent_surv
  have hsc : (𝒢.induce (R : Set m)ᶜ).IsStronglyConnected :=
    hass.2.isStronglyConnected_induce hR
  have hsc_self :
      (𝒢.induce (R : Set m)ᶜ ⊔
        Digraph.diagDigraph ((R : Set m)ᶜ : Set m)).IsStronglyConnected :=
    hsc.mono le_sup_left
  have hfull_self :
      IsStructurallyFullRank
        (𝒢.induce (R : Set m)ᶜ ⊔ Digraph.diagDigraph ((R : Set m)ᶜ : Set m)) :=
    isStructurallyFullRank_sup_diagDigraph (𝒢.induce (R : Set m)ᶜ)
  have hdist :
      IsStructurallyObservable
        ((𝒢.induce (R : Set m)ᶜ ⊔
          Digraph.diagDigraph ((R : Set m)ᶜ : Set m)).tensorProd 𝒜)
        (sharedMeasurementMatrix (fun i : ((R : Set m)ᶜ : Set m) ↦ C_loc i.1)) :=
    lemma_two_kronecker_structurallyObservable hsc_self hfull_self hA_refl hparent_surv
  have hgen :=
    lemma_two_kronecker_generic_observable hsc_self hfull_self hA_refl hparent_surv
  exact ⟨hne, hcent, hsc, hdist, hgen⟩

/-- **Metropolis–Hastings Kronecker Influence Digraph Structural Observability under Node
Failures (`link-rev3.tex:378-384`)**: under `AssumptionTwo 𝒢 (influenceDigraph A) (fun i ↦
sensedVertices (C_loc i)) q` and nonzero system diagonal entries `∀ v : n, A v v ≠ 0`,
removing any set `R` of at most `q` sensor nodes preserves a nonempty surviving sensor set,
centralized structural observability, and Kronecker structural observability of
`influenceDigraph (metropolisHastingsMatrix (𝒢.induce (R : Set m)ᶜ) ⊗ₖ A)`. -/
theorem nodeFailure_preserves_metropolis_influenceDigraph_structuralObservability
    [Fintype n] [DecidableEq n] [DecidableEq m] {p : Type*} [Fintype p]
    {𝒢 : Digraph m} {A : Matrix n n ℝ} {C_loc : m → Matrix p n ℝ} {q : ℕ}
    (hass : AssumptionTwo 𝒢 (influenceDigraph A) (fun i ↦ sensedVertices (C_loc i)) q)
    (hA_diag : ∀ v : n, A v v ≠ 0) (R : Finset m) (hR : R.card ≤ q) :
    let 𝒢' := 𝒢.induce (R : Set m)ᶜ
    let W := metropolisHastingsMatrix 𝒢'
    let C' : ((R : Set m)ᶜ : Set m) → Matrix p n ℝ := fun i ↦ C_loc i.1
    Nonempty ((R : Set m)ᶜ : Set m) ∧
      IsStructurallyObservable (influenceDigraph A) (concatOutputMatrix C') ∧
      IsStructurallyObservable (influenceDigraph (W ⊗ₖ A)) (sharedMeasurementMatrix C') := by
  classical
  intro 𝒢' W C'
  have hA_refl : (influenceDigraph A).IsReflexive :=
    Digraph.isReflexive_iff.mpr fun v ↦ (influenceDigraph_adj A v v).mpr (hA_diag v)
  obtain ⟨hne, hcent, hsc, -, -⟩ :=
    nodeFailure_preserves_tensorProd_structuralObservability C_loc hass hA_refl R hR
  have hW_inf :
      influenceDigraph W = (𝒢' ⊔ Digraph.diagDigraph ((R : Set m)ᶜ : Set m)).reverse :=
    influenceDigraph_metropolisHastingsMatrix 𝒢'
  have hW_sc : (influenceDigraph W).IsStronglyConnected := by
    rw [hW_inf, Digraph.isStronglyConnected_reverse_iff]
    exact hsc.mono le_sup_left
  have hW_full : IsStructurallyFullRank (influenceDigraph W) :=
    isStructurallyFullRank_of_isReflexive (Digraph.isReflexive_iff.mpr fun i ↦ by
      rw [hW_inf, Digraph.reverse_adj, Digraph.sup_adj, Digraph.diagDigraph_adj]
      exact Or.inr rfl)
  have hparent_surv :
      ∀ S : (influenceDigraph A).SCC, IsParentSCC (influenceDigraph A) S →
        (S.carrier ∩
          activeMeasuredStates (fun i : ((R : Set m)ᶜ : Set m) ↦ sensedVertices (C' i))
            Set.univ).Nonempty := by
    have hA_full : IsStructurallyFullRank (influenceDigraph A) :=
      isStructurallyFullRank_of_isReflexive hA_refl
    rw [isStructurallyObservable_iff_isOutputConnected hA_full,
      sensedVertices_concatOutputMatrix] at hcent
    exact isOutputConnected_iff_forall_isParentSCC.mp hcent
  refine ⟨hne, hcent, ?_⟩
  rw [influenceDigraph_kronecker]
  exact lemma_two_kronecker_structurallyObservable hW_sc hW_full hA_refl hparent_surv

/-- **Algorithm 2 Iteration Recurrence (`\label{alg_ac}`, `link-rev3.tex:368-372`)**:
In the noise-free regime (`ν = 0`, `ζ = 0`) with any row-stochastic consensus matrix `W`,
iterating the single time-scale update `estimatorStep W A C_loc K_loc` propagates the global error
vector strictly by powers of `errorTransitionMatrix W A C_loc K_loc`. -/
theorem algorithm_two_noiseless_error_pow [DecidableEq m] [Fintype n] [DecidableEq n]
    {p : Type*} [Fintype p] {W : Matrix m m ℝ} (hW : W ∈ rowStochastic ℝ m)
    (A : Matrix n n ℝ) (C_loc : m → Matrix p n ℝ) (K_loc : m → Matrix n n ℝ)
    (x₀ : n → ℝ) (x_hat₀ : m → n → ℝ) :
    let x := ltiStateTrajectory A x₀ (fun _ ↦ 0)
    let x_hat : ℕ → m → n → ℝ := Nat.rec x_hat₀ fun k prev ↦
      estimatorStep W A C_loc K_loc prev (fun j ↦ localMeasurement (C_loc j) (x (k + 1)) 0)
    ∀ k : ℕ,
      Function.uncurry (localError (x k) (x_hat k)) =
        (errorTransitionMatrix W A C_loc K_loc ^ k) *ᵥ
          Function.uncurry (localError x₀ x_hat₀) := by
  intro x x_hat k
  induction k with
  | zero =>
    change Function.uncurry (localError (ltiStateTrajectory A x₀ (fun _ ↦ 0) 0) x_hat₀) =
      (errorTransitionMatrix W A C_loc K_loc ^ 0) *ᵥ Function.uncurry (localError x₀ x_hat₀)
    rw [ltiStateTrajectory_zero, pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    have hx_next : x (k + 1) = ltiNextState A (x k) 0 := by
      dsimp only [x]
      rw [ltiStateTrajectory_succ, ltiNextState_def]
    have hx_hat_next :
        x_hat (k + 1) =
          estimatorStep W A C_loc K_loc (x_hat k)
            (fun j ↦ localMeasurement (C_loc j) (ltiNextState A (x k) 0) 0) := by
      rw [← hx_next]
    have hstep := global_error_dynamics_eq_nine hW A C_loc K_loc (x k) 0 (x_hat k) (fun _ ↦ 0)
    dsimp only at hstep
    have hnoise_zero :
        Function.uncurry (fun i ↦ localErrorNoise (C_loc i) (K_loc i) 0 0) = 0 := by
      ext ⟨i, v⟩
      simp
    rw [hx_next, hx_hat_next, hstep, hnoise_zero, add_zero, ih,
      Matrix.mulVec_mulVec, ← pow_succ']

/-- When the closed-loop error transition matrix `errorTransitionMatrix W A C_loc K_loc` is
Schur stable and `W ∈ rowStochastic ℝ m`, the noise-free Algorithm 2 trajectory converges to
zero error: `Function.uncurry (localError (x k) (x_hat k)) → 0` as `k → ∞`. -/
theorem algorithm_two_noiseless_tendsto_zero_of_isSchurStable
    [DecidableEq m] [Fintype n] [DecidableEq n] {p : Type*} [Fintype p]
    {W : Matrix m m ℝ} (hW : W ∈ rowStochastic ℝ m) (A : Matrix n n ℝ)
    (C_loc : m → Matrix p n ℝ) (K_loc : m → Matrix n n ℝ)
    (hstab : (errorTransitionMatrix W A C_loc K_loc).IsSchurStable)
    (x₀ : n → ℝ) (x_hat₀ : m → n → ℝ) :
    let x := ltiStateTrajectory A x₀ (fun _ ↦ 0)
    let x_hat : ℕ → m → n → ℝ := Nat.rec x_hat₀ fun k prev ↦
      estimatorStep W A C_loc K_loc prev (fun j ↦ localMeasurement (C_loc j) (x (k + 1)) 0)
    Filter.Tendsto (fun k ↦ Function.uncurry (localError (x k) (x_hat k)))
      Filter.atTop (𝓝 0) := by
  intro x x_hat
  have hpow := algorithm_two_noiseless_error_pow hW A C_loc K_loc x₀ x_hat₀
  have hM : Filter.Tendsto (fun k : ℕ ↦ errorTransitionMatrix W A C_loc K_loc ^ k)
      Filter.atTop (𝓝 0) :=
    Matrix.isSchurStable_iff.mp hstab
  have hcont : Continuous
      fun M : Matrix (m × n) (m × n) ℝ ↦ M *ᵥ Function.uncurry (localError x₀ x_hat₀) := by
    fun_prop
  have hlim := (hcont.tendsto 0).comp hM
  rw [Matrix.zero_mulVec] at hlim
  exact hlim.congr fun k ↦ (hpow k).symm

/-- Helper: `SimpleGraph.cycleGraph 4` has the explicit 4-cycle adjacency relation on `Fin 4`. -/
private lemma cycleGraph_four_adj_iff (i j : Fin 4) :
    (SimpleGraph.cycleGraph 4).toDigraph.Adj i j ↔ i - j = 1 ∨ j - i = 1 :=
  SimpleGraph.cycleGraph_adj (n := 2)

private lemma cycleFour_add_one_ne_sub_one (a b : Fin 4) (h : (a, a + 1) = (b, b - 1)) :
    False := by
  have h1 : a = b := (Prod.ext_iff.mp h).1
  have h2 : a + 1 = b - 1 := (Prod.ext_iff.mp h).2
  subst h1
  fin_cases a <;> revert h2 <;> decide

private lemma cycleFour_offdiag_iff (a b : Fin 4) :
    ((a - b = 1 ∨ b - a = 1) ∧ a ≠ b) ↔ (b = a + 1 ∨ b = a - 1) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin4_cases (r : Fin 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
  fin_cases r <;> decide

private lemma cycleFour_reflTransGen_of_step {D : Digraph (Fin 4)} {s : Fin 4}
    (hs : s = 1 ∨ s = 3) (hstep : ∀ a : Fin 4, D.Adj a (a + s)) (u v : Fin 4) :
    ReflTransGen D.Adj u v := by
  have h1 : D.Adj u (u + s) := hstep u
  have h2 : D.Adj (u + s) (u + s + s) := hstep (u + s)
  have h3 : D.Adj (u + s + s) (u + s + s + s) := hstep (u + s + s)
  have hcover : v = u ∨ v = u + s ∨ v = u + s + s ∨ v = u + s + s + s := by
    rcases hs with rfl | rfl <;> fin_cases u <;> fin_cases v <;> decide
  rcases hcover with rfl | rfl | rfl | rfl
  · exact .refl
  · exact .single h1
  · exact (ReflTransGen.single h1).tail h2
  · exact ((ReflTransGen.single h1).tail h2).tail h3

/-- Helper: `𝒢 = (SimpleGraph.cycleGraph 4).toDigraph` is `1`-link-connected
(`AssumptionOne 𝒢 1`). -/
private theorem isQLinkConnected_one_cycleFour :
    AssumptionOne (SimpleGraph.cycleGraph 4).toDigraph 1 := by
  rw [assumptionOne_iff, isQLinkConnected_iff]
  intro F hF
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  let 𝒢 := (SimpleGraph.cycleGraph 4).toDigraph
  have hcyc1 : ∀ a : Fin 4, 𝒢.Adj a (a + 1) := fun a ↦
    (cycleGraph_four_adj_iff a (a + 1)).mpr (Or.inr (add_sub_cancel_left a 1))
  have hcyc2 : ∀ a : Fin 4, 𝒢.Adj a (a - 1) := fun a ↦
    (cycleGraph_four_adj_iff a (a - 1)).mpr (Or.inl (sub_sub_cancel a 1))
  have hall_or :
      (∀ a : Fin 4, (a, a + 1) ∉ F) ∨ (∀ a : Fin 4, (a, a - 1) ∉ F) := by
    by_cases h1 : ∀ a : Fin 4, (a, a + 1) ∉ F
    · exact Or.inl h1
    · push Not at h1
      rcases h1 with ⟨a₀, ha₀⟩
      refine Or.inr fun b hb ↦ ?_
      have hne : (a₀, a₀ + 1) ≠ (b, b - 1) := fun h ↦ cycleFour_add_one_ne_sub_one a₀ b h
      have hsub : ({(a₀, a₀ + 1), (b, b - 1)} : Finset (Fin 4 × Fin 4)) ⊆ F := by
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact ha₀
        · rw [Finset.mem_singleton.mp he']
          exact hb
      have hcard : 2 ≤ F.card :=
        le_trans (by rw [Finset.card_pair hne]) (Finset.card_le_card hsub)
      omega
  rcases hall_or with hfwd | hbwd
  · exact cycleFour_reflTransGen_of_step (Or.inl rfl)
      fun a ↦ (deleteArcs_adj 𝒢 F a (a + 1)).mpr ⟨hcyc1 a, hfwd a⟩
  · exact cycleFour_reflTransGen_of_step (Or.inr rfl) fun a ↦ by
      have hsub3 : a + (3 : Fin 4) = a - 1 := by decide +revert
      rw [hsub3]
      exact (deleteArcs_adj 𝒢 F a (a - 1)).mpr ⟨hcyc2 a, hbwd a⟩

/-- Helper: `𝒢 = (SimpleGraph.cycleGraph 4).toDigraph` is `1`-node-connected. -/
private theorem isQNodeConnected_one_cycleFour :
    IsQNodeConnected (SimpleGraph.cycleGraph 4).toDigraph 1 := by
  rw [isQNodeConnected_iff]
  refine ⟨by decide, fun R hR ↦ ?_⟩
  let 𝒢 := (SimpleGraph.cycleGraph 4).toDigraph
  have hstep : ∀ x y : Fin 4, 𝒢.Adj x y → (hx : x ∉ R) → (hy : y ∉ R) →
      (𝒢.induce (R : Set (Fin 4))ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
    fun _ _ hxy _ _ ↦ Digraph.induce_adj.mpr hxy
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  by_cases hR_empty : R = ∅
  · subst hR_empty
    have hnot : ∀ a : Fin 4, a ∉ (∅ : Finset (Fin 4)) := fun _ ↦ Finset.notMem_empty _
    let D : Digraph (Fin 4) :=
      { Adj := fun a b ↦ (𝒢.induce ((∅ : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj
          ⟨a, hnot a⟩ ⟨b, hnot b⟩ }
    have hD : ∀ u v : Fin 4, ReflTransGen D.Adj u v :=
      cycleFour_reflTransGen_of_step (Or.inl rfl) fun a ↦
        hstep a (a + 1) ((cycleGraph_four_adj_iff a (a + 1)).mpr (Or.inr (add_sub_cancel_left a 1)))
          (hnot a) (hnot (a + 1))
    have hlift : ∀ u v : Fin 4, ReflTransGen D.Adj u v →
        ∀ (hu : u ∉ (∅ : Finset (Fin 4))) (hv : v ∉ (∅ : Finset (Fin 4))),
          ReflTransGen (𝒢.induce ((∅ : Finset (Fin 4)) : Set (Fin 4))ᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro u v hpath
      induction hpath with
      | refl => intro _ _; exact .refl
      | tail _ hab ih => intro hu hv; exact (ih hu _).tail hab
    exact fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ hlift u v (hD u v) hu hv
  · obtain ⟨r, hr_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hR_empty
    have hr : ∀ x ∈ R, x = r := by
      intro x hx
      by_contra hxr
      have hcard : 2 ≤ R.card :=
        le_trans (by rw [Finset.card_pair hxr]) (Finset.card_le_card (by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hx
          · rw [Finset.mem_singleton.mp hz']; exact hr_mem))
      omega
    have hnot_mem : ∀ x : Fin 4, x ≠ r → x ∉ R := fun x hxr hxR ↦ hxr (hr x hxR)
    have hwalk3 : ∀ a b c : Fin 4,
        (∀ x : Fin 4, x ∉ R → x = a ∨ x = b ∨ x = c) →
        (ha : a ∉ R) → (hb : b ∉ R) → (hc : c ∉ R) →
        𝒢.Adj a b → 𝒢.Adj b c → 𝒢.Adj c b → 𝒢.Adj b a →
        ∀ u v : {x : Fin 4 // x ∉ R},
          ReflTransGen (𝒢.induce (R : Set (Fin 4))ᶜ).Adj u v := by
      intro a b c hmem_abc ha hb hc hab hbc hcb hba ⟨u, hu⟩ ⟨v, hv⟩
      have eab := ReflTransGen.single (hstep a b hab ha hb)
      have ebc := ReflTransGen.single (hstep b c hbc hb hc)
      have ecb := ReflTransGen.single (hstep c b hcb hc hb)
      have eba := ReflTransGen.single (hstep b a hba hb ha)
      rcases hmem_abc u hu with rfl | rfl | rfl <;>
        rcases hmem_abc v hv with rfl | rfl | rfl
      · exact .refl
      · exact eab
      · exact eab.trans ebc
      · exact eba
      · exact .refl
      · exact ebc
      · exact ecb.trans eba
      · exact ecb
      · exact .refl
    have hadj_step : ∀ x y : Fin 4, y = x + 1 ∨ y = x - 1 → 𝒢.Adj x y := by
      intro x y hxy
      rw [cycleGraph_four_adj_iff]
      rcases hxy with rfl | rfl
      · exact Or.inr (add_sub_cancel_left x 1)
      · exact Or.inl (sub_sub_cancel x 1)
    have hmem_succ : ∀ x : Fin 4, x ∉ R →
        x = r + 1 ∨ x = r + 2 ∨ x = r + 3 := by
      intro x hxR
      have hxr : x ≠ r := fun h ↦ hxR (h ▸ hr_mem)
      fin_cases r <;> fin_cases x <;> first | exact (hxr rfl).elim | decide
    exact hwalk3 (r + 1) (r + 2) (r + 3) hmem_succ
      (hnot_mem _ (by fin_cases r <;> decide))
      (hnot_mem _ (by fin_cases r <;> decide))
      (hnot_mem _ (by fin_cases r <;> decide))
      (hadj_step _ _ (Or.inl (by fin_cases r <;> decide)))
      (hadj_step _ _ (Or.inl (by fin_cases r <;> decide)))
      (hadj_step _ _ (Or.inr (by fin_cases r <;> decide)))
      (hadj_step _ _ (Or.inr (by fin_cases r <;> decide)))

/-- **Case-2 Joint Refutation of Closed-Loop Stabilizability in Theorems 1 & 2 / Algorithm 2
(`link-rev3.tex:214-220, 273-278, 338-344, 358-384`)**:
On the undirected 4-cycle sensor network `𝒢 = (SimpleGraph.cycleGraph 4).toDigraph` equipped with
its exact Footnote 2 Metropolis–Hastings consensus matrix `W = metropolisHastingsMatrix 𝒢` (uniform
`1/3` weight on every closed neighborhood, symmetric and row-stochastic), full-rank diagonal plant
`A = 6 • 1` (`det A = 36 ≠ 0`, nonzero diagonals everywhere), and alternating 1-state sensor rows
`C_loc = ![!![1, 0], !![0, 1], !![1, 0], !![0, 1]]`:
- **All** standing and resilience hypotheses hold simultaneously: `AssumptionOne 𝒢 1`,
  `AssumptionTwo 𝒢 (influenceDigraph A) O_loc 1` (`q = 1`, with 2 observing sensors per parent
  SCC), row-stochasticity and symmetry of `W`,
  `W.supportDigraph = 𝒢 ⊔ diagDigraph = influenceDigraph W`, `IsUnit (W ⊗ₖ A).det`, centralized
  Kalman observability `IsObservable A (concatOutputMatrix C_loc)`, and Kronecker structural
  observability `IsStructurallyObservable ((influenceDigraph W).tensorProd (influenceDigraph A))
  (sharedMeasurementMatrix C_loc)`;
- **Yet** `(W ⊗ₖ A, sharedMeasurementMatrix C_loc)` is NOT Kalman observable (`u` supported on
  `{0, 2} × {1}` has `W *ᵥ ![1, 0, -1, 0] = (1/3) • ![1, 0, -1, 0]`, giving unobservable mode
  `(W ⊗ₖ A) *ᵥ u = 2 • u` annihilated by `D_C`), and consequently **no** unconstrained gain `K` and
  **no** block-diagonal gain `K_loc` can Schur-stabilize the closed-loop error dynamics (9). -/
theorem resilient_mh_assumption_one_two_not_schurStabilizable :
    let 𝒢 : Digraph (Fin 4) := (SimpleGraph.cycleGraph 4).toDigraph
    let W : Matrix (Fin 4) (Fin 4) ℝ := metropolisHastingsMatrix 𝒢
    let A : Matrix (Fin 2) (Fin 2) ℝ := (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let C_loc : Fin 4 → Matrix (Fin 1) (Fin 2) ℝ :=
      ![!![1, 0], !![0, 1], !![1, 0], !![0, 1]]
    let O_loc : Fin 4 → Set (Fin 2) := fun i ↦ sensedVertices (C_loc i)
    AssumptionOne 𝒢 1 ∧
      AssumptionTwo 𝒢 (influenceDigraph A) O_loc 1 ∧
      W ∈ rowStochastic ℝ (Fin 4) ∧
      W.IsSymm ∧
      W.supportDigraph = 𝒢 ⊔ Digraph.diagDigraph (Fin 4) ∧
      influenceDigraph W = 𝒢 ⊔ Digraph.diagDigraph (Fin 4) ∧
      A.det ≠ 0 ∧
      (∀ v : Fin 2, A v v ≠ 0) ∧
      IsUnit (W ⊗ₖ A).det ∧
      IsObservable A (concatOutputMatrix C_loc) ∧
      IsStructurallyObservable ((influenceDigraph W).tensorProd (influenceDigraph A))
        (sharedMeasurementMatrix C_loc) ∧
      ¬ IsObservable (W ⊗ₖ A) (sharedMeasurementMatrix C_loc) ∧
      (∀ K : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ,
        ¬ (W ⊗ₖ A - K * sharedMeasurementMatrix C_loc * (W ⊗ₖ A)).IsSchurStable) ∧
      (∀ K_loc : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ,
        ¬ (errorTransitionMatrix W A C_loc K_loc).IsSchurStable) := by
  intro 𝒢 W A C_loc O_loc
  have hass1 : AssumptionOne 𝒢 1 := isQLinkConnected_one_cycleFour
  have hqnode : IsQNodeConnected 𝒢 1 := isQNodeConnected_one_cycleFour
  have hass2_obs : ∀ S : (influenceDigraph A).SCC, IsParentSCC (influenceDigraph A) S →
      1 + 1 ≤ (observingSensors O_loc S.carrier).card := by
    intro S _
    obtain ⟨v, hv⟩ := S.carrier_nonempty
    fin_cases v
    · have hsub : ({0, 2} : Finset (Fin 4)) ⊆ observingSensors O_loc S.carrier := by
        intro i hi
        rw [mem_observingSensors_iff]
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact ⟨0, hv, mem_sensedVertices_iff.mpr ⟨0, by simp [C_loc]⟩⟩
        · rw [Finset.mem_singleton.mp hi']
          exact ⟨0, hv, mem_sensedVertices_iff.mpr ⟨0, by simp [C_loc]⟩⟩
      exact le_trans (by decide) (Finset.card_le_card hsub)
    · have hsub : ({1, 3} : Finset (Fin 4)) ⊆ observingSensors O_loc S.carrier := by
        intro i hi
        rw [mem_observingSensors_iff]
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact ⟨1, hv, mem_sensedVertices_iff.mpr ⟨0, by simp [C_loc]⟩⟩
        · rw [Finset.mem_singleton.mp hi']
          exact ⟨1, hv, mem_sensedVertices_iff.mpr ⟨0, by simp [C_loc]⟩⟩
      exact le_trans (by decide) (Finset.card_le_card hsub)
  have hass2 : AssumptionTwo 𝒢 (influenceDigraph A) O_loc 1 := by
    rw [assumptionTwo_iff]
    exact ⟨hass2_obs, hqnode⟩
  have hW_stoch : W ∈ rowStochastic ℝ (Fin 4) := metropolisHastingsMatrix_mem_rowStochastic 𝒢
  have hW_supp : W.supportDigraph = 𝒢 ⊔ Digraph.diagDigraph (Fin 4) :=
    supportDigraph_metropolisHastingsMatrix 𝒢
  have hW_eq : W = !![1 / 3, 1 / 3, 0, 1 / 3;
                      1 / 3, 1 / 3, 1 / 3, 0;
                      0, 1 / 3, 1 / 3, 1 / 3;
                      1 / 3, 0, 1 / 3, 1 / 3] := by
    let decG : DecidableRel 𝒢.Adj :=
      fun a b ↦ decidable_of_iff' (a - b = 1 ∨ b - a = 1) (cycleGraph_four_adj_iff a b)
    have hdeg : ∀ i : Fin 4, 𝒢.outDegree i = 2 := by
      intro i
      rw [@Digraph.outDegree_eq_card_filter _ _ 𝒢 decG i]
      have hfilt : @Finset.filter (Fin 4) (fun j ↦ 𝒢.Adj i j) (decG i) Finset.univ =
          {i + 1, i - 1} := by
        ext j
        rw [@Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        dsimp only [𝒢]
        rw [cycleGraph_four_adj_iff]
        rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases j with rfl | rfl | rfl | rfl <;> decide
      have hpair_ne : i + 1 ≠ i - 1 := by
        rcases fin4_cases i with rfl | rfl | rfl | rfl <;> decide
      rw [hfilt, Finset.card_pair hpair_ne]
    have hoff : ∀ i j : Fin 4,
        metropolisHastingsOffDiag 𝒢 i j =
          if j = i + 1 ∨ j = i - 1 then (1 / 3 : ℝ) else 0 := by
      intro i j
      rw [@metropolisHastingsOffDiag_def _ _ 𝒢 decG _ i j, hdeg i, hdeg j]
      dsimp only [𝒢]
      simp_rw [cycleGraph_four_adj_iff, cycleFour_offdiag_iff]
      split_ifs <;> norm_num
    ext i j
    dsimp only [W]
    rw [metropolisHastingsMatrix_apply]
    have hm1 : (-1 : Fin 4) = 3 := by decide
    simp only [hoff, Fin.sum_univ_four]
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp [hm1] <;> norm_num
  have hW_symm : W.IsSymm := by
    rw [hW_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hW_inf : influenceDigraph W = 𝒢 ⊔ Digraph.diagDigraph (Fin 4) := by
    rw [← hW_supp]
    ext i j
    rw [influenceDigraph_adj, Matrix.supportDigraph_adj, hW_symm.apply j i]
    have hnonneg : 0 ≤ W i j := (mem_rowStochastic_iff_sum.mp hW_stoch).1 i j
    have hlt_iff : W i j ≠ 0 ↔ 0 < W i j :=
      ⟨fun hne ↦ lt_of_le_of_ne hnonneg hne.symm, ne_of_gt⟩
    simpa [hW_symm.apply j i] using hlt_iff
  have hAdet : A.det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hAdiag : ∀ v : Fin 2, A v v ≠ 0 := by
    intro v; fin_cases v <;> simp [A]
  have hWdet : W.det = -1 / 27 := by
    rw [hW_eq, Matrix.det_fin_four]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    norm_num
  have hWA_det : IsUnit (W ⊗ₖ A).det := by
    rw [Matrix.det_kronecker, hWdet, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hglob_obs : IsObservable A (concatOutputMatrix C_loc) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congr_fun (hx 0) (0, 0)
    have h1 := congr_fun (hx 0) (1, 0)
    simp only [pow_zero, Matrix.mul_one, Matrix.mulVec, dotProduct, concatOutputMatrix_apply,
      C_loc, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at h0 h1
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    ext v; fin_cases v <;> simp [hx0, hx1]
  have hsobs :
      IsStructurallyObservable ((influenceDigraph W).tensorProd (influenceDigraph A))
        (sharedMeasurementMatrix C_loc) := by
    refine lemma_two_kronecker_structurallyObservable ?_ ?_ ?_ ?_
    · rw [hW_inf]
      rw [assumptionOne_iff] at hass1
      exact hass1.isStronglyConnected.mono le_sup_left
    · refine isStructurallyFullRank_of_isReflexive (Digraph.isReflexive_iff.mpr fun i ↦ ?_)
      rw [hW_inf]
      exact Or.inr rfl
    · exact Digraph.isReflexive_iff.mpr fun v ↦ (influenceDigraph_adj A v v).mpr (hAdiag v)
    · intro S hS
      obtain ⟨i, -, w, hwS, hwi⟩ :=
        exists_surviving_sensor_of_card_le (hass2_obs S hS) (R := ∅) (by simp)
      exact ⟨w, hwS, mem_activeMeasuredStates_iff _ _ _ |>.mpr ⟨i, Set.mem_univ i, hwi⟩⟩
  let u : Fin 4 × Fin 2 → ℝ := Function.uncurry ![![0, 1], ![0, 0], ![0, -1], ![0, 0]]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval := congr_fun h0 (0, 1)
    simp [u, Function.uncurry_apply_pair] at hval
  have hWA_u : (W ⊗ₖ A) *ᵥ u = (2 : ℝ) • u := by
    ext ⟨i, v⟩
    fin_cases i <;> fin_cases v <;>
      simp [u, hW_eq, A, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
        Fin.sum_univ_two] <;>
      norm_num
  have hDC_u : sharedMeasurementMatrix C_loc *ᵥ u = 0 := by
    rw [sharedMeasurementMatrix_def]
    ext ⟨i, v⟩
    fin_cases i <;> fin_cases v <;>
      simp [u, blockDiag_apply, C_loc, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hnot_obs : ¬ IsObservable (W ⊗ₖ A) (sharedMeasurementMatrix C_loc) := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro hall
    apply hu_ne
    apply hall
    intro k
    have hpow : ((W ⊗ₖ A) ^ k) *ᵥ u = (2 ^ k : ℝ) • u := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec u, hWA_u, Matrix.mulVec_smul, ih, smul_smul,
          mul_comm (2 : ℝ) (2 ^ k), ← pow_succ]
    rw [← Matrix.mulVec_mulVec u, hpow, Matrix.mulVec_smul, hDC_u, smul_zero]
  have hnot_unconstr : ∀ K : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ,
      ¬ (W ⊗ₖ A - K * sharedMeasurementMatrix C_loc * (W ⊗ₖ A)).IsSchurStable := by
    intro K hstab
    let Â : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ :=
      W ⊗ₖ A - K * sharedMeasurementMatrix C_loc * (W ⊗ₖ A)
    have hKDC : (K * sharedMeasurementMatrix C_loc * (W ⊗ₖ A)) *ᵥ u = 0 := by
      rw [Matrix.mul_assoc K, ← Matrix.mulVec_mulVec u,
        ← Matrix.mulVec_mulVec u (sharedMeasurementMatrix C_loc), hWA_u, Matrix.mulVec_smul,
        hDC_u, smul_zero, Matrix.mulVec_zero]
    have hAu : Â *ᵥ u = (2 : ℝ) • u := by
      dsimp only [Â]
      rw [Matrix.sub_mulVec, hWA_u, hKDC, sub_zero]
    have hApow : ∀ k : ℕ, (Â ^ k) *ᵥ u = (2 ^ k : ℝ) • u := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec u, hAu, Matrix.mulVec_smul, ih, smul_smul,
          mul_comm (2 : ℝ) (2 ^ k), ← pow_succ]
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ((Â ^ k) *ᵥ u) (0, 1)) Filter.atTop (𝓝 0) := by
      have hM : Filter.Tendsto (fun k : ℕ ↦ Â ^ k) Filter.atTop (𝓝 0) :=
        Matrix.isSchurStable_iff.mp hstab
      have hcont : Continuous fun M : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℝ ↦ (M *ᵥ u) (0, 1) :=
        by fun_prop
      simpa [Function.comp_def] using (hcont.tendsto 0).comp hM
    have hlim' : Filter.Tendsto (fun k : ℕ ↦ (2 ^ k : ℝ)) Filter.atTop (𝓝 0) :=
      hlim.congr fun k ↦ by simp [hApow k, u, Function.uncurry_apply_pair]
    have hge : ∀ k : ℕ, (1 : ℝ) ≤ 2 ^ k := fun k ↦ one_le_pow₀ (by norm_num)
    obtain ⟨k, hk⟩ := (hlim'.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).exists
    linarith [hge k]
  have hnot_block : ∀ K_loc : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ,
      ¬ (errorTransitionMatrix W A C_loc K_loc).IsSchurStable := by
    intro K_loc
    rw [errorTransitionMatrix_def]
    exact hnot_unconstr (blockDiag K_loc)
  exact ⟨hass1, hass2, hW_stoch, hW_symm, hW_supp, hW_inf, hAdet, hAdiag, hWA_det, hglob_obs,
    hsobs, hnot_obs, hnot_unconstr, hnot_block⟩

private def c4PlantMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private def c4OutputMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 0; 0, 1; 1, 0; 0, 1]

private lemma c4_sobs_pair {i j : Fin 4} {U : Set (Fin 4)}
    (hi0 : (0 : Fin 2) ∈ sensorRowSensed c4OutputMatrix i)
    (hj1 : (1 : Fin 2) ∈ sensorRowSensed c4OutputMatrix j) (hiU : i ∈ U) (hjU : j ∈ U) :
    IsStructurallyObservable (influenceDigraph c4PlantMatrix)
      (restrictSensors c4OutputMatrix U) := by
  have hfull : IsStructurallyFullRank (influenceDigraph c4PlantMatrix) :=
    isStructurallyFullRank_influenceDigraph_of_diag_ne_zero
      fun v ↦ by fin_cases v <;> simp [c4PlantMatrix]
  rw [isStructurallyObservable_iff_isOutputConnected hfull, sensedVertices_restrictSensors,
    isOutputConnected_iff]
  intro v
  fin_cases v
  · exact ⟨0, (mem_activeMeasuredStates_iff _ _ _).mpr ⟨i, hiU, hi0⟩, .refl⟩
  · exact ⟨1, (mem_activeMeasuredStates_iff _ _ _).mpr ⟨j, hjU, hj1⟩, .refl⟩

private lemma c4_not_sobs {v₀ : Fin 2} {U : Set (Fin 4)}
    (hnone : ∀ i ∈ U, v₀ ∉ sensorRowSensed c4OutputMatrix i) :
    ¬ IsStructurallyObservable (influenceDigraph c4PlantMatrix)
      (restrictSensors c4OutputMatrix U) := by
  have hfull : IsStructurallyFullRank (influenceDigraph c4PlantMatrix) :=
    isStructurallyFullRank_influenceDigraph_of_diag_ne_zero
      fun v ↦ by fin_cases v <;> simp [c4PlantMatrix]
  intro hobs
  rw [isStructurallyObservable_iff_isOutputConnected hfull, sensedVertices_restrictSensors,
    isOutputConnected_iff] at hobs
  obtain ⟨w, hw, hpath⟩ := hobs v₀
  have hv₀w : ∀ {a b : Fin 2},
      ReflTransGen (influenceDigraph c4PlantMatrix).Adj a b → a = b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | @tail c d _ hxy ih =>
      rw [influenceDigraph_adj] at hxy
      exact ih.trans (by fin_cases c <;> fin_cases d <;> simp_all [c4PlantMatrix])
  rw [← hv₀w hpath, mem_activeMeasuredStates_iff] at hw
  obtain ⟨i, hiU, hvi⟩ := hw
  exact hnone i hiU hvi

private lemma c4_kobs_pair (i j : Fin 4) {U : Set (Fin 4)}
    (hi : c4OutputMatrix i 0 = 1 ∧ c4OutputMatrix i 1 = 0)
    (hj : c4OutputMatrix j 0 = 0 ∧ c4OutputMatrix j 1 = 1)
    (hiU : i ∈ U) (hjU : j ∈ U) :
    IsObservable c4PlantMatrix (restrictSensors c4OutputMatrix U) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  intro x hx
  have hri := congr_fun (hx 0) ⟨i, hiU⟩
  have hrj := congr_fun (hx 0) ⟨j, hjU⟩
  simp only [pow_zero, Matrix.mul_one, restrictSensors_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Pi.zero_apply] at hri hrj
  have hx0 : x 0 = 0 := by rw [hi.1, hi.2, one_mul, zero_mul, add_zero] at hri; exact hri
  have hx1 : x 1 = 0 := by rw [hj.1, hj.2, zero_mul, one_mul, zero_add] at hrj; exact hrj
  ext v; fin_cases v <;> simp [hx0, hx1]

private lemma c4_not_kobs {v₀ : Fin 2} {U : Set (Fin 4)}
    (hzero : ∀ i ∈ U, c4OutputMatrix i v₀ = 0) :
    ¬ IsObservable c4PlantMatrix (restrictSensors c4OutputMatrix U) := by
  intro hobs
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs
  let x : Fin 2 → ℝ := fun v ↦ if v = v₀ then 1 else 0
  apply (fun h0 ↦ by simpa [x] using congr_fun h0 v₀ : x ≠ 0) (hobs x fun k ↦ ?_)
  have hAx : c4PlantMatrix *ᵥ x = (6 : ℝ) • x := by
    ext v; fin_cases v <;> fin_cases v₀ <;> simp [c4PlantMatrix, x, Matrix.mulVec, dotProduct]
  have hApow : (c4PlantMatrix ^ k) *ᵥ x = (6 ^ k : ℝ) • x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_smul, ih, smul_smul,
        mul_comm (6 : ℝ) (6 ^ k), ← pow_succ]
  ext ⟨i, hiU⟩; rw [restrictSensors_mul_mulVec_apply, hApow]
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Pi.zero_apply]
  have hzero' := hzero i hiU
  fin_cases v₀ <;> simp_all [x]

/-- **Strict Observational Equivalence on the `C₄` Counterexample (`link-rev3.tex:178-182,
349-355`)**: On the exact `C₄` system `A = 6 • 1` and alternating 1-state sensor matrix
`C = !![1, 0; 0, 1; 1, 0; 0, 1]`, sensors `(0, 2)` and `(1, 3)` satisfy both structural
observational equivalence (`AreStructurallyObsEquivalent`) and algebraic Kalman observational
equivalence (`AreKalmanObsEquivalent`): removing any single sensor leaves both parent SCCs `{0}`
and `{1}` observable, whereas removing both `{0, 2}` or both `{1, 3}` destroys both structural
and Kalman observability. -/
theorem resilient_mh_C4_obs_equivalent :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let C : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 0; 0, 1]
    AreStructurallyObsEquivalent (influenceDigraph A) C 0 2 ∧
      AreKalmanObsEquivalent A C 0 2 ∧
      AreStructurallyObsEquivalent (influenceDigraph A) C 1 3 ∧
      AreKalmanObsEquivalent A C 1 3 := by
  change AreStructurallyObsEquivalent (influenceDigraph c4PlantMatrix) c4OutputMatrix 0 2 ∧
    AreKalmanObsEquivalent c4PlantMatrix c4OutputMatrix 0 2 ∧
    AreStructurallyObsEquivalent (influenceDigraph c4PlantMatrix) c4OutputMatrix 1 3 ∧
    AreKalmanObsEquivalent c4PlantMatrix c4OutputMatrix 1 3
  have h0m : (0 : Fin 2) ∈ sensorRowSensed c4OutputMatrix 0 := by simp [c4OutputMatrix]
  have h1m : (1 : Fin 2) ∈ sensorRowSensed c4OutputMatrix 1 := by simp [c4OutputMatrix]
  have h2m : (0 : Fin 2) ∈ sensorRowSensed c4OutputMatrix 2 := by simp [c4OutputMatrix]
  have h3m : (1 : Fin 2) ∈ sensorRowSensed c4OutputMatrix 3 := by simp [c4OutputMatrix]
  have hC0 : c4OutputMatrix 0 0 = 1 ∧ c4OutputMatrix 0 1 = 0 := by simp [c4OutputMatrix]
  have hC1 : c4OutputMatrix 1 0 = 0 ∧ c4OutputMatrix 1 1 = 1 := by simp [c4OutputMatrix]
  have hC2 : c4OutputMatrix 2 0 = 1 ∧ c4OutputMatrix 2 1 = 0 := by simp [c4OutputMatrix]
  have hC3 : c4OutputMatrix 3 0 = 0 ∧ c4OutputMatrix 3 1 = 1 := by simp [c4OutputMatrix]
  have hU0 : ∀ i ∈ ({(0 : Fin 4), 2}ᶜ : Set (Fin 4)),
      (0 : Fin 2) ∉ sensorRowSensed c4OutputMatrix i := by
    intro i hi; fin_cases i <;> simp_all [c4OutputMatrix]
  have hU1 : ∀ i ∈ ({(1 : Fin 4), 3}ᶜ : Set (Fin 4)),
      (1 : Fin 2) ∉ sensorRowSensed c4OutputMatrix i := by
    intro i hi; fin_cases i <;> simp_all [c4OutputMatrix]
  have hK0 : ∀ i ∈ ({(0 : Fin 4), 2}ᶜ : Set (Fin 4)), c4OutputMatrix i 0 = 0 := by
    intro i hi; fin_cases i <;> simp_all [c4OutputMatrix]
  have hK1 : ∀ i ∈ ({(1 : Fin 4), 3}ᶜ : Set (Fin 4)), c4OutputMatrix i 1 = 0 := by
    intro i hi; fin_cases i <;> simp_all [c4OutputMatrix]
  rw [areStructurallyObsEquivalent_iff, areKalmanObsEquivalent_iff,
    areStructurallyObsEquivalent_iff, areKalmanObsEquivalent_iff]
  refine ⟨⟨c4_sobs_pair h2m h1m (by decide) (by decide),
      c4_sobs_pair h0m h1m (by decide) (by decide), c4_not_sobs hU0⟩,
    ⟨c4_kobs_pair 2 1 hC2 hC1 (by decide) (by decide),
      c4_kobs_pair 0 1 hC0 hC1 (by decide) (by decide), c4_not_kobs hK0⟩,
    ⟨c4_sobs_pair h0m h3m (by decide) (by decide),
      c4_sobs_pair h0m h1m (by decide) (by decide), c4_not_sobs hU1⟩,
    ⟨c4_kobs_pair 0 3 hC0 hC3 (by decide) (by decide),
      c4_kobs_pair 0 1 hC0 hC1 (by decide) (by decide), c4_not_kobs hK1⟩⟩

end NodeFailureResilience

end Papers.arxiv_2505_01757

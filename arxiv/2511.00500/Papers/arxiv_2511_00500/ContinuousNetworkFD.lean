module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Karl Henrik Johansson, Johan
   Karlsson, "Optimization of continuous-flow over traffic networks with fundamental diagram
   constraints", arXiv:2511.00500, https://arxiv.org/abs/2511.00500. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.DynamicNetworkTransport.ConnectedNetworkFlow
public import PaperLib.Optimization.DynamicNetworkTransport.ContinuousFlow
public import PaperLib.Optimization.DynamicNetworkTransport.ContinuousTraj
public import PaperLib.Optimization.DynamicNetworkTransport.ContinuousUniqueness
public import PaperLib.Optimization.DynamicNetworkTransport.KineticAction
public import PaperLib.Optimization.DynamicNetworkTransport.NetworkIncidence
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2511_00500.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph-Based Optimal Transportation with Fundamental Diagram Constraints

Formalization of Section 3 (`\label{sec:graph-trans}`, lines 181–321) of Anqi Dong, Karl Henrik
Johansson, and Johan Karlsson, *"Optimization of continuous-flow over traffic networks with
fundamental diagram constraints"* (`arXiv:2511.00500`), proved under standard Lean axioms:

1. **Graph incidence matrix & unconstrained continuous-flow OT (`main.tex:183-212`)**:
   `networkIncidenceMatrix`, `networkIncidenceMatrix_mulVec` (`D *ᵥ x = networkGradient`),
   `networkIncidenceMatrix_transpose_mulVec` (`Dᵀ *ᵥ m = networkDivergence`), vertex probability
   simplex `graphProbSpace`, extended-real and positive-density kinetic energies
   `continuousGraphKineticEnergy` and `realContinuousGraphKineticEnergy`, and squared continuous
   graph Wasserstein distance `continuousGraphW2Sq`.
2. **Edge-wise fundamental diagram (`main.tex:230-244`)**: `edgeGreenshieldsCap`,
   `edgeMidpointDensity`, `IsEdgeFDFeasible`, concavity `concaveOn_edgeGreenshieldsCap`,
   nonnegativity on `[0, \hat{\rho}_e]`, and peak capacity bound `v₀ * \hat{\rho} / 4`.
3. **Problem 1, Assumption 1, existence, and Proposition 1 uniqueness (`main.tex:248-321`)**:
   `IsProblem1Admissible`, bridge `isProblem1Admissible_iff_admissibleContinuousFlows`,
   `Assumption1Existence`, `IsProblem1Minimizer`, `IsProblem1FiniteMinimizer`,
   `exists_problem1FiniteMinimizer`, `exists_problem1FiniteMinimizer_of_connected`,
   `proposition1_unique_finiteMinimizer`, and `problem1_infiniteAction_nonuniqueness_witness`.

## Main declarations

- `Papers.«arxiv-2511.00500».networkIncidenceMatrix`,
  `networkIncidenceMatrix_mulVec`, `networkIncidenceMatrix_transpose_mulVec`,
  `graphProbSpace`, `continuousGraphKineticEnergy`, `realContinuousGraphKineticEnergy`,
  `continuousGraphW2Sq`.
- `Papers.«arxiv-2511.00500».edgeGreenshieldsCap`, `edgeMidpointDensity`, `IsEdgeFDFeasible`,
  `concaveOn_edgeGreenshieldsCap`.
- `Papers.«arxiv-2511.00500».IsProblem1Admissible`,
  `isProblem1Admissible_iff_admissibleContinuousFlows`, `Assumption1Existence`,
  `IsProblem1Minimizer`, `IsProblem1FiniteMinimizer`, `exists_problem1FiniteMinimizer`,
  `exists_problem1FiniteMinimizer_of_connected`, `proposition1_unique_finiteMinimizer`,
  `problem1_infiniteAction_nonuniqueness_witness`.

## Source correspondence

- `main.tex`, Section 3 (`\label{sec:graph-trans}`, lines 181–321).

## Formalization notes

- Proposition 1 (`\label{prop:unique}`, `main.tex:273-276`) asserts uniqueness of the minimizer
  under Assumption 1 (`\label{ass:existence}`) without explicitly requiring finite kinetic action
  `continuousNetworkAction < ⊤`; `problem1_infiniteAction_nonuniqueness_witness` exhibits a
  connected Greenshields instance where Assumption 1 holds yet all admissible flows have action
  `⊤` and two distinct minimizers exist. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2511_00500

/-! ### Section 3.1: Graph Incidence Matrix & Unconstrained Continuous-Flow OT -/

/-- Oriented edge-vertex incidence matrix $D \in \mathbb{R}^{E \times V}$ of a directed graph
`(tail, head)`, with $D_{e, v} = -1$ when $v = \mathrm{tail}(e) \neq \mathrm{head}(e)$,
$D_{e, v} = +1$ when $v = \mathrm{head}(e) \neq \mathrm{tail}(e)$, and $0$ otherwise. -/
def networkIncidenceMatrix {V E : Type*} [DecidableEq V] (tail head : E → V) :
    Matrix E V ℝ :=
  fun e v ↦
    if tail e = v ∧ head e ≠ v then -1 else if head e = v ∧ tail e ≠ v then 1 else 0

/-- Definitional unfolding of `networkIncidenceMatrix`. -/
theorem networkIncidenceMatrix_def {V E : Type*} [DecidableEq V] (tail head : E → V) :
    networkIncidenceMatrix tail head =
      fun e v ↦
        if tail e = v ∧ head e ≠ v then -1 else if head e = v ∧ tail e ≠ v then 1 else 0 := rfl

/-- Pointwise entry evaluation of `networkIncidenceMatrix`. -/
@[simp, grind =]
theorem networkIncidenceMatrix_apply {V E : Type*} [DecidableEq V] (tail head : E → V)
    (e : E) (v : V) :
    networkIncidenceMatrix tail head e v =
      if tail e = v ∧ head e ≠ v then -1 else if head e = v ∧ tail e ≠ v then 1 else 0 := rfl

/-- On a non-loop edge `tail e ≠ head e`, the incidence entry at `tail e` is `-1`. -/
theorem networkIncidenceMatrix_apply_tail_of_ne {V E : Type*} [DecidableEq V]
    {tail head : E → V} {e : E} (hne : tail e ≠ head e) :
    networkIncidenceMatrix tail head e (tail e) = -1 := by
  simp [networkIncidenceMatrix_apply, hne.symm]

/-- On a non-loop edge `tail e ≠ head e`, the incidence entry at `head e` is `1`. -/
theorem networkIncidenceMatrix_apply_head_of_ne {V E : Type*} [DecidableEq V]
    {tail head : E → V} {e : E} (hne : tail e ≠ head e) :
    networkIncidenceMatrix tail head e (head e) = 1 := by
  simp [networkIncidenceMatrix_apply, hne]

/-- At any vertex distinct from both `tail e` and `head e`, the incidence entry vanishes. -/
theorem networkIncidenceMatrix_apply_of_ne {V E : Type*} [DecidableEq V]
    {tail head : E → V} {e : E} {v : V} (ht : tail e ≠ v) (hh : head e ≠ v) :
    networkIncidenceMatrix tail head e v = 0 := by
  simp [networkIncidenceMatrix_apply, ht, hh]

/-- Left multiplication by the incidence matrix $D$ computes the discrete network gradient
$(D x)_e = x(\mathrm{head}(e)) - x(\mathrm{tail}(e))$. -/
theorem networkIncidenceMatrix_mulVec {V E : Type*} [Fintype V] [DecidableEq V]
    (tail head : E → V) (x : V → ℝ) :
    networkIncidenceMatrix tail head *ᵥ x = Optimization.networkGradient tail head x := by
  ext e
  simp only [Matrix.mulVec, dotProduct, Optimization.networkGradient_apply]
  by_cases hloop : tail e = head e
  · have hzero : ∀ v : V, networkIncidenceMatrix tail head e v * x v = 0 := fun v ↦ by
      rw [networkIncidenceMatrix_apply]
      split_ifs with h1 h2
      · exact False.elim (h1.2 (hloop.symm.trans h1.1))
      · exact False.elim (h2.2 (hloop.trans h2.1))
      · simp
    simp [hloop]
  · have hsplit :
        (∑ v : V, networkIncidenceMatrix tail head e v * x v) =
          networkIncidenceMatrix tail head e (tail e) * x (tail e) +
            networkIncidenceMatrix tail head e (head e) * x (head e) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (tail e))]
      congr 1
      have hmem : head e ∈ Finset.univ.erase (tail e) :=
        Finset.mem_erase.mpr ⟨Ne.symm hloop, Finset.mem_univ (head e)⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase (tail e)) _ hmem]
      have hrest :
          (∑ v ∈ (Finset.univ.erase (tail e)).erase (head e),
            networkIncidenceMatrix tail head e v * x v) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hv1 : v ≠ head e := (Finset.mem_erase.mp hv).1
          have hv2 : v ≠ tail e := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          rw [networkIncidenceMatrix_apply_of_ne hv2.symm hv1.symm, zero_mul]
      rw [hrest, add_zero]
    rw [hsplit, networkIncidenceMatrix_apply_tail_of_ne hloop,
      networkIncidenceMatrix_apply_head_of_ne hloop]
    ring

/-- Left multiplication by the transposed incidence matrix $D^\top$ computes the discrete
network divergence $(D^\top m)(v) = \sum_{\mathrm{head}(e) = v} m_e -
\sum_{\mathrm{tail}(e) = v} m_e$. -/
theorem networkIncidenceMatrix_transpose_mulVec {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (m : E → ℝ) :
    (networkIncidenceMatrix tail head)ᵀ *ᵥ m = Optimization.networkDivergence tail head m := by
  ext v
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Optimization.networkDivergence_apply, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [networkIncidenceMatrix_apply]
  by_cases ht : tail e = v <;> by_cases hh : head e = v <;> simp [ht, hh]

/-- Space $\mathcal{P}(\mathcal{G}) = \{\rho \in \mathbb{R}^V_{\ge 0} \mid \sum_v \rho(v) = 1\}$
of vertex probability distributions on a finite graph. -/
def graphProbSpace (V : Type*) [Fintype V] : Set (V → ℝ) :=
  Optimization.networkSimplex V

/-- Definitional unfolding of `graphProbSpace`. -/
theorem graphProbSpace_def (V : Type*) [Fintype V] :
    graphProbSpace V = Optimization.networkSimplex V := rfl

/-- Membership characterization for `graphProbSpace`. -/
@[simp, grind =]
theorem mem_graphProbSpace_iff {V : Type*} [Fintype V] {ρ : V → ℝ} :
    ρ ∈ graphProbSpace V ↔ (∀ v : V, 0 ≤ ρ v) ∧ ∑ v : V, ρ v = 1 :=
  Optimization.mem_networkSimplex_iff

/-- Convexity of the vertex probability simplex `graphProbSpace V`. -/
theorem convex_graphProbSpace (V : Type*) [Fintype V] : Convex ℝ (graphProbSpace V) :=
  Optimization.convex_networkSimplex V

/-- Extended-real instantaneous kinetic energy functional $\mathbf{L}(\rho, m)$ on a finite
directed network. -/
def continuousGraphKineticEnergy {V E : Type*} [Fintype E] (tail head : E → V)
    (ρ : V → ℝ) (m : E → ℝ) : ℝ≥0∞ :=
  Optimization.networkKineticEnergy tail head ρ m

/-- Definitional unfolding of `continuousGraphKineticEnergy`. -/
theorem continuousGraphKineticEnergy_def {V E : Type*} [Fintype E] (tail head : E → V)
    (ρ : V → ℝ) (m : E → ℝ) :
    continuousGraphKineticEnergy tail head ρ m =
      Optimization.networkKineticEnergy tail head ρ m := rfl

/-- Pointwise sum evaluation of `continuousGraphKineticEnergy`. -/
@[simp, grind =]
theorem continuousGraphKineticEnergy_apply {V E : Type*} [Fintype E] (tail head : E → V)
    (ρ : V → ℝ) (m : E → ℝ) :
    continuousGraphKineticEnergy tail head ρ m =
      ∑ e : E, (Optimization.ennKineticTerm (ρ (tail e)) (m e) +
        Optimization.ennKineticTerm (ρ (head e)) (m e)) :=
  Optimization.networkKineticEnergy_def tail head ρ m

/-- Zero edge momentum yields zero instantaneous graph kinetic energy. -/
theorem continuousGraphKineticEnergy_zero_right {V E : Type*} [Fintype E]
    (tail head : E → V) (ρ : V → ℝ) :
    continuousGraphKineticEnergy tail head ρ 0 = 0 :=
  Optimization.networkKineticEnergy_zero_right tail head ρ

/-- Real-valued instantaneous graph kinetic energy
$\mathbf{L}(\rho, m) = \sum_{e=(v_i \to v_j)} \frac{m_e^2}{2}\bigl(\frac{1}{\rho(v_i)} +
\frac{1}{\rho(v_j)}\bigr)$ for strictly positive vertex densities $\rho > 0$. -/
def realContinuousGraphKineticEnergy {V E : Type*} [Fintype E] (tail head : E → V)
    (ρ : V → ℝ) (m : E → ℝ) : ℝ :=
  ∑ e : E, (m e ^ 2 / 2) * (1 / ρ (tail e) + 1 / ρ (head e))

/-- Definitional unfolding of `realContinuousGraphKineticEnergy`. -/
theorem realContinuousGraphKineticEnergy_def {V E : Type*} [Fintype E] (tail head : E → V)
    (ρ : V → ℝ) (m : E → ℝ) :
    realContinuousGraphKineticEnergy tail head ρ m =
      ∑ e : E, (m e ^ 2 / 2) * (1 / ρ (tail e) + 1 / ρ (head e)) := rfl

/-- Pointwise evaluation of `realContinuousGraphKineticEnergy`. -/
@[simp, grind =]
theorem realContinuousGraphKineticEnergy_apply {V E : Type*} [Fintype E] (tail head : E → V)
    (ρ : V → ℝ) (m : E → ℝ) :
    realContinuousGraphKineticEnergy tail head ρ m =
      ∑ e : E, (m e ^ 2 / 2) * (1 / ρ (tail e) + 1 / ρ (head e)) := rfl

/-- On strictly positive vertex densities $\rho > 0$, `continuousGraphKineticEnergy` agrees with
`ENNReal.ofReal (realContinuousGraphKineticEnergy tail head ρ m)`. -/
theorem continuousGraphKineticEnergy_of_pos {V E : Type*} [Fintype E] (tail head : E → V)
    {ρ : V → ℝ} (hρ : ∀ v : V, 0 < ρ v) (m : E → ℝ) :
    continuousGraphKineticEnergy tail head ρ m =
      ENNReal.ofReal (realContinuousGraphKineticEnergy tail head ρ m) := by
  rw [continuousGraphKineticEnergy_apply, realContinuousGraphKineticEnergy_apply,
    ENNReal.ofReal_sum_of_nonneg fun e _ ↦ by
      have := (hρ (tail e)).le; have := (hρ (head e)).le; positivity]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have ht : 0 < ρ (tail e) := hρ (tail e)
  have hh : 0 < ρ (head e) := hρ (head e)
  rw [Optimization.ennKineticTerm_of_pos ht, Optimization.ennKineticTerm_of_pos hh,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp [ht.ne', hh.ne']

/-- Squared continuous-flow graph transport distance $\mathcal{W}_2^2(\rho_0, \rho_1)$, defined as
the infimum of `Optimization.continuousNetworkAction` over all nonnegative continuity-equation
trajectories connecting $\rho_0$ to $\rho_1$. -/
def continuousGraphW2Sq {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (ρ₀ ρ₁ : V → ℝ) : ℝ≥0∞ :=
  ⨅ (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ)
    (_ : Optimization.IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m)
    (_ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, 0 ≤ ρ t v)
    (_ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ m t e),
    Optimization.continuousNetworkAction tail head ρ m

/-- Definitional unfolding of `continuousGraphW2Sq`. -/
theorem continuousGraphW2Sq_def {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (ρ₀ ρ₁ : V → ℝ) :
    continuousGraphW2Sq tail head ρ₀ ρ₁ =
      ⨅ (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ)
        (_ : Optimization.IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m)
        (_ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, 0 ≤ ρ t v)
        (_ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ m t e),
        Optimization.continuousNetworkAction tail head ρ m := rfl

/-- Upper bound on `continuousGraphW2Sq` from any feasible unconstrained continuity trajectory. -/
theorem continuousGraphW2Sq_le {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) {ρ₀ ρ₁ : V → ℝ} {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ}
    (htraj : Optimization.IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m)
    (hρ_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : V, 0 ≤ ρ t v)
    (hm_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, 0 ≤ m t e) :
    continuousGraphW2Sq tail head ρ₀ ρ₁ ≤ Optimization.continuousNetworkAction tail head ρ m := by
  rw [continuousGraphW2Sq_def]
  exact iInf_le_of_le ρ (iInf_le_of_le m (iInf_le_of_le htraj
    (iInf_le_of_le hρ_nn (iInf_le _ hm_nn))))

/-- Zero diagonal of `continuousGraphW2Sq` for every distribution
$\rho_0 \in \mathcal{P}(\mathcal{G})$. -/
@[simp]
theorem continuousGraphW2Sq_self {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) {ρ₀ : V → ℝ} (hρ₀ : ρ₀ ∈ graphProbSpace V) :
    continuousGraphW2Sq tail head ρ₀ ρ₀ = 0 := by
  refine le_antisymm ?_ bot_le
  have htraj : Optimization.IsContinuousNetworkTraj tail head ρ₀ ρ₀ (fun _ ↦ ρ₀) 0 :=
    Optimization.IsContinuousNetworkTraj.of_continuousOn_hasDerivAt rfl rfl
      continuousOn_const fun v t _ ↦ by
        rw [show Optimization.networkDivergence tail head ((0 : ℝ → E → ℝ) t) v = 0 by simp]
        exact hasDerivAt_const t (ρ₀ v)
  calc
    continuousGraphW2Sq tail head ρ₀ ρ₀
        ≤ Optimization.continuousNetworkAction tail head (fun _ ↦ ρ₀) 0 :=
          continuousGraphW2Sq_le tail head htraj (fun _ _ v ↦ hρ₀.1 v) (fun _ _ _ ↦ le_rfl)
    _ = 0 := Optimization.continuousNetworkAction_zero_right tail head (fun _ ↦ ρ₀)

private lemma measurePreserving_sub_left_one_Ioc :
    MeasurePreserving (fun t : ℝ ↦ 1 - t)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hmp := ((volume : Measure ℝ).measurePreserving_sub_left (1 : ℝ)).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Set.Ioo 0 1 = Set.Ioo 0 1 := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [hpre] at hmp
  simpa only [Measure.restrict_congr_set Ioo_ae_eq_Ioc] using hmp

private lemma continuousNetworkTraj_time_reverse {V E : Type*} [Fintype E] [DecidableEq V]
    {tail head : E → V} {ρ₀ ρ₁ : V → ℝ} {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ}
    (htraj : Optimization.IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m)
    (rev : E ≃ E) (hrev : ∀ e : E, tail (rev e) = head e ∧ head (rev e) = tail e) :
    Optimization.IsContinuousNetworkTraj tail head ρ₁ ρ₀
      (fun t ↦ ρ (1 - t)) (fun t e ↦ m (1 - t) (rev e)) := by
  rw [Optimization.isContinuousNetworkTraj_iff] at htraj ⊢
  obtain ⟨hm_meas, hm_int, hcont, h1⟩ := htraj
  have hrev_cont : Continuous (fun u : E → ℝ ↦ fun e : E ↦ u (rev e)) :=
    continuous_pi fun e ↦ continuous_apply (rev e)
  have hmeas_rev :
      AEStronglyMeasurable (fun t : ℝ ↦ fun e : E ↦ m (1 - t) (rev e))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    hrev_cont.comp_aestronglyMeasurable
      (hm_meas.comp_measurePreserving measurePreserving_sub_left_one_Ioc)
  let revCLM : (E → ℝ) →L[ℝ] (E → ℝ) :=
    ⟨⟨⟨fun u e ↦ u (rev e), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, hrev_cont⟩
  have hint_rev : IntervalIntegrable (fun t : ℝ ↦ fun e : E ↦ m (1 - t) (rev e)) volume 0 1 := by
    have hm1 : IntervalIntegrable (fun t : ℝ ↦ m (1 - t)) volume 0 1 := by
      have hsub := (hm_int.comp_sub_left (1 : ℝ)).symm
      norm_num at hsub
      exact hsub
    exact intervalIntegrable_iff.mpr (revCLM.integrableOn_comp (intervalIntegrable_iff.mp hm1))
  refine ⟨hmeas_rev, hint_rev, fun t ht v ↦ ?_, ?_⟩
  · have hdiv_neg : ∀ s : ℝ,
        Optimization.networkDivergence tail head (fun e ↦ m (1 - s) (rev e)) v =
          -Optimization.networkDivergence tail head (m (1 - s)) v := by
      intro s
      simp only [Optimization.networkDivergence_apply]
      have hsum1 :
          (∑ e : E with head e = v, m (1 - s) (rev e)) =
            ∑ e' : E with tail e' = v, m (1 - s) e' :=
        Finset.sum_bij (fun e _ ↦ rev e)
          (fun e he ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact (hrev e).1.trans he)
          (fun _ _ _ _ h ↦ rev.injective h)
          (fun e' he' ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
            refine ⟨rev.symm e', ?_, rev.apply_symm_apply e'⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have h1' := (hrev (rev.symm e')).1
            rw [rev.apply_symm_apply] at h1'
            exact h1'.symm.trans he')
          (fun _ _ ↦ rfl)
      have hsum2 :
          (∑ e : E with tail e = v, m (1 - s) (rev e)) =
            ∑ e' : E with head e' = v, m (1 - s) e' :=
        Finset.sum_bij (fun e _ ↦ rev e)
          (fun e he ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact (hrev e).2.trans he)
          (fun _ _ _ _ h ↦ rev.injective h)
          (fun e' he' ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
            refine ⟨rev.symm e', ?_, rev.apply_symm_apply e'⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have h2' := (hrev (rev.symm e')).2
            rw [rev.apply_symm_apply] at h2'
            exact h2'.symm.trans he')
          (fun _ _ ↦ rfl)
      rw [hsum1, hsum2]; ring
    have hdiv_int : IntervalIntegrable
        (fun u ↦ Optimization.networkDivergence tail head (m u) v) volume 0 1 :=
      Optimization.intervalIntegrable_networkDivergence tail head hm_int v
    have h1t : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
    have hcomp :
        (∫ s in (0 : ℝ)..t,
          Optimization.networkDivergence tail head (fun e ↦ m (1 - s) (rev e)) v) =
          -(∫ u in (1 - t)..(1 : ℝ), Optimization.networkDivergence tail head (m u) v) := by
      simp_rw [hdiv_neg]
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left
          (fun u ↦ Optimization.networkDivergence tail head (m u) v) (1 : ℝ)]
      simp
    have h01 : (0 : ℝ) ≤ 1 := zero_le_one
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hdiv_int.mono_set (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le h01 ▸ h1t)))
      (hdiv_int.mono_set (Set.uIcc_subset_uIcc_right (Set.uIcc_of_le h01 ▸ h1t)))
    have hρ1 :
        ρ₁ v = ρ₀ v + ∫ u in (0 : ℝ)..1, Optimization.networkDivergence tail head (m u) v := by
      rw [← h1, hcont 1 (right_mem_Icc.mpr h01) v]
    rw [hcomp, hρ1, hcont (1 - t) h1t v]
    linarith [hadd]
  · ext v
    simpa using hcont 0 (left_mem_Icc.mpr zero_le_one) v

/-- Symmetry of `continuousGraphW2Sq` on any directed network equipped with an
orientation-reversing edge involution/equivalence `rev : E ≃ E`. -/
theorem continuousGraphW2Sq_symm {V E : Type*} [Fintype E] [DecidableEq V]
    (tail head : E → V) (rev : E ≃ E)
    (hrev : ∀ e : E, tail (rev e) = head e ∧ head (rev e) = tail e) (ρ₀ ρ₁ : V → ℝ) :
    continuousGraphW2Sq tail head ρ₀ ρ₁ = continuousGraphW2Sq tail head ρ₁ ρ₀ := by
  suffices hle : ∀ a b : V → ℝ,
      continuousGraphW2Sq tail head b a ≤ continuousGraphW2Sq tail head a b from
    le_antisymm (hle ρ₁ ρ₀) (hle ρ₀ ρ₁)
  intro a b
  rw [continuousGraphW2Sq_def]
  refine le_iInf fun ρ ↦ le_iInf fun m ↦ le_iInf fun htraj ↦ le_iInf fun hρ_nn ↦
    le_iInf fun hm_nn ↦ ?_
  let ρ' : ℝ → V → ℝ := fun t ↦ ρ (1 - t)
  let m' : ℝ → E → ℝ := fun t e ↦ m (1 - t) (rev e)
  refine (continuousGraphW2Sq_le tail head (continuousNetworkTraj_time_reverse htraj rev hrev)
    (fun t ht v ↦ hρ_nn (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ v)
    (fun t ht e ↦ hm_nn (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ (rev e))).trans_eq ?_
  rw [Optimization.continuousNetworkAction_def, Optimization.continuousNetworkAction_def]
  have hkin : (fun t : ℝ ↦ Optimization.networkKineticEnergy tail head (ρ' t) (m' t)) =
      fun t : ℝ ↦ Optimization.networkKineticEnergy tail head (ρ (1 - t)) (m (1 - t)) := by
    ext t
    rw [Optimization.networkKineticEnergy_def, Optimization.networkKineticEnergy_def,
      ← Equiv.sum_comp rev
        (fun e ↦ Optimization.ennKineticTerm (ρ (1 - t) (tail e)) (m (1 - t) e) +
          Optimization.ennKineticTerm (ρ (1 - t) (head e)) (m (1 - t) e))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    dsimp only [ρ', m']
    rw [(hrev e).1, (hrev e).2, add_comm]
  rw [hkin]
  exact measurePreserving_sub_left_one_Ioc.lintegral_comp_emb
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
    (fun s ↦ Optimization.networkKineticEnergy tail head (ρ s) (m s))

/-! ### Section 3.2: Edge-Wise Fundamental Diagram -/

/-- Edge-wise Greenshields capacity function
$\mathcal{Q}_e(\rho) = v_0^e \rho (1 - \rho / \hat{\rho}^e)$ (`\label{def:greenshields}`). -/
def edgeGreenshieldsCap (v₀ rhoHat ρ : ℝ) : ℝ :=
  v₀ * ρ * (1 - ρ / rhoHat)

/-- Definitional unfolding of `edgeGreenshieldsCap`. -/
theorem edgeGreenshieldsCap_def (v₀ rhoHat ρ : ℝ) :
    edgeGreenshieldsCap v₀ rhoHat ρ = v₀ * ρ * (1 - ρ / rhoHat) := rfl

/-- Pointwise evaluation of `edgeGreenshieldsCap`. -/
@[simp, grind =]
theorem edgeGreenshieldsCap_apply (v₀ rhoHat ρ : ℝ) :
    edgeGreenshieldsCap v₀ rhoHat ρ = v₀ * ρ * (1 - ρ / rhoHat) := rfl

/-- Identification of `edgeGreenshieldsCap` with Section 2.2 `greenshieldsFlux`. -/
theorem edgeGreenshieldsCap_eq_greenshieldsFlux (v₀ rhoHat ρ : ℝ) :
    edgeGreenshieldsCap v₀ rhoHat ρ = greenshieldsFlux v₀ rhoHat ρ := rfl

/-- Greenshields capacity vanishes at zero density. -/
theorem edgeGreenshieldsCap_zero (v₀ rhoHat : ℝ) :
    edgeGreenshieldsCap v₀ rhoHat 0 = 0 :=
  greenshieldsFlux_zero v₀ rhoHat

/-- Greenshields capacity vanishes at jam density $\hat{\rho}$. -/
theorem edgeGreenshieldsCap_jam (v₀ rhoHat : ℝ) :
    edgeGreenshieldsCap v₀ rhoHat rhoHat = 0 :=
  greenshieldsFlux_jam v₀ rhoHat

/-- Nonnegativity characterization of `edgeGreenshieldsCap` for $v_0 > 0$ and $\hat{\rho} > 0$. -/
theorem edgeGreenshieldsCap_nonneg_iff {v₀ rhoHat : ℝ} (hv₀ : 0 < v₀) (hrhoHat : 0 < rhoHat)
    (ρ : ℝ) :
    0 ≤ edgeGreenshieldsCap v₀ rhoHat ρ ↔ 0 ≤ ρ ∧ ρ ≤ rhoHat :=
  greenshieldsFlux_nonneg_iff hv₀ hrhoHat ρ

/-- Peak capacity bound $\mathcal{Q}_e(\rho) \le v_0 \hat{\rho} / 4$ for $v_0 \ge 0$ and
$\hat{\rho} > 0$. -/
theorem edgeGreenshieldsCap_le_max {v₀ rhoHat : ℝ} (hv₀ : 0 ≤ v₀) (hrhoHat : 0 < rhoHat)
    (ρ : ℝ) :
    edgeGreenshieldsCap v₀ rhoHat ρ ≤ v₀ * rhoHat / 4 :=
  greenshieldsFlux_le_max hv₀ hrhoHat ρ

/-- Attainment of peak Greenshields capacity $v_0 \hat{\rho} / 4$ at $\rho = \hat{\rho} / 2$. -/
theorem edgeGreenshieldsCap_at_half_jam (v₀ : ℝ) {rhoHat : ℝ} (hrhoHat : rhoHat ≠ 0) :
    edgeGreenshieldsCap v₀ rhoHat (rhoHat / 2) = v₀ * rhoHat / 4 :=
  greenshieldsFlux_at_half_jam v₀ hrhoHat

/-- Concavity of `edgeGreenshieldsCap` on $[0, \infty)$ when $v_0 \ge 0$ and $\hat{\rho} > 0$. -/
theorem concaveOn_edgeGreenshieldsCap {v₀ rhoHat : ℝ} (hv₀ : 0 ≤ v₀) (hrhoHat : 0 < rhoHat) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (edgeGreenshieldsCap v₀ rhoHat) :=
  (concaveOn_greenshieldsFlux hv₀ hrhoHat).subset (Set.subset_univ _) (convex_Ici (0 : ℝ))

/-- Continuity of `edgeGreenshieldsCap` on $[0, \infty)$. -/
theorem continuousOn_edgeGreenshieldsCap (v₀ rhoHat : ℝ) :
    ContinuousOn (edgeGreenshieldsCap v₀ rhoHat) (Set.Ici (0 : ℝ)) :=
  (contDiff_greenshieldsFlux v₀ rhoHat ⊤).continuous.continuousOn

private lemma exists_edgeGreenshieldsCap_upper_bound {E : Type*} [Finite E]
    {v₀ rhoHat : E → ℝ} (hv₀ : ∀ e : E, 0 ≤ v₀ e) (hrhoHat : ∀ e : E, 0 < rhoHat e) :
    ∃ M_Q : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E, ∀ r ≥ 0,
      edgeGreenshieldsCap (v₀ e) (rhoHat e) r ≤ M_Q := by
  have : Fintype E := Fintype.ofFinite E
  exact ⟨∑ e : E, v₀ e * rhoHat e / 4, fun _ _ e r _ ↦
    (edgeGreenshieldsCap_le_max (hv₀ e) (hrhoHat e) r).trans
      (Finset.single_le_sum (f := fun e' : E ↦ v₀ e' * rhoHat e' / 4)
        (fun e' _ ↦ by have := hv₀ e'; have := hrhoHat e'; positivity)
        (Finset.mem_univ e))⟩

/-- Midpoint edge density $\bar{\rho}_e(t) = \frac{1}{2}(\rho(t, v_a) + \rho(t, v_b))$ along a
directed edge $e = (v_a \to v_b)$ (`\label{eq:mid-point-rho}`). -/
def edgeMidpointDensity {V E : Type*} (tail head : E → V) (ρ : ℝ → V → ℝ) (t : ℝ) (e : E) : ℝ :=
  Optimization.midpointEdgeDensity tail head (ρ t) e

/-- Definitional unfolding of `edgeMidpointDensity`. -/
theorem edgeMidpointDensity_def {V E : Type*} (tail head : E → V) (ρ : ℝ → V → ℝ) :
    edgeMidpointDensity tail head ρ =
      fun t e ↦ Optimization.midpointEdgeDensity tail head (ρ t) e := rfl

/-- Pointwise evaluation of `edgeMidpointDensity`. -/
@[simp, grind =]
theorem edgeMidpointDensity_apply {V E : Type*} (tail head : E → V) (ρ : ℝ → V → ℝ)
    (t : ℝ) (e : E) :
    edgeMidpointDensity tail head ρ t e = (ρ t (tail e) + ρ t (head e)) / 2 := rfl

/-- Edge-wise fundamental diagram capacity feasibility
$0 \le m(t, e) \le \mathcal{Q}_e(\bar{\rho}_e(t))$ for all $t \in [0, 1]$ and $e \in \mathcal{E}$
(`\label{def:greenshields}`). -/
def IsEdgeFDFeasible {V E : Type*} (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
    0 ≤ m t e ∧
      m t e ≤ edgeGreenshieldsCap (v₀ e) (rhoHat e) (edgeMidpointDensity tail head ρ t e)

/-- Definitional unfolding of `IsEdgeFDFeasible`. -/
theorem isEdgeFDFeasible_def {V E : Type*} (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsEdgeFDFeasible tail head v₀ rhoHat ρ m =
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
        0 ≤ m t e ∧
          m t e ≤ edgeGreenshieldsCap (v₀ e) (rhoHat e) (edgeMidpointDensity tail head ρ t e)) :=
  rfl

/-- Characterization of `IsEdgeFDFeasible`. -/
@[simp, grind =]
theorem isEdgeFDFeasible_iff {V E : Type*} (tail head : E → V) (v₀ rhoHat : E → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsEdgeFDFeasible tail head v₀ rhoHat ρ m ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
        0 ≤ m t e ∧
          m t e ≤ edgeGreenshieldsCap (v₀ e) (rhoHat e) (edgeMidpointDensity tail head ρ t e) :=
  Iff.rfl

/-! ### Section 3.3: Problem 1, Assumption 1, Existence, and Proposition 1 Uniqueness -/

/-- Admissibility predicate for Problem 1 (`\label{prob:1}`): continuity equation with marginals
$\rho_0, \rho_1$, vertex probability simplex membership $\rho(t) \in \mathcal{P}(\mathcal{G})$,
and edge-wise Greenshields fundamental diagram constraints. -/
def IsProblem1Admissible {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) : Prop :=
  Optimization.IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t ∈ graphProbSpace V) ∧
    IsEdgeFDFeasible tail head v₀ rhoHat ρ m

/-- Definitional unfolding of `IsProblem1Admissible`. -/
theorem isProblem1Admissible_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m =
      (Optimization.IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t ∈ graphProbSpace V) ∧
        IsEdgeFDFeasible tail head v₀ rhoHat ρ m) := rfl

/-- Characterization of `IsProblem1Admissible`. -/
@[simp, grind =]
theorem isProblem1Admissible_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m ↔
      Optimization.IsContinuousNetworkTraj tail head ρ₀ ρ₁ ρ m ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t ∈ graphProbSpace V) ∧
        IsEdgeFDFeasible tail head v₀ rhoHat ρ m :=
  Iff.rfl

/-- Equivalence between `IsProblem1Admissible` and membership in
`Optimization.AdmissibleContinuousFlows` whenever $\rho_0 \in \mathcal{P}(\mathcal{G})$, using
mass conservation `Optimization.IsContinuousNetworkTraj.sum_eq`. -/
theorem isProblem1Admissible_iff_admissibleContinuousFlows {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (tail head : E → V) (v₀ rhoHat : E → ℝ) {ρ₀ ρ₁ : V → ℝ}
    (hρ₀ : ρ₀ ∈ graphProbSpace V) (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m ↔
      (ρ, m) ∈ Optimization.AdmissibleContinuousFlows tail head
        (fun _ e r ↦ edgeGreenshieldsCap (v₀ e) (rhoHat e) r) ρ₀ ρ₁ := by
  rw [isProblem1Admissible_iff, Optimization.mem_admissibleContinuousFlows_iff]
  constructor
  · rintro ⟨htraj, hprob, hfd⟩
    exact ⟨htraj, fun t ht v ↦ (hprob t ht).1 v, fun t ht e ↦ (hfd t ht e).1,
      fun t ht e ↦ (hfd t ht e).2⟩
  · rintro ⟨htraj, hρ_nn, hm_nn, hcap⟩
    refine ⟨htraj, fun t ht ↦ ?_, fun t ht e ↦ ⟨hm_nn t ht e, hcap t ht e⟩⟩
    rw [mem_graphProbSpace_iff]
    exact ⟨hρ_nn t ht, (htraj.sum_eq ht).trans hρ₀.2⟩

/-- Adding fundamental diagram capacity constraints never decreases the optimal transport cost:
$\mathcal{W}_2^2(\rho_0, \rho_1)$ is bounded above by the action of every Problem 1 admissible
pair $(\rho, m)$. -/
theorem continuousGraphW2Sq_le_problem1 {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : E → ℝ) {ρ₀ ρ₁ : V → ℝ} {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ}
    (hadm : IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m) :
    continuousGraphW2Sq tail head ρ₀ ρ₁ ≤ Optimization.continuousNetworkAction tail head ρ m :=
  continuousGraphW2Sq_le tail head hadm.1 (fun t ht v ↦ (hadm.2.1 t ht).1 v)
    (fun t ht e ↦ (hadm.2.2 t ht e).1)

/-- Convexity of the Problem 1 admissible set when $v_0^e \ge 0$, $\hat{\rho}^e > 0$, and
$\rho_0 \in \mathcal{P}(\mathcal{G})$. -/
theorem convex_problem1Admissible {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) {v₀ rhoHat : E → ℝ} (hv₀ : ∀ e : E, 0 ≤ v₀ e)
    (hrhoHat : ∀ e : E, 0 < rhoHat e) {ρ₀ ρ₁ : V → ℝ} (hρ₀ : ρ₀ ∈ graphProbSpace V) :
    Convex ℝ {p : (ℝ → V → ℝ) × (ℝ → E → ℝ) |
      IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ p.1 p.2} := by
  have heq :
      {p : (ℝ → V → ℝ) × (ℝ → E → ℝ) |
        IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ p.1 p.2} =
        Optimization.AdmissibleContinuousFlows tail head
          (fun _ e r ↦ edgeGreenshieldsCap (v₀ e) (rhoHat e) r) ρ₀ ρ₁ := by
    ext p; exact isProblem1Admissible_iff_admissibleContinuousFlows tail head v₀ rhoHat hρ₀ p.1 p.2
  rw [heq]
  exact Optimization.convex_admissibleContinuousFlows tail head
    (fun _ e r ↦ edgeGreenshieldsCap (v₀ e) (rhoHat e) r)
    (fun _ _ e ↦ concaveOn_edgeGreenshieldsCap (hv₀ e) (hrhoHat e)) ρ₀ ρ₁

/-- Assumption 1 (`\label{ass:existence}`): nonemptiness of the admissible set of Problem 1. -/
def Assumption1Existence {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : V → ℝ) : Prop :=
  ∃ p : (ℝ → V → ℝ) × (ℝ → E → ℝ), IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ p.1 p.2

/-- Definitional unfolding of `Assumption1Existence`. -/
theorem assumption1Existence_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : V → ℝ) :
    Assumption1Existence tail head v₀ rhoHat ρ₀ ρ₁ =
      ∃ p : (ℝ → V → ℝ) × (ℝ → E → ℝ),
        IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ p.1 p.2 := rfl

/-- Characterization of `Assumption1Existence`. -/
@[simp, grind =]
theorem assumption1Existence_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : V → ℝ) :
    Assumption1Existence tail head v₀ rhoHat ρ₀ ρ₁ ↔
      ∃ p : (ℝ → V → ℝ) × (ℝ → E → ℝ),
        IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ p.1 p.2 :=
  Iff.rfl

/-- Global minimizer of the kinetic action functional (`\label{eq:objective}`) over Problem 1
admissible flows. -/
def IsProblem1Minimizer {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) : Prop :=
  IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
    ∀ ρ' m', IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ' m' →
      Optimization.continuousNetworkAction tail head ρ m ≤
        Optimization.continuousNetworkAction tail head ρ' m'

/-- Definitional unfolding of `IsProblem1Minimizer`. -/
theorem isProblem1Minimizer_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ ρ m =
      (IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
        ∀ ρ' m', IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ' m' →
          Optimization.continuousNetworkAction tail head ρ m ≤
            Optimization.continuousNetworkAction tail head ρ' m') := rfl

/-- Characterization of `IsProblem1Minimizer`. -/
@[simp, grind =]
theorem isProblem1Minimizer_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ ρ m ↔
      IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
        ∀ ρ' m', IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ ρ' m' →
          Optimization.continuousNetworkAction tail head ρ m ≤
            Optimization.continuousNetworkAction tail head ρ' m' :=
  Iff.rfl

/-- Finite-action global minimizer of Problem 1. -/
def IsProblem1FiniteMinimizer {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) : Prop :=
  IsProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
    Optimization.continuousNetworkAction tail head ρ m < ⊤

/-- Definitional unfolding of `IsProblem1FiniteMinimizer`. -/
theorem isProblem1FiniteMinimizer_def {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsProblem1FiniteMinimizer tail head v₀ rhoHat ρ₀ ρ₁ ρ m =
      (IsProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
        Optimization.continuousNetworkAction tail head ρ m < ⊤) := rfl

/-- Characterization of `IsProblem1FiniteMinimizer`. -/
@[simp, grind =]
theorem isProblem1FiniteMinimizer_iff {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (v₀ rhoHat : E → ℝ) (ρ₀ ρ₁ : V → ℝ)
    (ρ : ℝ → V → ℝ) (m : ℝ → E → ℝ) :
    IsProblem1FiniteMinimizer tail head v₀ rhoHat ρ₀ ρ₁ ρ m ↔
      IsProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ ρ m ∧
        Optimization.continuousNetworkAction tail head ρ m < ⊤ :=
  Iff.rfl

/-- Existence of a finite-action minimizer for Problem 1 whenever $v_0^e \ge 0$,
$\hat{\rho}^e > 0$, $\rho_0 \in \mathcal{P}(\mathcal{G})$, and there exists at least one
admissible flow of finite kinetic action. -/
theorem exists_problem1FiniteMinimizer {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) {v₀ rhoHat : E → ℝ} (hv₀ : ∀ e : E, 0 ≤ v₀ e)
    (hrhoHat : ∀ e : E, 0 < rhoHat e) {ρ₀ ρ₁ : V → ℝ} (hρ₀ : ρ₀ ∈ graphProbSpace V)
    (hne : ∃ p₀ : (ℝ → V → ℝ) × (ℝ → E → ℝ),
      IsProblem1Admissible tail head v₀ rhoHat ρ₀ ρ₁ p₀.1 p₀.2 ∧
        Optimization.continuousNetworkAction tail head p₀.1 p₀.2 < ⊤) :
    ∃ pStar : (ℝ → V → ℝ) × (ℝ → E → ℝ),
      IsProblem1FiniteMinimizer tail head v₀ rhoHat ρ₀ ρ₁ pStar.1 pStar.2 := by
  let Q : ℝ → E → ℝ → ℝ := fun _ e r ↦ edgeGreenshieldsCap (v₀ e) (rhoHat e) r
  obtain ⟨p₀, hp₀_adm, hp₀_lt⟩ := hne
  have hne' : ∃ p₀ ∈ Optimization.AdmissibleContinuousFlows tail head Q ρ₀ ρ₁,
      Optimization.continuousNetworkAction tail head p₀.1 p₀.2 < ⊤ :=
    ⟨p₀, (isProblem1Admissible_iff_admissibleContinuousFlows tail head v₀ rhoHat
      hρ₀ p₀.1 p₀.2).mp hp₀_adm, hp₀_lt⟩
  obtain ⟨pStar, hpStar_mem, hpStar_min, hpStar_lt⟩ :=
    Optimization.exists_isMinOn_continuousNetworkAction tail head Q
      (fun e r _ ↦ aestronglyMeasurable_const (b := edgeGreenshieldsCap (v₀ e) (rhoHat e) r))
      (fun _ _ e ↦ continuousOn_edgeGreenshieldsCap (v₀ e) (rhoHat e))
      (exists_edgeGreenshieldsCap_upper_bound hv₀ hrhoHat)
      (fun _ _ e ↦ concaveOn_edgeGreenshieldsCap (hv₀ e) (hrhoHat e)) ρ₀ ρ₁ hne'
  exact ⟨pStar, ⟨(isProblem1Admissible_iff_admissibleContinuousFlows tail head v₀ rhoHat
    hρ₀ pStar.1 pStar.2).mpr hpStar_mem, fun ρ' m' hadm' ↦ hpStar_min
      ((isProblem1Admissible_iff_admissibleContinuousFlows tail head v₀ rhoHat
        hρ₀ ρ' m').mp hadm')⟩, hpStar_lt⟩

/-- Connected-graph existence of a finite-action minimizer for Problem 1: on a connected
bidirectional network with strictly positive endpoint distributions
$\rho_0, \rho_1 \in \mathcal{P}(\mathcal{G})$ bounded below by $\delta > 0$, if
$\mathcal{Q}_e(\delta) \ge 2$ and $\mathcal{Q}_e(1) \ge 2$ on every edge, then Problem 1
admits a finite-action minimizer. -/
theorem exists_problem1FiniteMinimizer_of_connected {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (tail head : E → V)
    (hconn : (Optimization.underlyingSimpleGraph tail head).Connected)
    (hbidir : ∀ v w : V, (Optimization.underlyingSimpleGraph tail head).Adj v w →
      Nonempty (Optimization.DirectedArrow tail head v w))
    {v₀ rhoHat : E → ℝ} (hv₀ : ∀ e : E, 0 ≤ v₀ e) (hrhoHat : ∀ e : E, 0 < rhoHat e)
    {ρ₀ ρ₁ : V → ℝ} (hρ₀ : ρ₀ ∈ graphProbSpace V) (hρ₁ : ρ₁ ∈ graphProbSpace V)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : ∀ v : V, δ ≤ ρ₀ v ∧ δ ≤ ρ₁ v)
    (hcap_δ : ∀ e : E, 2 ≤ edgeGreenshieldsCap (v₀ e) (rhoHat e) δ)
    (hcap_one : ∀ e : E, 2 ≤ edgeGreenshieldsCap (v₀ e) (rhoHat e) 1) :
    ∃ pStar : (ℝ → V → ℝ) × (ℝ → E → ℝ),
      IsProblem1FiniteMinimizer tail head v₀ rhoHat ρ₀ ρ₁ pStar.1 pStar.2 := by
  have hsum : ∑ v : V, (ρ₁ v - ρ₀ v) = 0 := by
    rw [Finset.sum_sub_distrib, hρ₁.2, hρ₀.2, sub_self]
  obtain ⟨mBase, hm_nn, hm_le, hdiv⟩ :=
    Optimization.exists_nonneg_networkDivergence_eq_of_connected_bidirectional
      tail head hconn hbidir hsum
  have hm_le_two : ∀ e : E, mBase e ≤ 2 := fun e ↦ (hm_le e).trans <| by
    calc
      ∑ v : V, |ρ₁ v - ρ₀ v| ≤ ∑ v : V, (ρ₁ v + ρ₀ v) :=
        Finset.sum_le_sum fun v _ ↦ by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (hρ₁.1 v), abs_of_nonneg (hρ₀.1 v)] using
            abs_sub (ρ₁ v) (ρ₀ v)
      _ = (∑ v : V, ρ₁ v) + ∑ v : V, ρ₀ v := Finset.sum_add_distrib
      _ = 2 := by rw [hρ₁.2, hρ₀.2]; norm_num
  let Q : ℝ → E → ℝ → ℝ := fun _ e r ↦ edgeGreenshieldsCap (v₀ e) (rhoHat e) r
  have hcap_lin : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e : E,
      mBase e ≤ Q t e (Optimization.midpointEdgeDensity tail head ((1 - t) • ρ₀ + t • ρ₁) e) := by
    intro t ht e
    have hmem_simp : (1 - t) • ρ₀ + t • ρ₁ ∈ graphProbSpace V :=
      (convex_graphProbSpace V) hρ₀ hρ₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    set r : ℝ := Optimization.midpointEdgeDensity tail head ((1 - t) • ρ₀ + t • ρ₁) e
    have hr_le_one : r ≤ 1 := Optimization.midpointEdgeDensity_le_one tail head hmem_simp e
    have hδ_le_r : δ ≤ r := by
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hvert : ∀ v : V, δ ≤ ((1 - t) • ρ₀ + t • ρ₁) v := fun v ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          δ = (1 - t) * δ + t * δ := by ring
          _ ≤ (1 - t) * ρ₀ v + t * ρ₁ v :=
            add_le_add (mul_le_mul_of_nonneg_left (hδ_le v).1 h1t)
              (mul_le_mul_of_nonneg_left (hδ_le v).2 ht.1)
      dsimp only [r]; rw [Optimization.midpointEdgeDensity_apply]
      linarith [hvert (tail e), hvert (head e)]
    refine (hm_le_two e).trans ?_
    rcases eq_or_lt_of_le (hδ_le_r.trans hr_le_one) with hδ1 | hδ1
    · have hr_eq : r = 1 := le_antisymm hr_le_one (hδ1 ▸ hδ_le_r)
      dsimp only [Q]; rw [hr_eq]; exact hcap_one e
    · have hden : 0 < 1 - δ := sub_pos.mpr hδ1
      let a : ℝ := (1 - r) / (1 - δ)
      let b : ℝ := (r - δ) / (1 - δ)
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hr_le_one) hden.le
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hδ_le_r) hden.le
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hden.ne']; ring
      have hr_comb : a * δ + b * 1 = r := by dsimp only [a, b]; field_simp [hden.ne']; ring
      have hconc := (concaveOn_edgeGreenshieldsCap (hv₀ e) (hrhoHat e)).2
        (show δ ∈ Set.Ici (0 : ℝ) from hδ_pos.le)
        (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) from zero_le_one) ha hb hab
      simp only [smul_eq_mul, hr_comb] at hconc
      dsimp only [Q]
      calc
        (2 : ℝ) = (a + b) * 2 := by rw [hab, one_mul]
        _ = a * 2 + b * 2 := add_mul a b 2
        _ ≤ a * edgeGreenshieldsCap (v₀ e) (rhoHat e) δ +
              b * edgeGreenshieldsCap (v₀ e) (rhoHat e) 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hcap_δ e) ha)
            (mul_le_mul_of_nonneg_left (hcap_one e) hb)
        _ ≤ edgeGreenshieldsCap (v₀ e) (rhoHat e) r := hconc
  obtain ⟨p₀, hp₀_mem, hp₀_lt⟩ :=
    Optimization.exists_finiteAction_admissibleContinuousFlows_of_pos tail head Q
      (fun v ↦ lt_of_lt_of_le hδ_pos (hδ_le v).1) (fun v ↦ lt_of_lt_of_le hδ_pos (hδ_le v).2)
      mBase hm_nn hdiv hcap_lin
  exact exists_problem1FiniteMinimizer tail head hv₀ hrhoHat hρ₀
    ⟨p₀, (isProblem1Admissible_iff_admissibleContinuousFlows tail head v₀ rhoHat
      hρ₀ p₀.1 p₀.2).mpr hp₀_mem, hp₀_lt⟩

/-- **Proposition 1 (`\label{prop:unique}`)**: Uniqueness of finite-action minimizers of
Problem 1. Whenever $v_0^e \ge 0$, $\hat{\rho}^e > 0$, and $\rho_0 \in \mathcal{P}(\mathcal{G})$,
any finite-action minimizer $(\rho_A, m_A)$ and any minimizer $(\rho_B, m_B)$ satisfy
$\rho_A(t) = \rho_B(t)$ for all $t \in [0, 1]$ and $m_A = m_B$ almost everywhere on $(0, 1]$. -/
theorem proposition1_unique_finiteMinimizer {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (tail head : E → V) (v₀ rhoHat : E → ℝ) (hv₀ : ∀ e : E, 0 ≤ v₀ e)
    (hrhoHat : ∀ e : E, 0 < rhoHat e) {ρ₀ ρ₁ : V → ℝ} (hρ₀ : ρ₀ ∈ graphProbSpace V)
    {ρA ρB : ℝ → V → ℝ} {mA mB : ℝ → E → ℝ}
    (hA : IsProblem1FiniteMinimizer tail head v₀ rhoHat ρ₀ ρ₁ ρA mA)
    (hB : IsProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ ρB mB) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ρA t = ρB t) ∧
      mA =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] mB := by
  let Q : ℝ → E → ℝ → ℝ := fun _ e r ↦ edgeGreenshieldsCap (v₀ e) (rhoHat e) r
  have hiff := @isProblem1Admissible_iff_admissibleContinuousFlows
    _ _ _ _ _ tail head v₀ rhoHat ρ₀ ρ₁ hρ₀
  exact Optimization.unique_isMinOn_continuousNetworkAction tail head Q
    (fun _ _ e ↦ concaveOn_edgeGreenshieldsCap (hv₀ e) (hrhoHat e)) ρ₀ ρ₁ hρ₀.1
    ((hiff ρA mA).mp hA.1.1) ((hiff ρB mB).mp hB.1)
    (fun q hq ↦ hA.1.2 q.1 q.2 ((hiff q.1 q.2).mpr hq))
    (fun q hq ↦ hB.2 q.1 q.2 ((hiff q.1 q.2).mpr hq)) hA.2

/-- Infinite-action non-uniqueness witness for Problem 1: there exists a connected 4-vertex
directed path network with strictly positive Greenshields parameters $(v_0, \hat{\rho})$ and
endpoint distributions $\rho_0, \rho_1 \in \mathcal{P}(\mathcal{G})$ satisfying
`Assumption1Existence` yet admitting two distinct global minimizers of value `⊤`. -/
theorem problem1_infiniteAction_nonuniqueness_witness :
    ∃ (tail head : Fin 3 → Fin 4) (v₀ rhoHat : Fin 3 → ℝ) (ρ₀ ρ₁ : Fin 4 → ℝ),
      (Optimization.underlyingSimpleGraph tail head).Connected ∧
      (∀ e : Fin 3, 0 < v₀ e ∧ 0 < rhoHat e) ∧
      ρ₀ ∈ graphProbSpace (Fin 4) ∧
      ρ₁ ∈ graphProbSpace (Fin 4) ∧
      Assumption1Existence tail head v₀ rhoHat ρ₀ ρ₁ ∧
      ∃ pA pB : (ℝ → Fin 4 → ℝ) × (ℝ → Fin 3 → ℝ),
        IsProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ pA.1 pA.2 ∧
        IsProblem1Minimizer tail head v₀ rhoHat ρ₀ ρ₁ pB.1 pB.2 ∧
        pA ≠ pB := by
  obtain ⟨tail, head, v₀, rhoHat, ρ₀, ρ₁, hconn, hpos, hρ₀, hρ₁, _, pA, pB,
    hpA_mem, hpB_mem, hpA_min, hpB_min, hpAB⟩ :=
    Optimization.exists_two_infiniteAction_minimizers_continuousFlows
  have hiff := @isProblem1Admissible_iff_admissibleContinuousFlows
    _ _ _ _ _ tail head v₀ rhoHat ρ₀ ρ₁ hρ₀
  have hpA_adm := (hiff pA.1 pA.2).mpr hpA_mem
  have hpB_adm := (hiff pB.1 pB.2).mpr hpB_mem
  exact ⟨tail, head, v₀, rhoHat, ρ₀, ρ₁, hconn, hpos, hρ₀, hρ₁, ⟨pA, hpA_adm⟩, pA, pB,
    ⟨hpA_adm, fun ρ' m' h ↦ hpA_min ((hiff ρ' m').mp h)⟩,
    ⟨hpB_adm, fun ρ' m' h ↦ hpB_min ((hiff ρ' m').mp h)⟩, hpAB⟩

end Papers.arxiv_2511_00500

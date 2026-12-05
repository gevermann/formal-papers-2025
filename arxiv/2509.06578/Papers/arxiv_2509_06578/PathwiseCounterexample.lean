module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongnuan Tian, Rob Shone, "Stochastic
   dynamic job scheduling with interruptible setup and processing times: An approach based on
   queueing control", arXiv:2509.06578, https://arxiv.org/abs/2509.06578. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06578.PathwiseConsistency

/-!
# Seven-Vertex Cyclic Counterexample to Unconditional $M$-Step Pathwise Bounds

Constructs a subcritical connected 7-vertex cyclic scheduling network `cyclicCounterexampleNet`
(`M = 3`, `|N| = 5`, `K = 1`) on which the $K$-stop heuristic switches target demand points midway
along an intermediate-stage traversal (`2 → 3 → 4 → 5 → 1`, taking `4 > 3 = M` switches) and whose
expected switching time strictly exceeds
$\frac{M}{\tau}\left(\frac{\Lambda + \tau}{\tau}\right)^{2(M-1)}$, showing that the tree /
$M \le 1$ hypothesis in Theorem 3.3 and Corollary 3.4 is sharp (`arXiv:2509.06578`,
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2509_06578

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

section CyclicCounterexample

/-- Boolean adjacency table of the 7-vertex cyclic counterexample graph. -/
@[expose]
def cyclicEdgeBool (u v : Fin 7) : Bool :=
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 4) || (u == 4 && v == 3) ||
  (u == 4 && v == 0) || (u == 0 && v == 4) ||
  (u == 4 && v == 5) || (u == 5 && v == 4) ||
  (u == 5 && v == 1) || (u == 1 && v == 5) ||
  (u == 2 && v == 6) || (u == 6 && v == 2) ||
  (u == 6 && v == 5) || (u == 5 && v == 6)

/-- Seven-vertex connected graph containing the 5-cycle `2--3--4--5--6--2` and pendant demand
leaves `0` (attached to `4`) and `1` (attached to `5`). -/
@[expose]
def cyclicCounterexampleGraph : SimpleGraph (Fin 7) where
  Adj u v := cyclicEdgeBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency instance on `cyclicCounterexampleGraph`. -/
instance instDecidableRelCyclicCounterexampleAdj : DecidableRel cyclicCounterexampleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (cyclicEdgeBool u v = true))

private lemma cyclicCounterexampleGraph_connected : cyclicCounterexampleGraph.Connected := by
  have hreach4 : ∀ v : Fin 7, cyclicCounterexampleGraph.Reachable 4 v := fun v ↦ by
    fin_cases v
    · exact (Walk.cons (by decide : cyclicCounterexampleGraph.Adj 4 0) .nil).reachable
    · exact (Walk.cons (by decide : cyclicCounterexampleGraph.Adj 4 5)
        (Walk.cons (by decide : cyclicCounterexampleGraph.Adj 5 1) .nil)).reachable
    · exact (Walk.cons (by decide : cyclicCounterexampleGraph.Adj 4 3)
        (Walk.cons (by decide : cyclicCounterexampleGraph.Adj 3 2) .nil)).reachable
    · exact (Walk.cons (by decide : cyclicCounterexampleGraph.Adj 4 3) .nil).reachable
    · exact Reachable.rfl
    · exact (Walk.cons (by decide : cyclicCounterexampleGraph.Adj 4 5) .nil).reachable
    · exact (Walk.cons (by decide : cyclicCounterexampleGraph.Adj 4 5)
        (Walk.cons (by decide : cyclicCounterexampleGraph.Adj 5 6) .nil)).reachable
  exact ⟨fun u v ↦ (hreach4 u).symm.trans (hreach4 v)⟩

/-- Seven-vertex subcritical cyclic scheduling network (`0, 1` demand points; `2, 3, 4, 5, 6`
intermediate stages; uniformization step $\Delta = 1$). -/
noncomputable def cyclicCounterexampleNet : SchedulingNetwork (Fin 7) where
  graph := cyclicCounterexampleGraph
  connected := cyclicCounterexampleGraph_connected
  demandPoints := {0, 1}
  demandPoints_nonempty := ⟨0, by decide⟩
  arrivalRate := fun _ ↦ 1 / 1002
  serviceRate := fun v ↦ if v = 0 then 200 / 1002 else 500 / 1002
  holdingCost := fun v ↦ if v = 0 then 10 else 8
  switchRate := 1000 / 1002
  arrivalRate_pos := fun _ _ ↦ by norm_num
  serviceRate_pos := fun v _ ↦ by split_ifs <;> norm_num
  holdingCost_pos := fun v _ ↦ by split_ifs <;> norm_num
  switchRate_pos := by norm_num

/-- Initial intermediate-stage state $\mathbf{x}_0 = (2, (100, 1))$ on `cyclicCounterexampleNet`. -/
def cyclicInitialState : State cyclicCounterexampleNet where
  loc := 2
  queue := fun i ↦ if i.1 = 0 then 100 else 1

@[simp]
lemma cyclicInitialState_loc : cyclicInitialState.loc = 2 := by rfl

lemma cyclicInitialState_loc_mem_intermediateStages :
    cyclicInitialState.loc ∈ cyclicCounterexampleNet.intermediateStages := by
  rw [cyclicCounterexampleNet.mem_intermediateStages_iff]
  change (2 : Fin 7) ∉ ({0, 1} : Finset (Fin 7)); decide

/-- `cyclicCounterexampleNet.graph` contains a cycle (`2--3--4--5` vs `2--6--5`) and is therefore
neither acyclic nor a tree. -/
theorem cyclicCounterexampleNet_not_isAcyclic : ¬ cyclicCounterexampleNet.graph.IsAcyclic := by
  let p₁ : cyclicCounterexampleGraph.Walk 2 5 :=
    .cons (by decide : cyclicCounterexampleGraph.Adj 2 3)
      (.cons (by decide : cyclicCounterexampleGraph.Adj 3 4)
        (.cons (by decide : cyclicCounterexampleGraph.Adj 4 5) .nil))
  let p₂ : cyclicCounterexampleGraph.Walk 2 5 :=
    .cons (by decide : cyclicCounterexampleGraph.Adj 2 6)
      (.cons (by decide : cyclicCounterexampleGraph.Adj 6 5) .nil)
  have hp₁ : p₁.IsPath := by rw [Walk.isPath_def]; decide
  have hp₂ : p₂.IsPath := by rw [Walk.isPath_def]; decide
  intro hacyc
  have heq := (hacyc.subsingleton_path (2 : Fin 7) 5).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
  have hlen : p₁.length = p₂.length := congr_arg (fun q ↦ q.1.length) heq
  exact absurd hlen (by decide)

theorem cyclicCounterexampleNet_not_isTree : ¬ cyclicCounterexampleNet.graph.IsTree :=
  fun htree ↦ cyclicCounterexampleNet_not_isAcyclic htree.isAcyclic

private def cyclicD0 : cyclicCounterexampleNet.DemandPoint := ⟨0, by decide⟩
private def cyclicD1 : cyclicCounterexampleNet.DemandPoint := ⟨1, by decide⟩

@[simp] private lemma coe_cyclicD0 : (cyclicD0 : Fin 7) = 0 := rfl
@[simp] private lemma coe_cyclicD1 : (cyclicD1 : Fin 7) = 1 := rfl

private lemma cyclicD0_ne_cyclicD1 : cyclicD0 ≠ cyclicD1 := fun h ↦ by
  have : (0 : Fin 7) = 1 := congr_arg Subtype.val h
  exact absurd this (by decide)

private lemma cyclic_demandPoint_eq (j : cyclicCounterexampleNet.DemandPoint) :
    j = cyclicD0 ∨ j = cyclicD1 := by
  have hv : j.1 ∈ ({0, 1} : Finset (Fin 7)) := j.2
  rcases Finset.mem_insert.mp hv with h0 | h1
  · exact Or.inl (Subtype.ext h0)
  · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h1))

private lemma univ_cyclicDemandPoint :
    (Finset.univ : Finset cyclicCounterexampleNet.DemandPoint) = {cyclicD0, cyclicD1} := by
  ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact cyclic_demandPoint_eq j

private lemma cyclic_lam_d0 : cyclicCounterexampleNet.lam cyclicD0 = 1 / 1002 := by
  rw [cyclicCounterexampleNet.lam_def]; rfl
private lemma cyclic_lam_d1 : cyclicCounterexampleNet.lam cyclicD1 = 1 / 1002 := by
  rw [cyclicCounterexampleNet.lam_def]; rfl
private lemma cyclic_mu_d0 : cyclicCounterexampleNet.mu cyclicD0 = 200 / 1002 := by
  rw [cyclicCounterexampleNet.mu_def]
  change (if (0 : Fin 7) = 0 then (200 : ℝ) / 1002 else 500 / 1002) = _; simp
private lemma cyclic_mu_d1 : cyclicCounterexampleNet.mu cyclicD1 = 500 / 1002 := by
  rw [cyclicCounterexampleNet.mu_def]
  change (if (1 : Fin 7) = 0 then (200 : ℝ) / 1002 else 500 / 1002) = _; simp
private lemma cyclic_cost_d0 : cyclicCounterexampleNet.cost cyclicD0 = 10 := by
  rw [cyclicCounterexampleNet.cost_def]
  change (if (0 : Fin 7) = 0 then (10 : ℝ) else 8) = _; simp
private lemma cyclic_cost_d1 : cyclicCounterexampleNet.cost cyclicD1 = 8 := by
  rw [cyclicCounterexampleNet.cost_def]
  change (if (1 : Fin 7) = 0 then (10 : ℝ) else 8) = _; simp
private lemma cyclic_switchRate : cyclicCounterexampleNet.switchRate = 1000 / 1002 := by rfl

theorem cyclicCounterexampleNet_totalArrivalRate :
    cyclicCounterexampleNet.totalArrivalRate = 2 / 1002 := by
  rw [cyclicCounterexampleNet.totalArrivalRate_def, univ_cyclicDemandPoint,
    Finset.sum_pair cyclicD0_ne_cyclicD1, cyclic_lam_d0, cyclic_lam_d1]
  norm_num

/-- `cyclicCounterexampleNet` is strictly subcritical with $\rho = 7 / 1000 < 1$. -/
theorem cyclicCounterexampleNet_trafficIntensity :
    cyclicCounterexampleNet.trafficIntensity = 7 / 1000 := by
  rw [cyclicCounterexampleNet.trafficIntensity_def, univ_cyclicDemandPoint,
    Finset.sum_pair cyclicD0_ne_cyclicD1, cyclic_lam_d0, cyclic_lam_d1, cyclic_mu_d0, cyclic_mu_d1]
  norm_num

theorem cyclicCounterexampleNet_subcritical (i : cyclicCounterexampleNet.DemandPoint) :
    cyclicCounterexampleNet.lam i < cyclicCounterexampleNet.mu i :=
  cyclicCounterexampleNet.lam_lt_mu_of_trafficIntensity_lt_one
    (by rw [cyclicCounterexampleNet_trafficIntensity]; norm_num) i

/-- Uniformization time step $\Delta = 1$ on `cyclicCounterexampleNet`. -/
theorem cyclicCounterexampleNet_uniformizationStep :
    cyclicCounterexampleNet.uniformizationStep = 1 := by
  have hmax : cyclicCounterexampleNet.maxServiceSwitchRate = 1000 / 1002 := by
    rw [cyclicCounterexampleNet.maxServiceSwitchRate_def, cyclic_switchRate]
    refine max_eq_right (Finset.sup'_le _ _ fun j _ ↦ ?_)
    rcases cyclic_demandPoint_eq j with rfl | rfl
    · rw [cyclic_mu_d0]; norm_num
    · rw [cyclic_mu_d1]; norm_num
  rw [cyclicCounterexampleNet.uniformizationStep_def, cyclicCounterexampleNet_totalArrivalRate,
    hmax]
  norm_num

private lemma cyclic_dist_eq_two {u v w : Fin 7} (hne : u ≠ w)
    (hnadj : ¬ cyclicCounterexampleGraph.Adj u w) (h1 : cyclicCounterexampleGraph.Adj u v)
    (h2 : cyclicCounterexampleGraph.Adj v w) : cyclicCounterexampleGraph.dist u w = 2 := by
  have hle : cyclicCounterexampleGraph.dist u w ≤ 2 :=
    SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 .nil))
  have hne0 : cyclicCounterexampleGraph.dist u w ≠ 0 :=
    fun h0 ↦ hne (cyclicCounterexampleGraph_connected.dist_eq_zero_iff.mp h0)
  have hne1 : cyclicCounterexampleGraph.dist u w ≠ 1 :=
    fun h ↦ hnadj (SimpleGraph.dist_eq_one_iff_adj.mp h)
  omega

private lemma cyclic_dist_leaf {u leaf stem : Fin 7} (hu : u ≠ leaf)
    (huniq : ∀ z : Fin 7, cyclicCounterexampleGraph.Adj leaf z ↔ z = stem) :
    cyclicCounterexampleGraph.dist u leaf = cyclicCounterexampleGraph.dist u stem + 1 := by
  have hstep := cyclicCounterexampleNet.dist_shortestPathNext_add_one hu.symm
  have hadj := cyclicCounterexampleNet.adj_shortestPathNext_of_ne hu.symm
  have hnext : cyclicCounterexampleNet.shortestPathNext leaf u = stem := (huniq _).mp hadj
  change cyclicCounterexampleGraph.dist _ u + 1 = cyclicCounterexampleGraph.dist leaf u at hstep
  rw [hnext, SimpleGraph.dist_comm (u := stem), SimpleGraph.dist_comm (u := leaf)] at hstep
  exact hstep.symm

private lemma cyclic_dist_table :
    cyclicCounterexampleGraph.dist 2 0 = 3 ∧ cyclicCounterexampleGraph.dist 3 0 = 2 ∧
    cyclicCounterexampleGraph.dist 4 0 = 1 ∧ cyclicCounterexampleGraph.dist 5 0 = 2 ∧
    cyclicCounterexampleGraph.dist 6 0 = 3 ∧ cyclicCounterexampleGraph.dist 2 1 = 3 ∧
    cyclicCounterexampleGraph.dist 3 1 = 3 ∧ cyclicCounterexampleGraph.dist 4 1 = 2 ∧
    cyclicCounterexampleGraph.dist 5 1 = 1 ∧ cyclicCounterexampleGraph.dist 6 1 = 2 := by
  have hleaf0 : ∀ z : Fin 7, cyclicCounterexampleGraph.Adj 0 z ↔ z = 4 := by decide
  have hleaf1 : ∀ z : Fin 7, cyclicCounterexampleGraph.Adj 1 z ↔ z = 5 := by decide
  have hd24 : cyclicCounterexampleGraph.dist 2 4 = 2 :=
    cyclic_dist_eq_two (by decide) (by decide) (v := 3) (by decide) (by decide)
  have hd64 : cyclicCounterexampleGraph.dist 6 4 = 2 :=
    cyclic_dist_eq_two (by decide) (by decide) (v := 5) (by decide) (by decide)
  have hd25 : cyclicCounterexampleGraph.dist 2 5 = 2 :=
    cyclic_dist_eq_two (by decide) (by decide) (v := 6) (by decide) (by decide)
  have hd35 : cyclicCounterexampleGraph.dist 3 5 = 2 :=
    cyclic_dist_eq_two (by decide) (by decide) (v := 4) (by decide) (by decide)
  have hd34 : cyclicCounterexampleGraph.dist 3 4 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd54 : cyclicCounterexampleGraph.dist 5 4 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd45 : cyclicCounterexampleGraph.dist 4 5 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd65 : cyclicCounterexampleGraph.dist 6 5 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  refine ⟨?_, ?_, SimpleGraph.dist_eq_one_iff_adj.mpr (by decide), ?_, ?_,
    ?_, ?_, ?_, SimpleGraph.dist_eq_one_iff_adj.mpr (by decide), ?_⟩
  · rw [cyclic_dist_leaf (by decide) hleaf0, hd24]
  · rw [cyclic_dist_leaf (by decide) hleaf0, hd34]
  · rw [cyclic_dist_leaf (by decide) hleaf0, hd54]
  · rw [cyclic_dist_leaf (by decide) hleaf0, hd64]
  · rw [cyclic_dist_leaf (by decide) hleaf1, hd25]
  · rw [cyclic_dist_leaf (by decide) hleaf1, hd35]
  · rw [cyclic_dist_leaf (by decide) hleaf1, hd45]
  · rw [cyclic_dist_leaf (by decide) hleaf1, hd65]

/-- Maximum intermediate-to-demand graph distance $M = 3$ on `cyclicCounterexampleNet`. -/
theorem cyclicCounterexampleNet_maxIntermDist : cyclicCounterexampleNet.maxIntermDist = 3 := by
  rcases cyclic_dist_table with ⟨hd20, hd30, hd40, hd50, hd60, hd21, hd31, hd41, hd51, hd61⟩
  refine le_antisymm ?_ ?_
  · rw [cyclicCounterexampleNet.maxIntermDist_def]
    refine Finset.sup_le fun p hp ↦ ?_
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp hp; clear hp
    rw [cyclicCounterexampleNet.mem_intermediateStages_iff] at hu
    rcases p with ⟨u, w⟩
    change u ∉ ({0, 1} : Finset (Fin 7)) at hu
    change w ∈ ({0, 1} : Finset (Fin 7)) at hw
    have hu_or : u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by revert u hu; decide
    have hw_or : w = 0 ∨ w = 1 := by revert w hw; decide
    change cyclicCounterexampleGraph.dist u w ≤ 3
    rcases hu_or with rfl | rfl | rfl | rfl | rfl <;> rcases hw_or with rfl | rfl <;> omega
  · have hle := cyclicCounterexampleNet.dist_le_maxIntermDist
      cyclicInitialState_loc_mem_intermediateStages cyclicD0.2
    change cyclicCounterexampleGraph.dist 2 0 ≤ _ at hle
    omega

private lemma cyclic_shortestPathNext_steps :
    cyclicCounterexampleNet.shortestPathNext 2 0 = 3 ∧
    cyclicCounterexampleNet.shortestPathNext 3 0 = 4 ∧
    cyclicCounterexampleNet.shortestPathNext 4 1 = 5 ∧
    cyclicCounterexampleNet.shortestPathNext 5 1 = 1 := by
  rcases cyclic_dist_table with ⟨hd20, hd30, hd40, hd50, hd60, hd21, hd31, hd41, hd51, hd61⟩
  have huniq : ∀ {u w z : Fin 7}, u ≠ w →
      (∀ y : Fin 7, cyclicCounterexampleGraph.Adj u y →
        cyclicCounterexampleGraph.dist y w + 1 = cyclicCounterexampleGraph.dist u w → y = z) →
      cyclicCounterexampleNet.shortestPathNext u w = z := fun {u w z} hne hall ↦
    hall _ (cyclicCounterexampleNet.adj_shortestPathNext_of_ne hne)
      (cyclicCounterexampleNet.dist_shortestPathNext_add_one hne)
  refine ⟨huniq (by decide) fun y hadj hd ↦ ?_, huniq (by decide) fun y hadj hd ↦ ?_,
    huniq (by decide) fun y hadj hd ↦ ?_, huniq (by decide) fun y hadj hd ↦ ?_⟩
  · have hy : y = 3 ∨ y = 6 := by clear hd; revert y hadj; decide
    rcases hy with rfl | rfl <;> omega
  · have hy : y = 2 ∨ y = 4 := by clear hd; revert y hadj; decide
    rcases hy with rfl | rfl <;> omega
  · have hd01 : cyclicCounterexampleGraph.dist 0 1 = 3 := by
      have hleaf1 : ∀ z : Fin 7, cyclicCounterexampleGraph.Adj 1 z ↔ z = 5 := by decide
      have hd05 : cyclicCounterexampleGraph.dist 0 5 = 2 :=
        cyclic_dist_eq_two (by decide) (by decide) (v := 4) (by decide) (by decide)
      rw [cyclic_dist_leaf (by decide) hleaf1, hd05]
    have hy : y = 0 ∨ y = 3 ∨ y = 5 := by clear hd; revert y hadj; decide
    rcases hy with rfl | rfl | rfl <;> omega
  · have hy : y = 1 ∨ y = 4 ∨ y = 6 := by clear hd; revert y hadj; decide
    rcases hy with rfl | rfl | rfl <;> omega

private lemma cyclic_mem_kStopEligible_one {x : State cyclicCounterexampleNet}
    (hx : x.loc ∈ cyclicCounterexampleNet.intermediateStages)
    (hq : x.queue = cyclicInitialState.queue) :
    ∀ s, s ∈ cyclicCounterexampleNet.kStopEligible 1 x ↔ s = [cyclicD0] ∨ s = [cyclicD1] := by
  classical
  have hcand_iff : ∀ s, s ∈ cyclicCounterexampleNet.candidateSeqs 1 x ↔
      s = [cyclicD0] ∨ s = [cyclicD1] := fun s ↦ by
    constructor
    · intro hs
      rcases cyclicCounterexampleNet.mem_candidateSeqs_iff.mp hs with ⟨h1, hle1, _⟩
      cases s with
      | nil => simp at h1
      | cons j tail =>
        have ht : tail = [] := by cases tail with | nil => rfl | cons _ _ => simp at hle1
        subst ht
        exact (cyclic_demandPoint_eq j).imp (congr_arg fun u ↦ [u]) (congr_arg fun u ↦ [u])
    · rintro (rfl | rfl) <;>
        exact cyclicCounterexampleNet.singleton_mem_candidateSeqs_iff.mpr ⟨le_rfl, fun h ↦
          (cyclicCounterexampleNet.mem_intermediateStages_iff.mp hx) (h ▸ Subtype.coe_prop _)⟩
  have hsigma1 : ∀ j ∈ ({cyclicD0, cyclicD1} : Finset cyclicCounterexampleNet.DemandPoint),
      [j] ∈ cyclicCounterexampleNet.kStopSigma1 1 x := fun j _ ↦ by
    have hcand : [j] ∈ cyclicCounterexampleNet.candidateSeqs 1 x :=
      (hcand_iff [j]).mpr ((cyclic_demandPoint_eq j).imp (congr_arg fun u ↦ [u])
        (congr_arg fun u ↦ [u]))
    have hne : (j : Fin 7) ≠ x.loc := (cyclicCounterexampleNet.mem_candidateSeqs_iff.mp hcand).2.2.2
      j rfl
    have hderiv := cyclicCounterexampleNet.deriv_seqAvgReward_singleton_nonpos
      cyclicCounterexampleNet_subcritical x hne le_rfl
    have hd_le : (cyclicCounterexampleNet.graph.dist x.loc (j : Fin 7) : ℝ) ≤ 3 := by
      exact_mod_cast cyclicCounterexampleNet_maxIntermDist ▸
        cyclicCounterexampleNet.dist_le_maxIntermDist hx j.2
    have hξ : cyclicCounterexampleNet.trafficIntensity ≤
        cyclicCounterexampleNet.seqWorkProp x [j] 0 := by
      rw [cyclicCounterexampleNet_trafficIntensity,
        cyclicCounterexampleNet.seqWorkProp_singleton_eq cyclicCounterexampleNet_subcritical x j 0,
        zero_add, hq, cyclic_switchRate]
      have hd0 : (0 : ℝ) ≤ cyclicCounterexampleNet.graph.dist x.loc (j : Fin 7) :=
        Nat.cast_nonneg _
      rcases cyclic_demandPoint_eq j with rfl | rfl
      · have hq0 : cyclicInitialState.queue cyclicD0 = 100 := rfl
        rw [hq0, cyclic_lam_d0, cyclic_mu_d0]; rw [le_div_iff₀ (by linarith)]; linarith
      · have hq1 : cyclicInitialState.queue cyclicD1 = 1 := rfl
        rw [hq1, cyclic_lam_d1, cyclic_mu_d1]; rw [le_div_iff₀ (by linarith)]; linarith
    have hγ := (cyclicCounterexampleNet.gammaThreshold_le_seqAvgReward_iff
      cyclicCounterexampleNet_subcritical x [j]
      (Or.inl ⟨by simp, fun u hu ↦ by injection hu with hu'; exact hu' ▸ hne⟩) le_rfl).mpr hξ
    rw [cyclicCounterexampleNet.kStopSigma1_def, cyclicCounterexampleNet.mem_sigma1On_iff]
    exact ⟨hcand, hderiv, hγ, Or.inl rfl⟩
  have hne1 : (cyclicCounterexampleNet.kStopSigma1 1 x).Nonempty :=
    ⟨[cyclicD0], hsigma1 cyclicD0 (by simp)⟩
  have helig : cyclicCounterexampleNet.kStopEligible 1 x =
      cyclicCounterexampleNet.kStopSigma1 1 x := by
    have hne1' := hne1; rw [cyclicCounterexampleNet.kStopSigma1_def] at hne1'
    rw [cyclicCounterexampleNet.kStopEligible_def, cyclicCounterexampleNet.kStopSigma1_def,
      cyclicCounterexampleNet.eligibleSeqsOn_of_notMem_demandPoints _
        (cyclicCounterexampleNet.mem_intermediateStages_iff.mp hx), ite_eq_left hne1']
  intro s; rw [helig]; constructor
  · intro hs; exact (hcand_iff s).mp
      (cyclicCounterexampleNet.mem_sigma1On_iff.mp
        ((cyclicCounterexampleNet.kStopSigma1_def 1 x) ▸ hs)).1
  · rintro (rfl | rfl)
    · exact hsigma1 cyclicD0 (by simp)
    · exact hsigma1 cyclicD1 (by simp)

private lemma cyclic_kStopPolicy_of_reward_lt {x : State cyclicCounterexampleNet}
    (hx : x.loc ∈ cyclicCounterexampleNet.intermediateStages)
    (hq : x.queue = cyclicInitialState.queue)
    {jWin jLose : cyclicCounterexampleNet.DemandPoint}
    (hpair : (jWin = cyclicD0 ∧ jLose = cyclicD1) ∨ (jWin = cyclicD1 ∧ jLose = cyclicD0))
    (hlt : cyclicCounterexampleNet.seqAvgReward x [jLose] 0 <
      cyclicCounterexampleNet.seqAvgReward x [jWin] 0) :
    cyclicCounterexampleNet.kStopPolicy 1 x =
      cyclicCounterexampleNet.shortestPathNext x.loc (jWin : Fin 7) := by
  classical
  have helig := cyclic_mem_kStopEligible_one hx hq
  have hwin_mem : [jWin] ∈ cyclicCounterexampleNet.kStopEligible 1 x :=
    (helig [jWin]).mpr (hpair.imp (fun h ↦ congr_arg (fun u ↦ [u]) h.1)
      (fun h ↦ congr_arg (fun u ↦ [u]) h.1))
  have hσ : (cyclicCounterexampleNet.kStopEligible 1 x).Nonempty := ⟨[jWin], hwin_mem⟩
  have hbest : ∀ hne : (cyclicCounterexampleNet.kStopEligible 1 x).Nonempty,
      cyclicCounterexampleNet.selectBestSeq x (cyclicCounterexampleNet.kStopEligible 1 x) hne =
        [jWin] := fun hne ↦ by
    let sStar := cyclicCounterexampleNet.selectBestSeq x
      (cyclicCounterexampleNet.kStopEligible 1 x) hne
    have hsStar_or : sStar = [jWin] ∨ sStar = [jLose] := by
      rcases (helig sStar).mp (cyclicCounterexampleNet.selectBestSeq_mem x _ hne) with h0 | h1
      · exact hpair.elim (fun ⟨h, _⟩ ↦ Or.inl (h ▸ h0)) (fun ⟨_, h⟩ ↦ Or.inr (h ▸ h0))
      · exact hpair.elim (fun ⟨_, h⟩ ↦ Or.inr (h ▸ h1)) (fun ⟨h, _⟩ ↦ Or.inl (h ▸ h1))
    have hle : cyclicCounterexampleNet.seqAvgReward x [jWin] 0 ≤
        cyclicCounterexampleNet.seqAvgReward x sStar 0 :=
      cyclicCounterexampleNet.seqAvgReward_le_selectBestSeq x _ hne hwin_mem
    exact hsStar_or.resolve_right fun heq ↦ by rw [heq] at hle; linarith
  rw [cyclicCounterexampleNet.kStopPolicy_apply, cyclicCounterexampleNet.seqHeuristicActionOn_def]
  simp_rw [← cyclicCounterexampleNet.kStopEligible_def]
  rw [dite_eq_left hσ, hbest]
  rfl

private lemma cyclic_psi_d0 {x : State cyclicCounterexampleNet}
    (hq : x.queue = cyclicInitialState.queue) :
    cyclicCounterexampleNet.seqAvgReward x [cyclicD0] 0 =
      (2000 / 1002) * ((100 + (1 / 1002) *
        ((cyclicCounterexampleGraph.dist x.loc 0 : ℝ) / (1000 / 1002))) /
        (100 + (200 / 1002) * ((cyclicCounterexampleGraph.dist x.loc 0 : ℝ) / (1000 / 1002)))) := by
  have hq0 : cyclicInitialState.queue cyclicD0 = 100 := rfl
  have hg : cyclicCounterexampleNet.graph = cyclicCounterexampleGraph := rfl
  rw [cyclicCounterexampleNet.seqAvgReward_singleton_eq cyclicCounterexampleNet_subcritical x
      cyclicD0 0, zero_add, hq, hq0, cyclic_cost_d0, cyclic_mu_d0, cyclic_lam_d0,
      cyclic_switchRate, coe_cyclicD0, hg]
  ring_nf

private lemma cyclic_psi_d1 {x : State cyclicCounterexampleNet}
    (hq : x.queue = cyclicInitialState.queue) :
    cyclicCounterexampleNet.seqAvgReward x [cyclicD1] 0 =
      (4000 / 1002) * ((1 + (1 / 1002) *
        ((cyclicCounterexampleGraph.dist x.loc 1 : ℝ) / (1000 / 1002))) /
        (1 + (500 / 1002) * ((cyclicCounterexampleGraph.dist x.loc 1 : ℝ) / (1000 / 1002)))) := by
  have hq1 : cyclicInitialState.queue cyclicD1 = 1 := rfl
  have hg : cyclicCounterexampleNet.graph = cyclicCounterexampleGraph := rfl
  rw [cyclicCounterexampleNet.seqAvgReward_singleton_eq cyclicCounterexampleNet_subcritical x
      cyclicD1 0, zero_add, hq, hq1, cyclic_cost_d1, cyclic_mu_d1, cyclic_lam_d1,
      cyclic_switchRate, coe_cyclicD1, hg]
  ring_nf

/-- Arrival-free $1$-stop trajectory from `cyclicInitialState` traverses `2 → 3 → 4 → 5 → 1`,
redirecting from target `0` to target `1` upon reaching node `4` (`4 > 3 = M` switches). -/
theorem cyclicCounterexample_arrivalFreeTraj_locs :
    (cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState 0).loc = 2 ∧
    (cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState 1).loc = 3 ∧
    (cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState 2).loc = 4 ∧
    (cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState 3).loc = 5 ∧
    (cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState 4).loc = 1 := by
  rcases cyclic_dist_table with ⟨hd20, hd30, hd40, hd50, _, hd21, hd31, hd41, hd51, _⟩
  rcases cyclic_shortestPathNext_steps with ⟨hs20, hs30, hs41, hs51⟩
  let x := fun k ↦ cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState k
  have hq : ∀ k, (x k).queue = cyclicInitialState.queue :=
    cyclicCounterexampleNet.arrivalFreeTraj_queue 1 cyclicInitialState
  have hmem : ∀ {v : Fin 7}, v ∈ ({2, 3, 4, 5} : Finset (Fin 7)) →
      v ∈ cyclicCounterexampleNet.intermediateStages := fun {v} hv ↦ by
    rw [cyclicCounterexampleNet.mem_intermediateStages_iff]
    change v ∉ ({0, 1} : Finset (Fin 7)); revert v hv; decide
  have hx0 : (x 0).loc = 2 := rfl
  have hx1 : (x 1).loc = 3 := by
    have hint : (x 0).loc ∈ cyclicCounterexampleNet.intermediateStages := hx0 ▸ hmem (by decide)
    dsimp only [x]; rw [cyclicCounterexampleNet.arrivalFreeTraj_succ, State.moveTo_loc,
      cyclic_kStopPolicy_of_reward_lt hint (hq 0) (Or.inl ⟨rfl, rfl⟩), hx0, coe_cyclicD0, hs20]
    rw [cyclic_psi_d0 (hq 0), cyclic_psi_d1 (hq 0), hx0, hd20, hd21]; norm_num
  have hx2 : (x 2).loc = 4 := by
    have hint : (x 1).loc ∈ cyclicCounterexampleNet.intermediateStages := hx1 ▸ hmem (by decide)
    dsimp only [x]; rw [cyclicCounterexampleNet.arrivalFreeTraj_succ, State.moveTo_loc,
      cyclic_kStopPolicy_of_reward_lt hint (hq 1) (Or.inl ⟨rfl, rfl⟩), hx1, coe_cyclicD0, hs30]
    rw [cyclic_psi_d0 (hq 1), cyclic_psi_d1 (hq 1), hx1, hd30, hd31]; norm_num
  have hx3 : (x 3).loc = 5 := by
    have hint : (x 2).loc ∈ cyclicCounterexampleNet.intermediateStages := hx2 ▸ hmem (by decide)
    dsimp only [x]; rw [cyclicCounterexampleNet.arrivalFreeTraj_succ, State.moveTo_loc,
      cyclic_kStopPolicy_of_reward_lt hint (hq 2) (Or.inr ⟨rfl, rfl⟩), hx2, coe_cyclicD1, hs41]
    rw [cyclic_psi_d0 (hq 2), cyclic_psi_d1 (hq 2), hx2, hd40, hd41]; norm_num
  have hx4 : (x 4).loc = 1 := by
    have hint : (x 3).loc ∈ cyclicCounterexampleNet.intermediateStages := hx3 ▸ hmem (by decide)
    dsimp only [x]; rw [cyclicCounterexampleNet.arrivalFreeTraj_succ, State.moveTo_loc,
      cyclic_kStopPolicy_of_reward_lt hint (hq 3) (Or.inr ⟨rfl, rfl⟩), hx3, coe_cyclicD1, hs51]
    rw [cyclic_psi_d0 (hq 3), cyclic_psi_d1 (hq 3), hx3, hd50, hd51]; norm_num
  exact ⟨hx0, hx1, hx2, hx3, hx4⟩

/-- Arrival-free hitting takes `4` switches, strictly exceeding `M = 3`. -/
theorem cyclicCounterexample_arrivalFreeHittingSteps :
    cyclicCounterexampleNet.arrivalFreeHittingSteps 1 le_rfl cyclicCounterexampleNet_subcritical
      cyclicInitialState = 4 := by
  rcases cyclicCounterexample_arrivalFreeTraj_locs with ⟨hx0, hx1, hx2, hx3, hx4⟩
  set m := cyclicCounterexampleNet.arrivalFreeHittingSteps 1 le_rfl
    cyclicCounterexampleNet_subcritical cyclicInitialState
  have hhit_D : (cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState m).loc ∈
      cyclicCounterexampleNet.demandPoints := by
    rw [cyclicCounterexampleNet.arrivalFreeTraj_hitting_loc]
    exact (cyclicCounterexampleNet.arrivalFreeTarget 1 le_rfl
      cyclicCounterexampleNet_subcritical cyclicInitialState).2
  have hnot_lt : ¬ m < 4 := fun hlt ↦ by
    have hnot : ∀ v ∈ ({2, 3, 4, 5} : Finset (Fin 7)),
        v ∉ cyclicCounterexampleNet.demandPoints := by
      intro v hv; change v ∉ ({0, 1} : Finset (Fin 7)); revert v hv; decide
    interval_cases m
    · exact hnot _ (by decide) (hx0 ▸ hhit_D)
    · exact hnot _ (by decide) (hx1 ▸ hhit_D)
    · exact hnot _ (by decide) (hx2 ▸ hhit_D)
    · exact hnot _ (by decide) (hx3 ▸ hhit_D)
  have hnot_gt : ¬ 4 < m := fun hgt ↦ by
    have hint := cyclicCounterexampleNet.arrivalFreeTraj_mem_interm_of_lt le_rfl
      cyclicCounterexampleNet_subcritical cyclicInitialState hgt
    exact (cyclicCounterexampleNet.mem_intermediateStages_iff.mp hint) (hx4 ▸ cyclicD1.2)
  omega

private lemma stepProb_moveTo_of_interm {V : Type*} [Fintype V] (P : SchedulingNetwork V)
    {x : State P} (hx : x.loc ∈ P.intermediateStages) {a : V} (hadj : P.graph.Adj x.loc a) :
    P.stepProb x a (x.moveTo P a) = P.switchRate * P.uniformizationStep := by
  classical
  let y := x.moveTo P a
  have hne : y ≠ x := fun h ↦ hadj.ne' (by simpa [y] using congr_arg State.loc h)
  have hinc_ne : ∀ i : P.DemandPoint, x.incrQueue P i ≠ y := fun i h ↦
    hadj.ne (by simpa [y] using congr_arg State.loc h)
  have hmem : y ∈ P.stepSupport x a := P.mem_stepSupport_iff.mpr (Or.inr (Or.inl rfl))
  have hsum := P.sum_offDiagRate_mul_stepSupport x a (fun z ↦ if z = y then 1 else 0)
  have hlhs : ∑ z ∈ P.stepSupport x a, P.offDiagRate x a z * (if z = y then 1 else 0) =
      P.offDiagRate x a y := by
    have hite : ∀ z ∈ P.stepSupport x a,
        P.offDiagRate x a z * (if z = y then 1 else 0) = if z = y then P.offDiagRate x a y else 0 :=
      fun z _ ↦ by split_ifs with hz <;> simp [hz]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' _ y, ite_eq_left hmem]
  rw [hlhs, Finset.sum_eq_zero fun i _ ↦ by simp [hinc_ne i], zero_add,
    P.serviceOutTerm_of_notMem a (P.mem_intermediateStages_iff.mp hx), zero_add,
    P.switchOutTerm_of_adj hadj, ite_eq_left rfl, mul_one] at hsum
  rw [P.stepProb_of_ne a hne, hsum]

private lemma cyclic_cylinder_measure_pos :
    let w : Fin 5 → State cyclicCounterexampleNet :=
      fun i ↦ cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState i.1
    let E : Set (ℕ → State cyclicCounterexampleNet) := (fun ω (i : Fin 5) ↦ ω i.1) ⁻¹' {w}
    cyclicCounterexampleNet.policyTrajMeasure
      (cyclicCounterexampleNet.kStopPolicy 1).toAdmissible cyclicInitialState E =
        ENNReal.ofReal ((1000 / 1002 : ℝ) ^ 4) := by
  classical
  rcases cyclicCounterexample_arrivalFreeTraj_locs with ⟨hx0, hx1, hx2, hx3, _⟩
  intro w E
  have hmπ : Measurable (fun (ω : ℕ → State cyclicCounterexampleNet) (i : Fin 5) ↦ ω i.1) := by
    fun_prop
  rw [cyclicCounterexampleNet.policyTrajMeasure_toAdmissible_eq_markovChainLaw]
  change (TauCeti.Probability.markovChainLaw (Measure.dirac cyclicInitialState)
    (cyclicCounterexampleNet.policyKernel (cyclicCounterexampleNet.kStopPolicy 1)))
      ((fun ω (i : Fin 5) ↦ ω i.1) ⁻¹' {w}) = _
  rw [← Measure.map_apply hmπ .of_discrete,
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
      (Measure.dirac cyclicInitialState)
      (cyclicCounterexampleNet.policyKernel (cyclicCounterexampleNet.kStopPolicy 1)) 4 w]
  have hw0 : (Measure.dirac cyclicInitialState : Measure (State cyclicCounterexampleNet))
      {w 0} = 1 := by simp [w]
  have hstep : ∀ i : Fin 4, (cyclicCounterexampleNet.policyKernel
      (cyclicCounterexampleNet.kStopPolicy 1) (w i.castSucc)) {w i.succ} =
        ENNReal.ofReal (1000 / 1002) := fun i ↦ by
    have hint : (w i.castSucc).loc ∈ cyclicCounterexampleNet.intermediateStages := by
      have hmem : ∀ {v : Fin 7}, v ∈ ({2, 3, 4, 5} : Finset (Fin 7)) →
          v ∈ cyclicCounterexampleNet.intermediateStages := fun {v} hv ↦ by
        rw [cyclicCounterexampleNet.mem_intermediateStages_iff]
        change v ∉ ({0, 1} : Finset (Fin 7)); revert v hv; decide
      fin_cases i
      · exact hx0 ▸ hmem (by decide)
      · exact hx1 ▸ hmem (by decide)
      · exact hx2 ▸ hmem (by decide)
      · exact hx3 ▸ hmem (by decide)
    have hadj := cyclicCounterexampleNet.adj_kStopPolicy_of_mem_intermediateStages 1 le_rfl
      cyclicCounterexampleNet_subcritical hint
    have hw_succ : w i.succ = (w i.castSucc).moveTo cyclicCounterexampleNet
        (cyclicCounterexampleNet.kStopPolicy 1 (w i.castSucc)) :=
      cyclicCounterexampleNet.arrivalFreeTraj_succ 1 cyclicInitialState i.1
    rw [cyclicCounterexampleNet.policyKernel_apply_singleton, hw_succ,
      stepProb_moveTo_of_interm cyclicCounterexampleNet hint hadj, cyclic_switchRate,
      cyclicCounterexampleNet_uniformizationStep, mul_one]
  rw [hw0, one_mul, Finset.prod_congr rfl fun i _ ↦ hstep i, Finset.prod_const, Finset.card_fin,
    ← ENNReal.ofReal_pow (by norm_num)]

/-- Counterexample to Theorem 3.3 (`pathwise_thm`) without the tree / $M \le 1$ assumption: both
the arrival-free shortest-path conclusion and the almost-sure sample-path conclusion fail on
`cyclicCounterexampleNet`. -/
theorem cyclicCounterexample_refutes_pathwise_thm :
    (¬ ∃ jStar : cyclicCounterexampleNet.DemandPoint,
      ∀ k < 4,
        cyclicCounterexampleNet.graph.dist
          (cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState (k + 1)).loc
          (jStar : Fin 7) + 1 =
        cyclicCounterexampleNet.graph.dist
          (cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState k).loc
          (jStar : Fin 7)) ∧
    (¬ ∃ jStar : cyclicCounterexampleNet.DemandPoint,
      cyclicCounterexampleNet.graph.dist cyclicInitialState.loc (jStar : Fin 7) ≤
        cyclicCounterexampleNet.maxIntermDist ∧
      ∀ᵐ ω ∂(cyclicCounterexampleNet.policyTrajMeasure
          (cyclicCounterexampleNet.kStopPolicy 1).toAdmissible cyclicInitialState),
        ω 0 = cyclicInitialState ∧
        ∀ t : ℕ, (∀ s ≤ t, (ω s).loc ∈ cyclicCounterexampleNet.intermediateStages) →
          (∀ s ≤ t, (ω (s + 1)).queue = (ω s).queue) →
          ((ω (t + 1)).loc = (ω t).loc ∨
            (ω (t + 1) = (ω t).moveTo cyclicCounterexampleNet
                (cyclicCounterexampleNet.kStopPolicy 1 (ω t)) ∧
              cyclicCounterexampleNet.graph.Adj (ω t).loc (ω (t + 1)).loc ∧
              cyclicCounterexampleNet.graph.dist (ω (t + 1)).loc (jStar : Fin 7) + 1 =
                cyclicCounterexampleNet.graph.dist (ω t).loc (jStar : Fin 7)))) := by
  have hno_af : ¬ ∃ jStar : cyclicCounterexampleNet.DemandPoint, ∀ k < 4,
      cyclicCounterexampleNet.graph.dist
        (cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState (k + 1)).loc
        (jStar : Fin 7) + 1 =
      cyclicCounterexampleNet.graph.dist
        (cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState k).loc
        (jStar : Fin 7) := by
    rintro ⟨jStar, hsteps⟩
    have hd_init : cyclicCounterexampleNet.graph.dist cyclicInitialState.loc (jStar : Fin 7) ≤ 3 :=
      cyclicCounterexampleNet_maxIntermDist ▸
        cyclicCounterexampleNet.dist_le_maxIntermDist
          cyclicInitialState_loc_mem_intermediateStages jStar.2
    have h0 := hsteps 0 (by omega); have h1 := hsteps 1 (by omega)
    have h2 := hsteps 2 (by omega); have h3 := hsteps 3 (by omega)
    simp only [Nat.reduceAdd, cyclicCounterexampleNet.arrivalFreeTraj_zero] at h0 h1 h2 h3
    omega
  refine ⟨hno_af, ?_⟩
  rintro ⟨jStar, _, hae⟩
  rcases cyclicCounterexample_arrivalFreeTraj_locs with ⟨hx0, hx1, hx2, hx3, hx4⟩
  let w : Fin 5 → State cyclicCounterexampleNet :=
    fun i ↦ cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState i.1
  let E : Set (ℕ → State cyclicCounterexampleNet) := (fun ω (i : Fin 5) ↦ ω i.1) ⁻¹' {w}
  have hμE_ne : cyclicCounterexampleNet.policyTrajMeasure
      (cyclicCounterexampleNet.kStopPolicy 1).toAdmissible cyclicInitialState E ≠ 0 := by
    rw [cyclic_cylinder_measure_pos]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hne_inter : (E ∩ {ω | ω 0 = cyclicInitialState ∧
      ∀ t : ℕ, (∀ s ≤ t, (ω s).loc ∈ cyclicCounterexampleNet.intermediateStages) →
        (∀ s ≤ t, (ω (s + 1)).queue = (ω s).queue) →
        ((ω (t + 1)).loc = (ω t).loc ∨
          (ω (t + 1) = (ω t).moveTo cyclicCounterexampleNet
              (cyclicCounterexampleNet.kStopPolicy 1 (ω t)) ∧
            cyclicCounterexampleNet.graph.Adj (ω t).loc (ω (t + 1)).loc ∧
            cyclicCounterexampleNet.graph.dist (ω (t + 1)).loc (jStar : Fin 7) + 1 =
              cyclicCounterexampleNet.graph.dist (ω t).loc (jStar : Fin 7)))}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : cyclicCounterexampleNet.policyTrajMeasure
        (cyclicCounterexampleNet.kStopPolicy 1).toAdmissible cyclicInitialState E = 0 := by
      have hsub_compl : E ⊆ {ω | ω 0 = cyclicInitialState ∧
          ∀ t : ℕ, (∀ s ≤ t, (ω s).loc ∈ cyclicCounterexampleNet.intermediateStages) →
            (∀ s ≤ t, (ω (s + 1)).queue = (ω s).queue) →
            ((ω (t + 1)).loc = (ω t).loc ∨
              (ω (t + 1) = (ω t).moveTo cyclicCounterexampleNet
                  (cyclicCounterexampleNet.kStopPolicy 1 (ω t)) ∧
                cyclicCounterexampleNet.graph.Adj (ω t).loc (ω (t + 1)).loc ∧
                cyclicCounterexampleNet.graph.dist (ω (t + 1)).loc (jStar : Fin 7) + 1 =
                  cyclicCounterexampleNet.graph.dist (ω t).loc (jStar : Fin 7)))}ᶜ :=
        Set.disjoint_iff_inter_eq_empty.mpr hemp |>.subset_compl_right
      exact measure_mono_null hsub_compl (ae_iff.mp hae)
    exact hμE_ne h0
  rcases hne_inter with ⟨ω, hωE, _, hωstep⟩
  have hωw : ∀ k (hk : k < 5),
      ω k = cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState k :=
    fun k hk ↦ congr_fun (Set.mem_singleton_iff.mp hωE) ⟨k, hk⟩
  apply hno_af ⟨jStar, fun k hk ↦ ?_⟩
  have hint : ∀ s ≤ k, (ω s).loc ∈ cyclicCounterexampleNet.intermediateStages := fun s hs ↦ by
    have hs5 : s < 5 := by omega
    rw [hωw s hs5]
    exact cyclicCounterexampleNet.arrivalFreeTraj_mem_interm_of_lt le_rfl
      cyclicCounterexampleNet_subcritical cyclicInitialState
      (by rw [cyclicCounterexample_arrivalFreeHittingSteps]; omega)
  have hnoarr : ∀ s ≤ k, (ω (s + 1)).queue = (ω s).queue := fun s hs ↦ by
    have hs1 : s + 1 < 5 := by omega
    have hs0 : s < 5 := by omega
    rw [hωw (s + 1) hs1, hωw s hs0,
      cyclicCounterexampleNet.arrivalFreeTraj_queue,
      cyclicCounterexampleNet.arrivalFreeTraj_queue]
  have hk1 : k + 1 < 5 := by omega
  have hk0 : k < 5 := by omega
  rcases hωstep k hint hnoarr with heq_loc | ⟨_, _, hd⟩
  · exfalso
    rw [hωw (k + 1) hk1, hωw k hk0] at heq_loc
    have hadj := (cyclicCounterexampleNet.arrivalFree_acyclic_hitting le_rfl
      cyclicCounterexampleNet_subcritical cyclicInitialState_loc_mem_intermediateStages).2.2.2.1 k
      (by rw [cyclicCounterexample_arrivalFreeHittingSteps]; omega)
    exact hadj.2.ne' heq_loc
  · simpa [hωw (k + 1) hk1, hωw k hk0] using hd

/-- Counterexample to Corollary 3.4's $M$-bound without the tree / $M \le 1$ assumption: on
`cyclicCounterexampleNet`, $\mathbb{E}[T_{\mathrm{switch}}] \ge 4 \cdot (1000/1002)^4 >
\frac{M}{\tau}\left(\frac{\Lambda + \tau}{\tau}\right)^{2(M-1)}$. -/
theorem cyclicCounterexample_refutes_pathwise_corollary :
    ENNReal.ofReal ((cyclicCounterexampleNet.maxIntermDist : ℝ) /
      cyclicCounterexampleNet.switchRate *
      ((cyclicCounterexampleNet.totalArrivalRate + cyclicCounterexampleNet.switchRate) /
        cyclicCounterexampleNet.switchRate) ^ (2 * (cyclicCounterexampleNet.maxIntermDist - 1))) <
      cyclicCounterexampleNet.expectedSwitchTime 1 cyclicInitialState := by
  rcases cyclicCounterexample_arrivalFreeTraj_locs with ⟨hx0, hx1, hx2, hx3, hx4⟩
  let w : Fin 5 → State cyclicCounterexampleNet :=
    fun i ↦ cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState i.1
  let E : Set (ℕ → State cyclicCounterexampleNet) := (fun ω (i : Fin 5) ↦ ω i.1) ⁻¹' {w}
  let μ := cyclicCounterexampleNet.policyTrajMeasure
    (cyclicCounterexampleNet.kStopPolicy 1).toAdmissible cyclicInitialState
  have hmπ : Measurable (fun (ω : ℕ → State cyclicCounterexampleNet) (i : Fin 5) ↦ ω i.1) := by
    fun_prop
  have hE_meas : MeasurableSet E := hmπ .of_discrete
  have hhit_ge : ∀ ω ∈ E, (4 : ℝ≥0∞) ≤ (cyclicCounterexampleNet.demandHittingSteps ω : ℝ≥0∞) := by
    intro ω hωE
    have hωw : ∀ k : Fin 5, ω k.1 =
        cyclicCounterexampleNet.arrivalFreeTraj 1 cyclicInitialState k.1 :=
      fun k ↦ congr_fun (Set.mem_singleton_iff.mp hωE) k
    have h4_le : (4 : ℕ∞) ≤ cyclicCounterexampleNet.demandHittingSteps ω := by
      rw [cyclicCounterexampleNet.demandHittingSteps_def]
      refine le_iInf₂ fun t ht ↦ ?_
      by_contra hlt
      have ht4 : t < 4 := by exact_mod_cast not_le.mp hlt
      have ht5 : t < 5 := by omega
      have hint := cyclicCounterexampleNet.arrivalFreeTraj_mem_interm_of_lt le_rfl
        cyclicCounterexampleNet_subcritical cyclicInitialState
        (k := t) (by rw [cyclicCounterexample_arrivalFreeHittingSteps]; exact ht4)
      rw [← hωw ⟨t, ht5⟩] at hint
      exact (cyclicCounterexampleNet.mem_intermediateStages_iff.mp hint) ht
    exact_mod_cast h4_le
  have hlower : ENNReal.ofReal (4 * (1000 / 1002 : ℝ) ^ 4) ≤
      cyclicCounterexampleNet.expectedSwitchTime 1 cyclicInitialState := by
    rw [cyclicCounterexampleNet.expectedSwitchTime_def, cyclicCounterexampleNet_uniformizationStep,
      ENNReal.ofReal_one, one_mul]
    calc ENNReal.ofReal (4 * (1000 / 1002 : ℝ) ^ 4)
        = (4 : ℝ≥0∞) * μ E := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, cyclic_cylinder_measure_pos]
      _ = ∫⁻ _ in E, (4 : ℝ≥0∞) ∂μ := (setLIntegral_const E (4 : ℝ≥0∞)).symm
      _ ≤ ∫⁻ ω in E, (cyclicCounterexampleNet.demandHittingSteps ω : ℝ≥0∞) ∂μ :=
          setLIntegral_mono' hE_meas hhit_ge
      _ ≤ ∫⁻ ω, (cyclicCounterexampleNet.demandHittingSteps ω : ℝ≥0∞) ∂μ :=
          setLIntegral_le_lintegral E _
  have hstrict_real : ((cyclicCounterexampleNet.maxIntermDist : ℝ) /
      cyclicCounterexampleNet.switchRate *
      ((cyclicCounterexampleNet.totalArrivalRate + cyclicCounterexampleNet.switchRate) /
        cyclicCounterexampleNet.switchRate) ^ (2 * (cyclicCounterexampleNet.maxIntermDist - 1))) <
      4 * (1000 / 1002 : ℝ) ^ 4 := by
    rw [cyclicCounterexampleNet_maxIntermDist, cyclic_switchRate,
      cyclicCounterexampleNet_totalArrivalRate]
    norm_num
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict_real) hlower

end CyclicCounterexample

end Papers.arxiv_2509_06578

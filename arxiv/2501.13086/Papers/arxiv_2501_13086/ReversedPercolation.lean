module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_13086.CompetingExponentials
public import Papers.arxiv_2501_13086.Model
public import TauCeti.Probability.Distributions.Relations

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Reversed First-Passage Percolation, Boundary Cuts, and Dijkstra Step Decomposition

This module formalizes the deterministic and boundary-cut reversed-percolation structure for
Section II-B, Section III, and Section IV of Thomas Jacob Maranzatto, Arunabh Srivastava, and
Sennur Ulukus, *"Information Degradation and Misinformation in Gossip Networks"*
(`arXiv:2501.13086v1`):

1. **Simple-path reduction and weight-scaling invariance (eq. (2), Section IV line 219)**:
   `auxSourcePathTime_toPath_le`, `auxPassageTime_le_auxWalkTime`, `auxPassageTime_nonneg`,
   `auxPassageTime_pos`, `ae_auxPassageTime_pos`, `auxPassageTime_const_mul`,
   `auxHopCount_const_mul_of_unique`.
2. **Boundary cut exponential law and reversed single-packet age process $X'_i(t)$
   (eqs. (5), (6), (8))**:
   `hasLaw_cutInf_auxEdgeWeight`, `ae_cutInf_pos`, `reversedSourceAge`,
   `reversedSourceAge_ne_top_iff`, `csInf_reversedSourceAge_ne_top`.
3. **Subset cut passage time, cut-avoidance, and deterministic Dijkstra step decomposition**:
   `measurable_auxPassageTime`, `cutPassageTime`, `measurable_cutPassageTime`,
   `cutPassageTime_eq_of_eq_on_nonEntering`, `cutOutEdges`, `cutOutIntEdges`, `cutTotalRate`,
   `cutPassageTime_eq_add_insert`, and `auxCutSurvProb`.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

/-! ### 1. Simple-Path Reduction and Scale Invariance -/

section WalkToPathReduction

variable {V : Type*}

private lemma list_sum_le_of_sublist {l₁ l₂ : List ℝ} (hsub : List.Sublist l₁ l₂)
    (hnn : ∀ x ∈ l₂, 0 ≤ x) : l₁.sum ≤ l₂.sum := by
  induction hsub with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [List.sum_cons]
    linarith [hnn a (by simp), ih fun x hx ↦ hnn x (by simp [hx])]
  | cons_cons _ _ ih =>
    simp only [List.sum_cons]
    linarith [ih fun x hx ↦ hnn x (by simp [hx])]

variable [DecidableEq V]

/-- Bypassing cycles in an internal walk `p : G.Walk i w` via `p.toPath` does not increase its
auxiliary passage time when all edge weights are nonnegative. -/
theorem auxSourcePathTime_toPath_le {G : SimpleGraph V} {ω : AuxEdge G → ℝ}
    (hω : ∀ e, 0 ≤ ω e) {i w : V} (p : G.Walk i w) :
    auxSourcePathTime ω ⟨w, p.toPath⟩ ≤ auxWalkTime ω (AuxWalk.ofSimpleGraphWalk p) := by
  rw [auxSourcePathTime_def, AuxSourcePath.toAuxWalk_def, SimpleGraph.Walk.toPath,
    auxWalkTime_ofSimpleGraphWalk_eq_darts_sum, auxWalkTime_ofSimpleGraphWalk_eq_darts_sum]
  have hsub :
      List.Sublist
        (p.bypass.darts.map fun d : G.Dart ↦ ω (AuxEdge.internal d.adj))
        (p.darts.map fun d : G.Dart ↦ ω (AuxEdge.internal d.adj)) :=
    p.darts_bypass_sublist_darts.map _
  have hle :
      (p.bypass.darts.map fun d : G.Dart ↦ ω (AuxEdge.internal d.adj)).sum ≤
        (p.darts.map fun d : G.Dart ↦ ω (AuxEdge.internal d.adj)).sum := by
    refine list_sum_le_of_sublist hsub ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
    exact hω _
  linarith

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- When all auxiliary edge weights are nonnegative, the minimum simple-path passage time
$T(i, n_0)$ bounds from below the passage time $T(\gamma)$ of every directed walk
$\gamma : \mathrm{AuxWalk}\, G\, (\mathrm{some}\, i)\, \mathrm{none}$ (equation (2)). -/
theorem auxPassageTime_le_auxWalkTime (i : V) {ω : AuxEdge G → ℝ} (hω : ∀ e, 0 ≤ ω e)
    (γ : AuxWalk G (some i) none) :
    auxPassageTime G i ω ≤ auxWalkTime ω γ := by
  obtain ⟨w, p, rfl⟩ := exists_ofSimpleGraphWalk γ
  exact (auxPassageTime_le G i ω ⟨w, p.toPath⟩).trans (auxSourcePathTime_toPath_le hω p)

/-- If all edge weights are nonnegative, the first-passage time $T(i, n_0)$ is nonnegative. -/
theorem auxPassageTime_nonneg (i : V) {ω : AuxEdge G → ℝ} (hω : ∀ e, 0 ≤ ω e) :
    0 ≤ auxPassageTime G i ω := by
  obtain ⟨γ, hγ⟩ := exists_auxSourcePathTime_eq_auxPassageTime G i ω
  rw [← hγ, auxSourcePathTime_def]
  exact auxWalkTime_nonneg hω γ.toAuxWalk

/-- If all edge weights are strictly positive, the first-passage time $T(i, n_0)$ is strictly
positive. -/
theorem auxPassageTime_pos (i : V) {ω : AuxEdge G → ℝ} (hω : ∀ e, 0 < ω e) :
    0 < auxPassageTime G i ω := by
  obtain ⟨γ, hγ⟩ := exists_auxSourcePathTime_eq_auxPassageTime G i ω
  rw [← hγ, auxSourcePathTime_def, AuxSourcePath.toAuxWalk_def,
    auxWalkTime_ofSimpleGraphWalk_eq_darts_sum]
  have hsum_nonneg :
      0 ≤ (γ.2.1.darts.map fun d : G.Dart ↦ ω (AuxEdge.internal d.adj)).sum := by
    refine List.sum_nonneg ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨d, _, rfl⟩
    exact (hω _).le
  linarith [hω (AuxEdge.toSource G γ.1)]

/-- Under `auxWeightMeasure G rate` ($\lambda > 0$), $T(i, n_0)$ is almost surely strictly
positive. -/
theorem ae_auxPassageTime_pos {rate : ℝ} (hrate : 0 < rate) (i : V) :
    ∀ᵐ ω ∂(auxWeightMeasure G rate), 0 < auxPassageTime G i ω := by
  filter_upwards [ae_forall_pos_auxWeightMeasure G hrate] with ω hω
  exact auxPassageTime_pos G i hω

/-- Rescaling all auxiliary edge weights by $c \ge 0$ rescales $T(i, n_0)$ by $c$. -/
theorem auxPassageTime_const_mul {c : ℝ} (hc : 0 ≤ c) (i : V) (ω : AuxEdge G → ℝ) :
    auxPassageTime G i (fun e ↦ c * ω e) = c * auxPassageTime G i ω := by
  apply le_antisymm
  · obtain ⟨γ, hγ⟩ := exists_auxSourcePathTime_eq_auxPassageTime G i ω
    rw [← hγ, ← auxSourcePathTime_const_mul]
    exact auxPassageTime_le G i (fun e ↦ c * ω e) γ
  · rw [auxPassageTime_def G i (fun e ↦ c * ω e), Finset.le_inf'_iff]
    intro γ _
    rw [auxSourcePathTime_const_mul]
    exact mul_le_mul_of_nonneg_left (auxPassageTime_le G i ω γ) hc

/-- Rescaling all auxiliary edge weights by $c > 0$ preserves any unique minimizing simple path
and leaves the hopcount $H(i, n_0)$ invariant (Section IV, line 219). -/
theorem auxHopCount_const_mul_of_unique {c : ℝ} (hc : 0 < c) (i : V) (ω : AuxEdge G → ℝ)
    (huniq : ∀ γ' : AuxSourcePath G i,
      auxSourcePathTime ω γ' = auxPassageTime G i ω → γ' = auxMinimizingPath G i ω) :
    auxHopCount G i (fun e ↦ c * ω e) = auxHopCount G i ω := by
  rw [auxHopCount_def, auxHopCount_def]
  congr 1
  refine auxMinimizingPath_eq_of_unique G i (fun e ↦ c * ω e) (auxMinimizingPath G i ω) ?_
  intro γ' hγ'
  rw [auxSourcePathTime_const_mul, auxPassageTime_const_mul G hc.le i ω] at hγ'
  exact huniq γ' (mul_left_cancel₀ hc.ne' hγ')

end WalkToPathReduction

/-! ### 2. Boundary Cut Minimum Law and Reversed Single-Packet Age Process $X'_i(t)$ -/

section ReversedProcessAndBoundary

variable {V : Type*}

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For any nonempty boundary cut $S \subseteq E'$ in $G'$ (`\label{eqn:sphere}`, equation (5)),
the minimum waiting time $\min_{e \in S} \tau_e$ under `auxWeightMeasure G rate` ($\lambda > 0$)
has exponential distribution with rate $\sum_{e \in S} w^e$ (`\label{eqn:updatetime}`,
equation (6)). -/
theorem hasLaw_cutInf_auxEdgeWeight {rate : ℝ} (hrate : 0 < rate)
    {S : Finset (AuxEdge G)} (hS : S.Nonempty) :
    HasLaw (fun ω : AuxEdge G → ℝ ↦ S.inf' hS fun e ↦ ω e)
      (expMeasure (∑ e ∈ S, auxEdgeRate G rate e)) (auxWeightMeasure G rate) := by
  have : Nonempty S := hS.to_subtype
  have : IsProbabilityMeasure (auxWeightMeasure G rate) :=
    isProbabilityMeasure_auxWeightMeasure G hrate
  have hindep_sub :
      iIndepFun (fun (e : S) (ω : AuxEdge G → ℝ) ↦ ω e.1) (auxWeightMeasure G rate) :=
    (iIndepFun_auxEdgeWeight G hrate).precomp Subtype.val_injective
  have hlaw_sub : ∀ e : S,
      HasLaw (fun ω : AuxEdge G → ℝ ↦ ω e.1)
        (expMeasure (auxEdgeRate G rate e.1)) (auxWeightMeasure G rate) :=
    fun e ↦ hasLaw_auxEdgeWeight G hrate e.1
  have hmin := hasLaw_expMin
    (hr := fun e : S ↦ auxEdgeRate_pos G hrate e.1) hindep_sub hlaw_sub
  have hsum_eq : (∑ e : S, auxEdgeRate G rate e.1) = ∑ e ∈ S, auxEdgeRate G rate e :=
    Finset.sum_attach S (fun e ↦ auxEdgeRate G rate e)
  rw [hsum_eq] at hmin
  refine hmin.congr (ae_of_all _ fun ω ↦ ?_)
  rw [expMin_apply]
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro e _
    exact Finset.inf'_le (f := fun e' ↦ ω e') e.2
  · rw [Finset.le_inf'_iff]
    intro e he
    exact Finset.inf'_le (f := fun e' : S ↦ ω e'.1) (Finset.mem_univ ⟨e, he⟩)

/-- With probability $1$ under `auxWeightMeasure G rate`, $t^+ \neq t$ across any nonempty boundary
cut $S \subseteq E'$ (line 172). -/
theorem ae_cutInf_pos {rate : ℝ} (hrate : 0 < rate)
    {S : Finset (AuxEdge G)} (hS : S.Nonempty) :
    ∀ᵐ ω ∂(auxWeightMeasure G rate), 0 < S.inf' hS fun e ↦ ω e :=
  TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_cutInf_auxEdgeWeight G hrate hS)

variable [DecidableEq V]

/-- The reversed single-packet age process $X'_i(t) \in \mathbb{R} \cup \{+\infty\}$ (`WithTop ℝ`)
at $n_0$ when node $i \in \mathcal{N}$ generates a packet at $t = 0$ (equation (8)): $t -
T_{G'}(i, n_0)$ if $T_{G'}(i, n_0) \le t$, and $+\infty$ otherwise. -/
noncomputable def reversedSourceAge (i : V) (t : ℝ) (ω : AuxEdge G → ℝ) : WithTop ℝ :=
  if auxPassageTime G i ω ≤ t then ↑(t - auxPassageTime G i ω) else ⊤

lemma reversedSourceAge_def (i : V) (t : ℝ) (ω : AuxEdge G → ℝ) :
    reversedSourceAge G i t ω =
      if auxPassageTime G i ω ≤ t then ↑(t - auxPassageTime G i ω) else ⊤ := (rfl)

@[simp, grind =]
lemma reversedSourceAge_of_le (i : V) {t : ℝ} {ω : AuxEdge G → ℝ}
    (h : auxPassageTime G i ω ≤ t) :
    reversedSourceAge G i t ω = ↑(t - auxPassageTime G i ω) := by
  rw [reversedSourceAge_def, ite_eq_left h]

@[simp, grind =]
lemma reversedSourceAge_of_gt (i : V) {t : ℝ} {ω : AuxEdge G → ℝ}
    (h : t < auxPassageTime G i ω) :
    reversedSourceAge G i t ω = ⊤ := by
  rw [reversedSourceAge_def, ite_eq_right (not_le.mpr h)]

/-- In the reversed single-packet process, $X'_i(t) \neq +\infty$ iff $T_{G'}(i, n_0) \le t$. -/
@[simp, grind =]
theorem reversedSourceAge_ne_top_iff (i : V) (t : ℝ) (ω : AuxEdge G → ℝ) :
    reversedSourceAge G i t ω ≠ ⊤ ↔ auxPassageTime G i ω ≤ t := by
  by_cases h : auxPassageTime G i ω ≤ t
  · rw [reversedSourceAge_of_le G i h]
    exact ⟨fun _ ↦ h, fun _ ↦ WithTop.coe_ne_top⟩
  · rw [reversedSourceAge_of_gt G i (not_le.mp h)]
    exact ⟨fun hne ↦ False.elim (hne rfl), fun hle ↦ False.elim (h hle)⟩

/-- When all edge weights are nonnegative, $\inf \{t \ge 0 \mid X'_i(t) \neq +\infty\} =
T_{G'}(i, n_0)$ (Section III, line 165). -/
theorem csInf_reversedSourceAge_ne_top (i : V) {ω : AuxEdge G → ℝ} (hω : ∀ e, 0 ≤ ω e) :
    sInf {t : ℝ | 0 ≤ t ∧ reversedSourceAge G i t ω ≠ ⊤} = auxPassageTime G i ω := by
  have hset : {t : ℝ | 0 ≤ t ∧ reversedSourceAge G i t ω ≠ ⊤} =
      Set.Ici (auxPassageTime G i ω) := by
    ext t
    simp only [Set.mem_ofPred_eq, reversedSourceAge_ne_top_iff, Set.mem_Ici]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(auxPassageTime_nonneg G i hω).trans h, h⟩⟩
  rw [hset, csInf_Ici]

end ReversedProcessAndBoundary

/-! ### 3. Subset Passage Time, Cut-Avoidance, and Dijkstra Step Decomposition -/

section SubsetPercolationDeterministic

variable {V : Type*}

private lemma measurable_auxWalkTime {G : SimpleGraph V} {u v : AuxVertex V} (p : AuxWalk G u v) :
    Measurable fun ω : AuxEdge G → ℝ ↦ auxWalkTime ω p := by
  induction p with
  | nil =>
    simp_rw [auxWalkTime_nil]
    exact measurable_const
  | @cons u v _ h p ih =>
    simp_rw [auxWalkTime_cons]
    exact (measurable_pi_apply ⟨(u, v), h⟩).add ih

private lemma measurable_auxSourcePathTime {G : SimpleGraph V} {i : V} (γ : AuxSourcePath G i) :
    Measurable fun ω : AuxEdge G → ℝ ↦ auxSourcePathTime ω γ := by
  simp_rw [auxSourcePathTime_def]
  exact measurable_auxWalkTime γ.toAuxWalk

private lemma dart_snd_mem_support_tail {G : SimpleGraph V} {u w : V} :
    ∀ (p : G.Walk u w) {d : G.Dart}, d ∈ p.darts → d.snd ∈ p.support.tail
  | .nil, _, hd => by simp at hd
  | .cons _ q, d, hd => by
    simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
    rcases hd with rfl | hd
    · exact q.start_mem_support
    · exact List.mem_of_mem_tail (dart_snd_mem_support_tail q hd)

private lemma mem_support_of_mem_darts {G : SimpleGraph V} {u w : V} :
    ∀ (p : G.Walk u w) {d : G.Dart}, d ∈ p.darts → d.fst ∈ p.support ∧ d.snd ∈ p.support
  | .nil, _, hd => by simp at hd
  | .cons _ q, d, hd => by
    simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact ⟨SimpleGraph.Walk.start_mem_support _,
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q)⟩
    · have ih := mem_support_of_mem_darts q hd
      exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩

private lemma auxSourcePathTime_eq_of_avoids {G : SimpleGraph V} {S : Finset V}
    {ω₁ ω₂ : AuxEdge G → ℝ}
    (heq : ∀ e : AuxEdge G, (∀ z ∈ S, e.val.2 ≠ some z) → ω₁ e = ω₂ e)
    {u : V} (γ : AuxSourcePath G u) (havoid : ∀ z ∈ γ.2.1.support.tail, z ∉ S) :
    auxSourcePathTime ω₁ γ = auxSourcePathTime ω₂ γ := by
  rw [auxSourcePathTime_eq_darts_sum, auxSourcePathTime_eq_darts_sum]
  congr 1
  · congr 1
    refine List.map_congr_left fun d hd ↦ ?_
    refine heq (AuxEdge.internal d.adj) fun z hz hval ↦ ?_
    rw [AuxEdge.internal_val] at hval
    have hzd : d.snd = z := Option.some.inj hval
    exact havoid z (hzd ▸ dart_snd_mem_support_tail γ.2.1 hd) hz
  · exact heq (AuxEdge.toSource G γ.1) fun z _ hval ↦ by simp at hval

private lemma walk_suffix_avoiding_aux {G : SimpleGraph V} (S : Finset V) {ω : AuxEdge G → ℝ}
    (hω : ∀ e, 0 ≤ ω e) :
    ∀ {u w : V} (p : G.Walk u w), (∃ z ∈ p.support, z ∈ S) →
      ∃ (x : V) (_ : x ∈ S) (γ : AuxSourcePath G x),
        (∀ z ∈ γ.2.1.support.tail, z ∉ S) ∧
          auxSourcePathTime ω γ ≤ auxWalkTime ω (AuxWalk.ofSimpleGraphWalk p)
  | u, _, .nil, ⟨z, hz, hzS⟩ => by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    refine ⟨z, hzS, AuxSourcePath.direct G z, ?_, ?_⟩
    · intro x hx
      simp [AuxSourcePath.direct] at hx
    · rw [auxSourcePathTime_direct, auxWalkTime_ofSimpleGraphWalk_nil]
  | u, w, .cons h q, ⟨z, hz, hzS⟩ => by
    classical
    by_cases hq : ∃ y ∈ q.support, y ∈ S
    · obtain ⟨x, hxS, γ, havoid, hle⟩ := walk_suffix_avoiding_aux S hω q hq
      refine ⟨x, hxS, γ, havoid, hle.trans ?_⟩
      rw [AuxWalk.ofSimpleGraphWalk_cons, auxWalkTime_cons]
      exact le_add_of_nonneg_left (hω _)
    · have huS : u ∈ S := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hzS
        · exact False.elim (hq ⟨z, hz', hzS⟩)
      refine ⟨u, huS, ⟨w, (SimpleGraph.Walk.cons h q).toPath⟩, ?_, ?_⟩
      · intro y hy hyS
        have hsub : ((SimpleGraph.Walk.cons h q).toPath : G.Walk u w).support.tail ⊆ q.support := by
          intro a ha
          have hmem_cons : a ∈ ((SimpleGraph.Walk.cons h q).bypass : G.Walk u w).support :=
            List.mem_of_mem_tail ha
          have hmem_orig : a ∈ (SimpleGraph.Walk.cons h q : G.Walk u w).support :=
            SimpleGraph.Walk.support_bypass_subset_support _ hmem_cons
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem_orig
          rcases hmem_orig with rfl | haq
          · have hnd : ((SimpleGraph.Walk.cons h q).toPath : G.Walk a w).support.Nodup :=
              ((SimpleGraph.Walk.cons h q).toPath).prop.support_nodup
            have hsup : ((SimpleGraph.Walk.cons h q).toPath : G.Walk a w).support =
                a :: ((SimpleGraph.Walk.cons h q).toPath : G.Walk a w).support.tail := by
              cases hwalk : ((SimpleGraph.Walk.cons h q).toPath : G.Walk a w) <;> simp
            rw [hsup, List.nodup_cons] at hnd
            exact False.elim (hnd.1 ha)
          · exact haq
        exact hq ⟨y, hsub hy, hyS⟩
      · exact auxSourcePathTime_toPath_le hω (.cons h q)

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The first-passage time $T(i, n_0)$ is a measurable function of the auxiliary edge weights. -/
theorem measurable_auxPassageTime (i : V) :
    Measurable (auxPassageTime G i) := by
  have : Nonempty (AuxSourcePath G i) := AuxSourcePath.nonempty G i
  change Measurable fun ω ↦ auxPassageTime G i ω
  simp_rw [auxPassageTime_def, Finset.inf'_univ_eq_ciInf]
  exact Measurable.iInf fun γ ↦ measurable_auxSourcePathTime γ

/-- Subset first-passage time $T(S, n_0) := \min_{i \in S} T(i, n_0)$ from a nonempty vertex
subset `S : Finset V` to the source `none` ($n_0$). -/
noncomputable def cutPassageTime (S : Finset V) (hS : S.Nonempty) (ω : AuxEdge G → ℝ) : ℝ :=
  S.inf' hS fun i ↦ auxPassageTime G i ω

lemma cutPassageTime_def (S : Finset V) (hS : S.Nonempty) (ω : AuxEdge G → ℝ) :
    cutPassageTime G S hS ω = S.inf' hS fun i ↦ auxPassageTime G i ω := (rfl)

@[simp]
lemma cutPassageTime_singleton (i : V) (ω : AuxEdge G → ℝ) :
    cutPassageTime G {i} (Finset.singleton_nonempty i) ω = auxPassageTime G i ω := by
  simp [cutPassageTime_def]

theorem measurable_cutPassageTime (S : Finset V) (hS : S.Nonempty) :
    Measurable (cutPassageTime G S hS) := by
  have heq : cutPassageTime G S hS =
      fun ω ↦ ⨅ i : S, auxPassageTime G i.1 ω := by
    ext ω
    have : Nonempty S := hS.to_subtype
    have hinf :
        Finset.univ.inf' Finset.univ_nonempty (fun i : S ↦ auxPassageTime G i.1 ω) =
          ⨅ i : S, auxPassageTime G i.1 ω :=
      Finset.inf'_univ_eq_ciInf fun i : S ↦ auxPassageTime G i.1 ω
    rw [← hinf]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro i _
      rw [cutPassageTime_def]
      exact Finset.inf'_le (fun v ↦ auxPassageTime G v ω) i.2
    · rw [cutPassageTime_def, Finset.le_inf'_iff]
      intro v hv
      exact Finset.inf'_le (fun i : S ↦ auxPassageTime G i.1 ω) (Finset.mem_univ ⟨v, hv⟩)
  rw [heq]
  exact Measurable.iInf fun i : S ↦ measurable_auxPassageTime G i.1

theorem cutPassageTime_nonneg (S : Finset V) (hS : S.Nonempty) {ω : AuxEdge G → ℝ}
    (hω : ∀ e, 0 ≤ ω e) : 0 ≤ cutPassageTime G S hS ω := by
  rw [cutPassageTime_def, Finset.le_inf'_iff]
  intro i _
  exact auxPassageTime_nonneg G i hω

/-- **Cut-Avoidance Lemma**: when all edge weights are nonnegative, `cutPassageTime G S hS ω`
depends only on weights of edges whose head does not lie in `S`. -/
theorem cutPassageTime_eq_of_eq_on_nonEntering (S : Finset V) (hS : S.Nonempty)
    {ω₁ ω₂ : AuxEdge G → ℝ} (hω₁ : ∀ e, 0 ≤ ω₁ e) (hω₂ : ∀ e, 0 ≤ ω₂ e)
    (heq : ∀ e : AuxEdge G, (∀ z ∈ S, e.val.2 ≠ some z) → ω₁ e = ω₂ e) :
    cutPassageTime G S hS ω₁ = cutPassageTime G S hS ω₂ := by
  have hle : ∀ (a b : AuxEdge G → ℝ), (∀ e, 0 ≤ a e) →
      (∀ e : AuxEdge G, (∀ z ∈ S, e.val.2 ≠ some z) → a e = b e) →
      cutPassageTime G S hS b ≤ cutPassageTime G S hS a := by
    intro a b ha hab
    rw [cutPassageTime_def G S hS a, Finset.le_inf'_iff]
    intro i hi
    obtain ⟨γ₀, hγ₀⟩ := exists_auxSourcePathTime_eq_auxPassageTime G i a
    obtain ⟨x, hxS, γ, havoid, hleγ⟩ :=
      walk_suffix_avoiding_aux S ha γ₀.2.1 ⟨i, γ₀.2.1.start_mem_support, hi⟩
    rw [← AuxSourcePath.toAuxWalk_def, ← auxSourcePathTime_def] at hleγ
    have htime_eq : auxSourcePathTime b γ = auxSourcePathTime a γ :=
      auxSourcePathTime_eq_of_avoids (fun e he ↦ (hab e he).symm) γ havoid
    calc cutPassageTime G S hS b ≤ auxPassageTime G x b := by
          rw [cutPassageTime_def]
          exact Finset.inf'_le _ hxS
      _ ≤ auxSourcePathTime b γ := auxPassageTime_le G x b γ
      _ = auxSourcePathTime a γ := htime_eq
      _ ≤ auxSourcePathTime a γ₀ := hleγ
      _ = auxPassageTime G i a := hγ₀
  exact le_antisymm (hle ω₂ ω₁ hω₂ fun e h ↦ (heq e h).symm) (hle ω₁ ω₂ hω₁ heq)

/-- Outgoing boundary cut edges leaving vertex set `S : Finset V` in `G'`. -/
def cutOutEdges (S : Finset V) : Finset (AuxEdge G) :=
  Finset.univ.filter fun e ↦ (∃ u ∈ S, e.val.1 = some u) ∧ (∀ v ∈ S, e.val.2 ≠ some v)

/-- Internal outgoing boundary edges leaving `S` into `V \ S` in `G'`. -/
def cutOutIntEdges (S : Finset V) : Finset (AuxEdge G) :=
  Finset.univ.filter fun e ↦
    (∃ u ∈ S, e.val.1 = some u) ∧ ∃ v, v ∉ S ∧ e.val.2 = some v

lemma mem_cutOutEdges_iff (S : Finset V) (e : AuxEdge G) :
    e ∈ cutOutEdges G S ↔ (∃ u ∈ S, e.val.1 = some u) ∧ (∀ v ∈ S, e.val.2 ≠ some v) := by
  simp [cutOutEdges]

lemma mem_cutOutIntEdges_iff (S : Finset V) (e : AuxEdge G) :
    e ∈ cutOutIntEdges G S ↔
      (∃ u ∈ S, e.val.1 = some u) ∧ ∃ v, v ∉ S ∧ e.val.2 = some v := by
  simp [cutOutIntEdges]

lemma cutOutIntEdges_subset_cutOutEdges (S : Finset V) :
    cutOutIntEdges G S ⊆ cutOutEdges G S := by
  intro e he
  rw [mem_cutOutIntEdges_iff] at he
  rw [mem_cutOutEdges_iff]
  refine ⟨he.1, fun z hz hval ↦ ?_⟩
  rcases he.2 with ⟨v, hv, hv_eq⟩
  have hzv : v = z := Option.some.inj (hv_eq.symm.trans hval)
  exact hv (hzv ▸ hz)

lemma toSource_mem_cutOutEdges {S : Finset V} {u : V} (hu : u ∈ S) :
    AuxEdge.toSource G u ∈ cutOutEdges G S := by
  rw [mem_cutOutEdges_iff]
  exact ⟨⟨u, hu, rfl⟩, fun v _ h ↦ by simp at h⟩

lemma cutOutEdges_nonempty {S : Finset V} (hS : S.Nonempty) :
    (cutOutEdges G S).Nonempty :=
  ⟨AuxEdge.toSource G hS.choose, toSource_mem_cutOutEdges G hS.choose_spec⟩

/-- Total exponential exit rate leaving subset `S` in `G'`. -/
noncomputable def cutTotalRate (rate : ℝ) (S : Finset V) : ℝ :=
  ∑ e ∈ cutOutEdges G S, auxEdgeRate G rate e

lemma cutTotalRate_def (rate : ℝ) (S : Finset V) :
    cutTotalRate G rate S = ∑ e ∈ cutOutEdges G S, auxEdgeRate G rate e := (rfl)

lemma cutTotalRate_pos {rate : ℝ} (hrate : 0 < rate) {S : Finset V} (hS : S.Nonempty) :
    0 < cutTotalRate G rate S :=
  Finset.sum_pos (fun e _ ↦ auxEdgeRate_pos G hrate e) (cutOutEdges_nonempty G hS)

private lemma dart_notMem_cutOutEdges_of_fst_notMem {S : Finset V} {u w : V}
    (p : G.Walk u w) (hp : ∀ z ∈ p.support, z ∉ S) :
    (∀ d ∈ p.darts, AuxEdge.internal d.adj ∉ cutOutEdges G S) ∧
      AuxEdge.toSource G w ∉ cutOutEdges G S := by
  refine ⟨fun d hd hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [mem_cutOutEdges_iff] at hc
    rcases hc.1 with ⟨x, hxS, hx_eq⟩
    have hdx : d.fst = x := Option.some.inj (by simpa [AuxEdge.internal_val] using hx_eq)
    exact hp x (hdx ▸ (mem_support_of_mem_darts p hd).1) hxS
  · rw [mem_cutOutEdges_iff] at hc
    rcases hc.1 with ⟨x, hxS, hx_eq⟩
    have hwx : w = x := Option.some.inj (by simpa [AuxEdge.toSource_val] using hx_eq)
    exact hp x (hwx ▸ p.end_mem_support) hxS

private lemma cons_firstEdge_mem_cutOutEdges {S : Finset V} {u w : V} (hu : u ∈ S) :
    ∀ (p : G.Walk u w), (∀ z ∈ p.support.tail, z ∉ S) →
      match p with
      | .nil => AuxEdge.toSource G u ∈ cutOutEdges G S ∧ True
      | .cons h q => AuxEdge.internal h ∈ cutOutEdges G S ∧
          (∀ d ∈ q.darts, AuxEdge.internal d.adj ∉ cutOutEdges G S) ∧
          AuxEdge.toSource G w ∉ cutOutEdges G S
  | .nil, _ => ⟨toSource_mem_cutOutEdges G hu, trivial⟩
  | .cons h q, havoid => by
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at havoid
    have hq_pair := dart_notMem_cutOutEdges_of_fst_notMem G q havoid
    refine ⟨?_, hq_pair.1, hq_pair.2⟩
    rw [mem_cutOutEdges_iff]
    refine ⟨⟨u, hu, rfl⟩, fun z hz hval ↦ ?_⟩
    have hzv : _ = z := Option.some.inj (by simpa [AuxEdge.internal_val] using hval)
    exact havoid z (hzv ▸ q.start_mem_support) hz

/-- **Deterministic Dijkstra Step Equation**: if `e₀ ∈ cutOutEdges G S` minimizes `ω` over
`cutOutEdges G S` with nonnegative weights `ω ≥ 0`, then:
- if `e₀.val.2 = none`, `cutPassageTime G S hS ω = ω e₀`;
- if `e₀.val.2 = some v` (`v ∉ S`), `cutPassageTime G S hS ω = ω e₀ +
  cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
    (fun e ↦ if e ∈ cutOutEdges G S then ω e - ω e₀ else ω e)`. -/
theorem cutPassageTime_eq_add_insert {S : Finset V} (hS : S.Nonempty) {ω : AuxEdge G → ℝ}
    (hω : ∀ e, 0 ≤ ω e) {e₀ : AuxEdge G} (he₀ : e₀ ∈ cutOutEdges G S)
    (hmin : ∀ e ∈ cutOutEdges G S, ω e₀ ≤ ω e) :
    match e₀.val.2 with
    | none => cutPassageTime G S hS ω = ω e₀
    | some v => cutPassageTime G S hS ω = ω e₀ +
        cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
          (fun e ↦ if e ∈ cutOutEdges G S then ω e - ω e₀ else ω e) := by
  rcases hval2 : e₀.val.2 with _ | v
  · apply le_antisymm
    · rw [mem_cutOutEdges_iff] at he₀
      rcases he₀.1 with ⟨u, huS, hu_eq⟩
      have he₀_eq : e₀ = AuxEdge.toSource G u := Subtype.ext (Prod.ext hu_eq hval2)
      rw [he₀_eq, cutPassageTime_def]
      exact (Finset.inf'_le (fun x ↦ auxPassageTime G x ω) huS).trans
        (auxPassageTime_le_toSource G u ω)
    · rw [cutPassageTime_def, Finset.le_inf'_iff]
      intro i hi
      obtain ⟨γ₀, hγ₀⟩ := exists_auxSourcePathTime_eq_auxPassageTime G i ω
      obtain ⟨x, hxS, γ, havoid, hleγ⟩ :=
        walk_suffix_avoiding_aux S hω γ₀.2.1 ⟨i, γ₀.2.1.start_mem_support, hi⟩
      rw [← AuxSourcePath.toAuxWalk_def, ← auxSourcePathTime_def] at hleγ
      suffices ω e₀ ≤ auxSourcePathTime ω γ from hγ₀ ▸ this.trans hleγ
      rcases γ with ⟨w, ⟨p, hp⟩⟩
      cases p with
      | nil =>
        have hnil : (⟨x, ⟨SimpleGraph.Walk.nil, hp⟩⟩ : AuxSourcePath G x) =
            AuxSourcePath.direct G x := rfl
        rw [hnil, auxSourcePathTime_direct]
        exact hmin _ (toSource_mem_cutOutEdges G hxS)
      | @cons _ y _ hadj q =>
        have hinfo := cons_firstEdge_mem_cutOutEdges G hxS (.cons hadj q) havoid
        rw [auxSourcePathTime_eq_darts_sum, SimpleGraph.Walk.darts_cons, List.map_cons,
          List.sum_cons, add_assoc]
        have htail_nn : 0 ≤ (q.darts.map fun d : G.Dart ↦ ω (AuxEdge.internal d.adj)).sum +
            ω (AuxEdge.toSource G w) :=
          add_nonneg (List.sum_nonneg fun z hz ↦ by
            rcases List.mem_map.mp hz with ⟨d, _, rfl⟩; exact hω _) (hω _)
        exact (hmin _ hinfo.1).trans (le_add_of_nonneg_right htail_nn)
  · dsimp only
    let S' := insert v S
    let hS' := Finset.insert_nonempty v S
    let ω' : AuxEdge G → ℝ := fun e ↦ if e ∈ cutOutEdges G S then ω e - ω e₀ else ω e
    have hω' : ∀ e, 0 ≤ ω' e := fun e ↦ by
      dsimp only [ω']
      split_ifs with he
      · linarith [hmin e he]
      · exact hω e
    have he₀_mem := he₀
    rw [mem_cutOutEdges_iff] at he₀_mem
    rcases he₀_mem.1 with ⟨u, huS, hu_eq⟩
    have hv_notS : v ∉ S := fun hvS ↦ he₀_mem.2 v hvS hval2
    have he₀_adj : G.Adj u v := by
      have heq1 : e₀.val.1 = some u := hu_eq
      have heq2 : e₀.val.2 = some v := hval2
      rcases e₀ with ⟨⟨a, b⟩, hab⟩
      dsimp only at heq1 heq2
      subst heq1; subst heq2
      exact hab.symm
    have he₀_eq : e₀ = AuxEdge.internal he₀_adj := Subtype.ext (Prod.ext hu_eq hval2)
    apply le_antisymm
    · have hle_suff : ∀ x ∈ S', ∀ γ' : AuxSourcePath G x,
          (∀ z ∈ γ'.2.1.support.tail, z ∉ S') →
          cutPassageTime G S hS ω ≤ ω e₀ + auxSourcePathTime ω' γ' := by
        intro x hxS' γ' havoid'
        rcases Finset.mem_insert.mp hxS' with hxv | hxS
        · subst hxv
          rcases γ' with ⟨w, ⟨q, hq⟩⟩
          have hq_notS : ∀ z ∈ q.support, z ∉ S := by
            intro z hz hzS
            have hq_sup : q.support = x :: q.support.tail := by cases q <;> simp
            rw [hq_sup, List.mem_cons] at hz
            rcases hz with rfl | hzt
            · exact hv_notS hzS
            · exact havoid' z hzt (Finset.mem_insert_of_mem hzS)
          have hq_edges := dart_notMem_cutOutEdges_of_fst_notMem G q hq_notS
          have hcongr_tail : auxSourcePathTime ω' ⟨w, ⟨q, hq⟩⟩ =
              auxSourcePathTime ω ⟨w, ⟨q, hq⟩⟩ := by
            rw [auxSourcePathTime_eq_darts_sum, auxSourcePathTime_eq_darts_sum]
            congr 1
            · congr 1
              refine List.map_congr_left fun d hd ↦ ?_
              exact ite_eq_right (hq_edges.1 d hd)
            · exact ite_eq_right hq_edges.2
          have hu_not_q : u ∉ q.support := fun huq ↦ hq_notS u huq huS
          have hpath_cons : (SimpleGraph.Walk.cons he₀_adj q).IsPath := by
            rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
            exact ⟨hu_not_q, hq.support_nodup⟩
          let γ_full : AuxSourcePath G u :=
            ⟨w, ⟨SimpleGraph.Walk.cons he₀_adj q, hpath_cons⟩⟩
          have hfull_time : auxSourcePathTime ω γ_full =
              ω e₀ + auxSourcePathTime ω ⟨w, ⟨q, hq⟩⟩ := by
            rw [auxSourcePathTime_eq_darts_sum, auxSourcePathTime_eq_darts_sum]
            change ((SimpleGraph.Walk.cons he₀_adj q).darts.map
                  fun d : G.Dart ↦ ω (AuxEdge.internal d.adj)).sum +
                ω (AuxEdge.toSource G w) =
              ω e₀ + ((q.darts.map fun d : G.Dart ↦ ω (AuxEdge.internal d.adj)).sum +
                ω (AuxEdge.toSource G w))
            rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ← he₀_eq, add_assoc]
          rw [hcongr_tail, ← hfull_time, cutPassageTime_def]
          exact (Finset.inf'_le (fun y ↦ auxPassageTime G y ω) huS).trans
            (auxPassageTime_le G u ω γ_full)
        · have havoid_S : ∀ z ∈ γ'.2.1.support.tail, z ∉ S := fun z hz hzS ↦
            havoid' z hz (Finset.mem_insert_of_mem hzS)
          rcases γ' with ⟨w, ⟨p, hp⟩⟩
          cases p with
          | nil =>
            have hnil : (⟨x, ⟨SimpleGraph.Walk.nil, hp⟩⟩ : AuxSourcePath G x) =
                AuxSourcePath.direct G x := rfl
            rw [hnil, auxSourcePathTime_direct]
            have hsrc := toSource_mem_cutOutEdges G hxS
            have hω'_src : ω' (AuxEdge.toSource G x) = ω (AuxEdge.toSource G x) - ω e₀ :=
              ite_eq_left hsrc
            rw [hω'_src, cutPassageTime_def]
            linarith [(Finset.inf'_le (fun y ↦ auxPassageTime G y ω) hxS).trans
              (auxPassageTime_le_toSource G x ω)]
          | @cons _ y _ hadj q =>
            have hinfo := cons_firstEdge_mem_cutOutEdges G hxS (.cons hadj q) havoid_S
            have hω'_first : ω' (AuxEdge.internal hadj) = ω (AuxEdge.internal hadj) - ω e₀ :=
              ite_eq_left hinfo.1
            have hsum_eq :
                (q.darts.map fun d : G.Dart ↦ ω' (AuxEdge.internal d.adj)).sum +
                  ω' (AuxEdge.toSource G w) =
                (q.darts.map fun d : G.Dart ↦ ω (AuxEdge.internal d.adj)).sum +
                  ω (AuxEdge.toSource G w) := by
              congr 1
              · congr 1
                refine List.map_congr_left fun d hd ↦ ite_eq_right (hinfo.2.1 d hd)
              · exact ite_eq_right hinfo.2.2
            have htime : ω e₀ + auxSourcePathTime ω' ⟨w, ⟨.cons hadj q, hp⟩⟩ =
                auxSourcePathTime ω ⟨w, ⟨.cons hadj q, hp⟩⟩ := by
              rw [auxSourcePathTime_eq_darts_sum, auxSourcePathTime_eq_darts_sum]
              change ω e₀ + (((SimpleGraph.Walk.cons hadj q).darts.map
                    fun d : G.Dart ↦ ω' (AuxEdge.internal d.adj)).sum +
                  ω' (AuxEdge.toSource G w)) =
                ((SimpleGraph.Walk.cons hadj q).darts.map
                  fun d : G.Dart ↦ ω (AuxEdge.internal d.adj)).sum +
                ω (AuxEdge.toSource G w)
              simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, hω'_first]
              rw [add_assoc (ω (AuxEdge.internal hadj) - ω e₀), hsum_eq]
              ring
            rw [htime, cutPassageTime_def]
            exact (Finset.inf'_le (fun z ↦ auxPassageTime G z ω) hxS).trans
              (auxPassageTime_le G x ω ⟨w, ⟨.cons hadj q, hp⟩⟩)
      obtain ⟨i, hiS', hi_min⟩ :=
        Finset.exists_mem_eq_inf' hS' (fun x ↦ auxPassageTime G x ω')
      have hcut_eq : cutPassageTime G S' hS' ω' = auxPassageTime G i ω' := by
        rw [cutPassageTime_def, hi_min]
      change cutPassageTime G S hS ω ≤ ω e₀ + cutPassageTime G S' hS' ω'
      rw [hcut_eq]
      obtain ⟨γ₀, hγ₀⟩ := exists_auxSourcePathTime_eq_auxPassageTime G i ω'
      obtain ⟨x, hxS', γ', havoid', hleγ'⟩ :=
        walk_suffix_avoiding_aux S' hω' γ₀.2.1 ⟨i, γ₀.2.1.start_mem_support, hiS'⟩
      rw [← AuxSourcePath.toAuxWalk_def, ← auxSourcePathTime_def] at hleγ'
      have h1 := hle_suff x hxS' γ' havoid'
      rw [← hγ₀]
      linarith
    · change ω e₀ + cutPassageTime G S' hS' ω' ≤ cutPassageTime G S hS ω
      rw [cutPassageTime_def G S hS ω, Finset.le_inf'_iff]
      intro i hiS
      obtain ⟨γ₀, hγ₀⟩ := exists_auxSourcePathTime_eq_auxPassageTime G i ω
      obtain ⟨x, hxS, γ, havoid, hleγ⟩ :=
        walk_suffix_avoiding_aux S hω γ₀.2.1 ⟨i, γ₀.2.1.start_mem_support, hiS⟩
      rw [← AuxSourcePath.toAuxWalk_def, ← auxSourcePathTime_def] at hleγ
      suffices ω e₀ + cutPassageTime G S' hS' ω' ≤ auxSourcePathTime ω γ from
        hγ₀ ▸ this.trans hleγ
      rcases γ with ⟨w, ⟨p, hp⟩⟩
      cases p with
      | nil =>
        have hsrc_S : AuxEdge.toSource G x ∈ cutOutEdges G S := toSource_mem_cutOutEdges G hxS
        have hω'_src : ω' (AuxEdge.toSource G x) = ω (AuxEdge.toSource G x) - ω e₀ :=
          ite_eq_left hsrc_S
        have hcut_le : cutPassageTime G S' hS' ω' ≤ ω (AuxEdge.toSource G x) - ω e₀ := by
          rw [← hω'_src, cutPassageTime_def]
          exact (Finset.inf'_le (fun z ↦ auxPassageTime G z ω')
            (Finset.mem_insert_of_mem hxS)).trans (auxPassageTime_le_toSource G x ω')
        have hnil : (⟨x, ⟨SimpleGraph.Walk.nil, hp⟩⟩ : AuxSourcePath G x) =
            AuxSourcePath.direct G x := rfl
        rw [hnil, auxSourcePathTime_direct]
        linarith
      | @cons _ y _ hadj q =>
        have hinfo := cons_firstEdge_mem_cutOutEdges G hxS (.cons hadj q) havoid
        have hsum_eq :
            (q.darts.map fun d : G.Dart ↦ ω' (AuxEdge.internal d.adj)).sum +
              ω' (AuxEdge.toSource G w) =
            (q.darts.map fun d : G.Dart ↦ ω (AuxEdge.internal d.adj)).sum +
              ω (AuxEdge.toSource G w) := by
          congr 1
          · congr 1
            refine List.map_congr_left fun d hd ↦ ite_eq_right (hinfo.2.1 d hd)
          · exact ite_eq_right hinfo.2.2
        by_cases hyv : y = v
        · subst hyv
          have hq_path : q.IsPath := hp.of_cons
          have hcut_le : cutPassageTime G S' hS' ω' ≤ auxSourcePathTime ω' ⟨w, ⟨q, hq_path⟩⟩ := by
            rw [cutPassageTime_def]
            exact (Finset.inf'_le (fun z ↦ auxPassageTime G z ω')
              (Finset.mem_insert_self y S)).trans
              (auxPassageTime_le G y ω' ⟨w, ⟨q, hq_path⟩⟩)
          rw [auxSourcePathTime_eq_darts_sum] at hcut_le ⊢
          change ω e₀ + cutPassageTime G S' hS' ω' ≤
            ((SimpleGraph.Walk.cons hadj q).darts.map
              fun d : G.Dart ↦ ω (AuxEdge.internal d.adj)).sum +
            ω (AuxEdge.toSource G w)
          rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
          have hq_le : cutPassageTime G S' hS' ω' ≤
              (q.darts.map fun d : G.Dart ↦ ω (AuxEdge.internal d.adj)).sum +
                ω (AuxEdge.toSource G w) := hsum_eq ▸ hcut_le
          linarith [hmin _ hinfo.1]
        · have hω'_first : ω' (AuxEdge.internal hadj) = ω (AuxEdge.internal hadj) - ω e₀ :=
            ite_eq_left hinfo.1
          have hcut_le : cutPassageTime G S' hS' ω' ≤
              auxSourcePathTime ω' ⟨w, ⟨.cons hadj q, hp⟩⟩ := by
            rw [cutPassageTime_def]
            exact (Finset.inf'_le (fun z ↦ auxPassageTime G z ω')
              (Finset.mem_insert_of_mem hxS)).trans
              (auxPassageTime_le G x ω' ⟨w, ⟨.cons hadj q, hp⟩⟩)
          rw [auxSourcePathTime_eq_darts_sum] at hcut_le
          rw [auxSourcePathTime_eq_darts_sum]
          change ω e₀ + cutPassageTime G S' hS' ω' ≤
            ((SimpleGraph.Walk.cons hadj q).darts.map
              fun d : G.Dart ↦ ω (AuxEdge.internal d.adj)).sum +
            ω (AuxEdge.toSource G w)
          change cutPassageTime G S' hS' ω' ≤
            ((SimpleGraph.Walk.cons hadj q).darts.map
              fun d : G.Dart ↦ ω' (AuxEdge.internal d.adj)).sum +
            ω' (AuxEdge.toSource G w) at hcut_le
          simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, hω'_first]
            at hcut_le ⊢
          rw [add_assoc (ω (AuxEdge.internal hadj) - ω e₀), hsum_eq] at hcut_le
          linarith

/-- Survival probability $\mathbb{P}(t < T(S, n_0))$ of the subset first-passage time under
`auxWeightMeasure G rate`. -/
noncomputable def auxCutSurvProb (rate : ℝ) (S : Finset V) (hS : S.Nonempty) (t : ℝ) : ℝ :=
  (auxWeightMeasure G rate).real {ω | t < cutPassageTime G S hS ω}

lemma auxCutSurvProb_def (rate : ℝ) (S : Finset V) (hS : S.Nonempty) (t : ℝ) :
    auxCutSurvProb G rate S hS t =
      (auxWeightMeasure G rate).real {ω | t < cutPassageTime G S hS ω} := (rfl)

omit [DecidableEq V] in
lemma isFiniteMeasure_auxWeightMeasure (rate : ℝ) :
    IsFiniteMeasure (auxWeightMeasure G rate) := by
  have : ∀ e : AuxEdge G, IsFiniteMeasure (expMeasure (auxEdgeRate G rate e)) := fun e ↦ by
    rcases le_or_gt (auxEdgeRate G rate e) 0 with hle | hlt
    · rw [expMeasure_of_nonpos hle]; infer_instance
    · have := isProbabilityMeasure_expMeasure hlt; infer_instance
  rw [auxWeightMeasure_def]
  infer_instance

lemma antitone_auxCutSurvProb (rate : ℝ) (S : Finset V) (hS : S.Nonempty) :
    Antitone (auxCutSurvProb G rate S hS) := by
  intro t₁ t₂ ht
  have : IsFiniteMeasure (auxWeightMeasure G rate) := isFiniteMeasure_auxWeightMeasure G rate
  rw [auxCutSurvProb_def, auxCutSurvProb_def]
  exact measureReal_mono (fun ω hω ↦ lt_of_le_of_lt ht hω)

lemma auxCutSurvProb_mem_Icc {rate : ℝ} (hrate : 0 < rate) (S : Finset V) (hS : S.Nonempty)
    (t : ℝ) : 0 ≤ auxCutSurvProb G rate S hS t ∧ auxCutSurvProb G rate S hS t ≤ 1 := by
  have : IsProbabilityMeasure (auxWeightMeasure G rate) :=
    isProbabilityMeasure_auxWeightMeasure G hrate
  rw [auxCutSurvProb_def]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

lemma measurable_auxCutSurvProb (rate : ℝ) (S : Finset V) (hS : S.Nonempty) :
    Measurable (auxCutSurvProb G rate S hS) :=
  (antitone_auxCutSurvProb G rate S hS).measurable

end SubsetPercolationDeterministic

end Papers.arxiv_2501_13086

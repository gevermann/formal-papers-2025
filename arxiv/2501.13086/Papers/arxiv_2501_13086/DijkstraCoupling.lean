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
public import Papers.arxiv_2501_13086.ReversedCutVolterra

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Generalized Dijkstra Cut Coupling and Stationary Hopcount Peeling

This module develops generalized Dijkstra cut-path functionals, almost-sure uniqueness of minimum
passage paths, deterministic Dijkstra step equations, and the stationary boundary-cut peeling
theorem under `auxWeightMeasure G rate` for `arXiv:2501.13086v1`:

1. `CutSourcePath`, `cutPathTime`, `cutPathHop`, `selectMinCutPath`, `cutMinPassageTime`,
   `cutMinHopCount`, singleton agreement, measurability, integrability, bounds, and cut-avoidance.
2. `measure_singleton_expMeasure`, `ae_distinct_auxEdge_auxWeightMeasure`,
   `ae_pairwise_ne_cutPathTime`, and `ae_cutMinHopCount_singleton_eq_auxHopCount`.
3. `auxEdgeSrcVertex`, `cutMinHopCount_eq_of_lt_cutOutEdges`, and `cutMinPassageTime_eq_add_insert`.
4. `integral_comp_cutMinHopCount_peeling` and `integral_comp_auxHopCount_peeling`.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. `CutSourcePath G S` and Generalized Dijkstra Functionals -/

section CutSourcePaths

variable {V : Type*}

/-- A simple directed path from some `u ∈ S` to `none` ($n_0$) whose tail avoids `S`. -/
abbrev CutSourcePath (G : SimpleGraph V) (S : Finset V) :=
  Σ u : S, {γ : AuxSourcePath G u.1 // ∀ z ∈ γ.2.1.support.tail, z ∉ S}

/-- The direct 1-hop path from `u ∈ S` to `none` ($n_0$) in `CutSourcePath G S`. -/
@[expose] def CutSourcePath.direct (G : SimpleGraph V) {S : Finset V} {u : V} (hu : u ∈ S) :
    CutSourcePath G S := ⟨⟨u, hu⟩, AuxSourcePath.direct G u, by intro _ h; cases h⟩

@[simp] lemma CutSourcePath.direct_fst (G : SimpleGraph V) {S : Finset V} {u : V} (hu : u ∈ S) :
    (CutSourcePath.direct G hu).1 = ⟨u, hu⟩ := rfl

@[simp] lemma CutSourcePath.direct_path (G : SimpleGraph V) {S : Finset V} {u : V} (hu : u ∈ S) :
    (CutSourcePath.direct G hu).2.1 = AuxSourcePath.direct G u := rfl

/-- Any nonempty vertex subset `S` has a nonempty type `CutSourcePath G S`. -/
theorem CutSourcePath.nonempty (G : SimpleGraph V) {S : Finset V} (hS : S.Nonempty) :
    Nonempty (CutSourcePath G S) := ⟨CutSourcePath.direct G hS.choose_spec⟩

/-- Total passage time along a cut source path `p : CutSourcePath G S`. -/
def cutPathTime {G : SimpleGraph V} {S : Finset V} (ω : AuxEdge G → ℝ)
    (p : CutSourcePath G S) : ℝ := auxSourcePathTime ω p.2.1

lemma cutPathTime_def {G : SimpleGraph V} {S : Finset V} (ω : AuxEdge G → ℝ) :
    cutPathTime (G := G) (S := S) ω = fun p ↦ auxSourcePathTime ω p.2.1 := (rfl)

@[simp, grind =] lemma cutPathTime_apply {G : SimpleGraph V} {S : Finset V}
    (ω : AuxEdge G → ℝ) (p : CutSourcePath G S) :
    cutPathTime ω p = auxSourcePathTime ω p.2.1 := (rfl)

theorem cutPathTime_direct {G : SimpleGraph V} {S : Finset V} (ω : AuxEdge G → ℝ)
    {u : V} (hu : u ∈ S) :
    cutPathTime ω (CutSourcePath.direct G hu) = ω (AuxEdge.toSource G u) := by simp

/-- Generalized hopcount of `p : CutSourcePath G S` starting with base hop count `h0 p.1.1`. -/
def cutPathHop {G : SimpleGraph V} {S : Finset V} (h0 : V → ℕ)
    (p : CutSourcePath G S) : ℕ := h0 p.1.1 + p.2.1.hopLength

lemma cutPathHop_def {G : SimpleGraph V} {S : Finset V} (h0 : V → ℕ) :
    cutPathHop (G := G) (S := S) h0 = fun p ↦ h0 p.1.1 + p.2.1.hopLength := (rfl)

@[simp, grind =] lemma cutPathHop_apply {G : SimpleGraph V} {S : Finset V} (h0 : V → ℕ)
    (p : CutSourcePath G S) : cutPathHop h0 p = h0 p.1.1 + p.2.1.hopLength := (rfl)

theorem cutPathHop_direct {G : SimpleGraph V} {S : Finset V} (h0 : V → ℕ)
    {u : V} (hu : u ∈ S) : cutPathHop h0 (CutSourcePath.direct G hu) = h0 u + 1 := by
  simp only [cutPathHop_apply, CutSourcePath.direct, AuxSourcePath.hopLength_direct]

variable (G : SimpleGraph V)

private noncomputable def selectMinCutPathList (S : Finset V) (hS : S.Nonempty)
    (ω : AuxEdge G → ℝ) : List (CutSourcePath G S) → CutSourcePath G S
  | [] => CutSourcePath.direct G hS.choose_spec
  | p :: rest =>
      let best := selectMinCutPathList S hS ω rest
      if cutPathTime ω p ≤ cutPathTime ω best then p else best

private lemma cutPathTime_selectMinCutPathList_le_of_mem (S : Finset V) (hS : S.Nonempty)
    (ω : AuxEdge G → ℝ) (l : List (CutSourcePath G S)) {p : CutSourcePath G S} (hp : p ∈ l) :
    cutPathTime ω (selectMinCutPathList G S hS ω l) ≤ cutPathTime ω p := by
  induction l with
  | nil => nomatch hp
  | cons a rest ih =>
      dsimp only [selectMinCutPathList]
      rcases List.mem_cons.mp hp with rfl | hmem
      · split_ifs with hle <;> [exact le_rfl; exact (not_le.mp hle).le]
      · split_ifs with hle <;> [exact hle.trans (ih hmem); exact ih hmem]

section FiniteCutPaths

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Deterministic minimizing cut source path from `S` to `none` ($n_0$). -/
noncomputable def selectMinCutPath (S : Finset V) (hS : S.Nonempty) (ω : AuxEdge G → ℝ) :
    CutSourcePath G S :=
  selectMinCutPathList G S hS ω (Finset.univ : Finset (CutSourcePath G S)).toList

theorem cutPathTime_selectMinCutPath_le (S : Finset V) (hS : S.Nonempty) (ω : AuxEdge G → ℝ)
    (p : CutSourcePath G S) : cutPathTime ω (selectMinCutPath G S hS ω) ≤ cutPathTime ω p :=
  cutPathTime_selectMinCutPathList_le_of_mem G S hS ω _ (Finset.mem_toList.mpr (Finset.mem_univ p))

theorem selectMinCutPath_eq_of_lt (S : Finset V) (hS : S.Nonempty) (ω : AuxEdge G → ℝ)
    (p₀ : CutSourcePath G S)
    (hlt : ∀ p : CutSourcePath G S, p ≠ p₀ → cutPathTime ω p₀ < cutPathTime ω p) :
    selectMinCutPath G S hS ω = p₀ := by
  by_contra hne
  linarith [cutPathTime_selectMinCutPath_le G S hS ω p₀, hlt (selectMinCutPath G S hS ω) hne]

/-- Minimum cut passage time from `S` to `none` ($n_0$) over `CutSourcePath G S`. -/
noncomputable def cutMinPassageTime (S : Finset V) (hS : S.Nonempty) (ω : AuxEdge G → ℝ) : ℝ :=
  cutPathTime ω (selectMinCutPath G S hS ω)

lemma cutMinPassageTime_def (S : Finset V) (hS : S.Nonempty) :
    cutMinPassageTime G S hS = fun ω ↦ cutPathTime ω (selectMinCutPath G S hS ω) := (rfl)

lemma cutMinPassageTime_apply (S : Finset V) (hS : S.Nonempty) (ω : AuxEdge G → ℝ) :
    cutMinPassageTime G S hS ω = cutPathTime ω (selectMinCutPath G S hS ω) := (rfl)

theorem cutMinPassageTime_le (S : Finset V) (hS : S.Nonempty) (ω : AuxEdge G → ℝ)
    (p : CutSourcePath G S) : cutMinPassageTime G S hS ω ≤ cutPathTime ω p :=
  cutPathTime_selectMinCutPath_le G S hS ω p

theorem cutMinPassageTime_eq_inf' (S : Finset V) (hS : S.Nonempty) (ω : AuxEdge G → ℝ) :
    have : Nonempty (CutSourcePath G S) := CutSourcePath.nonempty G hS
    cutMinPassageTime G S hS ω =
      Finset.univ.inf' Finset.univ_nonempty (fun p : CutSourcePath G S ↦ cutPathTime ω p) := by
  have : Nonempty (CutSourcePath G S) := CutSourcePath.nonempty G hS
  refine le_antisymm ?_ (Finset.inf'_le _ (Finset.mem_univ _))
  rw [Finset.le_inf'_iff]; exact fun p _ ↦ cutMinPassageTime_le G S hS ω p

/-- Generalized Dijkstra cut hopcount from `S` to `none` ($n_0$) with base counts `h0`. -/
noncomputable def cutMinHopCount (S : Finset V) (hS : S.Nonempty) (h0 : V → ℕ)
    (ω : AuxEdge G → ℝ) : ℕ := cutPathHop h0 (selectMinCutPath G S hS ω)

lemma cutMinHopCount_def (S : Finset V) (hS : S.Nonempty) (h0 : V → ℕ) :
    cutMinHopCount G S hS h0 = fun ω ↦ cutPathHop h0 (selectMinCutPath G S hS ω) := (rfl)

lemma cutMinHopCount_apply (S : Finset V) (hS : S.Nonempty) (h0 : V → ℕ) (ω : AuxEdge G → ℝ) :
    cutMinHopCount G S hS h0 ω = cutPathHop h0 (selectMinCutPath G S hS ω) := (rfl)

private def singletonLiftPath (i : V) (γ : AuxSourcePath G i) : CutSourcePath G {i} :=
  ⟨⟨i, Finset.mem_singleton_self i⟩, γ, fun z hz hzi ↦ by
    obtain rfl := Finset.mem_singleton.mp hzi; rcases γ with ⟨w, ⟨p, hp⟩⟩
    cases p with
    | nil => simp at hz
    | cons _ q =>
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp
        exact hp.1 (by simpa using hz)⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma singletonLiftPath_injective (i : V) : Function.Injective (singletonLiftPath G i) :=
  fun _ _ h ↦ congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

theorem cutMinPassageTime_singleton_eq_auxPassageTime (i : V) (ω : AuxEdge G → ℝ) :
    cutMinPassageTime G {i} (Finset.singleton_nonempty i) ω = auxPassageTime G i ω := by
  refine le_antisymm ?_ ?_
  · rw [auxPassageTime_def, Finset.le_inf'_iff]
    exact fun γ _ ↦ by simpa [singletonLiftPath] using
      cutMinPassageTime_le G {i} (Finset.singleton_nonempty i) ω (singletonLiftPath G i γ)
  · rw [cutMinPassageTime_apply, cutPathTime_apply]
    rcases selectMinCutPath G {i} (Finset.singleton_nonempty i) ω with ⟨⟨u, hu⟩, γ, _⟩
    obtain rfl := Finset.mem_singleton.mp hu; exact auxPassageTime_le G u ω γ

/-- On `S = {i}` with zero base hop counts, pairwise distinct `auxSourcePathTime ω` yields
`cutMinHopCount G {i} ... (fun _ ↦ 0) ω = auxHopCount G i ω`. -/
theorem cutMinHopCount_singleton_eq_auxHopCount (i : V) (ω : AuxEdge G → ℝ)
    (huniq : ∀ p₁ p₂ : AuxSourcePath G i, p₁ ≠ p₂ →
      auxSourcePathTime ω p₁ ≠ auxSourcePathTime ω p₂) :
    cutMinHopCount G {i} (Finset.singleton_nonempty i) (fun _ ↦ 0) ω = auxHopCount G i ω := by
  let γ₀ := auxMinimizingPath G i ω
  have hsel : selectMinCutPath G {i} (Finset.singleton_nonempty i) ω =
      singletonLiftPath G i γ₀ := by
    refine selectMinCutPath_eq_of_lt G {i} (Finset.singleton_nonempty i) ω _ fun p hp ↦ ?_
    rcases p with ⟨⟨u, hu⟩, γ, _⟩; obtain rfl := Finset.mem_singleton.mp hu
    exact lt_of_le_of_ne (by
      rw [cutPathTime_apply, cutPathTime_apply, singletonLiftPath,
        auxSourcePathTime_auxMinimizingPath]; exact auxPassageTime_le ..)
      (huniq γ₀ γ fun h ↦ hp (by subst h; rfl))
  rw [cutMinHopCount_apply, hsel, cutPathHop_apply, zero_add, auxHopCount_def]; rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma measurable_selectMinCutPathList_aux (S : Finset V) (hS : S.Nonempty)
    (l : List (CutSourcePath G S)) :
    (Measurable fun ω : AuxEdge G → ℝ ↦ cutPathTime ω (selectMinCutPathList G S hS ω l)) ∧
    ∀ p₀ : CutSourcePath G S,
      MeasurableSet {ω : AuxEdge G → ℝ | selectMinCutPathList G S hS ω l = p₀} := by
  classical
  induction l with
  | nil =>
      exact ⟨by simp_rw [selectMinCutPathList, cutPathTime_direct]; exact measurable_pi_apply _,
        fun p₀ ↦ by dsimp only [selectMinCutPathList]
                    by_cases h : CutSourcePath.direct G hS.choose_spec = p₀ <;> simp [h]⟩
  | cons p rest ih =>
      let A : Set (AuxEdge G → ℝ) :=
        {ω | cutPathTime ω p ≤ cutPathTime ω (selectMinCutPathList G S hS ω rest)}
      have hm_p : Measurable fun ω : AuxEdge G → ℝ ↦ cutPathTime ω p := by
        simp_rw [cutPathTime_apply, auxSourcePathTime_eq_darts_sum]
        refine Measurable.add ?_ (measurable_pi_apply _)
        induction p.2.1.2.1.darts with
        | nil => simp
        | cons d _ ihd =>
            simp only [List.map_cons, List.sum_cons]; exact (measurable_pi_apply _).add ihd
      have hA : MeasurableSet A := measurableSet_le hm_p ih.1
      refine ⟨?_, fun p₀ ↦ ?_⟩
      · have hfn : (fun ω ↦ cutPathTime ω (selectMinCutPathList G S hS ω (p :: rest))) =
            fun ω ↦ if ω ∈ A then cutPathTime ω p
              else cutPathTime ω (selectMinCutPathList G S hS ω rest) :=
          funext fun ω ↦ by
            dsimp only [selectMinCutPathList, A]; simp only [Set.mem_ofPred_eq]; split_ifs <;> rfl
        rw [hfn]; exact Measurable.ite hA hm_p ih.1
      · have hset : {ω | selectMinCutPathList G S hS ω (p :: rest) = p₀} =
            (A ∩ {ω | p = p₀}) ∪ (Aᶜ ∩ {ω | selectMinCutPathList G S hS ω rest = p₀}) := by
          ext ω; simp only [Set.mem_ofPred_eq, selectMinCutPathList, Set.mem_union,
            Set.mem_inter_iff, Set.mem_compl_iff, A]
          by_cases hle : cutPathTime ω p ≤ cutPathTime ω (selectMinCutPathList G S hS ω rest)
          · rw [ite_eq_left hle]; simp only [hle, true_and, not_true_eq_false, false_and, or_false]
          · rw [ite_eq_right hle]; simp only [hle, false_and, false_or, not_false_eq_true, true_and]
        rw [hset]
        exact (hA.inter (by by_cases hp : p = p₀ <;> simp [hp])).union (hA.compl.inter (ih.2 p₀))

theorem measurable_cutMinPassageTime (S : Finset V) (hS : S.Nonempty) :
    Measurable (cutMinPassageTime G S hS) := (measurable_selectMinCutPathList_aux G S hS _).1

theorem measurable_cutMinHopCount (S : Finset V) (hS : S.Nonempty) (h0 : V → ℕ) :
    Measurable (cutMinHopCount G S hS h0) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hpre : cutMinHopCount G S hS h0 ⁻¹' {m} =
      ⋃ p₀ ∈ (Finset.univ : Finset (CutSourcePath G S)).filter (fun p ↦ cutPathHop h0 p = m),
        {ω | selectMinCutPath G S hS ω = p₀} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, cutMinHopCount_apply, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    exact ⟨fun hm ↦ ⟨selectMinCutPath G S hS ω, hm, rfl⟩, fun ⟨_, hlen, heq⟩ ↦ heq ▸ hlen⟩
  rw [hpre]
  exact Finset.measurableSet_biUnion _ fun p₀ _ ↦
    (measurable_selectMinCutPathList_aux G S hS _).2 p₀

theorem measurable_comp_cutMinHopCount {α : Type*} [MeasurableSpace α]
    (S : Finset V) (hS : S.Nonempty) (h0 : V → ℕ) (f : ℕ → α) :
    Measurable fun ω : AuxEdge G → ℝ ↦ f (cutMinHopCount G S hS h0 ω) :=
  (measurable_from_top : Measurable f).comp (measurable_cutMinHopCount G S hS h0)

theorem cutMinHopCount_pos (S : Finset V) (hS : S.Nonempty) (h0 : V → ℕ) (ω : AuxEdge G → ℝ) :
    0 < cutMinHopCount G S hS h0 ω :=
  Nat.add_pos_right _ (selectMinCutPath G S hS ω).2.1.hopLength_pos

theorem cutMinHopCount_le (S : Finset V) (hS : S.Nonempty) (h0 : V → ℕ) (ω : AuxEdge G → ℝ) :
    cutMinHopCount G S hS h0 ω ≤ S.sup' hS h0 + Fintype.card V :=
  Nat.add_le_add (Finset.le_sup' h0 (selectMinCutPath G S hS ω).1.2)
    (selectMinCutPath G S hS ω).2.1.hopLength_le_card

theorem integrable_comp_cutMinHopCount {rate : ℝ} (hrate : 0 < rate)
    (S : Finset V) (hS : S.Nonempty) (h0 : V → ℕ) (f : ℕ → ℝ) :
    Integrable (fun ω : AuxEdge G → ℝ ↦ f (cutMinHopCount G S hS h0 ω))
      (auxWeightMeasure G rate) := by
  have := isProbabilityMeasure_auxWeightMeasure G hrate
  exact Integrable.of_bound (measurable_comp_cutMinHopCount G S hS h0 f).aestronglyMeasurable
    (∑ m ∈ Finset.range (S.sup' hS h0 + Fintype.card V + 1), ‖f m‖)
    (ae_of_all _ fun ω ↦ Finset.single_le_sum (fun m _ ↦ norm_nonneg (f m))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (cutMinHopCount_le G S hS h0 ω))))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma dart_snd_mem_support_tail' {u w : V} :
    ∀ (p : G.Walk u w) {d : G.Dart}, d ∈ p.darts → d.snd ∈ p.support.tail
  | .nil, _, hd => by simp at hd
  | .cons _ q, d, hd => by
      simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      exact hd.elim (fun h ↦ h ▸ q.start_mem_support)
        (fun h ↦ List.mem_of_mem_tail (dart_snd_mem_support_tail' q h))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cutPathTime_eq_of_eq_on_nonEntering {S : Finset V} {ω₁ ω₂ : AuxEdge G → ℝ}
    (heq : ∀ e : AuxEdge G, (∀ z ∈ S, e.val.2 ≠ some z) → ω₁ e = ω₂ e)
    (p : CutSourcePath G S) : cutPathTime ω₁ p = cutPathTime ω₂ p := by
  rw [cutPathTime_apply, auxSourcePathTime_eq_darts_sum, cutPathTime_apply,
    auxSourcePathTime_eq_darts_sum]
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun d hd ↦
    heq (AuxEdge.internal d.adj) fun z hz hval ↦ p.2.2 z
      ((Option.some.inj (by simpa [AuxEdge.internal_val] using hval)) ▸
        dart_snd_mem_support_tail' G p.2.1.2.1 hd) hz))
    (heq (AuxEdge.toSource G p.2.1.1) fun z _ hval ↦ by simp at hval)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma selectMinCutPathList_eq_of_eq_on_nonEntering {S : Finset V} (hS : S.Nonempty)
    {ω₁ ω₂ : AuxEdge G → ℝ}
    (heq : ∀ e : AuxEdge G, (∀ z ∈ S, e.val.2 ≠ some z) → ω₁ e = ω₂ e) :
    ∀ l : List (CutSourcePath G S),
      selectMinCutPathList G S hS ω₁ l = selectMinCutPathList G S hS ω₂ l
  | [] => rfl
  | p :: rest => by
      dsimp only [selectMinCutPathList]
      rw [selectMinCutPathList_eq_of_eq_on_nonEntering hS heq rest,
        cutPathTime_eq_of_eq_on_nonEntering G heq p, cutPathTime_eq_of_eq_on_nonEntering G heq]

theorem cutMinHopCount_eq_of_eq_on_nonEntering (S : Finset V) (hS : S.Nonempty) (h0 : V → ℕ)
    {ω₁ ω₂ : AuxEdge G → ℝ}
    (heq : ∀ e : AuxEdge G, (∀ z ∈ S, e.val.2 ≠ some z) → ω₁ e = ω₂ e) :
    cutMinHopCount G S hS h0 ω₁ = cutMinHopCount G S hS h0 ω₂ :=
  congrArg (cutPathHop h0) (selectMinCutPathList_eq_of_eq_on_nonEntering G hS heq _)

theorem cutMinPassageTime_eq_of_eq_on_nonEntering (S : Finset V) (hS : S.Nonempty)
    {ω₁ ω₂ : AuxEdge G → ℝ}
    (heq : ∀ e : AuxEdge G, (∀ z ∈ S, e.val.2 ≠ some z) → ω₁ e = ω₂ e) :
    cutMinPassageTime G S hS ω₁ = cutMinPassageTime G S hS ω₂ := by
  simp only [cutMinPassageTime_apply, selectMinCutPath]
  rw [selectMinCutPathList_eq_of_eq_on_nonEntering G hS heq,
    cutPathTime_eq_of_eq_on_nonEntering G heq]

end FiniteCutPaths

end CutSourcePaths

/-! ### 2. Almost-Sure Uniqueness under `auxWeightMeasure G rate` -/

section AlmostSureUniqueness

variable {V : Type*} (G : SimpleGraph V)

/-- Every singleton has zero exponential measure (`expMeasure_eq_withDensity`). -/
theorem measure_singleton_expMeasure (r x : ℝ) : expMeasure r {x} = 0 := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity]; exact measure_singleton x

private lemma walk_support_eq_cons {u w : V} (p : G.Walk u w) :
    p.support = u :: p.support.tail := by cases p <;> simp

private lemma dart_fst_mem_support' {u w : V} :
    ∀ (p : G.Walk u w) {d : G.Dart}, d ∈ p.darts → d.fst ∈ p.support
  | .nil, _, hd => by simp at hd
  | .cons _ q, d, hd => by
      simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
      exact hd.elim (fun h ↦ h ▸ SimpleGraph.Walk.start_mem_support _)
        (fun h ↦ List.mem_cons_of_mem _ (dart_fst_mem_support' q h))

private def walkInternalEdges [DecidableEq V] {u w : V} (p : G.Walk u w) : Finset (AuxEdge G) :=
  (p.darts.map fun d ↦ AuxEdge.internal d.adj).toFinset

private lemma internal_notMem_walkInternalEdges [DecidableEq V] {x y z w : V}
    (hxz : G.Adj x z) (p : G.Walk y w) (hx : x ∉ p.support) :
    AuxEdge.internal hxz ∉ walkInternalEdges G p := by
  simp only [walkInternalEdges, List.mem_toFinset, List.mem_map]
  rintro ⟨d, hd, heq⟩
  exact hx ((Option.some.inj (by simpa using congrArg (fun e : AuxEdge G ↦ e.val.1) heq)) ▸
    dart_fst_mem_support' G p hd)

private lemma nodup_darts_internal {u w : V} :
    ∀ (p : G.Walk u w), p.IsPath → (p.darts.map fun d ↦ AuxEdge.internal d.adj).Nodup
  | .nil, _ => List.nodup_nil
  | .cons _ q, hp => by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp
      rw [SimpleGraph.Walk.darts_cons, List.map_cons, List.nodup_cons]
      refine ⟨fun hm ↦ ?_, nodup_darts_internal q (by rw [SimpleGraph.Walk.isPath_def]; exact hp.2)⟩
      rcases List.mem_map.mp hm with ⟨d, hd, heq⟩
      exact hp.1 ((Option.some.inj (by simpa using congrArg (fun e : AuxEdge G ↦ e.val.1) heq)) ▸
        dart_fst_mem_support' G q hd)

private lemma walkInternalEdges_eq_of_isPath [DecidableEq V] {u : V} :
    ∀ {w : V} (p₁ p₂ : G.Walk u w), p₁.IsPath → p₂.IsPath →
      walkInternalEdges G p₁ = walkInternalEdges G p₂ → p₁ = p₂
  | _, .nil, .nil, _, _, _ => rfl
  | _, .nil, .cons h₂ q₂, _, _, heq => by
      have hm : AuxEdge.internal h₂ ∈ walkInternalEdges G (.cons h₂ q₂) := by
        simp [walkInternalEdges]
      rw [← heq] at hm; simp [walkInternalEdges] at hm
  | _, .cons h₁ q₁, .nil, _, _, heq => by
      have hm : AuxEdge.internal h₁ ∈ walkInternalEdges G (.cons h₁ q₁) := by
        simp [walkInternalEdges]
      rw [heq] at hm; simp [walkInternalEdges] at hm
  | _, .cons (v := v₁) h₁ q₁, .cons (v := v₂) h₂ q₂, hp₁, hp₂, heq => by
      have hnd₁ := (List.nodup_cons.mp (by simpa [SimpleGraph.Walk.isPath_def] using hp₁)).1
      have hnd₂ := (List.nodup_cons.mp (by simpa [SimpleGraph.Walk.isPath_def] using hp₂)).1
      have hm : AuxEdge.internal h₁ ∈ walkInternalEdges G (.cons h₂ q₂) := by
        rw [← heq]; simp [walkInternalEdges]
      simp only [walkInternalEdges, SimpleGraph.Walk.darts_cons, List.map_cons,
        List.toFinset_cons, Finset.mem_insert] at hm
      have hv12 : v₁ = v₂ := Option.some.inj (by
        simpa using congrArg (fun e ↦ e.val.2)
          (hm.resolve_right (internal_notMem_walkInternalEdges G h₁ q₂ hnd₂)))
      subst hv12
      have h' := congrArg (fun s : Finset (AuxEdge G) ↦ s.erase (AuxEdge.internal h₁)) heq
      simp only [walkInternalEdges, SimpleGraph.Walk.darts_cons, List.map_cons,
        List.toFinset_cons] at h'
      change (insert (AuxEdge.internal h₁) (walkInternalEdges G q₁)).erase _ =
        (insert (AuxEdge.internal h₁) (walkInternalEdges G q₂)).erase _ at h'
      rw [Finset.erase_insert (internal_notMem_walkInternalEdges G h₁ q₁ hnd₁),
        Finset.erase_insert (internal_notMem_walkInternalEdges G h₁ q₂ hnd₂)] at h'
      have hq := walkInternalEdges_eq_of_isPath q₁ q₂ hp₁.of_cons hp₂.of_cons h'; subst hq; rfl

private def cutPathEdges [DecidableEq V] {S : Finset V} (p : CutSourcePath G S) :
    Finset (AuxEdge G) :=
  insert (AuxEdge.toSource G p.2.1.1) (walkInternalEdges G p.2.1.2.1)

private lemma toSource_notMem_walkInternalEdges [DecidableEq V] {u w x : V} (p : G.Walk u w) :
    AuxEdge.toSource G x ∉ walkInternalEdges G p := by
  simp only [walkInternalEdges, List.mem_toFinset, List.mem_map]
  rintro ⟨d, _, hd⟩; exact AuxEdge.internal_ne_toSource d.adj hd

private lemma cutPathTime_eq_sum_cutPathEdges [DecidableEq V] {S : Finset V}
    (ω : AuxEdge G → ℝ) (p : CutSourcePath G S) :
    cutPathTime ω p = ∑ e ∈ cutPathEdges G p, ω e := by
  rw [cutPathTime_apply, auxSourcePathTime_eq_darts_sum, cutPathEdges,
    Finset.sum_insert (toSource_notMem_walkInternalEdges G p.2.1.2.1), walkInternalEdges,
    List.sum_toFinset ω (nodup_darts_internal G p.2.1.2.1 p.2.1.2.2), List.map_map]
  simp [Function.comp_def, add_comm]

private lemma cutPathEdges_injective [DecidableEq V] {S : Finset V} :
    Function.Injective (cutPathEdges G (S := S)) := by
  rintro ⟨⟨u₁, hu₁⟩, ⟨w₁, ⟨q₁, hq₁⟩⟩, ha₁⟩ ⟨⟨u₂, hu₂⟩, ⟨w₂, ⟨q₂, hq₂⟩⟩, ha₂⟩ heq
  have hu : u₁ = u₂ := by
    by_contra hne
    obtain ⟨e, he_mem, he_fst⟩ : ∃ e ∈ cutPathEdges G ⟨⟨u₁, hu₁⟩, ⟨w₁, ⟨q₁, hq₁⟩⟩, ha₁⟩,
        e.val.1 = some u₁ := by
      cases q₁ with
      | nil => exact ⟨AuxEdge.toSource G u₁, Finset.mem_insert_self _ _, rfl⟩
      | cons h _ => exact ⟨AuxEdge.internal h, Finset.mem_insert_of_mem
          (by simp [walkInternalEdges]), rfl⟩
    rw [heq] at he_mem
    obtain ⟨z, hz_sup, hze⟩ : ∃ z ∈ q₂.support, e.val.1 = some z := by
      rcases Finset.mem_insert.mp he_mem with rfl | hmem
      · exact ⟨w₂, q₂.end_mem_support, rfl⟩
      · simp only [walkInternalEdges, List.mem_toFinset, List.mem_map] at hmem
        rcases hmem with ⟨d, hd, rfl⟩; exact ⟨d.fst, dart_fst_mem_support' G q₂ hd, rfl⟩
    obtain rfl := Option.some.inj (he_fst.symm.trans hze)
    rw [walk_support_eq_cons G q₂, List.mem_cons] at hz_sup
    exact hz_sup.elim hne (fun hzt ↦ ha₂ u₁ hzt hu₁)
  subst hu
  have hw_mem : AuxEdge.toSource G w₁ ∈
      insert (AuxEdge.toSource G w₂) (walkInternalEdges G q₂) := by
    change AuxEdge.toSource G w₁ ∈ cutPathEdges G ⟨⟨u₁, hu₂⟩, ⟨w₂, ⟨q₂, hq₂⟩⟩, ha₂⟩
    rw [← heq]; exact Finset.mem_insert_self _ _
  have hw_eq := (Finset.mem_insert.mp hw_mem).resolve_right (toSource_notMem_walkInternalEdges G q₂)
  have hw : w₁ = w₂ := Option.some.inj (by simpa using congrArg (fun e : AuxEdge G ↦ e.val.1) hw_eq)
  subst hw
  have her : walkInternalEdges G q₁ = walkInternalEdges G q₂ := by
    simpa [cutPathEdges, Finset.erase_insert (toSource_notMem_walkInternalEdges G q₁),
      Finset.erase_insert (toSource_notMem_walkInternalEdges G q₂)] using
      congrArg (fun s : Finset (AuxEdge G) ↦ s.erase (AuxEdge.toSource G w₁)) heq
  have hq := walkInternalEdges_eq_of_isPath G q₁ q₂ hq₁ hq₂ her; subst hq; rfl

variable [Fintype V] [DecidableRel G.Adj]

private lemma measure_sum_eq_sum_zero {rate : ℝ} (hrate : 0 < rate)
    {E₁ E₂ : Finset (AuxEdge G)} (hne : E₁ ≠ E₂) :
    auxWeightMeasure G rate {ω : AuxEdge G → ℝ | ∑ e ∈ E₁, ω e = ∑ e ∈ E₂, ω e} = 0 := by
  classical
  have hmem_case : ∀ {A₁ A₂ : Finset (AuxEdge G)} {e₀ : AuxEdge G}, e₀ ∈ A₁ → e₀ ∉ A₂ →
      auxWeightMeasure G rate {ω : AuxEdge G → ℝ | ∑ e ∈ A₁, ω e = ∑ e ∈ A₂, ω e} = 0 := by
    intro A₁ A₂ e₀ he₁ he₂
    have : ∀ e : AuxEdge G, IsProbabilityMeasure (expMeasure (auxEdgeRate G rate e)) :=
      fun e ↦ isProbabilityMeasure_expMeasure (auxEdgeRate_pos G hrate e)
    let μ : AuxEdge G → Measure ℝ := fun e ↦ expMeasure (auxEdgeRate G rate e)
    let eSplit := Equiv.piSplitAt e₀ (fun _ : AuxEdge G ↦ ℝ)
    have hmp := TauCeti.measurePreserving_piSplitAt μ e₀
    let B : Set (AuxEdge G → ℝ) := {ω | ∑ e ∈ A₁, ω e = ∑ e ∈ A₂, ω e}
    have hB : MeasurableSet B := measurableSet_eq_fun
      (Finset.measurable_sum A₁ fun e _ ↦ measurable_pi_apply e)
      (Finset.measurable_sum A₂ fun e _ ↦ measurable_pi_apply e)
    have hm_symm : Measurable eSplit.symm := measurable_pi_iff.mpr fun e ↦ by
      by_cases he : e = e₀
      · subst he
        have h : (fun p : ℝ × ({j : AuxEdge G // j ≠ e} → ℝ) ↦ eSplit.symm p e) = Prod.fst :=
          funext fun _ ↦ by simp [eSplit, Equiv.piSplitAt_symm_apply]
        rw [h]; exact measurable_fst
      · have h : (fun p : ℝ × ({j : AuxEdge G // j ≠ e₀} → ℝ) ↦ eSplit.symm p e) =
            fun p ↦ p.2 ⟨e, he⟩ := funext fun _ ↦ by simp [eSplit, Equiv.piSplitAt_symm_apply, he]
        rw [h]; exact (measurable_pi_apply _).comp measurable_snd
    have hpreB : MeasurableSet (eSplit.symm ⁻¹' B) := hm_symm hB
    have hpre_eq : eSplit ⁻¹' (eSplit.symm ⁻¹' B) = B := by ext ω; simp
    rw [auxWeightMeasure_def]; change Measure.pi μ B = 0
    rw [← hpre_eq, hmp.measure_preimage hpreB.nullMeasurableSet, Measure.prod_apply_symm hpreB]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ω' ↦ ?_)
    have hslice : (fun x : ℝ ↦ (x, ω')) ⁻¹' (eSplit.symm ⁻¹' B) =
        {(∑ e ∈ A₂, eSplit.symm (0, ω') e) - (∑ e ∈ A₁.erase e₀, eSplit.symm (0, ω') e)} := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, Set.mem_singleton_iff]
      have h1 : ∑ e ∈ A₁, eSplit.symm (x, ω') e = x + ∑ e ∈ A₁.erase e₀, eSplit.symm (0, ω') e := by
        rw [← Finset.add_sum_erase A₁ _ he₁]
        refine congrArg₂ (· + ·) (by simp [eSplit, Equiv.piSplitAt_symm_apply])
          (Finset.sum_congr rfl fun e he ↦ by
            simp [eSplit, Equiv.piSplitAt_symm_apply, (Finset.mem_erase.mp he).1])
      have h2 : ∑ e ∈ A₂, eSplit.symm (x, ω') e = ∑ e ∈ A₂, eSplit.symm (0, ω') e :=
        Finset.sum_congr rfl fun e he ↦ by
          simp [eSplit, Equiv.piSplitAt_symm_apply, show e ≠ e₀ from fun h ↦ he₂ (h ▸ he)]
      rw [h1, h2]; exact ⟨fun h ↦ eq_sub_of_add_eq h, fun h ↦ by linarith⟩
    dsimp only; rw [hslice]; exact measure_singleton_expMeasure (auxEdgeRate G rate e₀) _
  by_cases hsub : E₁ ⊆ E₂
  · obtain ⟨e₀, he₂, he₁⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have : {ω : AuxEdge G → ℝ | ∑ e ∈ E₁, ω e = ∑ e ∈ E₂, ω e} =
        {ω : AuxEdge G → ℝ | ∑ e ∈ E₂, ω e = ∑ e ∈ E₁, ω e} := by ext ω; exact eq_comm
    rw [this]; exact hmem_case he₂ he₁
  · obtain ⟨e₀, he₁, he₂⟩ := Finset.not_subset.mp hsub; exact hmem_case he₁ he₂

/-- Under `auxWeightMeasure G rate` ($\lambda > 0$), all auxiliary edge weights are almost
surely pairwise distinct. -/
theorem ae_distinct_auxEdge_auxWeightMeasure {rate : ℝ} (hrate : 0 < rate) :
    ∀ᵐ ω ∂(auxWeightMeasure G rate), ∀ e₁ e₂ : AuxEdge G, e₁ ≠ e₂ → ω e₁ ≠ ω e₂ := by
  classical
  rw [ae_all_iff]; intro e₁; rw [ae_all_iff]; intro e₂
  by_cases h : e₁ = e₂
  · exact Filter.Eventually.of_forall fun _ hne ↦ absurd h hne
  · have hzero := measure_sum_eq_sum_zero G hrate (fun heq ↦ h (Finset.singleton_injective heq))
    simp only [Finset.sum_singleton] at hzero
    exact (ae_iff.mpr (by simpa using hzero)).mono fun ω hω _ ↦ hω

/-- Under `auxWeightMeasure G rate` ($\lambda > 0$), all paths in `CutSourcePath G S` have
almost surely pairwise distinct passage times. -/
theorem ae_pairwise_ne_cutPathTime {rate : ℝ} (hrate : 0 < rate) (S : Finset V) :
    ∀ᵐ ω ∂(auxWeightMeasure G rate),
      ∀ p₁ p₂ : CutSourcePath G S, p₁ ≠ p₂ → cutPathTime ω p₁ ≠ cutPathTime ω p₂ := by
  classical
  rw [ae_all_iff]; intro p₁; rw [ae_all_iff]; intro p₂
  by_cases h : p₁ = p₂
  · exact Filter.Eventually.of_forall fun _ hne ↦ absurd h hne
  · have hzero := measure_sum_eq_sum_zero G hrate (fun heq ↦ h (cutPathEdges_injective G heq))
    have hset : {ω : AuxEdge G → ℝ | cutPathTime ω p₁ = cutPathTime ω p₂} =
        {ω : AuxEdge G → ℝ | ∑ e ∈ cutPathEdges G p₁, ω e = ∑ e ∈ cutPathEdges G p₂, ω e} := by
      ext ω; simp only [Set.mem_ofPred_eq, cutPathTime_eq_sum_cutPathEdges]
    rw [← hset] at hzero; exact (ae_iff.mpr (by simpa using hzero)).mono fun ω hω _ ↦ hω

/-- Almost-sure singleton agreement `cutMinHopCount G {i} ... = auxHopCount G i`. -/
theorem ae_cutMinHopCount_singleton_eq_auxHopCount [DecidableEq V] {rate : ℝ} (hrate : 0 < rate)
    (i : V) :
    ∀ᵐ ω ∂(auxWeightMeasure G rate),
      cutMinHopCount G {i} (Finset.singleton_nonempty i) (fun _ ↦ 0) ω = auxHopCount G i ω := by
  filter_upwards [ae_pairwise_ne_cutPathTime G hrate {i}] with ω huniq
  exact cutMinHopCount_singleton_eq_auxHopCount G i ω fun _ _ hne ↦
    huniq _ _ (fun h ↦ hne (singletonLiftPath_injective G i h))

end AlmostSureUniqueness

/-! ### 3. Deterministic Dijkstra Step Equations -/

section DeterministicDijkstraStep

variable {V : Type*}

/-- The source vertex $u \in V$ of an auxiliary edge $e = (\mathrm{some}\, u, y) \in E'$. -/
@[expose] def auxEdgeSrcVertex {G : SimpleGraph V} (e : AuxEdge G) : V :=
  match e with
  | ⟨(some u, _), _⟩ => u
  | ⟨(none, _), h⟩ => False.elim h

@[simp, grind =] lemma auxEdgeSrcVertex_internal {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    auxEdgeSrcVertex (AuxEdge.internal h) = u := rfl

@[simp, grind =] lemma auxEdgeSrcVertex_toSource (G : SimpleGraph V) (u : V) :
    auxEdgeSrcVertex (AuxEdge.toSource G u) = u := rfl

@[simp, grind =] lemma auxEdge_val_fst_eq (G : SimpleGraph V) (e : AuxEdge G) :
    e.val.1 = some (auxEdgeSrcVertex e) := by
  rcases e with ⟨⟨a | u, b⟩, h⟩
  · exact False.elim h
  · rfl

variable [DecidableEq V] (G : SimpleGraph V)

private lemma walk_suffix_avoiding_insert {S : Finset V} {v : V} {ω : AuxEdge G → ℝ}
    (hω : ∀ e, 0 ≤ ω e) :
    ∀ {y w : V} (r : G.Walk y w), r.IsPath → v ∈ r.support → (∀ z ∈ r.support, z ∉ S) →
      ∃ (q : CutSourcePath G (insert v S)),
        q.1.1 = v ∧ cutPathTime ω q ≤ auxWalkTime ω (AuxWalk.ofSimpleGraphWalk r)
  | _, _, .nil, _, hv, _ => by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv; subst hv
      exact ⟨CutSourcePath.direct G (Finset.mem_insert_self _ S), rfl, by
        rw [cutPathTime_direct, auxWalkTime_ofSimpleGraphWalk_nil]⟩
  | y, w, .cons h_r r', hr_path, hv, hr_notS => by
      by_cases hyv : y = v
      · subst hyv
        refine ⟨⟨⟨y, Finset.mem_insert_self y S⟩, ⟨w, ⟨.cons h_r r', hr_path⟩⟩, fun a ha haS' ↦ by
          rcases Finset.mem_insert.mp haS' with rfl | haS
          · exact (List.nodup_cons.mp
              (by simpa [SimpleGraph.Walk.isPath_def] using hr_path)).1 ha
          · exact hr_notS a (List.mem_of_mem_tail ha) haS⟩, rfl, by
          rw [cutPathTime_apply, auxSourcePathTime_def, AuxSourcePath.toAuxWalk_def]⟩
      · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        obtain ⟨q, hq_fst, hq_le⟩ := walk_suffix_avoiding_insert hω r' hr_path.of_cons
          (hv.resolve_left (Ne.symm hyv)) (fun a ha ↦ hr_notS a (List.mem_cons_of_mem _ ha))
        refine ⟨q, hq_fst, hq_le.trans ?_⟩
        rw [AuxWalk.ofSimpleGraphWalk_cons, auxWalkTime_cons]; exact le_add_of_nonneg_left (hω _)

private def prependCutPath {S : Finset V} {u₀ v : V} (hu₀ : u₀ ∈ S) (hv : v ∉ S)
    (hadj : G.Adj u₀ v) {w : V} (p : G.Path v w)
    (hav : ∀ z ∈ p.1.support.tail, z ∉ insert v S) : CutSourcePath G S :=
  ⟨⟨u₀, hu₀⟩, ⟨w, ⟨SimpleGraph.Walk.cons hadj p.1, by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
    refine ⟨fun hu_mem ↦ ?_, p.2.support_nodup⟩
    rw [walk_support_eq_cons G p.1, List.mem_cons] at hu_mem
    exact hu_mem.elim (fun h ↦ hv (h ▸ hu₀))
      (fun ht ↦ hav u₀ ht (Finset.mem_insert_of_mem hu₀))⟩⟩,
    fun z hz hzS ↦ by
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hz
      rw [walk_support_eq_cons G p.1, List.mem_cons] at hz
      exact hz.elim (fun h ↦ hv (h ▸ hzS)) (fun ht ↦ hav z ht (Finset.mem_insert_of_mem hzS))⟩

private def stepLiftCutPath {S : Finset V} {u₀ v : V} (hu₀ : u₀ ∈ S) (hv : v ∉ S)
    (hadj : G.Adj u₀ v) : CutSourcePath G (insert v S) → CutSourcePath G S
  | ⟨⟨a, ha⟩, ⟨w, p⟩, hav⟩ =>
      if h : a = v then by subst h; exact prependCutPath G hu₀ hv hadj p hav
      else ⟨⟨a, (Finset.mem_insert.mp ha).resolve_left h⟩, ⟨w, p⟩,
        fun z hz hzS ↦ hav z hz (Finset.mem_insert_of_mem hzS)⟩

private lemma cutPathHop_stepLiftCutPath {S : Finset V} {u₀ v : V} (hu₀ : u₀ ∈ S) (hv : v ∉ S)
    (hadj : G.Adj u₀ v) (h0 : V → ℕ) :
    ∀ q : CutSourcePath G (insert v S),
      cutPathHop h0 (stepLiftCutPath G hu₀ hv hadj q) =
        cutPathHop (Function.update h0 v (h0 u₀ + 1)) q
  | ⟨⟨a, ha⟩, ⟨w, ⟨p, hp⟩⟩, hav⟩ => by
      by_cases hqv : a = v
      · subst hqv; simp [stepLiftCutPath, prependCutPath, AuxSourcePath.hopLength]; omega
      · simp [stepLiftCutPath, hqv]

omit [DecidableEq V] in
private lemma cutPathTime_cons' {S : Finset V} {u y w : V} (hu : u ∈ S) (hadj : G.Adj u y)
    (q : G.Walk y w) (hpath : (SimpleGraph.Walk.cons hadj q).IsPath)
    (hav : ∀ z ∈ (SimpleGraph.Walk.cons hadj q).support.tail, z ∉ S) (ω : AuxEdge G → ℝ) :
    cutPathTime ω ⟨⟨u, hu⟩, ⟨w, ⟨SimpleGraph.Walk.cons hadj q, hpath⟩⟩, hav⟩ =
      ω (AuxEdge.internal hadj) + auxWalkTime ω (AuxWalk.ofSimpleGraphWalk q) := by
  rw [cutPathTime_apply, auxSourcePathTime_def, AuxSourcePath.toAuxWalk_def,
    AuxWalk.ofSimpleGraphWalk_cons, auxWalkTime_cons]; rfl

variable [Fintype V] [DecidableRel G.Adj]

lemma auxEdgeSrcVertex_mem_of_mem_cutOutEdges {S : Finset V} {e : AuxEdge G}
    (he : e ∈ cutOutEdges G S) : auxEdgeSrcVertex e ∈ S := by
  rcases ((mem_cutOutEdges_iff G S e).mp he).1 with ⟨u, huS, hu_eq⟩
  exact Option.some.inj ((auxEdge_val_fst_eq G e).symm.trans hu_eq) ▸ huS

private lemma internal_mem_cutOutEdges {S : Finset V} {u y : V} (hu : u ∈ S) (hy : y ∉ S)
    (hadj : G.Adj u y) : AuxEdge.internal hadj ∈ cutOutEdges G S :=
  (mem_cutOutEdges_iff ..).mpr ⟨⟨u, hu, rfl⟩, fun z hz hval ↦
    hy ((Option.some.inj (by simpa [AuxEdge.internal_val] using hval)) ▸ hz)⟩

private lemma cutPathTime_stepLiftCutPath {S : Finset V} {u₀ v : V} (hu₀ : u₀ ∈ S) (hv : v ∉ S)
    {e₀ : AuxEdge G} (he₀_adj : G.Adj u₀ v) (he₀_eq : e₀ = AuxEdge.internal he₀_adj)
    (ω : AuxEdge G → ℝ) :
    ∀ q : CutSourcePath G (insert v S),
      cutPathTime ω (stepLiftCutPath G hu₀ hv he₀_adj q) =
        ω e₀ + cutPathTime (fun e ↦ if e ∈ cutOutEdges G S then ω e - ω e₀ else ω e) q
  | ⟨⟨a, ha⟩, ⟨w, ⟨p, hp⟩⟩, hav⟩ => by
      let ω' : AuxEdge G → ℝ := fun e ↦ if e ∈ cutOutEdges G S then ω e - ω e₀ else ω e
      have hwalk_eq : ∀ {x : V} (r : G.Walk x w), (∀ z ∈ r.support, z ∉ S) →
          auxWalkTime ω' (AuxWalk.ofSimpleGraphWalk r) =
            auxWalkTime ω (AuxWalk.ofSimpleGraphWalk r) := by
        intro x r hr; rw [auxWalkTime_ofSimpleGraphWalk_eq_darts_sum,
          auxWalkTime_ofSimpleGraphWalk_eq_darts_sum]
        refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun d hd ↦
          ite_eq_right fun hc ↦ ?_)) (ite_eq_right fun hc ↦ ?_)
        · rcases ((mem_cutOutEdges_iff G S _).mp hc).1 with ⟨z, hzS, hz⟩
          exact hr z ((Option.some.inj (by simpa using hz)) ▸ dart_fst_mem_support' G r hd) hzS
        · rcases ((mem_cutOutEdges_iff G S _).mp hc).1 with ⟨z, hzS, hz⟩
          exact hr z ((Option.some.inj (by simpa using hz)) ▸ r.end_mem_support) hzS
      by_cases hqv : a = v
      · subst hqv; simp only [stepLiftCutPath, ↓reduceDIte]
        have hp_notS : ∀ z ∈ p.support, z ∉ S := fun z hz hzS ↦ by
          rw [walk_support_eq_cons G p, List.mem_cons] at hz
          rcases hz with rfl | ht
          · exact hv hzS
          · exact hav z ht (Finset.mem_insert_of_mem hzS)
        rw [prependCutPath, cutPathTime_cons', cutPathTime_apply, auxSourcePathTime_def,
          AuxSourcePath.toAuxWalk_def, hwalk_eq p hp_notS, ← he₀_eq]
      · simp only [stepLiftCutPath, hqv, ↓reduceDIte]
        have haS : a ∈ S := (Finset.mem_insert.mp ha).resolve_left hqv
        have havS : ∀ z ∈ p.support.tail, z ∉ S :=
          fun z hz hzS ↦ hav z hz (Finset.mem_insert_of_mem hzS)
        cases p with
        | nil =>
            rw [cutPathTime_apply, cutPathTime_apply, auxSourcePathTime_def, auxSourcePathTime_def,
              AuxSourcePath.toAuxWalk_def]
            change auxWalkTime ω (AuxWalk.ofSimpleGraphWalk (.nil : G.Walk a a)) =
              ω e₀ + auxWalkTime ω' (AuxWalk.ofSimpleGraphWalk (.nil : G.Walk a a))
            rw [auxWalkTime_ofSimpleGraphWalk_nil, auxWalkTime_ofSimpleGraphWalk_nil]
            dsimp only [ω']; rw [ite_eq_left (toSource_mem_cutOutEdges G haS)]; ring
        | @cons _ y _ hadj_p q' =>
            have hnotS' : ∀ z ∈ q'.support, z ∉ S := by
              simpa [SimpleGraph.Walk.support_cons, List.tail_cons] using havS
            have hfirst := internal_mem_cutOutEdges G haS (hnotS' y q'.start_mem_support) hadj_p
            rw [cutPathTime_cons', cutPathTime_cons', hwalk_eq q' hnotS']
            simp only [ite_eq_left hfirst]; ring

private lemma selectMinCutPath_step_none {S : Finset V} (hS : S.Nonempty)
    {ω : AuxEdge G → ℝ} (hω : ∀ e, 0 ≤ ω e) {e₀ : AuxEdge G} (he₀ : e₀ ∈ cutOutEdges G S)
    (hlt : ∀ e ∈ cutOutEdges G S, e ≠ e₀ → ω e₀ < ω e) (hval2 : e₀.val.2 = none) :
    selectMinCutPath G S hS ω =
      CutSourcePath.direct G (auxEdgeSrcVertex_mem_of_mem_cutOutEdges G he₀) := by
  have he₀_eq : e₀ = AuxEdge.toSource G (auxEdgeSrcVertex e₀) :=
    Subtype.ext (Prod.ext (auxEdge_val_fst_eq G e₀) hval2)
  refine selectMinCutPath_eq_of_lt G S hS ω _ fun p hp ↦ ?_
  rw [cutPathTime_direct, ← he₀_eq]; rcases p with ⟨⟨u, hu⟩, ⟨w, ⟨walk, hpath⟩⟩, hav⟩
  cases walk with
  | nil =>
      have hsrc_ne : AuxEdge.toSource G u ≠ e₀ := fun h ↦ by
        have hui : u = auxEdgeSrcVertex e₀ := Option.some.inj
          (by simpa using congrArg (fun e : AuxEdge G ↦ e.val.1) (h.trans he₀_eq))
        subst hui; exact hp rfl
      rw [cutPathTime_apply, auxSourcePathTime_def, AuxSourcePath.toAuxWalk_def,
        auxWalkTime_ofSimpleGraphWalk_nil]
      exact hlt _ (toSource_mem_cutOutEdges G hu) hsrc_ne
  | @cons _ y _ hadj q =>
      have hfirst_mem := internal_mem_cutOutEdges G hu
        (by simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hav
            exact hav y q.start_mem_support) hadj
      have hfirst_ne : AuxEdge.internal hadj ≠ e₀ := fun h ↦ by
        have := congrArg (fun e : AuxEdge G ↦ e.val.2) h; rw [AuxEdge.internal_val, hval2] at this
        simp at this
      rw [cutPathTime_cons']
      linarith [hlt _ hfirst_mem hfirst_ne, auxWalkTime_nonneg hω (AuxWalk.ofSimpleGraphWalk q)]

private lemma selectMinCutPath_step_some {S : Finset V} (hS : S.Nonempty)
    {ω : AuxEdge G → ℝ} (hω : ∀ e, 0 ≤ ω e)
    (huniq : ∀ p₁ p₂ : CutSourcePath G S, p₁ ≠ p₂ → cutPathTime ω p₁ ≠ cutPathTime ω p₂)
    {e₀ : AuxEdge G} (he₀ : e₀ ∈ cutOutEdges G S)
    (hlt : ∀ e ∈ cutOutEdges G S, e ≠ e₀ → ω e₀ < ω e) {v : V} (hval2 : e₀.val.2 = some v) :
    ∃ (hv : v ∉ S) (he₀_adj : G.Adj (auxEdgeSrcVertex e₀) v), e₀ = AuxEdge.internal he₀_adj ∧
      selectMinCutPath G S hS ω =
        stepLiftCutPath G (auxEdgeSrcVertex_mem_of_mem_cutOutEdges G he₀) hv he₀_adj
          (selectMinCutPath G (insert v S) (Finset.insert_nonempty v S)
            (fun e ↦ if e ∈ cutOutEdges G S then ω e - ω e₀ else ω e)) := by
  have hu₀ := auxEdgeSrcVertex_mem_of_mem_cutOutEdges G he₀
  have hv : v ∉ S := fun hvS ↦ ((mem_cutOutEdges_iff G S e₀).mp he₀).2 v hvS hval2
  have he₀_adj : G.Adj (auxEdgeSrcVertex e₀) v := by
    rcases e₀ with ⟨⟨a | u₀, b | v'⟩, hab⟩
    · exact False.elim hab
    · exact False.elim hab
    · simp at hval2
    · obtain rfl := Option.some.inj hval2; exact hab.symm
  have he₀_eq : e₀ = AuxEdge.internal he₀_adj :=
    Subtype.ext (Prod.ext (auxEdge_val_fst_eq G e₀) hval2)
  refine ⟨hv, he₀_adj, he₀_eq, ?_⟩
  let ω' : AuxEdge G → ℝ := fun e ↦ if e ∈ cutOutEdges G S then ω e - ω e₀ else ω e
  let q_min := selectMinCutPath G (insert v S) (Finset.insert_nonempty v S) ω'
  let p_min := stepLiftCutPath G hu₀ hv he₀_adj q_min
  refine selectMinCutPath_eq_of_lt G S hS ω p_min fun p hp ↦ ?_
  have hle_of : ∀ q : CutSourcePath G (insert v S),
      cutPathTime ω p_min ≤ cutPathTime ω (stepLiftCutPath G hu₀ hv he₀_adj q) := fun q ↦ by
    rw [cutPathTime_stepLiftCutPath G hu₀ hv he₀_adj he₀_eq ω q_min,
      cutPathTime_stepLiftCutPath G hu₀ hv he₀_adj he₀_eq ω q]
    exact add_le_add le_rfl (cutPathTime_selectMinCutPath_le G _ _ ω' q)
  have hle : cutPathTime ω p_min ≤ cutPathTime ω p := by
    by_cases havoid : ∀ z ∈ p.2.1.2.1.support.tail, z ∉ insert v S
    · rcases p with ⟨⟨a, ha⟩, ⟨w, path⟩, _⟩
      have hne : a ≠ v := fun h ↦ hv (h ▸ ha)
      simpa [stepLiftCutPath, hne] using
        hle_of ⟨⟨a, Finset.mem_insert_of_mem ha⟩, ⟨w, path⟩, havoid⟩
    · push Not at havoid; rcases havoid with ⟨z, hz_tail, hzS'⟩
      obtain rfl := (Finset.mem_insert.mp hzS').resolve_right (fun hzS ↦ p.2.2 z hz_tail hzS)
      rcases p with ⟨⟨u, huS⟩, ⟨w, ⟨walk, hpath⟩⟩, hav_S⟩
      cases walk with
      | nil => simp at hz_tail
      | @cons _ y _ hadj_w q' =>
          have hav_q' : ∀ z ∈ q'.support, z ∉ S := by
            simpa [SimpleGraph.Walk.support_cons, List.tail_cons] using hav_S
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hz_tail
          by_cases hcond : y = z ∧ u = auxEdgeSrcVertex e₀
          · rcases hcond with ⟨rfl, rfl⟩
            have hq'_av : ∀ a ∈ q'.support.tail, a ∉ insert y S := fun a ha haS' ↦ by
              rcases Finset.mem_insert.mp haS' with rfl | haS
              · exact (List.nodup_cons.mp
                  (walk_support_eq_cons G q' ▸ hpath.of_cons.support_nodup)).1 ha
              · exact hav_q' a (List.mem_of_mem_tail ha) haS
            simpa [stepLiftCutPath, prependCutPath] using
              hle_of ⟨⟨y, Finset.mem_insert_self y S⟩, ⟨w, ⟨q', hpath.of_cons⟩⟩, hq'_av⟩
          · have hfirst_mem := internal_mem_cutOutEdges G huS (hav_q' y q'.start_mem_support) hadj_w
            have hfirst_ne : AuxEdge.internal hadj_w ≠ e₀ := fun heq ↦ by
              rw [he₀_eq] at heq
              exact hcond ⟨Option.some.inj (by simpa using congrArg (fun e ↦ e.val.2) heq),
                Option.some.inj (by simpa using congrArg (fun e ↦ e.val.1) heq)⟩
            obtain ⟨q_suf, hq_fst, hq_le⟩ :=
              walk_suffix_avoiding_insert G hω q' hpath.of_cons hz_tail hav_q'
            have hstep_time : cutPathTime ω (stepLiftCutPath G hu₀ hv he₀_adj q_suf) =
                ω e₀ + cutPathTime ω q_suf := by
              rcases q_suf with ⟨⟨a, ha⟩, ⟨w', p'⟩, hav'⟩; dsimp only at hq_fst; subst hq_fst
              simp only [stepLiftCutPath, ↓reduceDIte]
              rw [prependCutPath, cutPathTime_cons', cutPathTime_apply, auxSourcePathTime_def,
                AuxSourcePath.toAuxWalk_def, ← he₀_eq]
            rw [cutPathTime_cons']; linarith [hle_of q_suf, hlt _ hfirst_mem hfirst_ne]
  exact lt_of_le_of_ne hle (huniq p_min p hp.symm)

/-- **Deterministic Dijkstra Step Equation for `cutMinHopCount`**. -/
theorem cutMinHopCount_eq_of_lt_cutOutEdges {S : Finset V} (hS : S.Nonempty) (h0 : V → ℕ)
    {ω : AuxEdge G → ℝ} (hω : ∀ e, 0 ≤ ω e)
    (huniq : ∀ p₁ p₂ : CutSourcePath G S, p₁ ≠ p₂ → cutPathTime ω p₁ ≠ cutPathTime ω p₂)
    {e₀ : AuxEdge G} (he₀ : e₀ ∈ cutOutEdges G S)
    (hlt : ∀ e ∈ cutOutEdges G S, e ≠ e₀ → ω e₀ < ω e) :
    match e₀.val.2 with
    | none => cutMinHopCount G S hS h0 ω = h0 (auxEdgeSrcVertex e₀) + 1
    | some v =>
        cutMinHopCount G S hS h0 ω =
          cutMinHopCount G (insert v S) (Finset.insert_nonempty v S)
            (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1))
            (fun e ↦ if e ∈ cutOutEdges G S then ω e - ω e₀ else ω e) := by
  rcases hval2 : e₀.val.2 with _ | v
  · rw [cutMinHopCount_apply, selectMinCutPath_step_none G hS hω he₀ hlt hval2, cutPathHop_direct]
  · obtain ⟨_, _, _, hsel⟩ := selectMinCutPath_step_some G hS hω huniq he₀ hlt hval2
    dsimp only; rw [cutMinHopCount_apply, hsel, cutPathHop_stepLiftCutPath, cutMinHopCount_apply]

/-- **Deterministic Dijkstra Step Equation for `cutMinPassageTime`**. -/
theorem cutMinPassageTime_eq_add_insert {S : Finset V} (hS : S.Nonempty)
    {ω : AuxEdge G → ℝ} (hω : ∀ e, 0 ≤ ω e)
    (huniq : ∀ p₁ p₂ : CutSourcePath G S, p₁ ≠ p₂ → cutPathTime ω p₁ ≠ cutPathTime ω p₂)
    {e₀ : AuxEdge G} (he₀ : e₀ ∈ cutOutEdges G S)
    (hlt : ∀ e ∈ cutOutEdges G S, e ≠ e₀ → ω e₀ < ω e) :
    match e₀.val.2 with
    | none => cutMinPassageTime G S hS ω = ω e₀
    | some v =>
        cutMinPassageTime G S hS ω = ω e₀ +
          cutMinPassageTime G (insert v S) (Finset.insert_nonempty v S)
            (fun e ↦ if e ∈ cutOutEdges G S then ω e - ω e₀ else ω e) := by
  rcases hval2 : e₀.val.2 with _ | v
  · have he₀_eq : e₀ = AuxEdge.toSource G (auxEdgeSrcVertex e₀) :=
      Subtype.ext (Prod.ext (auxEdge_val_fst_eq G e₀) hval2)
    rw [cutMinPassageTime_apply, selectMinCutPath_step_none G hS hω he₀ hlt hval2,
      cutPathTime_direct, ← he₀_eq]
  · obtain ⟨hv, hadj, heq, hsel⟩ := selectMinCutPath_step_some G hS hω huniq he₀ hlt hval2
    dsimp only
    rw [cutMinPassageTime_apply, hsel, cutPathTime_stepLiftCutPath G _ hv hadj heq,
      cutMinPassageTime_apply]

end DeterministicDijkstraStep

/-! ### 4. Stationary Dijkstra Peeling Theorem -/

section StationaryDijkstraPeeling

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma integral_comp_cutMinHopCount_peeling_nonneg {rate : ℝ} (hrate : 0 < rate)
    (S : Finset V) (hS : S.Nonempty) (h0 : V → ℕ) {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) :
    ∫ ω, f (cutMinHopCount G S hS h0 ω) ∂(auxWeightMeasure G rate) =
      ∑ e₀ ∈ cutOutEdges G S, (auxEdgeRate G rate e₀ / cutTotalRate G rate S) *
        (match e₀.val.2 with
         | none => f (h0 (auxEdgeSrcVertex e₀) + 1)
         | some v =>
             ∫ ω, f (cutMinHopCount G (insert v S) (Finset.insert_nonempty v S)
               (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) ω)
               ∂(auxWeightMeasure G rate)) := by
  classical
  let pCut : AuxEdge G → Prop := fun e ↦ e ∈ cutOutEdges G S
  let ι₁ := {e : AuxEdge G // pCut e}; let ι₂ := {e : AuxEdge G // ¬ pCut e}
  have : Nonempty ι₁ := (cutOutEdges_nonempty G hS).to_subtype
  let r : ι₁ → ℝ := fun e ↦ auxEdgeRate G rate e.1
  have hr : ∀ e : ι₁, 0 < r e := fun e ↦ auxEdgeRate_pos G hrate e.1
  let μ : AuxEdge G → Measure ℝ := fun e ↦ expMeasure (auxEdgeRate G rate e)
  have hpe : ∀ e : AuxEdge G, IsProbabilityMeasure (μ e) :=
    fun e ↦ isProbabilityMeasure_expMeasure (auxEdgeRate_pos G hrate e)
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : AuxEdge G ↦ ℝ) pCut
  let P₁ : Measure (ι₁ → ℝ) := Measure.pi fun e : ι₁ ↦ μ e.1
  let P₂ : Measure (ι₂ → ℝ) := Measure.pi fun e : ι₂ ↦ μ e.1
  let P : Measure ((ι₁ → ℝ) × (ι₂ → ℝ)) := P₁.prod P₂
  have hmp : MeasurePreserving eqv.symm P (Measure.pi μ) := by
    have h0' := (measurePreserving_piEquivPiSubtypeProd μ pCut).symm
    convert h0' using 1
    dsimp only [P, P₁, P₂]
    congr 1; congr 1; exact Subsingleton.elim _ _
  have hP_aux := isProbabilityMeasure_auxWeightMeasure G hrate
  have hRS_eq : ∑ e : ι₁, r e = cutTotalRate G rate S := by
    rw [cutTotalRate_def]; exact Finset.sum_coe_sort _ _
  have hRS_pos : 0 < cutTotalRate G rate S := cutTotalRate_pos G hrate hS
  let W : ι₁ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun e p ↦ p.1 e
  let Z : (ι₁ → ℝ) × (ι₂ → ℝ) → (ι₂ → ℝ) := fun p ↦ p.2
  have hZ : Measurable Z := measurable_snd
  have hW_meas : ∀ e : ι₁, Measurable (W e) := fun e ↦ (measurable_pi_apply e).comp measurable_fst
  have hmeas_argmin : ∀ e₀ : ι₁, MeasurableSet {p | expArgmin W p = e₀} := fun e₀ ↦
    @measurable_expArgmin _ ι₁ _ ⊤ _ _ W hW_meas {e₀} trivial
  have hW_law : ∀ e : ι₁, HasLaw (W e) (expMeasure (r e)) P := fun e ↦
    ⟨(hW_meas e).aemeasurable, by
      change Measure.map ((fun ω₁ : ι₁ → ℝ ↦ ω₁ e) ∘ Prod.fst) P = μ e.1
      rw [← Measure.map_map (measurable_pi_apply e) measurable_fst, measurePreserving_fst.map_eq]
      exact (measurePreserving_eval (fun e' : ι₁ ↦ μ e'.1) e).map_eq⟩
  have hW_indep : iIndepFun W P := (iIndepFun_iff_map_fun_eq_pi_map
    (fun e ↦ (hW_meas e).aemeasurable)).mpr (by
      simp_rw [(hW_law _).map_eq]; exact measurePreserving_fst.map_eq)
  have hindZ : IndepFun (fun p e ↦ W e p) Z P :=
    (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr hW_meas).aemeasurable hZ.aemeasurable).mpr
      (by change Measure.map id P = (Measure.map Prod.fst P).prod (Measure.map Prod.snd P)
          rw [Measure.map_id, measurePreserving_fst.map_eq, measurePreserving_snd.map_eq])
  have hP_pos_ae : ∀ᵐ p ∂P, (∀ e : AuxEdge G, 0 ≤ eqv.symm p e) ∧
      (∀ p₁ p₂ : CutSourcePath G S, p₁ ≠ p₂ →
        cutPathTime (eqv.symm p) p₁ ≠ cutPathTime (eqv.symm p) p₂) := by
    have hjoint := ((ae_forall_pos_auxWeightMeasure G hrate).mono fun ω h e ↦ (h e).le).and
      (ae_pairwise_ne_cutPathTime G hrate S)
    rw [auxWeightMeasure_def, ← hmp.map_eq] at hjoint
    exact ae_of_ae_map eqv.symm.measurable.aemeasurable hjoint
  have h_int_eq :
      ENNReal.ofReal (∫ ω, f (cutMinHopCount G S hS h0 ω) ∂(auxWeightMeasure G rate)) =
        ∑ e₀ : ι₁, ∫⁻ p in {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₀},
          ENNReal.ofReal (f (cutMinHopCount G S hS h0 (eqv.symm p))) ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_comp_cutMinHopCount G hrate S hS h0 f)
        (ae_of_all _ fun ω ↦ hf_nn _), auxWeightMeasure_def, ← hmp.map_eq,
      lintegral_map (measurable_comp_cutMinHopCount G S hS h0
        (fun n ↦ ENNReal.ofReal (f n))) eqv.symm.measurable]
    have hpart : (Set.univ : Set ((ι₁ → ℝ) × (ι₂ → ℝ))) =
        ⋃ e₀ : ι₁, {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₀} := by ext p; simp
    have hdisj : Pairwise fun e₁ e₂ : ι₁ ↦
        Disjoint {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₁}
          {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₂} := fun _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [← setLIntegral_univ, hpart, lintegral_iUnion hmeas_argmin hdisj, tsum_fintype]
  have hterm : ∀ e₀ : ι₁,
      (∫⁻ p in {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₀},
          ENNReal.ofReal (f (cutMinHopCount G S hS h0 (eqv.symm p))) ∂P) =
        ENNReal.ofReal ((r e₀ / cutTotalRate G rate S) *
          (match e₀.1.val.2 with
           | none => f (h0 (auxEdgeSrcVertex e₀.1) + 1)
           | some v =>
               ∫ ω, f (cutMinHopCount G (insert v S) (Finset.insert_nonempty v S)
                 (Function.update h0 v (h0 (auxEdgeSrcVertex e₀.1) + 1)) ω)
                 ∂(auxWeightMeasure G rate))) := by
    intro e₀
    have hae_arg : ∀ᵐ p ∂(P.restrict {p | expArgmin W p = e₀}), ∀ j ≠ e₀, W e₀ p < W j p := by
      filter_upwards [ae_restrict_mem (hmeas_argmin e₀),
        ae_restrict_of_ae ((ae_expArgmin_eq_iff hr hW_indep hW_law e₀).mono fun p hp ↦ by
          simpa only [Set.mem_ofPred_eq] using hp)] with p hp hiff
      exact hiff.mp hp
    have hae_min := hae_arg.and (ae_restrict_of_ae hP_pos_ae)
    have hprob_sum : IsProbabilityMeasure (expMeasure (∑ i : ι₁, r i)) :=
      isProbabilityMeasure_expMeasure (hRS_eq ▸ hRS_pos)
    have hprob_res := isProbabilityMeasure_competingExpResidualLaw hr e₀
    have hprob_Z : IsProbabilityMeasure (P.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
    have hlt_cut : ∀ (p : (ι₁ → ℝ) × (ι₂ → ℝ)), (∀ j ≠ e₀, W e₀ p < W j p) →
        ∀ e ∈ cutOutEdges G S, e ≠ e₀.1 → eqv.symm p e₀.1 < eqv.symm p e :=
      fun p hlt_w e he hne ↦ by
        simpa [eqv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, pCut, e₀.2, he, W] using
          hlt_w ⟨e, he⟩ (fun h ↦ hne (congrArg Subtype.val h))
    cases hval2 : e₀.1.val.2 with
    | none =>
        have hae : (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
            ENNReal.ofReal (f (cutMinHopCount G S hS h0 (eqv.symm p))))
            =ᵐ[P.restrict {p | expArgmin W p = e₀}]
            fun _ ↦ ENNReal.ofReal (f (h0 (auxEdgeSrcVertex e₀.1) + 1)) := by
          filter_upwards [hae_min] with p ⟨hlt_w, hnn, huniq⟩
          have hstep := cutMinHopCount_eq_of_lt_cutOutEdges G hS h0 hnn huniq e₀.2 (hlt_cut p hlt_w)
          rw [hval2] at hstep; rw [hstep]
        have hdis := lintegral_competingExp_prod hr hW_indep hW_law e₀ hZ hindZ
          (f := fun _ _ _ ↦ ENNReal.ofReal (f (h0 (auxEdgeSrcVertex e₀.1) + 1))) measurable_const
        simp only [lintegral_const, measure_univ, mul_one] at hdis
        rw [lintegral_congr_ae hae, lintegral_const, hdis, hRS_eq,
          ENNReal.ofReal_mul (div_nonneg (hr e₀).le hRS_pos.le), ENNReal.ofReal_div_of_pos hRS_pos]
    | some v =>
        let S' := insert v S; let hS' := Finset.insert_nonempty v S
        let h0' := Function.update h0 v (h0 (auxEdgeSrcVertex e₀.1) + 1)
        have hae : (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
            ENNReal.ofReal (f (cutMinHopCount G S hS h0 (eqv.symm p))))
            =ᵐ[P.restrict {p | expArgmin W p = e₀}]
            fun p ↦ ENNReal.ofReal (f (cutMinHopCount G S' hS' h0'
              (eqv.symm (fun j ↦ W j p - expMin W p, Z p)))) := by
          filter_upwards [hae_min] with p ⟨hlt_w, hnn, huniq⟩
          have hstep := cutMinHopCount_eq_of_lt_cutOutEdges G hS h0 hnn huniq e₀.2 (hlt_cut p hlt_w)
          rw [hval2] at hstep
          have hmin_eq : eqv.symm p e₀.1 = expMin W p := by
            rw [expMin_eq_apply_expArgmin, expArgmin_eq_of_lt (fun j hj ↦ hlt_w j hj)]
            simp [eqv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, pCut, e₀.2, W]
          have hcongr_cut := cutMinHopCount_eq_of_eq_on_nonEntering G S' hS' h0'
            (ω₁ := fun e ↦ if e ∈ cutOutEdges G S then eqv.symm p e - eqv.symm p e₀.1
              else eqv.symm p e)
            (ω₂ := eqv.symm (fun j ↦ W j p - expMin W p, Z p)) fun e _ ↦ by
              by_cases he : e ∈ cutOutEdges G S
              · rw [ite_eq_left he, hmin_eq]
                simp [eqv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, pCut, he, W]
              · rw [ite_eq_right he]
                simp [eqv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, pCut, he, Z]
          rw [hstep, hcongr_cut]
        rw [lintegral_congr_ae hae]
        have hf_some : Measurable (fun p : (ℝ × (ι₁ → ℝ)) × (ι₂ → ℝ) ↦
            ENNReal.ofReal (f (cutMinHopCount G S' hS' h0' (eqv.symm (p.1.2, p.2))))) :=
          (measurable_comp_cutMinHopCount G S' hS' h0' (fun n ↦ ENNReal.ofReal (f n))).comp
            (eqv.symm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        have hdis := lintegral_competingExp_prod hr hW_indep hW_law e₀ hZ hindZ
          (f := fun _ z ω₂ ↦ ENNReal.ofReal (f (cutMinHopCount G S' hS' h0' (eqv.symm (z, ω₂)))))
          hf_some
        rw [measurePreserving_snd.map_eq] at hdis
        have hinner : (∫⁻ z : ι₁ → ℝ, ∫⁻ ω₂ : ι₂ → ℝ,
            ENNReal.ofReal (f (cutMinHopCount G S' hS' h0' (eqv.symm (z, ω₂))))
            ∂P₂ ∂(competingExpResidualLaw r e₀)) =
              ENNReal.ofReal (∫ ω, f (cutMinHopCount G S' hS' h0' ω)
                ∂(auxWeightMeasure G rate)) := by
          let upd : (ι₁ → ℝ) → (ι₁ → ℝ) := fun ω₁ j ↦ if j = e₀ then 0 else ω₁ j
          have hmap_upd : P₁.map upd = competingExpResidualLaw r e₀ := by
            have hsf : ∀ j : ι₁, SigmaFinite ((μ j.1).map
                (if j = e₀ then fun _ : ℝ ↦ (0 : ℝ) else id)) := fun j ↦ by
              by_cases hj : j = e₀
              · rw [ite_eq_left hj, Measure.map_const, measure_univ, one_smul]; infer_instance
              · rw [ite_eq_right hj, Measure.map_id]; infer_instance
            have hpi := Measure.pi_map_pi (μ := fun j : ι₁ ↦ μ j.1)
              (f := fun j : ι₁ ↦ if j = e₀ then fun _ : ℝ ↦ (0 : ℝ) else id) fun j ↦ by
                split_ifs
                · exact measurable_const.aemeasurable
                · exact measurable_id.aemeasurable
            have hupd_eq : upd = fun ω₁ j ↦
                (if j = e₀ then fun _ : ℝ ↦ (0 : ℝ) else id) (ω₁ j) := by
              funext ω₁ j; dsimp only [upd]; split_ifs <;> rfl
            rw [hupd_eq, hpi, competingExpResidualLaw_def]; congr 1; funext j
            by_cases hj : j = e₀
            · rw [ite_eq_left hj, ite_eq_left hj, Measure.map_const, measure_univ, one_smul]
            · rw [ite_eq_right hj, ite_eq_right hj, Measure.map_id]
          have hm_upd : Measurable upd := measurable_pi_iff.mpr fun j ↦ by
            by_cases hj : j = e₀
            · simp [upd, hj]
            · simpa [upd, hj] using measurable_pi_apply j
          have hm_joint : Measurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
              ENNReal.ofReal (f (cutMinHopCount G S' hS' h0' (eqv.symm p)))) :=
            (measurable_comp_cutMinHopCount G S' hS' h0' (fun n ↦ ENNReal.ofReal (f n))).comp
              eqv.symm.measurable
          rw [← hmap_upd, lintegral_map hm_joint.lintegral_prod_right' hm_upd]
          have hcongr_out : ∀ ω₁ : ι₁ → ℝ,
              (∫⁻ ω₂ : ι₂ → ℝ, ENNReal.ofReal (f (cutMinHopCount G S' hS' h0'
                  (eqv.symm (upd ω₁, ω₂)))) ∂P₂) =
                ∫⁻ ω₂ : ι₂ → ℝ, ENNReal.ofReal (f (cutMinHopCount G S' hS' h0'
                  (eqv.symm (ω₁, ω₂)))) ∂P₂ := fun ω₁ ↦
            lintegral_congr_ae (ae_of_all P₂ fun ω₂ ↦ congrArg (fun m ↦ ENNReal.ofReal (f m))
              (cutMinHopCount_eq_of_eq_on_nonEntering G S' hS' h0' fun e he ↦ by
                simp only [eqv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, pCut]
                split_ifs with he'
                · exact ite_eq_right fun heq ↦ he v (Finset.mem_insert_self v S)
                    ((congrArg (fun x : ι₁ ↦ x.1.val.2) heq).trans hval2)
                · rfl))
          simp_rw [hcongr_out]; rw [← lintegral_prod _ hm_joint.aemeasurable,
            ← lintegral_map (measurable_comp_cutMinHopCount G S' hS' h0'
              (fun n ↦ ENNReal.ofReal (f n))) eqv.symm.measurable,
            hmp.map_eq, ← auxWeightMeasure_def, ← ofReal_integral_eq_lintegral_ofReal
              (integrable_comp_cutMinHopCount G hrate S' hS' h0' f) (ae_of_all _ fun ω ↦ hf_nn _)]
        simp_rw [hinner] at hdis; simp only [lintegral_const, measure_univ, mul_one] at hdis
        rw [hdis, hRS_eq, ENNReal.ofReal_mul (div_nonneg (hr e₀).le hRS_pos.le),
          ENNReal.ofReal_div_of_pos hRS_pos]
  have hrhs_nn : ∀ e₀ ∈ cutOutEdges G S, 0 ≤ (auxEdgeRate G rate e₀ / cutTotalRate G rate S) *
      (match e₀.val.2 with
       | none => f (h0 (auxEdgeSrcVertex e₀) + 1)
       | some v => ∫ ω, f (cutMinHopCount G (insert v S) (Finset.insert_nonempty v S)
           (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) ω) ∂(auxWeightMeasure G rate)) :=
    fun e₀ _ ↦ mul_nonneg (div_nonneg (auxEdgeRate_pos G hrate e₀).le hRS_pos.le) (by
      cases e₀.val.2 with
      | none => exact hf_nn _
      | some v => exact integral_nonneg fun ω ↦ hf_nn _)
  refine (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ hf_nn _)
    (Finset.sum_nonneg hrhs_nn)).mp ?_
  rw [h_int_eq, ENNReal.ofReal_sum_of_nonneg hrhs_nn]
  simp_rw [hterm]
  exact Finset.sum_coe_sort (cutOutEdges G S) (fun e₀ ↦ ENNReal.ofReal
    ((auxEdgeRate G rate e₀ / cutTotalRate G rate S) * match e₀.val.2 with
      | none => f (h0 (auxEdgeSrcVertex e₀) + 1)
      | some v => ∫ ω, f (cutMinHopCount G (insert v S) (Finset.insert_nonempty v S)
          (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) ω) ∂(auxWeightMeasure G rate)))

/-- **Stationary Dijkstra Peeling Theorem**:
for any nonempty `S : Finset V`, base hop counts `h0 : V → ℕ`, rate `rate > 0`, and function
`f : ℕ → ℝ`, conditioning on the first winning edge `e₀ ∈ cutOutEdges G S` decomposes
`∫ f(cutMinHopCount G S hS h0 ω) ∂(auxWeightMeasure G rate)`. -/
theorem integral_comp_cutMinHopCount_peeling {rate : ℝ} (hrate : 0 < rate)
    (S : Finset V) (hS : S.Nonempty) (h0 : V → ℕ) (f : ℕ → ℝ) :
    ∫ ω, f (cutMinHopCount G S hS h0 ω) ∂(auxWeightMeasure G rate) =
      ∑ e₀ ∈ cutOutEdges G S, (auxEdgeRate G rate e₀ / cutTotalRate G rate S) *
        (match e₀.val.2 with
         | none => f (h0 (auxEdgeSrcVertex e₀) + 1)
         | some v =>
             ∫ ω, f (cutMinHopCount G (insert v S) (Finset.insert_nonempty v S)
               (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) ω)
               ∂(auxWeightMeasure G rate)) := by
  let fPos : ℕ → ℝ := fun n ↦ max (f n) 0
  let fNeg : ℕ → ℝ := fun n ↦ max (-f n) 0
  have hf_eq : ∀ n, f n = fPos n - fNeg n := fun n ↦ by
    dsimp only [fPos, fNeg]
    rcases le_total 0 (f n) with h | h <;>
      [rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero];
       rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]]
  have hf_int : ∀ S' (hS' : S'.Nonempty) h0',
      (∫ ω, f (cutMinHopCount G S' hS' h0' ω) ∂(auxWeightMeasure G rate)) =
        (∫ ω, fPos (cutMinHopCount G S' hS' h0' ω) ∂(auxWeightMeasure G rate)) -
          ∫ ω, fNeg (cutMinHopCount G S' hS' h0' ω) ∂(auxWeightMeasure G rate) :=
    fun S' hS' h0' ↦ by
      simp_rw [hf_eq]
      exact integral_sub (integrable_comp_cutMinHopCount G hrate S' hS' h0' fPos)
        (integrable_comp_cutMinHopCount G hrate S' hS' h0' fNeg)
  rw [hf_int S hS h0,
    integral_comp_cutMinHopCount_peeling_nonneg G hrate S hS h0 (fun n ↦ le_max_right (f n) 0),
    integral_comp_cutMinHopCount_peeling_nonneg G hrate S hS h0 (fun n ↦ le_max_right (-f n) 0),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
  cases hval2 : e₀.val.2 with
  | none => dsimp only; rw [← mul_sub, ← hf_eq]
  | some v => dsimp only; rw [← mul_sub, ← hf_int]

/-- **Singleton Specialization of the Stationary Dijkstra Peeling Theorem**:
connects `∫ f (auxHopCount G i ω) ∂(auxWeightMeasure G rate)` directly to the 1-step boundary
peeling decomposition from `{i}`. -/
theorem integral_comp_auxHopCount_peeling {rate : ℝ} (hrate : 0 < rate) (i : V) (f : ℕ → ℝ) :
    ∫ ω, f (auxHopCount G i ω) ∂(auxWeightMeasure G rate) =
      ∑ e₀ ∈ cutOutEdges G {i}, (auxEdgeRate G rate e₀ / cutTotalRate G rate {i}) *
        (match e₀.val.2 with
         | none => f 1
         | some v =>
             ∫ ω, f (cutMinHopCount G (insert v {i}) (Finset.insert_nonempty v {i})
               (Function.update (fun _ ↦ 0) v 1) ω) ∂(auxWeightMeasure G rate)) := by
  have hcongr :
      (∫ ω, f (auxHopCount G i ω) ∂(auxWeightMeasure G rate)) =
        ∫ ω, f (cutMinHopCount G {i} (Finset.singleton_nonempty i) (fun _ ↦ 0) ω)
          ∂(auxWeightMeasure G rate) :=
    integral_congr_ae ((ae_cutMinHopCount_singleton_eq_auxHopCount G hrate i).mono
      fun _ h ↦ congrArg f h.symm)
  rw [hcongr]
  exact integral_comp_cutMinHopCount_peeling G hrate {i} (Finset.singleton_nonempty i) (fun _ ↦ 0) f

end StationaryDijkstraPeeling

end Papers.arxiv_2501_13086

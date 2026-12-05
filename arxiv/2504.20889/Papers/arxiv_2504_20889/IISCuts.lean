module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Casassus, Margarita Castro,
   Gustavo Angulo, "A Decision Diagram Approach for the Parallel Machine Scheduling Problem with
   Chance Constraints", arXiv:2504.20889v1, https://arxiv.org/abs/2504.20889v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20889.Formulation
public import Papers.arxiv_2504_20889.SubproblemDD
public import Papers.arxiv_2504_20889.ScheduleCuts
public import PaperLib.Optimization.Scheduling.Sequencing
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# `DD-LJ` and `DD-JS` Irreducible Infeasible Set (IIS) Cut Generation

Formalization of decision-diagram Irreducible Infeasible Set (IIS) cut-generation algorithms and
their equivalence, exact characterizations, separation completeness, master-cut validity, positive
return-setup sharpness counterexample, and worked three-job examples for the Chance-Constrained
Parallel Machine Scheduling Problem (CC-PMSP):

1. **`DD-LJ` and `DD-JS` IIS algorithms**: layerwise recursions `iisDDLJUpTo` and `iisDDJSUpTo`
   together with total wrappers `iisDDLJ` and `iisDDJS` handling arbitrary finite job sets `S₀`
   (including `S₀ = ∅`), plus `DD-JS` superset pruning prior to incoming-arc cost evaluation.
2. **Equivalence and exact characterizations**: layerwise and full output equality
   `iisDDLJ_eq_iisDDJS`, general characterization of returned sets as inclusion-minimal nonempty
   subsets with `T < minLayerSeqTime S₀ exec setup S`, and exact `IsScheduleIIS` characterization
   in the zero-return regime (`∀ j, setup j none = 0`).
3. **Separation completeness and master-cut validity**: schedule infeasibility of every extracted
   subset when `0 ≤ setup j none`, existence of a cut-blocking extracted subset below any
   sequence-infeasible machine assignment, and master-cut validity `IsValidScheduleCut` under
   nonnegativity, job-to-job triangle-subadditivity, and return-setup dominance.
4. **Positive return-setup counterexample and worked three-job examples**: concrete `Fin 2`
   instance under all standing assumptions where `setup j none > 0` causes both `DD-LJ` and
   `DD-JS` to skip a singleton `IsScheduleIIS` at layer 1 and output `{0, 1}` instead (still valid
   as a master cut, though reducible), and complete verification of the `Fin 3` worked IIS
   examples for both `DD-LJ` and `DD-JS`.

All declarations in this module rely strictly on standard Lean axioms.

## Source correspondence

Corresponds to `sections-body.tex` (`arXiv:2504.20889v1`):
- Section 6:
  - Subsection 6.1 (`\label{subsec:DDLJIIS}`, Algorithm `\label{alg:iisddlj}`, and
    `Example:IIS Algorithm for DD-LJ`).
  - Subsection 6.2 (`\label{subsec:DDJSIIS}`, Algorithm `\label{alg:iisddjs}`, and
    `Example:IIS Algorithm for DD-JS`).
  - Subsection 6.3: structural comparison and `DD-JS` superset
    pruning.
-/

public section

namespace Papers.arxiv_2504_20889

open Optimization (isBinary_zero isBinary_one)
open Optimization.DecisionDiagram (StagedDP ArcLayeredDD TopDownNode)

/-! ### 1. `DD-LJ` and `DD-JS` IIS Algorithms, Equivalence, Characterization, and Cut Validity -/

section IISAlgorithms

variable {J : Type*}

/-- Layerwise `DD-LJ` IIS extraction up to layer `l` (`0 ≤ l ≤ S₀.card`): processes all
layer-`m` job sets (`1 ≤ m ≤ l`) in increasing cardinality order and retains sets whose minimum
`DD-LJ` node distance exceeds `T` and that contain no smaller retained set. -/
noncomputable def iisDDLJUpTo [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) : ℕ → Finset (Finset J)
  | 0 => ∅
  | l + 1 =>
    let prev := iisDDLJUpTo S₀ hk exec setup T l
    let layerSets :=
      (Finset.univ.filter fun n : TopDownNode (ddLJStagedDP S₀) ↦
        ((ddLJ S₀ hk).layer n).val = l + 1).image (ddLJNodeJobSet S₀)
    prev ∪ layerSets.filter fun S ↦
      (T : WithTop ℝ) < ddLJSetDist S₀ hk exec setup S ∧ ∀ S' ∈ prev, ¬ (S' ⊆ S)

@[simp, grind =]
theorem iisDDLJUpTo_zero [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) :
    iisDDLJUpTo S₀ hk exec setup T 0 = ∅ := by rfl

theorem iisDDLJUpTo_succ [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) (l : ℕ) :
    iisDDLJUpTo S₀ hk exec setup T (l + 1) =
      let prev := iisDDLJUpTo S₀ hk exec setup T l
      let layerSets :=
        (Finset.univ.filter fun n : TopDownNode (ddLJStagedDP S₀) ↦
          ((ddLJ S₀ hk).layer n).val = l + 1).image (ddLJNodeJobSet S₀)
      prev ∪ layerSets.filter fun S ↦
        (T : WithTop ℝ) < ddLJSetDist S₀ hk exec setup S ∧ ∀ S' ∈ prev, ¬ (S' ⊆ S) := by rfl

/-- `DD-LJ` IIS cut-generation algorithm, handling empty `S₀` cleanly by returning `∅`. -/
noncomputable def iisDDLJ [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (T : ℝ) : Finset (Finset J) :=
  if hk : 0 < S₀.card then iisDDLJUpTo S₀ hk exec setup T S₀.card else ∅

lemma iisDDLJ_def [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (T : ℝ) :
    iisDDLJ S₀ exec setup T =
      if hk : 0 < S₀.card then iisDDLJUpTo S₀ hk exec setup T S₀.card else ∅ := by rfl

@[simp, grind =]
theorem iisDDLJ_empty [DecidableEq J] (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) :
    iisDDLJ (∅ : Finset J) exec setup T = ∅ := by
  simp [iisDDLJ_def]

/-- Layerwise `DD-JS` IIS extraction up to layer `l` (`0 ≤ l ≤ S₀.card`): skips any layer-`m`
node (`1 ≤ m ≤ l`) whose job set already contains a smaller retained set, and retains the
remaining nodes whose minimum `ddJSArcCost` over incoming arcs strictly exceeds `T`. -/
noncomputable def iisDDJSUpTo [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) : ℕ → Finset (Finset J)
  | 0 => ∅
  | l + 1 =>
    let prev := iisDDJSUpTo S₀ hk exec setup T l
    let layerNodes := Finset.univ.filter fun n : TopDownNode (ddJSStagedDP S₀) ↦
      ((ddJS S₀ hk).layer n).val = l + 1
    let nonSuper := layerNodes.filter fun n ↦ ∀ S' ∈ prev, ¬ (S' ⊆ ddJSNodeJobSet S₀ n)
    let infNodes := nonSuper.filter fun n ↦
      if hn : 0 < ((ddJS S₀ hk).layer n).val then
        T < ddJSNodeMinCost S₀ hk exec setup n hn
      else False
    prev ∪ infNodes.image (ddJSNodeJobSet S₀)

@[simp, grind =]
theorem iisDDJSUpTo_zero [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) :
    iisDDJSUpTo S₀ hk exec setup T 0 = ∅ := by rfl

theorem iisDDJSUpTo_succ [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) (l : ℕ) :
    iisDDJSUpTo S₀ hk exec setup T (l + 1) =
      let prev := iisDDJSUpTo S₀ hk exec setup T l
      let layerNodes := Finset.univ.filter fun n : TopDownNode (ddJSStagedDP S₀) ↦
        ((ddJS S₀ hk).layer n).val = l + 1
      let nonSuper := layerNodes.filter fun n ↦ ∀ S' ∈ prev, ¬ (S' ⊆ ddJSNodeJobSet S₀ n)
      let infNodes := nonSuper.filter fun n ↦
        if hn : 0 < ((ddJS S₀ hk).layer n).val then
          T < ddJSNodeMinCost S₀ hk exec setup n hn
        else False
      prev ∪ infNodes.image (ddJSNodeJobSet S₀) := by rfl

/-- `DD-JS` IIS cut-generation algorithm, handling empty `S₀` cleanly by returning `∅`. -/
noncomputable def iisDDJS [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (T : ℝ) : Finset (Finset J) :=
  if hk : 0 < S₀.card then iisDDJSUpTo S₀ hk exec setup T S₀.card else ∅

lemma iisDDJS_def [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (T : ℝ) :
    iisDDJS S₀ exec setup T =
      if hk : 0 < S₀.card then iisDDJSUpTo S₀ hk exec setup T S₀.card else ∅ := by rfl

@[simp, grind =]
theorem iisDDJS_empty [DecidableEq J] (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) :
    iisDDJS (∅ : Finset J) exec setup T = ∅ := by
  simp [iisDDJS_def]

private lemma le_minLayerSeqTime_iff [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (S : Finset J) (T : ℝ) :
    T ≤ minLayerSeqTime S₀ exec setup S ↔
      ∀ L : List J, L.Nodup → (∀ j : J, j ∈ L ↔ j ∈ S) →
        T ≤ if S = S₀ then seqTime exec setup L else seqPrefixTime exec setup L := by
  constructor
  · intro hT L hnd hmem
    have hle : minLayerSeqTime S₀ exec setup S ≤
        if S = S₀ then seqTime exec setup L else seqPrefixTime exec setup L :=
      (minLayerSeqTime_le_iff S₀ exec setup S _).mpr ⟨L, hnd, hmem, le_rfl⟩
    exact hT.trans hle
  · intro hall
    obtain ⟨L, hnd, hmem, hle⟩ :=
      (minLayerSeqTime_le_iff S₀ exec setup S (minLayerSeqTime S₀ exec setup S)).mp le_rfl
    exact (hall L hnd hmem).trans hle

private lemma mem_layerSets_ddLJ_iff [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    {l : ℕ} (hl : l + 1 ≤ S₀.card) {S : Finset J} :
    S ∈ (Finset.univ.filter fun n : TopDownNode (ddLJStagedDP S₀) ↦
        ((ddLJ S₀ hk).layer n).val = l + 1).image (ddLJNodeJobSet S₀) ↔
      S ⊆ S₀ ∧ S.card = l + 1 := by
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨ddLJNodeJobSet_subset S₀ n, ?_⟩
    rw [ddLJNodeJobSet_card_eq_layer S₀ hk n, hn]
  · rintro ⟨hsub, hcard⟩
    by_cases hEq : S = S₀
    · refine ⟨.terminal, ?_, hEq ▸ ddLJNodeJobSet_terminal S₀⟩
      rw [ddLJ_def, StagedDP.topDownDD_layer_terminal, Fin.val_last, ← hEq, hcard]
    · have hlt : l + 1 < S₀.card := by
        rw [← hcard]
        exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hEq⟩)
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hreach : (S, some j) ∈ (ddLJStagedDP S₀).reachableStates (l + 1) hl :=
        (mem_reachableStates_ddLJ_iff S₀ hl).mpr ⟨hsub, hcard, by simp [hj]⟩
      refine ⟨.mid ⟨l + 1, hlt⟩ (Nat.succ_pos l) ⟨(S, some j), hreach⟩, ?_, rfl⟩
      rw [ddLJ_def, StagedDP.topDownDD_layer_mid, Fin.val_castSucc]

private lemma exists_node_ddJS_of_subset_card [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    {l : ℕ} (hl : l + 1 ≤ S₀.card) {S : Finset J} (hsub : S ⊆ S₀) (hcard : S.card = l + 1) :
    ∃ n : TopDownNode (ddJSStagedDP S₀),
      ((ddJS S₀ hk).layer n).val = l + 1 ∧ ddJSNodeJobSet S₀ n = S := by
  by_cases hEq : S = S₀
  · refine ⟨.terminal, ?_, hEq ▸ ddJSNodeJobSet_terminal S₀⟩
    rw [ddJS_def, StagedDP.topDownDD_layer_terminal, Fin.val_last, ← hEq, hcard]
  · have hlt : l + 1 < S₀.card := by
      rw [← hcard]
      exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hEq⟩)
    have hreach : S ∈ (ddJSStagedDP S₀).reachableStates (l + 1) hl :=
      (mem_reachableStates_ddJS_iff S₀ hl).mpr ⟨hsub, hcard⟩
    refine ⟨.mid ⟨l + 1, hlt⟩ (Nat.succ_pos l) ⟨S, hreach⟩, ?_, rfl⟩
    rw [ddJS_def, StagedDP.topDownDD_layer_mid, Fin.val_castSucc]

private lemma no_subset_prev_iff_ssubset_le [DecidableEq J] (S₀ : Finset J)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) {l : ℕ}
    {prev : Finset (Finset J)}
    (hprev : ∀ S' : Finset J, S' ∈ prev ↔
      S' ⊆ S₀ ∧ S'.Nonempty ∧ S'.card ≤ l ∧ T < minLayerSeqTime S₀ exec setup S' ∧
        ∀ S'' ⊂ S', S''.Nonempty → minLayerSeqTime S₀ exec setup S'' ≤ T)
    {S : Finset J} (hsub : S ⊆ S₀) (hcard : S.card = l + 1) :
    (∀ S' ∈ prev, ¬ (S' ⊆ S)) ↔
      ∀ S' ⊂ S, S'.Nonempty → minLayerSeqTime S₀ exec setup S' ≤ T := by
  classical
  constructor
  · intro hno S' hS'sub hS'ne
    by_contra hlt
    push Not at hlt
    let cand := S.powerset.filter fun A ↦
      A ⊂ S ∧ A.Nonempty ∧ T < minLayerSeqTime S₀ exec setup A
    have hcand : cand.Nonempty :=
      ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'sub.1, hS'sub, hS'ne, hlt⟩⟩
    obtain ⟨Smin, hSmin_mem, hSmin_card⟩ := Finset.exists_min_image cand Finset.card hcand
    rw [Finset.mem_filter] at hSmin_mem
    rcases hSmin_mem with ⟨_, hmin_sub, hmin_ne, hmin_lt⟩
    have hmin_prev : Smin ∈ prev := by
      rw [hprev]
      refine ⟨hmin_sub.1.trans hsub, hmin_ne, ?_, hmin_lt, fun S'' hS''sub hS''ne ↦ ?_⟩
      · have := Finset.card_lt_card hmin_sub
        omega
      · by_contra hgt
        push Not at hgt
        have hS''cand : S'' ∈ cand := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (hS''sub.1.trans hmin_sub.1), hS''sub.trans hmin_sub,
            hS''ne, hgt⟩
        have hle := hSmin_card S'' hS''cand
        have hltc := Finset.card_lt_card hS''sub
        omega
    exact hno Smin hmin_prev hmin_sub.1
  · intro hle S' hS'prev hS'sub
    rw [hprev] at hS'prev
    have hS'ssub : S' ⊂ S :=
      ssubset_iff_subset_ne.mpr ⟨hS'sub, fun heq ↦ by
        have hle_l := hS'prev.2.2.1
        rw [heq, hcard] at hle_l
        omega⟩
    have := hle S' hS'ssub hS'prev.2.1
    linarith [hS'prev.2.2.2.1]

private lemma mem_iisDDLJUpTo_iff [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) :
    ∀ l : ℕ, l ≤ S₀.card → ∀ S : Finset J,
      S ∈ iisDDLJUpTo S₀ hk exec setup T l ↔
        S ⊆ S₀ ∧ S.Nonempty ∧ S.card ≤ l ∧ T < minLayerSeqTime S₀ exec setup S ∧
          ∀ S' ⊂ S, S'.Nonempty → minLayerSeqTime S₀ exec setup S' ≤ T
  | 0, _, S => by
    simp only [iisDDLJUpTo_zero, Finset.notMem_empty, Nat.le_zero, Finset.card_eq_zero, false_iff,
      not_and]
    intro _ hne h0
    exact (hne.ne_empty h0).elim
  | l + 1, hl, S => by
    have ih := mem_iisDDLJUpTo_iff S₀ hk exec setup T l (Nat.le_of_succ_le hl)
    rw [iisDDLJUpTo_succ]
    dsimp only
    rw [Finset.mem_union, Finset.mem_filter, mem_layerSets_ddLJ_iff S₀ hk hl, ih S]
    constructor
    · rintro (hprev | ⟨⟨hsub, hcard⟩, hdist, hno⟩)
      · exact ⟨hprev.1, hprev.2.1, Nat.le_succ_of_le hprev.2.2.1, hprev.2.2.2⟩
      · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        have hmin := (lt_ddLJSetDist_iff S₀ hk exec setup hsub hne T).mp hdist
        have hsubmin := (no_subset_prev_iff_ssubset_le S₀ exec setup T ih hsub hcard).mp hno
        exact ⟨hsub, hne, by omega, hmin, hsubmin⟩
    · rintro ⟨hsub, hne, hcard, hmin, hsubmin⟩
      rcases Nat.lt_or_eq_of_le hcard with hlt | hEq
      · exact Or.inl ⟨hsub, hne, Nat.lt_succ_iff.mp hlt, hmin, hsubmin⟩
      · right
        refine ⟨⟨hsub, hEq⟩, (lt_ddLJSetDist_iff S₀ hk exec setup hsub hne T).mpr hmin, ?_⟩
        exact (no_subset_prev_iff_ssubset_le S₀ exec setup T ih hsub hEq).mpr hsubmin

private lemma mem_iisDDJSUpTo_iff [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) :
    ∀ l : ℕ, l ≤ S₀.card → ∀ S : Finset J,
      S ∈ iisDDJSUpTo S₀ hk exec setup T l ↔
        S ⊆ S₀ ∧ S.Nonempty ∧ S.card ≤ l ∧ T < minLayerSeqTime S₀ exec setup S ∧
          ∀ S' ⊂ S, S'.Nonempty → minLayerSeqTime S₀ exec setup S' ≤ T
  | 0, _, S => by
    simp only [iisDDJSUpTo_zero, Finset.notMem_empty, Nat.le_zero, Finset.card_eq_zero, false_iff,
      not_and]
    intro _ hne h0
    exact (hne.ne_empty h0).elim
  | l + 1, hl, S => by
    have ih := mem_iisDDJSUpTo_iff S₀ hk exec setup T l (Nat.le_of_succ_le hl)
    rw [iisDDJSUpTo_succ]
    dsimp only
    rw [Finset.mem_union, Finset.mem_image, ih S]
    constructor
    · rintro (hprev | ⟨n, hn, rfl⟩)
      · exact ⟨hprev.1, hprev.2.1, Nat.le_succ_of_le hprev.2.2.1, hprev.2.2.2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
        rcases hn with ⟨⟨hlay, hno⟩, hcost⟩
        have hpos : 0 < ((ddJS S₀ hk).layer n).val := by omega
        simp only [hpos, ↓reduceDIte] at hcost
        have hsub := ddJSNodeJobSet_subset S₀ n
        have hcard : (ddJSNodeJobSet S₀ n).card = l + 1 := by
          rw [ddJSNodeJobSet_card_eq_layer S₀ hk n, hlay]
        have hne : (ddJSNodeJobSet S₀ n).Nonempty := Finset.card_pos.mp (by omega)
        have hmin : T < minLayerSeqTime S₀ exec setup (ddJSNodeJobSet S₀ n) := by
          rwa [← ddJSNodeMinCost_eq_minLayerSeqTime S₀ hk exec setup hpos]
        have hsubmin := (no_subset_prev_iff_ssubset_le S₀ exec setup T ih hsub hcard).mp hno
        exact ⟨hsub, hne, by omega, hmin, hsubmin⟩
    · rintro ⟨hsub, hne, hcard, hmin, hsubmin⟩
      rcases Nat.lt_or_eq_of_le hcard with hlt | hEq
      · exact Or.inl ⟨hsub, hne, Nat.lt_succ_iff.mp hlt, hmin, hsubmin⟩
      · right
        obtain ⟨n, hlay, hset⟩ := exists_node_ddJS_of_subset_card S₀ hk hl hsub hEq
        refine ⟨n, ?_, hset⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hpos : 0 < ((ddJS S₀ hk).layer n).val := by omega
        have hno : ∀ S' ∈ iisDDJSUpTo S₀ hk exec setup T l, ¬ (S' ⊆ ddJSNodeJobSet S₀ n) := by
          rw [hset]
          exact (no_subset_prev_iff_ssubset_le S₀ exec setup T ih hsub hEq).mpr hsubmin
        refine ⟨⟨hlay, hno⟩, ?_⟩
        simp only [hpos, ↓reduceDIte]
        rw [ddJSNodeMinCost_eq_minLayerSeqTime S₀ hk exec setup hpos, hset]
        exact hmin

/-- Layerwise equivalence between `iisDDLJUpTo` and `iisDDJSUpTo` at every layer `l ≤ S₀.card`. -/
theorem iisDDLJUpTo_eq_iisDDJSUpTo [DecidableEq J] (S₀ : Finset J) (hk : 0 < S₀.card)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) {l : ℕ} (hl : l ≤ S₀.card) :
    iisDDLJUpTo S₀ hk exec setup T l = iisDDJSUpTo S₀ hk exec setup T l := by
  ext S
  rw [mem_iisDDLJUpTo_iff S₀ hk exec setup T l hl S,
    mem_iisDDJSUpTo_iff S₀ hk exec setup T l hl S]

/-- Characterization of sets returned by `iisDDLJ`: nonempty subsets `S ⊆ S₀` that are minimal
prefix-infeasible (and full-sequence infeasible when `S = S₀`) with respect to `minLayerSeqTime`.
-/
theorem mem_iisDDLJ_iff [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (T : ℝ) (S : Finset J) :
    S ∈ iisDDLJ S₀ exec setup T ↔
      S ⊆ S₀ ∧ S.Nonempty ∧ T < minLayerSeqTime S₀ exec setup S ∧
        ∀ S' ⊂ S, S'.Nonempty → minLayerSeqTime S₀ exec setup S' ≤ T := by
  rw [iisDDLJ_def]
  split_ifs with hk
  · rw [mem_iisDDLJUpTo_iff S₀ hk exec setup T S₀.card le_rfl S]
    exact ⟨fun ⟨hsub, hne, _, hmin, hsubmin⟩ ↦ ⟨hsub, hne, hmin, hsubmin⟩,
      fun ⟨hsub, hne, hmin, hsubmin⟩ ↦ ⟨hsub, hne, Finset.card_le_card hsub, hmin, hsubmin⟩⟩
  · have h0 : S₀ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hk)
    subst h0
    simp only [Finset.notMem_empty, Finset.subset_empty, false_iff, not_and]
    intro hS hne
    exact absurd hS hne.ne_empty

/-- Characterization of sets returned by `iisDDJS`: nonempty subsets `S ⊆ S₀` that are minimal
prefix-infeasible (and full-sequence infeasible when `S = S₀`) with respect to `minLayerSeqTime`.
-/
theorem mem_iisDDJS_iff [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (T : ℝ) (S : Finset J) :
    S ∈ iisDDJS S₀ exec setup T ↔
      S ⊆ S₀ ∧ S.Nonempty ∧ T < minLayerSeqTime S₀ exec setup S ∧
        ∀ S' ⊂ S, S'.Nonempty → minLayerSeqTime S₀ exec setup S' ≤ T := by
  rw [iisDDJS_def]
  split_ifs with hk
  · rw [mem_iisDDJSUpTo_iff S₀ hk exec setup T S₀.card le_rfl S]
    exact ⟨fun ⟨hsub, hne, _, hmin, hsubmin⟩ ↦ ⟨hsub, hne, hmin, hsubmin⟩,
      fun ⟨hsub, hne, hmin, hsubmin⟩ ↦ ⟨hsub, hne, Finset.card_le_card hsub, hmin, hsubmin⟩⟩
  · have h0 : S₀ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hk)
    subst h0
    simp only [Finset.notMem_empty, Finset.subset_empty, false_iff, not_and]
    intro hS hne
    exact absurd hS hne.ne_empty

/-- Exact equivalence between the `DD-LJ` and `DD-JS` IIS cut-generation algorithms for every
job set `S₀`, execution times `exec`, setup times `setup`, and threshold `T`. -/
theorem iisDDLJ_eq_iisDDJS [DecidableEq J] (S₀ : Finset J) (exec : J → ℝ)
    (setup : J → Option J → ℝ) (T : ℝ) :
    iisDDLJ S₀ exec setup T = iisDDJS S₀ exec setup T := by
  ext S
  rw [mem_iisDDLJ_iff, mem_iisDDJS_iff]

/-- `DD-JS` superset pruning: if a retained set `S'` already belongs to `iisDDJS`, no strict
superset node `n` in `DD-JS` can have its job set retained in `iisDDJS`. -/
theorem notMem_iisDDJS_of_ssubset_nodeJobSet [DecidableEq J] (S₀ : Finset J)
    (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ) {S' : Finset J}
    (hS' : S' ∈ iisDDJS S₀ exec setup T) (n : TopDownNode (ddJSStagedDP S₀))
    (hssub : S' ⊂ ddJSNodeJobSet S₀ n) :
    ddJSNodeJobSet S₀ n ∉ iisDDJS S₀ exec setup T := by
  intro hn
  have hS'info := (mem_iisDDJS_iff S₀ exec setup T S').mp hS'
  have hninfo := (mem_iisDDJS_iff S₀ exec setup T (ddJSNodeJobSet S₀ n)).mp hn
  have hle := hninfo.2.2.2 S' hssub hS'info.2.1
  linarith [hS'info.2.2.1]

/-- In the zero-return case (`∀ j, setup j none = 0`), `iisDDJS` returns precisely the schedule
IIS subsets of `S₀`. -/
theorem mem_iisDDJS_iff_isScheduleIIS_of_setup_none_eq_zero [DecidableEq J] (S₀ : Finset J)
    (exec : J → ℝ) {setup : J → Option J → ℝ} (hzero : ∀ j : J, setup j none = 0)
    (T : ℝ) (S : Finset J) :
    S ∈ iisDDJS S₀ exec setup T ↔ S ⊆ S₀ ∧ IsScheduleIIS exec setup T S := by
  rw [mem_iisDDJS_iff, isScheduleIIS_iff]
  have hiff : ∀ A : Finset J,
      T < minLayerSeqTime S₀ exec setup A ↔ IsScheduleInfeasibleSet exec setup T A :=
    fun A ↦ lt_minLayerSeqTime_iff_isScheduleInfeasibleSet_of_setup_none_eq_zero S₀ exec hzero A T
  have hle_iff : ∀ A : Finset J,
      minLayerSeqTime S₀ exec setup A ≤ T ↔ ¬ IsScheduleInfeasibleSet exec setup T A := by
    intro A
    rw [← not_lt, hiff A]
  simp only [hiff, hle_iff]

/-- In the zero-return case (`∀ j, setup j none = 0`), `iisDDLJ` returns precisely the schedule
IIS subsets of `S₀`. -/
theorem mem_iisDDLJ_iff_isScheduleIIS_of_setup_none_eq_zero [DecidableEq J] (S₀ : Finset J)
    (exec : J → ℝ) {setup : J → Option J → ℝ} (hzero : ∀ j : J, setup j none = 0)
    (T : ℝ) (S : Finset J) :
    S ∈ iisDDLJ S₀ exec setup T ↔ S ⊆ S₀ ∧ IsScheduleIIS exec setup T S := by
  rw [iisDDLJ_eq_iisDDJS]
  exact mem_iisDDJS_iff_isScheduleIIS_of_setup_none_eq_zero S₀ exec hzero T S

/-- Under nonnegative return setups (`∀ j, 0 ≤ setup j none`), every subset `S` returned by
`iisDDJS` is schedule-infeasible (`IsScheduleInfeasibleSet`). -/
theorem isScheduleInfeasibleSet_of_mem_iisDDJS [DecidableEq J] {S₀ : Finset J}
    {exec : J → ℝ} {setup : J → Option J → ℝ} (hret0 : ∀ j : J, 0 ≤ setup j none)
    {T : ℝ} {S : Finset J} (hS : S ∈ iisDDJS S₀ exec setup T) :
    IsScheduleInfeasibleSet exec setup T S :=
  isScheduleInfeasibleSet_of_lt_minLayerSeqTime hret0
    ((mem_iisDDJS_iff S₀ exec setup T S).mp hS).2.2.1

/-- Under nonnegative return setups (`∀ j, 0 ≤ setup j none`), every subset `S` returned by
`iisDDLJ` is schedule-infeasible (`IsScheduleInfeasibleSet`). -/
theorem isScheduleInfeasibleSet_of_mem_iisDDLJ [DecidableEq J] {S₀ : Finset J}
    {exec : J → ℝ} {setup : J → Option J → ℝ} (hret0 : ∀ j : J, 0 ≤ setup j none)
    {T : ℝ} {S : Finset J} (hS : S ∈ iisDDLJ S₀ exec setup T) :
    IsScheduleInfeasibleSet exec setup T S :=
  isScheduleInfeasibleSet_of_mem_iisDDJS hret0 (iisDDLJ_eq_iisDDJS S₀ exec setup T ▸ hS)

/-- Completeness of `iisDDJS` separation: if `S₀` is nonempty and schedule-infeasible, then
`iisDDJS` returns at least one subset `S ⊆ S₀`. -/
theorem exists_mem_iisDDJS_of_isScheduleInfeasibleSet [DecidableEq J] {S₀ : Finset J}
    (hne : S₀.Nonempty) (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ)
    (hinf : IsScheduleInfeasibleSet exec setup T S₀) :
    ∃ S ∈ iisDDJS S₀ exec setup T, S ⊆ S₀ := by
  classical
  have hltS₀ : T < minLayerSeqTime S₀ exec setup S₀ :=
    (lt_minLayerSeqTime_iff S₀ exec setup S₀ T).mpr fun L hnd hcov ↦ by
      simp only [↓reduceIte]
      exact hinf L hnd hcov
  let cand := S₀.powerset.filter fun A ↦ A.Nonempty ∧ T < minLayerSeqTime S₀ exec setup A
  have hcand : cand.Nonempty :=
    ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hne, hltS₀⟩⟩
  obtain ⟨Smin, hSmin_mem, hSmin_card⟩ := Finset.exists_min_image cand Finset.card hcand
  rw [Finset.mem_filter, Finset.mem_powerset] at hSmin_mem
  rcases hSmin_mem with ⟨hsub, hmin_ne, hmin_lt⟩
  refine ⟨Smin, (mem_iisDDJS_iff S₀ exec setup T Smin).mpr ⟨hsub, hmin_ne, hmin_lt, ?_⟩, hsub⟩
  intro S' hS'sub hS'ne
  by_contra hgt
  push Not at hgt
  have hS'cand : S' ∈ cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hS'sub.1.trans hsub), hS'ne, hgt⟩
  have hle := hSmin_card S' hS'cand
  have hltc := Finset.card_lt_card hS'sub
  omega

/-- Completeness of `iisDDLJ` separation: if `S₀` is nonempty and schedule-infeasible, then
`iisDDLJ` returns at least one subset `S ⊆ S₀`. -/
theorem exists_mem_iisDDLJ_of_isScheduleInfeasibleSet [DecidableEq J] {S₀ : Finset J}
    (hne : S₀.Nonempty) (exec : J → ℝ) (setup : J → Option J → ℝ) (T : ℝ)
    (hinf : IsScheduleInfeasibleSet exec setup T S₀) :
    ∃ S ∈ iisDDLJ S₀ exec setup T, S ⊆ S₀ := by
  rw [iisDDLJ_eq_iisDDJS]
  exact exists_mem_iisDDJS_of_isScheduleInfeasibleSet hne exec setup T hinf

/-- Every set `S` returned by `iisDDJS` yields a valid master schedule cut under nonnegativity,
triangle-subadditivity of job-to-job setups, and return-setup dominance. -/
theorem MachineSchedulingProblem.isValidScheduleCut_of_mem_iisDDJS {M Ω : Type*}
    [Fintype J] [Fintype M] [Fintype Ω] [DecidableEq J]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω}
    (ht : ∀ j : J, 0 ≤ P.execTime ω j)
    (hd : ∀ j : J, ∀ k : Option J, 0 ≤ P.setupTime ω j k)
    (htri : Scheduling.IsTriangleSubadditive (P.execTime ω) (fun a b ↦ P.setupTime ω a (some b)))
    (hret : ∀ a b : J, P.setupTime ω a none ≤
      P.setupTime ω a (some b) + P.execTime ω b + P.setupTime ω b none)
    {S₀ S : Finset J} (hS : S ∈ iisDDJS S₀ (P.execTime ω) (P.setupTime ω) P.avail) :
    P.IsValidScheduleCut ω S :=
  P.isValidScheduleCut_of_isScheduleInfeasibleSet ht hd htri hret
    (isScheduleInfeasibleSet_of_mem_iisDDJS (fun j ↦ hd j none) hS)

/-- Every set `S` returned by `iisDDLJ` yields a valid master schedule cut under nonnegativity,
triangle-subadditivity of job-to-job setups, and return-setup dominance. -/
theorem MachineSchedulingProblem.isValidScheduleCut_of_mem_iisDDLJ {M Ω : Type*}
    [Fintype J] [Fintype M] [Fintype Ω] [DecidableEq J]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω}
    (ht : ∀ j : J, 0 ≤ P.execTime ω j)
    (hd : ∀ j : J, ∀ k : Option J, 0 ≤ P.setupTime ω j k)
    (htri : Scheduling.IsTriangleSubadditive (P.execTime ω) (fun a b ↦ P.setupTime ω a (some b)))
    (hret : ∀ a b : J, P.setupTime ω a none ≤
      P.setupTime ω a (some b) + P.execTime ω b + P.setupTime ω b none)
    {S₀ S : Finset J} (hS : S ∈ iisDDLJ S₀ (P.execTime ω) (P.setupTime ω) P.avail) :
    P.IsValidScheduleCut ω S :=
  P.isValidScheduleCut_of_mem_iisDDJS ht hd htri hret (iisDDLJ_eq_iisDDJS S₀ _ _ _ ▸ hS)

/-- If `0 ≤ P.avail` and machine `h` is sequence-infeasible in scenario `ω` under `xhat`, then the
assigned job set `{j | xhat j h = 1}` on machine `h` is nonempty. -/
theorem MachineSchedulingProblem.assignedJobs_nonempty_of_not_isMachineSeqFeasible {M Ω : Type*}
    [Fintype J] {P : MachineSchedulingProblem J M Ω} {ω : Ω} (hT : 0 ≤ P.avail)
    {xhat : J → M → ℝ} {h : M} (hinfeas : ¬ P.IsMachineSeqFeasible ω xhat h) :
    (Finset.univ.filter fun j ↦ xhat j h = 1).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  apply hinfeas
  refine ⟨[], List.nodup_nil, fun j ↦ ?_, by simpa [seqTime_nil] using hT⟩
  simp only [List.not_mem_nil, false_iff]
  intro hx1
  have hj : j ∈ Finset.univ.filter (fun i ↦ xhat i h = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx1⟩
  rw [hemp] at hj
  exact Finset.notMem_empty j hj

/-- Machine-level IIS separation completeness and cut-blocking: whenever machine `h` is
sequence-infeasible in scenario `ω` and its assigned job set `S₀` is nonempty, `iisDDLJ` (and
equivalently `iisDDJS`) extracts at least one subset `Jbar ⊆ S₀` that strictly cuts off `(xhat, z)`
whenever `z ω = 1`. -/
theorem MachineSchedulingProblem.exists_iisCut_blocks_of_nonempty {M Ω : Type*}
    [Fintype J] [DecidableEq J] {P : MachineSchedulingProblem J M Ω} {ω : Ω}
    {xhat : J → M → ℝ} {h : M} (hinfeas : ¬ P.IsMachineSeqFeasible ω xhat h)
    (hne : (Finset.univ.filter fun j ↦ xhat j h = 1).Nonempty) :
    let S₀ := Finset.univ.filter fun j ↦ xhat j h = 1
    ∃ Jbar ∈ iisDDLJ S₀ (P.execTime ω) (P.setupTime ω) P.avail,
      Jbar ∈ iisDDJS S₀ (P.execTime ω) (P.setupTime ω) P.avail ∧
        Jbar ⊆ S₀ ∧
        ∀ z : Ω → ℝ, z ω = 1 → (Jbar.card : ℝ) - z ω < ∑ j ∈ Jbar, xhat j h := by
  intro S₀
  have hinf : IsScheduleInfeasibleSet (P.execTime ω) (P.setupTime ω) P.avail S₀ :=
    isScheduleInfeasibleSet_of_not_isMachineSeqFeasible hinfeas
  obtain ⟨Jbar, hJbarLJ, hsub⟩ :=
    exists_mem_iisDDLJ_of_isScheduleInfeasibleSet hne (P.execTime ω) (P.setupTime ω) P.avail hinf
  have hJbarJS : Jbar ∈ iisDDJS S₀ (P.execTime ω) (P.setupTime ω) P.avail :=
    iisDDLJ_eq_iisDDJS S₀ (P.execTime ω) (P.setupTime ω) P.avail ▸ hJbarLJ
  refine ⟨Jbar, hJbarLJ, hJbarJS, hsub, fun z hz ↦ ?_⟩
  exact cut_lt_sum_of_subset_of_eq_one (fun j hj ↦ (Finset.mem_filter.mp (hsub hj)).2) hz

/-- Full master IIS separation theorem: under `0 ≤ P.avail`, nonnegativity, job-to-job
triangle-subadditivity, and return-setup dominance, any sequence-infeasible machine assignment on
`h` yields an extracted set `Jbar ∈ iisDDLJ` (`= iisDDJS`) that is schedule-infeasible, defines a
valid master schedule cut, and strictly cuts off `(xhat, z)` whenever `z ω = 1`. -/
theorem MachineSchedulingProblem.exists_iisCut_valid_and_blocks {M Ω : Type*}
    [Fintype J] [Fintype M] [Fintype Ω] [DecidableEq J]
    {P : MachineSchedulingProblem J M Ω} {ω : Ω} (hT : 0 ≤ P.avail)
    (ht : ∀ j : J, 0 ≤ P.execTime ω j)
    (hd : ∀ j : J, ∀ k : Option J, 0 ≤ P.setupTime ω j k)
    (htri : Scheduling.IsTriangleSubadditive (P.execTime ω) (fun a b ↦ P.setupTime ω a (some b)))
    (hret : ∀ a b : J, P.setupTime ω a none ≤
      P.setupTime ω a (some b) + P.execTime ω b + P.setupTime ω b none)
    {xhat : J → M → ℝ} {h : M} (hinfeas : ¬ P.IsMachineSeqFeasible ω xhat h) :
    let S₀ := Finset.univ.filter fun j ↦ xhat j h = 1
    ∃ Jbar ∈ iisDDLJ S₀ (P.execTime ω) (P.setupTime ω) P.avail,
      Jbar ∈ iisDDJS S₀ (P.execTime ω) (P.setupTime ω) P.avail ∧
        Jbar ⊆ S₀ ∧
        IsScheduleInfeasibleSet (P.execTime ω) (P.setupTime ω) P.avail Jbar ∧
        P.IsValidScheduleCut ω Jbar ∧
        ∀ z : Ω → ℝ, z ω = 1 → (Jbar.card : ℝ) - z ω < ∑ j ∈ Jbar, xhat j h := by
  intro S₀
  have hne : S₀.Nonempty := P.assignedJobs_nonempty_of_not_isMachineSeqFeasible hT hinfeas
  obtain ⟨Jbar, hLJ, hJS, hsub, hblk⟩ := P.exists_iisCut_blocks_of_nonempty hinfeas hne
  exact ⟨Jbar, hLJ, hJS, hsub, isScheduleInfeasibleSet_of_mem_iisDDLJ (fun j ↦ hd j none) hLJ,
    P.isValidScheduleCut_of_mem_iisDDLJ ht hd htri hret hLJ, hblk⟩

end IISAlgorithms

/-! ### 2. Positive Return-Setup Counterexample and Worked Three-Job Examples -/

section CounterexampleAndExamples

private lemma list_fin2_univ_cases {L : List (Fin 2)} (hnd : L.Nodup)
    (hmem : ∀ j : Fin 2, j ∈ L ↔ j ∈ (Finset.univ : Finset (Fin 2))) :
    L = [0, 1] ∨ L = [1, 0] := by
  have hlen : L.length = 2 := by
    have hto : L.toFinset = Finset.univ := by ext j; simp [hmem j]
    rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_univ, Fintype.card_fin]
  rcases L with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · fin_cases a <;> fin_cases b
    · simp at hnd
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at hnd
  · simp at hlen

private lemma list_singleton_eq {α : Type*} {a : α} {L : List α} (hnd : L.Nodup)
    (hmem : ∀ j : α, j ∈ L ↔ j ∈ ({a} : Finset α)) : L = [a] := by
  have ha : a ∈ L := (hmem a).mpr (Finset.mem_singleton_self a)
  rcases L with _ | ⟨x, _ | ⟨y, _⟩⟩
  · simp at ha
  · have hx : x = a := Finset.mem_singleton.mp ((hmem x).mp List.mem_cons_self)
    subst hx; rfl
  · have hx : x = a := Finset.mem_singleton.mp ((hmem x).mp List.mem_cons_self)
    have hy : y = a := Finset.mem_singleton.mp ((hmem y).mp (List.mem_cons_of_mem x
      List.mem_cons_self))
    subst hx hy
    simp at hnd

/-- Concrete two-job counterexample showing that when return setups `setup j none` are strictly
positive, `iisDDJS` (and `iisDDLJ`) can output a non-IIS set: `{0, 1}` is minimal prefix-infeasible
(`{0}` and `{1}` have prefix time `3 ≤ 5`, `{0, 1}` has total time `10 > 5`), yet `{0}` is
already a schedule IIS (`seqPrefixTime [0] = 3 ≤ 5 < 6 = seqTime [0]`), so `iisDDLJ` and `iisDDJS`
skip `{0}` at layer 1 and return `{0, 1}` instead — not `IsScheduleIIS`, while still yielding a
valid master cut. -/
theorem counterexample_iisDDJS_not_iis_of_pos_return :
    let S₀ : Finset (Fin 2) := Finset.univ
    let exec : Fin 2 → ℝ := ![3, 3]
    let setup : Fin 2 → Option (Fin 2) → ℝ := fun _ k ↦ match k with
      | none => 3
      | some _ => 1
    (∀ j, 0 ≤ exec j) ∧
      (∀ j k, 0 ≤ setup j k) ∧
      Scheduling.IsTriangleSubadditive exec (fun a b ↦ setup a (some b)) ∧
      (∀ a b, setup a none ≤ setup a (some b) + exec b + setup b none) ∧
      seqPrefixTime exec setup [0] ≤ 5 ∧
      5 < seqTime exec setup [0] ∧
      IsScheduleIIS exec setup 5 {0} ∧
      ({0} : Finset (Fin 2)) ∉ iisDDJS S₀ exec setup 5 ∧
      ({0} : Finset (Fin 2)) ∉ iisDDLJ S₀ exec setup 5 ∧
      S₀ ∈ iisDDJS S₀ exec setup 5 ∧
      iisDDJS S₀ exec setup 5 = {S₀} ∧
      iisDDLJ S₀ exec setup 5 = {S₀} ∧
      ¬ IsScheduleIIS exec setup 5 S₀ ∧
      IsScheduleInfeasibleSet exec setup 5 {0} ∧
      ∀ (P : MachineSchedulingProblem (Fin 2) (Fin 1) (Fin 1)),
        P.execTime 0 = exec → P.setupTime 0 = setup → P.avail = 5 →
        P.IsValidScheduleCut 0 S₀ := by
  intro S₀ exec setup
  have hexec : ∀ j, 0 ≤ exec j := fun j ↦ by fin_cases j <;> norm_num [exec]
  have hsetup : ∀ j k, 0 ≤ setup j k := fun j k ↦ by
    cases k <;> simp only [setup] <;> norm_num
  have htri : Scheduling.IsTriangleSubadditive exec (fun a b ↦ setup a (some b)) :=
    fun a b c ↦ by fin_cases b <;> simp only [exec, setup] <;> norm_num
  have hret : ∀ a b, setup a none ≤ setup a (some b) + exec b + setup b none :=
    fun a b ↦ by fin_cases b <;> simp only [exec, setup] <;> norm_num
  have hne0 : ({0} : Finset (Fin 2)) ≠ S₀ := by
    intro heq
    have h1 : (1 : Fin 2) ∈ S₀ := Finset.mem_univ 1
    rw [← heq] at h1
    simp at h1
  have hne1 : ({1} : Finset (Fin 2)) ≠ S₀ := by
    intro heq
    have h0 : (0 : Fin 2) ∈ S₀ := Finset.mem_univ 0
    rw [← heq] at h0
    simp at h0
  have h0_time : minLayerSeqTime S₀ exec setup {0} = 3 := by
    refine le_antisymm ?_ ?_
    · rw [minLayerSeqTime_le_iff]
      refine ⟨[0], List.nodup_singleton 0, fun j ↦ by simp, ?_⟩
      simp [hne0, seqPrefixTime_singleton, exec]
    · rw [le_minLayerSeqTime_iff]
      intro L hnd hmem
      have hL := list_singleton_eq hnd hmem
      subst hL
      simp [hne0, seqPrefixTime_singleton, exec]
  have h1_time : minLayerSeqTime S₀ exec setup {1} = 3 := by
    refine le_antisymm ?_ ?_
    · rw [minLayerSeqTime_le_iff]
      refine ⟨[1], List.nodup_singleton 1, fun j ↦ by simp, ?_⟩
      simp [hne1, seqPrefixTime_singleton, exec]
    · rw [le_minLayerSeqTime_iff]
      intro L hnd hmem
      have hL := list_singleton_eq hnd hmem
      subst hL
      simp [hne1, seqPrefixTime_singleton, exec]
  have hS₀_time : 5 < minLayerSeqTime S₀ exec setup S₀ := by
    rw [lt_minLayerSeqTime_iff]
    intro L hnd hmem
    simp only [↓reduceIte]
    rcases list_fin2_univ_cases hnd hmem with rfl | rfl <;>
      · simp only [seqTime_cons_cons, seqTime_singleton, exec, setup]
        norm_num
  have hmem_S₀ : S₀ ∈ iisDDJS S₀ exec setup 5 := by
    rw [mem_iisDDJS_iff]
    refine ⟨Finset.Subset.rfl, ⟨0, Finset.mem_univ 0⟩, hS₀_time, fun S' hS'sub hS'ne ↦ ?_⟩
    have hS'cases : S' = {0} ∨ S' = {1} := by
      have hcard : S'.card < 2 := by
        simpa [S₀] using Finset.card_lt_card hS'sub
      have hcard1 : S'.card = 1 := by have := hS'ne.card_pos; omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
      fin_cases a
      · exact Or.inl ha
      · exact Or.inr ha
    rcases hS'cases with rfl | rfl
    · rw [h0_time]; norm_num
    · rw [h1_time]; norm_num
  have heq_set : iisDDJS S₀ exec setup 5 = {S₀} := by
    ext S
    rw [Finset.mem_singleton, mem_iisDDJS_iff]
    constructor
    · rintro ⟨_, hne, hmin, _⟩
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · ext j; fin_cases j <;> simp [h0, h1, S₀]
      · have hS : S = {0} := by ext j; fin_cases j <;> simp [h0, h1]
        subst hS; rw [h0_time] at hmin; linarith
      · have hS : S = {1} := by ext j; fin_cases j <;> simp [h0, h1]
        subst hS; rw [h1_time] at hmin; linarith
      · exfalso
        obtain ⟨j, hj⟩ := hne
        fin_cases j <;> exact absurd hj (by assumption)
    · rintro rfl
      exact (mem_iisDDJS_iff S₀ exec setup 5 S₀).mp hmem_S₀
  have heq_lj : iisDDLJ S₀ exec setup 5 = {S₀} :=
    (iisDDLJ_eq_iisDDJS _ _ _ _).trans heq_set
  have hpref0 : seqPrefixTime exec setup [0] ≤ 5 := by
    simp only [seqPrefixTime_singleton, exec]; norm_num
  have hseq0 : 5 < seqTime exec setup [0] := by
    simp only [seqTime_singleton, exec, setup]; norm_num
  have hinf0 : IsScheduleInfeasibleSet exec setup 5 {0} := by
    intro L hnd hmem
    have hL := list_singleton_eq hnd hmem
    subst hL
    exact hseq0
  have hiis0 : IsScheduleIIS exec setup 5 {0} := by
    refine ⟨⟨0, Finset.mem_singleton_self 0⟩, hinf0, fun S' hS' hne ↦ ?_⟩
    exfalso
    have hcard : S'.card < 1 := by simpa using Finset.card_lt_card hS'
    have := hne.card_pos
    omega
  have hnotMemJS0 : ({0} : Finset (Fin 2)) ∉ iisDDJS S₀ exec setup 5 := by
    rw [heq_set, Finset.mem_singleton]
    exact hne0
  have hnotMemLJ0 : ({0} : Finset (Fin 2)) ∉ iisDDLJ S₀ exec setup 5 := by
    rw [heq_lj, Finset.mem_singleton]
    exact hne0
  have hnotIIS : ¬ IsScheduleIIS exec setup 5 S₀ := by
    intro hIIS
    have hsub : ({0} : Finset (Fin 2)) ⊂ S₀ :=
      ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne0⟩
    exact hIIS.2.2 {0} hsub ⟨0, Finset.mem_singleton_self 0⟩ hinf0
  refine ⟨hexec, hsetup, htri, hret, hpref0, hseq0, hiis0, hnotMemJS0, hnotMemLJ0,
    hmem_S₀, heq_set, heq_lj, hnotIIS, hinf0, fun P hPexec hPsetup hPavail ↦ ?_⟩
  exact P.isValidScheduleCut_of_mem_iisDDJS
    (fun j ↦ by rw [hPexec]; exact hexec j)
    (fun j k ↦ by rw [hPsetup]; exact hsetup j k)
    (by rw [hPexec, hPsetup]; exact htri)
    (fun a b ↦ by rw [hPexec, hPsetup]; exact hret a b)
    (by rw [hPexec, hPsetup, hPavail]; exact hmem_S₀)

private lemma list_pair_cases {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) {L : List α}
    (hnd : L.Nodup) (hmem : ∀ j : α, j ∈ L ↔ j ∈ ({a, b} : Finset α)) :
    L = [a, b] ∨ L = [b, a] := by
  have hto : L.toFinset = {a, b} := by ext j; simp [hmem j]
  have hlen : L.length = 2 := by
    rw [← List.toFinset_card_of_nodup hnd, hto, Finset.card_pair hab]
  rcases L with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
  · simp at hlen
  · simp at hlen
  · have hx : x ∈ ({a, b} : Finset α) := (hmem x).mp List.mem_cons_self
    have hy : y ∈ ({a, b} : Finset α) :=
      (hmem y).mp (List.mem_cons_of_mem x List.mem_cons_self)
    have hxy : x ≠ y := fun h ↦ by subst h; simp at hnd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hxy rfl).elim
  · simp at hlen

private lemma fin3_univ_perm {L : List (Fin 3)} (hnd : L.Nodup)
    (hmem : ∀ j : Fin 3, j ∈ L ↔ j ∈ (Finset.univ : Finset (Fin 3))) :
    L.Perm [0, 1, 2] := by
  have hnd' : ([0, 1, 2] : List (Fin 3)).Nodup := by decide
  refine (List.perm_ext_iff_of_nodup hnd hnd').mpr fun j ↦ ?_
  rw [hmem j]
  fin_cases j <;> simp

private lemma seqTime_fin3_const_setup (exec : Fin 3 → ℝ) (c : ℝ)
    {L : List (Fin 3)} (hnd : L.Nodup)
    (hmem : ∀ j : Fin 3, j ∈ L ↔ j ∈ (Finset.univ : Finset (Fin 3))) :
    seqTime exec (fun _ _ ↦ c) L = exec 0 + exec 1 + exec 2 + 3 * c := by
  have hperm := fin3_univ_perm hnd hmem
  have hlen : L.length = 3 := by simpa using hperm.length_eq
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hsum : exec a + exec b + exec d = exec 0 + exec 1 + exec 2 := by
      have hs := (hperm.map exec).sum_eq
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
      linarith
    simp only [seqTime_cons_cons, seqTime_singleton]
    linarith
  · simp at hlen

/-- Complete verification of the worked three-job IIS examples (`DD-LJ` and `DD-JS`): on
`J = Fin 3`, `T = 5`, `exec = ![2, 6, 3]`, and uniform setup `1`, verifies all layer-1 node costs
`(2, 6, 3)`, layer-2 minimum node costs `(9, 6, 10)`, layer-2 `DD-LJ` node distances on `{0, 2}`,
terminal cost `14`, `iisDDLJ = {{1}, {0, 2}}`, `iisDDJS = {{1}, {0, 2}}`, exact `IsScheduleIIS`
for every returned set, and validity of both master cuts. -/
theorem example_iis_fin3 :
    let S₀ : Finset (Fin 3) := Finset.univ
    let hk : 0 < S₀.card := by simp [S₀]
    let exec : Fin 3 → ℝ := ![2, 6, 3]
    let setup : Fin 3 → Option (Fin 3) → ℝ := fun _ _ ↦ 1
    let h01 : ({0, 1} : Finset (Fin 3)) ∈ (ddJSStagedDP S₀).reachableStates 2 (by simp [S₀]) :=
      (mem_reachableStates_ddJS_iff S₀ (by simp [S₀])).mpr ⟨Finset.subset_univ _, by decide⟩
    let h02 : ({0, 2} : Finset (Fin 3)) ∈ (ddJSStagedDP S₀).reachableStates 2 (by simp [S₀]) :=
      (mem_reachableStates_ddJS_iff S₀ (by simp [S₀])).mpr ⟨Finset.subset_univ _, by decide⟩
    let h12 : ({1, 2} : Finset (Fin 3)) ∈ (ddJSStagedDP S₀).reachableStates 2 (by simp [S₀]) :=
      (mem_reachableStates_ddJS_iff S₀ (by simp [S₀])).mpr ⟨Finset.subset_univ _, by decide⟩
    let h0 : ({0} : Finset (Fin 3)) ∈ (ddJSStagedDP S₀).reachableStates 1 (by simp [S₀]) :=
      (mem_reachableStates_ddJS_iff S₀ (by simp [S₀])).mpr ⟨Finset.subset_univ _, by decide⟩
    let h1 : ({1} : Finset (Fin 3)) ∈ (ddJSStagedDP S₀).reachableStates 1 (by simp [S₀]) :=
      (mem_reachableStates_ddJS_iff S₀ (by simp [S₀])).mpr ⟨Finset.subset_univ _, by decide⟩
    let h2 : ({2} : Finset (Fin 3)) ∈ (ddJSStagedDP S₀).reachableStates 1 (by simp [S₀]) :=
      (mem_reachableStates_ddJS_iff S₀ (by simp [S₀])).mpr ⟨Finset.subset_univ _, by decide⟩
    let h02_0 : (({0, 2}, some 0) : Finset (Fin 3) × Option (Fin 3)) ∈
        (ddLJStagedDP S₀).reachableStates 2 (by simp [S₀]) :=
      (mem_reachableStates_ddLJ_iff S₀ (by simp [S₀])).mpr
        ⟨Finset.subset_univ _, by decide, by simp⟩
    let h02_2 : (({0, 2}, some 2) : Finset (Fin 3) × Option (Fin 3)) ∈
        (ddLJStagedDP S₀).reachableStates 2 (by simp [S₀]) :=
      (mem_reachableStates_ddLJ_iff S₀ (by simp [S₀])).mpr
        ⟨Finset.subset_univ _, by decide, by simp⟩
    ddLJSetDist S₀ hk exec setup {0} = ((2 : ℝ) : WithTop ℝ) ∧
      ddLJSetDist S₀ hk exec setup {1} = ((6 : ℝ) : WithTop ℝ) ∧
      ddLJSetDist S₀ hk exec setup {2} = ((3 : ℝ) : WithTop ℝ) ∧
      ddLJSetDist S₀ hk exec setup {0, 1} = ((9 : ℝ) : WithTop ℝ) ∧
      ddLJSetDist S₀ hk exec setup {0, 2} = ((6 : ℝ) : WithTop ℝ) ∧
      ddLJSetDist S₀ hk exec setup {1, 2} = ((10 : ℝ) : WithTop ℝ) ∧
      ddLJSetDist S₀ hk exec setup S₀ = ((14 : ℝ) : WithTop ℝ) ∧
      (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, h02_0⟩) = ((6 : ℝ) : WithTop ℝ) ∧
      (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, h02_2⟩) = ((6 : ℝ) : WithTop ℝ) ∧
      ddJSNodeMinCost S₀ hk exec setup (.mid ⟨1, by simp [S₀]⟩ (by decide) ⟨{0}, h0⟩)
        (by simp [ddJS_def]) = 2 ∧
      ddJSNodeMinCost S₀ hk exec setup (.mid ⟨1, by simp [S₀]⟩ (by decide) ⟨{1}, h1⟩)
        (by simp [ddJS_def]) = 6 ∧
      ddJSNodeMinCost S₀ hk exec setup (.mid ⟨1, by simp [S₀]⟩ (by decide) ⟨{2}, h2⟩)
        (by simp [ddJS_def]) = 3 ∧
      ddJSNodeMinCost S₀ hk exec setup (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨{0, 1}, h01⟩)
        (by simp [ddJS_def]) = 9 ∧
      ddJSNodeMinCost S₀ hk exec setup (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨{0, 2}, h02⟩)
        (by simp [ddJS_def]) = 6 ∧
      ddJSNodeMinCost S₀ hk exec setup (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨{1, 2}, h12⟩)
        (by simp [ddJS_def]) = 10 ∧
      ddJSNodeMinCost S₀ hk exec setup .terminal
        (by rw [ddJS_def, StagedDP.topDownDD_layer_terminal, Fin.val_last]; exact hk) = 14 ∧
      iisDDLJ S₀ exec setup 5 = {{1}, {0, 2}} ∧
      iisDDJS S₀ exec setup 5 = {{1}, {0, 2}} ∧
      (∀ S ∈ iisDDJS S₀ exec setup 5, IsScheduleIIS exec setup 5 S) ∧
      ∀ (P : MachineSchedulingProblem (Fin 3) (Fin 1) (Fin 1)),
        P.execTime 0 = exec → P.setupTime 0 = setup → P.avail = 5 →
        ∀ S ∈ iisDDJS S₀ exec setup 5, P.IsValidScheduleCut 0 S := by
  intro S₀ hk exec setup h01 h02 h12 h0 h1 h2 h02_0 h02_2
  have hsingle : ∀ (a : Fin 3), minLayerSeqTime S₀ exec setup {a} = exec a := fun a ↦ by
    have hne : ({a} : Finset (Fin 3)) ≠ S₀ := fun heq ↦ by
      have := congrArg Finset.card heq; simp [S₀] at this
    refine le_antisymm ?_ ?_
    · rw [minLayerSeqTime_le_iff]
      exact ⟨[a], List.nodup_singleton a, fun j ↦ by simp, by simp [hne, seqPrefixTime_singleton]⟩
    · rw [le_minLayerSeqTime_iff]
      intro L hnd hmem
      have hL := list_singleton_eq hnd hmem
      subst hL; simp [hne, seqPrefixTime_singleton]
  have hpair : ∀ (a b : Fin 3), a ≠ b →
      minLayerSeqTime S₀ exec setup {a, b} = exec a + 1 + exec b := fun a b hab ↦ by
    have hne : ({a, b} : Finset (Fin 3)) ≠ S₀ := fun heq ↦ by
      have := congrArg Finset.card heq
      rw [Finset.card_pair hab] at this
      simp [S₀] at this
    refine le_antisymm ?_ ?_
    · rw [minLayerSeqTime_le_iff]
      refine ⟨[a, b], by simp [hab], fun j ↦ by simp, ?_⟩
      simp [hne, seqPrefixTime_cons_cons, seqPrefixTime_singleton, setup]
    · rw [le_minLayerSeqTime_iff]
      intro L hnd hmem
      simp only [hne, ↓reduceIte]
      rcases list_pair_cases hab hnd hmem with rfl | rfl <;>
        · simp only [seqPrefixTime_cons_cons, seqPrefixTime_singleton, setup]
          linarith
  have hm0 : minLayerSeqTime S₀ exec setup {0} = 2 := by
    rw [hsingle 0]; norm_num [exec]
  have hm1 : minLayerSeqTime S₀ exec setup {1} = 6 := by
    rw [hsingle 1]; norm_num [exec]
  have hm2 : minLayerSeqTime S₀ exec setup {2} = 3 := by
    rw [hsingle 2]; norm_num [exec]
  have hm01 : minLayerSeqTime S₀ exec setup {0, 1} = 9 := by
    rw [hpair 0 1 (by decide)]; norm_num [exec]
  have hm02 : minLayerSeqTime S₀ exec setup {0, 2} = 6 := by
    rw [hpair 0 2 (by decide)]; norm_num [exec]
  have hm12 : minLayerSeqTime S₀ exec setup {1, 2} = 10 := by
    rw [hpair 1 2 (by decide)]; norm_num [exec]
  have hmS₀ : minLayerSeqTime S₀ exec setup S₀ = 14 := by
    refine le_antisymm ?_ ?_
    · rw [minLayerSeqTime_le_iff]
      refine ⟨[0, 1, 2], by decide, fun j ↦ by fin_cases j <;> simp [S₀], ?_⟩
      simp only [↓reduceIte]
      rw [seqTime_fin3_const_setup exec 1 (by decide) (fun j ↦ by fin_cases j <;> simp)]
      norm_num [exec]
    · rw [le_minLayerSeqTime_iff]
      intro L hnd hmem
      simp only [↓reduceIte]
      rw [seqTime_fin3_const_setup exec 1 hnd hmem]
      norm_num [exec]
  have hlj02_0 : (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
      (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, h02_0⟩) = ((6 : ℝ) : WithTop ℝ) := by
    have hle : (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, h02_0⟩) ≤ ((6 : ℝ) : WithTop ℝ) := by
      rw [ddLJ_ddNodeDist_mid_le_iff]
      refine ⟨[2, 0], by simp, by decide, fun j ↦ by fin_cases j <;> simp, rfl, ?_⟩
      simp only [seqPrefixTime_cons_cons, seqPrefixTime_singleton, exec, setup]
      norm_num
    have hntop : (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, h02_0⟩) ≠ ⊤ := fun htop ↦ by
      rw [htop] at hle
      exact WithTop.coe_ne_top (top_le_iff.mp hle)
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hntop
    rw [← hv]
    congr 1
    refine le_antisymm ?_ ?_
    · rw [← WithTop.coe_le_coe, hv]; exact hle
    · have hvle : (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
          (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, h02_0⟩) ≤ (v : WithTop ℝ) := by rw [hv]
      rw [ddLJ_ddNodeDist_mid_le_iff] at hvle
      rcases hvle with ⟨L, _, hLnd, hLmem, _, hLle⟩
      rcases list_pair_cases (a := (0 : Fin 3)) (b := 2) (by decide) hLnd hLmem with rfl | rfl <;>
        · simp only [seqPrefixTime_cons_cons, seqPrefixTime_singleton, exec, setup] at hLle
          norm_num at hLle
          linarith
  have hlj02_2 : (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
      (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, h02_2⟩) = ((6 : ℝ) : WithTop ℝ) := by
    have hle : (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, h02_2⟩) ≤ ((6 : ℝ) : WithTop ℝ) := by
      rw [ddLJ_ddNodeDist_mid_le_iff]
      refine ⟨[0, 2], by simp, by decide, fun j ↦ by fin_cases j <;> simp, rfl, ?_⟩
      simp only [seqPrefixTime_cons_cons, seqPrefixTime_singleton, exec, setup]
      norm_num
    have hntop : (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, h02_2⟩) ≠ ⊤ := fun htop ↦ by
      rw [htop] at hle
      exact WithTop.coe_ne_top (top_le_iff.mp hle)
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hntop
    rw [← hv]
    congr 1
    refine le_antisymm ?_ ?_
    · rw [← WithTop.coe_le_coe, hv]; exact hle
    · have hvle : (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
          (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, h02_2⟩) ≤ (v : WithTop ℝ) := by rw [hv]
      rw [ddLJ_ddNodeDist_mid_le_iff] at hvle
      rcases hvle with ⟨L, _, hLnd, hLmem, _, hLle⟩
      rcases list_pair_cases (a := (0 : Fin 3)) (b := 2) (by decide) hLnd hLmem with rfl | rfl <;>
        · simp only [seqPrefixTime_cons_cons, seqPrefixTime_singleton, exec, setup] at hLle
          norm_num at hLle
          linarith
  have heq_js : iisDDJS S₀ exec setup 5 = {{1}, {0, 2}} := by
    ext S
    rw [mem_iisDDJS_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hne, hmin, hsubmin⟩
      by_cases hm0' : (0 : Fin 3) ∈ S <;> by_cases hm1' : (1 : Fin 3) ∈ S <;>
        by_cases hm2' : (2 : Fin 3) ∈ S
      · exfalso
        have hsub : ({1} : Finset (Fin 3)) ⊂ S := by
          refine ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hm1', ?_⟩
          intro heq; rw [← heq] at hm0'; simp at hm0'
        have := hsubmin {1} hsub ⟨1, Finset.mem_singleton_self 1⟩
        linarith [hm1]
      · exfalso
        have hsub : ({1} : Finset (Fin 3)) ⊂ S := by
          refine ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hm1', ?_⟩
          intro heq; rw [← heq] at hm0'; simp at hm0'
        have := hsubmin {1} hsub ⟨1, Finset.mem_singleton_self 1⟩
        linarith [hm1]
      · right; ext j; fin_cases j <;> simp [hm0', hm1', hm2']
      · exfalso
        have hS : S = {0} := by ext j; fin_cases j <;> simp [hm0', hm1', hm2']
        subst hS; linarith [hm0]
      · exfalso
        have hsub : ({1} : Finset (Fin 3)) ⊂ S := by
          refine ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hm1', ?_⟩
          intro heq; rw [← heq] at hm2'; simp at hm2'
        have := hsubmin {1} hsub ⟨1, Finset.mem_singleton_self 1⟩
        linarith [hm1]
      · left; ext j; fin_cases j <;> simp [hm0', hm1', hm2']
      · exfalso
        have hS : S = {2} := by ext j; fin_cases j <;> simp [hm0', hm1', hm2']
        subst hS; linarith [hm2]
      · exfalso
        obtain ⟨j, hj⟩ := hne
        fin_cases j <;> exact absurd hj (by assumption)
    · rintro (rfl | rfl)
      · refine ⟨Finset.subset_univ _, ⟨1, Finset.mem_singleton_self 1⟩, ?_, fun S' hS' hne ↦ ?_⟩
        · rw [hm1]; norm_num
        · exfalso
          have hcard : S'.card < 1 := by simpa using Finset.card_lt_card hS'
          have := hne.card_pos; omega
      · refine ⟨Finset.subset_univ _, ⟨0, by simp⟩, ?_, fun S' hS' hne ↦ ?_⟩
        · rw [hm02]; norm_num
        · have hcard : S'.card < 2 := by
            have := Finset.card_lt_card hS'
            have h2c : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
            omega
          have hcard1 : S'.card = 1 := by have := hne.card_pos; omega
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
          have ha02 : a ∈ ({0, 2} : Finset (Fin 3)) :=
            hS'.1 (ha ▸ Finset.mem_singleton_self a)
          subst ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha02
          rcases ha02 with rfl | rfl
          · rw [hm0]; norm_num
          · rw [hm2]; norm_num
  have hiis : ∀ S ∈ iisDDJS S₀ exec setup 5, IsScheduleIIS exec setup 5 S := by
    intro S hS
    rw [heq_js, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · refine ⟨⟨1, Finset.mem_singleton_self 1⟩, fun L hnd hmem ↦ ?_, fun S' hS' hne ↦ ?_⟩
      · have hL := list_singleton_eq hnd hmem
        subst hL; simp only [seqTime_singleton, exec, setup]; norm_num
      · exfalso
        have hcard : S'.card < 1 := by simpa using Finset.card_lt_card hS'
        have := hne.card_pos; omega
    · refine ⟨⟨0, by simp⟩, fun L hnd hmem ↦ ?_, fun S' hS' hne ↦ ?_⟩
      · rcases list_pair_cases (a := (0 : Fin 3)) (b := 2) (by decide) hnd hmem with rfl | rfl <;>
          · simp only [seqTime_cons_cons, seqTime_singleton, exec, setup]; norm_num
      · rw [not_isScheduleInfeasibleSet_iff]
        have hcard : S'.card < 2 := by
          have := Finset.card_lt_card hS'
          have h2c : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
          omega
        have hcard1 : S'.card = 1 := by have := hne.card_pos; omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
        have ha02 : a ∈ ({0, 2} : Finset (Fin 3)) := hS'.1 (ha ▸ Finset.mem_singleton_self a)
        subst ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha02
        rcases ha02 with rfl | rfl
        · refine ⟨[0], List.nodup_singleton 0, fun j ↦ by simp, ?_⟩
          simp only [seqTime_singleton, exec, setup]; norm_num
        · refine ⟨[2], List.nodup_singleton 2, fun j ↦ by simp, ?_⟩
          simp only [seqTime_singleton, exec, setup]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hlj02_0, hlj02_2, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    (iisDDLJ_eq_iisDDJS _ _ _ _).trans heq_js, heq_js, hiis, fun P hPe hPs hPa S hS ↦ ?_⟩
  · rw [ddLJSetDist_eq_minLayerSeqTime _ _ _ _ (Finset.subset_univ _) (by simp), hm0]
  · rw [ddLJSetDist_eq_minLayerSeqTime _ _ _ _ (Finset.subset_univ _) (by simp), hm1]
  · rw [ddLJSetDist_eq_minLayerSeqTime _ _ _ _ (Finset.subset_univ _) (by simp), hm2]
  · rw [ddLJSetDist_eq_minLayerSeqTime _ _ _ _ (Finset.subset_univ _) (by simp), hm01]
  · rw [ddLJSetDist_eq_minLayerSeqTime _ _ _ _ (Finset.subset_univ _) (by simp), hm02]
  · rw [ddLJSetDist_eq_minLayerSeqTime _ _ _ _ (Finset.subset_univ _) (by simp), hm12]
  · rw [ddLJSetDist_eq_minLayerSeqTime _ _ _ _ Finset.Subset.rfl ⟨0, Finset.mem_univ 0⟩, hmS₀]
  · rw [ddJSNodeMinCost_eq_minLayerSeqTime, ddJSNodeJobSet_mid, hm0]
  · rw [ddJSNodeMinCost_eq_minLayerSeqTime, ddJSNodeJobSet_mid, hm1]
  · rw [ddJSNodeMinCost_eq_minLayerSeqTime, ddJSNodeJobSet_mid, hm2]
  · rw [ddJSNodeMinCost_eq_minLayerSeqTime, ddJSNodeJobSet_mid, hm01]
  · rw [ddJSNodeMinCost_eq_minLayerSeqTime, ddJSNodeJobSet_mid, hm02]
  · rw [ddJSNodeMinCost_eq_minLayerSeqTime, ddJSNodeJobSet_mid, hm12]
  · rw [ddJSNodeMinCost_eq_minLayerSeqTime, ddJSNodeJobSet_terminal, hmS₀]
  · exact P.isValidScheduleCut_of_mem_iisDDJS
      (fun j ↦ by rw [hPe]; fin_cases j <;> norm_num [exec])
      (fun j k ↦ by rw [hPs]; norm_num [setup])
      (fun a b c ↦ by rw [hPe, hPs]; fin_cases b <;> norm_num [exec, setup])
      (fun a b ↦ by rw [hPe, hPs]; fin_cases b <;> norm_num [exec, setup])
      (by rw [hPe, hPs, hPa]; exact hS)

/-- Concrete `MachineSchedulingProblem` instance witnessing joint satisfiability of all standing
assumptions in the positive-return two-job counterexample, together with both an infeasible
master-feasible candidate `(xhat, z)` cut off by `iisDDLJ` / `iisDDJS` and a master- and
sequence-feasible pair `(x, z)` with `z 0 = 1`. -/
theorem counterexample_pos_return_problem_instance :
    let exec : Fin 2 → ℝ := ![3, 3]
    let setup : Fin 2 → Option (Fin 2) → ℝ := fun _ k ↦ match k with
      | none => 3
      | some _ => 1
    let P : MachineSchedulingProblem (Fin 2) (Fin 1) (Fin 1) :=
      { utility := fun _ ↦ 1, execTime := fun _ ↦ exec, setupTime := fun _ ↦ setup,
        avail := 5, capB := 2, risk := 1 / 2, prob := fun _ ↦ 1, bigM := 20 }
    0 < P.risk ∧ P.risk < 1 ∧
      P.IsMasterPairFeasible (fun _ _ ↦ 1) (fun _ ↦ 1) ∧
      ¬ P.IsMachineSeqFeasible 0 (fun _ _ ↦ 1) 0 ∧
      P.IsMasterPairFeasible (fun _ _ ↦ 0) (fun _ ↦ 1) ∧
      (∀ m : Fin 1, P.IsMachineSeqFeasible 0 (fun _ _ ↦ 0) m) ∧
      IsScheduleIIS (P.execTime 0) (P.setupTime 0) P.avail {0} ∧
      iisDDLJ Finset.univ (P.execTime 0) (P.setupTime 0) P.avail = {Finset.univ} ∧
      P.IsValidScheduleCut 0 Finset.univ := by
  intro exec setup P
  have hce := counterexample_iisDDJS_not_iis_of_pos_return
  dsimp only at hce
  refine ⟨by norm_num [P], by norm_num [P], ?_, ?_, ?_, ?_, hce.2.2.2.2.2.2.1,
    hce.2.2.2.2.2.2.2.2.2.2.2.1, hce.2.2.2.2.2.2.2.2.2.2.2.2.2.2 P rfl rfl rfl⟩
  · exact ⟨⟨fun _ _ ↦ isBinary_one, fun _ ↦ by simp, fun _ ↦ by simp [P]⟩,
      fun _ ↦ isBinary_one, by norm_num [P]⟩
  · rintro ⟨L, hnd, hmem, hle⟩
    have hcov : ∀ j : Fin 2, j ∈ L ↔ j ∈ (Finset.univ : Finset (Fin 2)) := fun j ↦ by
      simp [hmem j]
    rcases list_fin2_univ_cases hnd hcov with rfl | rfl <;>
      · simp only [P, seqTime_cons_cons, seqTime_singleton, exec, setup] at hle
        norm_num at hle
  · exact ⟨⟨fun _ _ ↦ isBinary_zero, fun _ ↦ by simp, fun _ ↦ by simp [P]⟩,
      fun _ ↦ isBinary_one, by norm_num [P]⟩
  · intro _
    exact ⟨[], List.nodup_nil, fun j ↦ by simp, by norm_num [P, seqTime_nil]⟩

private lemma ddLJ_ddNodeDist_singleton_fin3_eq (exec : Fin 3 → ℝ)
    (setup : Fin 3 → Option (Fin 3) → ℝ) (a : Fin 3)
    (ha : (({a}, some a) : Finset (Fin 3) × Option (Fin 3)) ∈
      (ddLJStagedDP (Finset.univ : Finset (Fin 3))).reachableStates 1 (by simp)) :
    (ddLJ (Finset.univ : Finset (Fin 3)) (by simp)).ddNodeDist
      (ddLJArcCost (Finset.univ : Finset (Fin 3)) exec setup)
      (.mid ⟨1, by simp⟩ (by decide) ⟨({a}, some a), ha⟩) = (exec a : WithTop ℝ) := by
  set n : TopDownNode (ddLJStagedDP (Finset.univ : Finset (Fin 3))) :=
    .mid ⟨1, by simp⟩ (by decide) ⟨({a}, some a), ha⟩
  have hle : (ddLJ (Finset.univ : Finset (Fin 3)) (by simp)).ddNodeDist
      (ddLJArcCost (Finset.univ : Finset (Fin 3)) exec setup) n ≤ (exec a : WithTop ℝ) := by
    rw [ddLJ_ddNodeDist_mid_le_iff]
    exact ⟨[a], by simp, List.nodup_singleton a, fun j ↦ by simp, rfl,
      by simp [seqPrefixTime_singleton]⟩
  have hntop : (ddLJ (Finset.univ : Finset (Fin 3)) (by simp)).ddNodeDist
      (ddLJArcCost (Finset.univ : Finset (Fin 3)) exec setup) n ≠ ⊤ := fun htop ↦ by
    rw [htop] at hle
    exact WithTop.coe_ne_top (top_le_iff.mp hle)
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hntop
  rw [← hv]
  congr 1
  refine le_antisymm (by rw [← WithTop.coe_le_coe, hv]; exact hle) ?_
  have hvle : (ddLJ (Finset.univ : Finset (Fin 3)) (by simp)).ddNodeDist
      (ddLJArcCost (Finset.univ : Finset (Fin 3)) exec setup) n ≤ (v : WithTop ℝ) := by rw [hv]
  rw [ddLJ_ddNodeDist_mid_le_iff] at hvle
  rcases hvle with ⟨L, _, hLnd, hLmem, _, hLle⟩
  have hL := list_singleton_eq hLnd hLmem
  subst hL
  simpa [seqPrefixTime_singleton] using hLle

private lemma ddLJ_ddNodeDist_pair_fin3_eq (exec : Fin 3 → ℝ) (a b : Fin 3) (hab : a ≠ b)
    (hab_r : (({a, b}, some b) : Finset (Fin 3) × Option (Fin 3)) ∈
      (ddLJStagedDP (Finset.univ : Finset (Fin 3))).reachableStates 2 (by simp)) :
    (ddLJ (Finset.univ : Finset (Fin 3)) (by simp)).ddNodeDist
      (ddLJArcCost (Finset.univ : Finset (Fin 3)) exec (fun _ _ ↦ 1))
      (.mid ⟨2, by simp⟩ (by decide) ⟨({a, b}, some b), hab_r⟩) =
      ((exec a + 1 + exec b : ℝ) : WithTop ℝ) := by
  set n : TopDownNode (ddLJStagedDP (Finset.univ : Finset (Fin 3))) :=
    .mid ⟨2, by simp⟩ (by decide) ⟨({a, b}, some b), hab_r⟩
  have hle : (ddLJ (Finset.univ : Finset (Fin 3)) (by simp)).ddNodeDist
      (ddLJArcCost (Finset.univ : Finset (Fin 3)) exec (fun _ _ ↦ 1)) n ≤
      ((exec a + 1 + exec b : ℝ) : WithTop ℝ) := by
    rw [ddLJ_ddNodeDist_mid_le_iff]
    refine ⟨[a, b], by simp, by simp [hab], fun j ↦ by simp, rfl, ?_⟩
    simp [seqPrefixTime_cons_cons, seqPrefixTime_singleton]
  have hntop : (ddLJ (Finset.univ : Finset (Fin 3)) (by simp)).ddNodeDist
      (ddLJArcCost (Finset.univ : Finset (Fin 3)) exec (fun _ _ ↦ 1)) n ≠ ⊤ := fun htop ↦ by
    rw [htop] at hle
    exact WithTop.coe_ne_top (top_le_iff.mp hle)
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hntop
  rw [← hv]
  congr 1
  refine le_antisymm (by rw [← WithTop.coe_le_coe, hv]; exact hle) ?_
  have hvle : (ddLJ (Finset.univ : Finset (Fin 3)) (by simp)).ddNodeDist
      (ddLJArcCost (Finset.univ : Finset (Fin 3)) exec (fun _ _ ↦ 1)) n ≤ (v : WithTop ℝ) := by
    rw [hv]
  rw [ddLJ_ddNodeDist_mid_le_iff] at hvle
  rcases hvle with ⟨L, _, hLnd, hLmem, _, hLle⟩
  rcases list_pair_cases hab hLnd hLmem with rfl | rfl <;>
    · simp only [seqPrefixTime_cons_cons, seqPrefixTime_singleton] at hLle
      linarith

/-- Complete node-by-node `DD-LJ` shortest-path distance verification for the worked three-job IIS
example (`exec = ![2, 6, 3]`, uniform setup `1`): verifies all three layer-1 node distances
`(2, 6, 3)`, all six layer-2 node distances `(9, 6, 9, 10, 6, 10)`, and the terminal node distance
`14`. -/
theorem example_iis_fin3_ddLJ_all_nodes :
    let S₀ : Finset (Fin 3) := Finset.univ
    let hk : 0 < S₀.card := by simp [S₀]
    let exec : Fin 3 → ℝ := ![2, 6, 3]
    let setup : Fin 3 → Option (Fin 3) → ℝ := fun _ _ ↦ 1
    let hn2 : (({0}, some 0) : Finset (Fin 3) × Option (Fin 3)) ∈
        (ddLJStagedDP S₀).reachableStates 1 (by simp [S₀]) :=
      (mem_reachableStates_ddLJ_iff S₀ (by simp [S₀])).mpr
        ⟨Finset.subset_univ _, by decide, by simp⟩
    let hn3 : (({1}, some 1) : Finset (Fin 3) × Option (Fin 3)) ∈
        (ddLJStagedDP S₀).reachableStates 1 (by simp [S₀]) :=
      (mem_reachableStates_ddLJ_iff S₀ (by simp [S₀])).mpr
        ⟨Finset.subset_univ _, by decide, by simp⟩
    let hn4 : (({2}, some 2) : Finset (Fin 3) × Option (Fin 3)) ∈
        (ddLJStagedDP S₀).reachableStates 1 (by simp [S₀]) :=
      (mem_reachableStates_ddLJ_iff S₀ (by simp [S₀])).mpr
        ⟨Finset.subset_univ _, by decide, by simp⟩
    let hn5 : (({0, 1}, some 1) : Finset (Fin 3) × Option (Fin 3)) ∈
        (ddLJStagedDP S₀).reachableStates 2 (by simp [S₀]) :=
      (mem_reachableStates_ddLJ_iff S₀ (by simp [S₀])).mpr
        ⟨Finset.subset_univ _, by decide, by simp⟩
    let hn6 : (({0, 2}, some 2) : Finset (Fin 3) × Option (Fin 3)) ∈
        (ddLJStagedDP S₀).reachableStates 2 (by simp [S₀]) :=
      (mem_reachableStates_ddLJ_iff S₀ (by simp [S₀])).mpr
        ⟨Finset.subset_univ _, by decide, by simp⟩
    let hn7 : (({1, 0}, some 0) : Finset (Fin 3) × Option (Fin 3)) ∈
        (ddLJStagedDP S₀).reachableStates 2 (by simp [S₀]) :=
      (mem_reachableStates_ddLJ_iff S₀ (by simp [S₀])).mpr
        ⟨Finset.subset_univ _, by decide, by simp⟩
    let hn8 : (({1, 2}, some 2) : Finset (Fin 3) × Option (Fin 3)) ∈
        (ddLJStagedDP S₀).reachableStates 2 (by simp [S₀]) :=
      (mem_reachableStates_ddLJ_iff S₀ (by simp [S₀])).mpr
        ⟨Finset.subset_univ _, by decide, by simp⟩
    let hn9 : (({2, 0}, some 0) : Finset (Fin 3) × Option (Fin 3)) ∈
        (ddLJStagedDP S₀).reachableStates 2 (by simp [S₀]) :=
      (mem_reachableStates_ddLJ_iff S₀ (by simp [S₀])).mpr
        ⟨Finset.subset_univ _, by decide, by simp⟩
    let hn10 : (({2, 1}, some 1) : Finset (Fin 3) × Option (Fin 3)) ∈
        (ddLJStagedDP S₀).reachableStates 2 (by simp [S₀]) :=
      (mem_reachableStates_ddLJ_iff S₀ (by simp [S₀])).mpr
        ⟨Finset.subset_univ _, by decide, by simp⟩
    (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨1, by simp [S₀]⟩ (by decide) ⟨_, hn2⟩) = ((2 : ℝ) : WithTop ℝ) ∧
      (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨1, by simp [S₀]⟩ (by decide) ⟨_, hn3⟩) = ((6 : ℝ) : WithTop ℝ) ∧
      (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨1, by simp [S₀]⟩ (by decide) ⟨_, hn4⟩) = ((3 : ℝ) : WithTop ℝ) ∧
      (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, hn5⟩) = ((9 : ℝ) : WithTop ℝ) ∧
      (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, hn6⟩) = ((6 : ℝ) : WithTop ℝ) ∧
      (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, hn7⟩) = ((9 : ℝ) : WithTop ℝ) ∧
      (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, hn8⟩) = ((10 : ℝ) : WithTop ℝ) ∧
      (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, hn9⟩) = ((6 : ℝ) : WithTop ℝ) ∧
      (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)
        (.mid ⟨2, by simp [S₀]⟩ (by decide) ⟨_, hn10⟩) = ((10 : ℝ) : WithTop ℝ) ∧
      (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup) .terminal = ((14 : ℝ) : WithTop ℝ) := by
  intro S₀ hk exec setup hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ddLJ_ddNodeDist_singleton_fin3_eq exec setup 0 hn2]; norm_num [exec]
  · rw [ddLJ_ddNodeDist_singleton_fin3_eq exec setup 1 hn3]; norm_num [exec]
  · rw [ddLJ_ddNodeDist_singleton_fin3_eq exec setup 2 hn4]; norm_num [exec]
  · rw [ddLJ_ddNodeDist_pair_fin3_eq exec 0 1 (by decide) hn5]; norm_num [exec]
  · rw [ddLJ_ddNodeDist_pair_fin3_eq exec 0 2 (by decide) hn6]; norm_num [exec]
  · rw [ddLJ_ddNodeDist_pair_fin3_eq exec 1 0 (by decide) hn7]; norm_num [exec]
  · rw [ddLJ_ddNodeDist_pair_fin3_eq exec 1 2 (by decide) hn8]; norm_num [exec]
  · rw [ddLJ_ddNodeDist_pair_fin3_eq exec 2 0 (by decide) hn9]; norm_num [exec]
  · rw [ddLJ_ddNodeDist_pair_fin3_eq exec 2 1 (by decide) hn10]; norm_num [exec]
  · have hex := example_iis_fin3
    dsimp only at hex
    have hset : ddLJSetDist S₀ hk exec setup S₀ = ((14 : ℝ) : WithTop ℝ) :=
      hex.2.2.2.2.2.2.1
    have hnodes : ddLJNodesOfJobSet S₀ hk S₀ = {.terminal} := by
      ext n
      rw [mem_ddLJNodesOfJobSet_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hnpos, hnset⟩
        cases n with
        | root =>
          rw [ddLJ_def, StagedDP.topDownDD_layer_root, Fin.val_zero] at hnpos
          omega
        | mid l _ s =>
          exfalso
          have hs := (mem_reachableStates_ddLJ_iff S₀ l.isLt.le).mp s.2
          rw [ddLJNodeJobSet_mid] at hnset
          have hcard : S₀.card = l.val := (congrArg Finset.card hnset).symm.trans hs.2.1
          exact l.isLt.ne hcard.symm
        | terminal => rfl
      · rintro rfl
        refine ⟨?_, ddLJNodeJobSet_terminal S₀⟩
        rw [ddLJ_def, StagedDP.topDownDD_layer_terminal, Fin.val_last]
        exact hk
    rw [ddLJSetDist_def] at hset
    have hne : (ddLJNodesOfJobSet S₀ hk S₀).Nonempty := ⟨.terminal, by rw [hnodes]; simp⟩
    simp only [hne, ↓reduceDIte] at hset
    have hinf : (ddLJNodesOfJobSet S₀ hk S₀).inf' hne
        ((ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup)) =
        (ddLJ S₀ hk).ddNodeDist (ddLJArcCost S₀ exec setup) .terminal := by
      simp [hnodes]
    rwa [← hinf]

end CounterexampleAndExamples

end Papers.arxiv_2504_20889

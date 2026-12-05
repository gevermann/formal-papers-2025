module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Vroon, Hans L. Bodlaender, "On Stable
   Cutsets in General and Minimum Degree Constrained Graphs", arXiv:2510.09432v1,
   https://arxiv.org/abs/2510.09432v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.Problems.Coloring
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Combinatorics.SimpleGraph.StableCutset

import CslibFrontier.Computability.Complexity.FineGrained.CountingNativeEndpoint
import CslibFrontier.Computability.Complexity.FineGrained.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Modelling the Stable Cutset Problem as an Annotation Problem and `(3, 2)`-CSP

This module formalizes Section 2 and Section 3 of Vroon and Bodlaender (`arXiv:2510.09432`),
together with the shared graph and multi-tape Turing-machine complexity carriers used across
Sections 4–7:

* Label alphabet `SCSLabel = {A, B, S}`, vertex annotations `Annotation V`, valid annotated stable
  cutset labellings `IsValidSCSLabelling` / `HasAnnotatedSCS`, and equivalence with
  `PaperLib.SimpleGraph.HasStableCutset` on connected graphs.
* **Lemma 1** (`lem:annGraphRules`, `annotationandcsp.tex:23-30`): singleton-neighbor pruning rules
  and fixed-point saturation `applyRules` with full soundness and closure guarantees.
* **Lemma 2** (`annotationandcsp.tex:39-41`): any vertex `v` with `p v = ∅` rules out a stable
  cutset in the annotated graph.
* **Section 3.2 & Theorem 3** (`annotationandcsp.tex:50-64`): `(a, 2)`-CSP and `(3, 2)`-CSP
  formulation `BinaryCSP` / `annotationTo32CSP`, linear-many (`(n - 1) + (n - 2)`) seeded
  `(3, 2)`-CSP equivalence `hasStableCutset_iff_exists_seeded_32CSP`, concrete `2n * 1.3645^n`
  CSP work bound `scs_32csp_work_bound`, and native multi-tape Turing-machine exponential-time
  decidability `decidableInExpTime_StableCutset_13645` (`O*(1.3645^n)`).
* **Lemma 4** (`lem:decreaseValuesBE`, `annotationandcsp.tex:77-79`): Beigel–Eppstein variable
  elimination `BinaryCSP.eliminateVar` removing any variable with at most two allowed values from an
  `(a, 2)`-CSP while preserving satisfiability and domain size bound `a`, plus iterated elimination
  `BinaryCSP.eliminateLeTwoVars`.
-/

public section

namespace Papers.arxiv_2510_09432

open PaperLib
open Cslib.Logic.PL Turing.MultiTapeTM

/-! ## Section 3.1: Annotation Model and Propagation Rules -/

/-- The three vertex labels `L = {A, B, S}` used to model a stable cutset: separated shores `A`
and `B`, and stable cutset `S`. -/
inductive SCSLabel : Type
  | A
  | B
  | S
  deriving DecidableEq, Repr, Inhabited

instance instFintypeSCSLabel : Fintype SCSLabel where
  elems := {.A, .B, .S}
  complete x := by cases x <;> simp

@[simp]
theorem card_scsLabel : Fintype.card SCSLabel = 3 := rfl

/-- Compatibility of two labels across an edge (`annotationandcsp.tex:16`): no edge joins `A` and
`B` (in either order) or joins `S` and `S`. -/
@[expose] def SCSLabel.compatible : SCSLabel → SCSLabel → Bool
  | .A, .B => false
  | .B, .A => false
  | .S, .S => false
  | _, _ => true

/-- Swapping shores `A` and `B` while fixing `S`. -/
@[expose] def SCSLabel.swapAB : SCSLabel → SCSLabel
  | .A => .B
  | .B => .A
  | .S => .S

@[simp]
theorem SCSLabel.swapAB_swapAB (c : SCSLabel) : c.swapAB.swapAB = c := by
  cases c <;> rfl

theorem SCSLabel.compatible_comm (c₁ c₂ : SCSLabel) :
    c₁.compatible c₂ = c₂.compatible c₁ := by
  cases c₁ <;> cases c₂ <;> rfl

theorem SCSLabel.compatible_swapAB (c₁ c₂ : SCSLabel) :
    c₁.swapAB.compatible c₂.swapAB = c₁.compatible c₂ := by
  cases c₁ <;> cases c₂ <;> rfl

theorem SCSLabel.compatible_eq_true_iff (c₁ c₂ : SCSLabel) :
    c₁.compatible c₂ = true ↔
      ¬ ((c₁ = .A ∧ c₂ = .B) ∨ (c₁ = .B ∧ c₂ = .A) ∨ (c₁ = .S ∧ c₂ = .S)) := by
  cases c₁ <;> cases c₂ <;> decide

@[simp] theorem SCSLabel.compatible_A_A : compatible .A .A = true := rfl
@[simp] theorem SCSLabel.compatible_A_B : compatible .A .B = false := rfl
@[simp] theorem SCSLabel.compatible_A_S : compatible .A .S = true := rfl
@[simp] theorem SCSLabel.compatible_B_A : compatible .B .A = false := rfl
@[simp] theorem SCSLabel.compatible_B_B : compatible .B .B = true := rfl
@[simp] theorem SCSLabel.compatible_B_S : compatible .B .S = true := rfl
@[simp] theorem SCSLabel.compatible_S_A : compatible .S .A = true := rfl
@[simp] theorem SCSLabel.compatible_S_B : compatible .S .B = true := rfl
@[simp] theorem SCSLabel.compatible_S_S : compatible .S .S = false := rfl

/-- An annotation on vertex type `V` assigns to each vertex the set of labels still possible. -/
abbrev Annotation (V : Type*) : Type _ := V → Finset SCSLabel

/-- Initial full annotation `p(v) = {A, B, S}` for every vertex `v`. -/
def fullAnnotation {V : Type*} : Annotation V := fun _ ↦ Finset.univ

@[simp]
theorem mem_fullAnnotation {V : Type*} (v : V) (c : SCSLabel) :
    c ∈ fullAnnotation v :=
  Finset.mem_univ c

@[simp]
theorem card_fullAnnotation {V : Type*} (v : V) :
    (fullAnnotation v).card = 3 := by
  unfold fullAnnotation; rfl

/-- A vertex labelling `ℓ : V → SCSLabel` is a valid stable-cutset labelling of the annotated graph
`(G, p)` (`annotationandcsp.tex:14-20`) if `ℓ v ∈ p v` for every vertex, adjacent vertices receive
compatible labels, and each of `A`, `B`, `S` appears on at least one vertex. -/
structure IsValidSCSLabelling {V : Type*} (G : _root_.SimpleGraph V) (p : Annotation V)
    (ℓ : V → SCSLabel) : Prop where
  mem_possible : ∀ v : V, ℓ v ∈ p v
  adj_compatible : ∀ {u v : V}, G.Adj u v → (ℓ u).compatible (ℓ v) = true
  exists_A : ∃ v : V, ℓ v = .A
  exists_B : ∃ v : V, ℓ v = .B
  exists_S : ∃ v : V, ℓ v = .S

/-- An annotated graph `(G, p)` admits a stable cutset if it has a valid SCS labelling. -/
@[expose] def HasAnnotatedSCS {V : Type*} (G : _root_.SimpleGraph V) (p : Annotation V) : Prop :=
  ∃ ℓ : V → SCSLabel, IsValidSCSLabelling G p ℓ

/-- Relaxed SCS labelling requiring `A` and `B` nonemptiness (allowing `S = ∅` on already
disconnected graphs), characterizing `PaperLib.SimpleGraph.HasStableCutset` on all graphs. -/
structure IsRelaxedSCSLabelling {V : Type*} (G : _root_.SimpleGraph V) (p : Annotation V)
    (ℓ : V → SCSLabel) : Prop where
  mem_possible : ∀ v : V, ℓ v ∈ p v
  adj_compatible : ∀ {u v : V}, G.Adj u v → (ℓ u).compatible (ℓ v) = true
  exists_A : ∃ v : V, ℓ v = .A
  exists_B : ∃ v : V, ℓ v = .B

/-- Every valid SCS labelling induces a genuine stable cutset `{v | ℓ v = .S}` of `G`. -/
theorem IsValidSCSLabelling.isStableCutset {V : Type*} {G : _root_.SimpleGraph V}
    {p : Annotation V} {ℓ : V → SCSLabel} (h : IsValidSCSLabelling G p ℓ) :
    PaperLib.SimpleGraph.IsStableCutset G {v : V | ℓ v = .S} := by
  rw [PaperLib.SimpleGraph.isStableCutset_iff_exists_separation]
  refine ⟨?_, {v | ℓ v = .A}, {v | ℓ v = .B}, h.exists_A, h.exists_B, ?_, ?_, ?_⟩
  · intro u hu v hv _ hadj
    have hc := h.adj_compatible hadj
    rw [Set.mem_ofPred_eq] at hu hv
    rw [hu, hv] at hc
    exact Bool.false_ne_true hc
  · rw [Set.disjoint_left]
    intro v hA hB
    exact SCSLabel.noConfusion (hA.symm.trans hB)
  · ext v
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    cases hℓ : ℓ v <;> simp
  · intro u hu v hv hadj
    have hc := h.adj_compatible hadj
    rw [Set.mem_ofPred_eq] at hu hv
    rw [hu, hv] at hc
    exact Bool.false_ne_true hc

/-- Every relaxed SCS labelling induces a stable cutset `{v | ℓ v = .S}` of `G`. -/
theorem IsRelaxedSCSLabelling.isStableCutset {V : Type*} {G : _root_.SimpleGraph V}
    {p : Annotation V} {ℓ : V → SCSLabel} (h : IsRelaxedSCSLabelling G p ℓ) :
    PaperLib.SimpleGraph.IsStableCutset G {v : V | ℓ v = .S} := by
  rw [PaperLib.SimpleGraph.isStableCutset_iff_exists_separation]
  refine ⟨?_, {v | ℓ v = .A}, {v | ℓ v = .B}, h.exists_A, h.exists_B, ?_, ?_, ?_⟩
  · intro u hu v hv _ hadj
    have hc := h.adj_compatible hadj
    rw [Set.mem_ofPred_eq] at hu hv
    rw [hu, hv] at hc
    exact Bool.false_ne_true hc
  · rw [Set.disjoint_left]
    intro v hA hB
    exact SCSLabel.noConfusion (hA.symm.trans hB)
  · ext v
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    cases hℓ : ℓ v <;> simp
  · intro u hu v hv hadj
    have hc := h.adj_compatible hadj
    rw [Set.mem_ofPred_eq] at hu hv
    rw [hu, hv] at hc
    exact Bool.false_ne_true hc

/-- Any annotated graph admitting a valid SCS labelling has a stable cutset. -/
theorem hasStableCutset_of_hasAnnotatedSCS {V : Type*} {G : _root_.SimpleGraph V}
    {p : Annotation V} (h : HasAnnotatedSCS G p) :
    PaperLib.SimpleGraph.HasStableCutset G :=
  let ⟨_, hℓ⟩ := h
  ⟨_, hℓ.isStableCutset⟩

/-- On any graph `G` (connected or disconnected), `G` has a stable cutset iff `(G, fullAnnotation)`
admits a relaxed SCS labelling. -/
theorem hasStableCutset_iff_exists_relaxedSCSLabelling {V : Type*} (G : _root_.SimpleGraph V) :
    PaperLib.SimpleGraph.HasStableCutset G ↔
      ∃ ℓ : V → SCSLabel, IsRelaxedSCSLabelling G fullAnnotation ℓ := by
  constructor
  · rintro ⟨S, hS⟩
    classical
    obtain ⟨hSindep, A, B, ⟨a, ha⟩, ⟨b, hb⟩, hdisj, hunion, hno⟩ :=
      PaperLib.SimpleGraph.isStableCutset_iff_exists_separation.mp hS
    let ℓ : V → SCSLabel := fun v ↦ if v ∈ S then .S else if v ∈ A then .A else .B
    have haS : a ∉ S := by
      have : a ∈ Sᶜ := hunion ▸ Or.inl ha
      exact this
    have hbS : b ∉ S := by
      have : b ∈ Sᶜ := hunion ▸ Or.inr hb
      exact this
    have hbA : b ∉ A := fun h ↦ Set.disjoint_left.mp hdisj h hb
    refine ⟨ℓ, fun v ↦ Finset.mem_univ _, ?_, ⟨a, by simp [ℓ, haS, ha]⟩,
      ⟨b, by simp [ℓ, hbS, hbA]⟩⟩
    intro u v hadj
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · exact (hSindep huS hvS (G.ne_of_adj hadj) hadj).elim
    · simp [ℓ, huS, hvS]
      split_ifs <;> rfl
    · simp [ℓ, huS, hvS]
      split_ifs <;> rfl
    · have huAB : u ∈ A ∪ B := by rw [hunion]; exact huS
      have hvAB : v ∈ A ∪ B := by rw [hunion]; exact hvS
      by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
      · simp [ℓ, huS, hvS, huA, hvA, SCSLabel.compatible]
      · have hvB : v ∈ B := hvAB.resolve_left hvA
        exact (hno u huA v hvB hadj).elim
      · have huB : u ∈ B := huAB.resolve_left huA
        exact (hno v hvA u huB hadj.symm).elim
      · simp [ℓ, huS, hvS, huA, hvA, SCSLabel.compatible]
  · rintro ⟨ℓ, hℓ⟩
    exact ⟨_, hℓ.isStableCutset⟩

/-- In a connected graph `G`, any labelling without `A`–`B` edges that attains both `A` and `B`
must also attain `S` on any walk joining `A` to `B`. -/
theorem exists_S_of_connected_of_compatible {V : Type*} {G : _root_.SimpleGraph V}
    (hG : G.Connected) {ℓ : V → SCSLabel}
    (hcomp : ∀ {u v : V}, G.Adj u v → (ℓ u).compatible (ℓ v) = true)
    (hA : ∃ u : V, ℓ u = .A) (hB : ∃ v : V, ℓ v = .B) :
    ∃ w : V, ℓ w = .S := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  obtain ⟨p⟩ := hG.preconnected a b
  by_contra hnoS
  push Not at hnoS
  have hstay : ∀ {x y : V}, G.Walk x y → ℓ x = .A → ℓ y = .A := by
    intro x y pxy hx
    induction pxy with
    | nil => exact hx
    | @cons u w z hadj _ ih =>
      have hc := hcomp hadj
      rw [hx] at hc
      cases hw : ℓ w
      · exact ih hw
      · rw [hw] at hc
        simp [SCSLabel.compatible] at hc
      · exact (hnoS w hw).elim
  exact SCSLabel.noConfusion ((hstay p ha).symm.trans hb)

/-- On any connected graph `G`, `G` has a stable cutset if and only if `(G, fullAnnotation)` admits
a valid SCS labelling (`annotationandcsp.tex:14-19`). -/
theorem hasStableCutset_iff_hasAnnotatedSCS_full {V : Type*} {G : _root_.SimpleGraph V}
    (hG : G.Connected) :
    PaperLib.SimpleGraph.HasStableCutset G ↔ HasAnnotatedSCS G fullAnnotation := by
  rw [hasStableCutset_iff_exists_relaxedSCSLabelling]
  constructor
  · rintro ⟨ℓ, hℓ⟩
    exact ⟨ℓ, hℓ.mem_possible, hℓ.adj_compatible, hℓ.exists_A, hℓ.exists_B,
      exists_S_of_connected_of_compatible hG hℓ.adj_compatible hℓ.exists_A hℓ.exists_B⟩
  · rintro ⟨ℓ, hℓ⟩
    exact ⟨ℓ, hℓ.mem_possible, hℓ.adj_compatible, hℓ.exists_A, hℓ.exists_B⟩

/-- **Lemma 1** (`lem:annGraphRules`, `annotationandcsp.tex:23-30`): semantic soundness of the
three singleton-neighbor annotation pruning rules across any edge `G.Adj u v`. -/
theorem annGraphRules {V : Type*} {G : _root_.SimpleGraph V} {p : Annotation V}
    {ℓ : V → SCSLabel} (hℓ : IsValidSCSLabelling G p ℓ) {u v : V} (hadj : G.Adj u v) :
    (p u = {.A} → ℓ v ≠ .B) ∧
      (p u = {.B} → ℓ v ≠ .A) ∧
      (p u = {.S} → ℓ v ≠ .S) := by
  have hmu := hℓ.mem_possible u
  have hc := hℓ.adj_compatible hadj
  refine ⟨fun hA hvB ↦ ?_, fun hB hvA ↦ ?_, fun hS hvS ↦ ?_⟩
  · rw [hA, Finset.mem_singleton] at hmu; rw [hmu, hvB] at hc; simp [SCSLabel.compatible] at hc
  · rw [hB, Finset.mem_singleton] at hmu; rw [hmu, hvA] at hc; simp [SCSLabel.compatible] at hc
  · rw [hS, Finset.mem_singleton] at hmu; rw [hmu, hvS] at hc; simp [SCSLabel.compatible] at hc

/-- **Lemma 1 (equivalence form)**: removing forbidden labels across an edge from a singleton
annotation preserves `IsValidSCSLabelling` and `HasAnnotatedSCS` identically. -/
theorem hasAnnotatedSCS_erase_of_singleton {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} {p : Annotation V} {u v : V} (hadj : G.Adj u v) :
    (p u = {.A} → (HasAnnotatedSCS G (Function.update p v ((p v).erase .B)) ↔
      HasAnnotatedSCS G p)) ∧
    (p u = {.B} → (HasAnnotatedSCS G (Function.update p v ((p v).erase .A)) ↔
      HasAnnotatedSCS G p)) ∧
    (p u = {.S} → (HasAnnotatedSCS G (Function.update p v ((p v).erase .S)) ↔
      HasAnnotatedSCS G p)) := by
  have haux : ∀ (c : SCSLabel),
      (∀ ℓ, IsValidSCSLabelling G p ℓ → ℓ v ≠ c) →
      (HasAnnotatedSCS G (Function.update p v ((p v).erase c)) ↔ HasAnnotatedSCS G p) := by
    intro c hforb
    constructor
    · rintro ⟨ℓ, hℓ⟩
      refine ⟨ℓ, fun w ↦ ?_, hℓ.adj_compatible, hℓ.exists_A, hℓ.exists_B, hℓ.exists_S⟩
      by_cases hwv : w = v
      · subst hwv
        have hm := hℓ.mem_possible w
        rw [Function.update_self] at hm
        exact Finset.mem_of_mem_erase hm
      · simpa [Function.update_of_ne hwv] using hℓ.mem_possible w
    · rintro ⟨ℓ, hℓ⟩
      refine ⟨ℓ, fun w ↦ ?_, hℓ.adj_compatible, hℓ.exists_A, hℓ.exists_B, hℓ.exists_S⟩
      by_cases hwv : w = v
      · subst hwv
        rw [Function.update_self]
        exact Finset.mem_erase.mpr ⟨hforb ℓ hℓ, hℓ.mem_possible w⟩
      · simpa [Function.update_of_ne hwv] using hℓ.mem_possible w
  exact ⟨fun hA ↦ haux .B fun _ hℓ ↦ (annGraphRules hℓ hadj).1 hA,
    fun hB ↦ haux .A fun _ hℓ ↦ (annGraphRules hℓ hadj).2.1 hB,
    fun hS ↦ haux .S fun _ hℓ ↦ (annGraphRules hℓ hadj).2.2 hS⟩

/-- **Lemma 2** (`annotationandcsp.tex:39-41`): if some vertex `v` has `p v = ∅`, then the
annotated graph `(G, p)` does not admit a stable cutset. -/
theorem not_hasAnnotatedSCS_of_exists_empty {V : Type*} {G : _root_.SimpleGraph V}
    {p : Annotation V} (hempty : ∃ v : V, p v = ∅) : ¬ HasAnnotatedSCS G p := by
  obtain ⟨v, hv⟩ := hempty
  rintro ⟨ℓ, hℓ⟩
  have hm := hℓ.mem_possible v
  rw [hv] at hm
  exact Finset.notMem_empty _ hm

section ApplyRules

variable {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]

/-- Labels at `v` forbidden in one propagation pass by singleton neighbors of `v` according to
Lemma 1 (`lem:annGraphRules`). -/
def forbiddenLabelsAt (p : Annotation V) (v : V) : Finset SCSLabel :=
  ({.A, .B, .S} : Finset SCSLabel).filter fun c ↦
    ∃ u ∈ G.neighborFinset v, p u = {match c with | .B => .A | .A => .B | .S => .S}

/-- One simultaneous propagation pass of Lemma 1 (`lem:annGraphRules`) across all vertices. -/
def applyRulesStep (p : Annotation V) : Annotation V :=
  fun v ↦ p v \ forbiddenLabelsAt G p v

/-- Iterated fixed-point saturation of Lemma 1 (`applyRules` in Algorithm 1,
`scsminimumdegreec.tex:39`). Since total annotation cardinality starts at most `3 * |V|`,
`3 * |V| + 1` passes reach a fixed point. -/
def applyRules (p : Annotation V) : Annotation V :=
  (applyRulesStep G)^[3 * Fintype.card V + 1] p

theorem applyRulesStep_subset (p : Annotation V) (v : V) :
    applyRulesStep G p v ⊆ p v :=
  Finset.sdiff_subset

theorem applyRules_subset (p : Annotation V) (v : V) :
    applyRules G p v ⊆ p v := by
  rw [applyRules]
  have hiter : ∀ n : ℕ, ((applyRulesStep G)^[n] p) v ⊆ p v := by
    intro n
    induction n with
    | zero => exact Finset.Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (applyRulesStep_subset G _ v).trans ih
  exact hiter _

private theorem isValidSCSLabelling_applyRulesStep_iff (p : Annotation V) (ℓ : V → SCSLabel) :
    IsValidSCSLabelling G (applyRulesStep G p) ℓ ↔ IsValidSCSLabelling G p ℓ := by
  constructor
  · intro h
    exact ⟨fun v ↦ applyRulesStep_subset G p v (h.mem_possible v), h.adj_compatible,
      h.exists_A, h.exists_B, h.exists_S⟩
  · intro h
    refine ⟨fun v ↦ Finset.mem_sdiff.mpr ⟨h.mem_possible v, ?_⟩, h.adj_compatible,
      h.exists_A, h.exists_B, h.exists_S⟩
    intro hforb
    simp only [forbiddenLabelsAt, Finset.mem_filter] at hforb
    obtain ⟨_, hcond⟩ := hforb
    cases hℓv : ℓ v
    · rw [hℓv] at hcond; obtain ⟨u, hu, hpu⟩ := hcond
      exact (annGraphRules h ((G.mem_neighborFinset u v).mp (by simpa [G.adj_comm] using hu))).2.1
        hpu hℓv
    · rw [hℓv] at hcond; obtain ⟨u, hu, hpu⟩ := hcond
      exact (annGraphRules h ((G.mem_neighborFinset u v).mp (by simpa [G.adj_comm] using hu))).1
        hpu hℓv
    · rw [hℓv] at hcond; obtain ⟨u, hu, hpu⟩ := hcond
      exact (annGraphRules h ((G.mem_neighborFinset u v).mp (by simpa [G.adj_comm] using hu))).2.2
        hpu hℓv

/-- `applyRules` preserves valid SCS labellings identically. -/
theorem isValidSCSLabelling_applyRules_iff (p : Annotation V) (ℓ : V → SCSLabel) :
    IsValidSCSLabelling G (applyRules G p) ℓ ↔ IsValidSCSLabelling G p ℓ := by
  rw [applyRules]
  induction 3 * Fintype.card V + 1 with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', isValidSCSLabelling_applyRulesStep_iff, ih]

/-- `applyRules` preserves `HasAnnotatedSCS` identically. -/
theorem hasAnnotatedSCS_applyRules_iff (p : Annotation V) :
    HasAnnotatedSCS G (applyRules G p) ↔ HasAnnotatedSCS G p :=
  exists_congr fun ℓ ↦ isValidSCSLabelling_applyRules_iff G p ℓ

/-- `applyRules` reaches a genuine fixed point of `applyRulesStep`. -/
theorem applyRules_fixed (p : Annotation V) :
    applyRulesStep G (applyRules G p) = applyRules G p := by
  let S (n : ℕ) : ℕ := ∑ v : V, (((applyRulesStep G)^[n] p) v).card
  have hle (n : ℕ) : S (n + 1) ≤ S n := by
    dsimp only [S]
    refine Finset.sum_le_sum fun v _ ↦ Finset.card_le_card ?_
    rw [Function.iterate_succ_apply']
    exact applyRulesStep_subset G _ v
  have hS0 : S 0 ≤ 3 * Fintype.card V := by
    dsimp only [S, Function.iterate_zero_apply]
    calc ∑ v : V, (p v).card
        ≤ ∑ _v : V, 3 := Finset.sum_le_sum fun v _ ↦ by
          simpa using Finset.card_le_univ (p v)
      _ = 3 * Fintype.card V := by simp [Nat.mul_comm]
  have heq_of_S (n : ℕ) (hSn : S (n + 1) = S n) :
      (applyRulesStep G)^[n + 1] p = (applyRulesStep G)^[n] p := by
    funext v
    have hsub : ((applyRulesStep G)^[n + 1] p) v ⊆ ((applyRulesStep G)^[n] p) v := by
      rw [Function.iterate_succ_apply']
      exact applyRulesStep_subset G _ v
    have hcard_eq : (((applyRulesStep G)^[n + 1] p) v).card =
        (((applyRulesStep G)^[n] p) v).card := by
      by_contra hne
      have hlt : (((applyRulesStep G)^[n + 1] p) v).card <
          (((applyRulesStep G)^[n] p) v).card :=
        lt_of_le_of_ne (Finset.card_le_card hsub) hne
      have hsum_lt : S (n + 1) < S n :=
        Finset.sum_lt_sum (fun w _ ↦ Finset.card_le_card (by
          rw [Function.iterate_succ_apply']
          exact applyRulesStep_subset G _ w)) ⟨v, Finset.mem_univ v, hlt⟩
      omega
    exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
  have hexists : ∃ k ≤ 3 * Fintype.card V, S (k + 1) = S k := by
    by_contra hnone
    push Not at hnone
    have hstrict : ∀ k ≤ 3 * Fintype.card V + 1, S k + k ≤ S 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k ≤ 3 * Fintype.card V := by omega
        have hlt : S (k + 1) < S k := lt_of_le_of_ne (hle k) (hnone k hk')
        have := ih (by omega)
        omega
    have := hstrict (3 * Fintype.card V + 1) le_rfl
    omega
  obtain ⟨k, hk, hSk⟩ := hexists
  have hstab : ∀ m ≥ k, (applyRulesStep G)^[m + 1] p = (applyRulesStep G)^[m] p := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact heq_of_S k hSk
    | succ m _ ih =>
      exact (Function.iterate_succ_apply' (applyRulesStep G) (m + 1) p).trans
        ((congrArg (applyRulesStep G) ih).trans
          (Function.iterate_succ_apply' (applyRulesStep G) m p).symm)
  simpa only [applyRules, Function.iterate_succ_apply'] using
    hstab (3 * Fintype.card V + 1) (by omega)

/-- Closure of `applyRules` under Lemma 1: across every edge `G.Adj u v`, singleton `{.A}`,
`{.B}`, or `{.S}` at `u` guarantees `.B`, `.A`, or `.S` is absent at `v`. -/
theorem applyRules_closed {p : Annotation V} {u v : V} (hadj : G.Adj u v) :
    (applyRules G p u = {.A} → .B ∉ applyRules G p v) ∧
      (applyRules G p u = {.B} → .A ∉ applyRules G p v) ∧
      (applyRules G p u = {.S} → .S ∉ applyRules G p v) := by
  have hfix : applyRulesStep G (applyRules G p) v = applyRules G p v :=
    congrFun (applyRules_fixed G p) v
  have huv : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
  refine ⟨fun hA hB ↦ ?_, fun hB hA ↦ ?_, fun hS hSv ↦ ?_⟩
  · rw [← hfix, applyRulesStep, Finset.mem_sdiff] at hB
    exact hB.2 (Finset.mem_filter.mpr ⟨by simp, ⟨u, huv, hA⟩⟩)
  · rw [← hfix, applyRulesStep, Finset.mem_sdiff] at hA
    exact hA.2 (Finset.mem_filter.mpr ⟨by simp, ⟨u, huv, hB⟩⟩)
  · rw [← hfix, applyRulesStep, Finset.mem_sdiff] at hSv
    exact hSv.2 (Finset.mem_filter.mpr ⟨by simp, ⟨u, huv, hS⟩⟩)

theorem mem_applyRulesStep_iff (p : Annotation V) (v : V) (c : SCSLabel) :
    c ∈ applyRulesStep G p v ↔
      c ∈ p v ∧ ∀ u ∈ G.neighborFinset v,
        p u ≠ {match c with | .B => .A | .A => .B | .S => .S} := by
  cases c <;> simp [applyRulesStep, forbiddenLabelsAt, not_exists, not_and]

theorem applyRules_subset_applyRulesStep (p : Annotation V) (v : V) :
    applyRules G p v ⊆ applyRulesStep G p v := by
  rw [applyRules, show 3 * Fintype.card V + 1 = (3 * Fintype.card V) + 1 by omega,
    Function.iterate_succ_apply]
  have hiter : ∀ k : ℕ, ((applyRulesStep G)^[k] (applyRulesStep G p)) v ⊆
      applyRulesStep G p v := by
    intro k; induction k with
    | zero => exact Finset.Subset.rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (applyRulesStep_subset G _ v).trans ih
  exact hiter _

theorem mem_iterate_applyRulesStep_iff (p : Annotation V) (v : V) (c : SCSLabel) :
    c ∈ ((applyRulesStep G)^[3 * Fintype.card V + 1] p) v ↔ c ∈ applyRules G p v := Iff.rfl

end ApplyRules

/-! ## Section 3.2 & Section 3.3: `(a, 2)`-CSP, `(3, 2)`-CSP Seeding, and Lemma 4 -/

/-- A binary Constraint Satisfaction Problem (`(a, 2)`-CSP, `preliminaries.tex:5`) over variable
type `Var` and value type `Val`, supporting 0-ary (`hasConflict`), 1-ary (`u = w`), and 2-ary
(`u ≠ w`) forbidden value combinations. -/
structure BinaryCSP (Var Val : Type*) where
  /-- Active variable set of the CSP instance. -/
  vars : Finset Var
  /-- Allowed domain of values for each variable. -/
  domain : Var → Finset Val
  /-- Zero-variable conflict flag (unsatisfiable empty-scope constraint). -/
  hasConflict : Bool
  /-- Forbidden value pairs `((u, c₁), (w, c₂))` (unary when `u = w`, binary when `u ≠ w`). -/
  forbidden : Set ((Var × Val) × (Var × Val))

/-- `I` is an `(a, 2)`-CSP if every active variable has domain cardinality at most `a`. -/
@[expose] def BinaryCSP.IsATwoCSP {Var Val : Type*} (a : ℕ) (I : BinaryCSP Var Val) : Prop :=
  ∀ v ∈ I.vars, (I.domain v).card ≤ a

/-- Assignment `σ` satisfies `I` if there is no 0-ary conflict, every active variable takes a value
in its domain, and no active pair violates `I.forbidden`. -/
@[expose] def BinaryCSP.Satisfies {Var Val : Type*} (I : BinaryCSP Var Val) (σ : Var → Val) :
    Prop :=
  I.hasConflict = false ∧
    (∀ v ∈ I.vars, σ v ∈ I.domain v) ∧
    ∀ u ∈ I.vars, ∀ w ∈ I.vars, ((u, σ u), (w, σ w)) ∉ I.forbidden

/-- `I` is satisfiable if some assignment `σ : Var → Val` satisfies `I`. -/
@[expose] def BinaryCSP.Satisfiable {Var Val : Type*} (I : BinaryCSP Var Val) : Prop :=
  ∃ σ : Var → Val, I.Satisfies σ

/-- Transformation of an annotated graph `(G, p)` into a `(3, 2)`-CSP instance
(`annotationandcsp.tex:53`): one variable per vertex `v` with domain `p v`, forbidding
`((u, A), (v, B))`, `((u, B), (v, A))`, and `((u, S), (v, S))` on every edge `G.Adj u v`. -/
def annotationTo32CSP {V : Type*} [Fintype V] (G : _root_.SimpleGraph V)
    (p : Annotation V) : BinaryCSP V SCSLabel where
  vars := Finset.univ
  domain := p
  hasConflict := false
  forbidden := {q | G.Adj q.1.1 q.2.1 ∧ q.1.2.compatible q.2.2 = false}

theorem isATwoCSP_annotationTo32CSP {V : Type*} [Fintype V] (G : _root_.SimpleGraph V)
    (p : Annotation V) : (annotationTo32CSP G p).IsATwoCSP 3 := by
  intro v _
  dsimp only [annotationTo32CSP]
  simpa using Finset.card_le_univ (p v)

theorem satisfies_annotationTo32CSP_iff {V : Type*} [Fintype V] (G : _root_.SimpleGraph V)
    (p : Annotation V) (ℓ : V → SCSLabel) :
    (annotationTo32CSP G p).Satisfies ℓ ↔
      (∀ v : V, ℓ v ∈ p v) ∧ ∀ {u v : V}, G.Adj u v → (ℓ u).compatible (ℓ v) = true := by
  simp only [BinaryCSP.Satisfies, annotationTo32CSP, true_and, Finset.mem_univ,
    forall_true_left, Set.mem_ofPred_eq, not_and, Bool.not_eq_false]

@[simp]
theorem annotationTo32CSP_vars {V : Type*} [Fintype V] (G : _root_.SimpleGraph V)
    (p : Annotation V) : (annotationTo32CSP G p).vars = Finset.univ := by
  unfold annotationTo32CSP; rfl

@[simp]
theorem annotationTo32CSP_domain {V : Type*} [Fintype V] (G : _root_.SimpleGraph V)
    (p : Annotation V) : (annotationTo32CSP G p).domain = p := by
  unfold annotationTo32CSP; rfl

theorem satisfiable_annotationTo32CSP_applyRules_iff {V : Type*} [Fintype V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (p : Annotation V) :
    (annotationTo32CSP G (applyRules G p)).Satisfiable ↔ (annotationTo32CSP G p).Satisfiable := by
  have hstep : ∀ (r : Annotation V) (ℓ : V → SCSLabel),
      (annotationTo32CSP G (applyRulesStep G r)).Satisfies ℓ ↔
        (annotationTo32CSP G r).Satisfies ℓ := fun r ℓ ↦ by
    rw [satisfies_annotationTo32CSP_iff, satisfies_annotationTo32CSP_iff]
    refine ⟨fun ⟨hm, hc⟩ ↦ ⟨fun u ↦ applyRulesStep_subset G r u (hm u), hc⟩, fun ⟨hm, hc⟩ ↦
      ⟨fun u ↦ (mem_applyRulesStep_iff G r u (ℓ u)).mpr ⟨hm u, fun z hzu hrz ↦ ?_⟩, hc⟩⟩
    have hadj : G.Adj z u := ((G.mem_neighborFinset u z).mp hzu).symm
    have hℓz : ℓ z ∈ r z := hm z
    rw [hrz, Finset.mem_singleton] at hℓz
    have hcomp := hc hadj
    cases hℓu : ℓ u <;> simp_all
  refine exists_congr fun ℓ ↦ ?_
  rw [applyRules]
  induction 3 * Fintype.card V + 1 with
  | zero => exact Iff.rfl
  | succ k ih => rw [Function.iterate_succ_apply', hstep, ih]

/-- Phase-1 seed annotation (`annotationandcsp.tex:56`): `p(u) = {A}` and `p(v) = {B}`, all other
vertices `{A, B, S}`. -/
def seedAB {V : Type*} [DecidableEq V] (u v : V) : Annotation V :=
  Function.update (Function.update fullAnnotation u {.A}) v {.B}

@[simp]
theorem seedAB_right {V : Type*} [DecidableEq V] (u v : V) :
    seedAB u v v = {.B} := by simp [seedAB]

theorem seedAB_left {V : Type*} [DecidableEq V] {u v : V} (h : u ≠ v) :
    seedAB u v u = {.A} := by simp [seedAB, h]

theorem seedAB_of_ne {V : Type*} [DecidableEq V] {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    seedAB u v w = fullAnnotation w := by simp [seedAB, hwu, hwv]

/-- Phase-2 seed annotation (`annotationandcsp.tex:56-57`): `p(u) = {S}`, `p(x) = {A}` for a
neighbor `x ∈ N(u)`, and `p(v) = {B}` for `v ∉ {u, x}`. -/
def seedSAB {V : Type*} [DecidableEq V] (u x v : V) : Annotation V :=
  Function.update (Function.update (Function.update fullAnnotation u {.S}) x {.A}) v {.B}

/-- **Section 3.2 Linear-Seeding Equivalence** (`annotationandcsp.tex:55-58`): for any connected
finite graph `G` and any edge `G.Adj u x`, `G` has a stable cutset if and only if at least one of
the `(|V| - 1)` Phase-1 `(3, 2)`-CSP instances (`seedAB u v`, `v ≠ u`) or the `(|V| - 2)` Phase-2
`(3, 2)`-CSP instances (`seedSAB u x v`, `v ∉ {u, x}`) is satisfiable. -/
theorem hasStableCutset_iff_exists_seeded_32CSP {V : Type*} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} (hG : G.Connected) {u x : V} (hux : G.Adj u x) :
    PaperLib.SimpleGraph.HasStableCutset G ↔
      (∃ v : V, v ≠ u ∧ (annotationTo32CSP G (seedAB u v)).Satisfiable) ∨
        (∃ v : V, v ≠ u ∧ v ≠ x ∧ (annotationTo32CSP G (seedSAB u x v)).Satisfiable) := by
  rw [hasStableCutset_iff_hasAnnotatedSCS_full hG]
  constructor
  · rintro ⟨ℓ, hℓ⟩
    have hswap : ∀ (f : V → SCSLabel),
        (∀ {y z : V}, G.Adj y z → (f y).compatible (f z) = true) →
        ∀ {y z : V}, G.Adj y z → ((f y).swapAB).compatible ((f z).swapAB) = true := by
      intro f hf y z hyz
      rw [SCSLabel.compatible_swapAB]
      exact hf hyz
    cases hℓu : ℓ u
    · obtain ⟨v, hv⟩ := hℓ.exists_B
      have hvu : v ≠ u := fun h ↦ by subst h; exact SCSLabel.noConfusion (hv.symm.trans hℓu)
      refine Or.inl ⟨v, hvu, ℓ, (satisfies_annotationTo32CSP_iff G _ ℓ).mpr ⟨fun w ↦ ?_,
        hℓ.adj_compatible⟩⟩
      by_cases hwv : w = v
      · subst hwv; simp [seedAB, hv]
      · by_cases hwu : w = u
        · subst hwu; simp [seedAB, hwv, hℓu]
        · simp [seedAB, hwv, hwu]
    · obtain ⟨v, hv⟩ := hℓ.exists_A
      have hvu : v ≠ u := fun h ↦ by subst h; exact SCSLabel.noConfusion (hv.symm.trans hℓu)
      let ℓ' : V → SCSLabel := fun w ↦ (ℓ w).swapAB
      refine Or.inl ⟨v, hvu, ℓ', (satisfies_annotationTo32CSP_iff G _ ℓ').mpr ⟨fun w ↦ ?_,
        hswap ℓ hℓ.adj_compatible⟩⟩
      by_cases hwv : w = v
      · subst hwv; simp [seedAB, ℓ', hv, SCSLabel.swapAB]
      · by_cases hwu : w = u
        · subst hwu; simp [seedAB, hwv, ℓ', hℓu, SCSLabel.swapAB]
        · simp [seedAB, hwv, hwu]
    · have hxu : x ≠ u := (G.ne_of_adj hux).symm
      have hℓx_ne_S : ℓ x ≠ .S := by
        intro hS
        have hc := hℓ.adj_compatible hux
        rw [hℓu, hS] at hc
        simp [SCSLabel.compatible] at hc
      cases hℓx : ℓ x
      · obtain ⟨v, hv⟩ := hℓ.exists_B
        have hvu : v ≠ u := fun h ↦ by subst h; exact SCSLabel.noConfusion (hv.symm.trans hℓu)
        have hvx : v ≠ x := fun h ↦ by subst h; exact SCSLabel.noConfusion (hv.symm.trans hℓx)
        refine Or.inr ⟨v, hvu, hvx, ℓ, (satisfies_annotationTo32CSP_iff G _ ℓ).mpr ⟨fun w ↦ ?_,
          hℓ.adj_compatible⟩⟩
        by_cases hwv : w = v
        · subst hwv; simp [seedSAB, hv]
        · by_cases hwx : w = x
          · subst hwx; simp [seedSAB, hwv, hℓx]
          · by_cases hwu : w = u
            · subst hwu; simp [seedSAB, hwv, hwx, hℓu]
            · simp [seedSAB, hwv, hwx, hwu]
      · obtain ⟨v, hv⟩ := hℓ.exists_A
        have hvu : v ≠ u := fun h ↦ by subst h; exact SCSLabel.noConfusion (hv.symm.trans hℓu)
        have hvx : v ≠ x := fun h ↦ by subst h; exact SCSLabel.noConfusion (hv.symm.trans hℓx)
        let ℓ' : V → SCSLabel := fun w ↦ (ℓ w).swapAB
        refine Or.inr ⟨v, hvu, hvx, ℓ', (satisfies_annotationTo32CSP_iff G _ ℓ').mpr ⟨fun w ↦ ?_,
          hswap ℓ hℓ.adj_compatible⟩⟩
        by_cases hwv : w = v
        · subst hwv; simp [seedSAB, ℓ', hv, SCSLabel.swapAB]
        · by_cases hwx : w = x
          · subst hwx; simp [seedSAB, hwv, ℓ', hℓx, SCSLabel.swapAB]
          · by_cases hwu : w = u
            · subst hwu; simp [seedSAB, hwv, hwx, ℓ', hℓu, SCSLabel.swapAB]
            · simp [seedSAB, hwv, hwx, hwu]
      · exact (hℓx_ne_S hℓx).elim
  · rintro (⟨v, hvu, ℓ, hsat⟩ | ⟨v, hvu, hvx, ℓ, hsat⟩)
    · obtain ⟨hm, hc⟩ := (satisfies_annotationTo32CSP_iff G _ ℓ).mp hsat
      have hA : ℓ u = .A := by simpa [seedAB, hvu.symm] using hm u
      have hB : ℓ v = .B := by simpa [seedAB] using hm v
      exact ⟨ℓ, fun _ ↦ Finset.mem_univ _, hc, ⟨u, hA⟩, ⟨v, hB⟩,
        exists_S_of_connected_of_compatible hG hc ⟨u, hA⟩ ⟨v, hB⟩⟩
    · obtain ⟨hm, hc⟩ := (satisfies_annotationTo32CSP_iff G _ ℓ).mp hsat
      have hxu : x ≠ u := (G.ne_of_adj hux).symm
      have hS : ℓ u = .S := by simpa [seedSAB, hvu.symm, hxu.symm] using hm u
      have hA : ℓ x = .A := by simpa [seedSAB, hvx.symm] using hm x
      have hB : ℓ v = .B := by simpa [seedSAB] using hm v
      exact ⟨ℓ, fun _ ↦ Finset.mem_univ _, hc, ⟨x, hA⟩, ⟨v, hB⟩, ⟨u, hS⟩⟩

/-- Concrete work bound of Section 3.2 (`annotationandcsp.tex:55-64`): solving `(n - 1)` Phase-1
and `(n - 2)` Phase-2 `(3, 2)`-CSP instances of `n` variables at `1.3645^n` work per instance costs
at most `2 * n * 1.3645^n`. -/
theorem scs_32csp_work_bound (n : ℕ) :
    (((n - 1) + (n - 2) : ℕ) : ℝ) * (1.3645 : ℝ) ^ n ≤
      2 * (n : ℝ) * (1.3645 : ℝ) ^ n := by
  have hcnt : (n - 1) + (n - 2) ≤ 2 * n := by omega
  have hcast : (((n - 1) + (n - 2) : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hcnt
  exact mul_le_mul_of_nonneg_right hcast (by positivity)

/-! ### Section 3.3: Lemma 4 (Beigel–Eppstein Variable Elimination) -/

/-- Eliminate variable `v` from a `BinaryCSP` instance (`lem:decreaseValuesBE`,
`annotationandcsp.tex:77-79`): remove `v` from `I.vars`, record a 0-ary conflict if `v` has no
self-consistent allowed value, and forbid `(u₁, d₁), (u₂, d₂)` whenever every self-consistent
value `c` at `v` conflicts with either `(u₁, d₁)` or `(u₂, d₂)`. -/
noncomputable def BinaryCSP.eliminateVar {Var Val : Type*} [DecidableEq Var] (I : BinaryCSP Var Val)
    (v : Var) : BinaryCSP Var Val := by
  classical
  exact
    { vars := I.vars.erase v
      domain := I.domain
      hasConflict := I.hasConflict || decide (¬ ∃ c ∈ I.domain v, ((v, c), (v, c)) ∉ I.forbidden)
      forbidden := {q | q ∈ I.forbidden ∨
        ∀ c ∈ I.domain v, ((v, c), (v, c)) ∉ I.forbidden →
          (((v, c), q.1) ∈ I.forbidden ∨ (q.1, (v, c)) ∈ I.forbidden) ∨
            (((v, c), q.2) ∈ I.forbidden ∨ (q.2, (v, c)) ∈ I.forbidden)} }

@[simp]
theorem BinaryCSP.vars_eliminateVar {Var Val : Type*} [DecidableEq Var] (I : BinaryCSP Var Val)
    (v : Var) : (I.eliminateVar v).vars = I.vars.erase v := by
  classical
  rfl

theorem BinaryCSP.card_vars_eliminateVar {Var Val : Type*} [DecidableEq Var]
    (I : BinaryCSP Var Val) {v : Var} (hv : v ∈ I.vars) :
    (I.eliminateVar v).vars.card = I.vars.card - 1 := by
  rw [vars_eliminateVar]
  exact Finset.card_erase_of_mem hv

theorem BinaryCSP.isATwoCSP_eliminateVar {Var Val : Type*} [DecidableEq Var] {a : ℕ}
    {I : BinaryCSP Var Val} (hI : I.IsATwoCSP a) (v : Var) :
    (I.eliminateVar v).IsATwoCSP a := by
  intro u hu
  rw [vars_eliminateVar] at hu
  exact hI u (Finset.mem_of_mem_erase hu)

/-- **Lemma 4** (`lem:decreaseValuesBE`, `annotationandcsp.tex:77-79`): eliminating any variable
`v ∈ I.vars` with at most two allowed values (`(I.domain v).card ≤ 2`) from an `(a, 2)`-CSP
produces an equivalent `(a, 2)`-CSP with `I.vars.card - 1` variables. -/
theorem BinaryCSP.satisfiable_eliminateVar_iff {Var Val : Type*} [DecidableEq Var]
    (I : BinaryCSP Var Val) {v : Var} (hv : v ∈ I.vars) (hcard : (I.domain v).card ≤ 2) :
    (I.eliminateVar v).Satisfiable ↔ I.Satisfiable := by
  classical
  constructor
  · rintro ⟨σ, hnc, hdom, hforb⟩
    simp only [eliminateVar, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not,
      Set.mem_ofPred_eq, not_or] at hnc hdom hforb
    obtain ⟨hnI, c₁, hc₁D, hc₁self⟩ := hnc
    have hex_c : ∃ c ∈ I.domain v, ((v, c), (v, c)) ∉ I.forbidden ∧
        ∀ u ∈ I.vars.erase v,
          ¬ (((v, c), (u, σ u)) ∈ I.forbidden ∨ ((u, σ u), (v, c)) ∈ I.forbidden) := by
      by_contra hno
      push Not at hno
      obtain ⟨u₁, hu₁, hinc₁⟩ := hno c₁ hc₁D hc₁self
      by_cases hother : ∃ c₂ ∈ I.domain v, c₂ ≠ c₁ ∧ ((v, c₂), (v, c₂)) ∉ I.forbidden
      · obtain ⟨c₂, hc₂D, hc₂ne, hc₂self⟩ := hother
        obtain ⟨u₂, hu₂, hinc₂⟩ := hno c₂ hc₂D hc₂self
        have hpair : ({c₁, c₂} : Finset Val) = I.domain v := by
          refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            exact hx.elim (· ▸ hc₁D) (· ▸ hc₂D)
          · rw [Finset.card_pair hc₂ne.symm]
            exact hcard
        refine (hforb u₁ hu₁ u₂ hu₂).2 fun c hcD _ ↦ ?_
        rw [← hpair, Finset.mem_insert, Finset.mem_singleton] at hcD
        exact hcD.elim (fun h ↦ Or.inl (h ▸ hinc₁)) (fun h ↦ Or.inr (h ▸ hinc₂))
      · push Not at hother
        refine (hforb u₁ hu₁ u₁ hu₁).2 fun c hcD hcself ↦ ?_
        by_cases hcc₁ : c = c₁
        · exact Or.inl (hcc₁ ▸ hinc₁)
        · exact (hcself (hother c hcD hcc₁)).elim
    obtain ⟨c, hcD, hcself, hcompat⟩ := hex_c
    refine ⟨Function.update σ v c, hnI, fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    · by_cases huv : u = v
      · subst huv; simpa using hcD
      · simpa [Function.update_of_ne huv] using hdom u (Finset.mem_erase.mpr ⟨huv, hu⟩)
    · by_cases h₁ : u₁ = v <;> by_cases h₂ : u₂ = v
      · subst h₁ h₂; simpa using hcself
      · subst h₁
        have hu₂' : u₂ ∈ I.vars.erase u₁ := Finset.mem_erase.mpr ⟨h₂, hu₂⟩
        simpa [Function.update_self, Function.update_of_ne h₂] using (not_or.mp (hcompat u₂ hu₂')).1
      · subst h₂
        have hu₁' : u₁ ∈ I.vars.erase u₂ := Finset.mem_erase.mpr ⟨h₁, hu₁⟩
        simpa [Function.update_self, Function.update_of_ne h₁] using (not_or.mp (hcompat u₁ hu₁')).2
      · have hu₁' : u₁ ∈ I.vars.erase v := Finset.mem_erase.mpr ⟨h₁, hu₁⟩
        have hu₂' : u₂ ∈ I.vars.erase v := Finset.mem_erase.mpr ⟨h₂, hu₂⟩
        simpa [Function.update_of_ne h₁, Function.update_of_ne h₂] using (hforb u₁ hu₁' u₂ hu₂').1
  · rintro ⟨σ, hnI, hdom, hforb⟩
    refine ⟨σ, ?_, fun u hu ↦ hdom u (Finset.mem_of_mem_erase (by simpa [eliminateVar] using hu)),
      fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    · simp only [eliminateVar, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not]
      exact ⟨hnI, σ v, hdom v hv, hforb v hv v hv⟩
    · simp only [eliminateVar, Finset.mem_erase] at hu₁ hu₂
      simp only [eliminateVar, Set.mem_ofPred_eq, not_or]
      refine ⟨hforb u₁ hu₁.2 u₂ hu₂.2, fun hall ↦ ?_⟩
      rcases hall (σ v) (hdom v hv) (hforb v hv v hv) with (h | h) | (h | h)
      · exact hforb v hv u₁ hu₁.2 h
      · exact hforb u₁ hu₁.2 v hv h
      · exact hforb v hv u₂ hu₂.2 h
      · exact hforb u₂ hu₂.2 v hv h

/-- Guarded elimination step: eliminate `v` when `v ∈ I.vars`, otherwise leave `I` unchanged. -/
noncomputable def BinaryCSP.eliminateVarIfMem {Var Val : Type*} [DecidableEq Var]
    (I : BinaryCSP Var Val) (v : Var) : BinaryCSP Var Val :=
  if v ∈ I.vars then I.eliminateVar v else I

/-- Iterated elimination of a list of variables with domain size at most `2` from `I`. -/
noncomputable def BinaryCSP.eliminateLeTwoList {Var Val : Type*} [DecidableEq Var]
    (I : BinaryCSP Var Val) (vs : List Var) : BinaryCSP Var Val :=
  vs.foldl BinaryCSP.eliminateVarIfMem I

theorem BinaryCSP.vars_eliminateLeTwoList {Var Val : Type*} [DecidableEq Var]
    (I : BinaryCSP Var Val) (vs : List Var) :
    (I.eliminateLeTwoList vs).vars = I.vars \ vs.toFinset := by
  induction vs generalizing I with
  | nil => simp [eliminateLeTwoList]
  | cons w ws ih =>
    simp only [eliminateLeTwoList, List.foldl_cons] at ih ⊢
    rw [ih]
    ext u
    by_cases hw : w ∈ I.vars
    · simp only [eliminateVarIfMem, ite_eq_left hw, vars_eliminateVar, Finset.mem_sdiff,
        Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
      exact ⟨fun ⟨⟨huw, hu⟩, huws⟩ ↦ ⟨hu, fun h ↦ h.elim huw huws⟩,
        fun ⟨hu, h⟩ ↦ ⟨⟨fun huw ↦ h (Or.inl huw), hu⟩, fun huws ↦ h (Or.inr huws)⟩⟩
    · simp only [eliminateVarIfMem, ite_eq_right hw, Finset.mem_sdiff, List.toFinset_cons,
        Finset.mem_insert, List.mem_toFinset]
      exact ⟨fun ⟨hu, huws⟩ ↦ ⟨hu, fun h ↦ h.elim (fun huw ↦ hw (huw ▸ hu)) huws⟩,
        fun ⟨hu, h⟩ ↦ ⟨hu, fun huws ↦ h (Or.inr huws)⟩⟩

theorem BinaryCSP.isATwoCSP_eliminateLeTwoList {Var Val : Type*} [DecidableEq Var] {a : ℕ}
    {I : BinaryCSP Var Val} (hI : I.IsATwoCSP a) (vs : List Var) :
    (I.eliminateLeTwoList vs).IsATwoCSP a := by
  induction vs generalizing I with
  | nil => exact hI
  | cons w ws ih =>
    simp only [eliminateLeTwoList, List.foldl_cons] at ih ⊢
    apply ih
    dsimp only [eliminateVarIfMem]
    split_ifs
    · exact BinaryCSP.isATwoCSP_eliminateVar hI w
    · exact hI

theorem BinaryCSP.satisfiable_eliminateLeTwoList_iff {Var Val : Type*} [DecidableEq Var]
    (I : BinaryCSP Var Val) (vs : List Var) (hdom : ∀ v ∈ vs, (I.domain v).card ≤ 2) :
    (I.eliminateLeTwoList vs).Satisfiable ↔ I.Satisfiable := by
  induction vs generalizing I with
  | nil => exact Iff.rfl
  | cons w ws ih =>
    simp only [eliminateLeTwoList, List.foldl_cons] at ih ⊢
    have hw : (I.domain w).card ≤ 2 := hdom w List.mem_cons_self
    have hdom' : ∀ v ∈ ws, ((I.eliminateVarIfMem w).domain v).card ≤ 2 := by
      intro v hv
      dsimp only [eliminateVarIfMem]
      split_ifs <;> exact hdom v (List.mem_cons_of_mem w hv)
    rw [ih (I.eliminateVarIfMem w) hdom']
    dsimp only [eliminateVarIfMem]
    split_ifs with hwI
    · exact I.satisfiable_eliminateVar_iff hwI hw
    · exact Iff.rfl

/-- Iterated elimination of all variables `v ∈ I.vars` having `(I.domain v).card ≤ 2`, leaving an
equivalent `(a, 2)`-CSP whose active variables are precisely `{v ∈ I.vars | 2 < (I.domain v).card}`.
-/
noncomputable def BinaryCSP.eliminateLeTwoVars {Var Val : Type*} [DecidableEq Var]
    (I : BinaryCSP Var Val) : BinaryCSP Var Val :=
  I.eliminateLeTwoList (I.vars.filter fun v ↦ (I.domain v).card ≤ 2).toList

theorem BinaryCSP.vars_eliminateLeTwoVars {Var Val : Type*} [DecidableEq Var]
    (I : BinaryCSP Var Val) :
    (I.eliminateLeTwoVars).vars = I.vars.filter fun v ↦ 2 < (I.domain v).card := by
  rw [eliminateLeTwoVars, vars_eliminateLeTwoList, Finset.toList_toFinset]
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
  exact ⟨fun ⟨hv, h⟩ ↦ ⟨hv, h hv⟩, fun ⟨hv, h⟩ ↦ ⟨hv, fun _ ↦ h⟩⟩

theorem BinaryCSP.isATwoCSP_eliminateLeTwoVars {Var Val : Type*} [DecidableEq Var] {a : ℕ}
    {I : BinaryCSP Var Val} (hI : I.IsATwoCSP a) :
    (I.eliminateLeTwoVars).IsATwoCSP a :=
  BinaryCSP.isATwoCSP_eliminateLeTwoList hI _

theorem BinaryCSP.satisfiable_eliminateLeTwoVars_iff {Var Val : Type*} [DecidableEq Var]
    (I : BinaryCSP Var Val) :
    (I.eliminateLeTwoVars).Satisfiable ↔ I.Satisfiable := by
  refine I.satisfiable_eliminateLeTwoList_iff _ fun v hv ↦ ?_
  rw [Finset.mem_toList, Finset.mem_filter] at hv
  exact hv.2

/-! ## Multi-Tape Turing-Machine Complexity Carriers and Theorem 3 (`O*(1.3645^n)`) -/

/-- Number of distinct declared vertices `n = |V|` of an encoded graph `G`. -/
abbrev Graph.numVertices (G : Cslib.Complexity.Graph) : ℕ :=
  G.distinctVertices.length

/-- Cardinality of the induced vertex subtype `{v // v ∈ G.vertices}` equals `Graph.numVertices G`.
-/
theorem card_induced_eq_numVertices (G : Cslib.Complexity.Graph) :
    Fintype.card {v // v ∈ G.vertices} = Graph.numVertices G := by
  rw [Cslib.Complexity.Graph.card_vertexSubtype, Graph.numVertices,
    Cslib.Complexity.Graph.length_distinctVertices]

/-- Minimum degree `δ(G)` of the simple graph induced on `G`'s declared vertices. -/
abbrev Graph.minDeg (G : Cslib.Complexity.Graph) : ℕ :=
  G.induced.minDegree

/-- The **Stable Cutset** decision problem on binary-encoded graphs `Cslib.Complexity.Graph`:
graphs whose induced simple graph on declared vertices admits a stable cutset. -/
def StableCutset : Set Cslib.Complexity.Graph :=
  {G | PaperLib.SimpleGraph.HasStableCutset G.induced}

@[simp]
theorem mem_StableCutset_iff (G : Cslib.Complexity.Graph) :
    G ∈ StableCutset ↔ PaperLib.SimpleGraph.HasStableCutset G.induced := Iff.rfl

/-- Variable numbering for the linear-variable 3-CNF encoding of `StableCutset`:
`tag ∈ {0, 1, 2}` encodes labels `A, B, S` at vertex index `i`; `tag = 3` and `tag = 4` encode the
prefix-OR chains witnessing nonemptiness of `A` and `B`. -/
def scsVar (tag i : ℕ) : ℕ := 5 * i + tag

private theorem computableInPolyTime_scsVar (tag : ℕ) {γ : Type} {enc : γ ↪ List Bool}
    {i : γ → ℕ} (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ scsVar tag (i x)) enc encNat := by
  unfold scsVar
  exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)

attribute [local fun_prop] computableInPolyTime_scsVar

/-- Per-vertex clauses of `graphSCSToThreeSAT` at position `i`: partition into `{A, B, S}` and
prefix-OR propagation for `A` and `B`. -/
def scsVertexClauses (i : ℕ) : CNF ℕ :=
  [[(scsVar 0 i, true), (scsVar 1 i, true), (scsVar 2 i, true)],
   [(scsVar 0 i, false), (scsVar 1 i, false)],
   [(scsVar 0 i, false), (scsVar 2 i, false)],
   [(scsVar 1 i, false), (scsVar 2 i, false)],
   [(scsVar 3 (i + 1), false), (scsVar 3 i, true), (scsVar 0 i, true)],
   [(scsVar 4 (i + 1), false), (scsVar 4 i, true), (scsVar 1 i, true)]]

/-- Per-pair adjacency clauses of `graphSCSToThreeSAT`: forbid `(A, B)`, `(B, A)`, and `(S, S)`
whenever `G.adjBool u w` holds. -/
def scsPairClauses (G : Cslib.Complexity.Graph) (ui wj : ℕ × ℕ) : CNF ℕ :=
  if G.adjBool ui.1 wj.1 then
    [[(scsVar 0 ui.2, false), (scsVar 1 wj.2, false)],
     [(scsVar 1 ui.2, false), (scsVar 0 wj.2, false)],
     [(scsVar 2 ui.2, false), (scsVar 2 wj.2, false)]]
  else []

/-- Polynomial-time 3-CNF compiler from `StableCutset` to `ThreeSAT` (`KSAT 3`) using at most
`5 * n + 5` variables. -/
def graphSCSToThreeSAT (G : Cslib.Complexity.Graph) : CNF ℕ :=
  let n := G.distinctVertices.length
  let V := G.distinctVertices.zipIdx
  [[(scsVar 3 0, false)], [(scsVar 3 n, true)],
   [(scsVar 4 0, false)], [(scsVar 4 n, true)]] ++
    (V.flatMap fun ui ↦ scsVertexClauses ui.2) ++
    (V.flatMap fun ui ↦ V.flatMap fun wj ↦ scsPairClauses G ui wj)

@[fun_prop]
theorem computableInPolyTime_graphSCSToThreeSAT :
    ComputableInPolyTime graphSCSToThreeSAT Cslib.Complexity.encGraph
      Cslib.Complexity.encCNF := by
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.length)
      Cslib.Complexity.encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hV : ComputableInPolyTime (fun G : Cslib.Complexity.Graph ↦ G.distinctVertices.zipIdx)
      Cslib.Complexity.encGraph (encList (encPair encNat encUnary)) := by
    have hzip : ComputableInPolyTime (List.zipIdx (α := ℕ))
        (encList encNat) (encList (encPair encNat encUnary)) := by fun_prop
    exact hzip.comp Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hvtx : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) ↦ scsVertexClauses p.2.2)
      (encPair Cslib.Complexity.encGraph (encPair encNat encUnary))
      Cslib.Complexity.encCNF := by
    unfold scsVertexClauses Cslib.Complexity.encCNF
    fun_prop
  have hpair : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × (ℕ × ℕ)) × (ℕ × ℕ) ↦ scsPairClauses p.1.1 p.1.2 p.2)
      (encPair (encPair Cslib.Complexity.encGraph (encPair encNat encUnary))
        (encPair encNat encUnary))
      Cslib.Complexity.encCNF := by
    unfold scsPairClauses Cslib.Complexity.encCNF
    fun_prop
  have hhead : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph ↦
        ([[ (scsVar 3 0, false) ], [ (scsVar 3 G.distinctVertices.length, true) ],
          [ (scsVar 4 0, false) ], [ (scsVar 4 G.distinctVertices.length, true) ]] : CNF ℕ))
      Cslib.Complexity.encGraph Cslib.Complexity.encCNF := by
    unfold Cslib.Complexity.encCNF
    fun_prop
  have inner : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) ↦
        p.1.distinctVertices.zipIdx.flatMap fun wj ↦ scsPairClauses p.1 p.2 wj)
      (encPair Cslib.Complexity.encGraph (encPair encNat encUnary))
      Cslib.Complexity.encCNF :=
    ComputableInPolyTime.flatMapWithInput (hV.comp (ComputableInPolyTime.fst _ _)) hpair
  unfold graphSCSToThreeSAT
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hhead (ComputableInPolyTime.flatMapWithInput hV hvtx))
    (ComputableInPolyTime.flatMapWithInput hV inner)

theorem width_graphSCSToThreeSAT (G : Cslib.Complexity.Graph) :
    ∀ c ∈ graphSCSToThreeSAT G, c.length ≤ 3 := by
  intro c hc
  simp only [graphSCSToThreeSAT, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with ((rfl | rfl | rfl | rfl) | ⟨ui, _, hc⟩) | ⟨ui, _, wj, _, hc⟩
  · simp
  · simp
  · simp
  · simp
  · simp only [scsVertexClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold scsPairClauses at hc
    split_ifs at hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp
    · simp at hc

theorem numVars_graphSCSToThreeSAT_le (G : Cslib.Complexity.Graph) :
    (graphSCSToThreeSAT G).numVars ≤ 5 * Graph.numVertices G + 5 := by
  have hsub : (graphSCSToThreeSAT G).vars.toFinset ⊆
      Finset.range (5 * Graph.numVertices G + 5) := by
    intro x hx
    rw [List.mem_toFinset, CNF.mem_vars] at hx
    obtain ⟨c, hc, b, hlit⟩ := hx
    rw [Finset.mem_range]
    simp only [graphSCSToThreeSAT, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ((rfl | rfl | rfl | rfl) | ⟨⟨u, i⟩, hui, hc⟩) |
      ⟨⟨u, i⟩, hui, ⟨w, j⟩, hwj, hc⟩
    · simp only [List.mem_singleton, Prod.mk.injEq, scsVar] at hlit; obtain ⟨rfl, _⟩ := hlit; omega
    · simp only [List.mem_singleton, Prod.mk.injEq, scsVar] at hlit
      obtain ⟨rfl, _⟩ := hlit
      simp [Graph.numVertices]
    · simp only [List.mem_singleton, Prod.mk.injEq, scsVar] at hlit; obtain ⟨rfl, _⟩ := hlit; omega
    · simp only [List.mem_singleton, Prod.mk.injEq, scsVar] at hlit
      obtain ⟨rfl, _⟩ := hlit
      simp [Graph.numVertices]
    · have hi : i < Graph.numVertices G :=
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hui)).1
      simp only [scsVertexClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, scsVar] at hlit <;>
        rcases hlit with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    · have hi : i < Graph.numVertices G :=
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hui)).1
      have hj : j < Graph.numVertices G :=
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hwj)).1
      unfold scsPairClauses at hc
      split_ifs at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, scsVar] at hlit <;>
          rcases hlit with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      · simp at hc
  simpa only [CNF.numVars, Finset.card_range] using Finset.card_le_card hsub

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem mem_KSAT_three_graphSCSToThreeSAT_iff (G : Cslib.Complexity.Graph) :
    graphSCSToThreeSAT G ∈ Cslib.Complexity.KSAT 3 ↔ G ∈ StableCutset := by
  rw [Cslib.Complexity.KSAT, Set.mem_ofPred_eq, and_iff_right (width_graphSCSToThreeSAT G),
    mem_StableCutset_iff, hasStableCutset_iff_exists_relaxedSCSLabelling]
  let n := G.distinctVertices.length
  let eqv := G.vertexEquiv
  constructor
  · rintro ⟨σ, hσ⟩
    have heval := (CNF.eval_eq_true_iff _ _).mp hσ
    have hmem_head : ∀ c ∈ ([[ (scsVar 3 0, false) ], [ (scsVar 3 n, true) ],
        [ (scsVar 4 0, false) ], [ (scsVar 4 n, true) ]] : CNF ℕ),
        c.eval σ = true := fun c hc ↦
      heval c (List.mem_append_left _ (List.mem_append_left _ hc))
    have hp0 : σ (scsVar 3 0) = false := by
      simpa [Clause.eval, Literal.eval] using hmem_head [(scsVar 3 0, false)] (by simp)
    have hpn : σ (scsVar 3 n) = true := by
      simpa [Clause.eval, Literal.eval] using hmem_head [(scsVar 3 n, true)] (by simp)
    have hq0 : σ (scsVar 4 0) = false := by
      simpa [Clause.eval, Literal.eval] using hmem_head [(scsVar 4 0, false)] (by simp)
    have hqn : σ (scsVar 4 n) = true := by
      simpa [Clause.eval, Literal.eval] using hmem_head [(scsVar 4 n, true)] (by simp)
    have hvtx : ∀ (i : ℕ) (hi : i < n), ∀ c ∈ scsVertexClauses i, c.eval σ = true := by
      intro i hi c hc
      refine heval c (List.mem_append_left _ (List.mem_append_right _ ?_))
      exact List.mem_flatMap.mpr ⟨(G.distinctVertices[i], i),
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), hc⟩
    have hA_ex : ∃ i : Fin n, σ (scsVar 0 i) = true := by
      by_contra hno
      push Not at hno
      have hfalse : ∀ k ≤ n, σ (scsVar 3 k) = false := by
        intro k hk
        induction k with
        | zero => exact hp0
        | succ k ih =>
          have hk' : k < n := hk
          have hcl := hvtx k hk'
            [(scsVar 3 (k + 1), false), (scsVar 3 k, true), (scsVar 0 k, true)]
            (by simp [scsVertexClauses])
          have h0 : σ (scsVar 0 k) = false := Bool.eq_false_iff.mpr (hno ⟨k, hk'⟩)
          have hk0 := ih hk'.le
          simpa [Clause.eval, Literal.eval, hk0, h0] using hcl
      exact Bool.false_ne_true ((hfalse n le_rfl).symm.trans hpn)
    have hB_ex : ∃ i : Fin n, σ (scsVar 1 i) = true := by
      by_contra hno
      push Not at hno
      have hfalse : ∀ k ≤ n, σ (scsVar 4 k) = false := by
        intro k hk
        induction k with
        | zero => exact hq0
        | succ k ih =>
          have hk' : k < n := hk
          have hcl := hvtx k hk'
            [(scsVar 4 (k + 1), false), (scsVar 4 k, true), (scsVar 1 k, true)]
            (by simp [scsVertexClauses])
          have h1 : σ (scsVar 1 k) = false := Bool.eq_false_iff.mpr (hno ⟨k, hk'⟩)
          have hk0 := ih hk'.le
          simpa [Clause.eval, Literal.eval, hk0, h1] using hcl
      exact Bool.false_ne_true ((hfalse n le_rfl).symm.trans hqn)
    let labelAt (i : Fin n) : SCSLabel :=
      if σ (scsVar 0 i) then .A else if σ (scsVar 1 i) then .B else .S
    have hlabel_spec : ∀ i : Fin n,
        (labelAt i = .A → σ (scsVar 0 i) = true) ∧
        (labelAt i = .B → σ (scsVar 1 i) = true) ∧
        (labelAt i = .S → σ (scsVar 2 i) = true) := by
      intro i
      have hcover := hvtx i i.2
        [(scsVar 0 i, true), (scsVar 1 i, true), (scsVar 2 i, true)] (by simp [scsVertexClauses])
      dsimp only [labelAt]
      cases h0 : σ (scsVar 0 i) <;> cases h1 : σ (scsVar 1 i) <;>
        cases h2 : σ (scsVar 2 i) <;> simp_all [Clause.eval, Literal.eval]
    have hnot01 : ∀ i : Fin n, ¬ (σ (scsVar 0 i) = true ∧ σ (scsVar 1 i) = true) := by
      intro i ⟨h0, h1⟩
      have hcl := hvtx i i.2 [(scsVar 0 i, false), (scsVar 1 i, false)] (by simp [scsVertexClauses])
      simp [Clause.eval, Literal.eval, h0, h1] at hcl
    let ℓ : {v // v ∈ G.vertices} → SCSLabel := fun v ↦ labelAt (eqv.symm v)
    obtain ⟨iA, hiA⟩ := hA_ex
    obtain ⟨iB, hiB⟩ := hB_ex
    have hiB0 : σ (scsVar 0 iB) = false :=
      Bool.eq_false_iff.mpr fun h0 ↦ hnot01 iB ⟨h0, hiB⟩
    refine ⟨ℓ, fun _ ↦ Finset.mem_univ _, ?_,
      ⟨eqv iA, by simp [ℓ, labelAt, hiA]⟩,
      ⟨eqv iB, by simp [ℓ, labelAt, hiB0, hiB]⟩⟩
    intro u w hadj
    let i := eqv.symm u
    let j := eqv.symm w
    have hu_eq : (u : ℕ) = G.distinctVertices[i.1] := by
      have h := G.vertexEquiv_apply i
      rw [Equiv.apply_symm_apply, list_getD_eq_getElem _ _ i.2] at h
      exact h
    have hw_eq : (w : ℕ) = G.distinctVertices[j.1] := by
      have h := G.vertexEquiv_apply j
      rw [Equiv.apply_symm_apply, list_getD_eq_getElem _ _ j.2] at h
      exact h
    have hadjB : G.adjBool G.distinctVertices[i.1] G.distinctVertices[j.1] = true := by
      rw [Cslib.Complexity.Graph.adjBool_eq_true_iff, ← hu_eq, ← hw_eq]
      exact hadj
    have hpair : ∀ c ∈ scsPairClauses G (G.distinctVertices[i.1], i.1)
        (G.distinctVertices[j.1], j.1), c.eval σ = true := by
      intro c hc
      refine heval c (List.mem_append_right _ ?_)
      refine List.mem_flatMap.mpr ⟨(G.distinctVertices[i.1], i.1),
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.2), ?_⟩
      exact List.mem_flatMap.mpr ⟨(G.distinctVertices[j.1], j.1),
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem j.2), hc⟩
    change (labelAt i).compatible (labelAt j) = true
    have hsi := hlabel_spec i
    have hsj := hlabel_spec j
    cases hli : labelAt i <;> cases hlj : labelAt j <;> try rfl
    · have h0 := hsi.1 hli; have h1 := hsj.2.1 hlj
      have hcl := hpair [(scsVar 0 i.1, false), (scsVar 1 j.1, false)]
        (by simp [scsPairClauses, hadjB])
      simp [Clause.eval, Literal.eval, h0, h1] at hcl
    · have h1 := hsi.2.1 hli; have h0 := hsj.1 hlj
      have hcl := hpair [(scsVar 1 i.1, false), (scsVar 0 j.1, false)]
        (by simp [scsPairClauses, hadjB])
      simp [Clause.eval, Literal.eval, h1, h0] at hcl
    · have h2i := hsi.2.2 hli; have h2j := hsj.2.2 hlj
      have hcl := hpair [(scsVar 2 i.1, false), (scsVar 2 j.1, false)]
        (by simp [scsPairClauses, hadjB])
      simp [Clause.eval, Literal.eval, h2i, h2j] at hcl
  · rintro ⟨ℓ, hℓ⟩
    obtain ⟨vA, hvA⟩ := hℓ.exists_A
    obtain ⟨vB, hvB⟩ := hℓ.exists_B
    let iA : Fin n := eqv.symm vA
    let iB : Fin n := eqv.symm vB
    let labelAt (i : ℕ) : SCSLabel :=
      if hi : i < n then ℓ (eqv ⟨i, hi⟩) else .S
    let σ (x : ℕ) : Bool :=
      match x % 5, x / 5 with
      | 0, i => decide (labelAt i = .A)
      | 1, i => decide (labelAt i = .B)
      | 2, i => decide (labelAt i = .S)
      | 3, i => decide (iA.1 < i)
      | _, i => decide (iB.1 < i)
    have hσ0 (i : ℕ) : σ (scsVar 0 i) = decide (labelAt i = .A) := by
      dsimp only [σ, scsVar]
      rw [show (5 * i + 0) % 5 = 0 by omega, show (5 * i + 0) / 5 = i by omega]; rfl
    have hσ1 (i : ℕ) : σ (scsVar 1 i) = decide (labelAt i = .B) := by
      dsimp only [σ, scsVar]
      rw [show (5 * i + 1) % 5 = 1 by omega, show (5 * i + 1) / 5 = i by omega]; rfl
    have hσ2 (i : ℕ) : σ (scsVar 2 i) = decide (labelAt i = .S) := by
      dsimp only [σ, scsVar]
      rw [show (5 * i + 2) % 5 = 2 by omega, show (5 * i + 2) / 5 = i by omega]; rfl
    have hσ3 (i : ℕ) : σ (scsVar 3 i) = decide (iA.1 < i) := by
      dsimp only [σ, scsVar]
      rw [show (5 * i + 3) % 5 = 3 by omega, show (5 * i + 3) / 5 = i by omega]; rfl
    have hσ4 (i : ℕ) : σ (scsVar 4 i) = decide (iB.1 < i) := by
      dsimp only [σ, scsVar]
      rw [show (5 * i + 4) % 5 = 4 by omega, show (5 * i + 4) / 5 = i by omega]; rfl
    refine ⟨σ, (CNF.eval_eq_true_iff _ _).mpr fun c hc ↦ ?_⟩
    simp only [graphSCSToThreeSAT, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ((rfl | rfl | rfl | rfl) | ⟨⟨u, i⟩, hui, hc⟩) |
      ⟨⟨u, i⟩, hui, ⟨w, j⟩, hwj, hc⟩
    · simp [Clause.eval, Literal.eval, hσ3]
    · simp only [Clause.eval_cons, Literal.eval_mk, beq_true, Clause.eval_nil, Bool.or_false,
        hσ3, decide_eq_true_eq]
      exact iA.2
    · simp [Clause.eval, Literal.eval, hσ4]
    · simp only [Clause.eval_cons, Literal.eval_mk, beq_true, Clause.eval_nil, Bool.or_false,
        hσ4, decide_eq_true_eq]
      exact iB.2
    · have hi : i < n :=
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hui)).1
      simp only [scsVertexClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · cases hli : labelAt i <;> simp [Clause.eval, Literal.eval, hσ0, hσ1, hσ2, hli]
      · cases hli : labelAt i <;> simp [Clause.eval, Literal.eval, hσ0, hσ1, hli]
      · cases hli : labelAt i <;> simp [Clause.eval, Literal.eval, hσ0, hσ2, hli]
      · cases hli : labelAt i <;> simp [Clause.eval, Literal.eval, hσ1, hσ2, hli]
      · simp only [Clause.eval, Literal.eval, hσ3, hσ0, List.any_cons, List.any_nil,
          Bool.or_false, Bool.or_eq_true, beq_iff_eq, decide_eq_false_iff_not, decide_eq_true_eq]
        by_cases hlt : iA.1 < i + 1
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inr (Or.inl hlt')
          · refine Or.inr (Or.inr ?_)
            have hfin : (⟨i, hi⟩ : Fin n) = iA := Fin.ext heq.symm
            simp [labelAt, hi, hfin, iA, hvA]
        · exact Or.inl hlt
      · simp only [Clause.eval, Literal.eval, hσ4, hσ1, List.any_cons, List.any_nil,
          Bool.or_false, Bool.or_eq_true, beq_iff_eq, decide_eq_false_iff_not, decide_eq_true_eq]
        by_cases hlt : iB.1 < i + 1
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inr (Or.inl hlt')
          · refine Or.inr (Or.inr ?_)
            have hfin : (⟨i, hi⟩ : Fin n) = iB := Fin.ext heq.symm
            simp [labelAt, hi, hfin, iB, hvB]
        · exact Or.inl hlt
    · dsimp only [scsPairClauses] at hc
      have hui' : G.distinctVertices[i]? = some u := List.mem_zipIdx_iff_getElem?.mp hui
      have hwj' : G.distinctVertices[j]? = some w := List.mem_zipIdx_iff_getElem?.mp hwj
      obtain ⟨hi, hu_eq⟩ := List.getElem?_eq_some_iff.mp hui'
      obtain ⟨hj, hw_eq⟩ := List.getElem?_eq_some_iff.mp hwj'
      split_ifs at hc with hadjB
      · have hadj_ind : G.induced.Adj (eqv ⟨i, hi⟩) (eqv ⟨j, hj⟩) := by
          rw [Cslib.Complexity.Graph.induced_adj, G.vertexEquiv_apply, G.vertexEquiv_apply,
            list_getD_eq_getElem _ _ hi, list_getD_eq_getElem _ _ hj, hu_eq, hw_eq]
          exact (G.adjBool_eq_true_iff u w).mp hadjB
        have hcomp := hℓ.adj_compatible hadj_ind
        have hli : labelAt i = ℓ (eqv ⟨i, hi⟩) := dite_eq_left hi
        have hlj : labelAt j = ℓ (eqv ⟨j, hj⟩) := dite_eq_left hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        · simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil]
          rw [hσ0, hσ1, hli, hlj]
          cases ha : ℓ (eqv ⟨i, hi⟩) <;> cases hb : ℓ (eqv ⟨j, hj⟩) <;> simp_all
        · simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil]
          rw [hσ1, hσ0, hli, hlj]
          cases ha : ℓ (eqv ⟨i, hi⟩) <;> cases hb : ℓ (eqv ⟨j, hj⟩) <;> simp_all
        · simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil]
          rw [hσ2, hσ2, hli, hlj]
          cases ha : ℓ (eqv ⟨i, hi⟩) <;> cases hb : ℓ (eqv ⟨j, hj⟩) <;> simp_all
      · simp at hc

/-- `StableCutset` reduces to `ThreeSAT` in polynomial time on multi-tape Turing machines. -/
theorem polyTimeReducible_StableCutset_ThreeSAT :
    Cslib.Complexity.PolyTimeReducible Cslib.Complexity.encGraph Cslib.Complexity.encCNF
      StableCutset Cslib.Complexity.ThreeSAT :=
  ⟨graphSCSToThreeSAT, computableInPolyTime_graphSCSToThreeSAT, fun G ↦ by
    rw [← Cslib.Complexity.KSAT_three, mem_KSAT_three_graphSCSToThreeSAT_iff]⟩

/-- `StableCutset` belongs to `NP` under `Cslib.Complexity.encGraph`. -/
theorem StableCutset_mem_NP :
    StableCutset ∈ Cslib.Complexity.NP Cslib.Complexity.encGraph :=
  polyTimeReducible_StableCutset_ThreeSAT.mem_NP Cslib.Complexity.ThreeSAT.mem_NP

/-- `StableCutset` is decidable in subexponential time (hence `O*(b^n)` for every `b > 1`) in
`Graph.numVertices` on multi-tape Turing machines. -/
theorem decidableInSubexpTime_StableCutset :
    Cslib.Complexity.DecidableInSubexpTime StableCutset Cslib.Complexity.encGraph
      Graph.numVertices :=
  Cslib.Complexity.DecidableInSubexpTime.of_reduction
    computableInPolyTime_graphSCSToThreeSAT
    (fun G ↦ (mem_KSAT_three_graphSCSToThreeSAT_iff G).symm)
    numVars_graphSCSToThreeSAT_le
    (Cslib.Complexity.CountingNativeEndpoint.decidableInSubexpTime_KSAT 3)

/-- **Theorem 3** (`annotationandcsp.tex:61-64`): `StableCutset` is decidable in time
`O*(1.3645^n)` (where `n = Graph.numVertices G` and `2 ^ (Real.logb 2 1.3645 * n) = 1.3645 ^ n`)
on multi-tape Turing machines. -/
theorem decidableInExpTime_StableCutset_13645 :
    Cslib.Complexity.DecidableInExpTime StableCutset Cslib.Complexity.encGraph
      Graph.numVertices (Real.logb 2 (1.3645 : ℝ)) := by
  refine decidableInSubexpTime_StableCutset _ ?_
  exact Real.logb_pos (by norm_num) (by norm_num)

/-! ### Linear-Variable 3-CNF Encoding of `ThreeColoring` (for Section 7) -/

/-- Variable numbering `3 * i + c` (`c ∈ {0, 1, 2}`) for the `3 * n`-variable 3-CNF encoding of
`Cslib.Complexity.ThreeColoring`. -/
def colVar (c i : ℕ) : ℕ := 3 * i + c

@[fun_prop]
theorem computableInPolyTime_colVar (c : ℕ) {γ : Type} {enc : γ ↪ List Bool}
    {i : γ → ℕ} (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ colVar c (i x)) enc encNat := by
  unfold colVar
  exact ComputableInPolyTime.unary_to_binary.comp (by fun_prop)

theorem colVar_div_three {c : ℕ} (hc : c < 3) (i : ℕ) : colVar c i / 3 = i := by
  unfold colVar; omega

theorem colVar_mod_three {c : ℕ} (hc : c < 3) (i : ℕ) : colVar c i % 3 = c := by
  unfold colVar; omega

theorem colVar_lt {c i n : ℕ} (hc : c < 3) (hi : i < n) : colVar c i < 3 * n + 3 := by
  unfold colVar; omega

/-! ## Non-Vacuity Witness for Section 3 -/

/-- 3-vertex path `P_3` (`0 - 1 - 2`), serving as a concrete non-vacuity witness for Section 3. -/
def pathThreeGraph : _root_.SimpleGraph (Fin 3) :=
  _root_.SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

/-- Non-vacuity witness for Section 3: the 3-vertex path `P_3` is connected, satisfies the
hypotheses of `hasStableCutset_iff_exists_seeded_32CSP`, and admits a valid annotated stable
cutset (`0 ↦ A`, `1 ↦ S`, `2 ↦ B`). -/
theorem pathThree_hasAnnotatedSCS :
    pathThreeGraph.Connected ∧ HasAnnotatedSCS pathThreeGraph fullAnnotation := by
  refine ⟨?_, fun i ↦ if i = 0 then .A else if i = 1 then .S else .B,
    fun _ ↦ Finset.mem_univ _, ?_, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩⟩
  · refine ⟨fun u v ↦ ?_⟩
    have h01 : pathThreeGraph.Adj 0 1 := by simp [pathThreeGraph, _root_.SimpleGraph.fromRel_adj]
    have h12 : pathThreeGraph.Adj 1 2 := by simp [pathThreeGraph, _root_.SimpleGraph.fromRel_adj]
    have hr0 : ∀ w : Fin 3, pathThreeGraph.Reachable 0 w := by
      intro w
      fin_cases w
      · exact .refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    exact (hr0 u).symm.trans (hr0 v)
  · intro u v hadj
    fin_cases u <;> fin_cases v <;>
      simp_all [pathThreeGraph, _root_.SimpleGraph.fromRel_adj, SCSLabel.compatible]

end Papers.arxiv_2510_09432



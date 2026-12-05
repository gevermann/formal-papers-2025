module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ColorRefinementDistinguish
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Colour Refinement and the Reverse-Engineering Step Lemma

This module formalizes Section 3 (`sec:colref`: Colour Refinement, Observation `obs:maxdeg2`,
Lemma `rmk:work-backwards` including Equation `eq:equal-diff`, and Lemma `lem:complement`) and the
vertex-partition and degree-balance API of Sandra Kiefer and T. Devini de Mel,
*A Classification of Long-Refinement Graphs for Colour Refinement* (`arXiv:2510.20802`), under
standard Lean axioms.

Canonical color-refinement definitions are imported directly from
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.ColorRefinement`, and the textbook
iteration-number, complement-invariance, and basic long-refinement theorems are imported from
`PaperLib.Combinatorics.SimpleGraph.ColorRefinementIteration`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset Cslib.SetPartition PaperLib

/-! ### Section 3: Colour Refinement definitions and partition API -/

/-- The type of colors produced after `i` iterations of Colour Refinement starting from initial
colors in `α` (Definition 2.1, `main.tex:108-112`; Definition 3.1, `main.tex:496-500`), recalled
directly from `CslibFrontier`. -/
abbrev RefinementColor (α : Type*) (i : ℕ) : Type _ :=
  SimpleGraph.RefinementColor α i

/-- One step of Colour Refinement mapping `v` to `(χ v, {{χ u | {u, v} ∈ E(G)}})`
(Definition 3.1, `main.tex:496-500`). -/
abbrev refineColoring {V β : Type*} (G : SimpleGraph V) [G.LocallyFinite] (χ : V → β) (v : V) :
    β × Multiset β :=
  G.refineColoring χ v

/-- The vertex coloring `χ^i` after `i` iterations of Colour Refinement on `(G, λ)`
(Definition 2.1, `main.tex:108-112`; Definition 3.1, `main.tex:496-500`). -/
abbrev refinementColoring {V α : Type*} (G : SimpleGraph V) [G.LocallyFinite] (χ₀ : V → α)
    (i : ℕ) : V → RefinementColor α i :=
  G.refinementColoring χ₀ i

/-- A vertex coloring `λ` is stable if one round of Colour Refinement does not split any color
class (`main.tex:503`). -/
abbrev IsStableColoring {V β : Type*} (G : SimpleGraph V) [G.LocallyFinite] (χ : V → β) : Prop :=
  G.IsEquitable χ

/-- The multiset of vertex colors in iteration `i` of Colour Refinement (`main.tex:1668`). -/
abbrev colorHistogram {V α : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (χ₀ : V → α) (i : ℕ) : Multiset (RefinementColor α i) :=
  G.colorHistogram χ₀ i

/-- The iteration number `WL₁(G, λ)` of Colour Refinement on `(G, λ)`: the minimal `j` such that
`π^{j+1} = π^j` (`main.tex:503`). -/
noncomputable abbrev wl1Coloring {V α : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (χ₀ : V → α) : ℕ :=
  PaperLib.SimpleGraph.refinementIteration G χ₀

/-- The output coloring `χ_{G, λ} := χ^{WL₁(G, λ)}` of Colour Refinement on `(G, λ)`
(`main.tex:116, 503`). -/
noncomputable def crOutput {V α : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (χ₀ : V → α) : V → RefinementColor α (wl1Coloring G χ₀) :=
  G.refinementColoring χ₀ (wl1Coloring G χ₀)

/-- The monochromatic iteration number `WL₁(G)` of Colour Refinement on `G` (`main.tex:503`). -/
noncomputable abbrev wl1 {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] : ℕ :=
  PaperLib.SimpleGraph.uncoloredRefinementIteration G

/-- A finite simple graph `G` is a *long-refinement graph* if `WL₁(G) = |G| - 1` with `|G| ≥ 1`,
written `WL₁(G) + 1 = |G|` (`main.tex:118, 505`). -/
abbrev IsLongRefinement {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  PaperLib.SimpleGraph.IsLongRefinement G

section PartitionAndDegree

variable {V : Type*}

/-- The set `deg(G) := {deg(v) | v ∈ V(G)}` of vertex degrees occurring in `G`
(`main.tex:189, 478`). -/
def degreeSet [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] : Finset ℕ :=
  univ.image (fun v ↦ G.degree v)

/-- The uncolored Colour Refinement coloring `χ^i_G` after `i` iterations (`main.tex:499`). -/
abbrev crColor (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) : V → RefinementColor Unit i :=
  G.refinementColoring (fun _ ↦ ()) i

theorem crColor_eq_refinementColoring (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) :
    crColor G i = G.refinementColoring (fun _ ↦ ()) i := rfl

/-- The color class of vertex `v` in iteration `i` of uncolored Colour Refinement
(`main.tex:483, 503`). -/
def colorClass [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) (v : V) : Finset V :=
  univ.filter (fun u ↦ crColor G i u = crColor G i v)

/-- The vertex partition `π^i_G` into color classes after `i` iterations of uncolored Colour
Refinement (`main.tex:116, 503`). -/
def colorPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) :
    Finset (Finset V) :=
  univ.image (colorClass G i)

/-- Partition refinement `P₁ ≼ P₂`: every class of `P₁` is a subset of some class of `P₂`
(`main.tex:475`). -/
def RefinesPartition (P₁ P₂ : Finset (Finset V)) : Prop :=
  ∀ C ∈ P₁, ∃ D ∈ P₂, C ⊆ D

/-- External neighborhood `N(S) := (⋃_{v ∈ S} N(v)) \ S` of a vertex set `S` (`main.tex:477`). -/
def setNeighborhood [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (S : Finset V) :
    Finset V :=
  S.biUnion (fun v ↦ G.neighborFinset v) \ S

/-- A set `C'` is adjacent to `C` if `N(C) ∩ C' ≠ ∅` (`main.tex:477`). -/
def SetAdjacent [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (C C' : Finset V) : Prop :=
  (setNeighborhood G C ∩ C').Nonempty

/-- The degree `deg_{C'}(v) := |N(v) ∩ C'|` of vertex `v` into `C'` (`main.tex:526`). -/
@[expose] def degInto [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (C' : Finset V)
    (v : V) : ℕ :=
  (G.neighborFinset v ∩ C').card

theorem degInto_eq_card_inter [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (C' : Finset V) (v : V) : degInto G C' v = (G.neighborFinset v ∩ C').card := rfl

/-- The degree `deg_{C'}(C) ∈ ℕ ∪ {⊥}` (represented as `Option ℕ`, with `none` for `⊥`) of a
nonempty vertex set `C` into `C'`: `some d` if `deg_{C'}(u) = d` for all `u ∈ C`, and `none`
otherwise (`main.tex:527-533`). -/
noncomputable def classDeg [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (C C' : Finset V) : Option ℕ := by
  classical
  exact if h : ∃ d : ℕ, C.Nonempty ∧ ∀ u ∈ C, degInto G C' u = d then some h.choose else none

/-- The total degree `deg(C) := deg_{V(G)}(C)` of a vertex set `C` (`main.tex:534`). -/
noncomputable def classTotalDeg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (C : Finset V) : Option ℕ :=
  classDeg G C univ

/-- `C` is *balanced* with respect to `C'` if `deg_{C'}(C) ≠ ⊥` (`main.tex:534`). -/
def IsBalancedWrt [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (C C' : Finset V) : Prop :=
  (classDeg G C C').isSome

/-- `C` is *unbalanced* with respect to `C'` if `C` is nonempty and `deg_{C'}(C) = ⊥`
(`main.tex:534`). -/
def IsUnbalancedWrt [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (C C' : Finset V) :
    Prop :=
  C.Nonempty ∧ classDeg G C C' = none

/-- `C` is *unbalanced* in partition `π^i` if `deg_{C'}(C) = ⊥` for some `C' ∈ π^i`
(`main.tex:534, 537`). -/
def IsUnbalancedIn [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ)
    (C : Finset V) : Prop :=
  ∃ C' ∈ colorPartition G i, IsUnbalancedWrt G C C'

section BasicPartitionAPI

variable [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Characterization of `degreeSet` membership. -/
theorem mem_degreeSet {d : ℕ} : d ∈ degreeSet G ↔ ∃ v : V, G.degree v = d := by
  simp [degreeSet]

/-- Graph isomorphisms preserve `degreeSet`. -/
theorem degreeSet_eq_of_iso {W : Type*} [Fintype W] {H : SimpleGraph W}
    [H.LocallyFinite] (e : G ≃g H) : degreeSet G = degreeSet H := by
  have hdeg : ∀ v : V, H.degree (e v) = G.degree v := fun v ↦ e.degree_eq v
  ext d
  simp only [mem_degreeSet]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨e v, (hdeg v).trans hv⟩,
    fun ⟨w, hw⟩ ↦ ⟨e.symm w, by rw [← hdeg (e.symm w), e.apply_symm_apply, hw]⟩⟩

@[simp]
theorem mem_colorClass {i : ℕ} {u v : V} :
    u ∈ colorClass G i v ↔ crColor G i u = crColor G i v := by
  simp [colorClass]

theorem self_mem_colorClass (i : ℕ) (v : V) : v ∈ colorClass G i v := by
  simp

theorem colorClass_nonempty (i : ℕ) (v : V) : (colorClass G i v).Nonempty :=
  ⟨v, self_mem_colorClass i v⟩

theorem colorClass_eq_iff {i : ℕ} {u v : V} :
    colorClass G i u = colorClass G i v ↔ crColor G i u = crColor G i v := by
  refine ⟨fun h ↦ (mem_colorClass.1 (h ▸ self_mem_colorClass i u)), fun h ↦ ?_⟩
  ext x
  simp [h]

/-- At round `1`, two vertices lie in the same class of `π^1_G` iff they have equal degree. -/
theorem colorClass_one_eq_filter_degree (v : V) :
    colorClass G 1 v = univ.filter (fun u ↦ G.degree u = G.degree v) := by
  ext u
  simp [colorClass, crColor, PaperLib.SimpleGraph.refinementColoring_one_const_eq_iff]

/-- Each partition `π^j_G` refines `π^i_G` for `i ≤ j` (`π^{i+1} ≼ π^i`, `main.tex:503`). -/
theorem colorClass_subset_of_le {i j : ℕ} (hij : i ≤ j) (v : V) :
    colorClass G j v ⊆ colorClass G i v := fun _ hu ↦
  mem_colorClass.2 (SimpleGraph.refinementColoring_eq_of_le hij (mem_colorClass.1 hu))

/-- **Observation 3.2** (`obs:maxdeg2`, `main.tex:509-511`): There is no long-refinement graph `G`
with `deg(G) = {1, 2}`. -/
theorem obs_maxdeg2 (hdeg : degreeSet G = {1, 2}) : ¬ IsLongRefinement G := by
  have h1 : (1 : ℕ) ∈ degreeSet G := by rw [hdeg]; simp
  have h2 : (2 : ℕ) ∈ degreeSet G := by rw [hdeg]; simp
  obtain ⟨u, hu⟩ := mem_degreeSet.1 h1
  obtain ⟨v, hv⟩ := mem_degreeSet.1 h2
  have hne : u ≠ v := fun h ↦ by rw [h, hv] at hu; omega
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card_iff.2 ⟨u, v, hne⟩
  have hmax : ∀ w : V, G.degree w ≤ 2 := by
    intro w
    have hw : G.degree w ∈ ({1, 2} : Finset ℕ) := hdeg ▸ mem_degreeSet.2 ⟨w, rfl⟩
    simp only [mem_insert, mem_singleton] at hw
    omega
  exact PaperLib.SimpleGraph.not_isLongRefinement_of_maxDegree_le_two hcard hmax

/-- **Lemma 3.5** (`lem:complement`, `main.tex:554-556`): A finite simple graph `G` is a
long-refinement graph if and only if its edge complement `Gᶜ` is a long-refinement graph. -/
theorem lem_complement [Gᶜ.LocallyFinite] :
    IsLongRefinement G ↔ IsLongRefinement Gᶜ :=
  (PaperLib.SimpleGraph.isLongRefinement_compl_iff (G := G)).symm

end BasicPartitionAPI

section ColorPartitionAPI

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

theorem mem_colorPartition_iff {i : ℕ} {C : Finset V} :
    C ∈ colorPartition G i ↔ ∃ v : V, colorClass G i v = C := by
  simp [colorPartition]

theorem colorClass_mem_colorPartition (i : ℕ) (v : V) :
    colorClass G i v ∈ colorPartition G i :=
  mem_colorPartition_iff.2 ⟨v, rfl⟩

theorem nonempty_of_mem_colorPartition {i : ℕ} {C : Finset V} (hC : C ∈ colorPartition G i) :
    C.Nonempty := by
  obtain ⟨v, rfl⟩ := mem_colorPartition_iff.1 hC
  exact colorClass_nonempty i v

theorem eq_colorClass_of_mem {i : ℕ} {C : Finset V} (hC : C ∈ colorPartition G i) {u : V}
    (hu : u ∈ C) : colorClass G i u = C := by
  obtain ⟨v, rfl⟩ := mem_colorPartition_iff.1 hC
  exact colorClass_eq_iff.2 (mem_colorClass.1 hu)

theorem disjoint_of_mem_colorPartition {i : ℕ} {C D : Finset V}
    (hC : C ∈ colorPartition G i) (hD : D ∈ colorPartition G i) (hne : C ≠ D) :
    Disjoint C D := by
  rw [disjoint_left]
  intro u huC huD
  exact hne ((eq_colorClass_of_mem hC huC).symm.trans (eq_colorClass_of_mem hD huD))

theorem biUnion_colorPartition (i : ℕ) :
    (colorPartition G i).biUnion id = univ := by
  ext v
  simp only [mem_biUnion, id_eq, mem_univ, iff_true]
  exact ⟨colorClass G i v, colorClass_mem_colorPartition i v, self_mem_colorClass i v⟩

theorem sum_card_colorPartition (i : ℕ) :
    ∑ C ∈ colorPartition G i, C.card = Fintype.card V := by
  have hpw : ((colorPartition G i : Set (Finset V))).PairwiseDisjoint id :=
    fun _ hC _ hD hne ↦ disjoint_of_mem_colorPartition hC hD hne
  have hcb := Finset.card_biUnion (s := colorPartition G i) (t := id) hpw
  rw [biUnion_colorPartition, card_univ] at hcb
  exact hcb.symm

/-- The cardinality of `π^i_G` equals `blocks (Setoid.ker χ^i_G)`. -/
theorem card_colorPartition_eq_blocks (i : ℕ) :
    (colorPartition G i).card = blocks (Setoid.ker (crColor G i)) := by
  classical
  rw [blocks_ker, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]
  refine Finset.card_bij (fun C hC ↦ crColor G i (nonempty_of_mem_colorPartition hC).choose)
    (fun _ _ ↦ mem_image.2 ⟨_, mem_univ _, rfl⟩) (fun C₁ h₁ C₂ h₂ heq ↦ ?_)
    (fun c hc ↦ ?_)
  · let u₁ := (nonempty_of_mem_colorPartition h₁).choose
    let u₂ := (nonempty_of_mem_colorPartition h₂).choose
    have hu₁ : u₁ ∈ C₁ := (nonempty_of_mem_colorPartition h₁).choose_spec
    have hu₂ : u₂ ∈ C₂ := (nonempty_of_mem_colorPartition h₂).choose_spec
    rw [← eq_colorClass_of_mem h₁ hu₁, ← eq_colorClass_of_mem h₂ hu₂, colorClass_eq_iff]
    exact heq
  · obtain ⟨v, _, rfl⟩ := mem_image.1 hc
    have hcv : colorClass G i v ∈ colorPartition G i := colorClass_mem_colorPartition i v
    refine ⟨colorClass G i v, hcv, ?_⟩
    exact mem_colorClass.1 (nonempty_of_mem_colorPartition hcv).choose_spec

/-- At round `0`, `π^0_G = {V(G)}` when `V` is nonempty. -/
theorem colorPartition_zero [Nonempty V] : colorPartition G 0 = {univ} := by
  have hcl : ∀ v : V, colorClass G 0 v = univ := fun v ↦ by
    ext u; simp only [mem_colorClass, mem_univ, iff_true, crColor]; rfl
  ext C
  simp only [mem_colorPartition_iff, mem_singleton, hcl]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨Classical.arbitrary V, h.symm⟩⟩

/-- Successive Colour Refinement partitions satisfy `π^{i+1} ≼ π^i` (`main.tex:116, 503`). -/
theorem refinesPartition_colorPartition_succ (i : ℕ) :
    RefinesPartition (colorPartition G (i + 1)) (colorPartition G i) := by
  intro C hC
  obtain ⟨v, rfl⟩ := mem_colorPartition_iff.1 hC
  exact ⟨colorClass G i v, colorClass_mem_colorPartition i v,
    colorClass_subset_of_le (Nat.le_succ i) v⟩

/-- Two vertices in iteration `i + 1` share a color iff they share a color in iteration `i` and
have the same `degInto` every class of `π^i_G` (`main.tex:502`). -/
theorem crColor_succ_eq_iff (i : ℕ) (u v : V) :
    crColor G (i + 1) u = crColor G (i + 1) v ↔
      crColor G i u = crColor G i v ∧
        ∀ C' ∈ colorPartition G i, degInto G C' u = degInto G C' v := by
  classical
  have hs := SimpleGraph.refinementColoring_succ (G := G) (χ₀ := fun _ ↦ ()) i
  have heq : (crColor G (i + 1) u = crColor G (i + 1) v) ↔
      G.refineColoring (G.refinementColoring (fun _ ↦ ()) i) u =
        G.refineColoring (G.refinementColoring (fun _ ↦ ()) i) v := by
    dsimp only [crColor]; rw [congrFun hs u, congrFun hs v]; rfl
  rw [heq, SimpleGraph.refineColoring_eq_refineColoring_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Multiset.ext]
  have hfilt : ∀ (x w : V),
      G.neighborFinset x ∩ colorClass G i w =
        (G.neighborFinset x).filter (G.refinementColoring (fun _ ↦ ()) i · =
          G.refinementColoring (fun _ ↦ ()) i w) := by
    intro x w; ext z
    simp only [mem_inter, mem_colorClass, mem_filter, crColor]
  constructor
  · intro h C' hC'
    obtain ⟨w, rfl⟩ := mem_colorPartition_iff.1 hC'
    have hw := h (G.refinementColoring (fun _ ↦ ()) i w)
    rw [Multiset.count_map, Multiset.count_map] at hw
    rw [degInto, degInto, hfilt, hfilt, Finset.card_def, Finset.card_def, Finset.filter_val,
      Finset.filter_val]
    rw [Multiset.filter_congr (s := (G.neighborFinset u).val) (fun _ _ ↦ eq_comm),
      Multiset.filter_congr (s := (G.neighborFinset v).val) (fun _ _ ↦ eq_comm)] at hw
    exact hw
  · intro h c
    rw [Multiset.count_map, Multiset.count_map]
    by_cases hex : ∃ w : V, G.refinementColoring (fun _ ↦ ()) i w = c
    · obtain ⟨w, rfl⟩ := hex
      have hw := h (colorClass G i w) (colorClass_mem_colorPartition i w)
      rw [degInto, degInto, hfilt, hfilt, Finset.card_def, Finset.card_def, Finset.filter_val,
        Finset.filter_val] at hw
      rw [Multiset.filter_congr (s := (G.neighborFinset u).val) (fun _ _ ↦ eq_comm),
        Multiset.filter_congr (s := (G.neighborFinset v).val) (fun _ _ ↦ eq_comm)]
      exact hw
    · push Not at hex
      have e1 : ((G.neighborFinset u).val.filter
          (c = G.refinementColoring (fun _ ↦ ()) i ·)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]; exact fun z _ hz ↦ hex z hz.symm
      have e2 : ((G.neighborFinset v).val.filter
          (c = G.refinementColoring (fun _ ↦ ()) i ·)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]; exact fun z _ hz ↦ hex z hz.symm
      rw [e1, e2]

end ColorPartitionAPI

/-! ### Semantic API for `degInto`, `classDeg`, `IsBalancedWrt`, and `IsUnbalancedWrt` -/

section DegAndBalanceAPI

variable [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

@[simp]
theorem degInto_univ [Fintype V] (v : V) : degInto G univ v = G.degree v := by
  simp [degInto, G.card_neighborFinset_eq_degree]

@[simp]
theorem degInto_empty (v : V) : degInto G ∅ v = 0 := by
  simp [degInto]

theorem degInto_singleton [DecidableRel G.Adj] (u v : V) :
    degInto G {u} v = if G.Adj v u then 1 else 0 := by
  simp only [degInto]
  split_ifs with h
  · have : G.neighborFinset v ∩ {u} = {u} := by
      ext x; simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_singleton]
      exact ⟨And.right, fun hx ↦ ⟨hx ▸ h, hx⟩⟩
    rw [this, card_singleton]
  · have : G.neighborFinset v ∩ {u} = ∅ := by
      ext x; simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_singleton, notMem_empty,
        iff_false, not_and]
      rintro hvx rfl; exact h hvx
    rw [this, card_empty]

theorem degInto_union {A B : Finset V} (hAB : Disjoint A B) (v : V) :
    degInto G (A ∪ B) v = degInto G A v + degInto G B v := by
  simp only [degInto, inter_union_distrib_left]
  exact card_union_of_disjoint (hAB.mono inter_subset_right inter_subset_right)

theorem degInto_biUnion {ι : Type*} (s : Finset ι) (f : ι → Finset V)
    (hd : (s : Set ι).PairwiseDisjoint f) (v : V) :
    degInto G (s.biUnion f) v = ∑ x ∈ s, degInto G (f x) v := by
  simp only [degInto, inter_biUnion]
  refine Finset.card_biUnion fun a ha b hb hab ↦ ?_
  exact (hd ha hb hab).mono inter_subset_right inter_subset_right

theorem degInto_mono {A B : Finset V} (hAB : A ⊆ B) (v : V) :
    degInto G A v ≤ degInto G B v :=
  card_le_card (inter_subset_inter_left hAB)

theorem degInto_le_degree (C' : Finset V) (v : V) : degInto G C' v ≤ G.degree v :=
  (card_le_card inter_subset_left).trans (by rw [G.card_neighborFinset_eq_degree])

theorem degInto_le_card (C' : Finset V) (v : V) : degInto G C' v ≤ C'.card :=
  card_le_card inter_subset_right

theorem degInto_le_pred_card_of_mem {C' : Finset V} {v : V} (hv : v ∈ C') :
    degInto G C' v ≤ C'.card - 1 := by
  have hsub : G.neighborFinset v ∩ C' ⊆ C'.erase v := fun x hx ↦ by
    obtain ⟨hvx, hxC⟩ := mem_inter.1 hx
    exact mem_erase.2 ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).1 hvx)).symm, hxC⟩
  exact (card_le_card hsub).trans (by rw [card_erase_of_mem hv])

/-- Exact characterization of `classDeg G C C' = some d`. -/
theorem classDeg_eq_some_iff {C C' : Finset V} {d : ℕ} :
    classDeg G C C' = some d ↔ C.Nonempty ∧ ∀ u ∈ C, degInto G C' u = d := by
  classical
  simp only [classDeg]
  split_ifs with h
  · simp only [Option.some.injEq]
    obtain ⟨hC, hd⟩ := h.choose_spec
    refine ⟨fun heq ↦ ⟨hC, fun u hu ↦ heq ▸ hd u hu⟩, fun ⟨_, hd'⟩ ↦ ?_⟩
    obtain ⟨u, hu⟩ := hC
    exact (hd u hu).symm.trans (hd' u hu)
  · simp only [false_iff]
    exact fun hd ↦ h ⟨d, hd⟩

/-- Exact characterization of `classTotalDeg G C = some d`. -/
theorem classTotalDeg_eq_some_iff [Fintype V] {C : Finset V} {d : ℕ} :
    classTotalDeg G C = some d ↔ C.Nonempty ∧ ∀ u ∈ C, G.degree u = d := by
  simp [classTotalDeg, classDeg_eq_some_iff]

/-- Exact characterization of `IsBalancedWrt G C C'`. -/
theorem isBalancedWrt_iff {C C' : Finset V} :
    IsBalancedWrt G C C' ↔ C.Nonempty ∧ ∃ d : ℕ, ∀ u ∈ C, degInto G C' u = d := by
  rw [IsBalancedWrt, Option.isSome_iff_exists]
  simp only [classDeg_eq_some_iff]
  exact ⟨fun ⟨d, hC, hd⟩ ↦ ⟨hC, d, hd⟩, fun ⟨hC, d, hd⟩ ↦ ⟨d, hC, hd⟩⟩

/-- Exact characterization of `IsUnbalancedWrt G C C'`: two vertices of `C` have distinct
degrees into `C'`. -/
theorem isUnbalancedWrt_iff {C C' : Finset V} :
    IsUnbalancedWrt G C C' ↔ ∃ u ∈ C, ∃ v ∈ C, degInto G C' u ≠ degInto G C' v := by
  classical
  rw [IsUnbalancedWrt, Option.eq_none_iff_forall_not_mem]
  constructor
  · rintro ⟨⟨u, hu⟩, hnone⟩
    have hnot := hnone (degInto G C' u)
    rw [Option.mem_def, classDeg_eq_some_iff] at hnot
    push Not at hnot
    obtain ⟨v, hv, hne⟩ := hnot ⟨u, hu⟩
    exact ⟨v, hv, u, hu, hne⟩
  · rintro ⟨u, hu, v, hv, hne⟩
    refine ⟨⟨u, hu⟩, fun d hd ↦ ?_⟩
    rw [Option.mem_def, classDeg_eq_some_iff] at hd
    exact hne ((hd.2 u hu).trans (hd.2 v hv).symm)

theorem not_isBalancedWrt_of_isUnbalancedWrt {C C' : Finset V}
    (h : IsUnbalancedWrt G C C') : ¬ IsBalancedWrt G C C' := by
  rw [IsBalancedWrt, h.2]; simp

theorem isBalancedWrt_or_isUnbalancedWrt {C : Finset V} (hC : C.Nonempty) (C' : Finset V) :
    IsBalancedWrt G C C' ∨ IsUnbalancedWrt G C C' := by
  cases h : classDeg G C C' with
  | none => exact Or.inr ⟨hC, h⟩
  | some d => exact Or.inl (by simp [IsBalancedWrt, h])

theorem classDeg_subset {C₁ C₂ C' : Finset V} {d : ℕ} (hsub : C₁ ⊆ C₂) (hne : C₁.Nonempty)
    (h : classDeg G C₂ C' = some d) : classDeg G C₁ C' = some d :=
  classDeg_eq_some_iff.2 ⟨hne, fun u hu ↦ (classDeg_eq_some_iff.1 h).2 u (hsub hu)⟩

theorem classDeg_union_right {C A B : Finset V} {a b : ℕ} (hAB : Disjoint A B)
    (hA : classDeg G C A = some a) (hB : classDeg G C B = some b) :
    classDeg G C (A ∪ B) = some (a + b) := by
  obtain ⟨hC, ha⟩ := classDeg_eq_some_iff.1 hA
  obtain ⟨_, hb⟩ := classDeg_eq_some_iff.1 hB
  exact classDeg_eq_some_iff.2 ⟨hC, fun u hu ↦ by rw [degInto_union hAB, ha u hu, hb u hu]⟩

theorem classDeg_union_left {A B C' : Finset V} {d : ℕ}
    (hA : classDeg G A C' = some d) (hB : classDeg G B C' = some d) :
    classDeg G (A ∪ B) C' = some d := by
  obtain ⟨hAn, ha⟩ := classDeg_eq_some_iff.1 hA
  obtain ⟨_, hb⟩ := classDeg_eq_some_iff.1 hB
  exact classDeg_eq_some_iff.2 ⟨hAn.mono subset_union_left, fun u hu ↦ by
    rcases mem_union.1 hu with h | h
    · exact ha u h
    · exact hb u h⟩

/-- Double-counting edges between two vertex sets:
`∑_{u ∈ C} deg_{C'}(u) = ∑_{v ∈ C'} deg_C(v)`. -/
theorem sum_degInto_comm (C C' : Finset V) :
    ∑ u ∈ C, degInto G C' u = ∑ v ∈ C', degInto G C v := by
  classical
  have h1 : ∀ A B : Finset V,
      ∑ u ∈ A, degInto G B u = ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
    intro A B
    refine sum_congr rfl fun u _ ↦ ?_
    rw [sum_boole, Nat.cast_id, degInto]
    congr 1; ext v; simp [and_comm]
  rw [h1 C C', h1 C' C, sum_comm]
  exact sum_congr rfl fun v _ ↦ sum_congr rfl fun u _ ↦ by simp [G.adj_comm]

/-- If `deg_{C'}(C) = d` and `deg_C(C') = d'`, then `|C| · d = |C'| · d'`. -/
theorem card_mul_eq_of_classDeg {C C' : Finset V} {d d' : ℕ}
    (h1 : classDeg G C C' = some d) (h2 : classDeg G C' C = some d') :
    C.card * d = C'.card * d' := by
  have s1 : ∑ u ∈ C, degInto G C' u = C.card * d := by
    rw [sum_congr rfl fun u hu ↦ (classDeg_eq_some_iff.1 h1).2 u hu, sum_const, smul_eq_mul]
  have s2 : ∑ v ∈ C', degInto G C v = C'.card * d' := by
    rw [sum_congr rfl fun v hv ↦ (classDeg_eq_some_iff.1 h2).2 v hv, sum_const, smul_eq_mul]
  rw [← s1, ← s2, sum_degInto_comm]

/-- Every singleton `{s}` is balanced with respect to every set `C'`. -/
theorem classDeg_singleton_left (s : V) (C' : Finset V) :
    classDeg G {s} C' = some (degInto G C' s) :=
  classDeg_eq_some_iff.2 ⟨singleton_nonempty s, fun u hu ↦ by rw [mem_singleton.1 hu]⟩

/-- Any balanced degree into a set `C'` is at most `|C'|`. -/
theorem le_card_of_classDeg_eq_some {C C' : Finset V} {d : ℕ}
    (h : classDeg G C C' = some d) : d ≤ C'.card := by
  obtain ⟨⟨u, hu⟩, hd⟩ := classDeg_eq_some_iff.1 h
  rw [← hd u hu]
  exact degInto_le_card C' u

/-- Every pair `P` (`|P| = 2`) is balanced with respect to itself, with `deg_P(P) ∈ {0, 1}`. -/
theorem classDeg_pair_self {P : Finset V} (hP : P.card = 2) :
    classDeg G P P = some 0 ∨ classDeg G P P = some 1 := by
  classical
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hP
  have hdu : degInto G {u, v} u = if G.Adj u v then 1 else 0 := by
    change degInto G ({u} ∪ {v}) u = _
    rw [degInto_union (disjoint_singleton.2 huv), degInto_singleton, degInto_singleton]
    simp
  have hdv : degInto G {u, v} v = if G.Adj u v then 1 else 0 := by
    change degInto G ({u} ∪ {v}) v = _
    rw [degInto_union (disjoint_singleton.2 huv), degInto_singleton, degInto_singleton]
    simp [G.adj_comm]
  by_cases ha : G.Adj u v
  · right
    refine classDeg_eq_some_iff.2 ⟨by simp, fun x hx ↦ ?_⟩
    rcases mem_insert.1 hx with rfl | hx'
    · rw [hdu]; simp [ha]
    · rw [mem_singleton.1 hx', hdv]; simp [ha]
  · left
    refine classDeg_eq_some_iff.2 ⟨by simp, fun x hx ↦ ?_⟩
    rcases mem_insert.1 hx with rfl | hx'
    · rw [hdu]; simp [ha]
    · rw [mem_singleton.1 hx', hdv]; simp [ha]

/-- `SetAdjacent G C C'` for disjoint `C, C'` holds iff `∃ u ∈ C, ∃ v ∈ C', G.Adj u v`. -/
theorem setAdjacent_iff_of_disjoint {C C' : Finset V} (hd : Disjoint C C') :
    SetAdjacent G C C' ↔ ∃ u ∈ C, ∃ v ∈ C', G.Adj u v := by
  simp only [SetAdjacent, Finset.Nonempty, mem_inter, setNeighborhood, mem_sdiff, mem_biUnion,
    SimpleGraph.mem_neighborFinset]
  refine ⟨fun ⟨v, ⟨⟨u, hu, huv⟩, _⟩, hv⟩ ↦ ⟨u, hu, v, hv, huv⟩,
    fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨v, ⟨⟨u, hu, huv⟩, disjoint_right.1 hd hv⟩, hv⟩⟩

end DegAndBalanceAPI

section BackwardsStep

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Every class in `π^{i+1}_G` is balanced with respect to every class in `π^i_G`
(`main.tex:534`). -/
theorem isBalancedWrt_of_mem_colorPartition_succ {i : ℕ} {C C' : Finset V}
    (hC : C ∈ colorPartition G (i + 1)) (hC' : C' ∈ colorPartition G i) :
    IsBalancedWrt G C C' := by
  obtain ⟨v, rfl⟩ := mem_colorPartition_iff.1 hC
  refine isBalancedWrt_iff.2 ⟨colorClass_nonempty (i + 1) v, degInto G C' v, fun u hu ↦ ?_⟩
  exact ((crColor_succ_eq_iff i u v).1 (mem_colorClass.1 hu)).2 C' hC'

/-- More generally, for `j < i`, every class in `π^i_G` is balanced with respect to every class
in `π^j_G`. -/
theorem isBalancedWrt_of_lt {j i : ℕ} (hji : j < i) {C C' : Finset V}
    (hC : C ∈ colorPartition G i) (hC' : C' ∈ colorPartition G j) :
    IsBalancedWrt G C C' := by
  obtain ⟨v, rfl⟩ := mem_colorPartition_iff.1 hC
  have hbal := isBalancedWrt_of_mem_colorPartition_succ
    (colorClass_mem_colorPartition (j + 1) v) hC'
  obtain ⟨_, d, hd⟩ := isBalancedWrt_iff.1 hbal
  refine isBalancedWrt_iff.2 ⟨colorClass_nonempty i v, d, fun u hu ↦ ?_⟩
  exact hd u (colorClass_subset_of_le (Nat.succ_le_of_lt hji) v hu)

/-- For every `i ≥ 1` and `C ∈ π^i_G`, all vertices in `C` have the same degree (`deg(C) ≠ ⊥`). -/
theorem isBalanced_totalDeg_of_pos {i : ℕ} (hi : 0 < i) {C : Finset V}
    (hC : C ∈ colorPartition G i) : (classTotalDeg G C).isSome := by
  obtain ⟨v, rfl⟩ := mem_colorPartition_iff.1 hC
  rw [Option.isSome_iff_exists]
  refine ⟨G.degree v, classTotalDeg_eq_some_iff.2 ⟨colorClass_nonempty i v, fun u hu ↦ ?_⟩⟩
  have h1 : u ∈ colorClass G 1 v := colorClass_subset_of_le hi v hu
  rw [colorClass_one_eq_filter_degree v] at h1
  exact (mem_filter.1 h1).2

/-- A class `C ∈ π^i_G` remains unsplit in `π^{i+1}_G` iff `C` is balanced with respect to every
class `C' ∈ π^i_G`. -/
theorem mem_colorPartition_succ_iff {i : ℕ} {C : Finset V} (hC : C ∈ colorPartition G i) :
    C ∈ colorPartition G (i + 1) ↔ ∀ C' ∈ colorPartition G i, IsBalancedWrt G C C' := by
  obtain ⟨v, rfl⟩ := mem_colorPartition_iff.1 hC
  constructor
  · intro hC1 C' hC'
    exact isBalancedWrt_of_mem_colorPartition_succ hC1 hC'
  · intro hall
    have heq : colorClass G (i + 1) v = colorClass G i v := by
      ext u
      simp only [mem_colorClass, crColor_succ_eq_iff]
      refine ⟨And.left, fun huv ↦ ⟨huv, fun C' hC' ↦ ?_⟩⟩
      obtain ⟨_, d, hd⟩ := isBalancedWrt_iff.1 (hall C' hC')
      exact (hd u (mem_colorClass.2 huv)).trans (hd v (self_mem_colorClass i v)).symm
    rw [← heq]
    exact colorClass_mem_colorPartition (i + 1) v

/-- `C ∈ π^i_G` is absent from `π^{i+1}_G` iff `C` is unbalanced in `π^i_G`. -/
theorem notMem_colorPartition_succ_iff {i : ℕ} {C : Finset V} (hC : C ∈ colorPartition G i) :
    C ∉ colorPartition G (i + 1) ↔ IsUnbalancedIn G i C := by
  rw [mem_colorPartition_succ_iff hC, IsUnbalancedIn]
  push Not
  refine exists_congr fun C' ↦ and_congr_right fun _ ↦ ?_
  rcases isBalancedWrt_or_isUnbalancedWrt (G := G) (nonempty_of_mem_colorPartition hC) C' with h | h
  · exact ⟨fun hn ↦ absurd h hn, fun hu ↦ absurd h (not_isBalancedWrt_of_isUnbalancedWrt hu)⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ not_isBalancedWrt_of_isUnbalancedWrt h⟩

/-! ### Section 3 reverse-engineering lemma `rmk:work-backwards` -/

/-- Whenever `π^{i+1}` has exactly one more class than `π^i`, a unique class `C ∈ π^i` splits into
two distinct nonempty disjoint classes `A, B ∈ π^{i+1}` with `C = A ∪ B`,
`π^i \ π^{i+1} = {C}`, and `π^{i+1} \ π^i = {A, B}`. -/
private lemma step_split_structure {i : ℕ}
    (hcard_step : (colorPartition G (i + 1)).card = (colorPartition G i).card + 1) :
    ∃ C A B : Finset V,
      C ∈ colorPartition G i ∧ A ∈ colorPartition G (i + 1) ∧ B ∈ colorPartition G (i + 1) ∧
      A ≠ B ∧ Disjoint A B ∧ C = A ∪ B ∧
      colorPartition G i \ colorPartition G (i + 1) = {C} ∧
      colorPartition G (i + 1) \ colorPartition G i = {A, B} ∧
      colorPartition G i = insert C ((colorPartition G (i + 1)).erase A |>.erase B) ∧
      colorPartition G (i + 1) = insert A (insert B ((colorPartition G i).erase C)) := by
  classical
  let π₀ := colorPartition G i
  let π₁ := colorPartition G (i + 1)
  -- Map each `D ∈ π₀` to its sub-classes `parts D := π₁.filter (· ⊆ D)`.
  let parts (D : Finset V) : Finset (Finset V) := π₁.filter (· ⊆ D)
  have hparts_disj : (π₀ : Set (Finset V)).PairwiseDisjoint parts := by
    intro D₁ h₁ D₂ h₂ hne
    refine Finset.disjoint_left.2 fun X hX₁ hX₂ ↦ ?_
    obtain ⟨hXp, hsub₁⟩ := mem_filter.1 hX₁
    obtain ⟨_, hsub₂⟩ := mem_filter.1 hX₂
    obtain ⟨x, hx⟩ := nonempty_of_mem_colorPartition hXp
    exact Finset.disjoint_left.1 (disjoint_of_mem_colorPartition h₁ h₂ hne) (hsub₁ hx) (hsub₂ hx)
  have hparts_union : π₀.biUnion parts = π₁ := by
    ext X
    simp only [mem_biUnion, parts, mem_filter]
    refine ⟨fun ⟨_, _, hX, _⟩ ↦ hX, fun hX ↦ ?_⟩
    obtain ⟨D, hD, hsub⟩ := refinesPartition_colorPartition_succ i X hX
    exact ⟨D, hD, hX, hsub⟩
  have hparts_biUnion : ∀ D ∈ π₀, (parts D).biUnion id = D := by
    intro D hD
    ext x
    simp only [mem_biUnion, id_eq, parts, mem_filter]
    refine ⟨fun ⟨X, ⟨_, hsub⟩, hx⟩ ↦ hsub hx, fun hxD ↦ ?_⟩
    refine ⟨colorClass G (i + 1) x, ⟨colorClass_mem_colorPartition (i + 1) x, ?_⟩,
      self_mem_colorClass (i + 1) x⟩
    rw [← eq_colorClass_of_mem hD hxD]
    exact colorClass_subset_of_le (Nat.le_succ i) x
  have hparts_pos : ∀ D ∈ π₀, 1 ≤ (parts D).card := by
    intro D hD
    obtain ⟨x, hx⟩ := nonempty_of_mem_colorPartition hD
    refine card_pos.2 ⟨colorClass G (i + 1) x, mem_filter.2
      ⟨colorClass_mem_colorPartition (i + 1) x, ?_⟩⟩
    rw [← eq_colorClass_of_mem hD hx]
    exact colorClass_subset_of_le (Nat.le_succ i) x
  have hparts_one_iff : ∀ D ∈ π₀, (parts D).card = 1 ↔ parts D = {D} := by
    intro D hD
    refine ⟨fun hc ↦ ?_, fun h ↦ by rw [h, card_singleton]⟩
    obtain ⟨X, hX⟩ := card_eq_one.1 hc
    have hbu := hparts_biUnion D hD
    rw [hX, singleton_biUnion, id_eq] at hbu
    rwa [hbu] at hX
  have hsum : ∑ D ∈ π₀, ((parts D).card - 1) = 1 := by
    have htot : ∑ D ∈ π₀, (parts D).card = π₁.card := by
      rw [← Finset.card_biUnion hparts_disj, hparts_union]
    have hadd : ∑ D ∈ π₀, (((parts D).card - 1) + 1) = π₁.card := by
      rw [← htot]; exact sum_congr rfl fun D hD ↦ Nat.sub_add_cancel (hparts_pos D hD)
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hadd
    change π₁.card = π₀.card + 1 at hcard_step
    omega
  obtain ⟨C, hC, hCpos⟩ : ∃ C ∈ π₀, 0 < (parts C).card - 1 := by
    by_contra hall; push Not at hall
    have := sum_eq_zero (s := π₀) fun D hD ↦ Nat.eq_zero_of_le_zero (hall D hD)
    omega
  have hother : ∀ D ∈ π₀, D ≠ C → parts D = {D} := by
    intro D hD hne
    rw [← hparts_one_iff D hD]
    have hsub : ({C, D} : Finset _) ⊆ π₀ := by
      intro X hX
      rcases mem_insert.1 hX with rfl | hX'
      · exact hC
      · exact mem_singleton.1 hX' ▸ hD
    have hle : ∑ X ∈ ({C, D} : Finset _), ((parts X).card - 1) ≤
        ∑ X ∈ π₀, ((parts X).card - 1) := by
      have := sum_sdiff (f := fun X ↦ (parts X).card - 1) hsub
      omega
    rw [sum_pair hne.symm] at hle
    have := hparts_pos D hD
    omega
  have hCcard : (parts C).card = 2 := by
    rw [← sum_erase_add _ _ hC] at hsum
    have hz : ∑ D ∈ π₀.erase C, ((parts D).card - 1) = 0 := sum_eq_zero fun D hD ↦ by
      rw [hother D (mem_of_mem_erase hD) (mem_erase.1 hD).1, card_singleton]; rfl
    omega
  obtain ⟨A, B, hAB_ne, hCparts⟩ := card_eq_two.1 hCcard
  have hA1 : A ∈ π₁ := (mem_filter.1 (by rw [hCparts]; simp : A ∈ parts C)).1
  have hB1 : B ∈ π₁ := (mem_filter.1 (by rw [hCparts]; simp : B ∈ parts C)).1
  have hdisjAB : Disjoint A B := disjoint_of_mem_colorPartition hA1 hB1 hAB_ne
  have hCAB : C = A ∪ B := by
    have hbu := hparts_biUnion C hC
    rw [hCparts, biUnion_insert, singleton_biUnion, id_eq, id_eq] at hbu
    exact hbu.symm
  have hAnC : A ≠ C := by
    rintro rfl
    have hBn := nonempty_of_mem_colorPartition hB1
    obtain ⟨b, hb⟩ := hBn
    exact disjoint_left.1 hdisjAB (hCAB ▸ mem_union_right A hb) hb
  have hBnC : B ≠ C := by
    rintro rfl
    obtain ⟨a, ha⟩ := nonempty_of_mem_colorPartition hA1
    exact disjoint_left.1 hdisjAB ha (hCAB ▸ mem_union_left B ha)
  have hC_not1 : C ∉ π₁ := by
    intro hC1
    have : C ∈ parts C := mem_filter.2 ⟨hC1, Subset.rfl⟩
    rw [hCparts, mem_insert, mem_singleton] at this
    exact this.elim hAnC.symm hBnC.symm
  have hA_not0 : A ∉ π₀ := by
    intro hA0
    have hsub : A ⊆ C := hCAB ▸ subset_union_left
    obtain ⟨a, ha⟩ := nonempty_of_mem_colorPartition hA1
    exact disjoint_left.1 (disjoint_of_mem_colorPartition hA0 hC hAnC) ha (hsub ha)
  have hB_not0 : B ∉ π₀ := by
    intro hB0
    have hsub : B ⊆ C := hCAB ▸ subset_union_right
    obtain ⟨b, hb⟩ := nonempty_of_mem_colorPartition hB1
    exact disjoint_left.1 (disjoint_of_mem_colorPartition hB0 hC hBnC) hb (hsub hb)
  have hother_in1 : ∀ D ∈ π₀, D ≠ C → D ∈ π₁ := fun D hD hne ↦
    (mem_filter.1 (by rw [hother D hD hne]; simp : D ∈ parts D)).1
  have hsdiff01 : π₀ \ π₁ = {C} := by
    ext D
    simp only [mem_sdiff, mem_singleton]
    refine ⟨fun ⟨hD0, hD1⟩ ↦ by_contra fun hne ↦ hD1 (hother_in1 D hD0 hne),
      fun h ↦ h ▸ ⟨hC, hC_not1⟩⟩
  have hπ1_eq : π₁ = insert A (insert B (π₀.erase C)) := by
    have hsplit : π₁ = (insert C (π₀.erase C)).biUnion parts := by
      rw [insert_erase hC, hparts_union]
    rw [hsplit, biUnion_insert, hCparts]
    have hrest : (π₀.erase C).biUnion parts = π₀.erase C := by
      ext X
      simp only [mem_biUnion, mem_erase]
      refine ⟨fun ⟨D, ⟨hne, hD0⟩, hXp⟩ ↦ ?_,
        fun ⟨hne, hD0⟩ ↦ ⟨X, ⟨hne, hD0⟩, by rw [hother X hD0 hne]; simp⟩⟩
      rw [hother D hD0 hne, mem_singleton] at hXp
      exact hXp ▸ ⟨hne, hD0⟩
    rw [hrest, insert_union, singleton_union]
  have hsdiff10 : π₁ \ π₀ = {A, B} := by
    ext X
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hX1, hX0⟩
      rw [hπ1_eq, mem_insert, mem_insert, mem_erase] at hX1
      rcases hX1 with rfl | rfl | ⟨_, hX0'⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hX0' hX0
    · rintro (rfl | rfl)
      · exact ⟨hA1, hA_not0⟩
      · exact ⟨hB1, hB_not0⟩
  have hπ0_eq : π₀ = insert C ((π₁.erase A).erase B) := by
    have her : (π₁.erase A).erase B = π₀.erase C := by
      ext X
      simp only [mem_erase, hπ1_eq, mem_insert]
      constructor
      · rintro ⟨hXB, hXA, rfl | rfl | ⟨hXC, hX0⟩⟩
        · exact absurd rfl hXA
        · exact absurd rfl hXB
        · exact ⟨hXC, hX0⟩
      · rintro ⟨hXC, hX0⟩
        refine ⟨fun h ↦ hB_not0 (h ▸ hX0), fun h ↦ hA_not0 (h ▸ hX0),
          Or.inr (Or.inr ⟨hXC, hX0⟩)⟩
    rw [her, insert_erase hC]
  exact ⟨C, A, B, hC, hA1, hB1, hAB_ne, hdisjAB, hCAB, hsdiff01, hsdiff10, hπ0_eq, hπ1_eq⟩

/-- For a long-refinement graph `G` and `i + 1 < |V|`, the unique unbalanced class `C_i ∈ π^i_G`
that splits in iteration `i + 1` (`{C_i} = π^i \ π^{i+1}`, `main.tex:526, 537`). -/
noncomputable def splitClass (hG : IsLongRefinement G) (i : ℕ) (hi : i + 1 < Fintype.card V) :
    Finset V := by
  have hstep : (colorPartition G (i + 1)).card = (colorPartition G i).card + 1 := by
    rw [card_colorPartition_eq_blocks, card_colorPartition_eq_blocks]
    dsimp only [crColor]
    rw [hG.blocks_ker_eq hi, hG.blocks_ker_eq (by omega)]
  exact (step_split_structure hstep).choose

/-- Predicate that `{A, B} = π^i \ π^{i-1}` are the two distinct classes produced by splitting
`C_{i-1}` in iteration `i` (`main.tex:526, 539`). -/
@[expose] def IsSplitPair (G : SimpleGraph V) [G.LocallyFinite] (i : ℕ) (A B : Finset V) : Prop :=
  0 < i ∧ A ≠ B ∧ colorPartition G i \ colorPartition G (i - 1) = {A, B}

theorem IsSplitPair.symm {i : ℕ} {A B : Finset V} (h : IsSplitPair G i A B) :
    IsSplitPair G i B A :=
  ⟨h.1, h.2.1.symm, by rw [h.2.2, pair_comm]⟩

theorem splitClass_spec (hG : IsLongRefinement G) {i : ℕ} (hi : i + 1 < Fintype.card V) :
    splitClass hG i hi ∈ colorPartition G i ∧
      colorPartition G i \ colorPartition G (i + 1) = {splitClass hG i hi} ∧
      ∃ A B : Finset V, IsSplitPair G (i + 1) A B ∧
        A ∈ colorPartition G (i + 1) ∧ B ∈ colorPartition G (i + 1) ∧
        Disjoint A B ∧ splitClass hG i hi = A ∪ B ∧
        colorPartition G i = insert (A ∪ B) ((colorPartition G (i + 1)).erase A |>.erase B) ∧
        colorPartition G (i + 1) =
          insert A (insert B ((colorPartition G i).erase (splitClass hG i hi))) := by
  have hstep : (colorPartition G (i + 1)).card = (colorPartition G i).card + 1 := by
    rw [card_colorPartition_eq_blocks, card_colorPartition_eq_blocks]
    dsimp only [crColor]
    rw [hG.blocks_ker_eq hi, hG.blocks_ker_eq (by omega)]
  obtain ⟨A, B, hC, hA, hB, hne, hdisj, hCAB, hs01, hs10, hπ0, hπ1⟩ :=
    (step_split_structure (G := G) (i := i) hstep).choose_spec
  refine ⟨hC, hs01, A, B, ⟨Nat.succ_pos i, hne, by simpa using hs10⟩, hA, hB, hdisj, hCAB,
    hCAB ▸ hπ0, hπ1⟩

theorem splitClass_eq_of_sdiff (hG : IsLongRefinement G) {i : ℕ} (hi : i + 1 < Fintype.card V)
    {C : Finset V} (hC : C ∈ colorPartition G i) (hnot : C ∉ colorPartition G (i + 1)) :
    C = splitClass hG i hi := by
  have hm : C ∈ colorPartition G i \ colorPartition G (i + 1) := mem_sdiff.2 ⟨hC, hnot⟩
  rw [(splitClass_spec hG hi).2.1, mem_singleton] at hm
  exact hm

theorem splitClass_eq_union_of_isSplitPair (hG : IsLongRefinement G) {i : ℕ}
    (hi : i < Fintype.card V) {A B : Finset V} (hAB : IsSplitPair G i A B) :
    A ∈ colorPartition G i ∧ B ∈ colorPartition G i ∧ Disjoint A B ∧
      splitClass hG (i - 1) (by have := hAB.1; omega) = A ∪ B ∧
      colorPartition G (i - 1) = insert (A ∪ B) ((colorPartition G i).erase A |>.erase B) := by
  have hipos := hAB.1
  have hsub : i - 1 + 1 = i := by omega
  obtain ⟨_, _, A', B', hAB', hA', hB', hdisj', hCAB', hπ0, _⟩ :=
    splitClass_spec hG (i := i - 1) (by omega)
  rw [hsub] at hAB' hA' hB' hπ0
  have hpair : ({A', B'} : Finset (Finset V)) = {A, B} := hAB'.2.2.symm.trans hAB.2.2
  have hAm : A ∈ ({A', B'} : Finset _) := by rw [hpair]; simp
  have hBm : B ∈ ({A', B'} : Finset _) := by rw [hpair]; simp
  simp only [mem_insert, mem_singleton] at hAm hBm
  rcases hAm with rfl | rfl <;> rcases hBm with rfl | rfl
  · exact absurd rfl hAB.2.1
  · exact ⟨hA', hB', hdisj', hCAB', hπ0⟩
  · refine ⟨hB', hA', hdisj'.symm, by rw [hCAB', union_comm], ?_⟩
    rw [hπ0, union_comm, erase_right_comm]
  · exact absurd rfl hAB.2.1

/-- **Lemma 3.4** (`rmk:work-backwards` and Equation `eq:equal-diff`, `main.tex:536-550`):
Let `G` be a long-refinement graph with `|G| > 1`, and let `i < |G| - 1` so `π^i` is non-stable.
1. `C_i = splitClass hG i` is the unique unbalanced class in `π^i`.
2. If `i > 0` and `{A_i, B_i} = π^i \ π^{i-1}`, then `A_i` and `B_i` are the exact two classes
   `C' ∈ π^i` with `deg_{C'}(C_i) = ⊥`.
3. For `{A_{i+1}, B_{i+1}} = π^{i+1} \ π^i`, we have `C_i = A_{i+1} ∪ B_{i+1}`, `C_i` is balanced
   with respect to `C_{i-1} = A_i ∪ B_i`, and there exist `dA₁, dB₁, dA₂, dB₂, dC : ℕ` with
   `deg_{A_i}(A_{i+1}) = some dA₁`, `deg_{B_i}(A_{i+1}) = some dB₁`,
   `deg_{A_i}(B_{i+1}) = some dA₂`, `deg_{B_i}(B_{i+1}) = some dB₂`,
   `deg_{C_{i-1}}(C_i) = some dC`, `dA₁ ≠ dA₂`, and Equation `eq:equal-diff`:
   `dA₁ + dB₁ = dC`, `dA₂ + dB₂ = dC`, and `1 ≤ dC ≤ |C_{i-1}| - 1`.
4. If `i > 1`, then `C_i ≠ V(G)`, `deg(C_i) ≠ ⊥`, and `deg(A_i) = deg(B_i) ≠ ⊥`. -/
theorem lem_work_backwards (hG : IsLongRefinement G) (_hcard : 1 < Fintype.card V)
    {i : ℕ} (hi : i + 1 < Fintype.card V) :
    (∀ C ∈ colorPartition G i, IsUnbalancedIn G i C ↔ C = splitClass hG i hi) ∧
    (∀ (hi0 : 0 < i) {Ai Bi : Finset V}, IsSplitPair G i Ai Bi →
      (∀ C' ∈ colorPartition G i,
        IsUnbalancedWrt G (splitClass hG i hi) C' ↔ C' = Ai ∨ C' = Bi) ∧
      IsBalancedWrt G (splitClass hG i hi) (splitClass hG (i - 1) (by omega)) ∧
      (∀ {Ai1 Bi1 : Finset V}, IsSplitPair G (i + 1) Ai1 Bi1 →
        splitClass hG i hi = Ai1 ∪ Bi1 ∧
        ∃ dA₁ dB₁ dA₂ dB₂ dC : ℕ,
          classDeg G Ai1 Ai = some dA₁ ∧
          classDeg G Ai1 Bi = some dB₁ ∧
          classDeg G Bi1 Ai = some dA₂ ∧
          classDeg G Bi1 Bi = some dB₂ ∧
          classDeg G (splitClass hG i hi) (splitClass hG (i - 1) (by omega)) = some dC ∧
          dA₁ ≠ dA₂ ∧ dA₁ + dB₁ = dC ∧ dA₂ + dB₂ = dC ∧
          1 ≤ dC ∧ dC ≤ (splitClass hG (i - 1) (by omega)).card - 1) ∧
      (1 < i → splitClass hG i hi ≠ univ ∧
        (classTotalDeg G (splitClass hG i hi)).isSome ∧
        classTotalDeg G Ai = classTotalDeg G Bi ∧ (classTotalDeg G Ai).isSome)) := by
  obtain ⟨hCi_mem, hsdiff_i, _⟩ := splitClass_spec hG hi
  have hpart1 : ∀ C ∈ colorPartition G i, IsUnbalancedIn G i C ↔ C = splitClass hG i hi := by
    intro C hC
    rw [← notMem_colorPartition_succ_iff hC]
    have hiff := Finset.ext_iff.1 hsdiff_i C
    simp only [mem_sdiff, mem_singleton] at hiff
    exact ⟨fun hn ↦ hiff.1 ⟨hC, hn⟩, fun h ↦ (hiff.2 h).2⟩
  refine ⟨hpart1, fun hi0 {Ai Bi} hABi ↦ ?_⟩
  obtain ⟨hAi, hBi, hdisj_i, hCim1_eq, hπim1⟩ :=
    splitClass_eq_union_of_isSplitPair hG (by omega) hABi
  have hCim1_mem : splitClass hG (i - 1) (by omega) ∈ colorPartition G (i - 1) :=
    (splitClass_spec hG (i := i - 1) (by omega)).1
  have hCi_bal_Cim1 : IsBalancedWrt G (splitClass hG i hi)
      (splitClass hG (i - 1) (by omega)) :=
    isBalancedWrt_of_lt (by omega) hCi_mem hCim1_mem
  obtain ⟨hCi_ne, dC, hdC⟩ := isBalancedWrt_iff.1 hCi_bal_Cim1
  have hdC_some : classDeg G (splitClass hG i hi) (splitClass hG (i - 1) (by omega)) = some dC :=
    classDeg_eq_some_iff.2 ⟨hCi_ne, hdC⟩
  have hbal_other : ∀ C' ∈ colorPartition G i, C' ≠ Ai → C' ≠ Bi →
      IsBalancedWrt G (splitClass hG i hi) C' := by
    intro C' hC' h1 h2
    have hC'_prev : C' ∈ colorPartition G (i - 1) := by
      rw [hπim1]; exact mem_insert_of_mem (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hC'⟩⟩)
    exact isBalancedWrt_of_lt (by omega) hCi_mem hC'_prev
  have hsum_AB : ∀ u ∈ splitClass hG i hi, degInto G Ai u + degInto G Bi u = dC := by
    intro u hu
    rw [← degInto_union hdisj_i, ← hCim1_eq, hdC u hu]
  have hunbal_iff_AB : IsUnbalancedWrt G (splitClass hG i hi) Ai ↔
      IsUnbalancedWrt G (splitClass hG i hi) Bi := by
    simp only [isUnbalancedWrt_iff]
    refine ⟨fun ⟨u, hu, v, hv, hne⟩ ↦ ⟨u, hu, v, hv, ?_⟩,
      fun ⟨u, hu, v, hv, hne⟩ ↦ ⟨u, hu, v, hv, ?_⟩⟩
    · have s1 := hsum_AB u hu; have s2 := hsum_AB v hv; omega
    · have s1 := hsum_AB u hu; have s2 := hsum_AB v hv; omega
  have hCi_unbal : IsUnbalancedIn G i (splitClass hG i hi) :=
    (hpart1 _ hCi_mem).2 rfl
  have hunbal_Ai : IsUnbalancedWrt G (splitClass hG i hi) Ai := by
    obtain ⟨C', hC', hCu⟩ := hCi_unbal
    by_cases h1 : C' = Ai
    · exact h1 ▸ hCu
    · by_cases h2 : C' = Bi
      · exact hunbal_iff_AB.2 (h2 ▸ hCu)
      · exact absurd (hbal_other C' hC' h1 h2) (not_isBalancedWrt_of_isUnbalancedWrt hCu)
  have hunbal_Bi : IsUnbalancedWrt G (splitClass hG i hi) Bi := hunbal_iff_AB.1 hunbal_Ai
  have hexact2 : ∀ C' ∈ colorPartition G i,
      IsUnbalancedWrt G (splitClass hG i hi) C' ↔ C' = Ai ∨ C' = Bi := by
    intro C' hC'
    refine ⟨fun hu ↦ by_contra fun hn ↦ ?_, fun h ↦ h.elim (· ▸ hunbal_Ai) (· ▸ hunbal_Bi)⟩
    push Not at hn
    exact not_isBalancedWrt_of_isUnbalancedWrt hu (hbal_other C' hC' hn.1 hn.2)
  refine ⟨hexact2, hCi_bal_Cim1, fun {Ai1 Bi1} hABi1 ↦ ?_, fun hi1 ↦ ?_⟩
  · obtain ⟨hAi1, hBi1, _, hCi_eq, _⟩ :=
      splitClass_eq_union_of_isSplitPair hG hi hABi1
    have hCi_eq' : splitClass hG i hi = Ai1 ∪ Bi1 := by simpa using hCi_eq
    obtain ⟨hAi1_ne, dA₁, hdA₁⟩ :=
      isBalancedWrt_iff.1 (isBalancedWrt_of_mem_colorPartition_succ hAi1 hAi)
    obtain ⟨_, dB₁, hdB₁⟩ :=
      isBalancedWrt_iff.1 (isBalancedWrt_of_mem_colorPartition_succ hAi1 hBi)
    obtain ⟨hBi1_ne, dA₂, hdA₂⟩ :=
      isBalancedWrt_iff.1 (isBalancedWrt_of_mem_colorPartition_succ hBi1 hAi)
    obtain ⟨_, dB₂, hdB₂⟩ :=
      isBalancedWrt_iff.1 (isBalancedWrt_of_mem_colorPartition_succ hBi1 hBi)
    obtain ⟨u₁, hu₁⟩ := hAi1_ne
    obtain ⟨u₂, hu₂⟩ := hBi1_ne
    have hsum1 : dA₁ + dB₁ = dC := by
      rw [← hdA₁ u₁ hu₁, ← hdB₁ u₁ hu₁]
      exact hsum_AB u₁ (hCi_eq' ▸ mem_union_left Bi1 hu₁)
    have hsum2 : dA₂ + dB₂ = dC := by
      rw [← hdA₂ u₂ hu₂, ← hdB₂ u₂ hu₂]
      exact hsum_AB u₂ (hCi_eq' ▸ mem_union_right Ai1 hu₂)
    have hne_dA : dA₁ ≠ dA₂ := by
      intro heq
      have hbal : IsBalancedWrt G (splitClass hG i hi) Ai :=
        isBalancedWrt_iff.2 ⟨hCi_ne, dA₁, fun x hx ↦ by
          rw [hCi_eq'] at hx
          rcases mem_union.1 hx with h | h
          · exact hdA₁ x h
          · exact heq ▸ hdA₂ x h⟩
      exact not_isBalancedWrt_of_isUnbalancedWrt hunbal_Ai hbal
    have hdC_pos : 1 ≤ dC := by omega
    have hdC_ub : dC ≤ (splitClass hG (i - 1) (by omega)).card - 1 := by
      by_contra hgt
      push Not at hgt
      have hle : dC ≤ (splitClass hG (i - 1) (by omega)).card :=
        le_card_of_classDeg_eq_some hdC_some
      have heq_card : dC = (splitClass hG (i - 1) (by omega)).card := by omega
      -- Then every `x ∈ C_i` is adjacent to ALL of `A_i ∪ B_i`, so `degInto Ai x = |Ai|` is
      -- constant!
      have hconst : ∀ x ∈ splitClass hG i hi, degInto G Ai x = Ai.card := by
        intro x hx
        have hs := hsum_AB x hx
        have la := degInto_le_card (G := G) Ai x
        have lb := degInto_le_card (G := G) Bi x
        have hcab : (splitClass hG (i - 1) (by omega)).card = Ai.card + Bi.card := by
          rw [hCim1_eq, card_union_of_disjoint hdisj_i]
        omega
      have ha1 := (hdA₁ u₁ hu₁).symm.trans (hconst u₁ (hCi_eq' ▸ mem_union_left Bi1 hu₁))
      have ha2 := (hdA₂ u₂ hu₂).symm.trans (hconst u₂ (hCi_eq' ▸ mem_union_right Ai1 hu₂))
      exact hne_dA (ha1.trans ha2.symm)
    exact ⟨hCi_eq', dA₁, dB₁, dA₂, dB₂, dC,
      classDeg_eq_some_iff.2 ⟨⟨u₁, hu₁⟩, hdA₁⟩,
      classDeg_eq_some_iff.2 ⟨⟨u₁, hu₁⟩, hdB₁⟩,
      classDeg_eq_some_iff.2 ⟨⟨u₂, hu₂⟩, hdA₂⟩,
      classDeg_eq_some_iff.2 ⟨⟨u₂, hu₂⟩, hdB₂⟩,
      hdC_some, hne_dA, hsum1, hsum2, hdC_pos, hdC_ub⟩
  · have hCi_ne_univ : splitClass hG i hi ≠ univ := by
      intro huniv
      have hcp : (colorPartition G i).card = i + 1 := by
        rw [card_colorPartition_eq_blocks]; dsimp only [crColor]
        exact hG.blocks_ker_eq (by omega)
      obtain ⟨D, hD, hDne⟩ : ∃ D ∈ colorPartition G i, D ≠ splitClass hG i hi :=
        exists_mem_ne (by omega) (splitClass hG i hi)
      obtain ⟨x, hx⟩ := nonempty_of_mem_colorPartition hD
      exact disjoint_left.1 (disjoint_of_mem_colorPartition hD hCi_mem hDne) hx
        (huniv ▸ mem_univ x)
    have hCim1_deg := isBalanced_totalDeg_of_pos (by omega : 0 < i - 1) hCim1_mem
    rw [Option.isSome_iff_exists] at hCim1_deg
    obtain ⟨d, hd⟩ := hCim1_deg
    have hAi_d : classTotalDeg G Ai = some d :=
      classDeg_subset (hCim1_eq ▸ subset_union_left) (nonempty_of_mem_colorPartition hAi) hd
    have hBi_d : classTotalDeg G Bi = some d :=
      classDeg_subset (hCim1_eq ▸ subset_union_right) (nonempty_of_mem_colorPartition hBi) hd
    exact ⟨hCi_ne_univ, isBalanced_totalDeg_of_pos hi0 hCi_mem, hAi_d.trans hBi_d.symm,
      by simp [hAi_d]⟩

/-- Reverse-engineering corollary of Lemma 3.4: if `C_i` (`0 < i`, `i + 1 < |V|`) is unbalanced
with respect to two distinct classes `X, Y ∈ π^i`, then `{X, Y} = {A_i, B_i}`,
`C_{i-1} = X ∪ Y`, and `π^{i-1} = (π^i \ {X, Y}) ∪ {X ∪ Y}`. -/
theorem isSplitPair_of_two_unbalanced (hG : IsLongRefinement G) {i : ℕ} (hi0 : 0 < i)
    (hi : i + 1 < Fintype.card V) {X Y : Finset V}
    (hX : X ∈ colorPartition G i) (hY : Y ∈ colorPartition G i) (hXY : X ≠ Y)
    (huX : IsUnbalancedWrt G (splitClass hG i hi) X)
    (huY : IsUnbalancedWrt G (splitClass hG i hi) Y) :
    IsSplitPair G i X Y ∧
      splitClass hG (i - 1) (by omega) = X ∪ Y ∧
      colorPartition G (i - 1) = insert (X ∪ Y) ((colorPartition G i).erase X |>.erase Y) := by
  have hsub : i - 1 + 1 = i := by omega
  obtain ⟨_, _, Ai, Bi, hABi, _⟩ := splitClass_spec hG (i := i - 1) (by omega)
  rw [hsub] at hABi
  have hexact := ((lem_work_backwards hG (by omega) hi).2 hi0 hABi).1
  have hXm := (hexact X hX).1 huX
  have hYm := (hexact Y hY).1 huY
  have hsp : IsSplitPair G i X Y := by
    rcases hXm with rfl | rfl <;> rcases hYm with rfl | rfl
    · exact absurd rfl hXY
    · exact hABi
    · exact hABi.symm
    · exact absurd rfl hXY
  obtain ⟨_, _, _, hC, hπ⟩ := splitClass_eq_union_of_isSplitPair hG (by omega) hsp
  exact ⟨hsp, hC, hπ⟩

/-- No class `C_i` (`0 < i`, `i + 1 < |V|`) can be unbalanced with respect to three pairwise
distinct classes in `π^i`. -/
theorem not_three_unbalanced (hG : IsLongRefinement G) {i : ℕ} (hi0 : 0 < i)
    (hi : i + 1 < Fintype.card V) {X Y Z : Finset V}
    (hX : X ∈ colorPartition G i) (hY : Y ∈ colorPartition G i) (hZ : Z ∈ colorPartition G i)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (huX : IsUnbalancedWrt G (splitClass hG i hi) X)
    (huY : IsUnbalancedWrt G (splitClass hG i hi) Y)
    (huZ : IsUnbalancedWrt G (splitClass hG i hi) Z) : False := by
  have hsp := (isSplitPair_of_two_unbalanced hG hi0 hi hX hY hXY huX huY).1
  have hZm := (((lem_work_backwards hG (by omega) hi).2 hi0 hsp).1 Z hZ).1 huZ
  exact hZm.elim hXZ.symm hYZ.symm

/-- Equal opposite differences from Equation `eq:equal-diff`: if `C_i = A_{i+1} ∪ B_{i+1}` with
`{A_{i+1}, B_{i+1}} = π^{i+1} \ π^i` and `{A_i, B_i} = π^i \ π^{i-1}`, then
`(deg_{A_i}(A_{i+1}) : ℤ) - deg_{A_i}(B_{i+1}) = -((deg_{B_i}(A_{i+1}) : ℤ) - deg_{B_i}(B_{i+1}))`
and is nonzero. -/
theorem equal_opposite_deg_diff (hG : IsLongRefinement G) {i : ℕ} (hi0 : 0 < i)
    (hi : i + 1 < Fintype.card V) {Ai Bi Ai1 Bi1 : Finset V}
    (hABi : IsSplitPair G i Ai Bi) (hABi1 : IsSplitPair G (i + 1) Ai1 Bi1)
    {dA₁ dB₁ dA₂ dB₂ : ℕ}
    (h1 : classDeg G Ai1 Ai = some dA₁) (h2 : classDeg G Ai1 Bi = some dB₁)
    (h3 : classDeg G Bi1 Ai = some dA₂) (h4 : classDeg G Bi1 Bi = some dB₂) :
    dA₁ + dB₁ = dA₂ + dB₂ ∧ dA₁ ≠ dA₂ := by
  obtain ⟨_, dA₁', dB₁', dA₂', dB₂', dC, g1, g2, g3, g4, _, hne, hs1, hs2, _⟩ :=
    ((lem_work_backwards hG (by omega) hi).2 hi0 hABi).2.2.1 hABi1
  have e1 : dA₁ = dA₁' := Option.some.inj (h1.symm.trans g1)
  have e2 : dB₁ = dB₁' := Option.some.inj (h2.symm.trans g2)
  have e3 : dA₂ = dA₂' := Option.some.inj (h3.symm.trans g3)
  have e4 : dB₂ = dB₂' := Option.some.inj (h4.symm.trans g4)
  subst e1; subst e2; subst e3; subst e4
  exact ⟨hs1.trans hs2.symm, hne⟩

end BackwardsStep

end PartitionAndDegree

end Papers.arxiv_2510_20802

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "Lower bounds for
   planar Arithmetic Circuits", arXiv:2509.11322, https://arxiv.org/abs/2509.11322. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11322.Defs

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Local Rotation-System Port Classification for Planar Bilinearization

This module proves `classify_vertex_ports`: around every gate of a fan-in-2, fan-out-2 planar
arithmetic circuit with a genus-zero rotation system, the cyclic dart orbit can be assigned
strictly monotone ports in `Fin 4` matching one of the three `18 × 52` box modes (`leaf`,
`caseA`, `caseB`).

## Main definitions

* `BoxMode`: local port configuration (`leaf`, `caseA`, `caseB`).

## Main results

* `classify_vertex_ports`: cyclic dart ordering and monotone `Fin 4` port assignment.
-/

public section

namespace Papers.arxiv_2509_11322

open Cslib.Complexity
open Cslib.Complexity.Graph
open Cslib.Complexity.Graph.RotationSystem
open Finset

section PlanarBilinearPorts

/-! ### 1. Dart Endpoint Helpers for `toListedGraph Φ.underlyingGraph` -/

lemma bilDart_vertex_false {G : Graph} (idx : ℕ) (hidx : idx < G.edges.length) :
    Dart.vertex (G := G) (⟨idx, hidx⟩, false) = (G.edges[idx]).1 := by
  change (G.edges.getD idx (0, 0)).1 = _; rw [List.getD_eq_getElem _ _ hidx]

lemma bilDart_vertex_true {G : Graph} (idx : ℕ) (hidx : idx < G.edges.length) :
    Dart.vertex (G := G) (⟨idx, hidx⟩, true) = (G.edges[idx]).2 := by
  change (G.edges.getD idx (0, 0)).2 = _; rw [List.getD_eq_getElem _ _ hidx]

lemma bilDart_in_adj {F ι : Type*} (Φ : ArithCircuit F ι)
    {v : Fin Φ.size} {d : Dart (toListedGraph Φ.underlyingGraph)}
    (hdv : d.vertex = v.val) (hlt : d.reverse.vertex < v.val) :
    ∃ (hu : d.reverse.vertex < Φ.size), ⟨d.reverse.vertex, hu⟩ ∈ Φ.inEdges v := by
  let LG := toListedGraph Φ.underlyingGraph
  rcases d with ⟨⟨idx, hidx⟩, b⟩
  obtain ⟨ha, hb, _, hA⟩ := (mem_toListedGraph_edges Φ.underlyingGraph _).mp
    (List.getElem_mem hidx)
  cases b
  · change Dart.vertex (G := LG) (⟨idx, hidx⟩, false) = v.val at hdv
    change Dart.vertex (G := LG) (⟨idx, hidx⟩, true) < v.val at hlt
    rw [bilDart_vertex_false] at hdv; rw [bilDart_vertex_true] at hlt
    dsimp only [LG] at hdv hlt; omega
  · change Dart.vertex (G := LG) (⟨idx, hidx⟩, true) = v.val at hdv
    let d0 : Dart LG := (⟨idx, hidx⟩, true)
    have hrev : d0.reverse.vertex = (LG.edges[idx]).1 := bilDart_vertex_false idx hidx
    rw [bilDart_vertex_true] at hdv
    have hu : d0.reverse.vertex < Φ.size := hrev.symm ▸ ha
    refine ⟨hu, ?_⟩
    have e1 : (⟨d0.reverse.vertex, hu⟩ : Fin Φ.size) = ⟨(LG.edges[idx]).1, ha⟩ := Fin.ext hrev
    have e2 : v = ⟨(LG.edges[idx]).2, hb⟩ := Fin.ext hdv.symm
    rw [e1, e2]
    rw [Φ.underlyingGraph_adj_iff] at hA
    rcases hA with h1 | h2
    · exact h1
    · exfalso; have hacyc := Fin.lt_def.mp (Φ.acyclic _ _ h2)
      dsimp only [LG] at hacyc; omega

lemma bilDart_out_adj {F ι : Type*} (Φ : ArithCircuit F ι)
    {v : Fin Φ.size} {d : Dart (toListedGraph Φ.underlyingGraph)}
    (hdv : d.vertex = v.val) (hgt : v.val < d.reverse.vertex) :
    ∃ (hu : d.reverse.vertex < Φ.size), ⟨d.reverse.vertex, hu⟩ ∈ Φ.outEdges v := by
  let LG := toListedGraph Φ.underlyingGraph
  rcases d with ⟨⟨idx, hidx⟩, b⟩
  obtain ⟨ha, hb, _, hA⟩ := (mem_toListedGraph_edges Φ.underlyingGraph _).mp
    (List.getElem_mem hidx)
  cases b
  · change Dart.vertex (G := LG) (⟨idx, hidx⟩, false) = v.val at hdv
    let d0 : Dart LG := (⟨idx, hidx⟩, false)
    have hrev : d0.reverse.vertex = (LG.edges[idx]).2 := bilDart_vertex_true idx hidx
    rw [bilDart_vertex_false] at hdv
    have hu : d0.reverse.vertex < Φ.size := hrev.symm ▸ hb
    refine ⟨hu, ?_⟩
    have e1 : v = ⟨(LG.edges[idx]).1, ha⟩ := Fin.ext hdv.symm
    have e2 : (⟨d0.reverse.vertex, hu⟩ : Fin Φ.size) = ⟨(LG.edges[idx]).2, hb⟩ := Fin.ext hrev
    rw [e1, e2, Φ.mem_outEdges_iff]
    rw [Φ.underlyingGraph_adj_iff] at hA
    rcases hA with h1 | h2
    · exact h1
    · exfalso; have hacyc := Fin.lt_def.mp (Φ.acyclic _ _ h2)
      dsimp only [LG] at hacyc; omega
  · change Dart.vertex (G := LG) (⟨idx, hidx⟩, true) = v.val at hdv
    change v.val < Dart.vertex (G := LG) (⟨idx, hidx⟩, false) at hgt
    rw [bilDart_vertex_true] at hdv; rw [bilDart_vertex_false] at hgt
    dsimp only [LG] at hdv hgt; omega

lemma bilDart_eq_of_vertex_and_rev {F ι : Type*} (Φ : ArithCircuit F ι)
    {d₁ d₂ : Dart (toListedGraph Φ.underlyingGraph)}
    (hv : d₁.vertex = d₂.vertex) (hr : d₁.reverse.vertex = d₂.reverse.vertex) :
    d₁ = d₂ := by
  let LG := toListedGraph Φ.underlyingGraph
  rcases d₁ with ⟨⟨i1, hi1⟩, b1⟩; rcases d₂ with ⟨⟨i2, hi2⟩, b2⟩
  obtain ⟨_, _, ho1, _⟩ := (mem_toListedGraph_edges Φ.underlyingGraph _).mp (List.getElem_mem hi1)
  obtain ⟨_, _, ho2, _⟩ := (mem_toListedGraph_edges Φ.underlyingGraph _).mp (List.getElem_mem hi2)
  cases b1 <;> cases b2
  · change Dart.vertex (G := LG) (⟨i1, hi1⟩, false) =
      Dart.vertex (G := LG) (⟨i2, hi2⟩, false) at hv
    change Dart.vertex (G := LG) (⟨i1, hi1⟩, true) =
      Dart.vertex (G := LG) (⟨i2, hi2⟩, true) at hr
    rw [bilDart_vertex_false, bilDart_vertex_false] at hv
    rw [bilDart_vertex_true, bilDart_vertex_true] at hr
    have hi := (List.Nodup.getElem_inj_iff (toListedGraph_edges_nodup _)).mp (Prod.ext hv hr)
    subst hi; rfl
  · change Dart.vertex (G := LG) (⟨i1, hi1⟩, false) =
      Dart.vertex (G := LG) (⟨i2, hi2⟩, true) at hv
    change Dart.vertex (G := LG) (⟨i1, hi1⟩, true) =
      Dart.vertex (G := LG) (⟨i2, hi2⟩, false) at hr
    rw [bilDart_vertex_false, bilDart_vertex_true] at hv
    rw [bilDart_vertex_true, bilDart_vertex_false] at hr
    dsimp only [LG] at hv hr; omega
  · change Dart.vertex (G := LG) (⟨i1, hi1⟩, true) =
      Dart.vertex (G := LG) (⟨i2, hi2⟩, false) at hv
    change Dart.vertex (G := LG) (⟨i1, hi1⟩, false) =
      Dart.vertex (G := LG) (⟨i2, hi2⟩, true) at hr
    rw [bilDart_vertex_true, bilDart_vertex_false] at hv
    rw [bilDart_vertex_false, bilDart_vertex_true] at hr
    dsimp only [LG] at hv hr; omega
  · change Dart.vertex (G := LG) (⟨i1, hi1⟩, true) =
      Dart.vertex (G := LG) (⟨i2, hi2⟩, true) at hv
    change Dart.vertex (G := LG) (⟨i1, hi1⟩, false) =
      Dart.vertex (G := LG) (⟨i2, hi2⟩, false) at hr
    rw [bilDart_vertex_true, bilDart_vertex_true] at hv
    rw [bilDart_vertex_false, bilDart_vertex_false] at hr
    have hi := (List.Nodup.getElem_inj_iff (toListedGraph_edges_nodup _)).mp (Prod.ext hr hv)
    subst hi; rfl

/-! ### 2. Local Dart Classification for Fan-In-2, Fan-Out-2 Circuits -/

/-- Local blueprint mode for a gate in a fan-in-2, fan-out-2 planar bilinearization: leaf gadget,
non-alternating ports (`caseA`), or alternating ports (`caseB`). -/
inductive BoxMode where
  | leaf | caseA | caseB
  deriving DecidableEq

lemma classify_vertex_ports {F ι : Type*} (Φ : ArithCircuit F ι)
    (hfio : Φ.IsFanInOutTwo)
    (r : RotationSystem (toListedGraph Φ.underlyingGraph))
    (v : Fin Φ.size) :
    ∃ (deg : ℕ) (arm : Fin deg → Dart (toListedGraph Φ.underlyingGraph))
      (mode : BoxMode) (portOf : Fin deg → Fin 4),
      Function.Injective arm ∧
      (∀ d : Dart (toListedGraph Φ.underlyingGraph), d.vertex = v.val ↔ ∃ i, d = arm i) ∧
      (∀ i : Fin deg, r.rotate (arm i) = arm ⟨(i.val + 1) % deg,
        Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos i).ne')⟩) ∧
      StrictMono portOf ∧
      (mode = .leaf ↔ (∃ x, Φ.gate v = .var x) ∨ (∃ c, Φ.gate v = .const c)) ∧
      (∀ i : Fin deg,
        let u_val := (arm i).reverse.vertex
        (u_val < v.val ↔
          (mode = .caseA ∧ (portOf i = 2 ∨ portOf i = 3)) ∨
          (mode = .caseB ∧ (portOf i = 0 ∨ portOf i = 2))) ∧
        (v.val < u_val ↔
          ((mode = .leaf ∨ mode = .caseA) ∧ (portOf i = 0 ∨ portOf i = 1)) ∨
          (mode = .caseB ∧ (portOf i = 1 ∨ portOf i = 3)))) := by
  classical
  let LG := toListedGraph Φ.underlyingGraph
  let Fv : Finset (Dart LG) := Finset.univ.filter fun d => d.vertex = v.val
  have hdart_rev_lt : ∀ d ∈ Fv, d.reverse.vertex < Φ.size ∧ d.reverse.vertex ≠ v.val := by
    intro d hd
    have hdv : d.vertex = v.val := (Finset.mem_filter.mp hd).2
    rcases d with ⟨⟨idx, hidx⟩, b⟩
    obtain ⟨ha, hb, hlt, _⟩ := (mem_toListedGraph_edges Φ.underlyingGraph _).mp
      (List.getElem_mem hidx)
    cases b
    · have h1 : Dart.vertex (G := LG) (⟨idx, hidx⟩, false) = (LG.edges[idx]).1 :=
        bilDart_vertex_false idx hidx
      have h2 : (Dart.reverse (G := LG) (⟨idx, hidx⟩, false)).vertex = (LG.edges[idx]).2 :=
        bilDart_vertex_true idx hidx
      change Dart.vertex (G := LG) (⟨idx, hidx⟩, false) = v.val at hdv
      change (Dart.reverse (G := LG) (⟨idx, hidx⟩, false)).vertex < Φ.size ∧
        (Dart.reverse (G := LG) (⟨idx, hidx⟩, false)).vertex ≠ v.val
      rw [h1] at hdv; rw [h2]; dsimp only [LG] at hdv ⊢
      exact ⟨hb, by rw [← hdv]; exact Nat.ne_of_gt hlt⟩
    · have h1 : Dart.vertex (G := LG) (⟨idx, hidx⟩, true) = (LG.edges[idx]).2 :=
        bilDart_vertex_true idx hidx
      have h2 : (Dart.reverse (G := LG) (⟨idx, hidx⟩, true)).vertex = (LG.edges[idx]).1 :=
        bilDart_vertex_false idx hidx
      change Dart.vertex (G := LG) (⟨idx, hidx⟩, true) = v.val at hdv
      change (Dart.reverse (G := LG) (⟨idx, hidx⟩, true)).vertex < Φ.size ∧
        (Dart.reverse (G := LG) (⟨idx, hidx⟩, true)).vertex ≠ v.val
      rw [h1] at hdv; rw [h2]; dsimp only [LG] at hdv ⊢
      exact ⟨ha, by rw [← hdv]; exact Nat.ne_of_lt hlt⟩
  have hcard_in : (Fv.filter fun d => d.reverse.vertex < v.val).card ≤ 2 := by
    have hinj : Set.InjOn (fun d : Dart LG => d.reverse.vertex)
        ↑(Fv.filter fun d => d.reverse.vertex < v.val) := fun d1 h1 d2 h2 heq =>
      bilDart_eq_of_vertex_and_rev Φ
        ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.symm) heq
    have hsub : (Fv.filter fun d => d.reverse.vertex < v.val).image
        (fun d => d.reverse.vertex) ⊆ (Φ.inEdges v).image Fin.val := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu, hmem⟩ := bilDart_in_adj Φ
        (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2 (Finset.mem_filter.mp hd).2
      exact Finset.mem_image.mpr ⟨⟨d.reverse.vertex, hu⟩, hmem, rfl⟩
    calc (Fv.filter fun d => d.reverse.vertex < v.val).card
        = ((Fv.filter fun d => d.reverse.vertex < v.val).image fun d => d.reverse.vertex).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Φ.inEdges v).image Fin.val).card := Finset.card_le_card hsub
      _ ≤ (Φ.inEdges v).card := Finset.card_image_le
      _ ≤ 2 := (Φ.isFanInOutTwo_iff.mp hfio).1 v
  have hcard_out : (Fv.filter fun d => v.val < d.reverse.vertex).card ≤ 2 := by
    have hinj : Set.InjOn (fun d : Dart LG => d.reverse.vertex)
        ↑(Fv.filter fun d => v.val < d.reverse.vertex) := fun d1 h1 d2 h2 heq =>
      bilDart_eq_of_vertex_and_rev Φ
        ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.symm) heq
    have hsub : (Fv.filter fun d => v.val < d.reverse.vertex).image
        (fun d => d.reverse.vertex) ⊆ (Φ.outEdges v).image Fin.val := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu, hmem⟩ := bilDart_out_adj Φ
        (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2 (Finset.mem_filter.mp hd).2
      exact Finset.mem_image.mpr ⟨⟨d.reverse.vertex, hu⟩, hmem, rfl⟩
    calc (Fv.filter fun d => v.val < d.reverse.vertex).card
        = ((Fv.filter fun d => v.val < d.reverse.vertex).image fun d => d.reverse.vertex).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Φ.outEdges v).image Fin.val).card := Finset.card_le_card hsub
      _ ≤ (Φ.outEdges v).card := Finset.card_image_le
      _ ≤ 2 := (Φ.isFanInOutTwo_iff.mp hfio).2 v
  have hcard_sum : Fv.card = (Fv.filter fun d => d.reverse.vertex < v.val).card +
      (Fv.filter fun d => v.val < d.reverse.vertex).card := by
    have hunion : Fv = (Fv.filter fun d => d.reverse.vertex < v.val) ∪
        (Fv.filter fun d => v.val < d.reverse.vertex) := by
      ext d; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd; have hne := (hdart_rev_lt d hd).2
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hd, h⟩
        · exact Or.inr ⟨hd, h⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    have hdisj : Disjoint (Fv.filter fun d => d.reverse.vertex < v.val)
        (Fv.filter fun d => v.val < d.reverse.vertex) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    conv_lhs => rw [hunion]
    exact Finset.card_union_of_disjoint hdisj
  have hleaf_no_in : ((∃ x, Φ.gate v = .var x) ∨ (∃ c, Φ.gate v = .const c)) →
      (Fv.filter fun d => d.reverse.vertex < v.val).card = 0 := by
    intro hlf
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd hlt
    obtain ⟨_, hmem⟩ := bilDart_in_adj Φ (Finset.mem_filter.mp hd).2 hlt
    rw [Φ.input_inEdges_empty v hlf] at hmem
    exact Finset.notMem_empty _ hmem
  by_cases hFv0 : Fv.card = 0
  · have hnone : ∀ d : Dart LG, d.vertex ≠ v.val := fun d hd => by
      have : d ∈ Fv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
      rw [Finset.card_eq_zero.mp hFv0] at this; exact Finset.notMem_empty _ this
    by_cases hlf : (∃ x, Φ.gate v = .var x) ∨ (∃ c, Φ.gate v = .const c)
    · exact ⟨0, fun i => i.elim0, .leaf, fun i => i.elim0, fun i => i.elim0,
        fun d => ⟨fun h => absurd h (hnone d), fun ⟨i, _⟩ => i.elim0⟩,
        fun i => i.elim0, fun i => i.elim0, by simp [hlf], fun i => i.elim0⟩
    · exact ⟨0, fun i => i.elim0, .caseA, fun i => i.elim0, fun i => i.elim0,
        fun d => ⟨fun h => absurd h (hnone d), fun ⟨i, _⟩ => i.elim0⟩,
        fun i => i.elim0, fun i => i.elim0, by simp [hlf], fun i => i.elim0⟩
  · have hdeg_pos : 0 < Fv.card := Nat.pos_of_ne_zero hFv0
    have hdeg_le : Fv.card ≤ 4 := by omega
    have horb : ∀ d0 ∈ Fv,
        let arm : Fin Fv.card → Dart LG := fun i => (r.rotate ^ i.val) d0
        Function.Injective arm ∧
        (∀ d : Dart LG, d.vertex = v.val ↔ ∃ i, d = arm i) ∧
        (∀ i : Fin Fv.card,
          r.rotate (arm i) = arm ⟨(i.val + 1) % Fv.card, Nat.mod_lt _ hdeg_pos⟩) := by
      intro d0 hd0
      have hd0v : d0.vertex = v.val := (Finset.mem_filter.mp hd0).2
      have hper : Function.minimalPeriod r.rotate d0 = Fv.card := by
        let p := Function.minimalPeriod r.rotate d0
        have hp_pos : 0 < p := by
          have hord : 0 < orderOf r.rotate := orderOf_pos r.rotate
          have hper_pt : Function.IsPeriodicPt r.rotate (orderOf r.rotate) d0 := by
            change (r.rotate^[orderOf r.rotate]) d0 = d0
            rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
          exact Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf r.rotate, hord, hper_pt⟩
        let f : Fin p → Dart LG := fun i => (r.rotate ^ i.val) d0
        have hfinj : Function.Injective f := fun a b hab => by
          have h1 : (r.rotate^[a.val]) d0 = (r.rotate^[b.val]) d0 := by
            simpa only [f, Equiv.Perm.coe_pow] using hab
          exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := r.rotate) (x := d0)
            a.isLt b.isLt h1)
        have himg : Finset.univ.image f = Fv := by
          ext d
          simp only [Fv, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨i, rfl⟩
            exact ((r.sameCycle_iff d0 _).mp ⟨i.val, rfl⟩).symm.trans hd0v
          · intro hdv
            have hsc := (r.sameCycle_iff d0 d).mpr (hd0v.trans hdv.symm)
            obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
            refine ⟨⟨k % p, Nat.mod_lt _ hp_pos⟩, ?_⟩
            simpa only [f, Equiv.Perm.coe_pow] using
              Function.iterate_mod_minimalPeriod_eq (f := r.rotate) (x := d0) (n := k)
        have hcard := congrArg Finset.card himg
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at hcard
        exact hcard
      have hinj : Function.Injective fun i : Fin Fv.card => (r.rotate ^ i.val) d0 := by
        intro a b hab
        have h1 : (r.rotate^[a.val]) d0 = (r.rotate^[b.val]) d0 := by
          simpa only [Equiv.Perm.coe_pow] using hab
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := r.rotate) (x := d0)
          (by rw [hper]; exact a.isLt) (by rw [hper]; exact b.isLt) h1)
      have hfib : ∀ d : Dart LG,
          d.vertex = v.val ↔ ∃ i : Fin Fv.card, d = (r.rotate ^ i.val) d0 := by
        intro d
        constructor
        · intro hdv
          have hsc := (r.sameCycle_iff d0 d).mpr (hd0v.trans hdv.symm)
          obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
          refine ⟨⟨k % Fv.card, Nat.mod_lt _ hdeg_pos⟩, ?_⟩
          simpa only [Equiv.Perm.coe_pow, hper] using
            (Function.iterate_mod_minimalPeriod_eq (f := r.rotate) (x := d0) (n := k)).symm
        · rintro ⟨i, rfl⟩
          exact ((r.sameCycle_iff d0 _).mp ⟨i.val, rfl⟩).symm.trans hd0v
      have hrot : ∀ i : Fin Fv.card,
          r.rotate ((r.rotate ^ i.val) d0) =
            (r.rotate ^ ((i.val + 1) % Fv.card)) d0 := by
        intro i
        have h1 : r.rotate ((r.rotate ^ i.val) d0) = (r.rotate ^ (i.val + 1)) d0 := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [h1]
        simpa only [Equiv.Perm.coe_pow, hper] using
          (Function.iterate_mod_minimalPeriod_eq (f := r.rotate) (x := d0) (n := i.val + 1)).symm
      exact ⟨hinj, hfib, hrot⟩
    obtain ⟨dAny, hdAny⟩ := Finset.card_pos.mp hdeg_pos
    by_cases hlf : (∃ x, Φ.gate v = .var x) ∨ (∃ c, Φ.gate v = .const c)
    · have hin0 := hleaf_no_in hlf
      have hdeg2 : Fv.card ≤ 2 := by omega
      obtain ⟨hinj, hfib, hrot⟩ := horb dAny hdAny
      refine ⟨Fv.card, fun i => (r.rotate ^ i.val) dAny, .leaf,
        fun i => ⟨i.val, by omega⟩, hinj, hfib, hrot,
        fun a b h => Fin.lt_def.mpr (Fin.lt_def.mp h), by simp [hlf], fun i => ?_⟩
      have hmem : (r.rotate ^ i.val) dAny ∈ Fv :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfib _).mpr ⟨i, rfl⟩⟩
      have hnot_in : ¬ ((r.rotate ^ i.val) dAny).reverse.vertex < v.val := by
        intro hlt
        have h1 : (r.rotate ^ i.val) dAny ∈ Fv.filter fun d => d.reverse.vertex < v.val :=
          Finset.mem_filter.mpr ⟨hmem, hlt⟩
        rw [Finset.card_eq_zero.mp hin0] at h1; exact Finset.notMem_empty _ h1
      have hgt : v.val < ((r.rotate ^ i.val) dAny).reverse.vertex := by
        have := (hdart_rev_lt _ hmem).2; omega
      simp [hnot_in, hgt]; omega
    · let Out := Fv.filter fun d => v.val < d.reverse.vertex
      let InS := Fv.filter fun d => d.reverse.vertex < v.val
      have hOut_le : Out.card ≤ 2 := hcard_out
      have hIn_le : InS.card ≤ 2 := hcard_in
      have hIO_sum : Fv.card = InS.card + Out.card := hcard_sum
      by_cases hOut0 : Out.card = 0
      · have hdeg2 : Fv.card ≤ 2 := by omega
        obtain ⟨hinj, hfib, hrot⟩ := horb dAny hdAny
        refine ⟨Fv.card, fun i => (r.rotate ^ i.val) dAny, .caseA,
          fun i => ⟨2 + i.val, by omega⟩, hinj, hfib, hrot,
          fun a b h => Fin.lt_def.mpr (by have := Fin.lt_def.mp h; dsimp; omega),
          by simp [hlf], fun i => ?_⟩
        have hmem : (r.rotate ^ i.val) dAny ∈ Fv :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfib _).mpr ⟨i, rfl⟩⟩
        have hnot_out : ¬ v.val < ((r.rotate ^ i.val) dAny).reverse.vertex := fun hgt => by
          have h1 : (r.rotate ^ i.val) dAny ∈ Out := Finset.mem_filter.mpr ⟨hmem, hgt⟩
          rw [Finset.card_eq_zero.mp hOut0] at h1; exact Finset.notMem_empty _ h1
        have hlt : ((r.rotate ^ i.val) dAny).reverse.vertex < v.val := by
          have := (hdart_rev_lt _ hmem).2; omega
        simp [hlt, hnot_out, Fin.ext_iff]; omega
      · by_cases hOut1 : Out.card = 1
        · obtain ⟨d0, hd0O⟩ := Finset.card_pos.mp (by omega : 0 < Out.card)
          have hd0F := (Finset.mem_filter.mp hd0O).1
          obtain ⟨hinj, hfib, hrot⟩ := horb d0 hd0F
          have hdeg3 : Fv.card ≤ 3 := by omega
          let pfn : Fin Fv.card → Fin 4 := fun i =>
            if i.val = 0 then 0 else ⟨1 + i.val, by omega⟩
          refine ⟨Fv.card, fun i => (r.rotate ^ i.val) d0, .caseA, pfn, hinj, hfib, hrot,
            fun a b h => ?_, by simp [hlf], fun i => ?_⟩
          · dsimp only [pfn]; have := Fin.lt_def.mp h
            split_ifs <;> exact Fin.lt_def.mpr (by dsimp; omega)
          · have hmem : (r.rotate ^ i.val) d0 ∈ Fv :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfib _).mpr ⟨i, rfl⟩⟩
            by_cases hi0 : i.val = 0
            · have hgt : v.val < d0.reverse.vertex := (Finset.mem_filter.mp hd0O).2
              simp [pfn, hi0, hgt, not_lt_of_gt hgt]
            · have hne : (r.rotate ^ i.val) d0 ≠ d0 := fun h =>
                hi0 (congrArg Fin.val (@hinj i ⟨0, hdeg_pos⟩ h))
              have hnotO : (r.rotate ^ i.val) d0 ∉ Out := fun hm => by
                obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hOut1
                rw [hx, Finset.mem_singleton] at hd0O hm; exact hne (hm.trans hd0O.symm)
              have hnotgt : ¬ v.val < ((r.rotate ^ i.val) d0).reverse.vertex := fun hgt =>
                hnotO (Finset.mem_filter.mpr ⟨hmem, hgt⟩)
              have hlt : ((r.rotate ^ i.val) d0).reverse.vertex < v.val := by
                have := (hdart_rev_lt _ hmem).2; omega
              have hp23 : pfn i = 2 ∨ pfn i = 3 := by
                dsimp only [pfn]; rw [ite_eq_right hi0]
                have : i.val = 1 ∨ i.val = 2 := by omega
                rcases this with h | h <;> [left; right] <;> exact Fin.ext (by dsimp; omega)
              have hnot01 : ¬ (pfn i = 0 ∨ pfn i = 1) := by
                rcases hp23 with h | h <;> rw [h] <;> decide
              simp [hlt, hnotgt, hp23, hnot01]
        · have hOut2 : Out.card = 2 := by omega
          by_cases hadj : ∃ d0 ∈ Out, r.rotate d0 ∈ Out
          · obtain ⟨d0, hd0O, hr0O⟩ := hadj
            have hd0F := (Finset.mem_filter.mp hd0O).1
            obtain ⟨hinj, hfib, hrot⟩ := horb d0 hd0F
            refine ⟨Fv.card, fun i => (r.rotate ^ i.val) d0, .caseA,
              fun i => ⟨i.val, by omega⟩, hinj, hfib, hrot,
              fun a b h => Fin.lt_def.mpr (Fin.lt_def.mp h), by simp [hlf], fun i => ?_⟩
            have hmem : (r.rotate ^ i.val) d0 ∈ Fv :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfib _).mpr ⟨i, rfl⟩⟩
            have hne01 : d0 ≠ r.rotate d0 := fun h => by
              have h01 := @hinj ⟨0, hdeg_pos⟩ ⟨1, by omega⟩ (by simpa using h)
              have := congrArg Fin.val h01; simp at this
            have hOut_eq : Out = {d0, r.rotate d0} :=
              (Finset.eq_of_subset_of_card_le (fun x hx => by
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hd0O
                · rw [Finset.mem_singleton.mp hx']; exact hr0O)
                (by rw [Finset.card_pair hne01, hOut2])).symm
            by_cases hi : i.val < 2
            · have hiO : (r.rotate ^ i.val) d0 ∈ Out := by
                have : i.val = 0 ∨ i.val = 1 := by omega
                rcases this with h | h <;> rw [h]
                · exact hd0O
                · simpa using hr0O
              have hgt : v.val < ((r.rotate ^ i.val) d0).reverse.vertex :=
                (Finset.mem_filter.mp hiO).2
              simp [hgt, not_lt_of_gt hgt, Fin.ext_iff]; omega
            · have hnotO : (r.rotate ^ i.val) d0 ∉ Out := by
                rw [hOut_eq, Finset.mem_insert, Finset.mem_singleton]
                rintro (h | h)
                · have := congrArg Fin.val (@hinj i ⟨0, hdeg_pos⟩ h)
                  dsimp at this; omega
                · have := congrArg Fin.val (@hinj i ⟨1, by omega⟩ (by simpa using h))
                  dsimp at this; omega
              have hnotgt : ¬ v.val < ((r.rotate ^ i.val) d0).reverse.vertex := fun hgt =>
                hnotO (Finset.mem_filter.mpr ⟨hmem, hgt⟩)
              have hlt : ((r.rotate ^ i.val) d0).reverse.vertex < v.val := by
                have := (hdart_rev_lt _ hmem).2; omega
              simp [hlt, hnotgt, Fin.ext_iff]; omega
          · push Not at hadj
            have hstep_Out_In : ∀ d ∈ Out, r.rotate d ∈ InS := fun d hdO => by
              have hF : r.rotate d ∈ Fv := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _,
                  (r.vertex_rotate d).trans (Finset.mem_filter.mp (Finset.mem_filter.mp hdO).1).2⟩
              have hnotgt : ¬ v.val < (r.rotate d).reverse.vertex := fun hgt =>
                hadj d hdO (Finset.mem_filter.mpr ⟨hF, hgt⟩)
              exact Finset.mem_filter.mpr ⟨hF, by have := (hdart_rev_lt _ hF).2; omega⟩
            have hIn_ge : 2 ≤ InS.card := by
              have himg : Out.image r.rotate ⊆ InS := fun x hx => by
                obtain ⟨d, hdO, rfl⟩ := Finset.mem_image.mp hx; exact hstep_Out_In d hdO
              have := Finset.card_le_card himg
              rwa [Finset.card_image_of_injective _ r.rotate.injective, hOut2] at this
            have hdeg4 : Fv.card = 4 := by omega
            obtain ⟨d0, hd0I⟩ := Finset.card_pos.mp (by omega : 0 < InS.card)
            have hd0F := (Finset.mem_filter.mp hd0I).1
            obtain ⟨hinj, hfib, hrot⟩ := horb d0 hd0F
            have hstep_In_Out : ∀ d ∈ InS, r.rotate d ∈ Out := fun d hdI => by
              have hF : r.rotate d ∈ Fv := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _,
                  (r.vertex_rotate d).trans (Finset.mem_filter.mp (Finset.mem_filter.mp hdI).1).2⟩
              by_contra hnotO
              have hIn : r.rotate d ∈ InS := Finset.mem_filter.mpr
                ⟨hF, by have := (hdart_rev_lt _ hF).2;
                        have : ¬ v.val < (r.rotate d).reverse.vertex := fun hgt =>
                          hnotO (Finset.mem_filter.mpr ⟨hF, hgt⟩); omega⟩
              have himg_eq : Out.image r.rotate = InS :=
                Finset.eq_of_subset_of_card_le (fun x hx => by
                  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; exact hstep_Out_In y hy)
                  (by rw [Finset.card_image_of_injective _ r.rotate.injective]; omega)
              rw [← himg_eq] at hIn
              obtain ⟨y, hyO, hy_eq⟩ := Finset.mem_image.mp hIn
              have hdy : y = d := r.rotate.injective hy_eq
              rw [hdy] at hyO
              have h1 := (Finset.mem_filter.mp hyO).2
              have h2 := (Finset.mem_filter.mp hdI).2
              omega
            refine ⟨Fv.card, fun i => (r.rotate ^ i.val) d0, .caseB,
              fun i => ⟨i.val, by omega⟩, hinj, hfib, hrot,
              fun a b h => Fin.lt_def.mpr (Fin.lt_def.mp h), by simp [hlf], fun i => ?_⟩
            have hd1 : (r.rotate ^ 1) d0 ∈ Out := by simpa using hstep_In_Out d0 hd0I
            have hd2 : (r.rotate ^ 2) d0 ∈ InS := by
              have : (r.rotate ^ 2) d0 = r.rotate ((r.rotate ^ 1) d0) := by
                rw [pow_succ', Equiv.Perm.mul_apply]
              rw [this]; exact hstep_Out_In _ hd1
            have hd3 : (r.rotate ^ 3) d0 ∈ Out := by
              have : (r.rotate ^ 3) d0 = r.rotate ((r.rotate ^ 2) d0) := by
                rw [pow_succ', Equiv.Perm.mul_apply]
              rw [this]; exact hstep_In_Out _ hd2
            have hi4 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
            rcases hi4 with h | h | h | h
            · have hp : (⟨i.val, by omega⟩ : Fin 4) = 0 := Fin.ext h
              have hlt : ((r.rotate ^ i.val) d0).reverse.vertex < v.val := by
                rw [h]; simpa using (Finset.mem_filter.mp hd0I).2
              simp [hp, hlt, not_lt_of_gt hlt]
            · have hp : (⟨i.val, by omega⟩ : Fin 4) = 1 := Fin.ext h
              have hgt : v.val < ((r.rotate ^ i.val) d0).reverse.vertex := by
                rw [h]; exact (Finset.mem_filter.mp hd1).2
              simp [hp, hgt, not_lt_of_gt hgt]
            · have hp : (⟨i.val, by omega⟩ : Fin 4) = 2 := Fin.ext h
              have hlt : ((r.rotate ^ i.val) d0).reverse.vertex < v.val := by
                rw [h]; exact (Finset.mem_filter.mp hd2).2
              simp [hp, hlt, not_lt_of_gt hlt]
            · have hp : (⟨i.val, by omega⟩ : Fin 4) = 3 := Fin.ext h
              have hgt : v.val < ((r.rotate ^ i.val) d0).reverse.vertex := by
                rw [h]; exact (Finset.mem_filter.mp hd3).2
              simp [hp, hgt, not_lt_of_gt hgt]


end PlanarBilinearPorts

end Papers.arxiv_2509_11322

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

public import Papers.arxiv_2509_11322.PlanarGraphOps

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ComponentEuler
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeContractionGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.ContractionGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Transport
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Edge Subdivision, Euler Inequality, and Planar Triangulation

Further planar-graph primitives built on `Papers.«arxiv-2509.11322».PlanarGraphOps`:

## Main results

* `isPlanarGraph_subdivideEdge`: subdividing an edge preserves planarity.
* `card_edgeFinset_le_of_isPlanarGraph`: Euler inequality `|E| ≤ 3n - 6` for `n ≥ 3`.
* `exists_triangulation_of_connected`: extending any genus-zero rotation system to one whose every
  face has boundary length at most `3`.
-/

public section

namespace Papers.arxiv_2509_11322

open Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
open Finset

/-- Subdividing an edge `{u, v}` of a planar graph `G` (replacing `{u, v}` with a path `u - w - v`
through a new vertex `w`) preserves planarity. -/
theorem isPlanarGraph_subdivideEdge {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n)
    (hadj : G.Adj u v) (hG : IsPlanarGraph G) :
    IsPlanarGraph (SimpleGraph.fromRel fun a b : Fin (n + 1) =>
      (∃ (ha : a.val < n) (hb : b.val < n),
        G.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ ∧
          s(⟨a.val, ha⟩, ⟨b.val, hb⟩) ≠ s(u, v)) ∨
      (a = Fin.last n ∧ (b = u.castSucc ∨ b = v.castSucc))) := by
  classical
  have huv : u ≠ v := G.ne_of_adj hadj
  obtain ⟨rG, hrG⟩ := (isPlanarGraph_iff_exists_rotationSystem G).mp hG
  let LG := toListedGraph G
  have hLG := toListedGraph_endpoints_declared G
  -- Find the edge `i` in `LG` corresponding to `{u, v}`.
  have hex : ∃ i : Fin LG.edges.length,
      (Dart.vertex (G := LG) (i, false) = u.val ∧ Dart.vertex (G := LG) (i, true) = v.val) ∨
      (Dart.vertex (G := LG) (i, false) = v.val ∧ Dart.vertex (G := LG) (i, true) = u.val) := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
        ((mem_toListedGraph_edges G (u.val, v.val)).mpr ⟨u.isLt, v.isLt, hlt, hadj⟩)
      refine ⟨⟨k, hk⟩, Or.inl ?_⟩
      rw [dart_vertex_false, dart_vertex_true]
      exact ⟨congrArg Prod.fst hget, congrArg Prod.snd hget⟩
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
        ((mem_toListedGraph_edges G (v.val, u.val)).mpr ⟨v.isLt, u.isLt, hgt, hadj.symm⟩)
      refine ⟨⟨k, hk⟩, Or.inr ?_⟩
      rw [dart_vertex_false, dart_vertex_true]
      exact ⟨congrArg Prod.fst hget, congrArg Prod.snd hget⟩
  obtain ⟨i, hi⟩ := hex
  -- Replace edge `i = (a, b)` with `(a, n)` and append edge `(n, b)`: contracting `(n, b)` yields
  -- `LG` up to edge index!
  let a : ℕ := Dart.vertex (G := LG) (i, false)
  let b : ℕ := Dart.vertex (G := LG) (i, true)
  have hblt : b < n := by
    rcases hi with ⟨_, h2⟩ | ⟨_, h2⟩
    · change Dart.vertex (G := LG) (i, true) < n; rw [h2]; exact v.isLt
    · change Dart.vertex (G := LG) (i, true) < n; rw [h2]; exact u.isLt
  have hbn : n ≠ b := Nat.ne_of_gt hblt
  let G0 : Graph := ⟨n :: LG.vertices, LG.edges.set i.val (a, n)⟩
  let H : Graph := lastEdgeGraph G0 n b
  have hlenG0 : G0.edges.length = LG.edges.length := List.length_set
  have hH_decl : ∀ w ∈ H.incidenceVertices, w ∈ G0.vertices := by
    intro w hw
    obtain ⟨e, he, hwe⟩ := List.mem_flatMap.mp hw
    simp only [H, lastEdgeGraph, G0, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · by_cases heq : e = (a, n)
      · subst heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hwe
        rcases hwe with rfl | rfl
        · exact List.mem_cons_of_mem _ (vertex_mem hLG (i, false))
        · exact List.mem_cons_self
      · have hmem : e ∈ LG.edges := by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
          rw [List.length_set] at hj
          by_cases hji : j = i.val
          · subst hji; rw [List.getElem_set_self] at heq; exact absurd rfl heq
          · rw [List.getElem_set_ne (Ne.symm hji)]; exact List.getElem_mem hj
        exact List.mem_cons_of_mem _ (hLG w (List.mem_flatMap.mpr ⟨e, hmem, hwe⟩))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwe
      rcases hwe with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (vertex_mem hLG (i, true))
  -- Build a rotation system `rH` on `H` whose contraction along `(n, b)` transports to `rG`!
  -- At vertex `n`, the two darts are `(i', true)` and `(last, false)` forming a 2-cycle.
  -- At every other vertex `w ≠ n`, replace dart `(i, true)` at `b` by `(last, true)`!
  let i0 : Fin G0.edges.length := ⟨i.val, hlenG0.symm ▸ i.isLt⟩
  let d_in : Dart H := retainedLastEdgeDart G0 n b (i0, true)
  let d_ln : Dart H := lastEdgeDart G0 n b false
  let d_lb : Dart H := lastEdgeDart G0 n b true
  have hd_in_v : d_in.vertex = n := by
    rw [vertex_retainedLastEdgeDart, dart_vertex_true]
    simp [G0, i0]
  have hd_ln_v : d_ln.vertex = n := by simp [d_ln]
  have hd_lb_v : d_lb.vertex = b := by simp [d_lb]
  -- Bijection `Dart H ≃ Option (Option (Dart LG))` where `none ↦ d_ln`, `some none ↦ d_in`,
  -- `some (some (i, true)) ↦ d_lb`, and every other `some (some d) ↦ retained d`!
  let eLG0 : Dart LG ≃ Dart G0 := (finCongr hlenG0.symm).prodCongr (Equiv.refl Bool)
  let oldToH (d : Dart LG) : Dart H :=
    if d = (i, true) then d_lb else retainedLastEdgeDart G0 n b (eLG0 d)
  have h_old_ne_in (d : Dart LG) : oldToH d ≠ d_in := by
    dsimp only [oldToH]
    split_ifs with h
    · intro heq
      have := congrArg Dart.vertex heq
      rw [hd_lb_v, hd_in_v] at this; exact hbn this.symm
    · intro heq
      apply h
      have h1 : some (some (eLG0 d)) = some (some (i0, true)) :=
        (lastEdgeDartEquiv G0 n b).symm.injective heq
      exact eLG0.injective (Option.some.inj (Option.some.inj h1))
  have h_old_ne_ln (d : Dart LG) : oldToH d ≠ d_ln := by
    dsimp only [oldToH]
    split_ifs with h
    · intro heq; have := congrArg Prod.snd heq; cases this
    · intro heq
      have := (lastEdgeDartEquiv G0 n b).symm.injective heq
      simp at this
  have h_old_v (d : Dart LG) : (oldToH d).vertex = d.vertex := by
    dsimp only [oldToH]
    split_ifs with h
    · subst h; exact hd_lb_v
    · rw [vertex_retainedLastEdgeDart]
      rcases d with ⟨j, s⟩
      change (if s then (G0.edges.getD j.val (0, 0)).2 else (G0.edges.getD j.val (0, 0)).1) =
        if s then (LG.edges.getD j.val (0, 0)).2 else (LG.edges.getD j.val (0, 0)).1
      rw [List.getD_eq_getElem _ _ (hlenG0.symm ▸ j.isLt), List.getD_eq_getElem _ _ j.isLt]
      by_cases hji : j = i
      · subst hji
        have hs : s = false := by cases s <;> [rfl; exact absurd rfl h]
        subst hs
        change (LG.edges.set j.val (a, n))[j.val].1 = LG.edges[j.val].1
        rw [List.getElem_set_self]
        exact dart_vertex_false j
      · change (if s then (LG.edges.set i.val (a, n))[j.val].2 else
            (LG.edges.set i.val (a, n))[j.val].1) =
          if s then LG.edges[j.val].2 else LG.edges[j.val].1
        rw [List.getElem_set_ne (Ne.symm (Fin.val_ne_of_ne hji))]
  have h_old_inj : Function.Injective oldToH := by
    intro d₁ d₂ heq
    dsimp only [oldToH] at heq
    split_ifs at heq with h1 h2 h2
    · exact h1.trans h2.symm
    · exfalso
      have := (lastEdgeDartEquiv G0 n b).symm.injective heq
      cases this
    · exfalso
      have := (lastEdgeDartEquiv G0 n b).symm.injective heq
      cases this
    · have h1' := (lastEdgeDartEquiv G0 n b).symm.injective heq
      exact eLG0.injective (Option.some.inj (Option.some.inj h1'))
  let eSplit : Dart LG ⊕ Bool ≃ Dart H :=
    Equiv.ofBijective (Sum.elim oldToH fun s => if s then d_ln else d_in) ⟨(by
      intro x y hxy
      rcases x with d₁ | s₁ <;> rcases y with d₂ | s₂
      · exact congrArg Sum.inl (h_old_inj hxy)
      · cases s₂ <;> [exact absurd hxy (h_old_ne_in d₁); exact absurd hxy (h_old_ne_ln d₁)]
      · cases s₁ <;> [exact absurd hxy.symm (h_old_ne_in d₂);
          exact absurd hxy.symm (h_old_ne_ln d₂)]
      · cases s₁ <;> cases s₂ <;> try rfl
        · exfalso
          have := (lastEdgeDartEquiv G0 n b).symm.injective hxy
          cases this
        · exfalso
          have := (lastEdgeDartEquiv G0 n b).symm.injective hxy
          cases this), (by
      intro d
      obtain ⟨z, rfl⟩ := (lastEdgeDartEquiv G0 n b).symm.surjective d
      rcases z with _ | (_ | d0)
      · exact ⟨Sum.inl (i, true), by simp [oldToH, d_lb, lastEdgeDart]⟩
      · exact ⟨Sum.inr true, rfl⟩
      · by_cases hd0 : d0 = (i0, true)
        · subst hd0; exact ⟨Sum.inr false, rfl⟩
        · refine ⟨Sum.inl (eLG0.symm d0), ?_⟩
          have hne' : eLG0.symm d0 ≠ (i, true) := fun h => hd0 (by
            have := congrArg eLG0 h
            rw [Equiv.apply_symm_apply] at this
            exact this)
          simp [oldToH, hne', retainedLastEdgeDart])⟩
  let p0 : Equiv.Perm (Dart LG ⊕ Bool) := Equiv.sumCongr rG.rotate (Equiv.swap false true)
  have hp0_pow (m : ℤ) : ∀ x : Dart LG ⊕ Bool, (p0 ^ m) x = match x with
      | Sum.inl d => Sum.inl ((rG.rotate ^ m) d)
      | Sum.inr s => Sum.inr (((Equiv.swap false true) ^ m) s) := by
    have hmul : ∀ (k : ℕ) (x : Dart LG ⊕ Bool), (p0 ^ k) x = match x with
        | Sum.inl d => Sum.inl ((rG.rotate ^ k) d)
        | Sum.inr s => Sum.inr (((Equiv.swap false true) ^ k) s) := by
      intro k
      induction k with
      | zero => intro x; cases x <;> rfl
      | succ k ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        cases x <;> simp [p0, pow_succ', Equiv.Perm.mul_apply]
    intro x
    cases m with
    | ofNat k => exact hmul k x
    | negSucc k =>
      have hinv : p0⁻¹ = Equiv.sumCongr rG.rotate⁻¹ (Equiv.swap false true)⁻¹ := by
        ext z; cases z <;> rfl
      have hmul_inv : ∀ (j : ℕ) (z : Dart LG ⊕ Bool), (p0⁻¹ ^ j) z = match z with
          | Sum.inl d => Sum.inl ((rG.rotate⁻¹ ^ j) d)
          | Sum.inr s => Sum.inr (((Equiv.swap false true)⁻¹ ^ j) s) := by
        intro j
        induction j with
        | zero => intro z; cases z <;> rfl
        | succ j ih =>
          intro z
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          cases z <;> simp [hinv, pow_succ', Equiv.Perm.mul_apply]
      simpa only [zpow_negSucc, ← inv_pow] using hmul_inv (k + 1) x
  let rH : RotationSystem H :=
    { rotate := eSplit.permCongr p0
      sameCycle_iff := fun x y => by
        obtain ⟨x, rfl⟩ := eSplit.surjective x
        obtain ⟨y, rfl⟩ := eSplit.surjective y
        rw [Equiv.Perm.sameCycle_equiv_iff eSplit p0 (eSplit.permCongr p0) (fun _ => by simp)]
        have hlt_LG (d : Dart LG) : d.vertex < n :=
          (mem_toListedGraph_vertices G d.vertex).mp (vertex_mem hLG d)
        cases x with
        | inl d₁ =>
          cases y with
          | inl d₂ =>
            have hsc : p0.SameCycle (Sum.inl d₁) (Sum.inl d₂) ↔ rG.rotate.SameCycle d₁ d₂ := by
              constructor
              · rintro ⟨m, hm⟩; rw [hp0_pow] at hm; exact ⟨m, Sum.inl.inj hm⟩
              · rintro ⟨m, hm⟩; exact ⟨m, by rw [hp0_pow]; exact congrArg Sum.inl hm⟩
            rw [hsc]
            change rG.rotate.SameCycle d₁ d₂ ↔ (oldToH d₁).vertex = (oldToH d₂).vertex
            rw [rG.sameCycle_iff, h_old_v, h_old_v]
          | inr s₂ =>
            have hsc : ¬ p0.SameCycle (Sum.inl d₁) (Sum.inr s₂) := by
              rintro ⟨m, hm⟩; rw [hp0_pow] at hm; cases hm
            have hv1 : (eSplit (Sum.inl d₁)).vertex < n := by
              change (oldToH d₁).vertex < n; rw [h_old_v]; exact hlt_LG d₁
            have hv2 : (eSplit (Sum.inr s₂)).vertex = n := by
              cases s₂ <;> [exact hd_in_v; exact hd_ln_v]
            simp only [hsc, false_iff]; omega
        | inr s₁ =>
          cases y with
          | inl d₂ =>
            have hsc : ¬ p0.SameCycle (Sum.inr s₁) (Sum.inl d₂) := by
              rintro ⟨m, hm⟩; rw [hp0_pow] at hm; cases hm
            have hv1 : (eSplit (Sum.inr s₁)).vertex = n := by
              cases s₁ <;> [exact hd_in_v; exact hd_ln_v]
            have hv2 : (eSplit (Sum.inl d₂)).vertex < n := by
              change (oldToH d₂).vertex < n; rw [h_old_v]; exact hlt_LG d₂
            simp only [hsc, false_iff]; omega
          | inr s₂ =>
            have hv1 : (eSplit (Sum.inr s₁)).vertex = n := by
              cases s₁ <;> [exact hd_in_v; exact hd_ln_v]
            have hv2 : (eSplit (Sum.inr s₂)).vertex = n := by
              cases s₂ <;> [exact hd_in_v; exact hd_ln_v]
            rw [hv1, hv2]
            simp only [iff_true]
            cases s₁ <;> cases s₂
            · exact .rfl
            · exact ⟨1, by rw [hp0_pow]; simp⟩
            · exact ⟨1, by rw [hp0_pow]; simp⟩
            · exact .rfl }
  -- Now `rH.contractLastEdge hbn` is literally isomorphic (via `transport`) to `rG`!
  let C := contractLastEdgeGraph G0 n b
  let eC : Dart LG ≃ Dart C := eLG0.trans (Dart.relabelEquiv G0 (Function.update id n b))
  have heC_v : ∀ d : Dart LG, (eC d).vertex = d.vertex := by
    intro d
    change (Dart.relabelEquiv G0 (Function.update id n b) (eLG0 d)).vertex = d.vertex
    rw [Dart.vertex_relabelEquiv]
    by_cases hd : d = (i, true)
    · subst hd
      have h1 : (eLG0 (i, true)).vertex = n := by
        rw [← vertex_retainedLastEdgeDart G0 n b]; exact hd_in_v
      rw [h1, Function.update_self]
    · have h1 : (eLG0 d).vertex = d.vertex := by
        have := h_old_v d
        simpa [oldToH, hd, vertex_retainedLastEdgeDart] using this
      have hlt : d.vertex < n := (mem_toListedGraph_vertices G d.vertex).mp (vertex_mem hLG d)
      rw [h1, Function.update_of_ne (Nat.ne_of_lt hlt)]; rfl
  have heC_rot : ∀ d : Dart LG,
      (rH.contractLastEdge hbn).rotate (eC d) = eC (rG.rotate d) := by
    intro d
    -- Check using `rotate_contractLastEdge` + `removeNone`!
    let f := ((contractLastEdgeDartEquiv G0 n b).trans
      (lastEdgeDartEquiv C b b)).permCongr (rH.rotate * Equiv.swap d_lb d_ln)
    have hcoord := contractLastEdge_coordinates G0 n b
    -- Helper: what does `rH.rotate * swap d_lb d_ln` do on `oldToH d`?
    have hrot_old (x : Dart LG) : rH.rotate (oldToH x) = oldToH (rG.rotate x) := by
      change eSplit (Equiv.sumCongr rG.rotate (Equiv.swap false true) (eSplit.symm (oldToH x))) = _
      have : eSplit.symm (oldToH x) = Sum.inl x :=
        eSplit.symm_apply_eq.mpr rfl
      rw [this]; rfl
    have hrot_in : rH.rotate d_in = d_ln := by
      change eSplit (Equiv.sumCongr rG.rotate (Equiv.swap false true) (eSplit.symm d_in)) = _
      have : eSplit.symm d_in = Sum.inr false := eSplit.symm_apply_eq.mpr rfl
      rw [this]; rfl
    have hrot_ln : rH.rotate d_ln = d_in := by
      change eSplit (Equiv.sumCongr rG.rotate (Equiv.swap false true) (eSplit.symm d_ln)) = _
      have : eSplit.symm d_ln = Sum.inr true := eSplit.symm_apply_eq.mpr rfl
      rw [this]; rfl
    have hcomp (x : Dart H) :
        ((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b)) x =
        (Dart.relabelEquiv G0 (Function.update id n b)).optionCongr.optionCongr
          (lastEdgeDartEquiv G0 n b x) := by
      rw [hcoord]; rfl
    have hpre_some (x : Dart LG) :
        ((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b)).symm
          (some (some (eC x))) = retainedLastEdgeDart G0 n b (eLG0 x) := by
      apply ((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b)).injective
      rw [Equiv.apply_symm_apply, hcomp]
      simp only [retainedLastEdgeDart, Equiv.apply_symm_apply, Equiv.optionCongr_apply,
        Option.map_some]
      rfl
    have hpre_snone :
        ((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b)).symm
          (some none) = d_ln := by
      apply ((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b)).injective
      rw [Equiv.apply_symm_apply, hcomp]
      simp only [d_ln, lastEdgeDart, Equiv.apply_symm_apply]
      rfl
    have hpre_none :
        ((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b)).symm
          none = d_lb := by
      apply ((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b)).injective
      rw [Equiv.apply_symm_apply, hcomp]
      simp only [d_lb, lastEdgeDart, Equiv.apply_symm_apply]
      rfl
    have hin_ne_lb : d_in ≠ d_lb := fun h => hbn (by
      have := congrArg Dart.vertex h; rw [hd_in_v, hd_lb_v] at this; exact this)
    have hin_ne_ln : d_in ≠ d_ln := fun h => by
      have := (lastEdgeDartEquiv G0 n b).symm.injective h
      cases this
    have hf_none : f none = some (some (eC (i, true))) := by
      change ((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b))
        ((rH.rotate * Equiv.swap d_lb d_ln)
          (((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b)).symm none)) = _
      rw [hpre_none, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hrot_ln, hcomp]
      simp only [d_in, retainedLastEdgeDart, Equiv.apply_symm_apply, Equiv.optionCongr_apply,
        Option.map_some]
      rfl
    have hf_in : f (some (some (eC (i, true)))) = some none := by
      change ((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b))
        ((rH.rotate * Equiv.swap d_lb d_ln)
          (((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b)).symm
            (some (some (eC (i, true)))))) = _
      rw [hpre_some]
      have heq_in : retainedLastEdgeDart G0 n b (eLG0 (i, true)) = d_in := rfl
      rw [heq_in, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hin_ne_lb hin_ne_ln,
        hrot_in, hcomp]
      simp only [d_ln, lastEdgeDart, Equiv.apply_symm_apply]
      rfl
    have hf_old (x : Dart LG) (hx : x ≠ (i, true)) :
        f (some (some (eC x))) =
          if rG.rotate x = (i, true) then none else some (some (eC (rG.rotate x))) := by
      have hne1 : retainedLastEdgeDart G0 n b (eLG0 x) ≠ d_lb := fun h => by
        have := (lastEdgeDartEquiv G0 n b).symm.injective h
        cases this
      have hne2 : retainedLastEdgeDart G0 n b (eLG0 x) ≠ d_ln := fun h => by
        have := (lastEdgeDartEquiv G0 n b).symm.injective h
        cases this
      change ((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b))
        ((rH.rotate * Equiv.swap d_lb d_ln)
          (((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b)).symm
            (some (some (eC x))))) = _
      rw [hpre_some, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have holdx : retainedLastEdgeDart G0 n b (eLG0 x) = oldToH x := by simp [oldToH, hx]
      rw [holdx, hrot_old, hcomp]
      by_cases hrx : rG.rotate x = (i, true)
      · rw [ite_eq_left hrx]
        simp only [oldToH, hrx, ↓reduceIte, d_lb, lastEdgeDart, Equiv.apply_symm_apply]
        rfl
      · rw [ite_eq_right hrx]
        simp only [oldToH, hrx, ↓reduceIte, retainedLastEdgeDart, Equiv.apply_symm_apply,
          Equiv.optionCongr_apply, Option.map_some]
        rfl
    have hf_snone :
        f (some none) =
          if rG.rotate (i, true) = (i, true) then none
          else some (some (eC (rG.rotate (i, true)))) := by
      change ((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b))
        ((rH.rotate * Equiv.swap d_lb d_ln)
          (((contractLastEdgeDartEquiv G0 n b).trans (lastEdgeDartEquiv C b b)).symm
            (some none))) = _
      rw [hpre_snone, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      have hlb_old : d_lb = oldToH (i, true) := by simp [oldToH]
      rw [hlb_old, hrot_old, hcomp]
      by_cases hri : rG.rotate (i, true) = (i, true)
      · rw [ite_eq_left hri]
        simp only [oldToH, hri, ↓reduceIte, d_lb, lastEdgeDart, Equiv.apply_symm_apply]
        rfl
      · rw [ite_eq_right hri]
        simp only [oldToH, hri, ↓reduceIte, retainedLastEdgeDart, Equiv.apply_symm_apply,
          Equiv.optionCongr_apply, Option.map_some]
        rfl
    -- Compute `g = Equiv.removeNone f`.
    let g := Equiv.removeNone f
    have hg_apply (y : Option (Dart C)) :
        some (g y) = if f (some y) = none then f none else f (some y) := by
      cases hfy : f (some y) with
      | none =>
        rw [ite_eq_left rfl]
        exact Equiv.removeNone_none f hfy
      | some z =>
        rw [ite_eq_right (by simp)]
        exact (Equiv.removeNone_some f ⟨z, hfy⟩).trans hfy
    have hg_none : g none = some (eC (rG.rotate (i, true))) := by
      apply Option.some.inj
      rw [hg_apply, hf_snone]
      by_cases hri : rG.rotate (i, true) = (i, true)
      · simp [hri, hf_none]
      · simp [hri]
    have hg_in : g (some (eC (i, true))) = none := by
      apply Option.some.inj
      rw [hg_apply, hf_in]
      simp
    have hg_old (x : Dart LG) (hx : x ≠ (i, true)) :
        g (some (eC x)) = some (eC (rG.rotate x)) := by
      apply Option.some.inj
      rw [hg_apply, hf_old x hx]
      by_cases hrx : rG.rotate x = (i, true)
      · simp [hrx, hf_none]
      · simp [hrx]
    -- Finally compute `Equiv.removeNone g (eC d)`.
    have hrg_apply (y : Dart C) :
        some (Equiv.removeNone g y) = if g (some y) = none then g none else g (some y) := by
      cases hgy : g (some y) with
      | none =>
        rw [ite_eq_left rfl]
        exact Equiv.removeNone_none g hgy
      | some z =>
        rw [ite_eq_right (by simp)]
        exact (Equiv.removeNone_some g ⟨z, hgy⟩).trans hgy
    rw [rotate_contractLastEdge]
    change Equiv.removeNone g (eC d) = eC (rG.rotate d)
    apply Option.some.inj
    rw [hrg_apply]
    by_cases hd : d = (i, true)
    · subst hd; simp [hg_in, hg_none]
    · simp [hg_old d hd]
  -- Therefore `rH.contractLastEdge hbn = rG.transport eC ...`, hence has genus zero!
  have heC_v_iff : ∀ x y : Dart LG, (eC x).vertex = (eC y).vertex ↔ x.vertex = y.vertex :=
    fun x y => by rw [heC_v, heC_v]
  have heC_rev : ∀ x : Dart LG, eC x.reverse = (eC x).reverse := fun _ => rfl
  have hC_decl : ∀ w ∈ C.incidenceVertices, w ∈ C.vertices :=
    endpoints_declared_contractLastEdge hH_decl
  have hrC_eq : rH.contractLastEdge hbn = rG.transport eC heC_v_iff := by
    have hrot : (rH.contractLastEdge hbn).rotate = (rG.transport eC heC_v_iff).rotate := by
      apply Equiv.ext
      intro y
      obtain ⟨x, rfl⟩ := eC.surjective y
      simp [heC_rot, RotationSystem.transport]
    cases h1 : rH.contractLastEdge hbn
    cases h2 : rG.transport eC heC_v_iff
    rw [h1, h2] at hrot
    simp only [RotationSystem.mk.injEq]
    exact hrot
  have hrC_gz : (rH.contractLastEdge hbn).NumericalGenusZero := by
    rw [hrC_eq]
    exact rG.numericalGenusZero_transport eC heC_v_iff heC_rev hLG hC_decl hrG
  -- By polygonal restoration (`numericalGenusZero_of_contractLastEdge`), `rH` has genus 0.
  have hrH_gz : rH.NumericalGenusZero :=
    rH.numericalGenusZero_of_contractLastEdge hbn hH_decl hrC_gz
  -- Extract the subdivided simple graph from `H` via `isPlanarGraph_of_listed_supergraph`!
  let φ : Fin (n + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  refine isPlanarGraph_of_listed_supergraph _ H φ hH_decl ⟨rH, hrH_gz⟩ ?_
  have hab_uv : (a = u.val ∧ b = v.val) ∨ (a = v.val ∧ b = u.val) := hi
  have h_an : (a, n) ∈ H.edges := by
    apply List.mem_append_left
    change (a, n) ∈ LG.edges.set i.val (a, n)
    rw [List.mem_iff_getElem]
    exact ⟨i.val, by rw [List.length_set]; exact i.isLt, by rw [List.getElem_set_self]⟩
  have h_nb : (n, b) ∈ H.edges := List.mem_append_right _ (List.mem_singleton_self _)
  have hrel : ∀ x y : Fin (n + 1),
      ((∃ (hx : x.val < n) (hy : y.val < n),
          G.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ ∧ s(⟨x.val, hx⟩, ⟨y.val, hy⟩) ≠ s(u, v)) ∨
        (x = Fin.last n ∧ (y = u.castSucc ∨ y = v.castSucc))) →
      (x.val, y.val) ∈ H.edges ∨ (y.val, x.val) ∈ H.edges := by
    intro x y h
    rcases h with ⟨hx, hy, hadjxy, hne_uv⟩ | ⟨rfl, hy⟩
    · have hne : x.val ≠ y.val := fun h => G.ne_of_adj hadjxy (Fin.ext h)
      have hLG_i : LG.edges[i] = (a, b) := Dart.edge_eq_vertices i
      have hmem_set : ∀ p : ℕ × ℕ, p ∈ LG.edges → p ≠ (a, b) → p ∈ H.edges := by
        intro p hp hpne
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hji : j ≠ i.val := fun h => hpne (by subst h; exact hLG_i)
        apply List.mem_append_left
        change LG.edges[j] ∈ LG.edges.set i.val (a, n)
        rw [List.mem_iff_getElem]
        exact ⟨j, by rw [List.length_set]; exact hj, by rw [List.getElem_set_ne (Ne.symm hji)]⟩
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · left
        refine hmem_set (x.val, y.val)
          ((mem_toListedGraph_edges G _).mpr ⟨hx, hy, hlt, hadjxy⟩) ?_
        intro heq
        apply hne_uv
        rcases hab_uv with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
        · have hx' : (⟨x.val, hx⟩ : Fin n) = u := Fin.ext ((Prod.mk.inj heq).1.trans ha')
          have hy' : (⟨y.val, hy⟩ : Fin n) = v := Fin.ext ((Prod.mk.inj heq).2.trans hb')
          rw [hx', hy']
        · have hx' : (⟨x.val, hx⟩ : Fin n) = v := Fin.ext ((Prod.mk.inj heq).1.trans ha')
          have hy' : (⟨y.val, hy⟩ : Fin n) = u := Fin.ext ((Prod.mk.inj heq).2.trans hb')
          rw [hx', hy', Sym2.eq_swap]
      · right
        refine hmem_set (y.val, x.val)
          ((mem_toListedGraph_edges G _).mpr ⟨hy, hx, hgt, hadjxy.symm⟩) ?_
        intro heq
        apply hne_uv
        rcases hab_uv with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
        · have hy' : (⟨y.val, hy⟩ : Fin n) = u := Fin.ext ((Prod.mk.inj heq).1.trans ha')
          have hx' : (⟨x.val, hx⟩ : Fin n) = v := Fin.ext ((Prod.mk.inj heq).2.trans hb')
          rw [hx', hy', Sym2.eq_swap]
        · have hy' : (⟨y.val, hy⟩ : Fin n) = v := Fin.ext ((Prod.mk.inj heq).1.trans ha')
          have hx' : (⟨x.val, hx⟩ : Fin n) = u := Fin.ext ((Prod.mk.inj heq).2.trans hb')
          rw [hx', hy']
    · rcases hy with rfl | rfl <;> rcases hab_uv with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · exact Or.inr (by simpa [ha'] using h_an)
      · exact Or.inl (by simpa [hb'] using h_nb)
      · exact Or.inl (by simpa [hb'] using h_nb)
      · exact Or.inr (by simpa [ha'] using h_an)
  intro x y hxy
  rw [SimpleGraph.fromRel_adj] at hxy
  rcases hxy.2 with h1 | h2
  · exact hrel x y h1
  · exact (hrel y x h2).symm

/-! ### 4. Euler's Inequality (`|E| ≤ 3n - 6`) -/

/-- Helper: in a simple listed graph (no loops, no duplicate unordered edges) with minimum degree
`≥ 2` at every incident vertex, every face orbit has at least `3` darts. -/
private lemma three_le_card_face_orbit_of_simple_minDeg_two {n : ℕ} (G : SimpleGraph (Fin n))
    (r : RotationSystem (toListedGraph G))
    (hdeg : ∀ v : Fin n, (∃ d : Dart (toListedGraph G), d.vertex = v.val) →
      2 ≤ (Finset.univ.filter fun d : Dart (toListedGraph G) => d.vertex = v.val).card)
    (d : Dart (toListedGraph G)) :
    3 ≤ (Finset.univ.filter fun e : Dart (toListedGraph G) => r.faceNext.SameCycle d e).card := by
  classical
  let LG := toListedGraph G
  have hne_loop (a : Dart LG) : a.vertex ≠ a.reverse.vertex := by
    rcases a with ⟨i, b⟩
    have hm := (mem_toListedGraph_edges G LG.edges[i]).mp (List.getElem_mem i.isLt)
    cases b
    · rw [dart_vertex_false, show Dart.reverse (i, false) = (i, true) from rfl, dart_vertex_true]
      exact Nat.ne_of_lt hm.2.2.1
    · rw [dart_vertex_true, show Dart.reverse (i, true) = (i, false) from rfl, dart_vertex_false]
      exact Nat.ne_of_gt hm.2.2.1
  have hnot_fix_rot (a : Dart LG) : r.rotate.symm a ≠ a := by
    intro hfix
    have hvlt : a.vertex < n :=
      (mem_toListedGraph_vertices G a.vertex).mp (vertex_mem (toListedGraph_endpoints_declared G) a)
    have h2 := hdeg ⟨a.vertex, hvlt⟩ ⟨a, rfl⟩
    have hsub : (Finset.univ.filter fun e : Dart LG => e.vertex = a.vertex) ⊆ {a} := by
      intro e he
      rw [Finset.mem_singleton]
      have hve : e.vertex = a.vertex := (Finset.mem_filter.mp he).2
      have hsc : r.rotate.SameCycle e a := (r.sameCycle_iff e a).mpr hve
      have hrot_fix : r.rotate a = a := by
        simpa using (congrArg r.rotate hfix).symm
      exact hsc.eq_of_right hrot_fix
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hcard
    change 2 ≤ (Finset.univ.filter fun e : Dart LG => e.vertex = a.vertex).card at h2
    omega
  -- Show `d`, `d₁ = r.faceNext d`, and `d₂ = r.faceNext d₁` are pairwise distinct!
  let d₁ := r.faceNext d
  let d₂ := r.faceNext d₁
  have hd_ne_d1 : d ≠ d₁ := by
    intro h
    have hv : d.vertex = d₁.vertex := congrArg Dart.vertex h
    have hd1v : d₁.vertex = d.reverse.vertex := by
      change (r.rotate.symm d.reverse).vertex = d.reverse.vertex
      rw [← r.vertex_rotate (r.rotate.symm d.reverse), r.rotate.apply_symm_apply]
    exact hne_loop d (hv.trans hd1v)
  have hd1_ne_d2 : d₁ ≠ d₂ := by
    intro h
    have hv : d₁.vertex = d₂.vertex := congrArg Dart.vertex h
    have hd2v : d₂.vertex = d₁.reverse.vertex := by
      change (r.rotate.symm d₁.reverse).vertex = d₁.reverse.vertex
      rw [← r.vertex_rotate (r.rotate.symm d₁.reverse), r.rotate.apply_symm_apply]
    exact hne_loop d₁ (hv.trans hd2v)
  have hd_ne_d2 : d ≠ d₂ := by
    intro h
    -- If `d₂ = d`, then `d₁` and `d` have swapped endpoints!
    have hd1v : d₁.vertex = d.reverse.vertex := by
      change (r.rotate.symm d.reverse).vertex = d.reverse.vertex
      rw [← r.vertex_rotate (r.rotate.symm d.reverse), r.rotate.apply_symm_apply]
    have hd2v : d₂.vertex = d₁.reverse.vertex := by
      change (r.rotate.symm d₁.reverse).vertex = d₁.reverse.vertex
      rw [← r.vertex_rotate (r.rotate.symm d₁.reverse), r.rotate.apply_symm_apply]
    have hrev_eq : d₁.reverse.vertex = d.vertex := by rw [← hd2v, ← h]
    -- Could `d₁.1 = d.1`?
    by_cases hsame : d₁.1 = d.1
    · by_cases hbc : d₁.2 = d.2
      · exact hd_ne_d1 (Prod.ext hsame.symm hbc.symm)
      · have hd1_eq : d₁ = d.reverse := by
          rcases d with ⟨i, b⟩
          rcases hd1' : d₁ with ⟨j, c⟩
          rw [hd1'] at hsame hbc
          dsimp only at hsame hbc
          subst hsame
          cases b <;> cases c <;> simp_all [Dart.reverse]
        exact hnot_fix_rot d.reverse hd1_eq
    · -- Otherwise `d.1` and `d₁.1` are two distinct edge indices in `LG` with the same unordered
      -- endpoints `{d.vertex, d.reverse.vertex}`, contradicting `toListedGraph_edges_nodup`!
      have hlt_d := ((mem_toListedGraph_edges G LG.edges[d.1]).mp (List.getElem_mem d.1.isLt)).2.2.1
      have hlt_d1 :=
        ((mem_toListedGraph_edges G LG.edges[d₁.1]).mp (List.getElem_mem d₁.1.isLt)).2.2.1
      have hpair_dart : ∀ x : Dart LG,
          (x.vertex = LG.edges[x.1].1 ∧ x.reverse.vertex = LG.edges[x.1].2) ∨
          (x.vertex = LG.edges[x.1].2 ∧ x.reverse.vertex = LG.edges[x.1].1) := by
        rintro ⟨idx, b⟩
        cases b
        · exact Or.inl ⟨dart_vertex_false idx, dart_vertex_true idx⟩
        · exact Or.inr ⟨dart_vertex_true idx, dart_vertex_false idx⟩
      have hpair_d := hpair_dart d
      have hpair_d1 := hpair_dart d₁
      have hedge_eq : LG.edges[d₁.1] = LG.edges[d.1] := by
        rcases hpair_d with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpair_d1 with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;>
          ext <;> omega
      exact hsame (List.nodup_iff_injective_getElem.mp (toListedGraph_edges_nodup G) hedge_eq)
  have hsub : ({d, d₁, d₂} : Finset (Dart LG)) ⊆
      Finset.univ.filter fun e : Dart LG => r.faceNext.SameCycle d e := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hx with rfl | rfl | rfl
    · exact .rfl
    · exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
    · exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
  calc 3 = ({d, d₁, d₂} : Finset (Dart LG)).card := by
        rw [Finset.card_insert_of_notMem (by simp [hd_ne_d1, hd_ne_d2]),
          Finset.card_pair hd1_ne_d2]
    _ ≤ _ := Finset.card_le_card hsub

/-- **Euler's inequality for finite simple planar graphs**: every planar simple graph on `n ≥ 3`
vertices has at most `3 * n - 6` edges. -/
theorem card_edgeFinset_le_of_isPlanarGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : IsPlanarGraph G) (hn : 3 ≤ n) :
    G.edgeFinset.card ≤ 3 * n - 6 := by
  classical
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm3 : m < 3
    · -- Base case `m + 1 = 3`: any simple graph on 3 vertices has at most `3 = 3 * 3 - 6` edges.
      have h3 : m + 1 = 3 := by omega
      have hle : G.edgeFinset.card ≤ (⊤ : SimpleGraph (Fin (m + 1))).edgeFinset.card :=
        Finset.card_le_card fun e he => by
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          induction e using Sym2.ind with | _ a b => exact G.ne_of_adj he
      have htop : (⊤ : SimpleGraph (Fin (m + 1))).edgeFinset.card = (m + 1).choose 2 := by
        simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin (m + 1))
      have hch : (m + 1).choose 2 = 3 := by rw [h3]; decide
      omega
    · -- `m ≥ 3`: check if some vertex `v` has degree `≤ 1` (even `≤ 3` works!).
      by_cases hlow : ∃ v : Fin (m + 1), G.degree v ≤ 3
      · obtain ⟨v, hv⟩ := hlow
        -- Delete vertex `v` using `v.succAbove : Fin m ↪ Fin (m + 1)`!
        let f : Fin m ↪ Fin (m + 1) := v.succAboveEmb
        let G' : SimpleGraph (Fin m) := G.comap f
        have hG'_pl : IsPlanarGraph G' := isPlanarGraph_of_emb f (fun _ _ h => h) hG
        have hih := ih G' hG'_pl (by omega)
        -- Every edge of `G` is either incident to `v` (at most `G.degree v ≤ 3` of them) or lies
        -- in the image of `G'.edgeFinset`!
        let inc : Finset (Sym2 (Fin (m + 1))) := (G.neighborFinset v).image fun w => s(v, w)
        let img : Finset (Sym2 (Fin (m + 1))) := G'.edgeFinset.image (Sym2.map f)
        have hcov : G.edgeFinset ⊆ inc ∪ img := by
          intro e he
          induction e using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
            by_cases hav : a = v
            · subst hav
              exact Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨b, (SimpleGraph.mem_neighborFinset G a b).mpr hab, rfl⟩)
            · by_cases hbv : b = v
              · subst hbv
                exact Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨a, (SimpleGraph.mem_neighborFinset G b a).mpr hab.symm,
                    Sym2.eq_swap⟩)
              · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hav
                obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbv
                exact Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨s(a', b'), SimpleGraph.mem_edgeFinset.mpr hab, rfl⟩)
        have hcard_le : G.edgeFinset.card ≤ inc.card + img.card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hinc_le : inc.card ≤ 3 :=
          Finset.card_image_le.trans (by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hv)
        have himg_le : img.card ≤ G'.edgeFinset.card := Finset.card_image_le
        omega
      · -- Every vertex has degree `≥ 4 ≥ 2`!
        push Not at hlow
        obtain ⟨r, hr⟩ := (isPlanarGraph_iff_exists_rotationSystem G).mp hG
        let LG := toListedGraph G
        have hLG := toListedGraph_endpoints_declared G
        have hdeg_dart : ∀ v : Fin (m + 1), (∃ d : Dart LG, d.vertex = v.val) →
            2 ≤ (Finset.univ.filter fun d : Dart LG => d.vertex = v.val).card := by
          intro v _
          have hdv : 4 ≤ G.degree v := hlow v
          have hcard_nb : 4 ≤ (G.neighborFinset v).card := by
            simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdv
          -- Map each neighbor `w ∈ G.neighborFinset v` injectively to an incident dart at `v`.
          have hex_d : ∀ w ∈ G.neighborFinset v,
              ∃ d : Dart LG, d.vertex = v.val ∧ d.reverse.vertex = w.val := by
            intro w hw
            have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
            have hne : v.val ≠ w.val := Fin.val_ne_of_ne (G.ne_of_adj hvw)
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
                ((mem_toListedGraph_edges G (v.val, w.val)).mpr ⟨v.isLt, w.isLt, hlt, hvw⟩)
              refine ⟨(⟨k, hk⟩, false), ?_, ?_⟩
              · rw [dart_vertex_false]; exact congrArg Prod.fst hget
              · change Dart.vertex (G := LG) (⟨k, hk⟩, true) = w.val
                rw [dart_vertex_true]; exact congrArg Prod.snd hget
            · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
                ((mem_toListedGraph_edges G (w.val, v.val)).mpr ⟨w.isLt, v.isLt, hgt, hvw.symm⟩)
              refine ⟨(⟨k, hk⟩, true), ?_, ?_⟩
              · rw [dart_vertex_true]; exact congrArg Prod.snd hget
              · change Dart.vertex (G := LG) (⟨k, hk⟩, false) = w.val
                rw [dart_vertex_false]; exact congrArg Prod.fst hget
          have hle_nb : (G.neighborFinset v).card ≤
              (Finset.univ.filter fun d : Dart LG => d.vertex = v.val).card := by
            obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
            obtain ⟨d0, _, _⟩ := hex_d w0 hw0
            choose dfn hdf1 hdf2 using hex_d
            refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ G.neighborFinset v then
                dfn w hw else d0) ?_ ?_
            · intro w hw
              simp only [Finset.mem_coe] at hw
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                dite_eq_left hw]
              exact hdf1 w hw
            · intro w₁ hw₁ w₂ hw₂ heq
              simp only [Finset.mem_coe] at hw₁ hw₂
              simp only [dite_eq_left hw₁, dite_eq_left hw₂] at heq
              have := congrArg (fun d : Dart LG => d.reverse.vertex) heq
              rw [hdf2 w₁ hw₁, hdf2 w₂ hw₂] at this
              exact Fin.ext this
          omega
        -- Sum Euler's equation over components of `G` (every vertex has degree ≥ 4, so every
        -- component has an incident dart, `3 * F_K ≤ 2 * E_K`, and `V_K + F_K = E_K + 2`).
        have h3F_le_2E : ∀ root : Fin (m + 1),
            3 * (r.componentFaceIndices root.val).card ≤
              2 * (LG.componentEdgeSet root.val).card := by
          intro root
          -- Partition component darts by face representative; each face orbit has `≥ 3` darts!
          let compDarts : Finset (Dart LG) :=
            Finset.univ.filter fun d => RotationCertificate.SameComponent LG root.val d.vertex
          have hcard_compDarts : compDarts.card = 2 * (LG.componentEdgeSet root.val).card := by
            have hbi : compDarts =
                (LG.componentEdgeSet root.val).biUnion fun i => {(i, false), (i, true)} := by
              ext ⟨i, b⟩
              simp only [compDarts, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
              constructor
              · intro hc
                have hmemV : (Dart.vertex (G := LG) (i, b)) ∈ LG.componentVertexSet root.val :=
                  Finset.mem_filter.mpr
                    ⟨List.mem_toFinset.mpr (vertex_mem hLG (i, b)), hc⟩
                exact ⟨i, (LG.mem_componentEdgeSet_iff root.val hLG i b).mpr hmemV,
                  by cases b <;> simp⟩
              · rintro ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · exact (Finset.mem_filter.mp
                    ((LG.mem_componentEdgeSet_iff root.val hLG i false).mp hj)).2
                · exact (Finset.mem_filter.mp
                    ((LG.mem_componentEdgeSet_iff root.val hLG i true).mp hj)).2
            rw [hbi, Finset.card_biUnion]
            · rw [Finset.sum_congr rfl fun i _ => Finset.card_pair (by simp)]
              simp [mul_comm]
            · intro i _ j _ hij
              rw [Function.onFun, Finset.disjoint_left]
              intro d hd1 hd2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
              rcases hd1 with rfl | rfl <;> rcases hd2 with h | h <;>
                exact hij (congrArg Prod.fst h)
          rw [← hcard_compDarts]
          -- Each face representative `i ∈ r.componentFaceIndices root.val` contributes a disjoint
          -- face orbit of size `≥ 3` inside `compDarts`!
          let orb (i : Fin (2 * LG.edges.length)) : Finset (Dart LG) :=
            Finset.univ.filter fun e => r.faceNext.SameCycle ((Dart.indexEquiv LG).symm i) e
          have hdisj :
              (r.componentFaceIndices root.val : Set (Fin (2 * LG.edges.length))).PairwiseDisjoint
              orb := by
            intro i hi j hj hij
            rw [Function.onFun, Finset.disjoint_left]
            intro e he1 he2
            have h1 := (Finset.mem_filter.mp he1).2
            have h2 := (Finset.mem_filter.mp he2).2
            have hsame : r.faceNext.SameCycle ((Dart.indexEquiv LG).symm i)
                ((Dart.indexEquiv LG).symm j) := h1.trans h2.symm
            have hri := (Finset.mem_filter.mp hi).2.2
            have hrj := (Finset.mem_filter.mp hj).2.2
            have heq_d := (r.existsUnique_faceRepresentative ((Dart.indexEquiv LG).symm i)).unique
              ⟨.rfl, hri⟩ ⟨hsame, hrj⟩
            exact hij ((Dart.indexEquiv LG).symm.injective heq_d)
          have hsub : (r.componentFaceIndices root.val).biUnion orb ⊆ compDarts := by
            intro e he
            obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp he
            have hsc_i := (Finset.mem_filter.mp hi).2.1
            have hsame := (Finset.mem_filter.mp hei).2
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hsc_i.trans (r.sameComponent_of_sameFace hLG hsame)⟩
          calc 3 * (r.componentFaceIndices root.val).card
              = ∑ _i ∈ r.componentFaceIndices root.val, 3 := by simp [mul_comm]
            _ ≤ ∑ i ∈ r.componentFaceIndices root.val, (orb i).card :=
                Finset.sum_le_sum fun i _ =>
                  three_le_card_face_orbit_of_simple_minDeg_two G r hdeg_dart _
            _ = ((r.componentFaceIndices root.val).biUnion orb).card :=
                (Finset.card_biUnion hdisj).symm
            _ ≤ compDarts.card := Finset.card_le_card hsub
        -- Now for EVERY component root, `E_K ≤ 3 * V_K - 6` (in fact `E_K + 6 ≤ 3 * V_K`)!
        have hcomp_bound : ∀ root : Fin (m + 1),
            (LG.componentEdgeSet root.val).card + 6 ≤
              3 * (LG.componentVertexSet root.val).card := by
          intro root
          have hdv : 0 < (G.neighborFinset root).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            have := hlow root; omega
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hdv
          have hadj : G.Adj root w := (SimpleGraph.mem_neighborFinset G root w).mp hw
          have hex_d : ∃ d : Dart LG, d.vertex = root.val := by
            have hne : root.val ≠ w.val := Fin.val_ne_of_ne (G.ne_of_adj hadj)
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
                ((mem_toListedGraph_edges G (root.val, w.val)).mpr ⟨root.isLt, w.isLt, hlt, hadj⟩)
              exact ⟨(⟨k, hk⟩, false), by rw [dart_vertex_false]; exact congrArg Prod.fst hget⟩
            · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp
                ((mem_toListedGraph_edges G (w.val, root.val)).mpr
                  ⟨w.isLt, root.isLt, hgt, hadj.symm⟩)
              exact ⟨(⟨k, hk⟩, true), by rw [dart_vertex_true]; exact congrArg Prod.snd hget⟩
          obtain ⟨d, hd⟩ := hex_d
          have heuler := (r.numericalGenusZero_iff_component_cards hLG).mp hr d
          rw [hd] at heuler
          change (LG.componentVertexSet root.val).card + (r.componentFaceIndices root.val).card =
            (LG.componentEdgeSet root.val).card + 2 at heuler
          have h3f := h3F_le_2E root
          omega
        -- Sum over connected components of `G`!
        let C := G.ConnectedComponent
        let _ : Fintype C := Fintype.ofFinite C
        let rep (c : C) : Fin (m + 1) := Quot.out c
        have hrep (c : C) : G.connectedComponentMk (rep c) = c := Quot.out_eq c
        have hVsum : ∑ c : C, (LG.componentVertexSet (rep c).val).card = m + 1 := by
          have hbi : (Finset.univ : Finset (Fin (m + 1))).image Fin.val =
              Finset.univ.biUnion fun c : C => LG.componentVertexSet (rep c).val := by
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Graph.componentVertexSet, Finset.mem_filter, List.mem_toFinset]
            constructor
            · rintro ⟨u, rfl⟩
              refine ⟨G.connectedComponentMk u, (mem_toListedGraph_vertices G u.val).mpr u.isLt, ?_⟩
              rw [sameComponent_toListedGraph_iff]
              exact SimpleGraph.ConnectedComponent.exact (hrep _)
            · rintro ⟨c, hx, _⟩
              exact ⟨⟨x, (mem_toListedGraph_vertices G x).mp hx⟩, rfl⟩
          have hdisj : ((Finset.univ : Finset C) : Set C).PairwiseDisjoint
              fun c => LG.componentVertexSet (rep c).val := by
            intro c₁ _ c₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro x hx1 hx2
            have hxlt : x < m + 1 := (mem_toListedGraph_vertices G x).mp
              (List.mem_toFinset.mp (Finset.mem_filter.mp hx1).1)
            have h1 : G.Reachable (rep c₁) ⟨x, hxlt⟩ :=
              (sameComponent_toListedGraph_iff G _ _).mp (Finset.mem_filter.mp hx1).2
            have h2 : G.Reachable (rep c₂) ⟨x, hxlt⟩ :=
              (sameComponent_toListedGraph_iff G _ _).mp (Finset.mem_filter.mp hx2).2
            exact hne (by
              rw [← hrep c₁, ← hrep c₂]
              exact SimpleGraph.ConnectedComponent.sound (h1.trans h2.symm))
          rw [← Finset.card_biUnion hdisj, ← hbi,
            Finset.card_image_of_injective _ Fin.val_injective, Finset.card_fin]
        have hEsum : ∑ c : C, (LG.componentEdgeSet (rep c).val).card = LG.edges.length := by
          have hbi : (Finset.univ : Finset (Fin LG.edges.length)) =
              Finset.univ.biUnion fun c : C => LG.componentEdgeSet (rep c).val := by
            ext i
            simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
            have hu : (Dart.vertex (G := LG) (i, false)) < m + 1 :=
              (mem_toListedGraph_vertices G _).mp (vertex_mem hLG (i, false))
            let u : Fin (m + 1) := ⟨Dart.vertex (G := LG) (i, false), hu⟩
            refine ⟨G.connectedComponentMk u, trivial,
              (LG.mem_componentEdgeSet_iff (rep (G.connectedComponentMk u)).val hLG i false).mpr ?_⟩
            refine Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (vertex_mem hLG (i, false)), ?_⟩
            exact (sameComponent_toListedGraph_iff G (rep (G.connectedComponentMk u)) u).mpr
              (SimpleGraph.ConnectedComponent.exact (hrep _))
          have hdisj : ((Finset.univ : Finset C) : Set C).PairwiseDisjoint
              fun c => LG.componentEdgeSet (rep c).val := by
            intro c₁ _ c₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro i hi1 hi2
            have hu : (Dart.vertex (G := LG) (i, false)) < m + 1 :=
              (mem_toListedGraph_vertices G _).mp (vertex_mem hLG (i, false))
            let u : Fin (m + 1) := ⟨Dart.vertex (G := LG) (i, false), hu⟩
            have h1 : G.Reachable (rep c₁) u := (sameComponent_toListedGraph_iff G _ _).mp
              (Finset.mem_filter.mp
                ((LG.mem_componentEdgeSet_iff (rep c₁).val hLG i false).mp hi1)).2
            have h2 : G.Reachable (rep c₂) u := (sameComponent_toListedGraph_iff G _ _).mp
              (Finset.mem_filter.mp
                ((LG.mem_componentEdgeSet_iff (rep c₂).val hLG i false).mp hi2)).2
            exact hne (by
              rw [← hrep c₁, ← hrep c₂]
              exact SimpleGraph.ConnectedComponent.sound (h1.trans h2.symm))
          rw [← Finset.card_biUnion hdisj, ← hbi, Finset.card_fin]
        have hC_pos : 1 ≤ Fintype.card C :=
          Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk ⟨0, by omega⟩⟩
        have hsum_le : ∑ c : C, ((LG.componentEdgeSet (rep c).val).card + 6) ≤
            ∑ c : C, (3 * (LG.componentVertexSet (rep c).val).card) :=
          Finset.sum_le_sum fun c _ => hcomp_bound (rep c)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Finset.mul_sum, hVsum, hEsum, toListedGraph_edges_length] at hsum_le
        omega

/-! ### 5. Triangulation of Connected Genus-Zero Rotation Systems -/

/-- Size (number of darts) of a face orbit in a rotation system `r`. -/
noncomputable def faceOrbitSize {H : Graph} (r : RotationSystem H) (f : r.Face) : ℕ := by
  classical
  exact (Finset.univ.filter fun d : Dart H => (Quotient.mk _ d : r.Face) = f).card

/-- `faceOrbitSize` equals the cardinality of the face-orbit filter for any `DecidableEq`
instance on `r.Face`. -/
lemma card_filter_face_eq_faceOrbitSize {H : Graph} (r : RotationSystem H) [DecidableEq r.Face]
    (f : r.Face) :
    (Finset.univ.filter fun d : Dart H => (Quotient.mk _ d : r.Face) = f).card =
      faceOrbitSize r f := by
  unfold faceOrbitSize
  congr 1
  ext d
  simp

/-- Excess face-boundary length `∑ f, (faceOrbitSize r f - 3)` (in `ℕ`), which drops by `1`
whenever a face of length `≥ 4` is split by a diagonal two steps around the face. -/
private noncomputable def faceExcess {H : Graph} (r : RotationSystem H) : ℕ := by
  classical
  let _ : Fintype r.Face := Fintype.ofFinite r.Face
  exact ∑ f : r.Face, (faceOrbitSize r f - 3)

/-- Splitting a face of length `≥ 4` at `h` and `k = r.faceNext (r.faceNext h)` produces a
genus-zero rotation system with strictly smaller `faceExcess`. -/
private lemma faceExcess_insertEdge_lt {H : Graph} (r : RotationSystem H)
    (h : Dart H) (hlen : 4 ≤ faceOrbitSize r (Quotient.mk _ h)) :
    faceExcess (r.insertEdge h (r.faceNext (r.faceNext h))) < faceExcess r := by
  classical
  let f := r.faceNext
  let h1 := f h
  let k := f h1
  let h3 := f k
  -- Show `h, h1, k, h3` are pairwise distinct (because orbit of `h` has size `≥ 4`).
  have hmem_orb (m : ℕ) : (f ^ m) h ∈
      Finset.univ.filter fun d : Dart H => (Quotient.mk _ d : r.Face) = Quotient.mk _ h := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Quotient.sound (Equiv.Perm.SameCycle.symm ⟨m, rfl⟩)⟩
  have hper_ge : 4 ≤ Function.minimalPeriod f h := by
    have hfin : ∃ p > 0, Function.IsPeriodicPt f p h := by
      have := isOfFinOrder_of_finite f
      obtain ⟨p, hp, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp this
      exact ⟨p, hp, by rw [Function.IsPeriodicPt, Function.IsFixedPt,
        Equiv.Perm.iterate_eq_pow, hpow]; rfl⟩
    have hpos : 0 < Function.minimalPeriod f h :=
      Function.minimalPeriod_pos_iff_mem_periodicPts.mpr hfin
    have hsub : (Finset.univ.filter fun d : Dart H =>
        (Quotient.mk _ d : r.Face) = Quotient.mk _ h) ⊆
        (Finset.range (Function.minimalPeriod f h)).image fun m => f^[m] h := by
      intro d hd
      have hsc : f.SameCycle h d := (Quotient.exact (Finset.mem_filter.mp hd).2).symm
      obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
      rw [Finset.mem_image]
      refine ⟨m % Function.minimalPeriod f h, Finset.mem_range.mpr (Nat.mod_lt m hpos), ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hm]
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at hcard
    exact hlen.trans hcard
  have hinj_small : ∀ a b : ℕ, a < 4 → b < 4 → f^[a] h = f^[b] h → a = b := by
    intro a b ha hb heq
    have hlt1 : a < Function.minimalPeriod f h := lt_of_lt_of_le ha hper_ge
    have hlt2 : b < Function.minimalPeriod f h := lt_of_lt_of_le hb hper_ge
    exact Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := h)
      (Set.mem_Iio.mpr hlt1) (Set.mem_Iio.mpr hlt2) heq
  have hh_ne_h1 : h ≠ h1 := fun e => by have := hinj_small 0 1 (by omega) (by omega) e; omega
  have hh_ne_k : h ≠ k := fun e => by have := hinj_small 0 2 (by omega) (by omega) e; omega
  have hh1_ne_k : h1 ≠ k := fun e => by have := hinj_small 1 2 (by omega) (by omega) e; omega
  have hh_ne_h3 : h ≠ h3 := fun e => by have := hinj_small 0 3 (by omega) (by omega) e; omega
  have hh1_ne_h3 : h1 ≠ h3 := fun e => by have := hinj_small 1 3 (by omega) (by omega) e; omega
  have hk_ne_h3 : k ≠ h3 := fun e => by have := hinj_small 2 3 (by omega) (by omega) e; omega
  -- Work in the conjugated coordinates `s := Equiv.Perm.CycleSurgery.splice f h k`.
  let r' := r.insertEdge h k
  let eC := cornerDartEquiv h k
  let s := Equiv.Perm.CycleSurgery.splice f h k
  have hs_conj : eC.permCongr r'.faceNext = s := r.faceNext_insertEdge h k
  -- Orbit sizes under `r'.faceNext` equal orbit sizes under `s`!
  let orbS (x : Option (Option (Dart H))) : Finset (Option (Option (Dart H))) :=
    Finset.univ.filter fun y => s.SameCycle x y
  let orbF (x : Dart H) : Finset (Dart H) :=
    Finset.univ.filter fun y => f.SameCycle x y
  -- Step-by-step evaluation of `s`:
  have hs_h : s (some (some h)) = some (some h1) := by
    simp [s, Equiv.Perm.CycleSurgery.splice, Equiv.swap_apply_def, h1, hh_ne_h1.symm, hh1_ne_k]
  have hs_h1 : s (some (some h1)) = none := by
    simp [s, Equiv.Perm.CycleSurgery.splice, Equiv.swap_apply_def, k, hh_ne_k.symm]
  have hs_none : s none = some (some h) := by
    simp [s, Equiv.Perm.CycleSurgery.splice, Equiv.swap_apply_def, hh_ne_k]
  have hs_snone : s (some none) = some (some k) := by
    simp [s, Equiv.Perm.CycleSurgery.splice, Equiv.swap_apply_def]
  have hs_other : ∀ x : Dart H, x ≠ h → x ≠ h1 →
      s (some (some x)) = if f x = h then some none else some (some (f x)) := by
    intro x hxh hxh1
    have hfx_ne_k : f x ≠ k := fun e => hxh1 (f.injective e)
    by_cases hfx : f x = h
    · simp [s, Equiv.Perm.CycleSurgery.splice, Equiv.swap_apply_def, hfx]
    · simp [s, Equiv.Perm.CycleSurgery.splice, Equiv.swap_apply_def, hfx, hfx_ne_k]
  -- Exact 3-element orbit `{some (some h), some (some h1), none}`!
  have horb_tri : orbS (some (some h)) = {some (some h), some (some h1), none} := by
    ext y
    simp only [orbS, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hsc
      obtain ⟨m, rfl⟩ := hsc.exists_nat_pow_eq
      clear hsc
      induction m with
      | zero => left; rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h0 | h1' | h2
        · rw [h0, hs_h]; exact Or.inr (Or.inl rfl)
        · rw [h1', hs_h1]; exact Or.inr (Or.inr rfl)
        · rw [h2, hs_none]; exact Or.inl rfl
    · rintro (rfl | rfl | rfl)
      · exact .rfl
      · exact hs_h ▸ Equiv.Perm.sameCycle_apply_right.mpr .rfl
      · exact hs_h1 ▸ hs_h ▸ Equiv.Perm.sameCycle_apply_right.mpr
          (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
  have hcard_tri : (orbS (some (some h))).card = 3 := by
    rw [horb_tri, Finset.card_insert_of_notMem (by simp [hh_ne_h1]),
      Finset.card_pair (by simp)]
  -- Exact orbit of `some none`: `{some none} ∪ (orbF h \ {h, h1}).image (some ∘ some)`!
  have horb_rem : orbS (some none) =
      insert (some none) (((orbF h).erase h |>.erase h1).image (fun x => some (some x))) := by
    -- Invariance of the RHS under `s` and `s⁻¹` plus reachability from `some none`!
    let R : Finset (Option (Option (Dart H))) :=
      insert (some none) (((orbF h).erase h |>.erase h1).image (fun x => some (some x)))
    have hs_mem_R : ∀ z ∈ R, s z ∈ R := by
      intro z hz
      simp only [R, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, orbF,
        Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rcases hz with rfl | ⟨x, ⟨hx1, hx0, hscx⟩, rfl⟩
      · right
        refine ⟨k, ⟨hh1_ne_k.symm, hh_ne_k.symm, ?_⟩, hs_snone.symm⟩
        exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
      · rw [hs_other x hx0 hx1]
        by_cases hfx : f x = h
        · rw [ite_eq_left hfx]; left; rfl
        · rw [ite_eq_right hfx]; right
          refine ⟨f x, ⟨fun e => hx0 (f.injective e), hfx,
            hscx.trans (Equiv.Perm.sameCycle_apply_right.mpr .rfl)⟩, rfl⟩
    have hR_sub : R ⊆ orbS (some none) := by
      intro z hz
      simp only [R, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, orbF,
        Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp only [orbS, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz with rfl | ⟨x, ⟨hx1, hx0, hscx⟩, rfl⟩
      · exact .rfl
      · -- `x = f^[m] h` for some `2 ≤ m < minimalPeriod f h`, so `x = f^[m - 2] k`!
        obtain ⟨m, hm⟩ := hscx.exists_nat_pow_eq
        have hpos : 0 < Function.minimalPeriod f h := by omega
        let t := m % Function.minimalPeriod f h
        have ht_lt : t < Function.minimalPeriod f h := Nat.mod_lt m hpos
        have hft : f^[t] h = x := by
          rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.iterate_eq_pow, hm]
        have ht_ge2 : 2 ≤ t := by
          by_contra hlt2
          have : t = 0 ∨ t = 1 := by omega
          rcases this with h0 | h1'
          · rw [h0] at hft; exact hx0 hft.symm
          · rw [h1'] at hft; exact hx1 hft.symm
        -- Induct on `j := t - 2` to show `s.SameCycle (some none) (some (some (f^[2 + j] h)))`!
        have hind : ∀ j : ℕ, 2 + j < Function.minimalPeriod f h →
            s.SameCycle (some none) (some (some (f^[2 + j] h))) := by
          intro j
          induction j with
          | zero =>
            intro _
            exact hs_snone ▸ Equiv.Perm.sameCycle_apply_right.mpr .rfl
          | succ j ih =>
            intro hlt
            have hprev := ih (by omega)
            have hne0 : f^[2 + j] h ≠ h := fun e => by
              have hlt' : 2 + j < Function.minimalPeriod f h := by omega
              have := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := h)
                (Set.mem_Iio.mpr hlt') (Set.mem_Iio.mpr hpos) e
              omega
            have hne1 : f^[2 + j] h ≠ h1 := fun e => by
              have hlt' : 2 + j < Function.minimalPeriod f h := by omega
              have h1lt : 1 < Function.minimalPeriod f h := by omega
              have := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := h)
                (Set.mem_Iio.mpr hlt') (Set.mem_Iio.mpr h1lt) e
              omega
            have hfne0 : f (f^[2 + j] h) ≠ h := fun e => by
              have hstep : f^[2 + (j + 1)] h = h := by
                rw [show 2 + (j + 1) = (2 + j) + 1 by omega, Function.iterate_succ_apply']
                exact e
              have := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := h)
                (Set.mem_Iio.mpr hlt) (Set.mem_Iio.mpr hpos) hstep
              omega
            have hstep_s : s (some (some (f^[2 + j] h))) =
                some (some (f^[2 + (j + 1)] h)) := by
              rw [hs_other _ hne0 hne1, ite_eq_right hfne0,
                show 2 + (j + 1) = (2 + j) + 1 by omega, Function.iterate_succ_apply']
            exact hprev.trans (hstep_s ▸ Equiv.Perm.sameCycle_apply_right.mpr .rfl)
        have h2eq : 2 + (t - 2) = t := by omega
        have := hind (t - 2) (by omega)
        rwa [h2eq, hft] at this
    ext z
    constructor
    · intro hz
      have hsc : s.SameCycle (some none) z := (Finset.mem_filter.mp hz).2
      obtain ⟨m, rfl⟩ := hsc.exists_nat_pow_eq
      clear hz hsc
      induction m with
      | zero => exact Finset.mem_insert_self _ _
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hs_mem_R _ ih
    · exact fun hz => hR_sub hz
  have hcard_rem : (orbS (some none)).card = (orbF h).card - 1 := by
    rw [horb_rem, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun a b hab => Option.some.inj (Option.some.inj hab))]
    have hh_mem : h ∈ orbF h := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩
    have hh1_mem : h1 ∈ (orbF h).erase h := Finset.mem_erase.mpr
      ⟨hh_ne_h1.symm, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Equiv.Perm.sameCycle_apply_right.mpr .rfl⟩⟩
    rw [Finset.card_erase_of_mem hh1_mem, Finset.card_erase_of_mem hh_mem]
    have hge4 : 4 ≤ (orbF h).card := by
      have : orbF h = Finset.univ.filter fun d : Dart H =>
          (Quotient.mk _ d : r.Face) = Quotient.mk _ h := by
        ext d
        simp only [orbF, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
        exact ⟨fun h' => h'.symm, fun h' => h'.symm⟩
      rw [this]; exact hlen
    omega
  -- Every dart `x ∉ orbF h` has `orbS (some (some x)) = (orbF x).image (some ∘ some)`!
  have horb_unchanged : ∀ x : Dart H, ¬ f.SameCycle h x →
      orbS (some (some x)) = (orbF x).image (fun y => some (some y)) := by
    intro x hnx
    have hstep (y : Dart H) (hy : f.SameCycle x y) :
        s (some (some y)) = some (some (f y)) := by
      have hy0 : y ≠ h := fun e => hnx (e ▸ hy.symm)
      have hy1 : y ≠ h1 := fun e => by
        have hfh1 : f.SameCycle h h1 := Equiv.Perm.sameCycle_apply_right.mpr .rfl
        exact hnx (hfh1.trans (e ▸ hy.symm))
      have hfy0 : f y ≠ h := fun e => hnx
        (e ▸ (hy.trans (Equiv.Perm.sameCycle_apply_right.mpr .rfl)).symm)
      rw [hs_other y hy0 hy1, ite_eq_right hfy0]
    ext z
    simp only [orbS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, orbF]
    constructor
    · intro hsc
      obtain ⟨m, rfl⟩ := hsc.exists_nat_pow_eq
      clear hsc
      induction m with
      | zero => exact ⟨x, .rfl, rfl⟩
      | succ m ih =>
        obtain ⟨y, hy, hyz⟩ := ih
        rw [pow_succ', Equiv.Perm.mul_apply, ← hyz, hstep y hy]
        exact ⟨f y, hy.trans (Equiv.Perm.sameCycle_apply_right.mpr .rfl), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨m, rfl⟩ := hy.exists_nat_pow_eq
      clear hy
      induction m with
      | zero => exact .rfl
      | succ m ih =>
        have hsc_m : f.SameCycle x ((f ^ m) x) := ⟨m, by simp⟩
        rw [pow_succ', Equiv.Perm.mul_apply, ← hstep _ hsc_m]
        exact ih.trans (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
  -- Express `faceExcess` cleanly via the explicit bijection `Option r.Face ≃ r'.Face`!
  let _ : Fintype r.Face := Fintype.ofFinite r.Face
  let _ : Fintype r'.Face := Fintype.ofFinite r'.Face
  have hsc_eC : ∀ a b : Dart (cornerGraph h k),
      s.SameCycle (eC a) (eC b) ↔ r'.faceNext.SameCycle a b :=
    fun a b => Equiv.Perm.sameCycle_equiv_iff eC r'.faceNext s
      (fun x => by rw [← hs_conj]; simp) a b
  have hface_eq_orbS (d : Dart (cornerGraph h k)) :
      faceOrbitSize r' (Quotient.mk _ d) = (orbS (eC d)).card := by
    unfold faceOrbitSize
    refine Finset.card_bij (fun x _ => eC x) ?_ ?_ ?_
    · intro x hx
      have hsc : r'.faceNext.SameCycle x d := Quotient.exact (Finset.mem_filter.mp hx).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hsc_eC d x).mpr hsc.symm⟩
    · intro _ _ _ _ heq; exact eC.injective heq
    · intro y hy
      obtain ⟨x, rfl⟩ := eC.surjective y
      have hsc' : s.SameCycle (eC d) (eC x) := (Finset.mem_filter.mp hy).2
      have hsc : r'.faceNext.SameCycle d x := (hsc_eC d x).mp hsc'
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound hsc.symm⟩, rfl⟩
  have hface_eq_orbF (d : Dart H) : faceOrbitSize r (Quotient.mk _ d) = (orbF d).card := by
    unfold faceOrbitSize
    congr 1; ext x
    simp only [orbF, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
    exact ⟨fun h' => h'.symm, fun h' => h'.symm⟩
  let fTri : r'.Face := Quotient.mk _ (eC.symm (some (some h)))
  let fRem : r'.Face := Quotient.mk _ (eC.symm (some none))
  let fOldH : r.Face := Quotient.mk _ h
  let mapFace : r.Face → r'.Face :=
    Quotient.lift (fun x : Dart H =>
      if f.SameCycle h x then fRem else Quotient.mk _ (eC.symm (some (some x)))) (by
      intro x y hxy
      by_cases hfx : f.SameCycle h x
      · have hfy : f.SameCycle h y := hfx.trans hxy
        simp [hfx, hfy]
      · have hfy : ¬ f.SameCycle h y := fun hfy => hfx (hfy.trans hxy.symm)
        simp only [hfx, hfy, ↓reduceIte]
        apply Quotient.sound
        change r'.faceNext.SameCycle (eC.symm (some (some x))) (eC.symm (some (some y)))
        rw [← hsc_eC, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have hmem : some (some y) ∈ orbS (some (some x)) := by
          rw [horb_unchanged x hfx, Finset.mem_image]
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩
        exact (Finset.mem_filter.mp hmem).2)
  have hmap_oldH : mapFace fOldH = fRem := by
    change (if f.SameCycle h h then fRem else _) = fRem
    rw [ite_eq_left .rfl]
  have hmap_ne_tri (q : r.Face) : mapFace q ≠ fTri := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change (if f.SameCycle h x then fRem else Quotient.mk _ (eC.symm (some (some x)))) ≠ fTri
      by_cases hfx : f.SameCycle h x
      · rw [ite_eq_left hfx]
        intro heq
        have hsc : s.SameCycle (some none) (some (some h)) := by
          simpa only [Equiv.apply_symm_apply] using (hsc_eC _ _).mpr (Quotient.exact heq)
        have hmem : some none ∈ orbS (some (some h)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc.symm⟩
        rw [horb_tri] at hmem
        simp at hmem
      · rw [ite_eq_right hfx]
        intro heq
        have hsc : s.SameCycle (some (some x)) (some (some h)) := by
          simpa only [Equiv.apply_symm_apply] using (hsc_eC _ _).mpr (Quotient.exact heq)
        have hmem : some (some x) ∈ orbS (some (some h)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc.symm⟩
        rw [horb_tri] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
          reduceCtorEq, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact hfx .rfl
        · exact hfx (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
  have hmap_inj : Function.Injective mapFace := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | _ x =>
      induction q₂ using Quotient.inductionOn with
      | _ y =>
        change (if f.SameCycle h x then fRem else Quotient.mk _ (eC.symm (some (some x)))) =
          (if f.SameCycle h y then fRem else Quotient.mk _ (eC.symm (some (some y)))) at hq
        by_cases hfx : f.SameCycle h x <;> by_cases hfy : f.SameCycle h y
        · exact Quotient.sound (hfx.symm.trans hfy)
        · rw [ite_eq_left hfx, ite_eq_right hfy] at hq
          have hsc : s.SameCycle (some none) (some (some y)) := by
            simpa only [Equiv.apply_symm_apply] using (hsc_eC _ _).mpr (Quotient.exact hq)
          have hmem : some (some y) ∈ orbS (some none) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩
          rw [horb_rem] at hmem
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, orbF,
            Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq, false_or,
            Option.some.injEq] at hmem
          obtain ⟨z, ⟨_, _, hfz⟩, rfl⟩ := hmem
          exact absurd hfz hfy
        · rw [ite_eq_right hfx, ite_eq_left hfy] at hq
          have hsc : s.SameCycle (some (some x)) (some none) := by
            simpa only [Equiv.apply_symm_apply] using (hsc_eC _ _).mpr (Quotient.exact hq)
          have hmem : some (some x) ∈ orbS (some none) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc.symm⟩
          rw [horb_rem] at hmem
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, orbF,
            Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq, false_or,
            Option.some.injEq] at hmem
          obtain ⟨z, ⟨_, _, hfz⟩, rfl⟩ := hmem
          exact absurd hfz hfx
        · rw [ite_eq_right hfx, ite_eq_right hfy] at hq
          have hsc : s.SameCycle (some (some x)) (some (some y)) := by
            simpa only [Equiv.apply_symm_apply] using (hsc_eC _ _).mpr (Quotient.exact hq)
          have hmem : some (some y) ∈ orbS (some (some x)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc⟩
          rw [horb_unchanged x hfx] at hmem
          simp only [Finset.mem_image, orbF, Finset.mem_filter, Finset.mem_univ, true_and,
            Option.some.injEq] at hmem
          obtain ⟨z, hxz, rfl⟩ := hmem
          exact Quotient.sound hxz
  let ψFun : Option r.Face → r'.Face
    | none => fTri
    | some q => mapFace q
  have hψ_bij : Function.Bijective ψFun := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      rcases a with _ | q₁ <;> rcases b with _ | q₂
      · rfl
      · exact absurd hab.symm (hmap_ne_tri q₂)
      · exact absurd hab (hmap_ne_tri q₁)
      · exact congrArg some (hmap_inj hab)
    · intro q'
      induction q' using Quotient.inductionOn with
      | _ d =>
        obtain ⟨z, rfl⟩ := eC.symm.surjective d
        rcases z with _ | _ | x
        · refine ⟨none, Quotient.sound ?_⟩
          change r'.faceNext.SameCycle (eC.symm (some (some h))) (eC.symm none)
          rw [← hsc_eC, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          have hmem : none ∈ orbS (some (some h)) := by rw [horb_tri]; simp
          exact (Finset.mem_filter.mp hmem).2
        · exact ⟨some fOldH, hmap_oldH⟩
        · by_cases hfx : f.SameCycle h x
          · by_cases hx0 : x = h
            · subst hx0; exact ⟨none, rfl⟩
            · by_cases hx1 : x = h1
              · subst hx1
                refine ⟨none, Quotient.sound ?_⟩
                change r'.faceNext.SameCycle (eC.symm (some (some h))) (eC.symm (some (some h1)))
                rw [← hsc_eC, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                exact hs_h ▸ Equiv.Perm.sameCycle_apply_right.mpr .rfl
              · refine ⟨some fOldH, ?_⟩
                change mapFace fOldH = _
                rw [hmap_oldH]
                apply Quotient.sound
                change r'.faceNext.SameCycle (eC.symm (some none)) (eC.symm (some (some x)))
                rw [← hsc_eC, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                have hmem : some (some x) ∈ orbS (some none) := by
                  rw [horb_rem]
                  apply Finset.mem_insert_of_mem
                  rw [Finset.mem_image]
                  exact ⟨x, Finset.mem_erase.mpr ⟨hx1, Finset.mem_erase.mpr
                    ⟨hx0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩⟩⟩, rfl⟩
                exact (Finset.mem_filter.mp hmem).2
          · refine ⟨some (Quotient.mk _ x), ?_⟩
            change (if f.SameCycle h x then fRem else _) = _
            rw [ite_eq_right hfx]
  let ψ : Option r.Face ≃ r'.Face := Equiv.ofBijective ψFun hψ_bij
  -- Now compare `faceExcess r'` and `faceExcess r` using `Equiv.sum_comp ψ`!
  unfold faceExcess
  change ∑ q' : r'.Face, (faceOrbitSize r' q' - 3) < ∑ q : r.Face, (faceOrbitSize r q - 3)
  rw [← Equiv.sum_comp ψ, Fintype.sum_option]
  have htri_sz : faceOrbitSize r' (ψ none) = 3 := by
    change faceOrbitSize r' fTri = 3
    rw [hface_eq_orbS, Equiv.apply_symm_apply, hcard_tri]
  have hrem_sz : faceOrbitSize r' (ψ (some fOldH)) = faceOrbitSize r fOldH - 1 := by
    change faceOrbitSize r' (mapFace fOldH) = faceOrbitSize r fOldH - 1
    rw [hmap_oldH, hface_eq_orbS, Equiv.apply_symm_apply, hcard_rem, hface_eq_orbF]
  have hother_sz : ∀ q : r.Face, q ≠ fOldH → faceOrbitSize r' (ψ (some q)) = faceOrbitSize r q := by
    intro q hq
    induction q using Quotient.inductionOn with
    | _ x =>
      have hnx : ¬ f.SameCycle h x := fun hfx => hq (Quotient.sound hfx.symm)
      change faceOrbitSize r' (if f.SameCycle h x then fRem else _) = faceOrbitSize r _
      rw [ite_eq_right hnx, hface_eq_orbS, Equiv.apply_symm_apply, horb_unchanged x hnx,
        Finset.card_image_of_injective _ (fun a b hab => Option.some.inj (Option.some.inj hab)),
        hface_eq_orbF]
  rw [htri_sz, Nat.sub_self, zero_add]
  have hmemH : fOldH ∈ (Finset.univ : Finset r.Face) := Finset.mem_univ fOldH
  rw [← Finset.add_sum_erase _ _ hmemH, ← Finset.add_sum_erase _ _ hmemH]
  have hrest : ∑ q ∈ Finset.univ.erase fOldH, (faceOrbitSize r' (ψ (some q)) - 3) =
      ∑ q ∈ Finset.univ.erase fOldH, (faceOrbitSize r q - 3) :=
    Finset.sum_congr rfl fun q hq => by rw [hother_sz q (Finset.ne_of_mem_erase hq)]
  rw [hrest, hrem_sz]
  have hge4_old : 4 ≤ faceOrbitSize r fOldH := hlen
  omega

/-- **Triangulation**: every connected genus-zero rotation system with declared endpoints extends
(keeping the same vertex list and the original edges as a prefix) to a genus-zero rotation system
whose every face has boundary length at most `3`. -/
theorem exists_triangulation_of_connected {H : Graph} (r : RotationSystem H)
    (hH : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices) (hr : r.NumericalGenusZero) :
    ∃ (H' : Graph) (r' : RotationSystem H'),
      H'.vertices = H.vertices ∧
      (∃ extra : List (ℕ × ℕ), H'.edges = H.edges ++ extra) ∧
      (∀ v ∈ H'.incidenceVertices, v ∈ H'.vertices) ∧
      r'.NumericalGenusZero ∧
      ∀ face : r'.Face, faceOrbitSize r' face ≤ 3 := by
  classical
  suffices ∀ (k : ℕ) (K : Graph) (s : RotationSystem K),
      faceExcess s = k →
      (∀ v ∈ K.incidenceVertices, v ∈ K.vertices) →
      s.NumericalGenusZero →
      ∃ (H' : Graph) (r' : RotationSystem H'),
        H'.vertices = K.vertices ∧
        (∃ extra : List (ℕ × ℕ), H'.edges = K.edges ++ extra) ∧
        (∀ v ∈ H'.incidenceVertices, v ∈ H'.vertices) ∧
        r'.NumericalGenusZero ∧
        ∀ face : r'.Face, faceOrbitSize r' face ≤ 3 from
    this (faceExcess r) H r rfl hH hr
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro K s hk hK hs
    by_cases hall : ∀ face : s.Face, faceOrbitSize s face ≤ 3
    · exact ⟨K, s, rfl, ⟨[], by simp⟩, hK, hs, hall⟩
    · push Not at hall
      obtain ⟨face, hgt⟩ := hall
      induction face using Quotient.inductionOn with
      | _ h =>
        let kDart := s.faceNext (s.faceNext h)
        have hcof : s.faceNext.SameCycle h kDart :=
          Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
        let K₁ := cornerGraph h kDart
        let s₁ := s.insertEdge h kDart
        have hK₁ : ∀ v ∈ K₁.incidenceVertices, v ∈ K₁.vertices :=
          cornerGraph_endpoints_declared h kDart hK
        have hs₁ : s₁.NumericalGenusZero := s.numericalGenusZero_insertEdge hK hs h kDart hcof
        have hlt : faceExcess s₁ < k := hk ▸ faceExcess_insertEdge_lt s h hgt
        obtain ⟨H', r', hV', ⟨extra, hE'⟩, hH', hr', hle3⟩ :=
          ih (faceExcess s₁) hlt K₁ s₁ rfl hK₁ hs₁
        refine ⟨H', r', hV', ⟨(h.vertex, kDart.vertex) :: extra, ?_⟩, hH', hr', hle3⟩
        rw [hE']
        simp [K₁, cornerGraph, List.append_assoc]

end Papers.arxiv_2509_11322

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

public import Papers.arxiv_2509_11322.PlanarDiskGlue

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerFaces
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DisjointGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexJoinGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexMergeGenus
import Mathlib.Tactic.Linarith

/-!
# Planar Face-Preserving Gluing and 3-Lane Edge Tripling

This module builds the three topological surgery primitives required to inflate bounded-degree
vertices of a planar arithmetic circuit into bilinear planar disk gadgets (`Lemma lemma:bil`,
`planar-circuit.tex:16-54`):

## Main definitions

* `triGridPerimVerts`: explicit clockwise list of the `2 * (M - 1) + 2 * (N - 1)` boundary
  vertices of `triGrid M N` (`M, N ≥ 2`).

## Main results

* `isFaceCycle_rotate_append`: cyclic rotation of an `IsFaceCycle` preserves `IsFaceCycle`.
* `glueAlongFace_rotation_other`: face-gluing preserving `NumericalGenusZero` and `faceNext` on
  all darts outside the glued corners (so disjoint collar faces remain intact across repeated
  gluings).
* `insertParallelEdge_rotation` and `tripleEdges_rotation`: replace every edge of a loopless
  genus-zero rotation system by `3` parallel ribbon lanes with opposite local cyclic orders at the
  two endpoints. -/

public section

namespace Papers.arxiv_2509_11322

open Cslib.Complexity
open Cslib.Complexity.Graph
open Cslib.Complexity.Graph.RotationCertificate
open Cslib.Complexity.Graph.RotationSystem
open Equiv Equiv.Perm Equiv.Perm.Insertion

/-! ### 1. Face-Cycle Rotation and Other-Face-Preserving Disk Gluing -/

private lemma getElem_eq_of_idx {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i] = L[j] := by
  subst h; rfl

/-- Rotating a face cycle `X ++ Y` to `Y ++ X` preserves `IsFaceCycle`. -/
lemma isFaceCycle_rotate_append {G : Graph} {r : RotationSystem G} {X Y : List (Dart G)}
    (hfc : IsFaceCycle r (X ++ Y)) : IsFaceCycle r (Y ++ X) := by
  obtain ⟨hne, hnd, hstep⟩ := (isFaceCycle_iff r _).mp hfc
  have hlen : (Y ++ X).length = (X ++ Y).length := by simp [Nat.add_comm]
  refine (isFaceCycle_iff r _).mpr
    ⟨by intro h; apply hne; rw [List.append_eq_nil_iff] at h ⊢; exact h.symm,
    by rw [List.nodup_append] at hnd ⊢
       exact ⟨hnd.2.1, hnd.1, fun a ha b hb => Ne.symm (hnd.2.2 b hb a ha)⟩,
    fun ⟨i, hi⟩ => ?_⟩
  have hpos : 0 < (X ++ Y).length := by omega
  have hidx : (X.length + i) % (X ++ Y).length < (X ++ Y).length := Nat.mod_lt _ hpos
  have hget : ∀ k : ℕ, (hk : k < (Y ++ X).length) →
      (Y ++ X)[k] = (X ++ Y)[(X.length + k) % (X ++ Y).length]'(Nat.mod_lt _ hpos) := by
    intro k hk
    by_cases hkY : k < Y.length
    · have hmod : (X.length + k) % (X ++ Y).length = X.length + k :=
        Nat.mod_eq_of_lt (by simp; omega)
      rw [List.getElem_append_left hkY]
      have h1 : Y[k] = (X ++ Y)[X.length + k]'(by simp; omega) := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        exact getElem_eq_of_idx _ _ (Nat.add_sub_cancel_left _ _).symm
      exact h1.trans (getElem_eq_of_idx _ _ hmod.symm)
    · have hmod : (X.length + k) % (X ++ Y).length = k - Y.length := by
        have h1 : X.length + k = (X ++ Y).length + (k - Y.length) := by simp at hk ⊢; omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by simp at hk ⊢; omega)]
      rw [List.getElem_append_right (by omega)]
      have h1 : X[k - Y.length]'(by simp at hk ⊢; omega) =
          (X ++ Y)[k - Y.length]'(by simp at hk ⊢; omega) :=
        (List.getElem_append_left (by simp at hk ⊢; omega)).symm
      exact h1.trans (getElem_eq_of_idx _ _ hmod.symm)
  rw [hget i hi, hstep ⟨(X.length + i) % (X ++ Y).length, hidx⟩,
    hget ((i + 1) % (Y ++ X).length) (Nat.mod_lt _ (by omega))]
  congr 1
  rw [hlen, Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod]

private lemma faceNext_mergeVertices_of_ne {G : Graph} (r : RotationSystem G)
    (h k : Dart G) (hk : h.vertex ≠ k.vertex) (d : Dart G)
    (hnh : r.faceNext d ≠ h) (hnk : r.faceNext d ≠ k) :
    (r.mergeVertices h k hk).faceNext (mergeDartEquiv h k d) =
      mergeDartEquiv h k (r.faceNext d) := by
  rw [r.faceNext_mergeVertices h k hk]
  change mergeDartEquiv h k (swap h k (r.faceNext d)) = _
  rw [swap_apply_of_ne_of_ne hnh hnk]

private theorem merge_nested_pairs_other {G : Graph} (r : RotationSystem G)
    (hG : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices) (hr : r.NumericalGenusZero) :
    ∀ (m : ℕ) (g h : Fin m → Dart G) (pre mid post : List (Dart G))
      (segG segH : Fin m → List (Dart G)),
      let bodyG : List (Dart G) := (List.finRange m).flatMap fun i => g i :: segG i
      let bodyH : List (Dart G) := ((List.finRange m).reverse).flatMap fun i => h i :: segH i
      IsFaceCycle r (pre ++ bodyG ++ mid ++ bodyH ++ post) →
      (∀ i : Fin m, (g i).vertex ≠ (h i).vertex) →
      (∀ i j : Fin m, i ≠ j → (h i).vertex ≠ (h j).vertex) →
      (∀ i j : Fin m, (g i).vertex ≠ (h j).vertex) →
      ∃ (H : Graph) (rH : RotationSystem H) (e : Dart G ≃ Dart H),
        (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
        rH.NumericalGenusZero ∧
        (∀ d : Dart G, (e d).reverse = e d.reverse) ∧
        (∀ d : Dart G, (e d).vertex =
          if hx : ∃ i : Fin m, d.vertex = (h i).vertex then (g hx.choose).vertex
          else d.vertex) ∧
        (∀ d : Dart G, (∀ i : Fin m, r.faceNext d ≠ g i ∧ r.faceNext d ≠ h i) →
          rH.faceNext (e d) = e (r.faceNext d)) := by
  intro m
  induction m generalizing G r hG hr with
  | zero =>
    intro g h pre mid post segG segH bodyG bodyH _ _ _ _
    refine ⟨G, r, Equiv.refl _, hG, hr, fun _ => rfl, fun d => by simp, fun _ _ => rfl⟩
  | succ m ih =>
    intro g h pre mid post segG segH bodyG bodyH hfc hgh hhh hdisj_gh
    dsimp only [bodyG, bodyH] at hfc
    let bodyG_tail : List (Dart G) := (List.finRange m).flatMap fun i => g i.succ :: segG i.succ
    let bodyH_tail : List (Dart G) :=
      ((List.finRange m).reverse).flatMap fun i => h i.succ :: segH i.succ
    have hbodyG_eq : ((List.finRange (m + 1)).flatMap fun i => g i :: segG i) =
        g 0 :: (segG 0 ++ bodyG_tail) := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]; simp [bodyG_tail]
    have hbodyH_eq : (((List.finRange (m + 1)).reverse).flatMap fun i => h i :: segH i) =
        bodyH_tail ++ h 0 :: segH 0 := by
      rw [List.finRange_succ, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, ← List.map_reverse, List.flatMap_map]
    have hfc_rot : IsFaceCycle r
        (g 0 :: (segG 0 ++ bodyG_tail ++ mid ++ bodyH_tail) ++
          h 0 :: (segH 0 ++ post ++ pre)) := by
      have hlen_eq : (pre ++ ((List.finRange (m + 1)).flatMap fun i => g i :: segG i) ++ mid ++
            (((List.finRange (m + 1)).reverse).flatMap fun i => h i :: segH i) ++ post) =
          pre ++ (g 0 :: (segG 0 ++ bodyG_tail ++ mid ++ bodyH_tail) ++
            h 0 :: (segH 0 ++ post)) := by
        rw [hbodyG_eq, hbodyH_eq]; simp only [List.append_assoc, List.cons_append]
      rw [hlen_eq] at hfc
      simpa only [List.append_assoc, List.cons_append] using isFaceCycle_rotate_append hfc
    have hcof0 : r.faceNext.SameCycle (g 0) (h 0) :=
      isFaceCycle_sameCycle hfc_rot List.mem_cons_self
        (List.mem_append_right _ List.mem_cons_self)
    let e0 := mergeDartEquiv (g 0) (h 0)
    let r1 := r.mergeVertices (g 0) (h 0) (hgh 0)
    have hG1 := mergeGraph_endpoints_declared (g 0) (h 0) hG
    have hr1 := r.numericalGenusZero_mergeVertices hG hr (g 0) (h 0) (hgh 0) hcof0
    have hfc1 := (isFaceCycle_merge_sameFace r (g 0) (h 0) (hgh 0) _ _ hfc_rot).1
    have hfc1' : IsFaceCycle r1
        ((e0 (g 0) :: (segG 0).map e0) ++
          ((List.finRange m).flatMap fun i => e0 (g i.succ) :: (segG i.succ).map e0) ++
          mid.map e0 ++
          (((List.finRange m).reverse).flatMap fun i => e0 (h i.succ) :: (segH i.succ).map e0) ++
          []) := by
      have hmap_eq : (g 0 :: (segG 0 ++ bodyG_tail ++ mid ++ bodyH_tail)).map e0 =
          (e0 (g 0) :: (segG 0).map e0) ++
            ((List.finRange m).flatMap fun i => e0 (g i.succ) :: (segG i.succ).map e0) ++
            mid.map e0 ++
            (((List.finRange m).reverse).flatMap fun i => e0 (h i.succ) :: (segH i.succ).map e0) ++
            [] := by
        simp only [List.map_cons, List.map_append, List.append_nil, List.cons_append,
          List.append_assoc, bodyG_tail, bodyH_tail, List.map_flatMap]
      rwa [hmap_eq] at hfc1
    have hv_e0_g : ∀ i : Fin m, (e0 (g i.succ)).vertex = (g i.succ).vertex := fun i => by
      rw [vertex_mergeDartEquiv, Function.update_of_ne (hdisj_gh i.succ 0)]; rfl
    have hv_e0_h : ∀ i : Fin m, (e0 (h i.succ)).vertex = (h i.succ).vertex := fun i => by
      rw [vertex_mergeDartEquiv, Function.update_of_ne (hhh i.succ 0 (Fin.succ_ne_zero i))]; rfl
    obtain ⟨H, rH, e1, hHdecl, hrH, he1_rev, he1_v, he1_fn⟩ :=
      ih r1 hG1 hr1 (fun i => e0 (g i.succ)) (fun i => e0 (h i.succ))
        (e0 (g 0) :: (segG 0).map e0) (mid.map e0) []
        (fun i => (segG i.succ).map e0) (fun i => (segH i.succ).map e0) hfc1'
        (fun i => by rw [hv_e0_g, hv_e0_h]; exact hgh i.succ)
        (fun i j hij => by rw [hv_e0_h, hv_e0_h]; exact hhh i.succ j.succ (by simpa using hij))
        (fun i j => by rw [hv_e0_g, hv_e0_h]; exact hdisj_gh i.succ j.succ)
    refine ⟨H, rH, e0.trans e1, hHdecl, hrH, fun d => by simp [he1_rev, e0], fun d => ?_,
      fun d hd => ?_⟩
    · simp only [Equiv.trans_apply, he1_v]
      by_cases hd0 : d.vertex = (h 0).vertex
      · have hv1 : (e0 d).vertex = (g 0).vertex := by
          rw [vertex_mergeDartEquiv, hd0, Function.update_self]
        have hnex : ¬ ∃ i : Fin m, (e0 d).vertex = (e0 (h i.succ)).vertex := by
          rintro ⟨i, hi⟩; rw [hv1, hv_e0_h] at hi; exact hdisj_gh 0 i.succ hi
        have hex : ∃ i : Fin (m + 1), d.vertex = (h i).vertex := ⟨0, hd0⟩
        rw [dite_eq_right hnex, dite_eq_left hex, hv1]
        have hch : hex.choose = 0 := by
          by_contra hne; exact hhh hex.choose 0 hne (hex.choose_spec.symm.trans hd0)
        rw [hch]
      · have hv1 : (e0 d).vertex = d.vertex := by
          rw [vertex_mergeDartEquiv, Function.update_of_ne hd0]; rfl
        by_cases hex' : ∃ i : Fin m, (e0 d).vertex = (e0 (h i.succ)).vertex
        · have hex : ∃ i : Fin (m + 1), d.vertex = (h i).vertex := by
            obtain ⟨i, hi⟩ := hex'; exact ⟨i.succ, by rwa [hv1, hv_e0_h] at hi⟩
          rw [dite_eq_left hex', dite_eq_left hex, hv_e0_g]
          have hch : hex.choose = hex'.choose.succ := by
            by_contra hne
            have h1 : d.vertex = (h hex'.choose.succ).vertex := by
              let j := hex'.choose
              have hspec : (e0 d).vertex = (e0 (h j.succ)).vertex := hex'.choose_spec
              rw [hv1, hv_e0_h] at hspec; exact hspec
            exact hhh hex.choose hex'.choose.succ hne (hex.choose_spec.symm.trans h1)
          rw [hch]
        · have hnex : ¬ ∃ i : Fin (m + 1), d.vertex = (h i).vertex := by
            rintro ⟨i, hi⟩
            cases i using Fin.cases with
            | zero => exact hd0 hi
            | succ j => exact hex' ⟨j, by rw [hv1, hv_e0_h]; exact hi⟩
          rw [dite_eq_right hex', dite_eq_right hnex, hv1]
    · have hr1d : r1.faceNext (e0 d) = e0 (r.faceNext d) :=
        faceNext_mergeVertices_of_ne r (g 0) (h 0) (hgh 0) d (hd 0).1 (hd 0).2
      have hne_i : ∀ i : Fin m, r1.faceNext (e0 d) ≠ e0 (g i.succ) ∧
          r1.faceNext (e0 d) ≠ e0 (h i.succ) := fun i => by
        rw [hr1d]
        exact ⟨fun he => (hd i.succ).1 (e0.injective he),
          fun he => (hd i.succ).2 (e0.injective he)⟩
      exact (he1_fn (e0 d) hne_i).trans (congrArg e1 hr1d)

/-- Gluing two genus-zero rotation systems `(G, r)` and `(H, s)` along `k ≥ 1` boundary corners
preserves `NumericalGenusZero` and also preserves `faceNext` on every dart of `G` whose `faceNext`
is not one of the glued corners `g i`. -/
theorem glueAlongFace_rotation_other {G H : Graph} (r : RotationSystem G) (s : RotationSystem H)
    (hG : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices)
    (hH : ∀ u ∈ H.incidenceVertices, u ∈ H.vertices)
    (hr : r.NumericalGenusZero) (hs : s.NumericalGenusZero)
    (k : ℕ) (hk : 1 ≤ k)
    (g : Fin k → Dart G) (segG : Fin k → List (Dart G))
    (h : Fin k → Dart H) (segH : Fin k → List (Dart H))
    (hfcG : IsFaceCycle r ((List.finRange k).flatMap fun i => g i :: segG i))
    (hfcH : IsFaceCycle s (h ⟨0, by omega⟩ :: segH ⟨0, by omega⟩ ++
      ((List.finRange (k - 1)).reverse).flatMap fun i =>
        h ⟨i.val + 1, by omega⟩ :: segH ⟨i.val + 1, by omega⟩))
    (hg_inj : Function.Injective fun i => (g i).vertex)
    (hh_inj : Function.Injective fun i => (h i).vertex) :
    ∃ (K : Graph) (rK : RotationSystem K) (e : (Dart G ⊕ Dart H) ≃ Dart K),
      (∀ u ∈ K.incidenceVertices, u ∈ K.vertices) ∧
      rK.NumericalGenusZero ∧
      (∀ x, (e x).reverse = e (Sum.map Dart.reverse Dart.reverse x)) ∧
      (∀ d : Dart G, (e (Sum.inl d)).vertex = 2 * d.vertex) ∧
      (∀ d : Dart H, (e (Sum.inr d)).vertex =
        if hx : ∃ i : Fin k, d.vertex = (h i).vertex then 2 * (g hx.choose).vertex
        else 2 * d.vertex + 1) ∧
      (∀ d : Dart G, (∀ i : Fin k, r.faceNext d ≠ g i) →
        rK.faceNext (e (Sum.inl d)) = e (Sum.inl (r.faceNext d))) := by
  classical
  let U := G.disjointUnion H
  let rU := r.disjointUnion s
  have hUdecl := endpoints_declared_disjointUnion G H hG hH
  have hrU := numericalGenusZero_disjointUnion r s hG hH hr hs
  let eU := disjointDartEquiv G H
  let i0 : Fin k := ⟨0, by omega⟩
  let g0 : Dart U := eU (Sum.inl (g i0))
  let h0 : Dart U := eU (Sum.inr (h i0))
  have hgh0 : g0.vertex ≠ h0.vertex := by
    rw [vertex_disjointDartEquiv_inl, vertex_disjointDartEquiv_inr]; omega
  have hnot_sc : ¬ SameComponent U g0.vertex h0.vertex := by
    rw [sameComponent_disjointUnion_iff hG hH]; exact id
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hfcG_U : IsFaceCycle rU
      (g0 :: ((segG i0).map (fun d => eU (Sum.inl d)) ++
        ((List.finRange m).flatMap fun j =>
          eU (Sum.inl (g j.succ)) :: (segG j.succ).map (fun d => eU (Sum.inl d))))) := by
    have hflat : ((List.finRange (m + 1)).flatMap fun i => g i :: segG i) =
        g i0 :: (segG i0 ++ (List.finRange m).flatMap fun j => g j.succ :: segG j.succ) := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]; simp [i0]
    rw [hflat] at hfcG
    obtain ⟨_, hnd, hstep⟩ := (isFaceCycle_iff r _).mp hfcG
    let L := g i0 :: (segG i0 ++ (List.finRange m).flatMap fun j => g j.succ :: segG j.succ)
    have hLeq : L.map (fun d => eU (Sum.inl d)) =
        g0 :: ((segG i0).map (fun d => eU (Sum.inl d)) ++
          ((List.finRange m).flatMap fun j =>
            eU (Sum.inl (g j.succ)) :: (segG j.succ).map (fun d => eU (Sum.inl d)))) := by
      simp [L, g0, List.map_flatMap]
    rw [← hLeq]
    refine (isFaceCycle_iff rU _).mpr ⟨by simp [L],
      hnd.map (fun a b hab => Sum.inl.inj (eU.injective hab)), fun idx => ?_⟩
    have hi : idx.val < L.length := by simpa using idx.isLt
    have hmod : (idx.val + 1) % (L.map (fun d => eU (Sum.inl d))).length =
        (idx.val + 1) % L.length := by simp
    rw [List.getElem_map, faceNext_disjointUnion]
    simp only [Sum.map_inl, List.getElem_map]
    rw [hstep ⟨idx.val, hi⟩]
    congr 2; exact getElem_eq_of_idx _ _ hmod.symm
  have hfcH_U : IsFaceCycle rU
      (h0 :: ((segH i0).map (fun d => eU (Sum.inr d)) ++
        (((List.finRange m).reverse).flatMap fun j =>
          eU (Sum.inr (h j.succ)) :: (segH j.succ).map (fun d => eU (Sum.inr d))))) := by
    let L := h i0 :: (segH i0 ++
      ((List.finRange m).reverse).flatMap fun j => h j.succ :: segH j.succ)
    have hL_eq : L = h ⟨0, by omega⟩ :: segH ⟨0, by omega⟩ ++
        ((List.finRange (m + 1 - 1)).reverse).flatMap fun i =>
          h ⟨i.val + 1, by omega⟩ :: segH ⟨i.val + 1, by omega⟩ := by
      simp only [L, i0, List.cons_append]; rfl
    rw [← hL_eq] at hfcH
    obtain ⟨_, hnd, hstep⟩ := (isFaceCycle_iff s _).mp hfcH
    have hLeq : L.map (fun d => eU (Sum.inr d)) =
        h0 :: ((segH i0).map (fun d => eU (Sum.inr d)) ++
          (((List.finRange m).reverse).flatMap fun j =>
            eU (Sum.inr (h j.succ)) :: (segH j.succ).map (fun d => eU (Sum.inr d)))) := by
      simp [L, h0, List.map_flatMap]
    rw [← hLeq]
    refine (isFaceCycle_iff rU _).mpr ⟨by simp [L],
      hnd.map (fun a b hab => Sum.inr.inj (eU.injective hab)), fun idx => ?_⟩
    have hi : idx.val < L.length := by simpa using idx.isLt
    have hmod : (idx.val + 1) % (L.map (fun d => eU (Sum.inr d))).length =
        (idx.val + 1) % L.length := by simp
    rw [List.getElem_map, faceNext_disjointUnion]
    simp only [Sum.map_inr, List.getElem_map]
    rw [hstep ⟨idx.val, hi⟩]
    congr 2; exact getElem_eq_of_idx _ _ hmod.symm
  have hdisj_U : ∀ d,
      d ∈ g0 :: ((segG i0).map (fun d => eU (Sum.inl d)) ++
        ((List.finRange m).flatMap fun j =>
          eU (Sum.inl (g j.succ)) :: (segG j.succ).map (fun d => eU (Sum.inl d)))) →
      d ∉ h0 :: ((segH i0).map (fun d => eU (Sum.inr d)) ++
        (((List.finRange m).reverse).flatMap fun j =>
          eU (Sum.inr (h j.succ)) :: (segH j.succ).map (fun d => eU (Sum.inr d)))) := by
    intro d hd1 hd2
    have h1 : ∃ x : Dart G, d = eU (Sum.inl x) := by
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_finRange, true_and] at hd1
      rcases hd1 with rfl | ⟨x, _, rfl⟩ | ⟨j, rfl | ⟨x, _, rfl⟩⟩
      · exact ⟨g i0, rfl⟩
      · exact ⟨x, rfl⟩
      · exact ⟨g j.succ, rfl⟩
      · exact ⟨x, rfl⟩
    have h2 : ∃ y : Dart H, d = eU (Sum.inr y) := by
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_reverse, List.mem_finRange, true_and] at hd2
      rcases hd2 with rfl | ⟨y, _, rfl⟩ | ⟨j, rfl | ⟨y, _, rfl⟩⟩
      · exact ⟨h i0, rfl⟩
      · exact ⟨y, rfl⟩
      · exact ⟨h j.succ, rfl⟩
      · exact ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := h1; obtain ⟨y, hy⟩ := h2
    exact Sum.inl_ne_inr (eU.injective hy)
  let rU1 := rU.mergeVertices g0 h0 hgh0
  let e1 := mergeDartEquiv g0 h0
  have hU1decl := mergeGraph_endpoints_declared g0 h0 hUdecl
  have hrU1 :=
    numericalGenusZero_mergeVertices_of_not_sameComponent rU hUdecl hrU g0 h0 hgh0 hnot_sc
  have hfc1 := isFaceCycle_merge_disjoint rU g0 h0 hgh0 _ _ hfcG_U hfcH_U hdisj_U
  have hfc1_nested : IsFaceCycle rU1
      ((e1 g0 :: (segG i0).map (fun d => e1 (eU (Sum.inl d)))) ++
        ((List.finRange m).flatMap fun j =>
          e1 (eU (Sum.inl (g j.succ))) :: (segG j.succ).map (fun d => e1 (eU (Sum.inl d)))) ++
        (e1 h0 :: (segH i0).map (fun d => e1 (eU (Sum.inr d)))) ++
        (((List.finRange m).reverse).flatMap fun j =>
          e1 (eU (Sum.inr (h j.succ))) :: (segH j.succ).map (fun d => e1 (eU (Sum.inr d)))) ++
        []) := by
    have hmap_eq : ((g0 :: ((segG i0).map (fun d => eU (Sum.inl d)) ++
          ((List.finRange m).flatMap fun j =>
            eU (Sum.inl (g j.succ)) :: (segG j.succ).map (fun d => eU (Sum.inl d))))) ++
          h0 :: ((segH i0).map (fun d => eU (Sum.inr d)) ++
            (((List.finRange m).reverse).flatMap fun j =>
              eU (Sum.inr (h j.succ)) :: (segH j.succ).map (fun d => eU (Sum.inr d))))).map e1 =
        (e1 g0 :: (segG i0).map (fun d => e1 (eU (Sum.inl d)))) ++
          ((List.finRange m).flatMap fun j =>
            e1 (eU (Sum.inl (g j.succ))) :: (segG j.succ).map (fun d => e1 (eU (Sum.inl d)))) ++
          (e1 h0 :: (segH i0).map (fun d => e1 (eU (Sum.inr d)))) ++
          (((List.finRange m).reverse).flatMap fun j =>
            e1 (eU (Sum.inr (h j.succ))) :: (segH j.succ).map (fun d => e1 (eU (Sum.inr d)))) ++
          [] := by
      simp only [List.map_append, List.map_cons, List.map_map, List.map_flatMap, List.append_nil,
        List.cons_append, List.append_assoc, Function.comp_def]
    rwa [hmap_eq] at hfc1
  have hv_inl : ∀ d : Dart G, (e1 (eU (Sum.inl d))).vertex = 2 * d.vertex := fun d => by
    rw [vertex_mergeDartEquiv, Function.update_of_ne]
    · exact vertex_disjointDartEquiv_inl G H d
    · rw [vertex_disjointDartEquiv_inl, vertex_disjointDartEquiv_inr]; omega
  have hv_inr : ∀ d : Dart H, (e1 (eU (Sum.inr d))).vertex =
      if d.vertex = (h i0).vertex then 2 * (g i0).vertex else 2 * d.vertex + 1 := fun d => by
    rw [vertex_mergeDartEquiv]
    by_cases hd : d.vertex = (h i0).vertex
    · rw [ite_eq_left hd, vertex_disjointDartEquiv_inr G H d, hd,
        show 2 * (h i0).vertex + 1 = h0.vertex from
          (vertex_disjointDartEquiv_inr G H (h i0)).symm, Function.update_self,
        vertex_disjointDartEquiv_inl]
    · rw [ite_eq_right hd, Function.update_of_ne]
      · exact vertex_disjointDartEquiv_inr G H d
      · rw [vertex_disjointDartEquiv_inr, vertex_disjointDartEquiv_inr]; omega
  have hv_inr_succ :
      ∀ j : Fin m, (e1 (eU (Sum.inr (h j.succ)))).vertex = 2 * (h j.succ).vertex + 1 := fun j => by
    rw [hv_inr, ite_eq_right]
    intro heq; exact Fin.succ_ne_zero j (hh_inj heq)
  obtain ⟨K, rK, e2, hKdecl, hrK, he2_rev, he2_v, he2_fn⟩ :=
    merge_nested_pairs_other rU1 hU1decl hrU1 m
      (fun j => e1 (eU (Sum.inl (g j.succ)))) (fun j => e1 (eU (Sum.inr (h j.succ))))
      (e1 g0 :: (segG i0).map (fun d => e1 (eU (Sum.inl d))))
      (e1 h0 :: (segH i0).map (fun d => e1 (eU (Sum.inr d)))) []
      (fun j => (segG j.succ).map (fun d => e1 (eU (Sum.inl d))))
      (fun j => (segH j.succ).map (fun d => e1 (eU (Sum.inr d))))
      hfc1_nested
      (fun j => by rw [hv_inl, hv_inr_succ]; omega)
      (fun a b hab => by
        rw [hv_inr_succ, hv_inr_succ]; intro heq
        have hveq : (h a.succ).vertex = (h b.succ).vertex := by omega
        exact hab (Fin.succ_injective _ (hh_inj hveq)))
      (fun a b => by rw [hv_inl, hv_inr_succ]; omega)
  let eAll : (Dart G ⊕ Dart H) ≃ Dart K := (eU.trans e1).trans e2
  refine ⟨K, rK, eAll, hKdecl, hrK, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [eAll, Equiv.trans_apply, he2_rev]
    congr 1; rw [← mergeDartEquiv_reverse]; congr 1
    cases x <;> [exact (reverse_disjointDartEquiv G H (Sum.inl _)).symm;
      exact (reverse_disjointDartEquiv G H (Sum.inr _)).symm]
  · intro d
    simp only [eAll, Equiv.trans_apply, he2_v]
    have hnex : ¬ ∃ j : Fin m, (e1 (eU (Sum.inl d))).vertex =
        (e1 (eU (Sum.inr (h j.succ)))).vertex := by
      rintro ⟨j, hj⟩; rw [hv_inl, hv_inr_succ] at hj; omega
    rw [dite_eq_right hnex, hv_inl]
  · intro d
    simp only [eAll, Equiv.trans_apply, he2_v]
    by_cases hd0 : d.vertex = (h i0).vertex
    · have hv1 : (e1 (eU (Sum.inr d))).vertex = 2 * (g i0).vertex := by
        rw [hv_inr, ite_eq_left hd0]
      have hnex : ¬ ∃ j : Fin m, (e1 (eU (Sum.inr d))).vertex =
          (e1 (eU (Sum.inr (h j.succ)))).vertex := by
        rintro ⟨j, hj⟩; rw [hv1, hv_inr_succ] at hj; omega
      have hex : ∃ i : Fin (m + 1), d.vertex = (h i).vertex := ⟨i0, hd0⟩
      rw [dite_eq_right hnex, dite_eq_left hex, hv1]
      rw [hh_inj (hex.choose_spec.symm.trans hd0)]
    · have hv1 : (e1 (eU (Sum.inr d))).vertex = 2 * d.vertex + 1 := by
        rw [hv_inr, ite_eq_right hd0]
      by_cases hex' : ∃ j : Fin m, (e1 (eU (Sum.inr d))).vertex =
          (e1 (eU (Sum.inr (h j.succ)))).vertex
      · have hex : ∃ i : Fin (m + 1), d.vertex = (h i).vertex := by
          obtain ⟨j, hj⟩ := hex'; rw [hv1, hv_inr_succ] at hj; exact ⟨j.succ, by omega⟩
        rw [dite_eq_left hex', dite_eq_left hex, hv_inl]
        have hch : hex.choose = hex'.choose.succ := by
          have hj := hex'.choose_spec
          have h1 : 2 * d.vertex + 1 = 2 * (h hex'.choose.succ).vertex + 1 :=
            hv1.symm.trans (hj.trans (hv_inr_succ hex'.choose))
          have hdeq : d.vertex = (h hex'.choose.succ).vertex := by omega
          exact hh_inj (hex.choose_spec.symm.trans hdeq)
        rw [hch]
      · have hnex : ¬ ∃ i : Fin (m + 1), d.vertex = (h i).vertex := by
          rintro ⟨i, hi⟩
          cases i using Fin.cases with
          | zero => exact hd0 hi
          | succ j => exact hex' ⟨j, by rw [hv1, hv_inr_succ, hi]⟩
        rw [dite_eq_right hex', dite_eq_right hnex, hv1]
  · intro d hd
    have hrUd : rU.faceNext (eU (Sum.inl d)) = eU (Sum.inl (r.faceNext d)) := by
      simpa [rU, eU] using faceNext_disjointUnion r s (Sum.inl d)
    have hr1d : rU1.faceNext (e1 (eU (Sum.inl d))) = e1 (eU (Sum.inl (r.faceNext d))) := by
      refine (faceNext_mergeVertices_of_ne rU g0 h0 hgh0 (eU (Sum.inl d)) ?_ ?_).trans ?_
      · rw [hrUd]; intro he; exact hd i0 (Sum.inl.inj (eU.injective he))
      · rw [hrUd]; intro he; exact Sum.inl_ne_inr (eU.injective he)
      · rw [hrUd]
    have hne_j : ∀ j : Fin m, rU1.faceNext (e1 (eU (Sum.inl d))) ≠ e1 (eU (Sum.inl (g j.succ))) ∧
        rU1.faceNext (e1 (eU (Sum.inl d))) ≠ e1 (eU (Sum.inr (h j.succ))) := fun j => by
      rw [hr1d]
      exact ⟨fun he => hd j.succ (Sum.inl.inj (eU.injective (e1.injective he))),
        fun he => Sum.inl_ne_inr (eU.injective (e1.injective he))⟩
    exact (he2_fn (e1 (eU (Sum.inl d))) hne_j).trans (congrArg e2 hr1d)

/-! ### 2. Parallel Edge Insertion and 3-Lane Edge Tripling -/

private lemma rotate_insertEdge_new_false {G : Graph} (r : RotationSystem G) (h k : Dart G)
    (_hk : h ≠ k) :
    (r.insertEdge h k).rotate (newCornerDart h k false) = oldCornerDart h k (r.rotate h) := by
  apply (cornerDartEquiv h k).injective
  simp [insertEdge, newCornerDart, oldCornerDart,
    insertAfter_other _ _ _ (show (none : Option (Dart G)) ≠ some k by simp)]

private lemma rotate_insertEdge_new_true_ne {G : Graph} (r : RotationSystem G) (h k : Dart G)
    (hk : h ≠ k) :
    (r.insertEdge h k).rotate (newCornerDart h k true) = oldCornerDart h k (r.rotate k) := by
  apply (cornerDartEquiv h k).injective
  rw [rotate_insertEdge_new_true]
  simp [oldCornerDart, insertAfter_other _ _ _ (show k ≠ h from hk.symm)]

lemma rotate_insertEdge_other {G : Graph} (r : RotationSystem G) (h k d : Dart G)
    (hdh : d ≠ h) (hdk : d ≠ k) :
    (r.insertEdge h k).rotate (oldCornerDart h k d) = oldCornerDart h k (r.rotate d) := by
  apply (cornerDartEquiv h k).injective
  simp [insertEdge, oldCornerDart,
    insertAfter_other _ _ _ (show some d ≠ some k from fun he => hdk (Option.some.inj he)),
    insertAfter_other _ _ _ hdh]

lemma reverse_oldCornerDart {G : Graph} (h k d : Dart G) :
    (oldCornerDart h k d).reverse = oldCornerDart h k d.reverse := by
  rcases d with ⟨⟨i, hi⟩, b⟩
  cases b <;> rfl

lemma reverse_newCornerDart {G : Graph} (h k : Dart G) (b : Bool) :
    (newCornerDart h k b).reverse = newCornerDart h k !b := by
  cases b <;> rfl

/-- Inserting a parallel edge along a non-loop dart `d` (`d.vertex ≠ d.reverse.vertex`) via
`r.insertEdge d (r.faceNext d)` preserves `NumericalGenusZero`, places `new_false` immediately
after `d` at `d.vertex`, and places `new_true` immediately before `d.reverse` at
`d.reverse.vertex`. -/
theorem insertParallelEdge_rotation {G : Graph} (r : RotationSystem G)
    (hG : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices) (hr : r.NumericalGenusZero)
    (d : Dart G) (hnl : d.vertex ≠ d.reverse.vertex) :
    let k := r.faceNext d
    let H := cornerGraph d k
    let rH := r.insertEdge d k
    let emb : Dart G → Dart H := oldCornerDart d k
    let nf : Dart H := newCornerDart d k false
    let nt : Dart H := newCornerDart d k true
    H.vertices = G.vertices ∧
    (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
    rH.NumericalGenusZero ∧
    Function.Injective emb ∧
    (∀ x, (emb x).vertex = x.vertex) ∧
    (∀ x, (emb x).reverse = emb x.reverse) ∧
    nf.vertex = d.vertex ∧ nt.vertex = d.reverse.vertex ∧ nf.reverse = nt ∧
    (∀ x, emb x ≠ nf ∧ emb x ≠ nt) ∧ nf ≠ nt ∧
    (∀ y : Dart H, y = nf ∨ y = nt ∨ ∃ x : Dart G, y = emb x) ∧
    rH.rotate (emb d) = nf ∧
    rH.rotate nf = emb (r.rotate d) ∧
    rH.rotate (emb (r.rotate.symm d.reverse)) = nt ∧
    rH.rotate nt = emb d.reverse ∧
    (∀ x : Dart G, x ≠ d → x ≠ r.rotate.symm d.reverse →
      rH.rotate (emb x) = emb (r.rotate x)) := by
  let k := r.faceNext d
  have hk_eq : k = r.rotate.symm d.reverse := rfl
  have hk_vert : k.vertex = d.reverse.vertex := by
    rw [hk_eq]
    have h1 := r.vertex_rotate (r.rotate.symm d.reverse)
    rw [r.rotate.apply_symm_apply] at h1
    exact h1.symm
  have hdk : d ≠ k := fun heq => hnl (by rw [← hk_vert, ← heq])
  have hcof : r.faceNext.SameCycle d k := Equiv.Perm.SameCycle.rfl.apply_right
  refine ⟨rfl, cornerGraph_endpoints_declared d k hG,
    r.numericalGenusZero_insertEdge hG hr d k hcof,
    fun a b hab => Option.some.inj (Option.some.inj ((cornerDartEquiv d k).symm.injective hab)),
    fun x => vertex_oldCornerDart d k x,
    fun x => reverse_oldCornerDart d k x,
    (vertex_newCornerDart d k false).trans (by simp),
    (vertex_newCornerDart d k true).trans (by simp [hk_vert]),
    reverse_newCornerDart d k false,
    fun x => ⟨fun he => by
        have := congrArg (cornerDartEquiv d k) he
        simp [oldCornerDart, newCornerDart] at this,
      fun he => by
        have := congrArg (cornerDartEquiv d k) he
        simp [oldCornerDart, newCornerDart] at this⟩,
    fun he => by
      have := congrArg (cornerDartEquiv d k) he
      simp [newCornerDart] at this,
    fun y => by
      obtain ⟨z, rfl⟩ := (cornerDartEquiv d k).symm.surjective y
      rcases z with _ | _ | x
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨x, rfl⟩),
    rotate_insertEdge_at_left r d k hdk,
    rotate_insertEdge_new_false r d k hdk,
    by simpa [hk_eq] using rotate_insertEdge_at_right r d k,
    by simpa [hk_eq, r.rotate.apply_symm_apply] using rotate_insertEdge_new_true_ne r d k hdk,
    fun x hxd hxk => rotate_insertEdge_other r d k x hxd hxk⟩

private def tripleStepNext {G : Graph} (r : RotationSystem G) (k : ℕ)
    (d : Dart G) (j : Fin 3) : Dart G × Fin 3 :=
  if d.1.val < k then
    if hj : j.val < 2 then (d, ⟨j.val + 1, by omega⟩)
    else (r.rotate d, 0)
  else (r.rotate d, 0)

/-- Tripling every edge of a loopless genus-zero rotation system `(G, r)` yields a genus-zero
rotation system `(H, rH)` with a bijection `e : Dart G × Fin 3 ≃ Dart H` where the `3` parallel
lanes `(d, 0), (d, 1), (d, 2)` are consecutive in `rH.rotate` and reverse in opposite cyclic order
`(d.reverse, Fin.rev j)`. -/
theorem tripleEdges_rotation {G : Graph} (r : RotationSystem G)
    (hG : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices) (hr : r.NumericalGenusZero)
    (hnl : ∀ d : Dart G, d.vertex ≠ d.reverse.vertex) :
    ∃ (H : Graph) (rH : RotationSystem H) (e : Dart G × Fin 3 ≃ Dart H),
      H.vertices = G.vertices ∧
      (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
      rH.NumericalGenusZero ∧
      (∀ d j, (e (d, j)).vertex = d.vertex) ∧
      (∀ d j, (e (d, j)).reverse = e (d.reverse, Fin.rev j)) ∧
      (∀ d, rH.rotate (e (d, 0)) = e (d, 1)) ∧
      (∀ d, rH.rotate (e (d, 1)) = e (d, 2)) ∧
      (∀ d, rH.rotate (e (d, 2)) = e (r.rotate d, 0)) := by
  classical
  -- Induct on `k ≤ G.edges.length`: edges `< k` have 3 lanes, edges `≥ k` have 1 lane (`j = 0`).
  let Dom (k : ℕ) := {p : Dart G × Fin 3 // p.1.1.val < k ∨ p.2 = 0}
  have hmain : ∀ k : ℕ, k ≤ G.edges.length →
      ∃ (H : Graph) (rH : RotationSystem H) (e : Dom k ≃ Dart H),
        H.vertices = G.vertices ∧
        (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
        rH.NumericalGenusZero ∧
        (∀ p : Dom k, (e p).vertex = p.1.1.vertex) ∧
        (∀ p : Dom k, (e p).reverse =
          e ⟨(p.1.1.reverse, if p.1.1.1.val < k then Fin.rev p.1.2 else 0), by
            by_cases h : p.1.1.1.val < k
            · exact Or.inl h
            · simp [h]⟩) ∧
        (∀ p : Dom k, rH.rotate (e p) =
          e ⟨tripleStepNext r k p.1.1 p.1.2, by
            dsimp only [tripleStepNext]
            split_ifs with h1 h2
            · exact Or.inl h1
            · exact Or.inr rfl
            · exact Or.inr rfl⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      let e0 : Dom 0 ≃ Dart G :=
        { toFun := fun p => p.1.1
          invFun := fun d => ⟨(d, 0), Or.inr rfl⟩
          left_inv := fun ⟨⟨d, j⟩, hj⟩ => by
            apply Subtype.ext; apply Prod.ext
            · rfl
            · rcases hj with h | h
              · omega
              · exact h.symm
          right_inv := fun _ => rfl }
      refine ⟨G, r, e0, rfl, hG, hr, fun _ => rfl, fun _ => rfl, fun p => ?_⟩
      simp [e0, tripleStepNext]
    | succ k ih =>
      intro hk
      obtain ⟨H, rH, e, hHv, hHdecl, hrH, hev, herev, herot⟩ := ih (by omega)
      -- Edge `k` currently has a single pair of darts: `df = e ((k, false), 0)` and `dt = df.rev`.
      let d0 : Dart G := (⟨k, hk⟩, false)
      let p0 : Dom k := ⟨(d0, 0), Or.inr rfl⟩
      let p0r : Dom k := ⟨(d0.reverse, 0), Or.inr rfl⟩
      have hp0_rev : (e p0).reverse = e p0r := by
        have := herev p0
        have hnk : ¬ d0.1.val < k := by dsimp [d0]; omega
        simpa [p0, p0r, hnk] using this
      have hnl_p0 : (e p0).vertex ≠ (e p0).reverse.vertex := by
        rw [hp0_rev, hev, hev]; exact hnl d0
      -- Step 1: Insert first parallel copy (`lane 1`) along `e p0`.
      obtain ⟨hH1v, hH1decl, hrH1, hemb1_inj, hemb1_v, hemb1_rev, hnf1_v, hnt1_v, hnf1_rev,
        hdisj1, hne1, hsurj1, hrot1_d, hrot1_nf, hrot1_prev, hrot1_nt, hrot1_other⟩ :=
        insertParallelEdge_rotation rH hHdecl hrH (e p0) hnl_p0
      let H1 := cornerGraph (e p0) (rH.faceNext (e p0))
      let rH1 := rH.insertEdge (e p0) (rH.faceNext (e p0))
      let emb1 := oldCornerDart (e p0) (rH.faceNext (e p0))
      let nf1 := newCornerDart (e p0) (rH.faceNext (e p0)) false
      let nt1 := newCornerDart (e p0) (rH.faceNext (e p0)) true
      have hnl_nf1 : nf1.vertex ≠ nf1.reverse.vertex := by
        rw [hnf1_rev, hnf1_v, hnt1_v]; exact hnl_p0
      -- Step 2: Insert second parallel copy (`lane 2`) along `nf1`!
      obtain ⟨hH2v, hH2decl, hrH2, hemb2_inj, hemb2_v, hemb2_rev, hnf2_v, hnt2_v, hnf2_rev,
        hdisj2, hne2, hsurj2, hrot2_d, hrot2_nf, hrot2_prev, hrot2_nt, hrot2_other⟩ :=
        insertParallelEdge_rotation rH1 hH1decl hrH1 nf1 hnl_nf1
      let H2 := cornerGraph nf1 (rH1.faceNext nf1)
      let rH2 := rH1.insertEdge nf1 (rH1.faceNext nf1)
      let emb2 := oldCornerDart nf1 (rH1.faceNext nf1)
      let nf2 := newCornerDart nf1 (rH1.faceNext nf1) false
      let nt2 := newCornerDart nf1 (rH1.faceNext nf1) true
      -- Identify `rH1.rotate.symm nf1.reverse` = `emb1 (rH.rotate.symm (e p0).reverse)`.
      have hprev_nf1 : rH1.rotate.symm nf1.reverse = emb1 (rH.rotate.symm (e p0).reverse) := by
        apply rH1.rotate.injective
        rw [rH1.rotate.apply_symm_apply, hnf1_rev, hrot1_prev]
      -- Identify the predecessor of `e p0r` in `rH`: it is `e pPrev` where `pPrev` has
      -- `tripleStepNext = (d0.reverse, 0)`.
      let prevD : Dart G := r.rotate.symm d0.reverse
      let pPrev : Dom k :=
        ⟨(prevD, if prevD.1.val < k then 2 else 0), by
          by_cases h : prevD.1.val < k
          · exact Or.inl h
          · exact Or.inr (ite_eq_right h)⟩
      have hpPrev_rot : rH.rotate (e pPrev) = e p0r := by
        rw [herot pPrev]
        congr 1; apply Subtype.ext; apply Prod.ext
        · by_cases h1 : prevD.1.val < k <;> simp [tripleStepNext, pPrev, p0r, prevD, h1]
        · by_cases h1 : prevD.1.val < k <;> simp [tripleStepNext, pPrev, p0r, prevD, h1]
      have hprev_eq : rH.rotate.symm (e p0).reverse = e pPrev := by
        apply rH.rotate.injective
        rw [rH.rotate.apply_symm_apply, hp0_rev, hpPrev_rot]
      have hd0r_val : d0.reverse.1.val = k := rfl
      -- Define `toFun : Dom (k + 1) → Dart H2`!
      -- At `d0`: `0 ↦ emb2 (emb1 (e p0))`, `1 ↦ emb2 nf1`, `2 ↦ nf2`.
      -- At `d0.reverse`: `0 ↦ nt2`, `1 ↦ emb2 nt1`, `2 ↦ emb2 (emb1 (e p0r))`!
      -- At all other `d`: `j ↦ emb2 (emb1 (e (d, j)))`!
      let toF (p : Dom (k + 1)) : Dart H2 :=
        if h1 : p.1.1 = d0 then
          match p.1.2 with
          | ⟨0, _⟩ => emb2 (emb1 (e p0))
          | ⟨1, _⟩ => emb2 nf1
          | ⟨2, _⟩ => nf2
        else if h2 : p.1.1 = d0.reverse then
          match p.1.2 with
          | ⟨0, _⟩ => nt2
          | ⟨1, _⟩ => emb2 nt1
          | ⟨2, _⟩ => emb2 (emb1 (e p0r))
        else
          emb2 (emb1 (e ⟨p.1, by
            rcases p.2 with hlt | hj0
            · have hne_k : p.1.1.1.val ≠ k := by
                intro heq
                have h1' : p.1.1.1 = ⟨k, hk⟩ := Fin.ext heq
                cases hb : p.1.1.2
                · exact h1 (Prod.ext h1' hb)
                · exact h2 (Prod.ext h1' hb)
              exact Or.inl (by omega)
            · exact Or.inr hj0⟩))
      have hd0_ne_rev : d0 ≠ d0.reverse := fun he => hnl d0 (congrArg Dart.vertex he)
      have htoF_p0 : ∀ j : Fin 3, toF ⟨(d0, j), Or.inl (by dsimp [d0]; omega)⟩ =
          match j with
          | ⟨0, _⟩ => emb2 (emb1 (e p0))
          | ⟨1, _⟩ => emb2 nf1
          | ⟨2, _⟩ => nf2 := fun j => by
        dsimp only [toF]; rw [dite_eq_left rfl]
      have htoF_p0r : ∀ j : Fin 3,
          toF ⟨(d0.reverse, j), Or.inl (by change d0.reverse.1.val < k + 1; omega)⟩ =
          match j with
          | ⟨0, _⟩ => nt2
          | ⟨1, _⟩ => emb2 nt1
          | ⟨2, _⟩ => emb2 (emb1 (e p0r)) := fun j => by
        dsimp only [toF]; rw [dite_eq_right hd0_ne_rev.symm, dite_eq_left rfl]
      have htoF_other : ∀ (p : Dom (k + 1)) (h1 : p.1.1 ≠ d0) (h2 : p.1.1 ≠ d0.reverse),
          ∃ hp : p.1.1.1.val < k ∨ p.1.2 = 0, toF p = emb2 (emb1 (e ⟨p.1, hp⟩)) := by
        intro p h1 h2
        have hp : p.1.1.1.val < k ∨ p.1.2 = 0 := by
          rcases p.2 with hlt | hj0
          · have hne_k : p.1.1.1.val ≠ k := by
              intro heq
              have h1' : p.1.1.1 = ⟨k, hk⟩ := Fin.ext heq
              cases hb : p.1.1.2
              · exact h1 (Prod.ext h1' hb)
              · exact h2 (Prod.ext h1' hb)
            exact Or.inl (by omega)
          · exact Or.inr hj0
        refine ⟨hp, ?_⟩
        dsimp only [toF]; rw [dite_eq_right h1, dite_eq_right h2]
      have htoF_inj : Function.Injective toF := by
        intro a b hab
        have hdisj_emb : ∀ (x : Dom k),
            emb2 (emb1 (e x)) ≠ emb2 nf1 ∧ emb2 (emb1 (e x)) ≠ emb2 nt1 ∧
            emb2 (emb1 (e x)) ≠ nf2 ∧ emb2 (emb1 (e x)) ≠ nt2 := fun x =>
          ⟨fun h => (hdisj1 (e x)).1 (hemb2_inj h),
           fun h => (hdisj1 (e x)).2 (hemb2_inj h),
           (hdisj2 (emb1 (e x))).1, (hdisj2 (emb1 (e x))).2⟩
        have hneq_nf1_nt1 : emb2 nf1 ≠ emb2 nt1 := fun h => hne1 (hemb2_inj h)
        have hneq_nf1_2 : emb2 nf1 ≠ nf2 ∧ emb2 nf1 ≠ nt2 := hdisj2 nf1
        have hneq_nt1_2 : emb2 nt1 ≠ nf2 ∧ emb2 nt1 ≠ nt2 := hdisj2 nt1
        -- Helper: if `toF a = emb2 (emb1 (e x))` then either `a = (d0, 0)` & `x = p0`, or
        -- `a = (d0.rev, 2)` & `x = p0r`, or `a.1 = x.1` & `a.1.1 ≠ d0, d0.rev`.
        have hcase_old : ∀ (p : Dom (k + 1)) (x : Dom k), toF p = emb2 (emb1 (e x)) →
            (p.1 = (d0, 0) ∧ x = p0) ∨ (p.1 = (d0.reverse, 2) ∧ x = p0r) ∨
            (p.1.1 ≠ d0 ∧ p.1.1 ≠ d0.reverse ∧ p.1 = x.1) := by
          intro p x hpx
          by_cases h1 : p.1.1 = d0
          · rcases p with ⟨⟨d, j⟩, hp⟩; dsimp only at h1; subst h1
            rw [htoF_p0] at hpx
            fin_cases j
            · exact Or.inl ⟨rfl, e.injective (hemb1_inj (hemb2_inj hpx)).symm⟩
            · exact absurd hpx.symm (hdisj_emb x).1
            · exact absurd hpx.symm (hdisj_emb x).2.2.1
          · by_cases h2 : p.1.1 = d0.reverse
            · rcases p with ⟨⟨d, j⟩, hp⟩; dsimp only at h2; subst h2
              rw [htoF_p0r] at hpx
              fin_cases j
              · exact absurd hpx.symm (hdisj_emb x).2.2.2
              · exact absurd hpx.symm (hdisj_emb x).2.1
              · exact Or.inr (Or.inl ⟨rfl, e.injective (hemb1_inj (hemb2_inj hpx)).symm⟩)
            · obtain ⟨hp', hpeq⟩ := htoF_other p h1 h2
              rw [hpeq] at hpx
              have hxe : (⟨p.1, hp'⟩ : Dom k) = x := e.injective (hemb1_inj (hemb2_inj hpx))
              exact Or.inr (Or.inr ⟨h1, h2, congrArg Subtype.val hxe⟩)
        -- Split on `a`!
        by_cases ha1 : a.1.1 = d0
        · rcases a with ⟨⟨da, ja⟩, hpa⟩; dsimp only at ha1; subst ha1
          rw [htoF_p0] at hab
          fin_cases ja
          · rcases hcase_old b p0 hab.symm with ⟨hb, _⟩ | ⟨hb, heq⟩ | ⟨_, _, hb⟩
            · exact Subtype.ext hb.symm
            · exact absurd (congrArg (fun q : Dom k => q.1.1) heq) hd0_ne_rev
            · exact absurd (congrArg Prod.fst hb) (by dsimp [p0]; tauto)
          · by_cases hb1 : b.1.1 = d0
            · rcases b with ⟨⟨db, jb⟩, hpb⟩; dsimp only at hb1; subst hb1
              rw [htoF_p0] at hab
              fin_cases jb
              · exact absurd hab (hdisj_emb p0).1.symm
              · rfl
              · exact absurd hab hneq_nf1_2.1
            · by_cases hb2 : b.1.1 = d0.reverse
              · rcases b with ⟨⟨db, jb⟩, hpb⟩; dsimp only at hb2; subst hb2
                rw [htoF_p0r] at hab
                fin_cases jb
                · exact absurd hab hneq_nf1_2.2
                · exact absurd hab hneq_nf1_nt1
                · exact absurd hab (hdisj_emb p0r).1.symm
              · obtain ⟨_, hbeq⟩ := htoF_other b hb1 hb2
                rw [hbeq] at hab; exact absurd hab.symm (hdisj_emb _).1
          · by_cases hb1 : b.1.1 = d0
            · rcases b with ⟨⟨db, jb⟩, hpb⟩; dsimp only at hb1; subst hb1
              rw [htoF_p0] at hab
              fin_cases jb
              · exact absurd hab (hdisj_emb p0).2.2.1.symm
              · exact absurd hab hneq_nf1_2.1.symm
              · rfl
            · by_cases hb2 : b.1.1 = d0.reverse
              · rcases b with ⟨⟨db, jb⟩, hpb⟩; dsimp only at hb2; subst hb2
                rw [htoF_p0r] at hab
                fin_cases jb
                · exact absurd hab hne2
                · exact absurd hab hneq_nt1_2.1.symm
                · exact absurd hab (hdisj_emb p0r).2.2.1.symm
              · obtain ⟨_, hbeq⟩ := htoF_other b hb1 hb2
                rw [hbeq] at hab; exact absurd hab.symm (hdisj_emb _).2.2.1
        · by_cases ha2 : a.1.1 = d0.reverse
          · rcases a with ⟨⟨da, ja⟩, hpa⟩; dsimp only at ha2; subst ha2
            rw [htoF_p0r] at hab
            fin_cases ja
            · by_cases hb1 : b.1.1 = d0
              · rcases b with ⟨⟨db, jb⟩, hpb⟩; dsimp only at hb1; subst hb1
                rw [htoF_p0] at hab
                fin_cases jb
                · exact absurd hab (hdisj_emb p0).2.2.2.symm
                · exact absurd hab hneq_nf1_2.2.symm
                · exact absurd hab hne2.symm
              · by_cases hb2 : b.1.1 = d0.reverse
                · rcases b with ⟨⟨db, jb⟩, hpb⟩; dsimp only at hb2; subst hb2
                  rw [htoF_p0r] at hab
                  fin_cases jb
                  · rfl
                  · exact absurd hab hneq_nt1_2.2.symm
                  · exact absurd hab (hdisj_emb p0r).2.2.2.symm
                · obtain ⟨_, hbeq⟩ := htoF_other b hb1 hb2
                  rw [hbeq] at hab; exact absurd hab.symm (hdisj_emb _).2.2.2
            · by_cases hb1 : b.1.1 = d0
              · rcases b with ⟨⟨db, jb⟩, hpb⟩; dsimp only at hb1; subst hb1
                rw [htoF_p0] at hab
                fin_cases jb
                · exact absurd hab (hdisj_emb p0).2.1.symm
                · exact absurd hab hneq_nf1_nt1.symm
                · exact absurd hab hneq_nt1_2.1
              · by_cases hb2 : b.1.1 = d0.reverse
                · rcases b with ⟨⟨db, jb⟩, hpb⟩; dsimp only at hb2; subst hb2
                  rw [htoF_p0r] at hab
                  fin_cases jb
                  · exact absurd hab hneq_nt1_2.2
                  · rfl
                  · exact absurd hab (hdisj_emb p0r).2.1.symm
                · obtain ⟨_, hbeq⟩ := htoF_other b hb1 hb2
                  rw [hbeq] at hab; exact absurd hab.symm (hdisj_emb _).2.1
            · rcases hcase_old b p0r hab.symm with ⟨hb, heq⟩ | ⟨hb, _⟩ | ⟨_, _, hb⟩
              · exact absurd (congrArg (fun q : Dom k => q.1.1) heq) hd0_ne_rev.symm
              · exact Subtype.ext hb.symm
              · exact absurd (congrArg Prod.fst hb) (by dsimp [p0r]; tauto)
          · obtain ⟨hpa', haeq⟩ := htoF_other a ha1 ha2
            rw [haeq] at hab
            rcases hcase_old b ⟨a.1, hpa'⟩ hab.symm with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, hb⟩
            · exact absurd (congrArg (fun q : Dom k => q.1.1) heq) ha1
            · exact absurd (congrArg (fun q : Dom k => q.1.1) heq) ha2
            · exact Subtype.ext hb.symm
      have htoF_surj : Function.Surjective toF := by
        intro y
        rcases hsurj2 y with rfl | rfl | ⟨y1, rfl⟩
        · exact ⟨⟨(d0, 2), Or.inl (by dsimp [d0]; omega)⟩, htoF_p0 2⟩
        · exact ⟨⟨(d0.reverse, 0), Or.inl (by change d0.reverse.1.val < k + 1; omega)⟩, htoF_p0r 0⟩
        · rcases hsurj1 y1 with rfl | rfl | ⟨y0, rfl⟩
          · exact ⟨⟨(d0, 1), Or.inl (by dsimp [d0]; omega)⟩, htoF_p0 1⟩
          · exact ⟨⟨(d0.reverse, 1), Or.inl (by change d0.reverse.1.val < k + 1; omega)⟩,
              htoF_p0r 1⟩
          · obtain ⟨x, rfl⟩ := e.surjective y0
            by_cases hx1 : x.1.1 = d0
            · have hx0 : x.1.2 = 0 := by
                rcases x.2 with hlt | h0
                · rw [hx1] at hlt; dsimp [d0] at hlt; omega
                · exact h0
              have hx_eq : x = p0 := Subtype.ext (Prod.ext hx1 hx0)
              rw [hx_eq]
              exact ⟨⟨(d0, 0), Or.inl (by dsimp [d0]; omega)⟩, htoF_p0 0⟩
            · by_cases hx2 : x.1.1 = d0.reverse
              · have hx0 : x.1.2 = 0 := by
                  rcases x.2 with hlt | h0
                  · rw [hx2] at hlt; omega
                  · exact h0
                have hx_eq : x = p0r := Subtype.ext (Prod.ext hx2 hx0)
                rw [hx_eq]
                exact ⟨⟨(d0.reverse, 2), Or.inl (by change d0.reverse.1.val < k + 1; omega)⟩,
                  htoF_p0r 2⟩
              · let q : Dom (k + 1) := ⟨x.1, by
                  rcases x.2 with hlt | h0
                  · exact Or.inl (by omega)
                  · exact Or.inr h0⟩
                obtain ⟨hp', hqeq⟩ := htoF_other q hx1 hx2
                exact ⟨q, hqeq⟩
      let e' : Dom (k + 1) ≃ Dart H2 := Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
      refine ⟨H2, rH2, e', hH2v.trans (hH1v.trans hHv), hH2decl, hrH2, ?_, ?_, ?_⟩
      · -- Vertex preservation
        intro p
        change (toF p).vertex = p.1.1.vertex
        by_cases h1 : p.1.1 = d0
        · rcases p with ⟨⟨d, j⟩, hp⟩; dsimp only at h1; subst h1
          rw [htoF_p0]
          fin_cases j
          · rw [hemb2_v, hemb1_v, hev]
          · rw [hemb2_v, hnf1_v, hev]
          · rw [hnf2_v, hnf1_v, hev]
        · by_cases h2 : p.1.1 = d0.reverse
          · rcases p with ⟨⟨d, j⟩, hp⟩; dsimp only at h2; subst h2
            rw [htoF_p0r]
            fin_cases j
            · rw [hnt2_v, hnf1_rev, hnt1_v, hp0_rev, hev]
            · rw [hemb2_v, hnt1_v, hp0_rev, hev]
            · rw [hemb2_v, hemb1_v, hev]
          · obtain ⟨_, hpeq⟩ := htoF_other p h1 h2
            rw [hpeq, hemb2_v, hemb1_v, hev]
      · -- Reversal preservation
        intro p
        change (toF p).reverse = toF _
        by_cases h1 : p.1.1 = d0
        · rcases p with ⟨⟨d, j⟩, hp⟩; dsimp only at h1; subst h1
          have hlt : d0.1.val < k + 1 := by dsimp [d0]; omega
          simp only [hlt, ↓reduceIte]
          rw [htoF_p0, htoF_p0r]
          fin_cases j
          · rw [hemb2_rev, hemb1_rev, hp0_rev]; rfl
          · rw [hemb2_rev, hnf1_rev]; rfl
          · rw [hnf2_rev]; rfl
        · by_cases h2 : p.1.1 = d0.reverse
          · rcases p with ⟨⟨d, j⟩, hp⟩; dsimp only at h2; subst h2
            have hlt : d0.reverse.1.val < k + 1 := by omega
            simp only [hlt, ↓reduceIte, Dart.reverse_reverse]
            rw [htoF_p0r, htoF_p0]
            fin_cases j
            · change nt2.reverse = nf2; dsimp only [nt2, nf2]
              rw [← hnf2_rev, Dart.reverse_reverse]
            · change (emb2 nt1).reverse = emb2 nf1
              rw [hemb2_rev]; dsimp only [nt1, nf1]; rw [← hnf1_rev, Dart.reverse_reverse]
            · change (emb2 (emb1 (e p0r))).reverse = emb2 (emb1 (e p0))
              rw [hemb2_rev, hemb1_rev, ← hp0_rev, Dart.reverse_reverse]
          · obtain ⟨hp', hpeq⟩ := htoF_other p h1 h2
            have hne_k : p.1.1.1.val ≠ k := by
              intro heq
              have h1' : p.1.1.1 = ⟨k, hk⟩ := Fin.ext heq
              cases hb : p.1.1.2
              · exact h1 (Prod.ext h1' hb)
              · exact h2 (Prod.ext h1' hb)
            have hlt_iff : p.1.1.1.val < k + 1 ↔ p.1.1.1.val < k := by omega
            have hr1 : p.1.1.reverse ≠ d0 := fun he =>
              h2 (by rw [← he, Dart.reverse_reverse])
            have hr2 : p.1.1.reverse ≠ d0.reverse := fun he =>
              h1 ((Dart.reversal G).injective he)
            rw [hpeq, hemb2_rev, hemb1_rev, herev ⟨p.1, hp'⟩]
            obtain ⟨_, hreq⟩ := htoF_other
              ⟨(p.1.1.reverse, if p.1.1.1.val < k + 1 then Fin.rev p.1.2 else 0), by
                by_cases h : p.1.1.1.val < k + 1
                · exact Or.inl h
                · simp [h]⟩ hr1 hr2
            rw [hreq]
            congr 3; apply Subtype.ext; apply Prod.ext
            · rfl
            · simp only [hlt_iff]
      · -- Rotation preservation
        intro p
        change rH2.rotate (toF p) = toF _
        -- Helper: compute `toF ⟨(r.rotate x, 0), _⟩`!
        have htoF_next : ∀ x : Dart G,
            toF ⟨(x, 0), Or.inr rfl⟩ =
              if hx : x = d0.reverse then nt2
              else if hx0 : x = d0 then emb2 (emb1 (e p0))
              else emb2 (emb1 (e ⟨(x, 0), Or.inr rfl⟩)) := by
          intro x
          by_cases hx : x = d0.reverse
          · subst hx; rw [dite_eq_left rfl, htoF_p0r 0]
          · rw [dite_eq_right hx]
            by_cases hx0 : x = d0
            · subst hx0; rw [dite_eq_left rfl, htoF_p0 0]
            · rw [dite_eq_right hx0]
              obtain ⟨_, hq⟩ := htoF_other ⟨(x, 0), Or.inr rfl⟩ hx0 hx
              exact hq
        have hlt_k1 : d0.1.val < k + 1 := by dsimp [d0]; omega
        have hlt_k1r : d0.reverse.1.val < k + 1 := by omega
        by_cases h1 : p.1.1 = d0
        · rcases p with ⟨⟨d, j⟩, hp⟩; dsimp only at h1; subst h1
          rw [htoF_p0]
          fin_cases j
          · -- `(d0, 0) → (d0, 1)`
            have hne_nf1 : emb1 (e p0) ≠ nf1 := (hdisj1 (e p0)).1
            have hne_prev1 : emb1 (e p0) ≠ rH1.rotate.symm nf1.reverse := by
              rw [hprev_nf1, hprev_eq]
              intro he
              have := congrArg (fun q : Dom k => q.1.1.vertex) (e.injective (hemb1_inj he))
              have hvp : prevD.vertex = d0.reverse.vertex := by
                have h1' := r.vertex_rotate prevD
                rw [show r.rotate prevD = d0.reverse from r.rotate.apply_symm_apply _] at h1'
                exact h1'.symm
              exact hnl d0 (this.trans hvp)
            rw [hrot2_other _ hne_nf1 hne_prev1, hrot1_d]
            simpa [tripleStepNext, hlt_k1] using (htoF_p0 1).symm
          · -- `(d0, 1) → (d0, 2)`
            rw [hrot2_d]
            simpa [tripleStepNext, hlt_k1] using (htoF_p0 2).symm
          · -- `(d0, 2) → (r.rotate d0, 0)`
            rw [hrot2_nf, hrot1_nf]
            have hrot_d0 : rH.rotate (e p0) = e ⟨(r.rotate d0, 0), Or.inr rfl⟩ := by
              rw [herot p0]
              have hnk : ¬ d0.1.val < k := by dsimp [d0]; omega
              simp [tripleStepNext, p0, hnk]
            rw [hrot_d0]
            have hne_rev : r.rotate d0 ≠ d0.reverse := fun he =>
              hnl d0 ((r.vertex_rotate d0).symm.trans (congrArg Dart.vertex he))
            have hstep_eq : tripleStepNext r (k + 1) d0 2 = (r.rotate d0, 0) := by
              simp [tripleStepNext, hlt_k1]
            dsimp only
            refine Eq.trans (b := toF ⟨(r.rotate d0, 0), Or.inr rfl⟩) ?_
              (congrArg toF (Subtype.ext hstep_eq.symm))
            rw [htoF_next, dite_eq_right hne_rev]
            split_ifs with hself
            · congr 3; apply Subtype.ext; apply Prod.ext <;> [exact hself; rfl]
            · rfl
        · by_cases h2 : p.1.1 = d0.reverse
          · rcases p with ⟨⟨d, j⟩, hp⟩; dsimp only at h2; subst h2
            rw [htoF_p0r]
            fin_cases j
            · -- `(d0.reverse, 0) → (d0.reverse, 1)`
              rw [hrot2_nt, hnf1_rev]
              simpa [tripleStepNext, hlt_k1r] using (htoF_p0r 1).symm
            · -- `(d0.reverse, 1) → (d0.reverse, 2)`
              have hne_nf1 : nt1 ≠ nf1 := hne1.symm
              have hne_prev1 : nt1 ≠ rH1.rotate.symm nf1.reverse := by
                rw [hprev_nf1]; exact (hdisj1 _).2.symm
              rw [hrot2_other _ hne_nf1 hne_prev1, hrot1_nt, hp0_rev]
              simpa [tripleStepNext, hlt_k1r] using (htoF_p0r 2).symm
            · -- `(d0.reverse, 2) → (r.rotate d0.reverse, 0)`
              have hne_nf1 : emb1 (e p0r) ≠ nf1 := (hdisj1 (e p0r)).1
              by_cases hself : r.rotate d0.reverse = d0.reverse
              · -- Unary vertex at `d0.reverse.vertex`: `p0r = pPrev`!
                have hprevD_eq : prevD = d0.reverse := by
                  apply r.rotate.injective; rw [r.rotate.apply_symm_apply, hself]
                have hpPrev_eq : pPrev = p0r := by
                  apply Subtype.ext; apply Prod.ext
                  · exact hprevD_eq
                  · have hnk : ¬ prevD.1.val < k := by rw [hprevD_eq]; omega
                    simp [pPrev, p0r, hnk]
                have hhit : emb1 (e p0r) = rH1.rotate.symm nf1.reverse := by
                  rw [hprev_nf1, hprev_eq, hpPrev_eq]
                rw [hhit, hrot2_prev]
                have hstep_eq : tripleStepNext r (k + 1) d0.reverse 2 = (d0.reverse, 0) := by
                  simp [tripleStepNext, hlt_k1r, hself]
                dsimp only
                refine Eq.trans (b := toF ⟨(d0.reverse, 0), Or.inr rfl⟩) ?_
                  (congrArg toF (Subtype.ext hstep_eq.symm))
                exact (htoF_p0r 0).symm
              · have hne_prev1 : emb1 (e p0r) ≠ rH1.rotate.symm nf1.reverse := by
                  rw [hprev_nf1, hprev_eq]
                  intro he
                  have h1' : d0.reverse = prevD :=
                    congrArg (fun q : Dom k => q.1.1) (e.injective (hemb1_inj he))
                  exact hself ((congrArg r.rotate h1').trans (r.rotate.apply_symm_apply d0.reverse))
                have hne_p0 : e p0r ≠ e p0 := fun he =>
                  hd0_ne_rev.symm (congrArg (fun q : Dom k => q.1.1) (e.injective he))
                have hne_pr0 : e p0r ≠ rH.rotate.symm (e p0).reverse := by
                  rw [hprev_eq]; intro he
                  have h1' : d0.reverse = prevD :=
                    congrArg (fun q : Dom k => q.1.1) (e.injective he)
                  exact hself ((congrArg r.rotate h1').trans (r.rotate.apply_symm_apply d0.reverse))
                rw [hrot2_other _ hne_nf1 hne_prev1, hrot1_other _ hne_p0 hne_pr0, herot p0r]
                have hnk : ¬ d0.reverse.1.val < k := by omega
                have hne_d0 : r.rotate d0.reverse ≠ d0 := fun he =>
                  hnl d0 ((congrArg Dart.vertex he).symm.trans (r.vertex_rotate d0.reverse))
                have hstep_eq :
                    tripleStepNext r (k + 1) d0.reverse 2 = (r.rotate d0.reverse, 0) := by
                  simp [tripleStepNext, hlt_k1r]
                dsimp only
                refine Eq.trans (b := toF ⟨(r.rotate d0.reverse, 0), Or.inr rfl⟩) ?_
                  (congrArg toF (Subtype.ext hstep_eq.symm))
                have hp0r_step : tripleStepNext r k p0r.1.1 p0r.1.2 = (r.rotate d0.reverse, 0) := by
                  simp [tripleStepNext, p0r, hnk]
                have hp0r_sub : (⟨tripleStepNext r k p0r.1.1 p0r.1.2, by
                    dsimp only [tripleStepNext]; split_ifs <;>
                      [exact Or.inl ‹_›; exact Or.inr rfl; exact Or.inr rfl]⟩ : Dom k) =
                    ⟨(r.rotate d0.reverse, 0), Or.inr rfl⟩ := Subtype.ext hp0r_step
                rw [hp0r_sub, htoF_next, dite_eq_right hself, dite_eq_right hne_d0]
          · -- General dart `p` with `p.1.1 ≠ d0` and `p.1.1 ≠ d0.reverse`.
            obtain ⟨hp', hpeq⟩ := htoF_other p h1 h2
            rw [hpeq]
            have hne_k : p.1.1.1.val ≠ k := by
              intro heq
              have h1' : p.1.1.1 = ⟨k, hk⟩ := Fin.ext heq
              cases hb : p.1.1.2
              · exact h1 (Prod.ext h1' hb)
              · exact h2 (Prod.ext h1' hb)
            have hlt_iff : p.1.1.1.val < k + 1 ↔ p.1.1.1.val < k := by omega
            have hstep_eq : tripleStepNext r (k + 1) p.1.1 p.1.2 =
                tripleStepNext r k p.1.1 p.1.2 := by
              simp only [tripleStepNext, hlt_iff]
            have hne_nf1 : emb1 (e ⟨p.1, hp'⟩) ≠ nf1 := (hdisj1 _).1
            by_cases hhit : (⟨p.1, hp'⟩ : Dom k) = pPrev
            · have hhit1 : emb1 (e ⟨p.1, hp'⟩) = rH1.rotate.symm nf1.reverse := by
                rw [hprev_nf1, hprev_eq, hhit]
              rw [hhit1, hrot2_prev]
              have hnext_p0r : tripleStepNext r k p.1.1 p.1.2 = (d0.reverse, 0) := by
                have h1' : e ⟨tripleStepNext r k p.1.1 p.1.2, by
                    dsimp only [tripleStepNext]; split_ifs with ha hb
                    · exact Or.inl ha
                    · exact Or.inr rfl
                    · exact Or.inr rfl⟩ = e p0r :=
                  (herot ⟨p.1, hp'⟩).symm.trans (by rw [hhit, hpPrev_rot])
                exact congrArg Subtype.val (e.injective h1')
              have hgoal : toF ⟨tripleStepNext r (k + 1) p.1.1 p.1.2, by
                  dsimp only [tripleStepNext]; split_ifs <;> [exact Or.inl ‹_›; exact Or.inr rfl;
                    exact Or.inr rfl]⟩ = toF ⟨(d0.reverse, 0), Or.inr rfl⟩ := by
                congr 1; exact Subtype.ext (hstep_eq.trans hnext_p0r)
              rw [hgoal, htoF_p0r 0]
            · have hne_prev1 : emb1 (e ⟨p.1, hp'⟩) ≠ rH1.rotate.symm nf1.reverse := by
                rw [hprev_nf1, hprev_eq]; intro he; exact hhit (e.injective (hemb1_inj he))
              have hne_p0 : e ⟨p.1, hp'⟩ ≠ e p0 := fun he =>
                h1 (congrArg (fun q : Dom k => q.1.1) (e.injective he))
              have hne_pr0 : e ⟨p.1, hp'⟩ ≠ rH.rotate.symm (e p0).reverse := by
                rw [hprev_eq]; intro he; exact hhit (e.injective he)
              rw [hrot2_other _ hne_nf1 hne_prev1, hrot1_other _ hne_p0 hne_pr0, herot ⟨p.1, hp'⟩]
              let q : Dom (k + 1) := ⟨tripleStepNext r (k + 1) p.1.1 p.1.2, by
                dsimp only [tripleStepNext]; split_ifs <;> [exact Or.inl ‹_›; exact Or.inr rfl;
                  exact Or.inr rfl]⟩
              by_cases hq1 : q.1.1 = d0
              · have hq2 : q.1.2 = 0 := by
                  have h' : q.1 = tripleStepNext r k p.1.1 p.1.2 := hstep_eq
                  dsimp only [tripleStepNext] at h'
                  split_ifs at h' with ha hb
                  · exfalso; have := congrArg Prod.fst h'; rw [hq1] at this; exact h1 this.symm
                  · exact (congrArg Prod.snd h')
                  · exact (congrArg Prod.snd h')
                have hqeq : q = ⟨(d0, 0), Or.inl hlt_k1⟩ := Subtype.ext (Prod.ext hq1 hq2)
                rw [show toF q = emb2 (emb1 (e p0)) from by rw [hqeq, htoF_p0 0]]
                congr 3; apply Subtype.ext
                exact (hstep_eq.symm.trans (Prod.ext hq1 hq2))
              · have hq2 : q.1.1 ≠ d0.reverse := by
                  intro he
                  have h' : q.1 = tripleStepNext r k p.1.1 p.1.2 := hstep_eq
                  dsimp only [tripleStepNext] at h'
                  split_ifs at h' with ha hb
                  · have := congrArg Prod.fst h'; rw [he] at this; exact h2 this.symm
                  · have hrot_eq : r.rotate p.1.1 = d0.reverse :=
                      (congrArg Prod.fst h').symm.trans he
                    have hp_eq : p.1.1 = prevD := by
                      apply r.rotate.injective; rw [hrot_eq, r.rotate.apply_symm_apply]
                    have hj_eq : p.1.2 = 2 := by omega
                    exact hhit (Subtype.ext (Prod.ext hp_eq (by simp [pPrev, hp_eq ▸ ha, hj_eq])))
                  · have hrot_eq : r.rotate p.1.1 = d0.reverse :=
                      (congrArg Prod.fst h').symm.trans he
                    have hp_eq : p.1.1 = prevD := by
                      apply r.rotate.injective; rw [hrot_eq, r.rotate.apply_symm_apply]
                    have hj_eq : p.1.2 = 0 := by
                      rcases hp' with hlt | h0
                      · exact absurd hlt ha
                      · exact h0
                    exact hhit (Subtype.ext (Prod.ext hp_eq (by simp [pPrev, hp_eq ▸ ha, hj_eq])))
                obtain ⟨_, hqeq⟩ := htoF_other q hq1 hq2
                rw [hqeq]; congr 3; exact Subtype.ext hstep_eq.symm
  obtain ⟨H, rH, eDom, hHv, hHdecl, hrH, hev, herev, herot⟩ := hmain G.edges.length le_rfl
  let eDomAll : Dart G × Fin 3 ≃ Dom G.edges.length :=
    { toFun := fun p => ⟨p, Or.inl p.1.1.isLt⟩
      invFun := fun p => p.1
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  let e := eDomAll.trans eDom
  refine ⟨H, rH, e, hHv, hHdecl, hrH, fun d j => hev _, fun d j => ?_, fun d => ?_, fun d => ?_,
    fun d => ?_⟩
  · simpa [e, eDomAll, d.1.isLt] using herev (eDomAll (d, j))
  · simpa [e, eDomAll, tripleStepNext, d.1.isLt] using herot (eDomAll (d, 0))
  · simpa [e, eDomAll, tripleStepNext, d.1.isLt] using herot (eDomAll (d, 1))
  · simpa [e, eDomAll, tripleStepNext, d.1.isLt] using herot (eDomAll (d, 2))

end Papers.arxiv_2509_11322

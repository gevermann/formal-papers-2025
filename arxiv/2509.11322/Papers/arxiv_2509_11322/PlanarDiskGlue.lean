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

public import Papers.arxiv_2509_11322.PlanarDiskGadget

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerFaces
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DisjointGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexJoinGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexMergeGenus
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Planar Disk Gluing and Triangular-Grid Outer-Face Rotation Systems

This module supplies the planar face-cycle surgery primitives needed to replace bounded-degree
vertices of a planar graph by planar disk gadgets (`Lemma lemma:bil`, `planar-circuit.tex:16-54`):

## Main definitions

* `IsFaceCycle`: a nonempty duplicate-free list `L` of darts forming a directed cycle of
  `r.faceNext`.

## Main results

* `addPendant_rotation`: attaching a fresh pendant edge `(d.vertex, w)` at a face dart `d`
  preserves `NumericalGenusZero` and splices the two new darts into the face cycle immediately
  before `d`.
* `insertEdge_faceCycle`: inserting a chord between two darts `h, k` of an `IsFaceCycle` preserves
  `NumericalGenusZero` and splits the face cycle into two explicit `IsFaceCycle`s.
* `deleteEdge_rotation`: deleting any indexed edge `i` preserves `NumericalGenusZero` and splices
  incident face cycles cleanly.
* `glueAlongFace_rotation`: gluing two genus-zero rotation systems along matching `k`-element
  subsequences of a face cycle (one forward, one reverse) preserves `NumericalGenusZero`.
* `triGrid_outerFace_rotation`: every `M × N` triangular grid (`M, N ≥ 2`) admits a genus-zero
  rotation system with an explicit outer face cycle visiting all `2M + 2N - 4` perimeter vertices.
-/

public section

namespace Papers.arxiv_2509_11322

open Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
open Cslib.Complexity.Graph.RotationCertificate Equiv

/-! ### 1. Face-Cycle Invariant `IsFaceCycle` -/

private lemma list_getElem_eq {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i] = L[j] := by
  subst h; rfl

/-- A nonempty duplicate-free list `L` of darts forming a complete directed cycle under
`r.faceNext`. -/
def IsFaceCycle {G : Graph} (r : RotationSystem G) (L : List (Dart G)) : Prop :=
  L ≠ [] ∧ L.Nodup ∧
    ∀ i : Fin L.length, r.faceNext L[i.val] = L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by
      have := i.isLt; omega))

lemma isFaceCycle_iff {G : Graph} (r : RotationSystem G) (L : List (Dart G)) :
    IsFaceCycle r L ↔
      L ≠ [] ∧ L.Nodup ∧
        ∀ i : Fin L.length, r.faceNext L[i.val] = L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by
          have := i.isLt; omega)) :=
  Iff.rfl

lemma isFaceCycle_sameCycle {G : Graph} {r : RotationSystem G} {L : List (Dart G)}
    (hL : IsFaceCycle r L) {a b : Dart G} (ha : a ∈ L) (hb : b ∈ L) :
    r.faceNext.SameCycle a b := by
  obtain ⟨hne, _, hstep⟩ := hL
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hpow : ∀ k : ℕ, (r.faceNext ^ k) L[i] = L[(i + k) % L.length]'(Nat.mod_lt _ (by omega)) := by
    intro k
    induction k with
    | zero => simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      have hidx : (i + k) % L.length < L.length := Nat.mod_lt _ (by omega)
      have hs := hstep ⟨(i + k) % L.length, hidx⟩
      rw [hs]
      congr 1
      rw [Nat.mod_add_mod, Nat.add_assoc]
  by_cases hij : i ≤ j
  · refine ⟨(j - i : ℕ), ?_⟩
    rw [zpow_natCast, hpow (j - i)]
    congr 1
    rw [Nat.add_sub_of_le hij, Nat.mod_eq_of_lt hj]
  · refine ⟨(L.length + j - i : ℕ), ?_⟩
    rw [zpow_natCast, hpow (L.length + j - i)]
    congr 1
    rw [show i + (L.length + j - i) = L.length + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj]

lemma isFaceCycle_mem_next {G : Graph} {r : RotationSystem G} {L : List (Dart G)}
    (hL : IsFaceCycle r L) {d : Dart G} (hd : d ∈ L) : r.faceNext d ∈ L := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  rw [hL.2.2 ⟨i, hi⟩]
  exact List.getElem_mem _

lemma isFaceCycle_map_equiv {G H : Graph} {r : RotationSystem G} {s : RotationSystem H}
    (e : Dart G ≃ Dart H) (he : ∀ d, s.faceNext (e d) = e (r.faceNext d))
    {L : List (Dart G)} (hL : IsFaceCycle r L) :
    IsFaceCycle s (L.map e) := by
  obtain ⟨hne, hnd, hstep⟩ := hL
  refine ⟨by simp [hne], hnd.map e.injective, fun i => ?_⟩
  have hi : i.val < L.length := by simpa using i.isLt
  have hmod : (i.val + 1) % (L.map e).length = (i.val + 1) % L.length := by simp
  rw [List.getElem_map, he, hstep ⟨i.val, hi⟩, List.getElem_map]
  congr 1
  exact list_getElem_eq _ _ hmod.symm

/-- Characterizing `IsFaceCycle` for a cons-list `a :: t` via the head, interior, and wrap-around
transitions. -/
lemma isFaceCycle_cons_iff {G : Graph} {r : RotationSystem G} (a : Dart G) (t : List (Dart G)) :
    IsFaceCycle r (a :: t) ↔
      (a :: t).Nodup ∧
      (t = [] → r.faceNext a = a) ∧
      (∀ (ht : t ≠ []),
        r.faceNext a = t[0]'(List.length_pos_iff.mpr ht) ∧
        (∀ i : ℕ, (hi : i + 1 < t.length) → r.faceNext t[i] = t[i + 1]) ∧
        r.faceNext (t.getLast ht) = a) := by
  constructor
  · rintro ⟨_, hnd, hstep⟩
    refine ⟨hnd, fun ht => ?_, fun ht => ?_⟩
    · subst ht; simpa using hstep ⟨0, by simp⟩
    · refine ⟨?_, fun i hi => ?_, ?_⟩
      · have h0 := hstep ⟨0, by simp⟩
        have hlen : 1 < (a :: t).length := by
          have := List.length_pos_iff.mpr ht; simp; omega
        exact h0.trans (list_getElem_eq _ hlen (Nat.mod_eq_of_lt hlen))
      · have h1 := hstep ⟨i + 1, by simp; omega⟩
        have hlt : i + 2 < (a :: t).length := by simp; omega
        have hmod : (i + 1 + 1) % (a :: t).length = i + 2 := Nat.mod_eq_of_lt hlt
        exact h1.trans (list_getElem_eq _ hlt hmod)
      · have hlast := hstep ⟨t.length, by simp⟩
        have hmod : (t.length + 1) % (a :: t).length = 0 := by
          rw [List.length_cons, Nat.mod_self]
        rw [List.getLast_eq_getElem]
        have heq : (a :: t)[t.length] = t[t.length - 1]'(by
            have := List.length_pos_iff.mpr ht; omega) := by
          cases t with
          | nil => exact absurd rfl ht
          | cons b t' => simp
        rw [← heq]
        exact hlast.trans (list_getElem_eq _ (by simp) hmod)
  · rintro ⟨hnd, hnil, hcons⟩
    refine ⟨List.cons_ne_nil a t, hnd, fun ⟨i, hi⟩ => ?_⟩
    cases t with
    | nil =>
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simpa using hnil rfl
    | cons b t' =>
      obtain ⟨h0, hmid, hlast⟩ := hcons (List.cons_ne_nil b t')
      by_cases hi0 : i = 0
      · subst hi0
        have hlt : 1 < (a :: b :: t').length := by simp
        exact h0.trans (list_getElem_eq hlt _ (Nat.mod_eq_of_lt hlt).symm)
      · by_cases hilast : i = t'.length + 1
        · subst hilast
          have hmod : (t'.length + 1 + 1) % (a :: b :: t').length = 0 := by
            simp [Nat.mod_self]
          rw [List.getLast_eq_getElem] at hlast
          have heq : (a :: b :: t')[t'.length + 1] = (b :: t')[(b :: t').length - 1] := rfl
          rw [heq, hlast]
          exact list_getElem_eq (L := a :: b :: t') (by simp) _ hmod.symm
        · have him : i - 1 + 1 < (b :: t').length := by simp at hi ⊢; omega
          have hlt : i + 1 < (a :: b :: t').length := by simp at hi ⊢; omega
          have hm := hmid (i - 1) him
          have h1 : (a :: b :: t')[i] = (b :: t')[i - 1]'(by omega) := by
            cases i with
            | zero => exact absurd rfl hi0
            | succ j => rfl
          have h2 : (a :: b :: t')[(i + 1) % (a :: b :: t').length]'(Nat.mod_lt _ (by simp)) =
              (b :: t')[i - 1 + 1]'him := by
            have hmod : (i + 1) % (a :: b :: t').length = i + 1 := Nat.mod_eq_of_lt hlt
            refine (list_getElem_eq _ hlt hmod).trans ?_
            cases i with
            | zero => exact absurd rfl hi0
            | succ j => rfl
          rw [h1, h2, hm]

/-! ### 2. Single Edge `K₂` and Pendant Addition -/

/-- The 2-vertex, 1-edge listed graph `K₂` on vertices `u, v` has a unique genus-zero rotation
system whose single face cycle is `[(0, false), (0, true)]`. -/
theorem k2_rotation (u v : ℕ) (huv : u ≠ v) :
    let K : Graph := ⟨[u, v], [(u, v)]⟩
    ∃ r : RotationSystem K,
      r.NumericalGenusZero ∧
      (∀ w ∈ K.incidenceVertices, w ∈ K.vertices) ∧
      IsFaceCycle r [(⟨0, by simp [K]⟩, false), (⟨0, by simp [K]⟩, true)] ∧
      Dart.vertex (G := K) (⟨0, by simp [K]⟩, false) = u ∧
      Dart.vertex (G := K) (⟨0, by simp [K]⟩, true) = v := by
  let K : Graph := ⟨[u, v], [(u, v)]⟩
  have hK_decl : ∀ w ∈ K.incidenceVertices, w ∈ K.vertices := by
    intro w hw; simpa [K, Graph.incidenceVertices] using hw
  have hv0f : Dart.vertex (G := K) (⟨0, by simp [K]⟩, false) = u := rfl
  have hv0t : Dart.vertex (G := K) (⟨0, by simp [K]⟩, true) = v := rfl
  let r : RotationSystem K :=
    { rotate := 1
      sameCycle_iff := by
        rintro ⟨⟨i, hi⟩, bi⟩ ⟨⟨j, hj⟩, bj⟩
        have hi0 : i = 0 := by simp [K] at hi; omega
        have hj0 : j = 0 := by simp [K] at hj; omega
        subst hi0; subst hj0
        simp only [Perm.sameCycle_one, Prod.mk.injEq, true_and]
        cases bi <;> cases bj
        · simp
        · exact ⟨fun h => Bool.noConfusion h, fun h => absurd h huv⟩
        · exact ⟨fun h => Bool.noConfusion h, fun h => absurd h huv.symm⟩
        · simp }
  have hr_fn : ∀ b : Bool, r.faceNext (⟨0, by simp [K]⟩, b) = (⟨0, by simp [K]⟩, !b) := by
    intro b; cases b <;> rfl
  have hfc : IsFaceCycle r [(⟨0, by simp [K]⟩, false), (⟨0, by simp [K]⟩, true)] := by
    rw [isFaceCycle_cons_iff]
    refine ⟨by simp, fun h => absurd h (List.cons_ne_nil _ _),
      fun _ => ⟨hr_fn false, fun i hi => by simp at hi, ?_⟩⟩
    simpa using hr_fn true
  have hr_genus : r.NumericalGenusZero := by
    rw [r.numericalGenusZero_iff_component_cards hK_decl]
    intro d
    rcases d with ⟨⟨i, hi⟩, bi⟩
    have hi0 : i = 0 := by simp [K] at hi; omega
    subst hi0
    have hV : (K.componentVertexSet (Dart.vertex (G := K) (⟨0, hi⟩, bi))).card = 2 := by
      have hset : K.componentVertexSet (Dart.vertex (G := K) (⟨0, hi⟩, bi)) = {u, v} := by
        ext x
        simp only [Graph.componentVertexSet, Finset.mem_filter, List.mem_toFinset,
          Finset.mem_insert, Finset.mem_singleton]
        have hu_sc : SameComponent K u v := sameComponent_reverse hK_decl (⟨0, hi⟩, false)
        constructor
        · intro hx; simpa [K] using hx.1
        · rintro (hx | hx)
          · refine ⟨by simp [K, hx], ?_⟩
            rw [hx]
            cases bi
            · exact SameComponent.refl (show u ∈ K.vertices by simp [K])
            · exact hu_sc.symm
          · refine ⟨by simp [K, hx], ?_⟩
            rw [hx]
            cases bi
            · exact hu_sc
            · exact SameComponent.refl (show v ∈ K.vertices by simp [K])
      rw [hset, Finset.card_pair huv]
    have hE : (K.componentEdgeSet (Dart.vertex (G := K) (⟨0, hi⟩, bi))).card = 1 := by
      have hset : K.componentEdgeSet (Dart.vertex (G := K) (⟨0, hi⟩, bi)) = {⟨0, hi⟩} := by
        ext ⟨j, hj⟩
        have hj0 : j = 0 := by simp [K] at hj; omega
        subst hj0
        simp only [Graph.componentEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        refine iff_of_true ?_ trivial
        have hu_sc : SameComponent K u v := sameComponent_reverse hK_decl (⟨0, hi⟩, false)
        cases bi
        · exact SameComponent.refl (show u ∈ K.vertices by simp [K])
        · exact hu_sc.symm
      rw [hset, Finset.card_singleton]
    have hF : (r.componentFaceIndices (Dart.vertex (G := K) (⟨0, hi⟩, bi))).card = 1 := by
      rw [card_componentFaceIndices, r.count_faceRepresentatives_eq_card_componentFace hK_decl]
      have hsub : Subsingleton (ComponentFace r (Dart.vertex (G := K) (⟨0, hi⟩, bi))) := by
        refine ⟨fun a b => ?_⟩
        rcases a with ⟨fa, _⟩; rcases b with ⟨fb, _⟩
        apply Subtype.ext
        obtain ⟨⟨⟨ia, hia⟩, ba⟩, rfl⟩ := Quotient.exists_rep fa
        obtain ⟨⟨⟨ib, hib⟩, bb⟩, rfl⟩ := Quotient.exists_rep fb
        have ha0 : ia = 0 := by simp [K] at hia; omega
        have hb0 : ib = 0 := by simp [K] at hib; omega
        subst ha0; subst hb0
        apply Quotient.sound
        change r.faceNext.SameCycle (⟨0, hia⟩, ba) (⟨0, hib⟩, bb)
        exact isFaceCycle_sameCycle hfc (by cases ba <;> simp) (by cases bb <;> simp)
      have hne : Nonempty (ComponentFace r (Dart.vertex (G := K) (⟨0, hi⟩, bi))) :=
        ⟨⟨Quotient.mk _ (⟨0, hi⟩, bi), (⟨0, hi⟩, bi),
          SameComponent.refl (vertex_mem hK_decl _), rfl⟩⟩
      exact Nat.card_unique
    omega
  exact ⟨r, hr_genus, hK_decl, hfc, hv0f, hv0t⟩

/-- Helper for splicing two disjoint face cycles when merging two corners `h, k` in different
components (`mergeVertices` after `disjointUnion`). -/
lemma isFaceCycle_merge_disjoint {G : Graph} (r : RotationSystem G)
    (h k : Dart G) (hk : h.vertex ≠ k.vertex)
    (Lh Lk : List (Dart G))
    (hLh : IsFaceCycle r (h :: Lh)) (hLk : IsFaceCycle r (k :: Lk))
    (hdisj : ∀ d, d ∈ h :: Lh → d ∉ k :: Lk) :
    IsFaceCycle (r.mergeVertices h k hk)
      ((h :: Lh ++ k :: Lk).map (mergeDartEquiv h k)) := by
  let e := mergeDartEquiv h k
  let s := r.mergeVertices h k hk
  let L := h :: Lh ++ k :: Lk
  have hndL : L.Nodup := by
    rw [List.nodup_append]
    exact ⟨hLh.2.1, hLk.2.1, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  have hne_hk : h ≠ k := fun heq => hk (congrArg Dart.vertex heq)
  -- Check `swap h k (r.faceNext d)` for every `d` in `L`!
  have hfn_step : ∀ i : Fin L.length,
      (swap h k * r.faceNext) L[i.val] = L[(i.val + 1) % L.length]'(Nat.mod_lt _ (by
        have := i.isLt; omega)) := by
    intro ⟨i, hi⟩
    have hlen : L.length = (h :: Lh).length + (k :: Lk).length := List.length_append
    by_cases h1 : i < (h :: Lh).length
    · have hget : L[i] = (h :: Lh)[i] := List.getElem_append_left h1
      rw [hget]
      change swap h k (r.faceNext (h :: Lh)[i]) = _
      rw [hLh.2.2 ⟨i, h1⟩]
      by_cases hlast : i + 1 = (h :: Lh).length
      · have hmod0 : (i + 1) % (h :: Lh).length = 0 := by rw [hlast, Nat.mod_self]
        have hget0 : (h :: Lh)[(i + 1) % (h :: Lh).length]'(Nat.mod_lt _ (by simp)) = h :=
          list_getElem_eq _ (Nat.zero_lt_succ _) hmod0
        rw [hget0, swap_apply_left]
        have hlen_pos : 0 < (k :: Lk).length := List.length_pos_iff.mpr (List.cons_ne_nil k Lk)
        have hmodL : (i + 1) % L.length = (h :: Lh).length := by
          rw [Nat.mod_eq_of_lt (by omega), hlast]
        have hgetk : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = k := by
          refine (list_getElem_eq _ (by omega : (h :: Lh).length < L.length) hmodL).trans ?_
          dsimp only [L]
          rw [List.getElem_append_right le_rfl]
          simp
        exact hgetk.symm
      · have hlt1 : i + 1 < (h :: Lh).length := by omega
        have hmod1 : (i + 1) % (h :: Lh).length = i + 1 := Nat.mod_eq_of_lt hlt1
        have hmodL : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        have hne_h : (h :: Lh)[i + 1] ≠ h := by
          intro heq
          have h0 : (h :: Lh)[0] = h := rfl
          have := (List.Nodup.getElem_inj_iff hLh.2.1).mp (heq.trans h0.symm)
          omega
        have hne_k : (h :: Lh)[i + 1] ≠ k := fun heq =>
          hdisj _ (List.getElem_mem hlt1) (heq ▸ List.mem_cons_self)
        simp only [hmod1]
        rw [swap_apply_of_ne_of_ne hne_h hne_k]
        symm
        simpa only [hmodL] using List.getElem_append_left (bs := k :: Lk) hlt1
    · have h2 : i - (h :: Lh).length < (k :: Lk).length := by omega
      have hget : L[i] = (k :: Lk)[i - (h :: Lh).length] :=
        List.getElem_append_right (by omega)
      rw [hget]
      change swap h k (r.faceNext (k :: Lk)[i - (h :: Lh).length]) = _
      rw [hLk.2.2 ⟨i - (h :: Lh).length, h2⟩]
      by_cases hlast : i - (h :: Lh).length + 1 = (k :: Lk).length
      · have hmod0 : (i - (h :: Lh).length + 1) % (k :: Lk).length = 0 := by
          rw [hlast, Nat.mod_self]
        have hget0 : (k :: Lk)[(i - (h :: Lh).length + 1) % (k :: Lk).length]'(Nat.mod_lt _
            (by simp)) = k := list_getElem_eq _ (by simp) hmod0
        rw [hget0, swap_apply_right]
        have hmodL : (i + 1) % L.length = 0 := by
          rw [show i + 1 = L.length by omega, Nat.mod_self]
        have hgeth : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = h :=
          list_getElem_eq _ (by simp [L]) hmodL
        exact hgeth.symm
      · have hlt2 : i - (h :: Lh).length + 1 < (k :: Lk).length := by omega
        have hmod2 : (i - (h :: Lh).length + 1) % (k :: Lk).length = i - (h :: Lh).length + 1 :=
          Nat.mod_eq_of_lt hlt2
        have hmodL : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        have hne_k : (k :: Lk)[i - (h :: Lh).length + 1] ≠ k := by
          intro heq
          have h0 : (k :: Lk)[0] = k := rfl
          have := (List.Nodup.getElem_inj_iff hLk.2.1).mp (heq.trans h0.symm)
          omega
        have hne_h : (k :: Lk)[i - (h :: Lh).length + 1] ≠ h := fun heq =>
          hdisj h List.mem_cons_self (heq ▸ List.getElem_mem hlt2)
        simp only [hmod2]
        rw [swap_apply_of_ne_of_ne hne_h hne_k]
        have hidx : i + 1 - (h :: Lh).length = i - (h :: Lh).length + 1 := by omega
        symm
        simpa only [hmodL, hidx] using
          List.getElem_append_right (as := h :: Lh) (bs := k :: Lk) (i := i + 1) (by omega)
  refine ⟨by simp, hndL.map e.injective, fun i => ?_⟩
  have hi : i.val < L.length := by simpa [L] using i.isLt
  have hmod : (i.val + 1) % (L.map e).length = (i.val + 1) % L.length := by simp
  rw [List.getElem_map, r.faceNext_mergeVertices h k hk, hfn_step ⟨i.val, hi⟩, List.getElem_map]
  congr 1
  exact list_getElem_eq _ _ hmod.symm

/-- Helper for splitting a single face cycle when merging two cofacial distinct-vertex corners
`h, k` (`mergeVertices` inside one component). -/
lemma isFaceCycle_merge_sameFace {G : Graph} (r : RotationSystem G)
    (h k : Dart G) (hk : h.vertex ≠ k.vertex)
    (A B : List (Dart G))
    (hL : IsFaceCycle r (h :: A ++ k :: B)) :
    IsFaceCycle (r.mergeVertices h k hk) ((h :: A).map (mergeDartEquiv h k)) ∧
    IsFaceCycle (r.mergeVertices h k hk) ((k :: B).map (mergeDartEquiv h k)) := by
  let e := mergeDartEquiv h k
  let L := h :: A ++ k :: B
  have hndL : L.Nodup := hL.2.1
  rw [List.nodup_append] at hndL
  obtain ⟨hndA, hndB, hdisj⟩ := hndL
  have hlen : L.length = (h :: A).length + (k :: B).length := List.length_append
  have hfnA : ∀ i : Fin (h :: A).length,
      (swap h k * r.faceNext) (h :: A)[i.val] =
        (h :: A)[(i.val + 1) % (h :: A).length]'(Nat.mod_lt _ (by simp)) := by
    intro ⟨i, hi⟩
    have hiL : i < L.length := by omega
    have hget : L[i] = (h :: A)[i] := List.getElem_append_left hi
    change swap h k (r.faceNext (h :: A)[i]) = _
    rw [← hget, hL.2.2 ⟨i, hiL⟩]
    by_cases hlast : i + 1 = (h :: A).length
    · have hlenB : 0 < (k :: B).length := List.length_pos_iff.mpr (List.cons_ne_nil k B)
      have hmodL : (i + 1) % L.length = (h :: A).length := by
        rw [Nat.mod_eq_of_lt (by omega), hlast]
      have hgetk : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = k := by
        refine (list_getElem_eq _ (by omega : (h :: A).length < L.length) hmodL).trans ?_
        dsimp only [L]
        rw [List.getElem_append_right le_rfl]; simp
      rw [hgetk, swap_apply_right]
      have hmod0 : (i + 1) % (h :: A).length = 0 := by rw [hlast, Nat.mod_self]
      symm; exact list_getElem_eq _ (by simp) hmod0
    · have hlt1 : i + 1 < (h :: A).length := by omega
      have hmod1 : (i + 1) % (h :: A).length = i + 1 := Nat.mod_eq_of_lt hlt1
      have hmodL : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      have hget1 : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = (h :: A)[i + 1] := by
        simpa only [hmodL] using List.getElem_append_left (bs := k :: B) hlt1
      rw [hget1]
      have hne_h : (h :: A)[i + 1] ≠ h := by
        intro heq
        have h0 : (h :: A)[0] = h := rfl
        have := (List.Nodup.getElem_inj_iff hndA).mp (heq.trans h0.symm)
        omega
      have hne_k : (h :: A)[i + 1] ≠ k := fun heq =>
        hdisj _ (List.getElem_mem hlt1) k List.mem_cons_self heq
      rw [swap_apply_of_ne_of_ne hne_h hne_k]
      symm; exact list_getElem_eq _ _ hmod1
  have hfnB : ∀ i : Fin (k :: B).length,
      (swap h k * r.faceNext) (k :: B)[i.val] =
        (k :: B)[(i.val + 1) % (k :: B).length]'(Nat.mod_lt _ (by simp)) := by
    intro ⟨i, hi⟩
    have hiL : (h :: A).length + i < L.length := by omega
    have hget : L[(h :: A).length + i] = (k :: B)[i] := by
      dsimp only [L]
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      exact list_getElem_eq _ _ (Nat.add_sub_cancel_left _ _)
    change swap h k (r.faceNext (k :: B)[i]) = _
    rw [← hget, hL.2.2 ⟨(h :: A).length + i, hiL⟩]
    by_cases hlast : i + 1 = (k :: B).length
    · have hmodL : ((h :: A).length + i + 1) % L.length = 0 := by
        rw [show (h :: A).length + i + 1 = L.length by omega, Nat.mod_self]
      have hgeth : L[((h :: A).length + i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = h :=
        list_getElem_eq _ (by simp [L]) hmodL
      rw [hgeth, swap_apply_left]
      have hmod0 : (i + 1) % (k :: B).length = 0 := by rw [hlast, Nat.mod_self]
      symm; exact list_getElem_eq _ (by simp) hmod0
    · have hlt1 : i + 1 < (k :: B).length := by omega
      have hmod1 : (i + 1) % (k :: B).length = i + 1 := Nat.mod_eq_of_lt hlt1
      have hmodL : ((h :: A).length + i + 1) % L.length = (h :: A).length + (i + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hget1 : L[((h :: A).length + i + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
          (k :: B)[i + 1] := by
        refine (list_getElem_eq (L := L) _ (by omega) hmodL).trans ?_
        dsimp only [L]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        exact list_getElem_eq _ _ (Nat.add_sub_cancel_left _ _)
      rw [hget1]
      have hne_k : (k :: B)[i + 1] ≠ k := by
        intro heq
        have h0 : (k :: B)[0] = k := rfl
        have := (List.Nodup.getElem_inj_iff hndB).mp (heq.trans h0.symm)
        omega
      have hne_h : (k :: B)[i + 1] ≠ h := fun heq =>
        hdisj h List.mem_cons_self _ (List.getElem_mem hlt1) heq.symm
      rw [swap_apply_of_ne_of_ne hne_h hne_k]
      symm; exact list_getElem_eq _ _ hmod1
  refine ⟨⟨by simp, hndA.map e.injective, fun i => ?_⟩,
    ⟨by simp, hndB.map e.injective, fun i => ?_⟩⟩
  · have hi : i.val < (h :: A).length := by simpa using i.isLt
    have hmod : (i.val + 1) % ((h :: A).map e).length = (i.val + 1) % (h :: A).length := by simp
    rw [List.getElem_map, r.faceNext_mergeVertices h k hk, hfnA ⟨i.val, hi⟩, List.getElem_map]
    congr 1; exact list_getElem_eq _ _ hmod.symm
  · have hi : i.val < (k :: B).length := by simpa using i.isLt
    have hmod : (i.val + 1) % ((k :: B).map e).length = (i.val + 1) % (k :: B).length := by simp
    rw [List.getElem_map, r.faceNext_mergeVertices h k hk, hfnB ⟨i.val, hi⟩, List.getElem_map]
    congr 1; exact list_getElem_eq _ _ hmod.symm

/-- Attaching a fresh pendant edge `(d.vertex, w)` at a face dart `d` preserves
`NumericalGenusZero` and splices the two new darts `(new_vw, new_wv)` into `d`'s face cycle
immediately after `d`'s predecessor (equivalently, `d :: rest` becomes `d' :: rest' ++ [new_vw,
new_wv]`). -/
theorem addPendant_rotation {G : Graph} (r : RotationSystem G)
    (hG : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices) (hr : r.NumericalGenusZero)
    (d : Dart G) (rest : List (Dart G)) (hfc : IsFaceCycle r (d :: rest))
    (w : ℕ) (hw : w ∉ G.vertices) :
    ∃ (H : Graph) (rH : RotationSystem H) (e : Dart G ≃ {x : Dart H // x.1.val < G.edges.length})
      (d_vw d_wv : Dart H),
      H.edges.length = G.edges.length + 1 ∧
      (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
      rH.NumericalGenusZero ∧
      (∀ x : Dart G, (e x).val.vertex = x.vertex) ∧
      (∀ x : Dart G, (e x).val.reverse = (e x.reverse).val) ∧
      (∀ x : Dart G, x.vertex ≠ w) ∧
      d_vw.vertex = d.vertex ∧ d_wv.vertex = w ∧ d_vw.reverse = d_wv ∧
      (∀ u, u ∈ H.vertices ↔ u = w ∨ u ∈ G.vertices) ∧
      IsFaceCycle rH ((e d).val :: rest.map (fun x => (e x).val) ++ [d_vw, d_wv]) := by
  classical
  have hdv_ne_w : d.vertex ≠ w := fun h => hw (h ▸ vertex_mem hG d)
  let K : Graph := ⟨[d.vertex, w], [(d.vertex, w)]⟩
  obtain ⟨rK, hrK, hKdecl, hfcK, hvK0, hvK1⟩ := k2_rotation d.vertex w hdv_ne_w
  -- Build `U := G.disjointUnion K` and merge `inl d` with `inr (0, false)`.
  let U := G.disjointUnion K
  let rU := r.disjointUnion rK
  have hUdecl := endpoints_declared_disjointUnion G K hG hKdecl
  have hrU : rU.NumericalGenusZero := numericalGenusZero_disjointUnion r rK hG hKdecl hr hrK
  let eU := disjointDartEquiv G K
  let h0 : Dart U := eU (Sum.inl d)
  let k0 : Dart U := eU (Sum.inr (⟨0, by simp [K]⟩, false))
  have hh0_v : h0.vertex = 2 * d.vertex := vertex_disjointDartEquiv_inl G K d
  have hk0_v : k0.vertex = 2 * d.vertex + 1 := by
    rw [vertex_disjointDartEquiv_inr, hvK0]
  have hhk_ne : h0.vertex ≠ k0.vertex := by omega
  have hnot_sc : ¬ SameComponent U h0.vertex k0.vertex := by
    rw [sameComponent_disjointUnion_iff hG hKdecl]
    exact id
  let M := mergeGraph h0 k0
  let rM := rU.mergeVertices h0 k0 hhk_ne
  have hMdecl := mergeGraph_endpoints_declared h0 k0 hUdecl
  have hrM : rM.NumericalGenusZero :=
    numericalGenusZero_mergeVertices_of_not_sameComponent rU hUdecl hrU h0 k0 hhk_ne hnot_sc
  -- Face cycles in `rU`: `inl '' (d :: rest)` and `inr '' [0f, 0t]`, disjoint!
  have hfc_inl : IsFaceCycle rU ((d :: rest).map (fun x => eU (Sum.inl x))) := by
    obtain ⟨_, hnd, hstep⟩ := hfc
    refine ⟨by simp, hnd.map (fun a b h => Sum.inl.inj (eU.injective h)), fun i => ?_⟩
    have hi : i.val < (d :: rest).length := by simpa using i.isLt
    have hmod : (i.val + 1) % ((d :: rest).map (fun x => eU (Sum.inl x))).length =
        (i.val + 1) % (d :: rest).length := by simp
    rw [List.getElem_map, faceNext_disjointUnion]
    simp only [Sum.map_inl, hstep ⟨i.val, hi⟩, List.getElem_map]
    congr 2; exact list_getElem_eq _ _ hmod.symm
  have hfc_inr : IsFaceCycle rU ([eU (Sum.inr (⟨0, by simp [K]⟩, false)),
      eU (Sum.inr (⟨0, by simp [K]⟩, true))]) := by
    obtain ⟨_, _, hstep⟩ := hfcK
    refine ⟨by simp, by simp, fun i => ?_⟩
    rcases i with ⟨i, hi⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have h0 := hstep ⟨0, by simp⟩
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_cons, List.length_nil]
      rw [faceNext_disjointUnion]
      exact congrArg (fun x => eU (Sum.inr x)) h0
    · have h1 := hstep ⟨1, by simp⟩
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.length_cons,
        List.length_nil] at h1 ⊢
      rw [faceNext_disjointUnion]
      exact congrArg (fun x => eU (Sum.inr x)) h1
  have hfcM := isFaceCycle_merge_disjoint rU h0 k0 hhk_ne
    (rest.map (fun x => eU (Sum.inl x))) [eU (Sum.inr (⟨0, by simp [K]⟩, true))]
    hfc_inl hfc_inr (by
      intro x hx1 hx2
      simp only [List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hx1 hx2
      rcases hx1 with rfl | ⟨_, _, rfl⟩ <;> rcases hx2 with h | h
      · exact Sum.inl_ne_inr (eU.injective h)
      · exact Sum.inl_ne_inr (eU.injective h)
      · exact Sum.inl_ne_inr (eU.injective h)
      · exact Sum.inl_ne_inr (eU.injective h))
  -- Relabel `M` back to original vertex names (`2 * u ↦ u` for `u ∈ G`, `2 * w + 1 ↦ w`)!
  let unlabel (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else w
  have hunlabel_even (u : ℕ) : unlabel (2 * u) = u := by simp [unlabel]
  have hunlabel_odd (u : ℕ) : unlabel (2 * u + 1) = w := by simp [unlabel]
  let H : Graph := ⟨w :: G.vertices, G.edges ++ [(d.vertex, w)]⟩
  have hHlen : H.edges.length = G.edges.length + 1 := by simp [H]
  have hMlen : M.edges.length = G.edges.length + 1 := by
    simp [M, mergeGraph, Graph.relabel, U, Graph.disjointUnion, K]
  let ψ : Dart M ≃ Dart H :=
    (finCongr (hMlen.trans hHlen.symm)).prodCongr (Equiv.refl Bool)
  have hψ_inl : ∀ z : Dart G,
      (ψ (mergeDartEquiv h0 k0 (eU (Sum.inl z)))).1.val = z.1.val ∧
      (ψ (mergeDartEquiv h0 k0 (eU (Sum.inl z)))).2 = z.2 := by
    rintro ⟨j, s⟩
    refine ⟨?_, rfl⟩
    change (finSumFinEquiv (Sum.inl j : Fin G.edges.length ⊕ Fin K.edges.length)).val = j.val
    simp
  have hψ_inr : ∀ (hi : 0 < K.edges.length) (s : Bool),
      (ψ (mergeDartEquiv h0 k0 (eU (Sum.inr (⟨0, hi⟩, s))))).1.val = G.edges.length ∧
      (ψ (mergeDartEquiv h0 k0 (eU (Sum.inr (⟨0, hi⟩, s))))).2 = s := by
    intro hi s
    refine ⟨?_, rfl⟩
    change (finSumFinEquiv (Sum.inr ⟨0, hi⟩ : Fin G.edges.length ⊕ Fin K.edges.length)).val =
      G.edges.length
    simp
  have hM_vert : ∀ x : Dart M, unlabel x.vertex = (ψ x).vertex := by
    intro x
    obtain ⟨y, rfl⟩ := (mergeDartEquiv h0 k0).surjective x
    obtain ⟨z | z, rfl⟩ := eU.surjective y
    · rcases z with ⟨j, s⟩
      have hvM : (mergeDartEquiv h0 k0 (eU (Sum.inl (j, s)))).vertex = 2 * Dart.vertex (j, s) := by
        rw [vertex_mergeDartEquiv, Function.update_of_ne]
        · exact vertex_disjointDartEquiv_inl G K (j, s)
        · rw [vertex_disjointDartEquiv_inl, hk0_v]; omega
      rw [hvM, hunlabel_even]
      have ⟨hidx, hside⟩ := hψ_inl (j, s)
      rcases hψ : ψ (mergeDartEquiv h0 k0 (eU (Sum.inl (j, s)))) with ⟨j', s'⟩
      rw [hψ] at hidx hside
      dsimp only at hidx hside
      subst hside
      have hjlt : j'.val < G.edges.length := hidx ▸ j.isLt
      have hget : H.edges[j'.val] = G.edges[j.val] := by
        dsimp only [H]
        rw [List.getElem_append_left hjlt]
        exact list_getElem_eq _ _ hidx
      cases s'
      · rw [dart_vertex_false j', hget, ← dart_vertex_false j]
      · rw [dart_vertex_true j', hget, ← dart_vertex_true j]
    · rcases z with ⟨⟨i, hi⟩, s⟩
      have hi0 : i = 0 := by simp [K] at hi; omega
      subst hi0
      have ⟨hidx, hside⟩ := hψ_inr hi s
      rcases hψ : ψ (mergeDartEquiv h0 k0 (eU (Sum.inr (⟨0, hi⟩, s)))) with ⟨j', s'⟩
      rw [hψ] at hidx hside
      dsimp only at hidx hside
      subst hside
      have hget : H.edges[j'.val] = (d.vertex, w) := by
        dsimp only [H]
        rw [List.getElem_append_right (by omega)]
        simp [hidx]
      cases s'
      · have hvM :
            (mergeDartEquiv h0 k0 (eU (Sum.inr (⟨0, hi⟩, false)))).vertex = 2 * d.vertex := by
          rw [vertex_mergeDartEquiv, vertex_disjointDartEquiv_inr, hvK0, ← hk0_v,
            Function.update_self, hh0_v]
        rw [hvM, hunlabel_even, dart_vertex_false j', hget]
      · have hvM :
            (mergeDartEquiv h0 k0 (eU (Sum.inr (⟨0, hi⟩, true)))).vertex = 2 * w + 1 := by
          rw [vertex_mergeDartEquiv, Function.update_of_ne]
          · change (eU (Sum.inr (⟨0, hi⟩, true))).vertex = 2 * w + 1
            rw [vertex_disjointDartEquiv_inr, hvK1]
          · rw [vertex_disjointDartEquiv_inr, hvK1, hk0_v]; omega
        rw [hvM, hunlabel_odd, dart_vertex_true j', hget]
  have hM_inj :
      ∀ x₁ x₂ : Dart M, unlabel x₁.vertex = unlabel x₂.vertex → x₁.vertex = x₂.vertex := by
    intro x₁ x₂ h
    have hv_cases : ∀ x : Dart M,
        (∃ u ∈ G.vertices, x.vertex = 2 * u) ∨ x.vertex = 2 * w + 1 := by
      intro x
      obtain ⟨y, rfl⟩ := (mergeDartEquiv h0 k0).surjective x
      obtain ⟨z | z, rfl⟩ := eU.surjective y
      · left
        refine ⟨z.vertex, vertex_mem hG z, ?_⟩
        rw [vertex_mergeDartEquiv, Function.update_of_ne]
        · exact vertex_disjointDartEquiv_inl G K z
        · rw [vertex_disjointDartEquiv_inl, hk0_v]; omega
      · rcases z with ⟨⟨i, hi⟩, s⟩
        have hi0 : i = 0 := by simp [K] at hi; omega
        subst hi0
        cases s
        · left
          refine ⟨d.vertex, vertex_mem hG d, ?_⟩
          rw [vertex_mergeDartEquiv, vertex_disjointDartEquiv_inr, hvK0, ← hk0_v,
            Function.update_self, hh0_v]
        · right
          rw [vertex_mergeDartEquiv, Function.update_of_ne]
          · change (eU (Sum.inr (⟨0, hi⟩, true))).vertex = 2 * w + 1
            rw [vertex_disjointDartEquiv_inr, hvK1]
          · rw [vertex_disjointDartEquiv_inr, hvK1, hk0_v]; omega
    rcases hv_cases x₁ with ⟨u₁, hu₁, h1⟩ | h1 <;> rcases hv_cases x₂ with ⟨u₂, hu₂, h2⟩ | h2
    · rw [h1, h2, hunlabel_even, hunlabel_even] at h; rw [h1, h2, h]
    · rw [h1, h2, hunlabel_even, hunlabel_odd] at h; exact absurd (h ▸ hu₁) hw
    · rw [h1, h2, hunlabel_odd, hunlabel_even] at h; exact absurd (h.symm ▸ hu₂) hw
    · rw [h1, h2]
  have hψ_vert : ∀ a b : Dart M, (ψ a).vertex = (ψ b).vertex ↔ a.vertex = b.vertex := by
    intro a b
    rw [← hM_vert a, ← hM_vert b]
    exact ⟨hM_inj a b, congrArg unlabel⟩
  have hψ_rev : ∀ a : Dart M, ψ a.reverse = (ψ a).reverse := by
    rintro ⟨i, s⟩; cases s <;> rfl
  have hHdecl : ∀ u ∈ H.incidenceVertices, u ∈ H.vertices := by
    intro u hu
    simp only [H, Graph.incidenceVertices, List.flatMap_append, List.mem_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
    rcases hu with h1 | (rfl | rfl)
    · right; exact hG u h1
    · right; exact vertex_mem hG d
    · left; rfl
  let rH := rM.transport ψ hψ_vert
  have hrH : rH.NumericalGenusZero :=
    rM.numericalGenusZero_transport ψ hψ_vert hψ_rev hMdecl hHdecl hrM
  have hfn_ψ : ∀ a : Dart M, rH.faceNext (ψ a) = ψ (rM.faceNext a) := by
    intro a
    apply rH.rotate.injective
    change rH.rotate (rH.rotate.symm (ψ a).reverse) = rH.rotate (ψ (rM.rotate.symm a.reverse))
    rw [Equiv.apply_symm_apply]
    change (ψ a).reverse = ψ (rM.rotate (ψ.symm (ψ (rM.rotate.symm a.reverse))))
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, hψ_rev]
  let eG : Dart G ≃ {x : Dart H // x.1.val < G.edges.length} :=
    { toFun := fun x => ⟨ψ (mergeDartEquiv h0 k0 (eU (Sum.inl x))),
        (hψ_inl x).1 ▸ x.1.isLt⟩
      invFun := fun x => (⟨x.val.1.val, x.property⟩, x.val.2)
      left_inv := fun ⟨j, s⟩ => Prod.ext (Fin.ext (hψ_inl (j, s)).1) (hψ_inl (j, s)).2
      right_inv := fun ⟨⟨⟨j, hj⟩, s⟩, hlt⟩ =>
        Subtype.ext (Prod.ext (Fin.ext (hψ_inl (⟨j, hlt⟩, s)).1) (hψ_inl (⟨j, hlt⟩, s)).2) }
  let d_vw : Dart H := ψ (mergeDartEquiv h0 k0 (eU (Sum.inr (⟨0, by simp [K]⟩, false))))
  let d_wv : Dart H := ψ (mergeDartEquiv h0 k0 (eU (Sum.inr (⟨0, by simp [K]⟩, true))))
  have hfcH := isFaceCycle_map_equiv ψ hfn_ψ hfcM
  refine ⟨H, rH, eG, d_vw, d_wv, hHlen, hHdecl, hrH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change (ψ (mergeDartEquiv h0 k0 (eU (Sum.inl x)))).vertex = x.vertex
    rw [← hM_vert]
    rw [vertex_mergeDartEquiv, Function.update_of_ne]
    · change unlabel (eU (Sum.inl x)).vertex = x.vertex
      rw [vertex_disjointDartEquiv_inl, hunlabel_even]
    · rw [vertex_disjointDartEquiv_inl, hk0_v]; omega
  · intro x; rcases x with ⟨j, s⟩; cases s <;> rfl
  · intro x h; exact hw (h ▸ vertex_mem hG x)
  · rw [← hM_vert]
    change unlabel (mergeDartEquiv h0 k0 (eU (Sum.inr (⟨0, by simp [K]⟩, false)))).vertex = d.vertex
    rw [vertex_mergeDartEquiv, vertex_disjointDartEquiv_inr, hvK0, ← hk0_v, Function.update_self,
      hh0_v, hunlabel_even]
  · rw [← hM_vert]
    change unlabel (mergeDartEquiv h0 k0 (eU (Sum.inr (⟨0, by simp [K]⟩, true)))).vertex = w
    rw [vertex_mergeDartEquiv, Function.update_of_ne]
    · change unlabel (eU (Sum.inr (⟨0, by simp [K]⟩, true))).vertex = w
      rw [vertex_disjointDartEquiv_inr, hvK1, hunlabel_odd]
    · rw [vertex_disjointDartEquiv_inr, hvK1, hk0_v]; omega
  · dsimp only [d_vw, d_wv]
    rw [← hψ_rev, ← mergeDartEquiv_reverse]
    rfl
  · intro u; simp [H]
  · simpa [eG, d_vw, d_wv, h0, k0, List.map_map, Function.comp_def] using hfcH

/-! ### 3. Chord Insertion Face-Cycle Splitting -/

/-- Inserting a chord between two distinct darts `h, k` on the same face cycle `h :: A ++ k :: B`
preserves `NumericalGenusZero` and splits the face cycle into two explicit cycles:
`new_hk :: k :: B` and `new_kh :: h :: A`. -/
theorem insertEdge_faceCycle {G : Graph} (r : RotationSystem G)
    (hG : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices) (hr : r.NumericalGenusZero)
    (h k : Dart G) (A B : List (Dart G))
    (hfc : IsFaceCycle r (h :: A ++ k :: B)) :
    let H := cornerGraph h k
    let rH := r.insertEdge h k
    let emb : Dart G → Dart H := fun d => (cornerDartEquiv h k).symm (some (some d))
    let d_hk : Dart H := newCornerDart h k false
    let d_kh : Dart H := newCornerDart h k true
    rH.NumericalGenusZero ∧
    (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
    IsFaceCycle rH (d_hk :: emb k :: B.map emb) ∧
    IsFaceCycle rH (d_kh :: emb h :: A.map emb) := by
  let H := cornerGraph h k
  let rH := r.insertEdge h k
  let e := cornerDartEquiv h k
  let emb : Dart G → Dart H := fun d => e.symm (some (some d))
  let d_hk : Dart H := newCornerDart h k false
  let d_kh : Dart H := newCornerDart h k true
  have hcof : r.faceNext.SameCycle h k :=
    isFaceCycle_sameCycle hfc List.mem_cons_self
      (List.mem_append_right _ List.mem_cons_self)
  have hrH : rH.NumericalGenusZero := r.numericalGenusZero_insertEdge hG hr h k hcof
  have hHdecl := cornerGraph_endpoints_declared h k hG
  have hndL := hfc.2.1
  rw [List.nodup_append] at hndL
  obtain ⟨hndA, hndB, hdisj⟩ := hndL
  have hne_hk : h ≠ k := fun heq => hdisj h List.mem_cons_self k List.mem_cons_self heq
  let sp := Equiv.Perm.CycleSurgery.splice r.faceNext h k
  have hsp_conj : ∀ z : Option (Option (Dart G)), rH.faceNext (e.symm z) = e.symm (sp z) := by
    intro z
    have h1 := congrArg (fun p => p z) (r.faceNext_insertEdge h k)
    simp only [Equiv.permCongr_apply] at h1
    exact e.injective (by simpa [sp, e] using h1)
  have hsp_sn : sp (some none) = some (some k) := by
    simp [sp, Equiv.Perm.CycleSurgery.splice, swap_apply_def]
  have hsp_n : sp none = some (some h) := by
    simp [sp, Equiv.Perm.CycleSurgery.splice, swap_apply_def, hne_hk]
  have hsp_old : ∀ d : Dart G, sp (some (some d)) =
      if r.faceNext d = h then some none
      else if r.faceNext d = k then none
      else some (some (r.faceNext d)) := by
    intro d
    have hpre : sp (some (some d)) =
        swap (some (some k)) none
          (swap (some (some h)) (some none) (some (some (r.faceNext d)))) := by
      change swap (some (some k)) none
        (swap (some (some h)) (some none)
          (Option.map (Option.map r.faceNext)
            (swap (some none) none (some (some d))))) = _
      have hsw : (swap (some none) none : Perm (Option (Option (Dart G)))) (some (some d)) =
          some (some d) := swap_apply_of_ne_of_ne (by simp) (by simp)
      rw [hsw]; rfl
    rw [hpre]
    by_cases h1 : r.faceNext d = h
    · rw [ite_eq_left h1, h1, swap_apply_left, swap_apply_of_ne_of_ne (by simp) (by simp)]
    · by_cases h2 : r.faceNext d = k
      · rw [ite_eq_right h1, ite_eq_left h2, h2]
        have hne1 : (some (some k) : Option (Option (Dart G))) ≠ some (some h) :=
          fun hc => hne_hk (Option.some.inj (Option.some.inj hc)).symm
        rw [swap_apply_of_ne_of_ne hne1 (by simp), swap_apply_left]
      · rw [ite_eq_right h1, ite_eq_right h2]
        have hne1 : (some (some (r.faceNext d)) : Option (Option (Dart G))) ≠ some (some h) :=
          fun hc => h1 (Option.some.inj (Option.some.inj hc))
        have hne2 : (some (some (r.faceNext d)) : Option (Option (Dart G))) ≠ some (some k) :=
          fun hc => h2 (Option.some.inj (Option.some.inj hc))
        rw [swap_apply_of_ne_of_ne hne1 (by simp), swap_apply_of_ne_of_ne hne2 (by simp)]
  let L := h :: A ++ k :: B
  have hlenL : L.length = (h :: A).length + (k :: B).length := List.length_append
  -- Build the two `Option (Option (Dart G))` lists and map through `e.symm`.
  let L1 : List (Option (Option (Dart G))) := some none :: (k :: B).map (fun d => some (some d))
  let L2 : List (Option (Option (Dart G))) := none :: (h :: A).map (fun d => some (some d))
  have hlenL1 : L1.length = (k :: B).length + 1 := by simp [L1]
  have hlenL2 : L2.length = (h :: A).length + 1 := by simp [L2]
  have hnd1 : L1.Nodup := by
    simp only [L1, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨(fun _ _ hc => by cases hc),
      hndB.map (fun _ _ hc => Option.some.inj (Option.some.inj hc))⟩
  have hnd2 : L2.Nodup := by
    simp only [L2, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨(fun _ _ hc => by cases hc),
      hndA.map (fun _ _ hc => Option.some.inj (Option.some.inj hc))⟩
  have hcyc1 : ∀ i : Fin L1.length,
      sp L1[i.val] = L1[(i.val + 1) % L1.length]'(Nat.mod_lt _ (by simp [L1])) := by
    intro ⟨i, hi⟩
    by_cases hi0 : i = 0
    · subst hi0
      have hlt : 1 < L1.length := by simp [L1]
      rw [show L1[0] = some none from rfl, hsp_sn]
      symm; exact (list_getElem_eq (L := L1) _ hlt (Nat.mod_eq_of_lt hlt)).trans rfl
    · have hj : i - 1 < (k :: B).length := by omega
      have hget : L1[i] = some (some (k :: B)[i - 1]) := by
        cases i with
        | zero => exact absurd rfl hi0
        | succ j => simp only [L1, List.getElem_cons_succ, List.getElem_map, Nat.add_sub_cancel]
      rw [hget, hsp_old]
      have hidxL : (h :: A).length + (i - 1) < L.length := by omega
      have hgetL : L[(h :: A).length + (i - 1)] = (k :: B)[i - 1] := by
        dsimp only [L]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        exact list_getElem_eq _ _ (Nat.add_sub_cancel_left _ _)
      rw [← hgetL, hfc.2.2 ⟨(h :: A).length + (i - 1), hidxL⟩]
      by_cases hlast : i = (k :: B).length
      · have hmodL : ((h :: A).length + (i - 1) + 1) % L.length = 0 := by
          rw [show (h :: A).length + (i - 1) + 1 = L.length by omega, Nat.mod_self]
        have hgeth :
            L[((h :: A).length + (i - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) = h :=
          list_getElem_eq (L := L) _ (by simp [L]) hmodL
        rw [hgeth, ite_eq_left rfl]
        have hmod0 : (i + 1) % L1.length = 0 := by
          rw [show i + 1 = L1.length by omega, Nat.mod_self]
        symm; exact list_getElem_eq (L := L1) _ (by simp [L1]) hmod0
      · have hj1 : i < (k :: B).length := by omega
        have hmodL : ((h :: A).length + (i - 1) + 1) % L.length = (h :: A).length + i := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hgetn : L[((h :: A).length + (i - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
            (k :: B)[i] := by
          refine (list_getElem_eq (L := L) _ (by omega) hmodL).trans ?_
          dsimp only [L]
          rw [List.getElem_append_right (Nat.le_add_right _ _)]
          exact list_getElem_eq _ _ (Nat.add_sub_cancel_left _ _)
        rw [hgetn]
        have hneh : (k :: B)[i] ≠ h := fun heq =>
          hdisj h List.mem_cons_self _ (List.getElem_mem hj1) heq.symm
        have hnek : (k :: B)[i] ≠ k := fun heq => by
          have h0 : (k :: B)[0] = k := rfl
          have := (List.Nodup.getElem_inj_iff hndB).mp (heq.trans h0.symm)
          omega
        rw [ite_eq_right hneh, ite_eq_right hnek]
        have hmod1 : (i + 1) % L1.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        symm
        refine (list_getElem_eq (L := L1) _ (by omega) hmod1).trans ?_
        change (List.map (fun d => some (some d)) (k :: B))[i]'(by simpa using hj1) =
          some (some (k :: B)[i])
        exact List.getElem_map _
  have hcyc2 : ∀ i : Fin L2.length,
      sp L2[i.val] = L2[(i.val + 1) % L2.length]'(Nat.mod_lt _ (by simp [L2])) := by
    intro ⟨i, hi⟩
    by_cases hi0 : i = 0
    · subst hi0
      have hlt : 1 < L2.length := by simp [L2]
      rw [show L2[0] = none from rfl, hsp_n]
      symm; exact (list_getElem_eq (L := L2) _ hlt (Nat.mod_eq_of_lt hlt)).trans rfl
    · have hj : i - 1 < (h :: A).length := by omega
      have hget : L2[i] = some (some (h :: A)[i - 1]) := by
        cases i with
        | zero => exact absurd rfl hi0
        | succ j => simp only [L2, List.getElem_cons_succ, List.getElem_map, Nat.add_sub_cancel]
      rw [hget, hsp_old]
      have hidxL : i - 1 < L.length := by omega
      have hgetL : L[i - 1] = (h :: A)[i - 1] := List.getElem_append_left hj
      rw [← hgetL, hfc.2.2 ⟨i - 1, hidxL⟩]
      by_cases hlast : i = (h :: A).length
      · have hlenB : 0 < (k :: B).length := List.length_pos_iff.mpr (List.cons_ne_nil k B)
        have hmodL : (i - 1 + 1) % L.length = (h :: A).length := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hgetk : L[(i - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = k := by
          refine (list_getElem_eq (L := L) _ (by omega) hmodL).trans ?_
          dsimp only [L]
          rw [List.getElem_append_right le_rfl]; simp
        rw [hgetk, ite_eq_right hne_hk.symm, ite_eq_left rfl]
        have hmod0 : (i + 1) % L2.length = 0 := by
          rw [show i + 1 = L2.length by omega, Nat.mod_self]
        symm; exact list_getElem_eq (L := L2) _ (by simp [L2]) hmod0
      · have hj1 : i < (h :: A).length := by omega
        have hmodL : (i - 1 + 1) % L.length = i := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hgetn : L[(i - 1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = (h :: A)[i] := by
          refine (list_getElem_eq (L := L) _ (by omega) hmodL).trans ?_
          exact List.getElem_append_left hj1
        rw [hgetn]
        have hneh : (h :: A)[i] ≠ h := fun heq => by
          have h0 : (h :: A)[0] = h := rfl
          have := (List.Nodup.getElem_inj_iff hndA).mp (heq.trans h0.symm)
          omega
        have hnek : (h :: A)[i] ≠ k := fun heq =>
          hdisj _ (List.getElem_mem hj1) k List.mem_cons_self heq
        rw [ite_eq_right hneh, ite_eq_right hnek]
        have hmod1 : (i + 1) % L2.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        symm
        refine (list_getElem_eq (L := L2) _ (by omega) hmod1).trans ?_
        change (List.map (fun d => some (some d)) (h :: A))[i]'(by simpa using hj1) =
          some (some (h :: A)[i])
        exact List.getElem_map _
  have hmap1 : L1.map e.symm = d_hk :: emb k :: B.map emb := by
    simp [L1, d_hk, newCornerDart, emb, e, List.map_map, Function.comp_def]
  have hmap2 : L2.map e.symm = d_kh :: emb h :: A.map emb := by
    simp [L2, d_kh, newCornerDart, emb, e, List.map_map, Function.comp_def]
  refine ⟨hrH, hHdecl, ?_, ?_⟩
  · rw [← hmap1]
    refine ⟨by simp [L1], hnd1.map e.symm.injective, fun i => ?_⟩
    have hi : i.val < L1.length := by simpa using i.isLt
    have hmod : (i.val + 1) % (L1.map e.symm).length = (i.val + 1) % L1.length := by simp
    rw [List.getElem_map, hsp_conj, hcyc1 ⟨i.val, hi⟩, List.getElem_map]
    congr 1; exact list_getElem_eq _ _ hmod.symm
  · rw [← hmap2]
    refine ⟨by simp [L2], hnd2.map e.symm.injective, fun i => ?_⟩
    have hi : i.val < L2.length := by simpa using i.isLt
    have hmod : (i.val + 1) % (L2.map e.symm).length = (i.val + 1) % L2.length := by simp
    rw [List.getElem_map, hsp_conj, hcyc2 ⟨i.val, hi⟩, List.getElem_map]
    congr 1; exact list_getElem_eq _ _ hmod.symm

/-! ### 4. Gluing Two Genus-Zero Rotation Systems Along a Face -/

/-- Recursive merging of `m` nested pairs `(g_0, h_0), ..., (g_{m-1}, h_{m-1})` that lie on a
single face cycle in nested order `g_0, ..., g_{m-1}, ..., h_{m-1}, ..., h_0`, identifying
`(h_i).vertex` with `(g_i).vertex` while preserving `NumericalGenusZero`. -/
private theorem merge_nested_pairs {G : Graph} (r : RotationSystem G)
    (hG : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices) (hr : r.NumericalGenusZero) :
    ∀ (m : ℕ) (g h : Fin m → Dart G) (pre mid post : List (Dart G))
      (segG segH : Fin m → List (Dart G)),
      -- The face cycle contains `g 0, segG 0, g 1, segG 1, ..., g (m-1), segG (m-1), mid,
      -- h (m-1), segH (m-1), ..., h 0, segH 0`!
      let bodyG : List (Dart G) :=
        (List.finRange m).flatMap fun i => g i :: segG i
      let bodyH : List (Dart G) :=
        ((List.finRange m).reverse).flatMap fun i => h i :: segH i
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
          else d.vertex) := by
  intro m
  induction m generalizing G r hG hr with
  | zero =>
    intro g h pre mid post segG segH bodyG bodyH _ _ _ _
    refine ⟨G, r, Equiv.refl _, hG, hr, fun _ => rfl, fun d => ?_⟩
    simp
  | succ m ih =>
    intro g h pre mid post segG segH bodyG bodyH hfc hgh hhh hdisj_gh
    dsimp only [bodyG, bodyH] at hfc
    -- Merge `(g 0, h 0)` first: they lie on the SAME face cycle, splitting off the outer arc
    -- `h 0 :: segH 0 ++ post ++ pre` and leaving the inner face cycle containing the remaining `m`
    -- nested pairs `(g 1, h 1), ..., (g m, h m)`!
    let bodyG_tail : List (Dart G) :=
      (List.finRange m).flatMap fun i => g i.succ :: segG i.succ
    let bodyH_tail : List (Dart G) :=
      ((List.finRange m).reverse).flatMap fun i => h i.succ :: segH i.succ
    have hbodyG_eq : ((List.finRange (m + 1)).flatMap fun i => g i :: segG i) =
        g 0 :: (segG 0 ++ bodyG_tail) := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      simp [bodyG_tail]
    have hbodyH_eq : (((List.finRange (m + 1)).reverse).flatMap fun i => h i :: segH i) =
        bodyH_tail ++ h 0 :: segH 0 := by
      rw [List.finRange_succ, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, ← List.map_reverse, List.flatMap_map]
    -- Rotate `hfc` so `g 0` is at the head!
    have hfc_rot : IsFaceCycle r
        (g 0 :: (segG 0 ++ bodyG_tail ++ mid ++ bodyH_tail) ++
          h 0 :: (segH 0 ++ post ++ pre)) := by
      have hlen_eq : (pre ++ ((List.finRange (m + 1)).flatMap fun i => g i :: segG i) ++ mid ++
            (((List.finRange (m + 1)).reverse).flatMap fun i => h i :: segH i) ++ post) =
          pre ++ (g 0 :: (segG 0 ++ bodyG_tail ++ mid ++ bodyH_tail) ++
            h 0 :: (segH 0 ++ post)) := by
        rw [hbodyG_eq, hbodyH_eq]
        simp only [List.append_assoc, List.cons_append]
      rw [hlen_eq] at hfc
      -- Rotate a cyclic list `pre ++ B` to `B ++ pre` preserves `IsFaceCycle`!
      have hrot_append : ∀ (X Y : List (Dart G)), IsFaceCycle r (X ++ Y) →
          IsFaceCycle r (Y ++ X) := by
        intro X Y ⟨hne, hnd, hstep⟩
        have hlen : (Y ++ X).length = (X ++ Y).length := by simp [Nat.add_comm]
        refine ⟨by intro h; apply hne; rw [List.append_eq_nil_iff] at h ⊢; exact h.symm,
          by rw [List.nodup_append] at hnd ⊢
             exact ⟨hnd.2.1, hnd.1, fun a ha b hb => Ne.symm (hnd.2.2 b hb a ha)⟩,
          fun ⟨i, hi⟩ => ?_⟩
        have hidx : (X.length + i) % (X ++ Y).length < (X ++ Y).length :=
          Nat.mod_lt _ (by omega)
        have hget : ∀ k : ℕ, (hk : k < (Y ++ X).length) →
            (Y ++ X)[k] = (X ++ Y)[(X.length + k) % (X ++ Y).length]'(Nat.mod_lt _ (by omega)) := by
          intro k hk
          by_cases hkY : k < Y.length
          · have hmod : (X.length + k) % (X ++ Y).length = X.length + k :=
              Nat.mod_eq_of_lt (by simp; omega)
            rw [List.getElem_append_left hkY]
            have h1 : Y[k] = (X ++ Y)[X.length + k]'(by simp; omega) := by
              rw [List.getElem_append_right (Nat.le_add_right _ _)]
              exact list_getElem_eq (L := Y) _ _ (Nat.add_sub_cancel_left _ _).symm
            exact h1.trans (list_getElem_eq (L := X ++ Y) _ _ hmod.symm)
          · have hmod : (X.length + k) % (X ++ Y).length = k - Y.length := by
              have h1 : X.length + k = (X ++ Y).length + (k - Y.length) := by simp at hk ⊢; omega
              rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by simp at hk ⊢; omega)]
            rw [List.getElem_append_right (by omega)]
            have h1 : X[k - Y.length]'(by simp at hk ⊢; omega) =
                (X ++ Y)[k - Y.length]'(by simp at hk ⊢; omega) :=
              (List.getElem_append_left (by simp at hk ⊢; omega)).symm
            exact h1.trans (list_getElem_eq (L := X ++ Y) _ _ hmod.symm)
        rw [hget i hi, hstep ⟨(X.length + i) % (X ++ Y).length, hidx⟩,
          hget ((i + 1) % (Y ++ X).length) (Nat.mod_lt _ (by omega))]
        congr 1
        rw [hlen, Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod]
      have h1 := hrot_append pre _ hfc
      simpa only [List.append_assoc, List.cons_append] using h1
    have hcof0 : r.faceNext.SameCycle (g 0) (h 0) :=
      isFaceCycle_sameCycle hfc_rot List.mem_cons_self
        (List.mem_append_right _ List.mem_cons_self)
    let e0 := mergeDartEquiv (g 0) (h 0)
    let G1 := mergeGraph (g 0) (h 0)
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
    have hv_e0_g : ∀ i : Fin m, (e0 (g i.succ)).vertex = (g i.succ).vertex := by
      intro i
      rw [vertex_mergeDartEquiv, Function.update_of_ne (hdisj_gh i.succ 0)]; rfl
    have hv_e0_h : ∀ i : Fin m, (e0 (h i.succ)).vertex = (h i.succ).vertex := by
      intro i
      rw [vertex_mergeDartEquiv, Function.update_of_ne (hhh i.succ 0 (Fin.succ_ne_zero i))]; rfl
    obtain ⟨H, rH, e1, hHdecl, hrH, he1_rev, he1_v⟩ :=
      ih r1 hG1 hr1 (fun i => e0 (g i.succ)) (fun i => e0 (h i.succ))
        (e0 (g 0) :: (segG 0).map e0) (mid.map e0) []
        (fun i => (segG i.succ).map e0) (fun i => (segH i.succ).map e0) hfc1'
        (fun i => by rw [hv_e0_g, hv_e0_h]; exact hgh i.succ)
        (fun i j hij => by rw [hv_e0_h, hv_e0_h]; exact hhh i.succ j.succ (by simpa using hij))
        (fun i j => by rw [hv_e0_g, hv_e0_h]; exact hdisj_gh i.succ j.succ)
    refine ⟨H, rH, e0.trans e1, hHdecl, hrH, fun d => by simp [he1_rev, e0], fun d => ?_⟩
    simp only [Equiv.trans_apply, he1_v]
    by_cases hd0 : d.vertex = (h 0).vertex
    · have hv1 : (e0 d).vertex = (g 0).vertex := by
        rw [vertex_mergeDartEquiv, hd0, Function.update_self]
      have hnex : ¬ ∃ i : Fin m, (e0 d).vertex = (e0 (h i.succ)).vertex := by
        rintro ⟨i, hi⟩
        rw [hv1, hv_e0_h] at hi
        exact hdisj_gh 0 i.succ hi
      have hex : ∃ i : Fin (m + 1), d.vertex = (h i).vertex := ⟨0, hd0⟩
      rw [dite_eq_right hnex, dite_eq_left hex, hv1]
      have hch : hex.choose = 0 := by
        by_contra hne
        exact hhh hex.choose 0 hne (hex.choose_spec.symm.trans hd0)
      rw [hch]
    · have hv1 : (e0 d).vertex = d.vertex := by
        rw [vertex_mergeDartEquiv, Function.update_of_ne hd0]; rfl
      by_cases hex' : ∃ i : Fin m, (e0 d).vertex = (e0 (h i.succ)).vertex
      · have hex : ∃ i : Fin (m + 1), d.vertex = (h i).vertex := by
          obtain ⟨i, hi⟩ := hex'
          exact ⟨i.succ, by rwa [hv1, hv_e0_h] at hi⟩
        rw [dite_eq_left hex', dite_eq_left hex, hv_e0_g]
        have hch : hex.choose = hex'.choose.succ := by
          by_contra hne
          have h1 : d.vertex = (h hex'.choose.succ).vertex := by
            let j := hex'.choose
            have hspec : (e0 d).vertex = (e0 (h j.succ)).vertex := hex'.choose_spec
            rw [hv1, hv_e0_h] at hspec
            exact hspec
          exact hhh hex.choose hex'.choose.succ hne (hex.choose_spec.symm.trans h1)
        rw [hch]
      · have hnex : ¬ ∃ i : Fin (m + 1), d.vertex = (h i).vertex := by
          rintro ⟨i, hi⟩
          cases i using Fin.cases with
          | zero => exact hd0 hi
          | succ j => exact hex' ⟨j, by rw [hv1, hv_e0_h]; exact hi⟩
        rw [dite_eq_right hex', dite_eq_right hnex, hv1]

/-- Gluing two genus-zero rotation systems `(G, r)` and `(H, s)` along `k ≥ 1` boundary corners
`g : Fin k → Dart G` (in cyclic order on a face of `r`) and `h : Fin k → Dart H` (in reverse cyclic
order on a face of `s`) preserves `NumericalGenusZero`, identifying `(h i).vertex` with
`(g i).vertex` and keeping all other vertices of `G` and `H` disjoint! -/
theorem glueAlongFace_rotation {G H : Graph} (r : RotationSystem G) (s : RotationSystem H)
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
        else 2 * d.vertex + 1) := by
  classical
  -- Step 1: `disjointUnion`, then merge `inl (g 0)` with `inr (h 0)` (different components!).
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
  -- Express `k = m + 1` where `m = k - 1`.
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hfcG_U : IsFaceCycle rU
      (g0 :: ((segG i0).map (fun d => eU (Sum.inl d)) ++
        ((List.finRange m).flatMap fun j =>
          eU (Sum.inl (g j.succ)) :: (segG j.succ).map (fun d => eU (Sum.inl d))))) := by
    have hflat : ((List.finRange (m + 1)).flatMap fun i => g i :: segG i) =
        g i0 :: (segG i0 ++ (List.finRange m).flatMap fun j => g j.succ :: segG j.succ) := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      simp [i0]
    rw [hflat] at hfcG
    obtain ⟨hne, hnd, hstep⟩ := hfcG
    let L := g i0 :: (segG i0 ++ (List.finRange m).flatMap fun j => g j.succ :: segG j.succ)
    have hLeq : L.map (fun d => eU (Sum.inl d)) =
        g0 :: ((segG i0).map (fun d => eU (Sum.inl d)) ++
          ((List.finRange m).flatMap fun j =>
            eU (Sum.inl (g j.succ)) :: (segG j.succ).map (fun d => eU (Sum.inl d)))) := by
      simp [L, g0, List.map_flatMap]
    rw [← hLeq]
    refine ⟨by simp [L], hnd.map (fun a b hab => Sum.inl.inj (eU.injective hab)), fun idx => ?_⟩
    have hi : idx.val < L.length := by simpa using idx.isLt
    have hmod : (idx.val + 1) % (L.map (fun d => eU (Sum.inl d))).length =
        (idx.val + 1) % L.length := by simp
    rw [List.getElem_map, faceNext_disjointUnion]
    simp only [Sum.map_inl, List.getElem_map]
    rw [hstep ⟨idx.val, hi⟩]
    congr 2; exact list_getElem_eq _ _ hmod.symm
  have hfcH_U : IsFaceCycle rU
      (h0 :: ((segH i0).map (fun d => eU (Sum.inr d)) ++
        (((List.finRange m).reverse).flatMap fun j =>
          eU (Sum.inr (h j.succ)) :: (segH j.succ).map (fun d => eU (Sum.inr d))))) := by
    let L := h i0 :: (segH i0 ++
      ((List.finRange m).reverse).flatMap fun j => h j.succ :: segH j.succ)
    have hL_eq : L = h ⟨0, by omega⟩ :: segH ⟨0, by omega⟩ ++
        ((List.finRange (m + 1 - 1)).reverse).flatMap fun i =>
          h ⟨i.val + 1, by omega⟩ :: segH ⟨i.val + 1, by omega⟩ := by
      simp only [L, i0, List.cons_append]
      rfl
    rw [← hL_eq] at hfcH
    obtain ⟨_, hnd, hstep⟩ := hfcH
    have hLeq : L.map (fun d => eU (Sum.inr d)) =
        h0 :: ((segH i0).map (fun d => eU (Sum.inr d)) ++
          (((List.finRange m).reverse).flatMap fun j =>
            eU (Sum.inr (h j.succ)) :: (segH j.succ).map (fun d => eU (Sum.inr d)))) := by
      simp [L, h0, List.map_flatMap]
    rw [← hLeq]
    refine ⟨by simp [L], hnd.map (fun a b hab => Sum.inr.inj (eU.injective hab)), fun idx => ?_⟩
    have hi : idx.val < L.length := by simpa using idx.isLt
    have hmod : (idx.val + 1) % (L.map (fun d => eU (Sum.inr d))).length =
        (idx.val + 1) % L.length := by simp
    rw [List.getElem_map, faceNext_disjointUnion]
    simp only [Sum.map_inr, List.getElem_map]
    rw [hstep ⟨idx.val, hi⟩]
    congr 2; exact list_getElem_eq _ _ hmod.symm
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
    obtain ⟨x, rfl⟩ := h1
    obtain ⟨y, hy⟩ := h2
    exact Sum.inl_ne_inr (eU.injective hy)
  let U1 := mergeGraph g0 h0
  let rU1 := rU.mergeVertices g0 h0 hgh0
  let e1 := mergeDartEquiv g0 h0
  have hU1decl := mergeGraph_endpoints_declared g0 h0 hUdecl
  have hrU1 :=
    numericalGenusZero_mergeVertices_of_not_sameComponent rU hUdecl hrU g0 h0 hgh0 hnot_sc
  have hfc1 := isFaceCycle_merge_disjoint rU g0 h0 hgh0 _ _ hfcG_U hfcH_U hdisj_U
  -- Reassociate `hfc1` to match `merge_nested_pairs` for the remaining `m` pairs `1, ..., m`!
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
  have hv_inl : ∀ d : Dart G, (e1 (eU (Sum.inl d))).vertex = 2 * d.vertex := by
    intro d
    rw [vertex_mergeDartEquiv, Function.update_of_ne]
    · exact vertex_disjointDartEquiv_inl G H d
    · rw [vertex_disjointDartEquiv_inl, vertex_disjointDartEquiv_inr]; omega
  have hv_inr : ∀ d : Dart H, (e1 (eU (Sum.inr d))).vertex =
      if d.vertex = (h i0).vertex then 2 * (g i0).vertex else 2 * d.vertex + 1 := by
    intro d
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
      ∀ j : Fin m, (e1 (eU (Sum.inr (h j.succ)))).vertex = 2 * (h j.succ).vertex + 1 := by
    intro j
    rw [hv_inr, ite_eq_right]
    intro heq
    exact Fin.succ_ne_zero j (hh_inj heq)
  obtain ⟨K, rK, e2, hKdecl, hrK, he2_rev, he2_v⟩ :=
    merge_nested_pairs rU1 hU1decl hrU1 m
      (fun j => e1 (eU (Sum.inl (g j.succ)))) (fun j => e1 (eU (Sum.inr (h j.succ))))
      (e1 g0 :: (segG i0).map (fun d => e1 (eU (Sum.inl d))))
      (e1 h0 :: (segH i0).map (fun d => e1 (eU (Sum.inr d)))) []
      (fun j => (segG j.succ).map (fun d => e1 (eU (Sum.inl d))))
      (fun j => (segH j.succ).map (fun d => e1 (eU (Sum.inr d))))
      hfc1_nested
      (fun j => by rw [hv_inl, hv_inr_succ]; omega)
      (fun a b hab => by
        rw [hv_inr_succ, hv_inr_succ]
        intro heq
        have hveq : (h a.succ).vertex = (h b.succ).vertex := by omega
        exact hab (Fin.succ_injective _ (hh_inj hveq)))
      (fun a b => by rw [hv_inl, hv_inr_succ]; omega)
  let eAll : (Dart G ⊕ Dart H) ≃ Dart K := (eU.trans e1).trans e2
  refine ⟨K, rK, eAll, hKdecl, hrK, ?_, ?_, ?_⟩
  · intro x
    simp only [eAll, Equiv.trans_apply, he2_rev]
    congr 1
    rw [← mergeDartEquiv_reverse]
    congr 1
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
      have hch : hex.choose = i0 := hh_inj (hex.choose_spec.symm.trans hd0)
      rw [hch]
    · have hv1 : (e1 (eU (Sum.inr d))).vertex = 2 * d.vertex + 1 := by
        rw [hv_inr, ite_eq_right hd0]
      by_cases hex' : ∃ j : Fin m, (e1 (eU (Sum.inr d))).vertex =
          (e1 (eU (Sum.inr (h j.succ)))).vertex
      · have hex : ∃ i : Fin (m + 1), d.vertex = (h i).vertex := by
          obtain ⟨j, hj⟩ := hex'
          rw [hv1, hv_inr_succ] at hj
          exact ⟨j.succ, by omega⟩
        rw [dite_eq_left hex', dite_eq_left hex, hv_inl]
        have hch : hex.choose = hex'.choose.succ := by
          have hj := hex'.choose_spec
          have h1 : 2 * d.vertex + 1 = 2 * (h hex'.choose.succ).vertex + 1 :=
            hv1.symm.trans (hj.trans (hv_inr_succ hex'.choose))
          have hd_eq : d.vertex = (h hex'.choose.succ).vertex := by omega
          exact hh_inj (hex.choose_spec.symm.trans hd_eq)
        rw [hch]
      · have hnex : ¬ ∃ i : Fin (m + 1), d.vertex = (h i).vertex := by
          rintro ⟨i, hi⟩
          cases i using Fin.cases with
          | zero => exact hd0 hi
          | succ j => exact hex' ⟨j, by rw [hv1, hv_inr_succ, hi]⟩
        rw [dite_eq_right hex', dite_eq_right hnex, hv1]

/-! ### 5. Deleting an Arbitrary Edge with Explicit Face-Cycle Update -/

/-- Deleting an indexed edge `i` of a genus-zero rotation system preserves `NumericalGenusZero`
and retains all other indexed edges with unchanged endpoints and reversals. -/
theorem deleteEdge_rotation {G : Graph} (r : RotationSystem G)
    (hG : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices) (hr : r.NumericalGenusZero)
    (i : Fin G.edges.length) :
    ∃ (H : Graph) (rH : RotationSystem H)
      (e : {d : Dart G // d.1 ≠ i} ≃ Dart H),
      H.vertices = G.vertices ∧
      H.edges = G.edges.eraseIdx i.val ∧
      (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
      rH.NumericalGenusZero ∧
      (∀ d : {d : Dart G // d.1 ≠ i}, (e d).vertex = d.val.vertex) ∧
      (∀ d : {d : Dart G // d.1 ≠ i}, (e d).reverse = e ⟨d.val.reverse, d.property⟩) ∧
      (∀ a b : {d : Dart G // d.1 ≠ i},
        r.faceNext a.val = b.val → rH.faceNext (e a) = e b) ∧
      (∀ (a b : {d : Dart G // d.1 ≠ i}) (s : Bool),
        r.faceNext a.val = (i, s) → r.faceNext (i, !s) = b.val →
        rH.faceNext (e a) = e b) := by
  classical
  obtain ⟨H, u, v, eIdx, hHv, hHe, hHlen, hev, heval, hei, hu, hv⟩ :=
    G.exists_lastEdge_reindex i
  let L := lastEdgeGraph H u v
  let eD : Dart G ≃ Dart L := eIdx.prodCongr (Equiv.refl Bool)
  have hL_decl : ∀ w ∈ L.incidenceVertices, w ∈ L.vertices :=
    endpoints_declared_edge_reindex eIdx hev (by intro w; simp [L, lastEdgeGraph, hHv]) hG
  have heD_vert : ∀ a b : Dart G, (eD a).vertex = (eD b).vertex ↔ a.vertex = b.vertex := by
    rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩
    simp only [eD, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, hev]
  have heD_rev : ∀ d : Dart G, eD d.reverse = (eD d).reverse := by
    rintro ⟨j, s⟩; cases s <;> rfl
  let rL : RotationSystem L := r.transport eD heD_vert
  have hrL : rL.NumericalGenusZero :=
    r.numericalGenusZero_transport eD heD_vert heD_rev hG hL_decl hr
  have hrL_fn : ∀ d : Dart G, rL.faceNext (eD d) = eD (r.faceNext d) := by
    intro d
    apply rL.rotate.injective
    change rL.rotate (rL.rotate.symm (eD d).reverse) = rL.rotate (eD (r.rotate.symm d.reverse))
    rw [Equiv.apply_symm_apply]
    change (eD d).reverse = eD (r.rotate (eD.symm (eD (r.rotate.symm d.reverse))))
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply, heD_rev]
  let rH : RotationSystem H := rL.deleteLastEdge
  have hHdecl := endpoints_declared_deleteLastEdge hL_decl
  have hrH := rL.numericalGenusZero_deleteLastEdge hL_decl hrL
  -- Identify `eD (i, s)` with `lastEdgeDart H u v s`!
  have heD_last : ∀ s : Bool, eD (i, s) = lastEdgeDart H u v s := by
    intro s
    apply Prod.ext
    · change eIdx i = (lastEdgeDart H u v s).1
      rw [hei]; cases s <;> rfl
    · cases s <;> rfl
  -- For `j ≠ i`, `eD (j, s)` is `retainedLastEdgeDart H u v (e' (j, s))`!
  have heIdx_lt : ∀ j : Fin G.edges.length, j ≠ i → (eIdx j).val < H.edges.length := by
    intro j hji
    have h1 := heval j hji
    split_ifs at h1 <;> omega
  have hret_fst : ∀ d : Dart H, (retainedLastEdgeDart H u v d).1.val = d.1.val := by
    rintro ⟨⟨j, hj⟩, s⟩
    simp [retainedLastEdgeDart, lastEdgeDartEquiv, appendedDartEquiv]
  let e : {d : Dart G // d.1 ≠ i} ≃ Dart H :=
    { toFun := fun d => (⟨(eIdx d.val.1).val, heIdx_lt d.val.1 d.property⟩, d.val.2)
      invFun := fun d =>
        ⟨(eIdx.symm (retainedLastEdgeDart H u v d).1, d.2), fun h => by
          have := congrArg eIdx h
          rw [Equiv.apply_symm_apply, hei] at this
          have hval := congrArg Fin.val this
          rw [hret_fst] at hval
          have hlast_v : (lastEdgeDart H u v false).1.val = H.edges.length := by
            simp [lastEdgeDart, lastEdgeDartEquiv, appendedDartEquiv]
          rw [hlast_v] at hval
          omega⟩
      left_inv := fun ⟨⟨j, s⟩, hji⟩ => by
        apply Subtype.ext; apply Prod.ext
        · apply eIdx.injective
          rw [Equiv.apply_symm_apply]
          exact Fin.ext (hret_fst _)
        · rfl
      right_inv := fun ⟨⟨j, hj⟩, s⟩ => by
        apply Prod.ext
        · exact Fin.ext ((congrArg Fin.val (eIdx.apply_symm_apply _)).trans (hret_fst (⟨j, hj⟩, s)))
        · rfl }
  have he_ret : ∀ d : {d : Dart G // d.1 ≠ i},
      retainedLastEdgeDart H u v (e d) = eD d.val := by
    rintro ⟨⟨j, s⟩, hji⟩
    apply Prod.ext
    · exact Fin.ext (hret_fst _)
    · rfl
  refine ⟨H, rH, e, hHv, hHe, hHdecl, hrH, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨j, s⟩, hji⟩
    have := vertex_retainedLastEdgeDart H u v (e ⟨(j, s), hji⟩)
    rw [he_ret] at this
    exact this.symm.trans (hev j s)
  · rintro ⟨⟨j, s⟩, hji⟩; cases s <;> rfl
  · intro a b hab
    let leq := lastEdgeDartEquiv H u v
    let f := leq.permCongr rL.faceNext * swap (some none) none
    have hfa : f (some (some (e a))) = some (some (e b)) := by
      change leq (rL.faceNext (leq.symm (swap (some none) none (some (some (e a)))))) = _
      rw [swap_apply_of_ne_of_ne (by simp) (by simp)]
      have harg : leq.symm (some (some (e a))) = eD a.val := he_ret a
      rw [harg, hrL_fn, hab, ← he_ret b]
      exact leq.apply_symm_apply (some (some (e b)))
    rw [show rH.faceNext (e a) = removeNone (removeNone f) (e a) from
      congrArg (fun p : Equiv.Perm _ => p (e a)) rL.faceNext_deleteLastEdge]
    have h1 : removeNone f (some (e a)) = some (e b) :=
      Option.some_injective _ ((removeNone_some f ⟨_, hfa⟩).trans hfa)
    exact Option.some_injective _ ((removeNone_some _ ⟨_, h1⟩).trans h1)
  · intro a b s h1 h2
    let leq := lastEdgeDartEquiv H u v
    let f := leq.permCongr rL.faceNext * swap (some none) none
    have hle_tag : ∀ t : Bool, leq (lastEdgeDart H u v t) = if t then none else some none := by
      intro t; exact leq.apply_symm_apply _
    have hfa : f (some (some (e a))) = if s then none else some none := by
      change leq (rL.faceNext (leq.symm (swap (some none) none (some (some (e a)))))) = _
      rw [swap_apply_of_ne_of_ne (by simp) (by simp)]
      have harg : leq.symm (some (some (e a))) = eD a.val := he_ret a
      rw [harg, hrL_fn, h1, heD_last, hle_tag]
    have hfs : f (if s then none else some none) = some (some (e b)) := by
      change leq (rL.faceNext (leq.symm
        (swap (some none) none (if s then none else some none)))) = _
      have hsw : swap (some none : Option (Option (Dart H))) none
            (if s then none else some none) =
          if !s then none else some none := by cases s <;> simp
      rw [hsw]
      have harg : leq.symm (if !s then none else some none) = eD (i, !s) :=
        (heD_last (!s)).symm
      rw [harg, hrL_fn, h2, ← he_ret b]
      exact leq.apply_symm_apply (some (some (e b)))
    rw [show rH.faceNext (e a) = removeNone (removeNone f) (e a) from
      congrArg (fun p : Equiv.Perm _ => p (e a)) rL.faceNext_deleteLastEdge]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte] at hfa hfs
      have h1' : removeNone f (some (e a)) = none :=
        Option.some_injective _ ((removeNone_some f ⟨_, hfa⟩).trans hfa)
      have h2' : removeNone f none = some (e b) :=
        Option.some_injective _ ((removeNone_some f ⟨_, hfs⟩).trans hfs)
      exact Option.some_injective _ ((removeNone_none _ h1').trans h2')
    · simp only [↓reduceIte] at hfa hfs
      have h1' : removeNone f (some (e a)) = some (e b) :=
        Option.some_injective _ ((removeNone_none f hfa).trans hfs)
      exact Option.some_injective _ ((removeNone_some _ ⟨_, h1'⟩).trans h1')

end Papers.arxiv_2509_11322

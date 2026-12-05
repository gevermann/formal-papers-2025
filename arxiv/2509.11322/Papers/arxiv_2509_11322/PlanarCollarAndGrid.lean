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

public import Papers.arxiv_2509_11322.PlanarEdgeTriple

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerFaces
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerGenus
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Vertex Collar Expansion and Triangular-Grid Outer-Face Rotation Systems

This module provides vertex collar expansion (`expandVertex_collar`) and the inductive outer-face
genus-zero rotation system on `triGrid M N` (`triGrid_outerFace_rotation`), used to replace
bounded-degree vertices of a planar circuit by planar bilinear disk gadgets (`Lemma lemma:bil`,
`planar-circuit.tex:16-54`).

## Main definitions

* `triGridPerimVerts`: clockwise perimeter vertex sequence of `triGrid M N`.

## Main results

* `expandVertex_collar`: expands a vertex of degree `k ≥ 2` into a `k`-cycle collar bounding an
  explicit `IsFaceCycle`, preserving `NumericalGenusZero` and `rotate`/`faceNext` elsewhere.
* `triGrid_outerFace_rotation`: constructs a genus-zero rotation system covering `triGrid M N`
  with an explicit outer `IsFaceCycle` matching `triGridPerimVerts M N`.
-/

public section

namespace Papers.arxiv_2509_11322

open Cslib.Complexity
open Cslib.Complexity.Graph
open Cslib.Complexity.Graph.RotationCertificate
open Cslib.Complexity.Graph.RotationSystem
open Equiv Equiv.Perm Equiv.Perm.Insertion

private lemma getElem_eq_of_idx {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i] = L[j] := by
  subst h; rfl

private lemma head?_finRange {m : ℕ} (hm : 0 < m) :
    (List.finRange m).head? = some ⟨0, hm⟩ := by
  cases m with
  | zero => omega
  | succ m => rw [List.finRange_succ]; rfl

/-! ### 3. Vertex Collar Expansion -/

private lemma rotate_symm_eq_faceNext_rev {G : Graph} (r : RotationSystem G) (d : Dart G) :
    r.rotate.symm d = r.faceNext d.reverse := by
  change r.rotate.symm d = r.rotate.symm d.reverse.reverse
  rw [Dart.reverse_reverse]

/-- Expanding a vertex `v` of degree `k ≥ 2` (with cyclic incident darts `a 0, ..., a (k - 1)`)
into a `k`-cycle collar on fresh distinct vertices `p 0, ..., p (k - 1)` yields a genus-zero
rotation system with an explicit collar `IsFaceCycle` visiting `p 0, ..., p (k - 1)`, preserving
`rotate` at all untouched vertices and `faceNext` on all darts disjoint from `v`. -/
theorem expandVertex_collar {G : Graph} (r : RotationSystem G)
    (hG : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices) (hr : r.NumericalGenusZero)
    (v : ℕ) (k : ℕ) (hk : 2 ≤ k)
    (a : Fin k → Dart G) (ha_inj : Function.Injective a)
    (ha_fib : ∀ d : Dart G, d.vertex = v ↔ ∃ j : Fin k, d = a j)
    (ha_rot : ∀ j : Fin k, r.rotate (a j) = a ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
    (p : Fin k → ℕ) (hp_fresh : ∀ j : Fin k, p j ∉ G.vertices)
    (hp_inj : Function.Injective p) :
    ∃ (H : Graph) (rH : RotationSystem H) (emb : Dart G ↪ Dart H) (collar : Fin k → Dart H),
      (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
      rH.NumericalGenusZero ∧
      (∀ u, u ∈ H.vertices ↔ u ∈ G.vertices ∨ ∃ j : Fin k, u = p j) ∧
      (∀ d : Dart G, (emb d).reverse = emb d.reverse) ∧
      (∀ j : Fin k, (emb (a j)).vertex = p j) ∧
      (∀ d : Dart G, d.vertex ≠ v → (emb d).vertex = d.vertex) ∧
      (∀ d : Dart G, d.vertex ≠ v → rH.rotate (emb d) = emb (r.rotate d)) ∧
      (∀ d : Dart G, d.vertex ≠ v → d.reverse.vertex ≠ v →
        rH.faceNext (emb d) = emb (r.faceNext d)) ∧
      IsFaceCycle rH ((List.finRange k).map collar) ∧
      (∀ j : Fin k, (collar j).vertex = p j) := by
  classical
  -- Phase 1: Peel `a 0, ..., a (t - 1)` off `v` onto `p 0, ..., p (t - 1)`.
  have hphase1 : ∀ (t : ℕ) (ht_le : t ≤ k),
      ∃ (H : Graph) (rH : RotationSystem H) (emb : Dart G ↪ Dart H)
        (spoke : Fin t → Dart H),
        (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
        rH.NumericalGenusZero ∧
        (∀ u, u ∈ H.vertices ↔ u ∈ G.vertices ∨ ∃ j : Fin t, u = p ⟨j.val, by omega⟩) ∧
        (∀ d : Dart G, (emb d).reverse = emb d.reverse) ∧
        (∀ d : Dart G, (emb d).vertex =
          if h : ∃ j : Fin t, d = a ⟨j.val, by omega⟩ then p ⟨h.choose.val, by omega⟩
          else d.vertex) ∧
        (∀ j : Fin t, (spoke j).vertex = v ∧ (spoke j).reverse.vertex = p ⟨j.val, by omega⟩) ∧
        Function.Injective spoke ∧
        (∀ (j : Fin t) (d : Dart G), spoke j ≠ emb d ∧ (spoke j).reverse ≠ emb d) ∧
        (∀ i j : Fin t, spoke i ≠ (spoke j).reverse) ∧
        -- Cyclic order at `v` is `spoke 0, ..., spoke (t-1), emb (a t), ..., emb (a (k-1))`:
        (let ring : Fin k → Dart H := fun idx =>
            if h : idx.val < t then spoke ⟨idx.val, h⟩ else emb (a idx)
          ∀ idx : Fin k, rH.rotate (ring idx) =
            ring ⟨(idx.val + 1) % k, Nat.mod_lt _ (by omega)⟩) ∧
        -- At each `p j` (`j < t`), the rotation is the 2-cycle `(emb (a j), (spoke j).reverse)`:
        (∀ j : Fin t,
          rH.rotate (emb (a ⟨j.val, by omega⟩)) = (spoke j).reverse ∧
          rH.rotate (spoke j).reverse = emb (a ⟨j.val, by omega⟩)) ∧
        -- At every untouched vertex `d.vertex ≠ v`, `rH.rotate` is unchanged:
        (∀ d : Dart G, d.vertex ≠ v → rH.rotate (emb d) = emb (r.rotate d)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨G, r, Function.Embedding.refl _, Fin.elim0, hG, hr,
        fun _ => by simp, fun _ => rfl, fun d => by simp,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun idx => by simpa using ha_rot idx, fun i => i.elim0, fun _ _ => rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨H, rH, emb, spoke, hHdecl, hrH, hHverts, hemb_rev, hemb_v, hsp_v, hsp_inj,
        hsp_disj, hsp_nrev, hring, h2cyc, huntouch⟩ := ih (by omega)
      let ring : Fin k → Dart H := fun idx =>
        if h : idx.val < t then spoke ⟨idx.val, h⟩ else emb (a idx)
      have hring' : ∀ idx : Fin k, rH.rotate (ring idx) =
          ring ⟨(idx.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := hring
      let jt : Fin k := ⟨t, ht⟩
      let at_d : Dart H := emb (a jt)
      have hat_ring : ring jt = at_d := by
        dsimp only [ring, jt, at_d]; rw [dite_eq_right (lt_irrefl t)]
      have hat_v : at_d.vertex = v := by
        rw [hemb_v]
        have hnex : ¬ ∃ j : Fin t, a jt = a ⟨j.val, by omega⟩ := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val (ha_inj hj); dsimp [jt] at this; omega
        rw [dite_eq_right hnex]
        exact (ha_fib (a jt)).mpr ⟨jt, rfl⟩
      have hproper : rH.rotate at_d ≠ at_d := by
        rw [← hat_ring, hring' jt]
        intro heq
        rw [hat_ring] at heq
        let nxt : Fin k := ⟨(t + 1) % k, Nat.mod_lt _ (by omega)⟩
        have hne_idx : nxt ≠ jt := fun h => by
          have hv := congrArg Fin.val h; dsimp [nxt, jt] at hv
          by_cases hlt : t + 1 < k
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have : t + 1 = k := by omega
            rw [this, Nat.mod_self] at hv; omega
        dsimp only [ring, at_d] at heq
        split_ifs at heq with hlt
        · exact (hsp_disj ⟨(t + 1) % k, hlt⟩ (a jt)).1 heq
        · exact hne_idx (ha_inj (emb.injective heq))
      have hpt_fresh : p jt ∉ H.vertices := by
        rw [hHverts]; rintro (hg | ⟨j, hj⟩)
        · exact hp_fresh jt hg
        · have := congrArg Fin.val (hp_inj hj); dsimp [jt] at this; omega
      obtain ⟨H', rH', e1, hH'len, hH'verts, hH'decl, hrH', he1_rev, he1_v,
        hsnew_f, hsnew_t, hrot_other, hrot_b, hrot_st, hrot_prev, hrot_sf⟩ :=
        splitVertex_rotation rH hHdecl hrH at_d at_d rfl hproper (p jt) hpt_fresh
      let eH : Dart H ↪ Dart H' :=
        ⟨fun d => (e1 d).val, fun x y hxy => e1.injective (Subtype.ext hxy)⟩
      let spNew : Dart H' := (⟨H.edges.length, by omega⟩, false)
      have hspNew_rev : spNew.reverse = (⟨H.edges.length, by omega⟩, true) := rfl
      have hsel_iff : ∀ d : Dart H,
          (d.vertex = at_d.vertex ∧ rH.rotationDistance at_d d ≤ rH.rotationDistance at_d at_d) ↔
          d = at_d := fun d => by
        rw [rH.rotationDistance_self, Nat.le_zero]
        constructor
        · rintro ⟨hdv, hd0⟩
          have := rH.pow_rotationDistance at_d d hdv.symm
          simpa [hd0] using this.symm
        · rintro rfl; exact ⟨rfl, rH.rotationDistance_self at_d⟩
      have hpred_at : rH.rotate.symm at_d =
          ring ⟨(t + k - 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        apply rH.rotate.injective
        rw [rH.rotate.apply_symm_apply, hring', ← hat_ring]
        congr 1; apply Fin.ext
        change t = ((t + k - 1) % k + 1) % k
        rw [Nat.mod_add_mod, show t + k - 1 + 1 = t + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt ht]
      let emb' : Dart G ↪ Dart H' := emb.trans eH
      let spoke' : Fin (t + 1) → Dart H' := fun j =>
        if h : j.val < t then eH (spoke ⟨j.val, h⟩) else spNew
      have hspNew_ne_eH : ∀ d : Dart H, spNew ≠ eH d ∧ spNew.reverse ≠ eH d := fun d =>
        ⟨fun h => by
            have hp := (e1 d).property
            have h1 : spNew.1.val = (e1 d).val.1.val := congrArg (fun x : Dart H' => x.1.val) h
            dsimp [spNew] at h1; omega,
         fun h => by
            have hp := (e1 d).property
            have h1 : spNew.reverse.1.val = (e1 d).val.1.val :=
              congrArg (fun x : Dart H' => x.1.val) h
            dsimp [spNew, Dart.reverse] at h1; omega⟩
      refine ⟨H', rH', emb', spoke', hH'decl, hrH', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u
        rw [hH'verts, List.mem_cons, hHverts]
        constructor
        · rintro (rfl | hg | ⟨j, rfl⟩)
          · exact Or.inr ⟨⟨t, Nat.lt_succ_self t⟩, rfl⟩
          · exact Or.inl hg
          · exact Or.inr ⟨⟨j.val, by omega⟩, rfl⟩
        · rintro (hg | ⟨j, rfl⟩)
          · exact Or.inr (Or.inl hg)
          · by_cases hlt : j.val < t
            · exact Or.inr (Or.inr ⟨⟨j.val, hlt⟩, rfl⟩)
            · have hj : j.val = t := by omega
              left; congr 1; exact Fin.ext hj
      · intro d; exact he1_rev (emb d) |>.trans (congrArg eH (hemb_rev d))
      · intro d
        change (e1 (emb d)).val.vertex = _
        rw [he1_v]
        by_cases hd_at : emb d = at_d
        · have hda : d = a jt := emb.injective hd_at
          have hsel : (emb d).vertex = at_d.vertex ∧
              rH.rotationDistance at_d (emb d) ≤ rH.rotationDistance at_d at_d :=
            (hsel_iff _).mpr hd_at
          have hex : ∃ j : Fin (t + 1), d = a ⟨j.val, by omega⟩ :=
            ⟨⟨t, Nat.lt_succ_self t⟩, hda⟩
          rw [ite_eq_left hsel, dite_eq_left hex]
          have hch : hex.choose.val = t :=
            congrArg Fin.val (ha_inj (hex.choose_spec.symm.trans hda))
          congr 1; exact Fin.ext hch.symm
        · have hnsel : ¬ ((emb d).vertex = at_d.vertex ∧
              rH.rotationDistance at_d (emb d) ≤ rH.rotationDistance at_d at_d) :=
            mt (hsel_iff _).mp hd_at
          rw [ite_eq_right hnsel, hemb_v]
          by_cases hex0 : ∃ j : Fin t, d = a ⟨j.val, by omega⟩
          · have hex1 : ∃ j : Fin (t + 1), d = a ⟨j.val, by omega⟩ :=
              ⟨⟨hex0.choose.val, by omega⟩, hex0.choose_spec⟩
            rw [dite_eq_left hex0, dite_eq_left hex1]
            have hch : hex1.choose.val = hex0.choose.val :=
              congrArg Fin.val (ha_inj (hex1.choose_spec.symm.trans hex0.choose_spec))
            congr 1; exact Fin.ext hch.symm
          · have hnex1 : ¬ ∃ j : Fin (t + 1), d = a ⟨j.val, by omega⟩ := by
              rintro ⟨j, hj⟩
              by_cases hlt : j.val < t
              · exact hex0 ⟨⟨j.val, hlt⟩, hj⟩
              · have hjt : j.val = t := by omega
                exact hd_at (congrArg emb (hj.trans (congrArg a (Fin.ext hjt))))
            rw [dite_eq_right hex0, dite_eq_right hnex1]
      · intro j
        dsimp only [spoke']
        split_ifs with hlt
        · have hne : spoke ⟨j.val, hlt⟩ ≠ at_d := (hsp_disj _ _).1
          have hner : (spoke ⟨j.val, hlt⟩).reverse ≠ at_d := (hsp_disj _ _).2
          refine ⟨?_, ?_⟩
          · change (e1 (spoke ⟨j.val, hlt⟩)).val.vertex = v
            rw [he1_v, ite_eq_right (mt (hsel_iff _).mp hne), (hsp_v _).1]
          · change (e1 (spoke ⟨j.val, hlt⟩)).val.reverse.vertex = _
            rw [he1_rev, he1_v, ite_eq_right (mt (hsel_iff _).mp hner), (hsp_v _).2]
        · have hj : j.val = t := by omega
          refine ⟨hsnew_f.trans hat_v, ?_⟩
          rw [hspNew_rev, hsnew_t]; congr 1; exact Fin.ext hj.symm
      · intro i j hij
        dsimp only [spoke'] at hij
        split_ifs at hij with hi hj
        · have h1 := congrArg Fin.val (hsp_inj (eH.injective hij)); dsimp at h1; exact Fin.ext h1
        · exact absurd hij.symm (hspNew_ne_eH _).1
        · exact absurd hij (hspNew_ne_eH _).1
        · exact Fin.ext (by omega)
      · intro j d
        dsimp only [spoke']
        split_ifs with hlt
        · exact ⟨fun h => (hsp_disj _ d).1 (eH.injective h), fun h => by
            have h' : eH (spoke ⟨j.val, hlt⟩).reverse = eH (emb d) :=
              (he1_rev _).symm.trans h
            exact (hsp_disj _ d).2 (eH.injective h')⟩
        · exact hspNew_ne_eH (emb d)
      · intro i j
        dsimp only [spoke']
        split_ifs with hi hj
        · intro h
          have h' : eH (spoke ⟨i.val, hi⟩) = eH (spoke ⟨j.val, hj⟩).reverse :=
            h.trans (he1_rev _)
          exact hsp_nrev _ _ (eH.injective h')
        · exact (hspNew_ne_eH _).2.symm
        · intro h; exact (hspNew_ne_eH _).1 (h.trans (he1_rev _))
        · intro h; simp [spNew, Dart.reverse] at h
      · -- Ring cyclic order at `v` after peeling `a t`:
        dsimp only
        intro idx
        let ring' : Fin k → Dart H' := fun idx =>
          if h : idx.val < t + 1 then spoke' ⟨idx.val, h⟩ else emb' (a idx)
        change rH'.rotate (ring' idx) = ring' ⟨(idx.val + 1) % k, _⟩
        have hring'_eq : ∀ i : Fin k, ring' i = if i = jt then spNew else eH (ring i) := fun i => by
          dsimp only [ring', spoke', ring, emb', jt]
          by_cases hlt : i.val < t
          · have hlt1 : i.val < t + 1 := by omega
            have hne : i ≠ ⟨t, ht⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            rw [dite_eq_left hlt1, dite_eq_left hlt, ite_eq_right hne, dite_eq_left hlt]
          · by_cases heq : i.val = t
            · have hi : i = ⟨t, ht⟩ := Fin.ext heq
              rw [dite_eq_left (by omega), dite_eq_right hlt, ite_eq_left hi]
            · have hne : i ≠ ⟨t, ht⟩ := fun h => heq (congrArg Fin.val h)
              rw [dite_eq_right (by omega), ite_eq_right hne, dite_eq_right hlt]; rfl
        have hring_inj : Function.Injective ring := by
          intro x y hxy; dsimp only [ring] at hxy
          split_ifs at hxy with hx hy
          · have h1 := congrArg Fin.val (hsp_inj hxy); dsimp at h1; exact Fin.ext h1
          · exact absurd hxy (hsp_disj _ _).1
          · exact absurd hxy.symm (hsp_disj _ _).1
          · exact ha_inj (emb.injective hxy)
        rw [hring'_eq idx, hring'_eq ⟨(idx.val + 1) % k, _⟩]
        by_cases hidx_jt : idx = jt
        · subst hidx_jt
          rw [ite_eq_left rfl]
          have hne_nxt : (⟨(jt.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ≠ jt := by
            intro h; have hv := congrArg Fin.val h; dsimp [jt] at hv
            by_cases hlt : t + 1 < k
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · have : t + 1 = k := by omega
              rw [this, Nat.mod_self] at hv; omega
          rw [ite_eq_right hne_nxt, ← hring' jt, hat_ring]
          exact hrot_sf
        · rw [ite_eq_right hidx_jt]
          by_cases hnxt_jt : (⟨(idx.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = jt
          · rw [ite_eq_left hnxt_jt]
            have hring_pred : ring idx = rH.rotate.symm at_d := by
              apply rH.rotate.injective
              rw [rH.rotate.apply_symm_apply, hring' idx, hnxt_jt, hat_ring]
            rw [hring_pred]
            exact hrot_prev
          · rw [ite_eq_right hnxt_jt]
            have hne_at : ring idx ≠ at_d := fun h => hidx_jt (hring_inj (h.trans hat_ring.symm))
            have hne_pred : ring idx ≠ rH.rotate.symm at_d := fun h => by
              have h1 := congrArg rH.rotate h
              rw [hring' idx, rH.rotate.apply_symm_apply, ← hat_ring] at h1
              exact hnxt_jt (hring_inj h1)
            rw [← hring' idx]
            exact hrot_other (ring idx) hne_at hne_pred
      · -- 2-cycles at `p j` (`j < t + 1`):
        intro j
        by_cases hlt : j.val < t
        · have hj_sp : spoke' j = eH (spoke ⟨j.val, hlt⟩) := by
            dsimp only [spoke']; rw [dite_eq_left hlt]
          rw [hj_sp]
          have hne1 : emb (a ⟨j.val, by omega⟩) ≠ at_d := fun h => by
            have := congrArg Fin.val (ha_inj (emb.injective h)); dsimp [jt] at this; omega
          have hne2 : emb (a ⟨j.val, by omega⟩) ≠ rH.rotate.symm at_d := by
            intro h
            have h1 := congrArg rH.rotate h
            rw [rH.rotate.apply_symm_apply, (h2cyc ⟨j.val, hlt⟩).1] at h1
            exact (hsp_disj _ _).2 h1
          have hne3 : (spoke ⟨j.val, hlt⟩).reverse ≠ at_d := (hsp_disj _ _).2
          have hne4 : (spoke ⟨j.val, hlt⟩).reverse ≠ rH.rotate.symm at_d := by
            intro h
            have h1 := congrArg rH.rotate h
            rw [rH.rotate.apply_symm_apply, (h2cyc ⟨j.val, hlt⟩).2] at h1
            exact hne1 h1
          refine ⟨?_, ?_⟩
          · change rH'.rotate (eH (emb (a ⟨j.val, by omega⟩))) =
              (e1 (spoke ⟨j.val, hlt⟩)).val.reverse
            rw [he1_rev, ← (h2cyc ⟨j.val, hlt⟩).1]
            exact hrot_other _ hne1 hne2
          · change rH'.rotate (e1 (spoke ⟨j.val, hlt⟩)).val.reverse = eH (emb (a ⟨j.val, by omega⟩))
            rw [he1_rev, ← (h2cyc ⟨j.val, hlt⟩).2]
            exact hrot_other _ hne3 hne4
        · have hj : j.val = t := by omega
          have hj_sp : spoke' j = spNew := by dsimp only [spoke']; rw [dite_eq_right hlt]
          have hja : (⟨j.val, by omega⟩ : Fin k) = jt := Fin.ext hj
          rw [hj_sp, hja]
          exact ⟨hrot_b, hrot_st⟩
      · -- Untouched vertices `d.vertex ≠ v`:
        intro d hdv
        have hne_at : emb d ≠ at_d := fun h => hdv (by
          have := emb.injective h; subst this; exact (ha_fib (a jt)).mpr ⟨jt, rfl⟩)
        have hne_pred : emb d ≠ rH.rotate.symm at_d := fun h => by
          have hv1 : (rH.rotate.symm at_d).vertex = v := by
            have := rH.vertex_rotate (rH.rotate.symm at_d)
            rw [rH.rotate.apply_symm_apply, hat_v] at this; exact this.symm
          have hv2 : (emb d).vertex = d.vertex := by
            rw [hemb_v, dite_eq_right]
            rintro ⟨j, rfl⟩; exact hdv ((ha_fib _).mpr ⟨_, rfl⟩)
          exact hdv (hv2.symm.trans ((congrArg Dart.vertex h).trans hv1))
        exact (hrot_other (emb d) hne_at hne_pred).trans (congrArg eH (huntouch d hdv))
  -- Apply Phase 1 with `t = k`:
  obtain ⟨H1, r1, emb1, spoke1, hH1decl, hr1, hH1verts, hemb1_rev, hemb1_v, hsp1_v, hsp1_inj,
    hsp1_disj, hsp1_nrev, hring1, h2cyc1, huntouch1⟩ := hphase1 k le_rfl
  have hsp1_rot : ∀ j : Fin k,
      r1.rotate (spoke1 j) = spoke1 ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := fun j => by
    have h := hring1 j
    dsimp only at h
    rw [dite_eq_left j.isLt, dite_eq_left (Nat.mod_lt _ (by omega))] at h
    exact h
  have hsp1_prev : ∀ j : Fin k,
      r1.rotate.symm (spoke1 j) =
        spoke1 ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ := fun j => by
    apply r1.rotate.injective
    rw [r1.rotate.apply_symm_apply, hsp1_rot]
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, show j.val + k - 1 + 1 = j.val + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]
  -- Check `r1.faceNext` on the spoke corners:
  -- `faceNext` around the spokes: `(spoke1 j).rev ↦ spoke1 (j-1) ↦ emb1 (a (j-1))`.
  have hfn1_sp_rev : ∀ j : Fin k,
      r1.faceNext (spoke1 j).reverse = spoke1 ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ :=
    fun j => by
      change r1.rotate.symm (spoke1 j).reverse.reverse = _
      rw [Dart.reverse_reverse, hsp1_prev j]
  have hfn1_sp : ∀ j : Fin k, r1.faceNext (spoke1 j) = emb1 (a j) := fun j => by
    change r1.rotate.symm (spoke1 j).reverse = emb1 (a j)
    apply r1.rotate.injective
    rw [r1.rotate.apply_symm_apply]
    exact ((h2cyc1 j).1).symm
  have hemb1_a_v : ∀ j : Fin k, (emb1 (a j)).vertex = p j := fun j => by
    rw [hemb1_v, dite_eq_left ⟨j, rfl⟩]
    have hch := ha_inj (Exists.choose_spec (p := fun j' : Fin k => a j = a j') ⟨j, rfl⟩)
    exact congrArg p (Fin.ext (congrArg Fin.val hch.symm))
  have hemb1_nv : ∀ d : Dart G, d.vertex ≠ v → (emb1 d).vertex = d.vertex := fun d hd => by
    rw [hemb1_v, dite_eq_right]
    rintro ⟨j, rfl⟩; exact hd ((ha_fib _).mpr ⟨j, rfl⟩)
  -- Phase 2: Insert `k` collar chords `c 0, ..., c (k-1)` where `c j` connects `(spoke1 j).reverse`
  -- (at `p j`) to `emb1 (a (j - 1))` (at `p (j - 1)`).
  -- Each chord cuts off triangle `c_j.rev → s_j.rev → s_{(j-1)%k} → c_j.rev`!
  have hphase2 : ∀ (t : ℕ) (ht_le : t ≤ k),
      ∃ (H : Graph) (rH : RotationSystem H) (e : Dart H1 ↪ Dart H) (colRev : Fin t → Dart H),
        H.vertices = H1.vertices ∧
        (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
        rH.NumericalGenusZero ∧
        (∀ d : Dart H1, (e d).vertex = d.vertex) ∧
        (∀ d : Dart H1, (e d).reverse = e d.reverse) ∧
        -- Untouched `r1.rotate` at every vertex `w ∉ {p 0, ..., p (k-1)}`:
        (∀ d : Dart H1, (∀ j : Fin k, d.vertex ≠ p j) → rH.rotate (e d) = e (r1.rotate d)) ∧
        -- Triangle `faceNext` for `j < t`:
        (∀ j : Fin t,
          (colRev j).vertex = p ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ ∧
          rH.faceNext (colRev j) = e (spoke1 ⟨j.val, by omega⟩).reverse ∧
          rH.faceNext (e (spoke1 ⟨j.val, by omega⟩).reverse) =
            e (spoke1 ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) ∧
          rH.faceNext (e (spoke1 ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩)) = colRev j) ∧
        -- Uninserted spoke paths for `j ≥ t`:
        (∀ j : Fin k, t ≤ j.val →
          rH.faceNext (e (spoke1 j).reverse) =
            e (spoke1 ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩) ∧
          rH.faceNext (e (spoke1 ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩)) =
            e (emb1 (a ⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩))) ∧
        -- Disjointness & injectivity of `colRev`:
        Function.Injective colRev ∧
        (∀ (j : Fin t) (d : Dart H1), colRev j ≠ e d) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨H1, r1, Function.Embedding.refl _, Fin.elim0, rfl, hH1decl, hr1,
        fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun i => i.elim0,
        fun j _ => ⟨hfn1_sp_rev j, hfn1_sp _⟩, fun i => i.elim0, fun i => i.elim0⟩
    | succ t ih =>
      intro ht
      obtain ⟨H, rH, e, colRev, hHv, hHdecl, hrH, hev, herev, herot, htri, hrem, hcr_inj,
        hcr_disj⟩ := ih (by omega)
      let jt : Fin k := ⟨t, ht⟩
      let jprev : Fin k := ⟨(t + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      let hC : Dart H := e (spoke1 jt).reverse
      let mC : Dart H := e (spoke1 jprev)
      let kC : Dart H := e (emb1 (a jprev))
      have hfn_hm : rH.faceNext hC = mC := (hrem jt le_rfl).1
      have hfn_mk : rH.faceNext mC = kC := (hrem jt le_rfl).2
      have hcof : rH.faceNext.SameCycle hC kC := by
        have h1 : rH.faceNext.SameCycle hC mC := hfn_hm ▸ Equiv.Perm.SameCycle.rfl.apply_right
        have h2 : rH.faceNext.SameCycle mC kC := hfn_mk ▸ Equiv.Perm.SameCycle.rfl.apply_right
        exact h1.trans h2
      have hne_hk : hC ≠ kC := fun he => (hsp1_disj jt (a jprev)).2 (e.injective he)
      let H' := cornerGraph hC kC
      let rH' := rH.insertEdge hC kC
      let eStep : Dart H ↪ Dart H' :=
        ⟨oldCornerDart hC kC, fun x y hxy =>
          Option.some.inj (Option.some.inj ((cornerDartEquiv hC kC).symm.injective hxy))⟩
      let cNewRev : Dart H' := newCornerDart hC kC true
      have hrH' : rH'.NumericalGenusZero := rH.numericalGenusZero_insertEdge hHdecl hrH hC kC hcof
      have hH'decl := cornerGraph_endpoints_declared hC kC hHdecl
      -- Helper for `rH'.faceNext` on `oldCornerDart` and `newCornerDart`:
      have hsp_conj : ∀ z : Option (Option (Dart H)),
          rH'.faceNext ((cornerDartEquiv hC kC).symm z) =
            (cornerDartEquiv hC kC).symm (Equiv.Perm.CycleSurgery.splice rH.faceNext hC kC z) := by
        intro z
        have h1 := congrArg (fun q => q z) (rH.faceNext_insertEdge hC kC)
        simp only [Equiv.permCongr_apply] at h1
        exact (cornerDartEquiv hC kC).injective (by simpa using h1)
      have hfn'_new : rH'.faceNext cNewRev = eStep hC := by
        change rH'.faceNext ((cornerDartEquiv hC kC).symm none) =
          (cornerDartEquiv hC kC).symm (some (some hC))
        rw [hsp_conj]; congr 1
        simp [Equiv.Perm.CycleSurgery.splice, swap_apply_def, hne_hk]
      have hfn'_old : ∀ d : Dart H, rH'.faceNext (eStep d) =
          if rH.faceNext d = hC then newCornerDart hC kC false
          else if rH.faceNext d = kC then cNewRev
          else eStep (rH.faceNext d) := by
        intro d
        change rH'.faceNext ((cornerDartEquiv hC kC).symm (some (some d))) = _
        rw [hsp_conj]
        have hsp : Equiv.Perm.CycleSurgery.splice rH.faceNext hC kC (some (some d)) =
            swap (some (some kC)) none
              (swap (some (some hC)) (some none) (some (some (rH.faceNext d)))) := by
          have hn1 : (some (some d) : Option (Option (Dart H))) ≠ some none := by simp
          have hn2 : (some (some d) : Option (Option (Dart H))) ≠ none := by simp
          change swap (some (some kC)) none
            (swap (some (some hC)) (some none)
              (Option.map (Option.map rH.faceNext)
                (swap (some none) none (some (some d))))) = _
          rw [swap_apply_of_ne_of_ne hn1 hn2]; rfl
        rw [hsp]
        by_cases h1 : rH.faceNext d = hC
        · have hn1 : (some none : Option (Option (Dart H))) ≠ some (some kC) := by simp
          have hn2 : (some none : Option (Option (Dart H))) ≠ none := by simp
          rw [h1, ite_eq_left rfl, swap_apply_left, swap_apply_of_ne_of_ne hn1 hn2]; rfl
        · have hn1 : (some (some (rH.faceNext d)) : Option (Option (Dart H))) ≠ some (some hC) :=
            fun he => h1 (Option.some.inj (Option.some.inj he))
          have hn2 : (some (some (rH.faceNext d)) : Option (Option (Dart H))) ≠ some none := by simp
          rw [ite_eq_right h1, swap_apply_of_ne_of_ne hn1 hn2]
          by_cases h2 : rH.faceNext d = kC
          · rw [h2, ite_eq_left rfl, swap_apply_left]; rfl
          · have hn3 : (some (some (rH.faceNext d)) : Option (Option (Dart H))) ≠ some (some kC) :=
              fun he => h2 (Option.some.inj (Option.some.inj he))
            have hn4 : (some (some (rH.faceNext d)) : Option (Option (Dart H))) ≠ none := by simp
            rw [ite_eq_right h2, swap_apply_of_ne_of_ne hn3 hn4]; rfl
      have hmC_ne_hC : mC ≠ hC := fun he => (hsp1_nrev jprev jt) (e.injective he)
      have hmC_ne_kC : mC ≠ kC := fun he => (hsp1_disj jprev (a jprev)).1 (e.injective he)
      let colRev' : Fin (t + 1) → Dart H' := fun j =>
        if h : j.val < t then eStep (colRev ⟨j.val, h⟩) else cNewRev
      have hcNew_ne_old : ∀ d : Dart H, cNewRev ≠ eStep d := fun d he => by
        have h1 : (cornerDartEquiv hC kC) (newCornerDart hC kC true) =
            (cornerDartEquiv hC kC) (oldCornerDart hC kC d) := congrArg (cornerDartEquiv hC kC) he
        simp [newCornerDart, oldCornerDart] at h1
      refine ⟨H', rH', e.trans eStep, colRev', hHv, hH'decl, hrH',
        fun d => (vertex_oldCornerDart hC kC (e d)).trans (hev d),
        fun d => (reverse_oldCornerDart hC kC (e d)).trans (congrArg eStep (herev d)),
        ?_, ?_, ?_, ?_, ?_⟩
      · -- Untouched `r1.rotate` at vertices `∉ {p 0, ..., p (k-1)}`:
        intro d hd
        have hdv_ne_h : (e d).vertex ≠ hC.vertex := by
          rw [hev, hev, (hsp1_v jt).2]; exact hd jt
        have hdv_ne_k : (e d).vertex ≠ kC.vertex := by
          rw [hev, hev, hemb1_a_v jprev]; exact hd jprev
        have hne1 : e d ≠ hC := fun he => hdv_ne_h (congrArg Dart.vertex he)
        have hne2 : e d ≠ kC := fun he => hdv_ne_k (congrArg Dart.vertex he)
        exact (rotate_insertEdge_other rH hC kC (e d) hne1 hne2).trans
          (congrArg eStep (herot d hd))
      · -- Triangles for `j < t + 1`:
        intro j
        dsimp only [colRev']
        by_cases hlt : j.val < t
        · rw [dite_eq_left hlt]
          obtain ⟨hvj, h1, h2, h3⟩ := htri ⟨j.val, hlt⟩
          have hne_jt : (⟨j.val, by omega⟩ : Fin k) ≠ jt := fun h => by
            have := congrArg Fin.val h; dsimp [jt] at this; omega
          have hne_jp : (⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ≠ jprev := by
            intro h; have hv := congrArg Fin.val h; dsimp [jprev] at hv
            have hmod : ((j.val + k - 1) % k + 1) % k = ((t + k - 1) % k + 1) % k := by rw [hv]
            rw [Nat.mod_add_mod, Nat.mod_add_mod, show j.val + k - 1 + 1 = j.val + k by omega,
              show t + k - 1 + 1 = t + k by omega, Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : j.val < k), Nat.mod_eq_of_lt ht] at hmod
            omega
          refine ⟨(vertex_oldCornerDart hC kC _).trans hvj, ?_, ?_, ?_⟩
          · simp only [Function.Embedding.trans_apply]
            rw [hfn'_old, h1]
            dsimp only
            have hne_hC : e (spoke1 ⟨j.val, by omega⟩).reverse ≠ hC := fun he =>
              hne_jt (hsp1_inj ((Dart.reversal H1).injective (e.injective he)))
            have hne_kC : e (spoke1 ⟨j.val, by omega⟩).reverse ≠ kC := fun he =>
              (hsp1_disj _ _).2 (e.injective he)
            rw [ite_eq_right hne_hC, ite_eq_right hne_kC]
          · simp only [Function.Embedding.trans_apply]
            rw [hfn'_old, h2, ite_eq_right (fun he => hsp1_nrev _ _ (e.injective he)),
              ite_eq_right (fun he => (hsp1_disj _ _).1 (e.injective he))]
          · simp only [Function.Embedding.trans_apply]
            rw [hfn'_old, h3, ite_eq_right (fun he => hcr_disj _ _ he),
              ite_eq_right (fun he => hcr_disj _ _ he)]
        · rw [dite_eq_right hlt]
          have hjt : j.val = t := by omega
          have hj_eq : (⟨j.val, by omega⟩ : Fin k) = jt := Fin.ext hjt
          have hjp_eq : (⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = jprev :=
            Fin.ext (by dsimp [jprev]; rw [hjt])
          rw [hj_eq, hjp_eq]
          refine ⟨by rw [vertex_newCornerDart]; simp [kC, hev, hemb1_a_v],
            hfn'_new,
            by simp only [Function.Embedding.trans_apply]
               rw [hfn'_old, hfn_hm, ite_eq_right hmC_ne_hC, ite_eq_right hmC_ne_kC],
            by simp only [Function.Embedding.trans_apply]
               rw [hfn'_old, hfn_mk, ite_eq_right hne_hk.symm, ite_eq_left rfl]⟩
      · -- Remaining `j ≥ t + 1`:
        intro j hj
        obtain ⟨h1, h2⟩ := hrem j (by omega)
        have hne_jt : j ≠ jt := fun h => by have := congrArg Fin.val h; dsimp [jt] at this; omega
        have hne_jp : (⟨(j.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ≠ jprev := by
          intro h; have hv := congrArg Fin.val h; dsimp [jprev] at hv
          have hmod : ((j.val + k - 1) % k + 1) % k = ((t + k - 1) % k + 1) % k := by rw [hv]
          rw [Nat.mod_add_mod, Nat.mod_add_mod, show j.val + k - 1 + 1 = j.val + k by omega,
            show t + k - 1 + 1 = t + k by omega, Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt ht] at hmod
          omega
        refine ⟨?_, ?_⟩
        · simp only [Function.Embedding.trans_apply]
          rw [hfn'_old, h1, ite_eq_right (fun he => hsp1_nrev _ _ (e.injective he)),
            ite_eq_right (fun he => (hsp1_disj _ _).1 (e.injective he))]
        · simp only [Function.Embedding.trans_apply]
          rw [hfn'_old, h2, ite_eq_right (fun he => (hsp1_disj _ _).2 (e.injective he).symm),
            ite_eq_right (fun he => hne_jp (ha_inj (emb1.injective (e.injective he))))]
      · -- Injectivity of `colRev'`:
        intro i j hij; dsimp only [colRev'] at hij
        split_ifs at hij with hi hj
        · have h1 := congrArg Fin.val (hcr_inj (eStep.injective hij)); dsimp at h1; exact Fin.ext h1
        · exact absurd hij.symm (hcNew_ne_old _)
        · exact absurd hij (hcNew_ne_old _)
        · exact Fin.ext (by omega)
      · -- Disjointness of `colRev'` from `e.trans eStep`:
        intro j d; dsimp only [colRev']
        split_ifs with hlt
        · exact fun h => hcr_disj _ d (eStep.injective h)
        · exact hcNew_ne_old (e d)
  -- Apply Phase 2 with `t = k`:
  obtain ⟨H2, r2, e2, colRev2, hH2v, hH2decl, hr2, he2_v, he2_rev, he2_rot, htri2, _,
    hcr2_inj, hcr2_disj⟩ := hphase2 k le_rfl
  -- Phase 3: Delete all `k` spokes `e2 (spoke1 0), ..., e2 (spoke1 (k-1))`.
  -- Track: for `j < t`, `faceNext (colRev j) = colRev ((j + 1) % k)` (spliced!);
  -- for `j ≥ t`, `faceNext (colRev j) = (spoke j).rev` and `faceNext (spoke j) = colRev (j+1)`;
  -- and at every untouched vertex `≠ v, p j`, `faceNext` is unchanged!
  let spIdx (j : Fin k) : Fin H2.edges.length := (e2 (spoke1 j)).1
  have hspIdx_inj : Function.Injective spIdx := fun i j hij => by
    have hv1 : (e2 (spoke1 i)).vertex = v := (he2_v _).trans (hsp1_v i).1
    have hv2 : (e2 (spoke1 j)).vertex = v := (he2_v _).trans (hsp1_v j).1
    have hv2r : (e2 (spoke1 j)).reverse.vertex = p j := by
      rw [he2_rev, he2_v]; exact (hsp1_v j).2
    have hvp : v ≠ p j := fun heq => by
      have hv_mem : v ∈ G.vertices := by
        have := vertex_mem hG (a ⟨0, by omega⟩)
        rwa [(ha_fib (a ⟨0, by omega⟩)).mpr ⟨⟨0, by omega⟩, rfl⟩] at this
      exact hp_fresh j (heq ▸ hv_mem)
    rcases Dart.eq_or_eq_reverse_of_edge_eq hij with heq | hrev
    · exact hsp1_inj (e2.injective heq)
    · exfalso; exact hvp (hv1.symm.trans ((congrArg Dart.vertex hrev).trans hv2r))
  have hspIdx_ne_old : ∀ (j : Fin k) (d : Dart G), (e2 (emb1 d)).1 ≠ spIdx j := fun j d he => by
    rcases Dart.eq_or_eq_reverse_of_edge_eq he with h1 | h2
    · exact (hsp1_disj j d).1 (e2.injective h1).symm
    · rw [he2_rev] at h2
      exact (hsp1_disj j d).2 (e2.injective h2).symm
  have hspIdx_ne_col : ∀ (j i : Fin k), (colRev2 i).1 ≠ spIdx j := fun j i he => by
    rcases Dart.eq_or_eq_reverse_of_edge_eq he with h1 | h2
    · exact hcr2_disj i (spoke1 j) h1
    · rw [he2_rev] at h2; exact hcr2_disj i (spoke1 j).reverse h2
  -- Notice `htri2` gives `r2.faceNext (e2 (spoke1 j)) = colRev2 ((j + 1) % k)`!
  have hfn2_sp : ∀ j : Fin k,
      r2.faceNext (e2 (spoke1 j)) =
        colRev2 ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := fun j => by
    let j1 : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hprev_j1 : (⟨(j1.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := by
      apply Fin.ext; dsimp [j1]
      by_cases hlt : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt, show j.val + 1 + k - 1 = j.val + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.isLt]
      · have hj : j.val + 1 = k := by omega
        rw [hj, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    have h3 := (htri2 j1).2.2.2
    rwa [hprev_j1] at h3
  have hphase3 : ∀ (t : ℕ) (ht_le : t ≤ k),
      ∃ (H : Graph) (rH : RotationSystem H)
        (e : {d : Dart H2 // ∀ j : Fin t, d.1 ≠ spIdx ⟨j.val, by omega⟩} ≃ Dart H),
        H.vertices = H2.vertices ∧
        (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
        rH.NumericalGenusZero ∧
        (∀ d, (e d).vertex = d.val.vertex) ∧
        (∀ d, (e d).reverse = e ⟨d.val.reverse, d.property⟩) ∧
        -- Untouched `faceNext` on all darts whose `vertex ≠ v` and `reverse.vertex ≠ v` (wait:
        -- any `a, b` with `a.1, b.1 ∉ spIdx` and `r2.faceNext a = b`):
        (∀ a b : {d : Dart H2 // ∀ j : Fin t, d.1 ≠ spIdx ⟨j.val, by omega⟩},
          r2.faceNext a.val = b.val → rH.faceNext (e a) = e b) ∧
        -- Spliced collar links for `j < t`:
        (∀ j : Fin t,
          rH.faceNext (e ⟨colRev2 ⟨j.val, by omega⟩, fun i => hspIdx_ne_col _ _⟩) =
            e ⟨colRev2 ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩,
              fun i => hspIdx_ne_col _ _⟩) := by
    intro t
    induction t with
    | zero =>
      intro _
      let e0 : {d : Dart H2 // ∀ j : Fin 0, d.1 ≠ spIdx ⟨j.val, by omega⟩} ≃ Dart H2 :=
        ⟨fun d => d.val, fun d => ⟨d, fun j => j.elim0⟩, fun _ => rfl, fun _ => rfl⟩
      refine ⟨H2, r2, e0, rfl, hH2decl, hr2, fun _ => rfl, fun _ => rfl, fun _ _ h => h,
        fun j => j.elim0⟩
    | succ t ih =>
      intro ht
      obtain ⟨H, rH, e, hHv, hHdecl, hrH, hev, herev, hfn_old, hspliced⟩ := ih (by omega)
      let jt : Fin k := ⟨t, ht⟩
      have hsp_mem : ∀ j : Fin t, (e2 (spoke1 jt)).1 ≠ spIdx ⟨j.val, by omega⟩ := fun j he => by
        have := congrArg Fin.val (hspIdx_inj he); dsimp [jt] at this; omega
      let spDart : Dart H := e ⟨e2 (spoke1 jt), hsp_mem⟩
      let spRevDart : Dart H := e ⟨(e2 (spoke1 jt)).reverse, hsp_mem⟩
      have hspRev_eq : spDart.reverse = spRevDart := herev _
      -- Delete edge `spDart.1` from `(H, rH)`!
      obtain ⟨H', rH', eDel, hH'v, _, hH'decl, hrH', heDel_v, heDel_rev, hfn_keep, hfn_splice⟩ :=
        deleteEdge_rotation rH hHdecl hrH spDart.1
      have hne_sp_iff : ∀ d : {d : Dart H2 // ∀ j : Fin t, d.1 ≠ spIdx ⟨j.val, by omega⟩},
          (e d).1 ≠ spDart.1 ↔ d.val.1 ≠ spIdx jt := fun d => by
        constructor
        · intro hne heq
          rcases Dart.eq_or_eq_reverse_of_edge_eq heq with h1 | h2
          · exact hne (congrArg Prod.fst (congrArg e (Subtype.ext h1)))
          · have h2' : (e d).1 = spDart.reverse.1 :=
              congrArg (fun x : Dart H => x.1) ((congrArg e (Subtype.ext h2)).trans hspRev_eq.symm)
            exact hne h2'
        · intro hne heq
          rcases Dart.eq_or_eq_reverse_of_edge_eq heq with h1 | h2
          · exact hne (congrArg Prod.fst (congrArg Subtype.val (e.injective h1)))
          · rw [hspRev_eq] at h2
            have h2' : d.val.1 = (e2 (spoke1 jt)).reverse.1 :=
              congrArg (fun x : Dart H2 => x.1) (congrArg Subtype.val (e.injective h2))
            exact hne h2'
      let e' : {d : Dart H2 // ∀ j : Fin (t + 1), d.1 ≠ spIdx ⟨j.val, by omega⟩} ≃ Dart H' :=
        { toFun := fun d =>
            let d0 : {d : Dart H2 // ∀ j : Fin t, d.1 ≠ spIdx ⟨j.val, by omega⟩} :=
              ⟨d.val, fun j => d.property ⟨j.val, by omega⟩⟩
            eDel ⟨e d0, (hne_sp_iff d0).mpr (d.property ⟨t, Nat.lt_succ_self t⟩)⟩
          invFun := fun y =>
            let x := eDel.symm y
            let d0 := e.symm x.val
            ⟨d0.val, fun j => by
              by_cases hlt : j.val < t
              · exact d0.property ⟨j.val, hlt⟩
              · have hj : j.val = t := by omega
                have hne : (e d0).1 ≠ spDart.1 := by simpa [d0] using x.property
                have := (hne_sp_iff d0).mp hne
                rwa [show (⟨j.val, by omega⟩ : Fin k) = jt from Fin.ext hj]⟩
          left_inv := fun d => by
            apply Subtype.ext
            dsimp only
            rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          right_inv := fun y => by
            apply eDel.symm.injective; apply Subtype.ext
            dsimp only
            rw [Equiv.symm_apply_apply]
            exact e.apply_symm_apply (eDel.symm y).val }
      refine ⟨H', rH', e', hH'v.trans hHv, hH'decl, hrH',
        fun d => (heDel_v _).trans (hev _),
        fun d => (heDel_rev _).trans (congrArg eDel (Subtype.ext (herev _))),
        fun a b hab => hfn_keep _ _ (hfn_old _ _ hab),
        fun j => ?_⟩
      by_cases hlt : j.val < t
      · exact hfn_keep _ _ (hspliced ⟨j.val, hlt⟩)
      · have hj : j.val = t := by omega
        have hjeq : (⟨j.val, by omega⟩ : Fin k) = jt := Fin.ext hj
        have h1 : rH.faceNext (e ⟨colRev2 jt, fun i => hspIdx_ne_col _ _⟩) =
            (spDart.1, !spDart.2) := by
          have htri_jt : r2.faceNext (colRev2 jt) = (e2 (spoke1 jt)).reverse := by
            rw [he2_rev]; exact (htri2 jt).2.1
          have hstep1 := hfn_old ⟨colRev2 jt, fun i => hspIdx_ne_col _ _⟩
            ⟨(e2 (spoke1 jt)).reverse, hsp_mem⟩ htri_jt
          exact hstep1.trans hspRev_eq.symm
        have h2 : rH.faceNext (spDart.1, !!spDart.2) =
            e ⟨colRev2 ⟨(t + 1) % k, Nat.mod_lt _ (by omega)⟩, fun i => hspIdx_ne_col _ _⟩ := by
          rw [Bool.not_not]
          exact hfn_old ⟨e2 (spoke1 jt), hsp_mem⟩
            ⟨colRev2 ⟨(t + 1) % k, Nat.mod_lt _ (by omega)⟩, fun i => hspIdx_ne_col _ _⟩
            (hfn2_sp jt)
        have hs := hfn_splice ⟨e ⟨colRev2 jt, fun i => hspIdx_ne_col _ _⟩,
            (hne_sp_iff _).mpr (hspIdx_ne_col jt jt)⟩
          ⟨e ⟨colRev2 ⟨(t + 1) % k, Nat.mod_lt _ (by omega)⟩, fun i => hspIdx_ne_col _ _⟩,
            (hne_sp_iff _).mpr (hspIdx_ne_col jt _)⟩ (!spDart.2) h1 h2
        change rH'.faceNext (eDel ⟨e ⟨colRev2 ⟨j.val, _⟩, _⟩, _⟩) =
          eDel ⟨e ⟨colRev2 ⟨(j.val + 1) % k, _⟩, _⟩, _⟩
        have harg1 : (⟨j.val, by omega⟩ : Fin k) = jt := hjeq
        have harg2 : (⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨(t + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by simp [hj])
        simpa only [harg1, harg2] using hs
  -- Apply Phase 3 with `t = k`:
  obtain ⟨H3, r3, e3, hH3v, hH3decl, hr3, he3_v, he3_rev, hfn3_old, hfn3_col⟩ := hphase3 k le_rfl
  let embAll : Dart G ↪ Dart H3 :=
    ⟨fun d => e3 ⟨e2 (emb1 d), fun j => hspIdx_ne_old j d⟩,
      fun x y hxy => emb1.injective (e2.injective (congrArg Subtype.val (e3.injective hxy)))⟩
  -- Rotate `colRev` by 1 so `collar j = e3 (colRev2 ((j + 1) % k))` has vertex `p j`!
  let collar : Fin k → Dart H3 := fun j =>
    e3 ⟨colRev2 ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩, fun i => hspIdx_ne_col _ _⟩
  have hcol_v : ∀ j : Fin k, (collar j).vertex = p j := fun j => by
    dsimp only [collar]
    rw [he3_v, (htri2 ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩).1]
    congr 1; apply Fin.ext; dsimp only
    by_cases hlt : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hlt, show j.val + 1 + k - 1 = j.val + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.isLt]
    · have hj : j.val + 1 = k := by omega
      rw [hj, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hcol_inj : Function.Injective collar := fun i j hij =>
    hp_inj ((hcol_v i).symm.trans ((congrArg Dart.vertex hij).trans (hcol_v j)))
  -- Prove `r3.faceNext (embAll d) = embAll (r.faceNext d)` for `d.reverse.vertex ≠ v`!
  have hfn3_untouch : ∀ d : Dart G, d.reverse.vertex ≠ v →
      r3.faceNext (embAll d) = embAll (r.faceNext d) := by
    intro d hdrv
    have hdrv_not_p : ∀ j : Fin k, (emb1 d.reverse).vertex ≠ p j := fun j he => by
      rw [hemb1_nv d.reverse hdrv] at he
      exact hp_fresh j (he ▸ vertex_mem hG d.reverse)
    have hrot_d : r1.rotate (emb1 (r.faceNext d)) = emb1 d.reverse := by
      have hfn_v : (r.faceNext d).vertex ≠ v := by
        have h1 : (r.faceNext d).vertex = d.reverse.vertex := by
          have := r.vertex_rotate (r.rotate.symm d.reverse)
          rw [r.rotate.apply_symm_apply] at this; exact this.symm
        exact h1.symm ▸ hdrv
      rw [huntouch1 (r.faceNext d) hfn_v]
      change emb1 (r.rotate (r.rotate.symm d.reverse)) = emb1 d.reverse
      rw [r.rotate.apply_symm_apply]
    have hrot2_d : r2.rotate (e2 (emb1 (r.faceNext d))) = e2 (emb1 d.reverse) := by
      have hfn_not_p : ∀ j : Fin k, (emb1 (r.faceNext d)).vertex ≠ p j := fun j he => by
        have hfn_v : (r.faceNext d).vertex ≠ v := by
          have := r.vertex_rotate (r.rotate.symm d.reverse)
          rw [r.rotate.apply_symm_apply] at this; exact this.symm ▸ hdrv
        rw [hemb1_nv _ hfn_v] at he
        exact hp_fresh j (he ▸ vertex_mem hG (r.faceNext d))
      rw [he2_rot _ hfn_not_p, hrot_d]
    have hfn2_d : r2.faceNext (e2 (emb1 d)) = e2 (emb1 (r.faceNext d)) := by
      change r2.rotate.symm (e2 (emb1 d)).reverse = _
      apply r2.rotate.injective
      rw [r2.rotate.apply_symm_apply, hrot2_d, he2_rev, hemb1_rev]
    exact hfn3_old ⟨e2 (emb1 d), _⟩ ⟨e2 (emb1 (r.faceNext d)), _⟩ hfn2_d
  have hrot3_untouch : ∀ d : Dart G, d.vertex ≠ v → r3.rotate (embAll d) = embAll (r.rotate d) := by
    intro d hdv
    apply r3.rotate.symm.injective
    rw [r3.rotate.symm_apply_apply, rotate_symm_eq_faceNext_rev]
    have hrev : (embAll (r.rotate d)).reverse = embAll (r.rotate d).reverse :=
      (he3_rev _).trans (congrArg e3 (Subtype.ext ((he2_rev _).trans (congrArg e2 (hemb1_rev _)))))
    rw [hrev, hfn3_untouch (r.rotate d).reverse
      (by rw [Dart.reverse_reverse, r.vertex_rotate]; exact hdv)]
    congr 1; symm
    change r.rotate.symm (r.rotate d).reverse.reverse = d
    rw [Dart.reverse_reverse, r.rotate.symm_apply_apply]
  refine ⟨H3, r3, embAll, collar, hH3decl, hr3,
    fun u => by rw [hH3v, hH2v, hH1verts],
    fun d => (he3_rev _).trans
      (congrArg e3 (Subtype.ext ((he2_rev _).trans (congrArg e2 (hemb1_rev _))))),
    fun j => (he3_v _).trans ((he2_v _).trans (hemb1_a_v j)),
    fun d hd => (he3_v _).trans ((he2_v _).trans (hemb1_nv d hd)),
    hrot3_untouch,
    fun d _ hdrv => hfn3_untouch d hdrv,
    ?_, hcol_v⟩
  -- Prove `IsFaceCycle r3 ((List.finRange k).map collar)`:
  refine (isFaceCycle_iff r3 _).mpr
    ⟨by simp; omega, (List.nodup_finRange k).map hcol_inj, fun idx => ?_⟩
  have hlen : ((List.finRange k).map collar).length = k := by simp
  have hi : idx.val < k := by omega
  have hmod : (idx.val + 1) % ((List.finRange k).map collar).length = (idx.val + 1) % k := by simp
  rw [List.getElem_map, List.getElem_finRange]
  simp only [collar, Fin.val_cast]
  have hstep := hfn3_col ⟨(idx.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  dsimp only at hstep
  rw [hstep]
  symm
  have hidx_mod : (idx.val + 1) % k < ((List.finRange k).map collar).length := by
    simp only [List.length_map, List.length_finRange]; exact Nat.mod_lt _ (by omega)
  refine (getElem_eq_of_idx _ hidx_mod hmod).trans ?_
  rw [List.getElem_map, List.getElem_finRange]
  simp only [collar, Fin.val_cast, Nat.mod_add_mod]

/-! ### 4. Triangular-Grid Outer-Face Rotation System -/

/-- Explicit clockwise boundary vertex list of `triGrid M N` (`M, N ≥ 2`), starting at `(M - 1, 0)`
going up the left column, right across the top row, down the right column, and left across the
bottom row. Total length is `2 * (M - 1) + 2 * (N - 1)`. -/
@[expose]
def triGridPerimVerts (M N : ℕ) : List ℕ :=
  ((List.finRange (M - 1)).map fun i => (M - 1 - i.val) * N) ++
  ((List.finRange (N - 1)).map fun j => j.val) ++
  ((List.finRange (M - 1)).map fun i => i.val * N + (N - 1)) ++
  ((List.finRange (N - 1)).map fun j => (M - 1) * N + (N - 1 - j.val))

lemma triGridPerimVerts_length (M N : ℕ) :
    (triGridPerimVerts M N).length = 2 * (M - 1) + 2 * (N - 1) := by
  simp [triGridPerimVerts]; omega

lemma triGridPerimVerts_lt (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N)
    {u : ℕ} (hu : u ∈ triGridPerimVerts M N) : u < M * N := by
  simp only [triGridPerimVerts, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hu
  rcases hu with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩
  · have h1 : M - 1 - i.val < M := by omega
    calc (M - 1 - i.val) * N ≤ (M - 1) * N := Nat.mul_le_mul_right N (by omega)
      _ < M * N := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · calc j.val < N := by omega
      _ = 1 * N := (one_mul N).symm
      _ ≤ M * N := Nat.mul_le_mul_right N (by omega)
  · calc i.val * N + (N - 1) < (i.val + 1) * N := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ M * N := Nat.mul_le_mul_right N (by omega)
  · calc (M - 1) * N + (N - 1 - j.val) < (M - 1) * N + N := by omega
      _ = (M - 1 + 1) * N := by rw [Nat.add_mul, one_mul]
      _ = M * N := by congr 1; omega

lemma triGridPerimVerts_nodup (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) :
    (triGridPerimVerts M N).Nodup := by
  have h1 : ((List.finRange (M - 1)).map fun i => (M - 1 - i.val) * N).Nodup := by
    refine (List.nodup_finRange _).map fun a b hab => Fin.ext ?_
    have hmul := Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) hab
    omega
  have h2 : ((List.finRange (N - 1)).map fun j => j.val).Nodup :=
    (List.nodup_finRange _).map fun a b hab => Fin.ext hab
  have h3 : ((List.finRange (M - 1)).map fun i => i.val * N + (N - 1)).Nodup := by
    refine (List.nodup_finRange _).map fun a b hab => Fin.ext ?_
    have hmul : a.val * N = b.val * N := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < N) hmul
  have h4 : ((List.finRange (N - 1)).map fun j => (M - 1) * N + (N - 1 - j.val)).Nodup := by
    refine (List.nodup_finRange _).map fun a b hab => Fin.ext ?_
    omega
  have hdisj12 : ∀ x ∈ ((List.finRange (M - 1)).map fun i => (M - 1 - i.val) * N),
      x ∉ ((List.finRange (N - 1)).map fun j => j.val) := by
    intro x hx hy
    simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
    obtain ⟨i, rfl⟩ := hx; obtain ⟨j, hj⟩ := hy
    have : 1 * N ≤ (M - 1 - i.val) * N := Nat.mul_le_mul_right N (by omega)
    omega
  have hdisj13 : ∀ x ∈ ((List.finRange (M - 1)).map fun i => (M - 1 - i.val) * N),
      x ∉ ((List.finRange (M - 1)).map fun i => i.val * N + (N - 1)) := by
    intro x hx hy
    simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
    obtain ⟨i, rfl⟩ := hx; obtain ⟨k, hk⟩ := hy
    have hmod := congrArg (· % N) hk
    rw [Nat.mul_mod_left, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  have hdisj23 : ∀ x ∈ ((List.finRange (N - 1)).map fun j => j.val),
      x ∉ ((List.finRange (M - 1)).map fun i => i.val * N + (N - 1)) := by
    intro x hx hy
    simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
    obtain ⟨j, rfl⟩ := hx; obtain ⟨i, hi⟩ := hy
    have : 0 ≤ i.val * N := Nat.zero_le _
    omega
  have hdisj14 : ∀ x ∈ ((List.finRange (M - 1)).map fun i => (M - 1 - i.val) * N),
      x ∉ ((List.finRange (N - 1)).map fun j => (M - 1) * N + (N - 1 - j.val)) := by
    intro x hx hy
    simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
    obtain ⟨i, rfl⟩ := hx; obtain ⟨j, hj⟩ := hy
    have : (M - 1 - i.val) * N ≤ (M - 1) * N := Nat.mul_le_mul_right N (by omega)
    omega
  have hdisj24 : ∀ x ∈ ((List.finRange (N - 1)).map fun j => j.val),
      x ∉ ((List.finRange (N - 1)).map fun j => (M - 1) * N + (N - 1 - j.val)) := by
    intro x hx hy
    simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
    obtain ⟨j, rfl⟩ := hx; obtain ⟨k, hk⟩ := hy
    have : 1 * N ≤ (M - 1) * N := Nat.mul_le_mul_right N (by omega)
    omega
  have hdisj34 : ∀ x ∈ ((List.finRange (M - 1)).map fun i => i.val * N + (N - 1)),
      x ∉ ((List.finRange (N - 1)).map fun j => (M - 1) * N + (N - 1 - j.val)) := by
    intro x hx hy
    simp only [List.mem_map, List.mem_finRange, true_and] at hx hy
    obtain ⟨i, rfl⟩ := hx; obtain ⟨j, hj⟩ := hy
    have h1 : (i.val + 1) * N ≤ (M - 1) * N := Nat.mul_le_mul_right N (by omega)
    rw [Nat.add_mul, one_mul] at h1
    omega
  simp only [triGridPerimVerts, List.nodup_append, List.mem_append]
  refine ⟨⟨⟨h1, h2, fun a ha b hb h => hdisj12 a ha (h ▸ hb)⟩, h3, ?_⟩, h4, ?_⟩
  · rintro a (ha | ha) b hb rfl
    · exact hdisj13 a ha hb
    · exact hdisj23 a ha hb
  · rintro a ((ha | ha) | ha) b hb rfl
    · exact hdisj14 a ha hb
    · exact hdisj24 a ha hb
    · exact hdisj34 a ha hb

private lemma mem_edges_of_dart {G : Graph} (d : Dart G) :
    (d.vertex, d.reverse.vertex) ∈ G.edges ∨ (d.reverse.vertex, d.vertex) ∈ G.edges := by
  rcases d with ⟨⟨idx, hidx⟩, b⟩
  have hmem : G.edges[idx] ∈ G.edges := List.getElem_mem hidx
  have h1 : Dart.vertex (G := G) (⟨idx, hidx⟩, false) = (G.edges[idx]).1 := by
    change (G.edges.getD idx (0, 0)).1 = _; rw [List.getD_eq_getElem _ _ hidx]
  have h2 : Dart.vertex (G := G) (⟨idx, hidx⟩, true) = (G.edges[idx]).2 := by
    change (G.edges.getD idx (0, 0)).2 = _; rw [List.getD_eq_getElem _ _ hidx]
  cases b
  · left
    rw [h1, show Dart.reverse (G := G) (⟨idx, hidx⟩, false) = (⟨idx, hidx⟩, true) from rfl, h2]
    exact hmem
  · right
    rw [show Dart.reverse (G := G) (⟨idx, hidx⟩, true) = (⟨idx, hidx⟩, false) from rfl, h1, h2]
    exact hmem

private lemma mem_edges_preserved {G H : Graph} (emb : Dart G → Dart H)
    (hv : ∀ d : Dart G, (emb d).vertex = d.vertex)
    (hrev : ∀ d : Dart G, (emb d).reverse = emb d.reverse)
    {a b : ℕ} (hab : (a, b) ∈ G.edges ∨ (b, a) ∈ G.edges) :
    (a, b) ∈ H.edges ∨ (b, a) ∈ H.edges := by
  have hone : ∀ x y : ℕ, (x, y) ∈ G.edges → (x, y) ∈ H.edges ∨ (y, x) ∈ H.edges := fun x y hxy => by
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hxy
    let d : Dart G := (⟨idx, hidx⟩, false)
    have hdv : d.vertex = x := by
      change (G.edges.getD idx (0, 0)).1 = x; rw [List.getD_eq_getElem _ _ hidx, hget]
    have hdrv : d.reverse.vertex = y := by
      change (G.edges.getD idx (0, 0)).2 = y; rw [List.getD_eq_getElem _ _ hidx, hget]
    have hm := mem_edges_of_dart (emb d)
    rwa [hv d, hrev d, hv d.reverse, hdv, hdrv] at hm
  rcases hab with h | h
  · exact hone a b h
  · exact (hone b a h).symm

/-- Inductive construction of a genus-zero rotation system on `triGrid M N` (`M, N ≥ 2`) together
with an explicit outer `IsFaceCycle` whose vertex sequence is `triGridPerimVerts M N`. -/
theorem triGrid_outerFace_rotation (M N : ℕ) (hM : 2 ≤ M) (hN : 2 ≤ N) :
    ∃ (H : Graph) (rH : RotationSystem H) (perim : List (Dart H)),
      (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
      rH.NumericalGenusZero ∧
      (∀ u, u ∈ H.vertices ↔ u < M * N) ∧
      (∀ u v : Fin (M * N), (triGrid M N).Adj u v →
        (u.val, v.val) ∈ H.edges ∨ (v.val, u.val) ∈ H.edges) ∧
      IsFaceCycle rH perim ∧
      perim.map Dart.vertex = triGridPerimVerts M N := by
  classical
  -- Step 1: Build Row 0 (`1 × c` path on `0, ..., c - 1`) for `2 ≤ c ≤ N`.
  have hrow0 : ∀ c : ℕ, 2 ≤ c → c ≤ N →
      ∃ (H : Graph) (rH : RotationSystem H) (top bot : List (Dart H)),
        (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
        rH.NumericalGenusZero ∧
        (∀ u, u ∈ H.vertices ↔ u < c) ∧
        (∀ j : ℕ, j + 1 < c → (j, j + 1) ∈ H.edges ∨ (j + 1, j) ∈ H.edges) ∧
        IsFaceCycle rH (top ++ bot) ∧
        top.map Dart.vertex = (List.finRange (c - 1)).map (fun j => j.val) ∧
        bot.map Dart.vertex = (List.finRange (c - 1)).map (fun j => c - 1 - j.val) := by
    intro c hc
    induction c with
    | zero => omega
    | succ c ih =>
      intro hcN
      by_cases hc1 : c = 1
      · subst hc1
        obtain ⟨rK, hrK, hKdecl, hfcK, hv0, hv1⟩ := k2_rotation 0 1 (by omega)
        refine ⟨⟨[0, 1], [(0, 1)]⟩, rK, [(⟨0, by simp⟩, false)], [(⟨0, by simp⟩, true)],
          hKdecl, hrK, fun u => by simp; omega, fun j hj => by
            have : j = 0 := by omega
            subst this; exact Or.inl (by simp),
          hfcK,
          by simp only [List.finRange_succ, List.finRange_zero, List.map_nil,
              List.map_cons, Fin.val_zero]; exact congrArg (· :: []) hv0,
          by simp only [List.finRange_succ, List.finRange_zero, List.map_nil,
              List.map_cons, Fin.val_zero]; exact congrArg (· :: []) hv1⟩
      · obtain ⟨H, rH, top, bot, hHdecl, hrH, hHv, hHcov, hfc, htop, hbot⟩ :=
          ih (by omega) (by omega)
        have hbot_ne : bot ≠ [] := fun h => by
          have := congrArg List.length hbot; simp [h] at this; omega
        obtain ⟨b0, bot_t, hbot_eq⟩ := List.exists_cons_of_ne_nil hbot_ne
        have hb0_v : b0.vertex = c - 1 := by
          have := congrArg List.head? hbot
          rw [hbot_eq, List.map_cons, List.head?_cons, List.head?_map,
            head?_finRange (by omega : 0 < c - 1)] at this
          simpa using Option.some.inj this
        have hfc_rot : IsFaceCycle rH (b0 :: (bot_t ++ top)) := by
          have h1 := isFaceCycle_rotate_append hfc
          rwa [hbot_eq, List.cons_append] at h1
        have hc_fresh : c ∉ H.vertices := by rw [hHv]; omega
        obtain ⟨H', rH', e, d_vw, d_wv, _, hH'decl, hrH', hev, herev, _, hvw_v, hwv_v, hvw_rev,
          hH'verts, hfc'⟩ := addPendant_rotation rH hHdecl hrH b0 (bot_t ++ top) hfc_rot c hc_fresh
        have htop_map : (top.map fun x => (e x).val).map Dart.vertex = top.map Dart.vertex := by
          simp [List.map_map, Function.comp_def, hev]
        have hbot_map : (bot.map fun x => (e x).val).map Dart.vertex = bot.map Dart.vertex := by
          simp [List.map_map, Function.comp_def, hev]
        have hfc'' : IsFaceCycle rH'
            ((top.map (fun x => (e x).val) ++ [d_vw]) ++
              (d_wv :: bot.map (fun x => (e x).val))) := by
          have h1 : (e b0).val :: (bot_t ++ top).map (fun x => (e x).val) ++ [d_vw, d_wv] =
              bot.map (fun x => (e x).val) ++
                ((top.map (fun x => (e x).val) ++ [d_vw]) ++ [d_wv]) := by
            rw [hbot_eq]; simp [List.map_append, List.append_assoc]
          rw [h1] at hfc'
          have h2 := isFaceCycle_rotate_append hfc'
          have h3 : ((top.map (fun x => (e x).val) ++ [d_vw]) ++ [d_wv]) ++
                bot.map (fun x => (e x).val) =
              (top.map (fun x => (e x).val) ++ [d_vw]) ++
                (d_wv :: bot.map (fun x => (e x).val)) := by
            simp [List.append_assoc]
          rwa [h3] at h2
        have hcov' : ∀ j : ℕ, j + 1 < c + 1 → (j, j + 1) ∈ H'.edges ∨ (j + 1, j) ∈ H'.edges := by
          intro j hj
          by_cases hlt : j + 1 < c
          · exact mem_edges_preserved (fun x => (e x).val) hev herev (hHcov j hlt)
          · have hj_eq : j = c - 1 := by omega
            have hj1 : j + 1 = c := by omega
            have hm := mem_edges_of_dart d_vw
            rwa [hvw_rev, hvw_v, hb0_v, hwv_v, ← hj_eq, ← hj1] at hm
        refine ⟨H', rH', top.map (fun x => (e x).val) ++ [d_vw],
          d_wv :: bot.map (fun x => (e x).val), hH'decl, hrH',
          fun u => by rw [hH'verts, hHv]; omega, hcov', hfc'', ?_, ?_⟩
        · rw [List.map_append, htop_map, htop, List.map_singleton, hvw_v, hb0_v]
          have hsub : c + 1 - 1 = (c - 1) + 1 := by omega
          rw [hsub, List.finRange_succ_last, List.map_append, List.map_map]
          simp [Function.comp_def]
        · rw [List.map_cons, hbot_map, hbot, hwv_v]
          have hsub : c + 1 - 1 = (c - 1) + 1 := by omega
          rw [hsub, List.finRange_succ, List.map_cons, List.map_map]
          refine congrArg₂ List.cons (by simp; omega)
            (List.map_congr_left fun j _ => by dsimp; omega)
  -- Step 2: Induct on the number of rows `R` (`1 ≤ R ≤ M`).
  have hrows : ∀ R : ℕ, 1 ≤ R → R ≤ M →
      ∃ (H : Graph) (rH : RotationSystem H) (frame bot : List (Dart H)),
        (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
        rH.NumericalGenusZero ∧
        (∀ u, u ∈ H.vertices ↔ u < R * N) ∧
        (∀ r c : ℕ, r < R → c + 1 < N →
          (r * N + c, r * N + c + 1) ∈ H.edges ∨ (r * N + c + 1, r * N + c) ∈ H.edges) ∧
        (∀ r c : ℕ, r + 1 < R → c < N →
          (r * N + c, (r + 1) * N + c) ∈ H.edges ∨ ((r + 1) * N + c, r * N + c) ∈ H.edges) ∧
        (∀ r c : ℕ, r + 1 < R → c + 1 < N →
          (r * N + c, (r + 1) * N + c + 1) ∈ H.edges ∨
          ((r + 1) * N + c + 1, r * N + c) ∈ H.edges) ∧
        IsFaceCycle rH (frame ++ bot) ∧
        frame.map Dart.vertex =
          ((List.finRange (R - 1)).map fun i => (R - 1 - i.val) * N) ++
          ((List.finRange (N - 1)).map fun j => j.val) ++
          ((List.finRange (R - 1)).map fun i => i.val * N + (N - 1)) ∧
        bot.map Dart.vertex =
          (List.finRange (N - 1)).map fun j => (R - 1) * N + (N - 1 - j.val) := by
    intro R hR
    induction R with
    | zero => omega
    | succ R ih =>
      intro hRM
      by_cases hR0 : R = 0
      · subst hR0
        obtain ⟨H, rH, top, bot, hHdecl, hrH, hHv, hcov, hfc, htop, hbot⟩ := hrow0 N hN le_rfl
        refine ⟨H, rH, top, bot, hHdecl, hrH, fun u => by simpa using hHv u,
          fun r c hr hc => by
            have : r = 0 := by omega
            subst this; simpa using hcov c hc,
          fun r _ hr _ => by omega,
          fun r _ hr _ => by omega,
          hfc, by simpa using htop, by simpa using hbot⟩
      · obtain ⟨H0, r0, frame0, bot0, hH0decl, hr0, hH0v, hHor0, hVer0, hDiag0, hfc0,
          hfr0, hbot0⟩ := ih (by omega) (by omega)
        -- Step 2a: Attach vertex `(R, 0) = R * N` to `(R - 1, 0)` at head of `frame0`.
        have hfr0_ne : frame0 ≠ [] := fun h => by
          have := congrArg List.length hfr0; simp [h] at this; omega
        obtain ⟨f0, fr_t, hfr0_eq⟩ := List.exists_cons_of_ne_nil hfr0_ne
        have hf0_v : f0.vertex = (R - 1) * N := by
          have := congrArg List.head? hfr0
          rw [hfr0_eq, List.map_cons, List.head?_cons] at this
          by_cases hR1 : R = 1
          · subst hR1
            have h1 : (1 - 1 : ℕ) = 0 := rfl
            rw [h1, List.finRange_zero, List.map_nil, List.map_nil, List.nil_append,
              List.append_nil, List.head?_map, head?_finRange (by omega : 0 < N - 1)] at this
            simpa using Option.some.inj this
          · have hne1 : ((List.finRange (R - 1)).map fun i => (R - 1 - i.val) * N) ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; omega
            rw [List.append_assoc, List.head?_append_of_ne_nil _ hne1,
              List.head?_map, head?_finRange (by omega : 0 < R - 1)] at this
            simpa using Option.some.inj this
        have hRN_fresh : R * N ∉ H0.vertices := by rw [hH0v]; omega
        have hfc0_cons : IsFaceCycle r0 (f0 :: (fr_t ++ bot0)) := by
          rwa [hfr0_eq, List.cons_append] at hfc0
        obtain ⟨H1, r1, e1, d_vw1, d_wv1, _, hH1decl, hr1, he1v, he1rev, _, hvw1_v, hwv1_v,
          hvw1_rev, hH1v, hfc1⟩ :=
          addPendant_rotation r0 hH0decl hr0 f0 (fr_t ++ bot0) hfc0_cons (R * N) hRN_fresh
        -- Step 2b: Inner induction on `c : ℕ` (`0 ≤ c ≤ N - 1`) building Row `R` left-to-right!
        have hinner : ∀ c : ℕ, c ≤ N - 1 →
            ∃ (H : Graph) (rH : RotationSystem H) (newBot newLeftFrame remBot : List (Dart H))
              (bridge : Dart H),
              (∀ u ∈ H.incidenceVertices, u ∈ H.vertices) ∧
              rH.NumericalGenusZero ∧
              (∀ u, u ∈ H.vertices ↔ u < R * N + c + 1) ∧
              (∀ r j : ℕ, r < R → j + 1 < N →
                (r * N + j, r * N + j + 1) ∈ H.edges ∨ (r * N + j + 1, r * N + j) ∈ H.edges) ∧
              (∀ j : ℕ, j < c →
                (R * N + j, R * N + j + 1) ∈ H.edges ∨ (R * N + j + 1, R * N + j) ∈ H.edges) ∧
              (∀ r j : ℕ, r + 1 < R → j < N →
                (r * N + j, (r + 1) * N + j) ∈ H.edges ∨ ((r + 1) * N + j, r * N + j) ∈ H.edges) ∧
              (∀ j : ℕ, j ≤ c →
                ((R - 1) * N + j, R * N + j) ∈ H.edges ∨
                (R * N + j, (R - 1) * N + j) ∈ H.edges) ∧
              (∀ r j : ℕ, r + 1 < R → j + 1 < N →
                (r * N + j, (r + 1) * N + j + 1) ∈ H.edges ∨
                ((r + 1) * N + j + 1, r * N + j) ∈ H.edges) ∧
              (∀ j : ℕ, j < c →
                ((R - 1) * N + j, R * N + j + 1) ∈ H.edges ∨
                (R * N + j + 1, (R - 1) * N + j) ∈ H.edges) ∧
              IsFaceCycle rH (newBot ++ newLeftFrame ++ remBot ++ [bridge]) ∧
              newBot.map Dart.vertex = (List.finRange c).map (fun j => R * N + (c - j.val)) ∧
              newLeftFrame.map Dart.vertex = R * N :: frame0.map Dart.vertex ∧
              remBot.map Dart.vertex =
                (List.finRange (N - 1 - c)).map (fun j => (R - 1) * N + (N - 1 - j.val)) ∧
              bridge.vertex = (R - 1) * N + c := by
          intro c
          induction c with
          | zero =>
            intro _
            have hfc1' : IsFaceCycle r1
                ([] ++ (d_wv1 :: frame0.map (fun x => (e1 x).val)) ++
                  bot0.map (fun x => (e1 x).val) ++ [d_vw1]) := by
              have h1 : (e1 f0).val :: (fr_t ++ bot0).map (fun x => (e1 x).val) ++ [d_vw1, d_wv1] =
                  (frame0.map (fun x => (e1 x).val) ++ bot0.map (fun x => (e1 x).val) ++ [d_vw1]) ++
                    [d_wv1] := by
                rw [hfr0_eq]; simp [List.map_append, List.append_assoc]
              rw [h1] at hfc1
              simpa [List.append_assoc] using isFaceCycle_rotate_append hfc1
            refine ⟨H1, r1, [], d_wv1 :: frame0.map (fun x => (e1 x).val),
              bot0.map (fun x => (e1 x).val), d_vw1,
              hH1decl, hr1, fun u => by rw [hH1v, hH0v]; omega,
              fun r j hr hj =>
                mem_edges_preserved (fun x => (e1 x).val) he1v he1rev (hHor0 r j hr hj),
              fun _ hj => by omega,
              fun r j hr hj =>
                mem_edges_preserved (fun x => (e1 x).val) he1v he1rev (hVer0 r j hr hj),
              fun j hj => by
                have hj0 : j = 0 := by omega
                subst hj0
                have hm := mem_edges_of_dart d_vw1
                rwa [hvw1_rev, hvw1_v, hf0_v, hwv1_v] at hm,
              fun r j hr hj =>
                mem_edges_preserved (fun x => (e1 x).val) he1v he1rev (hDiag0 r j hr hj),
              fun _ hj => by omega,
              hfc1', by simp,
              by simp [hwv1_v, List.map_map, Function.comp_def, he1v],
              by simpa [List.map_map, Function.comp_def, he1v] using hbot0,
              by rw [hvw1_v, hf0_v]; omega⟩
          | succ c ihc =>
            intro hcN
            obtain ⟨H, rH, newBot, newLeftFrame, remBot, bridge, hHdecl, hrH, hHv,
              hHor, hHorR, hVer, hVerR, hDiag, hDiagR, hfc, hNB, hNLF, hRB, hbrv⟩ := ihc (by omega)
            -- Split off the last dart `top_e` of `remBot` (whose vertex is `(R - 1) * N + c + 1`)!
            have hRB_ne : remBot ≠ [] := fun h => by
              have := congrArg List.length hRB; simp [h] at this; omega
            let remBot' := remBot.dropLast
            let top_e : Dart H := remBot.getLast hRB_ne
            have hRB_eq : remBot = remBot' ++ [top_e] := (List.dropLast_append_getLast hRB_ne).symm
            have hRB_len : remBot.length = N - 1 - c := by
              have := congrArg List.length hRB; simpa using this
            have htop_e_v : top_e.vertex = (R - 1) * N + (c + 1) := by
              have h1 : (remBot.map Dart.vertex)[N - 2 - c]'(by simp [hRB_len]; omega) =
                  top_e.vertex := by
                rw [List.getElem_map]
                congr 1; dsimp only [top_e]
                rw [List.getLast_eq_getElem]
                exact getElem_eq_of_idx _ _ (by omega)
              rw [← h1]
              have h2 := congrArg (fun L : List ℕ => L[N - 2 - c]?) hRB
              rw [List.getElem?_eq_getElem (by simp [hRB_len]; omega),
                List.getElem?_eq_getElem (by simp; omega)] at h2
              have h3 := Option.some.inj h2
              rw [List.getElem_map, List.getElem_map, List.getElem_finRange] at h3
              simp only [Fin.val_cast] at h3
              rw [List.getElem_map, h3]; omega
            have hRB'_map : remBot'.map Dart.vertex =
                (List.finRange (N - 1 - (c + 1))).map (fun j => (R - 1) * N + (N - 1 - j.val)) := by
              have hdrop := congrArg List.dropLast hRB
              rw [← List.map_dropLast] at hdrop
              rw [hdrop]
              have hsub : N - 1 - c = (N - 1 - (c + 1)) + 1 := by omega
              rw [hsub, List.finRange_succ_last, List.map_append, List.map_singleton,
                List.dropLast_concat, List.map_map]
              rfl
            -- Identify the head `h_cur` of `newBot ++ newLeftFrame` (vertex `R * N + c`)!
            have hNL_ne : newBot ++ newLeftFrame ≠ [] := fun h => by
              have := congrArg List.length hNLF
              rw [List.append_eq_nil_iff] at h; simp [h.2] at this
            obtain ⟨h_cur, mid_t, hNL_eq⟩ := List.exists_cons_of_ne_nil hNL_ne
            have hhcur_v : h_cur.vertex = R * N + c := by
              have h1 := congrArg List.head? (congrArg (List.map Dart.vertex) hNL_eq)
              rw [List.map_cons, List.head?_cons, List.map_append, hNB, hNLF] at h1
              cases c with
              | zero => simp at h1; exact h1.symm
              | succ c' =>
                rw [List.finRange_succ, List.map_cons, List.cons_append, List.head?_cons] at h1
                simpa using (Option.some.inj h1).symm
            -- (1) `addPendant_rotation` at `h_cur` attaching fresh `w = R * N + (c + 1)`!
            have hw_fresh : R * N + (c + 1) ∉ H.vertices := by rw [hHv]; omega
            have hfc_cons : IsFaceCycle rH (h_cur :: (mid_t ++ remBot' ++ [top_e, bridge])) := by
              rw [hNL_eq, hRB_eq] at hfc
              simpa [List.append_assoc] using hfc
            obtain ⟨Ha, ra, ea, d_vw, d_wv, _, hHadecl, hra, heav, hearev, _, hvw_v, hwv_v,
              hvw_rev, hHav, hfca⟩ :=
              addPendant_rotation rH hHdecl hrH h_cur (mid_t ++ remBot' ++ [top_e, bridge])
                hfc_cons (R * N + (c + 1)) hw_fresh
            let ema : Dart H → Dart Ha := fun x => (ea x).val
            -- (2) `insertEdge_faceCycle` between `d_wv` (`R*N+c+1`) and `ema bridge` (`(R-1)*N+c`)!
            have hfca_rot : IsFaceCycle ra
                (d_wv :: (ema h_cur :: (mid_t ++ remBot').map ema ++ [ema top_e]) ++
                  ema bridge :: [d_vw]) := by
              have h1 : (ea h_cur).val :: (mid_t ++ remBot' ++ [top_e, bridge]).map ema ++
                    [d_vw, d_wv] =
                  ((ema h_cur :: (mid_t ++ remBot').map ema ++ [ema top_e]) ++
                    (ema bridge :: [d_vw])) ++ [d_wv] := by
                simp [ema, List.map_append, List.append_assoc]
              rw [h1] at hfca
              simpa [List.append_assoc] using isFaceCycle_rotate_append hfca
            obtain ⟨hrb, hHbdecl, _, hfcb⟩ := insertEdge_faceCycle ra hHadecl hra d_wv (ema bridge)
              (ema h_cur :: (mid_t ++ remBot').map ema ++ [ema top_e]) [d_vw] hfca_rot
            let Hb := cornerGraph d_wv (ema bridge)
            let rb := ra.insertEdge d_wv (ema bridge)
            let emb : Dart Ha → Dart Hb := oldCornerDart d_wv (ema bridge)
            let d_kh1 : Dart Hb := newCornerDart d_wv (ema bridge) true
            -- (3) `insertEdge_faceCycle` between `emb d_wv` and `emb (ema top_e)`!
            have hfcb_rot : IsFaceCycle rb
                (emb d_wv :: (emb (ema h_cur) :: (mid_t ++ remBot').map (emb ∘ ema)) ++
                  emb (ema top_e) :: [d_kh1]) := by
              change IsFaceCycle rb (d_kh1 :: emb d_wv ::
                (ema h_cur :: (mid_t ++ remBot').map ema ++ [ema top_e]).map emb) at hfcb
              have h1 : d_kh1 :: emb d_wv ::
                    (ema h_cur :: (mid_t ++ remBot').map ema ++ [ema top_e]).map emb =
                  [d_kh1] ++ (emb d_wv :: (emb (ema h_cur) :: (mid_t ++ remBot').map (emb ∘ ema)) ++
                    [emb (ema top_e)]) := by
                simp [List.map_append, List.map_map, List.append_assoc]
              rw [h1] at hfcb
              simpa [List.append_assoc] using isFaceCycle_rotate_append hfcb
            obtain ⟨hrc, hHcdecl, _, hfcc⟩ := insertEdge_faceCycle rb hHbdecl hrb (emb d_wv)
              (emb (ema top_e)) (emb (ema h_cur) :: (mid_t ++ remBot').map (emb ∘ ema)) [d_kh1]
              hfcb_rot
            let Hc := cornerGraph (emb d_wv) (emb (ema top_e))
            let rc := rb.insertEdge (emb d_wv) (emb (ema top_e))
            let emc : Dart Hb → Dart Hc := oldCornerDart (emb d_wv) (emb (ema top_e))
            let d_kh2 : Dart Hc := newCornerDart (emb d_wv) (emb (ema top_e)) true
            let eAll : Dart H → Dart Hc := fun x => emc (emb (ema x))
            have heAll_v : ∀ x : Dart H, (eAll x).vertex = x.vertex := fun x => by
              simp only [eAll, emc, emb, ema, vertex_oldCornerDart, heav]
            have heAll_rev : ∀ x : Dart H, (eAll x).reverse = eAll x.reverse := fun x => by
              simp only [eAll, emc, emb, ema, reverse_oldCornerDart, hearev]
            have hfcc' : IsFaceCycle rc
                ((emc (emb d_wv) :: newBot.map eAll) ++ newLeftFrame.map eAll ++
                  remBot'.map eAll ++ [d_kh2]) := by
              change IsFaceCycle rc (d_kh2 :: emc (emb d_wv) ::
                (emb (ema h_cur) :: (mid_t ++ remBot').map (emb ∘ ema)).map emc) at hfcc
              have h1 : d_kh2 :: emc (emb d_wv) ::
                    (emb (ema h_cur) :: (mid_t ++ remBot').map (emb ∘ ema)).map emc =
                  [d_kh2] ++ ((emc (emb d_wv) :: newBot.map eAll) ++ newLeftFrame.map eAll ++
                    remBot'.map eAll) := by
                have hNL_m : newBot.map eAll ++ newLeftFrame.map eAll =
                    eAll h_cur :: mid_t.map eAll := by
                  rw [← List.map_append, hNL_eq, List.map_cons]
                have hmid_eq : ((mid_t ++ remBot').map (emb ∘ ema)).map emc =
                    mid_t.map eAll ++ remBot'.map eAll := by
                  rw [List.map_map, List.map_append]; rfl
                rw [List.map_cons, hmid_eq]
                change d_kh2 :: emc (emb d_wv) :: eAll h_cur ::
                    (mid_t.map eAll ++ remBot'.map eAll) = _
                have h2 : eAll h_cur :: (mid_t.map eAll ++ remBot'.map eAll) =
                    (eAll h_cur :: mid_t.map eAll) ++ remBot'.map eAll := rfl
                rw [h2, ← hNL_m]
                simp only [List.cons_append, List.nil_append, List.append_assoc]
              rw [h1] at hfcc
              exact isFaceCycle_rotate_append hfcc
            have he_a_to_c : ∀ x y : ℕ, (x, y) ∈ Ha.edges ∨ (y, x) ∈ Ha.edges →
                (x, y) ∈ Hc.edges ∨ (y, x) ∈ Hc.edges := fun x y hxy =>
              mem_edges_preserved emc (vertex_oldCornerDart _ _) (reverse_oldCornerDart _ _)
                (mem_edges_preserved emb (vertex_oldCornerDart _ _) (reverse_oldCornerDart _ _) hxy)
            have hnew_hor : (R * N + c, R * N + c + 1) ∈ Hc.edges ∨
                (R * N + c + 1, R * N + c) ∈ Hc.edges := by
              apply he_a_to_c
              have hm := mem_edges_of_dart d_vw
              rwa [hvw_rev, hvw_v, hhcur_v, hwv_v] at hm
            have hnew_diag : ((R - 1) * N + c, R * N + c + 1) ∈ Hc.edges ∨
                (R * N + c + 1, (R - 1) * N + c) ∈ Hc.edges := by
              apply mem_edges_preserved emc (vertex_oldCornerDart _ _) (reverse_oldCornerDart _ _)
              right
              have hmem : (d_wv.vertex, (ema bridge).vertex) ∈ Hb.edges := by simp [Hb, cornerGraph]
              rwa [hwv_v, heav bridge, hbrv] at hmem
            have hnew_ver : ((R - 1) * N + (c + 1), R * N + (c + 1)) ∈ Hc.edges ∨
                (R * N + (c + 1), (R - 1) * N + (c + 1)) ∈ Hc.edges := by
              right
              have hmem : ((emb d_wv).vertex, (emb (ema top_e)).vertex) ∈ Hc.edges := by
                simp [Hc, cornerGraph]
              rwa [vertex_oldCornerDart, hwv_v, vertex_oldCornerDart, heav top_e, htop_e_v] at hmem
            refine ⟨Hc, rc, emc (emb d_wv) :: newBot.map eAll, newLeftFrame.map eAll,
              remBot'.map eAll, d_kh2, hHcdecl, hrc,
              fun u => by change u ∈ Ha.vertices ↔ _; rw [hHav, hHv]; omega,
              fun r j hr hj => mem_edges_preserved eAll heAll_v heAll_rev (hHor r j hr hj),
              fun j hj => by
                by_cases hlt : j < c
                · exact mem_edges_preserved eAll heAll_v heAll_rev (hHorR j hlt)
                · have hjc : j = c := by omega
                  subst hjc; exact hnew_hor,
              fun r j hr hj => mem_edges_preserved eAll heAll_v heAll_rev (hVer r j hr hj),
              fun j hj => by
                by_cases hle : j ≤ c
                · exact mem_edges_preserved eAll heAll_v heAll_rev (hVerR j hle)
                · have hjc : j = c + 1 := by omega
                  subst hjc; exact hnew_ver,
              fun r j hr hj => mem_edges_preserved eAll heAll_v heAll_rev (hDiag r j hr hj),
              fun j hj => by
                by_cases hlt : j < c
                · exact mem_edges_preserved eAll heAll_v heAll_rev (hDiagR j hlt)
                · have hjc : j = c := by omega
                  subst hjc; exact hnew_diag,
              hfcc', ?_, ?_, ?_, ?_⟩
            · rw [List.map_cons, vertex_oldCornerDart, vertex_oldCornerDart, hwv_v,
                List.map_map, show Dart.vertex ∘ eAll = Dart.vertex from funext heAll_v, hNB,
                List.finRange_succ, List.map_cons, List.map_map]
              congr 1
              refine List.map_congr_left fun j _ => ?_; dsimp; omega
            · rw [List.map_map, show Dart.vertex ∘ eAll = Dart.vertex from funext heAll_v, hNLF]
            · rw [List.map_map, show Dart.vertex ∘ eAll = Dart.vertex from funext heAll_v, hRB'_map]
            · rw [vertex_newCornerDart]; dsimp only [emb, ema]
              rw [vertex_oldCornerDart, heav, htop_e_v]; rfl
        -- Apply `hinner` at `c = N - 1`:
        obtain ⟨Hf, rf, newBot, newLeftFrame, remBot, bridge, hHfdecl, hrf, hHfv,
          hHor, hHorR, hVer, hVerR, hDiag, hDiagR, hfc, hNB, hNLF, hRB, hbrv⟩ :=
          hinner (N - 1) le_rfl
        have hRB_nil : remBot = [] := by
          have h := congrArg List.length hRB
          exact List.eq_nil_of_length_eq_zero (by simpa using h)
        have hfc_fin : IsFaceCycle rf ((newLeftFrame ++ [bridge]) ++ newBot) := by
          rw [hRB_nil, List.append_nil] at hfc
          have h1 : newBot ++ newLeftFrame ++ [bridge] = newBot ++ (newLeftFrame ++ [bridge]) := by
            simp [List.append_assoc]
          rw [h1] at hfc
          exact isFaceCycle_rotate_append hfc
        refine ⟨Hf, rf, newLeftFrame ++ [bridge], newBot, hHfdecl, hrf,
          fun u => by
            rw [hHfv]
            have : (R + 1) * N = R * N + (N - 1) + 1 := by rw [Nat.add_mul, one_mul]; omega
            omega,
          fun r c hr hc => by
            by_cases hlt : r < R
            · exact hHor r c hlt hc
            · have hrR : r = R := by omega
              subst hrR; exact hHorR c (by omega),
          fun r c hr hc => by
            by_cases hlt : r + 1 < R
            · exact hVer r c hlt hc
            · have hrR : r = R - 1 := by omega
              subst hrR
              have h1 : R - 1 + 1 = R := by omega
              rw [h1]; exact hVerR c (by omega),
          fun r c hr hc => by
            by_cases hlt : r + 1 < R
            · exact hDiag r c hlt hc
            · have hrR : r = R - 1 := by omega
              subst hrR
              have h1 : R - 1 + 1 = R := by omega
              rw [h1]; exact hDiagR c (by omega),
          hfc_fin, ?_, ?_⟩
        · rw [List.map_append, hNLF, hfr0, List.map_singleton, hbrv]
          have hsub : R + 1 - 1 = (R - 1) + 1 := by omega
          have hleft : R * N :: (List.finRange (R - 1)).map (fun i => (R - 1 - i.val) * N) =
              (List.finRange R).map (fun i => (R - i.val) * N) := by
            conv_rhs => rw [show R = (R - 1) + 1 by omega, List.finRange_succ]
            rw [List.map_cons, List.map_map]
            congr 1
            · simp; omega
            · refine List.map_congr_left fun i _ => ?_; dsimp; congr 1; omega
          have hright : ((List.finRange (R - 1)).map fun i => i.val * N + (N - 1)) ++
                [(R - 1) * N + (N - 1)] =
              (List.finRange R).map (fun i => i.val * N + (N - 1)) := by
            conv_rhs => rw [show R = (R - 1) + 1 by omega, List.finRange_succ_last]
            rw [List.map_append, List.map_map, List.map_singleton]
            simp [Function.comp_def]
          rw [Nat.add_sub_cancel, ← hleft, ← hright]
          simp only [List.cons_append, List.append_assoc]
        · simpa [Nat.add_sub_cancel] using hNB
  -- Apply `hrows` at `R = M`:
  obtain ⟨H, rH, frame, bot, hHdecl, hrH, hHv, hHor, hVer, hDiag, hfc, hfr, hbot⟩ :=
    hrows M (by omega) le_rfl
  refine ⟨H, rH, frame ++ bot, hHdecl, hrH, hHv, ?_, hfc, ?_⟩
  · intro u v huv
    rw [triGrid_adj_iff] at huv
    have hstep_cov : ∀ a b : Fin (M * N), triGridStep M N a b →
        (a.val, b.val) ∈ H.edges ∨ (b.val, a.val) ∈ H.edges := by
      intro a b hab
      rw [triGridStep_iff] at hab
      have ha_r : a.val / N < M := Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ a.isLt)
      have hb_r : b.val / N < M := Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ b.isLt)
      have ha_c : a.val % N < N := Nat.mod_lt a.val (by omega)
      have hb_c : b.val % N < N := Nat.mod_lt b.val (by omega)
      have ha_eq : a.val = a.val / N * N + a.val % N := by
        rw [Nat.mul_comm (a.val / N) N]; exact (Nat.div_add_mod a.val N).symm
      have hb_eq : b.val = b.val / N * N + b.val % N := by
        rw [Nat.mul_comm (b.val / N) N]; exact (Nat.div_add_mod b.val N).symm
      rcases hab.2 with ⟨hr, hc⟩ | ⟨hr, hc⟩ | ⟨hr, hc⟩
      · rw [ha_eq, hb_eq, hr, hc, ← Nat.add_assoc]; exact hHor _ _ ha_r (by omega)
      · rw [ha_eq, hb_eq, hr, hc]; exact hVer _ _ (by omega) ha_c
      · rw [ha_eq, hb_eq, hr, hc, ← Nat.add_assoc]; exact hDiag _ _ (by omega) (by omega)
    rcases huv with h | h
    · exact hstep_cov u v h
    · exact (hstep_cov v u h).symm
  · rw [List.map_append, hfr, hbot]; rfl

end Papers.arxiv_2509_11322

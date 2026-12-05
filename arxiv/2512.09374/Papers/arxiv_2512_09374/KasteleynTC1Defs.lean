module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.Kasteleyn
public import Papers.arxiv_2512_09374.TC1UniformBlocks
import Mathlib.Tactic.Linarith

/-!
# Deterministic BFS Dual Spanning Forest and Boolean Matrix Reachability

Provides the deterministic tie-broken dual spanning forest `detBfsDualSpanningForest` (choosing the
minimum-index dual edge decreasing BFS distance from the minimum-`faceId` root in each component)
together with exact characterizations of its parent edges, parent faces, subtree membership, and
Kasteleyn orientation parity, plus exact Boolean iterated matrix multiplication reachability lemmas
used by `KasteleynTC1`.

## Main definitions

* `Papers.arxiv_2512_09374.detBfsDualSpanningForest`: deterministic BFS dual spanning forest.
* `Papers.arxiv_2512_09374.boolReflMat`, `boolPowBank`: reflexive adjacency matrix power banks.

## Main results

* `Papers.arxiv_2512_09374.detBfsDualSpanningForest_parentEdge_eq_some_iff`: exact min-edge rule.
* `Papers.arxiv_2512_09374.detBfsDualSpanningForest_parentFace_eq_some_iff`: exact parent face.
* `Papers.arxiv_2512_09374.kasteleynOriOfForest_detBfs_eq_parity`: parity characterization.
* `Papers.arxiv_2512_09374.boolMatListProd_powBank_eq_true_iff`: exact `≤ t`-step reachability.
-/

public section

namespace Papers.arxiv_2512_09374

open Cslib Cslib.Complexity Cslib.Complexity.Graph Equiv Equiv.Perm

/-! ### 1. Deterministic BFS Dual Spanning Forest -/

section DetDualForest

/-- Canonical dual-vertex (`faceId`) number of a face `f : P.rot.Face`. -/
noncomputable def faceIdOf {m : ℕ} (P : SimplePlanarGraph m) (f : P.rot.Face) : ℕ :=
  (P.rot.faceDualVertexEquiv f).val

theorem faceIdOf_mk {m : ℕ} (P : SimplePlanarGraph m) (d : Dart P.graph) :
    faceIdOf P (Quotient.mk _ d) = P.rot.faceId d :=
  P.rot.faceDualVertexEquiv_mk d

theorem faceIdOf_mem_dualVertices {m : ℕ} (P : SimplePlanarGraph m) (f : P.rot.Face) :
    faceIdOf P f ∈ P.rot.dualGraph.vertices :=
  (P.rot.faceDualVertexEquiv f).2

theorem faceIdOf_injective {m : ℕ} (P : SimplePlanarGraph m) :
    Function.Injective (faceIdOf P) := fun _ _ h =>
  P.rot.faceDualVertexEquiv.injective (Subtype.ext h)

theorem faceIdOf_lt {m : ℕ} (P : SimplePlanarGraph m) (f : P.rot.Face) :
    faceIdOf P f < 2 * P.graph.edges.length := by
  induction f using Quotient.inductionOn with | _ d =>
    rw [faceIdOf_mk]; exact P.rot.faceId_lt d

/-- Minimum dual vertex ID in the dual connected component of face `f`. -/
noncomputable def dualRootId {m : ℕ} (P : SimplePlanarGraph m) (f : P.rot.Face) : ℕ := by
  classical
  exact (P.rot.dualGraph.componentVertexSet (faceIdOf P f)).min'
    ⟨faceIdOf P f, Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (faceIdOf_mem_dualVertices P f),
        RotationCertificate.SameComponent.refl (faceIdOf_mem_dualVertices P f)⟩⟩

theorem dualRootId_mem {m : ℕ} (P : SimplePlanarGraph m) (f : P.rot.Face) :
    dualRootId P f ∈ P.rot.dualGraph.vertices := by
  classical
  exact List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

theorem dualRootId_sameComponent {m : ℕ} (P : SimplePlanarGraph m) (f : P.rot.Face) :
    RotationCertificate.SameComponent P.rot.dualGraph (faceIdOf P f) (dualRootId P f) := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2

theorem dualRootId_le_of_sameComponent {m : ℕ} (P : SimplePlanarGraph m) {f g : P.rot.Face}
    (hsc : RotationCertificate.SameComponent P.rot.dualGraph (faceIdOf P f) (faceIdOf P g)) :
    dualRootId P f ≤ faceIdOf P g := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (faceIdOf_mem_dualVertices P g), hsc⟩)

theorem dualRootId_eq_of_sameComponent {m : ℕ} (P : SimplePlanarGraph m) {f₁ f₂ : P.rot.Face}
    (hsc : RotationCertificate.SameComponent P.rot.dualGraph (faceIdOf P f₁) (faceIdOf P f₂)) :
    dualRootId P f₁ = dualRootId P f₂ := by
  classical
  unfold dualRootId; congr 1; ext v
  simp only [Graph.componentVertexSet, Finset.mem_filter]
  exact and_congr_right fun _ => ⟨hsc.symm.trans, hsc.trans⟩

theorem dualRootId_walk_exists {m : ℕ} (P : SimplePlanarGraph m) (f : P.rot.Face) :
    ∃ n : ℕ, ∃ p : P.rot.dualGraph.induced.Walk ⟨dualRootId P f, dualRootId_mem P f⟩
      ⟨faceIdOf P f, faceIdOf_mem_dualVertices P f⟩, p.length = n := by
  obtain ⟨p⟩ := (dualRootId_sameComponent P f).symm.2.2
  exact ⟨p.length, p, rfl⟩

/-- Shortest-path (BFS) distance in `P.rot.dualGraph.induced` from `dualRootId P f` to `f`. -/
noncomputable def dualBfsDepth {m : ℕ} (P : SimplePlanarGraph m) (f : P.rot.Face) : ℕ :=
  let _ := Classical.propDecidable
  Nat.find (dualRootId_walk_exists P f)

theorem dualBfsDepth_le_iff {m : ℕ} (P : SimplePlanarGraph m) (f : P.rot.Face) (t : ℕ) :
    dualBfsDepth P f ≤ t ↔
      ∃ p : P.rot.dualGraph.induced.Walk ⟨dualRootId P f, dualRootId_mem P f⟩
        ⟨faceIdOf P f, faceIdOf_mem_dualVertices P f⟩, p.length ≤ t := by
  classical
  unfold dualBfsDepth
  constructor
  · intro hle
    obtain ⟨p, hp⟩ := Nat.find_spec (dualRootId_walk_exists P f)
    exact ⟨p, hp.le.trans hle⟩
  · rintro ⟨p, hp⟩
    exact (Nat.find_min' (dualRootId_walk_exists P f) ⟨p, rfl⟩).trans hp

theorem dualBfsDepth_eq_zero_iff {m : ℕ} (P : SimplePlanarGraph m) (f : P.rot.Face) :
    dualBfsDepth P f = 0 ↔ faceIdOf P f = dualRootId P f := by
  rw [← Nat.le_zero, dualBfsDepth_le_iff]
  constructor
  · rintro ⟨p, hp⟩
    have h0 : p.length = 0 := Nat.le_zero.mp hp
    exact (congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero h0)).symm
  · intro heq
    have hsub : (⟨dualRootId P f, dualRootId_mem P f⟩ : {v // v ∈ P.rot.dualGraph.vertices}) =
        ⟨faceIdOf P f, faceIdOf_mem_dualVertices P f⟩ := Subtype.ext heq.symm
    refine ⟨SimpleGraph.Walk.nil.copy rfl hsub, by simp⟩

theorem dualBfsDepth_lt {m : ℕ} (P : SimplePlanarGraph m) (f : P.rot.Face) :
    dualBfsDepth P f < 2 * P.graph.edges.length := by
  classical
  obtain ⟨p, _⟩ := Nat.find_spec (dualRootId_walk_exists P f)
  let q := p.toPath
  have hle : dualBfsDepth P f ≤ q.val.length :=
    (dualBfsDepth_le_iff P f q.val.length).mpr ⟨q.val, le_rfl⟩
  have hnodup : q.val.support.Nodup := q.property.support_nodup
  have hlen : q.val.support.length = q.val.length + 1 := SimpleGraph.Walk.length_support q.val
  have hvals_nd : (q.val.support.map Subtype.val).Nodup :=
    hnodup.map Subtype.val_injective
  have hsub : (q.val.support.map Subtype.val).toFinset ⊆
      Finset.range (2 * P.graph.edges.length) := by
    intro v hv
    rw [List.mem_toFinset, List.mem_map] at hv
    obtain ⟨w, _, rfl⟩ := hv
    rw [Finset.mem_range]
    obtain ⟨d, hd⟩ := P.rot.dualGraph_no_isolates w.val w.2
    rw [← hd]
    have hd' : d = P.rot.dualDartEquiv (P.rot.dualDartEquiv.symm d) :=
      (P.rot.dualDartEquiv.apply_symm_apply d).symm
    rw [hd', P.rot.vertex_dualDartEquiv]
    exact P.rot.faceId_lt _
  have hcard : q.val.support.length ≤ 2 * P.graph.edges.length := by
    calc q.val.support.length
        = (q.val.support.map Subtype.val).length := (List.length_map _).symm
      _ = (q.val.support.map Subtype.val).toFinset.card :=
          (List.toFinset_card_of_nodup hvals_nd).symm
      _ ≤ (Finset.range (2 * P.graph.edges.length)).card := Finset.card_le_card hsub
      _ = 2 * P.graph.edges.length := Finset.card_range _
  omega

/-- Edge index `e : ℕ` is a candidate parent edge of face `f` if `e < E` and some dart on `e`
lies on face `f` with reverse face of strictly smaller `dualBfsDepth`. -/
@[expose] def IsParentEdgeCand {m : ℕ} (P : SimplePlanarGraph m) (f : P.rot.Face) (e : ℕ) : Prop :=
  ∃ he : e < P.graph.edges.length, ∃ b : Bool,
    (Quotient.mk _ ((⟨e, he⟩, b) : Dart P.graph) : P.rot.Face) = f ∧
    dualBfsDepth P (Quotient.mk _ ((⟨e, he⟩, !b) : Dart P.graph)) < dualBfsDepth P f

theorem exists_isParentEdgeCand_iff {m : ℕ} (P : SimplePlanarGraph m) (f : P.rot.Face) :
    (∃ e, IsParentEdgeCand P f e) ↔ faceIdOf P f ≠ dualRootId P f := by
  classical
  constructor
  · rintro ⟨e, he, b, _, hlt⟩ hEq
    have h0 : dualBfsDepth P f = 0 := (dualBfsDepth_eq_zero_iff P f).mpr hEq
    omega
  · intro hne
    obtain ⟨p, hp⟩ := Nat.find_spec (dualRootId_walk_exists P f)
    have hne_sub : (⟨dualRootId P f, dualRootId_mem P f⟩ : {v // v ∈ P.rot.dualGraph.vertices}) ≠
        ⟨faceIdOf P f, faceIdOf_mem_dualVertices P f⟩ := fun h => hne (congrArg Subtype.val h).symm
    have hlast : ∀ {u v : {v // v ∈ P.rot.dualGraph.vertices}}
        (q : P.rot.dualGraph.induced.Walk u v), u ≠ v →
        ∃ w, ∃ q' : P.rot.dualGraph.induced.Walk u w,
          P.rot.dualGraph.induced.Adj w v ∧ q'.length + 1 = q.length := by
      intro u v q huv
      have hfirst : ∀ {a b : {v // v ∈ P.rot.dualGraph.vertices}}
          (r : P.rot.dualGraph.induced.Walk a b), a ≠ b →
          ∃ w, ∃ r' : P.rot.dualGraph.induced.Walk w b,
            P.rot.dualGraph.induced.Adj a w ∧ r'.length + 1 = r.length := by
        intro a b r hab
        cases r with
        | nil => exact absurd rfl hab
        | cons hadj r' => exact ⟨_, r', hadj, by simp⟩
      obtain ⟨w, r', hadj, hlen⟩ := hfirst q.reverse huv.symm
      refine ⟨w, r'.reverse, hadj.symm, ?_⟩
      simp only [SimpleGraph.Walk.length_reverse] at hlen ⊢
      omega
    obtain ⟨w, p', hadj, hp_len⟩ := hlast p hne_sub
    have hdual_edges : P.rot.dualGraph.edges =
        List.ofFn fun j : Fin P.graph.edges.length =>
          (P.rot.faceId (j, false), P.rot.faceId (j, true)) := rfl
    have hedg : ∃ d : Dart P.graph, P.rot.faceId d = faceIdOf P f ∧
        P.rot.faceId d.reverse = w.val := by
      rcases hadj.2 with h1 | h1
      · obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hdual_edges ▸ h1)
        exact ⟨(j, true), (Prod.mk.inj hj).2, by simpa [Dart.reverse] using (Prod.mk.inj hj).1⟩
      · obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hdual_edges ▸ h1)
        exact ⟨(j, false), (Prod.mk.inj hj).1, by simpa [Dart.reverse] using (Prod.mk.inj hj).2⟩
    obtain ⟨⟨e, b⟩, hd1, hd2⟩ := hedg
    have hf_eq : (Quotient.mk _ ((e, b) : Dart P.graph) : P.rot.Face) = f :=
      faceIdOf_injective P ((faceIdOf_mk P (e, b)).trans hd1)
    let g : P.rot.Face := Quotient.mk _ ((e, !b) : Dart P.graph)
    have hg_id : faceIdOf P g = w.val := (faceIdOf_mk P (e, !b)).trans hd2
    have hsc_fg : RotationCertificate.SameComponent P.rot.dualGraph (faceIdOf P f) (faceIdOf P g) :=
      ⟨faceIdOf_mem_dualVertices P f, faceIdOf_mem_dualVertices P g,
        SimpleGraph.Adj.reachable (by
          have hw_eq : (⟨faceIdOf P g, faceIdOf_mem_dualVertices P g⟩ :
              {v // v ∈ P.rot.dualGraph.vertices}) = w := Subtype.ext hg_id
          rw [hw_eq]; exact hadj.symm)⟩
    have hr_eq : dualRootId P g = dualRootId P f := (dualRootId_eq_of_sameComponent P hsc_fg).symm
    have hdist_le : dualBfsDepth P g ≤ p'.length := by
      rw [dualBfsDepth_le_iff]
      have hsub1 : (⟨dualRootId P f, dualRootId_mem P f⟩ : {v // v ∈ P.rot.dualGraph.vertices}) =
          ⟨dualRootId P g, dualRootId_mem P g⟩ := Subtype.ext hr_eq.symm
      have hsub2 : w = ⟨faceIdOf P g, faceIdOf_mem_dualVertices P g⟩ := Subtype.ext hg_id.symm
      exact ⟨p'.copy hsub1 hsub2, by simp⟩
    have hdep_f : dualBfsDepth P f = p.length := hp.symm
    exact ⟨e.val, e.isLt, b, hf_eq, by change dualBfsDepth P g < dualBfsDepth P f; omega⟩

/-- **Deterministic BFS Dual Spanning Forest**: every non-root face selects the minimum-index
incident edge leading to a strictly smaller-`dualBfsDepth` neighboring face. -/
noncomputable def detBfsDualSpanningForest {m : ℕ} (P : SimplePlanarGraph m) :
    DualSpanningForest P := by
  classical
  exact
    { parentEdge := fun f =>
        if h : ∃ e, IsParentEdgeCand P f e then some ⟨Nat.find h, (Nat.find_spec h).1⟩ else none
      depth := dualBfsDepth P
      parent_spec := fun f e h => by
        by_cases hex : ∃ e', IsParentEdgeCand P f e'
        · rw [dite_eq_left hex] at h
          have he : (⟨Nat.find hex, (Nat.find_spec hex).1⟩ : Fin P.graph.edges.length) = e :=
            Option.some.inj h
          obtain ⟨h_lt, b, hfb, hdep⟩ := Nat.find_spec hex
          exact ⟨(e, b), rfl, by rw [← he]; exact hfb, by rw [← he]; exact hdep⟩
        · rw [dite_eq_right hex] at h; cases h
      unique_root := fun f₁ f₂ hr₁ hr₂ d₁ d₂ hd₁ hd₂ hcomp => by
        have h1 : ¬ ∃ e, IsParentEdgeCand P f₁ e := fun hex => by
          rw [dite_eq_left hex] at hr₁; cases hr₁
        have h2 : ¬ ∃ e, IsParentEdgeCand P f₂ e := fun hex => by
          rw [dite_eq_left hex] at hr₂; cases hr₂
        have hid₁ : faceIdOf P f₁ = dualRootId P f₁ := by
          by_contra hne; exact h1 ((exists_isParentEdgeCand_iff P f₁).mpr hne)
        have hid₂ : faceIdOf P f₂ = dualRootId P f₂ := by
          by_contra hne; exact h2 ((exists_isParentEdgeCand_iff P f₂).mpr hne)
        have hsc_dual : RotationCertificate.SameComponent P.rot.dualGraph
            (faceIdOf P f₁) (faceIdOf P f₂) := by
          rw [← hd₁, ← hd₂, faceIdOf_mk, faceIdOf_mk]
          simpa only [RotationSystem.vertex_dualDartEquiv] using
            (P.rot.sameComponent_dual_iff P.endpoints_declared d₁ d₂).mpr hcomp
        exact faceIdOf_injective P
          (hid₁.trans ((dualRootId_eq_of_sameComponent P hsc_dual).trans hid₂.symm)) }

theorem detBfsDualSpanningForest_parentEdge_eq_some_iff {m : ℕ} (P : SimplePlanarGraph m)
    (f : P.rot.Face) (e : Fin P.graph.edges.length) :
    (detBfsDualSpanningForest P).parentEdge f = some e ↔
      IsParentEdgeCand P f e.val ∧ ∀ e' < e.val, ¬ IsParentEdgeCand P f e' := by
  classical
  dsimp only [detBfsDualSpanningForest]
  constructor
  · intro h
    by_cases hex : ∃ e', IsParentEdgeCand P f e'
    · rw [dite_eq_left hex] at h
      have he : Nat.find hex = e.val := congrArg Fin.val (Option.some.inj h)
      refine ⟨he ▸ Nat.find_spec hex, fun e' he' => ?_⟩
      exact Nat.find_min hex (he.symm ▸ he')
    · rw [dite_eq_right hex] at h; cases h
  · rintro ⟨hcand, hmin⟩
    have hex : ∃ e', IsParentEdgeCand P f e' := ⟨e.val, hcand⟩
    rw [dite_eq_left hex]
    congr 1; apply Fin.ext; dsimp only
    have hle : Nat.find hex ≤ e.val := Nat.find_min' hex hcand
    by_contra hne
    have hlt : Nat.find hex < e.val := lt_of_le_of_ne hle hne
    exact hmin (Nat.find hex) hlt (Nat.find_spec hex)

theorem detBfsDualSpanningForest_parentFace_eq_some_iff {m : ℕ} (P : SimplePlanarGraph m)
    (f g : P.rot.Face) :
    (detBfsDualSpanningForest P).parentFace f = some g ↔
      ∃ e : Fin P.graph.edges.length, (detBfsDualSpanningForest P).parentEdge f = some e ∧
        ∃ b : Bool, (Quotient.mk _ ((e, b) : Dart P.graph) : P.rot.Face) = f ∧
          (Quotient.mk _ ((e, !b) : Dart P.graph) : P.rot.Face) = g ∧
          dualBfsDepth P g < dualBfsDepth P f := by
  classical
  constructor
  · intro hpf
    dsimp only [DualSpanningForest.parentFace_eq] at hpf
    split at hpf
    · cases hpf
    · rename_i e he
      let d := Classical.choose ((detBfsDualSpanningForest P).parent_spec f e he)
      have hd := Classical.choose_spec ((detBfsDualSpanningForest P).parent_spec f e he)
      have hg : (Quotient.mk _ d.reverse : P.rot.Face) = g := Option.some.inj hpf
      refine ⟨e, he, d.2, ?_, ?_, ?_⟩
      · have hdeq : ((e, d.2) : Dart P.graph) = d := Prod.ext hd.1.symm rfl
        rw [hdeq]; exact hd.2.1
      · have hdeq : ((e, !d.2) : Dart P.graph) = d.reverse := Prod.ext hd.1.symm rfl
        rw [hdeq]; exact hg
      · rw [← hg]; exact hd.2.2
  · rintro ⟨e, he, b, hfb, hgb, hlt⟩
    dsimp only [DualSpanningForest.parentFace_eq]
    split
    · rename_i hn; rw [hn] at he; cases he
    · rename_i e' he'
      have hee : e' = e := Option.some.inj (he'.symm.trans he)
      let d := Classical.choose ((detBfsDualSpanningForest P).parent_spec f e' he')
      have hd := Classical.choose_spec ((detBfsDualSpanningForest P).parent_spec f e' he')
      have hde : d.1 = e := hd.1.trans hee
      have hcase : d = (e, b) ∨ d = (e, !b) := by
        rcases d with ⟨i, bd⟩; dsimp only at hde; subst hde
        cases bd <;> cases b <;> simp
      rcases hcase with hEq | hEq
      · congr 1
        have hrev : d.reverse = (e, !b) := by rw [hEq]; rfl
        rw [hrev]; exact hgb
      · exfalso
        have hgf : g = f := hgb.symm.trans ((congrArg (Quotient.mk _) hEq.symm).trans hd.2.1)
        rw [hgf] at hlt; exact lt_irrefl _ hlt

theorem detBfsDualSpanningForest_parentEdge_unique {m : ℕ} (P : SimplePlanarGraph m)
    {f₁ f₂ : P.rot.Face} {e : Fin P.graph.edges.length}
    (h1 : (detBfsDualSpanningForest P).parentEdge f₁ = some e)
    (h2 : (detBfsDualSpanningForest P).parentEdge f₂ = some e) : f₁ = f₂ := by
  obtain ⟨d₁, he₁, hf₁, hlt₁⟩ := (detBfsDualSpanningForest P).parent_spec f₁ e h1
  obtain ⟨d₂, he₂, hf₂, hlt₂⟩ := (detBfsDualSpanningForest P).parent_spec f₂ e h2
  have hcase : d₂ = d₁ ∨ d₂ = d₁.reverse := by
    rcases d₁ with ⟨i₁, b₁⟩; rcases d₂ with ⟨i₂, b₂⟩
    have hi : i₂ = i₁ := he₂.trans he₁.symm
    subst hi; cases b₁ <;> cases b₂ <;> simp [Dart.reverse]
  rcases hcase with rfl | rfl
  · exact hf₁.symm.trans hf₂
  · rw [hf₂] at hlt₁; rw [Dart.reverse_reverse, hf₁] at hlt₂; omega

theorem kasteleynOriOfForest_detBfs_eq_parity {m : ℕ} (P : SimplePlanarGraph m)
    (e : Fin P.graph.edges.length) :
    kasteleynOriOfForest P (detBfsDualSpanningForest P) e =
      decide ((@Finset.filter _ (fun g : P.rot.Face =>
        (∃ f : P.rot.Face, (detBfsDualSpanningForest P).parentEdge f = some e ∧
          (detBfsDualSpanningForest P).inSubtree f g) ∧
        !(faceOrientParity P.rot (fun _ => false) g) = true)
        (fun _ => Classical.propDecidable _)
        (@Finset.univ _ (Fintype.ofFinite P.rot.Face))).card % 2 = 1) := by
  classical
  let : Fintype P.rot.Face := Fintype.ofFinite P.rot.Face
  dsimp only [kasteleynOriOfForest_eq]
  by_cases hex : ∃ f : P.rot.Face, (detBfsDualSpanningForest P).parentEdge f = some e
  · rw [dite_eq_left hex]
    let f0 := Classical.choose hex
    have hf0 : (detBfsDualSpanningForest P).parentEdge f0 = some e := Classical.choose_spec hex
    rw [parityOn_eq_sum]
    have hfilt : (@Finset.filter _ (fun g : P.rot.Face =>
        (∃ f : P.rot.Face, (detBfsDualSpanningForest P).parentEdge f = some e ∧
          (detBfsDualSpanningForest P).inSubtree f g) ∧
        !(faceOrientParity P.rot (fun _ => false) g) = true)
        (fun _ => Classical.propDecidable _) Finset.univ) =
        (@Finset.filter _ (fun g : P.rot.Face =>
          (detBfsDualSpanningForest P).inSubtree f0 g)
          (fun _ => Classical.propDecidable _) Finset.univ).filter
          fun g => !(faceOrientParity P.rot (fun _ => false) g) = true := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨f, hf, hsub⟩, hpar⟩
        have hfeq := detBfsDualSpanningForest_parentEdge_unique P hf hf0
        exact ⟨hfeq ▸ hsub, hpar⟩
      · rintro ⟨hsub, hpar⟩
        exact ⟨⟨f0, hf0, hsub⟩, hpar⟩
    rw [hfilt]
    -- Sum of `Bool` over a finset equals `decide (count of true % 2 = 1)`.
    have hsum_bool : ∀ (S : Finset P.rot.Face) (q : P.rot.Face → Bool),
        (∑ g ∈ S, q g) = decide ((S.filter fun g => q g = true).card % 2 = 1) := by
      intro S q
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, ih, Finset.filter_insert]
        cases q a with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [Bool.add_eq_xor]; simp
        | true =>
          simp only [↓reduceIte,
            Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
          rw [Bool.add_eq_xor]
          by_cases hm : (S.filter fun g => q g = true).card % 2 = 1
          · rw [decide_eq_true hm, show ((S.filter fun g => q g = true).card + 1) % 2 = 0 by omega]
            rfl
          · rw [decide_eq_false hm, show ((S.filter fun g => q g = true).card + 1) % 2 = 1 by omega]
            rfl
    exact hsum_bool _ _
  · rw [dite_eq_right hex]
    have hemp : (@Finset.filter _ (fun g : P.rot.Face =>
        (∃ f : P.rot.Face, (detBfsDualSpanningForest P).parentEdge f = some e ∧
          (detBfsDualSpanningForest P).inSubtree f g) ∧
        !(faceOrientParity P.rot (fun _ => false) g) = true)
        (fun _ => Classical.propDecidable _) Finset.univ) = ∅ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨f, hf, _⟩, _⟩; exact hex ⟨f, hf⟩
    rw [hemp]; rfl

theorem faceOrientParity_false_eq_card {m : ℕ} (P : SimplePlanarGraph m) (f : P.rot.Face) :
    faceOrientParity P.rot (fun _ => false) f =
      decide ((@Finset.filter _ (fun d : Dart P.graph =>
        (Quotient.mk _ d : P.rot.Face) = f ∧ d.index % 2 = 1)
        (fun _ => Classical.propDecidable _) Finset.univ).card % 2 = 1) := by
  classical
  dsimp only [faceOrientParity_eq]
  rw [parityOn_eq_sum]
  have hsum_bool : ∀ (S : Finset (Dart P.graph)) (q : Dart P.graph → Bool),
      (∑ d ∈ S, q d) = decide ((S.filter fun d => q d = true).card % 2 = 1) := by
    intro S q
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, ih, Finset.filter_insert]
      cases q a with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Bool.add_eq_xor]; simp
      | true =>
        simp only [↓reduceIte,
          Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
        rw [Bool.add_eq_xor]
        by_cases hm : (S.filter fun d => q d = true).card % 2 = 1
        · rw [decide_eq_true hm, show ((S.filter fun d => q d = true).card + 1) % 2 = 0 by omega]
          rfl
        · rw [decide_eq_false hm, show ((S.filter fun d => q d = true).card + 1) % 2 = 1 by omega]
          rfl
  rw [hsum_bool]
  have hset : (@Finset.filter _ (fun d : Dart P.graph =>
      (Quotient.mk _ d : P.rot.Face) = f) (fun _ => Classical.propDecidable _) Finset.univ).filter
      (fun d => dartFwd (fun _ => false) d = true) =
      @Finset.filter _ (fun d : Dart P.graph =>
        (Quotient.mk _ d : P.rot.Face) = f ∧ d.index % 2 = 1)
        (fun _ => Classical.propDecidable _) Finset.univ := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => ?_
    unfold Dart.index; dsimp only [dartFwd_eq]
    cases d.2 <;> simp
  exact congrArg (fun s => decide (s.card % 2 = 1))
    ((Finset.filter_congr_decidable ..).trans hset)

end DetDualForest

/-! ### 2. Boolean Matrix Power Banks and Exact Walk Reachability -/

section BoolReachability

/-- Reflexive closure `I ∨ R` of a Boolean relation matrix `R`. -/
@[expose] def boolReflMat {s : ℕ} (R : Fin s → Fin s → Bool) : Fin s → Fin s → Bool :=
  fun i j => decide (i = j) || R i j

theorem boolReflMat_apply {s : ℕ} (R : Fin s → Fin s → Bool) (i j : Fin s) :
    boolReflMat R i j = (decide (i = j) || R i j) := rfl

/-- Bank of `t` copies of `boolReflMat R` followed by `2 ^ L - t` identity matrices `boolMatOne`.
-/
@[expose] def boolPowBank {s : ℕ} (R : Fin s → Fin s → Bool) (L t : ℕ) :
    Fin (2 ^ L) → Fin s → Fin s → Bool :=
  fun q => if q.val < t then boolReflMat R else boolMatOne s

theorem boolPowBank_apply {s : ℕ} (R : Fin s → Fin s → Bool) (L t : ℕ) (q : Fin (2 ^ L)) :
    boolPowBank R L t q = if q.val < t then boolReflMat R else boolMatOne s := rfl

/-- Exact `t`-step reflexive reachability via `boolMatListProd` on `List.replicate t`. -/
theorem boolMatListProd_replicate_refl_iff {s : ℕ} (R : Fin s → Fin s → Bool) (t : ℕ)
    (i j : Fin s) :
    boolMatListProd (List.replicate t (boolReflMat R)) i j = true ↔
      ∃ u : Fin (t + 1) → Fin s, u 0 = i ∧ u (Fin.last t) = j ∧
        ∀ r : Fin t, u r.castSucc = u r.succ ∨ R (u r.castSucc) (u r.succ) = true := by
  induction t generalizing i with
  | zero =>
    simp only [List.replicate_zero, boolMatListProd_nil, boolMatOne_apply, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨fun _ => i, rfl, rfl, fun r => Fin.elim0 r⟩
    · rintro ⟨u, h0, h1, _⟩; exact h0.symm.trans h1
  | succ t ih =>
    rw [List.replicate_succ, boolMatListProd_cons, boolMatMul_apply, decide_eq_true_eq]
    constructor
    · rintro ⟨l, hl1, hl2⟩
      obtain ⟨u, hu0, hul, hustep⟩ := (ih l).mp hl2
      refine ⟨Fin.cons i u, rfl, by simp [hul], fun r => ?_⟩
      refine Fin.cases ?_ (fun r' => ?_) r
      · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hu0]
        simpa [boolReflMat, Bool.or_eq_true, decide_eq_true_eq] using hl1
      · simpa only [Fin.castSucc_succ, Fin.cons_succ] using hustep r'
    · rintro ⟨u, hu0, hul, hustep⟩
      refine ⟨u 1, ?_, (ih (u 1)).mpr ⟨fun k => u k.succ, rfl, by simpa using hul,
        fun r => by simpa only [Fin.castSucc_succ] using hustep r.succ⟩⟩
      have h0 := hustep 0
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, hu0] at h0
      simpa [boolReflMat, Bool.or_eq_true, decide_eq_true_eq] using h0

/-- **Exact `≤ t`-Step Reachability for `boolPowBank`**: when `t ≤ 2 ^ L`,
`boolMatListProd (List.ofFn (boolPowBank R L t)) i j = true` holds iff `j` is reachable from `i`
in at most `t` steps of `R`. -/
theorem boolMatListProd_powBank_eq_true_iff {s : ℕ} (R : Fin s → Fin s → Bool) {L t : ℕ}
    (ht : t ≤ 2 ^ L) (i j : Fin s) :
    boolMatListProd (List.ofFn (boolPowBank R L t)) i j = true ↔
      ∃ u : Fin (t + 1) → Fin s, u 0 = i ∧ u (Fin.last t) = j ∧
        ∀ r : Fin t, u r.castSucc = u r.succ ∨ R (u r.castSucc) (u r.succ) = true := by
  have hlist : List.ofFn (boolPowBank R L t) =
      List.replicate t (boolReflMat R) ++ List.replicate (2 ^ L - t) (boolMatOne s) := by
    refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
    rw [List.getElem_ofFn, List.getElem_append]
    by_cases hk : k < t
    · simp [hk, boolPowBank]
    · simp [hk, boolPowBank]
  rw [hlist, boolMatListProd_append, boolMatListProd_replicate_one, boolMatMul_one_right]
  exact boolMatListProd_replicate_refl_iff R t i j

/-- Equivalence between `∃ u : Fin (t + 1) → Fin s` reflexive steps and `Relation.ReflTransGen`
when `s ≤ t` (by pigeonhole / path shortening). -/
theorem exists_boolStepPath_iff_reflTransGen {s : ℕ} (R : Fin s → Fin s → Bool) {t : ℕ}
    (ht : s ≤ t) (i j : Fin s) :
    (∃ u : Fin (t + 1) → Fin s, u 0 = i ∧ u (Fin.last t) = j ∧
      ∀ r : Fin t, u r.castSucc = u r.succ ∨ R (u r.castSucc) (u r.succ) = true) ↔
      Relation.ReflTransGen (fun a b => R a b = true) i j := by
  constructor
  · rintro ⟨u, hu0, hul, hustep⟩
    have hpref : ∀ k : Fin (t + 1), Relation.ReflTransGen (fun a b => R a b = true) i (u k) := by
      intro k
      induction k using Fin.induction with
      | zero => rw [hu0]
      | succ k ih =>
        rcases hustep k with heq | hstep
        · exact heq ▸ ih
        · exact Relation.ReflTransGen.tail ih hstep
    rw [← hul]; exact hpref (Fin.last t)
  · intro hrt
    have hex_len : ∃ k : ℕ, ∃ u : Fin (k + 1) → Fin s, u 0 = i ∧ u (Fin.last k) = j ∧
        ∀ r : Fin k, R (u r.castSucc) (u r.succ) = true := by
      induction hrt with
      | refl => exact ⟨0, fun _ => i, rfl, rfl, fun r => Fin.elim0 r⟩
      | @tail b c _ hbc ih =>
        obtain ⟨k, u, hu0, hub, hust⟩ := ih
        refine ⟨k + 1, Fin.snoc u c, by simp [hu0], by simp, fun r => ?_⟩
        refine Fin.lastCases ?_ (fun r' => ?_) r
        · simp [Fin.snoc_castSucc, Fin.snoc_last, hub, hbc]
        · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
          exact hust r'
    classical
    let k0 := Nat.find hex_len
    obtain ⟨u, hu0, hul, hust⟩ := Nat.find_spec hex_len
    have hk0_lt : k0 < s := by
      by_contra hge
      have hcard : Fintype.card (Fin s) < Fintype.card (Fin (k0 + 1)) := by simp; omega
      obtain ⟨a, b, hne, hab⟩ := Fintype.exists_ne_map_eq_of_card_lt u hcard
      have hshort : ∀ {p q : Fin (k0 + 1)}, p < q → u p = u q → False := by
        intro p q hpq hupq
        let k' := k0 - (q.val - p.val)
        have hk'_lt : k' < k0 := by omega
        let v : Fin (k' + 1) → Fin s := fun r =>
          if hr : r.val ≤ p.val then u ⟨r.val, by omega⟩
          else u ⟨r.val + (q.val - p.val), by omega⟩
        have hv0 : v 0 = i := by simp [v, hu0]
        have hvl : v (Fin.last k') = j := by
          dsimp only [v, Fin.last]
          by_cases hle : k' ≤ p.val
          · have hq0 : q.val = k0 := by omega
            have hp_eq : k' = p.val := by omega
            rw [dite_eq_left hle]
            have h1 : (⟨k', by omega⟩ : Fin (k0 + 1)) = p := Fin.ext hp_eq
            have h2 : q = Fin.last k0 := Fin.ext hq0
            rw [h1, hupq, h2, hul]
          · rw [dite_eq_right hle]
            have h2 : (⟨k' + (q.val - p.val), by omega⟩ : Fin (k0 + 1)) = Fin.last k0 :=
              Fin.ext (by dsimp [k']; omega)
            rw [h2, hul]
        have hvst : ∀ r : Fin k', R (v r.castSucc) (v r.succ) = true := by
          intro r
          dsimp only [v]
          simp only [Fin.val_castSucc, Fin.val_succ]
          by_cases h1 : r.val < p.val
          · rw [dite_eq_left (by omega : r.val ≤ p.val),
              dite_eq_left (by omega : r.val + 1 ≤ p.val)]
            exact hust ⟨r.val, by omega⟩
          · by_cases h2 : r.val = p.val
            · rw [dite_eq_left (by omega : r.val ≤ p.val),
                dite_eq_right (by omega : ¬ r.val + 1 ≤ p.val)]
              have hp' : (⟨r.val, by omega⟩ : Fin (k0 + 1)) = p := Fin.ext h2
              rw [hp', hupq]
              have hq' : q = (⟨q.val, by omega⟩ : Fin k0).castSucc := Fin.ext rfl
              have hqs : (⟨r.val + 1 + (q.val - p.val), by omega⟩ : Fin (k0 + 1)) =
                  (⟨q.val, by omega⟩ : Fin k0).succ := Fin.ext (by dsimp; omega)
              exact (congrArg₂ (fun x y => R (u x) (u y) = true) hq' hqs).mpr
                (hust ⟨q.val, by omega⟩)
            · rw [dite_eq_right (by omega : ¬ r.val ≤ p.val),
                dite_eq_right (by omega : ¬ r.val + 1 ≤ p.val)]
              have ha' : (⟨r.val + (q.val - p.val), by omega⟩ : Fin (k0 + 1)) =
                  (⟨r.val + (q.val - p.val), by omega⟩ : Fin k0).castSucc := Fin.ext rfl
              have hb' : (⟨r.val + 1 + (q.val - p.val), by omega⟩ : Fin (k0 + 1)) =
                  (⟨r.val + (q.val - p.val), by omega⟩ : Fin k0).succ := Fin.ext (by dsimp; omega)
              rw [ha', hb']; exact hust ⟨r.val + (q.val - p.val), by omega⟩
        exact Nat.find_min hex_len hk'_lt ⟨v, hv0, hvl, hvst⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hshort hlt hab
      · exact hshort hgt hab.symm
    refine ⟨fun r => if hr : r.val ≤ k0 then u ⟨r.val, by omega⟩ else j,
      by simp [hu0], ?_, fun r => ?_⟩
    · dsimp only [Fin.last]
      rw [dite_eq_right (by omega : ¬ t ≤ k0)]
    · dsimp only
      simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases h1 : r.val < k0
      · rw [dite_eq_left (by omega : r.val ≤ k0), dite_eq_left (by omega : r.val + 1 ≤ k0)]
        exact Or.inr (hust ⟨r.val, h1⟩)
      · by_cases h2 : r.val = k0
        · rw [dite_eq_left (by omega : r.val ≤ k0), dite_eq_right (by omega : ¬ r.val + 1 ≤ k0)]
          left; have : (⟨r.val, by omega⟩ : Fin (k0 + 1)) = Fin.last k0 := Fin.ext h2
          rw [this, hul]
        · rw [dite_eq_right (by omega : ¬ r.val ≤ k0),
            dite_eq_right (by omega : ¬ r.val + 1 ≤ k0)]
          exact Or.inl rfl

end BoolReachability

end Papers.arxiv_2512_09374

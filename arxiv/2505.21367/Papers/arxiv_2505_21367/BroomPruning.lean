module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micha Christoph, Raphael Steiner, "Proof of
   the KAMAK tree conjecture", arXiv:2505.21367, https://arxiv.org/abs/2505.21367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21367.Defs

import Mathlib.Tactic

/-!
# Out-Arborescence Subtrees, Degree Pruning, and Broom Leaf Bounds

This module establishes the deterministic structural, degree-pruning, stem-gluing, and
leaf-counting lemmas for out-arborescences, balanced out-arborescences, brooms, and broom digraphs
used throughout Section 2 of `arXiv:2505.21367`:

1. **Sub-arborescence criteria, isomorphism transfer, stem attachment, and broom-digraph lifting**:
   `IsOutArborescence.of_subgraph_reflTransGen`, `IsOutArborescence.induce_reflTransGen`,
   `IsOutArborescence.of_iso`, `IsBalancedOutArborescence.of_iso`, `IsBroom.of_iso`,
   `exists_broom_by_stems`, and `liftSubBroomDigraph`.
2. **Degree-pruning and sink-count bounds on balanced out-arborescences and brooms**:
   `exists_balancedOutArborescence_subgraph_of_ge`, `IsBroom.exists_subgraph_of_le`,
   `IsBroomDigraph.exists_subgraph_of_le`, `IsBalancedOutArborescence.ncard_sinks_eq`, and
   `IsBroom.ncard_sinks_le`.

## Main declarations

- `Papers.arxiv_2505_21367.IsOutArborescence.of_subgraph_reflTransGen`,
  `Papers.arxiv_2505_21367.IsOutArborescence.induce_reflTransGen`
- `Papers.arxiv_2505_21367.exists_broom_by_stems`,
  `Papers.arxiv_2505_21367.liftSubBroomDigraph`
- `Papers.arxiv_2505_21367.exists_balancedOutArborescence_subgraph_of_ge`,
  `Papers.arxiv_2505_21367.IsBroom.exists_subgraph_of_le`,
  `Papers.arxiv_2505_21367.IsBroomDigraph.exists_subgraph_of_le`
- `Papers.arxiv_2505_21367.IsBalancedOutArborescence.ncard_sinks_eq`,
  `Papers.arxiv_2505_21367.IsBroom.ncard_sinks_le`

## Source correspondence

- `main.tex` (`arXiv:2505.21367`):
  - Section `\label{sec:aux}` (L133–L157): structural properties of `(k, d)`-brooms and
    `(k, d)`-broom digraphs, together with the degree-pruning and leaf-count bounds invoked in
    Lemma `\label{lem: lovasz trick}` (L209–L211) and Lemma `\label{Clean-up}` (L252).

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2505_21367

section SubArborescenceAndIso

variable {U V : Type*}

/-- Length of concatenated `TauCeti.ArrowWalk`s. -/
theorem arrowWalk_length_comp {Q : V → V → Type*} {a b c : V}
    (p : TauCeti.ArrowWalk Q a b) (q : TauCeti.ArrowWalk Q b c) :
    TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.comp p q) =
      TauCeti.ArrowWalk.length p + TauCeti.ArrowWalk.length q := by
  induction q with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private lemma reachable_toSimpleGraphInclusive_of_reflTransGen {D : Digraph V}
    (hloop : D.IsLoopless) {u v : V} (h : ReflTransGen D.Adj u v) :
    D.toSimpleGraphInclusive.Reachable u v := by
  induction h with
  | refl => rfl
  | @tail a b _ hab ih =>
    exact ih.trans (SimpleGraph.Adj.reachable ⟨hloop.ne_of_adj hab, .inl hab⟩)

/-- Any subdigraph `G : T.Subgraph` of an out-arborescence `T` rooted at `r` containing `r` is
itself an out-arborescence rooted at `⟨r, hr⟩` as soon as every vertex of `G` is reachable from
`⟨r, hr⟩` along directed arcs of `G`. -/
theorem IsOutArborescence.of_subgraph_reflTransGen {T : Digraph V} {r : V}
    (hT : IsOutArborescence T r) {G : T.Subgraph} (hr : r ∈ G.verts)
    (hreach : ∀ v : G.verts, ReflTransGen G.coe.Adj ⟨r, hr⟩ v) :
    IsOutArborescence G.coe ⟨r, hr⟩ := by
  rw [isOutArborescence_iff]
  have _ : Nonempty G.verts := ⟨⟨r, hr⟩⟩
  have hOr : G.coe.IsOriented := G.isOriented hT.isRootedTree.isRootedForest.isOriented
  have hAcyc_coe : G.coe.IsAcyclic := by
    have hpush : ∀ a b : G.verts, TransGen G.coe.Adj a b → TransGen T.Adj a.1 b.1 := by
      intro a b h; induction h with
      | single hab => exact .single (G.adj_sub hab)
      | @tail _ _ _ hab ih => exact ih.tail (G.adj_sub hab)
    exact fun v hvv ↦ hT.isRootedTree.isAcyclic v.1 (hpush v v hvv)
  have hOF : G.coe.IsOutForest :=
    ⟨hAcyc_coe, fun _ _ _ h₁ h₂ ↦
      Subtype.ext (hT.isOutForest.2 _ _ _ (G.adj_sub h₁) (G.adj_sub h₂))⟩
  have hAcyc : G.coe.toSimpleGraphInclusive.IsAcyclic := hOF.isAcyclic_toSimpleGraphInclusive
  have hConn : G.coe.toSimpleGraphInclusive.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have hra := reachable_toSimpleGraphInclusive_of_reflTransGen hOr.isLoopless (hreach a)
    have hrb := reachable_toSimpleGraphInclusive_of_reflTransGen hOr.isLoopless (hreach b)
    exact hra.symm.trans hrb
  have hSub : ∀ v : G.verts, (G.coe.inNeighborSet v).Subsingleton :=
    hOF.inNeighborSet_subsingleton
  have hSrc : G.coe.IsSource ⟨r, hr⟩ := fun v hv ↦ hT.isSource v.1 (G.adj_sub hv)
  exact ⟨⟨⟨hOr, hConn, hAcyc⟩, hSub⟩, hSrc, hreach⟩

/-- In any sub-arborescence `G : T.Subgraph` of `T` sharing root `r`, `arborDepth` agrees with
`arborDepth` in `T`. -/
theorem arborDepth_subgraph_eq {T : Digraph V} {r : V} (hT : IsOutArborescence T r)
    {G : T.Subgraph} {hr : r ∈ G.verts} (hG : IsOutArborescence G.coe ⟨r, hr⟩) (v : G.verts) :
    arborDepth G.coe ⟨r, hr⟩ v = arborDepth T r v.1 := by
  obtain ⟨w⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hG.reflTransGen v)
  let liftW : ∀ {a b : G.verts},
      TauCeti.ArrowWalk G.coe.AdjHom a b → TauCeti.ArrowWalk T.AdjHom a.1 b.1 := by
    intro a b p
    induction p with
    | nil => exact TauCeti.ArrowWalk.nil a.1
    | cons p' e ih => exact TauCeti.ArrowWalk.cons ih ⟨G.adj_sub e.down⟩
  have hlen : ∀ {a b : G.verts} (p : TauCeti.ArrowWalk G.coe.AdjHom a b),
      TauCeti.ArrowWalk.length (liftW p) = TauCeti.ArrowWalk.length p := by
    intro a b p
    induction p with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  rw [hG.arborDepth_eq_length w, hT.arborDepth_eq_length (liftW w), hlen]

/-- Pull back `IsOutArborescence` along a digraph isomorphism `φ : S.Iso T`. -/
theorem IsOutArborescence.of_iso {S : Digraph U} {T : Digraph V} (φ : S.Iso T) {r : U}
    (hT : IsOutArborescence T (φ r)) : IsOutArborescence S r := by
  rw [isOutArborescence_iff] at hT ⊢
  obtain ⟨hRT, hSrc, hReach⟩ := hT
  have hSG_iso : S.toSimpleGraphInclusive ≃g T.toSimpleGraphInclusive :=
    { toEquiv := φ.toEquiv
      map_rel_iff' := by
        intro a b
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_eq,
          RelIso.coe_fn_toEquiv, φ.injective.eq_iff, φ.map_rel_iff] }
  have hOr : S.IsOriented :=
    fun _ _ hab hba ↦ hRT.isRootedForest.isOriented (φ.map_rel_iff.mpr hab) (φ.map_rel_iff.mpr hba)
  have hTree : S.toSimpleGraphInclusive.IsTree :=
    ⟨hSG_iso.connected_iff.mpr hRT.1.2.1, hSG_iso.isAcyclic_iff.mpr hRT.1.2.2⟩
  have hSub : ∀ v : U, (S.inNeighborSet v).Subsingleton :=
    fun v a ha b hb ↦ φ.injective (hRT.2 (φ v) (φ.map_rel_iff.mpr ha) (φ.map_rel_iff.mpr hb))
  have hSrcS : S.IsSource r := fun a ha ↦ hSrc (φ a) (φ.map_rel_iff.mpr ha)
  have hReachS : ∀ v : U, ReflTransGen S.Adj r v := by
    intro v
    have hφ : ReflTransGen T.Adj (φ r) (φ v) := hReach (φ v)
    have hpull : ∀ x y : V, ReflTransGen T.Adj x y →
        ReflTransGen S.Adj (φ.symm x) (φ.symm y) := by
      intro x y hxy
      induction hxy with
      | refl => rfl
      | @tail a b _ hab ih =>
        exact ih.tail (φ.map_rel_iff.mp (by simpa using hab))
    simpa using hpull (φ r) (φ v) hφ
  exact ⟨⟨⟨hOr, hTree⟩, hSub⟩, hSrcS, hReachS⟩

/-- Pull back `IsBalancedOutArborescence` along a digraph isomorphism `φ : S.Iso T`. -/
theorem IsBalancedOutArborescence.of_iso {S : Digraph U} {T : Digraph V} (φ : S.Iso T) {r : U}
    {ℓ d : ℕ} (hT : IsBalancedOutArborescence T (φ r) ℓ d) :
    IsBalancedOutArborescence S r ℓ d := by
  rw [isBalancedOutArborescence_iff] at hT ⊢
  obtain ⟨hArbT, hSinkT, hDegT⟩ := hT
  have hArbS : IsOutArborescence S r := hArbT.of_iso φ
  have hSink_iff : ∀ v : U, S.IsSink v ↔ T.IsSink (φ v) := by
    intro v
    refine ⟨fun hs y hy ↦ ?_, fun hs y hy ↦ hs (φ y) (φ.map_rel_iff.mpr hy)⟩
    exact hs (φ.symm y) (φ.map_rel_iff.mp (by simpa using hy))
  refine ⟨hArbS, fun v hsv ↦ ?_, fun v hnsv ↦ ?_⟩
  · obtain ⟨w⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hArbS.reflTransGen v)
    let mapW : ∀ {a b : U},
        TauCeti.ArrowWalk S.AdjHom a b → TauCeti.ArrowWalk T.AdjHom (φ a) (φ b) := by
      intro a b p
      induction p with
      | nil => exact TauCeti.ArrowWalk.nil (φ a)
      | cons p' e ih => exact TauCeti.ArrowWalk.cons ih ⟨φ.map_rel_iff.mpr e.down⟩
    have hlen : ∀ {a b : U} (p : TauCeti.ArrowWalk S.AdjHom a b),
        TauCeti.ArrowWalk.length (mapW p) = TauCeti.ArrowWalk.length p := by
      intro a b p
      induction p with
      | nil => rfl
      | cons _ _ ih => exact congrArg Nat.succ ih
    rw [hArbS.arborDepth_eq_length w, ← hlen w, ← hArbT.arborDepth_eq_length (mapW w)]
    exact hSinkT (φ v) ((hSink_iff v).mp hsv)
  · have hnsT : ¬ T.IsSink (φ v) := fun hs ↦ hnsv ((hSink_iff v).mpr hs)
    have himg : T.outNeighborSet (φ v) = φ '' (S.outNeighborSet v) := by
      ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_image]
      exact ⟨fun h ↦ ⟨φ.symm y, φ.map_rel_iff.mp (by simpa using h), φ.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ hxy ▸ φ.map_rel_iff.mpr hx⟩
    have hnc := hDegT (φ v) hnsT
    rw [himg, Set.ncard_image_of_injective _ φ.injective] at hnc
    exact hnc

/-- Pull back `IsBroom` along a digraph isomorphism `φ : S.Iso T`. -/
theorem IsBroom.of_iso {S : Digraph U} {T : Digraph V} (φ : S.Iso T) {r : U} {k d : ℕ}
    (hT : IsBroom T (φ r) k d) : IsBroom S r k d := by
  rw [isBroom_iff] at hT ⊢
  obtain ⟨hd, hArbT, hcases⟩ := hT
  have hArbS : IsOutArborescence S r := hArbT.of_iso φ
  have hrt_iff : ∀ a b : U, ReflTransGen S.Adj a b ↔ ReflTransGen T.Adj (φ a) (φ b) := by
    intro a b
    constructor
    · intro h; induction h with
      | refl => rfl
      | @tail x y _ hxy ih => exact ih.tail (φ.map_rel_iff.mpr hxy)
    · intro h
      have hpull : ∀ x y : V, ReflTransGen T.Adj x y →
          ReflTransGen S.Adj (φ.symm x) (φ.symm y) := by
        intro x y hxy; induction hxy with
        | refl => rfl
        | @tail x' y' _ hx'y' ih => exact ih.tail (φ.map_rel_iff.mp (by simpa using hx'y'))
      simpa using hpull (φ a) (φ b) h
  have htr_iff : ∀ a b : U, TransGen S.Adj a b ↔ TransGen T.Adj (φ a) (φ b) := by
    intro a b
    constructor
    · intro h; induction h with
      | single hxy => exact .single (φ.map_rel_iff.mpr hxy)
      | @tail x y _ hxy ih => exact ih.tail (φ.map_rel_iff.mpr hxy)
    · intro h
      have hpull : ∀ x y : V, TransGen T.Adj x y →
          TransGen S.Adj (φ.symm x) (φ.symm y) := by
        intro x y hxy; induction hxy with
        | single hx'y' => exact .single (φ.map_rel_iff.mp (by simpa using hx'y'))
        | @tail x' y' _ hx'y' ih => exact ih.tail (φ.map_rel_iff.mp (by simpa using hx'y'))
      simpa using hpull (φ a) (φ b) h
  have hncard_out : ∀ a : U, (S.outNeighborSet a).ncard = (T.outNeighborSet (φ a)).ncard := by
    intro a
    have himg : T.outNeighborSet (φ a) = φ '' (S.outNeighborSet a) := by
      ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_image]
      exact ⟨fun h ↦ ⟨φ.symm y, φ.map_rel_iff.mp (by simpa using h), φ.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ hxy ▸ φ.map_rel_iff.mpr hx⟩
    rw [himg, Set.ncard_image_of_injective _ φ.injective]
  refine ⟨hd, hArbS, ?_⟩
  rcases hcases with ⟨ℓ, hℓ1, hℓk, hBal⟩ | ⟨hrdeg, hsub⟩
  · exact .inl ⟨ℓ, hℓ1, hℓk, hBal.of_iso φ⟩
  · refine .inr ⟨by rw [hncard_out r, hrdeg], fun c hrc ↦ ?_⟩
    obtain ⟨uT, hcuT, hw1, hBalT⟩ := hsub (φ c) (φ.map_rel_iff.mpr hrc)
    let u : U := φ.symm uT
    have hφu : φ u = uT := φ.apply_symm_apply uT
    have hcu : ReflTransGen S.Adj c u := (hrt_iff c u).mpr (hφu ▸ hcuT)
    have hmem_inv : ∀ w : {v : V | ReflTransGen T.Adj uT v},
        ReflTransGen S.Adj u (φ.symm w.1) := by
      intro w
      have hwT : ReflTransGen T.Adj (φ u) (φ (φ.symm w.1)) := by
        rw [hφu, φ.apply_symm_apply]
        exact w.2
      exact (hrt_iff u (φ.symm w.1)).mpr hwT
    let ψ : (S.induce {v : U | ReflTransGen S.Adj u v}).Iso
        (T.induce {v : V | ReflTransGen T.Adj uT v}) :=
      { toEquiv :=
          { toFun := fun z ↦ ⟨φ z.1, hφu ▸ (hrt_iff u z.1).mp z.2⟩
            invFun := fun w ↦ ⟨φ.symm w.1, hmem_inv w⟩
            left_inv := fun z ↦ by ext; exact φ.symm_apply_apply z.1
            right_inv := fun w ↦ by ext; exact φ.apply_symm_apply w.1 }
        map_rel_iff' := by
          intro a b
          change (T.induce {v : V | ReflTransGen T.Adj uT v}).Adj ⟨φ a.1, _⟩ ⟨φ b.1, _⟩ ↔
            (S.induce {v : U | ReflTransGen S.Adj u v}).Adj a b
          rw [Digraph.induce_adj, Digraph.induce_adj, φ.map_rel_iff] }
    have hroot_ψ : ψ ⟨u, .refl⟩ = ⟨uT, .refl⟩ := by ext; exact hφu
    refine ⟨u, hcu, fun w hcw hwu ↦ ?_, ?_⟩
    · rw [hncard_out w]
      exact hw1 (φ w) ((hrt_iff c w).mp hcw) (hφu ▸ (htr_iff w u).mp hwu)
    · apply IsBalancedOutArborescence.of_iso ψ
      rwa [hroot_ψ]

/-- In an out-arborescence `T` rooted at `r`, the induced subdigraph on the descendants
`{v | ReflTransGen T.Adj u v}` of any vertex `u` is an out-arborescence rooted at `⟨u, .refl⟩`. -/
theorem IsOutArborescence.induce_reflTransGen {T : Digraph V} {r : V}
    (hT : IsOutArborescence T r) (u : V) :
    IsOutArborescence (T.induce {v : V | ReflTransGen T.Adj u v}) ⟨u, .refl⟩ := by
  let S : Set V := {v : V | ReflTransGen T.Adj u v}
  rw [isOutArborescence_iff]
  have _ : Nonempty S := ⟨⟨u, .refl⟩⟩
  have hwalk_mem : ∀ {a b : V} (q : TauCeti.ArrowWalk T.AdjHom a b),
      ReflTransGen T.Adj u a → ∀ w ∈ q.vertices, w ∈ S := by
    intro a b q hua w hw
    induction q with
    | nil =>
      simp only [Quiver.Path.vertices_nil, List.mem_singleton] at hw
      subst hw; exact hua
    | cons q' e ih =>
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
        List.mem_append, List.mem_singleton] at hw
      rcases hw with hmem | rfl
      · exact ih hmem
      · exact (hua.trans (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q'⟩)).tail e.down
  have hreach : ∀ v : S, ReflTransGen (T.induce S).Adj ⟨u, .refl⟩ v := by
    intro ⟨v, huv⟩
    rw [Digraph.reflTransGen_induce_iff]
    obtain ⟨q⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr huv
    exact ⟨q, hwalk_mem q .refl⟩
  have hOr : (T.induce S).IsOriented := hT.isRootedTree.isRootedForest.isOriented.induce S
  have hOF : (T.induce S).IsOutForest := hT.isOutForest.induce S
  have hAcyc : (T.induce S).toSimpleGraphInclusive.IsAcyclic := hOF.isAcyclic_toSimpleGraphInclusive
  have hConn : (T.induce S).toSimpleGraphInclusive.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have hua := reachable_toSimpleGraphInclusive_of_reflTransGen hOr.isLoopless (hreach a)
    have hub := reachable_toSimpleGraphInclusive_of_reflTransGen hOr.isLoopless (hreach b)
    exact hua.symm.trans hub
  have hSub : ∀ v : S, ((T.induce S).inNeighborSet v).Subsingleton :=
    hOF.inNeighborSet_subsingleton
  have hSrc : (T.induce S).IsSource ⟨u, .refl⟩ := by
    intro ⟨w, huw⟩ hwu
    exact hT.isRootedTree.isAcyclic u (Relation.TransGen.tail' huw (Digraph.induce_adj.mp hwu))
  exact ⟨⟨⟨hOr, hConn, hAcyc⟩, hSub⟩, hSrc, hreach⟩

theorem isSink_induce_reflTransGen_iff {T : Digraph V} (u : V)
    (v : {x : V | ReflTransGen T.Adj u x}) :
    (T.induce {x : V | ReflTransGen T.Adj u x}).IsSink v ↔ T.IsSink v.1 := by
  constructor
  · intro hs y hvy
    exact hs ⟨y, v.2.tail hvy⟩ (Digraph.induce_adj.mpr hvy)
  · intro hs y hvy
    exact hs y.1 (Digraph.induce_adj.mp hvy)

theorem outNeighborSet_ncard_induce_reflTransGen {T : Digraph V} (u : V)
    (v : {x : V | ReflTransGen T.Adj u x}) :
    ((T.induce {x : V | ReflTransGen T.Adj u x}).outNeighborSet v).ncard =
      (T.outNeighborSet v.1).ncard := by
  have himg : T.outNeighborSet v.1 =
      Subtype.val '' ((T.induce {x : V | ReflTransGen T.Adj u x}).outNeighborSet v) := by
    ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_image, Subtype.exists,
      Digraph.induce_adj, Set.mem_ofPred_eq]
    exact ⟨fun hvy ↦ ⟨y, v.2.tail hvy, hvy, rfl⟩, fun ⟨_, _, hvy, rfl⟩ ↦ hvy⟩
  rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective]

theorem arborDepth_induce_reflTransGen {T : Digraph V} {r : V} (hT : IsOutArborescence T r)
    (u : V) (v : {x : V | ReflTransGen T.Adj u x}) :
    arborDepth T r v.1 =
      arborDepth T r u + arborDepth (T.induce {x : V | ReflTransGen T.Adj u x}) ⟨u, .refl⟩ v := by
  have hTu := hT.induce_reflTransGen u
  obtain ⟨wu⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hT.reflTransGen u)
  obtain ⟨wv⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hTu.reflTransGen v)
  let liftW : ∀ {a b : {x : V | ReflTransGen T.Adj u x}},
      TauCeti.ArrowWalk (T.induce {x : V | ReflTransGen T.Adj u x}).AdjHom a b →
        TauCeti.ArrowWalk T.AdjHom a.1 b.1 := by
    intro a b p
    induction p with
    | nil => exact TauCeti.ArrowWalk.nil a.1
    | cons p' e ih => exact TauCeti.ArrowWalk.cons ih ⟨Digraph.induce_adj.mp e.down⟩
  have hlen : ∀ {a b : {x : V | ReflTransGen T.Adj u x}}
      (p : TauCeti.ArrowWalk (T.induce {x : V | ReflTransGen T.Adj u x}).AdjHom a b),
      TauCeti.ArrowWalk.length (liftW p) = TauCeti.ArrowWalk.length p := by
    intro a b p
    induction p with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  let wtot : TauCeti.ArrowWalk T.AdjHom r v.1 := TauCeti.ArrowWalk.comp wu (liftW wv)
  have htot_len := arrowWalk_length_comp wu (liftW wv)
  rw [hT.arborDepth_eq_length wtot, hT.arborDepth_eq_length wu, hTu.arborDepth_eq_length wv,
    htot_len, hlen]

theorem root_notMem_reflTransGen_child {T : Digraph V} {r c : V}
    (hT : IsOutArborescence T r) (hc : T.Adj r c) :
    r ∉ {v : V | ReflTransGen T.Adj c v} := by
  intro hcr
  rw [Set.mem_ofPred_eq] at hcr
  exact hT.isRootedTree.isAcyclic r (TransGen.head' hc hcr)

/-- Distinct children `c₁ ≠ c₂` of `r` in an out-arborescence have disjoint descendant sets. -/
theorem disjoint_reflTransGen_of_children {T : Digraph V} {r c₁ c₂ : V}
    (hT : IsOutArborescence T r) (hc₁ : T.Adj r c₁) (hc₂ : T.Adj r c₂) (hne : c₁ ≠ c₂) :
    Disjoint {v : V | ReflTransGen T.Adj c₁ v} {v : V | ReflTransGen T.Adj c₂ v} := by
  rw [Set.disjoint_left]
  intro v h₁ h₂
  rw [Set.mem_ofPred_eq] at h₁ h₂
  rcases hT.isOutForest.comparable_of_reflTransGen_right h₁ h₂ with h12 | h21
  · rcases ReflTransGen.cases_tail h12 with rfl | ⟨w, hc₁w, hwc₂⟩
    · exact hne rfl
    · have hwr : w ≠ r := fun heq ↦ root_notMem_reflTransGen_child hT hc₁ (heq ▸ hc₁w)
      exact hwr (hT.isOutForest.eq_of_adj_right hwc₂ hc₂)
  · rcases ReflTransGen.cases_tail h21 with rfl | ⟨w, hc₂w, hwc₁⟩
    · exact hne rfl
    · have hwr : w ≠ r := fun heq ↦ root_notMem_reflTransGen_child hT hc₂ (heq ▸ hc₂w)
      exact hwr (hT.isOutForest.eq_of_adj_right hwc₁ hc₁)

private lemma transGen_of_reflTransGen_of_ne {R : V → V → Prop} {a b : V}
    (h : ReflTransGen R a b) (hne : a ≠ b) : TransGen R a b := by
  rcases ReflTransGen.cases_head h with rfl | ⟨c, hac, hcb⟩
  · exact (hne rfl).elim
  · exact TransGen.head' hac hcb

private lemma transGen_of_reflTransGen_left {R : V → V → Prop} {a b c : V}
    (hab : ReflTransGen R a b) (hbc : TransGen R b c) : TransGen R a c := by
  rcases ReflTransGen.cases_head hab with rfl | ⟨d, had, hdb⟩
  · exact hbc
  · exact (TransGen.head' had hdb).trans hbc

/-- Glue a family of sub-arborescences `(B c)_{c ∈ C}` inside the child subtrees of `C ⊆ N_T^+(r)`
under root `r` into a single subdigraph of `T`. -/
private def glueChildSubgraphs {T : Digraph V} (r : V) (C : Set V) (hC : C ⊆ T.outNeighborSet r)
    (B : ∀ c : C, (T.induce {v : V | ReflTransGen T.Adj c.1 v}).Subgraph)
    (hroot : ∀ c : C, ⟨c.1, .refl⟩ ∈ (B c).verts) : T.Subgraph where
  verts := {r} ∪ ⋃ c : C, Subtype.val '' (B c).verts
  Adj x y := (x = r ∧ y ∈ C) ∨
    ∃ (c : C) (hx : ReflTransGen T.Adj c.1 x) (hy : ReflTransGen T.Adj c.1 y),
      (B c).Adj ⟨x, hx⟩ ⟨y, hy⟩
  adj_sub := by
    rintro x y (⟨rfl, hy⟩ | ⟨c, hx, hy, hadj⟩)
    · exact hC hy
    · exact Digraph.induce_adj.mp ((B c).adj_sub hadj)
  head_vert := by
    rintro x y (⟨rfl, _⟩ | ⟨c, hx, _, hadj⟩)
    · exact Or.inl (Set.mem_singleton x)
    · exact .inr (Set.mem_iUnion.mpr ⟨c, ⟨x, hx⟩, (B c).head_vert hadj, rfl⟩)
  tail_vert := by
    rintro x y (⟨_, hy⟩ | ⟨c, _, hy, hadj⟩)
    · exact .inr (Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ⟨y, .refl⟩, hroot ⟨y, hy⟩, rfl⟩)
    · exact .inr (Set.mem_iUnion.mpr ⟨c, ⟨y, hy⟩, (B c).tail_vert hadj, rfl⟩)

private lemma root_mem_glueChildSubgraphs {T : Digraph V} (r : V) (C : Set V)
    (hC : C ⊆ T.outNeighborSet r)
    (B : ∀ c : C, (T.induce {v : V | ReflTransGen T.Adj c.1 v}).Subgraph)
    (hroot : ∀ c : C, ⟨c.1, .refl⟩ ∈ (B c).verts) :
    r ∈ (glueChildSubgraphs r C hC B hroot).verts :=
  Or.inl (Set.mem_singleton r)

private theorem isOutArborescence_glueChildSubgraphs {T : Digraph V} {r : V}
    (hT : IsOutArborescence T r) {C : Set V} (hC : C ⊆ T.outNeighborSet r)
    (B : ∀ c : C, (T.induce {v : V | ReflTransGen T.Adj c.1 v}).Subgraph)
    (hroot : ∀ c : C, ⟨c.1, .refl⟩ ∈ (B c).verts)
    (hB : ∀ c : C, IsOutArborescence (B c).coe ⟨⟨c.1, .refl⟩, hroot c⟩) :
    IsOutArborescence (glueChildSubgraphs r C hC B hroot).coe
      ⟨r, root_mem_glueChildSubgraphs r C hC B hroot⟩ := by
  let G := glueChildSubgraphs r C hC B hroot
  let hrG := root_mem_glueChildSubgraphs r C hC B hroot
  apply hT.of_subgraph_reflTransGen hrG
  rintro ⟨v, hv_r | hv⟩
  · have hvr : v = r := Set.mem_singleton_iff.mp hv_r
    subst hvr; exact .refl
  · obtain ⟨c, ⟨x, hx⟩, hxb, rfl⟩ := Set.mem_iUnion.mp hv
    have hcG : c.1 ∈ G.verts :=
      .inr (Set.mem_iUnion.mpr ⟨c, ⟨c.1, .refl⟩, hroot c, rfl⟩)
    have hrc : G.coe.Adj ⟨r, hrG⟩ ⟨c.1, hcG⟩ := .inl ⟨rfl, c.2⟩
    have hcx_coe : ReflTransGen (B c).coe.Adj ⟨⟨c.1, .refl⟩, hroot c⟩ ⟨⟨x, hx⟩, hxb⟩ :=
      (hB c).reflTransGen _
    have hlift : ∀ z : (B c).verts,
        ReflTransGen (B c).coe.Adj ⟨⟨c.1, .refl⟩, hroot c⟩ z →
          ReflTransGen G.coe.Adj ⟨c.1, hcG⟩
            ⟨z.1.1, .inr (Set.mem_iUnion.mpr ⟨c, z.1, z.2, rfl⟩)⟩ := by
      intro z hz
      induction hz with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        exact ih.tail (.inr ⟨c, a.1.2, b.1.2, hab⟩)
    exact (ReflTransGen.single hrc).trans (hlift ⟨⟨x, hx⟩, hxb⟩ hcx_coe)

private theorem outNeighborSet_root_glueChildSubgraphs {T : Digraph V} {r : V}
    (hT : IsOutArborescence T r) {C : Set V} (hC : C ⊆ T.outNeighborSet r)
    (B : ∀ c : C, (T.induce {v : V | ReflTransGen T.Adj c.1 v}).Subgraph)
    (hroot : ∀ c : C, ⟨c.1, .refl⟩ ∈ (B c).verts) :
    Subtype.val '' ((glueChildSubgraphs r C hC B hroot).coe.outNeighborSet
      ⟨r, root_mem_glueChildSubgraphs r C hC B hroot⟩) = C := by
  let G := glueChildSubgraphs r C hC B hroot
  ext y
  simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Subtype.exists,
    Digraph.Subgraph.coe_adj]
  constructor
  · rintro ⟨_, _, ⟨_, hyC⟩ | ⟨c, hr, _, _⟩, rfl⟩
    · exact hyC
    · exact (root_notMem_reflTransGen_child hT (hC c.2) hr).elim
  · intro hyC
    have hy_mem : y ∈ G.verts :=
      .inr (Set.mem_iUnion.mpr ⟨⟨y, hyC⟩, ⟨y, .refl⟩, hroot ⟨y, hyC⟩, rfl⟩)
    exact ⟨y, hy_mem, .inl ⟨rfl, hyC⟩, rfl⟩

private theorem glueChildSubgraphs_adj_child_iff {T : Digraph V} {r : V}
    (hT : IsOutArborescence T r) {C : Set V} (hC : C ⊆ T.outNeighborSet r)
    (B : ∀ c : C, (T.induce {v : V | ReflTransGen T.Adj c.1 v}).Subgraph)
    (hroot : ∀ c : C, ⟨c.1, .refl⟩ ∈ (B c).verts)
    (c : C) {x : V} (hx : ReflTransGen T.Adj c.1 x) (y : V) :
    (glueChildSubgraphs r C hC B hroot).Adj x y ↔
      ∃ hy : ReflTransGen T.Adj c.1 y, (B c).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · rintro (⟨rfl, _⟩ | ⟨c', hx', hy', hadj⟩)
    · exact (root_notMem_reflTransGen_child hT (hC c.2) hx).elim
    · have heqc : c' = c := by
        by_contra hne
        have hne_val : c'.1 ≠ c.1 := fun h ↦ hne (Subtype.ext h)
        exact Set.disjoint_left.mp
          (disjoint_reflTransGen_of_children hT (hC c'.2) (hC c.2) hne_val) hx' hx
      subst heqc
      exact ⟨hy', hadj⟩
  · rintro ⟨hy, hadj⟩
    exact .inr ⟨c, hx, hy, hadj⟩

private theorem outNeighborSet_child_glueChildSubgraphs {T : Digraph V} {r : V}
    (hT : IsOutArborescence T r) {C : Set V} (hC : C ⊆ T.outNeighborSet r)
    (B : ∀ c : C, (T.induce {v : V | ReflTransGen T.Adj c.1 v}).Subgraph)
    (hroot : ∀ c : C, ⟨c.1, .refl⟩ ∈ (B c).verts)
    (c : C) (z : (B c).verts) :
    Subtype.val '' ((glueChildSubgraphs r C hC B hroot).coe.outNeighborSet
      ⟨z.1.1, .inr (Set.mem_iUnion.mpr ⟨c, z.1, z.2, rfl⟩)⟩) =
      Subtype.val '' (Subtype.val '' ((B c).coe.outNeighborSet z)) := by
  let G := glueChildSubgraphs r C hC B hroot
  ext y
  simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Subtype.exists,
    Digraph.Subgraph.coe_adj]
  constructor
  · rintro ⟨y', _, hxy, heq⟩
    subst heq
    obtain ⟨hy, hadj⟩ := (glueChildSubgraphs_adj_child_iff hT hC B hroot c z.1.2 y').mp hxy
    exact ⟨y', hy, ⟨y', hy, (B c).tail_vert hadj, hadj, rfl⟩, rfl⟩
  · rintro ⟨a', _, ⟨y', hy', hyb, hadj, heq1⟩, rfl⟩
    have hy_eq : y' = a' := congrArg Subtype.val heq1
    subst hy_eq
    have hyG : y' ∈ G.verts := .inr (Set.mem_iUnion.mpr ⟨c, ⟨y', hy'⟩, hyb, rfl⟩)
    exact ⟨y', hyG,
      (glueChildSubgraphs_adj_child_iff hT hC B hroot c z.1.2 y').mpr ⟨hy', hadj⟩, rfl⟩

private theorem isSink_child_glueChildSubgraphs_iff {T : Digraph V} {r : V}
    (hT : IsOutArborescence T r) {C : Set V} (hC : C ⊆ T.outNeighborSet r)
    (B : ∀ c : C, (T.induce {v : V | ReflTransGen T.Adj c.1 v}).Subgraph)
    (hroot : ∀ c : C, ⟨c.1, .refl⟩ ∈ (B c).verts)
    (c : C) (z : (B c).verts) :
    (glueChildSubgraphs r C hC B hroot).coe.IsSink
      ⟨z.1.1, .inr (Set.mem_iUnion.mpr ⟨c, z.1, z.2, rfl⟩)⟩ ↔
      (B c).coe.IsSink z := by
  let G := glueChildSubgraphs r C hC B hroot
  constructor
  · intro hs y hadj
    have hyG : y.1.1 ∈ G.verts := .inr (Set.mem_iUnion.mpr ⟨c, y.1, y.2, rfl⟩)
    exact hs ⟨y.1.1, hyG⟩
      ((glueChildSubgraphs_adj_child_iff hT hC B hroot c z.1.2 y.1.1).mpr ⟨y.1.2, hadj⟩)
  · intro hs y hxy
    obtain ⟨hy, hadj⟩ := (glueChildSubgraphs_adj_child_iff hT hC B hroot c z.1.2 y.1).mp hxy
    exact hs ⟨⟨y.1, hy⟩, (B c).tail_vert hadj⟩ hadj

/-- Given children `C ⊆ N_T^+(r)` with `C.ncard = d` (`1 ≤ d`), a target `u c` reachable from each
`c ∈ C` in an out-arborescence `T`, and a `(k, d)`-balanced sub-arborescence `Gu c` of the
descendant subtree at `u c` whose sinks are sinks of `T`, assembling the unique stems `c →* u c`
together with `Gu c` under `r` produces a `(k, d)`-broom sub-arborescence of `T` whose sinks are
sinks of `T`. -/
theorem exists_broom_by_stems {T : Digraph V} {r : V} (hT : IsOutArborescence T r)
    {k d : ℕ} (hd : 1 ≤ d) {C : Set V} (hC : C ⊆ T.outNeighborSet r) (hC_ncard : C.ncard = d)
    (u : C → V) (hcu : ∀ c : C, ReflTransGen T.Adj c.1 (u c))
    (Gu : ∀ c : C, (T.induce {v : V | ReflTransGen T.Adj (u c) v}).Subgraph)
    (hru : ∀ c : C, ⟨u c, .refl⟩ ∈ (Gu c).verts)
    (hGu_bal : ∀ c : C, IsBalancedOutArborescence (Gu c).coe ⟨⟨u c, .refl⟩, hru c⟩ k d)
    (hGu_sink : ∀ c : C, ∀ x : {v : V | ReflTransGen T.Adj (u c) v}, ∀ hx : x ∈ (Gu c).verts,
      (Gu c).coe.IsSink ⟨x, hx⟩ → T.IsSink x.1) :
    ∃ (G : T.Subgraph) (hr : r ∈ G.verts),
      IsBroom G.coe ⟨r, hr⟩ k d ∧
      ∀ x : V, ∀ hx : x ∈ G.verts, G.coe.IsSink ⟨x, hx⟩ → T.IsSink x := by
  let Pset : C → Set V := fun c ↦ {x : V | ReflTransGen T.Adj c.1 x ∧ TransGen T.Adj x (u c)}
  let B : ∀ c : C, (T.induce {v : V | ReflTransGen T.Adj c.1 v}).Subgraph := fun c ↦
    { verts := {z | z.1 ∈ Pset c ∨
        ∃ huz : ReflTransGen T.Adj (u c) z.1, ⟨z.1, huz⟩ ∈ (Gu c).verts}
      Adj := fun z₁ z₂ ↦
        (z₁.1 ∈ Pset c ∧ (z₂.1 ∈ Pset c ∨ z₂.1 = u c) ∧ T.Adj z₁.1 z₂.1) ∨
        ∃ (hu₁ : ReflTransGen T.Adj (u c) z₁.1) (hu₂ : ReflTransGen T.Adj (u c) z₂.1),
          (Gu c).Adj ⟨z₁.1, hu₁⟩ ⟨z₂.1, hu₂⟩
      adj_sub := by
        rintro z₁ z₂ (⟨_, _, hadj⟩ | ⟨hu₁, hu₂, hadj⟩)
        · exact Digraph.induce_adj.mpr hadj
        · have hadj_ind : (T.induce {v : V | ReflTransGen T.Adj (u c) v}).Adj
              ⟨z₁.1, hu₁⟩ ⟨z₂.1, hu₂⟩ := (Gu c).adj_sub hadj
          have hT_adj : T.Adj z₁.1 z₂.1 := by rwa [Digraph.induce_adj] at hadj_ind
          exact Digraph.induce_adj.mpr hT_adj
      head_vert := by
        rintro z₁ z₂ (⟨hz₁, _, _⟩ | ⟨hu₁, _, hadj⟩)
        · exact .inl hz₁
        · exact .inr ⟨hu₁, (Gu c).head_vert hadj⟩
      tail_vert := by
        rintro z₁ ⟨z₂, hz₂_c⟩ (⟨_, hz₂ | rfl, _⟩ | ⟨_, hu₂, hadj⟩)
        · exact .inl hz₂
        · exact .inr ⟨.refl, hru c⟩
        · exact .inr ⟨hu₂, (Gu c).tail_vert hadj⟩ }
  have hrc : ∀ c : C, ⟨c.1, .refl⟩ ∈ (B c).verts := fun c ↦ by
    rcases eq_or_ne c.1 (u c) with heq | hne
    · have haux : ∀ w : V, w = u c →
          ∃ huz : ReflTransGen T.Adj (u c) w, ⟨w, huz⟩ ∈ (Gu c).verts := by
        rintro _ rfl; exact ⟨.refl, hru c⟩
      exact .inr (haux c.1 heq)
    · exact .inl ⟨.refl, transGen_of_reflTransGen_of_ne (hcu c) hne⟩
  have huc : ∀ c : C, ⟨u c, hcu c⟩ ∈ (B c).verts := fun c ↦ .inr ⟨.refl, hru c⟩
  have huniq_step : ∀ (c : C) {x y₁ y₂ : V}, T.Adj x y₁ → (y₁ ∈ Pset c ∨ y₁ = u c) →
      T.Adj x y₂ → (y₂ ∈ Pset c ∨ y₂ = u c) → y₁ = y₂ := by
    intro c x y₁ y₂ hxy₁ hy₁ hxy₂ hy₂
    have hy₁u : ReflTransGen T.Adj y₁ (u c) :=
      hy₁.elim (fun h ↦ h.2.to_reflTransGen) (fun h ↦ h ▸ .refl)
    have hy₂u : ReflTransGen T.Adj y₂ (u c) :=
      hy₂.elim (fun h ↦ h.2.to_reflTransGen) (fun h ↦ h ▸ .refl)
    rcases hT.isOutForest.comparable_of_reflTransGen_right hy₁u hy₂u with h12 | h21
    · rcases ReflTransGen.cases_tail h12 with rfl | ⟨w, hy₁w, hwy₂⟩
      · rfl
      · have hwx : w = x := hT.isOutForest.eq_of_adj_right hwy₂ hxy₂
        subst w
        exact (hT.isRootedTree.isAcyclic x (TransGen.head' hxy₁ hy₁w)).elim
    · rcases ReflTransGen.cases_tail h21 with rfl | ⟨w, hy₂w, hwy₁⟩
      · rfl
      · have hwx : w = x := hT.isOutForest.eq_of_adj_right hwy₁ hxy₁
        subst w
        exact (hT.isRootedTree.isAcyclic x (TransGen.head' hxy₂ hy₂w)).elim
  have hB_arb : ∀ c : C, IsOutArborescence (B c).coe ⟨⟨c.1, .refl⟩, hrc c⟩ := by
    intro c
    have hTc := hT.induce_reflTransGen c.1
    have hGu_arb := (isBalancedOutArborescence_iff.mp (hGu_bal c)).1
    have hc_to_P : ∀ (y : V) (hcy : ReflTransGen T.Adj c.1 y) (hyu : TransGen T.Adj y (u c))
        (hyb : ⟨y, hcy⟩ ∈ (B c).verts),
        ReflTransGen (B c).coe.Adj ⟨⟨c.1, .refl⟩, hrc c⟩ ⟨⟨y, hcy⟩, hyb⟩ := by
      intro y hcy hyu hyb
      obtain ⟨q⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hcy
      induction q with
      | nil =>
        have heq : (⟨⟨c.1, .refl⟩, hrc c⟩ : (B c).verts) = ⟨⟨c.1, _⟩, hyb⟩ := rfl
        rw [heq]
      | @cons a b q' e ihq =>
        have hca : ReflTransGen T.Adj c.1 a :=
          Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q'⟩
        have hau : TransGen T.Adj a (u c) := TransGen.head e.down hyu
        have ha_mem : ⟨a, hca⟩ ∈ (B c).verts := .inl ⟨hca, hau⟩
        exact (ihq hca hau ha_mem).tail (.inl ⟨⟨hca, hau⟩, .inl ⟨hcy, hyu⟩, e.down⟩)
    have hc_to_u : ReflTransGen (B c).coe.Adj ⟨⟨c.1, .refl⟩, hrc c⟩ ⟨⟨u c, hcu c⟩, huc c⟩ := by
      rcases eq_or_ne c.1 (u c) with heq | hne
      · have heq_sub : (⟨⟨c.1, .refl⟩, hrc c⟩ : (B c).verts) = ⟨⟨u c, hcu c⟩, huc c⟩ := by
          ext; exact heq
        rw [heq_sub]
      · have hctu : TransGen T.Adj c.1 (u c) := transGen_of_reflTransGen_of_ne (hcu c) hne
        obtain ⟨z, hcz, hzu⟩ := TransGen.tail'_iff.mp hctu
        have hzu_tr : TransGen T.Adj z (u c) := .single hzu
        have hz_mem : ⟨z, hcz⟩ ∈ (B c).verts := .inl ⟨hcz, hzu_tr⟩
        exact (hc_to_P z hcz hzu_tr hz_mem).tail (.inl ⟨⟨hcz, hzu_tr⟩, .inr rfl, hzu⟩)
    apply hTc.of_subgraph_reflTransGen (hrc c)
    rintro ⟨⟨x, hcx⟩, ⟨_, hxu⟩ | ⟨hux, hxGu⟩⟩
    · exact hc_to_P x hcx hxu _
    · have hGu_x : ReflTransGen (Gu c).coe.Adj ⟨⟨u c, .refl⟩, hru c⟩ ⟨⟨x, hux⟩, hxGu⟩ :=
        hGu_arb.reflTransGen _
      have hlift : ∀ z : (Gu c).verts,
          ReflTransGen (Gu c).coe.Adj ⟨⟨u c, .refl⟩, hru c⟩ z →
            ReflTransGen (B c).coe.Adj ⟨⟨u c, hcu c⟩, huc c⟩
              ⟨⟨z.1.1, (hcu c).trans z.1.2⟩, .inr ⟨z.1.2, z.2⟩⟩ := by
        intro z hz; induction hz with
        | refl => rfl
        | @tail a b _ hab ihz => exact ihz.tail (.inr ⟨a.1.2, b.1.2, hab⟩)
      exact hc_to_u.trans (hlift ⟨⟨x, hux⟩, hxGu⟩ hGu_x)
  let G := glueChildSubgraphs r C hC B hrc
  let hrG := root_mem_glueChildSubgraphs r C hC B hrc
  have hG_arb : IsOutArborescence G.coe ⟨r, hrG⟩ :=
    isOutArborescence_glueChildSubgraphs hT hC B hrc hB_arb
  have hr_nsinkG : ¬ G.coe.IsSink ⟨r, hrG⟩ := by
    intro hsrG
    have himg := outNeighborSet_root_glueChildSubgraphs hT hC B hrc
    have hemp : G.coe.outNeighborSet ⟨r, hrG⟩ = ∅ := by
      ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
      exact fun hy ↦ hsrG y hy
    rw [hemp, Set.image_empty] at himg
    rw [← himg, Set.ncard_empty] at hC_ncard; omega
  have hG_sinks : ∀ x : V, ∀ hx : x ∈ G.verts, G.coe.IsSink ⟨x, hx⟩ → T.IsSink x := by
    intro x hx hsx
    rcases hx with hx_r | hv
    · have hx_eq : x = r := Set.mem_singleton_iff.mp hx_r
      subst hx_eq
      exact (hr_nsinkG hsx).elim
    · obtain ⟨c, z, hz, rfl⟩ := Set.mem_iUnion.mp hv
      have hsB : (B c).coe.IsSink ⟨z, hz⟩ :=
        (isSink_child_glueChildSubgraphs_iff hT hC B hrc c ⟨z, hz⟩).mp hsx
      rcases hz with ⟨hz1, hzu⟩ | ⟨huz, hzGu⟩
      · exfalso
        obtain ⟨y, hzy, hyu⟩ := TransGen.head'_iff.mp hzu
        have hy_c : ReflTransGen T.Adj c.1 y := z.2.tail hzy
        have hy_P_or_u : y ∈ Pset c ∨ y = u c := by
          rcases eq_or_ne y (u c) with rfl | hne
          · exact .inr rfl
          · exact .inl ⟨hy_c, transGen_of_reflTransGen_of_ne hyu hne⟩
        have hy_mem : ⟨y, hy_c⟩ ∈ (B c).verts := by
          rcases hy_P_or_u with hP | rfl
          · exact .inl hP
          · exact .inr ⟨.refl, hru c⟩
        exact hsB ⟨⟨y, hy_c⟩, hy_mem⟩ (.inl ⟨⟨hz1, hzu⟩, hy_P_or_u, hzy⟩)
      · have hsGu : (Gu c).coe.IsSink ⟨⟨z.1, huz⟩, hzGu⟩ := fun w hw ↦
          hsB ⟨⟨w.1.1, (hcu c).trans w.1.2⟩, .inr ⟨w.1.2, w.2⟩⟩ (.inr ⟨huz, w.1.2, hw⟩)
        exact hGu_sink c ⟨z.1, huz⟩ hzGu hsGu
  refine ⟨G, hrG, ?_, hG_sinks⟩
  rw [isBroom_iff]
  refine ⟨hd, hG_arb, .inr ⟨?_, ?_⟩⟩
  · have himg := outNeighborSet_root_glueChildSubgraphs hT hC B hrc
    have hnc1 : (Subtype.val '' (G.coe.outNeighborSet ⟨r, hrG⟩)).ncard =
        (G.coe.outNeighborSet ⟨r, hrG⟩).ncard :=
      Set.ncard_image_of_injective _ Subtype.val_injective
    rw [← hnc1, himg, hC_ncard]
  · rintro ⟨y, hyG⟩ hry
    have hyC : y ∈ C := by
      have himg := outNeighborSet_root_glueChildSubgraphs hT hC B hrc
      rw [← himg]; exact ⟨⟨y, hyG⟩, hry, rfl⟩
    let c : C := ⟨y, hyC⟩
    have huG : u c ∈ G.verts := .inr (Set.mem_iUnion.mpr ⟨c, ⟨u c, hcu c⟩, huc c, rfl⟩)
    have hcuG : ReflTransGen G.coe.Adj ⟨y, hyG⟩ ⟨u c, huG⟩ := by
      have hcuB : ReflTransGen (B c).coe.Adj ⟨⟨c.1, .refl⟩, hrc c⟩ ⟨⟨u c, hcu c⟩, huc c⟩ :=
        (hB_arb c).reflTransGen _
      have hlift : ∀ z : (B c).verts,
          ReflTransGen (B c).coe.Adj ⟨⟨c.1, .refl⟩, hrc c⟩ z →
            ReflTransGen G.coe.Adj ⟨y, hyG⟩
              ⟨z.1.1, .inr (Set.mem_iUnion.mpr ⟨c, z.1, z.2, rfl⟩)⟩ := by
        intro z hz; induction hz with
        | refl => rfl
        | @tail a b _ hab ihz => exact ihz.tail (.inr ⟨c, a.1.2, b.1.2, hab⟩)
      exact hlift _ hcuB
    refine ⟨⟨u c, huG⟩, hcuG, ?_, ?_⟩
    · intro w hyw hwuG
      have hcw : ReflTransGen T.Adj c.1 w.1 := by
        have hstep : ∀ b : G.verts, ReflTransGen G.coe.Adj ⟨y, hyG⟩ b →
            ReflTransGen T.Adj c.1 b.1 := by
          intro b hub; induction hub with
          | refl => exact .refl
          | @tail a b' _ hab' ihb => exact ihb.tail (G.adj_sub hab')
        exact hstep w hyw
      have hwuT : TransGen T.Adj w.1 (u c) := by
        have hstep : ∀ a b : G.verts, TransGen G.coe.Adj a b → TransGen T.Adj a.1 b.1 := by
          intro a b htab; induction htab with
          | single hab => exact .single (G.adj_sub hab)
          | @tail a' b' _ hab' ih' => exact ih'.tail (G.adj_sub hab')
        exact hstep w ⟨u c, huG⟩ hwuG
      have hwP : w.1 ∈ Pset c := ⟨hcw, hwuT⟩
      obtain ⟨z₁, hwz₁, hz₁u⟩ := TransGen.head'_iff.mp hwuT
      have hz₁_c : ReflTransGen T.Adj c.1 z₁ := hcw.tail hwz₁
      have hz₁_Pu : z₁ ∈ Pset c ∨ z₁ = u c := by
        rcases eq_or_ne z₁ (u c) with rfl | hne
        · exact .inr rfl
        · exact .inl ⟨hz₁_c, transGen_of_reflTransGen_of_ne hz₁u hne⟩
      have hz₁_B : ⟨z₁, hz₁_c⟩ ∈ (B c).verts := by
        rcases hz₁_Pu with hP | rfl
        · exact .inl hP
        · exact .inr ⟨.refl, hru c⟩
      have hz₁_G : z₁ ∈ G.verts := .inr (Set.mem_iUnion.mpr ⟨c, ⟨z₁, hz₁_c⟩, hz₁_B, rfl⟩)
      refine Set.ncard_eq_one.mpr ⟨⟨z₁, hz₁_G⟩, ?_⟩
      ext q; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_singleton_iff]
      constructor
      · intro hwq
        obtain ⟨hcq, hBq⟩ := (glueChildSubgraphs_adj_child_iff hT hC B hrc c hcw q.1).mp hwq
        rcases hBq with ⟨_, hqPu, hwqT⟩ | ⟨huw, _, _⟩
        · exact Subtype.ext (huniq_step c hwqT hqPu hwz₁ hz₁_Pu)
        · exact (hT.isRootedTree.isAcyclic (u c)
            (transGen_of_reflTransGen_left huw hwuT)).elim
      · rintro rfl
        exact (glueChildSubgraphs_adj_child_iff hT hC B hrc c hcw z₁).mpr
          ⟨hz₁_c, .inl ⟨hwP, hz₁_Pu, hwz₁⟩⟩
    · let SG : Set G.verts := {w : G.verts | ReflTransGen G.coe.Adj ⟨u c, huG⟩ w}
      have hGu_arb := (isBalancedOutArborescence_iff.mp (hGu_bal c)).1
      have hSG_mem : ∀ w : SG,
          ∃ huw : ReflTransGen T.Adj (u c) w.1.1, ⟨w.1.1, huw⟩ ∈ (Gu c).verts := by
        rintro ⟨⟨w_val, hwG⟩, huwG⟩
        have huwT : ReflTransGen T.Adj (u c) w_val := by
          have hstep : ∀ b : G.verts, ReflTransGen G.coe.Adj ⟨u c, huG⟩ b →
              ReflTransGen T.Adj (u c) b.1 := by
            intro b hub; induction hub with
            | refl => exact .refl
            | @tail a b' _ hab' ihb => exact ihb.tail (G.adj_sub hab')
          exact hstep ⟨w_val, hwG⟩ huwG
        rcases hwG with hw_r | hvw
        · have hw_eq : w_val = r := Set.mem_singleton_iff.mp hw_r
          subst hw_eq
          exact (root_notMem_reflTransGen_child hT (hC c.2) ((hcu c).trans huwT)).elim
        · obtain ⟨c', z, hz, heq⟩ := Set.mem_iUnion.mp hvw
          have heqc : c' = c := by
            by_contra hne
            have hne_val : c'.1 ≠ c.1 := fun h ↦ hne (Subtype.ext h)
            exact Set.disjoint_left.mp
              (disjoint_reflTransGen_of_children hT (hC c'.2) (hC c.2) hne_val)
              (heq ▸ z.2) ((hcu c).trans huwT)
          subst heqc
          rcases hz with ⟨_, hzu⟩ | ⟨huz, hzGu⟩
          · exact (hT.isRootedTree.isAcyclic (u c)
              (transGen_of_reflTransGen_left (heq ▸ huwT) hzu)).elim
          · have hex : ∃ huw : ReflTransGen T.Adj (u c) w_val, ⟨w_val, huw⟩ ∈ (Gu c).verts :=
              heq ▸ ⟨huz, hzGu⟩
            exact hex
      let ψ : (G.coe.induce SG).Iso (Gu c).coe :=
        { toEquiv :=
            { toFun := fun w ↦ ⟨⟨w.1.1, (hSG_mem w).choose⟩, (hSG_mem w).choose_spec⟩
              invFun := fun z ↦
                ⟨⟨z.1.1, .inr (Set.mem_iUnion.mpr
                  ⟨c, ⟨z.1.1, (hcu c).trans z.1.2⟩, .inr ⟨z.1.2, z.2⟩, rfl⟩)⟩, by
                  have hzGu : ReflTransGen (Gu c).coe.Adj ⟨⟨u c, .refl⟩, hru c⟩ z :=
                    hGu_arb.reflTransGen z
                  have hlift : ∀ q : (Gu c).verts,
                      ReflTransGen (Gu c).coe.Adj ⟨⟨u c, .refl⟩, hru c⟩ q →
                        ReflTransGen G.coe.Adj ⟨u c, huG⟩
                          ⟨q.1.1, .inr (Set.mem_iUnion.mpr
                            ⟨c, ⟨q.1.1, (hcu c).trans q.1.2⟩, .inr ⟨q.1.2, q.2⟩, rfl⟩)⟩ := by
                    intro q hq; induction hq with
                    | refl => rfl
                    | @tail a b _ hab ihq =>
                      exact ihq.tail (.inr ⟨c, (hcu c).trans a.1.2, (hcu c).trans b.1.2,
                        .inr ⟨a.1.2, b.1.2, hab⟩⟩)
                  exact hlift z hzGu⟩
              left_inv := fun w ↦ by ext; rfl
              right_inv := fun z ↦ by ext; rfl }
          map_rel_iff' := by
            intro a b
            change (Gu c).coe.Adj ⟨⟨a.1.1, (hSG_mem a).choose⟩, _⟩
                ⟨⟨b.1.1, (hSG_mem b).choose⟩, _⟩ ↔ (G.coe.induce SG).Adj a b
            rw [Digraph.induce_adj, Digraph.Subgraph.coe_adj, Digraph.Subgraph.coe_adj]
            have hca : ReflTransGen T.Adj c.1 a.1.1 := (hcu c).trans (hSG_mem a).choose
            have hcb : ReflTransGen T.Adj c.1 b.1.1 := (hcu c).trans (hSG_mem b).choose
            rw [glueChildSubgraphs_adj_child_iff hT hC B hrc c hca b.1.1]
            constructor
            · intro hadj
              exact ⟨hcb, .inr ⟨(hSG_mem a).choose, (hSG_mem b).choose, hadj⟩⟩
            · rintro ⟨_, ⟨haP, _, _⟩ | ⟨_, _, hadj⟩⟩
              · exact (hT.isRootedTree.isAcyclic (u c)
                  (transGen_of_reflTransGen_left (hSG_mem a).choose haP.2)).elim
              · exact hadj }
      have hroot_ψ : ψ ⟨⟨u c, huG⟩, .refl⟩ = ⟨⟨u c, .refl⟩, hru c⟩ := by ext; rfl
      apply IsBalancedOutArborescence.of_iso ψ
      rw [hroot_ψ]
      exact hGu_bal c

/-- Lift a family of sub-brooms `G r : (T r).coe.Subgraph` inside a broom digraph `(D, R)` into a
subdigraph `D' : D.Subgraph` that is a `(k, d')`-broom digraph with the same root set `R`. -/
theorem liftSubBroomDigraph {D : Digraph V} {R : Set V} {k d' : ℕ} (hR : R.Nonempty)
    (T : R → D.Subgraph)
    (hbroom_sink : ∀ r : R, ∀ x : V, ∀ hx : x ∈ (T r).verts, (T r).coe.IsSink ⟨x, hx⟩ → x ∈ R)
    (hbroom_int : ∀ r : R, ∀ x : V, ∀ hx : x ∈ (T r).verts,
      x ≠ r.1 → ¬ (T r).coe.IsSink ⟨x, hx⟩ → x ∉ R)
    (hdisj : ∀ r₁ r₂ : R, r₁ ≠ r₂ → (T r₁).verts ∩ (T r₂).verts ⊆ R)
    (hrT : ∀ r : R, r.1 ∈ (T r).verts)
    (G : ∀ r : R, (T r).coe.Subgraph)
    (hrG : ∀ r : R, ⟨r.1, hrT r⟩ ∈ (G r).verts)
    (hG_broom : ∀ r : R, IsBroom (G r).coe ⟨⟨r.1, hrT r⟩, hrG r⟩ k d')
    (hG_sink : ∀ r : R, ∀ z : (T r).verts, ∀ hz : z ∈ (G r).verts,
      (G r).coe.IsSink ⟨z, hz⟩ → (T r).coe.IsSink z) :
    ∃ D' : D.Subgraph, R ⊆ D'.verts ∧
      IsBroomDigraph D'.coe {x : D'.verts | x.1 ∈ R} k d' ∧
      ∀ (r : R) (z : (T r).verts), z ∈ (G r).verts → z.1 ∈ D'.verts := by
  let D' : D.Subgraph :=
    { verts := R ∪ ⋃ r : R, Subtype.val '' (G r).verts
      Adj := fun u v ↦ ∃ (r : R) (hu : u ∈ (T r).verts) (hv : v ∈ (T r).verts),
        (G r).Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := fun ⟨r, _, _, h⟩ ↦ (T r).adj_sub ((G r).adj_sub h)
      head_vert := @fun u _ ⟨r, hu, _, h⟩ ↦
        .inr (Set.mem_iUnion.mpr ⟨r, ⟨u, hu⟩, (G r).head_vert h, rfl⟩)
      tail_vert := @fun _ v ⟨r, _, hv, h⟩ ↦
        .inr (Set.mem_iUnion.mpr ⟨r, ⟨v, hv⟩, (G r).tail_vert h, rfl⟩) }
  have hR_sub : R ⊆ D'.verts := fun _ hx ↦ .inl hx
  have hmem_D' : ∀ (r : R) (z : (T r).verts), z ∈ (G r).verts → z.1 ∈ D'.verts :=
    fun r z hz ↦ .inr (Set.mem_iUnion.mpr ⟨r, z, hz, rfl⟩)
  refine ⟨D', hR_sub, ?_, hmem_D'⟩
  let R' : Set D'.verts := {x : D'.verts | x.1 ∈ R}
  obtain ⟨r₀, hr₀⟩ := hR
  have hR'_ne : R'.Nonempty := ⟨⟨r₀, .inl hr₀⟩, hr₀⟩
  let T' : R' → D'.coe.Subgraph := fun r ↦
    let rR : R := ⟨r.1.1, r.2⟩
    { verts := {x : D'.verts | ∃ hx : x.1 ∈ (T rR).verts, ⟨x.1, hx⟩ ∈ (G rR).verts}
      Adj := fun x y ↦ ∃ (hx : x.1 ∈ (T rR).verts) (hy : y.1 ∈ (T rR).verts),
        (G rR).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩
      adj_sub := fun ⟨hx, hy, h⟩ ↦ ⟨rR, hx, hy, h⟩
      head_vert := fun ⟨hx, _, h⟩ ↦ ⟨hx, (G rR).head_vert h⟩
      tail_vert := fun ⟨_, hy, h⟩ ↦ ⟨hy, (G rR).tail_vert h⟩ }
  rw [isBroomDigraph_iff]
  refine ⟨hR'_ne, T', ?_, ?_, ?_, ?_⟩
  · intro x y
    exact ⟨fun ⟨r, hx, hy, h⟩ ↦ ⟨⟨⟨r.1, .inl r.2⟩, r.2⟩, hx, hy, h⟩,
      fun ⟨r, hx, hy, h⟩ ↦ ⟨⟨r.1.1, r.2⟩, hx, hy, h⟩⟩
  · rintro ⟨v, hvR | hvU⟩
    · exact ⟨⟨⟨v, .inl hvR⟩, hvR⟩, hrT ⟨v, hvR⟩, hrG ⟨v, hvR⟩⟩
    · obtain ⟨r, z, hz, rfl⟩ := Set.mem_iUnion.mp hvU
      exact ⟨⟨⟨r.1, .inl r.2⟩, r.2⟩, z.2, hz⟩
  · intro r
    let rR : R := ⟨r.1.1, r.2⟩
    have hr_mem : r.1 ∈ (T' r).verts := ⟨hrT rR, hrG rR⟩
    refine ⟨hr_mem, ?_, ?_, ?_⟩
    · let ψ : (T' r).coe.Iso (G rR).coe :=
        { toEquiv :=
            { toFun := fun z ↦ ⟨⟨z.1.1, z.2.choose⟩, z.2.choose_spec⟩
              invFun := fun w ↦ ⟨⟨w.1.1, hmem_D' rR w.1 w.2⟩, w.1.2, w.2⟩
              left_inv := fun z ↦ by ext; rfl
              right_inv := fun w ↦ by ext; rfl }
          map_rel_iff' := by
            intro a b
            exact ⟨fun h ↦ ⟨a.2.choose, b.2.choose, h⟩, fun ⟨_, _, h⟩ ↦ h⟩ }
      have hroot_ψ : ψ ⟨r.1, hr_mem⟩ = ⟨⟨rR.1, hrT rR⟩, hrG rR⟩ := by ext; rfl
      apply IsBroom.of_iso ψ
      rw [hroot_ψ]
      exact hG_broom rR
    · intro x hx hsx
      have hsG : (G rR).coe.IsSink ⟨⟨x.1, hx.choose⟩, hx.choose_spec⟩ := fun w hw ↦
        hsx ⟨⟨w.1.1, hmem_D' rR w.1 w.2⟩, w.1.2, w.2⟩ ⟨hx.choose, w.1.2, hw⟩
      exact hbroom_sink rR x.1 hx.choose (hG_sink rR _ _ hsG)
    · intro x hx hne hnsx hxR
      have hne_val : x.1 ≠ rR.1 := fun h ↦ hne (Subtype.ext h)
      have hnsT : ¬ (T rR).coe.IsSink ⟨x.1, hx.choose⟩ := fun hsT ↦
        hnsx fun y ⟨_, hyT, hxyG⟩ ↦ hsT ⟨y.1, hyT⟩ ((G rR).adj_sub hxyG)
      exact hbroom_int rR x.1 hx.choose hne_val hnsT hxR
  · intro r₁ r₂ hne x ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩
    have hneR : (⟨r₁.1.1, r₁.2⟩ : R) ≠ ⟨r₂.1.1, r₂.2⟩ := fun h ↦ by
      have hv : r₁.1.1 = r₂.1.1 := congrArg (fun z : R ↦ z.1) h
      exact hne (Subtype.ext (Subtype.ext hv))
    exact hdisj _ _ hneR ⟨hx1, hx2⟩

end SubArborescenceAndIso

section DegreePruningAndLeafCounts

/-- Any finite out-arborescence `T` rooted at `r` in which every sink lies at depth `ℓ` and every
non-sink has out-degree at least `d'` (`1 ≤ d'`) contains an `(ℓ, d')`-balanced sub-arborescence
rooted at `r` whose sinks are sinks of `T`. -/
theorem exists_balancedOutArborescence_subgraph_of_ge {ℓ d' : ℕ} (hd' : 1 ≤ d') :
    ∀ {V : Type*} [Fintype V] {T : Digraph V} {r : V},
      IsOutArborescence T r →
      (∀ v : V, T.IsSink v → arborDepth T r v = ℓ) →
      (∀ v : V, ¬ T.IsSink v → d' ≤ T.outDegree v) →
      ∃ (G : T.Subgraph) (hr : r ∈ G.verts),
        IsBalancedOutArborescence G.coe ⟨r, hr⟩ ℓ d' ∧
        ∀ x : V, ∀ hx : x ∈ G.verts, G.coe.IsSink ⟨x, hx⟩ → T.IsSink x := by
  induction ℓ with
  | zero =>
    intro V _ T r hT hsink _
    have hsr : T.IsSink r := by
      obtain ⟨s, hss, hrs⟩ := hT.isOutForest.exists_isSink_reflTransGen r
      obtain ⟨w⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hrs
      have hlen : TauCeti.ArrowWalk.length w = 0 := by
        rw [← hT.arborDepth_eq_length w, hsink s hss]
      cases w with
      | nil => exact hss
      | cons _ _ => nomatch hlen
    let G : T.Subgraph :=
      { verts := {r}
        Adj := fun _ _ ↦ False
        adj_sub := False.elim
        head_vert := False.elim
        tail_vert := False.elim }
    have hrG : r ∈ G.verts := Set.mem_singleton r
    have hG_arb : IsOutArborescence G.coe ⟨r, hrG⟩ := by
      apply hT.of_subgraph_reflTransGen hrG
      rintro ⟨v, hv⟩
      have hvr : v = r := Set.mem_singleton_iff.mp hv
      subst hvr; exact .refl
    refine ⟨G, hrG, ?_, fun x hx _ ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hsr⟩
    rw [isBalancedOutArborescence_iff]
    refine ⟨hG_arb, fun ⟨v, hv⟩ _ ↦ ?_, fun ⟨v, hv⟩ hns ↦ ?_⟩
    · have heq : (⟨v, hv⟩ : G.verts) = ⟨r, hrG⟩ := Subtype.ext hv
      rw [heq]; exact arborDepth_self hG_arb.isRootedTree.isAcyclic _
    · exfalso; exact hns fun _ hy ↦ hy
  | succ ℓ ih =>
    intro V _ T r hT hsink hdeg
    classical
    have hnsr : ¬ T.IsSink r := by
      intro hsr
      have h0 := arborDepth_self hT.isRootedTree.isAcyclic r
      have h1 := hsink r hsr
      omega
    have hr_deg : d' ≤ (T.outNeighborSet r).toFinset.card := by
      have hcard : (T.outNeighborSet r).toFinset.card = T.outDegree r := by
        rw [Digraph.outDegree_def, ← Set.ncard_coe_finset, Set.coe_toFinset]
      rw [hcard]; exact hdeg r hnsr
    obtain ⟨C_fin, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq hr_deg
    let C : Set V := ↑C_fin
    have hC : C ⊆ T.outNeighborSet r := fun x hx ↦ Set.mem_toFinset.mp (hC_sub hx)
    have hC_ncard : C.ncard = d' := by rw [Set.ncard_coe_finset, hC_card]
    have hex : ∀ c : C,
        ∃ (Bc : (T.induce {v : V | ReflTransGen T.Adj c.1 v}).Subgraph)
          (hrc : ⟨c.1, .refl⟩ ∈ Bc.verts),
          IsBalancedOutArborescence Bc.coe ⟨⟨c.1, .refl⟩, hrc⟩ ℓ d' ∧
          ∀ x : {v : V | ReflTransGen T.Adj c.1 v}, ∀ hx : x ∈ Bc.verts,
            Bc.coe.IsSink ⟨x, hx⟩ → (T.induce {v : V | ReflTransGen T.Adj c.1 v}).IsSink x := by
      intro c
      have hTc := hT.induce_reflTransGen c.1
      have hdc : arborDepth T r c.1 = 1 := by
        rw [hT.arborDepth_of_adj (hC c.2), arborDepth_self hT.isRootedTree.isAcyclic r]
      refine ih hTc (fun v hsv ↦ ?_) (fun v hnsv ↦ ?_)
      · have hsvT : T.IsSink v.1 := (isSink_induce_reflTransGen_iff c.1 v).mp hsv
        have htot := arborDepth_induce_reflTransGen hT c.1 v
        have htot_eq := hsink v.1 hsvT
        omega
      · have hnsvT : ¬ T.IsSink v.1 := fun hs ↦ hnsv ((isSink_induce_reflTransGen_iff c.1 v).mpr hs)
        rw [Digraph.outDegree_def, outNeighborSet_ncard_induce_reflTransGen,
          ← Digraph.outDegree_def]
        exact hdeg v.1 hnsvT
    choose B hroot hB_bal hB_sink using hex
    let G := glueChildSubgraphs r C hC B hroot
    let hrG := root_mem_glueChildSubgraphs r C hC B hroot
    have hG_arb : IsOutArborescence G.coe ⟨r, hrG⟩ :=
      isOutArborescence_glueChildSubgraphs hT hC B hroot
        (fun c ↦ (isBalancedOutArborescence_iff.mp (hB_bal c)).1)
    have hr_nsinkG : ¬ G.coe.IsSink ⟨r, hrG⟩ := by
      intro hsrG
      have himg := outNeighborSet_root_glueChildSubgraphs hT hC B hroot
      have hemp : G.coe.outNeighborSet ⟨r, hrG⟩ = ∅ := by
        ext y; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
        exact fun hy ↦ hsrG y hy
      rw [hemp, Set.image_empty] at himg
      rw [← himg, Set.ncard_empty] at hC_ncard; omega
    have hG_sinks_T : ∀ x : V, ∀ hx : x ∈ G.verts, G.coe.IsSink ⟨x, hx⟩ → T.IsSink x := by
      intro x hx hsx
      rcases hx with hx_r | hv
      · rw [Set.mem_singleton_iff] at hx_r; subst hx_r
        exact (hr_nsinkG hsx).elim
      · obtain ⟨c, z, hz, rfl⟩ := Set.mem_iUnion.mp hv
        have hsz : (B c).coe.IsSink ⟨z, hz⟩ :=
          (isSink_child_glueChildSubgraphs_iff hT hC B hroot c ⟨z, hz⟩).mp hsx
        exact (isSink_induce_reflTransGen_iff c.1 z).mp (hB_sink c z hz hsz)
    refine ⟨G, hrG, ?_, hG_sinks_T⟩
    rw [isBalancedOutArborescence_iff]
    refine ⟨hG_arb, fun v hsv ↦ ?_, ?_⟩
    · rw [arborDepth_subgraph_eq hT hG_arb v, hsink v.1 (hG_sinks_T v.1 v.2 hsv)]
    · rintro ⟨x, hx⟩ hnsx
      rcases hx with hx_r | hv
      · have hx_eq : x = r := Set.mem_singleton_iff.mp hx_r
        subst hx_eq
        have hsub_eq : (⟨x, .inl hx_r⟩ : G.verts) = ⟨x, hrG⟩ := rfl
        rw [hsub_eq]
        have himg := outNeighborSet_root_glueChildSubgraphs hT hC B hroot
        have hnc1 : (Subtype.val '' (G.coe.outNeighborSet ⟨x, hrG⟩)).ncard =
            (G.coe.outNeighborSet ⟨x, hrG⟩).ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
        rw [← hnc1, himg, hC_ncard]
      · obtain ⟨c, z, hz, rfl⟩ := Set.mem_iUnion.mp hv
        have hnsz : ¬ (B c).coe.IsSink ⟨z, hz⟩ := fun hs ↦
          hnsx ((isSink_child_glueChildSubgraphs_iff hT hC B hroot c ⟨z, hz⟩).mpr hs)
        have himg := outNeighborSet_child_glueChildSubgraphs hT hC B hroot c ⟨z, hz⟩
        have hnc1 : (Subtype.val '' ((G.coe.outNeighborSet
            ⟨z.1, .inr (Set.mem_iUnion.mpr ⟨c, z, hz, rfl⟩)⟩))).ncard =
            (G.coe.outNeighborSet ⟨z.1, .inr (Set.mem_iUnion.mpr ⟨c, z, hz, rfl⟩)⟩).ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
        rw [← hnc1, himg, Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_image_of_injective _ Subtype.val_injective]
        exact (isBalancedOutArborescence_iff.mp (hB_bal c)).2.2 ⟨z, hz⟩ hnsz

/-- Every finite `(k, d₁)`-broom can be pruned to a `(k, d₂)`-broom (`1 ≤ d₂ ≤ d₁`) with the same
root whose sinks are a subset of the original sinks. -/
theorem IsBroom.exists_subgraph_of_le {V : Type*} [Finite V] {T : Digraph V} {r : V}
    {k d₁ d₂ : ℕ} (hB : IsBroom T r k d₁) (hd₂ : 1 ≤ d₂) (hle : d₂ ≤ d₁) :
    ∃ (G : T.Subgraph) (hr : r ∈ G.verts),
      IsBroom G.coe ⟨r, hr⟩ k d₂ ∧
      ∀ x : V, ∀ hx : x ∈ G.verts, G.coe.IsSink ⟨x, hx⟩ → T.IsSink x := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [isBroom_iff] at hB
  obtain ⟨_, hT, hcases⟩ := hB
  rcases hcases with ⟨ℓ, hℓ1, hℓk, hBal⟩ | ⟨hrdeg, hsub⟩
  · rw [isBalancedOutArborescence_iff] at hBal
    obtain ⟨_, hsink, hdeg⟩ := hBal
    obtain ⟨G, hr, hG_bal, hG_sink⟩ :=
      exists_balancedOutArborescence_subgraph_of_ge (ℓ := ℓ) hd₂ hT hsink fun v hns ↦ by
        rw [Digraph.outDegree_def, hdeg v hns]; exact hle
    refine ⟨G, hr, ?_, hG_sink⟩
    rw [isBroom_iff]
    exact ⟨hd₂, (isBalancedOutArborescence_iff.mp hG_bal).1, .inl ⟨ℓ, hℓ1, hℓk, hG_bal⟩⟩
  · classical
    have hr_card : d₂ ≤ (T.outNeighborSet r).toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset, hrdeg]; exact hle
    obtain ⟨C_fin, hC_sub, hC_card⟩ := Finset.exists_subset_card_eq hr_card
    let C : Set V := ↑C_fin
    have hC : C ⊆ T.outNeighborSet r := fun x hx ↦ Set.mem_toFinset.mp (hC_sub hx)
    have hC_ncard : C.ncard = d₂ := by rw [Set.ncard_coe_finset, hC_card]
    have hex : ∀ c : C,
        ∃ (u : V) (_ : ReflTransGen T.Adj c.1 u)
          (Gu : (T.induce {v : V | ReflTransGen T.Adj u v}).Subgraph)
          (hru : ⟨u, .refl⟩ ∈ Gu.verts),
          IsBalancedOutArborescence Gu.coe ⟨⟨u, .refl⟩, hru⟩ k d₂ ∧
          ∀ x : {v : V | ReflTransGen T.Adj u v}, ∀ hx : x ∈ Gu.verts,
            Gu.coe.IsSink ⟨x, hx⟩ → T.IsSink x.1 := by
      intro c
      obtain ⟨u, hcu, _, hbal_u⟩ := hsub c.1 (hC c.2)
      rw [isBalancedOutArborescence_iff] at hbal_u
      obtain ⟨hTu, hsink_u, hdeg_u⟩ := hbal_u
      obtain ⟨Gu, hru, hGu_bal, hGu_sink⟩ :=
        exists_balancedOutArborescence_subgraph_of_ge (ℓ := k) hd₂ hTu hsink_u fun v hns ↦ by
          rw [Digraph.outDegree_def, hdeg_u v hns]; exact hle
      exact ⟨u, hcu, Gu, hru, hGu_bal, fun x hx hs ↦
        (isSink_induce_reflTransGen_iff u x).mp (hGu_sink x hx hs)⟩
    choose u hcu Gu hru hGu_bal hGu_sink using hex
    exact exists_broom_by_stems hT hd₂ hC hC_ncard u hcu Gu hru hGu_bal hGu_sink

/-- Every finite `(k, d₁)`-broom digraph `(D, R)` contains a `(k, d₂)`-broom subdigraph
(`1 ≤ d₂ ≤ d₁`) with the same root set `R`. -/
theorem IsBroomDigraph.exists_subgraph_of_le {V : Type*} [Finite V] {D : Digraph V} {R : Set V}
    {k d₁ d₂ : ℕ} (hBD : IsBroomDigraph D R k d₁) (hd₂ : 1 ≤ d₂) (hle : d₂ ≤ d₁) :
    ∃ D' : D.Subgraph, R ⊆ D'.verts ∧
      IsBroomDigraph D'.coe {x : D'.verts | x.1 ∈ R} k d₂ := by
  rw [isBroomDigraph_iff] at hBD
  obtain ⟨hR, T, _, _, hbroom, hdisj⟩ := hBD
  have hex : ∀ r : R,
      ∃ (Gr : (T r).coe.Subgraph) (hrr : ⟨r.1, (hbroom r).choose⟩ ∈ Gr.verts),
        IsBroom Gr.coe ⟨⟨r.1, (hbroom r).choose⟩, hrr⟩ k d₂ ∧
        ∀ z : (T r).verts, ∀ hz : z ∈ Gr.verts,
          Gr.coe.IsSink ⟨z, hz⟩ → (T r).coe.IsSink z := by
    intro r
    exact (hbroom r).choose_spec.1.exists_subgraph_of_le hd₂ hle
  choose G hrr hG_broom hG_sink using hex
  obtain ⟨D', hR_sub, hBD', _⟩ := liftSubBroomDigraph hR T
    (fun r ↦ (hbroom r).choose_spec.2.1)
    (fun r ↦ (hbroom r).choose_spec.2.2)
    hdisj (fun r ↦ (hbroom r).choose) G hrr hG_broom hG_sink
  exact ⟨D', hR_sub, hBD'⟩

/-- Every finite `(ℓ, d)`-balanced out-arborescence has exactly `d ^ ℓ` sinks (leaves). -/
theorem IsBalancedOutArborescence.ncard_sinks_eq {ℓ d : ℕ} :
    ∀ {V : Type*} [Finite V] {T : Digraph V} {r : V},
      IsBalancedOutArborescence T r ℓ d → ({v : V | T.IsSink v}).ncard = d ^ ℓ := by
  induction ℓ with
  | zero =>
    intro V _ T r hBal
    rw [isBalancedOutArborescence_iff] at hBal
    obtain ⟨hT, hsink, _⟩ := hBal
    obtain ⟨s, hss, hrs⟩ := hT.isOutForest.exists_isSink_reflTransGen r
    obtain ⟨w⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hrs
    have hlen : TauCeti.ArrowWalk.length w = 0 := by
      rw [← hT.arborDepth_eq_length w, hsink s hss]
    have hsr : T.IsSink r := by
      cases w with
      | nil => exact hss
      | cons _ _ => nomatch hlen
    have hset : {v : V | T.IsSink v} = {r} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun _ ↦ (hsr.eq_of_reflTransGen (hT.reflTransGen v)), fun h ↦ h ▸ hsr⟩
    rw [hset, Set.ncard_singleton, pow_zero]
  | succ ℓ ih =>
    intro V _ T r hBal
    let _ : Fintype V := Fintype.ofFinite V
    classical
    rw [isBalancedOutArborescence_iff] at hBal
    obtain ⟨hT, hsink, hdeg⟩ := hBal
    have hnsr : ¬ T.IsSink r := by
      intro hsr
      have h0 := arborDepth_self hT.isRootedTree.isAcyclic r
      have h1 := hsink r hsr
      omega
    have hrdeg : (T.outNeighborSet r).toFinset.card = d := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset, hdeg r hnsr]
    let childSinks : V → Finset V := fun c ↦
      Finset.univ.filter fun v : V ↦ ReflTransGen T.Adj c v ∧ T.IsSink v
    have hpart : (Finset.univ.filter fun v : V ↦ T.IsSink v) =
        (T.outNeighborSet r).toFinset.biUnion childSinks := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Set.mem_toFinset, Digraph.mem_outNeighborSet_iff, childSinks]
      constructor
      · intro hsv
        have hrv := hT.reflTransGen v
        rcases ReflTransGen.cases_head hrv with rfl | ⟨c, hrc, hcv⟩
        · exact (hnsr hsv).elim
        · exact ⟨c, hrc, hcv, hsv⟩
      · rintro ⟨_, _, _, hsv⟩; exact hsv
    have hdisj_fin : ((T.outNeighborSet r).toFinset : Set V).PairwiseDisjoint childSinks := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, childSinks] at hv₁ hv₂
      exact Set.disjoint_left.mp
        (disjoint_reflTransGen_of_children hT (Set.mem_toFinset.mp hc₁)
          (Set.mem_toFinset.mp hc₂) hne) hv₁.1 hv₂.1
    have hcard_c : ∀ c ∈ (T.outNeighborSet r).toFinset, (childSinks c).card = d ^ ℓ := by
      intro c hc
      have hrc : T.Adj r c := Set.mem_toFinset.mp hc
      have hTc := hT.induce_reflTransGen c
      have hdc : arborDepth T r c = 1 := by
        rw [hT.arborDepth_of_adj hrc, arborDepth_self hT.isRootedTree.isAcyclic r]
      have hBal_c : IsBalancedOutArborescence
          (T.induce {x : V | ReflTransGen T.Adj c x}) ⟨c, .refl⟩ ℓ d := by
        rw [isBalancedOutArborescence_iff]
        refine ⟨hTc, fun v hsv ↦ ?_, fun v hnsv ↦ ?_⟩
        · have hsvT := (isSink_induce_reflTransGen_iff c v).mp hsv
          have htot := arborDepth_induce_reflTransGen hT c v
          have heq := hsink v.1 hsvT
          omega
        · rw [outNeighborSet_ncard_induce_reflTransGen]
          exact hdeg v.1 fun hs ↦ hnsv ((isSink_induce_reflTransGen_iff c v).mpr hs)
      have hih := ih hBal_c
      have himg : (childSinks c : Set V) =
          Subtype.val '' {z : {x : V | ReflTransGen T.Adj c x} |
            (T.induce {x : V | ReflTransGen T.Adj c x}).IsSink z} := by
        ext v; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, isSink_induce_reflTransGen_iff,
          childSinks]
        exact ⟨fun ⟨hcv, hsv⟩ ↦ ⟨v, hcv, hsv, rfl⟩, fun ⟨_, hcv, hsv, rfl⟩ ↦ ⟨hcv, hsv⟩⟩
      rw [← Set.ncard_coe_finset, himg, Set.ncard_image_of_injective _ Subtype.val_injective, hih]
    have hnc : ({v : V | T.IsSink v}).ncard =
        (Finset.univ.filter fun v : V ↦ T.IsSink v).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
    rw [hnc, hpart, Finset.card_biUnion hdisj_fin, Finset.sum_congr rfl hcard_c,
      Finset.sum_const, hrdeg, smul_eq_mul, pow_succ']

/-- Every finite `(k, d)`-broom has at most `d ^ (k + 1)` sinks (leaves). -/
theorem IsBroom.ncard_sinks_le {V : Type*} [Finite V] {T : Digraph V} {r : V} {k d : ℕ}
    (hB : IsBroom T r k d) : ({v : V | T.IsSink v}).ncard ≤ d ^ (k + 1) := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hnsr := hB.not_isSink_root
  rw [isBroom_iff] at hB
  obtain ⟨hd, hT, hcases⟩ := hB
  rcases hcases with ⟨ℓ, _, hℓk, hBal⟩ | ⟨hrdeg, hsub⟩
  · rw [hBal.ncard_sinks_eq]
    exact Nat.pow_le_pow_right hd (by omega)
  · let childSinks : V → Finset V := fun c ↦
      Finset.univ.filter fun v : V ↦ ReflTransGen T.Adj c v ∧ T.IsSink v
    have hpart : (Finset.univ.filter fun v : V ↦ T.IsSink v) =
        (T.outNeighborSet r).toFinset.biUnion childSinks := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Set.mem_toFinset, Digraph.mem_outNeighborSet_iff, childSinks]
      constructor
      · intro hsv
        rcases ReflTransGen.cases_head (hT.reflTransGen v) with rfl | ⟨c, hrc, hcv⟩
        · exact (hnsr hsv).elim
        · exact ⟨c, hrc, hcv, hsv⟩
      · rintro ⟨_, _, _, hsv⟩; exact hsv
    have hdisj_fin : ((T.outNeighborSet r).toFinset : Set V).PairwiseDisjoint childSinks := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, childSinks] at hv₁ hv₂
      exact Set.disjoint_left.mp
        (disjoint_reflTransGen_of_children hT (Set.mem_toFinset.mp hc₁)
          (Set.mem_toFinset.mp hc₂) hne) hv₁.1 hv₂.1
    have hcard_c : ∀ c ∈ (T.outNeighborSet r).toFinset, (childSinks c).card ≤ d ^ k := by
      intro c hc
      obtain ⟨u, hcu, hw1, hBal_u⟩ := hsub c (Set.mem_toFinset.mp hc)
      have hih := hBal_u.ncard_sinks_eq
      have hreach_u : ∀ (x v : V), ReflTransGen T.Adj c x → ReflTransGen T.Adj x u →
          ReflTransGen T.Adj x v → T.IsSink v → ReflTransGen T.Adj u v := by
        intro x v hcx hxu hxv hsv
        obtain ⟨q⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hxu
        generalize hq_len : TauCeti.ArrowWalk.length q = n
        induction n generalizing x with
        | zero =>
          cases q with
          | nil => exact hxv
          | cons _ _ => nomatch hq_len
        | succ n ihn =>
          rcases ReflTransGen.cases_head hxu with rfl | ⟨x₁, hxx₁, hx₁u⟩
          · have h0 := Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp
              hT.isRootedTree.isAcyclic x q
            omega
          · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hw1 x hcx (TransGen.head' hxx₁ hx₁u))
            have hx₁a : x₁ = a := Set.mem_singleton_iff.mp (ha ▸ hxx₁)
            subst a
            rcases ReflTransGen.cases_head hxv with rfl | ⟨y, hxy, hyv⟩
            · exact (hsv x₁ hxx₁).elim
            · have hy_eq : y = x₁ := Set.mem_singleton_iff.mp (ha ▸ hxy)
              subst y
              obtain ⟨q₁⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hx₁u
              let q_comp : TauCeti.ArrowWalk T.AdjHom x u :=
                TauCeti.ArrowWalk.comp
                  (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil x) ⟨hxx₁⟩) q₁
              have hq_eq : q = q_comp := hT.isOutForest.eq_of_arrowWalk q q_comp
              have hcomp_len :
                  TauCeti.ArrowWalk.length q_comp = 1 + TauCeti.ArrowWalk.length q₁ := by
                rw [arrowWalk_length_comp]; rfl
              rw [hq_eq, hcomp_len] at hq_len
              exact ihn x₁ (hcx.tail hxx₁) hx₁u hyv q₁ (by omega)
      have hsub_u : (childSinks c : Set V) ⊆
          Subtype.val '' {z : {x : V | ReflTransGen T.Adj u x} |
            (T.induce {x : V | ReflTransGen T.Adj u x}).IsSink z} := by
        intro v hv
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, childSinks] at hv
        obtain ⟨hcv, hsv⟩ := hv
        have huv : ReflTransGen T.Adj u v := hreach_u c v .refl hcu hcv hsv
        exact ⟨⟨v, huv⟩, (isSink_induce_reflTransGen_iff u ⟨v, huv⟩).mpr hsv, rfl⟩
      have hle_nc := Set.ncard_le_ncard hsub_u (Set.toFinite _)
      rw [Set.ncard_coe_finset, Set.ncard_image_of_injective _ Subtype.val_injective, hih] at hle_nc
      exact hle_nc
    have hr_card : (T.outNeighborSet r).toFinset.card = d := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset, hrdeg]
    have hnc : ({v : V | T.IsSink v}).ncard =
        (Finset.univ.filter fun v : V ↦ T.IsSink v).card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
    rw [hnc, hpart, Finset.card_biUnion hdisj_fin]
    calc ∑ c ∈ (T.outNeighborSet r).toFinset, (childSinks c).card
        ≤ ∑ _ ∈ (T.outNeighborSet r).toFinset, d ^ k := Finset.sum_le_sum hcard_c
      _ = d * d ^ k := by rw [Finset.sum_const, hr_card, smul_eq_mul]
      _ = d ^ (k + 1) := (pow_succ' d k).symm

end DegreePruningAndLeafCounts

end Papers.arxiv_2505_21367

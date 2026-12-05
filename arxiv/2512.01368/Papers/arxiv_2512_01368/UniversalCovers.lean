module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Thomsen, "On the future cover of a
   sofic shift", arXiv:2512.01368, https://arxiv.org/abs/2512.01368v4. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01368.FutureCover
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Universal Properties of the Future Cover and the Regular Subgraph (§3.1 & §3.3)

Formalization of §3.1 (`prop_25_09_25`, `cor_29_09_25`, `cor_02_10_25c`, `lemma_20_11_25f`,
`cor_19_10_25a`) and §3.3 (`regularVertices`, `regularSubgraph`, `prop_16_10_25e`) of Klaus
Thomsen, *On the future cover of a sofic shift* (`arXiv:2512.01368`), under standard Lean axioms.

## Main declarations

* **§3.1 Universal properties & predecessor separation**:
  `regularPresentationHom_mapsTo_regularRays`, `regularPresentationHom_range_isHereditarySet`,
  `prop_25_09_25`, `cor_29_09_25`, `cor_02_10_25c_le`, `cor_02_10_25c_eq`, `cor_02_10_25c`,
  `lemma_20_11_25f`, and `cor_19_10_25a`.
* **§3.3 Regular subgraph & follower-set graph**:
  `regularVertices`, `regularVertices_isHereditarySet`, `regularSubgraph`, and `prop_16_10_25e`.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01368

open Filter Function Set SymbolicDynamics.FullShift

universe u v w

/-! ### 1. Universal properties of the future cover (§3.1) -/

section UniversalProperties

private theorem exists_edge_regularPresentationHom_src_eq {V : Type v} {E : Type u} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace A] [DiscreteTopology A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ}
    (hrr : G.IsRightResolving) (hreg : IsRegularGraph G) (hpres : G.presentedShift = Y)
    {v : V} {e' : FutureCoverEdge (Y : Set (ℤ → A))}
    (hs : (futureCoverGraph (Y : Set (ℤ → A))).src e' =
      (regularPresentationHom hrr hreg hpres).vertMap v) :
    ∃ e : E, G.src e = v ∧ G.label e = e'.label ∧
      (regularPresentationHom hrr hreg hpres).edgeMap e = e' := by
  let θ := regularPresentationHom hrr hreg hpres
  obtain ⟨w, hw⟩ := e'.tgt.nonempty_coe
  have hw' : w ∈ seqLeftQuotient e'.label (G.vertexFollowerSet v) := by
    rw [← coe_regularPresentationHom_vertMap hrr hreg hpres v, ← hs, futureCoverGraph_src,
      ← e'.tgt_eq]
    exact hw
  rw [mem_seqLeftQuotient_iff] at hw'
  obtain ⟨γ, _, hγsrc, hγlbl⟩ := LabeledGraph.mem_vertexFollowerSet_iff.mp hw'
  have hlbl : G.label (γ 0) = e'.label := by
    have h0 := congrFun hγlbl 0
    rw [oneBlockCode_apply,
      PiNat.prependWord_apply_of_lt (by simp : 0 < [e'.label].length),
      List.getElem_singleton] at h0
    exact h0
  refine ⟨γ 0, hγsrc, hlbl, ?_⟩
  refine (LabeledGraph.isRightResolving_iff.mp (futureCoverGraph_isRightResolving _)) _ _ ?_ ?_
  · rw [θ.map_src, hγsrc, hs]
  · rw [θ.map_label, hlbl, futureCoverGraph_label]

/-- For a right-resolving regular presentation `(G, L_G)` of `Y`, the canonical homomorphism
`regularPresentationHom` maps regular rays of `G` into regular rays of `\mathbb{K}(Y)`. -/
theorem regularPresentationHom_mapsTo_regularRays {V : Type v} {E : Type u} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ}
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (hrr : G.IsRightResolving) (hreg : IsRegularGraph G) (hpres : G.presentedShift = Y) :
    MapsTo (regularPresentationHom hrr hreg hpres).edgeShiftMap
      (regularRays G) (regularRays (futureCoverGraph (Y : Set (ℤ → A)))) := by
  let θ := regularPresentationHom hrr hreg hpres
  intro x hx
  have hxe : θ.edgeShiftMap x =
      alphaMap Y ⟨oneBlockCode G.label x.1,
        hpres ▸ LabeledGraph.mem_presentedShift_iff.mpr ⟨x.1, x.2, rfl⟩⟩ := by
    refine Subtype.ext <| funext fun i ↦ FutureCoverEdge.ext (Subtype.ext ?_) ?_ (Subtype.ext ?_)
    · rw [LabeledGraphHom.coe_edgeShiftMap_apply, coe_alphaMap_src,
        ← futureCoverGraph_src, θ.map_src, coe_regularPresentationHom_vertMap]
      have h1 := (lemma_02_09_25x hrr x).mp hx (i - 1)
      have hs := LabeledGraph.mem_edgeShift_iff.mp x.2 (i - 1)
      rw [show i - 1 + 1 = i by omega] at h1 hs
      simpa [hpres, oneBlockCode_shift, hs] using h1
    · rw [LabeledGraphHom.coe_edgeShiftMap_apply, coe_alphaMap_label,
        regularPresentationHom_edgeMap_label]
      simp [oneBlockCode_apply]
    · rw [LabeledGraphHom.coe_edgeShiftMap_apply, coe_alphaMap_tgt,
        ← futureCoverGraph_tgt, θ.map_tgt, coe_regularPresentationHom_vertMap]
      simpa [hpres, oneBlockCode_shift] using (lemma_02_09_25x hrr x).mp hx i
  rw [hxe]
  exact lemma_11_09_25g Y _

/-- The vertex image of `regularPresentationHom` is a hereditary subset of the future cover
`\mathbb{K}(Y)`. -/
theorem regularPresentationHom_range_isHereditarySet {V : Type v} {E : Type u} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace A] [DiscreteTopology A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ}
    (hrr : G.IsRightResolving) (hreg : IsRegularGraph G) (hpres : G.presentedShift = Y) :
    (futureCoverGraph (Y : Set (ℤ → A))).IsHereditarySet
      (range (regularPresentationHom hrr hreg hpres).vertMap) := by
  rw [LabeledGraph.isHereditarySet_iff]
  rintro e' ⟨v, hv⟩
  obtain ⟨e, _, _, he⟩ := exists_edge_regularPresentationHom_src_eq hrr hreg hpres hv.symm
  exact ⟨G.tgt e, by rw [← (regularPresentationHom hrr hreg hpres).map_tgt, he]⟩

private theorem regularPresentationHom_vertMap_injective {V : Type v} {E : Type u} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace A] [DiscreteTopology A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ}
    (hrr : G.IsRightResolving) (hreg : IsRegularGraph G)
    (hsep : G.IsFollowerSeparated) (hpres : G.presentedShift = Y) :
    Injective (regularPresentationHom hrr hreg hpres).vertMap := fun u v huv ↦ by
  have hval := congrArg Subtype.val huv
  rw [coe_regularPresentationHom_vertMap, coe_regularPresentationHom_vertMap] at hval
  exact (LabeledGraph.isFollowerSeparated_iff.mp hsep) hval

/-- When a right-resolving regular presentation `(G, L_G)` of `Y` is follower-separated,
`regularPresentationHom` restricts to a labeled-graph isomorphism onto the hereditary subgraph
of `\mathbb{K}(Y)` spanned by its vertex image. -/
theorem regularPresentationHom_equiv_hereditarySubgraph {V : Type v} {E : Type u} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace A] [DiscreteTopology A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ}
    (hrr : G.IsRightResolving) (hreg : IsRegularGraph G)
    (hsep : G.IsFollowerSeparated) (hpres : G.presentedShift = Y) :
    ∃ e : LabeledGraphEquiv G
      ((futureCoverGraph (Y : Set (ℤ → A))).hereditarySubgraph
        (range (regularPresentationHom hrr hreg hpres).vertMap)),
      (∀ v : V, (e.vertEquiv v).1 = (regularPresentationHom hrr hreg hpres).vertMap v) ∧
      (∀ ex : E, (e.edgeEquiv ex).1 = (regularPresentationHom hrr hreg hpres).edgeMap ex) := by
  let θ := regularPresentationHom hrr hreg hpres
  let U : Set (FutureCoverVertex (Y : Set (ℤ → A))) := range θ.vertMap
  let K := futureCoverGraph (Y : Set (ℤ → A))
  let φ : LabeledGraphHom G (K.hereditarySubgraph U) :=
    { vertMap := fun v ↦ ⟨θ.vertMap v, ⟨v, rfl⟩⟩
      edgeMap := fun ex ↦ ⟨θ.edgeMap ex,
        ⟨by rw [θ.map_src]; exact ⟨G.src ex, rfl⟩,
         by rw [θ.map_tgt]; exact ⟨G.tgt ex, rfl⟩⟩⟩
      map_src := fun ex ↦ Subtype.ext <| by
        rw [LabeledGraph.coe_hereditarySubgraph_src]; exact θ.map_src ex
      map_tgt := fun ex ↦ Subtype.ext <| by
        rw [LabeledGraph.coe_hereditarySubgraph_tgt]; exact θ.map_tgt ex
      map_label := fun ex ↦ by
        rw [LabeledGraph.hereditarySubgraph_label]; exact θ.map_label ex }
  have hv_inj : Injective φ.vertMap := fun u v huv ↦
    regularPresentationHom_vertMap_injective hrr hreg hsep hpres (congrArg Subtype.val huv)
  have hv_surj : Surjective φ.vertMap := fun ⟨_, v, hv⟩ ↦ ⟨v, Subtype.ext hv⟩
  have hout : ∀ (v : V) (e' : {e : FutureCoverEdge (Y : Set (ℤ → A)) //
      K.src e ∈ U ∧ K.tgt e ∈ U}),
      (K.hereditarySubgraph U).src e' = φ.vertMap v →
      ∃ ex : E, G.src ex = v ∧ G.label ex = (K.hereditarySubgraph U).label e' := by
    intro v e' hs
    have hs' : K.src e'.1 = θ.vertMap v := by
      simpa [LabeledGraph.coe_hereditarySubgraph_src] using congrArg Subtype.val hs
    obtain ⟨ex, hsrc, hlbl, _⟩ := exists_edge_regularPresentationHom_src_eq hrr hreg hpres hs'
    refine ⟨ex, hsrc, ?_⟩
    rw [LabeledGraph.hereditarySubgraph_label, futureCoverGraph_label]
    exact hlbl
  have hv_bij : Bijective φ.vertMap := ⟨hv_inj, hv_surj⟩
  let eqv := LabeledGraphEquiv.ofRightResolvingBijective φ hrr
    ((futureCoverGraph_isRightResolving _).hereditarySubgraph U) hv_bij hout
  refine ⟨eqv, fun v ↦ ?_, fun ex ↦ ?_⟩
  · have h := congrArg (fun e : LabeledGraphEquiv G (K.hereditarySubgraph U) ↦ (e.vertEquiv v).1)
      (LabeledGraphEquiv.ofRightResolvingBijective_def φ hrr
        ((futureCoverGraph_isRightResolving _).hereditarySubgraph U) hv_bij hout)
    simpa [eqv, φ] using h
  · have h := congrArg (fun e : LabeledGraphEquiv G (K.hereditarySubgraph U) ↦ (e.edgeEquiv ex).1)
      (LabeledGraphEquiv.ofRightResolvingBijective_def φ hrr
        ((futureCoverGraph_isRightResolving _).hereditarySubgraph U) hv_bij hout)
    simpa [eqv, φ] using h

/-- Universal property of the future cover: for any right-resolving regular presentation
`(G, L_G)` of `Y`, the canonical homomorphism `θ : G → \mathbb{K}(Y)` maps regular rays to
regular rays, has hereditary vertex image, and restricts to a labeled-graph isomorphism onto
`\mathbb{K}(Y)_{\theta(V_G)}` whenever `G` is follower-separated. -/
theorem prop_25_09_25 {V : Type v} {E : Type u} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ}
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (hrr : G.IsRightResolving) (hreg : IsRegularGraph G) (hpres : G.presentedShift = Y) :
    let θ := regularPresentationHom hrr hreg hpres
    MapsTo θ.edgeShiftMap (regularRays G) (regularRays (futureCoverGraph (Y : Set (ℤ → A)))) ∧
      (futureCoverGraph (Y : Set (ℤ → A))).IsHereditarySet (range θ.vertMap) ∧
      (G.IsFollowerSeparated →
        ∃ e : LabeledGraphEquiv G
          ((futureCoverGraph (Y : Set (ℤ → A))).hereditarySubgraph (range θ.vertMap)),
          (∀ v : V, (e.vertEquiv v).1 = θ.vertMap v) ∧
          (∀ ex : E, (e.edgeEquiv ex).1 = θ.edgeMap ex)) :=
  ⟨regularPresentationHom_mapsTo_regularRays hrr hreg hpres,
    regularPresentationHom_range_isHereditarySet hrr hreg hpres,
    fun hsep ↦ regularPresentationHom_equiv_hereditarySubgraph hrr hreg hsep hpres⟩

/-- Any right-resolving, regular, follower-separated presentation of `Y` is isomorphic to a
hereditary labeled subgraph of `\mathbb{K}(Y)`. -/
theorem cor_29_09_25 {V : Type v} {E : Type u} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace A] [DiscreteTopology A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ}
    (hrr : G.IsRightResolving) (hreg : IsRegularGraph G)
    (hsep : G.IsFollowerSeparated) (hpres : G.presentedShift = Y) :
    ∃ U : Set (FutureCoverVertex (Y : Set (ℤ → A))),
      (futureCoverGraph (Y : Set (ℤ → A))).IsHereditarySet U ∧
      Nonempty (LabeledGraphEquiv G
        ((futureCoverGraph (Y : Set (ℤ → A))).hereditarySubgraph U)) :=
  let ⟨e, _, _⟩ := regularPresentationHom_equiv_hereditarySubgraph hrr hreg hsep hpres
  ⟨range (regularPresentationHom hrr hreg hpres).vertMap,
    regularPresentationHom_range_isHereditarySet hrr hreg hpres, ⟨e⟩⟩

/-- Every right-resolving, regular, follower-separated presentation of `Y` has at most as many
vertices as the future cover `\mathbb{K}(Y)`. -/
theorem cor_02_10_25c_le {V : Type v} {E : Type u} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace A] [DiscreteTopology A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ}
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (hrr : G.IsRightResolving) (hreg : IsRegularGraph G)
    (hsep : G.IsFollowerSeparated) (hpres : G.presentedShift = Y) :
    Nat.card V ≤ Nat.card (FutureCoverVertex (Y : Set (ℤ → A))) :=
  Nat.card_le_card_of_injective (regularPresentationHom hrr hreg hpres).vertMap
    (regularPresentationHom_vertMap_injective hrr hreg hsep hpres)

/-- A right-resolving, regular, follower-separated presentation of `Y` with the same number of
vertices as `\mathbb{K}(Y)` is isomorphic as a labeled graph to `\mathbb{K}(Y)`. -/
theorem cor_02_10_25c_eq {V : Type v} {E : Type u} {A : Type w}
    [Finite V] [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace A] [DiscreteTopology A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ}
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (hrr : G.IsRightResolving) (hreg : IsRegularGraph G)
    (hsep : G.IsFollowerSeparated) (hpres : G.presentedShift = Y)
    (hcard : Nat.card V = Nat.card (FutureCoverVertex (Y : Set (ℤ → A)))) :
    Nonempty (LabeledGraphEquiv G (futureCoverGraph (Y : Set (ℤ → A)))) := by
  let θ := regularPresentationHom hrr hreg hpres
  have hv_inj : Injective θ.vertMap :=
    regularPresentationHom_vertMap_injective hrr hreg hsep hpres
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype (FutureCoverVertex (Y : Set (ℤ → A))) :=
    Fintype.ofFinite (FutureCoverVertex (Y : Set (ℤ → A)))
  have hcard' : Fintype.card V = Fintype.card (FutureCoverVertex (Y : Set (ℤ → A))) := by
    simpa [Nat.card_eq_fintype_card] using hcard
  have hv_bij : Bijective θ.vertMap :=
    (Fintype.bijective_iff_injective_and_card θ.vertMap).mpr ⟨hv_inj, hcard'⟩
  have hout : ∀ (v : V) (e' : FutureCoverEdge (Y : Set (ℤ → A))),
      (futureCoverGraph (Y : Set (ℤ → A))).src e' = θ.vertMap v →
      ∃ e : E, G.src e = v ∧ G.label e = (futureCoverGraph (Y : Set (ℤ → A))).label e' := by
    intro v e' hs
    obtain ⟨e, hsrc, hlbl, _⟩ := exists_edge_regularPresentationHom_src_eq hrr hreg hpres hs
    exact ⟨e, hsrc, by rwa [futureCoverGraph_label]⟩
  exact ⟨LabeledGraphEquiv.ofRightResolvingBijective θ hrr
    (futureCoverGraph_isRightResolving _) hv_bij hout⟩

/-- Maximality and uniqueness of the future cover among right-resolving, regular,
follower-separated presentations of `Y`. -/
theorem cor_02_10_25c {V : Type v} {E : Type u} {A : Type w}
    [Finite V] [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace A] [DiscreteTopology A]
    {G : LabeledGraph V E A} {Y : Subshift A ℤ}
    [Finite (FutureCoverVertex (Y : Set (ℤ → A)))]
    (hrr : G.IsRightResolving) (hreg : IsRegularGraph G)
    (hsep : G.IsFollowerSeparated) (hpres : G.presentedShift = Y) :
    Nat.card V ≤ Nat.card (FutureCoverVertex (Y : Set (ℤ → A))) ∧
      (Nat.card V = Nat.card (FutureCoverVertex (Y : Set (ℤ → A))) →
        Nonempty (LabeledGraphEquiv G (futureCoverGraph (Y : Set (ℤ → A))))) :=
  ⟨cor_02_10_25c_le hrr hreg hsep hpres, cor_02_10_25c_eq hrr hreg hsep hpres⟩

/-- Every right-resolving, regular, follower-separated labeled graph is predecessor-separated. -/
theorem lemma_20_11_25f {V : Type u} {E : Type v} {A : Type w}
    [TopologicalSpace E] [DiscreteTopology E] [Finite E]
    [TopologicalSpace A] [T2Space A]
    {H : LabeledGraph V E A} (_hrr : H.IsRightResolving)
    (hreg : IsRegularGraph H) (hsep : H.IsFollowerSeparated) :
    H.IsPredecessorSeparated := by
  have hsub : ∀ v w : V, H.vertexPredecessorSet v = H.vertexPredecessorSet w →
      H.vertexFollowerSet w ⊆ H.vertexFollowerSet v := by
    intro v w hvw
    obtain ⟨z, hz, hztgt, hzeq⟩ := isRegularVertex_iff.mp ((isRegularGraph_iff.mp hreg) v)
    have hpv : (fun n : ℕ ↦ H.label (z (-1 - (n : ℤ)))) ∈ H.vertexPredecessorSet v :=
      LabeledGraph.mem_vertexPredecessorSet_iff.mpr ⟨z, hz, hztgt, rfl⟩
    rw [hvw] at hpv
    obtain ⟨u, hu, hutgt, hup⟩ := LabeledGraph.mem_vertexPredecessorSet_iff.mp hpv
    have hneg : ∀ i ≤ (-1 : ℤ), oneBlockCode H.label u i = oneBlockCode H.label z i := by
      intro i hi
      have h0 := congrFun hup (-1 - i).toNat
      have hid : -1 - ((-1 - i).toNat : ℤ) = i := by omega
      rw [hid] at h0
      simpa [oneBlockCode_apply] using h0
    calc H.vertexFollowerSet w
        ⊆ rayFollowerSet (H.presentedShift : Set (ℤ → A)) (oneBlockCode H.label u) :=
          vertexFollowerSet_subset_rayFollowerSet hu hutgt
      _ = rayFollowerSet (H.presentedShift : Set (ℤ → A)) (oneBlockCode H.label z) :=
          rayFollowerSet_eq_of_eq_on_neg hneg
      _ = H.vertexFollowerSet v := hzeq.symm
  rw [LabeledGraph.isPredecessorSeparated_iff]
  intro v w hvw
  exact (LabeledGraph.isFollowerSeparated_iff.mp hsep)
    (Subset.antisymm (hsub w v hvw.symm) (hsub v w hvw))

/-- The future cover `\mathbb{K}(Y)` is both follower-separated and predecessor-separated. -/
theorem cor_19_10_25a {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (Y : Subshift A ℤ) [Finite (FutureCoverVertex (Y : Set (ℤ → A)))] :
    (futureCoverGraph (Y : Set (ℤ → A))).IsFollowerSeparated ∧
      (futureCoverGraph (Y : Set (ℤ → A))).IsPredecessorSeparated :=
  ⟨(lemma_02_10_24fx Y).2,
    lemma_20_11_25f (futureCoverGraph_isRightResolving _)
      (lemma_04_09_25h Y) (lemma_02_10_24fx Y).2⟩

/-- Sofic-shift form of `cor_19_10_25a`: for any sofic shift `Y`, `\mathbb{K}(Y)` is both
follower-separated and predecessor-separated. -/
theorem cor_19_10_25a_of_isSofic {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {Y : Subshift A ℤ} (hY : Y.IsSofic) :
    (futureCoverGraph (Y : Set (ℤ → A))).IsFollowerSeparated ∧
      (futureCoverGraph (Y : Set (ℤ → A))).IsPredecessorSeparated :=
  let _ := finite_futureCoverVertex hY
  cor_19_10_25a Y

end UniversalProperties

/-! ### 2. The regular subgraph `H_{reg}` and the follower-set graph (§3.3) -/

section RegularSubgraph

section Defs

variable {V : Type u} {E : Type v} {A : Type w}
  [TopologicalSpace E] [DiscreteTopology E] [Finite E] [TopologicalSpace A] [T2Space A]

/-- The set of regular vertices of a finite labeled graph `H`. -/
def regularVertices (H : LabeledGraph V E A) : Set V :=
  {v : V | IsRegularVertex H v}

theorem regularVertices_def (H : LabeledGraph V E A) :
    regularVertices H = {v : V | IsRegularVertex H v} := by rfl

@[simp, grind =] theorem mem_regularVertices_iff {H : LabeledGraph V E A} {v : V} :
    v ∈ regularVertices H ↔ IsRegularVertex H v := by rfl

/-- In a sink-free right-resolving graph `H`, the set of regular vertices is hereditary. -/
theorem regularVertices_isHereditarySet {H : LabeledGraph V E A}
    (hns : H.HasNoSinks) (hrr : H.IsRightResolving) :
    H.IsHereditarySet (regularVertices H) := by
  rw [LabeledGraph.isHereditarySet_iff]
  intro e he
  exact lemma_31_08_25x hns hrr (LabeledGraph.AnchoredWalk.single H e) he

/-- The regular subgraph `H_{reg}` of `H`, defined as the hereditary subgraph on the set of
regular vertices of `H`. -/
def regularSubgraph (H : LabeledGraph V E A) :
    LabeledGraph (regularVertices H)
      {e : E // H.src e ∈ regularVertices H ∧ H.tgt e ∈ regularVertices H} A :=
  H.hereditarySubgraph (regularVertices H)

theorem regularSubgraph_def (H : LabeledGraph V E A) :
    regularSubgraph H = H.hereditarySubgraph (regularVertices H) := by rfl

@[simp, grind =] theorem coe_regularSubgraph_src (H : LabeledGraph V E A)
    (e : {e : E // H.src e ∈ regularVertices H ∧ H.tgt e ∈ regularVertices H}) :
    ((regularSubgraph H).src e).1 = H.src e.1 := by
  rw [regularSubgraph_def, LabeledGraph.coe_hereditarySubgraph_src]

@[simp, grind =] theorem coe_regularSubgraph_tgt (H : LabeledGraph V E A)
    (e : {e : E // H.src e ∈ regularVertices H ∧ H.tgt e ∈ regularVertices H}) :
    ((regularSubgraph H).tgt e).1 = H.tgt e.1 := by
  rw [regularSubgraph_def, LabeledGraph.coe_hereditarySubgraph_tgt]

@[simp, grind =] theorem regularSubgraph_label (H : LabeledGraph V E A)
    (e : {e : E // H.src e ∈ regularVertices H ∧ H.tgt e ∈ regularVertices H}) :
    (regularSubgraph H).label e = H.label e.1 := by
  rw [regularSubgraph_def, LabeledGraph.hereditarySubgraph_label]

theorem regularSubgraph_isRightResolving {H : LabeledGraph V E A} (hrr : H.IsRightResolving) :
    (regularSubgraph H).IsRightResolving :=
  hrr.hereditarySubgraph (regularVertices H)

end Defs

/-- For any sofic shift `Y`, the future cover `\mathbb{K}(Y)` is isomorphic as a labeled graph to
the regular subgraph `G_{reg}` of the follower-set graph `G` of `Y`. -/
theorem prop_16_10_25e {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {Y : Subshift A ℤ} (hY : Y.IsSofic) :
    let _ := hY.finite_followerSetEdge
    Nonempty (LabeledGraphEquiv
      (futureCoverGraph (Y : Set (ℤ → A)))
      (regularSubgraph (followerSetGraph (Y : Set (ℤ → A))))) := by
  let _ := hY.finite_followerSetEdge
  let S : Set (ℤ → A) := (Y : Set (ℤ → A))
  let K := futureCoverGraph S
  let G := followerSetGraph S
  have hpresG : G.presentedShift = Y := hY.presentedShift_followerSetGraph_eq
  let χv : FutureCoverVertex S → FollowerSetVertex S := fun v ↦
    let y := Classical.choose v.2
    have hy : y ∈ Y := (Classical.choose_spec v.2).1
    have hvy : rayFollowerSet S y = v.1 := (Classical.choose_spec v.2).2
    let N := Classical.choose (lemma_27e_09_25 hY hy)
    have hN := Classical.choose_spec (lemma_27e_09_25 hY hy)
    let w := List.ofFn fun i : Fin N ↦ y (-(N : ℤ) + (i.1 : ℤ))
    ⟨v.1, w,
      mem_biLanguage_iff.mpr ⟨shift (-(N : ℤ)) y, Y.mapsTo _ hy,
        List.ext_getElem (by simp [w]) fun i hi _ ↦ by simp [w, shift_apply]⟩,
      by simp [w]; omega,
      (hN.2 N le_rfl).trans hvy⟩
  let χ : LabeledGraphHom K G :=
    { vertMap := χv
      edgeMap := fun e ↦ ⟨χv e.src, e.label, χv e.tgt, e.tgt_eq⟩
      map_src := fun _ ↦ by simp [G, K]
      map_tgt := fun _ ↦ by simp [G, K]
      map_label := fun _ ↦ by simp [G, K] }
  have hreg_mem : ∀ v : FutureCoverVertex S, χ.vertMap v ∈ regularVertices G := by
    intro v
    obtain ⟨y, hy, hvy⟩ := v.2
    let x : G.edgeShift := χ.edgeShiftMap (alphaMap Y ⟨y, hy⟩)
    rw [mem_regularVertices_iff, isRegularVertex_iff]
    refine ⟨x.1, x.2, ?_, ?_⟩
    · rw [show x.1 (-1) = χ.edgeMap ((alphaMap Y ⟨y, hy⟩).1 (-1)) from
        LabeledGraphHom.coe_edgeShiftMap_apply χ (alphaMap Y ⟨y, hy⟩) (-1)]
      rw [χ.map_tgt]
      congr 1
      refine Subtype.ext ?_
      rw [futureCoverGraph_tgt, coe_alphaMap_tgt]
      simpa using hvy
    · have hlbl : oneBlockCode G.label x.1 = y := funext fun i ↦ by
        rw [oneBlockCode_apply,
          show x.1 i = χ.edgeMap ((alphaMap Y ⟨y, hy⟩).1 i) from
            LabeledGraphHom.coe_edgeShiftMap_apply χ (alphaMap Y ⟨y, hy⟩) i,
          χ.map_label, futureCoverGraph_label, coe_alphaMap_label]
      rw [vertexFollowerSet_followerSetGraph Y, hpresG, hlbl, hvy]
  let φ : LabeledGraphHom K (regularSubgraph G) :=
    { vertMap := fun v ↦ ⟨χ.vertMap v, hreg_mem v⟩
      edgeMap := fun e ↦ ⟨χ.edgeMap e,
        ⟨by rw [χ.map_src]; exact hreg_mem (K.src e),
         by rw [χ.map_tgt]; exact hreg_mem (K.tgt e)⟩⟩
      map_src := fun e ↦ Subtype.ext (by rw [coe_regularSubgraph_src]; exact χ.map_src e)
      map_tgt := fun e ↦ Subtype.ext (by rw [coe_regularSubgraph_tgt]; exact χ.map_tgt e)
      map_label := fun e ↦ by rw [regularSubgraph_label]; exact χ.map_label e }
  have hv_inj : Injective φ.vertMap := fun v₁ v₂ h ↦ Subtype.ext (by
    have h1 := congrArg (fun u : regularVertices G ↦ u.1.1) h
    exact h1)
  have hv_surj : Surjective φ.vertMap := by
    rintro ⟨U, hU⟩
    obtain ⟨z, hz, _, hzeq⟩ := isRegularVertex_iff.mp (mem_regularVertices_iff.mp hU)
    have hy : oneBlockCode G.label z ∈ Y :=
      hpresG ▸ LabeledGraph.mem_presentedShift_iff.mpr ⟨z, hz, rfl⟩
    have hUeq : rayFollowerSet S (oneBlockCode G.label z) = U.1 := by
      change rayFollowerSet (Y : Set (ℤ → A)) (oneBlockCode G.label z) = U.1
      rw [← hpresG, ← hzeq, vertexFollowerSet_followerSetGraph Y]
    refine ⟨⟨U.1, oneBlockCode G.label z, hy, hUeq⟩, Subtype.ext (Subtype.ext rfl)⟩
  have hout : ∀ (v : FutureCoverVertex S)
      (e' : {e : FollowerSetEdge S // G.src e ∈ regularVertices G ∧ G.tgt e ∈ regularVertices G}),
      (regularSubgraph G).src e' = φ.vertMap v →
      ∃ e : FutureCoverEdge S, K.src e = v ∧ K.label e = (regularSubgraph G).label e' := by
    intro v e' hs
    have hsrc_eq : e'.1.src = χv v := by
      have h1 := congrArg Subtype.val hs
      rw [coe_regularSubgraph_src, followerSetGraph_src] at h1
      exact h1
    obtain ⟨r, hr⟩ := e'.1.tgt.nonempty_coe
    have hr' : PiNat.prependWord [e'.1.label] r ∈ v.1 := by
      rw [e'.1.tgt_eq, hsrc_eq, mem_seqLeftQuotient_iff] at hr
      exact hr
    obtain ⟨y, hy, hvy⟩ := v.2
    rw [← hvy] at hr'
    obtain ⟨z, hz, hzn, hzp⟩ := mem_rayFollowerSet_iff.mp hr'
    have hz0 : z 0 = e'.1.label := by
      have h0 := hzp 0
      rw [PiNat.prependWord_apply_of_lt (by simp : 0 < [e'.1.label].length),
        List.getElem_singleton] at h0
      exact h0
    have hFz : rayFollowerSet S z = v.1 := (rayFollowerSet_eq_of_eq_on_neg hzn).trans hvy
    have hinv : ∀ k : ℤ, MapsTo (shift k) S S :=
      fun k _ hx ↦ SetLike.mem_coe.mpr (Y.mapsTo k (SetLike.mem_coe.mp hx))
    have hshift_eq : rayFollowerSet S (shift 1 z) = seqLeftQuotient e'.1.label v.1 := by
      rw [rayFollowerSet_shift_succ hinv z, hz0, hFz]
    refine ⟨⟨v, e'.1.label, ⟨rayFollowerSet S (shift 1 z), shift 1 z, Y.mapsTo 1 hz, rfl⟩,
        hshift_eq⟩, ?_, ?_⟩
    · rw [futureCoverGraph_src]
    · rw [futureCoverGraph_label, regularSubgraph_label, followerSetGraph_label]
  exact ⟨LabeledGraphEquiv.ofRightResolvingBijective φ
    (futureCoverGraph_isRightResolving S)
    (regularSubgraph_isRightResolving (followerSetGraph_isRightResolving S))
    ⟨hv_inj, hv_surj⟩ hout⟩

end RegularSubgraph

end Papers.arxiv_2512_01368

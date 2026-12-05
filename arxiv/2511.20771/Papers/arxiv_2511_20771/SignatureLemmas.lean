module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bruchhold, Mathias Weller,
   "Exploiting Low Scanwidth to Resolve Soft Polytomies", arXiv:2511.20771,
   https://arxiv.org/abs/2511.20771, DOI: https://doi.org/10.1007/978-3-032-17801-5_25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2511_20771.SoftPseudoEmbedding
public import Papers.arxiv_2511_20771.ValidSignatureBound

import Mathlib.Tactic.Linarith

/-!
# Signature Dynamic Programming Lemmas (Lemmas 3, 4, and 6)

Helper lemmas for soft pseudo-embeddings on downward-closed subforests, together with:
* **Lemma 3 (`lem:vsigleaf`)**: `existsUnique_validSignature_leaf`
* **Lemma 4 (`lem:vsigHW`)**: `isValidSignature_HW_iff`
* **Lemma 6 (`lem:vsigtoparc`)**: `softlyDisplays_iff_exists_validSignature_topArc`
-/

public section

namespace Papers.arxiv_2511_20771

open FinDigraph

section Helpers

variable {V : Type*} [DecidableEq V]

/-- Every vertex `u` on a directed path `P` after `P.first` is reachable from `P.firstArc.2`. -/
private theorem DirPath.reaches_firstArc_snd_of_arc {D : FinDigraph V} (P : DirPath D)
    {e : V × V} (he : e ∈ P.arcSet) :
    e = P.firstArc ∨ D.Reaches P.firstArc.2 e.1 := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he)
  simp only [DirPath.arcList_eq_zip_tail, List.length_zip, List.length_tail, List.getElem_zip,
    List.getElem_tail] at hk hget
  rcases k with _ | k'
  · left
    rw [← hget]
    rfl
  · right
    have he1 : e.1 = P.verts[k' + 1]'(by omega) := (congrArg Prod.fst hget).symm
    rw [he1]
    exact P.reaches_of_idx_le (i := 1) (j := k' + 1) (by have := P.two_le_length; omega)
      (by omega) (by omega)

/-- For any arc `e ∈ P.arcSet`, `P.firstArc.2` reaches `e.2` in `D`. -/
private theorem DirPath.reaches_firstArc_snd_arc_snd {D : FinDigraph V} (P : DirPath D)
    {e : V × V} (he : e ∈ P.arcSet) : D.Reaches P.firstArc.2 e.2 := by
  rcases P.reaches_firstArc_snd_of_arc he with rfl | h
  · exact reaches_refl (D.snd_mem_verts P.firstArc_mem_arcs)
  · exact reaches_trans h (reaches_of_arc (P.mem_arcs_of_mem_arcSet he))

/-- In a soft pseudo-embedding `φ` of `F = forestBelow T S`, if `a₀ ∈ S` lies above `a ∈ F.arcs`
(i.e. `a = a₀ ∨ T.Reaches a₀.2 a.1`), then `(φ a₀).firstArc.2` reaches `(φ a).last` and reaches
`e.2` for every arc `e ∈ (φ a).arcSet`. -/
theorem spe_reaches_from_topArc {N T : FinDigraph V} {S : Finset (V × V)}
    (hS : S ⊆ T.arcs) {φ : (forestBelow T S).arcs → DirPath N}
    (hφ : IsSoftPseudoEmbedding N T (forestBelow T S) φ)
    {a₀ : V × V} (ha₀ : a₀ ∈ S) :
    let ha₀F : a₀ ∈ (forestBelow T S).arcs := mem_forestBelow_arcs.mpr ⟨hS ha₀, Or.inl ha₀⟩
    ∀ (a : (forestBelow T S).arcs), a.1 = a₀ ∨ T.Reaches a₀.2 a.1.1 →
      N.Reaches (φ ⟨a₀, ha₀F⟩).firstArc.2 (φ a).last ∧
      (∀ e ∈ (φ a).arcSet, N.Reaches (φ ⟨a₀, ha₀F⟩).firstArc.2 e.2) ∧
      (a.1 ≠ a₀ → N.Reaches (φ ⟨a₀, ha₀F⟩).firstArc.2 (φ a).first) := by
  intro ha₀F
  have hwalk : ∀ u, Relation.ReflTransGen T.toDigraph.Adj a₀.2 u →
      N.Reaches (φ ⟨a₀, ha₀F⟩).firstArc.2 (φ ⟨a₀, ha₀F⟩).last →
      ∀ (a : (forestBelow T S).arcs), a.1.1 = u →
      N.Reaches (φ ⟨a₀, ha₀F⟩).firstArc.2 (φ a).first := by
    intro u hp hbase
    induction hp with
    | refl =>
      intro a ha
      have hlf := hφ.last_eq_first ⟨a₀, ha₀F⟩ a ha.symm
      rwa [← hlf]
    | @tail x y hax hxy ih =>
      intro a ha
      have hxyF : (x, y) ∈ (forestBelow T S).arcs :=
        mem_forestBelow_arcs.mpr ⟨hxy, Or.inr ⟨a₀, ha₀, ⟨T.snd_mem_verts (hS ha₀),
          T.fst_mem_verts hxy, hax⟩⟩⟩
      have h1 : N.Reaches (φ ⟨a₀, ha₀F⟩).firstArc.2 (φ ⟨(x, y), hxyF⟩).first :=
        ih ⟨(x, y), hxyF⟩ rfl
      have h2 : N.Reaches (φ ⟨(x, y), hxyF⟩).first (φ ⟨(x, y), hxyF⟩).last :=
        reaches_trans (reaches_of_arc (φ ⟨(x, y), hxyF⟩).firstArc_mem_arcs)
          (φ ⟨(x, y), hxyF⟩).reaches_firstArc_snd_last
      have hlf := hφ.last_eq_first ⟨(x, y), hxyF⟩ a ha.symm
      rw [← hlf]
      exact reaches_trans h1 h2
  intro a hrel
  rcases hrel with heq | hreach
  · have haeq : a = ⟨a₀, ha₀F⟩ := Subtype.ext heq
    subst haeq
    exact ⟨(φ ⟨a₀, ha₀F⟩).reaches_firstArc_snd_last,
      fun e he => (φ ⟨a₀, ha₀F⟩).reaches_firstArc_snd_arc_snd he,
      fun hne => absurd rfl hne⟩
  · have hfirst : N.Reaches (φ ⟨a₀, ha₀F⟩).firstArc.2 (φ a).first :=
      hwalk a.1.1 hreach.path (φ ⟨a₀, ha₀F⟩).reaches_firstArc_snd_last a rfl
    have hfl : N.Reaches (φ a).first (φ a).last :=
      reaches_trans (reaches_of_arc (φ a).firstArc_mem_arcs) (φ a).reaches_firstArc_snd_last
    refine ⟨reaches_trans hfirst hfl, fun e he => ?_, fun _ => hfirst⟩
    have hfe : N.Reaches (φ a).first e.2 :=
      reaches_trans (reaches_of_arc (φ a).firstArc_mem_arcs)
        ((φ a).reaches_firstArc_snd_arc_snd he)
    exact reaches_trans hfirst hfe

/-- If `φ` is a soft pseudo-embedding of `forestBelow T S`, then for every `a₀ ∈ S` and every
leaf `ℓ ∈ (T.subtree a₀.2).leaves`, `(φ a₀).firstArc.2` reaches `ℓ` in `N`. -/
theorem spe_topArc_reaches_leaf {N T : FinDigraph V} (hT : T.IsOutTree)
    {S : Finset (V × V)} (hS : S ⊆ T.arcs) {φ : (forestBelow T S).arcs → DirPath N}
    (hφ : IsSoftPseudoEmbedding N T (forestBelow T S) φ)
    {a₀ : V × V} (ha₀ : a₀ ∈ S) {ℓ : V} (hℓ : ℓ ∈ (T.subtree a₀.2).leaves) :
    N.Reaches (φ ⟨a₀, mem_forestBelow_arcs.mpr ⟨hS ha₀, Or.inl ha₀⟩⟩).firstArc.2 ℓ := by
  obtain ⟨hℓT, haℓ⟩ := mem_subtree_leaves.mp hℓ
  have ha₀F : a₀ ∈ (forestBelow T S).arcs := mem_forestBelow_arcs.mpr ⟨hS ha₀, Or.inl ha₀⟩
  by_cases heq : a₀.2 = ℓ
  · have hlast : (φ ⟨a₀, ha₀F⟩).last = ℓ := heq ▸ hφ.leaf_last ⟨a₀, ha₀F⟩ (heq.symm ▸ hℓT)
    exact hlast ▸ (φ ⟨a₀, ha₀F⟩).reaches_firstArc_snd_last
  · obtain ⟨w, haw, hwℓ⟩ := (strictReaches_iff_exists_reaches_arc hT.isDAG).mp ⟨haℓ, heq⟩
    have hwF : (w, ℓ) ∈ (forestBelow T S).arcs :=
      mem_forestBelow_arcs.mpr ⟨hwℓ, Or.inr ⟨a₀, ha₀, haw⟩⟩
    have h1 := (spe_reaches_from_topArc hS hφ ha₀ ⟨(w, ℓ), hwF⟩ (Or.inr haw)).1
    have hlast : (φ ⟨(w, ℓ), hwF⟩).last = ℓ := hφ.leaf_last ⟨(w, ℓ), hwF⟩ hℓT
    rwa [hlast] at h1

/-- For a non-root, non-leaf vertex `v` of a canonical tree extension `Γ` of a rooted DAG `D`,
`leavesReachableFrom D (hwSet D Γ v)` equals both `(Γ.subtree v).leaves` and
`leavesReachableFrom D (gwSet D Γ v)`. -/
theorem IsTreeExtension.leavesReachableFrom_hwSet {D Γ : FinDigraph V} (hD : D.IsDAG)
    (hR : D.IsRooted) (hΓ : IsTreeExtension D Γ) (hL : Γ.leaves = D.leaves)
    {v : V} (hv : v ∈ Γ.verts) (hne : v ≠ Γ.root hΓ.isOutTree.isRooted)
    (hnl : v ∉ Γ.leaves) :
    leavesReachableFrom D (hwSet D Γ v) = (Γ.subtree v).leaves ∧
    leavesReachableFrom D (hwSet D Γ v) = leavesReachableFrom D (gwSet D Γ v) := by
  have hgw := hΓ.leavesReachableFrom_gwSet hD hR hL hv hne
  have hhw : leavesReachableFrom D (hwSet D Γ v) = (Γ.subtree v).leaves := by
    ext ℓ
    rw [mem_leavesReachableFrom, hΓ.hwSet_eq_biUnion_gwSet]
    constructor
    · rintro ⟨hℓD, a, ha, haℓ⟩
      obtain ⟨q, hq, haq⟩ := Finset.mem_biUnion.mp ha
      have hvq : (v, q) ∈ Γ.arcs := mem_outNeighbors.mp hq
      have hq_ne : q ≠ Γ.root hΓ.isOutTree.isRooted := fun hr =>
        (inDeg_eq_zero_iff.mp (Γ.inDeg_root hΓ.isOutTree.isRooted)) v (hr ▸ hvq)
      have hℓq : ℓ ∈ (Γ.subtree q).leaves := by
        rw [← hΓ.leavesReachableFrom_gwSet hD hR hL (Γ.snd_mem_verts hvq) hq_ne]
        exact mem_leavesReachableFrom.mpr ⟨hℓD, a, haq, haℓ⟩
      exact mem_subtree_leaves.mpr ⟨(mem_subtree_leaves.mp hℓq).1,
        reaches_trans (reaches_of_arc hvq) (mem_subtree_leaves.mp hℓq).2⟩
    · intro hℓv
      obtain ⟨hℓΓ, hvℓ⟩ := mem_subtree_leaves.mp hℓv
      have hv_ne_ℓ : v ≠ ℓ := fun h => hnl (h ▸ hℓΓ)
      obtain ⟨q, hvq, hqℓ⟩ := (strictReaches_iff_exists_arc_reaches hΓ.isOutTree.isDAG).mp
        ⟨hvℓ, hv_ne_ℓ⟩
      have hq_ne : q ≠ Γ.root hΓ.isOutTree.isRooted := fun hr =>
        (inDeg_eq_zero_iff.mp (Γ.inDeg_root hΓ.isOutTree.isRooted)) v (hr ▸ hvq)
      have hℓq : ℓ ∈ leavesReachableFrom D (gwSet D Γ q) := by
        rw [hΓ.leavesReachableFrom_gwSet hD hR hL (Γ.snd_mem_verts hvq) hq_ne]
        exact mem_subtree_leaves.mpr ⟨hℓΓ, hqℓ⟩
      obtain ⟨hℓD, a, haq, haℓ⟩ := mem_leavesReachableFrom.mp hℓq
      exact ⟨hℓD, a, Finset.mem_biUnion.mpr ⟨q, mem_outNeighbors.mpr hvq, haq⟩, haℓ⟩
  exact ⟨hhw, hhw.trans hgw.symm⟩

/-- Every non-root, non-leaf vertex `v` of `setup.Gamma` has 1 or 2 children in `setup.Gamma`,
so `setup.Gamma.outNeighbors v = {q₁, q₂}` for some (not necessarily distinct) `q₁, q₂`. -/
theorem BinNetSetup.exists_children_pair (setup : BinNetSetup V) {v : V}
    (hv : v ∈ setup.Gamma.verts)
    (hne : v ≠ setup.Gamma.root setup.Gamma_canon.isTreeExtension.isOutTree.isRooted)
    (hnl : v ∉ setup.Gamma.leaves) :
    ∃ q₁ q₂ : V, setup.Gamma.outNeighbors v = {q₁, q₂} := by
  have hΓ : IsTreeExtension setup.N setup.Gamma := setup.Gamma_canon.isTreeExtension
  have hN_dag : setup.N.IsDAG := setup.NStar.addRoot_isDAG setup.NStar_net.isDAG setup.rhoN
    setup.rhoN_notMem setup.NStar_net.isRooted
  have hN_root : setup.N.IsRooted := setup.NStar.addRoot_isRooted setup.rhoN setup.rhoN_notMem
    setup.NStar_net.isRooted
  have hrΓ : setup.Gamma.root hΓ.isOutTree.isRooted = setup.rhoN :=
    (hΓ.root_eq hN_dag hN_root).trans
      (setup.NStar.addRoot_root_eq setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted)
  have hpos : 1 ≤ setup.Gamma.outDeg v := by
    by_contra h0
    exact hnl (mem_leaves.mpr ⟨hv, by omega⟩)
  have hle2 : setup.Gamma.outDeg v ≤ 2 := by
    have h1 : setup.Gamma.outDeg v ≤ setup.N.outDeg v := setup.Gamma_canon.outDeg_le (v := v)
    have h2 := setup.N_nonroot_binary (hΓ.verts_eq ▸ hv) (hrΓ ▸ hne)
    rcases h2 with ⟨_, h0 | h2'⟩ | ⟨_, h1'⟩ <;> omega
  have hcard : (setup.Gamma.outNeighbors v).card = 1 ∨ (setup.Gamma.outNeighbors v).card = 2 := by
    unfold outDeg at hpos hle2; omega
  rcases hcard with h1 | h2
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
    exact ⟨q, q, by simp [hq]⟩
  · obtain ⟨q₁, q₂, _, hq⟩ := Finset.card_eq_two.mp h2
    exact ⟨q₁, q₂, hq⟩

end Helpers

/-! ### Lemma 3 (`lem:vsigleaf`, `main.tex:788-792`) -/

section Lemma3

variable {V : Type*} [DecidableEq V]

private theorem setup_sig_props (setup : BinNetSetup V) :
    IsTreeExtension setup.N setup.Gamma ∧ setup.T.IsOutTree ∧ setup.N.IsDAG ∧ setup.N.IsRooted ∧
      setup.Gamma.leaves = setup.N.leaves :=
  ⟨setup.Gamma_canon.isTreeExtension,
    setup.TStar.addRoot_isOutTree setup.TStar_tree.isOutTree setup.rhoT setup.rhoT_notMem,
    setup.NStar.addRoot_isDAG setup.NStar_net.isDAG setup.rhoN setup.rhoN_notMem
      setup.NStar_net.isRooted,
    setup.NStar.addRoot_isRooted setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted,
    setup.Gamma_canon.leaves_eq⟩

/-- Exact characterization of valid signatures at a leaf `v ∈ L(Γ)` (`main.tex:1248-1254`). -/
theorem isValidSignature_leaf_iff (setup : BinNetSetup V) {v : V} (hv : v ∈ setup.Gamma.leaves)
    {S : Finset (V × V)} {ψ : S → gwSet setup.N setup.Gamma v} :
    IsValidSignature setup.N setup.T (gwSet setup.N setup.Gamma v) S ψ ↔
      S = setup.T.inArcs v ∧
      ∀ a : S, (ψ a).1 ∈ setup.N.inArcs v := by
  classical
  obtain ⟨hΓ, hT_ot, hN_dag, hN_root, hΓ_leaves⟩ := setup_sig_props setup
  have hTL_NL : setup.T.leaves = setup.N.leaves := by
    rw [BinNetSetup.T_eq_addRoot, BinNetSetup.N_eq_addRoot,
        setup.TStar.addRoot_leaves setup.rhoT setup.rhoT_notMem setup.TStar_tree.isNetwork.isRooted,
        setup.NStar.addRoot_leaves setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted,
        setup.leaves_eq]
  have hvN_leaf : v ∈ setup.N.leaves := hΓ_leaves ▸ hv
  have hvT_leaf : v ∈ setup.T.leaves := hTL_NL ▸ hvN_leaf
  have hv_ne_rhoN : v ≠ setup.rhoN := by
    rintro rfl
    have h0 := (mem_leaves.mp hvN_leaf).2
    have hmem : (setup.rhoN, setup.NStar.root setup.NStar_net.isRooted) ∈ setup.N.arcs := by
      rw [BinNetSetup.N_eq_addRoot, addRoot_arcs]; exact Finset.mem_insert_self _ _
    exact (outDeg_eq_zero_iff.mp h0) _ hmem
  have hv_ne_rhoT : v ≠ setup.rhoT := by
    rintro rfl
    have h0 := (mem_leaves.mp hvT_leaf).2
    have hmem : (setup.rhoT, setup.TStar.root setup.TStar_tree.isNetwork.isRooted) ∈
        setup.T.arcs := by
      rw [BinNetSetup.T_eq_addRoot, addRoot_arcs]; exact Finset.mem_insert_self _ _
    exact (outDeg_eq_zero_iff.mp h0) _ hmem
  have hv_ne_rΓ : v ≠ setup.Gamma.root hΓ.isOutTree.isRooted := by
    have hN_root_eq : setup.N.root hN_root = setup.rhoN :=
      setup.NStar.addRoot_root_eq setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted
    rw [hΓ.root_eq hN_dag hN_root, hN_root_eq]
    exact hv_ne_rhoN
  have hgw_eq : gwSet setup.N setup.Gamma v = setup.N.inArcs v := by
    ext ⟨a, b⟩
    simp only [mem_gwSet, mem_inArcs]
    constructor
    · rintro ⟨hab, _, hvb⟩
      refine ⟨hab, ?_⟩
      by_contra hne
      obtain ⟨c, hvc, _⟩ := (strictReaches_iff_exists_arc_reaches hΓ.isOutTree.isDAG).mp
        ⟨hvb, Ne.symm hne⟩
      exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hv).2) c hvc
    · rintro ⟨hab, rfl⟩
      exact ⟨hab, hΓ.arc_strictReaches (a, b) hab, reaches_refl (mem_leaves.mp hv).1⟩
  have hL_gw : leavesReachableFrom setup.N (gwSet setup.N setup.Gamma v) = {v} := by
    rw [hΓ.leavesReachableFrom_gwSet hN_dag hN_root hΓ_leaves (mem_leaves.mp hv).1 hv_ne_rΓ]
    ext ℓ
    rw [mem_subtree_leaves, Finset.mem_singleton]
    refine ⟨fun ⟨_, hvℓ⟩ => ?_, fun h => h.symm ▸ ⟨hv, reaches_refl (mem_leaves.mp hv).1⟩⟩
    by_contra hne
    obtain ⟨c, hvc, _⟩ := (strictReaches_iff_exists_arc_reaches hΓ.isOutTree.isDAG).mp
      ⟨hvℓ, Ne.symm hne⟩
    exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hv).2) c hvc
  have hT_root_eq : setup.T.root hT_ot.isRooted = setup.rhoT :=
    setup.TStar.addRoot_root_eq setup.rhoT setup.rhoT_notMem setup.TStar_tree.isNetwork.isRooted
  have hTin_eq : setup.T.inArcs v = {(hT_ot.parent (mem_leaves.mp hvT_leaf).1
      (hT_root_eq.symm ▸ hv_ne_rhoT), v)} := by
    ext ⟨a, b⟩
    simp only [mem_inArcs, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, rfl⟩
      exact ⟨hT_ot.eq_parent (mem_leaves.mp hvT_leaf).1 (hT_root_eq.symm ▸ hv_ne_rhoT) hab, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨hT_ot.parent_arc (mem_leaves.mp hvT_leaf).1 (hT_root_eq.symm ▸ hv_ne_rhoT), rfl⟩
  constructor
  · intro hval
    have hψ_in : ∀ a : S, (ψ a).1 ∈ setup.N.inArcs v := fun a => hgw_eq ▸ (ψ a).2
    refine ⟨?_, hψ_in⟩
    obtain ⟨hsub, _, hL⟩ := (isTopArcSetFor_iff hT_ot).mp hval.isSignature.topArcSet
    rw [hL_gw] at hL
    ext ⟨x, y⟩
    constructor
    · intro hxy
      have hne_sub : (setup.T.subtree y).leaves.Nonempty :=
        hT_ot.isDAG.subtree_leaves_nonempty (setup.T.snd_mem_verts (hsub hxy))
      have hsub_sing : (setup.T.subtree y).leaves ⊆ {v} := by
        intro ℓ hℓ; rw [← hL, Finset.mem_biUnion]; exact ⟨(x, y), hxy, hℓ⟩
      have hvy : y = v := by
        obtain ⟨ℓ, hℓ⟩ := hne_sub
        have hℓv : ℓ = v := Finset.mem_singleton.mp (hsub_sing hℓ)
        rw [hℓv] at hℓ
        by_contra hne
        -- If `y ≠ v`, `y` is an internal vertex of `T*`, so `outDeg_T y ≥ 2` and `subtree y` has
        -- at least 2 leaves, contradicting `⊆ {v}`!
        have hy_TStar : y ∈ setup.TStar.verts := by
          have hyT := setup.T.snd_mem_verts (hsub hxy)
          simp only [BinNetSetup.T_eq_addRoot, addRoot_verts, Finset.mem_insert] at hyT
          exact hyT.resolve_left fun hr =>
            (inDeg_eq_zero_iff.mp (setup.T.inDeg_root hT_ot.isRooted)) x
              (hT_root_eq.symm ▸ hr ▸ hsub hxy)
        have hy_nl : y ∉ setup.TStar.leaves := fun hly => by
          obtain ⟨c, hyc, _⟩ := (strictReaches_iff_exists_arc_reaches hT_ot.isDAG).mp
            ⟨(mem_subtree_leaves.mp hℓ).2, hne⟩
          have hc_TStar : (y, c) ∈ setup.TStar.arcs := by
            simp only [BinNetSetup.T_eq_addRoot, addRoot_arcs, Finset.mem_insert] at hyc
            exact hyc.resolve_left fun h => by
              have hyr : y = setup.rhoT := congrArg Prod.fst h
              exact setup.rhoT_notMem (hyr ▸ hy_TStar)
          exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hly).2) c hc_TStar
        have h2 := setup.TStar_tree.two_le_outDeg_of_not_leaf hy_TStar hy_nl
        obtain ⟨c1, hc1, c2, hc2, hc12⟩ := Finset.one_lt_card.mp
          (by unfold outDeg at h2; omega : 1 < (setup.TStar.outNeighbors y).card)
        have hsub_T : setup.TStar.IsSubdigraph setup.T :=
          ⟨by rw [BinNetSetup.T_eq_addRoot, addRoot_verts]; exact Finset.subset_insert _ _,
           by rw [BinNetSetup.T_eq_addRoot, addRoot_arcs]; exact Finset.subset_insert _ _⟩
        obtain ⟨ℓ1, hℓ1⟩ := hT_ot.isDAG.subtree_leaves_nonempty
          (hsub_T.verts_subset (setup.TStar.snd_mem_verts (mem_outNeighbors.mp hc1)))
        obtain ⟨ℓ2, hℓ2⟩ := hT_ot.isDAG.subtree_leaves_nonempty
          (hsub_T.verts_subset (setup.TStar.snd_mem_verts (mem_outNeighbors.mp hc2)))
        have h1v : ℓ1 = v := Finset.mem_singleton.mp (hsub_sing (mem_subtree_leaves.mpr
          ⟨(mem_subtree_leaves.mp hℓ1).1,
            reaches_trans (reaches_of_arc (hsub_T.arcs_subset (mem_outNeighbors.mp hc1)))
              (mem_subtree_leaves.mp hℓ1).2⟩))
        have h2v : ℓ2 = v := Finset.mem_singleton.mp (hsub_sing (mem_subtree_leaves.mpr
          ⟨(mem_subtree_leaves.mp hℓ2).1,
            reaches_trans (reaches_of_arc (hsub_T.arcs_subset (mem_outNeighbors.mp hc2)))
              (mem_subtree_leaves.mp hℓ2).2⟩))
        exact hT_ot.disjoint_reaches_of_ne_children
          (hsub_T.arcs_subset (mem_outNeighbors.mp hc1))
          (hsub_T.arcs_subset (mem_outNeighbors.mp hc2)) hc12
          (h1v ▸ (mem_subtree_leaves.mp hℓ1).2) (h2v ▸ (mem_subtree_leaves.mp hℓ2).2)
      subst hvy
      exact mem_inArcs.mpr ⟨hsub hxy, rfl⟩
    · intro hxy
      rw [hTin_eq, Finset.mem_singleton] at hxy
      have hv_in_L : v ∈ S.biUnion (fun a => (setup.T.subtree a.2).leaves) := by
        rw [hL]; exact Finset.mem_singleton_self v
      obtain ⟨⟨a, b⟩, habS, hvb⟩ := Finset.mem_biUnion.mp hv_in_L
      have hbv : b = v := by
        have hsub_sing : (setup.T.subtree b).leaves ⊆ {v} := by
          intro ℓ hℓ; rw [← hL, Finset.mem_biUnion]; exact ⟨(a, b), habS, hℓ⟩
        by_contra hne
        have hb_TStar : b ∈ setup.TStar.verts := by
          have hbT := setup.T.snd_mem_verts (hsub habS)
          simp only [BinNetSetup.T_eq_addRoot, addRoot_verts, Finset.mem_insert] at hbT
          exact hbT.resolve_left fun hr =>
            (inDeg_eq_zero_iff.mp (setup.T.inDeg_root hT_ot.isRooted)) a
              (hT_root_eq.symm ▸ hr ▸ hsub habS)
        have hb_nl : b ∉ setup.TStar.leaves := fun hlb => by
          obtain ⟨c, hbc, _⟩ := (strictReaches_iff_exists_arc_reaches hT_ot.isDAG).mp
            ⟨(mem_subtree_leaves.mp hvb).2, hne⟩
          have hc_TStar : (b, c) ∈ setup.TStar.arcs := by
            simp only [BinNetSetup.T_eq_addRoot, addRoot_arcs, Finset.mem_insert] at hbc
            exact hbc.resolve_left fun h => by
              have hbr : b = setup.rhoT := congrArg Prod.fst h
              exact setup.rhoT_notMem (hbr ▸ hb_TStar)
          exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hlb).2) c hc_TStar
        have h2 := setup.TStar_tree.two_le_outDeg_of_not_leaf hb_TStar hb_nl
        obtain ⟨c1, hc1, c2, hc2, hc12⟩ := Finset.one_lt_card.mp
          (by unfold outDeg at h2; omega : 1 < (setup.TStar.outNeighbors b).card)
        have hsub_T : setup.TStar.IsSubdigraph setup.T :=
          ⟨by rw [BinNetSetup.T_eq_addRoot, addRoot_verts]; exact Finset.subset_insert _ _,
           by rw [BinNetSetup.T_eq_addRoot, addRoot_arcs]; exact Finset.subset_insert _ _⟩
        obtain ⟨ℓ1, hℓ1⟩ := hT_ot.isDAG.subtree_leaves_nonempty
          (hsub_T.verts_subset (setup.TStar.snd_mem_verts (mem_outNeighbors.mp hc1)))
        obtain ⟨ℓ2, hℓ2⟩ := hT_ot.isDAG.subtree_leaves_nonempty
          (hsub_T.verts_subset (setup.TStar.snd_mem_verts (mem_outNeighbors.mp hc2)))
        have h1v : ℓ1 = v := Finset.mem_singleton.mp (hsub_sing (mem_subtree_leaves.mpr
          ⟨(mem_subtree_leaves.mp hℓ1).1,
            reaches_trans (reaches_of_arc (hsub_T.arcs_subset (mem_outNeighbors.mp hc1)))
              (mem_subtree_leaves.mp hℓ1).2⟩))
        have h2v : ℓ2 = v := Finset.mem_singleton.mp (hsub_sing (mem_subtree_leaves.mpr
          ⟨(mem_subtree_leaves.mp hℓ2).1,
            reaches_trans (reaches_of_arc (hsub_T.arcs_subset (mem_outNeighbors.mp hc2)))
              (mem_subtree_leaves.mp hℓ2).2⟩))
        exact hT_ot.disjoint_reaches_of_ne_children
          (hsub_T.arcs_subset (mem_outNeighbors.mp hc1))
          (hsub_T.arcs_subset (mem_outNeighbors.mp hc2)) hc12
          (h1v ▸ (mem_subtree_leaves.mp hℓ1).2) (h2v ▸ (mem_subtree_leaves.mp hℓ2).2)
      subst hbv
      have ha_eq := hT_ot.eq_parent (mem_leaves.mp hvT_leaf).1 (hT_root_eq.symm ▸ hv_ne_rhoT)
        (hsub habS)
      rw [hxy, ← ha_eq]; exact habS
  · rintro ⟨rfl, hψ_in⟩
    set p := hT_ot.parent (mem_leaves.mp hvT_leaf).1 (hT_root_eq.symm ▸ hv_ne_rhoT)
    have hpv : (p, v) ∈ setup.T.arcs :=
      hT_ot.parent_arc (mem_leaves.mp hvT_leaf).1 (hT_root_eq.symm ▸ hv_ne_rhoT)
    have hpv_in : (p, v) ∈ setup.T.inArcs v := mem_inArcs.mpr ⟨hpv, rfl⟩
    have hsig : IsSignature setup.N setup.T (gwSet setup.N setup.Gamma v) (setup.T.inArcs v) ψ := by
      refine ⟨fun e he => (mem_gwSet.mp he).1, (isTopArcSetFor_iff hT_ot).mpr ⟨?_, ?_, ?_⟩⟩
      · intro e he; exact (mem_inArcs.mp he).1
      · intro a ha b hb hr
        rw [hTin_eq, Finset.mem_singleton] at ha hb
        subst ha; subst hb
        exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hvT_leaf).2) _
          ((strictReaches_iff_exists_arc_reaches hT_ot.isDAG).mp
            ⟨hr, fun h => setup.T.loopless hpv h.symm⟩).choose_spec.1
      · rw [hL_gw, hTin_eq, Finset.singleton_biUnion]
        ext ℓ
        rw [mem_subtree_leaves, Finset.mem_singleton]
        refine ⟨fun ⟨_, hvℓ⟩ => ?_,
          fun h => h.symm ▸ ⟨hvT_leaf, reaches_refl (mem_leaves.mp hvT_leaf).1⟩⟩
        by_contra hne
        obtain ⟨c, hvc, _⟩ := (strictReaches_iff_exists_arc_reaches hT_ot.isDAG).mp
          ⟨hvℓ, Ne.symm hne⟩
        exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hvT_leaf).2) c hvc
    have hFarcs : (forestBelow setup.T (setup.T.inArcs v)).arcs = {(p, v)} := by
      ext e
      rw [mem_forestBelow_arcs, Finset.mem_singleton]
      constructor
      · rintro ⟨heT, heS | ⟨a, haS, hae⟩⟩
        · rwa [hTin_eq, Finset.mem_singleton] at heS
        · exfalso
          rw [hTin_eq, Finset.mem_singleton] at haS
          subst haS
          by_cases hve : v = e.1
          · exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hvT_leaf).2) e.2 (hve ▸ heT)
          · obtain ⟨c, hvc, _⟩ := (strictReaches_iff_exists_arc_reaches hT_ot.isDAG).mp ⟨hae, hve⟩
            exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hvT_leaf).2) c hvc
      · rintro rfl
        exact ⟨hpv, Or.inl hpv_in⟩
    have hψ_arc : (ψ ⟨(p, v), hpv_in⟩).1 ∈ setup.N.arcs :=
      (mem_inArcs.mp (hψ_in ⟨(p, v), hpv_in⟩)).1
    have hψ_snd : (ψ ⟨(p, v), hpv_in⟩).1.2 = v :=
      (mem_inArcs.mp (hψ_in ⟨(p, v), hpv_in⟩)).2
    refine ⟨hsig, fun _ => DirPath.single hψ_arc, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro a b hab
      have ha : a.1 = (p, v) := Finset.mem_singleton.mp (hFarcs ▸ a.2)
      have hb : b.1 = (p, v) := Finset.mem_singleton.mp (hFarcs ▸ b.2)
      rw [ha, hb] at hab
      exact absurd hab.symm (setup.T.loopless hpv)
    · intro a b hne
      have ha : a.1 = (p, v) := Finset.mem_singleton.mp (hFarcs ▸ a.2)
      have hb : b.1 = (p, v) := Finset.mem_singleton.mp (hFarcs ▸ b.2)
      rw [ha, hb] at hne; exact absurd rfl hne
    · intro a b _ hne
      have ha : a.1 = (p, v) := Finset.mem_singleton.mp (hFarcs ▸ a.2)
      have hb : b.1 = (p, v) := Finset.mem_singleton.mp (hFarcs ▸ b.2)
      rw [ha, hb] at hne; exact absurd rfl hne
    · intro a _
      have ha : a.1 = (p, v) := Finset.mem_singleton.mp (hFarcs ▸ a.2)
      rw [ha]; exact hψ_snd
    · intro a _
      have ha : a = ⟨(p, v), hpv_in⟩ := Subtype.ext (Finset.mem_singleton.mp (hTin_eq ▸ a.2))
      exact congrArg (fun x => (ψ x).1) ha.symm

/-- **Lemma 3 (`lem:vsigleaf`, `main.tex:788-792`)**: For each leaf `v ∈ L(Γ)`, there is a unique
ordered pair `(S, ψ)` such that `[GW_v(Γ), S, ψ]` is a valid signature. -/
theorem existsUnique_validSignature_leaf (setup : BinNetSetup V) {v : V}
    (hv : v ∈ setup.Gamma.leaves) :
    ∃! p : Σ S : Finset (V × V), (S → gwSet setup.N setup.Gamma v),
      IsValidSignature setup.N setup.T (gwSet setup.N setup.Gamma v) p.1 p.2 := by
  classical
  have hΓ := setup.Gamma_canon.isTreeExtension
  have hΓ_leaves : setup.Gamma.leaves = setup.N.leaves := setup.Gamma_canon.leaves_eq
  have hvN_leaf : v ∈ setup.N.leaves := hΓ_leaves ▸ hv
  have hv_ne_rhoN : v ≠ setup.rhoN := by
    rintro rfl
    have h0 := (mem_leaves.mp hvN_leaf).2
    have hmem : (setup.rhoN, setup.NStar.root setup.NStar_net.isRooted) ∈ setup.N.arcs := by
      rw [BinNetSetup.N_eq_addRoot, addRoot_arcs]; exact Finset.mem_insert_self _ _
    exact (outDeg_eq_zero_iff.mp h0) _ hmem
  have hgw_eq : gwSet setup.N setup.Gamma v = setup.N.inArcs v := by
    ext ⟨a, b⟩
    simp only [mem_gwSet, mem_inArcs]
    constructor
    · rintro ⟨hab, _, hvb⟩
      refine ⟨hab, ?_⟩
      by_contra hne
      obtain ⟨c, hvc, _⟩ := (strictReaches_iff_exists_arc_reaches hΓ.isOutTree.isDAG).mp
        ⟨hvb, Ne.symm hne⟩
      exact (outDeg_eq_zero_iff.mp (mem_leaves.mp hv).2) c hvc
    · rintro ⟨hab, rfl⟩
      exact ⟨hab, hΓ.arc_strictReaches (a, b) hab, reaches_refl (mem_leaves.mp hv).1⟩
  have hNin1 : setup.N.inDeg v = 1 := by
    have hbin := setup.N_nonroot_binary (mem_leaves.mp hvN_leaf).1 hv_ne_rhoN
    have hout0 := (mem_leaves.mp hvN_leaf).2
    rcases hbin with ⟨h1, _ | _⟩ | ⟨_, h1'⟩ <;> omega
  have hgw_card1 : (gwSet setup.N setup.Gamma v).card = 1 := by
    rw [hgw_eq, card_inArcs_eq_inDeg, hNin1]
  obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hgw_card1
  have he₀_mem : e₀ ∈ gwSet setup.N setup.Gamma v := he₀_eq ▸ Finset.mem_singleton_self e₀
  refine ⟨⟨setup.T.inArcs v, fun _ => ⟨e₀, he₀_mem⟩⟩, ?_, ?_⟩
  · exact (isValidSignature_leaf_iff setup hv).mpr ⟨rfl, fun _ => hgw_eq ▸ he₀_mem⟩
  · rintro ⟨S, ψ⟩ hval
    obtain ⟨hS, _⟩ := (isValidSignature_leaf_iff setup hv).mp hval
    subst hS
    refine Sigma.ext rfl (heq_of_eq (funext fun a => Subtype.ext ?_))
    exact Finset.mem_singleton.mp (he₀_eq ▸ (ψ a).2)

end Lemma3

/-! ### Lemma 4 (`lem:vsigHW`, `main.tex:802-815`) -/

section Lemma4

variable {V : Type*} [DecidableEq V]

/-- **Lemma 4 (`lem:vsigHW`, `main.tex:802-815`)**: Let `v ∈ (V(Γ) \ {root(Γ)}) \ L(Γ)` have
children `V⁺_Γ(v) = {q₁, q₂}` (not necessarily distinct), and let `[HW_v(Γ), S, ψ]` be a signature.
With `Sᵢ = {(x, y) ∈ S | L(T_y) ⊆ L(Γ_{qᵢ})}`, `[HW_v(Γ), S, ψ]` is valid if and only if
`(a)` `S = S₁ ∪ S₂` and `(b)` `[GW_{qᵢ}(Γ), Sᵢ, ψ|_{Sᵢ}]` is a valid signature for `i ∈ {1, 2}`. -/
theorem isValidSignature_HW_iff (setup : BinNetSetup V) {v q₁ q₂ : V}
    (hv : v ∈ setup.Gamma.verts)
    (hne : v ≠ setup.Gamma.root setup.Gamma_canon.isTreeExtension.isOutTree.isRooted)
    (hnl : v ∉ setup.Gamma.leaves)
    (hch : setup.Gamma.outNeighbors v = {q₁, q₂})
    {S : Finset (V × V)} {ψ : S → hwSet setup.N setup.Gamma v}
    (hsig : IsSignature setup.N setup.T (hwSet setup.N setup.Gamma v) S ψ) :
    let S₁ := S.filter fun a => (setup.T.subtree a.2).leaves ⊆ (setup.Gamma.subtree q₁).leaves
    let S₂ := S.filter fun a => (setup.T.subtree a.2).leaves ⊆ (setup.Gamma.subtree q₂).leaves
    IsValidSignature setup.N setup.T (hwSet setup.N setup.Gamma v) S ψ ↔
      S = S₁ ∪ S₂ ∧
      (∃ h₁ : ∀ a : S₁, (ψ ⟨a.1, (Finset.mem_filter.mp a.2).1⟩).1 ∈
          gwSet setup.N setup.Gamma q₁,
        IsValidSignature setup.N setup.T (gwSet setup.N setup.Gamma q₁) S₁
          (fun a => ⟨(ψ ⟨a.1, (Finset.mem_filter.mp a.2).1⟩).1, h₁ a⟩)) ∧
      (∃ h₂ : ∀ a : S₂, (ψ ⟨a.1, (Finset.mem_filter.mp a.2).1⟩).1 ∈
          gwSet setup.N setup.Gamma q₂,
        IsValidSignature setup.N setup.T (gwSet setup.N setup.Gamma q₂) S₂
          (fun a => ⟨(ψ ⟨a.1, (Finset.mem_filter.mp a.2).1⟩).1, h₂ a⟩)) := by
  classical
  dsimp only
  set S₁ := S.filter fun a => (setup.T.subtree a.2).leaves ⊆ (setup.Gamma.subtree q₁).leaves
  set S₂ := S.filter fun a => (setup.T.subtree a.2).leaves ⊆ (setup.Gamma.subtree q₂).leaves
  obtain ⟨hΓ, hT_ot, hN_dag, hN_root, hΓ_leaves⟩ := setup_sig_props setup
  have hTL_NL : setup.T.leaves = setup.N.leaves := by
    rw [BinNetSetup.T_eq_addRoot, BinNetSetup.N_eq_addRoot,
        setup.TStar.addRoot_leaves setup.rhoT setup.rhoT_notMem setup.TStar_tree.isNetwork.isRooted,
        setup.NStar.addRoot_leaves setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted,
        setup.leaves_eq]
  have hvq₁ : (v, q₁) ∈ setup.Gamma.arcs := mem_outNeighbors.mp (by rw [hch]; simp)
  have hvq₂ : (v, q₂) ∈ setup.Gamma.arcs := mem_outNeighbors.mp (by rw [hch]; simp)
  have hq₁_ne : q₁ ≠ setup.Gamma.root hΓ.isOutTree.isRooted := fun hr =>
    (inDeg_eq_zero_iff.mp (setup.Gamma.inDeg_root hΓ.isOutTree.isRooted)) v (hr ▸ hvq₁)
  have hq₂_ne : q₂ ≠ setup.Gamma.root hΓ.isOutTree.isRooted := fun hr =>
    (inDeg_eq_zero_iff.mp (setup.Gamma.inDeg_root hΓ.isOutTree.isRooted)) v (hr ▸ hvq₂)
  have hhw_union : hwSet setup.N setup.Gamma v =
      gwSet setup.N setup.Gamma q₁ ∪ gwSet setup.N setup.Gamma q₂ := by
    rw [hΓ.hwSet_eq_biUnion_gwSet, hch]; simp
  have hL_q₁ : leavesReachableFrom setup.N (gwSet setup.N setup.Gamma q₁) =
      (setup.Gamma.subtree q₁).leaves :=
    hΓ.leavesReachableFrom_gwSet hN_dag hN_root hΓ_leaves (setup.Gamma.snd_mem_verts hvq₁) hq₁_ne
  have hL_q₂ : leavesReachableFrom setup.N (gwSet setup.N setup.Gamma q₂) =
      (setup.Gamma.subtree q₂).leaves :=
    hΓ.leavesReachableFrom_gwSet hN_dag hN_root hΓ_leaves (setup.Gamma.snd_mem_verts hvq₂) hq₂_ne
  have hL_hw : leavesReachableFrom setup.N (hwSet setup.N setup.Gamma v) =
      (setup.Gamma.subtree v).leaves :=
    (hΓ.leavesReachableFrom_hwSet hN_dag hN_root hΓ_leaves hv hne hnl).1
  obtain ⟨hS_sub, hS_anti, hS_L⟩ := (isTopArcSetFor_iff hT_ot).mp hsig.topArcSet
  constructor
  · -- Forward direction: `[HW_v(Γ), S, ψ]` valid ⇒ `S = S₁ ∪ S₂` and restrictions valid.
    intro hval
    obtain ⟨φ, hφ, hφ_fa⟩ := hval.exists_witness
    -- Every `a ∈ S` has `(ψ a).1 ∈ gwSet qᵢ` for some `i`, which forces `L(T_{a.2}) ⊆ L(Γ_{qᵢ})`.
    have hmem_of_gw : ∀ (q : V) (hvq : (v, q) ∈ setup.Gamma.arcs) (a : S),
        (ψ a).1 ∈ gwSet setup.N setup.Gamma q →
        (setup.T.subtree a.1.2).leaves ⊆ (setup.Gamma.subtree q).leaves := by
      intro q _ a haq ℓ hℓ
      have haF : a.1 ∈ (forestBelow setup.T S).arcs :=
        mem_forestBelow_arcs.mpr ⟨hS_sub a.2, Or.inl a.2⟩
      have hreach : setup.N.Reaches (φ ⟨a.1, haF⟩).firstArc.2 ℓ :=
        spe_topArc_reaches_leaf hT_ot hS_sub hφ a.2 hℓ
      rw [hφ_fa a haF] at hreach
      have hq_reach : setup.Gamma.Reaches q (ψ a).1.2 := (mem_gwSet.mp haq).2.2
      have hℓΓ : ℓ ∈ setup.Gamma.leaves := hΓ_leaves.symm ▸ hTL_NL ▸ (mem_subtree_leaves.mp hℓ).1
      exact mem_subtree_leaves.mpr ⟨hℓΓ, reaches_trans hq_reach (hΓ.reaches_of_reaches hreach)⟩
    have hS_eq : S = S₁ ∪ S₂ := by
      ext a
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
      refine ⟨fun ha => ?_, fun h => h.elim And.left And.left⟩
      have hψ : (ψ ⟨a, ha⟩).1 ∈ gwSet setup.N setup.Gamma q₁ ∪ gwSet setup.N setup.Gamma q₂ := by
        rw [← hhw_union]; exact (ψ ⟨a, ha⟩).2
      rcases Finset.mem_union.mp hψ with h1 | h2
      · exact Or.inl ⟨ha, hmem_of_gw q₁ hvq₁ ⟨a, ha⟩ h1⟩
      · exact Or.inr ⟨ha, hmem_of_gw q₂ hvq₂ ⟨a, ha⟩ h2⟩
    -- Helper to project validity to child `q ∈ {q₁, q₂}`.
    have hproj : ∀ (q q' : V), (v, q) ∈ setup.Gamma.arcs → (v, q') ∈ setup.Gamma.arcs →
        setup.Gamma.outNeighbors v = {q, q'} →
        (∀ a : S, (ψ a).1 ∈ gwSet setup.N setup.Gamma q ∨ (ψ a).1 ∈ gwSet setup.N setup.Gamma q') →
        let Sq := S.filter fun a => (setup.T.subtree a.2).leaves ⊆ (setup.Gamma.subtree q).leaves
        ∃ hq : ∀ a : Sq, (ψ ⟨a.1, (Finset.mem_filter.mp a.2).1⟩).1 ∈ gwSet setup.N setup.Gamma q,
          IsValidSignature setup.N setup.T (gwSet setup.N setup.Gamma q) Sq
            (fun a => ⟨(ψ ⟨a.1, (Finset.mem_filter.mp a.2).1⟩).1, hq a⟩) := by
      intro q q' hvq hvq' hch' hdisj_or
      dsimp only
      set Sq := S.filter fun a => (setup.T.subtree a.2).leaves ⊆ (setup.Gamma.subtree q).leaves
      have hq_ne : q ≠ setup.Gamma.root hΓ.isOutTree.isRooted := fun hr =>
        (inDeg_eq_zero_iff.mp (setup.Gamma.inDeg_root hΓ.isOutTree.isRooted)) v (hr ▸ hvq)
      have hLq : leavesReachableFrom setup.N (gwSet setup.N setup.Gamma q) =
          (setup.Gamma.subtree q).leaves :=
        hΓ.leavesReachableFrom_gwSet hN_dag hN_root hΓ_leaves (setup.Gamma.snd_mem_verts hvq) hq_ne
      have hψ_q : ∀ a : Sq, (ψ ⟨a.1, (Finset.mem_filter.mp a.2).1⟩).1 ∈
          gwSet setup.N setup.Gamma q := by
        intro a
        have haS := (Finset.mem_filter.mp a.2).1
        have ha_sub := (Finset.mem_filter.mp a.2).2
        rcases hdisj_or ⟨a.1, haS⟩ with h1 | h2
        · exact h1
        · by_cases hqq' : q = q'
          · exact hqq' ▸ h2
          · exfalso
            obtain ⟨ℓ, hℓ⟩ := hT_ot.isDAG.subtree_leaves_nonempty
              (setup.T.snd_mem_verts (hS_sub haS))
            have hℓq : ℓ ∈ (setup.Gamma.subtree q).leaves := ha_sub hℓ
            have hℓq' : ℓ ∈ (setup.Gamma.subtree q').leaves :=
              hmem_of_gw q' hvq' ⟨a.1, haS⟩ h2 hℓ
            exact hΓ.isOutTree.disjoint_reaches_of_ne_children hvq hvq' hqq'
              (mem_subtree_leaves.mp hℓq).2 (mem_subtree_leaves.mp hℓq').2
      refine ⟨hψ_q, ⟨?_, ?_⟩, ?_⟩
      · intro e he; exact (mem_gwSet.mp he).1
      · refine (isTopArcSetFor_iff hT_ot).mpr ⟨(Finset.filter_subset _ _).trans hS_sub,
          fun a ha b hb => hS_anti a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1, ?_⟩
        rw [hLq]
        ext ℓ
        rw [Finset.mem_biUnion]
        constructor
        · rintro ⟨a, ha, hℓa⟩; exact (Finset.mem_filter.mp ha).2 hℓa
        · intro hℓq
          have hℓv : ℓ ∈ (setup.Gamma.subtree v).leaves := mem_subtree_leaves.mpr
            ⟨(mem_subtree_leaves.mp hℓq).1,
              reaches_trans (reaches_of_arc hvq) (mem_subtree_leaves.mp hℓq).2⟩
          rw [← hL_hw, ← hS_L, Finset.mem_biUnion] at hℓv
          obtain ⟨a, haS, hℓa⟩ := hℓv
          refine ⟨a, Finset.mem_filter.mpr ⟨haS, ?_⟩, hℓa⟩
          rcases hdisj_or ⟨a, haS⟩ with h1 | h2
          · exact hmem_of_gw q hvq ⟨a, haS⟩ h1
          · by_cases hqq' : q = q'
            · exact hqq' ▸ hmem_of_gw q' hvq' ⟨a, haS⟩ h2
            · exfalso
              have hℓq' := hmem_of_gw q' hvq' ⟨a, haS⟩ h2 hℓa
              exact hΓ.isOutTree.disjoint_reaches_of_ne_children hvq hvq' hqq'
                (mem_subtree_leaves.mp hℓq).2 (mem_subtree_leaves.mp hℓq').2
      · -- Restrict `φ` to `forestBelow T Sq`!
        have hsub_F : (forestBelow setup.T Sq).arcs ⊆ (forestBelow setup.T S).arcs := by
          intro e he
          obtain ⟨heT, heSq | ⟨a, haSq, hae⟩⟩ := mem_forestBelow_arcs.mp he
          · exact mem_forestBelow_arcs.mpr ⟨heT, Or.inl (Finset.mem_filter.mp heSq).1⟩
          · exact mem_forestBelow_arcs.mpr ⟨heT, Or.inr ⟨a, (Finset.mem_filter.mp haSq).1, hae⟩⟩
        refine ⟨fun a => φ ⟨a.1, hsub_F a.2⟩,
          ⟨fun a b hab => hφ.last_eq_first ⟨a.1, hsub_F a.2⟩ ⟨b.1, hsub_F b.2⟩ hab,
           fun a b hne => hφ.arcDisjoint ⟨a.1, hsub_F a.2⟩ ⟨b.1, hsub_F b.2⟩ hne,
           fun a b h1 h2 => hφ.eventuallyArcDisjoint ⟨a.1, hsub_F a.2⟩ ⟨b.1, hsub_F b.2⟩ h1 h2,
           fun a hℓ => hφ.leaf_last ⟨a.1, hsub_F a.2⟩ hℓ⟩,
          fun a ha => hφ_fa ⟨a.1, (Finset.mem_filter.mp a.2).1⟩ (hsub_F ha)⟩
    refine ⟨hS_eq, ?_, ?_⟩
    · exact hproj q₁ q₂ hvq₁ hvq₂ hch fun a => Finset.mem_union.mp (hhw_union ▸ (ψ a).2)
    · exact hproj q₂ q₁ hvq₂ hvq₁ (by rw [hch, Finset.pair_comm]) fun a =>
        (Finset.mem_union.mp (hhw_union ▸ (ψ a).2)).symm
  · -- Backward direction: `S = S₁ ∪ S₂` and valid restrictions ⇒ `[HW_v(Γ), S, ψ]` valid.
    rintro ⟨hS_eq, ⟨h₁, hval₁⟩, ⟨h₂, hval₂⟩⟩
    by_cases hqeq : q₁ = q₂
    · subst hqeq
      have hS₁_eq : S₁ = S := by rw [hS_eq, Finset.union_idempotent]
      obtain ⟨φ₁, hφ₁, hφ₁_fa⟩ := hval₁.exists_witness
      have hF_eq : (forestBelow setup.T S).arcs = (forestBelow setup.T S₁).arcs :=
        congrArg (fun X => (forestBelow setup.T X).arcs) hS₁_eq.symm
      refine ⟨hsig, fun a => φ₁ ⟨a.1, hF_eq ▸ a.2⟩,
        ⟨fun a b hab => hφ₁.last_eq_first _ _ hab,
         fun a b hne => hφ₁.arcDisjoint _ _ hne,
         fun a b h1 h2 => hφ₁.eventuallyArcDisjoint _ _ h1 h2,
         fun a hℓ => hφ₁.leaf_last _ hℓ⟩,
        fun a ha => ?_⟩
      have ha1 : a.1 ∈ S₁ := by rw [hS₁_eq]; exact a.2
      exact hφ₁_fa ⟨a.1, ha1⟩ (hF_eq ▸ ha)
    · -- Distinct children `q₁ ≠ q₂`: `S₁`, `S₂` (and their forests `F₁`, `F₂`) are disjoint,
      -- and every arc used by `φᵢ` has head inside `Γ_{qᵢ}`, so `φ₁ ⊎ φ₂` is an SPE!
      obtain ⟨φ₁, hφ₁, hφ₁_fa⟩ := hval₁.exists_witness
      obtain ⟨φ₂, hφ₂, hφ₂_fa⟩ := hval₂.exists_witness
      have hF₁_sub : (forestBelow setup.T S₁).arcs ⊆ (forestBelow setup.T S).arcs := by
        intro e he
        obtain ⟨heT, h1 | ⟨a, ha, hae⟩⟩ := mem_forestBelow_arcs.mp he
        · exact mem_forestBelow_arcs.mpr ⟨heT, Or.inl (Finset.mem_filter.mp h1).1⟩
        · exact mem_forestBelow_arcs.mpr ⟨heT, Or.inr ⟨a, (Finset.mem_filter.mp ha).1, hae⟩⟩
      have hF₂_sub : (forestBelow setup.T S₂).arcs ⊆ (forestBelow setup.T S).arcs := by
        intro e he
        obtain ⟨heT, h1 | ⟨a, ha, hae⟩⟩ := mem_forestBelow_arcs.mp he
        · exact mem_forestBelow_arcs.mpr ⟨heT, Or.inl (Finset.mem_filter.mp h1).1⟩
        · exact mem_forestBelow_arcs.mpr ⟨heT, Or.inr ⟨a, (Finset.mem_filter.mp ha).1, hae⟩⟩
      have hF_cover : ∀ e ∈ (forestBelow setup.T S).arcs,
          e ∈ (forestBelow setup.T S₁).arcs ∨ e ∈ (forestBelow setup.T S₂).arcs := by
        intro e he
        obtain ⟨heT, h1 | ⟨a, ha, hae⟩⟩ := mem_forestBelow_arcs.mp he
        · rw [hS_eq, Finset.mem_union] at h1
          exact h1.imp (fun h => mem_forestBelow_arcs.mpr ⟨heT, Or.inl h⟩)
            (fun h => mem_forestBelow_arcs.mpr ⟨heT, Or.inl h⟩)
        · rw [hS_eq, Finset.mem_union] at ha
          exact ha.imp (fun h => mem_forestBelow_arcs.mpr ⟨heT, Or.inr ⟨a, h, hae⟩⟩)
            (fun h => mem_forestBelow_arcs.mpr ⟨heT, Or.inr ⟨a, h, hae⟩⟩)
      have hF_disj : Disjoint (forestBelow setup.T S₁).arcs (forestBelow setup.T S₂).arcs := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        have heT := (mem_forestBelow_arcs.mp he1).1
        obtain ⟨ℓ, hℓ⟩ := hT_ot.isDAG.subtree_leaves_nonempty (setup.T.snd_mem_verts heT)
        have hℓ_in : ∀ (q : V) (Sq : Finset (V × V)),
            (∀ a ∈ Sq, (setup.T.subtree a.2).leaves ⊆ (setup.Gamma.subtree q).leaves) →
            e ∈ (forestBelow setup.T Sq).arcs → ℓ ∈ (setup.Gamma.subtree q).leaves := by
          intro q Sq hsub heq
          obtain ⟨_, h1 | ⟨a, ha, hae⟩⟩ := mem_forestBelow_arcs.mp heq
          · exact hsub e h1 hℓ
          · exact hsub a ha (mem_subtree_leaves.mpr ⟨(mem_subtree_leaves.mp hℓ).1,
              reaches_trans hae (reaches_trans (reaches_of_arc heT) (mem_subtree_leaves.mp hℓ).2)⟩)
        have h1 := hℓ_in q₁ S₁ (fun a ha => (Finset.mem_filter.mp ha).2) he1
        have h2 := hℓ_in q₂ S₂ (fun a ha => (Finset.mem_filter.mp ha).2) he2
        exact hΓ.isOutTree.disjoint_reaches_of_ne_children hvq₁ hvq₂ hqeq
          (mem_subtree_leaves.mp h1).2 (mem_subtree_leaves.mp h2).2
      -- Every arc in `φ₁(a)` has head in `Γ_{q₁}`, and every arc in `φ₂(b)` has head in `Γ_{q₂}`.
      have hφ_in_sub : ∀ (q : V) (Sq : Finset (V × V)) (hSq : Sq ⊆ setup.T.arcs)
          (ψq : Sq → gwSet setup.N setup.Gamma q)
          (φq : (forestBelow setup.T Sq).arcs → DirPath setup.N),
          IsSoftPseudoEmbedding setup.N setup.T (forestBelow setup.T Sq) φq →
          (∀ (a : Sq) (ha : a.1 ∈ (forestBelow setup.T Sq).arcs),
            (φq ⟨a.1, ha⟩).firstArc = (ψq a).1) →
          ∀ (a : (forestBelow setup.T Sq).arcs), ∀ e ∈ (φq a).arcSet,
            setup.Gamma.Reaches q e.2 := by
        intro q Sq hSq ψq φq hφq hfa a e he
        obtain ⟨_, haSq | ⟨a₀, ha₀, ha₀a⟩⟩ := mem_forestBelow_arcs.mp a.2
        · have h1 := (spe_reaches_from_topArc hSq hφq haSq a (Or.inl rfl)).2.1 e he
          rw [hfa ⟨a.1, haSq⟩] at h1
          exact reaches_trans (mem_gwSet.mp (ψq ⟨a.1, haSq⟩).2).2.2 (hΓ.reaches_of_reaches h1)
        · have h1 := (spe_reaches_from_topArc hSq hφq ha₀ a (Or.inr ha₀a)).2.1 e he
          rw [hfa ⟨a₀, ha₀⟩] at h1
          exact reaches_trans (mem_gwSet.mp (ψq ⟨a₀, ha₀⟩).2).2.2 (hΓ.reaches_of_reaches h1)
      have hcross_disj : ∀ (a : (forestBelow setup.T S₁).arcs)
          (b : (forestBelow setup.T S₂).arcs), ArcDisjoint (φ₁ a) (φ₂ b) := by
        intro a b
        rw [arcDisjoint_iff_disjoint, Finset.disjoint_left]
        intro e he1 he2
        have h1 := hφ_in_sub q₁ S₁ ((Finset.filter_subset _ _).trans hS_sub) _ φ₁ hφ₁ hφ₁_fa a e he1
        have h2 := hφ_in_sub q₂ S₂ ((Finset.filter_subset _ _).trans hS_sub) _ φ₂ hφ₂ hφ₂_fa b e he2
        exact hΓ.isOutTree.disjoint_reaches_of_ne_children hvq₁ hvq₂ hqeq h1 h2
      have hevd_of_disj : ∀ {P Q : DirPath setup.N}, ArcDisjoint P Q →
          EventuallyArcDisjoint P Q := by
        intro P Q hd
        refine EventuallyArcDisjointList.disjoint P.two_le_length Q.two_le_length ?_ hd
        intro heq
        have hfa_in : P.firstArc ∈ P.arcSet := P.firstArc_mem_arcSet
        have hfa_in' : P.firstArc ∈ Q.arcSet := by
          rw [DirPath.arcSet_eq_toFinset, DirPath.arcList_eq_zip_tail] at hfa_in ⊢
          rwa [← heq]
        exact Finset.disjoint_left.mp hd hfa_in hfa_in'
      let φ : (forestBelow setup.T S).arcs → DirPath setup.N := fun a =>
        if h1 : a.1 ∈ (forestBelow setup.T S₁).arcs then φ₁ ⟨a.1, h1⟩
        else φ₂ ⟨a.1, (hF_cover a.1 a.2).resolve_left h1⟩
      refine ⟨hsig, φ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · -- (SPE1)
        intro a b hab
        by_cases ha1 : a.1 ∈ (forestBelow setup.T S₁).arcs
        · have hb1 : b.1 ∈ (forestBelow setup.T S₁).arcs :=
            (forestBelow_isDownwardClosedSubforest S₁).downward_closed a.1 ha1 b.1
              (mem_forestBelow_arcs.mp b.2).1
              (hab ▸ reaches_refl (setup.T.snd_mem_verts (mem_forestBelow_arcs.mp a.2).1))
          simp only [φ, ha1, hb1, ↓reduceDIte]
          exact hφ₁.last_eq_first ⟨a.1, ha1⟩ ⟨b.1, hb1⟩ hab
        · have ha2 : a.1 ∈ (forestBelow setup.T S₂).arcs := (hF_cover a.1 a.2).resolve_left ha1
          have hb2 : b.1 ∈ (forestBelow setup.T S₂).arcs :=
            (forestBelow_isDownwardClosedSubforest S₂).downward_closed a.1 ha2 b.1
              (mem_forestBelow_arcs.mp b.2).1
              (hab ▸ reaches_refl (setup.T.snd_mem_verts (mem_forestBelow_arcs.mp a.2).1))
          have hb1 : b.1 ∉ (forestBelow setup.T S₁).arcs :=
            fun h => Finset.disjoint_left.mp hF_disj h hb2
          simp only [φ, ha1, hb1, ↓reduceDIte]
          exact hφ₂.last_eq_first ⟨a.1, ha2⟩ ⟨b.1, hb2⟩ hab
      · -- (SPE2)
        intro a b hne
        by_cases ha1 : a.1 ∈ (forestBelow setup.T S₁).arcs <;>
          by_cases hb1 : b.1 ∈ (forestBelow setup.T S₁).arcs
        · simp only [φ, ha1, hb1, ↓reduceDIte]
          exact hφ₁.arcDisjoint ⟨a.1, ha1⟩ ⟨b.1, hb1⟩ hne
        · simp only [φ, ha1, hb1, ↓reduceDIte]
          exact hcross_disj ⟨a.1, ha1⟩ ⟨b.1, (hF_cover b.1 b.2).resolve_left hb1⟩
        · simp only [φ, ha1, hb1, ↓reduceDIte]
          exact (hcross_disj ⟨b.1, hb1⟩ ⟨a.1, (hF_cover a.1 a.2).resolve_left ha1⟩).symm
        · simp only [φ, ha1, hb1, ↓reduceDIte]
          exact hφ₂.arcDisjoint ⟨a.1, (hF_cover a.1 a.2).resolve_left ha1⟩
            ⟨b.1, (hF_cover b.1 b.2).resolve_left hb1⟩ hne
      · -- (SPE3)
        intro a b h1 h2
        by_cases ha1 : a.1 ∈ (forestBelow setup.T S₁).arcs <;>
          by_cases hb1 : b.1 ∈ (forestBelow setup.T S₁).arcs
        · simp only [φ, ha1, hb1, ↓reduceDIte]
          exact hφ₁.eventuallyArcDisjoint ⟨a.1, ha1⟩ ⟨b.1, hb1⟩ h1 h2
        · simp only [φ, ha1, hb1, ↓reduceDIte]
          exact hevd_of_disj (hcross_disj ⟨a.1, ha1⟩ ⟨b.1, (hF_cover b.1 b.2).resolve_left hb1⟩)
        · simp only [φ, ha1, hb1, ↓reduceDIte]
          exact hevd_of_disj
            (hcross_disj ⟨b.1, hb1⟩ ⟨a.1, (hF_cover a.1 a.2).resolve_left ha1⟩).symm
        · simp only [φ, ha1, hb1, ↓reduceDIte]
          exact hφ₂.eventuallyArcDisjoint ⟨a.1, (hF_cover a.1 a.2).resolve_left ha1⟩
            ⟨b.1, (hF_cover b.1 b.2).resolve_left hb1⟩ h1 h2
      · -- (SPE4)
        intro a hℓ
        by_cases ha1 : a.1 ∈ (forestBelow setup.T S₁).arcs
        · simp only [φ, ha1, ↓reduceDIte]; exact hφ₁.leaf_last ⟨a.1, ha1⟩ hℓ
        · simp only [φ, ha1, ↓reduceDIte]; exact hφ₂.leaf_last _ hℓ
      · -- First arcs on `S`
        intro a ha
        by_cases ha1 : a.1 ∈ (forestBelow setup.T S₁).arcs
        · simp only [φ, ha1, ↓reduceDIte]
          have haS₁ : a.1 ∈ S₁ := by
            have haU : a.1 ∈ S₁ ∪ S₂ := hS_eq ▸ a.2
            rcases Finset.mem_union.mp haU with h | h
            · exact h
            · exfalso
              have ha2 : a.1 ∈ (forestBelow setup.T S₂).arcs :=
                mem_forestBelow_arcs.mpr ⟨hS_sub a.2, Or.inl h⟩
              exact Finset.disjoint_left.mp hF_disj ha1 ha2
          exact hφ₁_fa ⟨a.1, haS₁⟩ ha1
        · simp only [φ, ha1, ↓reduceDIte]
          have haS₂ : a.1 ∈ S₂ := by
            have haU : a.1 ∈ S₁ ∪ S₂ := hS_eq ▸ a.2
            rcases Finset.mem_union.mp haU with h | h
            · exact absurd (mem_forestBelow_arcs.mpr ⟨hS_sub a.2, Or.inl h⟩) ha1
            · exact h
          exact hφ₂_fa ⟨a.1, haS₂⟩ ((hF_cover a.1 ha).resolve_left ha1)

end Lemma4

/-! ### Lemma 5 (`lem:vsigGW`, `main.tex:891-921`) -/


/-! ### Lemma 6 (`lem:vsigtoparc`, `main.tex:926-934`) -/

section Lemma6

variable {V : Type*} [DecidableEq V]

/-- **Lemma 6 (`lem:vsigtoparc`, `main.tex:926-934`)**: Let `v` be the unique child of `ρ_N` in `N`
(i.e. `root(N*)`), and let `a = (ρ_T, root(T*))` be the top arc of `T`. Then `N*` softly displays
`T*` if and only if there exists a valid signature of the form `[GW_v(Γ), {a}, ψ]`. -/
theorem softlyDisplays_iff_exists_validSignature_topArc (setup : BinNetSetup V) :
    let v := setup.NStar.root setup.NStar_net.isRooted
    let a := (setup.rhoT, setup.TStar.root setup.TStar_tree.isNetwork.isRooted)
    SoftlyDisplays setup.NStar setup.TStar ↔
      ∃ ψ : ({a} : Finset (V × V)) → gwSet setup.N setup.Gamma v,
        IsValidSignature setup.N setup.T (gwSet setup.N setup.Gamma v) {a} ψ := by
  classical
  dsimp only
  set v := setup.NStar.root setup.NStar_net.isRooted
  set a := (setup.rhoT, setup.TStar.root setup.TStar_tree.isNetwork.isRooted)
  obtain ⟨hΓ, hT_ot, hN_dag, hN_root, hΓ_leaves⟩ := setup_sig_props setup
  have hT_leaves : setup.T.leaves = setup.TStar.leaves :=
    setup.TStar.addRoot_leaves setup.rhoT setup.rhoT_notMem setup.TStar_tree.isNetwork.isRooted
  have hN_leaves : setup.N.leaves = setup.NStar.leaves :=
    setup.NStar.addRoot_leaves setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted
  have hT_root_eq : setup.T.root hT_ot.isRooted = setup.rhoT :=
    setup.TStar.addRoot_root_eq setup.rhoT setup.rhoT_notMem setup.TStar_tree.isNetwork.isRooted
  have hN_root_eq : setup.N.root hN_root = setup.rhoN :=
    setup.NStar.addRoot_root_eq setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted
  have ha_mem : a ∈ setup.T.arcs := by
    rw [BinNetSetup.T_eq_addRoot, addRoot_arcs]; exact Finset.mem_insert_self _ _
  have hρv_mem : (setup.rhoN, v) ∈ setup.N.arcs := by
    rw [BinNetSetup.N_eq_addRoot, addRoot_arcs]; exact Finset.mem_insert_self _ _
  have hv_mem_Γ : v ∈ setup.Gamma.verts :=
    hΓ.verts_eq.symm ▸ setup.N.snd_mem_verts hρv_mem
  have hρv_gw : (setup.rhoN, v) ∈ gwSet setup.N setup.Gamma v :=
    mem_gwSet.mpr ⟨hρv_mem, hΓ.arc_strictReaches (setup.rhoN, v) hρv_mem, reaches_refl hv_mem_Γ⟩
  have hforest_eq : (forestBelow setup.T {a}).arcs = setup.T.arcs := by
    ext e
    rw [mem_forestBelow_arcs]
    refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
    by_cases hea : e = a
    · exact Or.inl (Finset.mem_singleton.mpr hea)
    · right
      refine ⟨a, Finset.mem_singleton_self a, ?_⟩
      have he1_ne : e.1 ≠ setup.rhoT := by
        intro h1
        have he' := he
        simp only [BinNetSetup.T_eq_addRoot, addRoot_arcs, Finset.mem_insert] at he'
        rcases he' with h | h
        · exact hea h
        · exact setup.rhoT_notMem (h1 ▸ setup.TStar.fst_mem_verts h)
      have hr := hT_ot.isDAG.root_reaches hT_ot.isRooted (setup.T.fst_mem_verts he)
      rw [hT_root_eq] at hr
      obtain ⟨c, hrc, hce⟩ :=
        (strictReaches_iff_exists_arc_reaches hT_ot.isDAG).mp ⟨hr, he1_ne.symm⟩
      simp only [BinNetSetup.T_eq_addRoot, addRoot_arcs, Finset.mem_insert] at hrc
      rcases hrc with h | h
      · exact congrArg Prod.snd h ▸ hce
      · exact absurd (setup.TStar.fst_mem_verts h) setup.rhoT_notMem
  have hL_gw : leavesReachableFrom setup.N (gwSet setup.N setup.Gamma v) = setup.N.leaves := by
    ext ℓ
    rw [mem_leavesReachableFrom]
    refine ⟨And.left, fun hℓ => ⟨hℓ, (setup.rhoN, v), hρv_gw, ?_⟩⟩
    have hℓ_NStar : ℓ ∈ setup.NStar.leaves := hN_leaves ▸ hℓ
    have hsub_N : setup.NStar.IsSubdigraph setup.N :=
      ⟨by rw [BinNetSetup.N_eq_addRoot, addRoot_verts]; exact Finset.subset_insert _ _,
       by rw [BinNetSetup.N_eq_addRoot, addRoot_arcs]; exact Finset.subset_insert _ _⟩
    exact hsub_N.reaches (setup.NStar_net.isDAG.root_reaches setup.NStar_net.isRooted
      (mem_leaves.mp hℓ_NStar).1)
  constructor
  · intro hsd
    obtain ⟨φ, hφ, hφ_start⟩ := exists_softPseudoEmbedding_from_rhoN_of_softlyDisplays setup hsd
    have hfa_a : (φ ⟨a, ha_mem⟩).firstArc = (setup.rhoN, v) := hφ_start ha_mem
    refine ⟨fun _ => ⟨(setup.rhoN, v), hρv_gw⟩, ⟨⟨fun e he => (mem_gwSet.mp he).1, ?_⟩,
      fun e => φ ⟨e.1, hforest_eq ▸ e.2⟩,
      ⟨fun e1 e2 h => hφ.last_eq_first _ _ h,
       fun e1 e2 h => hφ.arcDisjoint _ _ h,
       fun e1 e2 h1 h2 => hφ.eventuallyArcDisjoint _ _ h1 h2,
       fun e h => hφ.leaf_last _ h⟩,
      fun e he => ?_⟩⟩
    · refine (isTopArcSetFor_iff hT_ot).mpr ⟨Finset.singleton_subset_iff.mpr ha_mem, ?_, ?_⟩
      · intro e1 he1 e2 he2 hr
        rw [Finset.mem_singleton.mp he1, Finset.mem_singleton.mp he2] at hr
        have hr' : setup.T.Reaches setup.rhoT a.2 := reaches_of_arc ha_mem
        exact setup.rhoT_notMem (hT_ot.isDAG.antisymm_reaches hr' hr ▸
          setup.TStar.root_mem_verts setup.TStar_tree.isNetwork.isRooted)
      · rw [Finset.singleton_biUnion, hL_gw]
        ext ℓ
        rw [mem_subtree_leaves, hT_leaves, hN_leaves, setup.leaves_eq]
        refine ⟨And.left, fun hℓ => ⟨hℓ, ?_⟩⟩
        have hsub_T : setup.TStar.IsSubdigraph setup.T :=
          ⟨by rw [BinNetSetup.T_eq_addRoot, addRoot_verts]; exact Finset.subset_insert _ _,
           by rw [BinNetSetup.T_eq_addRoot, addRoot_arcs]; exact Finset.subset_insert _ _⟩
        exact hsub_T.reaches (setup.TStar_tree.isNetwork.isDAG.root_reaches
          setup.TStar_tree.isNetwork.isRooted (mem_leaves.mp (setup.leaves_eq.symm ▸ hℓ)).1)
    · have heq : e.1 = a := Finset.mem_singleton.mp e.2
      have : (⟨e.1, hforest_eq ▸ he⟩ : setup.T.arcs) = ⟨a, ha_mem⟩ := Subtype.ext heq
      exact (congrArg (fun x => (φ x).firstArc) this).trans hfa_a
  · rintro ⟨ψ, hval⟩
    obtain ⟨φ, hφ, _⟩ := hval.exists_witness
    exact (softlyDisplays_iff_exists_softPseudoEmbedding setup).mpr
      ⟨fun e => φ ⟨e.1, hforest_eq.symm ▸ e.2⟩,
       ⟨fun e1 e2 h => hφ.last_eq_first _ _ h,
        fun e1 e2 h => hφ.arcDisjoint _ _ h,
        fun e1 e2 h1 h2 => hφ.eventuallyArcDisjoint _ _ h1 h2,
        fun e h => hφ.leaf_last _ h⟩⟩

end Lemma6


end Papers.arxiv_2511_20771

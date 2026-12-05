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

public import Papers.arxiv_2511_20771.Theorem1

/-!
# Concrete Non-Degenerate Witnesses (Figure 1 and Non-Binary Networks)

This module supplies unconditional, non-degenerate joint-hypothesis witnesses for the main
definitions and theorems of `arXiv:2511.20771`:

* **Figure 1 (`fig:exampleABCD`, `main.tex:269-338`)**:
  - `fig1Net`: 4-leaf binary phylogenetic network `N` with one reticulation `r = 8` (`¬ N.IsTree`).
  - `fig1TreeB`: 4-leaf binary tree `T_B` firmly displayed by `fig1Net`.
  - `fig1TreeD`: 4-leaf non-binary tree `T_D` (`maxOutDeg = 3`) with
    `SoftlyDisplays fig1Net fig1TreeD`
    and `¬ FirmlyDisplays fig1Net fig1TreeD`.
  - `fig1BinNetSetup` / `fig1BinNetInstance`: concrete `BinNetSetup ℕ` and
    `BinNetSoftTreeContainment` witness (Assumption 1, Proposition 1, Algorithm 1).
* **Non-binary network witness (`nonBinNet`, `nonBinSTCInstance`)**:
  - 4-leaf phylogenetic network with both an out-degree-3 vertex and a reticulation
    (`maxOutDeg = 3`, `¬ IsBinary`, `¬ IsTree`), its tree extension `nonBinTreeExt`, and membership
    in `SoftTreeContainment` (Problem 1, Theorem 1).
-/

public section

namespace Papers.arxiv_2511_20771

open Cslib.Complexity FinDigraph

/-! ### Figure 1 (`fig:exampleABCD`, `main.tex:269-338`) -/

/-- Encoded Figure 1(A) binary phylogenetic network `N` with leaves `{1, 2, 3, 4}` (`a, b, c, d`),
root `0`, tree vertices `5, 6, 7`, and reticulation `r = 8`. -/
@[expose] def fig1NetGraph : Graph :=
  { vertices := [0, 5, 6, 7, 8, 1, 2, 3, 4]
    edges := [(0, 5), (0, 7), (5, 6), (5, 8), (6, 1), (6, 2), (7, 8), (7, 4), (8, 3)] }

/-- Figure 1(A) binary phylogenetic network `N` as a `FinDigraph ℕ`. -/
@[expose] def fig1Net : FinDigraph ℕ :=
  graphToFinDigraph fig1NetGraph

/-- Encoded Figure 1(B) binary tree `T_B` on leaves `{1, 2, 3, 4}`. -/
@[expose] def fig1TreeBGraph : Graph :=
  { vertices := [0, 5, 6, 1, 2, 3, 4]
    edges := [(0, 5), (0, 4), (5, 6), (5, 3), (6, 1), (6, 2)] }

/-- Figure 1(B) binary tree `T_B` as a `FinDigraph ℕ`. -/
@[expose] def fig1TreeB : FinDigraph ℕ :=
  graphToFinDigraph fig1TreeBGraph

/-- Encoded Figure 1(D) non-binary tree `T_D` on leaves `{1, 2, 3, 4}` with polytomy `z = 5`
of out-degree `3`. -/
@[expose] def fig1TreeDGraph : Graph :=
  { vertices := [0, 5, 1, 2, 3, 4]
    edges := [(0, 5), (0, 4), (5, 1), (5, 2), (5, 3)] }

/-- Figure 1(D) non-binary tree `T_D` as a `FinDigraph ℕ`. -/
@[expose] def fig1TreeD : FinDigraph ℕ :=
  graphToFinDigraph fig1TreeDGraph

/-- Canonical tree extension `Γ` of `fig1Net.addRoot 9`. -/
@[expose] def fig1GammaGraph : Graph :=
  { vertices := [9, 0, 5, 6, 7, 8, 1, 2, 3, 4]
    edges := [(9, 0), (0, 5), (5, 6), (5, 7), (6, 1), (6, 2), (7, 8), (7, 4), (8, 3)] }

/-- Encoded Figure 1 `BinNetInstance` (`N + 9`, `T_D + 10`, `Γ`). -/
@[expose] def fig1BinNetInstance : BinNetInstance :=
  { net := addRootGraph fig1NetGraph 9
    tree := addRootGraph fig1TreeDGraph 10
    treeExt := fig1GammaGraph }

theorem fig1Net_valid : IsValidDigraph fig1NetGraph :=
  (isValidDigraphBool_eq_true_iff fig1NetGraph).mp (by decide)

theorem fig1TreeB_valid : IsValidDigraph fig1TreeBGraph :=
  (isValidDigraphBool_eq_true_iff fig1TreeBGraph).mp (by decide)

theorem fig1TreeD_valid : IsValidDigraph fig1TreeDGraph :=
  (isValidDigraphBool_eq_true_iff fig1TreeDGraph).mp (by decide)

theorem fig1Gamma_valid : IsValidDigraph fig1GammaGraph :=
  (isValidDigraphBool_eq_true_iff fig1GammaGraph).mp (by decide)

theorem fig1Net_isNetwork : fig1Net.IsNetwork :=
  (isNetworkBool_eq_true_iff fig1NetGraph).mp (by decide)

theorem fig1Net_isBinary : fig1Net.IsBinary :=
  (isBinaryBool_eq_true_iff fig1NetGraph).mp (by decide)

theorem fig1Net_not_isTree : ¬ fig1Net.IsTree := by
  intro h
  have h1 : isTreeBool fig1NetGraph = true := (isTreeBool_eq_true_iff fig1NetGraph).mpr h
  revert h1; decide

theorem fig1TreeB_isTree : fig1TreeB.IsTree :=
  (isTreeBool_eq_true_iff fig1TreeBGraph).mp (by decide)

theorem fig1TreeB_isBinary : fig1TreeB.IsBinary :=
  (isBinaryBool_eq_true_iff fig1TreeBGraph).mp (by decide)

theorem fig1TreeD_isTree : fig1TreeD.IsTree :=
  (isTreeBool_eq_true_iff fig1TreeDGraph).mp (by decide)

theorem fig1TreeD_maxOutDeg : fig1TreeD.maxOutDeg = 3 := by
  unfold fig1TreeD; rw [← maxOutDegList_eq_maxOutDeg fig1TreeDGraph]; decide

theorem fig1TreeD_not_isBinary : ¬ fig1TreeD.IsBinary := by
  intro h; have := h.maxOutDeg_le; rw [fig1TreeD_maxOutDeg] at this; omega

/-- Figure 1(B) is a binary resolution of Figure 1(D) via a single out-splitting at `z = 5`. -/
theorem fig1_isBinaryResolution : IsBinaryResolution fig1TreeB fig1TreeD := by
  refine ⟨fig1TreeD, ⟨.refl, ?_⟩,
    ⟨Relation.ReflTransGen.single ?_, fig1TreeB_isBinary.maxOutDeg_le⟩⟩
  · refine Finset.sup_le fun v hv => ?_
    have hall : ∀ w ∈ fig1TreeDGraph.vertices, (inNeighborsList fig1TreeDGraph w).length ≤ 2 := by
      decide
    unfold fig1TreeD
    rw [← length_inNeighborsList fig1TreeDGraph v]
    exact hall v (mem_graphToFinDigraph_verts.mp hv)
  · refine ⟨5, 1, 2, 6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · unfold fig1TreeD; rw [← length_outNeighborsList fig1TreeDGraph 5]; decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

/-- Figure 1(A) firmly displays Figure 1(B) (subdividing `(0, 4)` by `7` and `(5, 3)` by `8`). -/
theorem fig1_firmlyDisplays_B : FirmlyDisplays fig1Net fig1TreeB := by
  let midGraph : Graph :=
    { vertices := [7, 0, 5, 6, 1, 2, 3, 4]
      edges := [(0, 7), (7, 4), (0, 5), (5, 6), (5, 3), (6, 1), (6, 2)] }
  let subGraph : Graph :=
    { vertices := [8, 7, 0, 5, 6, 1, 2, 3, 4]
      edges := [(5, 8), (8, 3), (0, 7), (7, 4), (0, 5), (5, 6), (6, 1), (6, 2)] }
  let mid := graphToFinDigraph midGraph
  let sub := graphToFinDigraph subGraph
  have hstep1 : IsSubdivStep fig1TreeB mid :=
    ⟨0, 4, 7, by decide, by decide, by decide, by decide⟩
  have hstep2 : IsSubdivStep mid sub :=
    ⟨5, 3, 8, by decide, by decide, by decide, by decide⟩
  have hsub : IsSubdivisionOf sub fig1TreeB :=
    (Relation.ReflTransGen.single hstep1).tail hstep2
  have hlm : sub.IsLeafMonotoneSubdigraph fig1Net := by
    refine ⟨⟨by decide, by decide⟩, by decide⟩
  have hι : IsLeafRespectingIso sub sub id :=
    ⟨rfl, fun _ h => h, Function.injective_id.injOn, fun _ h => ⟨_, h, rfl⟩,
      fun _ _ _ _ => Iff.rfl, fun _ _ => rfl⟩
  exact ⟨sub, sub, id, hsub, hlm, hι⟩

/-- Figure 1(A) softly displays Figure 1(D) (`main.tex:336-337`). -/
theorem fig1_softlyDisplays_D : SoftlyDisplays fig1Net fig1TreeD :=
  ⟨fig1Net, fig1TreeB, (isBinaryResolution_iff_eq_of_isBinary fig1Net_isBinary).mpr rfl,
    fig1_isBinaryResolution, fig1_firmlyDisplays_B⟩

/-- Figure 1(A) does NOT firmly display Figure 1(D) (`main.tex:334`): a binary network cannot
contain a subdivision of a tree with an out-degree-3 vertex. -/
theorem fig1_not_firmlyDisplays_D : ¬ FirmlyDisplays fig1Net fig1TreeD := by
  rintro ⟨T₁, D, ι, hsub, hlm, hι⟩
  have hsub_out : ∀ {A B : FinDigraph ℕ}, IsSubdivisionOf B A →
      ∀ z ∈ A.verts, B.outDeg z = A.outDeg z := by
    intro A B h
    induction h with
    | refl => intro _ _; rfl
    | @tail C₁ C₂ h1 hstep ih =>
      intro z hz
      obtain ⟨a, b, w, hab, hw, hvc, hac⟩ := hstep
      have hsub_v : ∀ {P Q : FinDigraph ℕ}, IsSubdivisionOf Q P → P.verts ⊆ Q.verts := by
        intro P Q hp
        induction hp with
        | refl => exact Finset.Subset.refl _
        | tail _ hs' ih' =>
          obtain ⟨_, _, _, _, _, hqv, _⟩ := hs'
          exact ih'.trans fun x hx => hqv ▸ Finset.mem_insert_of_mem hx
      exact ((IsSubdivStep.degrees hab hw hvc hac).2.2.1 z (hsub_v h1 hz)).2.trans (ih z hz)
  have h5_mem : (5 : ℕ) ∈ fig1TreeD.verts := by decide
  have h5_T₁ : (5 : ℕ) ∈ T₁.verts := by
    have hsub_v : ∀ {P Q : FinDigraph ℕ}, IsSubdivisionOf Q P → P.verts ⊆ Q.verts := by
      intro P Q hp
      induction hp with
      | refl => exact Finset.Subset.refl _
      | tail _ hs' ih' =>
        obtain ⟨_, _, _, _, _, hqv, _⟩ := hs'
        exact ih'.trans fun x hx => hqv ▸ Finset.mem_insert_of_mem hx
    exact hsub_v hsub h5_mem
  have hdeg3 : T₁.outDeg 5 = 3 := by
    rw [hsub_out hsub 5 h5_mem]; unfold fig1TreeD
    rw [← length_outNeighborsList fig1TreeDGraph 5]; decide
  have hD_deg : D.outDeg (ι 5) = 3 := by
    rw [← hdeg3, outDeg, outDeg]
    symm
    refine Finset.card_bij (fun b _ => ι b) ?_ ?_ ?_
    · intro b hb
      have hbA := mem_outNeighbors.mp hb
      exact mem_outNeighbors.mpr ((hι.map_arc_iff 5 h5_T₁ b (T₁.snd_mem_verts hbA)).mpr hbA)
    · intro b₁ hb₁ b₂ hb₂ heq
      exact hι.injOn (T₁.snd_mem_verts (mem_outNeighbors.mp hb₁))
        (T₁.snd_mem_verts (mem_outNeighbors.mp hb₂)) heq
    · intro c hc
      have hcA := mem_outNeighbors.mp hc
      obtain ⟨b, hbT, rfl⟩ := hι.surjOn (D.snd_mem_verts hcA)
      exact ⟨b, mem_outNeighbors.mpr ((hι.map_arc_iff 5 h5_T₁ b hbT).mp hcA), rfl⟩
  have hle_N : D.outDeg (ι 5) ≤ fig1Net.outDeg (ι 5) :=
    Finset.card_le_card fun b hb =>
      mem_outNeighbors.mpr (hlm.isSubdigraph.arcs_subset (mem_outNeighbors.mp hb))
  have hι5_N : ι 5 ∈ fig1Net.verts := hlm.isSubdigraph.verts_subset (hι.mapsTo 5 h5_T₁)
  have hmax : fig1Net.outDeg (ι 5) ≤ 2 :=
    (outDeg_le_maxOutDeg hι5_N).trans fig1Net_isBinary.maxOutDeg_le
  omega

/-- Concrete `BinNetSetup ℕ` witness for Assumption 1 (`as:NTGamma`), Algorithm 1, and
Proposition 1 built from Figure 1 (`fig1Net`, `fig1TreeD`, `fig1GammaGraph`). -/
noncomputable def fig1BinNetSetup : BinNetSetup ℕ where
  NStar := fig1Net
  TStar := fig1TreeD
  NStar_net := fig1Net_isNetwork
  NStar_bin := fig1Net_isBinary
  TStar_tree := fig1TreeD_isTree
  leaves_eq := by decide
  rhoN := 9
  rhoN_notMem := by decide
  rhoT := 10
  rhoT_notMem := by decide
  Gamma := graphToFinDigraph fig1GammaGraph
  Gamma_canon := by
    let fig1NetAddGraph : Graph :=
      { vertices := [9, 0, 5, 6, 7, 8, 1, 2, 3, 4]
        edges := [(9, 0), (0, 5), (0, 7), (5, 6), (5, 8), (6, 1), (6, 2), (7, 8), (7, 4), (8, 3)] }
    have hEq : graphToFinDigraph fig1NetAddGraph =
        fig1Net.addRoot 9 (by decide) fig1Net_isNetwork.isRooted := by
      have hroot : fig1Net.root fig1Net_isNetwork.isRooted = 0 :=
        (fig1Net.eq_root_of_isRoot fig1Net_isNetwork.isRooted (r := 0)
          ⟨by decide, by unfold fig1Net; rw [← length_inNeighborsList fig1NetGraph 0]; decide⟩).symm
      apply FinDigraph.ext
      · rw [addRoot_verts]; decide
      · rw [addRoot_arcs, hroot]; decide
    rw [← hEq]
    exact (isCanonicalTreeExtensionBool_eq_true_iff fig1NetAddGraph fig1GammaGraph).mp (by decide)

/-- Non-degenerate joint witness for `BinNetSoftTreeContainment` (`prop:stc`). -/
theorem fig1BinNetInstance_mem : fig1BinNetInstance ∈ BinNetSoftTreeContainment := by
  have hNadd := addRootGraph_spec fig1Net_isNetwork.isRooted (by decide : (9 : ℕ) ∉ fig1Net.verts)
  have hTadd := addRootGraph_spec fig1TreeD_isTree.isOutTree.isRooted
    (by decide : (10 : ℕ) ∉ fig1TreeD.verts)
  exact ⟨hNadd.1, hTadd.1, fig1Gamma_valid, fig1BinNetSetup, hNadd.2.symm, hTadd.2.symm, rfl,
    fig1_softlyDisplays_D⟩

/-! ### Non-Binary Network Witness for Problem 1 and Theorem 1 (`prob:stc`, `thm:stc`) -/

/-- Non-binary 4-leaf phylogenetic network with an out-degree-3 vertex (`5`) and a reticulation
(`8`, in-degree `2`). -/
@[expose] def nonBinNetGraph : Graph :=
  { vertices := [0, 5, 7, 8, 1, 2, 3, 4]
    edges := [(0, 5), (0, 7), (5, 1), (5, 2), (5, 8), (7, 8), (7, 4), (8, 3)] }

/-- Tree extension of `nonBinNetGraph`. -/
@[expose] def nonBinGammaGraph : Graph :=
  { vertices := [0, 5, 7, 8, 1, 2, 3, 4]
    edges := [(0, 5), (5, 1), (5, 2), (5, 7), (7, 8), (7, 4), (8, 3)] }

/-- Concrete non-binary `STCInstance` for Problem 1 (`prob:stc`) and Theorem 1 (`thm:stc`). -/
@[expose] def nonBinSTCInstance : STCInstance :=
  { net := nonBinNetGraph
    tree := fig1TreeDGraph
    treeExt := nonBinGammaGraph }

theorem nonBinNet_isNetwork : (graphToFinDigraph nonBinNetGraph).IsNetwork :=
  (isNetworkBool_eq_true_iff nonBinNetGraph).mp (by decide)

theorem nonBinNet_maxOutDeg : (graphToFinDigraph nonBinNetGraph).maxOutDeg = 3 := by
  rw [← maxOutDegList_eq_maxOutDeg nonBinNetGraph]; decide

theorem nonBinNet_not_isBinary : ¬ (graphToFinDigraph nonBinNetGraph).IsBinary := by
  intro h; have := h.maxOutDeg_le; rw [nonBinNet_maxOutDeg] at this; omega

theorem nonBinNet_not_isTree : ¬ (graphToFinDigraph nonBinNetGraph).IsTree := by
  intro h
  have h1 : isTreeBool nonBinNetGraph = true := (isTreeBool_eq_true_iff nonBinNetGraph).mpr h
  revert h1; decide

/-- `fig1Net` is a binary resolution of `nonBinNet` via a single out-splitting at `5`. -/
theorem fig1Net_isBinaryResolution_nonBin :
    IsBinaryResolution fig1Net (graphToFinDigraph nonBinNetGraph) := by
  refine ⟨graphToFinDigraph nonBinNetGraph, ⟨.refl, ?_⟩,
    ⟨Relation.ReflTransGen.single ?_, fig1Net_isBinary.maxOutDeg_le⟩⟩
  · refine Finset.sup_le fun v hv => ?_
    have hall : ∀ w ∈ nonBinNetGraph.vertices, (inNeighborsList nonBinNetGraph w).length ≤ 2 := by
      decide
    rw [← length_inNeighborsList nonBinNetGraph v]
    exact hall v (mem_graphToFinDigraph_verts.mp hv)
  · refine ⟨5, 1, 2, 6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · rw [← length_outNeighborsList nonBinNetGraph 5]; decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide

/-- Unconditional non-degenerate joint-hypothesis witness for **Problem 1 (`prob:stc`)** and
**Theorem 1 (`thm:stc`)**: `nonBinSTCInstance ∈ SoftTreeContainment` with `Δ⁺(N) = 3`,
`Δ⁺(T) = 3`, `¬ N.IsBinary`, and `¬ N.IsTree`. -/
theorem nonBinSTCInstance_mem : nonBinSTCInstance ∈ SoftTreeContainment := by
  refine ⟨(isValidDigraphBool_eq_true_iff nonBinNetGraph).mp (by decide),
    fig1TreeD_valid,
    (isValidDigraphBool_eq_true_iff nonBinGammaGraph).mp (by decide),
    nonBinNet_isNetwork,
    fig1TreeD_isTree,
    by decide,
    (isTreeExtensionBool_eq_true_iff nonBinNetGraph nonBinGammaGraph).mp (by decide),
    ⟨fig1Net, fig1TreeB, fig1Net_isBinaryResolution_nonBin, fig1_isBinaryResolution,
      fig1_firmlyDisplays_B⟩⟩

end Papers.arxiv_2511_20771

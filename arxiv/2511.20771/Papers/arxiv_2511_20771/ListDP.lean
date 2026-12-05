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

public import CslibFrontier.Computability.Complexity.FineGrained.Padding
public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2511_20771.ListGraph
public import Papers.arxiv_2511_20771.SignatureDP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Papers.arxiv_2511_20771.DAGBasics

/-!
# Multi-Tape Turing Machine Complexity for Proposition 1 (`prop:stc`)

This module implements Algorithm 1 (`alg:stc`, `main.tex:817-880`) over encoded
`Cslib.Complexity.Graph` instances using canonical list-represented signatures and unary-padded
table caps, establishing **Proposition 1 (`prop:stc`, `main.tex:938-959`)** on multi-tape Turing
machines via `Cslib.Complexity.DecidableInExpTime.of_computableInPolyTime_pad`:

* `BinNetInstance`, `encBinNetInstance`, `SatisfiesAssumption1`, `BinNetSoftTreeContainment`,
  `binNetParam`: encoded Assumption 1 instances, decision language, and exponent parameter
  `Δ⁺(T) * (sw(Γ) + 1) * (⌊log₂(4 * sw(Γ) + 4)⌋ + 1)`.
* `solveSTCPad`: padded list-based Algorithm 1 decider, proved `ComputableInPolyTime` on
  `(BinNetInstance, unary pad)` and equivalent to `BinNetSoftTreeContainment` at
  `pad = 2 ^ binNetParam inst`.
* `BinNetSoftTreeContainment_decidableInExpTime` and `BinNetSoftTreeContainment_mem_FPT`:
  multi-tape Turing-machine complexity bounds for **Proposition 1**.
-/

public section

namespace Papers.arxiv_2511_20771

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime FinDigraph

/-! ### Encoded Assumption 1 Instances and Parameter -/

/-- Encoded input `(N, T, Γ)` for Algorithm 1 (Assumption 1, `as:NTGamma`). -/
@[ext]
structure BinNetInstance where
  /-- Encoded rooted DAG `N = N* + ρ_N`. -/
  net : Graph
  /-- Encoded out-tree `T = T* + ρ_T`. -/
  tree : Graph
  /-- Encoded canonical tree extension `Γ` of `N`. -/
  treeExt : Graph
  deriving DecidableEq, Repr

/-- Binary encoding of `BinNetInstance` as `(net, (tree, treeExt))`. -/
enc_structure encBinNetInstance : BinNetInstance where
  net : encGraph, tree : encGraph, treeExt : encGraph

/-- An encoded `BinNetInstance` satisfies Assumption 1 (`as:NTGamma`, `main.tex:590-599`). -/
@[expose] def SatisfiesAssumption1 (inst : BinNetInstance) : Prop :=
  IsValidDigraph inst.net ∧ IsValidDigraph inst.tree ∧ IsValidDigraph inst.treeExt ∧
  ∃ setup : BinNetSetup ℕ,
    setup.N = graphToFinDigraph inst.net ∧
    setup.T = graphToFinDigraph inst.tree ∧
    setup.Gamma = graphToFinDigraph inst.treeExt

/-- **Soft Tree Containment under Assumption 1 (`prop:stc`, `main.tex:938-942`)**: encoded binary
network instances `(N, T, Γ)` fulfilling Assumption 1 where `N*` softly displays `T*`. -/
@[expose] def BinNetSoftTreeContainment : Set BinNetInstance :=
  { inst | IsValidDigraph inst.net ∧ IsValidDigraph inst.tree ∧ IsValidDigraph inst.treeExt ∧
      ∃ setup : BinNetSetup ℕ,
        setup.N = graphToFinDigraph inst.net ∧
        setup.T = graphToFinDigraph inst.tree ∧
        setup.Gamma = graphToFinDigraph inst.treeExt ∧
        SoftlyDisplays setup.NStar setup.TStar }

/-- Exponent parameter `Δ⁺(T) * (sw_N(Γ) + 1) * (⌊log₂(4 * sw_N(Γ) + 4)⌋ + 1)` for
Proposition 1 (`main.tex:941`). -/
@[expose] noncomputable def binNetParam (inst : BinNetInstance) : ℕ :=
  let sw := scanwidthOf (graphToFinDigraph inst.net) (graphToFinDigraph inst.treeExt)
  (graphToFinDigraph inst.tree).maxOutDeg * (sw + 1) * (Nat.log 2 (4 * sw + 4) + 1)

/-- Explicit product formula for `binNetParam`. -/
theorem binNetParam_eq_mul (inst : BinNetInstance) :
    binNetParam inst =
      let sw := scanwidthOf (graphToFinDigraph inst.net) (graphToFinDigraph inst.treeExt)
      (graphToFinDigraph inst.tree).maxOutDeg * (sw + 1) * (Nat.log 2 (4 * sw + 4) + 1) :=
  rfl

theorem dp_table_bound_le_two_pow_param (d sw : ℕ) :
    (4 * (sw + 1)) ^ (d * (sw + 1)) ≤ 2 ^ (d * (sw + 1) * (Nat.log 2 (4 * sw + 4) + 1)) := by
  have hlt : 4 * (sw + 1) ≤ 2 ^ (Nat.log 2 (4 * sw + 4) + 1) := by
    have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (4 * sw + 4)
    omega
  calc (4 * (sw + 1)) ^ (d * (sw + 1))
      ≤ (2 ^ (Nat.log 2 (4 * sw + 4) + 1)) ^ (d * (sw + 1)) := Nat.pow_le_pow_left hlt _
    _ = 2 ^ ((Nat.log 2 (4 * sw + 4) + 1) * (d * (sw + 1))) := (Nat.pow_mul _ _ _).symm
    _ = 2 ^ (d * (sw + 1) * (Nat.log 2 (4 * sw + 4) + 1)) := by rw [Nat.mul_comm]

theorem computableInPolyTime_binNetParam :
    ComputableInPolyTime binNetParam encBinNetInstance encUnary := by
  have heq : binNetParam = fun inst =>
      maxOutDegList inst.tree * (scanwidthList inst.net inst.treeExt + 1) *
        (Nat.log 2 (4 * scanwidthList inst.net inst.treeExt + 4) + 1) := by
    funext inst
    simp only [binNetParam, maxOutDegList_eq_maxOutDeg, scanwidthList_eq_scanwidthOf]
  rw [heq]
  have hN : ComputableInPolyTime BinNetInstance.net encBinNetInstance encGraph :=
    encBinNetInstance_net_polyTime id'
  have hT : ComputableInPolyTime BinNetInstance.tree encBinNetInstance encGraph :=
    encBinNetInstance_tree_polyTime id'
  have hG : ComputableInPolyTime BinNetInstance.treeExt encBinNetInstance encGraph :=
    encBinNetInstance_treeExt_polyTime id'
  have hd : ComputableInPolyTime (fun inst => maxOutDegList inst.tree)
      encBinNetInstance encUnary := computableInPolyTime_maxOutDegList.comp hT
  have hsw : ComputableInPolyTime (fun inst => scanwidthList inst.net inst.treeExt)
      encBinNetInstance encUnary := computableInPolyTime_scanwidthList_comp hN hG
  have hsw1 : ComputableInPolyTime (fun inst => scanwidthList inst.net inst.treeExt + 1)
      encBinNetInstance encUnary := unary_add' hsw (const 1)
  have h4sw4 : ComputableInPolyTime (fun inst => 4 * scanwidthList inst.net inst.treeExt + 4)
      encBinNetInstance encUnary := unary_add' (unary_mul' (const 4) hsw) (const 4)
  have hlog : ComputableInPolyTime
      (fun inst => Nat.log 2 (4 * scanwidthList inst.net inst.treeExt + 4) + 1)
      encBinNetInstance encUnary := unary_add' (unary_log_two.comp h4sw4) (const 1)
  exact unary_mul' (unary_mul' hd hsw1) hlog

/-! ### Polynomial-Time Assumption 1 Validation -/

/-- Delete a vertex `v` and all incident arcs from an encoded `Graph`. -/
@[expose] def deleteVertGraph (G : Graph) (v : ℕ) : Graph :=
  ⟨G.distinctVertices.filter fun u => !(u == v),
   (distinctArcs G).filter fun e => !(e.1 == v) && !(e.2 == v)⟩

theorem graphToFinDigraph_deleteVertGraph (G : Graph) (v : ℕ) :
    graphToFinDigraph (deleteVertGraph G v) = (graphToFinDigraph G).deleteVert v := by
  apply FinDigraph.ext
  · ext u
    simp only [deleteVertGraph, deleteVert, deleteVerts, mem_graphToFinDigraph_verts,
      List.mem_filter, Graph.mem_distinctVertices, Bool.not_eq_true', beq_eq_false_iff_ne,
      Finset.mem_sdiff, Finset.mem_singleton]
  · ext ⟨a, b⟩
    simp only [deleteVertGraph, deleteVert, deleteVerts, mem_graphToFinDigraph_arcs,
      List.mem_filter, Graph.mem_distinctVertices, mem_distinctArcs, Bool.and_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hab, ha, hb⟩, _⟩; exact ⟨hab, ha, hb⟩
    · rintro ⟨hab, ha, hb⟩
      exact ⟨⟨hab, ha, hb⟩, ⟨hab.2.1, ha⟩, ⟨hab.2.2.1, hb⟩, hab.2.2.2⟩

theorem computableInPolyTime_deleteVertGraph :
    ComputableInPolyTime (fun p : Graph × ℕ => deleteVertGraph p.1 p.2)
      (encPair encGraph encNat) encGraph := by
  unfold deleteVertGraph
  have hV : ComputableInPolyTime
      (fun p : Graph × ℕ => p.1.distinctVertices.filter fun u => !(u == p.2))
      (encPair encGraph encNat) (encList encNat) :=
    filterWithInput (Graph.computableInPolyTime_distinctVertices.comp (fst encGraph encNat))
      (bool_not.comp (beq (snd (encPair encGraph encNat) encNat)
        ((snd encGraph encNat).comp (fst (encPair encGraph encNat) encNat))))
  have hE : ComputableInPolyTime
      (fun p : Graph × ℕ => (distinctArcs p.1).filter fun e => !(e.1 == p.2) && !(e.2 == p.2))
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by
    let encP := encPair encGraph encNat
    let encQ := encPair encP (encPair encNat encNat)
    have hv : ComputableInPolyTime (fun q : (Graph × ℕ) × (ℕ × ℕ) => q.1.2) encQ encNat :=
      (snd encGraph encNat).comp (fst encP (encPair encNat encNat))
    have he1 : ComputableInPolyTime (fun q : (Graph × ℕ) × (ℕ × ℕ) => q.2.1) encQ encNat :=
      (fst encNat encNat).comp (snd encP (encPair encNat encNat))
    have he2 : ComputableInPolyTime (fun q : (Graph × ℕ) × (ℕ × ℕ) => q.2.2) encQ encNat :=
      (snd encNat encNat).comp (snd encP (encPair encNat encNat))
    exact filterWithInput (computableInPolyTime_distinctArcs.comp (fst encGraph encNat))
      (bool_and' (bool_not.comp (beq he1 hv)) (bool_not.comp (beq he2 hv)))
  exact encGraph_mk_polyTime hV hE

private theorem eq_addRoot_deleteVert_root {D : FinDigraph ℕ} (hR : D.IsRooted)
    (hout1 : D.outDeg (D.root hR) = 1) (hRstar : (D.deleteVert (D.root hR)).IsRooted) :
    D = (D.deleteVert (D.root hR)).addRoot (D.root hR)
      (by simp [deleteVert, deleteVerts]) hRstar := by
  set r := D.root hR
  set Dstar := D.deleteVert r
  obtain ⟨c, hc_out⟩ := Finset.card_eq_one.mp hout1
  have hrc : (r, c) ∈ D.arcs := mem_outNeighbors.mp (hc_out ▸ Finset.mem_singleton_self c)
  have hcr : c ≠ r := (D.loopless hrc).symm
  have hc_star : c ∈ Dstar.verts := by
    simp only [Dstar, deleteVert, deleteVerts, Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨D.snd_mem_verts hrc, hcr⟩
  have hroot_star : Dstar.root hRstar = c := by
    set r' := Dstar.root hRstar
    by_contra hne
    have hr'_mem : r' ∈ Dstar.verts := Dstar.root_mem_verts hRstar
    have hr'_D : r' ∈ D.verts := (Finset.mem_sdiff.mp hr'_mem).1
    have hr'_ne_r : r' ≠ r := fun h => (Finset.mem_sdiff.mp hr'_mem).2 (Finset.mem_singleton.mpr h)
    have hr'_in0 : D.inDeg r' = 0 := by
      rw [inDeg_eq_zero_iff]
      intro u hur'
      by_cases hur : u = r
      · subst hur
        exact hne (Finset.mem_singleton.mp (hc_out ▸ mem_outNeighbors.mpr hur'))
      · exact (inDeg_eq_zero_iff.mp (Dstar.inDeg_root hRstar)) u
          (Finset.mem_filter.mpr ⟨hur', Finset.notMem_singleton.mpr hur,
            Finset.notMem_singleton.mpr hr'_ne_r⟩)
    exact hr'_ne_r (D.eq_root_of_isRoot hR ⟨hr'_D, hr'_in0⟩)
  apply FinDigraph.ext
  · ext u
    rw [addRoot_verts]
    simp only [deleteVert, deleteVerts, Finset.mem_insert, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · intro hu; by_cases h : u = r <;> [exact Or.inl h; exact Or.inr ⟨hu, h⟩]
    · rintro (rfl | ⟨hu, _⟩)
      · exact D.root_mem_verts hR
      · exact hu
  · ext ⟨a, b⟩
    rw [addRoot_arcs, hroot_star]
    simp only [deleteVert, deleteVerts, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hab
      by_cases har : a = r
      · subst har
        exact Or.inl ⟨rfl, Finset.mem_singleton.mp (hc_out ▸ mem_outNeighbors.mpr hab)⟩
      · have hr0 : D.inDeg r = 0 := D.inDeg_root hR
        have hbr : b ≠ r := fun h => (inDeg_eq_zero_iff.mp hr0) a (h ▸ hab)
        exact Or.inr ⟨hab, har, hbr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hab, _, _⟩)
      · exact hrc
      · exact hab

private theorem deleteVert_addRoot_eq {D : FinDigraph ℕ} {ρ : ℕ} (hρ : ρ ∉ D.verts)
    (hR : D.IsRooted) :
    (D.addRoot ρ hρ hR).deleteVert ρ = D := by
  apply FinDigraph.ext
  · ext u
    simp only [deleteVert, deleteVerts, addRoot_verts, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2, fun hu => ⟨Or.inr hu, fun h => hρ (h ▸ hu)⟩⟩
  · ext ⟨a, b⟩
    simp only [deleteVert, deleteVerts, addRoot_arcs, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨h1 | h2, ha, _⟩
      · exact absurd h1.1 ha
      · exact h2
    · intro hab
      exact ⟨Or.inr hab, fun h => hρ (h ▸ D.fst_mem_verts hab),
        fun h => hρ (h ▸ D.snd_mem_verts hab)⟩

/-- Executable test for `SatisfiesAssumption1`. -/
@[expose] def checkAssumption1Bool (inst : BinNetInstance) : Bool :=
  let N := inst.net
  let T := inst.tree
  let Γ := inst.treeExt
  let NStar := deleteVertGraph N (rootList N)
  let TStar := deleteVertGraph T (rootList T)
  isValidDigraphBool N && isValidDigraphBool T && isValidDigraphBool Γ &&
    isRootedBool N && ((outNeighborsList N (rootList N)).length == 1) &&
    isRootedBool T && ((outNeighborsList T (rootList T)).length == 1) &&
    isNetworkBool NStar && isBinaryBool NStar && isTreeBool TStar &&
    ((leavesList TStar).all fun ℓ => (leavesList NStar).contains ℓ) &&
    ((leavesList NStar).all fun ℓ => (leavesList TStar).contains ℓ) &&
    isCanonicalTreeExtensionBool N Γ

theorem checkAssumption1Bool_eq_true_iff (inst : BinNetInstance) :
    checkAssumption1Bool inst = true ↔ SatisfiesAssumption1 inst := by
  unfold checkAssumption1Bool SatisfiesAssumption1
  dsimp only
  simp only [Bool.and_eq_true, isValidDigraphBool_eq_true_iff, isRootedBool_eq_true_iff,
    beq_iff_eq, length_outNeighborsList, isNetworkBool_eq_true_iff, isBinaryBool_eq_true_iff,
    isTreeBool_eq_true_iff, List.all_eq_true, List.contains_iff_mem, mem_leavesList,
    isCanonicalTreeExtensionBool_eq_true_iff, graphToFinDigraph_deleteVertGraph]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hVN, hVT⟩, hVG⟩, hRN⟩, houtN⟩, hRT⟩, houtT⟩, hNet⟩, hBin⟩, hTr⟩,
        hL1⟩, hL2⟩, hCan⟩
    have hrN := rootList_eq_root hRN
    have hrT := rootList_eq_root hRT
    rw [hrN] at houtN hNet hBin hL1 hL2
    rw [hrT] at houtT hTr hL1 hL2
    have hLeq : ((graphToFinDigraph inst.tree).deleteVert
        ((graphToFinDigraph inst.tree).root hRT)).leaves =
        ((graphToFinDigraph inst.net).deleteVert
          ((graphToFinDigraph inst.net).root hRN)).leaves :=
      Finset.Subset.antisymm (fun ℓ hℓ => hL1 ℓ hℓ) (fun ℓ hℓ => hL2 ℓ hℓ)
    have hNeq := (eq_addRoot_deleteVert_root hRN houtN hNet.isRooted).symm
    have hTeq := (eq_addRoot_deleteVert_root hRT houtT hTr.isNetwork.isRooted).symm
    refine ⟨hVN, hVT, hVG,
      { NStar := (graphToFinDigraph inst.net).deleteVert ((graphToFinDigraph inst.net).root hRN)
        TStar := (graphToFinDigraph inst.tree).deleteVert ((graphToFinDigraph inst.tree).root hRT)
        NStar_net := hNet
        NStar_bin := hBin
        TStar_tree := hTr
        leaves_eq := hLeq
        rhoN := (graphToFinDigraph inst.net).root hRN
        rhoN_notMem := by simp [deleteVert, deleteVerts]
        rhoT := (graphToFinDigraph inst.tree).root hRT
        rhoT_notMem := by simp [deleteVert, deleteVerts]
        Gamma := graphToFinDigraph inst.treeExt
        Gamma_canon := hNeq.symm ▸ hCan },
      hNeq, hTeq, rfl⟩
  · rintro ⟨hVN, hVT, hVG, setup, hN, hT, hG⟩
    have hRN : (graphToFinDigraph inst.net).IsRooted :=
      hN ▸ setup.NStar.addRoot_isRooted setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted
    have hRT : (graphToFinDigraph inst.tree).IsRooted :=
      hT ▸ setup.TStar.addRoot_isRooted setup.rhoT setup.rhoT_notMem
        setup.TStar_tree.isNetwork.isRooted
    have hrN : rootList inst.net = setup.rhoN := by
      rw [rootList_eq_root hRN]
      have h1 := setup.NStar.addRoot_root_eq setup.rhoN setup.rhoN_notMem setup.NStar_net.isRooted
      exact ((graphToFinDigraph inst.net).eq_root_of_isRoot hRN
        (by rw [← hN]; exact ⟨by simp [BinNetSetup.N_eq_addRoot, addRoot_verts],
          by rw [← h1]; exact setup.N.inDeg_root _⟩)).symm
    have hrT : rootList inst.tree = setup.rhoT := by
      rw [rootList_eq_root hRT]
      have h1 := setup.TStar.addRoot_root_eq setup.rhoT setup.rhoT_notMem
        setup.TStar_tree.isNetwork.isRooted
      exact ((graphToFinDigraph inst.tree).eq_root_of_isRoot hRT
        (by rw [← hT]; exact ⟨by simp [BinNetSetup.T_eq_addRoot, addRoot_verts],
          by rw [← h1]; exact setup.T.inDeg_root _⟩)).symm
    have hdelN : (graphToFinDigraph inst.net).deleteVert (rootList inst.net) = setup.NStar := by
      rw [hrN, ← hN]; exact deleteVert_addRoot_eq setup.rhoN_notMem setup.NStar_net.isRooted
    have hdelT : (graphToFinDigraph inst.tree).deleteVert (rootList inst.tree) = setup.TStar := by
      rw [hrT, ← hT]
      exact deleteVert_addRoot_eq setup.rhoT_notMem setup.TStar_tree.isNetwork.isRooted
    have houtN : (graphToFinDigraph inst.net).outDeg (rootList inst.net) = 1 := by
      rw [hrN, ← hN, outDeg]
      have : setup.N.outNeighbors setup.rhoN = {setup.NStar.root setup.NStar_net.isRooted} := by
        ext w; simp only [BinNetSetup.N_eq_addRoot, mem_outNeighbors, addRoot_arcs,
          Finset.mem_insert,
          Prod.mk.injEq, Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun h1 => h1.2) fun h2 =>
          absurd (setup.NStar.fst_mem_verts h2) setup.rhoN_notMem,
          fun h => Or.inl ⟨trivial, h⟩⟩
      rw [this, Finset.card_singleton]
    have houtT : (graphToFinDigraph inst.tree).outDeg (rootList inst.tree) = 1 := by
      rw [hrT, ← hT, outDeg]
      have : setup.T.outNeighbors setup.rhoT =
          {setup.TStar.root setup.TStar_tree.isNetwork.isRooted} := by
        ext w; simp only [BinNetSetup.T_eq_addRoot, mem_outNeighbors, addRoot_arcs,
          Finset.mem_insert,
          Prod.mk.injEq, Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun h1 => h1.2) fun h2 =>
          absurd (setup.TStar.fst_mem_verts h2) setup.rhoT_notMem,
          fun h => Or.inl ⟨trivial, h⟩⟩
      rw [this, Finset.card_singleton]
    rw [hdelN, hdelT]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hVN, hVT⟩, hVG⟩, hRN⟩, houtN⟩, hRT⟩, houtT⟩, setup.NStar_net⟩,
      setup.NStar_bin⟩, setup.TStar_tree⟩,
      fun ℓ hℓ => setup.leaves_eq ▸ hℓ⟩, fun ℓ hℓ => setup.leaves_eq.symm ▸ hℓ⟩,
      hN ▸ hG ▸ setup.Gamma_canon⟩

theorem computableInPolyTime_checkAssumption1Bool :
    ComputableInPolyTime checkAssumption1Bool encBinNetInstance encBool := by
  unfold checkAssumption1Bool
  have hN : ComputableInPolyTime (fun x : BinNetInstance => x.net) encBinNetInstance encGraph :=
    encBinNetInstance_net_polyTime id'
  have hT : ComputableInPolyTime (fun x : BinNetInstance => x.tree) encBinNetInstance encGraph :=
    encBinNetInstance_tree_polyTime id'
  have hG : ComputableInPolyTime (fun x : BinNetInstance => x.treeExt) encBinNetInstance encGraph :=
    encBinNetInstance_treeExt_polyTime id'
  have hrN : ComputableInPolyTime (fun x : BinNetInstance => rootList x.net)
      encBinNetInstance encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_rootList.comp hN
  have hrT : ComputableInPolyTime (fun x : BinNetInstance => rootList x.tree)
      encBinNetInstance encNat := by
    simpa only [Function.comp_def] using computableInPolyTime_rootList.comp hT
  have hNStar : ComputableInPolyTime
      (fun x : BinNetInstance => deleteVertGraph x.net (rootList x.net))
      encBinNetInstance encGraph := by
    simpa only [Function.comp_def] using computableInPolyTime_deleteVertGraph.comp (hN.prod hrN)
  have hTStar : ComputableInPolyTime
      (fun x : BinNetInstance => deleteVertGraph x.tree (rootList x.tree))
      encBinNetInstance encGraph := by
    simpa only [Function.comp_def] using computableInPolyTime_deleteVertGraph.comp (hT.prod hrT)
  have hLN : ComputableInPolyTime
      (fun x : BinNetInstance => leavesList (deleteVertGraph x.net (rootList x.net)))
      encBinNetInstance (encList encNat) := by
    simpa only [Function.comp_def] using computableInPolyTime_leavesList.comp hNStar
  have hLT : ComputableInPolyTime
      (fun x : BinNetInstance => leavesList (deleteVertGraph x.tree (rootList x.tree)))
      encBinNetInstance (encList encNat) := by
    simpa only [Function.comp_def] using computableInPolyTime_leavesList.comp hTStar
  have hvN : ComputableInPolyTime (fun x : BinNetInstance => isValidDigraphBool x.net)
      encBinNetInstance encBool := by
    simpa only [Function.comp_def] using computableInPolyTime_isValidDigraphBool.comp hN
  have hvT : ComputableInPolyTime (fun x : BinNetInstance => isValidDigraphBool x.tree)
      encBinNetInstance encBool := by
    simpa only [Function.comp_def] using computableInPolyTime_isValidDigraphBool.comp hT
  have hvG : ComputableInPolyTime (fun x : BinNetInstance => isValidDigraphBool x.treeExt)
      encBinNetInstance encBool := by
    simpa only [Function.comp_def] using computableInPolyTime_isValidDigraphBool.comp hG
  have hrtN : ComputableInPolyTime (fun x : BinNetInstance => isRootedBool x.net)
      encBinNetInstance encBool := by
    simpa only [Function.comp_def] using computableInPolyTime_isRootedBool.comp hN
  have hrtT : ComputableInPolyTime (fun x : BinNetInstance => isRootedBool x.tree)
      encBinNetInstance encBool := by
    simpa only [Function.comp_def] using computableInPolyTime_isRootedBool.comp hT
  have hnetN : ComputableInPolyTime
      (fun x : BinNetInstance => isNetworkBool (deleteVertGraph x.net (rootList x.net)))
      encBinNetInstance encBool := by
    simpa only [Function.comp_def] using computableInPolyTime_isNetworkBool.comp hNStar
  have hbinN : ComputableInPolyTime
      (fun x : BinNetInstance => isBinaryBool (deleteVertGraph x.net (rootList x.net)))
      encBinNetInstance encBool := by
    simpa only [Function.comp_def] using computableInPolyTime_isBinaryBool.comp hNStar
  have htrT : ComputableInPolyTime
      (fun x : BinNetInstance => isTreeBool (deleteVertGraph x.tree (rootList x.tree)))
      encBinNetInstance encBool := by
    simpa only [Function.comp_def] using computableInPolyTime_isTreeBool.comp hTStar
  have houtN1 : ComputableInPolyTime
      (fun x : BinNetInstance => (outNeighborsList x.net (rootList x.net)).length == 1)
      encBinNetInstance encBool :=
    beq ((length_list encNat).comp (computableInPolyTime_outNeighborsList_comp hN hrN)) (const 1)
  have houtT1 : ComputableInPolyTime
      (fun x : BinNetInstance => (outNeighborsList x.tree (rootList x.tree)).length == 1)
      encBinNetInstance encBool :=
    beq ((length_list encNat).comp (computableInPolyTime_outNeighborsList_comp hT hrT)) (const 1)
  have hsub1 : ComputableInPolyTime
      (fun x : BinNetInstance =>
        (leavesList (deleteVertGraph x.tree (rootList x.tree))).all fun ℓ =>
          (leavesList (deleteVertGraph x.net (rootList x.net))).contains ℓ)
      encBinNetInstance encBool :=
    poly_allWithInput hLT
      (contains (by simpa only [Function.comp_def] using hLN.comp (fst encBinNetInstance encNat))
        (snd encBinNetInstance encNat))
  have hsub2 : ComputableInPolyTime
      (fun x : BinNetInstance =>
        (leavesList (deleteVertGraph x.net (rootList x.net))).all fun ℓ =>
          (leavesList (deleteVertGraph x.tree (rootList x.tree))).contains ℓ)
      encBinNetInstance encBool :=
    poly_allWithInput hLN
      (contains (by simpa only [Function.comp_def] using hLT.comp (fst encBinNetInstance encNat))
        (snd encBinNetInstance encNat))
  have c1 := bool_and' hvN hvT
  have c2 := bool_and' c1 hvG
  have c3 := bool_and' c2 hrtN
  have c4 := bool_and' c3 houtN1
  have c5 := bool_and' c4 hrtT
  have c6 := bool_and' c5 houtT1
  have c7 := bool_and' c6 hnetN
  have c8 := bool_and' c7 hbinN
  have c9 := bool_and' c8 htrT
  have c10 := bool_and' c9 hsub1
  have c11 := bool_and' c10 hsub2
  exact bool_and' c11 (computableInPolyTime_isCanonicalTreeExtensionBool_comp hN hG)

/-! ### Canonical List Signatures and Padded List DP -/

/-- List representation of a signature graph (`SigGraph ℕ`). -/
abbrev ListSig := List ((ℕ × ℕ) × (ℕ × ℕ))

/-- Framed encoding of a directed arc `(ℕ × ℕ)`. -/
abbrev encArc : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat

/-- Framed encoding of a signature entry `((ℕ × ℕ) × (ℕ × ℕ))`. -/
abbrev encSigPair : ((ℕ × ℕ) × (ℕ × ℕ)) ↪ List Bool := encPair encArc encArc

/-- Framed encoding of a list-represented signature `ListSig`. -/
abbrev encListSig : ListSig ↪ List Bool := encList encSigPair

/-- Framed encoding of a DP table of signatures `List ListSig`. -/
abbrev encSigTable : List ListSig ↪ List Bool := encList encListSig

/-- Framed encoding of the bottom-up DP state `List (ℕ × List ListSig)`. -/
abbrev encDPState : List (ℕ × List ListSig) ↪ List Bool :=
  encList (encPair encNat encSigTable)

/-- Canonicalize a signature list by indexing along `distinctArcs T` and keeping at most one
`distinctArcs N` image per `T`-arc. -/
@[expose] def canonSig (T N : Graph) (σ : ListSig) : ListSig :=
  (distinctArcs T).flatMap fun a =>
    (σ.filter fun p => p.1 == a && (distinctArcs N).contains p.2).take 1

private theorem mem_canonSig_subset {T N : Graph} {σ : ListSig} {p : (ℕ × ℕ) × (ℕ × ℕ)}
    (hp : p ∈ canonSig T N σ) :
    p ∈ σ ∧ p.1 ∈ distinctArcs T ∧ p.2 ∈ distinctArcs N := by
  rw [canonSig, List.mem_flatMap] at hp
  obtain ⟨a, haT, hp1⟩ := hp
  have hpf := List.mem_of_mem_take hp1
  rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpf
  exact ⟨hpf.1, hpf.2.1 ▸ haT, hpf.2.2⟩

private theorem canonSig_func {T N : Graph} {σ : ListSig} {a b₁ b₂ : ℕ × ℕ}
    (h1 : (a, b₁) ∈ canonSig T N σ) (h2 : (a, b₂) ∈ canonSig T N σ) : b₁ = b₂ := by
  rw [canonSig, List.mem_flatMap] at h1 h2
  obtain ⟨a₁, _, hp1⟩ := h1
  obtain ⟨a₂, _, hp2⟩ := h2
  have hf1 := List.mem_of_mem_take hp1
  have hf2 := List.mem_of_mem_take hp2
  rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hf1 hf2
  have ha1 : a₁ = a := hf1.2.1.symm
  have ha2 : a₂ = a := hf2.2.1.symm
  subst a₁
  subst a₂
  set l := σ.filter fun p => p.1 == a && (distinctArcs N).contains p.2
  cases hl : l with
  | nil => rw [hl] at hp1; simp at hp1
  | cons x xs =>
    rw [hl, List.take_succ_cons, List.take_zero, List.mem_singleton] at hp1 hp2
    exact congrArg Prod.snd (hp1.trans hp2.symm)

private theorem length_canonSig_le (T N : Graph) (σ : ListSig) :
    (canonSig T N σ).length ≤ (distinctArcs T).length := by
  unfold canonSig
  induction distinctArcs T with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 :
        ((σ.filter fun p => p.1 == a && (distinctArcs N).contains p.2).take 1).length ≤ 1 := by
      rw [List.length_take]; exact Nat.min_le_left _ _
    omega

private theorem length_encListSig_canonSig_le (T N : Graph) (σ : ListSig) :
    let L := (encList encArc (distinctArcs T)).length + (encList encArc (distinctArcs N)).length + 1
    (encListSig (canonSig T N σ)).length ≤ L * (6 * L + 3) := by
  intro L
  have hlen : (canonSig T N σ).length ≤ L :=
    (length_canonSig_le T N σ).trans
      ((length_le_length_encList encArc (distinctArcs T)).trans (by omega))
  have hel : ∀ p ∈ canonSig T N σ, (encSigPair p).length ≤ 3 * L + 1 := fun p hp => by
    obtain ⟨_, h1, h2⟩ := mem_canonSig_subset hp
    have hl1 := SizedListEncoding.length_elem_le (encA := encArc) (encL := encList encArc) _ p.1 h1
    have hl2 := SizedListEncoding.length_elem_le (encA := encArc) (encL := encList encArc) _ p.2 h2
    rw [encSigPair, length_encPair]
    omega
  exact (length_encList_le encSigPair (canonSig T N σ) hel).trans
    (Nat.mul_le_mul hlen (by omega))

theorem canonSig_toFinset_of_func {T N : Graph} {σ : ListSig}
    (hsub : ∀ p ∈ σ, p.1 ∈ distinctArcs T ∧ p.2 ∈ distinctArcs N)
    (hfunc : ∀ a b₁ b₂, (a, b₁) ∈ σ → (a, b₂) ∈ σ → b₁ = b₂) :
    (canonSig T N σ).toFinset = σ.toFinset := by
  ext ⟨a, b⟩
  simp only [List.mem_toFinset]
  constructor
  · exact fun h => (mem_canonSig_subset h).1
  · intro hab
    obtain ⟨haT, hbN⟩ := hsub (a, b) hab
    rw [canonSig, List.mem_flatMap]
    refine ⟨a, haT, ?_⟩
    set l := σ.filter fun p => p.1 == a && (distinctArcs N).contains p.2
    have hm : (a, b) ∈ l := List.mem_filter.mpr ⟨hab, by
      rw [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]; exact ⟨rfl, hbN⟩⟩
    cases hl : l with
    | nil => rw [hl] at hm; simp at hm
    | cons x xs =>
      have hx : x ∈ l := hl ▸ List.mem_cons_self
      rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hx
      have hx_eq : x = (a, b) :=
        Prod.ext hx.2.1 (hfunc a x.2 b (by rw [← hx.2.1]; exact hx.1) hab)
      rw [List.take_succ_cons, List.take_zero, List.mem_singleton, hx_eq]

private theorem canonSig_eq_of_toFinset_eq {T N : Graph} {σ₁ σ₂ : ListSig}
    (hfunc1 : ∀ a b₁ b₂, (a, b₁) ∈ σ₁ → (a, b₂) ∈ σ₁ → b₁ = b₂)
    (heq : σ₁.toFinset = σ₂.toFinset) :
    canonSig T N σ₁ = canonSig T N σ₂ := by
  unfold canonSig
  congr 1; funext a
  set l₁ := σ₁.filter fun p => p.1 == a && (distinctArcs N).contains p.2
  set l₂ := σ₂.filter fun p => p.1 == a && (distinctArcs N).contains p.2
  have hmem : ∀ p, p ∈ l₁ ↔ p ∈ l₂ := fun p => by
    simp only [l₁, l₂, List.mem_filter]
    rw [← List.mem_toFinset, ← List.mem_toFinset, heq]
  cases hl1 : l₁ with
  | nil =>
    cases hl2 : l₂ with
    | nil => rfl
    | cons y ys =>
      have := (hmem y).mpr (hl2 ▸ List.mem_cons_self); rw [hl1] at this; simp at this
  | cons x xs =>
    cases hl2 : l₂ with
    | nil =>
      have := (hmem x).mp (hl1 ▸ List.mem_cons_self); rw [hl2] at this; simp at this
    | cons y ys =>
      simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
      have hx : x ∈ l₁ := hl1 ▸ List.mem_cons_self
      have hy : y ∈ l₂ := hl2 ▸ List.mem_cons_self
      have hy1 : y ∈ l₁ := (hmem y).mpr hy
      rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hx hy1
      exact Prod.ext (hx.2.1.trans hy1.2.1.symm)
        (hfunc1 a x.2 y.2 (by rw [← hx.2.1]; exact hx.1) (by rw [← hy1.2.1]; exact hy1.1))

theorem canonSig_idem (T N : Graph) (σ : ListSig) :
    canonSig T N (canonSig T N σ) = canonSig T N σ := by
  unfold canonSig
  refine List.flatMap_congr fun a haT => ?_
  set c := (distinctArcs T).flatMap fun a' =>
    (σ.filter fun p => p.1 == a' && (distinctArcs N).contains p.2).take 1
  set l₁ := c.filter fun p => p.1 == a && (distinctArcs N).contains p.2
  set l₂ := σ.filter fun p => p.1 == a && (distinctArcs N).contains p.2
  have hc_sub : ∀ p ∈ c, p ∈ σ ∧ p.1 ∈ distinctArcs T ∧ p.2 ∈ distinctArcs N :=
    fun _ hp => mem_canonSig_subset hp
  cases hl2 : l₂ with
  | nil =>
    cases hl1 : l₁ with
    | nil => rfl
    | cons x xs =>
      have hx : x ∈ l₁ := hl1 ▸ List.mem_cons_self
      rw [List.mem_filter] at hx
      have hx2 : x ∈ l₂ := List.mem_filter.mpr ⟨(hc_sub x hx.1).1, hx.2⟩
      rw [hl2] at hx2; simp at hx2
  | cons y ys =>
    have hy : y ∈ l₂ := hl2 ▸ List.mem_cons_self
    have hy_f := List.mem_filter.mp hy
    have hyc : y ∈ c := List.mem_flatMap.mpr ⟨a, haT, by
      change y ∈ l₂.take 1; rw [hl2]; exact List.mem_cons_self⟩
    have hy1 : y ∈ l₁ := List.mem_filter.mpr ⟨hyc, hy_f.2⟩
    cases hl1 : l₁ with
    | nil => rw [hl1] at hy1; simp at hy1
    | cons x xs =>
      simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
      have hx : x ∈ l₁ := hl1 ▸ List.mem_cons_self
      rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hx
      have hya : y.1 = a := by rw [Bool.and_eq_true, beq_iff_eq] at hy_f; exact hy_f.2.1
      have hfunc := canonSig_func (T := T) (N := N) (σ := σ)
        (a := a) (b₁ := x.2) (b₂ := y.2)
        (by rw [← hx.2.1]; exact hx.1) (by rw [← hya]; exact hyc)
      exact Prod.ext (hx.2.1.trans hya.symm) hfunc

theorem canonSig_eq_of_canon_toFinset_eq {T N : Graph} {σ₁ σ₂ : ListSig}
    (hc1 : canonSig T N σ₁ = σ₁) (hc2 : canonSig T N σ₂ = σ₂)
    (heq : σ₁.toFinset = σ₂.toFinset) : σ₁ = σ₂ := by
  rw [← hc1, ← hc2]
  exact canonSig_eq_of_toFinset_eq
    (fun _ _ _ h1 h2 => canonSig_func (hc1.symm ▸ h1) (hc1.symm ▸ h2)) heq

private theorem computableInPolyTime_canonSig :
    ComputableInPolyTime (fun p : (Graph × Graph) × ListSig => canonSig p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encGraph) encListSig) encListSig := by
  unfold canonSig
  let encP := encPair (encPair encGraph encGraph) encListSig
  let encQ := encPair encP encArc
  let encR := encPair encQ encSigPair
  have hT : ComputableInPolyTime (fun p : (Graph × Graph) × ListSig => p.1.1) encP encGraph :=
    (fst encGraph encGraph).comp (fst (encPair encGraph encGraph) encListSig)
  have hN : ComputableInPolyTime (fun r : (((Graph × Graph) × ListSig) × (ℕ × ℕ)) ×
      ((ℕ × ℕ) × (ℕ × ℕ)) => r.1.1.1.2) encR encGraph :=
    (snd encGraph encGraph).comp
      ((fst (encPair encGraph encGraph) encListSig).comp
        ((fst encP encArc).comp (fst encQ encSigPair)))
  have hσQ : ComputableInPolyTime (fun q : ((Graph × Graph) × ListSig) × (ℕ × ℕ) => q.1.2)
      encQ encListSig :=
    (snd (encPair encGraph encGraph) encListSig).comp (fst encP encArc)
  have haR : ComputableInPolyTime (fun r : (((Graph × Graph) × ListSig) × (ℕ × ℕ)) ×
      ((ℕ × ℕ) × (ℕ × ℕ)) => r.1.2) encR encArc :=
    (snd encP encArc).comp (fst encQ encSigPair)
  have hp1 : ComputableInPolyTime (fun r : (((Graph × Graph) × ListSig) × (ℕ × ℕ)) ×
      ((ℕ × ℕ) × (ℕ × ℕ)) => r.2.1) encR encArc :=
    (fst encArc encArc).comp (snd encQ encSigPair)
  have hp2 : ComputableInPolyTime (fun r : (((Graph × Graph) × ListSig) × (ℕ × ℕ)) ×
      ((ℕ × ℕ) × (ℕ × ℕ)) => r.2.2) encR encArc :=
    (snd encArc encArc).comp (snd encQ encSigPair)
  have hfilt : ComputableInPolyTime
      (fun q : ((Graph × Graph) × ListSig) × (ℕ × ℕ) =>
        q.1.2.filter fun p => p.1 == q.2 && (distinctArcs q.1.1.2).contains p.2)
      encQ encListSig :=
    filterWithInput hσQ
      (bool_and' (beq hp1 haR) (contains (computableInPolyTime_distinctArcs.comp hN) hp2))
  exact flatMapWithInput (computableInPolyTime_distinctArcs.comp hT)
    (listTakeWithInput hfilt (const 1))

private theorem computableInPolyTime_canonSig_comp {γ : Type} {encIn : γ ↪ List Bool}
    {gT gN : γ → Graph} {s : γ → ListSig}
    (hT : ComputableInPolyTime gT encIn encGraph)
    (hN : ComputableInPolyTime gN encIn encGraph)
    (hs : ComputableInPolyTime s encIn encListSig) :
    ComputableInPolyTime (fun x => canonSig (gT x) (gN x) (s x)) encIn encListSig := by
  simpa only [Function.comp_def] using computableInPolyTime_canonSig.comp ((hT.prod hN).prod hs)

/-! ### List-Based Algorithm 1 DP Primitives -/

/-- Look up the `GWS_v` list stored for vertex `v` in DP state `tbl`. -/
@[expose] def lookupGWS (tbl : List (ℕ × List ListSig)) (v : ℕ) : List ListSig :=
  Option.elim (tbl.find? fun kv => kv.1 == v) [] Prod.snd

/-- Test whether vertex `v` already has an entry in DP state `tbl`. -/
@[expose] def hasKey (tbl : List (ℕ × List ListSig)) (v : ℕ) : Bool :=
  tbl.any fun kv => kv.1 == v

/-- Leaf base case of Algorithm 1 (`main.tex:827-830`) with canonicalization and unary `pad` cap. -/
@[expose] def leafGWSList (N T : Graph) (pad : ℕ) (v : ℕ) : List ListSig :=
  [canonSig T N ((inArcsList T v).flatMap fun a =>
    (inArcsList N v).map fun e => (a, e))].take pad

/-- List-based `HWS_v` combination (`main.tex:832-840`), deduplicated and capped at `pad`. -/
@[expose] def combineHWSList (N T Γ : Graph) (pad : ℕ)
    (tbl : List (ℕ × List ListSig)) (v : ℕ) : List ListSig :=
  let ch := outNeighborsList Γ v
  let raw :=
    if ch.length == 1 then
      ch.flatMap fun q => lookupGWS tbl q
    else
      ch.flatMap fun q₁ =>
        (ch.filter fun q₂ => !(q₁ == q₂)).flatMap fun q₂ =>
          (lookupGWS tbl q₁).flatMap fun σ₁ =>
            (lookupGWS tbl q₂).map fun σ₂ => canonSig T N (σ₁ ++ σ₂)
  (raw.eraseDupsBy fun a b => decide (a = b)).take pad

/-- One signature's contribution to `PopulateGWS` (`main.tex:855-877`). -/
@[expose] def populateOneList (N T : Graph) (v : ℕ) (σ : ListSig) : List ListSig :=
  let outN := outArcsList N v
  let inN := inArcsList N v
  let X := σ.filter fun p => outN.contains p.2
  let rest := σ.filter fun p => !outN.contains p.2
  let Xarcs := X.map Prod.fst
  if X.isEmpty then [canonSig T N σ]
  else
    let elong :=
      if T.distinctVertices.any fun x =>
          let ox := outArcsList T x
          Xarcs.all fun a => ox.contains a
      then inN.map fun e => canonSig T N (rest ++ Xarcs.map fun a => (a, e))
      else []
    let enlarg :=
      ((distinctArcs T).filter fun xy =>
        let oy := outArcsList T xy.2
        (Xarcs.all fun a => oy.contains a) && (oy.all fun a => Xarcs.contains a)).flatMap
        fun xy => inN.map fun e => canonSig T N ((xy, e) :: rest)
    elong ++ enlarg

/-- List-based `PopulateGWS` (`main.tex:854-878`), deduplicated and capped at `pad`. -/
@[expose] def populateGWSList (N T : Graph) (pad : ℕ) (v : ℕ) (hws : List ListSig) :
    List ListSig :=
  ((hws.flatMap fun σ => populateOneList N T v σ).eraseDupsBy fun a b => decide (a = b)).take pad

/-- One bottom-up DP round: evaluate every non-root vertex of `Γ` whose children are already in
`tbl`. -/
@[expose] def dpRound (inst : BinNetInstance) (pad : ℕ)
    (tbl : List (ℕ × List ListSig)) : List (ℕ × List ListSig) :=
  let N := inst.net
  let T := inst.tree
  let Γ := inst.treeExt
  let rΓ := rootList Γ
  let ready := Γ.distinctVertices.filter fun v =>
    !(v == rΓ) && !hasKey tbl v && (outNeighborsList Γ v).all fun q => hasKey tbl q
  let added := ready.map fun v =>
    let gws :=
      if (outNeighborsList Γ v).isEmpty then leafGWSList N T pad v
      else populateGWSList N T pad v (combineHWSList N T Γ pad tbl v)
    (v, gws)
  tbl ++ added

/-- Full bottom-up DP table after `|V(Γ)|` rounds. -/
@[expose] def dpTable (inst : BinNetInstance) (pad : ℕ) : List (ℕ × List ListSig) :=
  (dpRound inst pad)^[inst.treeExt.distinctVertices.length] []

/-- Padded list-based Algorithm 1 decider for `BinNetSoftTreeContainment`. -/
@[expose] def solveSTCPad (p : BinNetInstance × ℕ) : Bool :=
  let inst := p.1
  let pad := p.2
  let N := inst.net
  let T := inst.tree
  checkAssumption1Bool inst &&
    let tbl := dpTable inst pad
    let topVertsN :=
      ((distinctArcs N).filter fun e => (inNeighborsList N e.1).isEmpty).map Prod.snd
    let topArcsT := (distinctArcs T).filter fun a => (inNeighborsList T a.1).isEmpty
    topVertsN.any fun v =>
      (lookupGWS tbl v).any fun σ =>
        let dom := σ.map Prod.fst
        (dom.all fun a => topArcsT.contains a) && (topArcsT.all fun a => dom.contains a)

/-- Explicit formula for `lookupGWS`. -/
theorem lookupGWS_eq_elim (tbl : List (ℕ × List ListSig)) (v : ℕ) :
    lookupGWS tbl v = Option.elim (tbl.find? fun kv => kv.1 == v) [] Prod.snd :=
  rfl

/-- Explicit formula for `hasKey`. -/
theorem hasKey_eq_any (tbl : List (ℕ × List ListSig)) (v : ℕ) :
    hasKey tbl v = tbl.any fun kv => kv.1 == v :=
  rfl

/-- Explicit formula for `leafGWSList`. -/
theorem leafGWSList_eq_take (N T : Graph) (pad : ℕ) (v : ℕ) :
    leafGWSList N T pad v =
      [canonSig T N ((inArcsList T v).flatMap fun a =>
        (inArcsList N v).map fun e => (a, e))].take pad :=
  rfl

/-- Explicit formula for `combineHWSList`. -/
theorem combineHWSList_eq_take (N T Γ : Graph) (pad : ℕ)
    (tbl : List (ℕ × List ListSig)) (v : ℕ) :
    combineHWSList N T Γ pad tbl v =
      let ch := outNeighborsList Γ v
      let raw :=
        if ch.length == 1 then
          ch.flatMap fun q => lookupGWS tbl q
        else
          ch.flatMap fun q₁ =>
            (ch.filter fun q₂ => !(q₁ == q₂)).flatMap fun q₂ =>
              (lookupGWS tbl q₁).flatMap fun σ₁ =>
                (lookupGWS tbl q₂).map fun σ₂ => canonSig T N (σ₁ ++ σ₂)
      (raw.eraseDupsBy fun a b => decide (a = b)).take pad :=
  rfl

/-- Explicit formula for `populateOneList`. -/
theorem populateOneList_eq_ite (N T : Graph) (v : ℕ) (σ : ListSig) :
    populateOneList N T v σ =
      let outN := outArcsList N v
      let inN := inArcsList N v
      let X := σ.filter fun p => outN.contains p.2
      let rest := σ.filter fun p => !outN.contains p.2
      let Xarcs := X.map Prod.fst
      if X.isEmpty then [canonSig T N σ]
      else
        let elong :=
          if T.distinctVertices.any fun x =>
              let ox := outArcsList T x
              Xarcs.all fun a => ox.contains a
          then inN.map fun e => canonSig T N (rest ++ Xarcs.map fun a => (a, e))
          else []
        let enlarg :=
          ((distinctArcs T).filter fun xy =>
            let oy := outArcsList T xy.2
            (Xarcs.all fun a => oy.contains a) && (oy.all fun a => Xarcs.contains a)).flatMap
            fun xy => inN.map fun e => canonSig T N ((xy, e) :: rest)
        elong ++ enlarg :=
  rfl

/-- Explicit formula for `populateGWSList`. -/
theorem populateGWSList_eq_take (N T : Graph) (pad : ℕ) (v : ℕ) (hws : List ListSig) :
    populateGWSList N T pad v hws =
      ((hws.flatMap fun σ => populateOneList N T v σ).eraseDupsBy
        fun a b => decide (a = b)).take pad :=
  rfl

/-- Explicit formula for `dpRound`. -/
theorem dpRound_eq_append (inst : BinNetInstance) (pad : ℕ)
    (tbl : List (ℕ × List ListSig)) :
    dpRound inst pad tbl =
      let N := inst.net
      let T := inst.tree
      let Γ := inst.treeExt
      let rΓ := rootList Γ
      let ready := Γ.distinctVertices.filter fun v =>
        !(v == rΓ) && !hasKey tbl v && (outNeighborsList Γ v).all fun q => hasKey tbl q
      let added := ready.map fun v =>
        let gws :=
          if (outNeighborsList Γ v).isEmpty then leafGWSList N T pad v
          else populateGWSList N T pad v (combineHWSList N T Γ pad tbl v)
        (v, gws)
      tbl ++ added :=
  rfl

/-- Explicit formula for `dpTable`. -/
theorem dpTable_eq_iterate (inst : BinNetInstance) (pad : ℕ) :
    dpTable inst pad = (dpRound inst pad)^[inst.treeExt.distinctVertices.length] [] :=
  rfl

/-- Explicit formula for `solveSTCPad`. -/
theorem solveSTCPad_eq_and (p : BinNetInstance × ℕ) :
    solveSTCPad p =
      (checkAssumption1Bool p.1 &&
        let tbl := dpTable p.1 p.2
        let topVertsN :=
          ((distinctArcs p.1.net).filter fun e => (inNeighborsList p.1.net e.1).isEmpty).map
            Prod.snd
        let topArcsT :=
          (distinctArcs p.1.tree).filter fun a => (inNeighborsList p.1.tree a.1).isEmpty
        topVertsN.any fun v =>
          (lookupGWS tbl v).any fun σ =>
            let dom := σ.map Prod.fst
            (dom.all fun a => topArcsT.contains a) && (topArcsT.all fun a => dom.contains a)) :=
  rfl

/-! ### Polynomial-Time Certificates for `solveSTCPad` -/

private theorem computableInPolyTime_lookupGWS :
    ComputableInPolyTime (fun p : List (ℕ × List ListSig) × ℕ => lookupGWS p.1 p.2)
      (encPair encDPState encNat) encSigTable := by
  unfold lookupGWS
  let encP := encPair encDPState encNat
  have hfind : ComputableInPolyTime
      (fun p : List (ℕ × List ListSig) × ℕ => p.1.find? fun kv => kv.1 == p.2)
      encP (encOption (encPair encNat encSigTable)) :=
    findWithInput (fst encDPState encNat)
      (beq ((fst encNat encSigTable).comp (snd encP (encPair encNat encSigTable)))
        ((snd encDPState encNat).comp (fst encP (encPair encNat encSigTable))))
  exact optionElimWithInput hfind (const [])
    ((snd encNat encSigTable).comp (snd encP (encPair encNat encSigTable)))

private theorem computableInPolyTime_lookupGWS_comp {γ : Type} {encIn : γ ↪ List Bool}
    {t : γ → List (ℕ × List ListSig)} {v : γ → ℕ}
    (ht : ComputableInPolyTime t encIn encDPState)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => lookupGWS (t x) (v x)) encIn encSigTable := by
  simpa only [Function.comp_def] using computableInPolyTime_lookupGWS.comp (ht.prod hv)

private theorem computableInPolyTime_hasKey :
    ComputableInPolyTime (fun p : List (ℕ × List ListSig) × ℕ => hasKey p.1 p.2)
      (encPair encDPState encNat) encBool := by
  unfold hasKey
  let encP := encPair encDPState encNat
  exact anyWithInput (fst encDPState encNat)
    (beq ((fst encNat encSigTable).comp (snd encP (encPair encNat encSigTable)))
      ((snd encDPState encNat).comp (fst encP (encPair encNat encSigTable))))

private theorem computableInPolyTime_hasKey_comp {γ : Type} {encIn : γ ↪ List Bool}
    {t : γ → List (ℕ × List ListSig)} {v : γ → ℕ}
    (ht : ComputableInPolyTime t encIn encDPState)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => hasKey (t x) (v x)) encIn encBool := by
  simpa only [Function.comp_def] using computableInPolyTime_hasKey.comp (ht.prod hv)

private theorem computableInPolyTime_dpNodeInst :
    ComputableInPolyTime
      (fun p : ((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ => p.1.1.1)
      (encPair (encPair (encPair encBinNetInstance encUnary) encDPState) encNat)
      encBinNetInstance :=
  (fst encBinNetInstance encUnary).comp
    ((fst (encPair encBinNetInstance encUnary) encDPState).comp
      (fst (encPair (encPair encBinNetInstance encUnary) encDPState) encNat))

private theorem computableInPolyTime_dpNodePad :
    ComputableInPolyTime
      (fun p : ((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ => p.1.1.2)
      (encPair (encPair (encPair encBinNetInstance encUnary) encDPState) encNat) encUnary :=
  (snd encBinNetInstance encUnary).comp
    ((fst (encPair encBinNetInstance encUnary) encDPState).comp
      (fst (encPair (encPair encBinNetInstance encUnary) encDPState) encNat))

private theorem computableInPolyTime_dpNodeVert :
    ComputableInPolyTime
      (fun p : ((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ => p.2)
      (encPair (encPair (encPair encBinNetInstance encUnary) encDPState) encNat) encNat :=
  snd (encPair (encPair encBinNetInstance encUnary) encDPState) encNat

private theorem computableInPolyTime_leafGWSList :
    ComputableInPolyTime
      (fun p : ((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ =>
        leafGWSList p.1.1.1.net p.1.1.1.tree p.1.1.2 p.2)
      (encPair (encPair (encPair encBinNetInstance encUnary) encDPState) encNat) encSigTable := by
  unfold leafGWSList
  let encIP := encPair encBinNetInstance encUnary
  let encS := encPair encIP encDPState
  let encP := encPair encS encNat
  let encA := encPair encP encArc
  let encE := encPair encA encArc
  have hN := encBinNetInstance_net_polyTime computableInPolyTime_dpNodeInst
  have hT := encBinNetInstance_tree_polyTime computableInPolyTime_dpNodeInst
  have hprod : ComputableInPolyTime
      (fun p : ((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ =>
        (inArcsList p.1.1.1.tree p.2).flatMap fun a =>
          (inArcsList p.1.1.1.net p.2).map fun e => (a, e))
      encP encListSig :=
    flatMapWithInput (computableInPolyTime_inArcsList_comp hT computableInPolyTime_dpNodeVert)
      (mapWith
        (((snd encP encArc).comp (fst encA encArc)).prod (snd encA encArc))
        id'
        (computableInPolyTime_inArcsList_comp (hN.comp (fst encP encArc))
          (computableInPolyTime_dpNodeVert.comp (fst encP encArc))))
  exact listTakeWithInput (cons' (computableInPolyTime_canonSig_comp hT hN hprod) (const []))
    computableInPolyTime_dpNodePad

private theorem computableInPolyTime_combineHWSList :
    ComputableInPolyTime
      (fun p : ((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ =>
        combineHWSList p.1.1.1.net p.1.1.1.tree p.1.1.1.treeExt p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encBinNetInstance encUnary) encDPState) encNat) encSigTable := by
  unfold combineHWSList
  let encIP := encPair encBinNetInstance encUnary
  let encS := encPair encIP encDPState
  let encP := encPair encS encNat
  have hI := computableInPolyTime_dpNodeInst
  have hpad := computableInPolyTime_dpNodePad
  have htbl : ComputableInPolyTime
      (fun p : ((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ => p.1.2) encP encDPState :=
    (snd encIP encDPState).comp (fst encS encNat)
  have hv := computableInPolyTime_dpNodeVert
  have hN := encBinNetInstance_net_polyTime hI
  have hT := encBinNetInstance_tree_polyTime hI
  have hG := encBinNetInstance_treeExt_polyTime hI
  have hch := computableInPolyTime_outNeighborsList_comp hG hv
  have hbr1 : ComputableInPolyTime
      (fun p : ((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ =>
        (outNeighborsList p.1.1.1.treeExt p.2).flatMap fun q => lookupGWS p.1.2 q)
      encP encSigTable :=
    flatMapWithInput hch
      (computableInPolyTime_lookupGWS_comp (htbl.comp (fst encP encNat)) (snd encP encNat))
  have hbr2 : ComputableInPolyTime
      (fun p : ((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ =>
        (outNeighborsList p.1.1.1.treeExt p.2).flatMap fun q₁ =>
          ((outNeighborsList p.1.1.1.treeExt p.2).filter fun q₂ => !(q₁ == q₂)).flatMap fun q₂ =>
            (lookupGWS p.1.2 q₁).flatMap fun σ₁ =>
              (lookupGWS p.1.2 q₂).map fun σ₂ => canonSig p.1.1.1.tree p.1.1.1.net (σ₁ ++ σ₂))
      encP encSigTable := by
    let enc1 := encPair encP encNat
    let enc2 := encPair enc1 encNat
    let enc3 := encPair enc2 encListSig
    let enc4 := encPair enc3 encListSig
    have hch1 : ComputableInPolyTime
        (fun a : (((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ) × ℕ =>
          outNeighborsList a.1.1.1.1.treeExt a.1.2) enc1 (encList encNat) :=
      hch.comp (fst encP encNat)
    have hq2list : ComputableInPolyTime
        (fun a : (((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ) × ℕ =>
          (outNeighborsList a.1.1.1.1.treeExt a.1.2).filter fun q₂ => !(a.2 == q₂))
        enc1 (encList encNat) :=
      filterWithInput hch1
        (bool_not.comp (beq ((snd encP encNat).comp (fst enc1 encNat)) (snd enc1 encNat)))
    have htbl2 : ComputableInPolyTime
        (fun b : ((((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ) × ℕ) × ℕ => b.1.1.1.2)
        enc2 encDPState := htbl.comp ((fst encP encNat).comp (fst enc1 encNat))
    have hq1_2 : ComputableInPolyTime
        (fun b : ((((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ) × ℕ) × ℕ => b.1.2)
        enc2 encNat := (snd encP encNat).comp (fst enc1 encNat)
    have hq2_2 : ComputableInPolyTime
        (fun b : ((((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ) × ℕ) × ℕ => b.2)
        enc2 encNat := snd enc1 encNat
    have hgws1 : ComputableInPolyTime
        (fun b : ((((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ) × ℕ) × ℕ =>
          lookupGWS b.1.1.1.2 b.1.2) enc2 encSigTable :=
      computableInPolyTime_lookupGWS_comp htbl2 hq1_2
    have hgws2 : ComputableInPolyTime
        (fun c : (((((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ) × ℕ) × ℕ) × ListSig =>
          lookupGWS c.1.1.1.1.2 c.1.2) enc3 encSigTable :=
      computableInPolyTime_lookupGWS_comp
        (htbl2.comp (fst enc2 encListSig)) (hq2_2.comp (fst enc2 encListSig))
    have hT4 : ComputableInPolyTime
        (fun d : ((((((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ) × ℕ) × ℕ) ×
            ListSig) × ListSig => d.1.1.1.1.1.1.1.tree) enc4 encGraph :=
      hT.comp ((fst encP encNat).comp ((fst enc1 encNat).comp
        ((fst enc2 encListSig).comp (fst enc3 encListSig))))
    have hN4 : ComputableInPolyTime
        (fun d : ((((((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ) × ℕ) × ℕ) ×
            ListSig) × ListSig => d.1.1.1.1.1.1.1.net) enc4 encGraph :=
      hN.comp ((fst encP encNat).comp ((fst enc1 encNat).comp
        ((fst enc2 encListSig).comp (fst enc3 encListSig))))
    have happ4 : ComputableInPolyTime
        (fun d : ((((((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ) × ℕ) × ℕ) ×
            ListSig) × ListSig => d.1.2 ++ d.2) enc4 encListSig :=
      listAppend' ((snd enc2 encListSig).comp (fst enc3 encListSig)) (snd enc3 encListSig)
    have hinner := mapWith (computableInPolyTime_canonSig_comp hT4 hN4 happ4) id' hgws2
    exact flatMapWithInput hch (flatMapWithInput hq2list (flatMapWithInput hgws1 hinner))
  have hraw := ite (beq ((length_list encNat).comp hch) (const 1)) hbr1 hbr2
  exact listTakeWithInput
    (eraseDupsByWithInput hraw (decide_eq' (fst _ _).snd' (snd _ _))) hpad

private theorem computableInPolyTime_populateOneList :
    ComputableInPolyTime
      (fun p : ((Graph × Graph) × ℕ) × ListSig => populateOneList p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph encGraph) encNat) encListSig) encSigTable := by
  unfold populateOneList
  let encGG := encPair encGraph encGraph
  let encV := encPair encGG encNat
  let encP := encPair encV encListSig
  have hN : ComputableInPolyTime (fun p : ((Graph × Graph) × ℕ) × ListSig => p.1.1.1)
      encP encGraph := (fst encGraph encGraph).comp ((fst encGG encNat).comp (fst encV encListSig))
  have hT : ComputableInPolyTime (fun p : ((Graph × Graph) × ℕ) × ListSig => p.1.1.2)
      encP encGraph := (snd encGraph encGraph).comp ((fst encGG encNat).comp (fst encV encListSig))
  have hv : ComputableInPolyTime (fun p : ((Graph × Graph) × ℕ) × ListSig => p.1.2) encP encNat :=
    (snd encGG encNat).comp (fst encV encListSig)
  have hσ : ComputableInPolyTime (fun p : ((Graph × Graph) × ℕ) × ListSig => p.2)
      encP encListSig := snd encV encListSig
  have houtN := computableInPolyTime_outArcsList_comp hN hv
  have hinN := computableInPolyTime_inArcsList_comp hN hv
  have hX : ComputableInPolyTime
      (fun p : ((Graph × Graph) × ℕ) × ListSig =>
        p.2.filter fun q => (outArcsList p.1.1.1 p.1.2).contains q.2) encP encListSig :=
    filterWithInput hσ
      (contains (houtN.comp (fst encP encSigPair))
        ((snd encArc encArc).comp (snd encP encSigPair)))
  have hrest : ComputableInPolyTime
      (fun p : ((Graph × Graph) × ℕ) × ListSig =>
        p.2.filter fun q => !(outArcsList p.1.1.1 p.1.2).contains q.2) encP encListSig :=
    filterWithInput hσ
      (bool_not.comp (contains (houtN.comp (fst encP encSigPair))
        ((snd encArc encArc).comp (snd encP encSigPair))))
  have hXarcs : ComputableInPolyTime
      (fun p : ((Graph × Graph) × ℕ) × ListSig =>
        (p.2.filter fun q => (outArcsList p.1.1.1 p.1.2).contains q.2).map Prod.fst)
      encP (encList encArc) :=
    mapWith ((fst encArc encArc).comp (snd encP encSigPair)) id' hX
  have hcondElong : ComputableInPolyTime
      (fun p : ((Graph × Graph) × ℕ) × ListSig =>
        p.1.1.2.distinctVertices.any fun x =>
          ((p.2.filter fun q => (outArcsList p.1.1.1 p.1.2).contains q.2).map Prod.fst).all fun a =>
            (outArcsList p.1.1.2 x).contains a) encP encBool := by
    let encX := encPair encP encNat
    let encXA := encPair encX encArc
    have hox := computableInPolyTime_outArcsList_comp
      (hT.comp (fst encP encNat)) (snd encP encNat)
    exact anyWithInput (Graph.computableInPolyTime_distinctVertices.comp hT)
      (poly_allWithInput (hXarcs.comp (fst encP encNat))
        (contains (hox.comp (fst encX encArc)) (snd encX encArc)))
  have helong : ComputableInPolyTime
      (fun p : ((Graph × Graph) × ℕ) × ListSig =>
        if p.1.1.2.distinctVertices.any fun x =>
            ((p.2.filter fun q => (outArcsList p.1.1.1 p.1.2).contains q.2).map Prod.fst).all
              fun a => (outArcsList p.1.1.2 x).contains a
        then (inArcsList p.1.1.1 p.1.2).map fun e =>
          canonSig p.1.1.2 p.1.1.1
            ((p.2.filter fun q => !(outArcsList p.1.1.1 p.1.2).contains q.2) ++
              ((p.2.filter fun q => (outArcsList p.1.1.1 p.1.2).contains q.2).map Prod.fst).map
                fun a => (a, e))
        else []) encP encSigTable := by
    let encE := encPair encP encArc
    let encEA := encPair encE encArc
    have hmapA : ComputableInPolyTime
        (fun q : (((Graph × Graph) × ℕ) × ListSig) × (ℕ × ℕ) =>
          ((q.1.2.filter fun p => (outArcsList q.1.1.1.1 q.1.1.2).contains p.2).map Prod.fst).map
            fun a => (a, q.2)) encE encListSig :=
      mapWith ((snd encE encArc).prod ((snd encP encArc).comp (fst encE encArc))) id'
        (hXarcs.comp (fst encP encArc))
    exact ite hcondElong
      (mapWith
        (computableInPolyTime_canonSig_comp (hT.comp (fst encP encArc)) (hN.comp (fst encP encArc))
          (listAppend' (hrest.comp (fst encP encArc)) hmapA))
        id' hinN)
      (const [])
  have henlarg : ComputableInPolyTime
      (fun p : ((Graph × Graph) × ℕ) × ListSig =>
        ((distinctArcs p.1.1.2).filter fun xy =>
          let oy := outArcsList p.1.1.2 xy.2
          let xa := (p.2.filter fun q => (outArcsList p.1.1.1 p.1.2).contains q.2).map Prod.fst
          (xa.all fun a => oy.contains a) && (oy.all fun a => xa.contains a)).flatMap
          fun xy => (inArcsList p.1.1.1 p.1.2).map fun e =>
            canonSig p.1.1.2 p.1.1.1
              ((xy, e) :: p.2.filter fun q => !(outArcsList p.1.1.1 p.1.2).contains q.2))
      encP encSigTable := by
    let encXY := encPair encP encArc
    let encXYE := encPair encXY encArc
    have hoy := computableInPolyTime_outArcsList_comp
      (hT.comp (fst encP encArc)) ((snd encNat encNat).comp (snd encP encArc))
    have hxaXY := hXarcs.comp (fst encP encArc)
    have hfiltXY : ComputableInPolyTime
        (fun p : ((Graph × Graph) × ℕ) × ListSig =>
          (distinctArcs p.1.1.2).filter fun xy =>
            let oy := outArcsList p.1.1.2 xy.2
            let xa := (p.2.filter fun q => (outArcsList p.1.1.1 p.1.2).contains q.2).map Prod.fst
            (xa.all fun a => oy.contains a) && (oy.all fun a => xa.contains a))
        encP (encList encArc) :=
      filterWithInput (computableInPolyTime_distinctArcs.comp hT)
        (bool_and'
          (poly_allWithInput hxaXY (contains (hoy.comp (fst encXY encArc)) (snd encXY encArc)))
          (poly_allWithInput hoy (contains (hxaXY.comp (fst encXY encArc)) (snd encXY encArc))))
    have hT3 := hT.comp ((fst encP encArc).comp (fst encXY encArc))
    have hN3 := hN.comp ((fst encP encArc).comp (fst encXY encArc))
    have hxy3 : ComputableInPolyTime
        (fun r : ((((Graph × Graph) × ℕ) × ListSig) × (ℕ × ℕ)) × (ℕ × ℕ) => r.1.2)
        encXYE encArc := (snd encP encArc).comp (fst encXY encArc)
    have he3 : ComputableInPolyTime
        (fun r : ((((Graph × Graph) × ℕ) × ListSig) × (ℕ × ℕ)) × (ℕ × ℕ) => r.2)
        encXYE encArc := snd encXY encArc
    have hcons3 : ComputableInPolyTime
        (fun r : ((((Graph × Graph) × ℕ) × ListSig) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          (r.1.2, r.2) :: r.1.1.2.filter fun q => !(outArcsList r.1.1.1.1.1 r.1.1.1.2).contains q.2)
        encXYE encListSig :=
      cons' (hxy3.prod he3) (hrest.comp ((fst encP encArc).comp (fst encXY encArc)))
    exact flatMapWithInput hfiltXY
      (mapWith (computableInPolyTime_canonSig_comp hT3 hN3 hcons3) id'
        (hinN.comp (fst encP encArc)))
  exact ite ((listIsEmpty (encA := encSigPair)).comp hX)
    (cons' (computableInPolyTime_canonSig_comp hT hN hσ) (const []))
    (listAppend' helong henlarg)

private theorem computableInPolyTime_populateGWSList :
    ComputableInPolyTime
      (fun p : ((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ =>
        populateGWSList p.1.1.1.net p.1.1.1.tree p.1.1.2 p.2
          (combineHWSList p.1.1.1.net p.1.1.1.tree p.1.1.1.treeExt p.1.1.2 p.1.2 p.2))
      (encPair (encPair (encPair encBinNetInstance encUnary) encDPState) encNat) encSigTable := by
  unfold populateGWSList
  let encIP := encPair encBinNetInstance encUnary
  let encS := encPair encIP encDPState
  let encP := encPair encS encNat
  let encQ := encPair encP encListSig
  have hI := computableInPolyTime_dpNodeInst
  have hpad := computableInPolyTime_dpNodePad
  have hv := computableInPolyTime_dpNodeVert
  have hN := encBinNetInstance_net_polyTime hI
  have hT := encBinNetInstance_tree_polyTime hI
  have hflat : ComputableInPolyTime
      (fun p : ((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ =>
        (combineHWSList p.1.1.1.net p.1.1.1.tree p.1.1.1.treeExt p.1.1.2 p.1.2 p.2).flatMap
          fun σ => populateOneList p.1.1.1.net p.1.1.1.tree p.2 σ)
      encP encSigTable :=
    flatMapWithInput computableInPolyTime_combineHWSList
      (by
        simpa only [Function.comp_def] using
          computableInPolyTime_populateOneList.comp
            ((((hN.comp (fst encP encListSig)).prod (hT.comp (fst encP encListSig))).prod
              (hv.comp (fst encP encListSig))).prod (snd encP encListSig)))
  exact listTakeWithInput
    (eraseDupsByWithInput hflat (decide_eq' (fst _ _).snd' (snd _ _))) hpad

private theorem computableInPolyTime_dpRound :
    ComputableInPolyTime
      (fun q : (BinNetInstance × ℕ) × List (ℕ × List ListSig) => dpRound q.1.1 q.1.2 q.2)
      (encPair (encPair encBinNetInstance encUnary) encDPState) encDPState := by
  unfold dpRound
  let encIP := encPair encBinNetInstance encUnary
  let encS := encPair encIP encDPState
  let encP := encPair encS encNat
  have hI : ComputableInPolyTime (fun q : (BinNetInstance × ℕ) × List (ℕ × List ListSig) => q.1.1)
      encS encBinNetInstance := (fst encBinNetInstance encUnary).comp (fst encIP encDPState)
  have hG := encBinNetInstance_treeExt_polyTime hI
  have htbl : ComputableInPolyTime
      (fun q : (BinNetInstance × ℕ) × List (ℕ × List ListSig) => q.2) encS encDPState :=
    snd encIP encDPState
  have hG_P := hG.comp (fst encS encNat)
  have htbl_P := htbl.comp (fst encS encNat)
  have hv_P : ComputableInPolyTime
      (fun p : ((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ => p.2) encP encNat :=
    snd encS encNat
  have hready : ComputableInPolyTime
      (fun q : (BinNetInstance × ℕ) × List (ℕ × List ListSig) =>
        q.1.1.treeExt.distinctVertices.filter fun v =>
          !(v == rootList q.1.1.treeExt) && !hasKey q.2 v &&
            (outNeighborsList q.1.1.treeExt v).all fun c => hasKey q.2 c)
      encS (encList encNat) :=
    filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hG)
      (bool_and'
        (bool_and'
          (bool_not.comp (beq hv_P (computableInPolyTime_rootList.comp hG_P)))
          (bool_not.comp (computableInPolyTime_hasKey_comp htbl_P hv_P)))
        (poly_allWithInput (computableInPolyTime_outNeighborsList_comp hG_P hv_P)
          (computableInPolyTime_hasKey_comp (htbl_P.comp (fst encP encNat)) (snd encP encNat))))
  have hgws : ComputableInPolyTime
      (fun p : ((BinNetInstance × ℕ) × List (ℕ × List ListSig)) × ℕ =>
        if (outNeighborsList p.1.1.1.treeExt p.2).isEmpty then
          leafGWSList p.1.1.1.net p.1.1.1.tree p.1.1.2 p.2
        else
          populateGWSList p.1.1.1.net p.1.1.1.tree p.1.1.2 p.2
            (combineHWSList p.1.1.1.net p.1.1.1.tree p.1.1.1.treeExt p.1.1.2 p.1.2 p.2))
      encP encSigTable :=
    ite ((listIsEmpty (encA := encNat)).comp (computableInPolyTime_outNeighborsList_comp hG_P hv_P))
      computableInPolyTime_leafGWSList computableInPolyTime_populateGWSList
  exact listAppend' htbl (mapWith (hv_P.prod hgws) id' hready)

/-- Size and canonicity invariant for intermediate `dpRound` states. -/
structure ValidDPState (inst : BinNetInstance) (pad : ℕ)
    (tbl : List (ℕ × List ListSig)) : Prop where
  /-- Keys are duplicate-free. -/
  nodup_keys : (tbl.map Prod.fst).Nodup
  /-- Keys belong to `inst.treeExt.distinctVertices`. -/
  mem_verts : ∀ kv ∈ tbl, kv.1 ∈ inst.treeExt.distinctVertices
  /-- Every stored table has length at most `pad`. -/
  card_le : ∀ kv ∈ tbl, kv.2.length ≤ pad
  /-- Every stored signature is canonical. -/
  all_canon : ∀ kv ∈ tbl, ∀ σ ∈ kv.2, canonSig inst.tree inst.net σ = σ

theorem validDPState_nil (inst : BinNetInstance) (pad : ℕ) :
    ValidDPState inst pad [] :=
  ⟨List.nodup_nil, by simp, by simp, by simp⟩

theorem validDPState_dpRound {inst : BinNetInstance} {pad : ℕ}
    {tbl : List (ℕ × List ListSig)} (h : ValidDPState inst pad tbl) :
    ValidDPState inst pad (dpRound inst pad tbl) := by
  unfold dpRound
  dsimp only
  set ready := inst.treeExt.distinctVertices.filter fun v =>
    !(v == rootList inst.treeExt) && !hasKey tbl v &&
      (outNeighborsList inst.treeExt v).all fun q => hasKey tbl q
  have hready_nd : ready.Nodup := inst.treeExt.nodup_distinctVertices.filter _
  have hready_fresh : ∀ v ∈ ready, v ∉ tbl.map Prod.fst := by
    intro v hv hmem
    rw [List.mem_filter, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hmem
    have hhk : hasKey tbl kv.1 = true := List.any_eq_true.mpr ⟨kv, hkv, beq_self_eq_true _⟩
    rw [hhk] at hv; simp at hv
  have hadded_canon : ∀ v, ∀ σ ∈
      (if (outNeighborsList inst.treeExt v).isEmpty then leafGWSList inst.net inst.tree pad v
       else populateGWSList inst.net inst.tree pad v
         (combineHWSList inst.net inst.tree inst.treeExt pad tbl v)),
      canonSig inst.tree inst.net σ = σ := by
    intro v σ hσ
    split_ifs at hσ
    · have hm := List.mem_of_mem_take hσ
      rw [List.mem_singleton] at hm
      rw [hm]; exact canonSig_idem _ _ _
    · have hm := (List.mem_eraseDupsBy_eq).mp (List.mem_of_mem_take hσ)
      obtain ⟨τ, _, hσ1⟩ := List.mem_flatMap.mp hm
      unfold populateOneList at hσ1
      dsimp only at hσ1
      split_ifs at hσ1
      · rw [List.mem_singleton] at hσ1; rw [hσ1]; exact canonSig_idem _ _ _
      · rcases List.mem_append.mp hσ1 with hel | hen
        · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hel; exact canonSig_idem _ _ _
        · obtain ⟨xy, _, h2⟩ := List.mem_flatMap.mp hen
          obtain ⟨e, _, rfl⟩ := List.mem_map.mp h2; exact canonSig_idem _ _ _
      · rcases List.mem_append.mp hσ1 with hel | hen
        · simp at hel
        · obtain ⟨xy, _, h2⟩ := List.mem_flatMap.mp hen
          obtain ⟨e, _, rfl⟩ := List.mem_map.mp h2; exact canonSig_idem _ _ _
  have hadded_len : ∀ v,
      (if (outNeighborsList inst.treeExt v).isEmpty then leafGWSList inst.net inst.tree pad v
       else populateGWSList inst.net inst.tree pad v
         (combineHWSList inst.net inst.tree inst.treeExt pad tbl v)).length ≤ pad := by
    intro v; split_ifs <;> [unfold leafGWSList; unfold populateGWSList] <;>
      rw [List.length_take] <;> exact Nat.min_le_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.map_append, List.map_map, Function.comp_def, List.map_id', List.nodup_append]
    exact ⟨h.nodup_keys, hready_nd, fun a ha b hb hab => hready_fresh b hb (hab ▸ ha)⟩
  · intro kv hkv
    rcases List.mem_append.mp hkv with h1 | h2
    · exact h.mem_verts kv h1
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h2
      exact (List.mem_filter.mp hv).1
  · intro kv hkv
    rcases List.mem_append.mp hkv with h1 | h2
    · exact h.card_le kv h1
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h2
      exact hadded_len v
  · intro kv hkv σ hσ
    rcases List.mem_append.mp hkv with h1 | h2
    · exact h.all_canon kv h1 σ hσ
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h2
      exact hadded_canon v σ hσ

private theorem length_encDPState_of_valid {inst : BinNetInstance} {pad : ℕ}
    {tbl : List (ℕ × List ListSig)} (h : ValidDPState inst pad tbl) :
    let LV := (encList encNat inst.treeExt.distinctVertices).length
    let L := (encList encArc (distinctArcs inst.tree)).length +
      (encList encArc (distinctArcs inst.net)).length + 1
    (encDPState tbl).length ≤ LV * (2 * (2 * LV + 1 + pad * (2 * (L * (6 * L + 3)) + 1)) + 1) := by
  intro LV L
  have htbl_len : tbl.length ≤ LV := by
    have h1 : (tbl.map Prod.fst).length ≤ inst.treeExt.distinctVertices.length := by
      rw [← List.toFinset_card_of_nodup h.nodup_keys,
        ← List.toFinset_card_of_nodup inst.treeExt.nodup_distinctVertices]
      refine Finset.card_le_card fun v hv => ?_
      obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact List.mem_toFinset.mpr (h.mem_verts kv hkv)
    rw [List.length_map] at h1
    exact h1.trans (length_le_length_encList encNat inst.treeExt.distinctVertices)
  have hel : ∀ kv ∈ tbl, (encPair encNat encSigTable kv).length ≤
      2 * LV + 1 + pad * (2 * (L * (6 * L + 3)) + 1) := by
    intro kv hkv
    have hv : (encNat kv.1).length ≤ LV :=
      SizedListEncoding.length_elem_le (encA := encNat) (encL := encList encNat) _ kv.1
        (h.mem_verts kv hkv)
    have hsig : ∀ σ ∈ kv.2, (encListSig σ).length ≤ L * (6 * L + 3) := fun σ hσ => by
      rw [← h.all_canon kv hkv σ hσ]
      exact length_encListSig_canonSig_le inst.tree inst.net σ
    have htab : (encSigTable kv.2).length ≤ pad * (2 * (L * (6 * L + 3)) + 1) :=
      (length_encList_le encListSig kv.2 hsig).trans
        (Nat.mul_le_mul_right _ (h.card_le kv hkv))
    simp only [length_encPair]
    omega
  exact (length_encList_le (encPair encNat encSigTable) tbl hel).trans
    (Nat.mul_le_mul_right _ htbl_len)

private theorem computableInPolyTime_dpTable :
    ComputableInPolyTime (fun p : BinNetInstance × ℕ => dpTable p.1 p.2)
      (encPair encBinNetInstance encUnary) encDPState := by
  unfold dpTable
  let encP := encPair encBinNetInstance encUnary
  have hI : ComputableInPolyTime (fun p : BinNetInstance × ℕ => p.1) encP encBinNetInstance :=
    fst encBinNetInstance encUnary
  have hpad : ComputableInPolyTime (fun p : BinNetInstance × ℕ => p.2) encP encUnary :=
    snd encBinNetInstance encUnary
  have hN := encBinNetInstance_net_polyTime hI
  have hT := encBinNetInstance_tree_polyTime hI
  have hG := encBinNetInstance_treeExt_polyTime hI
  have hV : ComputableInPolyTime (fun p : BinNetInstance × ℕ => p.1.treeExt.distinctVertices)
      encP (encList encNat) := by
    simpa only [Function.comp_def] using Graph.computableInPolyTime_distinctVertices.comp hG
  have hcnt : ComputableInPolyTime
      (fun p : BinNetInstance × ℕ => p.1.treeExt.distinctVertices.length) encP encUnary := by
    simpa only [Function.comp_def] using (length_list encNat).comp hV
  have hAT' : ComputableInPolyTime (fun p : BinNetInstance × ℕ => distinctArcs p.1.tree)
      encP (encList encArc) := by
    simpa only [Function.comp_def] using computableInPolyTime_distinctArcs.comp hT
  have hAN' : ComputableInPolyTime (fun p : BinNetInstance × ℕ => distinctArcs p.1.net)
      encP (encList encArc) := by
    simpa only [Function.comp_def] using computableInPolyTime_distinctArcs.comp hN
  have hLV : PolyBounded (fun p : BinNetInstance × ℕ => (encP p).length)
      (fun p => (encList encNat p.1.treeExt.distinctVertices).length) := hV.polyBounded_length
  have hL : PolyBounded (fun p : BinNetInstance × ℕ => (encP p).length)
      (fun p => (encList encArc (distinctArcs p.1.tree)).length +
        (encList encArc (distinctArcs p.1.net)).length + 1) :=
    (hAT'.polyBounded_length.add hAN'.polyBounded_length).add (PolyBounded.const 1)
  have hpadB : PolyBounded (fun p : BinNetInstance × ℕ => (encP p).length) (fun p => p.2) :=
    hpad.polyBounded
  have hS1 := ((PolyBounded.const 2).mul
    (hL.mul (((PolyBounded.const 6).mul hL).add (PolyBounded.const 3)))).add (PolyBounded.const 1)
  have hS2 := (((PolyBounded.const 2).mul hLV).add (PolyBounded.const 1)).add (hpadB.mul hS1)
  have hB := hLV.mul (((PolyBounded.const 2).mul hS2).add (PolyBounded.const 1))
  have hres := iterateWith (encPar := encP) (par := id)
    (count := fun p : BinNetInstance × ℕ => p.1.treeExt.distinctVertices.length)
    (init := fun _ => ([] : List (ℕ × List ListSig)))
    (step := fun p tbl => dpRound p.1 p.2 tbl)
    id' hcnt (const []) computableInPolyTime_dpRound hB (fun p i hi => by
      clear hi
      have hinv : ValidDPState p.1 p.2 ((dpRound p.1 p.2)^[i] []) := by
        induction i with
        | zero => exact validDPState_nil p.1 p.2
        | succ i ih => rw [Function.iterate_succ_apply']; exact validDPState_dpRound ih
      simpa only [id_eq] using length_encDPState_of_valid hinv)
  simpa only [id_eq] using hres

theorem computableInPolyTime_solveSTCPad :
    ComputableInPolyTime solveSTCPad (encPair encBinNetInstance encUnary) encBool := by
  unfold solveSTCPad
  let encP := encPair encBinNetInstance encUnary
  let encPV := encPair encP encNat
  let encPVS := encPair encPV encListSig
  let encPVSA := encPair encPVS encArc
  have hI : ComputableInPolyTime (fun p : BinNetInstance × ℕ => p.1) encP encBinNetInstance :=
    fst encBinNetInstance encUnary
  have hN := encBinNetInstance_net_polyTime hI
  have hT := encBinNetInstance_tree_polyTime hI
  have htopN : ComputableInPolyTime
      (fun p : BinNetInstance × ℕ =>
        ((distinctArcs p.1.net).filter fun e => (inNeighborsList p.1.net e.1).isEmpty).map Prod.snd)
      encP (encList encNat) :=
    mapWith ((snd encNat encNat).comp (snd encP encArc)) id'
      (filterWithInput (computableInPolyTime_distinctArcs.comp hN)
        ((listIsEmpty (encA := encNat)).comp
          (computableInPolyTime_inNeighborsList_comp (hN.comp (fst encP encArc))
            ((fst encNat encNat).comp (snd encP encArc)))))
  have htopT : ComputableInPolyTime
      (fun p : BinNetInstance × ℕ =>
        (distinctArcs p.1.tree).filter fun a => (inNeighborsList p.1.tree a.1).isEmpty)
      encP (encList encArc) :=
    filterWithInput (computableInPolyTime_distinctArcs.comp hT)
      ((listIsEmpty (encA := encNat)).comp
        (computableInPolyTime_inNeighborsList_comp (hT.comp (fst encP encArc))
          ((fst encNat encNat).comp (snd encP encArc))))
  have hgws := computableInPolyTime_lookupGWS_comp
    (computableInPolyTime_dpTable.comp (fst encP encNat)) (snd encP encNat)
  have hdom : ComputableInPolyTime
      (fun q : ((BinNetInstance × ℕ) × ℕ) × ListSig => q.2.map Prod.fst) encPVS (encList encArc) :=
    mapWith ((fst encArc encArc).comp (snd encPVS encSigPair)) id' (snd encPV encListSig)
  have htopT_PVS := htopT.comp ((fst encP encNat).comp (fst encPV encListSig))
  have hmatch : ComputableInPolyTime
      (fun q : ((BinNetInstance × ℕ) × ℕ) × ListSig =>
        ((q.2.map Prod.fst).all fun a =>
            ((distinctArcs q.1.1.1.tree).filter fun b =>
              (inNeighborsList q.1.1.1.tree b.1).isEmpty).contains a) &&
          (((distinctArcs q.1.1.1.tree).filter fun b =>
              (inNeighborsList q.1.1.1.tree b.1).isEmpty).all fun a =>
            (q.2.map Prod.fst).contains a))
      encPVS encBool :=
    bool_and'
      (poly_allWithInput hdom (contains (htopT_PVS.comp (fst encPVS encArc)) (snd encPVS encArc)))
      (poly_allWithInput htopT_PVS (contains (hdom.comp (fst encPVS encArc)) (snd encPVS encArc)))
  exact bool_and' (computableInPolyTime_checkAssumption1Bool.comp hI)
    (anyWithInput htopN (anyWithInput hgws hmatch))

end Papers.arxiv_2511_20771

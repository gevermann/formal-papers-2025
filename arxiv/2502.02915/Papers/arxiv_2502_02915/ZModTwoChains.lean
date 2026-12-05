module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2502_02915.Homology

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Card

/-!
# `ZMod 2` Edge Identification, All-Ones Chains, and Modular Reduction

Orientation independence of `Chain₁ Γ (ZMod 2)` (`R:caset2`), undirected edge-subset submodules
`edgeSubmodChain`, canonical all-ones chains `allOnes`, `allOnesO`, `allOnesT`, `allOnesOT`,
`allOnesOTChain`, and reduction modulo `t` (`modCast`).

## Main declarations

* `dartChain_rev_zmodTwo`, `edgeDartChain`, `edgeDartChain_edge`, `chain₁ZModTwoEquivEdge`,
  `chain₁ZModTwoEquivEdge_dartChain`, `chain₁ZModTwoEquivEdge_edgeDartChain`,
  `chain₁ZModTwoEquivEdge_edge_eq_chainEquivFun`: orientation-free identification of
  `Chain₁ Γ (ZMod 2)` with `Γ.Edge → ZMod 2` (`R:caset2`).
* `edgeSubmodChain`, `edgeSubmodChain_def`, `submodChain_zmodTwo_eq_edgeSubmodChain`,
  `mem_edgeSubmodChain_iff`, `edgeSubmodChainEquivFun`: undirected edge-subset submodules over
  `ZMod 2`.
* `allOnes`, `allOnes_def`, `allOnesO`, `allOnesO_def`, `allOnesO_zmodTwo_eq_allOnes`,
  `allOnesT`, `allOnesT_def`, `allOnesOT`, `allOnesOT_def`, `allOnesOTChain`,
  `allOnesOTChain_def`: canonical all-ones chains and co-tree restrictions.
* `modCast`, `modCast_dartChain`, `chainEquivFun_modCast`, `boundary₁_modCast`,
  `modCast_mem_homology₁`: reduction modulo `t` of integral 1-chains and homology invariance.

## Source correspondence

Source file: `CountingEuerian.tex`:
* Section 2.1: `dartChain_rev_zmodTwo`, `chain₁ZModTwoEquivEdge`,
  `edgeSubmodChain`.
* Section 3 (line 257): `modCast`, `modCast_mem_homology₁`.
* Section 4 (lines 402, 473): `allOnes`, `allOnesO`, `allOnesT`, `allOnesOT`, `allOnesOTChain`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_02915

open Finset TauCeti TauCeti.SerreGraph

/-- Over `ZMod 2`, negation on `Chain₁ Γ (ZMod 2)` is the identity. -/
@[simp]
theorem neg_chain₁_zmodTwo (Γ : SerreGraph) [DecidableEq Γ.E] (x : Chain₁ Γ (ZMod 2)) :
    -x = x := by
  rw [← neg_one_smul (ZMod 2), show (-1 : ZMod 2) = 1 by decide, one_smul]

/-- Over `ZMod 2`, reversing a dart leaves its 1-chain unchanged. -/
theorem dartChain_rev_zmodTwo (Γ : SerreGraph) [DecidableEq Γ.E] (e : Γ.E) :
    dartChain Γ (ZMod 2) (Γ.rev e) = dartChain Γ (ZMod 2) e := by
  rw [dartChain_rev, neg_chain₁_zmodTwo]

/-- Over `ZMod 2`, each undirected edge determines a canonical 1-chain. -/
noncomputable def edgeDartChain (Γ : SerreGraph) [DecidableEq Γ.E] (q : Γ.Edge) :
    Chain₁ Γ (ZMod 2) :=
  dartChain Γ (ZMod 2) (edgeRep Γ q)

/-- Unfolding `edgeDartChain` on `Γ.edge e` yields `dartChain Γ (ZMod 2) e`. -/
@[simp]
theorem edgeDartChain_edge (Γ : SerreGraph) [DecidableEq Γ.E] (e : Γ.E) :
    edgeDartChain Γ (Γ.edge e) = dartChain Γ (ZMod 2) e := by
  rcases (Γ.edge_eq_iff (edgeRep Γ (Γ.edge e)) e).mp (edge_edgeRep Γ (Γ.edge e)) with h | h
  · rw [edgeDartChain, h]
  · rw [edgeDartChain, h, dartChain_rev_zmodTwo]

private noncomputable def chainToEdgeZModTwoLM (Γ : SerreGraph) :
    (Γ.E → ZMod 2) →ₗ[ZMod 2] (Γ.Edge → ZMod 2) where
  toFun c q := c (edgeRep Γ q) + c (Γ.rev (edgeRep Γ q))
  map_add' _ _ := by ext q; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by ext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private theorem chainToEdgeZModTwoLM_edge (Γ : SerreGraph) (c : Γ.E → ZMod 2) (e : Γ.E) :
    chainToEdgeZModTwoLM Γ c (Γ.edge e) = c e + c (Γ.rev e) := by
  rcases (Γ.edge_eq_iff (edgeRep Γ (Γ.edge e)) e).mp (edge_edgeRep Γ (Γ.edge e)) with h | h
  · simp [chainToEdgeZModTwoLM, h]
  · simp [chainToEdgeZModTwoLM, h, add_comm]

private theorem freeEdgeRelation_le_ker_chainToEdgeZModTwoLM (Γ : SerreGraph)
    [DecidableEq Γ.E] :
    freeEdgeRelation Γ (ZMod 2) ≤ LinearMap.ker (chainToEdgeZModTwoLM Γ) := by
  rw [freeEdgeRelation_def, Submodule.span_le]
  rintro x ⟨e, rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]; ext q
  obtain ⟨d, rfl⟩ := Γ.edge_surjective q
  change chainToEdgeZModTwoLM Γ
    (Pi.single e (1 : ZMod 2) + Pi.single (Γ.rev e) (1 : ZMod 2)) (Γ.edge d) = 0
  rw [chainToEdgeZModTwoLM_edge]
  simp only [Pi.add_apply, Pi.single_apply]
  have h1 : d = e ↔ Γ.rev d = Γ.rev e := ⟨congrArg Γ.rev, fun h => Γ.rev_injective h⟩
  have h2 : d = Γ.rev e ↔ Γ.rev d = e := by
    rw [← Γ.rev_rev e]; exact ⟨fun h => by rw [h, Γ.rev_rev], fun h => by rw [← h, Γ.rev_rev]⟩
  simp only [h1, h2]; split_ifs <;> decide

private theorem chainToEdgeZModTwoLM_single (Γ : SerreGraph) [DecidableEq Γ.E]
    [DecidableEq Γ.Edge] (e : Γ.E) (q : Γ.Edge) :
    chainToEdgeZModTwoLM Γ (Pi.single e (1 : ZMod 2)) q =
      (Pi.single (Γ.edge e) (1 : ZMod 2) : Γ.Edge → ZMod 2) q := by
  obtain ⟨d, rfl⟩ := Γ.edge_surjective q
  rw [chainToEdgeZModTwoLM_edge, Pi.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases hq : Γ.edge d = Γ.edge e
  · simp only [hq, ↓reduceIte]
    rcases (Γ.edge_eq_iff d e).mp hq with rfl | rfl
    · simp [Γ.rev_ne]
    · simp [Γ.rev_ne]
  · simp only [hq, ↓reduceIte]
    have hne := (Γ.edge_eq_iff d e).not.mp hq
    push Not at hne
    have hne2 : Γ.rev d ≠ e := fun h => hne.2 (by rw [← h, Γ.rev_rev])
    simp [hne.1, hne2]

/-- Canonical linear isomorphism `Chain₁ Γ (ZMod 2) ≃ₗ[ZMod 2] (Γ.Edge → ZMod 2)`
independent of orientation. -/
noncomputable def chain₁ZModTwoEquivEdge (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] : Chain₁ Γ (ZMod 2) ≃ₗ[ZMod 2] (Γ.Edge → ZMod 2) :=
  let fwd : Chain₁ Γ (ZMod 2) →ₗ[ZMod 2] (Γ.Edge → ZMod 2) :=
    (freeEdgeRelation Γ (ZMod 2)).liftQ (chainToEdgeZModTwoLM Γ)
      (freeEdgeRelation_le_ker_chainToEdgeZModTwoLM Γ)
  let bwd : (Γ.Edge → ZMod 2) →ₗ[ZMod 2] Chain₁ Γ (ZMod 2) :=
    { toFun := fun f => ∑ q : Γ.Edge, f q • edgeDartChain Γ q
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [Finset.smul_sum, smul_smul] }
  LinearEquiv.ofLinearMap fwd bwd
    (by
      classical
      refine LinearMap.ext fun f => funext fun q => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single q]
      · obtain ⟨e, rfl⟩ := Γ.edge_surjective q
        rw [edgeDartChain_edge, dartChain_def]
        have hfwd : fwd (chainMk Γ (ZMod 2) (Pi.single e (1 : ZMod 2))) (Γ.edge e) =
            chainToEdgeZModTwoLM Γ (Pi.single e (1 : ZMod 2)) (Γ.edge e) := rfl
        rw [hfwd, chainToEdgeZModTwoLM_single]; simp
      · intro q' _ hq; obtain ⟨e', rfl⟩ := Γ.edge_surjective q'
        rw [edgeDartChain_edge, dartChain_def]
        have hfwd : fwd (chainMk Γ (ZMod 2) (Pi.single e' (1 : ZMod 2))) q =
            chainToEdgeZModTwoLM Γ (Pi.single e' (1 : ZMod 2)) q := rfl
        rw [hfwd, chainToEdgeZModTwoLM_single]; simp [hq.symm]
      · simp)
    (by
      refine (freeEdgeRelation Γ (ZMod 2)).quot_hom_ext _ LinearMap.id fun c => ?_
      have hc : chainMk Γ (ZMod 2) c = ∑ e : Γ.E, c e • dartChain Γ (ZMod 2) e := by
        have : c = ∑ e : Γ.E, c e • Pi.single e (1 : ZMod 2) := by
          ext d; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [this]
        rw [map_sum]; simp [dartChain_def]
      change bwd (fwd (chainMk Γ (ZMod 2) c)) = chainMk Γ (ZMod 2) c
      rw [hc, map_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, map_smul]; congr 1
      classical
      simp only [bwd, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (Γ.edge e)]
      · have hfwd : fwd (dartChain Γ (ZMod 2) e) (Γ.edge e) =
            chainToEdgeZModTwoLM Γ (Pi.single e (1 : ZMod 2)) (Γ.edge e) := rfl
        rw [hfwd, chainToEdgeZModTwoLM_single]; simp
      · intro q _ hq
        have hfwd : fwd (dartChain Γ (ZMod 2) e) q =
            chainToEdgeZModTwoLM Γ (Pi.single e (1 : ZMod 2)) q := rfl
        rw [hfwd, chainToEdgeZModTwoLM_single]; simp [hq.symm]
      · simp)

@[simp]
theorem chain₁ZModTwoEquivEdge_dartChain (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.Edge] (e : Γ.E) :
    chain₁ZModTwoEquivEdge Γ (dartChain Γ (ZMod 2) e) = Pi.single (Γ.edge e) (1 : ZMod 2) := by
  ext q
  change chainToEdgeZModTwoLM Γ (Pi.single e (1 : ZMod 2)) q = _
  exact chainToEdgeZModTwoLM_single Γ e q

@[simp]
theorem chain₁ZModTwoEquivEdge_edgeDartChain (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.Edge] (q : Γ.Edge) :
    chain₁ZModTwoEquivEdge Γ (edgeDartChain Γ q) = Pi.single q (1 : ZMod 2) := by
  obtain ⟨e, rfl⟩ := Γ.edge_surjective q
  rw [edgeDartChain_edge, chain₁ZModTwoEquivEdge_dartChain]

/-- Over `ZMod 2`, `chain₁ZModTwoEquivEdge` agrees with `chainEquivFun` for any orientation `O`. -/
theorem chain₁ZModTwoEquivEdge_edge_eq_chainEquivFun (Γ : SerreGraph) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge]
    (α : Chain₁ Γ (ZMod 2)) (e : O) :
    chain₁ZModTwoEquivEdge Γ α (Γ.edge e.1) = chainEquivFun Γ hO (ZMod 2) α e := by
  induction α using chain₁_induction_on with | h c =>
  rw [chainEquivFun_chainMk]
  change chainToEdgeZModTwoLM Γ c (Γ.edge e.1) = c e.1 - c (Γ.rev e.1)
  rw [chainToEdgeZModTwoLM_edge, sub_eq_add_neg, CharTwo.neg_eq]

/-- Over `ZMod 2`, the submodule `M_2(S)` associated to an undirected edge subset `S ⊆ Γ.Edge`. -/
noncomputable def edgeSubmodChain (Γ : SerreGraph) [DecidableEq Γ.E] (S : Set Γ.Edge) :
    Submodule (ZMod 2) (Chain₁ Γ (ZMod 2)) :=
  Submodule.span (ZMod 2) (edgeDartChain Γ '' S)

/-- Unfolding characterization of `edgeSubmodChain`. -/
theorem edgeSubmodChain_def (Γ : SerreGraph) [DecidableEq Γ.E] (S : Set Γ.Edge) :
    edgeSubmodChain Γ S = Submodule.span (ZMod 2) (edgeDartChain Γ '' S) := (rfl)

/-- Over `ZMod 2`, `submodChain Γ (ZMod 2) F` coincides with `edgeSubmodChain Γ (Γ.edge '' F)`. -/
theorem submodChain_zmodTwo_eq_edgeSubmodChain (Γ : SerreGraph) [DecidableEq Γ.E] (F : Set Γ.E) :
    submodChain Γ (ZMod 2) F = edgeSubmodChain Γ (Γ.edge '' F) := by
  rw [submodChain_def, edgeSubmodChain_def]
  congr 1; ext x; simp only [Set.mem_image]
  exact ⟨fun ⟨e, he, h⟩ => ⟨Γ.edge e, ⟨e, he, rfl⟩, by simpa using h⟩,
    fun ⟨_, ⟨e, he, rfl⟩, h⟩ => ⟨e, he, by simpa using h⟩⟩

/-- Membership in `edgeSubmodChain Γ S` in edge coordinates `Γ.Edge → ZMod 2`. -/
theorem mem_edgeSubmodChain_iff (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (S : Set Γ.Edge) (α : Chain₁ Γ (ZMod 2)) :
    α ∈ edgeSubmodChain Γ S ↔ ∀ q : Γ.Edge, q ∉ S → chain₁ZModTwoEquivEdge Γ α q = 0 := by
  classical
  constructor
  · intro hα q hq
    induction hα using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨q', hq', rfl⟩ := hx; rw [chain₁ZModTwoEquivEdge_edgeDartChain]
      have hne : q ≠ q' := fun h => hq (h ▸ hq'); simp [hne]
    | zero => simp
    | add _ _ _ _ hx hy => simp [hx, hy]
    | smul _ _ _ hx => simp [hx]
  · intro hzero
    have hα : α = ∑ q : Γ.Edge, chain₁ZModTwoEquivEdge Γ α q • edgeDartChain Γ q := by
      apply (chain₁ZModTwoEquivEdge Γ).injective; ext q'
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        chain₁ZModTwoEquivEdge_edgeDartChain, Pi.single_apply]
      rw [Finset.sum_eq_single q'] <;> simp +contextual [eq_comm]
    rw [hα]
    refine Submodule.sum_mem _ fun q _ => ?_
    by_cases hq : q ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, hq, rfl⟩)
    · rw [hzero q hq, zero_smul]; exact Submodule.zero_mem _

/-- Identification of `edgeSubmodChain Γ S` with `S → ZMod 2`. -/
noncomputable def edgeSubmodChainEquivFun (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (S : Set Γ.Edge) : edgeSubmodChain Γ S ≃ₗ[ZMod 2] (S → ZMod 2) where
  toFun α q := chain₁ZModTwoEquivEdge Γ α.1 q.1
  invFun a :=
    ⟨by classical let _ : Fintype S := Fintype.ofFinite S; exact ∑ q : S, a q • edgeDartChain Γ q.1,
     by classical let _ : Fintype S := Fintype.ofFinite S
        exact Submodule.sum_mem _ fun q _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨q.1, q.2, rfl⟩)⟩
  map_add' _ _ := by ext q; simp
  map_smul' _ _ := by ext q; simp
  left_inv α := by
    classical
    let _ : Fintype S := Fintype.ofFinite S
    apply Subtype.ext; apply (chain₁ZModTwoEquivEdge Γ).injective; ext q
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      chain₁ZModTwoEquivEdge_edgeDartChain, Pi.single_apply]
    by_cases hq : q ∈ S
    · rw [Finset.sum_eq_single ⟨q, hq⟩]
      · simp
      · intro q' _ hne
        have : q ≠ q'.1 := fun h => hne (Subtype.ext h.symm); simp [this]
      · simp
    · rw [(mem_edgeSubmodChain_iff Γ S α.1).mp α.2 q hq]
      apply Finset.sum_eq_zero; intro q' _
      have : q ≠ q'.1 := fun h => hq (h ▸ q'.2); simp [this]
  right_inv a := by
    classical
    let _ : Fintype S := Fintype.ofFinite S
    ext q
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      chain₁ZModTwoEquivEdge_edgeDartChain, Pi.single_apply]
    rw [Finset.sum_eq_single q]
    · simp
    · intro q' _ hne
      have : q.1 ≠ q'.1 := fun h => hne (Subtype.ext h.symm); simp [this]
    · simp

@[simp]
theorem edgeSubmodChainEquivFun_apply (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (S : Set Γ.Edge) (α : edgeSubmodChain Γ S) (q : S) :
    edgeSubmodChainEquivFun Γ S α q = chain₁ZModTwoEquivEdge Γ α.1 q.1 := (rfl)

/-- Finiteness of `edgeSubmodChain Γ S` when `Γ.E` is finite. -/
noncomputable instance instFintypeEdgeSubmodChain (Γ : SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.E] (S : Set Γ.Edge) : Fintype (edgeSubmodChain Γ S) := by
  classical exact Subtype.fintype _

/-- The canonical all-ones 1-chain `𝟙` in `Chain₁ Γ (ZMod 2)`. -/
noncomputable def allOnes (Γ : SerreGraph) [DecidableEq Γ.E] [Fintype Γ.Edge] :
    Chain₁ Γ (ZMod 2) :=
  ∑ q : Γ.Edge, edgeDartChain Γ q

/-- Unfolding characterization of `allOnes`. -/
theorem allOnes_def (Γ : SerreGraph) [DecidableEq Γ.E] [Fintype Γ.Edge] :
    allOnes Γ = ∑ q : Γ.Edge, edgeDartChain Γ q := (rfl)

@[simp]
theorem chain₁ZModTwoEquivEdge_allOnes (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (q : Γ.Edge) :
    chain₁ZModTwoEquivEdge Γ (allOnes Γ) q = 1 := by
  classical
  rw [allOnes_def, map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single q] <;> simp +contextual [eq_comm]

@[simp]
theorem chainEquivFun_allOnes (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge] (e : O) :
    chainEquivFun Γ hO (ZMod 2) (allOnes Γ) e = 1 := by
  rw [← chain₁ZModTwoEquivEdge_edge_eq_chainEquivFun Γ hO, chain₁ZModTwoEquivEdge_allOnes]

/-- The oriented all-ones 1-chain `𝟙_o` in `Chain₁ Γ R`. -/
noncomputable def allOnesO (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O) (R : Type*)
    [Fintype Γ.E] [DecidableEq Γ.E] [Ring R] : Chain₁ Γ R :=
  (chainEquivFun Γ hO R).symm fun _ => 1

/-- Unfolding characterization of `allOnesO`. -/
theorem allOnesO_def (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O) (R : Type*)
    [Fintype Γ.E] [DecidableEq Γ.E] [Ring R] :
    allOnesO Γ hO R = (chainEquivFun Γ hO R).symm fun _ => 1 := (rfl)

@[simp]
theorem chainEquivFun_allOnesO (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (R : Type*) [Fintype Γ.E] [DecidableEq Γ.E] [Ring R] (e : O) :
    chainEquivFun Γ hO R (allOnesO Γ hO R) e = 1 := by
  rw [allOnesO_def, LinearEquiv.apply_symm_apply]

/-- Over `ZMod 2`, `allOnesO` agrees with `allOnes` for every orientation `O`. -/
@[simp]
theorem allOnesO_zmodTwo_eq_allOnes (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge] :
    allOnesO Γ hO (ZMod 2) = allOnes Γ := by
  apply (chainEquivFun Γ hO (ZMod 2)).injective; ext e; simp

/-- The all-ones co-tree vector `𝟙_T : ↥(O \ T.darts) → ZMod 2`. -/
def allOnesT (Γ : SerreGraph) (O : Set Γ.E) (T : Γ.SpanningTree) : ↥(O \ T.darts) → ZMod 2 :=
  fun _ => 1

/-- Unfolding characterization of `allOnesT`. -/
theorem allOnesT_def (Γ : SerreGraph) (O : Set Γ.E) (T : Γ.SpanningTree) (e : ↥(O \ T.darts)) :
    allOnesT Γ O T e = 1 := (rfl)

/-- The all-ones co-tree vector `𝟙_{o,T} : ↥(O \ T.darts) → R`. -/
def allOnesOT (Γ : SerreGraph) (O : Set Γ.E) (T : Γ.SpanningTree) (R : Type*) [One R] :
    ↥(O \ T.darts) → R :=
  fun _ => 1

/-- Unfolding characterization of `allOnesOT`. -/
theorem allOnesOT_def (Γ : SerreGraph) (O : Set Γ.E) (T : Γ.SpanningTree) (R : Type*) [One R]
    (e : ↥(O \ T.darts)) : allOnesOT Γ O T R e = 1 := (rfl)

/-- The all-ones co-tree chain `𝟙_{o,T}` viewed inside `Chain₁ Γ R`. -/
noncomputable def allOnesOTChain (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (T : Γ.SpanningTree) (R : Type*) [Fintype Γ.E] [DecidableEq Γ.E] [Ring R] :
    Chain₁ Γ R :=
  chainRestrict Γ hO R (O \ T.darts) (allOnesO Γ hO R)

/-- Unfolding characterization of `allOnesOTChain`. -/
theorem allOnesOTChain_def (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (T : Γ.SpanningTree) (R : Type*) [Fintype Γ.E] [DecidableEq Γ.E] [Ring R] :
    allOnesOTChain Γ hO T R = chainRestrict Γ hO R (O \ T.darts) (allOnesO Γ hO R) := (rfl)

/-- `allOnesOTChain` belongs to `submodChain Γ R (O \ T.darts)`. -/
theorem allOnesOTChain_mem_submodChain (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (T : Γ.SpanningTree) (R : Type*) [Fintype Γ.E] [DecidableEq Γ.E] [Ring R] :
    allOnesOTChain Γ hO T R ∈ submodChain Γ R (O \ T.darts) := by
  have hmem := chainRestrict_mem_submodChain Γ hO R (O \ T.darts) (allOnesO Γ hO R)
  have heq : (O \ T.darts) ∩ O = O \ T.darts := Set.inter_eq_left.mpr Set.sdiff_subset
  rwa [heq] at hmem

/-- Restricting `(rhoT Γ hO T R).symm (allOnesOT Γ O T R)` to co-tree darts recovers
`allOnesOTChain Γ hO T R`. -/
@[simp]
theorem chainRestrict_rhoT_symm_allOnesOT (Γ : SerreGraph) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (T : Γ.SpanningTree) (R : Type*) [Finite Γ.V] [Fintype Γ.E] [DecidableEq Γ.E]
    [DecidableEq Γ.V] [Ring R] :
    chainRestrict Γ hO R (O \ T.darts)
        ((rhoT Γ hO T R).symm (allOnesOT Γ O T R)).1 =
      allOnesOTChain Γ hO T R := by
  apply (chainEquivFun Γ hO R).injective; ext e
  rw [allOnesOTChain_def]
  by_cases he : e.1 ∈ O \ T.darts
  · rw [chainEquivFun_chainRestrict_of_mem Γ hO R _ he,
      chainEquivFun_chainRestrict_of_mem Γ hO R _ he,
      rhoT_symm_apply Γ hO T R (allOnesOT Γ O T R) ⟨e.1, he⟩, allOnesOT_def,
      chainEquivFun_allOnesO]
  · rw [chainEquivFun_chainRestrict_of_notMem Γ hO R _ he,
      chainEquivFun_chainRestrict_of_notMem Γ hO R _ he]

/-- Reduction modulo `t` of integral 1-chains, `α ↦ α_{[t]}`. -/
def modCast (Γ : SerreGraph) (t : ℕ) [DecidableEq Γ.E] : Chain₁ Γ ℤ →+ Chain₁ Γ (ZMod t) :=
  let f : (Γ.E → ℤ) →+ (Γ.E → ZMod t) :=
    { toFun := fun c e => (c e : ZMod t), map_zero' := by ext e; simp,
      map_add' := fun _ _ => by ext e; simp }
  QuotientAddGroup.map (freeEdgeRelation Γ ℤ).toAddSubgroup
    (freeEdgeRelation Γ (ZMod t)).toAddSubgroup f
    (by
      intro x hx
      change f x ∈ (freeEdgeRelation Γ (ZMod t)).toAddSubgroup
      rw [Submodule.mem_toAddSubgroup, freeEdgeRelation_def] at hx ⊢
      induction hx using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨e, rfl⟩ := hy
        refine Submodule.subset_span ⟨e, ?_⟩
        ext d; simp [f, Pi.single_apply]
      | zero => rw [f.map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ hy hz => rw [f.map_add]; exact Submodule.add_mem _ hy hz
      | smul r y _ hy =>
        have hf : f (r • y) = (r : ZMod t) • f y := by ext d; simp [f, zsmul_eq_mul]
        rw [hf]; exact Submodule.smul_mem _ _ hy)

@[simp]
theorem modCast_dartChain (Γ : SerreGraph) (t : ℕ) [DecidableEq Γ.E] (e : Γ.E) :
    modCast Γ t (dartChain Γ ℤ e) = dartChain Γ (ZMod t) e := by
  change chainMk Γ (ZMod t) (fun d => ((Pi.single e (1 : ℤ) : Γ.E → ℤ) d : ZMod t)) =
    dartChain Γ (ZMod t) e
  congr 1; ext d; simp [Pi.single_apply]

@[simp]
theorem chainEquivFun_modCast (Γ : SerreGraph) (t : ℕ) {O : Set Γ.E} (hO : Γ.IsOrientation O)
    [Fintype Γ.E] [DecidableEq Γ.E] (α : Chain₁ Γ ℤ) (e : O) :
    chainEquivFun Γ hO (ZMod t) (modCast Γ t α) e = (chainEquivFun Γ hO ℤ α e : ZMod t) := by
  induction α using chain₁_induction_on with | h c =>
  change chainEquivFun Γ hO (ZMod t) (chainMk Γ (ZMod t) fun d => (c d : ZMod t)) e =
    (chainEquivFun Γ hO ℤ (chainMk Γ ℤ c) e : ZMod t)
  rw [chainEquivFun_chainMk, chainEquivFun_chainMk, Int.cast_sub]

theorem boundary₁_modCast (Γ : SerreGraph) (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.E]
    [DecidableEq Γ.V] (α : Chain₁ Γ ℤ) (v : Γ.V) :
    boundary₁ Γ (ZMod t) (modCast Γ t α) v = (boundary₁ Γ ℤ α v : ZMod t) := by
  induction α using chain₁_induction_on with | h c =>
  change boundary₁ Γ (ZMod t) (chainMk Γ (ZMod t) fun d => (c d : ZMod t)) v =
    (boundary₁ Γ ℤ (chainMk Γ ℤ c) v : ZMod t)
  rw [boundary₁_chainMk, boundary₁_chainMk, Int.cast_sub, Int.cast_sum, Int.cast_sum]

/-- Modular reduction preserves 1-homology classes. -/
theorem modCast_mem_homology₁ (Γ : SerreGraph) (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.E]
    [DecidableEq Γ.V] {α : Chain₁ Γ ℤ} (hα : α ∈ Homology₁ Γ ℤ) :
    modCast Γ t α ∈ Homology₁ Γ (ZMod t) := by
  rw [mem_homology₁_iff_boundary₁] at hα ⊢
  ext v; rw [boundary₁_modCast, hα, Pi.zero_apply, Int.cast_zero, Pi.zero_apply]

end Papers.arxiv_2502_02915

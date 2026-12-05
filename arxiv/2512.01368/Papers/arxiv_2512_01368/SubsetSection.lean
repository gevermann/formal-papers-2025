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

public import Papers.arxiv_2512_01368.SubsetGraph

import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Canonical Section `β_H`, Component Multiplicity, and Density

This module formalizes component multiplicity, the canonical section `β_H : Y → X_{H''}`, and
Lemma 4.4 of Klaus Thomsen, *On the future cover of a sofic shift*
(`arXiv:2512.01368`), under standard Lean axioms.

## Main declarations

* `componentMultiplicity`, `componentEdgeSet`, `exists_mem_componentEdgeSet`, `spliceFrom`.
* `fiberPreimage`, `betaMap`, `src_subset_src_betaMap_of_label_eq`, `subsetSrc_mono_of_le`.
* `lemma_28_12_25d` (Lemma `\label{28-12-25d}`), `lemma_28_12_25d_subset_closure_range`.
-/

public section
noncomputable section
open Function Set Topology TopologicalSpace
open SymbolicDynamics.FullShift
universe u v w
namespace Papers.arxiv_2512_01368

/-! ### 1. Component multiplicity, edge sets, and path splicing (`§4.2`) -/

section BetaAndMultiplicity
section MultiplicityDef
variable {V : Type u} {E : Type v} {A : Type w}

/-- Multiplicity `M(C)` of a communicating component `C` of `subsetGraph H`: the common
cardinality `#F` of every vertex `F ∈ C`. -/
def componentMultiplicity (H : LabeledGraph V E A) (C : (subsetGraph H).Component) : ℕ :=
  Nat.card C.carrier_nonempty.some.1.1

theorem componentMultiplicity_def (H : LabeledGraph V E A) (C : (subsetGraph H).Component) :
    componentMultiplicity H C = Nat.card C.carrier_nonempty.some.1.1 := by rfl
end MultiplicityDef

section FiniteVerts
variable {V : Type u} {E : Type v} {A : Type w} [Finite V]

private lemma natCard_tgt_le_src (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    (e : {e : RawSubsetEdge H // ∃ x ∈ (rawSubsetGraph H).edgeShift, x 0 = e}) :
    Nat.card ((subsetGraph H).tgt e).1.1 ≤ Nat.card ((subsetGraph H).src e).1.1 := by
  obtain ⟨x, hx, hx0⟩ := e.2
  have hs := congrArg Subtype.val (LabeledGraph.mem_edgeShift_iff.mp hx 0)
  rw [coe_rawSubsetGraph_tgt, rawSubsetGraph_src, hx0] at hs
  rw [coe_subsetGraph_tgt, coe_subsetGraph_src, hs]
  simpa [hx0] using Nat.card_le_card_of_surjective
    (subsetStepFn ⟨x, hx⟩ 0) (subsetStepFn_surjective hH ⟨x, hx⟩ 0)

private lemma natCard_le_of_hasPosPath (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    {u v} (hp : (subsetGraph H).HasPosPath u v) : Nat.card v.1.1 ≤ Nat.card u.1.1 := by
  obtain ⟨n, hn, ⟨p⟩⟩ := LabeledGraph.hasPosPath_iff.mp hp
  have hwalk : ∀ (k : ℕ) (w : (subsetGraph H).Walk k) (hk : 0 < k),
      Nat.card (w.tgt hk).1.1 ≤ Nat.card (w.src hk).1.1 := fun k ↦ by
    induction k with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro w hk; rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa [LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.src_apply] using
          natCard_tgt_le_src H hH (w.edges ⟨0, hk⟩)
      · have hadj := w.adj (m - 1) (by omega)
        rw [show (⟨(m - 1) + 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ from
          Fin.ext (by dsimp; omega)] at hadj
        have hprev := ih (w.take m (Nat.le_succ m)) hm
        have htgt : (w.take m (Nat.le_succ m)).tgt hm =
            (subsetGraph H).src (w.edges ⟨m, Nat.lt_succ_self m⟩) := by
          simpa [LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.take_def] using hadj
        change Nat.card ((w.take m (Nat.le_succ m)).tgt hm).1.1 ≤ _ at hprev
        rw [htgt, show (w.take m (Nat.le_succ m)).src hm = w.src hk by
          simp [LabeledGraph.Walk.src_apply, LabeledGraph.Walk.take_def]] at hprev
        simpa [LabeledGraph.Walk.tgt_apply] using
          (natCard_tgt_le_src H hH (w.edges ⟨m, Nat.lt_succ_self m⟩)).trans hprev
  have hw := hwalk n p.toWalk hn; rwa [p.tgt_eq hn, p.src_eq hn] at hw

/-- Every vertex `v ∈ C.carrier` has cardinality equal to `componentMultiplicity H C`. -/
theorem componentMultiplicity_eq (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    {C : (subsetGraph H).Component} {v} (hv : v ∈ C.carrier) :
    Nat.card v.1.1 = componentMultiplicity H C :=
  le_antisymm
    (natCard_le_of_hasPosPath H hH (LabeledGraph.Component.hasPosPath_of_mem
      C.carrier_nonempty.some_mem hv))
    (natCard_le_of_hasPosPath H hH (LabeledGraph.Component.hasPosPath_of_mem hv
      C.carrier_nonempty.some_mem))

/-- If `C₁` connects to `C₂` in `subsetGraph H`, then `M(C₂) ≤ M(C₁)`. -/
theorem componentMultiplicity_le_of_connectsTo (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    {C₁ C₂ : (subsetGraph H).Component} (hconn : (subsetGraph H).ConnectsTo C₁ C₂) :
    componentMultiplicity H C₂ ≤ componentMultiplicity H C₁ := by
  obtain ⟨v₁, hv₁, v₂, hv₂, hp⟩ := LabeledGraph.connectsTo_iff.mp hconn
  rw [← componentMultiplicity_eq H hH hv₁, ← componentMultiplicity_eq H hH hv₂]
  exact natCard_le_of_hasPosPath H hH hp
end FiniteVerts

section ComponentSetAndSplice
variable {V : Type u} {E : Type v} {A : Type w} [TopologicalSpace E] [DiscreteTopology E]

/-- Edge-shift realizations of a communicating component `C` inside `G.edgeShift`. -/
def componentEdgeSet (G : LabeledGraph V E A) (C : G.Component) : Set G.edgeShift :=
  Subtype.val ⁻¹' (G.componentShift C : Set (ℤ → E))

theorem componentEdgeSet_def (G : LabeledGraph V E A) (C : G.Component) :
    componentEdgeSet G C = Subtype.val ⁻¹' (G.componentShift C : Set (ℤ → E)) := by rfl
@[simp, grind =] theorem mem_componentEdgeSet_iff {G : LabeledGraph V E A} {C : G.Component}
    {x : G.edgeShift} : x ∈ componentEdgeSet G C ↔ x.1 ∈ G.componentShift C := by rfl
theorem mem_componentEdgeSet_iff_forall_src {G : LabeledGraph V E A}
    {C : G.Component} {x : G.edgeShift} :
    x ∈ componentEdgeSet G C ↔ ∀ i : ℤ, G.src (x.1 i) ∈ C.carrier := by
  rw [mem_componentEdgeSet_iff, LabeledGraph.mem_componentShift_iff]; exact and_iff_right x.2

/-- Every communicating component `C` of `G` has a bi-infinite realization in `G.edgeShift`. -/
theorem exists_mem_componentEdgeSet (G : LabeledGraph V E A) (C : G.Component) :
    ∃ r : G.edgeShift, r ∈ componentEdgeSet G C := by
  obtain ⟨v, hv⟩ := C.carrier_nonempty
  obtain ⟨γ, hγ, _⟩ :=
    (G.componentSubgraph_isEssential C).hasNoSinks.exists_mem_oneSidedShift_src_eq ⟨v, hv⟩
  obtain ⟨z, hz, _⟩ :=
    (G.componentSubgraph_isEssential C).hasNoSources.exists_mem_edgeShift_of_mem_oneSidedShift hγ
  let r := G.componentShiftEquiv C ⟨z, hz⟩
  exact ⟨⟨r.1, (LabeledGraph.mem_componentShift_iff.mp r.2).1⟩, mem_componentEdgeSet_iff.mpr r.2⟩

/-- Strict coordinate ordering along an edge-shift ray yields a positive walk. -/
theorem hasPosPath_of_edgeShift {G : LabeledGraph V E A} {x : ℤ → E} (hx : x ∈ G.edgeShift)
    {a b : ℤ} (hab : a < b) : G.HasPosPath (G.src (x a)) (G.src (x b)) := by
  let n : ℕ := (b - a).toNat; have hn : 0 < n := (by omega)
  let w := LabeledGraph.Walk.ofEdgeShift hx a n
  have htgt : w.tgt hn = G.src (x b) := by
    simp only [w, LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.edges_ofEdgeShift]
    rw [show a + ((n - 1 : ℕ) : ℤ) = b - 1 by omega]
    simpa [show b - 1 + 1 = b by omega] using LabeledGraph.mem_edgeShift_iff.mp hx (b - 1)
  exact (by simp [w] : w.src hn = G.src (x a)) ▸ htgt ▸ w.hasPosPath hn

/-- Every open neighborhood of `x` in a subshift contains a symmetric cylinder set `[-L, L]`. -/
theorem exists_cylinder_nhd {B : Type*} [TopologicalSpace B] {X : Subshift B ℤ}
    {O : Set X} (hO : IsOpen O) {x : X} (hx : x ∈ O) :
    ∃ L : ℕ, ∀ z : X, (∀ i : ℤ, i.natAbs ≤ L → z.1 i = x.1 i) → z ∈ O := by
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hO
  obtain ⟨I, s, hs, hpi⟩ := isOpen_pi_iff.mp hW x.1 hx
  exact ⟨I.sup Int.natAbs, fun z hz ↦ hpi fun i hi ↦ by
    have hc : z.1 i = x.1 i := hz i (Finset.le_sup (f := Int.natAbs) hi)
    change z.1 i ∈ s i; rw [hc]; exact (hs i hi).2⟩

/-- Splice a left tail of `b₀` (shifted so coordinate `N₀` lands at `K - m`), a finite anchored
walk `p` on `[K - m, K)`, and the right tail of `x` on `[K, ∞)`. -/
def spliceFrom {G : LabeledGraph V E A} (b₀ x : G.edgeShift) (N₀ K : ℤ) {m : ℕ}
    (hm : 0 < m) (p : G.AnchoredWalk (G.src (b₀.1 N₀)) (G.src (x.1 K)) m) : G.edgeShift := by
  classical
  let M : ℤ := K - (m : ℤ); let b := G.edgeShift.restrictShift (N₀ - M) b₀
  refine ⟨fun j ↦ if j < M then b.1 j
      else if h : j < K then p.toWalk.edges ⟨(j - M).toNat, by omega⟩ else x.1 j,
    LabeledGraph.mem_edgeShift_iff.mpr fun j ↦ ?_⟩
  by_cases hjM : j + 1 < M
  · simp only [show j < M by omega, hjM, ↓reduceIte]; exact LabeledGraph.mem_edgeShift_iff.mp b.2 j
  · by_cases hjM0 : j < M
    · obtain rfl : j = M - 1 := by omega
      simp only [hjM0, hjM, show M - 1 + 1 < K by omega, ↓reduceIte, ↓reduceDIte]
      rw [show (⟨(M - 1 + 1 - M).toNat, by omega⟩ : Fin m) = ⟨0, hm⟩ from Fin.ext (by simp),
        ← LabeledGraph.Walk.src_apply _ hm, p.src_eq hm]
      simp only [b, Subshift.coe_restrictShift, shift_apply,
        show N₀ - M + (M - 1) = N₀ - 1 by omega]
      simpa [show N₀ - 1 + 1 = N₀ by omega] using LabeledGraph.mem_edgeShift_iff.mp b₀.2 (N₀ - 1)
    · by_cases hjK : j + 1 < K
      · simp only [hjM0, hjM, show j < K by omega, hjK, ↓reduceIte, ↓reduceDIte]
        rw [show (⟨(j + 1 - M).toNat, by omega⟩ : Fin m) = ⟨(j - M).toNat + 1, by omega⟩ from
          Fin.ext (by dsimp; omega)]
        exact p.toWalk.adj (j - M).toNat (by omega)
      · by_cases hjK0 : j < K
        · obtain rfl : j = K - 1 := by omega
          simp only [hjM0, hjK0, hjM, hjK, ↓reduceIte, ↓reduceDIte]
          rw [show (⟨(K - 1 - M).toNat, by omega⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
            from Fin.ext (by dsimp; omega), ← LabeledGraph.Walk.tgt_apply _ hm, p.tgt_eq hm,
            show K - 1 + 1 = K by omega]
        · simp only [hjM0, hjK0, hjM, hjK, ↓reduceIte, ↓reduceDIte]
          exact LabeledGraph.mem_edgeShift_iff.mp x.2 j

theorem spliceFrom_def {G : LabeledGraph V E A} (b₀ x : G.edgeShift) (N₀ K : ℤ) {m : ℕ}
    (hm : 0 < m) (p : G.AnchoredWalk (G.src (b₀.1 N₀)) (G.src (x.1 K)) m) (j : ℤ) :
    (spliceFrom b₀ x N₀ K hm p).1 j = if j < K - (m : ℤ) then
        (G.edgeShift.restrictShift (N₀ - (K - (m : ℤ))) b₀).1 j
      else if h : j < K then p.toWalk.edges ⟨(j - (K - (m : ℤ))).toNat, by omega⟩ else x.1 j := by
  classical rfl

theorem spliceFrom_of_lt {G : LabeledGraph V E A} (b₀ x : G.edgeShift) (N₀ K : ℤ) {m : ℕ}
    (hm : 0 < m) (p : G.AnchoredWalk (G.src (b₀.1 N₀)) (G.src (x.1 K)) m) {j : ℤ}
    (hj : j < K - (m : ℤ)) :
    (spliceFrom b₀ x N₀ K hm p).1 j =
      (G.edgeShift.restrictShift (N₀ - (K - (m : ℤ))) b₀).1 j := by
  classical simp [spliceFrom_def, hj]

theorem spliceFrom_of_mid {G : LabeledGraph V E A} (b₀ x : G.edgeShift) (N₀ K : ℤ) {m : ℕ}
    (hm : 0 < m) (p : G.AnchoredWalk (G.src (b₀.1 N₀)) (G.src (x.1 K)) m) {j : ℤ}
    (hjM : K - (m : ℤ) ≤ j) (hjK : j < K) :
    (spliceFrom b₀ x N₀ K hm p).1 j = p.toWalk.edges ⟨(j - (K - (m : ℤ))).toNat, by omega⟩ := by
  classical simp [spliceFrom_def, not_lt.mpr hjM, hjK]

theorem spliceFrom_of_ge {G : LabeledGraph V E A} (b₀ x : G.edgeShift) (N₀ K : ℤ) {m : ℕ}
    (hm : 0 < m) (p : G.AnchoredWalk (G.src (b₀.1 N₀)) (G.src (x.1 K)) m)
    {j : ℤ} (hj : K ≤ j) : (spliceFrom b₀ x N₀ K hm p).1 j = x.1 j := by
  classical simp [spliceFrom_def, show ¬ j < K - (m : ℤ) by omega, show ¬ j < K by omega]
end ComponentSetAndSplice

variable {V E A : Type*} [Finite V] [Finite E] [TopologicalSpace E] [DiscreteTopology E]
  [TopologicalSpace A] [T2Space A]

/-- Preimage fiber `L_H⁻¹(y)` in `FiberCompacts H.labelMap`. -/
def fiberPreimage (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    (y : H.presentedShift) : FiberCompacts H.labelMap :=
  ⟨⟨⟨H.labelMap ⁻¹' {y}, (hH.finite_preimage_labelMap y).isCompact⟩,
    let ⟨x, hx⟩ := H.isFactorMap_labelMap.2 y; ⟨x, hx⟩⟩,
    (mem_fiberCompactsSet_iff).mpr fun _ hx₁ _ hx₂ ↦ hx₁.trans hx₂.symm⟩

theorem fiberPreimage_def (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    (y : H.presentedShift) :
    ((fiberPreimage H hH y).1 : Set H.edgeShift) = H.labelMap ⁻¹' {y} := by rfl
@[simp, grind =] theorem mem_fiberPreimage_iff (H : LabeledGraph V E A)
    (hH : H.IsRightResolving) (y : H.presentedShift) (k : H.edgeShift) :
    k ∈ (fiberPreimage H hH y).1 ↔ H.labelMap k = y := by rfl
@[simp, grind =] theorem piSharp_fiberPreimage (H : LabeledGraph V E A)
    (hH : H.IsRightResolving) (y : H.presentedShift) :
    piSharp H.labelMap (fiberPreimage H hH y) = y :=
  let hm := (fiberPreimage H hH y).1.nonempty.some_mem
  (piSharp_eq_of_mem hm).trans ((mem_fiberPreimage_iff H hH y _).mp hm)

/-- `fiberPreimage` intertwines `restrictShift` with `fiberCompactsShift`. -/
theorem fiberPreimage_restrictShift (H : LabeledGraph V E A) (hH : H.IsRightResolving) (k : ℤ)
    (y : H.presentedShift) :
    fiberPreimage H hH (H.presentedShift.restrictShift k y) =
      fiberCompactsShift (shiftHomeomorph H.edgeShift k) (shiftHomeomorph H.presentedShift k)
        H.labelMap (labelMap_shiftHomeomorph H k) (fiberPreimage H hH y) := by
  refine Subtype.ext (NonemptyCompacts.ext ?_)
  rw [fiberPreimage_def, coe_fiberCompactsShift_apply, coe_phiSharp_apply, fiberPreimage_def]
  ext x; simp only [mem_preimage, mem_singleton_iff, mem_image, shiftHomeomorph_apply]
  refine ⟨fun hx ↦ ⟨H.edgeShift.restrictShift (-k) x, ?_,
      by rw [← Subshift.restrictShift_add]; simp⟩,
    fun ⟨x₀, hx₀, hx_eq⟩ ↦ by rw [← hx_eq, H.isFactorMap_labelMap.1.2 k x₀, hx₀]⟩
  rw [H.isFactorMap_labelMap.1.2 (-k) x, hx, ← Subshift.restrictShift_add]; simp

/-- The canonical section `β_H : Y → X_{H''}` sending `y` to `κ(L_H⁻¹(y))`. -/
def betaMap (H : LabeledGraph V E A) (hH : H.IsRightResolving) (y : H.presentedShift) :
    (subsetGraph H).edgeShift :=
  subsetConjugacy H hH (fiberPreimage H hH y)

theorem betaMap_def (H : LabeledGraph V E A) (hH : H.IsRightResolving) (y : H.presentedShift) :
    betaMap H hH y = subsetConjugacy H hH (fiberPreimage H hH y) := by rfl
@[simp, grind =] theorem subsetLabelMap_betaMap (H : LabeledGraph V E A)
    (hH : H.IsRightResolving) (y : H.presentedShift) :
    subsetLabelMap H hH (betaMap H hH y) = y := by
  rw [betaMap_def, subsetLabelMap_subsetConjugacy, piSharp_fiberPreimage]
theorem coe_src_betaMap (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    (y : H.presentedShift) (i : ℤ) :
    ((subsetGraph H).src ((betaMap H hH y).1 i)).1.1 =
      {v : V | ∃ k : H.edgeShift, H.labelMap k = y ∧ H.src (k.1 i) = v} := by
  rw [betaMap_def, coe_subsetConjugacy_src]
  ext v; simp only [SetLike.mem_coe, mem_fiberPreimage_iff, Set.mem_ofPred_eq]

/-- `betaMap` commutes with shifts. -/
theorem betaMap_restrictShift (H : LabeledGraph V E A) (hH : H.IsRightResolving) (k : ℤ)
    (y : H.presentedShift) :
    betaMap H hH (H.presentedShift.restrictShift k y) =
      (subsetGraph H).edgeShift.restrictShift k (betaMap H hH y) := by
  rw [betaMap_def, fiberPreimage_restrictShift, subsetConjugacy_shift, ← betaMap_def]

/-- `subsetLiftEquiv` intertwines `betaMap G` and `betaMap H` via `ψ`. -/
theorem subsetLiftEquiv_betaMap {V₁ E₁ V₂ E₂ A₁ A₂ : Type*} [Finite V₁] [Finite E₁]
    [TopologicalSpace E₁] [DiscreteTopology E₁] [TopologicalSpace A₁] [T2Space A₁]
    [Finite V₂] [Finite E₂] [TopologicalSpace E₂] [DiscreteTopology E₂] [TopologicalSpace A₂]
    [T2Space A₂] (G : LabeledGraph V₁ E₁ A₁) (H : LabeledGraph V₂ E₂ A₂)
    (hG : G.IsRightResolving) (hH : H.IsRightResolving)
    (ψ : SubshiftEquiv G.presentedShift H.presentedShift)
    (φ : SubshiftEquiv G.edgeShift H.edgeShift)
    (hcomm : ∀ x, ψ (G.labelMap x) = H.labelMap (φ x)) (y : G.presentedShift) :
    subsetLiftEquiv G H hG hH ψ φ hcomm (betaMap G hG y) = betaMap H hH (ψ y) := by
  rw [betaMap_def, subsetLiftEquiv_def, (subsetConjugacy G hG).symm_apply_apply, betaMap_def]
  congr 1; refine Subtype.ext (NonemptyCompacts.ext ?_)
  rw [coe_fiberEquiv_apply, fiberPreimage_def]
  change (φ.toHomeomorph '' (G.labelMap ⁻¹' {y}) : Set H.edgeShift) =
    ((fiberPreimage H hH (ψ y)).1 : Set H.edgeShift)
  rw [fiberPreimage_def]
  ext k; simp only [mem_image, mem_preimage, mem_singleton_iff]
  refine ⟨fun ⟨x, hx, hxk⟩ ↦ hxk ▸ hx ▸ (hcomm x).symm,
    fun hk ↦ ⟨φ.symm k, ψ.toHomeomorph.injective ?_, φ.apply_symm_apply k⟩⟩
  simp only [SubshiftEquiv.toHomeomorph_apply]; rw [hcomm (φ.symm k), φ.apply_symm_apply, hk]

/-- Any `z ∈ X_{H''}` with `L_{H''}(z) = y` has `s_{H''}(z_i) ⊆ s_{H''}(β_H(y)_i)` for all `i`. -/
theorem src_subset_src_betaMap_of_label_eq (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    {z : (subsetGraph H).edgeShift} {y : H.presentedShift} (hz : subsetLabelMap H hH z = y)
    (i : ℤ) :
    ((subsetGraph H).src (z.1 i)).1.1 ⊆ ((subsetGraph H).src ((betaMap H hH y).1 i)).1.1 := by
  let K := (subsetConjugacy H hH).symm z
  have hzK : z = subsetConjugacy H hH K := ((subsetConjugacy H hH).apply_symm_apply z).symm
  have hpi : piSharp H.labelMap K = y := by rw [← hz, hzK, subsetLabelMap_subsetConjugacy]
  rw [hzK, coe_subsetConjugacy_src, coe_src_betaMap]
  rintro v ⟨k, hk, rfl⟩; exact ⟨k, (piSharp_eq_of_mem hk).symm.trans hpi, rfl⟩

/-- Subset-graph source inclusions propagate forward along identical labels. -/
theorem subsetSrc_mono_of_le (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    {z₁ z₂ : (subsetGraph H).edgeShift} {i₀ : ℤ}
    (hlbl : ∀ i ≥ i₀, (subsetLabelMap H hH z₁).1 i = (subsetLabelMap H hH z₂).1 i)
    (h0 : ((subsetGraph H).src (z₁.1 i₀)).1.1 ⊆ ((subsetGraph H).src (z₂.1 i₀)).1.1)
    {i : ℤ} (hi : i₀ ≤ i) :
    ((subsetGraph H).src (z₁.1 i)).1.1 ⊆ ((subsetGraph H).src (z₂.1 i)).1.1 := by
  have hrec : ∀ n : ℕ, ((subsetGraph H).src (z₁.1 (i₀ + n))).1.1 ⊆
      ((subsetGraph H).src (z₂.1 (i₀ + n))).1.1 := fun n ↦ by
    induction n with
    | zero => simpa using h0
    | succ m ih =>
      have h1 := congrArg (fun v ↦ v.1.1) (LabeledGraph.mem_edgeShift_iff.mp z₁.2 (i₀ + m))
      have h2 := congrArg (fun v ↦ v.1.1) (LabeledGraph.mem_edgeShift_iff.mp z₂.2 (i₀ + m))
      rw [show i₀ + (m : ℤ) + 1 = i₀ + ((m + 1 : ℕ) : ℤ) by omega,
        coe_subsetGraph_tgt, coe_subsetGraph_src] at h1 h2
      rw [coe_subsetGraph_src (H := H), coe_subsetGraph_src (H := H), ← h1, ← h2]
      rintro w ⟨h, hh_src, hh_lbl, rfl⟩
      have hle : (z₁.1 (i₀ + m)).1.label = (z₂.1 (i₀ + m)).1.label := by
        have hlm := hlbl (i₀ + m) (by omega)
        rwa [coe_subsetLabelMap, coe_subsetLabelMap, oneBlockCode_apply, oneBlockCode_apply,
          subsetGraph_label, subsetGraph_label] at hlm
      rw [coe_subsetGraph_src] at ih
      exact ⟨h, (coe_subsetGraph_src (H := H) (z₂.1 _)).symm ▸ ih hh_src, hh_lbl.trans hle, rfl⟩
  simpa [Int.toNat_of_nonneg (sub_nonneg.mpr hi)] using hrec (i - i₀).toNat

/-- Two rays in `X_{H''}` with identical labels and source vertices on `(-∞, N]` coincide. -/
theorem eq_of_le_src_eq_of_label_eq (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    {z₁ z₂ : (subsetGraph H).edgeShift} (hlbl : subsetLabelMap H hH z₁ = subsetLabelMap H hH z₂)
    (N : ℤ) (hsrc : ∀ j ≤ N,
      ((subsetGraph H).src (z₁.1 j)).1.1 = ((subsetGraph H).src (z₂.1 j)).1.1) : z₁ = z₂ := by
  refine (Subshift.isRightClosing_iff.mp (isRightClosing_subsetLabelMap H hH)) z₁ z₂
    (Subshift.isBackwardAsymptotic_iff.mpr ⟨N, fun j hj ↦ Subtype.ext ?_⟩) hlbl
  refine RawSubsetEdge.ext (Subtype.ext ?_) ?_
  · rw [← coe_subsetGraph_src (H := H), ← coe_subsetGraph_src (H := H)]; exact (hsrc j hj).symm
  · have hl := congrFun (congrArg Subtype.val hlbl) j
    rw [coe_subsetLabelMap, coe_subsetLabelMap, oneBlockCode_apply, oneBlockCode_apply,
      subsetGraph_label, subsetGraph_label] at hl; exact hl.symm

private lemma exists_window_subset_src_betaMap (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    (y : H.presentedShift) (N : ℤ) :
    ∃ M : ℤ, M < N ∧ ∀ z : (subsetGraph H).edgeShift,
      (∀ i ≥ M, (subsetLabelMap H hH z).1 i = y.1 i) →
        ((subsetGraph H).src (z.1 N)).1.1 ⊆ ((subsetGraph H).src ((betaMap H hH y).1 N)).1.1 := by
  by_contra! hbad
  choose z hz_lbl hz_sub using fun k : ℕ ↦ hbad (N - ((k + 1 : ℕ) : ℤ)) (by omega)
  let F := Filter.map z Filter.atTop; have _ : F.NeBot := Filter.map_neBot
  obtain ⟨z', -, hz'⟩ := isCompact_univ (f := F) (Filter.le_principal_iff.mpr Filter.univ_mem)
  have hcl : ∀ {S : Set (subsetGraph H).edgeShift}, IsClosed S → S ∈ F → z' ∈ S := fun hS hFS ↦ by
    by_contra hnot; exact absurd (Filter.empty_mem_iff_bot.mp
      (by simpa using Filter.inter_mem_inf (hS.isOpen_compl.mem_nhds hnot) hFS)) hz'.ne
  have hz'_lbl : subsetLabelMap H hH z' = y := by
    ext i; refine hcl (S := {q : (subsetGraph H).edgeShift | (subsetLabelMap H hH q).1 i = y.1 i})
      (isClosed_singleton.preimage ((continuous_apply i).comp
        (continuous_subtype_val.comp (isFactorMap_subsetLabelMap H hH).1.1)))
      (Filter.mem_map.mpr (Filter.eventually_atTop.mpr ⟨(N - i).toNat, fun k hk ↦
        hz_lbl k i (by omega)⟩))
  let B : Set {e : RawSubsetEdge H // ∃ x ∈ (rawSubsetGraph H).edgeShift, x 0 = e} :=
    {e | ¬ (e.1.src.1 ⊆ ((subsetGraph H).src ((betaMap H hH y).1 N)).1.1)}
  have hz'_not : z' ∈ (fun q : (subsetGraph H).edgeShift ↦ q.1 N) ⁻¹' B :=
    hcl ((isClosed_discrete B).preimage ((continuous_apply N).comp continuous_subtype_val))
      (Filter.mem_map.mpr (Filter.Eventually.of_forall fun k ↦ by
        change ¬ ((z k).1 N).1.src.1 ⊆ _; rw [← coe_subsetGraph_src (H := H)]; exact hz_sub k))
  change ¬ (z'.1 N).1.src.1 ⊆ _ at hz'_not; rw [← coe_subsetGraph_src (H := H)] at hz'_not
  exact hz'_not (src_subset_src_betaMap_of_label_eq H hH hz'_lbl N)

/-- **Lemma 4.4** of Thomsen: if `β_H(y)` is backward asymptotic to
`X_C` for some `y ∈ Y`, then there is a source component `C'` of `H''` such that every
element of `X_C` lies in the closure of `{β_H(z) | β_H(z) is backward asymptotic to X_{C'}}`. -/
theorem lemma_28_12_25d (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    (C : (subsetGraph H).Component) (hC : ∃ y : H.presentedShift,
      (subsetGraph H).edgeShift.IsBackwardAsymptoticToSet (betaMap H hH y)
        (componentEdgeSet (subsetGraph H) C)) :
    ∃ C' : (subsetGraph H).Component,
      (subsetGraph H).IsSourceComponent C' ∧
      componentEdgeSet (subsetGraph H) C ⊆
        closure {x : (subsetGraph H).edgeShift |
          ∃ z : H.presentedShift,
            betaMap H hH z = x ∧
            (subsetGraph H).edgeShift.IsBackwardAsymptoticToSet x
              (componentEdgeSet (subsetGraph H) C')} := by
  classical
  obtain ⟨y, r_y, hr_y, h_asymp⟩ := by simpa only [Subshift.isBackwardAsymptoticToSet_iff] using hC
  obtain ⟨N₀, hN₀⟩ := Subshift.isBackwardAsymptotic_iff.mp h_asymp
  let N : ℤ := N₀ - 1; obtain ⟨M, hMN, hM_win⟩ := exists_window_subset_src_betaMap H hH y N
  have hM_mem : (subsetGraph H).src ((betaMap H hH y).1 M) ∈ C.carrier := by
    rw [← hN₀ M (by omega)]; exact (mem_componentEdgeSet_iff_forall_src.mp hr_y) M
  let _ : Fintype (subsetGraph H).Component := Fintype.ofFinite _
  obtain ⟨C₁, hC₁_mem, hC₁_max⟩ := (Finset.univ.filter fun D ↦
      (subsetGraph H).ConnectsTo D C).exists_max_image (componentMultiplicity H)
    ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, LabeledGraph.ConnectsTo.refl C⟩⟩
  let anc : (subsetGraph H).Component → Finset (subsetGraph H).Component := fun D ↦
    Finset.univ.filter fun D₀ ↦ (subsetGraph H).ConnectsTo D₀ D
  obtain ⟨C', hC'_mem, hC'_min⟩ := (anc C₁).exists_min_image (fun D ↦ (anc D).card)
    ⟨C₁, Finset.mem_filter.mpr ⟨Finset.mem_univ C₁, LabeledGraph.ConnectsTo.refl C₁⟩⟩
  have hC'_C₁ : (subsetGraph H).ConnectsTo C' C₁ := (Finset.mem_filter.mp hC'_mem).2
  have hC'_conn : (subsetGraph H).ConnectsTo C' C :=
    hC'_C₁.trans (Finset.mem_filter.mp hC₁_mem).2
  have hC'_src : (subsetGraph H).IsSourceComponent C' :=
    LabeledGraph.isSourceComponent_iff.mpr fun D₀ hD₀ ↦ by
      have hsub : anc D₀ ⊆ anc C' := fun E hE ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ E, (Finset.mem_filter.mp hE).2.trans hD₀⟩
      have hC'D₀ : (subsetGraph H).ConnectsTo C' D₀ := by
        by_contra hnot
        have hC'_anc : C' ∈ anc C' :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ C', LabeledGraph.ConnectsTo.refl C'⟩
        have hssub : anc D₀ ⊂ anc C' := Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq ↦
            let hmem : C' ∈ anc D₀ := heq ▸ hC'_anc
            hnot (Finset.mem_filter.mp hmem).2⟩
        exact absurd (hC'_min D₀ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ D₀, hD₀.trans hC'_C₁⟩)) (not_le_of_gt (Finset.card_lt_card hssub))
      exact LabeledGraph.ConnectsTo.antisymm hD₀ hC'D₀
  have hM_C'C₁ : componentMultiplicity H C' = componentMultiplicity H C₁ := le_antisymm
    (hC₁_max C' (Finset.mem_filter.mpr ⟨Finset.mem_univ C', hC'_conn⟩))
    (componentMultiplicity_le_of_connectsTo H hH hC'_C₁)
  have hC'_max : ∀ D ∈ Finset.univ.filter fun D ↦ (subsetGraph H).ConnectsTo D C,
      componentMultiplicity H D ≤ componentMultiplicity H C' := fun D hD ↦
    hM_C'C₁ ▸ hC₁_max D hD
  obtain ⟨c₁, hc₁, c₂, hc₂, hp₁⟩ := LabeledGraph.connectsTo_iff.mp hC'_conn
  obtain ⟨l₁, _, ⟨p₁⟩⟩ := LabeledGraph.hasPosPath_iff.mp hp₁
  obtain ⟨b₀, hb₀⟩ := exists_mem_componentEdgeSet (subsetGraph H) C'
  obtain ⟨l₀, _, ⟨p₀⟩⟩ := LabeledGraph.hasPosPath_iff.mp
    (LabeledGraph.Component.hasPosPath_of_mem ((mem_componentEdgeSet_iff_forall_src.mp hb₀) M) hc₁)
  refine ⟨C', hC'_src, fun r hr ↦ ?_⟩
  rw [mem_closure_iff_nhds]; intro O hO
  obtain ⟨O', hO'_sub, hO'_open, hrO'⟩ := mem_nhds_iff.mp hO
  obtain ⟨L, hL⟩ := exists_cylinder_nhd hO'_open hrO'
  let n : ℕ := 2 * L + 1; have hn : 0 < n := (by omega)
  let w := LabeledGraph.Walk.ofEdgeShift r.2 (-(L : ℤ)) n
  have hw_src : w.src hn = (subsetGraph H).src (r.1 (-(L : ℤ))) := by
    simp [w, LabeledGraph.Walk.src_apply, LabeledGraph.Walk.edges_ofEdgeShift]
  have hw_tgt : w.tgt hn ∈ C.carrier := by
    simp only [w, LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.edges_ofEdgeShift]
    rw [LabeledGraph.mem_edgeShift_iff.mp r.2 _]
    exact (mem_componentEdgeSet_iff_forall_src.mp hr) _
  obtain ⟨l₂, _, ⟨p₂⟩⟩ := LabeledGraph.hasPosPath_iff.mp
    (LabeledGraph.Component.hasPosPath_of_mem hc₂
      ((mem_componentEdgeSet_iff_forall_src.mp hr) (-(L : ℤ))))
  obtain ⟨l₃, _, ⟨p₃⟩⟩ :=
    LabeledGraph.hasPosPath_iff.mp (LabeledGraph.Component.hasPosPath_of_mem hw_tgt hM_mem)
  let pw : (subsetGraph H).AnchoredWalk ((subsetGraph H).src (r.1 (-(L : ℤ)))) (w.tgt hn) n :=
    ⟨w, fun _ ↦ hw_src, fun _ ↦ rfl, fun h ↦ absurd h hn.ne'⟩
  let q := ((p₀.append p₁).append p₂).append (pw.append p₃)
  let m : ℕ := l₀ + l₁ + l₂ + (n + l₃); have hm : 0 < m := (by omega)
  let z' := spliceFrom b₀ (betaMap H hH y) M M hm q; let y' := subsetLabelMap H hH z'
  have hsrc_N_eq : ((subsetGraph H).src ((betaMap H hH y').1 N)).1.1 =
      ((subsetGraph H).src ((betaMap H hH y).1 N)).1.1 := Subset.antisymm
    (hM_win (betaMap H hH y') fun i hi ↦ by
      rw [subsetLabelMap_betaMap]; dsimp only [y']
      rw [coe_subsetLabelMap, oneBlockCode_apply,
        spliceFrom_of_ge b₀ (betaMap H hH y) M M hm q hi]
      have h1 := congrFun (congrArg Subtype.val (subsetLabelMap_betaMap H hH y)) i
      rwa [coe_subsetLabelMap, oneBlockCode_apply] at h1)
    (by have hsub := src_subset_src_betaMap_of_label_eq H hH (rfl : subsetLabelMap H hH z' = y') N
        rwa [spliceFrom_of_ge b₀ (betaMap H hH y) M M hm q (le_of_lt hMN)] at hsub)
  have hby'_N_mem : (subsetGraph H).src ((betaMap H hH y').1 N) ∈ C.carrier := by
    rw [show (subsetGraph H).src ((betaMap H hH y').1 N) =
        (subsetGraph H).src ((betaMap H hH y).1 N) from Subtype.ext (Subtype.ext hsrc_N_eq),
      ← hN₀ N (by omega)]; exact (mem_componentEdgeSet_iff_forall_src.mp hr_y) N
  obtain ⟨C'', ⟨N'', hN''⟩, _⟩ :=
    (subsetGraph H).existsUnique_leftTail_component (betaMap H hH y').2
  let M' : ℤ := M - (m : ℤ); let j₁ : ℤ := min N'' (min (M' - 1) (N - 1))
  have hzb_j (j : ℤ) (hj : j ≤ min N'' (M' - 1)) : (subsetGraph H).src (z'.1 j) ∈ C'.carrier := by
    rw [spliceFrom_of_lt b₀ (betaMap H hH y) M M hm q (by dsimp [M'] at hj; omega)]
    exact (mem_componentEdgeSet_iff_forall_src.mp hb₀) _
  have hM_eq : componentMultiplicity H C' = componentMultiplicity H C'' := le_antisymm
    (by rw [← componentMultiplicity_eq H hH (hzb_j j₁ (by omega)),
          ← componentMultiplicity_eq H hH (hN'' j₁ (by omega))]
        exact Nat.card_le_card_of_injective _ (Set.inclusion_injective
          (src_subset_src_betaMap_of_label_eq H hH (rfl : subsetLabelMap H hH z' = y') j₁)))
    (hC'_max C'' (Finset.mem_filter.mpr ⟨Finset.mem_univ C'', LabeledGraph.connectsTo_iff.mpr
      ⟨_, hN'' j₁ (by omega), _, hby'_N_mem, hasPosPath_of_edgeShift (betaMap H hH y').2
        (by omega)⟩⟩))
  have hz'_eq : z' = betaMap H hH y' := eq_of_le_src_eq_of_label_eq H hH
    (subsetLabelMap_betaMap H hH y').symm (min N'' (M' - 1)) fun j hj ↦
      Set.eq_of_subset_of_ncard_le
        (src_subset_src_betaMap_of_label_eq H hH (rfl : subsetLabelMap H hH z' = y') j)
        (by rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
          componentMultiplicity_eq H hH (hzb_j j hj),
          componentMultiplicity_eq H hH (hN'' j (by omega)), hM_eq]) (Set.toFinite _)
  let k : ℤ := M' + (l₀ + l₁ + l₂ : ℕ) + (L : ℤ)
  have h_nhd : ∀ i : ℤ, i.natAbs ≤ L →
      ((subsetGraph H).edgeShift.restrictShift k z').1 i = r.1 i := fun i habs ↦ by
    simp only [Subshift.coe_restrictShift, shift_apply]
    rw [spliceFrom_of_mid b₀ (betaMap H hH y) M M hm q (by dsimp [k, M']; omega)
      (by dsimp [k, M']; omega)]
    change q.toWalk.edges ⟨(k + i - (M - m)).toNat, _⟩ = r.1 i
    rw [show (⟨(k + i - (M - m)).toNat, by dsimp [k, M', m, n]; omega⟩ : Fin m) =
        ⟨(l₀ + l₁ + l₂) + (i + (L : ℤ)).toNat, by dsimp [m, n]; omega⟩ from
      Fin.ext (by dsimp [k, M']; omega)]
    simp only [q, LabeledGraph.AnchoredWalk.append_def, LabeledGraph.Walk.append_def,
      show ¬ (l₀ + l₁ + l₂) + (i + (L : ℤ)).toNat < l₀ + l₁ + l₂ by omega, ↓reduceDIte,
      show (l₀ + l₁ + l₂) + (i + (L : ℤ)).toNat - (l₀ + l₁ + l₂) = (i + (L : ℤ)).toNat by omega,
      show (i + (L : ℤ)).toNat < n by dsimp [n]; omega, pw, w, LabeledGraph.Walk.edges_ofEdgeShift]
    exact congrArg r.1 (by omega)
  have h_asymp_C' : (subsetGraph H).edgeShift.IsBackwardAsymptoticToSet
      ((subsetGraph H).edgeShift.restrictShift k z') (componentEdgeSet (subsetGraph H) C') :=
    Subshift.isBackwardAsymptoticToSet_iff.mpr
      ⟨(subsetGraph H).edgeShift.restrictShift (k + (M - M')) b₀,
        mem_componentEdgeSet_iff_forall_src.mpr fun _ ↦
          (mem_componentEdgeSet_iff_forall_src.mp hb₀) _,
        Subshift.isBackwardAsymptotic_iff.mpr ⟨M' - 1 - k, fun i hi ↦ by
          simp only [Subshift.coe_restrictShift, shift_apply]
          rw [spliceFrom_of_lt b₀ (betaMap H hH y) M M hm q (by dsimp [M'] at hi ⊢; omega)]
          simp only [Subshift.coe_restrictShift, shift_apply]
          exact congrArg b₀.1 (by dsimp [M']; omega)⟩⟩
  exact ⟨(subsetGraph H).edgeShift.restrictShift k z', hO'_sub (hL _ h_nhd),
    H.presentedShift.restrictShift k y', by rw [betaMap_restrictShift, ← hz'_eq], h_asymp_C'⟩

/-- Closure-range corollary of `lemma_28_12_25d`: if `β_H(y)` is backward asymptotic to `X_C`
for some `y ∈ Y`, then `X_C ⊆ closure (range β_H)`. -/
theorem lemma_28_12_25d_subset_closure_range (H : LabeledGraph V E A) (hH : H.IsRightResolving)
    (C : (subsetGraph H).Component) (hC : ∃ y : H.presentedShift,
      (subsetGraph H).edgeShift.IsBackwardAsymptoticToSet (betaMap H hH y)
        (componentEdgeSet (subsetGraph H) C)) :
    componentEdgeSet (subsetGraph H) C ⊆ closure (range (betaMap H hH)) :=
  let ⟨_, _, hsub⟩ := lemma_28_12_25d H hH C hC
  hsub.trans (closure_mono fun _ ⟨z, hz, _⟩ ↦ ⟨z, hz⟩)
end BetaAndMultiplicity

end Papers.arxiv_2512_01368

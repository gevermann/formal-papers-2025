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

public import Papers.arxiv_2512_01368.SubsetSection

/-!
# Strongly Canonical Subset Covers (`H'` and Theorem `\label{31-10-25hx}`)

This module formalizes Definition 4.5, Theorem 4.6,
and Equation `\eqref{30-10-25d}` of Klaus Thomsen, *On the future cover of a sofic shift*
(`arXiv:2512.01368`), under standard Lean axioms.

## Main declarations

* `asymptoticComponents`, `canonicalSubsetVertices`, `canonicalSubsetGraph`
  (`Def. \label{30-10-25}`).
* `canonicalToSubset`, `betaCanonical`, `canonicalLabelMap`,
  `dense_backwardAsymptotic_canonicalSubsetGraph`.
* `canonicalLiftEquiv`, `thm_31_10_25hx`, `eq_30_10_25d`.
-/

public section
noncomputable section
open Function Set Topology TopologicalSpace
open SymbolicDynamics.FullShift
universe u v w
namespace Papers.arxiv_2512_01368

/-! ### 1. The strongly canonical subset cover `(H', L_{H'})` (`Def. \label{30-10-25}`,
Thm. `\label{31-10-25hx}`, `\eqref{30-10-25d}`) -/

section CanonicalSubsetCover
private def anchoredWalk_hereditarySubgraph {V' E' A' : Type*} {G : LabeledGraph V' E' A'}
    {U : Set V'} (hU : G.IsHereditarySet U) {u v : U} {m : ℕ} (hm : 0 < m)
    (q : G.AnchoredWalk u.1 v.1 m) : (G.hereditarySubgraph U).AnchoredWalk u v m := by
  have hU' := LabeledGraph.isHereditarySet_iff.mp hU
  have hsrc : ∀ (k : ℕ) (hk : k < m), G.src (q.toWalk.edges ⟨k, hk⟩) ∈ U := fun k ↦ by
    induction k with
    | zero => intro hk; rw [← LabeledGraph.Walk.src_apply _ hm, q.src_eq hm]; exact u.2
    | succ k ih => intro hk; rw [← q.toWalk.adj k hk]; exact hU' _ (ih (Nat.lt_of_succ_lt hk))
  refine ⟨⟨fun i ↦ ⟨q.toWalk.edges i, hsrc i.1 i.2, hU' _ (hsrc i.1 i.2)⟩,
      fun i hi ↦ Subtype.ext (by simp [q.toWalk.adj i hi])⟩,
    fun hn ↦ Subtype.ext (by
      rw [LabeledGraph.Walk.src_apply _ hm, LabeledGraph.coe_hereditarySubgraph_src,
        ← LabeledGraph.Walk.src_apply _ hm]
      exact q.src_eq hn),
    fun hn ↦ Subtype.ext (by
      rw [LabeledGraph.Walk.tgt_apply _ hm, LabeledGraph.coe_hereditarySubgraph_tgt,
        ← LabeledGraph.Walk.tgt_apply _ hm]
      exact q.tgt_eq hn),
    fun h ↦ absurd h hm.ne'⟩

section CanonicalGraphDef
variable {V : Type u} {E : Type v} {A : Type w} [Finite V] [Finite E]
  [TopologicalSpace E] [DiscreteTopology E] [TopologicalSpace A] [T2Space A]
  (H : LabeledGraph V E A) (hH : H.IsRightResolving)

/-- Components `C` of `subsetGraph H` to whose shift `X_C` some `β_H(y)` is backward asymptotic
(`\mathcal{C}_H`). -/
def asymptoticComponents : Set (subsetGraph H).Component :=
  {C | ∃ y : H.presentedShift,
    (subsetGraph H).edgeShift.IsBackwardAsymptoticToSet (betaMap H hH y)
      (componentEdgeSet (subsetGraph H) C)}

theorem asymptoticComponents_def :
    asymptoticComponents H hH = {C | ∃ y : H.presentedShift,
      (subsetGraph H).edgeShift.IsBackwardAsymptoticToSet (betaMap H hH y)
        (componentEdgeSet (subsetGraph H) C)} := by rfl
@[simp, grind =] theorem mem_asymptoticComponents_iff {C : (subsetGraph H).Component} :
    C ∈ asymptoticComponents H hH ↔ ∃ y : H.presentedShift,
      (subsetGraph H).edgeShift.IsBackwardAsymptoticToSet (betaMap H hH y)
        (componentEdgeSet (subsetGraph H) C) := by rfl

private lemma mem_asymptoticComponents_iff_exists_forall_le {C : (subsetGraph H).Component} :
    C ∈ asymptoticComponents H hH ↔ ∃ (y : H.presentedShift) (N : ℤ),
      ∀ j ≤ N, (subsetGraph H).src ((betaMap H hH y).1 j) ∈ C.carrier := by
  refine ⟨fun ⟨y, h⟩ ↦ ?_, fun ⟨y, N, hN⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hN⟩ := Subshift.isBackwardAsymptoticToSet_iff.mp h
    obtain ⟨N, hN⟩ := Subshift.isBackwardAsymptotic_iff.mp hN
    exact ⟨y, N, fun j hj ↦ (hN j hj) ▸ (mem_componentEdgeSet_iff_forall_src.mp hr) j⟩
  · obtain ⟨r, hr, M, hM⟩ :=
      (subsetGraph H).exists_mem_componentShift_eq_of_le (betaMap H hH y).2 hN
    exact ⟨y, Subshift.isBackwardAsymptoticToSet_iff.mpr
      ⟨⟨r, (LabeledGraph.mem_componentShift_iff.mp hr).1⟩, mem_componentEdgeSet_iff.mpr hr,
        Subshift.isBackwardAsymptotic_iff.mpr ⟨M, fun j hj ↦ (hM j hj).symm⟩⟩⟩

/-- Vertices of the canonical subset cover `H'`: vertices reachable from `C ∈ \mathcal{C}_H`. -/
def canonicalSubsetVertices :
    Set {v : RawSubsetVertex V //
      ∃ x ∈ (rawSubsetGraph H).edgeShift, (rawSubsetGraph H).src (x 0) = v} :=
  {v | ∃ C ∈ asymptoticComponents H hH, ∃ u ∈ C.carrier, u = v ∨ (subsetGraph H).HasPosPath u v}

theorem canonicalSubsetVertices_def :
    canonicalSubsetVertices H hH = {v | ∃ C ∈ asymptoticComponents H hH,
      ∃ u ∈ C.carrier, u = v ∨ (subsetGraph H).HasPosPath u v} := by rfl
@[simp, grind =] theorem mem_canonicalSubsetVertices_iff {v} :
    v ∈ canonicalSubsetVertices H hH ↔
      ∃ C ∈ asymptoticComponents H hH, ∃ u ∈ C.carrier,
        u = v ∨ (subsetGraph H).HasPosPath u v := by rfl

private lemma hasPosPath_of_mem_canonical {v} (hv : v ∈ canonicalSubsetVertices H hH) :
    ∃ C ∈ asymptoticComponents H hH, ∃ u ∈ C.carrier, (subsetGraph H).HasPosPath u v :=
  let ⟨C, hC, u, hu, huv⟩ := (mem_canonicalSubsetVertices_iff H hH).mp hv
  ⟨C, hC, u, hu, huv.elim
    (fun h ↦ h ▸ LabeledGraph.isRecurrent_iff.mp (C.isRecurrent_of_mem hu)) id⟩

/-- `canonicalSubsetVertices H hH` is hereditary in `subsetGraph H`. -/
theorem canonicalSubsetVertices_isHereditarySet :
    (subsetGraph H).IsHereditarySet (canonicalSubsetVertices H hH) := by
  rw [LabeledGraph.isHereditarySet_iff]; rintro e ⟨C, hC, u, hu, huv⟩
  exact (mem_canonicalSubsetVertices_iff H hH).mpr ⟨C, hC, u, hu, Or.inr <|
    huv.elim (fun h ↦ h ▸ LabeledGraph.HasPosPath.of_edge e)
      (fun h ↦ h.trans (LabeledGraph.HasPosPath.of_edge e))⟩

/-- **Definition 4.5**: the canonical subset graph `(H', L_{H'})`, defined
as the hereditary subgraph of `H''` generated by `asymptoticComponents H hH`. -/
def canonicalSubsetGraph :
    LabeledGraph (canonicalSubsetVertices H hH)
      {e : {e : RawSubsetEdge H // ∃ x ∈ (rawSubsetGraph H).edgeShift, x 0 = e} //
        (subsetGraph H).src e ∈ canonicalSubsetVertices H hH ∧
          (subsetGraph H).tgt e ∈ canonicalSubsetVertices H hH} A :=
  (subsetGraph H).hereditarySubgraph (canonicalSubsetVertices H hH)

theorem canonicalSubsetGraph_def :
    canonicalSubsetGraph H hH =
      (subsetGraph H).hereditarySubgraph (canonicalSubsetVertices H hH) := by rfl
@[simp, grind =] theorem coe_canonicalSubsetGraph_src (e) :
    ((canonicalSubsetGraph H hH).src e).1 = (subsetGraph H).src e.1 := by
  rw [canonicalSubsetGraph_def]; simp
@[simp, grind =] theorem coe_canonicalSubsetGraph_tgt (e) :
    ((canonicalSubsetGraph H hH).tgt e).1 = (subsetGraph H).tgt e.1 := by
  rw [canonicalSubsetGraph_def]; simp
@[simp, grind =] theorem canonicalSubsetGraph_label (e) :
    (canonicalSubsetGraph H hH).label e = (subsetGraph H).label e.1 := by
  rw [canonicalSubsetGraph_def]; simp

/-- `canonicalSubsetGraph H hH` is always right-resolving. -/
theorem canonicalSubsetGraph_isRightResolving : (canonicalSubsetGraph H hH).IsRightResolving :=
  (subsetGraph_isRightResolving H).hereditarySubgraph _

/-- `canonicalSubsetGraph H hH` is always essential. -/
theorem canonicalSubsetGraph_isEssential : (canonicalSubsetGraph H hH).IsEssential := by
  rw [LabeledGraph.isEssential_iff, LabeledGraph.hasNoSources_iff]; constructor
  · exact (canonicalSubsetVertices_isHereditarySet H hH).hereditarySubgraph_hasNoSinks
      (LabeledGraph.isEssential_iff.mp (subsetGraph_isEssential H)).1
  · rintro ⟨v, hv⟩; obtain ⟨C, hC, u, hu, hp⟩ := hasPosPath_of_mem_canonical H hH hv
    obtain ⟨n, hn, ⟨p⟩⟩ := LabeledGraph.hasPosPath_iff.mp hp
    refine ⟨⟨p.toWalk.edges ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, ?_,
        (by simpa [LabeledGraph.Walk.tgt_apply] using p.tgt_eq hn :
          (subsetGraph H).tgt _ = v).symm ▸ hv⟩,
      Subtype.ext (by
        simpa [coe_canonicalSubsetGraph_tgt, LabeledGraph.Walk.tgt_apply] using p.tgt_eq hn)⟩
    rcases Nat.eq_zero_or_pos (n - 1) with hn1 | hn1
    · obtain rfl : n = 1 := by omega
      rw [show (subsetGraph H).src (p.toWalk.edges ⟨0, hn⟩) = u by
        simpa [LabeledGraph.Walk.src_apply] using p.src_eq hn]
      exact (mem_canonicalSubsetVertices_iff H hH).mpr ⟨C, hC, u, hu, Or.inl rfl⟩
    · have hadj := p.toWalk.adj (n - 2) (by omega)
      rw [show (⟨(n - 2) + 1, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from
          Fin.ext (by dsimp; omega),
        show (⟨n - 2, by omega⟩ : Fin n) = ⟨(n - 1) - 1, by omega⟩ from
          Fin.ext (by dsimp; omega)] at hadj
      have hw := (p.toWalk.take (n - 1) (Nat.sub_le n 1)).hasPosPath hn1
      rw [show (p.toWalk.take (n - 1) (Nat.sub_le n 1)).src hn1 = u by
          simpa [LabeledGraph.Walk.src_apply, LabeledGraph.Walk.take_def] using p.src_eq hn,
        show (p.toWalk.take (n - 1) (Nat.sub_le n 1)).tgt hn1 =
            (subsetGraph H).src (p.toWalk.edges ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) by
          simpa [LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.take_def] using hadj] at hw
      exact (mem_canonicalSubsetVertices_iff H hH).mpr ⟨C, hC, u, hu, Or.inr hw⟩

/-- Canonical edge-shift inclusion `X_{H'} → X_{H''}`. -/
def canonicalToSubset (x : (canonicalSubsetGraph H hH).edgeShift) : (subsetGraph H).edgeShift :=
  ⟨fun i ↦ (x.1 i).1, LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ by
    have h := congrArg Subtype.val (LabeledGraph.mem_edgeShift_iff.mp x.2 i)
    rwa [coe_canonicalSubsetGraph_tgt, coe_canonicalSubsetGraph_src] at h⟩

theorem canonicalToSubset_def (x : (canonicalSubsetGraph H hH).edgeShift) :
    (canonicalToSubset H hH x : ℤ → _) = fun i ↦ (x.1 i).1 := by rfl
@[simp, grind =] theorem coe_canonicalToSubset_apply
    (x : (canonicalSubsetGraph H hH).edgeShift) (i : ℤ) :
    (canonicalToSubset H hH x).1 i = (x.1 i).1 := by rfl
theorem injective_canonicalToSubset : Injective (canonicalToSubset H hH) := fun x₁ x₂ h ↦
  Subtype.ext <| funext fun i ↦ Subtype.ext (by
    rw [← coe_canonicalToSubset_apply H hH x₁ i, ← coe_canonicalToSubset_apply H hH x₂ i, h])

theorem isMorphism_canonicalToSubset :
    (canonicalSubsetGraph H hH).edgeShift.IsMorphism (subsetGraph H).edgeShift
      (canonicalToSubset H hH) :=
  ⟨(continuous_pi fun i ↦ continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _,
    fun k x ↦ Subtype.ext (funext fun i ↦ by simp [Subshift.coe_restrictShift, shift_apply])⟩

private def liftToCanonical {z : (subsetGraph H).edgeShift}
    (hz : ∀ i : ℤ, (subsetGraph H).src (z.1 i) ∈ canonicalSubsetVertices H hH) :
    (canonicalSubsetGraph H hH).edgeShift :=
  ⟨fun i ↦ ⟨z.1 i, hz i, by rw [LabeledGraph.mem_edgeShift_iff.mp z.2 i]; exact hz (i + 1)⟩,
    LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ Subtype.ext (by
      rw [coe_canonicalSubsetGraph_tgt, coe_canonicalSubsetGraph_src]
      exact LabeledGraph.mem_edgeShift_iff.mp z.2 i)⟩

theorem mem_range_canonicalToSubset_iff {z : (subsetGraph H).edgeShift} :
    z ∈ range (canonicalToSubset H hH) ↔
      ∀ i : ℤ, (subsetGraph H).src (z.1 i) ∈ canonicalSubsetVertices H hH :=
  ⟨fun ⟨x, hx⟩ i ↦ by rw [← hx, coe_canonicalToSubset_apply]; exact (x.1 i).2.1,
    fun hz ↦ ⟨liftToCanonical H hH hz, Subtype.ext (funext fun i ↦
      coe_canonicalToSubset_apply H hH _ i)⟩⟩

private lemma mem_range_canonicalToSubset_of_exists_forall_le {z : (subsetGraph H).edgeShift}
    (hN : ∃ N : ℤ, ∀ j ≤ N, (subsetGraph H).src (z.1 j) ∈ canonicalSubsetVertices H hH) :
    z ∈ range (canonicalToSubset H hH) := by
  obtain ⟨N, hN⟩ := hN
  have hfwd : ∀ n : ℕ,
      (subsetGraph H).src (z.1 (N + n)) ∈ canonicalSubsetVertices H hH := fun n ↦ by
    induction n with
    | zero => simpa using hN N le_rfl
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← LabeledGraph.mem_edgeShift_iff.mp z.2]
      exact (LabeledGraph.isHereditarySet_iff.mp
        (canonicalSubsetVertices_isHereditarySet H hH)) (z.1 _) ih
  rw [mem_range_canonicalToSubset_iff]; intro i
  by_cases hi : i ≤ N
  · exact hN i hi
  · have hi' := hfwd (i - N).toNat; rwa [show N + ((i - N).toNat : ℤ) = i by omega] at hi'

theorem betaMap_mem_range_canonicalToSubset (y : H.presentedShift) :
    betaMap H hH y ∈ range (canonicalToSubset H hH) := by
  obtain ⟨C, ⟨N, hN⟩, _⟩ := (subsetGraph H).existsUnique_leftTail_component (betaMap H hH y).2
  have hC : C ∈ asymptoticComponents H hH :=
    (mem_asymptoticComponents_iff_exists_forall_le H hH).mpr ⟨y, N, hN⟩
  exact mem_range_canonicalToSubset_of_exists_forall_le H hH
    ⟨N, fun j hj ↦ (mem_canonicalSubsetVertices_iff H hH).mpr ⟨C, hC, _, hN j hj, Or.inl rfl⟩⟩

/-- Canonical section `β_H : Y → X_{H'}` valued in the canonical subset cover `(H', L_{H'})`. -/
def betaCanonical (y : H.presentedShift) : (canonicalSubsetGraph H hH).edgeShift :=
  Classical.choose (betaMap_mem_range_canonicalToSubset H hH y)

theorem betaCanonical_def (y : H.presentedShift) :
    betaCanonical H hH y = Classical.choose (betaMap_mem_range_canonicalToSubset H hH y) := by rfl
@[simp, grind =] theorem canonicalToSubset_betaCanonical (y : H.presentedShift) :
    canonicalToSubset H hH (betaCanonical H hH y) = betaMap H hH y :=
  Classical.choose_spec (betaMap_mem_range_canonicalToSubset H hH y)
theorem betaCanonical_restrictShift (k : ℤ) (y : H.presentedShift) :
    betaCanonical H hH (H.presentedShift.restrictShift k y) =
      (canonicalSubsetGraph H hH).edgeShift.restrictShift k (betaCanonical H hH y) := by
  apply injective_canonicalToSubset H hH
  rw [canonicalToSubset_betaCanonical, betaMap_restrictShift,
    (isMorphism_canonicalToSubset H hH).2, canonicalToSubset_betaCanonical]

/-- Factor map `L_{H'} : X_{H'} → Y`, the restriction of `L_{H''}` to `X_{H'}`. -/
def canonicalLabelMap (x : (canonicalSubsetGraph H hH).edgeShift) : H.presentedShift :=
  subsetLabelMap H hH (canonicalToSubset H hH x)

theorem canonicalLabelMap_def (x : (canonicalSubsetGraph H hH).edgeShift) :
    canonicalLabelMap H hH x = subsetLabelMap H hH (canonicalToSubset H hH x) := by rfl
@[simp, grind =] theorem coe_canonicalLabelMap (x : (canonicalSubsetGraph H hH).edgeShift) :
    (canonicalLabelMap H hH x : ℤ → A) = oneBlockCode (canonicalSubsetGraph H hH).label x.1 := by
  rw [canonicalLabelMap_def, coe_subsetLabelMap]
  ext i; simp only [oneBlockCode_apply, coe_canonicalToSubset_apply, canonicalSubsetGraph_label]
@[simp, grind =] theorem canonicalLabelMap_betaCanonical (y : H.presentedShift) :
    canonicalLabelMap H hH (betaCanonical H hH y) = y := by
  rw [canonicalLabelMap_def, canonicalToSubset_betaCanonical, subsetLabelMap_betaMap]

/-- `canonicalLabelMap` is a factor map
`(canonicalSubsetGraph H hH).edgeShift → H.presentedShift`. -/
theorem isFactorMap_canonicalLabelMap :
    (canonicalSubsetGraph H hH).edgeShift.IsFactorMap H.presentedShift (canonicalLabelMap H hH) :=
  ⟨(isFactorMap_subsetLabelMap H hH).1.comp (isMorphism_canonicalToSubset H hH),
    fun y ↦ ⟨betaCanonical H hH y, canonicalLabelMap_betaCanonical H hH y⟩⟩

/-- `canonicalLabelMap` is right-closing. -/
theorem isRightClosing_canonicalLabelMap :
    (canonicalSubsetGraph H hH).edgeShift.IsRightClosing H.presentedShift
      (canonicalLabelMap H hH) :=
  (canonicalSubsetGraph_isRightResolving H hH).isRightClosing_of_oneBlockCode
    (coe_canonicalLabelMap H hH)

/-- `canonicalSubsetGraph H hH` presents the exact same sofic shift as `H`. -/
@[simp] theorem canonicalSubsetGraph_presentedShift :
    (canonicalSubsetGraph H hH).presentedShift = H.presentedShift := by
  ext y; rw [LabeledGraph.mem_presentedShift_iff]
  refine ⟨?_, fun hy ↦ ⟨(betaCanonical H hH ⟨y, hy⟩).1, (betaCanonical H hH ⟨y, hy⟩).2, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← subsetGraph_presentedShift H hH, LabeledGraph.mem_presentedShift_iff]
    exact ⟨(canonicalToSubset H hH ⟨x, hx⟩).1, (canonicalToSubset H hH ⟨x, hx⟩).2, funext fun i ↦
      by simp only [oneBlockCode_apply, coe_canonicalToSubset_apply, canonicalSubsetGraph_label]⟩
  · have h1 := congrArg Subtype.val (canonicalLabelMap_betaCanonical H hH ⟨y, hy⟩)
    rwa [coe_canonicalLabelMap] at h1

/-- Elements of `X_{H'}` backward asymptotic to `X_C` (`C ∈ \mathcal{C}_H`) are dense. -/
theorem dense_backwardAsymptotic_canonicalSubsetGraph :
    Dense {x : (canonicalSubsetGraph H hH).edgeShift | ∃ C ∈ asymptoticComponents H hH,
      (subsetGraph H).edgeShift.IsBackwardAsymptoticToSet (canonicalToSubset H hH x)
        (componentEdgeSet (subsetGraph H) C)} := by
  rw [dense_iff_inter_open]; rintro O hO_open ⟨x, hxO⟩
  obtain ⟨L, hL⟩ := exists_cylinder_nhd hO_open hxO; let K : ℤ := -(L : ℤ)
  obtain ⟨C, hC, u, hu, hp⟩ := hasPosPath_of_mem_canonical H hH (x.1 K).2.1
  obtain ⟨b₀, hb₀⟩ := exists_mem_componentEdgeSet (subsetGraph H) C
  obtain ⟨l₀, _, ⟨p₀⟩⟩ := LabeledGraph.hasPosPath_iff.mp
    (LabeledGraph.Component.hasPosPath_of_mem ((mem_componentEdgeSet_iff_forall_src.mp hb₀) 0) hu)
  obtain ⟨l, _, ⟨p⟩⟩ := LabeledGraph.hasPosPath_iff.mp hp
  let q := p₀.append p; let m : ℕ := l₀ + l; have hm : 0 < m := (by omega)
  let q' : (subsetGraph H).AnchoredWalk ((subsetGraph H).src (b₀.1 0))
      ((subsetGraph H).src ((canonicalToSubset H hH x).1 K)) m :=
    ⟨q.toWalk, fun h ↦ q.src_eq h,
      fun h ↦ (q.tgt_eq h).trans (by rw [coe_canonicalToSubset_apply]), fun h ↦ absurd h hm.ne'⟩
  obtain ⟨x', hx'⟩ := mem_range_canonicalToSubset_of_exists_forall_le H hH
    ⟨K - (m : ℤ) - 1, fun j hj ↦ by
      rw [spliceFrom_of_lt b₀ (canonicalToSubset H hH x) 0 K hm q' (by omega)]
      exact (mem_canonicalSubsetVertices_iff H hH).mpr
        ⟨C, hC, _, (mem_componentEdgeSet_iff_forall_src.mp hb₀) _, Or.inl rfl⟩⟩
  refine ⟨x', ⟨hL _ fun i hi ↦ Subtype.ext ?_, C, hC, ?_⟩⟩
  · rw [← coe_canonicalToSubset_apply H hH x' i, ← coe_canonicalToSubset_apply H hH x i,
      hx', spliceFrom_of_ge b₀ (canonicalToSubset H hH x) 0 K hm q' (by dsimp [K]; omega)]
  · refine Subshift.isBackwardAsymptoticToSet_iff.mpr
      ⟨(subsetGraph H).edgeShift.restrictShift (0 - (K - (m : ℤ))) b₀,
        (mem_componentEdgeSet_iff_forall_src.mpr fun _ ↦
          (mem_componentEdgeSet_iff_forall_src.mp hb₀) _),
        Subshift.isBackwardAsymptotic_iff.mpr ⟨K - (m : ℤ) - 1, fun j hj ↦ ?_⟩⟩
    rw [hx', spliceFrom_of_lt b₀ (canonicalToSubset H hH x) 0 K hm q' (by omega)]
end CanonicalGraphDef

section CanonicityTheorem
variable {V₁ E₁ V₂ E₂ A₁ A₂ : Type*} [Finite V₁] [Finite E₁] [TopologicalSpace E₁]
  [DiscreteTopology E₁] [TopologicalSpace A₁] [T2Space A₁] [Finite V₂] [Finite E₂]
  [TopologicalSpace E₂] [DiscreteTopology E₂] [TopologicalSpace A₂] [T2Space A₂]
  (G : LabeledGraph V₁ E₁ A₁) (H : LabeledGraph V₂ E₂ A₂)

section LiftDefs
variable (hG : G.IsRightResolving) (hH : H.IsRightResolving)
  (ψ : SubshiftEquiv G.presentedShift H.presentedShift) (φ : SubshiftEquiv G.edgeShift H.edgeShift)
  (hcomm : ∀ x, ψ (G.labelMap x) = H.labelMap (φ x))
include hG hH ψ φ hcomm

private lemma subsetLiftEquiv_mapsTo_range_canonical :
    MapsTo (subsetLiftEquiv G H hG hH ψ φ hcomm ∘ canonicalToSubset G hG)
      univ (range (canonicalToSubset H hH)) := by
  let φ'' := subsetLiftEquiv G H hG hH ψ φ hcomm
  let S_H : Set (subsetGraph H).edgeShift := range (canonicalToSubset H hH)
  have hS_closed : IsClosed S_H := (isCompact_range (isMorphism_canonicalToSubset H hH).1).isClosed
  have hcl_sub : closure (range (betaMap G hG)) ⊆ φ'' ⁻¹' S_H := by
    refine closure_minimal ?_ (hS_closed.preimage φ''.continuous)
    rintro _ ⟨y, rfl⟩; rw [mem_preimage, subsetLiftEquiv_betaMap]
    exact betaMap_mem_range_canonicalToSubset H hH (ψ y)
  have hD_sub : {x : (canonicalSubsetGraph G hG).edgeShift | ∃ C ∈ asymptoticComponents G hG,
      (subsetGraph G).edgeShift.IsBackwardAsymptoticToSet (canonicalToSubset G hG x)
        (componentEdgeSet (subsetGraph G) C)} ⊆ (φ'' ∘ canonicalToSubset G hG) ⁻¹' S_H := by
    rintro x ⟨C, hC, hxr⟩; obtain ⟨r, hr, hxr⟩ := Subshift.isBackwardAsymptoticToSet_iff.mp hxr
    have hr_S : φ'' r ∈ S_H := hcl_sub (lemma_28_12_25d_subset_closure_range G hG C hC hr)
    obtain ⟨N, hN⟩ := Subshift.isBackwardAsymptotic_iff.mp (φ''.isBackwardAsymptotic_iff.mpr hxr)
    refine mem_range_canonicalToSubset_of_exists_forall_le H hH ⟨N, fun j hj ↦ ?_⟩
    change (subsetGraph H).src ((φ'' (canonicalToSubset G hG x)).1 j) ∈
      canonicalSubsetVertices H hH
    rw [← hN j hj]; exact (mem_range_canonicalToSubset_iff H hH).mp hr_S j
  have huniv : univ ⊆ (φ'' ∘ canonicalToSubset G hG) ⁻¹' S_H := by
    rw [← (dense_backwardAsymptotic_canonicalSubsetGraph G hG).closure_eq]
    exact closure_minimal hD_sub
      (hS_closed.preimage (φ''.continuous.comp (isMorphism_canonicalToSubset G hG).1))
  exact fun x _ ↦ huniv (mem_univ x)

private lemma subsetLiftEquiv_symm_eq :
    (subsetLiftEquiv G H hG hH ψ φ hcomm).symm =
      subsetLiftEquiv H G hH hG ψ.symm φ.symm (fun y ↦ ψ.injective <| by
        simp only [SubshiftEquiv.toHomeomorph_apply]
        rw [ψ.apply_symm_apply, hcomm (φ.symm y), φ.apply_symm_apply]) := by
  refine SubshiftEquiv.ext fun z ↦ ?_
  rw [subsetLiftEquiv_symm_apply, subsetLiftEquiv_def]
  congr 1; refine Subtype.ext (NonemptyCompacts.ext ?_)
  rw [coe_fiberEquiv_symm_apply, coe_fiberEquiv_apply, SubshiftEquiv.symm_toHomeomorph]; rfl

/-- The canonical conjugacy `φ' : X_{G'} ≃ X_{H'}` obtained by restricting `subsetLiftEquiv`. -/
def canonicalLiftEquiv :
    SubshiftEquiv (canonicalSubsetGraph G hG).edgeShift (canonicalSubsetGraph H hH).edgeShift :=
  let φ'' := subsetLiftEquiv G H hG hH ψ φ hcomm
  let hcomm' : ∀ y, ψ.symm (H.labelMap y) = G.labelMap (φ.symm y) := fun y ↦ ψ.injective <| by
    simp only [SubshiftEquiv.toHomeomorph_apply]
    rw [ψ.apply_symm_apply, hcomm (φ.symm y), φ.apply_symm_apply]
  let hto x := (mem_range_canonicalToSubset_iff H hH).mp
    (subsetLiftEquiv_mapsTo_range_canonical G H hG hH ψ φ hcomm (mem_univ x))
  let hinv y := (mem_range_canonicalToSubset_iff G hG).mp (by
    rw [subsetLiftEquiv_symm_eq G H hG hH ψ φ hcomm]
    exact subsetLiftEquiv_mapsTo_range_canonical H G hH hG ψ.symm φ.symm hcomm' (mem_univ y))
  let toFun x := liftToCanonical H hH (hto x); let invFun y := liftToCanonical G hG (hinv y)
  have hto_eq (x) : canonicalToSubset H hH (toFun x) = φ'' (canonicalToSubset G hG x) :=
    Subtype.ext (funext fun i ↦ coe_canonicalToSubset_apply H hH (toFun x) i)
  have hinv_eq (y) : canonicalToSubset G hG (invFun y) = φ''.symm (canonicalToSubset H hH y) :=
    Subtype.ext (funext fun i ↦ coe_canonicalToSubset_apply G hG (invFun y) i)
  SubshiftEquiv.ofEquiv
    ⟨toFun, invFun,
      fun x ↦ injective_canonicalToSubset G hG (by rw [hinv_eq, hto_eq, φ''.symm_apply_apply]),
      fun y ↦ injective_canonicalToSubset H hH (by rw [hto_eq, hinv_eq, φ''.apply_symm_apply])⟩
    ((continuous_pi fun i ↦ ((continuous_apply i).comp (continuous_subtype_val.comp
      (φ''.continuous.comp (isMorphism_canonicalToSubset G hG).1))).subtype_mk _).subtype_mk _)
    ((continuous_pi fun i ↦ ((continuous_apply i).comp (continuous_subtype_val.comp
      (φ''.symm.continuous.comp
        (isMorphism_canonicalToSubset H hH).1))).subtype_mk _).subtype_mk _)
    fun k x ↦ injective_canonicalToSubset H hH (by
      change canonicalToSubset H hH
          (toFun ((canonicalSubsetGraph G hG).edgeShift.restrictShift k x)) =
        canonicalToSubset H hH ((canonicalSubsetGraph H hH).edgeShift.restrictShift k (toFun x))
      rw [hto_eq, (isMorphism_canonicalToSubset G hG).2, φ''.map_restrictShift, ← hto_eq,
        ← (isMorphism_canonicalToSubset H hH).2])

theorem canonicalLiftEquiv_def (x : (canonicalSubsetGraph G hG).edgeShift) :
    canonicalToSubset H hH (canonicalLiftEquiv G H hG hH ψ φ hcomm x) =
      subsetLiftEquiv G H hG hH ψ φ hcomm (canonicalToSubset G hG x) := by
  exact Subtype.ext (funext fun i ↦ coe_canonicalToSubset_apply H hH _ i)

@[simp, grind =] theorem canonicalToSubset_canonicalLiftEquiv
    (x : (canonicalSubsetGraph G hG).edgeShift) :
    canonicalToSubset H hH (canonicalLiftEquiv G H hG hH ψ φ hcomm x) =
      subsetLiftEquiv G H hG hH ψ φ hcomm (canonicalToSubset G hG x) :=
  canonicalLiftEquiv_def G H hG hH ψ φ hcomm x

@[simp, grind =] theorem canonicalLabelMap_canonicalLiftEquiv
    (x : (canonicalSubsetGraph G hG).edgeShift) :
    canonicalLabelMap H hH (canonicalLiftEquiv G H hG hH ψ φ hcomm x) =
      ψ (canonicalLabelMap G hG x) := by
  rw [canonicalLabelMap_def, canonicalToSubset_canonicalLiftEquiv, cor_17_11_25]; rfl

@[simp, grind =] theorem canonicalLiftEquiv_betaCanonical (y : G.presentedShift) :
    canonicalLiftEquiv G H hG hH ψ φ hcomm (betaCanonical G hG y) = betaCanonical H hH (ψ y) := by
  apply injective_canonicalToSubset H hH
  rw [canonicalToSubset_canonicalLiftEquiv, canonicalToSubset_betaCanonical,
    subsetLiftEquiv_betaMap, canonicalToSubset_betaCanonical]
end LiftDefs

private lemma automorphism_symm_betaCanonical {V' E' A' : Type*} [Finite V'] [Finite E']
    [TopologicalSpace E'] [DiscreteTopology E'] [TopologicalSpace A'] [T2Space A']
    (G₀ : LabeledGraph V' E' A') (hG₀ : G₀.IsRightResolving)
    (γ : SubshiftEquiv (canonicalSubsetGraph G₀ hG₀).edgeShift
      (canonicalSubsetGraph G₀ hG₀).edgeShift)
    (hγ_lbl : ∀ z, canonicalLabelMap G₀ hG₀ (γ z) = canonicalLabelMap G₀ hG₀ z)
    (y : G₀.presentedShift) :
    γ.symm (betaCanonical G₀ hG₀ y) = betaCanonical G₀ hG₀ y := by
  obtain ⟨U, f₀, hf₀⟩ :=
    (Subshift.isMorphism_iff_exists_restrictedSlidingBlockCode _ _ γ).mp γ.isMorphism
  let R : ℕ := U.sup Int.natAbs
  have hγ_loc : ∀ (r₁ r₂ : (canonicalSubsetGraph G₀ hG₀).edgeShift) (i : ℤ),
      (∀ t : ℤ, i - (R : ℤ) ≤ t → t ≤ i + (R : ℤ) → r₁.1 t = r₂.1 t) →
      (γ r₁).1 i = (γ r₂).1 i := fun r₁ r₂ i ht ↦ by
    have h1 := congrFun (hf₀ r₁) i; have h2 := congrFun (hf₀ r₂) i
    rw [Subshift.restrictedSlidingBlockCode_apply] at h1 h2; rw [h1, h2]; congr 1
    exact Subtype.ext (funext fun u ↦ ht (i + u.1)
      (by have hu := Finset.le_sup (f := Int.natAbs) u.2; omega)
      (by have hu := Finset.le_sup (f := Int.natAbs) u.2; omega))
  let x := betaCanonical G₀ hG₀ y; let x'' := γ.symm x
  have hx''_lbl : canonicalLabelMap G₀ hG₀ x'' = y := by
    rw [← hγ_lbl x'', γ.apply_symm_apply, canonicalLabelMap_betaCanonical]
  refine injective_canonicalToSubset G₀ hG₀ (eq_of_le_src_eq_of_label_eq G₀ hG₀
    (by change canonicalLabelMap G₀ hG₀ x'' = canonicalLabelMap G₀ hG₀ x
        rw [hx''_lbl, canonicalLabelMap_betaCanonical]) 0 fun K₀ _ ↦ Subset.antisymm
    (by rw [canonicalToSubset_betaCanonical]; exact
      src_subset_src_betaMap_of_label_eq G₀ hG₀ hx''_lbl K₀) ?_)
  let K : ℤ := K₀ - (R : ℤ)
  obtain ⟨C, hC, u, hu, hp⟩ := hasPosPath_of_mem_canonical G₀ hG₀ (x''.1 K).2.1
  obtain ⟨y', N₀, hN₀⟩ := (mem_asymptoticComponents_iff_exists_forall_le G₀ hG₀).mp hC
  obtain ⟨l₀, _, ⟨p₀⟩⟩ := LabeledGraph.hasPosPath_iff.mp
    (LabeledGraph.Component.hasPosPath_of_mem (hN₀ N₀ le_rfl) hu)
  obtain ⟨l, _, ⟨p⟩⟩ := LabeledGraph.hasPosPath_iff.mp hp
  let q := p₀.append p; let m : ℕ := l₀ + l; have hm : 0 < m := (by omega)
  let b₀ := betaCanonical G₀ hG₀ y'; let M : ℤ := K - (m : ℤ)
  let b' := (canonicalSubsetGraph G₀ hG₀).edgeShift.restrictShift (N₀ - M) b₀
  let q_c := anchoredWalk_hereditarySubgraph (canonicalSubsetVertices_isHereditarySet G₀ hG₀) hm
    ⟨q.toWalk, fun h ↦ (q.src_eq h).trans (by
        rw [coe_canonicalSubsetGraph_src, ← coe_canonicalToSubset_apply G₀ hG₀ b₀ N₀,
          canonicalToSubset_betaCanonical]),
      fun h ↦ (q.tgt_eq h).trans (coe_canonicalSubsetGraph_src G₀ hG₀ (x''.1 K)).symm,
      fun h ↦ absurd h hm.ne'⟩
  let z := spliceFrom b₀ x'' N₀ K hm q_c; let j₀ : ℤ := M - 1 - (R : ℤ)
  have hγz_j₀ : (γ z).1 j₀ = (γ b').1 j₀ := hγ_loc z b' j₀ fun t _ ht ↦
    spliceFrom_of_lt b₀ x'' N₀ K hm q_c (by dsimp [j₀, M] at ht; omega)
  have hz_j₀ : z.1 j₀ = b'.1 j₀ := spliceFrom_of_lt b₀ x'' N₀ K hm q_c (by dsimp [j₀, M]; omega)
  have hsub_j₀ : ((subsetGraph G₀).src ((canonicalToSubset G₀ hG₀ (γ z)).1 j₀)).1.1 ⊆
      ((subsetGraph G₀).src ((canonicalToSubset G₀ hG₀ z).1 j₀)).1.1 := by
    rw [coe_canonicalToSubset_apply, coe_canonicalToSubset_apply, hγz_j₀, hz_j₀,
      ← coe_canonicalToSubset_apply G₀ hG₀ (γ b') j₀, ← coe_canonicalToSubset_apply G₀ hG₀ b' j₀]
    have hγb' : canonicalToSubset G₀ hG₀ (γ b') = (subsetGraph G₀).edgeShift.restrictShift
        (N₀ - M) (canonicalToSubset G₀ hG₀ (γ b₀)) := by
      rw [show b' = _ from rfl, γ.map_restrictShift, (isMorphism_canonicalToSubset G₀ hG₀).2]
    have hsub_y' := src_subset_src_betaMap_of_label_eq G₀ hG₀
      (by change canonicalLabelMap G₀ hG₀ (γ b₀) = y'
          rw [hγ_lbl, canonicalLabelMap_betaCanonical]) (N₀ - M + j₀)
    rw [hγb', (isMorphism_canonicalToSubset G₀ hG₀).2, canonicalToSubset_betaCanonical]
    simpa [Subshift.coe_restrictShift, shift_apply] using hsub_y'
  have hprop := subsetSrc_mono_of_le G₀ hG₀
    (fun i _ ↦ congrFun (congrArg Subtype.val (hγ_lbl z)) i)
    hsub_j₀ (show j₀ ≤ K₀ by dsimp [j₀, M, K]; omega)
  have hγz_K₀ : (γ z).1 K₀ = x.1 K₀ := by
    rw [show x = γ x'' from (γ.apply_symm_apply x).symm]
    exact hγ_loc z x'' K₀ fun t ht _ ↦ spliceFrom_of_ge b₀ x'' N₀ K hm q_c (by omega)
  have hz_K₀ : z.1 K₀ = x''.1 K₀ := spliceFrom_of_ge b₀ x'' N₀ K hm q_c (by dsimp [K]; omega)
  rwa [coe_canonicalToSubset_apply, coe_canonicalToSubset_apply, hγz_K₀, hz_K₀,
    ← coe_canonicalToSubset_apply G₀ hG₀ x K₀, ← coe_canonicalToSubset_apply G₀ hG₀ x'' K₀]
    at hprop

section ThmMain
variable (hG : G.IsRightResolving) (hH : H.IsRightResolving)
  (ψ : SubshiftEquiv G.presentedShift H.presentedShift) (φ : SubshiftEquiv G.edgeShift H.edgeShift)
  (hcomm : ∀ x, ψ (G.labelMap x) = H.labelMap (φ x))
include hG hH ψ φ hcomm

/-- **Theorem 4.6**: given right-resolving presentations `G, H` and a
conjugacy `φ : X_G ≃ X_H` lifting `ψ : Y ≃ Z`, there is a unique conjugacy `φ' : X_{G'} ≃ X_{H'}`
such that `L_{H'} ∘ φ' = ψ ∘ L_{G'}`. -/
theorem thm_31_10_25hx :
    ∃! φ' : SubshiftEquiv (canonicalSubsetGraph G hG).edgeShift
        (canonicalSubsetGraph H hH).edgeShift,
      ∀ x, canonicalLabelMap H hH (φ' x) = ψ (canonicalLabelMap G hG x) := by
  let φ' := canonicalLiftEquiv G H hG hH ψ φ hcomm
  refine ⟨φ', canonicalLabelMap_canonicalLiftEquiv G H hG hH ψ φ hcomm, fun lam hlam ↦ ?_⟩
  let γ := lam.trans φ'.symm
  have hγ_lbl : ∀ z, canonicalLabelMap G hG (γ z) = canonicalLabelMap G hG z := fun z ↦ by
    apply ψ.injective; dsimp only [γ, SubshiftEquiv.trans_apply, SubshiftEquiv.toHomeomorph_apply]
    rw [← canonicalLabelMap_canonicalLiftEquiv G H hG hH ψ φ hcomm (φ'.symm (lam z)),
      φ'.apply_symm_apply, hlam z]
  let E_eq : Set (canonicalSubsetGraph G hG).edgeShift := {x | γ x = x}
  have hE_closed : IsClosed E_eq := isClosed_eq γ.continuous continuous_id
  have hβ_sub : closure (range (betaCanonical G hG)) ⊆ E_eq :=
    closure_minimal (fun _ ⟨y, hy⟩ ↦ hy ▸ by
      have h1 := congrArg γ (automorphism_symm_betaCanonical G hG γ hγ_lbl y)
      rw [γ.apply_symm_apply] at h1; exact h1.symm) hE_closed
  have hcl_img : closure (range (betaMap G hG)) ⊆
      canonicalToSubset G hG '' closure (range (betaCanonical G hG)) :=
    closure_minimal (by rintro _ ⟨y, rfl⟩; exact ⟨betaCanonical G hG y, subset_closure ⟨y, rfl⟩,
        canonicalToSubset_betaCanonical G hG y⟩)
      (isClosed_closure.isCompact.image (isMorphism_canonicalToSubset G hG).1).isClosed
  have hD_sub : {x : (canonicalSubsetGraph G hG).edgeShift | ∃ C ∈ asymptoticComponents G hG,
      (subsetGraph G).edgeShift.IsBackwardAsymptoticToSet (canonicalToSubset G hG x)
        (componentEdgeSet (subsetGraph G) C)} ⊆ E_eq := by
    rintro x ⟨C, hC, hxr⟩; obtain ⟨r, hr, hxr⟩ := Subshift.isBackwardAsymptoticToSet_iff.mp hxr
    obtain ⟨x_r, hx_r_cl, hx_r_eq⟩ := hcl_img (lemma_28_12_25d_subset_closure_range G hG C hC hr)
    obtain ⟨N, hN⟩ := Subshift.isBackwardAsymptotic_iff.mp hxr
    have hasymp : (canonicalSubsetGraph G hG).edgeShift.IsBackwardAsymptotic x x_r :=
      Subshift.isBackwardAsymptotic_iff.mpr ⟨N, fun j hj ↦ Subtype.ext <| by
        rw [← coe_canonicalToSubset_apply G hG x_r j, ← coe_canonicalToSubset_apply G hG x j,
          hx_r_eq]
        exact hN j hj⟩
    have hγ_asymp := γ.isMorphism.isBackwardAsymptotic hasymp
    rw [show γ x_r = x_r from hβ_sub hx_r_cl] at hγ_asymp
    exact (Subshift.isRightClosing_iff.mp (isRightClosing_canonicalLabelMap G hG))
      (γ x) x (hγ_asymp.trans hasymp.symm) (hγ_lbl x)
  have huniv : univ ⊆ E_eq := by
    rw [← (dense_backwardAsymptotic_canonicalSubsetGraph G hG).closure_eq]
    exact closure_minimal hD_sub hE_closed
  refine SubshiftEquiv.ext fun x ↦ ?_
  have hlamx := congrArg φ' (show γ x = x from huniv (mem_univ x))
  dsimp only [γ, SubshiftEquiv.trans_apply] at hlamx; rwa [φ'.apply_symm_apply] at hlamx

/-- **Equation `\eqref{30-10-25d}`**: the unique conjugacy `φ' : X_{G'} ≃ X_{H'}` from
`thm_31_10_25hx` intertwines the canonical sections `β_G` and `β_H` via `ψ`. -/
theorem eq_30_10_25d (φ' : SubshiftEquiv (canonicalSubsetGraph G hG).edgeShift
      (canonicalSubsetGraph H hH).edgeShift)
    (hsq : ∀ x, canonicalLabelMap H hH (φ' x) = ψ (canonicalLabelMap G hG x))
    (y : G.presentedShift) : φ' (betaCanonical G hG y) = betaCanonical H hH (ψ y) := by
  obtain ⟨_, _, huniq⟩ := thm_31_10_25hx G H hG hH ψ φ hcomm
  rw [(huniq φ' hsq).trans
      (huniq _ (canonicalLabelMap_canonicalLiftEquiv G H hG hH ψ φ hcomm)).symm,
    canonicalLiftEquiv_betaCanonical]
end ThmMain
end CanonicityTheorem
end CanonicalSubsetCover
end Papers.arxiv_2512_01368

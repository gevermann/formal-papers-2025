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

public import Papers.arxiv_2512_01368.RegularityExamples
public import Papers.arxiv_2512_01368.UniversalCoverExamples
public import Papers.arxiv_2512_01368.SubsetCanonicity
public import Papers.arxiv_2512_01368.CanonicalCovers
public import PaperLib.Dynamics.SymbolicDynamics.MarkovTrace

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Canonical Subset Model Helpers and Even-Shift Examples (§4.2)

Finite-model isomorphism criteria for `canonicalSubsetGraph` together with the four-way cover
separation for the even shift (`§1`, `futurecover3.tex:413–426`, and `§4.2`, Example
`\label{evenshift}`, `futurecover3.tex:1814–1849`) from Klaus Thomsen, *On the future cover of a
sofic shift* (`arXiv:2512.01368` `v4`), under standard Lean axioms.

## Main declarations

* `mem_range_of_mem_canonicalSubsetVertices` & `canonicalSubsetGraphEquivOfModel`: finite-model
  identification criteria for `canonicalSubsetGraph G hG`.
* `evenZeroCanonicalModel` & `evenZeroCanonicalModel_equiv_canonicalSubsetGraph`.
* `evenFutureCanonicalModel`, `evenFutureCanonicalModel_equiv_canonicalSubsetGraph`, &
  `not_mem_canonicalSubsetVertices_evenFutureGraph_ab_c` (matching `v4`'s `{a,c}` and `{b,c}`
  vertices).
* `evenShift_four_covers_pairwise_nonEquiv`: all six pairwise labeled-graph non-isomorphisms
  among `evenZeroShiftGraph`, `evenFutureGraph`, `canonicalSubsetGraph evenZeroShiftGraph _`, and
  `canonicalSubsetGraph evenFutureGraph _`.
* `natCard_periodicPts_eq_of_subshiftEquiv` & `dense_periodicPts_iff_of_subshiftEquiv`: conjugacy
  invariants used to separate the four even-shift edge shifts (`(1, 3)`, `(2, 4)` dense,
  `(2, 4)` non-dense, `(2, 6)`).
* `evenZeroShiftGraph_equiv_fischerCover`, `evenZeroShiftGraph_edgeShiftEquiv_fischerCover`,
  `evenFutureGraph_edgeShiftEquiv_futureCover`,
  `evenZeroCanonicalModel_edgeShiftEquiv_fischerCanonical`, and
  `evenFutureCanonicalModel_edgeShiftEquiv_futureCanonical`: links from the four explicit models
  to `fischerCoverGraph`, `futureCoverGraph`, `fischerCanonicalGraph`, and `futureCanonicalGraph`.
* `evenShift_four_covers_pairwise_nonConjugate` & `evenShift_four_covers_not_coverIsomorphic`:
  all six pairwise edge-shift non-conjugacies, cover non-isomorphisms, and labeled-graph
  non-isomorphisms among the four canonical covers of the even shift.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01368

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology

section Section6Helpers

/-- Every vertex in `canonicalSubsetVertices G hG` lies in `range S` whenever `range S` captures
every `betaMap` source subset and is closed under outgoing subset transitions. -/
theorem mem_range_of_mem_canonicalSubsetVertices {V E A : Type*} [Finite V] [Finite E]
    [TopologicalSpace E] [DiscreteTopology E] [TopologicalSpace A] [T2Space A]
    {G : LabeledGraph V E A} (hG : G.IsRightResolving)
    {n m : ℕ} (M : LabeledGraph (Fin n) (Fin m) A) (S : Fin n → Set V)
    (hM_tgt : ∀ e : Fin m,
      {w : V | ∃ h : E, G.src h ∈ S (M.src e) ∧ G.label h = M.label e ∧ G.tgt h = w} =
        S (M.tgt e))
    (hM_allOut : ∀ (i : Fin n) (a : A),
      (S i ⊆ {v : V | ∃ h : E, G.src h = v ∧ G.label h = a}) →
      ∃ e : Fin m, M.src e = i ∧ M.label e = a)
    (hβ_surj : ∀ (y : G.presentedShift) (j : ℤ),
      ((subsetGraph G).src ((betaMap G hG y).1 j)).1.1 ∈ range S)
    {v} (hv : v ∈ canonicalSubsetVertices G hG) : v.1.1 ∈ range S := by
  obtain ⟨C, hC, u, hu, huv⟩ := (mem_canonicalSubsetVertices_iff G hG).mp hv
  obtain ⟨y, hy⟩ := (mem_asymptoticComponents_iff G hG).mp hC
  obtain ⟨r, hr, hbyr⟩ := Subshift.isBackwardAsymptoticToSet_iff.mp hy
  obtain ⟨N, hN⟩ := Subshift.isBackwardAsymptotic_iff.mp hbyr
  let w₀ := (subsetGraph G).src ((betaMap G hG y).1 N)
  have hw₀ : w₀ ∈ C.carrier := by
    change (subsetGraph G).src ((betaMap G hG y).1 N) ∈ C.carrier
    rw [← hN N le_rfl]; exact (mem_componentEdgeSet_iff_forall_src.mp hr) N
  have hw₀_range : w₀.1.1 ∈ range S := hβ_surj y N
  have hw₀v : (subsetGraph G).HasPosPath w₀ v :=
    huv.elim (fun h ↦ h ▸ LabeledGraph.Component.hasPosPath_of_mem hw₀ hu)
      (fun hp ↦ (LabeledGraph.Component.hasPosPath_of_mem hw₀ hu).trans hp)
  have hstep : ∀ e, ((subsetGraph G).src e).1.1 ∈ range S →
      ((subsetGraph G).tgt e).1.1 ∈ range S := fun e ⟨i, hi⟩ ↦ by
    have hsub : S i ⊆ {w : V | ∃ h : E, G.src h = w ∧ G.label h = e.1.label} := by
      rw [hi, coe_subsetGraph_src]; exact e.1.hasOut
    obtain ⟨em, hms, hml⟩ := hM_allOut i e.1.label hsub
    refine ⟨M.tgt em, ?_⟩
    rw [coe_subsetGraph_tgt, ← hM_tgt em]
    congr 1; ext w
    have hsrc : e.1.src.1 = S (M.src em) := by
      rw [← coe_subsetGraph_src (H := G), ← hi, hms]
    simp only [hsrc, hml]
  obtain ⟨k, hk, ⟨p⟩⟩ := LabeledGraph.hasPosPath_iff.mp hw₀v
  have hwalk : ∀ (t : ℕ) (w : (subsetGraph G).Walk t) (ht : 0 < t),
      (w.src ht).1.1 ∈ range S → (w.tgt ht).1.1 ∈ range S := fun t ↦ by
    induction t with
    | zero => intro _ ht; omega
    | succ d ih =>
      intro w ht hw_src
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · have h0 := hstep (w.edges ⟨0, ht⟩) (by simpa [LabeledGraph.Walk.src_apply] using hw_src)
        simpa [LabeledGraph.Walk.tgt_apply] using h0
      · have hadj := w.adj (d - 1) (by omega)
        rw [show (⟨(d - 1) + 1, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ from
          Fin.ext (by dsimp; omega)] at hadj
        have hprev := ih (w.take d (Nat.le_succ d)) hd
          (by simpa [LabeledGraph.Walk.src_apply, LabeledGraph.Walk.take_def] using hw_src)
        have htgt : (w.take d (Nat.le_succ d)).tgt hd =
            (subsetGraph G).src (w.edges ⟨d, Nat.lt_succ_self d⟩) := by
          simpa [LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.take_def] using hadj
        rw [htgt] at hprev
        simpa [LabeledGraph.Walk.tgt_apply] using hstep _ hprev
  have hres := hwalk k p.toWalk hk (by rwa [p.src_eq hk])
  rwa [p.tgt_eq hk] at hres

/-- Finite-model equivalence criterion for `canonicalSubsetGraph G hG`. -/
theorem canonicalSubsetGraphEquivOfModel {V E A : Type*} [Finite V] [Finite E]
    [TopologicalSpace E] [DiscreteTopology E] [TopologicalSpace A] [T2Space A]
    {G : LabeledGraph V E A} (hG : G.IsRightResolving)
    {n m : ℕ} (M : LabeledGraph (Fin n) (Fin m) A)
    (hM_ess : M.IsEssential) (hM_rr : M.IsRightResolving)
    (S : Fin n → Set V) (hS_ne : ∀ i : Fin n, (S i).Nonempty) (hS_inj : Injective S)
    (hM_out : ∀ e : Fin m, ∀ v ∈ S (M.src e), ∃ h : E, G.src h = v ∧ G.label h = M.label e)
    (hM_tgt : ∀ e : Fin m,
      {w : V | ∃ h : E, G.src h ∈ S (M.src e) ∧ G.label h = M.label e ∧ G.tgt h = w} =
        S (M.tgt e))
    (hM_allOut : ∀ (i : Fin n) (a : A),
      (S i ⊆ {v : V | ∃ h : E, G.src h = v ∧ G.label h = a}) →
      ∃ e : Fin m, M.src e = i ∧ M.label e = a)
    (hβ_surj : ∀ (y : G.presentedShift) (j : ℤ),
      ((subsetGraph G).src ((betaMap G hG y).1 j)).1.1 ∈ range S)
    (hM_hit : ∀ i : Fin n,
      (∃ (y : G.presentedShift) (j : ℤ),
        ((subsetGraph G).src ((betaMap G hG y).1 j)).1.1 = S i) ∨
      ∃ i₀ : Fin n,
        (∃ (y : G.presentedShift) (j : ℤ),
          ((subsetGraph G).src ((betaMap G hG y).1 j)).1.1 = S i₀) ∧
        M.HasPosPath i₀ i) :
    Nonempty (LabeledGraphEquiv M (canonicalSubsetGraph G hG)) := by
  let rawHom : LabeledGraphHom M (rawSubsetGraph G) :=
    { vertMap := fun i ↦ ⟨S i, hS_ne i⟩
      edgeMap := fun e ↦ ⟨⟨S (M.src e), hS_ne (M.src e)⟩, M.label e, hM_out e⟩
      map_src := fun e ↦ rawSubsetGraph_src G _
      map_tgt := fun e ↦ Subtype.ext (by rw [coe_rawSubsetGraph_tgt]; exact hM_tgt e)
      map_label := fun e ↦ rawSubsetGraph_label G _ }
  have hex_v (i : Fin n) : ∃ x ∈ (rawSubsetGraph G).edgeShift,
      (rawSubsetGraph G).src (x 0) = rawHom.vertMap i := by
    obtain ⟨γ, hγ, hγ0⟩ := hM_ess.hasNoSinks.exists_mem_oneSidedShift_src_eq i
    obtain ⟨x, hx, hxγ⟩ := hM_ess.hasNoSources.exists_mem_edgeShift_of_mem_oneSidedShift hγ
    let z := rawHom.edgeShiftMap ⟨x, hx⟩
    exact ⟨z.1, z.2, by
      rw [LabeledGraphHom.coe_edgeShiftMap_apply, rawHom.map_src]
      congr 1; exact (congrArg M.src (hxγ 0)).trans hγ0⟩
  have hex_e (e : Fin m) : ∃ x ∈ (rawSubsetGraph G).edgeShift, x 0 = rawHom.edgeMap e := by
    obtain ⟨x, hx, hx0⟩ :=
      hM_ess.exists_mem_edgeShift_extending_walk (LabeledGraph.Walk.single M e) Nat.one_pos
    let z := rawHom.edgeShiftMap ⟨x, hx⟩
    refine ⟨z.1, z.2, ?_⟩
    rw [LabeledGraphHom.coe_edgeShiftMap_apply]
    have h0 := hx0 ⟨0, Nat.one_pos⟩
    rw [LabeledGraph.Walk.edges_single] at h0
    exact congrArg rawHom.edgeMap (by simpa using h0)
  let subHom : LabeledGraphHom M (subsetGraph G) :=
    { vertMap := fun i ↦ ⟨rawHom.vertMap i, hex_v i⟩
      edgeMap := fun e ↦ ⟨rawHom.edgeMap e, hex_e e⟩
      map_src := fun _ ↦ Subtype.ext (by rw [coe_subsetGraph_src])
      map_tgt := fun e ↦ Subtype.ext (Subtype.ext (by
        rw [coe_subsetGraph_tgt]; exact hM_tgt e))
      map_label := fun _ ↦ by rw [subsetGraph_label] }
  have hcanon_hit : ∀ (y : G.presentedShift) (j : ℤ) {i : Fin n},
      ((subsetGraph G).src ((betaMap G hG y).1 j)).1.1 = S i →
      subHom.vertMap i ∈ canonicalSubsetVertices G hG := by
    intro y j i hy
    have hmem : (subsetGraph G).src ((betaMap G hG y).1 j) ∈ canonicalSubsetVertices G hG := by
      rw [← canonicalToSubset_betaCanonical G hG y, coe_canonicalToSubset_apply]
      exact ((betaCanonical G hG y).1 j).2.1
    have heq : subHom.vertMap i = (subsetGraph G).src ((betaMap G hG y).1 j) :=
      Subtype.ext (Subtype.ext hy.symm)
    rwa [heq]
  have hher_walk : ∀ (k : ℕ) (w : M.Walk k) (hk : 0 < k),
      subHom.vertMap (w.src hk) ∈ canonicalSubsetVertices G hG →
      subHom.vertMap (w.tgt hk) ∈ canonicalSubsetVertices G hG := fun k ↦ by
    induction k with
    | zero => intro _ hk; omega
    | succ d ih =>
      intro w hk hsrc
      have hher :=
        LabeledGraph.isHereditarySet_iff.mp (canonicalSubsetVertices_isHereditarySet G hG)
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [LabeledGraph.Walk.tgt_apply, ← subHom.map_tgt]
        exact hher (subHom.edgeMap _) (by
          rw [subHom.map_src]; simpa [LabeledGraph.Walk.src_apply] using hsrc)
      · have hadj := w.adj (d - 1) (by omega)
        rw [show (⟨(d - 1) + 1, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ from
          Fin.ext (by dsimp; omega)] at hadj
        have hprev := ih (w.take d (Nat.le_succ d)) hd
          (by simpa [LabeledGraph.Walk.src_apply, LabeledGraph.Walk.take_def] using hsrc)
        have htgt :
            (w.take d (Nat.le_succ d)).tgt hd = M.src (w.edges ⟨d, Nat.lt_succ_self d⟩) := by
          simpa [LabeledGraph.Walk.tgt_apply, LabeledGraph.Walk.take_def] using hadj
        rw [htgt] at hprev
        rw [LabeledGraph.Walk.tgt_apply, ← subHom.map_tgt]
        exact hher (subHom.edgeMap _) (by rw [subHom.map_src]; exact hprev)
  have hcanon (i : Fin n) : subHom.vertMap i ∈ canonicalSubsetVertices G hG := by
    rcases hM_hit i with ⟨y, j, hy⟩ | ⟨i₀, ⟨y, j, hy⟩, hp⟩
    · exact hcanon_hit y j hy
    · obtain ⟨k, hk, ⟨p⟩⟩ := LabeledGraph.hasPosPath_iff.mp hp
      have hres := hher_walk k p.toWalk hk (by rw [p.src_eq hk]; exact hcanon_hit y j hy)
      rwa [p.tgt_eq hk] at hres
  let φ : LabeledGraphHom M (canonicalSubsetGraph G hG) :=
    { vertMap := fun i ↦ ⟨subHom.vertMap i, hcanon i⟩
      edgeMap := fun e ↦ ⟨subHom.edgeMap e,
        ⟨by rw [subHom.map_src]; exact hcanon (M.src e),
         by rw [subHom.map_tgt]; exact hcanon (M.tgt e)⟩⟩
      map_src := fun e ↦ Subtype.ext (by
        rw [coe_canonicalSubsetGraph_src]; exact subHom.map_src e)
      map_tgt := fun e ↦ Subtype.ext (by
        rw [coe_canonicalSubsetGraph_tgt]; exact subHom.map_tgt e)
      map_label := fun e ↦ by rw [canonicalSubsetGraph_label]; exact subHom.map_label e }
  have hv_inj : Injective φ.vertMap := fun i₁ i₂ heq ↦
    hS_inj (congrArg (fun u : canonicalSubsetVertices G hG ↦ u.1.1.1) heq)
  have hv_surj : Surjective φ.vertMap := fun ⟨v, hv⟩ ↦ by
    obtain ⟨i, hi⟩ := mem_range_of_mem_canonicalSubsetVertices hG M S hM_tgt hM_allOut hβ_surj hv
    exact ⟨i, Subtype.ext (Subtype.ext (Subtype.ext hi))⟩
  have hout : ∀ (i : Fin n) (e' : _),
      (canonicalSubsetGraph G hG).src e' = φ.vertMap i →
      ∃ e : Fin m, M.src e = i ∧ M.label e = (canonicalSubsetGraph G hG).label e' := by
    intro i e' hs
    have hsub : S i ⊆ {v : V | ∃ h : E, G.src h = v ∧ G.label h = e'.1.1.label} := by
      have hsrc := congrArg (fun u : canonicalSubsetVertices G hG ↦ u.1.1.1) hs
      rw [coe_canonicalSubsetGraph_src, coe_subsetGraph_src] at hsrc
      change e'.1.1.src.1 = S i at hsrc
      rw [← hsrc]; exact e'.1.1.hasOut
    obtain ⟨e, he_src, he_lbl⟩ := hM_allOut i e'.1.1.label hsub
    exact ⟨e, he_src, by rw [canonicalSubsetGraph_label, subsetGraph_label]; exact he_lbl⟩
  exact ⟨LabeledGraphEquiv.ofRightResolvingBijective φ hM_rr
    (canonicalSubsetGraph_isRightResolving G hG) ⟨hv_inj, hv_surj⟩ hout⟩
end Section6Helpers

section EvenZeroCanonical

private def S_evenZero : Fin 3 → Set Bool
  | 0 => {false}
  | 1 => {true}
  | 2 => {false, true}

/-- Model of `(\mathbb{F}'(E), L_{\mathbb{F}'(E)})` (`futurecover3.tex:1817–1827`):
`canonicalSubsetGraph` of the minimal right-resolving even-shift presentation
`evenZeroShiftGraph` (`a = {false}`, `b = {true}`, `{a, b} = {false, true}`). -/
def evenZeroCanonicalModel : LabeledGraph (Fin 3) (Fin 4) Bool where
  src := fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2
  tgt := fun | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 2
  label := fun | 0 => false | 1 => false | 2 => true | 3 => false
theorem evenZeroCanonicalModel_def : evenZeroCanonicalModel =
    ⟨fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2,
     fun | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 2,
     fun | 0 => false | 1 => false | 2 => true | 3 => false⟩ := by rfl
@[simp, grind =] theorem evenZeroCanonicalModel_src (e : Fin 4) : evenZeroCanonicalModel.src e =
    match e with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 := by rfl
@[simp, grind =] theorem evenZeroCanonicalModel_tgt (e : Fin 4) : evenZeroCanonicalModel.tgt e =
    match e with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 2 := by rfl
@[simp, grind =] theorem evenZeroCanonicalModel_label (e : Fin 4) : evenZeroCanonicalModel.label e =
    match e with | 0 => false | 1 => false | 2 => true | 3 => false := by rfl

theorem evenZeroCanonicalModel_equiv_canonicalSubsetGraph :
    Nonempty (LabeledGraphEquiv evenZeroCanonicalModel
      (canonicalSubsetGraph evenZeroShiftGraph evenZeroShiftGraph_isRightResolving)) := by
  have hM_ess : evenZeroCanonicalModel.IsEssential :=
    LabeledGraph.isEssential_iff.mpr
      ⟨LabeledGraph.hasNoSinks_iff.mpr fun i ↦ ⟨if i = 0 then 0 else if i = 1 then 1 else 3,
          by fin_cases i <;> rfl⟩,
       LabeledGraph.hasNoSources_iff.mpr fun i ↦ ⟨if i = 0 then 1 else if i = 1 then 0 else 3,
          by fin_cases i <;> rfl⟩⟩
  have hM_rr : evenZeroCanonicalModel.IsRightResolving :=
    LabeledGraph.isRightResolving_iff.mpr (by decide)
  have hS_ne : ∀ i : Fin 3, (S_evenZero i).Nonempty := fun i ↦ by
    fin_cases i <;> simp [S_evenZero]
  have hS_inj : Injective S_evenZero := fun i₁ i₂ h ↦ by
    have hmem (b : Bool) : b ∈ S_evenZero i₁ ↔ b ∈ S_evenZero i₂ := by rw [h]
    have h0 := hmem false; have h1 := hmem true
    fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | simp [S_evenZero] at h0 h1
  have hM_out : ∀ e : Fin 4, ∀ v ∈ S_evenZero (evenZeroCanonicalModel.src e),
      ∃ h : Fin 3, evenZeroShiftGraph.src h = v ∧
        evenZeroShiftGraph.label h = evenZeroCanonicalModel.label e := fun e v hv ↦ by
    fin_cases e <;> cases v <;> simp [S_evenZero] at hv
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨2, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨2, by simp, by simp⟩
  have hM_tgt : ∀ e : Fin 4,
      {w : Bool | ∃ h : Fin 3, evenZeroShiftGraph.src h ∈ S_evenZero (evenZeroCanonicalModel.src e)
          ∧ evenZeroShiftGraph.label h = evenZeroCanonicalModel.label e ∧
          evenZeroShiftGraph.tgt h = w} = S_evenZero (evenZeroCanonicalModel.tgt e) := fun e ↦ by
    ext w; fin_cases e <;> cases w <;>
      simp only [Set.mem_ofPred_eq, S_evenZero, Set.mem_insert_iff, Set.mem_singleton_iff,
        evenZeroCanonicalModel_src, evenZeroCanonicalModel_tgt, evenZeroCanonicalModel_label,
        evenZeroShiftGraph_src, evenZeroShiftGraph_tgt, evenZeroShiftGraph_label,
        evenShiftGraph_src, evenShiftGraph_tgt, evenShiftGraph_label] <;>
      decide
  have hM_allOut : ∀ (i : Fin 3) (a : Bool),
      (S_evenZero i ⊆ {v : Bool | ∃ h : Fin 3,
        evenZeroShiftGraph.src h = v ∧ evenZeroShiftGraph.label h = a}) →
      ∃ e : Fin 4, evenZeroCanonicalModel.src e = i ∧ evenZeroCanonicalModel.label e = a := by
    intro i a hsub
    fin_cases i <;> cases a
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exfalso; obtain ⟨h, hs, hl⟩ := hsub (show true ∈ S_evenZero 1 by simp [S_evenZero])
      fin_cases h <;> simp at hs hl
    · exact ⟨3, rfl, rfl⟩
    · exfalso; obtain ⟨h, hs, hl⟩ := hsub (show true ∈ S_evenZero 2 by simp [S_evenZero])
      fin_cases h <;> simp at hs hl
  have hβ_surj : ∀ (y : evenZeroShiftGraph.presentedShift) (j : ℤ),
      ((subsetGraph evenZeroShiftGraph).src
        ((betaMap evenZeroShiftGraph evenZeroShiftGraph_isRightResolving y).1 j)).1.1 ∈
      range S_evenZero := fun y j ↦ by
    let F := ((subsetGraph evenZeroShiftGraph).src
      ((betaMap evenZeroShiftGraph evenZeroShiftGraph_isRightResolving y).1 j)).1.1
    have hFne : F.Nonempty := ((subsetGraph evenZeroShiftGraph).src
      ((betaMap evenZeroShiftGraph evenZeroShiftGraph_isRightResolving y).1 j)).1.2
    by_cases hf : false ∈ F <;> by_cases ht : true ∈ F
    · refine ⟨2, Set.ext fun b ↦ ?_⟩
      cases b <;> [exact iff_of_true (by simp [S_evenZero]) hf;
        exact iff_of_true (by simp [S_evenZero]) ht]
    · refine ⟨0, Set.ext fun b ↦ ?_⟩
      cases b <;> [exact iff_of_true (by simp [S_evenZero]) hf;
        exact iff_of_false (by simp [S_evenZero]) ht]
    · refine ⟨1, Set.ext fun b ↦ ?_⟩
      cases b <;> [exact iff_of_false (by simp [S_evenZero]) hf;
        exact iff_of_true (by simp [S_evenZero]) ht]
    · obtain ⟨b, hb⟩ := hFne; cases b <;> contradiction
  let yT : evenZeroShiftGraph.presentedShift :=
    ⟨fun _ ↦ true, LabeledGraph.mem_presentedShift_iff.mpr
      ⟨fun _ ↦ 0, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ by simp, funext fun _ ↦ by simp⟩⟩
  have hyT : ((subsetGraph evenZeroShiftGraph).src
      ((betaMap evenZeroShiftGraph evenZeroShiftGraph_isRightResolving yT).1 0)).1.1 =
      S_evenZero 0 := by
    rw [coe_src_betaMap]; ext b
    simp only [Set.mem_ofPred_eq, S_evenZero, Set.mem_singleton_iff]; constructor
    · rintro ⟨k, hk, rfl⟩
      have hl : evenZeroShiftGraph.label (k.1 0) = true := by
        simpa [yT] using congrFun (congrArg Subtype.val hk) 0
      revert hl; generalize k.1 0 = e; intro hl; fin_cases e <;> simp at hl ⊢
    · rintro rfl
      exact ⟨⟨fun _ ↦ 0, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ by simp⟩,
        Subtype.ext (funext fun _ ↦ by simp [yT]), by simp⟩
  let yF : evenZeroShiftGraph.presentedShift :=
    ⟨fun _ ↦ false, LabeledGraph.mem_presentedShift_iff.mpr
      ⟨fun n ↦ if n % 2 = 0 then 1 else 2,
       LabeledGraph.mem_edgeShift_iff.mpr fun n ↦ by
         rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hn | hn <;>
           simp [hn, show (n + 1) % 2 = (n % 2 + 1) % 2 by omega],
       funext fun n ↦ by simp [oneBlockCode_apply]; split_ifs <;> simp⟩⟩
  have hyF : ((subsetGraph evenZeroShiftGraph).src
      ((betaMap evenZeroShiftGraph evenZeroShiftGraph_isRightResolving yF).1 0)).1.1 =
      S_evenZero 2 := by
    rw [coe_src_betaMap]; ext b
    simp only [Set.mem_ofPred_eq, S_evenZero, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun _ ↦ Bool.dichotomy b, fun hb ↦ ?_⟩
    rcases hb with rfl | rfl
    · exact ⟨⟨fun n ↦ if n % 2 = 0 then 1 else 2,
          LabeledGraph.mem_edgeShift_iff.mpr fun n ↦ by
            rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hn | hn <;>
              simp [hn, show (n + 1) % 2 = (n % 2 + 1) % 2 by omega]⟩,
        Subtype.ext (funext fun n ↦ by simp [yF]; split_ifs <;> simp),
        by simp⟩
    · exact ⟨⟨fun n ↦ if n % 2 = 0 then 2 else 1,
          LabeledGraph.mem_edgeShift_iff.mpr fun n ↦ by
            rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hn | hn <;>
              simp [hn, show (n + 1) % 2 = (n % 2 + 1) % 2 by omega]⟩,
        Subtype.ext (funext fun n ↦ by simp [yF]; split_ifs <;> simp),
        by simp⟩
  refine canonicalSubsetGraphEquivOfModel evenZeroShiftGraph_isRightResolving
    evenZeroCanonicalModel hM_ess hM_rr S_evenZero hS_ne hS_inj hM_out hM_tgt hM_allOut
    hβ_surj fun i ↦ ?_
  fin_cases i
  · exact Or.inl ⟨yT, 0, hyT⟩
  · exact Or.inr ⟨0, ⟨yT, 0, hyT⟩, LabeledGraph.HasPosPath.of_edge (G := evenZeroCanonicalModel) 0⟩
  · exact Or.inl ⟨yF, 0, hyF⟩

end EvenZeroCanonical

section EvenFutureCanonical

private def S_evenFuture : Fin 5 → Set (Fin 3)
  | 0 => {0, 1, 2}
  | 1 => {0, 2}
  | 2 => {1, 2}
  | 3 => {0}
  | 4 => {1}

/-- Model of `(\mathbb{K}'(E), L_{\mathbb{K}'(E)})` (`futurecover3.tex:1831–1846`, with
vertices `(2) = {a,c}` and `(5) = {b,c}`): `canonicalSubsetGraph` of the future cover
`evenFutureGraph` of the even shift. -/
def evenFutureCanonicalModel : LabeledGraph (Fin 5) (Fin 7) Bool where
  src := fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 4
  tgt := fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 3 | 5 => 4 | 6 => 3
  label := fun
    | 0 => false | 1 => false | 2 => false | 3 => true | 4 => true | 5 => false | 6 => false
theorem evenFutureCanonicalModel_def : evenFutureCanonicalModel =
    ⟨fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 4,
     fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 3 | 5 => 4 | 6 => 3,
     fun | 0 => false | 1 => false | 2 => false | 3 => true | 4 => true | 5 => false | 6 => false⟩
    := by rfl
@[simp, grind =] theorem evenFutureCanonicalModel_src (e : Fin 7) :
    evenFutureCanonicalModel.src e = match e with
      | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 4 := by rfl
@[simp, grind =] theorem evenFutureCanonicalModel_tgt (e : Fin 7) :
    evenFutureCanonicalModel.tgt e = match e with
      | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 3 | 5 => 4 | 6 => 3 := by rfl
@[simp, grind =] theorem evenFutureCanonicalModel_label (e : Fin 7) :
    evenFutureCanonicalModel.label e = match e with
      | 0 => false | 1 => false | 2 => false | 3 => true | 4 => true | 5 => false | 6 => false
      := by rfl

private theorem evenFuture_false_walk {k : evenFutureGraph.edgeShift} {a : ℤ} {n : ℕ}
    (hs : evenFutureGraph.src (k.1 a) = 0)
    (hl : ∀ t < n, evenFutureGraph.label (k.1 (a + (t : ℤ))) = false) :
    evenFutureGraph.src (k.1 (a + (n : ℤ))) = if n % 2 = 0 then 0 else 1 := by
  induction n with
  | zero => simpa using hs
  | succ m ih =>
    have hm := ih fun t ht ↦ hl t (Nat.lt_succ_of_lt ht)
    have hstep := LabeledGraph.mem_edgeShift_iff.mp k.2 (a + (m : ℤ))
    have hlm := hl m (Nat.lt_succ_self m)
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← hstep]
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod <;> simp only [hmod] at hm
    · simp only [show (m + 1) % 2 = 1 by omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      revert hm hlm; generalize k.1 (a + (m : ℤ)) = e
      intro hm hlm; fin_cases e <;> simp at hm hlm ⊢
    · simp only [show (m + 1) % 2 = 0 by omega, ↓reduceIte]
      revert hm hlm; generalize k.1 (a + (m : ℤ)) = e
      intro hm hlm; fin_cases e <;> simp at hm hlm ⊢

private theorem evenFuture_betaSrc_eq (y : evenFutureGraph.presentedShift) :
    {v : Fin 3 | ∃ k : evenFutureGraph.edgeShift,
        evenFutureGraph.labelMap k = y ∧ evenFutureGraph.src (k.1 0) = v} ∈
      range S_evenFuture := by
  obtain ⟨k₀, hk₀⟩ := evenFutureGraph.isFactorMap_labelMap.2 y
  by_cases hneg : ∃ n : ℕ, y.1 (-1 - (n : ℤ)) = true
  · let n₀ := Nat.find hneg; have hn₀ : y.1 (-1 - (n₀ : ℤ)) = true := Nat.find_spec hneg
    have hpre : ∀ t < n₀, y.1 (-(n₀ : ℤ) + (t : ℤ)) = false := fun t ht ↦ by
      have hmin := Nat.find_min hneg (show n₀ - 1 - t < n₀ by omega)
      rw [show -1 - ((n₀ - 1 - t : ℕ) : ℤ) = -(n₀ : ℤ) + (t : ℤ) by omega] at hmin
      exact Bool.eq_false_iff.mpr hmin
    have hsrc_at : ∀ k : evenFutureGraph.edgeShift, evenFutureGraph.labelMap k = y →
        evenFutureGraph.src (k.1 0) = if n₀ % 2 = 0 then 0 else 1 := fun k hk ↦ by
      have hl_neg : evenFutureGraph.label (k.1 (-1 - (n₀ : ℤ))) = true := by
        simpa [hn₀] using congrFun (congrArg Subtype.val hk) (-1 - (n₀ : ℤ))
      have htgt : evenFutureGraph.tgt (k.1 (-1 - (n₀ : ℤ))) = 0 := by
        revert hl_neg; generalize k.1 (-1 - (n₀ : ℤ)) = e
        intro hl; fin_cases e <;> simp at hl ⊢
      have hstep := LabeledGraph.mem_edgeShift_iff.mp k.2 (-1 - (n₀ : ℤ))
      rw [show -1 - (n₀ : ℤ) + 1 = -(n₀ : ℤ) by omega, htgt] at hstep
      have hw := evenFuture_false_walk (n := n₀) hstep.symm fun t ht ↦ by
        simpa [hpre t ht] using congrFun (congrArg Subtype.val hk) (-(n₀ : ℤ) + (t : ℤ))
      simpa [show -(n₀ : ℤ) + (n₀ : ℤ) = 0 by omega] using hw
    rcases Nat.mod_two_eq_zero_or_one n₀ with hp | hp
    · refine ⟨3, Set.ext fun v ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, S_evenFuture, Set.mem_singleton_iff]
      refine ⟨?_, fun ⟨k, hk, hkv⟩ ↦ by subst hkv; simpa [hp] using hsrc_at k hk⟩
      rintro rfl; exact ⟨k₀, hk₀, by simpa [hp] using hsrc_at k₀ hk₀⟩
    · refine ⟨4, Set.ext fun v ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, S_evenFuture, Set.mem_singleton_iff]
      refine ⟨?_, fun ⟨k, hk, hkv⟩ ↦ by subst hkv; simpa [hp] using hsrc_at k hk⟩
      rintro rfl; exact ⟨k₀, hk₀, by simpa [hp] using hsrc_at k₀ hk₀⟩
  · push Not at hneg
    have hyneg : ∀ i : ℤ, i < 0 → y.1 i = false := fun i hi ↦ by
      rw [show i = -1 - ((-1 - i).toNat : ℤ) by omega]
      exact Bool.eq_false_iff.mpr (hneg _)
    by_cases hpos : ∃ n : ℕ, y.1 (n : ℤ) = true
    · let n₀ := Nat.find hpos; have hn₀ : y.1 (n₀ : ℤ) = true := Nat.find_spec hpos
      have hy_false : ∀ i : ℤ, i < (n₀ : ℤ) → y.1 i = false := fun i hi ↦ by
        by_cases hi0 : i < 0
        · exact hyneg i hi0
        · have hlt : i.toNat < n₀ := by omega
          have h := Bool.eq_false_iff.mpr (Nat.find_min hpos hlt)
          rwa [Int.toNat_of_nonneg (by omega)] at h
      have h0_tgt : evenFutureGraph.tgt (k₀.1 (n₀ : ℤ)) = 0 := by
        have hl : evenFutureGraph.label (k₀.1 (n₀ : ℤ)) = true := by
          simpa [hn₀] using congrFun (congrArg Subtype.val hk₀) (n₀ : ℤ)
        revert hl; generalize k₀.1 (n₀ : ℤ) = e; intro hl; fin_cases e <;> simp at hl ⊢
      let k₁_fn : ℤ → Fin 5 :=
        fun i ↦ if i < (n₀ : ℤ) then 4 else if i = (n₀ : ℤ) then 3 else k₀.1 i
      have hk₁_mem : k₁_fn ∈ evenFutureGraph.edgeShift :=
        LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ by
          dsimp only [k₁_fn]; split_ifs with h1 h2 h3 h4 h5 <;> first
            | (exfalso; omega)
            | (simp; done)
            | (rw [← LabeledGraph.mem_edgeShift_iff.mp k₀.2 i, show i = (n₀ : ℤ) by omega, h0_tgt]
               simp)
            | exact LabeledGraph.mem_edgeShift_iff.mp k₀.2 i
      have hk₁_lbl : evenFutureGraph.labelMap ⟨k₁_fn, hk₁_mem⟩ = y :=
        Subtype.ext <| funext fun i ↦ by
          simp only [LabeledGraph.coe_labelMap_apply, k₁_fn]; split_ifs with h1 h2
          · simpa using (hy_false i h1).symm
          · subst h2; simpa using hn₀.symm
          · simpa [oneBlockCode_apply] using congrFun (congrArg Subtype.val hk₀) i
      have hk₁_src : evenFutureGraph.src (k₁_fn 0) = 2 := by
        dsimp only [k₁_fn]; split_ifs <;> first | (exfalso; omega) | simp
      let altEdge : ℤ → Fin 5 := fun i ↦ if ((n₀ : ℤ) - i) % 2 = 1 then 1 else 0
      let k₂_fn : ℤ → Fin 5 := fun i ↦
        if i < (n₀ : ℤ) then altEdge i else if i = (n₀ : ℤ) then 2 else k₀.1 i
      have halt_adj : ∀ i : ℤ,
          evenFutureGraph.tgt (altEdge i) = evenFutureGraph.src (altEdge (i + 1)) := fun i ↦ by
        dsimp only [altEdge]
        rcases (by omega : ((n₀ : ℤ) - i) % 2 = 0 ∨ ((n₀ : ℤ) - i) % 2 = 1) with h | h <;>
          simp [h, show ((n₀ : ℤ) - (i + 1)) % 2 = 1 - ((n₀ : ℤ) - i) % 2 by omega]
      have hk₂_mem : k₂_fn ∈ evenFutureGraph.edgeShift :=
        LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ by
          dsimp only [k₂_fn]; split_ifs with h1 h2 h3 h4 h5 <;> first
            | (exfalso; omega)
            | exact halt_adj i
            | (have hi : i = (n₀ : ℤ) - 1 := by omega
               simp [hi, altEdge])
            | (rw [← LabeledGraph.mem_edgeShift_iff.mp k₀.2 i, show i = (n₀ : ℤ) by omega, h0_tgt]
               simp)
            | exact LabeledGraph.mem_edgeShift_iff.mp k₀.2 i
      have hk₂_lbl : evenFutureGraph.labelMap ⟨k₂_fn, hk₂_mem⟩ = y :=
        Subtype.ext <| funext fun i ↦ by
          simp only [LabeledGraph.coe_labelMap_apply, k₂_fn]; split_ifs with h1 h2
          · rw [hy_false i h1]; dsimp [altEdge]; split_ifs <;> simp
          · subst h2; simpa using hn₀.symm
          · simpa [oneBlockCode_apply] using congrFun (congrArg Subtype.val hk₀) i
      have hk₂_src : evenFutureGraph.src (k₂_fn 0) = if n₀ % 2 = 0 then 0 else 1 := by
        dsimp only [k₂_fn, altEdge]
        rcases Nat.eq_zero_or_pos n₀ with h0 | hn0
        · simp [h0]
        · rcases Nat.mod_two_eq_zero_or_one n₀ with hp | hp
          · have hzm : (n₀ : ℤ) % 2 = 0 := by omega
            simp [hn0, hp, hzm]
          · have hzm : (n₀ : ℤ) % 2 = 1 := by omega
            simp [hn0, hp, hzm]
      have hbad (k : evenFutureGraph.edgeShift) (hk : evenFutureGraph.labelMap k = y)
          (h1 : evenFutureGraph.src (k.1 0) = 1) : n₀ % 2 = 1 := by
        by_contra heven
        have hp : n₀ % 2 = 0 := by omega
        rcases Nat.eq_zero_or_pos n₀ with h0 | hn0
        · have hl0 : evenFutureGraph.label (k.1 0) = true := by
            have h := congrFun (congrArg Subtype.val hk) 0
            rw [h0, Nat.cast_zero] at hn₀
            simpa [hn₀] using h
          revert h1 hl0; generalize k.1 0 = e; intro h1 hl0; fin_cases e <;> simp at h1 hl0
        · have hstep := LabeledGraph.mem_edgeShift_iff.mp k.2 0
          simp only [zero_add] at hstep
          have hl0 : evenFutureGraph.label (k.1 0) = false := by
            simpa [hy_false 0 (by omega)] using congrFun (congrArg Subtype.val hk) 0
          have hs1 : evenFutureGraph.src (k.1 1) = 0 := by
            rw [← hstep]; revert h1 hl0; generalize k.1 0 = e; intro h1 hl0
            fin_cases e <;> simp at h1 hl0 ⊢
          have hw := evenFuture_false_walk (n := n₀ - 1) hs1 fun t ht ↦ by
            simpa [hy_false (1 + (t : ℤ)) (by omega)] using
              congrFun (congrArg Subtype.val hk) (1 + (t : ℤ))
          have hsn : evenFutureGraph.src (k.1 (n₀ : ℤ)) = 1 := by
            have h0 := hw; rw [show (1 : ℤ) + ((n₀ - 1 : ℕ) : ℤ) = (n₀ : ℤ) by omega] at h0
            rw [h0, show (n₀ - 1) % 2 = 1 by omega]; simp
          have hln : evenFutureGraph.label (k.1 (n₀ : ℤ)) = true := by
            simpa [hn₀] using congrFun (congrArg Subtype.val hk) (n₀ : ℤ)
          revert hsn hln; generalize k.1 (n₀ : ℤ) = e
          intro hsn hln; fin_cases e <;> simp at hsn hln
      have hbad0 (k : evenFutureGraph.edgeShift) (hk : evenFutureGraph.labelMap k = y)
          (h0 : evenFutureGraph.src (k.1 0) = 0) : n₀ % 2 = 0 := by
        by_contra hodd
        have hw := evenFuture_false_walk (n := n₀) h0 fun t ht ↦ by
          rw [zero_add]
          simpa [hy_false (t : ℤ) (by omega)] using congrFun (congrArg Subtype.val hk) (t : ℤ)
        have hsn : evenFutureGraph.src (k.1 (n₀ : ℤ)) = 1 := by
          simpa [show n₀ % 2 ≠ 0 from hodd] using hw
        have hln : evenFutureGraph.label (k.1 (n₀ : ℤ)) = true := by
          simpa [hn₀] using congrFun (congrArg Subtype.val hk) (n₀ : ℤ)
        revert hsn hln; generalize k.1 (n₀ : ℤ) = e
        intro hsn hln; fin_cases e <;> simp at hsn hln
      rcases Nat.mod_two_eq_zero_or_one n₀ with hp | hp
      · refine ⟨1, Set.ext fun v ↦ ?_⟩
        simp only [Set.mem_ofPred_eq, S_evenFuture, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hv ↦ ?_, fun ⟨k, hk, hkv⟩ ↦ ?_⟩
        · rcases hv with rfl | rfl
          · exact ⟨⟨k₂_fn, hk₂_mem⟩, hk₂_lbl, by simpa [hp] using hk₂_src⟩
          · exact ⟨⟨k₁_fn, hk₁_mem⟩, hk₁_lbl, hk₁_src⟩
        · subst hkv; generalize hv : evenFutureGraph.src (k.1 0) = v; fin_cases v
          · exact Or.inl rfl
          · exfalso; have := hbad k hk hv; omega
          · exact Or.inr rfl
      · refine ⟨2, Set.ext fun v ↦ ?_⟩
        simp only [Set.mem_ofPred_eq, S_evenFuture, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hv ↦ ?_, fun ⟨k, hk, hkv⟩ ↦ ?_⟩
        · rcases hv with rfl | rfl
          · exact ⟨⟨k₂_fn, hk₂_mem⟩, hk₂_lbl, by simpa [hp] using hk₂_src⟩
          · exact ⟨⟨k₁_fn, hk₁_mem⟩, hk₁_lbl, hk₁_src⟩
        · subst hkv; generalize hv : evenFutureGraph.src (k.1 0) = v; fin_cases v
          · exfalso; have := hbad0 k hk hv; omega
          · exact Or.inl rfl
          · exact Or.inr rfl
    · push Not at hpos
      have hy0 : ∀ i : ℤ, y.1 i = false := fun i ↦ by
        by_cases hi : i < 0
        · exact hyneg i hi
        · have h := Bool.eq_false_iff.mpr (hpos i.toNat)
          rwa [Int.toNat_of_nonneg (by omega)] at h
      refine ⟨0, Set.ext fun v ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, S_evenFuture, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun _ ↦ ?_, fun _ ↦ by fin_cases v <;> simp⟩
      fin_cases v
      · exact ⟨evenFutureGraphPer2A, Subtype.ext (funext fun i ↦ by
          rw [hy0 i]; simp [evenFutureGraphPer2A_apply]; split_ifs <;> simp), by simp⟩
      · exact ⟨evenFutureGraphPer2B, Subtype.ext (funext fun i ↦ by
          rw [hy0 i]; simp [evenFutureGraphPer2B_apply]; split_ifs <;> simp), by simp⟩
      · exact ⟨⟨fun _ ↦ 4, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ by simp⟩,
          Subtype.ext (funext fun i ↦ by simp [hy0 i]), by simp⟩

private lemma evenFuture_canonical_hyps :
    (∀ e : Fin 7,
      {w : Fin 3 | ∃ h : Fin 5,
          evenFutureGraph.src h ∈ S_evenFuture (evenFutureCanonicalModel.src e) ∧
          evenFutureGraph.label h = evenFutureCanonicalModel.label e ∧
          evenFutureGraph.tgt h = w} = S_evenFuture (evenFutureCanonicalModel.tgt e)) ∧
    (∀ (i : Fin 5) (a : Bool),
      (S_evenFuture i ⊆ {v : Fin 3 | ∃ h : Fin 5,
        evenFutureGraph.src h = v ∧ evenFutureGraph.label h = a}) →
      ∃ e : Fin 7, evenFutureCanonicalModel.src e = i ∧ evenFutureCanonicalModel.label e = a) ∧
    (∀ (y : evenFutureGraph.presentedShift) (j : ℤ),
      ((subsetGraph evenFutureGraph).src
        ((betaMap evenFutureGraph evenFutureGraph_isRightResolving y).1 j)).1.1 ∈
      range S_evenFuture) := by
  refine ⟨fun e ↦ ?_, fun i a hsub ↦ ?_, fun y j ↦ ?_⟩
  · ext w; fin_cases e <;> fin_cases w <;>
      simp only [Set.mem_ofPred_eq, S_evenFuture, Set.mem_insert_iff, Set.mem_singleton_iff,
        evenFutureCanonicalModel_src, evenFutureCanonicalModel_tgt,
        evenFutureCanonicalModel_label, evenFutureGraph_src, evenFutureGraph_tgt,
        evenFutureGraph_label] <;>
      decide
  · fin_cases i <;> cases a
    · exact ⟨0, rfl, rfl⟩
    · exfalso; obtain ⟨h, hs, hl⟩ := hsub (show (1 : Fin 3) ∈ S_evenFuture 0 by simp [S_evenFuture])
      fin_cases h <;> simp at hs hl
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨3, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
    · exfalso; obtain ⟨h, hs, hl⟩ := hsub (show (1 : Fin 3) ∈ S_evenFuture 2 by simp [S_evenFuture])
      fin_cases h <;> simp at hs hl
    · exact ⟨5, rfl, rfl⟩
    · exact ⟨4, rfl, rfl⟩
    · exact ⟨6, rfl, rfl⟩
    · exfalso; obtain ⟨h, hs, hl⟩ := hsub (show (1 : Fin 3) ∈ S_evenFuture 4 by simp [S_evenFuture])
      fin_cases h <;> simp at hs hl
  · have hEq : ((subsetGraph evenFutureGraph).src
        ((betaMap evenFutureGraph evenFutureGraph_isRightResolving y).1 j)).1.1 =
        {v : Fin 3 | ∃ k : evenFutureGraph.edgeShift,
          evenFutureGraph.labelMap k = evenFutureGraph.presentedShift.restrictShift j y ∧
          evenFutureGraph.src (k.1 0) = v} := by
      rw [coe_src_betaMap]; ext v; simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨k, hk, hkv⟩ ↦ ⟨evenFutureGraph.edgeShift.restrictShift j k,
          by rw [evenFutureGraph.isFactorMap_labelMap.1.2 j k, hk],
          by simpa [Subshift.coe_restrictShift, shift_apply] using hkv⟩,
        fun ⟨k, hk, hkv⟩ ↦ ⟨evenFutureGraph.edgeShift.restrictShift (-j) k, ?_, ?_⟩⟩
      · rw [evenFutureGraph.isFactorMap_labelMap.1.2 (-j) k, hk, ← Subshift.restrictShift_add]
        simp
      · simpa [Subshift.coe_restrictShift, shift_apply] using hkv
    rw [hEq]; exact evenFuture_betaSrc_eq (evenFutureGraph.presentedShift.restrictShift j y)

/-- Example `\label{evenshift}` (`futurecover3.tex:1829–1846`): `canonicalSubsetGraph` of the
even-shift future cover `evenFutureGraph` is isomorphic as a labeled graph to
`evenFutureCanonicalModel` (`5` vertices, `7` edges). -/
theorem evenFutureCanonicalModel_equiv_canonicalSubsetGraph :
    Nonempty (LabeledGraphEquiv evenFutureCanonicalModel
      (canonicalSubsetGraph evenFutureGraph evenFutureGraph_isRightResolving)) := by
  have hM_ess : evenFutureCanonicalModel.IsEssential :=
    LabeledGraph.isEssential_iff.mpr
      ⟨LabeledGraph.hasNoSinks_iff.mpr fun i ↦
         ⟨match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 6, by fin_cases i <;> rfl⟩,
       LabeledGraph.hasNoSources_iff.mpr fun i ↦
         ⟨match i with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 5, by fin_cases i <;> rfl⟩⟩
  have hM_rr : evenFutureCanonicalModel.IsRightResolving :=
    LabeledGraph.isRightResolving_iff.mpr (by decide)
  have hS_ne : ∀ i : Fin 5, (S_evenFuture i).Nonempty := fun i ↦ by
    fin_cases i <;> simp [S_evenFuture]
  have hS_inj : Injective S_evenFuture := fun i₁ i₂ h ↦ by
    have hmem (v : Fin 3) : v ∈ S_evenFuture i₁ ↔ v ∈ S_evenFuture i₂ := by rw [h]
    have h0 := hmem 0; have h1 := hmem 1; have h2 := hmem 2
    fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | simp [S_evenFuture] at h0 h1 h2
  have hM_out : ∀ e : Fin 7, ∀ v ∈ S_evenFuture (evenFutureCanonicalModel.src e),
      ∃ h : Fin 5, evenFutureGraph.src h = v ∧
        evenFutureGraph.label h = evenFutureCanonicalModel.label e := fun e v hv ↦ by
    fin_cases e <;> simp only [S_evenFuture, evenFutureCanonicalModel_src,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    · rcases hv with rfl | rfl | rfl <;> [exact ⟨0, by simp, by simp⟩;
        exact ⟨1, by simp, by simp⟩; exact ⟨4, by simp, by simp⟩]
    · rcases hv with rfl | rfl <;> [exact ⟨0, by simp, by simp⟩; exact ⟨4, by simp, by simp⟩]
    · rcases hv with rfl | rfl <;> [exact ⟨1, by simp, by simp⟩; exact ⟨4, by simp, by simp⟩]
    · rcases hv with rfl | rfl <;> [exact ⟨2, by simp, by simp⟩; exact ⟨3, by simp, by simp⟩]
    · subst hv; exact ⟨2, by simp, by simp⟩
    · subst hv; exact ⟨0, by simp, by simp⟩
    · subst hv; exact ⟨1, by simp, by simp⟩
  let y₀ : evenFutureGraph.presentedShift :=
    ⟨fun _ ↦ false, LabeledGraph.mem_presentedShift_iff.mpr
      ⟨fun _ ↦ 4, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ by simp, funext fun _ ↦ by simp⟩⟩
  have hy₀ : ((subsetGraph evenFutureGraph).src
      ((betaMap evenFutureGraph evenFutureGraph_isRightResolving y₀).1 0)).1.1 =
      S_evenFuture 0 := by
    rw [coe_src_betaMap]; ext v; simp only [Set.mem_ofPred_eq, S_evenFuture]
    refine ⟨fun _ ↦ by fin_cases v <;> simp, fun _ ↦ ?_⟩
    fin_cases v
    · exact ⟨evenFutureGraphPer2A, Subtype.ext (funext fun n ↦ by
        simp [y₀, evenFutureGraphPer2A_apply]; split_ifs <;> simp), by simp⟩
    · exact ⟨evenFutureGraphPer2B, Subtype.ext (funext fun n ↦ by
        simp [y₀, evenFutureGraphPer2B_apply]; split_ifs <;> simp), by simp⟩
    · exact ⟨⟨fun _ ↦ 4, LabeledGraph.mem_edgeShift_iff.mpr fun _ ↦ by simp⟩,
        Subtype.ext (funext fun n ↦ by simp [y₀]), by simp⟩
  let f₁ : ℤ → Fin 5 :=
    fun k ↦ if k < 0 then 4 else if k = 0 then 3 else if k % 2 = 1 then 0 else 1
  have hf₁_mem : f₁ ∈ evenFutureGraph.edgeShift := LabeledGraph.mem_edgeShift_iff.mpr fun k ↦ by
    dsimp only [f₁]
    rcases lt_trichotomy (k + 1) 0 with hk1 | hk1 | hk1
    · have hk : k < 0 := by omega
      simp [hk, hk1]
    · obtain rfl : k = -1 := by omega
      simp
    · rcases eq_or_lt_of_le (show 0 ≤ k by omega) with rfl | hk
      · simp
      · have h1 : ¬ k < 0 := by omega
        have h2 : ¬ k + 1 < 0 := by omega
        have h3 : k ≠ 0 := hk.ne'
        have h4 : k + 1 ≠ 0 := by omega
        rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hm | hm
        · have hm1 : (k + 1) % 2 = 1 := by omega
          simp [h1, h2, h3, h4, hm, hm1]
        · have hm1 : (k + 1) % 2 = 0 := by omega
          simp [h1, h2, h3, h4, hm, hm1]
  have hf₁_lbl : oneBlockCode evenFutureGraph.label f₁ = fun k ↦ decide (k = 0) :=
    funext fun k ↦ by
      simp only [oneBlockCode_apply, f₁]
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · simp [hk, hk.ne]
      · simp
      · simp [show ¬ k < 0 by omega, hk.ne']; split_ifs <;> simp
  let y₁ : evenFutureGraph.presentedShift :=
    ⟨fun k ↦ decide (k = 0), LabeledGraph.mem_presentedShift_iff.mpr ⟨f₁, hf₁_mem, hf₁_lbl⟩⟩
  have hy₁ : ((subsetGraph evenFutureGraph).src
      ((betaMap evenFutureGraph evenFutureGraph_isRightResolving y₁).1 0)).1.1 =
      S_evenFuture 1 := by
    obtain ⟨i, hi⟩ := evenFuture_canonical_hyps.2.2 y₁ 0
    have h2 : (2 : Fin 3) ∈ ((subsetGraph evenFutureGraph).src
        ((betaMap evenFutureGraph evenFutureGraph_isRightResolving y₁).1 0)).1.1 := by
      rw [coe_src_betaMap]
      exact ⟨⟨f₁, hf₁_mem⟩, Subtype.ext (funext fun k ↦
        (LabeledGraph.coe_labelMap_apply _ _ _).trans (congrFun hf₁_lbl k)), by simp [f₁]⟩
    let f₂ : ℤ → Fin 5 := fun k ↦
      if k < 0 then (if (-k) % 2 = 1 then 1 else 0)
      else if k = 0 then 2 else if k % 2 = 1 then 0 else 1
    have hf₂_mem : f₂ ∈ evenFutureGraph.edgeShift :=
      LabeledGraph.mem_edgeShift_iff.mpr fun k ↦ by
        rcases lt_trichotomy (k + 1) 0 with hk1 | hk1 | hk1
        · rcases (by omega : (-k) % 2 = 0 ∨ (-k) % 2 = 1) with hm | hm
          · have hfk : f₂ k = 0 := by
              dsimp only [f₂]; split_ifs <;> first | rfl | (exfalso; omega)
            have hfk1 : f₂ (k + 1) = 1 := by
              dsimp only [f₂]; split_ifs <;> first | rfl | (exfalso; omega)
            rw [hfk, hfk1]; simp
          · have hfk : f₂ k = 1 := by
              dsimp only [f₂]; split_ifs <;> first | rfl | (exfalso; omega)
            have hfk1 : f₂ (k + 1) = 0 := by
              dsimp only [f₂]; split_ifs <;> first | rfl | (exfalso; omega)
            rw [hfk, hfk1]; simp
        · obtain rfl : k = -1 := by omega
          simp [f₂]
        · rcases eq_or_lt_of_le (show 0 ≤ k by omega) with rfl | hk
          · simp [f₂]
          · rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hm | hm
            · have hfk : f₂ k = 1 := by
                dsimp only [f₂]; split_ifs <;> first | rfl | (exfalso; omega)
              have hfk1 : f₂ (k + 1) = 0 := by
                dsimp only [f₂]; split_ifs <;> first | rfl | (exfalso; omega)
              rw [hfk, hfk1]; simp
            · have hfk : f₂ k = 0 := by
                dsimp only [f₂]; split_ifs <;> first | rfl | (exfalso; omega)
              have hfk1 : f₂ (k + 1) = 1 := by
                dsimp only [f₂]; split_ifs <;> first | rfl | (exfalso; omega)
              rw [hfk, hfk1]; simp
    have h0 : (0 : Fin 3) ∈ ((subsetGraph evenFutureGraph).src
        ((betaMap evenFutureGraph evenFutureGraph_isRightResolving y₁).1 0)).1.1 := by
      rw [coe_src_betaMap]
      refine ⟨⟨f₂, hf₂_mem⟩, Subtype.ext (funext fun k ↦ by
        simp only [LabeledGraph.coe_labelMap_apply, f₂, y₁]
        rcases lt_trichotomy k 0 with hk | rfl | hk
        · simp [hk, hk.ne]; split_ifs <;> simp
        · simp
        · simp [show ¬ k < 0 by omega, hk.ne']; split_ifs <;> simp), by simp [f₂]⟩
    have hnot1 : (1 : Fin 3) ∉ ((subsetGraph evenFutureGraph).src
        ((betaMap evenFutureGraph evenFutureGraph_isRightResolving y₁).1 0)).1.1 := by
      rw [coe_src_betaMap]; rintro ⟨k, hk, hsrc⟩
      have hl : evenFutureGraph.label (k.1 0) = true := by
        simpa [y₁] using congrFun (congrArg Subtype.val hk) 0
      revert hsrc hl; generalize k.1 0 = e
      intro hs hl; fin_cases e <;> simp at hs hl
    rw [← hi] at h0 h2 hnot1 ⊢
    fin_cases i <;> simp [S_evenFuture] at h0 h2 hnot1 ⊢
  obtain ⟨hM_tgt, hM_allOut, hβ_surj⟩ := evenFuture_canonical_hyps
  refine canonicalSubsetGraphEquivOfModel evenFutureGraph_isRightResolving
    evenFutureCanonicalModel hM_ess hM_rr S_evenFuture hS_ne hS_inj hM_out hM_tgt hM_allOut
    hβ_surj fun i ↦ ?_
  have p := fun e : Fin 7 ↦ LabeledGraph.HasPosPath.of_edge (G := evenFutureCanonicalModel) e
  fin_cases i
  · exact Or.inl ⟨y₀, 0, hy₀⟩
  · exact Or.inl ⟨y₁, 0, hy₁⟩
  · exact Or.inr ⟨1, ⟨y₁, 0, hy₁⟩, p 1⟩
  · exact Or.inr ⟨1, ⟨y₁, 0, hy₁⟩, p 3⟩
  · exact Or.inr ⟨1, ⟨y₁, 0, hy₁⟩, (p 3).trans (p 5)⟩

/-- Confirms the `v4` vertex labels `{a,c}` and `{b,c}` (`futurecover3.tex:1834,1837`): the
actual vertices of `canonicalSubsetGraph evenFutureGraph _` are `{a,b,c}`, `{a,c}`, `{b,c}`,
`{a}`, `{b}`; neither `{a,b}` (`{0, 1}`) nor `{c}` (`{2}`) occurs in
`canonicalSubsetVertices evenFutureGraph _`. -/
theorem not_mem_canonicalSubsetVertices_evenFutureGraph_ab_c :
    ∀ v ∈ canonicalSubsetVertices evenFutureGraph evenFutureGraph_isRightResolving,
      v.1.1 ≠ ({0, 1} : Set (Fin 3)) ∧ v.1.1 ≠ ({2} : Set (Fin 3)) := by
  intro v hv
  obtain ⟨hM_tgt, hM_allOut, hβ_surj⟩ := evenFuture_canonical_hyps
  obtain ⟨i, hi⟩ := mem_range_of_mem_canonicalSubsetVertices evenFutureGraph_isRightResolving
    evenFutureCanonicalModel S_evenFuture hM_tgt hM_allOut hβ_surj hv
  constructor <;> intro heq <;>
    (have h0 := congrArg (fun S : Set (Fin 3) ↦ (0 : Fin 3) ∈ S) (hi.trans heq)
     have h1 := congrArg (fun S : Set (Fin 3) ↦ (1 : Fin 3) ∈ S) (hi.trans heq)
     have h2 := congrArg (fun S : Set (Fin 3) ↦ (2 : Fin 3) ∈ S) (hi.trans heq)
     fin_cases i <;> simp [S_evenFuture] at h0 h1 h2)

/-- §4.2 Example `\label{evenshift}` (`futurecover3.tex:1848`): the four covers of the even shift —
the minimal right-resolving cover `evenZeroShiftGraph` (`2` vertices, `3` edges), the future cover
`evenFutureGraph` (`3` vertices, `5` edges), and the two canonical subset covers `F'(E)` (`3`
vertices, `4` edges) and `K'(E)` (`5` vertices, `7` edges) — are pairwise non-isomorphic as labeled
graphs. -/
theorem evenShift_four_covers_pairwise_nonEquiv :
    IsEmpty (LabeledGraphEquiv evenZeroShiftGraph evenFutureGraph) ∧
    IsEmpty (LabeledGraphEquiv evenZeroShiftGraph
      (canonicalSubsetGraph evenZeroShiftGraph evenZeroShiftGraph_isRightResolving)) ∧
    IsEmpty (LabeledGraphEquiv evenZeroShiftGraph
      (canonicalSubsetGraph evenFutureGraph evenFutureGraph_isRightResolving)) ∧
    IsEmpty (LabeledGraphEquiv evenFutureGraph
      (canonicalSubsetGraph evenZeroShiftGraph evenZeroShiftGraph_isRightResolving)) ∧
    IsEmpty (LabeledGraphEquiv evenFutureGraph
      (canonicalSubsetGraph evenFutureGraph evenFutureGraph_isRightResolving)) ∧
    IsEmpty (LabeledGraphEquiv
      (canonicalSubsetGraph evenZeroShiftGraph evenZeroShiftGraph_isRightResolving)
      (canonicalSubsetGraph evenFutureGraph evenFutureGraph_isRightResolving)) := by
  obtain ⟨e0⟩ := evenZeroCanonicalModel_equiv_canonicalSubsetGraph
  obtain ⟨e1⟩ := evenFutureCanonicalModel_equiv_canonicalSubsetGraph
  have hv0 : Nat.card (canonicalSubsetVertices evenZeroShiftGraph
      evenZeroShiftGraph_isRightResolving) = 3 := by
    rw [← Nat.card_congr e0.vertEquiv, Nat.card_eq_fintype_card]; decide
  have he0 : Nat.card {e : {e : RawSubsetEdge evenZeroShiftGraph //
      ∃ x ∈ (rawSubsetGraph evenZeroShiftGraph).edgeShift, x 0 = e} //
      (subsetGraph evenZeroShiftGraph).src e ∈ canonicalSubsetVertices evenZeroShiftGraph
          evenZeroShiftGraph_isRightResolving ∧
        (subsetGraph evenZeroShiftGraph).tgt e ∈ canonicalSubsetVertices evenZeroShiftGraph
          evenZeroShiftGraph_isRightResolving} = 4 := by
    rw [← Nat.card_congr e0.edgeEquiv, Nat.card_eq_fintype_card]; decide
  have hv1 : Nat.card (canonicalSubsetVertices evenFutureGraph
      evenFutureGraph_isRightResolving) = 5 := by
    rw [← Nat.card_congr e1.vertEquiv, Nat.card_eq_fintype_card]; decide
  refine ⟨⟨fun e ↦ by have h := Nat.card_congr e.vertEquiv; simp at h⟩,
    ⟨fun e ↦ by have h := Nat.card_congr e.vertEquiv; rw [hv0] at h; simp at h⟩,
    ⟨fun e ↦ by have h := Nat.card_congr e.vertEquiv; rw [hv1] at h; simp at h⟩,
    ⟨fun e ↦ by have h := Nat.card_congr e.edgeEquiv; rw [he0] at h; simp at h⟩,
    ⟨fun e ↦ by have h := Nat.card_congr e.vertEquiv; rw [hv1] at h; simp at h⟩,
    ⟨fun e ↦ by have h := Nat.card_congr e.vertEquiv; rw [hv0, hv1] at h; omega⟩⟩

end EvenFutureCanonical

section PeriodicPointInvariants

private theorem subshiftEquiv_iterate_restrictShift {A B G : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [AddMonoid G]
    {X : Subshift A G} {Y : Subshift B G} (χ : SubshiftEquiv X Y) (g : G) (p : ℕ) (x : X) :
    χ ((X.restrictShift g)^[p] x) = (Y.restrictShift g)^[p] (χ x) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', χ.map_restrictShift, ih]

private def periodicPtsEquivOfSubshiftEquiv {A B G : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [AddMonoid G] [One G]
    {X : Subshift A G} {Y : Subshift B G} (χ : SubshiftEquiv X Y) (p : ℕ) :
    {x : X // (X.restrictShift 1)^[p] x = x} ≃
      {y : Y // (Y.restrictShift 1)^[p] y = y} where
  toFun x := ⟨χ x.1, by rw [← subshiftEquiv_iterate_restrictShift, x.2]⟩
  invFun y := ⟨χ.symm y.1, by rw [← subshiftEquiv_iterate_restrictShift, y.2]⟩
  left_inv x := Subtype.ext (χ.symm_apply_apply x.1)
  right_inv y := Subtype.ext (χ.apply_symm_apply y.1)

/-- Conjugacy invariance of the cardinality of period-`p` points under `SubshiftEquiv`. -/
theorem natCard_periodicPts_eq_of_subshiftEquiv {A B G : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [AddMonoid G] [One G]
    {X : Subshift A G} {Y : Subshift B G} (χ : SubshiftEquiv X Y) (p : ℕ) :
    Nat.card {x : X // (X.restrictShift 1)^[p] x = x} =
      Nat.card {y : Y // (Y.restrictShift 1)^[p] y = y} :=
  Nat.card_congr (periodicPtsEquivOfSubshiftEquiv χ p)

private theorem dense_periodicPts_of_subshiftEquiv {A B G : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [AddMonoid G] [One G]
    {X : Subshift A G} {Y : Subshift B G} (χ : SubshiftEquiv X Y)
    (hX : Dense {x : X | ∃ p ≥ 1, (X.restrictShift 1)^[p] x = x}) :
    Dense {y : Y | ∃ p ≥ 1, (Y.restrictShift 1)^[p] y = y} := by
  refine ((EquivLike.surjective χ).denseRange.dense_image χ.continuous hX).mono ?_
  rintro _ ⟨x, ⟨p, hp, hx⟩, rfl⟩
  exact ⟨p, hp, by rw [← subshiftEquiv_iterate_restrictShift, hx]⟩

/-- Conjugacy invariance of density of periodic points under `SubshiftEquiv`. -/
theorem dense_periodicPts_iff_of_subshiftEquiv {A B G : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [AddMonoid G] [One G]
    {X : Subshift A G} {Y : Subshift B G} (χ : SubshiftEquiv X Y) :
    Dense {x : X | ∃ p ≥ 1, (X.restrictShift 1)^[p] x = x} ↔
      Dense {y : Y | ∃ p ≥ 1, (Y.restrictShift 1)^[p] y = y} :=
  ⟨dense_periodicPts_of_subshiftEquiv χ, dense_periodicPts_of_subshiftEquiv χ.symm⟩

private theorem coe_iterate_restrictShift_one {A : Type*} [TopologicalSpace A]
    (X : Subshift A ℤ) (k : ℕ) (x : X) (m : ℤ) :
    ((X.restrictShift 1)^[k] x).1 m = x.1 ((k : ℤ) + m) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Subshift.coe_restrictShift, shift_apply, ih]
    exact congrArg x.1 (by omega)

end PeriodicPointInvariants

section EvenShiftModelInvariants

private theorem natCard_periodicPts_edgeShift_one {V E A : Type*} [Fintype E]
    [TopologicalSpace E] [DiscreteTopology E] (G : LabeledGraph V E A)
    (P : E → Prop) [DecidablePred P] (hP : ∀ e : E, P e ↔ G.tgt e = G.src e) :
    Nat.card {x : G.edgeShift // (G.edgeShift.restrictShift 1)^[1] x = x} =
      Fintype.card {e : E // P e} := by
  rw [LabeledGraph.edgeShift_def, twoSidedEdgeShift_def,
    Nat.card_congr (twoSidedPeriodicPtsEquivClosedWalks
      (edgeTransitionMatrix G.src G.tgt) Nat.one_pos)]
  have e : closedWalks (edgeTransitionMatrix G.src G.tgt) Nat.one_pos ≃ {e : E // P e} :=
    { toFun := fun w ↦ ⟨w.1 0, (hP _).mpr <|
        edgeTransitionMatrix_apply_eq_one_iff.mp ((mem_closedWalks_iff.mp w.2) 0)⟩
      invFun := fun e ↦ ⟨fun _ ↦ e.1, mem_closedWalks_iff.mpr fun k ↦ by
        obtain rfl : k = 0 := Fin.eq_zero k
        exact edgeTransitionMatrix_apply_eq_one_iff.mpr ((hP _).mp e.2)⟩
      left_inv := fun w ↦ Subtype.ext (funext fun k ↦ by obtain rfl : k = 0 := Fin.eq_zero k; rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]

private theorem natCard_periodicPts_edgeShift_two {V E A : Type*} [Fintype E]
    [TopologicalSpace E] [DiscreteTopology E] (G : LabeledGraph V E A)
    (P : E × E → Prop) [DecidablePred P]
    (hP : ∀ q : E × E, P q ↔ G.tgt q.1 = G.src q.2 ∧ G.tgt q.2 = G.src q.1) :
    Nat.card {x : G.edgeShift // (G.edgeShift.restrictShift 1)^[2] x = x} =
      Fintype.card {q : E × E // P q} := by
  rw [LabeledGraph.edgeShift_def, twoSidedEdgeShift_def,
    Nat.card_congr (twoSidedPeriodicPtsEquivClosedWalks
      (edgeTransitionMatrix G.src G.tgt) Nat.two_pos)]
  have e : closedWalks (edgeTransitionMatrix G.src G.tgt) Nat.two_pos ≃ {q : E × E // P q} :=
    { toFun := fun w ↦ ⟨(w.1 0, w.1 1), (hP _).mpr
        ⟨edgeTransitionMatrix_apply_eq_one_iff.mp ((mem_closedWalks_iff.mp w.2) 0),
         edgeTransitionMatrix_apply_eq_one_iff.mp ((mem_closedWalks_iff.mp w.2) 1)⟩⟩
      invFun := fun q ↦ ⟨fun k ↦ if k = 0 then q.1.1 else q.1.2,
        mem_closedWalks_iff.mpr fun k ↦ by
          fin_cases k <;> exact edgeTransitionMatrix_apply_eq_one_iff.mpr <| by
            simp [((hP _).mp q.2).1, ((hP _).mp q.2).2]⟩
      left_inv := fun w ↦ Subtype.ext (funext fun k ↦ by fin_cases k <;> rfl)
      right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]

private theorem natCard_periodicPts_one_two {V E A : Type*} [Fintype E]
    [TopologicalSpace E] [DiscreteTopology E] (G : LabeledGraph V E A)
    {n₁ n₂ : ℕ} (src₀ tgt₀ : E → V) [DecidableEq V]
    (hs : ∀ e, G.src e = src₀ e) (ht : ∀ e, G.tgt e = tgt₀ e)
    (hc₁ : Fintype.card {e : E // tgt₀ e = src₀ e} = n₁)
    (hc₂ : Fintype.card {q : E × E // tgt₀ q.1 = src₀ q.2 ∧ tgt₀ q.2 = src₀ q.1} = n₂) :
    Nat.card {x : G.edgeShift // (G.edgeShift.restrictShift 1)^[1] x = x} = n₁ ∧
    Nat.card {x : G.edgeShift // (G.edgeShift.restrictShift 1)^[2] x = x} = n₂ :=
  ⟨(natCard_periodicPts_edgeShift_one G _ fun e ↦ by rw [hs, ht]).trans hc₁,
   (natCard_periodicPts_edgeShift_two G _ fun q ↦ by rw [hs, ht, hs, ht]).trans hc₂⟩

/-- Exact fixed-point and period-2 counts of `evenZeroShiftGraph.edgeShift` are `(1, 3)`. -/
theorem natCard_periodicPts_evenZeroShiftGraph :
    Nat.card {x : evenZeroShiftGraph.edgeShift //
      (evenZeroShiftGraph.edgeShift.restrictShift 1)^[1] x = x} = 1 ∧
    Nat.card {x : evenZeroShiftGraph.edgeShift //
      (evenZeroShiftGraph.edgeShift.restrictShift 1)^[2] x = x} = 3 :=
  natCard_periodicPts_one_two evenZeroShiftGraph
    (fun | 0 => false | 1 => false | 2 => true) (fun | 0 => false | 1 => true | 2 => false)
    (fun e ↦ by fin_cases e <;> simp) (fun e ↦ by fin_cases e <;> simp) (by decide) (by decide)

/-- Exact fixed-point and period-2 counts of `evenZeroCanonicalModel.edgeShift` are `(2, 4)`. -/
theorem natCard_periodicPts_evenZeroCanonicalModel :
    Nat.card {x : evenZeroCanonicalModel.edgeShift //
      (evenZeroCanonicalModel.edgeShift.restrictShift 1)^[1] x = x} = 2 ∧
    Nat.card {x : evenZeroCanonicalModel.edgeShift //
      (evenZeroCanonicalModel.edgeShift.restrictShift 1)^[2] x = x} = 4 :=
  natCard_periodicPts_one_two evenZeroCanonicalModel
    (fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2) (fun | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 2)
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) (by decide) (by decide)

/-- Exact fixed-point and period-2 counts of `evenFutureGraph.edgeShift` are `(2, 4)`. -/
theorem natCard_periodicPts_evenFutureGraph :
    Nat.card {x : evenFutureGraph.edgeShift //
      (evenFutureGraph.edgeShift.restrictShift 1)^[1] x = x} = 2 ∧
    Nat.card {x : evenFutureGraph.edgeShift //
      (evenFutureGraph.edgeShift.restrictShift 1)^[2] x = x} = 4 :=
  natCard_periodicPts_one_two evenFutureGraph
    (fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 2)
    (fun | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 0 | 4 => 2)
    (fun e ↦ by fin_cases e <;> simp) (fun e ↦ by fin_cases e <;> simp) (by decide) (by decide)

/-- Exact fixed-point and period-2 counts of `evenFutureCanonicalModel.edgeShift` are `(2, 6)`. -/
theorem natCard_periodicPts_evenFutureCanonicalModel :
    Nat.card {x : evenFutureCanonicalModel.edgeShift //
      (evenFutureCanonicalModel.edgeShift.restrictShift 1)^[1] x = x} = 2 ∧
    Nat.card {x : evenFutureCanonicalModel.edgeShift //
      (evenFutureCanonicalModel.edgeShift.restrictShift 1)^[2] x = x} = 6 :=
  natCard_periodicPts_one_two evenFutureCanonicalModel
    (fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 3 | 6 => 4)
    (fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 3 | 5 => 4 | 6 => 3)
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) (by decide) (by decide)

private theorem evenZeroCanonicalModel_closedWalk_periodic (z : evenZeroCanonicalModel.edgeShift)
    (L : ℕ) {p : ℕ} (hp : 0 < p) (hm : 2 * L + 1 ≤ p) (w : Fin p → Fin 4)
    (hw_closed : ∀ k : Fin p, evenZeroCanonicalModel.tgt (w k) =
      evenZeroCanonicalModel.src (w ⟨(k.1 + 1) % p, Nat.mod_lt _ hp⟩))
    (hw_agree : ∀ j : ℕ, (hj : j < 2 * L + 1) →
      w ⟨j, lt_of_lt_of_le hj hm⟩ = z.1 (-(L : ℤ) + (j : ℤ))) :
    ∃ y : evenZeroCanonicalModel.edgeShift,
      (∀ i : ℤ, i.natAbs ≤ L → y.1 i = z.1 i) ∧
      (evenZeroCanonicalModel.edgeShift.restrictShift 1)^[p] y = y := by
  let M := edgeTransitionMatrix evenZeroCanonicalModel.src evenZeroCanonicalModel.tgt
  let y₀_m := (twoSidedPeriodicPtsEquivClosedWalks M hp).symm ⟨w, mem_closedWalks_iff.mpr fun k ↦
    edgeTransitionMatrix_apply_eq_one_iff.mpr (hw_closed k)⟩
  have hshift_eq : evenZeroCanonicalModel.edgeShift = twoSidedMarkovShift M :=
    (LabeledGraph.edgeShift_def _).trans (twoSidedEdgeShift_def _ _)
  let y₀ : evenZeroCanonicalModel.edgeShift := ⟨y₀_m.1.1, hshift_eq.symm ▸ y₀_m.1.2⟩
  have hy₀_per : ∀ m : ℤ, y₀.1 ((p : ℤ) + m) = y₀.1 m := fun m ↦ by
    have h1 := congrFun (congrArg Subtype.val y₀_m.2) m
    rwa [coe_iterate_restrictShift_one] at h1
  let y := evenZeroCanonicalModel.edgeShift.restrictShift (L : ℤ) y₀
  refine ⟨y, fun i hi ↦ ?_, Subtype.ext <| funext fun m ↦ ?_⟩
  · have hmod : ((L : ℤ) + i) % (p : ℤ) = (L : ℤ) + i :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hj_lt : ((L : ℤ) + i).toNat < 2 * L + 1 := by omega
    have hfin : (⟨(((L : ℤ) + i) % (p : ℤ)).toNat, by
        have hpz : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
        have := Int.emod_nonneg ((L : ℤ) + i) hpz.ne'
        have := Int.emod_lt_of_pos ((L : ℤ) + i) hpz
        omega⟩ : Fin p) = ⟨((L : ℤ) + i).toNat, lt_of_lt_of_le hj_lt hm⟩ :=
      Fin.ext (by simp [hmod])
    have hval : y.1 i = y₀_m.1.1 ((L : ℤ) + i) := rfl
    rw [hval, coe_twoSidedPeriodicPtsEquivClosedWalks_symm_apply, intPeriodicOfWalk_apply, hfin]
    change w ⟨((L : ℤ) + i).toNat, lt_of_lt_of_le hj_lt hm⟩ = z.1 i
    rw [hw_agree _ hj_lt]
    exact congrArg z.1 (by omega)
  · rw [coe_iterate_restrictShift_one]
    simp only [y, Subshift.coe_restrictShift, shift_apply]
    rw [show (L : ℤ) + ((p : ℤ) + m) = (p : ℤ) + ((L : ℤ) + m) by omega, hy₀_per]

private theorem evenZeroCanonicalModel_three_const (z : evenZeroCanonicalModel.edgeShift)
    (i₀ : ℤ) (h : z.1 i₀ = 3) (j : ℤ) : z.1 j = 3 := by
  have hstep : ∀ i : ℤ, z.1 i = 3 ↔ z.1 (i + 1) = 3 := fun i ↦ by
    have hadj := LabeledGraph.mem_edgeShift_iff.mp z.2 i
    revert hadj; generalize z.1 i = a; generalize z.1 (i + 1) = b
    intro hadj; fin_cases a <;> fin_cases b <;> simp at hadj ⊢
  have hnat : ∀ d : ℕ, z.1 (i₀ + (d : ℤ)) = 3 ∧ z.1 (i₀ - (d : ℤ)) = 3 := fun d ↦ by
    induction d with
    | zero => simpa using h
    | succ d ih =>
      have h1 := (hstep (i₀ + (d : ℤ))).mp ih.1
      rw [show i₀ + (d : ℤ) + 1 = i₀ + ((d + 1 : ℕ) : ℤ) by omega] at h1
      have h2 := (hstep (i₀ - ((d + 1 : ℕ) : ℤ))).mpr
      rw [show i₀ - ((d + 1 : ℕ) : ℤ) + 1 = i₀ - (d : ℤ) by omega] at h2
      exact ⟨h1, h2 ih.2⟩
  rcases le_or_gt i₀ j with hij | hij
  · have h1 := (hnat (j - i₀).toNat).1
    rwa [show i₀ + ((j - i₀).toNat : ℤ) = j by omega] at h1
  · have h2 := (hnat (i₀ - j).toNat).2
    rwa [show i₀ - ((i₀ - j).toNat : ℤ) = j by omega] at h2

private theorem evenZeroCanonicalModel_bridge (u v : Fin 3) (hu : u ≠ 2) (hv : v ≠ 2)
    (huv : u ≠ v) :
    ∃ e₀ : Fin 4, evenZeroCanonicalModel.src e₀ = u ∧ evenZeroCanonicalModel.tgt e₀ = v := by
  fin_cases u <;> fin_cases v <;>
    first | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩ | (exfalso; revert hu hv huv; decide)

/-- Periodic points are dense in `evenZeroCanonicalModel.edgeShift`. -/
theorem evenZeroCanonicalModel_dense_periodicPts :
    Dense {x : evenZeroCanonicalModel.edgeShift |
      ∃ p ≥ 1, (evenZeroCanonicalModel.edgeShift.restrictShift 1)^[p] x = x} := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨z, hzO⟩
  obtain ⟨L, hL⟩ := exists_cylinder_nhd hO hzO
  by_cases hz0 : z.1 0 = 3
  · refine ⟨z, hzO, 1, le_rfl, Subtype.ext <| funext fun i ↦ ?_⟩
    simp [evenZeroCanonicalModel_three_const z 0 hz0]
  · have hzne : ∀ i : ℤ, z.1 i ≠ 3 := fun i hi ↦
      hz0 (evenZeroCanonicalModel_three_const z i hi 0)
    have hnot2_src : ∀ e : Fin 4, e ≠ 3 → evenZeroCanonicalModel.src e ≠ 2 := fun e he ↦ by
      fin_cases e <;> simp at he ⊢
    have hnot2_tgt : ∀ e : Fin 4, e ≠ 3 → evenZeroCanonicalModel.tgt e ≠ 2 := fun e he ↦ by
      fin_cases e <;> simp at he ⊢
    have hu : evenZeroCanonicalModel.tgt (z.1 (L : ℤ)) ≠ 2 := hnot2_tgt _ (hzne _)
    have hv : evenZeroCanonicalModel.src (z.1 (-(L : ℤ))) ≠ 2 := hnot2_src _ (hzne _)
    by_cases huv : evenZeroCanonicalModel.tgt (z.1 (L : ℤ)) =
        evenZeroCanonicalModel.src (z.1 (-(L : ℤ)))
    · let p := 2 * L + 1
      let w : Fin p → Fin 4 := fun k ↦ z.1 (-(L : ℤ) + (k.1 : ℤ))
      have hw_cl : ∀ k : Fin p, evenZeroCanonicalModel.tgt (w k) =
          evenZeroCanonicalModel.src (w ⟨(k.1 + 1) % p, Nat.mod_lt _ (by omega)⟩) := fun k ↦ by
        dsimp only [w]
        by_cases hk : k.1 + 1 < p
        · have hmod : (k.1 + 1) % p = k.1 + 1 := Nat.mod_eq_of_lt hk
          simp only [hmod, Nat.cast_add, Nat.cast_one, ← add_assoc]
          exact LabeledGraph.mem_edgeShift_iff.mp z.2 _
        · have hkeq : k.1 = 2 * L := by omega
          have hmod : (k.1 + 1) % p = 0 := by rw [hkeq]; exact Nat.mod_self p
          rw [hmod]; simp only [Nat.cast_zero, add_zero]; rw [hkeq]
          rwa [show -(L : ℤ) + ((2 * L : ℕ) : ℤ) = (L : ℤ) by omega]
      obtain ⟨y, hy_agree, hy_per⟩ := evenZeroCanonicalModel_closedWalk_periodic z L (by omega)
        le_rfl w hw_cl (fun _ _ ↦ rfl)
      exact ⟨y, hL y hy_agree, p, by omega, hy_per⟩
    · obtain ⟨e₀, he₀_src, he₀_tgt⟩ := evenZeroCanonicalModel_bridge _ _ hu hv huv
      let p := 2 * L + 2
      let w : Fin p → Fin 4 := fun k ↦
        if k.1 < 2 * L + 1 then z.1 (-(L : ℤ) + (k.1 : ℤ)) else e₀
      have hw_cl : ∀ k : Fin p, evenZeroCanonicalModel.tgt (w k) =
          evenZeroCanonicalModel.src (w ⟨(k.1 + 1) % p, Nat.mod_lt _ (by omega)⟩) := fun k ↦ by
        dsimp only [w]
        by_cases hk1 : k.1 + 1 < 2 * L + 1
        · have hk0 : k.1 < 2 * L + 1 := by omega
          have hmod : (k.1 + 1) % p = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hk0, hmod, hk1, ↓reduceIte, Nat.cast_add, Nat.cast_one, ← add_assoc]
          exact LabeledGraph.mem_edgeShift_iff.mp z.2 _
        · by_cases hk0 : k.1 < 2 * L + 1
          · have hkeq : k.1 = 2 * L := by omega
            have hmod : (k.1 + 1) % p = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hkeq] at hmod ⊢
            simp only [hmod, show 2 * L < 2 * L + 1 by omega,
              show ¬ 2 * L + 1 < 2 * L + 1 by omega, ↓reduceIte,
              show -(L : ℤ) + ((2 * L : ℕ) : ℤ) = (L : ℤ) by omega]
            exact he₀_src.symm
          · have hkeq : k.1 = 2 * L + 1 := by omega
            have hmod : (k.1 + 1) % p = 0 := by rw [hkeq]; exact Nat.mod_self p
            simp only [hk0, hmod, show 0 < 2 * L + 1 by omega, ↓reduceIte, Nat.cast_zero, add_zero]
            exact he₀_tgt
      obtain ⟨y, hy_agree, hy_per⟩ := evenZeroCanonicalModel_closedWalk_periodic z L (by omega)
        (by omega) w hw_cl fun j hj ↦ by dsimp only [w]; split_ifs; rfl
      exact ⟨y, hL y hy_agree, p, by omega, hy_per⟩

/-- Periodic points are NOT dense in `evenFutureGraph.edgeShift` (cylinder `{x | x 0 = 3}` is
nonempty open and wandering). -/
theorem evenFutureGraph_not_dense_periodicPts :
    ¬ Dense {x : evenFutureGraph.edgeShift |
      ∃ p ≥ 1, (evenFutureGraph.edgeShift.restrictShift 1)^[p] x = x} := by
  intro hdense
  let U : Set evenFutureGraph.edgeShift := {x | x.1 0 = 3}
  have hU_open : IsOpen U := by
    change IsOpen ((fun x : evenFutureGraph.edgeShift ↦ x.1 0) ⁻¹' ({3} : Set (Fin 5)))
    exact (isOpen_discrete _).preimage ((continuous_apply (0 : ℤ)).comp continuous_subtype_val)
  let x₃f : ℤ → Fin 5 := fun i ↦ if i < 0 then 4 else if i = 0 then 3 else 2
  have hx₃ : x₃f ∈ evenFutureGraph.edgeShift := LabeledGraph.mem_edgeShift_iff.mpr fun i ↦ by
    dsimp only [x₃f]; split_ifs <;> first | (simp; done) | omega
  obtain ⟨x, hxU, p, hp, hpx⟩ := dense_iff_inter_open.mp hdense U hU_open ⟨⟨x₃f, hx₃⟩, rfl⟩
  have hnot2_step : ∀ e : Fin 5, evenFutureGraph.src e ≠ 2 → evenFutureGraph.tgt e ≠ 2 :=
    fun e h ↦ by fin_cases e <;> simp at h ⊢
  have hnot2 : ∀ m : ℕ, evenFutureGraph.src (x.1 ((m + 1 : ℕ) : ℤ)) ≠ 2 := fun m ↦ by
    induction m with
    | zero =>
      have h0 := LabeledGraph.mem_edgeShift_iff.mp x.2 0
      rw [show (0 : ℤ) + 1 = ((0 + 1 : ℕ) : ℤ) by omega, hxU] at h0
      rw [← h0]; simp
    | succ m ih =>
      have h := LabeledGraph.mem_edgeShift_iff.mp x.2 ((m + 1 : ℕ) : ℤ)
      rw [Nat.cast_add, Nat.cast_one, ← h]; exact hnot2_step _ ih
  have hxp0 : x.1 (p : ℤ) = x.1 0 := by
    have h1 := congrArg (fun z : evenFutureGraph.edgeShift ↦ z.1 0) hpx
    rwa [coe_iterate_restrictShift_one, add_zero] at h1
  have hx_src2 : evenFutureGraph.src (x.1 (p : ℤ)) = 2 := by rw [hxp0, hxU]; simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  exact hnot2 m hx_src2

/-- All six pairs among the four explicit even-shift models have non-conjugate edge shifts. -/
theorem evenShift_four_covers_models_pairwise_nonConjugate :
    IsEmpty (SubshiftEquiv evenZeroShiftGraph.edgeShift evenFutureGraph.edgeShift) ∧
    IsEmpty (SubshiftEquiv evenZeroShiftGraph.edgeShift evenZeroCanonicalModel.edgeShift) ∧
    IsEmpty (SubshiftEquiv evenZeroShiftGraph.edgeShift evenFutureCanonicalModel.edgeShift) ∧
    IsEmpty (SubshiftEquiv evenFutureGraph.edgeShift evenZeroCanonicalModel.edgeShift) ∧
    IsEmpty (SubshiftEquiv evenFutureGraph.edgeShift evenFutureCanonicalModel.edgeShift) ∧
    IsEmpty (SubshiftEquiv evenZeroCanonicalModel.edgeShift
      evenFutureCanonicalModel.edgeShift) := by
  have c0 := natCard_periodicPts_evenZeroShiftGraph
  have c1 := natCard_periodicPts_evenFutureGraph
  have c2 := natCard_periodicPts_evenZeroCanonicalModel
  have c3 := natCard_periodicPts_evenFutureCanonicalModel
  refine ⟨⟨fun χ ↦ by
      have h := natCard_periodicPts_eq_of_subshiftEquiv χ 1; rw [c0.1, c1.1] at h; omega⟩,
    ⟨fun χ ↦ by
      have h := natCard_periodicPts_eq_of_subshiftEquiv χ 1; rw [c0.1, c2.1] at h; omega⟩,
    ⟨fun χ ↦ by
      have h := natCard_periodicPts_eq_of_subshiftEquiv χ 1; rw [c0.1, c3.1] at h; omega⟩,
    ⟨fun χ ↦ evenFutureGraph_not_dense_periodicPts
      ((dense_periodicPts_iff_of_subshiftEquiv χ).mpr evenZeroCanonicalModel_dense_periodicPts)⟩,
    ⟨fun χ ↦ by
      have h := natCard_periodicPts_eq_of_subshiftEquiv χ 2; rw [c1.2, c3.2] at h; omega⟩,
    ⟨fun χ ↦ by
      have h := natCard_periodicPts_eq_of_subshiftEquiv χ 2; rw [c2.2, c3.2] at h; omega⟩⟩

end EvenShiftModelInvariants

section CanonicalCoverLinks

/-- `evenZeroShiftGraph` is isomorphic as a labeled graph to `fischerCoverGraph` of the even
shift. -/
theorem evenZeroShiftGraph_equiv_fischerCover :
    let hE := evenZeroShiftGraph.presentedShift_isSofic
    let hE_irr := evenZeroShiftGraph_isStronglyConnected.isIrreducible_presentedShift
    Nonempty (LabeledGraphEquiv evenZeroShiftGraph (fischerCoverGraph hE hE_irr)) := by
  intro hE hE_irr
  obtain ⟨e⟩ := ((prop_29_09_25bx hE hE_irr).2 (fischerTerminalComponent hE hE_irr)
    (fischerTerminalComponent_isTerminalComponent hE hE_irr)).2.2 evenZeroShiftGraph
    evenZeroShiftGraph_isMinimalRightResolvingPresentation
  exact ⟨e.symm⟩

/-- `evenZeroShiftGraph.edgeShift` is conjugate to `(fischerCoverGraph hE hE_irr).edgeShift`. -/
theorem evenZeroShiftGraph_edgeShiftEquiv_fischerCover :
    let hE := evenZeroShiftGraph.presentedShift_isSofic
    let hE_irr := evenZeroShiftGraph_isStronglyConnected.isIrreducible_presentedShift
    Nonempty (SubshiftEquiv evenZeroShiftGraph.edgeShift (fischerCoverGraph hE hE_irr).edgeShift) :=
  let ⟨e⟩ := evenZeroShiftGraph_equiv_fischerCover
  ⟨e.edgeShiftEquiv⟩

/-- `evenFutureGraph.edgeShift` is conjugate to `(futureCoverGraph _).edgeShift` of the even
shift. -/
theorem evenFutureGraph_edgeShiftEquiv_futureCover :
    Nonempty (SubshiftEquiv evenFutureGraph.edgeShift
      (futureCoverGraph (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool))).edgeShift) :=
  let ⟨e⟩ := evenFutureGraph_equiv_futureCover
  ⟨e.edgeShiftEquiv⟩

/-- `evenZeroCanonicalModel.edgeShift` is conjugate to `(fischerCanonicalGraph hE hE_irr).edgeShift`
via `evenZeroCanonicalModel_equiv_canonicalSubsetGraph` and `thm_20_01_26n_of_minimal`. -/
theorem evenZeroCanonicalModel_edgeShiftEquiv_fischerCanonical :
    let hE := evenZeroShiftGraph.presentedShift_isSofic
    let hE_irr := evenZeroShiftGraph_isStronglyConnected.isIrreducible_presentedShift
    let _ := finite_futureCoverVertex hE
    Nonempty (SubshiftEquiv evenZeroCanonicalModel.edgeShift
      (fischerCanonicalGraph hE hE_irr).edgeShift) := by
  intro hE hE_irr _
  obtain ⟨e0⟩ := evenZeroCanonicalModel_equiv_canonicalSubsetGraph
  obtain ⟨φ', _, _⟩ := thm_20_01_26n_of_minimal
    evenZeroShiftGraph_isMinimalRightResolvingPresentation
    (fischerCoverGraph_isMinimalRightResolvingPresentation hE hE_irr)
    (SubshiftEquiv.refl evenZeroShiftGraph.presentedShift)
  exact ⟨e0.edgeShiftEquiv.trans φ'⟩

/-- `evenFutureCanonicalModel.edgeShift` is conjugate to `(futureCanonicalGraph _).edgeShift`
via `evenFutureCanonicalModel_equiv_canonicalSubsetGraph` and `thm_31_10_25hx` on
`evenFutureGraph_equiv_futureCover`. -/
theorem evenFutureCanonicalModel_edgeShiftEquiv_futureCanonical :
    let hE := evenZeroShiftGraph.presentedShift_isSofic
    let _ := finite_futureCoverVertex hE
    Nonempty (SubshiftEquiv evenFutureCanonicalModel.edgeShift
      (futureCanonicalGraph evenZeroShiftGraph.presentedShift).edgeShift) := by
  intro hE _
  obtain ⟨e1⟩ := evenFutureCanonicalModel_equiv_canonicalSubsetGraph
  obtain ⟨eK⟩ := evenFutureGraph_equiv_futureCover
  let K := futureCoverGraph (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool))
  have hpres : evenFutureGraph.presentedShift = K.presentedShift :=
    evenFutureGraph_presentedShift_eq.trans (lemma_04_09_25f _).symm
  let ψ : SubshiftEquiv evenFutureGraph.presentedShift K.presentedShift :=
    SubshiftEquiv.ofEquiv
      ⟨fun y ↦ ⟨y.1, hpres ▸ y.2⟩, fun y ↦ ⟨y.1, hpres.symm ▸ y.2⟩,
        fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
      (continuous_subtype_val.subtype_mk _) (continuous_subtype_val.subtype_mk _)
      (fun _ _ ↦ Subtype.ext rfl)
  have hcomm : ∀ x : evenFutureGraph.edgeShift,
      ψ (evenFutureGraph.labelMap x) = K.labelMap (eK.edgeShiftEquiv x) := fun x ↦ by
    apply Subtype.ext
    rw [SubshiftEquiv.ofEquiv_apply]
    change (evenFutureGraph.labelMap x : ℤ → Bool) = (K.labelMap (eK.edgeShiftEquiv x) : ℤ → Bool)
    rw [LabeledGraph.coe_labelMap, LabeledGraph.coe_labelMap, eK.oneBlockCode_label_edgeShiftEquiv]
  obtain ⟨φ', _, _⟩ := thm_31_10_25hx evenFutureGraph K evenFutureGraph_isRightResolving
    (futureCoverGraph_isRightResolving _) ψ eK.edgeShiftEquiv hcomm
  exact ⟨e1.edgeShiftEquiv.trans φ'⟩

end CanonicalCoverLinks

section CanonicalCoverNonConjugacy

private theorem isEmpty_subshiftEquiv_of_equiv {A₁ B₁ A₂ B₂ : Type*}
    [TopologicalSpace A₁] [TopologicalSpace B₁] [TopologicalSpace A₂] [TopologicalSpace B₂]
    {X₁ : Subshift A₁ ℤ} {Y₁ : Subshift B₁ ℤ} {X₂ : Subshift A₂ ℤ} {Y₂ : Subshift B₂ ℤ}
    (e₁ : SubshiftEquiv X₁ Y₁) (e₂ : SubshiftEquiv X₂ Y₂)
    (h : IsEmpty (SubshiftEquiv X₁ X₂)) : IsEmpty (SubshiftEquiv Y₁ Y₂) :=
  ⟨fun χ ↦ h.false ((e₁.trans χ).trans e₂.symm)⟩

private theorem evenShift_cov12_nonConj
    (hE : evenZeroShiftGraph.presentedShift.IsSofic)
    (hE_irr : evenZeroShiftGraph.presentedShift.IsIrreducible) :
    IsEmpty (SubshiftEquiv (fischerCoverGraph hE hE_irr).edgeShift
      (futureCoverGraph (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool))).edgeShift) := by
  obtain ⟨χ₁⟩ := evenZeroShiftGraph_edgeShiftEquiv_fischerCover
  obtain ⟨χ₂⟩ := evenFutureGraph_edgeShiftEquiv_futureCover
  exact isEmpty_subshiftEquiv_of_equiv χ₁ χ₂
    evenShift_four_covers_models_pairwise_nonConjugate.1

private theorem evenShift_cov13_nonConj
    (hE : evenZeroShiftGraph.presentedShift.IsSofic)
    (hE_irr : evenZeroShiftGraph.presentedShift.IsIrreducible)
    (hfin : Finite (FutureCoverVertex (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool)))) :
    let _ := hfin
    IsEmpty (SubshiftEquiv (fischerCoverGraph hE hE_irr).edgeShift
      (fischerCanonicalGraph hE hE_irr).edgeShift) := by
  intro _
  obtain ⟨χ₁⟩ := evenZeroShiftGraph_edgeShiftEquiv_fischerCover
  obtain ⟨χ₃⟩ := evenZeroCanonicalModel_edgeShiftEquiv_fischerCanonical
  exact isEmpty_subshiftEquiv_of_equiv χ₁ χ₃
    evenShift_four_covers_models_pairwise_nonConjugate.2.1

private theorem evenShift_cov14_nonConj
    (hE : evenZeroShiftGraph.presentedShift.IsSofic)
    (hE_irr : evenZeroShiftGraph.presentedShift.IsIrreducible)
    (hfin : Finite (FutureCoverVertex (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool)))) :
    let _ := hfin
    IsEmpty (SubshiftEquiv (fischerCoverGraph hE hE_irr).edgeShift
      (futureCanonicalGraph evenZeroShiftGraph.presentedShift).edgeShift) := by
  intro _
  obtain ⟨χ₁⟩ := evenZeroShiftGraph_edgeShiftEquiv_fischerCover
  obtain ⟨χ₄⟩ := evenFutureCanonicalModel_edgeShiftEquiv_futureCanonical
  exact isEmpty_subshiftEquiv_of_equiv χ₁ χ₄
    evenShift_four_covers_models_pairwise_nonConjugate.2.2.1

private theorem evenShift_cov23_nonConj
    (hE : evenZeroShiftGraph.presentedShift.IsSofic)
    (hE_irr : evenZeroShiftGraph.presentedShift.IsIrreducible)
    (hfin : Finite (FutureCoverVertex (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool)))) :
    let _ := hfin
    IsEmpty (SubshiftEquiv
      (futureCoverGraph (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool))).edgeShift
      (fischerCanonicalGraph hE hE_irr).edgeShift) := by
  intro _
  obtain ⟨χ₂⟩ := evenFutureGraph_edgeShiftEquiv_futureCover
  obtain ⟨χ₃⟩ := evenZeroCanonicalModel_edgeShiftEquiv_fischerCanonical
  exact isEmpty_subshiftEquiv_of_equiv χ₂ χ₃
    evenShift_four_covers_models_pairwise_nonConjugate.2.2.2.1

private theorem evenShift_cov24_nonConj
    (hfin : Finite (FutureCoverVertex (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool)))) :
    let _ := hfin
    IsEmpty (SubshiftEquiv
      (futureCoverGraph (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool))).edgeShift
      (futureCanonicalGraph evenZeroShiftGraph.presentedShift).edgeShift) := by
  intro _
  obtain ⟨χ₂⟩ := evenFutureGraph_edgeShiftEquiv_futureCover
  obtain ⟨χ₄⟩ := evenFutureCanonicalModel_edgeShiftEquiv_futureCanonical
  exact isEmpty_subshiftEquiv_of_equiv χ₂ χ₄
    evenShift_four_covers_models_pairwise_nonConjugate.2.2.2.2.1

private theorem evenShift_cov34_nonConj
    (hE : evenZeroShiftGraph.presentedShift.IsSofic)
    (hE_irr : evenZeroShiftGraph.presentedShift.IsIrreducible)
    (hfin : Finite (FutureCoverVertex (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool)))) :
    let _ := hfin
    IsEmpty (SubshiftEquiv (fischerCanonicalGraph hE hE_irr).edgeShift
      (futureCanonicalGraph evenZeroShiftGraph.presentedShift).edgeShift) := by
  intro _
  obtain ⟨χ₃⟩ := evenZeroCanonicalModel_edgeShiftEquiv_fischerCanonical
  obtain ⟨χ₄⟩ := evenFutureCanonicalModel_edgeShiftEquiv_futureCanonical
  exact isEmpty_subshiftEquiv_of_equiv χ₃ χ₄
    evenShift_four_covers_models_pairwise_nonConjugate.2.2.2.2.2

/-- §1 & §4.2 Example `\label{evenshift}` (`futurecover3.tex:413–426, 1848`): the edge shifts of
the four canonical covers of the even shift `E = evenZeroShiftGraph.presentedShift` —
`fischerCoverGraph`, `futureCoverGraph`, `fischerCanonicalGraph`, and `futureCanonicalGraph` —
are pairwise non-conjugate. -/
theorem evenShift_four_covers_pairwise_nonConjugate :
    let hE := evenZeroShiftGraph.presentedShift_isSofic
    let hE_irr := evenZeroShiftGraph_isStronglyConnected.isIrreducible_presentedShift
    let _ := finite_futureCoverVertex hE
    let X₁ := (fischerCoverGraph hE hE_irr).edgeShift
    let X₂ := (futureCoverGraph (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool))).edgeShift
    let X₃ := (fischerCanonicalGraph hE hE_irr).edgeShift
    let X₄ := (futureCanonicalGraph evenZeroShiftGraph.presentedShift).edgeShift
    IsEmpty (SubshiftEquiv X₁ X₂) ∧
    IsEmpty (SubshiftEquiv X₁ X₃) ∧
    IsEmpty (SubshiftEquiv X₁ X₄) ∧
    IsEmpty (SubshiftEquiv X₂ X₃) ∧
    IsEmpty (SubshiftEquiv X₂ X₄) ∧
    IsEmpty (SubshiftEquiv X₃ X₄) := by
  intro hE hE_irr hfin X₁ X₂ X₃ X₄
  exact ⟨evenShift_cov12_nonConj hE hE_irr, evenShift_cov13_nonConj hE hE_irr hfin,
    evenShift_cov14_nonConj hE hE_irr hfin, evenShift_cov23_nonConj hE hE_irr hfin,
    evenShift_cov24_nonConj hfin, evenShift_cov34_nonConj hE hE_irr hfin⟩

private theorem not_coverIso_of_isEmpty {A₁ B₁ C : Type*}
    [TopologicalSpace A₁] [TopologicalSpace B₁]
    {X₁ : Subshift A₁ ℤ} {X₂ : Subshift B₁ ℤ} {L₁ : X₁ → C} {L₂ : X₂ → C}
    (h : IsEmpty (SubshiftEquiv X₁ X₂)) :
    ¬ ∃ χ : SubshiftEquiv X₁ X₂, ∀ x, L₂ (χ x) = L₁ x :=
  fun ⟨χ, _⟩ ↦ h.false χ

private theorem isEmpty_labeledGraphEquiv_of_isEmpty {V₁ E₁ V₂ E₂ A : Type*}
    [TopologicalSpace E₁] [DiscreteTopology E₁]
    [TopologicalSpace E₂] [DiscreteTopology E₂]
    {G₁ : LabeledGraph V₁ E₁ A} {G₂ : LabeledGraph V₂ E₂ A}
    (h : IsEmpty (SubshiftEquiv G₁.edgeShift G₂.edgeShift)) :
    IsEmpty (LabeledGraphEquiv G₁ G₂) :=
  ⟨fun e ↦ h.false e.edgeShiftEquiv⟩

/-- §1 & §4.2 Example `\label{evenshift}` (`futurecover3.tex:413–426, 1848`): the four canonical
covers of the even shift `(F(E), L_{F(E)})`, `(K(E), L_{K(E)})`, `(F'(E), L_{F'(E)})`, and
`(K'(E), L_{K'(E)})` are pairwise non-isomorphic as covers (no conjugacy `χ` intertwines their
label maps) and pairwise non-isomorphic as labeled graphs. -/
theorem evenShift_four_covers_not_coverIsomorphic :
    let hE := evenZeroShiftGraph.presentedShift_isSofic
    let hE_irr := evenZeroShiftGraph_isStronglyConnected.isIrreducible_presentedShift
    let _ := finite_futureCoverVertex hE
    let G₁ := fischerCoverGraph hE hE_irr
    let G₂ := futureCoverGraph (evenZeroShiftGraph.presentedShift : Set (ℤ → Bool))
    let G₃ := fischerCanonicalGraph hE hE_irr
    let G₄ := futureCanonicalGraph evenZeroShiftGraph.presentedShift
    let L₁ : G₁.edgeShift → evenZeroShiftGraph.presentedShift := fun x ↦
      ⟨(G₁.labelMap x).1, (fischerCoverGraph_presentedShift hE hE_irr).le (G₁.labelMap x).2⟩
    let L₂ := futureCoverLabelMap evenZeroShiftGraph.presentedShift
    let L₃ := fischerCanonicalLabelMap hE hE_irr
    let L₄ := futureCanonicalLabelMap evenZeroShiftGraph.presentedShift
    (¬ ∃ χ : SubshiftEquiv G₁.edgeShift G₂.edgeShift, ∀ x, L₂ (χ x) = L₁ x) ∧
    (¬ ∃ χ : SubshiftEquiv G₁.edgeShift G₃.edgeShift, ∀ x, L₃ (χ x) = L₁ x) ∧
    (¬ ∃ χ : SubshiftEquiv G₁.edgeShift G₄.edgeShift, ∀ x, L₄ (χ x) = L₁ x) ∧
    (¬ ∃ χ : SubshiftEquiv G₂.edgeShift G₃.edgeShift, ∀ x, L₃ (χ x) = L₂ x) ∧
    (¬ ∃ χ : SubshiftEquiv G₂.edgeShift G₄.edgeShift, ∀ x, L₄ (χ x) = L₂ x) ∧
    (¬ ∃ χ : SubshiftEquiv G₃.edgeShift G₄.edgeShift, ∀ x, L₄ (χ x) = L₃ x) ∧
    IsEmpty (LabeledGraphEquiv G₁ G₂) ∧
    IsEmpty (LabeledGraphEquiv G₁ G₃) ∧
    IsEmpty (LabeledGraphEquiv G₁ G₄) ∧
    IsEmpty (LabeledGraphEquiv G₂ G₃) ∧
    IsEmpty (LabeledGraphEquiv G₂ G₄) ∧
    IsEmpty (LabeledGraphEquiv G₃ G₄) := by
  intro hE hE_irr hfin G₁ G₂ G₃ G₄ L₁ L₂ L₃ L₄
  exact ⟨not_coverIso_of_isEmpty (evenShift_cov12_nonConj hE hE_irr),
    not_coverIso_of_isEmpty (evenShift_cov13_nonConj hE hE_irr hfin),
    not_coverIso_of_isEmpty (evenShift_cov14_nonConj hE hE_irr hfin),
    not_coverIso_of_isEmpty (evenShift_cov23_nonConj hE hE_irr hfin),
    not_coverIso_of_isEmpty (evenShift_cov24_nonConj hfin),
    not_coverIso_of_isEmpty (evenShift_cov34_nonConj hE hE_irr hfin),
    isEmpty_labeledGraphEquiv_of_isEmpty (evenShift_cov12_nonConj hE hE_irr),
    isEmpty_labeledGraphEquiv_of_isEmpty (evenShift_cov13_nonConj hE hE_irr hfin),
    isEmpty_labeledGraphEquiv_of_isEmpty (evenShift_cov14_nonConj hE hE_irr hfin),
    isEmpty_labeledGraphEquiv_of_isEmpty (evenShift_cov23_nonConj hE hE_irr hfin),
    isEmpty_labeledGraphEquiv_of_isEmpty (evenShift_cov24_nonConj hfin),
    isEmpty_labeledGraphEquiv_of_isEmpty (evenShift_cov34_nonConj hE hE_irr hfin)⟩

end CanonicalCoverNonConjugacy

end Papers.arxiv_2512_01368



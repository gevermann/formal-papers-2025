/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Ibrahim, Allison H. Moore, "Methods
   for Analyzing RNA Pseudoknots via Chord Diagrams and Intersection Graphs", arXiv:2512.19939
   (v1), https://arxiv.org/abs/2512.19939v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_19939.GenusVertexCover
public import Papers.arxiv_2512_19939.SecondaryStructures
public import Papers.arxiv_2512_19939.SegmentGraph
public import Papers.arxiv_2512_19939.TauSegments

/-!
# Motif, Crossing/Nesting Gallery, Kissing-Hairpin, and Weighted $P_3$ Examples

Concrete linear chord diagrams and weighted intersection-graph realizations from Ibrahim and Moore
(`arXiv:2512.19939v1`) proved under standard Lean axioms: the four 6-endpoint 3-chord gallery
diagrams and double-line genus calculation, a crossingless zero-length multiloop secondary
structure with nested hairpins, parametric `[a, a + b, b]` kissing-hairpin non-uniqueness of
minimum-weight vertex covers on $P_3$ together with its concrete 4-chord realization, and the
9-chord `(1, 5, 3)` versus 10-chord `(1, 5, 4)` weighted-$P_3$ secondary structures demonstrating
that adding one base pair decreases `numPseudoknotsSeg` from `2` to `1` while both augmented
segment graphs $G_{\mathcal{A}}$ have vertex cover number `1`.

## Main declarations

- `Papers.arxiv_2512_19939.pathThreeGraph`,
  `Papers.arxiv_2512_19939.isAcyclic_pathThreeGraph`,
  `Papers.arxiv_2512_19939.vertexCoverNum_pathThreeGraph`:
  the 3-vertex path graph $P_3$ on `Fin 3`, its acyclicity, and $\beta(P_3) = 1$.
- `Papers.arxiv_2512_19939.fig1ThreeNestingDiagram`,
  `Papers.arxiv_2512_19939.isKCrossing_three_k3ChordDiagram`,
  `Papers.arxiv_2512_19939.numPseudoknotsSeg_k3ChordDiagram`,
  `Papers.arxiv_2512_19939.genusCalcDiagram`,
  `Papers.arxiv_2512_19939.genus_genusCalcDiagram`,
  `Papers.arxiv_2512_19939.orbitCount_finRotate_mul_genusCalcDiagram`,
  `Papers.arxiv_2512_19939.fig1MixedDiagram`:
  complete 6-endpoint 3-chord crossing/nesting gallery and double-line genus witness.
- `Papers.arxiv_2512_19939.emptyMultiloopDiagram`,
  `Papers.arxiv_2512_19939.isCrossingless_emptyMultiloopDiagram`,
  `Papers.arxiv_2512_19939.multiloopBases_outer_emptyMultiloopDiagram`:
  crossingless secondary structure with an outer segment enclosing two nested hairpins and an empty
  multiloop.
- `Papers.arxiv_2512_19939.kissingHairpin_minWeightCovers_nonunique`,
  `Papers.arxiv_2512_19939.kissingHairpinDiagram`,
  `Papers.arxiv_2512_19939.kissingHairpinSegIso`,
  `Papers.arxiv_2512_19939.numPseudoknotsSeg_kissingHairpinDiagram`:
  parametric `[a, a + b, b]` kissing-hairpin non-uniqueness on $P_3$ and its 4-chord realization
  with weights `[1, 2, 1]`.
- `Papers.arxiv_2512_19939.weightedP3Diagram153`,
  `Papers.arxiv_2512_19939.weightedP3Diagram153SegIso`,
  `Papers.arxiv_2512_19939.numPseudoknotsSeg_weightedP3Diagram153`,
  `Papers.arxiv_2512_19939.weightedP3Diagram154`,
  `Papers.arxiv_2512_19939.weightedP3Diagram154SegIso`,
  `Papers.arxiv_2512_19939.numPseudoknotsSeg_weightedP3Diagram154`,
  `Papers.arxiv_2512_19939.numPseudoknotsSeg_weightedP3Diagram154_lt_153`:
  $K$-type chord diagrams realizing segment weights `(1, 5, 3)` and `(1, 5, 4)` on $P_3$,
  exhibiting strict non-monotonicity of `numPseudoknotsSeg` under single-chord addition and uniform
  augmented-segment vertex cover number `1`.

## Source correspondence

- `Modeling_RNA_arxiv1.tex` (`arXiv:2512.19939v1`):
  - Section 2.1 (`crossing_nesting_ex.pdf`, lines 141–145) and Table 2 (`\label{tab:zeroPK}`,
    `PDB_512`): `fig1ThreeNestingDiagram`, `isKNesting_three_fig1ThreeNestingDiagram`,
    `isCrossingless_fig1ThreeNestingDiagram`, `segmentPartition_parts_fig1ThreeNestingDiagram`,
    `isKCrossing_three_k3ChordDiagram`, `numPseudoknotsSeg_k3ChordDiagram`, `genusCalcDiagram`,
    `fig1MixedDiagram`.
  - Section 2.1 (`genus_calc.pdf`, lines 178–186): `genusCalcDiagram`,
    `genusCalcGraphIso`, `isAcyclic_intersectionGraph_genusCalcDiagram`, `genus_genusCalcDiagram`,
    `vertexCoverNum_intersectionGraph_genusCalcDiagram`,
    `orbitCount_finRotate_mul_genusCalcDiagram`.
  - Section 2.1 (line 166), Section 2.4 (`\label{ex:weightedexample}`, lines 310–313), and Section
    3.1 (line 350): `weightedP3Diagram153`, `weightedP3Diagram153SegIso`,
    `minVertexCoverWeight_weightedP3Diagram153`, `numPseudoknotsSeg_weightedP3Diagram153`,
    `vertexCoverNum_segmentGraph_weightedP3Diagram153`,
    `vertexCoverNum_augSegmentGraph_weightedP3Diagram153`, `weightedP3Diagram154`,
    `weightedP3Diagram154SegIso`, `numPseudoknotsSeg_weightedP3Diagram154`,
    `numPseudoknotsSeg_weightedP3Diagram154_lt_153`,
    `vertexCoverNum_augSegmentGraph_weightedP3Diagram154`.
  - Section 2.2 (`\label{subsec:pkstructures}`, line 244): `pathThreeGraph`,
    `kissingHairpin_minWeightCovers_nonunique`, `kissingHairpinDiagram`, `kissingHairpinSegIso`,
    `exists_two_minWeightCovers_kissingHairpinDiagram`, `numPseudoknotsSeg_kissingHairpinDiagram`.
  - Section 2.3 (`\label{subsec:secondary_structures}`, line 289): `emptyMultiloopDiagram`,
    `isCrossingless_emptyMultiloopDiagram`, `mem_segmentPartition_outer_emptyMultiloopDiagram`,
    `two_le_card_childSegments_emptyMultiloopDiagram`,
    `multiloopBases_outer_emptyMultiloopDiagram`, `isHairpinBase_two_emptyMultiloopDiagram`,
    `isHairpinBase_five_emptyMultiloopDiagram`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_19939

open Equiv Finset SimpleGraph TauCeti

/-! ### The 3-vertex path graph $P_3$ and internal partition/isomorphism helpers -/

section PathThreeAndHelpers

/-- The 3-vertex path graph $P_3$ on `Fin 3` with edges `0–1` and `1–2`. -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> omega⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h | h | h <;> omega⟩

/-- Adjacency characterization for `pathThreeGraph`. -/
@[simp]
theorem pathThreeGraph_adj (i j : Fin 3) :
    pathThreeGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) :=
  Iff.rfl

/-- Decidable adjacency instance for `pathThreeGraph`. -/
instance instDecidableRelPathThreeGraphAdj : DecidableRel pathThreeGraph.Adj := fun i j ↦
  inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

/-- The 3-vertex path graph `pathThreeGraph` is acyclic. -/
theorem isAcyclic_pathThreeGraph : pathThreeGraph.IsAcyclic := by
  intro u c hc
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hle3 : c.support.tail.length ≤ Fintype.card (Fin 3) := hc.support_nodup.length_le_card
  simp only [List.length_tail, Walk.length_support, Nat.add_sub_cancel, Fintype.card_fin] at hle3
  have hbip : ∀ {a b : Fin 3}, pathThreeGraph.Adj a b → ((a = 1) ↔ (b ≠ 1)) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  rcases c with _ | @⟨_, v, _, h1, c1⟩
  · simp at hlen3
  · rcases c1 with _ | @⟨_, w, _, h2, c2⟩
    · simp at hlen3
    · rcases c2 with _ | @⟨_, z, _, h3, c3⟩
      · simp at hlen3
      · rcases c3 with _ | @⟨_, _, _, _, _⟩
        · have b1 := hbip h1; have b2 := hbip h2; have b3 := hbip h3; tauto
        · simp at hle3; omega

/-- The vertex cover number of `pathThreeGraph` is `1`. -/
theorem vertexCoverNum_pathThreeGraph : pathThreeGraph.vertexCoverNum.toNat = 1 := by
  have hle : pathThreeGraph.vertexCoverNum ≤ 1 := by
    have hcov : pathThreeGraph.IsVertexCover ({(1 : Fin 3)} : Set (Fin 3)) := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    simpa using hcov.vertexCoverNum_le
  have hge : 1 ≤ pathThreeGraph.vertexCoverNum := by
    obtain ⟨s, hs_card, hs_cov⟩ := pathThreeGraph.vertexCoverNum_exists
    have hne : s.Nonempty := (hs_cov (by decide : pathThreeGraph.Adj 0 1)).elim
      (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)
    exact hs_card ▸ Set.one_le_encard_iff_nonempty.mpr hne
  rw [le_antisymm hle hge]; rfl

private theorem mem_segmentPartition_of_closed {n b : ℕ} {D : PartialMatching n b}
    {S : Finset (Fin n × Fin n)} {a₀ : Fin n × Fin n} (ha₀ : a₀ ∈ S) (hsub : S ⊆ D.arcs)
    (hconn : ∀ c ∈ S, Relation.EqvGen (SegStep D) a₀ c)
    (hclosed : ∀ u ∈ S, ∀ v ∈ D.arcs, v ∉ S → ¬ SegStep D u v ∧ ¬ SegStep D v u) :
    S ∈ (segmentPartition D).parts := by
  have heqv_mem : ∀ {x y}, Relation.EqvGen (SegStep D) x y → (x ∈ S ↔ y ∈ S) := fun h ↦ by
    induction h with
    | rel u v huv =>
      obtain ⟨hu, hv, _⟩ := (segStep_def D u v).mp huv
      exact ⟨fun huS ↦ by_contra fun hvS ↦ (hclosed u huS v hv hvS).1 huv,
        fun hvS ↦ by_contra fun huS ↦ (hclosed v hvS u hu huS).2 huv⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  refine (mem_segmentPartition_parts_iff_exists D S).mpr ⟨a₀, hsub ha₀, ?_⟩
  ext c; simp only [Finset.mem_filter, segSetoid_r_iff]
  exact ⟨fun hc ↦ ⟨hsub hc, hconn c hc⟩, fun ⟨_, hr⟩ ↦ (heqv_mem hr).mp ha₀⟩

private theorem mem_tauSegmentPartition_of_closed {n b : ℕ} {D : PartialMatching n b} {τ : ℕ}
    {S : Finset (Fin n × Fin n)} {a₀ : Fin n × Fin n} (ha₀ : a₀ ∈ S) (hsub : S ⊆ D.arcs)
    (hconn : ∀ c ∈ S, Relation.EqvGen (TauStep D τ) a₀ c)
    (hclosed : ∀ u ∈ S, ∀ v ∈ D.arcs, v ∉ S → ¬ TauStep D τ u v ∧ ¬ TauStep D τ v u) :
    S ∈ (tauSegmentPartition D τ).parts := by
  have heqv_mem : ∀ {x y}, Relation.EqvGen (TauStep D τ) x y → (x ∈ S ↔ y ∈ S) := fun h ↦ by
    induction h with
    | rel u v huv =>
      obtain ⟨hu, hv, _⟩ := (tauStep_def D τ u v).mp huv
      exact ⟨fun huS ↦ by_contra fun hvS ↦ (hclosed u huS v hv hvS).1 huv,
        fun hvS ↦ by_contra fun huS ↦ (hclosed v hvS u hu huS).2 huv⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  refine (mem_tauSegmentPartition_parts_iff_exists D τ S).mpr ⟨a₀, hsub ha₀, ?_⟩
  ext c; simp only [Finset.mem_filter, tauSetoid_r_iff]
  exact ⟨fun hc ↦ ⟨hsub hc, hconn c hc⟩, fun ⟨_, hr⟩ ↦ (heqv_mem hr).mp ha₀⟩

private theorem finpartition_parts_eq_three {α : Type*} [DecidableEq α] {A : Finset α}
    (F : Finpartition A) {S₀ S₁ S₂ : Finset α} (h₀ : S₀ ∈ F.parts) (h₁ : S₁ ∈ F.parts)
    (h₂ : S₂ ∈ F.parts) (hcov : ∀ c ∈ A, c ∈ S₀ ∨ c ∈ S₁ ∨ c ∈ S₂) :
    F.parts = {S₀, S₁, S₂} := by
  ext P; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hP ↦ ?_, fun h ↦ h.elim (· ▸ h₀) (·.elim (· ▸ h₁) (· ▸ h₂))⟩
  obtain ⟨c, hcP⟩ := Finset.nonempty_iff_ne_empty.mpr (F.ne_bot hP)
  exact (hcov c (F.le hP hcP)).elim (fun hc ↦ Or.inl (F.eq_of_mem_parts hP h₀ hcP hc))
    (·.elim (fun hc ↦ Or.inr (Or.inl (F.eq_of_mem_parts hP h₁ hcP hc)))
      (fun hc ↦ Or.inr (Or.inr (F.eq_of_mem_parts hP h₂ hcP hc))))

private theorem stemStep_tauStep {n b : ℕ} {D : PartialMatching n b} {τ : ℕ} (hτ : 1 ≤ τ)
    {u v : Fin n × Fin n} (h : StemStep D u v) : TauStep D τ u v := by
  have hseg := h.segStep
  obtain ⟨hu, hv, hlu, _, hunobs⟩ := (segStep_def D u v).mp hseg
  have hd : chordDist u v ≤ τ := by
    rw [chordDist_def]; have := h.2.2.1; have := h.2.2.2; simp only [Nat.dist]; omega
  exact (tauStep_def D τ u v).mpr ⟨hu, hv, hlu, Or.inl hseg.areNesting, hd, hunobs⟩

private theorem three_seg_parts {n b : ℕ} {D : PartialMatching n b}
    {S₀ S₁ S₂ : Finset (Fin n × Fin n)} {c₀ c₁ c₂ : Fin n × Fin n}
    (hc₀ : c₀ ∈ S₀) (hc₁ : c₁ ∈ S₁) (hc₂ : c₂ ∈ S₂)
    (hsub₀ : S₀ ⊆ D.arcs) (hsub₁ : S₁ ⊆ D.arcs) (hsub₂ : S₂ ⊆ D.arcs)
    (hcov : ∀ c ∈ D.arcs, c ∈ S₀ ∨ c ∈ S₁ ∨ c ∈ S₂)
    (hconn₀ : ∀ c ∈ S₀, Relation.EqvGen (SegStep D) c₀ c)
    (hconn₁ : ∀ c ∈ S₁, Relation.EqvGen (SegStep D) c₁ c)
    (hconn₂ : ∀ c ∈ S₂, Relation.EqvGen (SegStep D) c₂ c)
    (hn₀₁ : ∀ u ∈ S₀, ∀ v ∈ S₁, ¬ (u.1 < v.1 ∧ v.2 < u.2) ∧ ¬ (v.1 < u.1 ∧ u.2 < v.2))
    (hn₀₂ : ∀ u ∈ S₀, ∀ v ∈ S₂, ¬ (u.1 < v.1 ∧ v.2 < u.2) ∧ ¬ (v.1 < u.1 ∧ u.2 < v.2))
    (hn₁₂ : ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ (u.1 < v.1 ∧ v.2 < u.2) ∧ ¬ (v.1 < u.1 ∧ u.2 < v.2)) :
    S₀ ∈ (segmentPartition D).parts ∧ S₁ ∈ (segmentPartition D).parts ∧
      S₂ ∈ (segmentPartition D).parts ∧ (segmentPartition D).parts = {S₀, S₁, S₂} := by
  have ns {u v} (h : ¬ (u.1 < v.1 ∧ v.2 < u.2)) : ¬ SegStep D u v :=
    fun hs ↦ h ⟨((segStep_def D u v).mp hs).2.2.1, ((segStep_def D u v).mp hs).2.2.2.1⟩
  have h0 : S₀ ∈ (segmentPartition D).parts :=
    mem_segmentPartition_of_closed hc₀ hsub₀ hconn₀ fun u hu v hv hvS ↦
      ((hcov v hv).resolve_left hvS).elim
        (fun hv1 ↦ ⟨ns (hn₀₁ u hu v hv1).1, ns (hn₀₁ u hu v hv1).2⟩)
        (fun hv2 ↦ ⟨ns (hn₀₂ u hu v hv2).1, ns (hn₀₂ u hu v hv2).2⟩)
  have h1 : S₁ ∈ (segmentPartition D).parts :=
    mem_segmentPartition_of_closed hc₁ hsub₁ hconn₁ fun u hu v hv hvS ↦ by
      rcases hcov v hv with hv0 | hv1 | hv2
      · exact ⟨ns (hn₀₁ v hv0 u hu).2, ns (hn₀₁ v hv0 u hu).1⟩
      · exact (hvS hv1).elim
      · exact ⟨ns (hn₁₂ u hu v hv2).1, ns (hn₁₂ u hu v hv2).2⟩
  have h2 : S₂ ∈ (segmentPartition D).parts :=
    mem_segmentPartition_of_closed hc₂ hsub₂ hconn₂ fun u hu v hv hvS ↦ by
      rcases hcov v hv with hv0 | hv1 | hv2
      · exact ⟨ns (hn₀₂ v hv0 u hu).2, ns (hn₀₂ v hv0 u hu).1⟩
      · exact ⟨ns (hn₁₂ v hv1 u hu).2, ns (hn₁₂ v hv1 u hu).1⟩
      · exact (hvS hv2).elim
  exact ⟨h0, h1, h2, finpartition_parts_eq_three _ h0 h1 h2 hcov⟩

private theorem three_aug_parts {n b : ℕ} {D : PartialMatching n b}
    {S₁ S₂ : Finset (Fin n × Fin n)} {c₀ c₁ c₂ w₂ : Fin n × Fin n}
    (hc₀D : c₀ ∈ D.arcs) (hc₁ : c₁ ∈ S₁) (hc₂ : c₂ ∈ S₂) (hw₂ : w₂ ∈ S₂)
    (hsub₁ : S₁ ⊆ D.arcs) (hsub₂ : S₂ ⊆ D.arcs)
    (hcov : ∀ c ∈ D.arcs, c = c₀ ∨ c ∈ S₁ ∨ c ∈ S₂)
    (hconn₁ : ∀ c ∈ S₁, Relation.EqvGen (TauStep D n) c₁ c)
    (hconn₂ : ∀ c ∈ S₂, Relation.EqvGen (TauStep D n) c₂ c)
    (hobs₀₁ : ∀ v ∈ S₁, c₀.2 < w₂.1 ∧ w₂.1 < v.2)
    (hobs₁₂ : ∀ u ∈ S₁, ∀ v ∈ S₂, u.1 < c₀.2 ∧ c₀.2 < v.1)
    (hind₀₂ : ∀ v ∈ S₂, c₀.2 < v.1) :
    (augSegmentPartition D).parts = {{c₀}, S₁, S₂} := by
  have ho01 : ∀ v ∈ S₁, IsChordObstructed D c₀ v := fun v hv ↦ by
    obtain ⟨h1, h2⟩ := hobs₀₁ v hv
    exact (isChordObstructed_def D c₀ v).mpr ⟨w₂, hsub₂ hw₂,
      Or.inl ((mem_chordBetweenSet_iff c₀ v w₂.1).mpr
        (Or.inr (Set.uIoo_of_lt (h1.trans h2) ▸ ⟨h1, h2⟩)))⟩
  have ho12 : ∀ u ∈ S₁, ∀ v ∈ S₂, IsChordObstructed D u v := fun u hu v hv ↦ by
    obtain ⟨h1, h2⟩ := hobs₁₂ u hu v hv
    exact (isChordObstructed_def D u v).mpr ⟨c₀, hc₀D,
      Or.inr ((mem_chordBetweenSet_iff u v c₀.2).mpr
        (Or.inl (Set.uIoo_of_lt (h1.trans h2) ▸ ⟨h1, h2⟩)))⟩
  have hni02 : ∀ v ∈ S₂, ¬ (AreNesting c₀ v ∨ AreCrossing c₀ v) := fun v hv hrel ↦ by
    have hind : AreIndependent c₀ v := (areIndependent_def c₀ v).mpr
      (Or.inl ⟨left_lt_right_of_mem_arcs hc₀D, hind₀₂ v hv, left_lt_right_of_mem_arcs (hsub₂ hv)⟩)
    exact hrel.elim (fun hn ↦ not_areIndependent_of_areNesting hn hind)
      (fun hc ↦ not_areIndependent_of_areCrossing hc hind)
  have hcov' : ∀ c ∈ D.arcs, c ∈ ({c₀} : Finset _) ∨ c ∈ S₁ ∨ c ∈ S₂ :=
    fun c hc ↦ (hcov c hc).imp Finset.mem_singleton.mpr id
  have ha0 : ({c₀} : Finset _) ∈ (augSegmentPartition D).parts :=
    mem_tauSegmentPartition_of_closed (Finset.mem_singleton_self c₀)
      (Finset.singleton_subset_iff.mpr hc₀D)
      (fun c hc ↦ Finset.mem_singleton.mp hc ▸ Relation.EqvGen.refl (r := TauStep D n) c₀)
      fun u hu v hv hvS ↦ by
        rw [Finset.mem_singleton.mp hu]
        exact ((hcov' v hv).resolve_left hvS).elim
          (fun hv1 ↦ ⟨fun hs ↦ hs.2.2.2.2.2 (ho01 v hv1),
            fun hs ↦ hs.2.2.2.2.2 (ho01 v hv1).symm⟩)
          (fun hv2 ↦ ⟨fun hs ↦ hni02 v hv2 hs.2.2.2.1,
            fun hs ↦ hni02 v hv2 (hs.2.2.2.1.imp AreNesting.symm AreCrossing.symm)⟩)
  have ha1 : S₁ ∈ (augSegmentPartition D).parts :=
    mem_tauSegmentPartition_of_closed hc₁ hsub₁ hconn₁ fun u hu v hv hvS ↦ by
      rcases hcov v hv with rfl | hv1 | hv2
      · exact ⟨fun hs ↦ hs.2.2.2.2.2 (ho01 u hu).symm, fun hs ↦ hs.2.2.2.2.2 (ho01 u hu)⟩
      · exact (hvS hv1).elim
      · exact ⟨fun hs ↦ hs.2.2.2.2.2 (ho12 u hu v hv2),
          fun hs ↦ hs.2.2.2.2.2 (ho12 u hu v hv2).symm⟩
  have ha2 : S₂ ∈ (augSegmentPartition D).parts :=
    mem_tauSegmentPartition_of_closed hc₂ hsub₂ hconn₂ fun u hu v hv hvS ↦ by
      rcases hcov v hv with rfl | hv1 | hv2
      · exact ⟨fun hs ↦ hni02 u hu (hs.2.2.2.1.imp AreNesting.symm AreCrossing.symm),
          fun hs ↦ hni02 u hu hs.2.2.2.1⟩
      · exact ⟨fun hs ↦ hs.2.2.2.2.2 (ho12 v hv1 u hu).symm,
          fun hs ↦ hs.2.2.2.2.2 (ho12 v hv1 u hu)⟩
      · exact (hvS hv2).elim
  exact finpartition_parts_eq_three _ ha0 ha1 ha2 hcov'

/-- Helper transporting adjacency along a canonical `Fin 3`-valued map for 3-segment graphs. -/
theorem segPathThree_map_rel {n b : ℕ} {D : PartialMatching n b}
    {S₀ S₁ S₂ : Finset (Fin n × Fin n)} {c₀ c₁ c₂ : Fin n × Fin n}
    (hparts : (segmentPartition D).parts = {S₀, S₁, S₂})
    (hc₀ : c₀ ∈ S₀) (hc₁ : c₁ ∈ S₁) (hc₂ : c₂ ∈ S₂)
    (hc₀_not₁ : c₀ ∉ S₁) (hc₀_not₂ : c₀ ∉ S₂) (hc₁_not₂ : c₁ ∉ S₂)
    (hcr₀₁ : AreCrossing c₀ c₁) (hcr₁₂ : AreCrossing c₁ c₂)
    (hnocr₀₂ : ∀ u ∈ S₀, ∀ v ∈ S₂, ¬ AreCrossing u v)
    (a b : (segmentPartition D).parts) :
    pathThreeGraph.Adj (if c₀ ∈ a.1 then 0 else if c₁ ∈ a.1 then 1 else 2)
      (if c₀ ∈ b.1 then 0 else if c₁ ∈ b.1 then 1 else 2) ↔
      (segmentGraph D).Adj a b := by
  rcases a with ⟨Sa, ha⟩; rcases b with ⟨Sb, hb⟩
  have ha3 : Sa = S₀ ∨ Sa = S₁ ∨ Sa = S₂ := by simpa [hparts] using ha
  have hb3 : Sb = S₀ ∨ Sb = S₁ ∨ Sb = S₂ := by simpa [hparts] using hb
  have h01_ne : S₀ ≠ S₁ := fun h ↦ hc₀_not₁ (h ▸ hc₀)
  have h12_ne : S₁ ≠ S₂ := fun h ↦ hc₁_not₂ (h ▸ hc₁)
  simp only [segmentGraph_adj, ne_eq, Subtype.mk.injEq]
  rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl
  · simp [hc₀]
  · simp only [hc₀, hc₀_not₁, hc₁, ↓reduceIte]
    exact ⟨fun _ ↦ ⟨h01_ne, c₀, hc₀, c₁, hc₁, hcr₀₁⟩, fun _ ↦ by decide⟩
  · simp only [hc₀, hc₀_not₂, hc₁_not₂, ↓reduceIte]
    exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, u, hu, v, hv, hcr⟩ ↦ (hnocr₀₂ u hu v hv hcr).elim⟩
  · simp only [hc₀_not₁, hc₁, hc₀, ↓reduceIte]
    exact ⟨fun _ ↦ ⟨h01_ne.symm, c₁, hc₁, c₀, hc₀, hcr₀₁.symm⟩, fun _ ↦ by decide⟩
  · simp [hc₀_not₁, hc₁]
  · simp only [hc₀_not₁, hc₁, hc₀_not₂, hc₁_not₂, ↓reduceIte]
    exact ⟨fun _ ↦ ⟨h12_ne, c₁, hc₁, c₂, hc₂, hcr₁₂⟩, fun _ ↦ by decide⟩
  · simp only [hc₀_not₂, hc₁_not₂, hc₀, ↓reduceIte]
    exact ⟨fun h ↦ absurd h (by decide),
      fun ⟨_, u, hu, v, hv, hcr⟩ ↦ (hnocr₀₂ v hv u hu hcr.symm).elim⟩
  · simp only [hc₀_not₂, hc₁_not₂, hc₀_not₁, hc₁, ↓reduceIte]
    exact ⟨fun _ ↦ ⟨h12_ne.symm, c₂, hc₂, c₁, hc₁, hcr₁₂.symm⟩, fun _ ↦ by decide⟩
  · simp [hc₀_not₂, hc₁_not₂]

private theorem isVertexCover_map_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (C : Finset V₁) :
    G₂.IsVertexCover ((C.map e.toEquiv.toEmbedding : Finset V₂) : Set V₂) ↔
      G₁.IsVertexCover (C : Set V₁) := by
  refine ⟨fun hvc u v huv ↦ ?_, fun hvc x y hxy ↦ ?_⟩
  · rcases hvc (e.map_rel_iff.mpr huv) with hu | hv
    · obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp hu; exact Or.inl (e.injective haeq ▸ ha)
    · obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp hv; exact Or.inr (e.injective haeq ▸ ha)
  · have hxy' : G₁.Adj (e.symm x) (e.symm y) := by simpa using e.symm.map_rel_iff.mpr hxy
    exact (hvc hxy').imp (fun hx ↦ Finset.mem_map.mpr ⟨e.symm x, hx, e.apply_symm_apply x⟩)
      (fun hy ↦ Finset.mem_map.mpr ⟨e.symm y, hy, e.apply_symm_apply y⟩)

private theorem vertexSetWeight_map_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {w₁ : V₁ → ℕ} {w₂ : V₂ → ℕ} (hw : ∀ x, w₁ x = w₂ (e x)) (C : Finset V₁) :
    vertexSetWeight w₂ (C.map e.toEquiv.toEmbedding) = vertexSetWeight w₁ C := by
  rw [vertexSetWeight_def, vertexSetWeight_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun x _ ↦ (hw x).symm

private theorem iso_minWeight_and_card_of_witness {V : Type*} [Fintype V]
    {G : SimpleGraph V} (e : G ≃g pathThreeGraph) {w : V → ℕ} {w' : Fin 3 → ℕ}
    (hw : ∀ x, w x = w' (e x)) (C₀ : Finset (Fin 3)) (W₀ k : ℕ)
    (hvc₀ : pathThreeGraph.IsVertexCover (C₀ : Set (Fin 3)))
    (hw₀ : vertexSetWeight w' C₀ = W₀) (hk₀ : C₀.card = k)
    (hlb_w : ∀ C' : Finset (Fin 3), pathThreeGraph.IsVertexCover (C' : Set (Fin 3)) →
      W₀ ≤ vertexSetWeight w' C')
    (hlb_c : ∀ C' : Finset (Fin 3), pathThreeGraph.IsVertexCover (C' : Set (Fin 3)) →
      vertexSetWeight w' C' = W₀ → k ≤ C'.card) :
    minVertexCoverWeight G w = W₀ ∧ minCardMinWeightVertexCoverNum G w = k := by
  let C₁ := C₀.map e.symm.toEquiv.toEmbedding
  have hsymm_w : ∀ y, w' y = w (e.symm y) := fun y ↦ by simpa using (hw (e.symm y)).symm
  have hvc₁ := (isVertexCover_map_iso e.symm C₀).mpr hvc₀
  have hw₁ := (vertexSetWeight_map_iso e.symm hsymm_w C₀).trans hw₀
  have hlb₁_w : ∀ C : Finset V, G.IsVertexCover (C : Set V) → W₀ ≤ vertexSetWeight w C :=
    fun C hC ↦ (hlb_w _ ((isVertexCover_map_iso e C).mpr hC)).trans_eq
      (vertexSetWeight_map_iso e hw C)
  refine ⟨minVertexCoverWeight_eq_of_witness G w C₁ W₀ hvc₁ hw₁ hlb₁_w,
    minCardMinWeightVertexCoverNum_eq_of_witness G w C₁ W₀ k hvc₁ hw₁
      ((Finset.card_map _).trans hk₀) hlb₁_w fun C hC hCw ↦ ?_⟩
  rw [← Finset.card_map e.toEquiv.toEmbedding]
  exact hlb_c _ ((isVertexCover_map_iso e C).mpr hC)
    ((vertexSetWeight_map_iso e hw C).trans hCw)

private theorem vertexCoverNum_aug_eq_seg {n b : ℕ} {D : PartialMatching n b}
    (heq : (augSegmentPartition D).parts = (segmentPartition D).parts) :
    (augSegmentGraph D).vertexCoverNum = (segmentGraph D).vertexCoverNum := by
  let iso : augSegmentGraph D ≃g segmentGraph D :=
    { toFun := fun S ↦ ⟨S.1, heq ▸ S.2⟩
      invFun := fun S ↦ ⟨S.1, heq.symm ▸ S.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        rw [segmentGraph_adj, augSegmentGraph_adj]
        exact and_congr_left fun _ ↦ not_congr
          ⟨fun h ↦ Subtype.ext (congrArg (fun S : (segmentPartition D).parts ↦ S.1) h),
           fun h ↦ h ▸ rfl⟩ }
  exact SimpleGraph.vertexCoverNum_congr iso

end PathThreeAndHelpers

/-! ### Crossing and nesting gallery and double-line genus calculation -/

section CrossingNestingGallery

/-- Six-endpoint linear chord diagram with chords `{(0, 5), (1, 4), (2, 3)}` forming a
$3$-nesting. -/
def fig1ThreeNestingDiagram : PartialMatching 6 3 :=
  let f : Fin 6 → Fin 6 := fun x ↦
    match x.1 with
    | 0 => 5 | 5 => 0 | 1 => 4 | 4 => 1 | 2 => 3 | 3 => 2 | _ => x
  ⟨⟨f, f, fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩,
    fun x ↦ by fin_cases x <;> rfl, by decide⟩

/-- The chord set of `fig1ThreeNestingDiagram` is `{(0, 5), (1, 4), (2, 3)}`. -/
theorem fig1ThreeNestingDiagram_arcs :
    fig1ThreeNestingDiagram.arcs = {(0, 5), (1, 4), (2, 3)} := by
  ext ⟨u, v⟩; rw [mem_arcs_iff_lt_val]; fin_cases u <;> fin_cases v <;> decide

/-- The chord set of `fig1ThreeNestingDiagram` forms a $3$-nesting. -/
theorem isKNesting_three_fig1ThreeNestingDiagram :
    IsKNesting 3 fig1ThreeNestingDiagram.arcs := by
  rw [fig1ThreeNestingDiagram_arcs]; decide

/-- `fig1ThreeNestingDiagram` is crossingless. -/
theorem isCrossingless_fig1ThreeNestingDiagram :
    IsCrossingless fig1ThreeNestingDiagram := by
  rw [isCrossingless_iff_no_crossing, fig1ThreeNestingDiagram_arcs]; decide

/-- `fig1ThreeNestingDiagram` has a single segment containing all three chords (weight `3`). -/
theorem segmentPartition_parts_fig1ThreeNestingDiagram :
    (segmentPartition fig1ThreeNestingDiagram).parts = {fig1ThreeNestingDiagram.arcs} := by
  have hs01 : StemStep fig1ThreeNestingDiagram (0, 5) (1, 4) :=
    ⟨by rw [fig1ThreeNestingDiagram_arcs]; decide,
      by rw [fig1ThreeNestingDiagram_arcs]; decide, rfl, rfl⟩
  have hs12 : StemStep fig1ThreeNestingDiagram (1, 4) (2, 3) :=
    ⟨by rw [fig1ThreeNestingDiagram_arcs]; decide,
      by rw [fig1ThreeNestingDiagram_arcs]; decide, rfl, rfl⟩
  have hmem : fig1ThreeNestingDiagram.arcs ∈
      (segmentPartition fig1ThreeNestingDiagram).parts :=
    mem_segmentPartition_of_closed (a₀ := (0, 5))
      (by rw [fig1ThreeNestingDiagram_arcs]; decide) Subset.rfl
      (fun c hc ↦ by
        rw [fig1ThreeNestingDiagram_arcs] at hc
        rcases Finset.mem_insert.mp hc with rfl | hc; · exact Relation.EqvGen.refl _
        rcases Finset.mem_insert.mp hc with rfl | hc; · exact Relation.EqvGen.rel _ _ hs01.segStep
        rcases Finset.mem_singleton.mp hc with rfl
        exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ hs01.segStep) (Relation.EqvGen.rel _ _ hs12.segStep))
      (fun _ _ _ hv hnot ↦ (hnot hv).elim)
  ext P; simp only [Finset.mem_singleton]
  refine ⟨fun hP ↦ ?_, fun h ↦ h ▸ hmem⟩
  obtain ⟨c, hcP⟩ := nonempty_of_mem_segmentPartition hP
  exact (segmentPartition fig1ThreeNestingDiagram).eq_of_mem_parts hP hmem hcP
    (((segmentPartition fig1ThreeNestingDiagram).le hP) hcP)

/-- The chord set of `k3ChordDiagram` is `{(0, 3), (1, 4), (2, 5)}`. -/
theorem k3ChordDiagram_arcs : k3ChordDiagram.arcs = {(0, 3), (1, 4), (2, 5)} := by
  ext ⟨u, v⟩; rw [mem_arcs_iff_lt_val]; fin_cases u <;> fin_cases v <;> decide

/-- The chord set of `k3ChordDiagram` forms a $3$-crossing. -/
theorem isKCrossing_three_k3ChordDiagram : IsKCrossing 3 k3ChordDiagram.arcs := by
  rw [k3ChordDiagram_arcs]; decide

/-- Under the segment graph method, the $3$-crossing diagram `k3ChordDiagram` has `2` pseudoknots,
attaining equality in `r_sub_one_le_numPseudoknotsSeg_of_isKCrossing` at `r = 3`. -/
theorem numPseudoknotsSeg_k3ChordDiagram : numPseudoknotsSeg k3ChordDiagram = 2 := by
  obtain ⟨h0, h1, h2, hparts⟩ := three_seg_parts (D := k3ChordDiagram)
    (S₀ := {(0, 3)}) (S₁ := {(1, 4)}) (S₂ := {(2, 5)})
    (Finset.mem_singleton_self _) (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
    (by rw [k3ChordDiagram_arcs]; decide) (by rw [k3ChordDiagram_arcs]; decide)
    (by rw [k3ChordDiagram_arcs]; decide) (by rw [k3ChordDiagram_arcs]; decide)
    (fun c hc ↦ Finset.mem_singleton.mp hc ▸ Relation.EqvGen.refl _)
    (fun c hc ↦ Finset.mem_singleton.mp hc ▸ Relation.EqvGen.refl _)
    (fun c hc ↦ Finset.mem_singleton.mp hc ▸ Relation.EqvGen.refl _)
    (by decide) (by decide) (by decide)
  let v₀ : (segmentPartition k3ChordDiagram).parts := ⟨{(0, 3)}, h0⟩
  let v₁ : (segmentPartition k3ChordDiagram).parts := ⟨{(1, 4)}, h1⟩
  let v₂ : (segmentPartition k3ChordDiagram).parts := ⟨{(2, 5)}, h2⟩
  have hv01 : v₀ ≠ v₁ := fun h ↦ (by decide : ({(0, 3)} : Finset (Fin 6 × Fin 6)) ≠ {(1, 4)})
    (congrArg Subtype.val h)
  have hadj01 : (segmentGraph k3ChordDiagram).Adj v₀ v₁ :=
    ⟨hv01, (0, 3), Finset.mem_singleton_self _, (1, 4), Finset.mem_singleton_self _, by decide⟩
  have hadj02 : (segmentGraph k3ChordDiagram).Adj v₀ v₂ :=
    ⟨fun h ↦ (by decide : ({(0, 3)} : Finset (Fin 6 × Fin 6)) ≠ {(2, 5)})
      (congrArg Subtype.val h), (0, 3), Finset.mem_singleton_self _,
      (2, 5), Finset.mem_singleton_self _, by decide⟩
  have hadj12 : (segmentGraph k3ChordDiagram).Adj v₁ v₂ :=
    ⟨fun h ↦ (by decide : ({(1, 4)} : Finset (Fin 6 × Fin 6)) ≠ {(2, 5)})
      (congrArg Subtype.val h), (1, 4), Finset.mem_singleton_self _,
      (2, 5), Finset.mem_singleton_self _, by decide⟩
  have hvc01 : (segmentGraph k3ChordDiagram).IsVertexCover (({v₀, v₁} : Finset _) : Set _) := by
    rintro ⟨sa, ha⟩ ⟨sb, hb⟩ hab
    have ha3 : sa = {(0, 3)} ∨ sa = {(1, 4)} ∨ sa = {(2, 5)} := by simpa [hparts] using ha
    have hb3 : sb = {(0, 3)} ∨ sb = {(1, 4)} ∨ sb = {(2, 5)} := by simpa [hparts] using hb
    rcases ha3 with rfl | rfl | rfl
    · exact Or.inl (Finset.mem_insert_self _ _)
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · rcases hb3 with rfl | rfl | rfl
      · exact Or.inr (Finset.mem_insert_self _ _)
      · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact absurd rfl ((segmentGraph k3ChordDiagram).ne_of_adj hab)
  have hlb_card : ∀ C : Finset (segmentPartition k3ChordDiagram).parts,
      (segmentGraph k3ChordDiagram).IsVertexCover (C : Set _) → 2 ≤ C.card := fun C hC ↦ by
    rcases hC hadj01 with h0C | h1C
    · exact (hC hadj12).elim (fun h1C ↦ Finset.one_lt_card.mpr ⟨v₀, h0C, v₁, h1C, hv01⟩)
        (fun h2C ↦ Finset.one_lt_card.mpr ⟨v₀, h0C, v₂, h2C, hadj02.ne⟩)
    · exact (hC hadj02).elim (fun h0C ↦ Finset.one_lt_card.mpr ⟨v₀, h0C, v₁, h1C, hv01⟩)
        (fun h2C ↦ Finset.one_lt_card.mpr ⟨v₁, h1C, v₂, h2C, hadj12.ne⟩)
  have hlb_wt : ∀ C : Finset (segmentPartition k3ChordDiagram).parts,
      (segmentGraph k3ChordDiagram).IsVertexCover (C : Set _) →
      2 ≤ vertexSetWeight segmentWeight C := fun C hC ↦
    (hlb_card C hC).trans (by
      simpa [vertexSetWeight_def] using
        Finset.sum_le_sum fun x (_ : x ∈ C) ↦ one_le_segmentWeight x)
  exact minCardMinWeightVertexCoverNum_eq_of_witness (segmentGraph k3ChordDiagram) segmentWeight
    {v₀, v₁} 2 2 hvc01 (by rw [vertexSetWeight_def, Finset.sum_pair hv01]; rfl)
    (Finset.card_pair hv01) hlb_wt (fun C hC _ ↦ hlb_card C hC)

/-- Six-endpoint linear chord diagram with chords `{(0, 2), (1, 4), (3, 5)}`, containing two
$2$-crossings and having intersection graph isomorphic to $P_3$ and genus `1`. -/
def genusCalcDiagram : PartialMatching 6 3 :=
  let f : Fin 6 → Fin 6 := fun x ↦
    match x.1 with
    | 0 => 2 | 2 => 0 | 1 => 4 | 4 => 1 | 3 => 5 | 5 => 3 | _ => x
  ⟨⟨f, f, fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩,
    fun x ↦ by fin_cases x <;> rfl, by decide⟩

/-- The chord set of `genusCalcDiagram` is `{(0, 2), (1, 4), (3, 5)}`. -/
theorem genusCalcDiagram_arcs : genusCalcDiagram.arcs = {(0, 2), (1, 4), (3, 5)} := by
  ext ⟨u, v⟩; rw [mem_arcs_iff_lt_val]; fin_cases u <;> fin_cases v <;> decide

/-- The left pair `{(0, 2), (1, 4)}` in `genusCalcDiagram` forms a $2$-crossing. -/
theorem isKCrossing_two_left_genusCalcDiagram :
    IsKCrossing 2 ({(0, 2), (1, 4)} : Finset (Fin 6 × Fin 6)) := by decide

/-- The right pair `{(1, 4), (3, 5)}` in `genusCalcDiagram` forms a $2$-crossing. -/
theorem isKCrossing_two_right_genusCalcDiagram :
    IsKCrossing 2 ({(1, 4), (3, 5)} : Finset (Fin 6 × Fin 6)) := by decide

/-- The outer chords `(0, 2)` and `(3, 5)` of `genusCalcDiagram` are independent. -/
theorem areIndependent_outer_genusCalcDiagram :
    AreIndependent ((0 : Fin 6), (2 : Fin 6)) (3, 5) := by decide

/-- `genusCalcDiagram.arcs` is not a $3$-crossing because `(0, 2)` and `(3, 5)` are independent. -/
theorem not_isKCrossing_three_genusCalcDiagram : ¬ IsKCrossing 3 genusCalcDiagram.arcs := by
  rw [genusCalcDiagram_arcs]; decide

/-- Graph isomorphism between `intersectionGraph genusCalcDiagram` and `pathThreeGraph`. -/
def genusCalcGraphIso : intersectionGraph genusCalcDiagram ≃g pathThreeGraph where
  toFun c := if c.1 = (0, 2) then 0 else if c.1 = (1, 4) then 1 else 2
  invFun i := match i with
    | 0 => ⟨(0, 2), by rw [genusCalcDiagram_arcs]; decide⟩
    | 1 => ⟨(1, 4), by rw [genusCalcDiagram_arcs]; decide⟩
    | 2 => ⟨(3, 5), by rw [genusCalcDiagram_arcs]; decide⟩
  left_inv := by
    rintro ⟨c, hc⟩
    have hc3 : c = (0, 2) ∨ c = (1, 4) ∨ c = (3, 5) := by simpa [genusCalcDiagram_arcs] using hc
    rcases hc3 with rfl | rfl | rfl <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨ca, ha⟩; rcases b with ⟨cb, hb⟩
    have ha3 : ca = (0, 2) ∨ ca = (1, 4) ∨ ca = (3, 5) := by simpa [genusCalcDiagram_arcs] using ha
    have hb3 : cb = (0, 2) ∨ cb = (1, 4) ∨ cb = (3, 5) := by simpa [genusCalcDiagram_arcs] using hb
    simp only [Equiv.coe_fn_mk, pathThreeGraph_adj, intersectionGraph_adj]
    rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl <;>
      · revert ha hb; decide

/-- The intersection graph of `genusCalcDiagram` is acyclic. -/
theorem isAcyclic_intersectionGraph_genusCalcDiagram :
    (intersectionGraph genusCalcDiagram).IsAcyclic :=
  fun _ c hc ↦ isAcyclic_pathThreeGraph (c.map genusCalcGraphIso.toHom)
    (hc.map genusCalcGraphIso.injective)

/-- The vertex cover number of `intersectionGraph genusCalcDiagram` is `1`. -/
theorem vertexCoverNum_intersectionGraph_genusCalcDiagram :
    (intersectionGraph genusCalcDiagram).vertexCoverNum.toNat = 1 := by
  rw [SimpleGraph.vertexCoverNum_congr genusCalcGraphIso, vertexCoverNum_pathThreeGraph]

/-- The genus of `genusCalcDiagram` is `1`. -/
theorem genus_genusCalcDiagram : genus genusCalcDiagram = 1 := by
  rw [genus_eq_vertexCoverNum_of_isAcyclic genusCalcDiagram
    isAcyclic_intersectionGraph_genusCalcDiagram,
    vertexCoverNum_intersectionGraph_genusCalcDiagram]

/-- The double-line boundary permutation `finRotate 6 * genusCalcDiagram.val` has `2` orbits
(one closed backbone strand plus $L = 1$ internal closed loop, matching $(P - L)/2 = (3 - 1)/2 =
1$). -/
theorem orbitCount_finRotate_mul_genusCalcDiagram :
    TauCeti.orbitCount (finRotate 6 * genusCalcDiagram.val) = 2 := by
  set σ : Equiv.Perm (Fin 6) := finRotate 6 * genusCalcDiagram.val
  let tag : Fin 6 → Fin 2 := fun x ↦ if x = 0 ∨ x = 3 then 0 else 1
  have hstep : ∀ x : Fin 6, tag (σ x) = tag x := fun x ↦ by fin_cases x <;> rfl
  have hzpow : ∀ (k : ℤ) (x : Fin 6), tag ((σ ^ k) x) = tag x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hstep, ih]
    | pred n ih =>
      intro x
      have hinv : ∀ y : Fin 6, tag (σ⁻¹ y) = tag y := fun y ↦ by simpa using (hstep (σ⁻¹ y)).symm
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply, hinv, ih]
  have hsc_iff : ∀ x y : Fin 6, σ.SameCycle x y ↔ tag x = tag y := fun x y ↦ by
    refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (hzpow k x).symm, fun hxy ↦ ?_⟩
    have h0 : ∀ z : Fin 6, tag z = 0 → σ.SameCycle 0 z := fun z hz ↦ by
      fin_cases z
      · exact Equiv.Perm.SameCycle.refl σ 0
      · simp [tag] at hz
      · simp [tag] at hz
      · exact ⟨1, by decide⟩
      · simp [tag] at hz
      · simp [tag] at hz
    have h1 : ∀ z : Fin 6, tag z = 1 → σ.SameCycle 1 z := fun z hz ↦ by
      fin_cases z
      · simp [tag] at hz
      · exact Equiv.Perm.SameCycle.refl σ 1
      · exact ⟨3, by decide⟩
      · simp [tag] at hz
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
    rcases tx : tag x with ⟨v, hv⟩
    have htx : tag x = 0 ∨ tag x = 1 := by
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · exact Or.inl (Fin.ext (by simp [tx]))
      · exact Or.inr (Fin.ext (by simp [tx]))
    rcases htx with hx0 | hx1
    · exact (h0 x hx0).symm.trans (h0 y (hxy.symm.trans hx0))
    · exact (h1 x hx1).symm.trans (h1 y (hxy.symm.trans hx1))
  rw [orbitCount_def]
  refine (Nat.card_congr ⟨Quotient.lift tag fun x y hxy ↦ (hsc_iff x y).mp hxy,
    fun i ↦ if i = 0 then Quotient.mk _ 0 else Quotient.mk _ 1, ?_, ?_⟩).trans (by simp)
  · intro q; refine Quotient.inductionOn q fun x ↦ ?_
    dsimp only [Quotient.lift_mk]; split_ifs with h
    · exact Quotient.sound ((hsc_iff 0 x).mpr h.symm)
    · have hx1 : tag x = 1 := Fin.ext (by have := (tag x).isLt; have := Fin.val_ne_of_ne h; omega)
      exact Quotient.sound ((hsc_iff 1 x).mpr hx1.symm)
  · intro i; fin_cases i <;> rfl

/-- Six-endpoint linear chord diagram with chords `{(0, 4), (1, 3), (2, 5)}`, containing one
$2$-nesting and two $2$-crossings. -/
def fig1MixedDiagram : PartialMatching 6 3 :=
  let f : Fin 6 → Fin 6 := fun x ↦
    match x.1 with
    | 0 => 4 | 4 => 0 | 1 => 3 | 3 => 1 | 2 => 5 | 5 => 2 | _ => x
  ⟨⟨f, f, fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩,
    fun x ↦ by fin_cases x <;> rfl, by decide⟩

/-- The chord set of `fig1MixedDiagram` is `{(0, 4), (1, 3), (2, 5)}`. -/
theorem fig1MixedDiagram_arcs : fig1MixedDiagram.arcs = {(0, 4), (1, 3), (2, 5)} := by
  ext ⟨u, v⟩; rw [mem_arcs_iff_lt_val]; fin_cases u <;> fin_cases v <;> decide

/-- Chords `(0, 4)` and `(1, 3)` of `fig1MixedDiagram` form a $2$-nesting. -/
theorem isKNesting_two_fig1MixedDiagram :
    IsKNesting 2 ({(0, 4), (1, 3)} : Finset (Fin 6 × Fin 6)) := by decide

/-- Chords `(0, 4)` and `(2, 5)` of `fig1MixedDiagram` form a $2$-crossing. -/
theorem isKCrossing_two_outer_fig1MixedDiagram :
    IsKCrossing 2 ({(0, 4), (2, 5)} : Finset (Fin 6 × Fin 6)) := by decide

/-- Chords `(1, 3)` and `(2, 5)` of `fig1MixedDiagram` form a $2$-crossing. -/
theorem isKCrossing_two_inner_fig1MixedDiagram :
    IsKCrossing 2 ({(1, 3), (2, 5)} : Finset (Fin 6 × Fin 6)) := by decide

end CrossingNestingGallery

/-! ### Empty multiloop and crossingless motif witnesses -/

section EmptyMultiloopWitness

/-- Crossingless 8-base, 3-chord secondary structure `{(0, 7), (1, 3), (4, 6)}` with unpaired
hairpin bases `2` and `5` and a zero-length (empty) multiloop inside `(0, 7)`. -/
def emptyMultiloopDiagram : PartialMatching 8 3 :=
  let f : Fin 8 → Fin 8 := fun x ↦
    match x.1 with
    | 0 => 7 | 7 => 0 | 1 => 3 | 3 => 1 | 4 => 6 | 6 => 4 | _ => x
  ⟨⟨f, f, fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩,
    fun x ↦ by fin_cases x <;> rfl, by decide⟩

/-- The chord set of `emptyMultiloopDiagram` is `{(0, 7), (1, 3), (4, 6)}`. -/
theorem emptyMultiloopDiagram_arcs :
    emptyMultiloopDiagram.arcs = {(0, 7), (1, 3), (4, 6)} := by
  ext ⟨u, v⟩; rw [mem_arcs_iff_lt_val]; fin_cases u <;> fin_cases v <;> decide

/-- `emptyMultiloopDiagram` is crossingless. -/
theorem isCrossingless_emptyMultiloopDiagram : IsCrossingless emptyMultiloopDiagram := by
  rw [isCrossingless_iff_no_crossing, emptyMultiloopDiagram_arcs]; decide

private theorem segmentPartition_parts_emptyMultiloopDiagram :
    (segmentPartition emptyMultiloopDiagram).parts = {{(0, 7)}, {(1, 3)}, {(4, 6)}} := by
  have hno_step : ∀ u ∈ emptyMultiloopDiagram.arcs, ∀ v ∈ emptyMultiloopDiagram.arcs,
      ¬ SegStep emptyMultiloopDiagram u v := by
    intro u hu v hv hstep
    obtain ⟨_, _, hlu, hrv, hunobs⟩ := (segStep_def _ u v).mp hstep
    have hu3 : u = (0, 7) ∨ u = (1, 3) ∨ u = (4, 6) := by
      simpa [emptyMultiloopDiagram_arcs] using hu
    have hv3 : v = (0, 7) ∨ v = (1, 3) ∨ v = (4, 6) := by
      simpa [emptyMultiloopDiagram_arcs] using hv
    rcases hu3 with rfl | rfl | rfl <;> rcases hv3 with rfl | rfl | rfl
    · exact lt_irrefl _ hlu
    · exact hunobs ((isChordObstructed_def _ (0, 7) (1, 3)).mpr
        ⟨(4, 6), by rw [emptyMultiloopDiagram_arcs]; decide,
          Or.inl ((mem_chordBetweenSet_iff _ _ 4).mpr (Or.inr (by simp [Set.uIoo])))⟩)
    · exact hunobs ((isChordObstructed_def _ (0, 7) (4, 6)).mpr
        ⟨(1, 3), by rw [emptyMultiloopDiagram_arcs]; decide,
          Or.inl ((mem_chordBetweenSet_iff _ _ 1).mpr (Or.inl (by simp [Set.uIoo])))⟩)
    · exact absurd hlu (by decide)
    · exact lt_irrefl _ hlu
    · exact absurd hrv (by decide)
    · exact absurd hlu (by decide)
    · exact absurd hlu (by decide)
    · exact lt_irrefl _ hlu
  have hmk : ∀ c ∈ emptyMultiloopDiagram.arcs,
      ({c} : Finset (Fin 8 × Fin 8)) ∈ (segmentPartition emptyMultiloopDiagram).parts :=
    fun c hc ↦ mem_segmentPartition_of_closed (Finset.mem_singleton_self c)
      (Finset.singleton_subset_iff.mpr hc)
      (fun x hx ↦ Finset.mem_singleton.mp hx ▸ Relation.EqvGen.refl _)
      (fun u hu v hv _ ↦ ⟨hno_step u (Finset.mem_singleton.mp hu ▸ hc) v hv,
        hno_step v hv u (Finset.mem_singleton.mp hu ▸ hc)⟩)
  exact finpartition_parts_eq_three _
    (hmk (0, 7) (by rw [emptyMultiloopDiagram_arcs]; decide))
    (hmk (1, 3) (by rw [emptyMultiloopDiagram_arcs]; decide))
    (hmk (4, 6) (by rw [emptyMultiloopDiagram_arcs]; decide))
    (by rw [emptyMultiloopDiagram_arcs]; decide)

/-- The outer chord `{(0, 7)}` forms a segment of `emptyMultiloopDiagram`. -/
theorem mem_segmentPartition_outer_emptyMultiloopDiagram :
    ({(0, 7)} : Finset (Fin 8 × Fin 8)) ∈ (segmentPartition emptyMultiloopDiagram).parts := by
  rw [segmentPartition_parts_emptyMultiloopDiagram]; decide

/-- The outer segment `{(0, 7)}` of `emptyMultiloopDiagram` encloses at least two child segments. -/
theorem two_le_card_childSegments_emptyMultiloopDiagram :
    2 ≤ (childSegments emptyMultiloopDiagram {(0, 7)}).card :=
  Finset.one_lt_card.mpr ⟨{(1, 3)},
    by rw [mem_childSegments_iff, segmentPartition_parts_emptyMultiloopDiagram]; decide,
    {(4, 6)},
    by rw [mem_childSegments_iff, segmentPartition_parts_emptyMultiloopDiagram]; decide,
    by decide⟩

/-- The multiloop base set of `{(0, 7)}` in `emptyMultiloopDiagram` is empty. -/
theorem multiloopBases_outer_emptyMultiloopDiagram :
    multiloopBases emptyMultiloopDiagram {(0, 7)} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hunp, _, hno⟩ := (mem_multiloopBases_iff _ _ x).mp hx
  have hx25 : x = 2 ∨ x = 5 := by fin_cases x <;> revert hunp <;> decide
  rcases hx25 with rfl | rfl
  · exact hno {(1, 3)}
      (by rw [mem_childSegments_iff, segmentPartition_parts_emptyMultiloopDiagram]; decide)
      ⟨(1, 3), Finset.mem_singleton_self _, by decide⟩
  · exact hno {(4, 6)}
      (by rw [mem_childSegments_iff, segmentPartition_parts_emptyMultiloopDiagram]; decide)
      ⟨(4, 6), Finset.mem_singleton_self _, by decide⟩

/-- Base `2` in `emptyMultiloopDiagram` is a hairpin loop base. -/
theorem isHairpinBase_two_emptyMultiloopDiagram : IsHairpinBase emptyMultiloopDiagram 2 := by
  refine ⟨rfl, {(1, 3)}, by rw [segmentPartition_parts_emptyMultiloopDiagram]; decide, by decide,
    fun S' hS' ↦ ?_⟩
  rw [segmentPartition_parts_emptyMultiloopDiagram] at hS'
  rcases Finset.mem_insert.mp hS' with rfl | hS'
  · decide
  · rcases Finset.mem_insert.mp hS' with rfl | hS'
    · decide
    · rw [Finset.mem_singleton.mp hS']; decide

/-- Base `5` in `emptyMultiloopDiagram` is a hairpin loop base. -/
theorem isHairpinBase_five_emptyMultiloopDiagram : IsHairpinBase emptyMultiloopDiagram 5 := by
  refine ⟨rfl, {(4, 6)}, by rw [segmentPartition_parts_emptyMultiloopDiagram]; decide, by decide,
    fun S' hS' ↦ ?_⟩
  rw [segmentPartition_parts_emptyMultiloopDiagram] at hS'
  rcases Finset.mem_insert.mp hS' with rfl | hS'
  · decide
  · rcases Finset.mem_insert.mp hS' with rfl | hS'
    · decide
    · rw [Finset.mem_singleton.mp hS']; decide

end EmptyMultiloopWitness

/-! ### Kissing hairpins `[a, a + b, b]` non-uniqueness and concrete realization -/

section KissingHairpins

/-- **Kissing-hairpin `[a, a + b, b]` non-uniqueness**: for any `a, b ≥ 1` and vertex weights
`![a, a + b, b]` on `pathThreeGraph`, the minimum vertex cover weight is `a + b`, the minimum-weight
vertex covers are precisely `{0, 2}` (cardinality `2`) and `{1}` (cardinality `1`), and minimum
cardinality tie-breaking selects `{1}` (`minCardMinWeightVertexCoverNum = 1`). -/
theorem kissingHairpin_minWeightCovers_nonunique {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let w : Fin 3 → ℕ := ![a, a + b, b]
    minVertexCoverWeight pathThreeGraph w = a + b ∧
      ({0, 2} : Finset (Fin 3)) ≠ {1} ∧
      ({0, 2} : Finset (Fin 3)).card = 2 ∧
      ({1} : Finset (Fin 3)).card = 1 ∧
      (∀ C : Finset (Fin 3),
        (pathThreeGraph.IsVertexCover (C : Set (Fin 3)) ∧
          vertexSetWeight w C = minVertexCoverWeight pathThreeGraph w) ↔
          C = {0, 2} ∨ C = {1}) ∧
      minCardMinWeightVertexCoverNum pathThreeGraph w = 1 := by
  dsimp only; set w : Fin 3 → ℕ := ![a, a + b, b]
  have hvc1 : pathThreeGraph.IsVertexCover (({1} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hvc02 : pathThreeGraph.IsVertexCover (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hwt1 : vertexSetWeight w {1} = a + b := by simp [vertexSetWeight_def, w]
  have hwt02 : vertexSetWeight w {0, 2} = a + b := by
    rw [vertexSetWeight_def, Finset.sum_pair (by decide)]; rfl
  have hadj01 : pathThreeGraph.Adj 0 1 := by decide
  have hadj12 : pathThreeGraph.Adj 1 2 := by decide
  have hlb_w : ∀ C : Finset (Fin 3), pathThreeGraph.IsVertexCover (C : Set (Fin 3)) →
      a + b ≤ vertexSetWeight w C := fun C hC ↦ by
    by_cases h1 : (1 : Fin 3) ∈ C
    · simpa [vertexSetWeight_def, w] using
        Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) h1
    · have hsub : ({0, 2} : Finset (Fin 3)) ⊆ C := fun x hx ↦
        (Finset.mem_insert.mp hx).elim (fun e ↦ e ▸ (hC hadj01).resolve_right h1)
          (fun hx' ↦ Finset.mem_singleton.mp hx' ▸ (hC hadj12).resolve_left h1)
      exact hwt02.symm.trans_le (Finset.sum_le_sum_of_subset hsub)
  have hminw := minVertexCoverWeight_eq_of_witness pathThreeGraph w {1} (a + b) hvc1 hwt1 hlb_w
  have hminc := minCardMinWeightVertexCoverNum_eq_of_witness pathThreeGraph w {1} (a + b) 1
    hvc1 hwt1 (Finset.card_singleton _) hlb_w fun C hC _ ↦
      (hC hadj01).elim (fun h ↦ Finset.card_pos.mpr ⟨0, h⟩) (fun h ↦ Finset.card_pos.mpr ⟨1, h⟩)
  refine ⟨hminw, by decide, by decide, by decide, fun C ↦ ?_, hminc⟩
  rw [hminw]; refine ⟨fun ⟨hC, hCw⟩ ↦ ?_, fun h ↦ h.elim (· ▸ ⟨hvc02, hwt02⟩) (· ▸ ⟨hvc1, hwt1⟩)⟩
  by_cases h1 : (1 : Fin 3) ∈ C
  · right
    have h0_not : (0 : Fin 3) ∉ C := fun h0 ↦ by
      have hsub : ({0, 1} : Finset (Fin 3)) ⊆ C := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h0
        · exact (Finset.mem_singleton.mp hx') ▸ h1
      have hle := Finset.sum_le_sum_of_subset (f := w) hsub
      rw [Finset.sum_pair (by decide)] at hle
      change a + (a + b) ≤ vertexSetWeight w C at hle; omega
    have h2_not : (2 : Fin 3) ∉ C := fun h2 ↦ by
      have hsub : ({1, 2} : Finset (Fin 3)) ⊆ C := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h1
        · exact (Finset.mem_singleton.mp hx') ▸ h2
      have hle := Finset.sum_le_sum_of_subset (f := w) hsub
      rw [Finset.sum_pair (by decide)] at hle
      change (a + b) + b ≤ vertexSetWeight w C at hle; omega
    ext x; fin_cases x <;> simp [h0_not, h1, h2_not]
  · left
    have h0 : (0 : Fin 3) ∈ C := (hC hadj01).resolve_right h1
    have h2 : (2 : Fin 3) ∈ C := (hC hadj12).resolve_left h1
    ext x; fin_cases x <;> simp [h0, h1, h2]

/-- Concrete 8-endpoint, 4-chord kissing-hairpin chord diagram `{(0, 3), (1, 6), (2, 5), (4, 7)}`
realizing segment graph $P_3$ with weights `[1, 2, 1]` (`a = 1, b = 1`). -/
def kissingHairpinDiagram : PartialMatching 8 4 :=
  let f : Fin 8 → Fin 8 := fun x ↦
    match x.1 with
    | 0 => 3 | 3 => 0 | 1 => 6 | 6 => 1 | 2 => 5 | 5 => 2 | 4 => 7 | 7 => 4 | _ => x
  ⟨⟨f, f, fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩,
    fun x ↦ by fin_cases x <;> rfl, by decide⟩

/-- The chord set of `kissingHairpinDiagram` is `{(0, 3), (1, 6), (2, 5), (4, 7)}`. -/
theorem kissingHairpinDiagram_arcs :
    kissingHairpinDiagram.arcs = {(0, 3), (1, 6), (2, 5), (4, 7)} := by
  ext ⟨u, v⟩; rw [mem_arcs_iff_lt_val]; fin_cases u <;> fin_cases v <;> decide

/-- Segment partition of `kissingHairpinDiagram` into `{(0, 3)}`, `{(1, 6), (2, 5)}`, and
`{(4, 7)}`. -/
theorem segmentPartition_parts_kissingHairpinDiagram :
    ({(0, 3)} : Finset (Fin 8 × Fin 8)) ∈ (segmentPartition kissingHairpinDiagram).parts ∧
    ({(1, 6), (2, 5)} : Finset (Fin 8 × Fin 8)) ∈ (segmentPartition kissingHairpinDiagram).parts ∧
    ({(4, 7)} : Finset (Fin 8 × Fin 8)) ∈ (segmentPartition kissingHairpinDiagram).parts ∧
    (segmentPartition kissingHairpinDiagram).parts =
      {{(0, 3)}, {(1, 6), (2, 5)}, {(4, 7)}} := by
  have hs12 : StemStep kissingHairpinDiagram (1, 6) (2, 5) :=
    ⟨by rw [kissingHairpinDiagram_arcs]; decide,
      by rw [kissingHairpinDiagram_arcs]; decide, rfl, rfl⟩
  exact three_seg_parts (Finset.mem_singleton_self _) (c₁ := (1, 6)) (by decide)
    (Finset.mem_singleton_self _)
    (by rw [kissingHairpinDiagram_arcs]; decide)
    (by rw [kissingHairpinDiagram_arcs]; decide)
    (by rw [kissingHairpinDiagram_arcs]; decide)
    (by rw [kissingHairpinDiagram_arcs]; decide)
    (fun c hc ↦ Finset.mem_singleton.mp hc ▸ Relation.EqvGen.refl _)
    (fun c hc ↦ (Finset.mem_insert.mp hc).elim (· ▸ Relation.EqvGen.refl _)
      (fun h ↦ Finset.mem_singleton.mp h ▸ Relation.EqvGen.rel _ _ hs12.segStep))
    (fun c hc ↦ Finset.mem_singleton.mp hc ▸ Relation.EqvGen.refl _)
    (by decide) (by decide) (by decide)

/-- Graph isomorphism between `segmentGraph kissingHairpinDiagram` and `pathThreeGraph`. -/
def kissingHairpinSegIso : segmentGraph kissingHairpinDiagram ≃g pathThreeGraph where
  toFun S := if (0, 3) ∈ S.1 then 0 else if (1, 6) ∈ S.1 then 1 else 2
  invFun i := match i with
    | 0 => ⟨{(0, 3)}, segmentPartition_parts_kissingHairpinDiagram.1⟩
    | 1 => ⟨{(1, 6), (2, 5)}, segmentPartition_parts_kissingHairpinDiagram.2.1⟩
    | 2 => ⟨{(4, 7)}, segmentPartition_parts_kissingHairpinDiagram.2.2.1⟩
  left_inv := by
    rintro ⟨S, hS⟩
    have hS3 : S = {(0, 3)} ∨ S = {(1, 6), (2, 5)} ∨ S = {(4, 7)} := by
      simpa [segmentPartition_parts_kissingHairpinDiagram.2.2.2] using hS
    rcases hS3 with rfl | rfl | rfl <;> rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {a b} :=
    segPathThree_map_rel segmentPartition_parts_kissingHairpinDiagram.2.2.2
      (Finset.mem_singleton_self _) (by decide) (Finset.mem_singleton_self _)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a b

/-- `kissingHairpinSegIso` maps `segmentWeight` on `kissingHairpinDiagram` to `![1, 2, 1]`. -/
theorem segmentWeight_kissingHairpinSegIso
    (S : (segmentPartition kissingHairpinDiagram).parts) :
    segmentWeight S = (![1, 2, 1] : Fin 3 → ℕ) (kissingHairpinSegIso S) := by
  rcases S with ⟨S, hS⟩
  have hS3 : S = {(0, 3)} ∨ S = {(1, 6), (2, 5)} ∨ S = {(4, 7)} := by
    simpa [segmentPartition_parts_kissingHairpinDiagram.2.2.2] using hS
  rcases hS3 with rfl | rfl | rfl <;> rfl

/-- `segmentGraph kissingHairpinDiagram` possesses two distinct minimum-weight vertex covers of
weight `2` — one of cardinality `2` and one of cardinality `1`. -/
theorem exists_two_minWeightCovers_kissingHairpinDiagram :
    ∃ C₁ C₂ : Finset (segmentPartition kissingHairpinDiagram).parts,
      C₁ ≠ C₂ ∧ C₁.card = 2 ∧ C₂.card = 1 ∧
      (segmentGraph kissingHairpinDiagram).IsVertexCover (C₁ : Set _) ∧
      (segmentGraph kissingHairpinDiagram).IsVertexCover (C₂ : Set _) ∧
      vertexSetWeight segmentWeight C₁ = 2 ∧
      vertexSetWeight segmentWeight C₂ = 2 ∧
      minVertexCoverWeight (segmentGraph kissingHairpinDiagram) segmentWeight = 2 := by
  have hkh := kissingHairpin_minWeightCovers_nonunique (le_refl 1) (le_refl 1)
  dsimp only at hkh
  obtain ⟨hminw, _, hc02, hc1, hiff, _⟩ := hkh
  let emb := kissingHairpinSegIso.symm.toEquiv.toEmbedding
  let C₁ := ({0, 2} : Finset (Fin 3)).map emb
  let C₂ := ({1} : Finset (Fin 3)).map emb
  have hsymm_w : ∀ i : Fin 3, (![1, 2, 1] : Fin 3 → ℕ) i =
      segmentWeight (kissingHairpinSegIso.symm i) :=
    fun i ↦ by simpa using (segmentWeight_kissingHairpinSegIso (kissingHairpinSegIso.symm i)).symm
  have h02 := (hiff {0, 2}).mpr (Or.inl rfl)
  have h1 := (hiff {1}).mpr (Or.inr rfl)
  have hne : C₁ ≠ C₂ := fun h ↦ by
    have hcard := congrArg Finset.card h
    rw [Finset.card_map, Finset.card_map, hc02, hc1] at hcard; omega
  have hmw := (iso_minWeight_and_card_of_witness kissingHairpinSegIso
    segmentWeight_kissingHairpinSegIso {1} 2 1 h1.1 (h1.2.trans hminw) hc1
    (fun C' hC' ↦ by
      change 1 + 1 ≤ vertexSetWeight ![1, 1 + 1, 1] C'
      exact le_trans (le_of_eq hminw.symm) (Finset.min'_le _ _
        (Finset.mem_image_of_mem (vertexSetWeight ![1, 1 + 1, 1])
          ((mem_finsetVertexCovers_iff pathThreeGraph C').mpr hC'))))
    (fun C' hC' _ ↦
      (hC' (by decide : pathThreeGraph.Adj 0 1)).elim
        (fun h ↦ Finset.card_pos.mpr ⟨0, h⟩) (fun h ↦ Finset.card_pos.mpr ⟨1, h⟩))).1
  exact ⟨C₁, C₂, hne, (Finset.card_map emb).trans hc02, (Finset.card_map emb).trans hc1,
    (isVertexCover_map_iso kissingHairpinSegIso.symm {0, 2}).mpr h02.1,
    (isVertexCover_map_iso kissingHairpinSegIso.symm {1}).mpr h1.1,
    (vertexSetWeight_map_iso kissingHairpinSegIso.symm hsymm_w {0, 2}).trans (h02.2.trans hminw),
    (vertexSetWeight_map_iso kissingHairpinSegIso.symm hsymm_w {1}).trans (h1.2.trans hminw), hmw⟩

/-- Under the segment graph method, `kissingHairpinDiagram` has `1` pseudoknot. -/
theorem numPseudoknotsSeg_kissingHairpinDiagram :
    numPseudoknotsSeg kissingHairpinDiagram = 1 := by
  have hkh := kissingHairpin_minWeightCovers_nonunique (le_refl 1) (le_refl 1)
  dsimp only at hkh; obtain ⟨hminw, _, _, hc1, hiff, _⟩ := hkh
  have h1 := (hiff {1}).mpr (Or.inr rfl)
  exact (iso_minWeight_and_card_of_witness kissingHairpinSegIso
    segmentWeight_kissingHairpinSegIso {1} 2 1 h1.1 (h1.2.trans hminw) hc1
    (fun C' hC' ↦ by
      change 1 + 1 ≤ vertexSetWeight ![1, 1 + 1, 1] C'
      exact le_trans (le_of_eq hminw.symm) (Finset.min'_le _ _
        (Finset.mem_image_of_mem (vertexSetWeight ![1, 1 + 1, 1])
          ((mem_finsetVertexCovers_iff pathThreeGraph C').mpr hC'))))
    (fun C' hC' _ ↦
      (hC' (by decide : pathThreeGraph.Adj 0 1)).elim
        (fun h ↦ Finset.card_pos.mpr ⟨0, h⟩) (fun h ↦ Finset.card_pos.mpr ⟨1, h⟩))).2

end KissingHairpins

/-! ### Weighted $P_3$ discrepancy: `(1, 5, 3)` versus `(1, 5, 4)` -/

section WeightedP3Discrepancy

/-- Eighteen-endpoint, 9-chord $K$-type secondary structure realizing segment graph $P_3$ with
weights `(1, 5, 3)`. -/
def weightedP3Diagram153 : PartialMatching 18 9 :=
  let f : Fin 18 → Fin 18 := fun x ↦
    match x.1 with
    | 0 => 6 | 6 => 0
    | 1 => 14 | 14 => 1 | 2 => 13 | 13 => 2 | 3 => 12 | 12 => 3 | 4 => 11 | 11 => 4
    | 5 => 10 | 10 => 5
    | 7 => 17 | 17 => 7 | 8 => 16 | 16 => 8 | 9 => 15 | 15 => 9
    | _ => x
  ⟨⟨f, f, fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩,
    fun x ↦ by fin_cases x <;> rfl, by decide⟩

private theorem mem_arcs_153_iff (c : Fin 18 × Fin 18) :
    c ∈ weightedP3Diagram153.arcs ↔
      c = (0, 6) ∨ c = (1, 14) ∨ c = (2, 13) ∨ c = (3, 12) ∨ c = (4, 11) ∨ c = (5, 10) ∨
        c = (7, 17) ∨ c = (8, 16) ∨ c = (9, 15) := by
  rcases c with ⟨u, v⟩
  rw [mem_arcs_iff_lt_val]
  fin_cases u <;> fin_cases v <;> decide

/-- The chord set of `weightedP3Diagram153` is the union of its `1`-, `5`-, and `3`-chord stems. -/
theorem weightedP3Diagram153_arcs :
    weightedP3Diagram153.arcs =
      {(0, 6), (1, 14), (2, 13), (3, 12), (4, 11), (5, 10), (7, 17), (8, 16), (9, 15)} := by
  ext c; simp only [mem_arcs_153_iff, Finset.mem_insert, Finset.mem_singleton]

private theorem weightedP3Diagram153_sub_arcs (c : Fin 18 × Fin 18) :
    (c ∈ ({(1, 14), (2, 13), (3, 12), (4, 11), (5, 10)} : Finset (Fin 18 × Fin 18)) →
      c ∈ weightedP3Diagram153.arcs) ∧
    (c ∈ ({(7, 17), (8, 16), (9, 15)} : Finset (Fin 18 × Fin 18)) →
      c ∈ weightedP3Diagram153.arcs) := by
  constructor <;> intro hc <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      exact (mem_arcs_153_iff c).mpr (by tauto)

private theorem weightedP3Diagram153_eqv_witnesses :
    (∀ c ∈ ({(1, 14), (2, 13), (3, 12), (4, 11), (5, 10)} : Finset (Fin 18 × Fin 18)),
      Relation.EqvGen (SegStep weightedP3Diagram153) (1, 14) c) ∧
    (∀ c ∈ ({(7, 17), (8, 16), (9, 15)} : Finset (Fin 18 × Fin 18)),
      Relation.EqvGen (SegStep weightedP3Diagram153) (7, 17) c) ∧
    (∀ c ∈ ({(1, 14), (2, 13), (3, 12), (4, 11), (5, 10)} : Finset (Fin 18 × Fin 18)),
      Relation.EqvGen (TauStep weightedP3Diagram153 18) (1, 14) c) ∧
    (∀ c ∈ ({(7, 17), (8, 16), (9, 15)} : Finset (Fin 18 × Fin 18)),
      Relation.EqvGen (TauStep weightedP3Diagram153 18) (7, 17) c) := by
  have hm (c) (h : c = (0, 6) ∨ c = (1, 14) ∨ c = (2, 13) ∨ c = (3, 12) ∨ c = (4, 11) ∨
      c = (5, 10) ∨ c = (7, 17) ∨ c = (8, 16) ∨ c = (9, 15)) :
      c ∈ weightedP3Diagram153.arcs := (mem_arcs_153_iff c).mpr h
  have hs12 : StemStep weightedP3Diagram153 (1, 14) (2, 13) :=
    ⟨hm _ (by simp), hm _ (by simp), rfl, rfl⟩
  have hs23 : StemStep weightedP3Diagram153 (2, 13) (3, 12) :=
    ⟨hm _ (by simp), hm _ (by simp), rfl, rfl⟩
  have hs34 : StemStep weightedP3Diagram153 (3, 12) (4, 11) :=
    ⟨hm _ (by simp), hm _ (by simp), rfl, rfl⟩
  have hs45 : StemStep weightedP3Diagram153 (4, 11) (5, 10) :=
    ⟨hm _ (by simp), hm _ (by simp), rfl, rfl⟩
  have hs78 : StemStep weightedP3Diagram153 (7, 17) (8, 16) :=
    ⟨hm _ (by simp), hm _ (by simp), rfl, rfl⟩
  have hs89 : StemStep weightedP3Diagram153 (8, 16) (9, 15) :=
    ⟨hm _ (by simp), hm _ (by simp), rfl, rfl⟩
  have hτ : 1 ≤ 18 := by decide
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have e12 := Relation.EqvGen.rel _ _ hs12.segStep
    have e13 := Relation.EqvGen.trans _ _ _ e12 (Relation.EqvGen.rel _ _ hs23.segStep)
    have e14 := Relation.EqvGen.trans _ _ _ e13 (Relation.EqvGen.rel _ _ hs34.segStep)
    have e15 := Relation.EqvGen.trans _ _ _ e14 (Relation.EqvGen.rel _ _ hs45.segStep)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    exacts [Relation.EqvGen.refl _, e12, e13, e14, e15]
  · have e78 := Relation.EqvGen.rel _ _ hs78.segStep
    have e79 := Relation.EqvGen.trans _ _ _ e78 (Relation.EqvGen.rel _ _ hs89.segStep)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    exacts [Relation.EqvGen.refl _, e78, e79]
  · have e12 := Relation.EqvGen.rel _ _ (stemStep_tauStep hτ hs12)
    have e13 := Relation.EqvGen.trans _ _ _ e12 (Relation.EqvGen.rel _ _ (stemStep_tauStep hτ hs23))
    have e14 := Relation.EqvGen.trans _ _ _ e13 (Relation.EqvGen.rel _ _ (stemStep_tauStep hτ hs34))
    have e15 := Relation.EqvGen.trans _ _ _ e14 (Relation.EqvGen.rel _ _ (stemStep_tauStep hτ hs45))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    exacts [Relation.EqvGen.refl _, e12, e13, e14, e15]
  · have e78 := Relation.EqvGen.rel _ _ (stemStep_tauStep hτ hs78)
    have e79 := Relation.EqvGen.trans _ _ _ e78 (Relation.EqvGen.rel _ _ (stemStep_tauStep hτ hs89))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    exacts [Relation.EqvGen.refl _, e78, e79]

/-- Segment partition of `weightedP3Diagram153` into its `1`-, `5`-, and `3`-chord stems. -/
theorem segmentPartition_parts_weightedP3Diagram153 :
    ({(0, 6)} : Finset (Fin 18 × Fin 18)) ∈ (segmentPartition weightedP3Diagram153).parts ∧
    ({(1, 14), (2, 13), (3, 12), (4, 11), (5, 10)} : Finset (Fin 18 × Fin 18)) ∈
      (segmentPartition weightedP3Diagram153).parts ∧
    ({(7, 17), (8, 16), (9, 15)} : Finset (Fin 18 × Fin 18)) ∈
      (segmentPartition weightedP3Diagram153).parts ∧
    (segmentPartition weightedP3Diagram153).parts =
      {{(0, 6)}, {(1, 14), (2, 13), (3, 12), (4, 11), (5, 10)}, {(7, 17), (8, 16), (9, 15)}} := by
  refine three_seg_parts (Finset.mem_singleton_self _) (c₁ := (1, 14)) (by simp)
    (c₂ := (7, 17)) (by simp)
    (fun c hc ↦ (mem_arcs_153_iff c).mpr (Or.inl (Finset.mem_singleton.mp hc)))
    (fun c hc ↦ (weightedP3Diagram153_sub_arcs c).1 hc)
    (fun c hc ↦ (weightedP3Diagram153_sub_arcs c).2 hc)
    (fun c hc ↦ by
      rcases (mem_arcs_153_iff c).mp hc with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (fun c hc ↦ Finset.mem_singleton.mp hc ▸ Relation.EqvGen.refl _)
    weightedP3Diagram153_eqv_witnesses.1
    weightedP3Diagram153_eqv_witnesses.2.1
    (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
    (by
      intro u hu v hv
      have hu' : u.1.1 ≤ 5 ∧ u.2.1 ≤ 14 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp
      have hv' : 7 ≤ v.1.1 ∧ 15 ≤ v.2.1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp
      simp only [Fin.lt_def]; omega)

/-- Graph isomorphism between `segmentGraph weightedP3Diagram153` and `pathThreeGraph`. -/
def weightedP3Diagram153SegIso : segmentGraph weightedP3Diagram153 ≃g pathThreeGraph where
  toFun S := if (0, 6) ∈ S.1 then 0 else if (1, 14) ∈ S.1 then 1 else 2
  invFun i := match i with
    | 0 => ⟨{(0, 6)}, segmentPartition_parts_weightedP3Diagram153.1⟩
    | 1 => ⟨{(1, 14), (2, 13), (3, 12), (4, 11), (5, 10)},
        segmentPartition_parts_weightedP3Diagram153.2.1⟩
    | 2 => ⟨{(7, 17), (8, 16), (9, 15)}, segmentPartition_parts_weightedP3Diagram153.2.2.1⟩
  left_inv := by
    rintro ⟨S, hS⟩
    have hS3 : S = {(0, 6)} ∨ S = {(1, 14), (2, 13), (3, 12), (4, 11), (5, 10)} ∨
        S = {(7, 17), (8, 16), (9, 15)} := by
      simpa [segmentPartition_parts_weightedP3Diagram153.2.2.2] using hS
    rcases hS3 with rfl | rfl | rfl <;> simp
  right_inv i := by fin_cases i <;> simp
  map_rel_iff' {a b} :=
    segPathThree_map_rel segmentPartition_parts_weightedP3Diagram153.2.2.2
      (Finset.mem_singleton_self _) (by simp) (c₂ := (7, 17)) (by simp)
      (by simp) (by simp) (by simp) (by decide) (by decide)
      (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
      a b

/-- `weightedP3Diagram153SegIso` maps `segmentWeight` on `weightedP3Diagram153` to `![1, 5, 3]`. -/
theorem segmentWeight_weightedP3Diagram153SegIso
    (S : (segmentPartition weightedP3Diagram153).parts) :
    segmentWeight S = (![1, 5, 3] : Fin 3 → ℕ) (weightedP3Diagram153SegIso S) := by
  rcases S with ⟨S, hS⟩
  have hS3 : S = {(0, 6)} ∨ S = {(1, 14), (2, 13), (3, 12), (4, 11), (5, 10)} ∨
      S = {(7, 17), (8, 16), (9, 15)} := by
    simpa [segmentPartition_parts_weightedP3Diagram153.2.2.2] using hS
  rcases hS3 with rfl | rfl | rfl
  · simp only [segmentWeight_def, weightedP3Diagram153SegIso]
    have hcard : ({((0 : Fin 18), (6 : Fin 18))} : Finset (Fin 18 × Fin 18)).card = 1 := by decide
    have h0 : ((0 : Fin 18), (6 : Fin 18)) ∈ ({((0 : Fin 18), (6 : Fin 18))} :
        Finset (Fin 18 × Fin 18)) := by decide
    simp [hcard, h0]
  · simp only [segmentWeight_def, weightedP3Diagram153SegIso]
    have hcard : ({((1 : Fin 18), (14 : Fin 18)), (2, 13), (3, 12), (4, 11), (5, 10)} :
        Finset (Fin 18 × Fin 18)).card = 5 := by decide
    have h0 : ((0 : Fin 18), (6 : Fin 18)) ∉ ({((1 : Fin 18), (14 : Fin 18)), (2, 13), (3, 12),
        (4, 11), (5, 10)} : Finset (Fin 18 × Fin 18)) := by decide
    have h1 : ((1 : Fin 18), (14 : Fin 18)) ∈ ({((1 : Fin 18), (14 : Fin 18)), (2, 13), (3, 12),
        (4, 11), (5, 10)} : Finset (Fin 18 × Fin 18)) := by decide
    simp [hcard, h0, h1]
  · simp only [segmentWeight_def, weightedP3Diagram153SegIso]
    have hcard : ({((7 : Fin 18), (17 : Fin 18)), (8, 16), (9, 15)} :
        Finset (Fin 18 × Fin 18)).card = 3 := by decide
    have h0 : ((0 : Fin 18), (6 : Fin 18)) ∉ ({((7 : Fin 18), (17 : Fin 18)), (8, 16), (9, 15)} :
        Finset (Fin 18 × Fin 18)) := by decide
    have h1 : ((1 : Fin 18), (14 : Fin 18)) ∉ ({((7 : Fin 18), (17 : Fin 18)), (8, 16), (9, 15)} :
        Finset (Fin 18 × Fin 18)) := by decide
    simp [hcard, h0, h1]

private theorem weightedP3Diagram153_minWeight_and_card :
    minVertexCoverWeight (segmentGraph weightedP3Diagram153) segmentWeight = 4 ∧
    numPseudoknotsSeg weightedP3Diagram153 = 2 := by
  set w : Fin 3 → ℕ := ![1, 5, 3]
  have hvc02 : pathThreeGraph.IsVertexCover (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  have hwt02 : vertexSetWeight w {0, 2} = 4 := by
    rw [vertexSetWeight_def, Finset.sum_pair (by decide)]; rfl
  have hadj01 : pathThreeGraph.Adj 0 1 := by decide
  have hadj12 : pathThreeGraph.Adj 1 2 := by decide
  refine iso_minWeight_and_card_of_witness weightedP3Diagram153SegIso
    segmentWeight_weightedP3Diagram153SegIso {0, 2} 4 2 hvc02 hwt02 (by decide)
    (fun C hC ↦ by
      by_cases h1 : (1 : Fin 3) ∈ C
      · have hle : w 1 ≤ vertexSetWeight w C := by
          simpa [vertexSetWeight_def] using
            Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) h1
        have hw1 : w 1 = 5 := rfl
        rw [hw1] at hle; exact le_trans (by decide : 4 ≤ 5) hle
      · have hsub : ({0, 2} : Finset (Fin 3)) ⊆ C := fun x hx ↦
          (Finset.mem_insert.mp hx).elim (fun e ↦ e ▸ (hC hadj01).resolve_right h1)
            (fun hx' ↦ Finset.mem_singleton.mp hx' ▸ (hC hadj12).resolve_left h1)
        exact hwt02.symm.trans_le (Finset.sum_le_sum_of_subset hsub))
    (fun C hC hCw ↦ by
      have h1_not : (1 : Fin 3) ∉ C := fun h1 ↦ by
        have hle : w 1 ≤ vertexSetWeight w C := by
          simpa [vertexSetWeight_def] using
            Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) h1
        have hw1 : w 1 = 5 := rfl
        rw [hw1] at hle; change 5 ≤ vertexSetWeight w C at hle; rw [hCw] at hle; omega
      exact Finset.one_lt_card.mpr
        ⟨0, (hC hadj01).resolve_right h1_not, 2, (hC hadj12).resolve_left h1_not, by decide⟩)

/-- The minimum-weight vertex cover of `segmentGraph weightedP3Diagram153` has total weight `4`. -/
theorem minVertexCoverWeight_weightedP3Diagram153 :
    minVertexCoverWeight (segmentGraph weightedP3Diagram153) segmentWeight = 4 :=
  weightedP3Diagram153_minWeight_and_card.1

/-- Under the segment graph method, `weightedP3Diagram153` has `2` pseudoknots. -/
theorem numPseudoknotsSeg_weightedP3Diagram153 :
    numPseudoknotsSeg weightedP3Diagram153 = 2 :=
  weightedP3Diagram153_minWeight_and_card.2

/-- The unweighted vertex cover number of `segmentGraph weightedP3Diagram153` is `1` (strictly
smaller than the cardinality `2` of its minimum-weight vertex cover). -/
theorem vertexCoverNum_segmentGraph_weightedP3Diagram153 :
    (segmentGraph weightedP3Diagram153).vertexCoverNum.toNat = 1 := by
  rw [SimpleGraph.vertexCoverNum_congr weightedP3Diagram153SegIso, vertexCoverNum_pathThreeGraph]

/-- The augmented segment graph $G_{\mathcal{A}}$ of `weightedP3Diagram153` has vertex cover
number `1`. -/
theorem vertexCoverNum_augSegmentGraph_weightedP3Diagram153 :
    (augSegmentGraph weightedP3Diagram153).vertexCoverNum.toNat = 1 := by
  have haug := three_aug_parts (D := weightedP3Diagram153)
    (S₁ := {(1, 14), (2, 13), (3, 12), (4, 11), (5, 10)})
    (S₂ := {(7, 17), (8, 16), (9, 15)})
    (c₀ := (0, 6)) (c₁ := (1, 14)) (c₂ := (7, 17)) (w₂ := (7, 17))
    ((mem_arcs_153_iff (0, 6)).mpr (Or.inl rfl)) (by simp) (by simp) (by simp)
    (fun c hc ↦ (weightedP3Diagram153_sub_arcs c).1 hc)
    (fun c hc ↦ (weightedP3Diagram153_sub_arcs c).2 hc)
    (fun c hc ↦ by
      rcases (mem_arcs_153_iff c).mp hc with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    weightedP3Diagram153_eqv_witnesses.2.2.1
    weightedP3Diagram153_eqv_witnesses.2.2.2
    (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
  rw [vertexCoverNum_aug_eq_seg
    (haug.trans segmentPartition_parts_weightedP3Diagram153.2.2.2.symm),
    vertexCoverNum_segmentGraph_weightedP3Diagram153]

/-- Twenty-endpoint, 10-chord $K$-type secondary structure obtained by adding one base pair to the
third stem, realizing segment graph $P_3$ with weights `(1, 5, 4)`. -/
def weightedP3Diagram154 : PartialMatching 20 10 :=
  let f : Fin 20 → Fin 20 := fun x ↦
    match x.1 with
    | 0 => 6 | 6 => 0
    | 1 => 15 | 15 => 1 | 2 => 14 | 14 => 2 | 3 => 13 | 13 => 3 | 4 => 12 | 12 => 4
    | 5 => 11 | 11 => 5
    | 7 => 19 | 19 => 7 | 8 => 18 | 18 => 8 | 9 => 17 | 17 => 9 | 10 => 16 | 16 => 10
    | _ => x
  ⟨⟨f, f, fun x ↦ by fin_cases x <;> rfl, fun x ↦ by fin_cases x <;> rfl⟩,
    fun x ↦ by fin_cases x <;> rfl, by decide⟩

private theorem mem_arcs_154_iff (c : Fin 20 × Fin 20) :
    c ∈ weightedP3Diagram154.arcs ↔
      c = (0, 6) ∨ c = (1, 15) ∨ c = (2, 14) ∨ c = (3, 13) ∨ c = (4, 12) ∨ c = (5, 11) ∨
        c = (7, 19) ∨ c = (8, 18) ∨ c = (9, 17) ∨ c = (10, 16) := by
  rcases c with ⟨u, v⟩
  rw [mem_arcs_iff_lt_val]
  fin_cases u <;> fin_cases v <;> decide

/-- The chord set of `weightedP3Diagram154` is the union of its `1`-, `5`-, and `4`-chord stems. -/
theorem weightedP3Diagram154_arcs :
    weightedP3Diagram154.arcs =
      {(0, 6), (1, 15), (2, 14), (3, 13), (4, 12), (5, 11), (7, 19), (8, 18), (9, 17),
        (10, 16)} := by
  ext c; simp only [mem_arcs_154_iff, Finset.mem_insert, Finset.mem_singleton]

private theorem weightedP3Diagram154_sub_arcs (c : Fin 20 × Fin 20) :
    (c ∈ ({(1, 15), (2, 14), (3, 13), (4, 12), (5, 11)} : Finset (Fin 20 × Fin 20)) →
      c ∈ weightedP3Diagram154.arcs) ∧
    (c ∈ ({(7, 19), (8, 18), (9, 17), (10, 16)} : Finset (Fin 20 × Fin 20)) →
      c ∈ weightedP3Diagram154.arcs) := by
  constructor <;> intro hc <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      exact (mem_arcs_154_iff c).mpr (by tauto)

private theorem weightedP3Diagram154_eqv_witnesses :
    (∀ c ∈ ({(1, 15), (2, 14), (3, 13), (4, 12), (5, 11)} : Finset (Fin 20 × Fin 20)),
      Relation.EqvGen (SegStep weightedP3Diagram154) (1, 15) c) ∧
    (∀ c ∈ ({(7, 19), (8, 18), (9, 17), (10, 16)} : Finset (Fin 20 × Fin 20)),
      Relation.EqvGen (SegStep weightedP3Diagram154) (7, 19) c) ∧
    (∀ c ∈ ({(1, 15), (2, 14), (3, 13), (4, 12), (5, 11)} : Finset (Fin 20 × Fin 20)),
      Relation.EqvGen (TauStep weightedP3Diagram154 20) (1, 15) c) ∧
    (∀ c ∈ ({(7, 19), (8, 18), (9, 17), (10, 16)} : Finset (Fin 20 × Fin 20)),
      Relation.EqvGen (TauStep weightedP3Diagram154 20) (7, 19) c) := by
  have hm (c) (h : c = (0, 6) ∨ c = (1, 15) ∨ c = (2, 14) ∨ c = (3, 13) ∨ c = (4, 12) ∨
      c = (5, 11) ∨ c = (7, 19) ∨ c = (8, 18) ∨ c = (9, 17) ∨ c = (10, 16)) :
      c ∈ weightedP3Diagram154.arcs := (mem_arcs_154_iff c).mpr h
  have hs12 : StemStep weightedP3Diagram154 (1, 15) (2, 14) :=
    ⟨hm _ (by simp), hm _ (by simp), rfl, rfl⟩
  have hs23 : StemStep weightedP3Diagram154 (2, 14) (3, 13) :=
    ⟨hm _ (by simp), hm _ (by simp), rfl, rfl⟩
  have hs34 : StemStep weightedP3Diagram154 (3, 13) (4, 12) :=
    ⟨hm _ (by simp), hm _ (by simp), rfl, rfl⟩
  have hs45 : StemStep weightedP3Diagram154 (4, 12) (5, 11) :=
    ⟨hm _ (by simp), hm _ (by simp), rfl, rfl⟩
  have hs78 : StemStep weightedP3Diagram154 (7, 19) (8, 18) :=
    ⟨hm _ (by simp), hm _ (by simp), rfl, rfl⟩
  have hs89 : StemStep weightedP3Diagram154 (8, 18) (9, 17) :=
    ⟨hm _ (by simp), hm _ (by simp), rfl, rfl⟩
  have hs910 : StemStep weightedP3Diagram154 (9, 17) (10, 16) :=
    ⟨hm _ (by simp), hm _ (by simp), rfl, rfl⟩
  have hτ : 1 ≤ 20 := by decide
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · have e12 := Relation.EqvGen.rel _ _ hs12.segStep
    have e13 := Relation.EqvGen.trans _ _ _ e12 (Relation.EqvGen.rel _ _ hs23.segStep)
    have e14 := Relation.EqvGen.trans _ _ _ e13 (Relation.EqvGen.rel _ _ hs34.segStep)
    have e15 := Relation.EqvGen.trans _ _ _ e14 (Relation.EqvGen.rel _ _ hs45.segStep)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    exacts [Relation.EqvGen.refl _, e12, e13, e14, e15]
  · have e78 := Relation.EqvGen.rel _ _ hs78.segStep
    have e79 := Relation.EqvGen.trans _ _ _ e78 (Relation.EqvGen.rel _ _ hs89.segStep)
    have e710 := Relation.EqvGen.trans _ _ _ e79 (Relation.EqvGen.rel _ _ hs910.segStep)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    exacts [Relation.EqvGen.refl _, e78, e79, e710]
  · have e12 := Relation.EqvGen.rel _ _ (stemStep_tauStep hτ hs12)
    have e13 := Relation.EqvGen.trans _ _ _ e12 (Relation.EqvGen.rel _ _ (stemStep_tauStep hτ hs23))
    have e14 := Relation.EqvGen.trans _ _ _ e13 (Relation.EqvGen.rel _ _ (stemStep_tauStep hτ hs34))
    have e15 := Relation.EqvGen.trans _ _ _ e14 (Relation.EqvGen.rel _ _ (stemStep_tauStep hτ hs45))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    exacts [Relation.EqvGen.refl _, e12, e13, e14, e15]
  · have e78 := Relation.EqvGen.rel _ _ (stemStep_tauStep hτ hs78)
    have e79 := Relation.EqvGen.trans _ _ _ e78 (Relation.EqvGen.rel _ _ (stemStep_tauStep hτ hs89))
    have e710 := Relation.EqvGen.trans _ _ _ e79
      (Relation.EqvGen.rel _ _ (stemStep_tauStep hτ hs910))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    exacts [Relation.EqvGen.refl _, e78, e79, e710]

/-- Segment partition of `weightedP3Diagram154` into its `1`-, `5`-, and `4`-chord stems. -/
theorem segmentPartition_parts_weightedP3Diagram154 :
    ({(0, 6)} : Finset (Fin 20 × Fin 20)) ∈ (segmentPartition weightedP3Diagram154).parts ∧
    ({(1, 15), (2, 14), (3, 13), (4, 12), (5, 11)} : Finset (Fin 20 × Fin 20)) ∈
      (segmentPartition weightedP3Diagram154).parts ∧
    ({(7, 19), (8, 18), (9, 17), (10, 16)} : Finset (Fin 20 × Fin 20)) ∈
      (segmentPartition weightedP3Diagram154).parts ∧
    (segmentPartition weightedP3Diagram154).parts =
      {{(0, 6)}, {(1, 15), (2, 14), (3, 13), (4, 12), (5, 11)},
        {(7, 19), (8, 18), (9, 17), (10, 16)}} := by
  refine three_seg_parts (Finset.mem_singleton_self _) (c₁ := (1, 15)) (by simp)
    (c₂ := (7, 19)) (by simp)
    (fun c hc ↦ (mem_arcs_154_iff c).mpr (Or.inl (Finset.mem_singleton.mp hc)))
    (fun c hc ↦ (weightedP3Diagram154_sub_arcs c).1 hc)
    (fun c hc ↦ (weightedP3Diagram154_sub_arcs c).2 hc)
    (fun c hc ↦ by
      rcases (mem_arcs_154_iff c).mp hc with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (fun c hc ↦ Finset.mem_singleton.mp hc ▸ Relation.EqvGen.refl _)
    weightedP3Diagram154_eqv_witnesses.1
    weightedP3Diagram154_eqv_witnesses.2.1
    (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
    (by
      intro u hu v hv
      have hu' : u.1.1 ≤ 5 ∧ u.2.1 ≤ 15 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp
      have hv' : 7 ≤ v.1.1 ∧ 16 ≤ v.2.1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> simp
      simp only [Fin.lt_def]; omega)

/-- Graph isomorphism between `segmentGraph weightedP3Diagram154` and `pathThreeGraph`. -/
def weightedP3Diagram154SegIso : segmentGraph weightedP3Diagram154 ≃g pathThreeGraph where
  toFun S := if (0, 6) ∈ S.1 then 0 else if (1, 15) ∈ S.1 then 1 else 2
  invFun i := match i with
    | 0 => ⟨{(0, 6)}, segmentPartition_parts_weightedP3Diagram154.1⟩
    | 1 => ⟨{(1, 15), (2, 14), (3, 13), (4, 12), (5, 11)},
        segmentPartition_parts_weightedP3Diagram154.2.1⟩
    | 2 => ⟨{(7, 19), (8, 18), (9, 17), (10, 16)},
        segmentPartition_parts_weightedP3Diagram154.2.2.1⟩
  left_inv := by
    rintro ⟨S, hS⟩
    have hS3 : S = {(0, 6)} ∨ S = {(1, 15), (2, 14), (3, 13), (4, 12), (5, 11)} ∨
        S = {(7, 19), (8, 18), (9, 17), (10, 16)} := by
      simpa [segmentPartition_parts_weightedP3Diagram154.2.2.2] using hS
    rcases hS3 with rfl | rfl | rfl <;> simp
  right_inv i := by fin_cases i <;> simp
  map_rel_iff' {a b} :=
    segPathThree_map_rel segmentPartition_parts_weightedP3Diagram154.2.2.2
      (Finset.mem_singleton_self _) (by simp) (c₂ := (7, 19)) (by simp)
      (by simp) (by simp) (by simp) (by decide) (by decide)
      (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
      a b

/-- `weightedP3Diagram154SegIso` maps `segmentWeight` on `weightedP3Diagram154` to `![1, 5, 4]`. -/
theorem segmentWeight_weightedP3Diagram154SegIso
    (S : (segmentPartition weightedP3Diagram154).parts) :
    segmentWeight S = (![1, 5, 4] : Fin 3 → ℕ) (weightedP3Diagram154SegIso S) := by
  rcases S with ⟨S, hS⟩
  have hS3 : S = {(0, 6)} ∨ S = {(1, 15), (2, 14), (3, 13), (4, 12), (5, 11)} ∨
      S = {(7, 19), (8, 18), (9, 17), (10, 16)} := by
    simpa [segmentPartition_parts_weightedP3Diagram154.2.2.2] using hS
  rcases hS3 with rfl | rfl | rfl
  · simp only [segmentWeight_def, weightedP3Diagram154SegIso]
    have hcard : ({((0 : Fin 20), (6 : Fin 20))} : Finset (Fin 20 × Fin 20)).card = 1 := by decide
    have h0 : ((0 : Fin 20), (6 : Fin 20)) ∈ ({((0 : Fin 20), (6 : Fin 20))} :
        Finset (Fin 20 × Fin 20)) := by decide
    simp [hcard, h0]
  · simp only [segmentWeight_def, weightedP3Diagram154SegIso]
    have hcard : ({((1 : Fin 20), (15 : Fin 20)), (2, 14), (3, 13), (4, 12), (5, 11)} :
        Finset (Fin 20 × Fin 20)).card = 5 := by decide
    have h0 : ((0 : Fin 20), (6 : Fin 20)) ∉ ({((1 : Fin 20), (15 : Fin 20)), (2, 14), (3, 13),
        (4, 12), (5, 11)} : Finset (Fin 20 × Fin 20)) := by decide
    have h1 : ((1 : Fin 20), (15 : Fin 20)) ∈ ({((1 : Fin 20), (15 : Fin 20)), (2, 14), (3, 13),
        (4, 12), (5, 11)} : Finset (Fin 20 × Fin 20)) := by decide
    simp [hcard, h0, h1]
  · simp only [segmentWeight_def, weightedP3Diagram154SegIso]
    have hcard : ({((7 : Fin 20), (19 : Fin 20)), (8, 18), (9, 17), (10, 16)} :
        Finset (Fin 20 × Fin 20)).card = 4 := by decide
    have h0 : ((0 : Fin 20), (6 : Fin 20)) ∉ ({((7 : Fin 20), (19 : Fin 20)), (8, 18), (9, 17),
        (10, 16)} : Finset (Fin 20 × Fin 20)) := by decide
    have h1 : ((1 : Fin 20), (15 : Fin 20)) ∉ ({((7 : Fin 20), (19 : Fin 20)), (8, 18), (9, 17),
        (10, 16)} : Finset (Fin 20 × Fin 20)) := by decide
    simp [hcard, h0, h1]

private theorem weightedP3Diagram154_minWeight_and_card :
    minVertexCoverWeight (segmentGraph weightedP3Diagram154) segmentWeight = 5 ∧
    numPseudoknotsSeg weightedP3Diagram154 = 1 := by
  have hkh := kissingHairpin_minWeightCovers_nonunique (le_refl 1) (by decide : 1 ≤ 4)
  dsimp only at hkh; obtain ⟨hminw, _, _, hc1, hiff, _⟩ := hkh
  have h1 := (hiff {1}).mpr (Or.inr rfl)
  exact iso_minWeight_and_card_of_witness weightedP3Diagram154SegIso
    segmentWeight_weightedP3Diagram154SegIso {1} 5 1 h1.1 (h1.2.trans hminw) hc1
    (fun C' hC' ↦ by
      change 1 + 4 ≤ vertexSetWeight ![1, 1 + 4, 4] C'
      exact le_trans (le_of_eq hminw.symm) (Finset.min'_le _ _
        (Finset.mem_image_of_mem (vertexSetWeight ![1, 1 + 4, 4])
          ((mem_finsetVertexCovers_iff pathThreeGraph C').mpr hC'))))
    (fun C' hC' _ ↦
      (hC' (by decide : pathThreeGraph.Adj 0 1)).elim
        (fun h ↦ Finset.card_pos.mpr ⟨0, h⟩) (fun h ↦ Finset.card_pos.mpr ⟨1, h⟩))

/-- The minimum-weight vertex cover of `segmentGraph weightedP3Diagram154` has total weight `5`. -/
theorem minVertexCoverWeight_weightedP3Diagram154 :
    minVertexCoverWeight (segmentGraph weightedP3Diagram154) segmentWeight = 5 :=
  weightedP3Diagram154_minWeight_and_card.1

/-- Under the segment graph method, `weightedP3Diagram154` has `1` pseudoknot. -/
theorem numPseudoknotsSeg_weightedP3Diagram154 :
    numPseudoknotsSeg weightedP3Diagram154 = 1 :=
  weightedP3Diagram154_minWeight_and_card.2

/-- Adding one base pair to the third stem (`weightedP3Diagram153` to `weightedP3Diagram154`)
strictly decreases `numPseudoknotsSeg` from `2` to `1`. -/
theorem numPseudoknotsSeg_weightedP3Diagram154_lt_153 :
    numPseudoknotsSeg weightedP3Diagram154 < numPseudoknotsSeg weightedP3Diagram153 := by
  rw [numPseudoknotsSeg_weightedP3Diagram154, numPseudoknotsSeg_weightedP3Diagram153]; decide

/-- The augmented segment graph $G_{\mathcal{A}}$ of `weightedP3Diagram154` also has vertex cover
number `1`, matching `weightedP3Diagram153`. -/
theorem vertexCoverNum_augSegmentGraph_weightedP3Diagram154 :
    (augSegmentGraph weightedP3Diagram154).vertexCoverNum.toNat = 1 := by
  have haug := three_aug_parts (D := weightedP3Diagram154)
    (S₁ := {(1, 15), (2, 14), (3, 13), (4, 12), (5, 11)})
    (S₂ := {(7, 19), (8, 18), (9, 17), (10, 16)})
    (c₀ := (0, 6)) (c₁ := (1, 15)) (c₂ := (7, 19)) (w₂ := (7, 19))
    ((mem_arcs_154_iff (0, 6)).mpr (Or.inl rfl)) (by simp) (by simp) (by simp)
    (fun c hc ↦ (weightedP3Diagram154_sub_arcs c).1 hc)
    (fun c hc ↦ (weightedP3Diagram154_sub_arcs c).2 hc)
    (fun c hc ↦ by
      rcases (mem_arcs_154_iff c).mp hc with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    weightedP3Diagram154_eqv_witnesses.2.2.1
    weightedP3Diagram154_eqv_witnesses.2.2.2
    (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
    (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; decide)
  rw [vertexCoverNum_aug_eq_seg
    (haug.trans segmentPartition_parts_weightedP3Diagram154.2.2.2.symm),
    SimpleGraph.vertexCoverNum_congr weightedP3Diagram154SegIso, vertexCoverNum_pathThreeGraph]

end WeightedP3Discrepancy

end Papers.arxiv_2512_19939

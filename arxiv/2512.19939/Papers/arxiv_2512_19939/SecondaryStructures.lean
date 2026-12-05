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

public import PaperLib.Combinatorics.RibbonGraph.Contraction
public import Papers.arxiv_2512_19939.ChordDiagrams

/-!
# Crossingless Secondary Structures, Stem Decomposition, and Motif Classification

Formalization of crossingless RNA secondary structures from Ibrahim and Moore
(`arXiv:2512.19939v1`): crossingless chord diagrams, genus zero and double-line closed-loop count
`b + 1`, innermost-chord nesting and outermost-chord enclosure in segments, stems and the canonical
partition of every segment into maximal stems, the segment nesting partial order and crossingless
segment trichotomy, child-segment cardinality dichotomy (`0` or `≥ 2`), and the unique motif
classification of unpaired bases into exterior loop, interior loop, bulge, hairpin loop, or
multiloop.

## Main declarations

- `IsCrossingless`, `isCrossingless_iff_no_crossing`, `isCrossingless_iff_isNoncrossingMatching`,
  `genus_eq_zero_of_isCrossingless`, `orbitCount_finRotate_mul_of_isCrossingless`.
- `IsUnpairedBase`, `IsNestedInChord`, `IsNestedInSegment`, `IsEnclosedBySegment`,
  `exists_innermost_chord_of_mem_segmentPartition`, `isNestedInSegment_iff_innermost`, `IsStem`,
  `StemStep`, `stemPartitionOfSegment`, `isStem_of_mem_stemPartitionOfSegment`,
  `mem_stemPartitionOfSegment_iff`.
- `SegmentNestedIn`, `segmentNestingPartialOrder`, `segment_trichotomy_of_isCrossingless`.
- `AreConsecutiveInSegment`, `isUnpairedBase_of_mem_consecutive_gap`, `Ioo_fin_nonempty_iff`,
  `IsExteriorLoopBase`, `IsDanglingEnd`, `IsInteriorLoopBase`, `IsBulgeBase`, `IsHairpinBase`,
  `childSegments`, `card_childSegments_eq_zero_or_two_le`, `multiloopBases`, `IsMultiloopBase`,
  `unpaired_base_motif_unique`.

## Source correspondence

- `\label{def:segment}`: `SegmentNestedIn`, `segmentNestingPartialOrder`,
  `segment_trichotomy_of_isCrossingless`.
- `\label{def:genus}`: `genus_eq_zero_of_isCrossingless`, `involutionEdgeCount_val`,
  `isCrossingless_iff_orbitCount_finRotate_mul`, `orbitCount_finRotate_mul_of_isCrossingless`.
- `\label{subsec:secondary_structures}`, `\label{fig:secondary_structures}`: stems, stem
  decomposition, motifs, child-segment dichotomy, and `unpaired_base_motif_unique`.

## Formalization notes

- In `arXiv:2512.19939v1` (`\label{subsec:secondary_structures}`, p. 8), "nested in a segment $S$"
  uses the *innermost* chord of $S$, and a multiloop of $S$ requires bases "not nested in any
  segment in $\mathcal{T}$." When a child segment $T \in \mathcal{T}$ has multiple stems separated
  by a bulge or interior loop (as in `\label{fig:secondary_structures}`), bases in that gap lie
  outside $T$'s innermost chord and overlap with the innermost-chord multiloop condition
  (`multiloop_innermost_overlap_counterexample`). On single-stem segments the two notions coincide
  (`isEnclosedBySegment_iff_isNestedInSegment_of_isStem`); using `IsEnclosedBySegment` matches
  `\label{fig:secondary_structures}` and yields `unpaired_base_motif_unique`.
-/

@[expose] public section

namespace Papers.arxiv_2512_19939

open Equiv Finset SimpleGraph TauCeti

/-! ### Crossingless chord diagrams, genus zero, and double-line closed loops -/

section CrossinglessChordDiagrams

variable {n b : ℕ}

/-- A linear chord diagram `D` is **crossingless** when its intersection graph has no edges. -/
def IsCrossingless (D : PartialMatching n b) : Prop := intersectionGraph D = ⊥
/-- Characterization of `IsCrossingless D` via pairwise non-crossing of chords in `D.arcs`. -/
theorem isCrossingless_iff_no_crossing {D : PartialMatching n b} :
    IsCrossingless D ↔ ∀ c₁ ∈ D.arcs, ∀ c₂ ∈ D.arcs, ¬ AreCrossing c₁ c₂ := by
  simp only [IsCrossingless, SimpleGraph.eq_bot_iff_forall_not_adj, intersectionGraph_adj]
  exact ⟨fun h c₁ hc₁ c₂ hc₂ ↦ h ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩, fun h c₁ c₂ ↦ h c₁.1 c₁.2 c₂.1 c₂.2⟩
/-- Decidable instance for `IsCrossingless`. -/
instance instDecidableIsCrossingless (D : PartialMatching n b) : Decidable (IsCrossingless D) :=
  decidable_of_iff _ isCrossingless_iff_no_crossing.symm

/-- `IsCrossingless D` agrees with `Equiv.Perm.IsNoncrossingMatching D.val`. -/
theorem isCrossingless_iff_isNoncrossingMatching {D : PartialMatching n b} :
    IsCrossingless D ↔ D.val.IsNoncrossingMatching := by
  rw [isCrossingless_iff_no_crossing, Equiv.Perm.isNoncrossingMatching_iff]
  refine ⟨fun h a c hac hca hlt ↦ ?_, fun h c₁ hc₁ c₂ hc₂ hx ↦ ?_⟩
  · have haD : (a, D.val a) ∈ D.arcs := mem_arcs_iff_lt_val.mpr ⟨hac.trans hca, rfl⟩
    by_cases hc : c = D.val c
    · rw [← hc] at hlt; exact lt_asymm hca hlt
    · rcases lt_or_gt_of_ne hc with hclt | hcgt
      · exact h (a, D.val a) haD (c, D.val c) (mem_arcs_iff_lt_val.mpr ⟨hclt, rfl⟩)
          ((areCrossing_def (a, D.val a) (c, D.val c)).mpr (Or.inl ⟨hac, hca, hlt⟩))
      · exact lt_irrefl c (hca.trans (hlt.trans hcgt))
  · rcases (areCrossing_def c₁ c₂).mp hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [← val_fst_eq_snd_of_mem_arcs hc₁] at h2 h3
      rw [← val_fst_eq_snd_of_mem_arcs hc₂] at h3; exact h h1 h2 h3
    · rw [← val_fst_eq_snd_of_mem_arcs hc₂] at h2 h3
      rw [← val_fst_eq_snd_of_mem_arcs hc₁] at h3; exact h h1 h2 h3

/-- Every crossingless chord diagram has genus zero (`γ(D) = 0`). -/
theorem genus_eq_zero_of_isCrossingless {D : PartialMatching n b} (hD : IsCrossingless D) :
    genus D = 0 := by
  classical
  rw [IsCrossingless] at hD; rw [genus_def, hD, modTwoRank_def]
  have hadj : (⊥ : SimpleGraph D.arcs).adjMatrix (ZMod 2) = 0 := by ext; simp [adjMatrix_apply]
  rw [hadj, Matrix.rank_zero, Nat.zero_div]
/-- The active edge count of the matching involution `D.val` equals the chord count `b`. -/
theorem involutionEdgeCount_val (D : PartialMatching n b) : involutionEdgeCount D.val = b := by
  have htwo := two_mul_involutionEdgeCount D.involutive
  have hcard : Fintype.card {x : Fin n // D.val x ≠ x} + D.isolated.card = n := by
    rw [Fintype.card_subtype, PartialMatching.isolated_def, add_comm]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : Fin n ↦ D.val x = x)
  have hiso := D.two_mul_add_card_isolated; omega
/-- On `[NeZero n]`, `D` is crossingless iff `finRotate n * D.val` has `b + 1` closed loops. -/
theorem isCrossingless_iff_orbitCount_finRotate_mul [NeZero n] {D : PartialMatching n b} :
    IsCrossingless D ↔ TauCeti.orbitCount (finRotate n * D.val) = b + 1 := by
  rw [isCrossingless_iff_isNoncrossingMatching,
    isNoncrossingMatching_iff_orbitCount_finRotate_mul D.involutive, involutionEdgeCount_val]
/-- Every crossingless chord diagram `D` on `[NeZero n]` has `b + 1` double-line closed loops. -/
theorem orbitCount_finRotate_mul_of_isCrossingless [NeZero n] {D : PartialMatching n b}
    (hD : IsCrossingless D) : TauCeti.orbitCount (finRotate n * D.val) = b + 1 :=
  isCrossingless_iff_orbitCount_finRotate_mul.mp hD

end CrossinglessChordDiagrams

/-! ### Unpaired bases, innermost/outermost chords, stems, and stem decomposition -/

section StemsAndStemDecomposition

variable {n b : ℕ}

/-- A base `x : Fin n` is **unpaired** in `D` when it is fixed by `D.val`. -/
def IsUnpairedBase (D : PartialMatching n b) (x : Fin n) : Prop := D.val x = x
/-- Decidable instance for `IsUnpairedBase`. -/
instance instDecidableIsUnpairedBase (D : PartialMatching n b) (x : Fin n) :
    Decidable (IsUnpairedBase D x) := inferInstanceAs (Decidable (D.val x = x))
/-- A base `x : Fin n` is **nested in a chord** `c = (ℓ, r)` when `ℓ < x < r`. -/
def IsNestedInChord (c : Fin n × Fin n) (x : Fin n) : Prop := c.1 < x ∧ x < c.2
/-- Decidable instance for `IsNestedInChord`. -/
instance instDecidableIsNestedInChord (c : Fin n × Fin n) (x : Fin n) :
    Decidable (IsNestedInChord c x) := inferInstanceAs (Decidable (c.1 < x ∧ x < c.2))
/-- A base `x : Fin n` is **nested in a segment** `S` when `x` lies strictly inside every chord
of `S` (equivalently, between the endpoints of the innermost chord of `S`). -/
def IsNestedInSegment (S : Finset (Fin n × Fin n)) (x : Fin n) : Prop :=
  ∀ c ∈ S, IsNestedInChord c x
/-- Decidable instance for `IsNestedInSegment`. -/
instance instDecidableIsNestedInSegment (S : Finset (Fin n × Fin n)) (x : Fin n) :
    Decidable (IsNestedInSegment S x) := inferInstanceAs (Decidable (∀ c ∈ S, IsNestedInChord c x))
/-- A base `x : Fin n` is **enclosed by a segment** `S` when `x` lies strictly inside at least one
chord of `S` (equivalently, between the endpoints of the outermost chord of `S`). -/
def IsEnclosedBySegment (S : Finset (Fin n × Fin n)) (x : Fin n) : Prop :=
  ∃ c ∈ S, IsNestedInChord c x
/-- Decidable instance for `IsEnclosedBySegment`. -/
instance instDecidableIsEnclosedBySegment (S : Finset (Fin n × Fin n)) (x : Fin n) :
    Decidable (IsEnclosedBySegment S x) :=
  inferInstanceAs (Decidable (∃ c ∈ S, IsNestedInChord c x))

/-- Every segment `S ∈ (segmentPartition D).parts` has an **innermost chord** `c_in ∈ S`. -/
theorem exists_innermost_chord_of_mem_segmentPartition {D : PartialMatching n b}
    {S : Finset (Fin n × Fin n)} (hS : S ∈ (segmentPartition D).parts) :
    ∃ c_in ∈ S, ∀ c ∈ S, c.1 ≤ c_in.1 ∧ c_in.2 ≤ c.2 := by
  have hSeg : IsSegment D S := mem_segmentPartition_iff.mp hS
  obtain ⟨c_in, hc_in, hmax⟩ := Finset.exists_max_image S (·.1) hSeg.1.1
  refine ⟨c_in, hc_in, fun c hc ↦ ⟨hmax c hc, ?_⟩⟩
  by_cases hcc : c = c_in; · subst hcc; exact le_rfl
  exact ((areNesting_def c c_in).mp (hSeg.1.2.2.1 c hc c_in hc_in hcc)).elim
    (fun ⟨_, _, hr⟩ ↦ hr.le) (fun ⟨h', _, _⟩ ↦ absurd (hmax c hc) (not_le.mpr h'))
/-- Every segment `S ∈ (segmentPartition D).parts` has an **outermost chord** `c_out ∈ S`. -/
theorem exists_outermost_chord_of_mem_segmentPartition {D : PartialMatching n b}
    {S : Finset (Fin n × Fin n)} (hS : S ∈ (segmentPartition D).parts) :
    ∃ c_out ∈ S, ∀ c ∈ S, c_out.1 ≤ c.1 ∧ c.2 ≤ c_out.2 := by
  have hSeg : IsSegment D S := mem_segmentPartition_iff.mp hS
  obtain ⟨c_out, hc_out, hmin⟩ := Finset.exists_min_image S (·.1) hSeg.1.1
  refine ⟨c_out, hc_out, fun c hc ↦ ⟨hmin c hc, ?_⟩⟩
  by_cases hcc : c = c_out; · subst hcc; exact le_rfl
  exact ((areNesting_def c_out c).mp (hSeg.1.2.2.1 c_out hc_out c hc (Ne.symm hcc))).elim
    (fun ⟨_, _, hr⟩ ↦ hr.le) (fun ⟨h', _, _⟩ ↦ absurd (hmin c hc) (not_le.mpr h'))
/-- A base `x` is nested in `S` iff `x` lies strictly between the endpoints of `c_in ∈ S`. -/
theorem isNestedInSegment_iff_innermost {S : Finset (Fin n × Fin n)} {c_in : Fin n × Fin n}
    (hc_in : c_in ∈ S) (hinner : ∀ c ∈ S, c.1 ≤ c_in.1 ∧ c_in.2 ≤ c.2) (x : Fin n) :
    IsNestedInSegment S x ↔ IsNestedInChord c_in x :=
  ⟨fun h ↦ h c_in hc_in, fun ⟨hl, hr⟩ c hc ↦
    ⟨(hinner c hc).1.trans_lt hl, hr.trans_le (hinner c hc).2⟩⟩
/-- A base `x` is enclosed by `S` iff `x` lies strictly between the endpoints of `c_out ∈ S`. -/
theorem isEnclosedBySegment_iff_outermost {S : Finset (Fin n × Fin n)} {c_out : Fin n × Fin n}
    (hc_out : c_out ∈ S) (houter : ∀ c ∈ S, c_out.1 ≤ c.1 ∧ c.2 ≤ c_out.2) (x : Fin n) :
    IsEnclosedBySegment S x ↔ IsNestedInChord c_out x :=
  ⟨fun ⟨c, hc, hl, hr⟩ ↦ ⟨(houter c hc).1.trans_lt hl, hr.trans_le (houter c hc).2⟩,
    fun h ↦ ⟨c_out, hc_out, h⟩⟩

/-- A **stem** in `D` is a nonempty nested set of chords in `D.arcs` with directly adjacent
endpoints for consecutive chords (`c₂.1 = c₁.1 + 1` and `c₁.2 = c₂.2 + 1`). -/
def IsStem (D : PartialMatching n b) (S : Finset (Fin n × Fin n)) : Prop :=
  S.Nonempty ∧ S ⊆ D.arcs ∧ (∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → AreNesting c₁ c₂) ∧
    ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁.1 < c₂.1 → (∀ c ∈ S, c.1 ≤ c₁.1 ∨ c₂.1 ≤ c.1) →
      c₂.1.1 = c₁.1.1 + 1 ∧ c₁.2.1 = c₂.2.1 + 1
/-- Every stem in `D` is an unobstructed nesting, hence contained in a unique segment of `D`. -/
theorem IsStem.isUnobstructedNesting {D : PartialMatching n b} {S : Finset (Fin n × Fin n)}
    (hS : IsStem D S) : IsUnobstructedNesting D S := by
  refine (isUnobstructedNesting_def D S).mpr
    ⟨hS.1, hS.2.1, hS.2.2.1, fun c₁ hc₁ c₂ hc₂ hlt hconsec hobs ↦ ?_⟩
  obtain ⟨hl, hr⟩ := hS.2.2.2 c₁ hc₁ c₂ hc₂ hlt hconsec
  have hr21 : c₂.2 < c₁.2 := Fin.lt_def.mpr (by omega)
  rcases (isChordObstructed_def D c₁ c₂).mp hobs with ⟨_, _, hmem | hmem⟩ <;>
    (simp only [mem_chordBetweenSet_iff, Set.uIoo_of_lt hlt, Set.uIoo_of_gt hr21,
      Set.mem_Ioo, Fin.lt_def] at hmem; omega)
/-- Immediate stem step: `c₁, c₂ ∈ D.arcs` with `c₂.1 = c₁.1 + 1` and `c₁.2 = c₂.2 + 1`. -/
def StemStep (D : PartialMatching n b) (c₁ c₂ : Fin n × Fin n) : Prop :=
  c₁ ∈ D.arcs ∧ c₂ ∈ D.arcs ∧ c₂.1.1 = c₁.1.1 + 1 ∧ c₁.2.1 = c₂.2.1 + 1
/-- Every immediate stem step is an unobstructed segment step (`SegStep`). -/
theorem StemStep.segStep {D : PartialMatching n b} {c₁ c₂ : Fin n × Fin n}
    (h : StemStep D c₁ c₂) : SegStep D c₁ c₂ := by
  have hl : c₁.1 < c₂.1 := Fin.lt_def.mpr (by have := h.2.2.1; omega)
  have hr : c₂.2 < c₁.2 := Fin.lt_def.mpr (by have := h.2.2.2; omega)
  refine (segStep_def D c₁ c₂).mpr ⟨h.1, h.2.1, hl, hr, fun hobs ↦ ?_⟩
  rcases (isChordObstructed_def D c₁ c₂).mp hobs with ⟨_, _, hmem | hmem⟩ <;>
    (simp only [mem_chordBetweenSet_iff, Set.uIoo_of_lt hl, Set.uIoo_of_gt hr,
      Set.mem_Ioo, Fin.lt_def] at hmem; have := h.2.2.1; have := h.2.2.2; omega)
/-- Setoid generated by `StemStep D`, whose classes on any segment `S` are its maximal stems. -/
def stemSetoid (D : PartialMatching n b) : Setoid (Fin n × Fin n) :=
  ⟨Relation.EqvGen (StemStep D), ⟨fun _ ↦ Relation.EqvGen.refl _,
    fun h ↦ Relation.EqvGen.symm _ _ h, fun h1 h2 ↦ Relation.EqvGen.trans _ _ _ h1 h2⟩⟩
/-- Characterization of `(stemSetoid D).r`. -/
@[simp] theorem stemSetoid_r_iff (D : PartialMatching n b) (c₁ c₂ : Fin n × Fin n) :
    (stemSetoid D).r c₁ c₂ ↔ Relation.EqvGen (StemStep D) c₁ c₂ := Iff.rfl
/-- Canonical `Finpartition` of `S` into `StemStep` equivalence classes. -/
noncomputable def stemPartitionOfSegment (D : PartialMatching n b)
    (S : Finset (Fin n × Fin n)) : Finpartition S := by
  classical exact Finpartition.ofSetSetoid (stemSetoid D) S
private theorem rtc_stemStep_confluence_left {D : PartialMatching n b} {a c e : Fin n × Fin n}
    (h1 : Relation.ReflTransGen (StemStep D) a e) (h2 : Relation.ReflTransGen (StemStep D) c e) :
    Relation.ReflTransGen (StemStep D) a c ∨ Relation.ReflTransGen (StemStep D) c a := by
  induction h2 generalizing a with
  | refl => exact Or.inl h1
  | @tail d w hcd hdw ih =>
    rcases Relation.ReflTransGen.cases_tail h1 with rfl | ⟨u, hau, huw⟩
    · exact Or.inr (hcd.tail hdw)
    · have hu : u = d := segStep_unique_left huw.segStep hdw.segStep; subst hu; exact ih hau
private theorem rtc_stemStep_confluence_right {D : PartialMatching n b} {a c e : Fin n × Fin n}
    (h1 : Relation.ReflTransGen (StemStep D) e a) (h2 : Relation.ReflTransGen (StemStep D) e c) :
    Relation.ReflTransGen (StemStep D) a c ∨ Relation.ReflTransGen (StemStep D) c a := by
  induction h1 generalizing c with
  | refl => exact Or.inl h2
  | @tail d w _ hdw ih =>
    rcases ih h2 with hdc | hcd
    · rcases Relation.ReflTransGen.cases_head hdc with rfl | ⟨u, hdu, huc⟩
      · exact Or.inr (Relation.ReflTransGen.single hdw)
      · have hw : w = u := segStep_unique_right hdw.segStep hdu.segStep; subst hw; exact Or.inl huc
    · exact Or.inr (hcd.tail hdw)
private theorem eqvGen_stemStep_iff_rtc {D : PartialMatching n b} {x y : Fin n × Fin n} :
    Relation.EqvGen (StemStep D) x y ↔
      Relation.ReflTransGen (StemStep D) x y ∨ Relation.ReflTransGen (StemStep D) y x := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | rel _ _ hac => exact Or.inl (Relation.ReflTransGen.single hac)
    | refl _ => exact Or.inl Relation.ReflTransGen.refl
    | symm _ _ _ ih => exact Or.symm ih
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact rtc_stemStep_confluence_left h1 h2
      · exact rtc_stemStep_confluence_right h1 h2
      · exact Or.inr (h2.trans h1)
  · rintro (h | h) <;> induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hbc ih => first
      | exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hbc)
      | exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hbc)) ih
private theorem eqvGen_stemStep_imp_eqvGen_segStep {D : PartialMatching n b}
    {x y : Fin n × Fin n} (h : Relation.EqvGen (StemStep D) x y) :
    Relation.EqvGen (SegStep D) x y := by
  induction h with
  | rel _ _ hab => exact Relation.EqvGen.rel _ _ hab.segStep
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
private theorem rtc_stemStep_strict {D : PartialMatching n b} {x y : Fin n × Fin n}
    (h : Relation.ReflTransGen (StemStep D) x y) (hne : x ≠ y) :
    x ∈ D.arcs ∧ y ∈ D.arcs ∧ x.1 < y.1 ∧ y.2 < x.2 := by
  induction h with
  | refl => exact (hne rfl).elim
  | @tail u v _ huv ih =>
    obtain ⟨hu, hv, hl, hr, _⟩ := (segStep_def D u v).mp huv.segStep
    rcases eq_or_ne x u with rfl | hxu
    · exact ⟨hu, hv, hl, hr⟩
    · obtain ⟨hx, _, hxl, hxr⟩ := ih hxu; exact ⟨hx, hv, hxl.trans hl, hr.trans hxr⟩
private theorem eqvGen_stemStep_of_isStem {D : PartialMatching n b} {T : Finset (Fin n × Fin n)}
    (hT : IsStem D T) {x y : Fin n × Fin n} (hxT : x ∈ T) (hyT : y ∈ T) :
    Relation.EqvGen (StemStep D) x y := by
  have hrtc : ∀ {a c}, a ∈ T → c ∈ T → a.1 < c.1 → Relation.ReflTransGen (StemStep D) a c := by
    intro a c haT hcT hac
    suffices hchain : ∀ (m : ℕ) (u : Fin n × Fin n), u ∈ T → u.1 < c.1 → c.1.1 - u.1.1 = m →
        Relation.ReflTransGen (StemStep D) u c from hchain _ a haT hac rfl
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro u huT huc hm
      obtain ⟨z, hz_mem, hz_min⟩ := Finset.exists_min_image (T.filter fun w ↦ u.1 < w.1) (·.1)
        ⟨c, Finset.mem_filter.mpr ⟨hcT, huc⟩⟩
      obtain ⟨hzT, huz⟩ := Finset.mem_filter.mp hz_mem
      obtain ⟨hg1, hg2⟩ := hT.2.2.2 u huT z hzT huz fun w hwT ↦
        if h : u.1 < w.1 then Or.inr (hz_min w (Finset.mem_filter.mpr ⟨hwT, h⟩))
        else Or.inl (not_lt.mp h)
      have hstep : StemStep D u z := ⟨hT.2.1 huT, hT.2.1 hzT, hg1, hg2⟩
      by_cases hzc : z = c; · subst hzc; exact Relation.ReflTransGen.single hstep
      have hzc_lt : z.1 < c.1 := (hz_min c (Finset.mem_filter.mpr ⟨hcT, huc⟩)).lt_of_ne
        (fst_ne_fst_of_mem_arcs_ne (hT.2.1 hzT) (hT.2.1 hcT) hzc)
      exact (Relation.ReflTransGen.single hstep).trans
        (ih _ (by rw [Fin.lt_def] at hzc_lt; omega) z hzT hzc_lt rfl)
  by_cases hxy : x = y; · subst hxy; exact Relation.EqvGen.refl _
  exact (lt_or_gt_of_ne (fst_ne_fst_of_mem_arcs_ne (hT.2.1 hxT) (hT.2.1 hyT) hxy)).elim
    (fun h ↦ eqvGen_stemStep_iff_rtc.mpr (Or.inl (hrtc hxT hyT h)))
    (fun h ↦ eqvGen_stemStep_iff_rtc.mpr (Or.inr (hrtc hyT hxT h)))
/-- On any single stem `S` and unpaired base `x`, `IsEnclosedBySegment` and `IsNestedInSegment`
coincide. -/
theorem isEnclosedBySegment_iff_isNestedInSegment_of_isStem {D : PartialMatching n b}
    {S : Finset (Fin n × Fin n)} (hS : IsStem D S) {x : Fin n} (hx : IsUnpairedBase D x) :
    IsEnclosedBySegment S x ↔ IsNestedInSegment S x := by
  have hstep_iff : ∀ {u v}, StemStep D u v → (IsNestedInChord u x ↔ IsNestedInChord v x) := by
    rintro u v ⟨_, hvD, hl, hr⟩
    have hx1 : x ≠ v.1 := fun h ↦ (left_lt_right_of_mem_arcs hvD).ne'
      (val_fst_eq_snd_of_mem_arcs hvD ▸ h ▸ hx)
    have hx2 : x ≠ v.2 := fun h ↦ (left_lt_right_of_mem_arcs hvD).ne
      (val_snd_eq_fst_of_mem_arcs hvD ▸ h ▸ hx)
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(Fin.le_def.mpr (by rw [Fin.lt_def] at h1; omega)).lt_of_ne hx1.symm,
      (Fin.le_def.mpr (by rw [Fin.lt_def] at h2; omega)).lt_of_ne hx2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Fin.lt_def.mpr (by rw [Fin.lt_def] at h1; omega),
        Fin.lt_def.mpr (by rw [Fin.lt_def] at h2; omega)⟩⟩
  have heqv_iff : ∀ {u v}, Relation.EqvGen (StemStep D) u v →
      (IsNestedInChord u x ↔ IsNestedInChord v x) := fun h ↦ by
    induction h with
    | rel _ _ hab => exact hstep_iff hab
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact ⟨fun ⟨c₀, hc₀, h₀⟩ c hc ↦ (heqv_iff (eqvGen_stemStep_of_isStem hS hc₀ hc)).mp h₀,
    fun h ↦ let ⟨c₀, hc₀⟩ := hS.1; ⟨c₀, hc₀, h c₀ hc₀⟩⟩
private theorem maximal_isStem_stemClass {D : PartialMatching n b} {S : Finset (Fin n × Fin n)}
    (hS : S ∈ (segmentPartition D).parts) {a : Fin n × Fin n} (haS : a ∈ S) :
    Maximal (IsStem D)
      (@Finset.filter _ (fun c ↦ (stemSetoid D).r a c) (Classical.decPred _) S) := by
  classical
  set Ta := @Finset.filter _ (fun c ↦ (stemSetoid D).r a c) (Classical.decPred _) S
  have hS_sub := (segmentPartition D).le hS
  have hmem (c) : c ∈ Ta ↔ c ∈ S ∧ Relation.EqvGen (StemStep D) a c := by
    simp only [Ta, Finset.mem_filter, stemSetoid_r_iff]
  have hstem : IsStem D Ta := by
    refine ⟨⟨a, (hmem a).mpr ⟨haS, Relation.EqvGen.refl _⟩⟩,
      fun c hc ↦ hS_sub ((hmem c).mp hc).1, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_,
      fun c₁ hc₁ c₂ hc₂ hlt hconsec ↦ ?_⟩
    · obtain ⟨hc1S, hr1⟩ := (hmem c₁).mp hc₁; obtain ⟨hc2S, hr2⟩ := (hmem c₂).mp hc₂
      rcases eqvGen_stemStep_iff_rtc.mp
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr1) hr2) with h12 | h21
      · obtain ⟨_, _, hl, hr⟩ := rtc_stemStep_strict h12 hne
        exact (areNesting_def c₁ c₂).mpr (Or.inl ⟨hl, left_lt_right_of_mem_arcs (hS_sub hc2S), hr⟩)
      · obtain ⟨_, _, hl, hr⟩ := rtc_stemStep_strict h21 hne.symm
        exact (areNesting_def c₁ c₂).mpr (Or.inr ⟨hl, left_lt_right_of_mem_arcs (hS_sub hc1S), hr⟩)
    · obtain ⟨_, hr1⟩ := (hmem c₁).mp hc₁; obtain ⟨_, hr2⟩ := (hmem c₂).mp hc₂
      rcases eqvGen_stemStep_iff_rtc.mp
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hr1) hr2) with h12 | h21
      · rcases Relation.ReflTransGen.cases_tail h12 with rfl | ⟨u, h1u, huc2⟩
        · exact absurd hlt (lt_irrefl _)
        · rcases eq_or_ne c₁ u with rfl | hne1u
          · exact ⟨huc2.2.2.1, huc2.2.2.2⟩
          · obtain ⟨_, huD, hl1u, _⟩ := rtc_stemStep_strict h1u hne1u
            have hau := Relation.EqvGen.trans _ _ _ hr1 (eqvGen_stemStep_iff_rtc.mpr (Or.inl h1u))
            have huS := (mem_part_segmentPartition_iff hS haS u).mpr
              ⟨huD, eqvGen_stemStep_imp_eqvGen_segStep hau⟩
            exact (hconsec u ((hmem u).mpr ⟨huS, hau⟩)).elim (fun hle ↦ (hle.not_gt hl1u).elim)
              (fun hge ↦ (hge.not_gt (Fin.lt_def.mpr (by have := huc2.2.2.1; omega))).elim)
      · exact absurd hlt (lt_asymm (rtc_stemStep_strict h21 (fun h ↦ lt_irrefl _ (h ▸ hlt))).2.2.1)
  refine ⟨hstem, fun U hU hTaU c hcU ↦ ?_⟩
  have hac := eqvGen_stemStep_of_isStem hU (hTaU ((hmem a).mpr ⟨haS, Relation.EqvGen.refl _⟩)) hcU
  exact (hmem c).mpr ⟨(mem_part_segmentPartition_iff hS haS c).mpr
    ⟨hU.2.1 hcU, eqvGen_stemStep_imp_eqvGen_segStep hac⟩, hac⟩
/-- **Segments are composed of stems**: every part of `stemPartitionOfSegment D S` is a stem. -/
theorem isStem_of_mem_stemPartitionOfSegment {D : PartialMatching n b}
    {S T : Finset (Fin n × Fin n)} (hS : S ∈ (segmentPartition D).parts)
    (hT : T ∈ (stemPartitionOfSegment D S).parts) : IsStem D T := by
  classical
  simp only [stemPartitionOfSegment, Finpartition.ofSetSetoid_parts, mem_image] at hT
  rcases hT with ⟨a, haS, rfl⟩; exact (maximal_isStem_stemClass hS haS).prop
/-- Parts of `stemPartitionOfSegment D S` on a segment `S` are its maximal stems. -/
theorem mem_stemPartitionOfSegment_iff {D : PartialMatching n b}
    {S T : Finset (Fin n × Fin n)} (hS : S ∈ (segmentPartition D).parts) :
    T ∈ (stemPartitionOfSegment D S).parts ↔ T ⊆ S ∧ Maximal (IsStem D) T := by
  refine ⟨fun hT ↦ ⟨(stemPartitionOfSegment D S).le hT, ?_⟩, fun ⟨hTS, hmax⟩ ↦ ?_⟩
  · classical
    simp only [stemPartitionOfSegment, Finpartition.ofSetSetoid_parts, mem_image] at hT
    rcases hT with ⟨a, haS, rfl⟩; exact maximal_isStem_stemClass hS haS
  · obtain ⟨c₀, hc₀T⟩ := hmax.prop.1
    obtain ⟨P, hP, hc₀P⟩ := (stemPartitionOfSegment D S).exists_mem (hTS hc₀T)
    have hTP : T ⊆ P := by
      classical
      have hPm := hP
      simp only [stemPartitionOfSegment, Finpartition.ofSetSetoid_parts, Finset.mem_image] at hPm
      rcases hPm with ⟨a, _, rfl⟩; rw [Finset.mem_filter, stemSetoid_r_iff] at hc₀P
      exact fun c hcT ↦ Finset.mem_filter.mpr ⟨hTS hcT,
        Relation.EqvGen.trans _ _ _ hc₀P.2 (eqvGen_stemStep_of_isStem hmax.prop hc₀T hcT)⟩
    rwa [Finset.Subset.antisymm hTP (hmax.2 (isStem_of_mem_stemPartitionOfSegment hS hP) hTP)]

end StemsAndStemDecomposition

/-! ### Segment nesting partial order and crossingless segment trichotomy -/

section SegmentNestingOrder

variable {n b : ℕ}

/-- `S'` is **nested in** `S` when every `c' ∈ S'` lies strictly inside every `c ∈ S`. -/
def SegmentNestedIn (S' S : Finset (Fin n × Fin n)) : Prop :=
  ∀ c' ∈ S', ∀ c ∈ S, c.1 < c'.1 ∧ c'.2 < c.2
/-- Decidable instance for `SegmentNestedIn`. -/
instance instDecidableSegmentNestedIn (S' S : Finset (Fin n × Fin n)) :
    Decidable (SegmentNestedIn S' S) :=
  inferInstanceAs (Decidable (∀ c' ∈ S', ∀ c ∈ S, c.1 < c'.1 ∧ c'.2 < c.2))

/-- Strict segment nesting `SegmentNestedIn` is irreflexive on nonempty sets of chords. -/
theorem SegmentNestedIn.irrefl {S : Finset (Fin n × Fin n)} (hne : S.Nonempty) :
    ¬ SegmentNestedIn S S := fun h ↦ let ⟨c, hc⟩ := hne; lt_irrefl _ (h c hc c hc).1

/-- Strict segment nesting `SegmentNestedIn` is transitive across nonempty middle sets. -/
theorem SegmentNestedIn.trans {S₁ S₂ S₃ : Finset (Fin n × Fin n)} (hne₂ : S₂.Nonempty)
    (h₁₂ : SegmentNestedIn S₁ S₂) (h₂₃ : SegmentNestedIn S₂ S₃) : SegmentNestedIn S₁ S₃ :=
  let ⟨c₂, hc₂⟩ := hne₂
  fun c₁ hc₁ c₃ hc₃ ↦ ⟨(h₂₃ c₂ hc₂ c₃ hc₃).1.trans (h₁₂ c₁ hc₁ c₂ hc₂).1,
    (h₁₂ c₁ hc₁ c₂ hc₂).2.trans (h₂₃ c₂ hc₂ c₃ hc₃).2⟩

/-- Every part of `segmentPartition D` is nonempty. -/
theorem nonempty_of_mem_segmentPartition {D : PartialMatching n b} {S : Finset (Fin n × Fin n)}
    (hS : S ∈ (segmentPartition D).parts) : S.Nonempty := (mem_segmentPartition_iff.mp hS).1.1

/-- Partial order on `(segmentPartition D).parts` with `S < S'` iff `SegmentNestedIn S'.1 S.1`. -/
@[instance_reducible] def segmentNestingPartialOrder (D : PartialMatching n b) :
    PartialOrder (segmentPartition D).parts where
  le S S' := S = S' ∨ SegmentNestedIn S'.1 S.1
  lt S S' := SegmentNestedIn S'.1 S.1
  le_refl _ := Or.inl rfl
  le_trans S₁ S₂ S₃ h₁₂ h₂₃ := by
    rcases h₁₂ with rfl | h₁₂; · exact h₂₃
    rcases h₂₃ with rfl | h₂₃; · exact Or.inr h₁₂
    exact Or.inr (h₂₃.trans (nonempty_of_mem_segmentPartition S₂.2) h₁₂)
  lt_iff_le_not_ge S₁ S₂ := by
    refine ⟨fun hlt ↦ ⟨Or.inr hlt, ?_⟩, fun ⟨h, hn⟩ ↦ h.resolve_left (fun e ↦ hn (e ▸ Or.inl rfl))⟩
    rintro (rfl | hgt)
    · exact SegmentNestedIn.irrefl (nonempty_of_mem_segmentPartition S₂.2) hlt
    · exact SegmentNestedIn.irrefl (nonempty_of_mem_segmentPartition S₂.2)
        (hlt.trans (nonempty_of_mem_segmentPartition S₁.2) hgt)
  le_antisymm S₁ S₂ h₁₂ h₂₁ := by
    rcases h₁₂ with rfl | h₁₂; · rfl
    rcases h₂₁ with rfl | h₂₁; · rfl
    exact absurd (h₁₂.trans (nonempty_of_mem_segmentPartition S₁.2) h₂₁)
      (SegmentNestedIn.irrefl (nonempty_of_mem_segmentPartition S₂.2))
private theorem endpoint_in_segment_of_mem_chordBetweenSet {D : PartialMatching n b}
    {S : Finset (Fin n × Fin n)} (hS : S ∈ (segmentPartition D).parts)
    {c₁ c₂ : Fin n × Fin n} (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S) {x : Fin n}
    (hx : D.val x ≠ x) (hmem : x ∈ chordBetweenSet c₁ c₂) : ∃ c ∈ S, x = c.1 ∨ x = c.2 := by
  have hSeg : IsSegment D S := mem_segmentPartition_iff.mp hS
  by_contra! hne_end
  rcases (mem_chordBetweenSet_iff c₁ c₂ x).mp hmem with hxL | hxR
  · obtain ⟨u, huS, v, hvS, hux, hxv⟩ : ∃ u ∈ S, ∃ v ∈ S, u.1 < x ∧ x < v.1 := by
      rcases lt_trichotomy c₁.1 c₂.1 with hlt | heq | hgt
      · rw [Set.uIoo_of_lt hlt] at hxL; exact ⟨c₁, hc₁, c₂, hc₂, hxL.1, hxL.2⟩
      · rw [heq] at hxL; simp at hxL
      · rw [Set.uIoo_of_gt hgt] at hxL; exact ⟨c₂, hc₂, c₁, hc₁, hxL.1, hxL.2⟩
    obtain ⟨a, ha_m, ha_max⟩ := Finset.exists_max_image (S.filter fun c ↦ c.1 < x) (·.1)
      ⟨u, Finset.mem_filter.mpr ⟨huS, hux⟩⟩
    obtain ⟨d, hd_m, hd_min⟩ := Finset.exists_min_image (S.filter fun c ↦ x < c.1) (·.1)
      ⟨v, Finset.mem_filter.mpr ⟨hvS, hxv⟩⟩
    obtain ⟨haS, hax⟩ := Finset.mem_filter.mp ha_m; obtain ⟨hdS, hxd⟩ := Finset.mem_filter.mp hd_m
    refine hSeg.1.2.2.2 a haS d hdS (hax.trans hxd) (fun c hcS ↦ ?_)
      ((isChordObstructed_iff_exists_nonfixed D a d).mpr ⟨x, (mem_chordBetweenSet_iff a d x).mpr
        (Or.inl (Set.uIoo_of_lt (hax.trans hxd) ▸ ⟨hax, hxd⟩)), hx⟩)
    exact (lt_or_gt_of_ne (hne_end c hcS).1.symm).elim
      (fun hcx ↦ Or.inl (ha_max c (Finset.mem_filter.mpr ⟨hcS, hcx⟩)))
      (fun hxc ↦ Or.inr (hd_min c (Finset.mem_filter.mpr ⟨hcS, hxc⟩)))
  · obtain ⟨u, huS, v, hvS, hxu, hvx⟩ : ∃ u ∈ S, ∃ v ∈ S, x < u.2 ∧ v.2 < x := by
      rcases lt_trichotomy c₁.2 c₂.2 with hlt | heq | hgt
      · rw [Set.uIoo_of_lt hlt] at hxR; exact ⟨c₂, hc₂, c₁, hc₁, hxR.2, hxR.1⟩
      · rw [heq] at hxR; simp at hxR
      · rw [Set.uIoo_of_gt hgt] at hxR; exact ⟨c₁, hc₁, c₂, hc₂, hxR.2, hxR.1⟩
    obtain ⟨a, ha_m, ha_max⟩ := Finset.exists_max_image (S.filter fun c ↦ x < c.2) (·.1)
      ⟨u, Finset.mem_filter.mpr ⟨huS, hxu⟩⟩
    obtain ⟨d, hd_m, hd_min⟩ := Finset.exists_min_image (S.filter fun c ↦ c.2 < x) (·.1)
      ⟨v, Finset.mem_filter.mpr ⟨hvS, hvx⟩⟩
    obtain ⟨haS, hxa⟩ := Finset.mem_filter.mp ha_m; obtain ⟨hdS, hdx⟩ := Finset.mem_filter.mp hd_m
    have had : a.1 < d.1 := ((areNesting_def a d).mp
      (hSeg.1.2.2.1 a haS d hdS (fun h ↦ lt_irrefl _ (h ▸ hdx.trans hxa)))).elim
      (fun ⟨hl, _, _⟩ ↦ hl) (fun ⟨_, _, hr⟩ ↦ absurd (hdx.trans hxa) (lt_asymm hr))
    refine hSeg.1.2.2.2 a haS d hdS had (fun c hcS ↦ ?_)
      ((isChordObstructed_iff_exists_nonfixed D a d).mpr ⟨x, (mem_chordBetweenSet_iff a d x).mpr
        (Or.inr (Set.uIoo_of_gt (hdx.trans hxa) ▸ ⟨hdx, hxa⟩)), hx⟩)
    exact (lt_or_gt_of_ne (hne_end c hcS).2.symm).elim
      (fun hcx ↦ Or.inr (hd_min c (Finset.mem_filter.mpr ⟨hcS, hcx⟩)))
      (fun hxc ↦ Or.inl (ha_max c (Finset.mem_filter.mpr ⟨hcS, hxc⟩)))
private theorem segmentNestedIn_of_mem_nested {D : PartialMatching n b} (hD : IsCrossingless D)
    {S₁ S₂ : Finset (Fin n × Fin n)} (hS₁ : S₁ ∈ (segmentPartition D).parts)
    (hS₂ : S₂ ∈ (segmentPartition D).parts) (hne : S₁ ≠ S₂) {a₀ b₀ : Fin n × Fin n}
    (ha₀ : a₀ ∈ S₁) (hb₀ : b₀ ∈ S₂) (hl0 : a₀.1 < b₀.1) (hr0 : b₀.2 < a₀.2) :
    SegmentNestedIn S₂ S₁ := by
  have hno := isCrossingless_iff_no_crossing.mp hD
  have hS₁_sub := (segmentPartition D).le hS₁; have hS₂_sub := (segmentPartition D).le hS₂
  have hdisj := (segmentPartition D).disjoint hS₁ hS₂ hne
  have hno_obs : ∀ {T : Finset (Fin n × Fin n)} (hT : T ∈ (segmentPartition D).parts)
      {u v c : Fin n × Fin n}, u ∈ T → v ∈ T → c ∈ D.arcs → c ∉ T →
      ¬ (c.1 ∈ chordBetweenSet u v ∨ c.2 ∈ chordBetweenSet u v) := by
    intro T hT u v c hu hv hcD hcT hmem; have hT_sub := (segmentPartition D).le hT
    rcases hmem with h1 | h2
    · obtain ⟨c', hc'T, h | h⟩ := endpoint_in_segment_of_mem_chordBetweenSet hT hu hv
        (val_fst_eq_snd_of_mem_arcs hcD ▸ (left_lt_right_of_mem_arcs hcD).ne') h1
      · exact hcT (Prod.ext h ((val_fst_eq_snd_of_mem_arcs hcD).symm.trans
          (h ▸ val_fst_eq_snd_of_mem_arcs (hT_sub hc'T))) ▸ hc'T)
      · exact fst_ne_snd_of_mem_arcs hcD (hT_sub hc'T) h
    · obtain ⟨c', hc'T, h | h⟩ := endpoint_in_segment_of_mem_chordBetweenSet hT hu hv
        (val_snd_eq_fst_of_mem_arcs hcD ▸ (left_lt_right_of_mem_arcs hcD).ne) h2
      · exact fst_ne_snd_of_mem_arcs (hT_sub hc'T) hcD h.symm
      · exact hcT (Prod.ext ((val_snd_eq_fst_of_mem_arcs hcD).symm.trans
          (h ▸ val_snd_eq_fst_of_mem_arcs (hT_sub hc'T))) h ▸ hc'T)
  have huIoo {p q x : Fin n} (h : p < x ∧ x < q) : x ∈ Set.uIoo p q :=
    Set.uIoo_of_lt (h.1.trans h.2) ▸ h
  have huIoo' {p q x : Fin n} (h : q < x ∧ x < p) : x ∈ Set.uIoo p q :=
    Set.uIoo_of_gt (h.1.trans h.2) ▸ h
  have hb0_in : ∀ c₁ ∈ S₁, c₁.1 < b₀.1 ∧ b₀.2 < c₁.2 := fun c₁ hc₁ ↦ by
    have hb0_nS₁ := Finset.disjoint_left.mp hdisj.symm hb₀
    rcases chord_relation_trichotomy (hS₁_sub hc₁) (hS₂_sub hb₀)
      (fun h ↦ Finset.disjoint_left.mp hdisj hc₁ (h ▸ hb₀)) with hc | hn | hi
    · exact absurd hc (hno _ (hS₁_sub hc₁) _ (hS₂_sub hb₀))
    · rcases (areNesting_def c₁ b₀).mp hn with ⟨h1, _, h3⟩ | ⟨h1, _, _⟩
      · exact ⟨h1, h3⟩
      · exact (hno_obs hS₁ ha₀ hc₁ (hS₂_sub hb₀) hb0_nS₁ (Or.inl (Or.inl (huIoo ⟨hl0, h1⟩)))).elim
    · rcases (areIndependent_def c₁ b₀).mp hi with ⟨_, h2, h3⟩ | ⟨h1, h2, _⟩
      · exact (hno_obs hS₁ ha₀ hc₁ (hS₂_sub hb₀) hb0_nS₁
          (Or.inl (Or.inr (huIoo' ⟨h2, h3.trans hr0⟩)))).elim
      · exact (hno_obs hS₁ ha₀ hc₁ (hS₂_sub hb₀) hb0_nS₁
          (Or.inr (Or.inl (huIoo ⟨hl0.trans h1, h2⟩)))).elim
  intro c₂ hc₂ c₁ hc₁; obtain ⟨hl1, hr1⟩ := hb0_in c₁ hc₁
  have hc₁_nS₂ := Finset.disjoint_left.mp hdisj hc₁
  rcases chord_relation_trichotomy (hS₁_sub hc₁) (hS₂_sub hc₂)
    (fun h ↦ hc₁_nS₂ (h ▸ hc₂)) with hc | hn | hi
  · exact absurd hc (hno _ (hS₁_sub hc₁) _ (hS₂_sub hc₂))
  · rcases (areNesting_def c₁ c₂).mp hn with ⟨h1, _, h3⟩ | ⟨h1, _, _⟩
    · exact ⟨h1, h3⟩
    · exact (hno_obs hS₂ hc₂ hb₀ (hS₁_sub hc₁) hc₁_nS₂ (Or.inl (Or.inl (huIoo ⟨h1, hl1⟩)))).elim
  · have hb0_lt := left_lt_right_of_mem_arcs (hS₂_sub hb₀)
    rcases (areIndependent_def c₁ c₂).mp hi with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
    · exact (hno_obs hS₂ hb₀ hc₂ (hS₁_sub hc₁) hc₁_nS₂
        (Or.inr (Or.inl (huIoo ⟨hb0_lt.trans hr1, h2⟩)))).elim
    · exact (hno_obs hS₂ hc₂ hb₀ (hS₁_sub hc₁) hc₁_nS₂
        (Or.inl (Or.inr (huIoo ⟨h2, hl1.trans hb0_lt⟩)))).elim

/-- **Segment trichotomy in crossingless diagrams**: distinct segments `S₁ ≠ S₂` of a crossingless
diagram `D` satisfy `SegmentNestedIn S₁ S₂`, `SegmentNestedIn S₂ S₁`, or are independent. -/
theorem segment_trichotomy_of_isCrossingless {D : PartialMatching n b}
    (hD : IsCrossingless D) {S₁ S₂ : Finset (Fin n × Fin n)}
    (hS₁ : S₁ ∈ (segmentPartition D).parts) (hS₂ : S₂ ∈ (segmentPartition D).parts)
    (hne : S₁ ≠ S₂) :
    SegmentNestedIn S₁ S₂ ∨ SegmentNestedIn S₂ S₁ ∨
      (∀ c₁ ∈ S₁, ∀ c₂ ∈ S₂, AreIndependent c₁ c₂) := by
  have hno := isCrossingless_iff_no_crossing.mp hD
  have hS₁_sub := (segmentPartition D).le hS₁; have hS₂_sub := (segmentPartition D).le hS₂
  have hdisj := (segmentPartition D).disjoint hS₁ hS₂ hne
  obtain ⟨a₀, ha₀⟩ := nonempty_of_mem_segmentPartition hS₁
  obtain ⟨b₀, hb₀⟩ := nonempty_of_mem_segmentPartition hS₂
  rcases chord_relation_trichotomy (hS₁_sub ha₀) (hS₂_sub hb₀)
    (fun h ↦ Finset.disjoint_left.mp hdisj ha₀ (h ▸ hb₀)) with hcross | hnest | hind
  · exact absurd hcross (hno _ (hS₁_sub ha₀) _ (hS₂_sub hb₀))
  · rcases (areNesting_def a₀ b₀).mp hnest with ⟨hl0, _, hr0⟩ | ⟨hl0, _, hr0⟩
    · exact Or.inr (Or.inl (segmentNestedIn_of_mem_nested hD hS₁ hS₂ hne ha₀ hb₀ hl0 hr0))
    · exact Or.inl (segmentNestedIn_of_mem_nested hD hS₂ hS₁ hne.symm hb₀ ha₀ hl0 hr0)
  · refine Or.inr (Or.inr fun a ha c hc ↦ ?_)
    rcases chord_relation_trichotomy (hS₁_sub ha) (hS₂_sub hc)
      (fun h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hc)) with hcr | hn | hi
    · exact absurd hcr (hno _ (hS₁_sub ha) _ (hS₂_sub hc))
    · rcases (areNesting_def a c).mp hn with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
      · have h := segmentNestedIn_of_mem_nested hD hS₁ hS₂ hne ha hc h1 h3 b₀ hb₀ a₀ ha₀
        exact absurd hind (not_areIndependent_of_areNesting
          ((areNesting_def a₀ b₀).mpr (Or.inl ⟨h.1, left_lt_right_of_mem_arcs (hS₂_sub hb₀), h.2⟩)))
      · have h := segmentNestedIn_of_mem_nested hD hS₂ hS₁ hne.symm hc ha h1 h3 a₀ ha₀ b₀ hb₀
        exact absurd hind (not_areIndependent_of_areNesting
          ((areNesting_def a₀ b₀).mpr (Or.inr ⟨h.1, left_lt_right_of_mem_arcs (hS₁_sub ha₀), h.2⟩)))
    · exact hi

end SegmentNestingOrder

/-! ### Secondary structure motifs, child-segment dichotomy, and unique motif partition -/

section SecondaryStructureMotifs

/-- Open interval `(a, b)` in `Fin n` is nonempty iff `a + 1 < b` (`b - a ≥ 2`). -/
theorem Ioo_fin_nonempty_iff {n : ℕ} (a b : Fin n) : (Set.Ioo a b).Nonempty ↔ a.1 + 1 < b.1 :=
  ⟨fun ⟨_, haz, hzb⟩ ↦ by rw [Fin.lt_def] at haz hzb; omega,
    fun hlt ↦ ⟨⟨a.1 + 1, lt_trans hlt b.2⟩,
      Fin.lt_def.mpr (Nat.lt_succ_self a.1), Fin.lt_def.mpr hlt⟩⟩

variable {n b : ℕ}

/-- Chords `c₁, c₂ ∈ S` are **consecutive in segment** `S` when `c₁.1 < c₂.1` with no chord of `S`
having left endpoint strictly between `c₁.1` and `c₂.1`. -/
def AreConsecutiveInSegment (S : Finset (Fin n × Fin n)) (c₁ c₂ : Fin n × Fin n) : Prop :=
  c₁ ∈ S ∧ c₂ ∈ S ∧ c₁.1 < c₂.1 ∧ ∀ c ∈ S, c.1 ≤ c₁.1 ∨ c₂.1 ≤ c.1

/-- Every base in `(c₁.1, c₂.1) ∪ (c₂.2, c₁.2)` for consecutive chords of a segment is unpaired. -/
theorem isUnpairedBase_of_mem_consecutive_gap {D : PartialMatching n b}
    {S : Finset (Fin n × Fin n)} (hS : S ∈ (segmentPartition D).parts)
    {c₁ c₂ : Fin n × Fin n} (hcon : AreConsecutiveInSegment S c₁ c₂)
    {y : Fin n} (hy : y ∈ Set.Ioo c₁.1 c₂.1 ∪ Set.Ioo c₂.2 c₁.2) : IsUnpairedBase D y := by
  have hSeg : IsSegment D S := mem_segmentPartition_iff.mp hS
  have hr : c₂.2 < c₁.2 := ((areNesting_def c₁ c₂).mp
    (hSeg.1.2.2.1 c₁ hcon.1 c₂ hcon.2.1 (fun h ↦ lt_irrefl _ (h ▸ hcon.2.2.1)))).elim
    (fun ⟨_, _, hr⟩ ↦ hr) (fun ⟨h', _, _⟩ ↦ absurd hcon.2.2.1 (lt_asymm h'))
  by_contra hpair
  refine hSeg.1.2.2.2 c₁ hcon.1 c₂ hcon.2.1 hcon.2.2.1 hcon.2.2.2
    ((isChordObstructed_iff_exists_nonfixed D c₁ c₂).mpr ⟨y, ?_, hpair⟩)
  rwa [mem_chordBetweenSet_iff, Set.uIoo_of_lt hcon.2.2.1, Set.uIoo_of_gt hr]

/-- An unpaired base `x` is in the **exterior loop** when it is not nested in any chord of `D`. -/
def IsExteriorLoopBase (D : PartialMatching n b) (x : Fin n) : Prop :=
  IsUnpairedBase D x ∧ ∀ c ∈ D.arcs, ¬ IsNestedInChord c x

/-- An unpaired base `x` is in a **dangling end** when `D.arcs` is nonempty and `x` lies strictly
before all paired bases or strictly after all paired bases. -/
def IsDanglingEnd (D : PartialMatching n b) (x : Fin n) : Prop :=
  IsUnpairedBase D x ∧ D.arcs.Nonempty ∧
    ((∀ y : Fin n, D.val y ≠ y → x < y) ∨ (∀ y : Fin n, D.val y ≠ y → y < x))

/-- Every dangling-end base belongs to the exterior loop. -/
theorem IsDanglingEnd.isExteriorLoopBase {D : PartialMatching n b} {x : Fin n}
    (hx : IsDanglingEnd D x) : IsExteriorLoopBase D x :=
  ⟨hx.1, fun c hc ⟨h1, h2⟩ ↦ hx.2.2.elim
    (fun hl ↦ lt_asymm h1
      (hl c.1 (val_fst_eq_snd_of_mem_arcs hc ▸ (left_lt_right_of_mem_arcs hc).ne')))
    (fun hr ↦ lt_asymm h2
      (hr c.2 (val_snd_eq_fst_of_mem_arcs hc ▸ (left_lt_right_of_mem_arcs hc).ne)))⟩

/-- An unpaired base `x` belongs to an **interior loop** when it lies in the gap between consecutive
chords `c₁, c₂` of some segment `S` with both `(c₁.1, c₂.1)` and `(c₂.2, c₁.2)` nonempty. -/
def IsInteriorLoopBase (D : PartialMatching n b) (x : Fin n) : Prop :=
  IsUnpairedBase D x ∧ ∃ S ∈ (segmentPartition D).parts, ∃ c₁ c₂, AreConsecutiveInSegment S c₁ c₂ ∧
    x ∈ Set.Ioo c₁.1 c₂.1 ∪ Set.Ioo c₂.2 c₁.2 ∧
    (Set.Ioo c₁.1 c₂.1).Nonempty ∧ (Set.Ioo c₂.2 c₁.2).Nonempty
/-- An unpaired base `x` belongs to a **bulge** when it lies in the gap between consecutive chords
`c₁, c₂` of `S` and **exactly one** of `(c₁.1, c₂.1)` and `(c₂.2, c₁.2)` is nonempty. -/
def IsBulgeBase (D : PartialMatching n b) (x : Fin n) : Prop :=
  IsUnpairedBase D x ∧ ∃ S ∈ (segmentPartition D).parts, ∃ c₁ c₂, AreConsecutiveInSegment S c₁ c₂ ∧
    x ∈ Set.Ioo c₁.1 c₂.1 ∪ Set.Ioo c₂.2 c₁.2 ∧
    Xor (Set.Ioo c₁.1 c₂.1).Nonempty (Set.Ioo c₂.2 c₁.2).Nonempty
/-- An unpaired base `x` belongs to a **hairpin loop** when `x` is nested in a segment `S` with no
nested child segments. -/
def IsHairpinBase (D : PartialMatching n b) (x : Fin n) : Prop :=
  IsUnpairedBase D x ∧ ∃ S ∈ (segmentPartition D).parts, IsNestedInSegment S x ∧
    ∀ S' ∈ (segmentPartition D).parts, ¬ SegmentNestedIn S' S
/-- The finite set of segments in `(segmentPartition D).parts` strictly nested inside `S`. -/
noncomputable def childSegments (D : PartialMatching n b)
    (S : Finset (Fin n × Fin n)) : Finset (Finset (Fin n × Fin n)) :=
  (segmentPartition D).parts.filter fun S' ↦ SegmentNestedIn S' S
/-- Membership characterization for `childSegments`. -/
@[simp] theorem mem_childSegments_iff (D : PartialMatching n b) (S S' : Finset (Fin n × Fin n)) :
    S' ∈ childSegments D S ↔ S' ∈ (segmentPartition D).parts ∧ SegmentNestedIn S' S := mem_filter
private def IsMaximalChildSegment (D : PartialMatching n b)
    (S' S : Finset (Fin n × Fin n)) : Prop :=
  S' ∈ (segmentPartition D).parts ∧ SegmentNestedIn S' S ∧
    ∀ S'' ∈ (segmentPartition D).parts, SegmentNestedIn S'' S → ¬ SegmentNestedIn S' S''
private theorem exists_maximal_child_above {D : PartialMatching n b}
    {S S' : Finset (Fin n × Fin n)} (hS' : S' ∈ (segmentPartition D).parts)
    (hS'_in_S : SegmentNestedIn S' S) :
    ∃ S₁, IsMaximalChildSegment D S₁ S ∧ (S' = S₁ ∨ SegmentNestedIn S' S₁) := by
  classical
  obtain ⟨S₁, hS₁_cand, hS₁_max⟩ := Finset.exists_max_image
    ((segmentPartition D).parts.filter fun T ↦
      SegmentNestedIn T S ∧ (S' = T ∨ SegmentNestedIn S' T))
    (fun T ↦ T.sup fun c ↦ c.2.1 - c.1.1) ⟨S', Finset.mem_filter.mpr ⟨hS', hS'_in_S, Or.inl rfl⟩⟩
  obtain ⟨hS₁_part, hS₁_in_S, hS'_le_S₁⟩ := Finset.mem_filter.mp hS₁_cand
  refine ⟨S₁, ⟨hS₁_part, hS₁_in_S, fun S'' hS'' hS''_in_S hS₁_in_S'' ↦ ?_⟩, hS'_le_S₁⟩
  have hle := hS₁_max S'' (Finset.mem_filter.mpr ⟨hS'', hS''_in_S, Or.inr
    (hS'_le_S₁.elim (fun e ↦ e ▸ hS₁_in_S'')
      (fun h ↦ h.trans (nonempty_of_mem_segmentPartition hS₁_part) hS₁_in_S''))⟩)
  obtain ⟨a', ha'⟩ := nonempty_of_mem_segmentPartition hS''
  have ha'_lt := left_lt_right_of_mem_arcs (((segmentPartition D).le hS'') ha')
  have h0 : 0 < a'.2.1 - a'.1.1 := by rw [Fin.lt_def] at ha'_lt; omega
  have hpos : (⊥ : ℕ) < S''.sup fun c ↦ c.2.1 - c.1.1 :=
    lt_of_lt_of_le h0 (Finset.le_sup (f := fun c ↦ c.2.1 - c.1.1) ha')
  refine not_lt_of_ge hle ((Finset.sup_lt_iff hpos).mpr fun u hu ↦ ?_)
  obtain ⟨hl', hr'⟩ := hS₁_in_S'' u hu a' ha'
  have hu_lt := left_lt_right_of_mem_arcs (((segmentPartition D).le hS₁_part) hu)
  have h1 : u.2.1 - u.1.1 < a'.2.1 - a'.1.1 := by rw [Fin.lt_def] at hl' hr' hu_lt; omega
  exact lt_of_lt_of_le h1 (Finset.le_sup (f := fun c ↦ c.2.1 - c.1.1) ha')
private theorem no_unique_maximal_child_segment {D : PartialMatching n b} (hD : IsCrossingless D)
    {S S₁ : Finset (Fin n × Fin n)} (hS : S ∈ (segmentPartition D).parts)
    (hS₁ : IsMaximalChildSegment D S₁ S) : ∃ S₂, S₂ ≠ S₁ ∧ IsMaximalChildSegment D S₂ S := by
  classical
  obtain ⟨c_in, hc_in, hinner⟩ := exists_innermost_chord_of_mem_segmentPartition hS
  obtain ⟨c_out, hc_out, houter⟩ := exists_outermost_chord_of_mem_segmentPartition hS₁.1
  have hS_sub := (segmentPartition D).le hS; have hS₁_sub := (segmentPartition D).le hS₁.1
  have hnest : c_in.1 < c_out.1 ∧ c_out.2 < c_in.2 := hS₁.2.1 c_out hc_out c_in hc_in
  have hobs : IsChordObstructed D c_in c_out := by
    by_contra hunobs
    have hstep := segStep_of_areNesting_not_obstructed (hS_sub hc_in) (hS₁_sub hc_out) hnest.1
      ((areNesting_def c_in c_out).mpr
        (Or.inl ⟨hnest.1, left_lt_right_of_mem_arcs (hS₁_sub hc_out), hnest.2⟩)) hunobs
    have heq := (segmentPartition D).eq_of_mem_parts hS₁.1 hS hc_out
      ((mem_part_segmentPartition_iff hS hc_in c_out).mpr
        ⟨hS₁_sub hc_out, Relation.EqvGen.rel _ _ hstep⟩)
    exact SegmentNestedIn.irrefl (nonempty_of_mem_segmentPartition hS) (heq ▸ hS₁.2.1)
  obtain ⟨y, hyU, hy_pair⟩ := (isChordObstructed_iff_exists_nonfixed D c_in c_out).mp hobs
  obtain ⟨c_star, hc_starD, hy_eq⟩ := exists_mem_arcs_of_val_ne hy_pair
  simp only [mem_chordBetweenSet_iff, Set.uIoo_of_lt hnest.1, Set.uIoo_of_gt hnest.2,
    Set.mem_Ioo] at hyU
  have hy_in_cin : c_in.1 < y ∧ y < c_in.2 := hyU.elim
    (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans ((left_lt_right_of_mem_arcs (hS₁_sub hc_out)).trans hnest.2)⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨hnest.1.trans ((left_lt_right_of_mem_arcs (hS₁_sub hc_out)).trans h1), h2⟩)
  have hnc := isCrossingless_iff_isNoncrossingMatching.mp hD
  have hc_in_val := val_fst_eq_snd_of_mem_arcs (hS_sub hc_in)
  have hc_star_in_cin : c_in.1 < c_star.1 ∧ c_star.2 < c_in.2 := by
    have hmem := hnc.apply_mem_Ioo D.involutive hy_in_cin.1 (hc_in_val.symm ▸ hy_in_cin.2)
    rcases hy_eq with rfl | rfl
    · rw [val_fst_eq_snd_of_mem_arcs hc_starD, hc_in_val] at hmem; exact ⟨hy_in_cin.1, hmem.2⟩
    · rw [val_snd_eq_fst_of_mem_arcs hc_starD, hc_in_val] at hmem; exact ⟨hmem.1, hy_in_cin.2⟩
  have hy_not_cout : ¬ (c_out.1 ≤ y ∧ y ≤ c_out.2) :=
    fun ⟨h1, h2⟩ ↦ hyU.elim (fun ⟨_, hu⟩ ↦ not_lt_of_ge h1 hu) (fun ⟨hu, _⟩ ↦ not_lt_of_ge h2 hu)
  have hc_star_ne_cout : c_star ≠ c_out := by
    rintro rfl; have hlt := left_lt_right_of_mem_arcs hc_starD
    rcases hy_eq with rfl | rfl
    · exact hy_not_cout ⟨le_rfl, hlt.le⟩
    · exact hy_not_cout ⟨hlt.le, le_rfl⟩
  obtain ⟨S_star, hS_star, hc_star_mem⟩ := (segmentPartition D).exists_mem hc_starD
  have hS_star_ne_S : S_star ≠ S :=
    fun h ↦ lt_irrefl _ (hc_star_in_cin.1.trans_le (hinner c_star (h ▸ hc_star_mem)).1)
  have hS_star_in_S : SegmentNestedIn S_star S := by
    rcases segment_trichotomy_of_isCrossingless hD hS_star hS hS_star_ne_S with h1 | h2 | h3
    · exact h1
    · exact absurd hc_star_in_cin.1 (lt_asymm (h2 c_in hc_in c_star hc_star_mem).1)
    · exact absurd (h3 c_star hc_star_mem c_in hc_in).symm (not_areIndependent_of_areNesting
        ((areNesting_def c_in c_star).mpr
          (Or.inl ⟨hc_star_in_cin.1, left_lt_right_of_mem_arcs hc_starD, hc_star_in_cin.2⟩)))
  have hc_star_ind_cout : AreIndependent c_star c_out := by
    rcases chord_relation_trichotomy hc_starD (hS₁_sub hc_out) hc_star_ne_cout with hc | hn | hi
    · exact absurd hc (isCrossingless_iff_no_crossing.mp hD _ hc_starD _ (hS₁_sub hc_out))
    · exfalso
      rcases (areNesting_def c_star c_out).mp hn with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
      · have hne1 : S_star ≠ S₁ :=
          fun h ↦ lt_irrefl _ (h1.trans_le (houter c_star (h ▸ hc_star_mem)).1)
        exact hS₁.2.2 S_star hS_star hS_star_in_S
          (segmentNestedIn_of_mem_nested hD hS_star hS₁.1 hne1 hc_star_mem hc_out h1 h3)
      · have hlt := left_lt_right_of_mem_arcs hc_starD
        rcases hy_eq with rfl | rfl
        · exact hy_not_cout ⟨h1.le, (hlt.trans h3).le⟩
        · exact hy_not_cout ⟨(h1.trans hlt).le, h3.le⟩
    · exact hi
  obtain ⟨S₂, hmax₂, hle₂⟩ := exists_maximal_child_above hS_star hS_star_in_S
  refine ⟨S₂, fun h ↦ ?_, hmax₂⟩; subst h
  rcases hle₂ with rfl | hlt
  · exact not_areIndependent_of_areNesting
      ((mem_segmentPartition_iff.mp hS₁.1).1.2.2.1 c_star hc_star_mem c_out hc_out hc_star_ne_cout)
      hc_star_ind_cout
  · obtain ⟨h1, h2⟩ := hlt c_star hc_star_mem c_out hc_out
    exact not_areIndependent_of_areNesting
      ((areNesting_def c_out c_star).mpr (Or.inl ⟨h1, left_lt_right_of_mem_arcs hc_starD, h2⟩))
      hc_star_ind_cout.symm

/-- **Child-segment cardinality dichotomy**: every segment `S` of a crossingless diagram `D` has
`0` or at least `2` nested child segments. -/
theorem card_childSegments_eq_zero_or_two_le {D : PartialMatching n b} (hD : IsCrossingless D)
    {S : Finset (Fin n × Fin n)} (hS : S ∈ (segmentPartition D).parts) :
    (childSegments D S).card = 0 ∨ 2 ≤ (childSegments D S).card := by
  by_cases hne : (childSegments D S).Nonempty
  · obtain ⟨S', hS'_mem⟩ := hne
    obtain ⟨hS'_part, hS'_in_S⟩ := (mem_childSegments_iff D S S').mp hS'_mem
    obtain ⟨S₁, hmax₁, _⟩ := exists_maximal_child_above hS'_part hS'_in_S
    obtain ⟨S₂, hS₂_ne, hmax₂⟩ := no_unique_maximal_child_segment hD hS hmax₁
    exact Or.inr (Finset.one_lt_card.mpr
      ⟨S₁, (mem_childSegments_iff D S S₁).mpr ⟨hmax₁.1, hmax₁.2.1⟩,
        S₂, (mem_childSegments_iff D S S₂).mpr ⟨hmax₂.1, hmax₂.2.1⟩, hS₂_ne.symm⟩)
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne ▸ Finset.card_empty)

/-- Unpaired bases nested in `S` and not enclosed by any `S' ∈ childSegments D S`. -/
noncomputable def multiloopBases (D : PartialMatching n b)
    (S : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ IsUnpairedBase D x ∧ IsNestedInSegment S x ∧
    ∀ S' ∈ childSegments D S, ¬ IsEnclosedBySegment S' x
/-- Membership characterization for `multiloopBases`. -/
@[simp] theorem mem_multiloopBases_iff (D : PartialMatching n b) (S : Finset (Fin n × Fin n))
    (x : Fin n) : x ∈ multiloopBases D S ↔ IsUnpairedBase D x ∧ IsNestedInSegment S x ∧
      ∀ S' ∈ childSegments D S, ¬ IsEnclosedBySegment S' x := by simp [multiloopBases]

/-- An unpaired base `x` belongs to a **multiloop** of `D` when nested in some segment `S` with
`2 ≤ (childSegments D S).card` and not enclosed by any `S' ∈ childSegments D S`. -/
def IsMultiloopBase (D : PartialMatching n b) (x : Fin n) : Prop :=
  IsUnpairedBase D x ∧ ∃ S ∈ (segmentPartition D).parts, IsNestedInSegment S x ∧
    2 ≤ (childSegments D S).card ∧ ∀ S' ∈ childSegments D S, ¬ IsEnclosedBySegment S' x

/-- Counterexample showing that if child-segment exclusion uses `IsNestedInSegment`, a bulge base
of a multi-stem child segment overlaps the multiloop condition (while `multiloopBases D S = ∅`). -/
theorem multiloop_innermost_overlap_counterexample :
    ∃ (D : PartialMatching 9 4) (S : Finset (Fin 9 × Fin 9)) (x : Fin 9),
      IsCrossingless D ∧ IsBulgeBase D x ∧ S ∈ (segmentPartition D).parts ∧
        IsNestedInSegment S x ∧ 2 ≤ (childSegments D S).card ∧ multiloopBases D S = ∅ ∧
        (∀ S' ∈ childSegments D S, ¬ IsNestedInSegment S' x) ∧ ¬ IsMultiloopBase D x := by
  let σ : Equiv.Perm (Fin 9) := swap 0 8 * swap 1 5 * swap 3 4 * swap 6 7
  let D : PartialMatching 9 4 := ⟨σ, fun x ↦ by revert x; decide, by decide⟩
  let A : Finset (Fin 9 × Fin 9) := {(0, 8), (1, 5), (3, 4), (6, 7)}
  have harcs : D.arcs = A := (Finset.eq_of_subset_of_card_le
    (fun c hc ↦ mem_arcs_iff_lt_val.mpr ((by decide : ∀ c ∈ A, c.1 < c.2 ∧ σ c.1 = c.2) c hc))
    (D.card_arcs_eq.trans_le (by decide : 4 ≤ A.card))).symm
  have hArcs : ∀ {c}, c ∈ D.arcs → c = (0, 8) ∨ c = (1, 5) ∨ c = (3, 4) ∨ c = (6, 7) :=
    fun {c} hc ↦ by have hc' : c ∈ A := harcs ▸ hc; simpa [A] using hc'
  have hD : IsCrossingless D := isCrossingless_iff_no_crossing.mpr fun c₁ hc₁ c₂ hc₂ ↦ by
    rcases hArcs hc₁ with rfl | rfl | rfl | rfl <;>
      rcases hArcs hc₂ with rfl | rfl | rfl | rfl <;> decide
  have hAmem : ∀ c ∈ A, c ∈ D.arcs := fun c hc ↦ harcs ▸ hc
  obtain ⟨S₀, hS₀, hc₀⟩ := (segmentPartition D).exists_mem (hAmem (0, 8) (by simp [A]))
  obtain ⟨T₁, hT₁, hc₁⟩ := (segmentPartition D).exists_mem (hAmem (1, 5) (by simp [A]))
  obtain ⟨T₂, hT₂, hc₃⟩ := (segmentPartition D).exists_mem (hAmem (6, 7) (by simp [A]))
  have hstep12 : SegStep D (1, 5) (3, 4) := by
    refine (segStep_def D _ _).mpr ⟨hAmem _ (by simp [A]), hAmem _ (by simp [A]),
      by decide, by decide, fun hobs ↦ ?_⟩
    obtain ⟨c, hc, hm⟩ := (isChordObstructed_def D _ _).mp hobs
    rcases hArcs hc with rfl | rfl | rfl | rfl <;> revert hm <;>
      simp [mem_chordBetweenSet_iff, Set.uIoo]
  have hc₂ : ((3 : Fin 9), 4) ∈ T₁ := (mem_part_segmentPartition_iff hT₁ hc₁ _).mpr
    ⟨hAmem (3, 4) (by simp [A]), Relation.EqvGen.rel _ _ hstep12⟩
  have hT12_ne : T₁ ≠ T₂ := fun h ↦ (by decide : ¬ AreNesting ((1 : Fin 9), 5) (6, 7))
    ((mem_segmentPartition_iff.mp hT₂).1.2.2.1 (1, 5) (h ▸ hc₁) (6, 7) hc₃ (by decide))
  have hS01_ne : S₀ ≠ T₁ := fun h ↦
    (mem_segmentPartition_iff.mp hT₁).1.2.2.2 (0, 8) (h ▸ hc₀) (1, 5) hc₁ (by decide)
      (fun c hcT ↦ by rcases hArcs (((segmentPartition D).le hT₁) hcT) with
        rfl | rfl | rfl | rfl <;> decide)
      ((isChordObstructed_def D _ _).mpr ⟨(6, 7), hAmem (6, 7) (by simp [A]),
        Or.inl ((mem_chordBetweenSet_iff _ _ _).mpr (Or.inr (by simp [Set.uIoo])))⟩)
  have hS02_ne : S₀ ≠ T₂ := fun h ↦ by
    refine (mem_segmentPartition_iff.mp hT₂).1.2.2.2 (0, 8) (h ▸ hc₀) (6, 7) hc₃ (by decide)
      (fun c hcT ↦ ?_) ((isChordObstructed_def D _ _).mpr ⟨(1, 5), hAmem (1, 5) (by simp [A]),
        Or.inl ((mem_chordBetweenSet_iff _ _ _).mpr (Or.inl (by simp [Set.uIoo])))⟩)
    have hd := Finset.disjoint_left.mp ((segmentPartition D).disjoint hT₁ hT₂ hT12_ne)
    rcases hArcs (((segmentPartition D).le hT₂) hcT) with rfl | rfl | rfl | rfl
    exacts [by decide, (hd hc₁ hcT).elim, (hd hc₂ hcT).elim, by decide]
  have hpart_of : ∀ P ∈ (segmentPartition D).parts, ∀ c ∈ P,
      (c = (0, 8) ∧ P = S₀) ∨ ((c = (1, 5) ∨ c = (3, 4)) ∧ P = T₁) ∨ (c = (6, 7) ∧ P = T₂) :=
    fun P hP c hcP ↦ by
      rcases hArcs (((segmentPartition D).le hP) hcP) with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, (segmentPartition D).eq_of_mem_parts hP hS₀ hcP hc₀⟩
      · exact Or.inr (Or.inl ⟨Or.inl rfl, (segmentPartition D).eq_of_mem_parts hP hT₁ hcP hc₁⟩)
      · exact Or.inr (Or.inl ⟨Or.inr rfl, (segmentPartition D).eq_of_mem_parts hP hT₁ hcP hc₂⟩)
      · exact Or.inr (Or.inr ⟨rfl, (segmentPartition D).eq_of_mem_parts hP hT₂ hcP hc₃⟩)
  have hparts : ∀ P ∈ (segmentPartition D).parts, P = S₀ ∨ P = T₁ ∨ P = T₂ := fun P hP ↦ by
    obtain ⟨c, hcP⟩ := nonempty_of_mem_segmentPartition hP
    rcases hpart_of P hP c hcP with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr e)]
  have hS₀_mem : ∀ c ∈ S₀, c = (0, 8) := fun c hc ↦ by
    rcases hpart_of S₀ hS₀ c hc with ⟨e, _⟩ | ⟨_, e⟩ | ⟨_, e⟩
    exacts [e, (hS01_ne e).elim, (hS02_ne e).elim]
  have hT₁_mem : ∀ c ∈ T₁, c = (1, 5) ∨ c = (3, 4) := fun c hc ↦ by
    rcases hpart_of T₁ hT₁ c hc with ⟨_, e⟩ | ⟨e, _⟩ | ⟨_, e⟩
    exacts [(hS01_ne e.symm).elim, e, (hT12_ne e).elim]
  have hT₂_mem : ∀ c ∈ T₂, c = (6, 7) := fun c hc ↦ by
    rcases hpart_of T₂ hT₂ c hc with ⟨_, e⟩ | ⟨_, e⟩ | ⟨e, _⟩
    exacts [(hS02_ne e.symm).elim, (hT12_ne e.symm).elim, e]
  have hbulge : IsBulgeBase D 2 := ⟨(by decide : σ 2 = 2), T₁, hT₁, (1, 5), (3, 4),
    ⟨hc₁, hc₂, by decide, fun c hc ↦ by rcases hT₁_mem c hc with rfl | rfl <;> decide⟩,
    Or.inl (by decide), Or.inl ⟨⟨2, by decide⟩,
      fun ⟨z, hz1, hz2⟩ ↦ by dsimp only at hz1 hz2; rw [Fin.lt_def] at hz1 hz2; omega⟩⟩
  have hT1_child : T₁ ∈ childSegments D S₀ := (mem_childSegments_iff D S₀ T₁).mpr
    ⟨hT₁, fun c' hc' c hc ↦ by
      rcases hT₁_mem c' hc' with rfl | rfl <;> rw [hS₀_mem c hc] <;> decide⟩
  have hT2_child : T₂ ∈ childSegments D S₀ := (mem_childSegments_iff D S₀ T₂).mpr
    ⟨hT₂, fun c' hc' c hc ↦ by rw [hT₂_mem c' hc', hS₀_mem c hc]; decide⟩
  refine ⟨D, S₀, 2, hD, hbulge, hS₀, fun c hc ↦ by rw [hS₀_mem c hc]; decide,
    Finset.one_lt_card.mpr ⟨T₁, hT1_child, T₂, hT2_child, hT12_ne⟩, ?_, ?_, ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
    obtain ⟨hunp, _, hno⟩ := (mem_multiloopBases_iff D S₀ y).mp hy
    have hy2 : y = 2 := (by decide : ∀ y : Fin 9, σ y = y → y = 2) y hunp
    subst hy2; exact hno T₁ hT1_child ⟨(1, 5), hc₁, by decide⟩
  · intro S' hS'_mem
    obtain ⟨hS'_part, hS'_nest⟩ := (mem_childSegments_iff D S₀ S').mp hS'_mem
    rcases hparts S' hS'_part with rfl | rfl | rfl
    · exact (SegmentNestedIn.irrefl ⟨(0, 8), hc₀⟩ hS'_nest).elim
    · exact fun h ↦ absurd (h (3, 4) hc₂) (by decide)
    · exact fun h ↦ absurd (h (6, 7) hc₃) (by decide)
  · rintro ⟨_, P, hP, hP2, _, hno⟩; rcases hparts P hP with rfl | rfl | rfl
    · exact hno T₁ hT1_child ⟨(1, 5), hc₁, by decide⟩
    · exact absurd (hP2 (3, 4) hc₂) (by decide)
    · exact absurd (hP2 (6, 7) hc₃) (by decide)

private def IsConsecutiveGapBase (D : PartialMatching n b) (x : Fin n) : Prop :=
  ∃ S ∈ (segmentPartition D).parts, ∃ c₁ c₂,
    AreConsecutiveInSegment S c₁ c₂ ∧ x ∈ Set.Ioo c₁.1 c₂.1 ∪ Set.Ioo c₂.2 c₁.2
private theorem consecutive_gap_nested {D : PartialMatching n b}
    {S : Finset (Fin n × Fin n)} {c₁ c₂ : Fin n × Fin n} {x : Fin n}
    (hS : S ∈ (segmentPartition D).parts) (hcon : AreConsecutiveInSegment S c₁ c₂)
    (hxmem : x ∈ Set.Ioo c₁.1 c₂.1 ∪ Set.Ioo c₂.2 c₁.2) :
    c₁ ∈ D.arcs ∧ IsNestedInChord c₁ x ∧ ¬ IsNestedInChord c₂ x := by
  have hSeg : IsSegment D S := mem_segmentPartition_iff.mp hS
  have hc₁D := hSeg.1.2.1 hcon.1; have hc₂D := hSeg.1.2.1 hcon.2.1
  have hnest : c₂.2 < c₁.2 := ((areNesting_def c₁ c₂).mp
    (hSeg.1.2.2.1 c₁ hcon.1 c₂ hcon.2.1 (fun h ↦ lt_irrefl _ (h ▸ hcon.2.2.1)))).elim
    (fun ⟨_, _, hr⟩ ↦ hr) (fun ⟨h', _, _⟩ ↦ absurd hcon.2.2.1 (lt_asymm h'))
  simp only [Set.mem_union, Set.mem_Ioo] at hxmem
  refine ⟨hc₁D, ?_, fun ⟨h1, h2⟩ ↦
    hxmem.elim (fun ⟨_, h'⟩ ↦ lt_asymm h1 h') (fun ⟨h', _⟩ ↦ lt_asymm h2 h')⟩
  exact hxmem.elim
    (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans ((left_lt_right_of_mem_arcs hc₂D).trans hnest)⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨hcon.2.2.1.trans ((left_lt_right_of_mem_arcs hc₂D).trans h1), h2⟩)
private theorem consecutive_gap_max_left {D : PartialMatching n b} (hD : IsCrossingless D)
    {S : Finset (Fin n × Fin n)} {c₁ c₂ d : Fin n × Fin n} {x : Fin n}
    (hS : S ∈ (segmentPartition D).parts) (hcon : AreConsecutiveInSegment S c₁ c₂)
    (hxmem : x ∈ Set.Ioo c₁.1 c₂.1 ∪ Set.Ioo c₂.2 c₁.2)
    (hdD : d ∈ D.arcs) (hdx : IsNestedInChord d x) : d.1 ≤ c₁.1 := by
  obtain ⟨hc₁D, hc₁x, hnc₂x⟩ := consecutive_gap_nested hS hcon hxmem
  by_contra! hlt; obtain ⟨T, hT, hdT⟩ := (segmentPartition D).exists_mem hdD
  by_cases hST : S = T
  · subst hST
    have hle : c₂.1 ≤ d.1 := (hcon.2.2.2 d hdT).resolve_left (not_le.mpr hlt)
    have hre : d.2 ≤ c₂.2 := by
      by_cases heq : d = c₂; · subst heq; exact le_rfl
      exact ((areNesting_def c₂ d).mp
        ((mem_segmentPartition_iff.mp hS).1.2.2.1 c₂ hcon.2.1 d hdT (Ne.symm heq))).elim
        (fun ⟨_, _, r⟩ ↦ r.le) (fun ⟨h', _, _⟩ ↦ absurd hle (not_le.mpr h'))
    exact hnc₂x ⟨hle.trans_lt hdx.1, hdx.2.trans_le hre⟩
  · rcases segment_trichotomy_of_isCrossingless hD hS hT hST with h1 | h2 | h3
    · exact lt_asymm hlt (h1 c₁ hcon.1 d hdT).1
    · obtain ⟨hl', hr'⟩ := h2 d hdT c₂ hcon.2.1; exact hnc₂x ⟨hl'.trans hdx.1, hdx.2.trans hr'⟩
    · rcases (areIndependent_def c₁ d).mp (h3 c₁ hcon.1 d hdT) with ⟨_, h', _⟩ | ⟨_, h', _⟩
      · exact lt_asymm (hc₁x.2.trans h') hdx.1
      · exact lt_asymm (hdx.2.trans h') hc₁x.1
private theorem consecutive_gap_exists_enclosed_child {D : PartialMatching n b}
    (hD : IsCrossingless D) {x : Fin n} (hgap : IsConsecutiveGapBase D x)
    {T : Finset (Fin n × Fin n)} (hT : T ∈ (segmentPartition D).parts)
    (hTx : IsNestedInSegment T x) : ∃ T' ∈ childSegments D T, IsEnclosedBySegment T' x := by
  obtain ⟨S, hS, c₁, c₂, hcon, hxmem⟩ := hgap
  obtain ⟨hc₁D, hc₁x, hnc₂x⟩ := consecutive_gap_nested hS hcon hxmem
  have hTS_ne : T ≠ S := fun e ↦ hnc₂x ((e ▸ hTx) c₂ hcon.2.1)
  rcases segment_trichotomy_of_isCrossingless hD hT hS hTS_ne with hT_in_S | hS_in_T | hind
  · obtain ⟨cT, hcT⟩ := nonempty_of_mem_segmentPartition hT
    obtain ⟨hl2, hr2⟩ := hT_in_S cT hcT c₂ hcon.2.1
    exact (hnc₂x ⟨hl2.trans (hTx cT hcT).1, (hTx cT hcT).2.trans hr2⟩).elim
  · exact ⟨S, (mem_childSegments_iff D T S).mpr ⟨hS, hS_in_T⟩, c₁, hcon.1, hc₁x⟩
  · obtain ⟨cT, hcT⟩ := nonempty_of_mem_segmentPartition hT
    rcases (areIndependent_def cT c₁).mp (hind cT hcT c₁ hcon.1) with ⟨_, h', _⟩ | ⟨_, h', _⟩
    · exact (lt_asymm ((hTx cT hcT).2.trans h') hc₁x.1).elim
    · exact (lt_asymm (hc₁x.2.trans h') (hTx cT hcT).1).elim
private theorem consecutive_gap_unique {D : PartialMatching n b} (hD : IsCrossingless D)
    {S S' : Finset (Fin n × Fin n)} {c₁ c₂ c₁' c₂' : Fin n × Fin n} {x : Fin n}
    (hS : S ∈ (segmentPartition D).parts) (hS' : S' ∈ (segmentPartition D).parts)
    (hcon : AreConsecutiveInSegment S c₁ c₂) (hcon' : AreConsecutiveInSegment S' c₁' c₂')
    (hxmem : x ∈ Set.Ioo c₁.1 c₂.1 ∪ Set.Ioo c₂.2 c₁.2)
    (hxmem' : x ∈ Set.Ioo c₁'.1 c₂'.1 ∪ Set.Ioo c₂'.2 c₁'.2) :
    S = S' ∧ c₁ = c₁' ∧ c₂ = c₂' := by
  obtain ⟨hc₁D, hc₁x, _⟩ := consecutive_gap_nested hS hcon hxmem
  obtain ⟨hc₁'D, hc₁'x, _⟩ := consecutive_gap_nested hS' hcon' hxmem'
  have hc₁_eq : c₁ = c₁' := by
    by_contra hne
    exact fst_ne_fst_of_mem_arcs_ne hc₁D hc₁'D hne (le_antisymm
      (consecutive_gap_max_left hD hS' hcon' hxmem' hc₁D hc₁x)
      (consecutive_gap_max_left hD hS hcon hxmem hc₁'D hc₁'x))
  subst hc₁_eq; have hS_eq := (segmentPartition D).eq_of_mem_parts hS hS' hcon.1 hcon'.1
  subst hS_eq; refine ⟨rfl, rfl, ?_⟩; by_contra hne
  rcases lt_or_gt_of_ne (fst_ne_fst_of_mem_arcs_ne (((segmentPartition D).le hS) hcon.2.1)
    (((segmentPartition D).le hS) hcon'.2.1) hne) with hlt | hgt
  · exact (hcon'.2.2.2 c₂ hcon.2.1).elim (fun hle ↦ not_lt_of_ge hle hcon.2.2.1)
      (fun hge ↦ not_lt_of_ge hge hlt)
  · exact (hcon.2.2.2 c₂' hcon'.2.1).elim (fun hle ↦ not_lt_of_ge hle hcon'.2.2.1)
      (fun hge ↦ not_lt_of_ge hge hgt)
private theorem unpaired_base_motif_exists {D : PartialMatching n b} (hD : IsCrossingless D)
    {x : Fin n} (hx : IsUnpairedBase D x) :
    IsExteriorLoopBase D x ∨ IsInteriorLoopBase D x ∨ IsBulgeBase D x ∨
      IsHairpinBase D x ∨ IsMultiloopBase D x := by
  let enclosing := D.arcs.filter fun c ↦ IsNestedInChord c x
  by_cases henc : enclosing.Nonempty
  · obtain ⟨c_min, hc_min_mem, hmin⟩ := Finset.exists_max_image enclosing (·.1) henc
    obtain ⟨hc_minD, hc_min_x⟩ := Finset.mem_filter.mp hc_min_mem
    obtain ⟨S, hS, hc_min_S⟩ := (segmentPartition D).exists_mem hc_minD
    have hSeg : IsSegment D S := mem_segmentPartition_iff.mp hS
    have hno_inner_x : ∀ c ∈ D.arcs, c_min.1 < c.1 → ¬ IsNestedInChord c x :=
      fun c hcD hl hcx ↦ lt_irrefl _ (hl.trans_le (hmin c (Finset.mem_filter.mpr ⟨hcD, hcx⟩)))
    by_cases hinnerS : (S.filter fun c ↦ c_min.1 < c.1).Nonempty
    · obtain ⟨c₂, hc₂_mem, hc₂_min⟩ := Finset.exists_min_image _ (·.1) hinnerS
      obtain ⟨hc₂S, hlt12⟩ := Finset.mem_filter.mp hc₂_mem
      have hcon : AreConsecutiveInSegment S c_min c₂ := ⟨hc_min_S, hc₂S, hlt12, fun c hcS ↦
        if hlt : c_min.1 < c.1 then Or.inr (hc₂_min c (Finset.mem_filter.mpr ⟨hcS, hlt⟩))
        else Or.inl (not_lt.mp hlt)⟩
      have hc₂D := hSeg.1.2.1 hc₂S
      have hne1 : x ≠ c₂.1 := fun h ↦
        (left_lt_right_of_mem_arcs hc₂D).ne' (val_fst_eq_snd_of_mem_arcs hc₂D ▸ h ▸ hx)
      have hne2 : x ≠ c₂.2 := fun h ↦
        (left_lt_right_of_mem_arcs hc₂D).ne (val_snd_eq_fst_of_mem_arcs hc₂D ▸ h ▸ hx)
      have hx_gap : x ∈ Set.Ioo c_min.1 c₂.1 ∪ Set.Ioo c₂.2 c_min.2 := by
        simp only [Set.mem_union, Set.mem_Ioo]
        rcases lt_or_gt_of_ne hne1 with hl | hr
        · exact Or.inl ⟨hc_min_x.1, hl⟩
        · exact (lt_or_gt_of_ne hne2).elim
            (fun hl' ↦ absurd ⟨hr, hl'⟩ (hno_inner_x c₂ hc₂D hlt12))
            (fun hr' ↦ Or.inr ⟨hr', hc_min_x.2⟩)
      by_cases hL : (Set.Ioo c_min.1 c₂.1).Nonempty <;>
        by_cases hR : (Set.Ioo c₂.2 c_min.2).Nonempty
      · exact Or.inr (Or.inl ⟨hx, S, hS, c_min, c₂, hcon, hx_gap, hL, hR⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hx, S, hS, c_min, c₂, hcon, hx_gap, Or.inl ⟨hL, hR⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hx, S, hS, c_min, c₂, hcon, hx_gap, Or.inr ⟨hR, hL⟩⟩))
      · exact hx_gap.elim (fun hxL ↦ False.elim (hL ⟨x, hxL⟩)) (fun hxR ↦ False.elim (hR ⟨x, hxR⟩))
    · have hxS : IsNestedInSegment S x := fun c hcS ↦ by
        by_cases hcc : c = c_min; · subst hcc; exact hc_min_x
        rcases (areNesting_def c c_min).mp (hSeg.1.2.2.1 c hcS c_min hc_min_S hcc) with
          ⟨hl, _, hr⟩ | ⟨hl, _, _⟩
        · exact ⟨hl.trans hc_min_x.1, hc_min_x.2.trans hr⟩
        · exact False.elim (hinnerS ⟨c, Finset.mem_filter.mpr ⟨hcS, hl⟩⟩)
      have hno_child_x : ∀ S' ∈ childSegments D S, ¬ IsEnclosedBySegment S' x :=
        fun S' hS'_m ⟨c', hc', hc'x⟩ ↦ by
          obtain ⟨hS', hS'_in_S⟩ := (mem_childSegments_iff D S S').mp hS'_m
          exact hno_inner_x c' (((segmentPartition D).le hS') hc')
            (hS'_in_S c' hc' c_min hc_min_S).1 hc'x
      rcases card_childSegments_eq_zero_or_two_le hD hS with hzero | htwo
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, S, hS, hxS, fun S' hS' hnest ↦ ?_⟩)))
        exact Finset.notMem_empty _
          (Finset.card_eq_zero.mp hzero ▸ (mem_childSegments_iff D S S').mpr ⟨hS', hnest⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, S, hS, hxS, htwo, hno_child_x⟩)))
  · exact Or.inl ⟨hx, fun c hcD hcx ↦ henc ⟨c, Finset.mem_filter.mpr ⟨hcD, hcx⟩⟩⟩

/-- **Unique motif partition theorem**: for every unpaired base `x` in a crossingless chord
diagram `D`, uniquely one of `IsExteriorLoopBase D x`, `IsInteriorLoopBase D x`, `IsBulgeBase D x`,
`IsHairpinBase D x`, or `IsMultiloopBase D x` holds. -/
theorem unpaired_base_motif_unique {D : PartialMatching n b} (hD : IsCrossingless D)
    {x : Fin n} (hx : IsUnpairedBase D x) :
    (IsExteriorLoopBase D x ∨ IsInteriorLoopBase D x ∨ IsBulgeBase D x ∨
      IsHairpinBase D x ∨ IsMultiloopBase D x) ∧
    (IsExteriorLoopBase D x → ¬ IsInteriorLoopBase D x ∧ ¬ IsBulgeBase D x ∧
      ¬ IsHairpinBase D x ∧ ¬ IsMultiloopBase D x) ∧
    (IsInteriorLoopBase D x → ¬ IsExteriorLoopBase D x ∧ ¬ IsBulgeBase D x ∧
      ¬ IsHairpinBase D x ∧ ¬ IsMultiloopBase D x) ∧
    (IsBulgeBase D x → ¬ IsExteriorLoopBase D x ∧ ¬ IsInteriorLoopBase D x ∧
      ¬ IsHairpinBase D x ∧ ¬ IsMultiloopBase D x) ∧
    (IsHairpinBase D x → ¬ IsExteriorLoopBase D x ∧ ¬ IsInteriorLoopBase D x ∧
      ¬ IsBulgeBase D x ∧ ¬ IsMultiloopBase D x) ∧
    (IsMultiloopBase D x → ¬ IsExteriorLoopBase D x ∧ ¬ IsInteriorLoopBase D x ∧
      ¬ IsBulgeBase D x ∧ ¬ IsHairpinBase D x) := by
  have h_ext_seg : ∀ {S}, S ∈ (segmentPartition D).parts → IsNestedInSegment S x →
      ¬ IsExteriorLoopBase D x := fun hS hnest hext ↦
    let ⟨c, hc⟩ := nonempty_of_mem_segmentPartition hS
    hext.2 c (((segmentPartition D).le hS) hc) (hnest c hc)
  have h_gap_ext : IsConsecutiveGapBase D x → ¬ IsExteriorLoopBase D x :=
    fun ⟨_, hS, _, _, hcon, hxmem⟩ hext ↦
      let ⟨hc₁D, hc₁x, _⟩ := consecutive_gap_nested hS hcon hxmem; hext.2 _ hc₁D hc₁x
  have h_gap_hair : IsConsecutiveGapBase D x → ¬ IsHairpinBase D x :=
    fun hgap ⟨_, T, hT, hTx, hno⟩ ↦
      let ⟨T', hT'm, _⟩ := consecutive_gap_exists_enclosed_child hD hgap hT hTx
      hno T' ((mem_childSegments_iff D T T').mp hT'm).1 ((mem_childSegments_iff D T T').mp hT'm).2
  have h_gap_multi : IsConsecutiveGapBase D x → ¬ IsMultiloopBase D x :=
    fun hgap ⟨_, T, hT, hTx, _, hno⟩ ↦
      let ⟨T', hT'm, hT'x⟩ := consecutive_gap_exists_enclosed_child hD hgap hT hTx
      hno T' hT'm hT'x
  have hi_gap : IsInteriorLoopBase D x → IsConsecutiveGapBase D x :=
    fun ⟨_, S, hS, c₁, c₂, hc, hxm, _⟩ ↦ ⟨S, hS, c₁, c₂, hc, hxm⟩
  have hb_gap : IsBulgeBase D x → IsConsecutiveGapBase D x :=
    fun ⟨_, S, hS, c₁, c₂, hc, hxm, _⟩ ↦ ⟨S, hS, c₁, c₂, hc, hxm⟩
  have h14 : IsExteriorLoopBase D x → ¬ IsHairpinBase D x :=
    fun hext ⟨_, _, hS, hxS, _⟩ ↦ h_ext_seg hS hxS hext
  have h15 : IsExteriorLoopBase D x → ¬ IsMultiloopBase D x :=
    fun hext ⟨_, _, hS, hxS, _⟩ ↦ h_ext_seg hS hxS hext
  have h23 : IsInteriorLoopBase D x → ¬ IsBulgeBase D x := by
    rintro ⟨_, S, hS, c₁, c₂, hcon, hxmem, hL, hR⟩ ⟨_, S', hS', c₁', c₂', hcon', hxmem', hxor⟩
    obtain ⟨rfl, rfl, rfl⟩ := consecutive_gap_unique hD hS hS' hcon hcon' hxmem hxmem'
    exact hxor.elim (fun ⟨_, hnR⟩ ↦ hnR hR) (fun ⟨_, hnL⟩ ↦ hnL hL)
  have h45 : IsHairpinBase D x → ¬ IsMultiloopBase D x := by
    rintro ⟨_, S, hS, hSx, hnoS⟩ ⟨_, T, hT, hTx, htwo, hnoT⟩
    obtain ⟨S₁, hS₁m⟩ : (childSegments D T).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨hS₁p, hS₁T⟩ := (mem_childSegments_iff D T S₁).mp hS₁m
    by_cases hST : S = T; · subst hST; exact hnoS S₁ hS₁p hS₁T
    obtain ⟨cS, hcS⟩ := nonempty_of_mem_segmentPartition hS
    rcases segment_trichotomy_of_isCrossingless hD hS hT hST with hS_in_T | hT_in_S | hind
    · exact hnoT S ((mem_childSegments_iff D T S).mpr ⟨hS, hS_in_T⟩) ⟨cS, hcS, hSx cS hcS⟩
    · exact hnoS T hT hT_in_S
    · obtain ⟨cT, hcT⟩ := nonempty_of_mem_segmentPartition hT
      rcases (areIndependent_def cS cT).mp (hind cS hcS cT hcT) with ⟨_, h', _⟩ | ⟨_, h', _⟩
      · exact lt_asymm ((hSx cS hcS).2.trans h') (hTx cT hcT).1
      · exact lt_asymm ((hTx cT hcT).2.trans h') (hSx cS hcS).1
  exact ⟨unpaired_base_motif_exists hD hx,
    fun h ↦ ⟨fun g ↦ h_gap_ext (hi_gap g) h, fun g ↦ h_gap_ext (hb_gap g) h, h14 h, h15 h⟩,
    fun h ↦ ⟨h_gap_ext (hi_gap h), h23 h, h_gap_hair (hi_gap h), h_gap_multi (hi_gap h)⟩,
    fun h ↦ ⟨h_gap_ext (hb_gap h), fun g ↦ h23 g h, h_gap_hair (hb_gap h), h_gap_multi (hb_gap h)⟩,
    fun h ↦ ⟨fun g ↦ h14 g h, fun g ↦ h_gap_hair (hi_gap g) h,
      fun g ↦ h_gap_hair (hb_gap g) h, h45 h⟩,
    fun h ↦ ⟨fun g ↦ h15 g h, fun g ↦ h_gap_multi (hi_gap g) h,
      fun g ↦ h_gap_multi (hb_gap g) h, fun g ↦ h45 g h⟩⟩

end SecondaryStructureMotifs

end Papers.arxiv_2512_19939

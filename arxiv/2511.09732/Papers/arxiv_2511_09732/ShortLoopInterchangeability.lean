module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrin E. Ruth, Maria K. Cameron, "Theory
   and algorithms for clusters of cycles in graphs for material networks", arXiv:2511.09732,
   https://arxiv.org/abs/2511.09732v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09732.PolyhedronInterchangeability

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Linarith

/-!
# Short Loop-Interchangeability (`sli` Classes)

This module formalizes Section 3.2 and Appendix A.3 of Perrin E. Ruth and Maria K. Cameron,
*Theory and algorithms for clusters of cycles in graphs for material networks*
(`arXiv:2511.09732v1`).

## Main declarations

* `ShortLoopInterchangeable`: two equal-length relevant cycles `C₁, C₂` are short
  loop-interchangeable (`sli`) if `C₁ = C₂ + ∑ C ∈ Y, C` for strictly shorter cycles `Y`
  (`def:triv_intchg`).
* `URFPairRelated.shortLoopInterchangeable`: Kolodzik's URF-pair-relation implies `sli`.
* `ShortLoopInterchangeable.polyhedronInterchangeable`: `sli` implies `pi`.
* `shortLoopInterchangeable_refl`, `shortLoopInterchangeable_symm`,
  `shortLoopInterchangeable_trans`, `shortLoopInterchangeable_equivalence`: `sli` is an
  equivalence relation on `RelevantCycles G` (`Lem:TrInt_Eq_Rel`).
* `shortLoopInterchangeable_iff_expand_symmDiff`, `shortLoopInterchangeable_iff_expand_filter_eq`:
  two equal-length relevant cycles are `sli` iff their expansions in any fixed MCB `M` differ
  only by strictly shorter cycles (`Lem:TrEx_Alg`).
* `ShortLoopInterchangeable.mcb_exchange`: basis exchange along `sli` (`Cor:TrInt_Exchanges`).
* `sliClass`, `sliClass_subset_piClass`, `card_inter_sliClass_le_one`: every `sli` class is
  contained in a `pi` class and intersects any MCB in at most one cycle (`Cor:tr_intchg_rank`).

## Source correspondence

Corresponds to `Exchangeable_Cycles_ArXiv.tex`:
* `\label{def:triv_intchg}`, `\label{eq:triv_intchg}`: `ShortLoopInterchangeable`,
  `URFPairRelated.shortLoopInterchangeable`, `ShortLoopInterchangeable.polyhedronInterchangeable`.
* `\label{Lem:TrInt_Eq_Rel}`: `shortLoopInterchangeable_equivalence`.
* `\label{Lem:TrEx_Alg}`: `shortLoopInterchangeable_iff_expand_symmDiff`,
  `shortLoopInterchangeable_iff_expand_filter_eq`.
* `\label{Cor:TrInt_Exchanges}`: `ShortLoopInterchangeable.mcb_exchange`.
* `\label{Cor:tr_intchg_rank}`: `sliClass`, `sliClass_subset_piClass`,
  `card_inter_sliClass_le_one`.

## Formalization Notes

None for Section 3.2 and Appendix A.3 (`arXiv:2511.09732v1`).
-/

public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset

section ShortLoopInterchangeability

variable {V : Type*} [DecidableEq V]

private lemma zmod2_add_self_sli {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h := add_smul (1 : ZMod 2) (1 : ZMod 2) x
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, zero_smul, one_smul] at h
  exact h.symm

/-- **Short loop-interchangeability (`def:triv_intchg`)**: two equal-length relevant cycles
`C₁, C₂ ∈ RelevantCycles G` are short loop-interchangeable (`sli`) if `C₁ = C₂ + ∑ C ∈ Y, C`
for some finite set `Y` of cycles strictly shorter than `C₁`. -/
def ShortLoopInterchangeable [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (C₁ C₂ : G.cycleSpace) : Prop :=
  C₁ ∈ RelevantCycles G ∧ C₂ ∈ RelevantCycles G ∧ cycleLength C₁ = cycleLength C₂ ∧
    ∃ Y : Finset G.cycleSpace,
      (∀ C ∈ Y, cycleLength C < cycleLength C₁) ∧
      C₁ = C₂ + ∑ C ∈ Y, C

lemma shortLoopInterchangeable_def [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (C₁ C₂ : G.cycleSpace) :
    ShortLoopInterchangeable G C₁ C₂ ↔
      C₁ ∈ RelevantCycles G ∧ C₂ ∈ RelevantCycles G ∧ cycleLength C₁ = cycleLength C₂ ∧
        ∃ Y : Finset G.cycleSpace,
          (∀ C ∈ Y, cycleLength C < cycleLength C₁) ∧
          C₁ = C₂ + ∑ C ∈ Y, C := Iff.rfl

lemma ShortLoopInterchangeable.relevant_left [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (h : ShortLoopInterchangeable G C₁ C₂) :
    C₁ ∈ RelevantCycles G := h.1

lemma ShortLoopInterchangeable.relevant_right [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (h : ShortLoopInterchangeable G C₁ C₂) :
    C₂ ∈ RelevantCycles G := h.2.1

lemma ShortLoopInterchangeable.length_eq [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (h : ShortLoopInterchangeable G C₁ C₂) :
    cycleLength C₁ = cycleLength C₂ := h.2.2.1

/-- Kolodzik's URF-pair-relation implies short loop-interchangeability (Section 3.2). -/
theorem URFPairRelated.shortLoopInterchangeable [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (h : URFPairRelated G C₁ C₂) :
    ShortLoopInterchangeable G C₁ C₂ := by
  rcases h with ⟨hC₁, hC₂, hlen, _, X, hXlt, hsum⟩
  exact ⟨hC₁, hC₂, hlen, X, hXlt, hsum⟩

/-- Short loop-interchangeability implies polyhedron-interchangeability (Section 3.2). -/
theorem ShortLoopInterchangeable.polyhedronInterchangeable [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {C₁ C₂ : G.cycleSpace} (h : ShortLoopInterchangeable G C₁ C₂) :
    PolyhedronInterchangeable G C₁ C₂ := by
  rcases h with ⟨hC₁, hC₂, hlen, Y, hYlt, hsum⟩
  obtain ⟨M, hM, hC₂M⟩ := mem_relevantCycles_iff.mp hC₂
  refine polyhedronInterchangeable_of_split hC₁ hC₂ hlen (X := ∅) (Y := Y) (M := M)
    (fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim) (Finset.notMem_empty _) hYlt hM
    (Finset.insert_subset_iff.mpr ⟨hC₂M, Finset.empty_subset _⟩) ?_
  simpa using hsum

/-- Short loop-interchangeability is reflexive on `RelevantCycles G` (`Lem:TrInt_Eq_Rel`). -/
theorem shortLoopInterchangeable_refl [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C : G.cycleSpace} (hC : C ∈ RelevantCycles G) :
    ShortLoopInterchangeable G C C :=
  ⟨hC, hC, rfl, ∅, fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim, by simp⟩

/-- Short loop-interchangeability is symmetric (`Lem:TrInt_Eq_Rel`). -/
theorem shortLoopInterchangeable_symm [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (h : ShortLoopInterchangeable G C₁ C₂) :
    ShortLoopInterchangeable G C₂ C₁ := by
  rcases h with ⟨hC₁, hC₂, hlen, Y, hYlt, hsum⟩
  refine ⟨hC₂, hC₁, hlen.symm, Y, fun C hC ↦ hlen ▸ hYlt C hC, ?_⟩
  calc C₂ = C₂ + ((∑ C ∈ Y, C) + ∑ C ∈ Y, C) := by rw [zmod2_add_self_sli, add_zero]
    _ = (C₂ + ∑ C ∈ Y, C) + ∑ C ∈ Y, C := (add_assoc _ _ _).symm
    _ = C₁ + ∑ C ∈ Y, C := by rw [← hsum]

/-- Short loop-interchangeability is transitive (`Lem:TrInt_Eq_Rel`). -/
theorem shortLoopInterchangeable_trans [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ C₃ : G.cycleSpace}
    (h12 : ShortLoopInterchangeable G C₁ C₂) (h23 : ShortLoopInterchangeable G C₂ C₃) :
    ShortLoopInterchangeable G C₁ C₃ := by
  classical
  rcases h12 with ⟨hC₁, _, hlen₁₂, Y₁, hY₁lt, hsum₁⟩
  rcases h23 with ⟨_, hC₃, hlen₂₃, Y₂, hY₂lt, hsum₂⟩
  refine ⟨hC₁, hC₃, hlen₁₂.trans hlen₂₃, symmDiff Y₁ Y₂, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_symmDiff.mp hC with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hY₁lt C h1
    · exact hlen₁₂ ▸ hY₂lt C h2
  · rw [sum_symmDiff_zmod2, hsum₁, hsum₂]
    abel

/-- Short loop-interchangeability is an equivalence relation on `RelevantCycles G`
(`Lem:TrInt_Eq_Rel`). -/
theorem shortLoopInterchangeable_equivalence [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    Equivalence (fun a b : RelevantCycles G ↦ ShortLoopInterchangeable G a.1 b.1) :=
  ⟨fun a ↦ shortLoopInterchangeable_refl a.2, fun h ↦ shortLoopInterchangeable_symm h,
    fun h1 h2 ↦ shortLoopInterchangeable_trans h1 h2⟩

/-- **MCB expansion characterization of `sli` (`Lem:TrEx_Alg`)**: for any fixed MCB `M` and
equal-length relevant cycles `C₁, C₂`, `ShortLoopInterchangeable G C₁ C₂` iff `expand M C₁`
and `expand M C₂` have symmetric difference consisting of cycles in `M` strictly shorter than
`C₁`. -/
theorem shortLoopInterchangeable_iff_expand_symmDiff [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {M : Finset G.cycleSpace} (hM : IsMCB G M) {C₁ C₂ : G.cycleSpace}
    (hC₁ : C₁ ∈ RelevantCycles G) (hC₂ : C₂ ∈ RelevantCycles G)
    (hlen : cycleLength C₁ = cycleLength C₂) :
    ShortLoopInterchangeable G C₁ C₂ ↔
      ∃ Y : Finset G.cycleSpace,
        Y ⊆ M ∧ (∀ C ∈ Y, cycleLength C < cycleLength C₁) ∧
        expand M C₁ = symmDiff (expand M C₂) Y := by
  constructor
  · rintro ⟨_, _, _, Y, hYlt, hsum⟩
    obtain ⟨Y', hY'M, hY'le, hY'sum⟩ := smallCycs_to_mcb hM (k := cycleLength C₁ - 1) (Y := Y)
      (fun C hC ↦ by have := hYlt C hC; omega)
    have hY'lt : ∀ C ∈ Y', cycleLength C < cycleLength C₁ := by
      intro C hC
      have hpos : 3 ≤ cycleLength C :=
        RelevantCycles.three_le_cycleLength (mem_relevantCycles_iff.mpr ⟨M, hM, hY'M hC⟩)
      have := hY'le C hC
      omega
    refine ⟨Y', hY'M, hY'lt, ?_⟩
    rw [← hY'sum] at hsum
    have h1 : C₁ = C₂ + ∑ C ∈ Y', C := hsum
    have hExpY' : expand M (∑ C ∈ Y', C) = Y' :=
      expand_eq_of_subset_sum_eq hM.1 hY'M rfl
    rw [h1, expand_add hM.1, hExpY']
  · rintro ⟨Y, hYM, hYlt, hexp⟩
    refine ⟨hC₁, hC₂, hlen, Y, hYlt, ?_⟩
    have hs := congrArg (fun S : Finset G.cycleSpace ↦ ∑ C ∈ S, C) hexp
    rw [sum_expand hM.1 C₁, sum_symmDiff_zmod2, sum_expand hM.1 C₂] at hs
    exact hs

/-- Equivalent filter formulation of `Lem:TrEx_Alg`: `C₁` and `C₂` are `sli` iff their MCB
expansions in `M` have identical equal-length coordinates. -/
theorem shortLoopInterchangeable_iff_expand_filter_eq [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {M : Finset G.cycleSpace} (hM : IsMCB G M) {C₁ C₂ : G.cycleSpace}
    (hC₁ : C₁ ∈ RelevantCycles G) (hC₂ : C₂ ∈ RelevantCycles G)
    (hlen : cycleLength C₁ = cycleLength C₂) :
    ShortLoopInterchangeable G C₁ C₂ ↔
      (expand M C₁).filter (fun C ↦ cycleLength C = cycleLength C₁) =
        (expand M C₂).filter (fun C ↦ cycleLength C = cycleLength C₁) := by
  rw [shortLoopInterchangeable_iff_expand_symmDiff hM hC₁ hC₂ hlen]
  constructor
  · rintro ⟨Y, _, hYlt, hexp⟩
    rw [hexp]
    ext C
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    constructor
    · rintro ⟨(⟨h1, _⟩ | ⟨h2, _⟩), hlenC⟩
      · exact ⟨h1, hlenC⟩
      · have := hYlt C h2; omega
    · rintro ⟨hC2, hlenC⟩
      refine ⟨Or.inl ⟨hC2, fun hY ↦ ?_⟩, hlenC⟩
      have := hYlt C hY; omega
  · intro hfilt
    let Y := symmDiff ((expand M C₁).filter fun C ↦ cycleLength C < cycleLength C₁)
      ((expand M C₂).filter fun C ↦ cycleLength C < cycleLength C₁)
    refine ⟨Y, ?_, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_symmDiff.mp hC with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact expand_subset hM.1 C₁ (Finset.mem_filter.mp h1).1
      · exact expand_subset hM.1 C₂ (Finset.mem_filter.mp h2).1
    · intro C hC
      rcases Finset.mem_symmDiff.mp hC with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact (Finset.mem_filter.mp h1).2
      · exact (Finset.mem_filter.mp h2).2
    · ext C
      have hle1 : C ∈ expand M C₁ → cycleLength C ≤ cycleLength C₁ :=
        (relevant_mcb_test hM C₁).1 C
      have hle2 : C ∈ expand M C₂ → cycleLength C ≤ cycleLength C₁ := fun h ↦
        ((relevant_mcb_test hM C₂).1 C h).trans_eq hlen.symm
      have hfeq : C ∈ (expand M C₁).filter (fun x ↦ cycleLength x = cycleLength C₁) ↔
          C ∈ (expand M C₂).filter (fun x ↦ cycleLength x = cycleLength C₁) := by rw [hfilt]
      simp only [Y, Finset.mem_symmDiff, Finset.mem_filter] at hfeq ⊢
      by_cases hc : cycleLength C = cycleLength C₁
      · constructor
        · intro h1
          have h2 : C ∈ expand M C₂ := (hfeq.mp ⟨h1, hc⟩).1
          exact Or.inl ⟨h2, fun hsym ↦ by
            rcases hsym with ⟨⟨_, hlt⟩, _⟩ | ⟨⟨_, hlt⟩, _⟩ <;> omega⟩
        · rintro (⟨h2, _⟩ | ⟨⟨_, hlt⟩, _⟩ | ⟨⟨_, hlt⟩, _⟩)
          · exact (hfeq.mpr ⟨h2, hc⟩).1
          · omega
          · omega
      · constructor
        · intro h1
          have hlt1 : cycleLength C < cycleLength C₁ := lt_of_le_of_ne (hle1 h1) hc
          by_cases h2 : C ∈ expand M C₂
          · exact Or.inl ⟨h2, fun hsym ↦ by
              rcases hsym with ⟨_, hnot⟩ | ⟨_, hnot⟩
              · exact hnot ⟨h2, hlt1⟩
              · exact hnot ⟨h1, hlt1⟩⟩
          · exact Or.inr ⟨Or.inl ⟨⟨h1, hlt1⟩, fun h ↦ h2 h.1⟩, h2⟩
        · rintro (⟨h2, hnotY⟩ | ⟨hY, hnot2⟩)
          · by_contra hnot1
            have hlt2 : cycleLength C < cycleLength C₁ := lt_of_le_of_ne (hle2 h2) hc
            exact hnotY (Or.inr ⟨⟨h2, hlt2⟩, fun h ↦ hnot1 h.1⟩)
          · rcases hY with ⟨⟨h1, _⟩, _⟩ | ⟨⟨h2, _⟩, _⟩
            · exact h1
            · exact absurd h2 hnot2

/-- **MCB exchange along `sli` (`Cor:TrInt_Exchanges`)**: if `ShortLoopInterchangeable G C₁ C₂`
and `C₁ ∈ M₁` for an MCB `M₁`, then `(M₁ \ {C₁}) ∪ {C₂}` is also an MCB. -/
theorem ShortLoopInterchangeable.mcb_exchange [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (h : ShortLoopInterchangeable G C₁ C₂) {M₁ : Finset G.cycleSpace}
    (hM₁ : IsMCB G M₁) (hC₁M₁ : C₁ ∈ M₁) :
    IsMCB G (insert C₂ (M₁.erase C₁)) := by
  have hsym := shortLoopInterchangeable_symm h
  obtain ⟨Y, _, hYlt, hexp⟩ :=
    (shortLoopInterchangeable_iff_expand_symmDiff hM₁ hsym.relevant_left hsym.relevant_right
      hsym.length_eq).mp hsym
  have hC₁_mem : C₁ ∈ expand M₁ C₂ := by
    rw [hexp, expand_mem hM₁.1 hC₁M₁, Finset.mem_symmDiff]
    refine Or.inl ⟨Finset.mem_singleton_self C₁, fun hY ↦ ?_⟩
    have := hYlt C₁ hY
    rw [hsym.length_eq] at this
    omega
  exact (relevant_mcb_test hM₁ C₂).2.2 C₁ hC₁_mem hsym.length_eq.symm

/-- The `sli` equivalence class of `C` inside `RelevantCycles G` (empty if
`C ∉ RelevantCycles G`). -/
@[expose] noncomputable def sliClass [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (C : G.cycleSpace) : Finset G.cycleSpace :=
  by
    classical
    exact (RelevantCycles G).filter fun C' ↦ ShortLoopInterchangeable G C C'

@[simp]
lemma mem_sliClass_iff [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C C' : G.cycleSpace} :
    C' ∈ sliClass G C ↔ C' ∈ RelevantCycles G ∧ ShortLoopInterchangeable G C C' := by
  classical
  dsimp only [sliClass]
  exact Finset.mem_filter

lemma sliClass_subset_piClass [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (C : G.cycleSpace) : sliClass G C ⊆ piClass G C := by
  intro C' hC'
  rcases mem_sliClass_iff.mp hC' with ⟨hrel, hsli⟩
  exact mem_piClass_iff.mpr ⟨hrel, hsli.polyhedronInterchangeable⟩

/-- **Rank bound for `sli` classes (`Cor:tr_intchg_rank`)**: every `sli` class intersects any
MCB `M` in at most one cycle (`|M ∩ S| ≤ 1`). -/
theorem card_inter_sliClass_le_one [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {M : Finset G.cycleSpace} (hM : IsMCB G M) (C : G.cycleSpace) :
    (M ∩ sliClass G C).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro C₁ h1 C₂ h2
  rcases Finset.mem_inter.mp h1 with ⟨hC₁M, hC₁S⟩
  rcases Finset.mem_inter.mp h2 with ⟨hC₂M, hC₂S⟩
  rcases mem_sliClass_iff.mp hC₁S with ⟨hC₁rel, hsli1⟩
  rcases mem_sliClass_iff.mp hC₂S with ⟨hC₂rel, hsli2⟩
  have hsli12 : ShortLoopInterchangeable G C₁ C₂ :=
    shortLoopInterchangeable_trans (shortLoopInterchangeable_symm hsli1) hsli2
  have hfilt := (shortLoopInterchangeable_iff_expand_filter_eq hM hC₁rel hC₂rel
    hsli12.length_eq).mp hsli12
  rw [expand_mem hM.1 hC₁M, expand_mem hM.1 hC₂M] at hfilt
  have hmem : C₁ ∈ ({C₂} : Finset G.cycleSpace).filter
      (fun x ↦ cycleLength x = cycleLength C₁) := by
    rw [← hfilt]
    exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self C₁, rfl⟩
  exact Finset.mem_singleton.mp (Finset.mem_filter.mp hmem).1

end ShortLoopInterchangeability

end Papers.arxiv_2511_09732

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

public import Papers.arxiv_2511_09732.CycleSpaceBasis

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Linarith

/-!
# Mutual Relevance and Gleiss Interchangeability Equivalence

This module formalizes the unguarded MCB relevance criterion, the auxiliary mutual-relevance theory
from Appendix A.1 (`app:additional_lems`), and the equivalence-relation property of Gleiss
interchangeability (`sub:background_partitions`) from Perrin E. Ruth and Maria K. Cameron,
*Theory and algorithms for clusters of cycles in graphs for material networks*
(`arXiv:2511.09732v1`).

## Main declarations

* `mem_relevantCycles_iff_exists_expand_eq_length`: unguarded relevance criterion for all cycles
  including `0` (`Lem:Relevant_MCB_Test`).
* `smallCycs_to_mcb`: replacing a set of cycles bounded by `k` with a subset of an MCB bounded by
  `k` having the same `ZMod 2` sum (`Lem:SmallCycs2MCB`).
* `IsMutuallyRelevant`, `not_isMutuallyRelevant_iff`: mutual relevance of cycle sets
  (`def:mut_rel`) and its linear-dependence-modulo-shorter-cycles characterization for equal-length
  relevant sets (`Lem:mut_rel_2`).
* `gleissInterchangeable_refl`, `gleissInterchangeable_symm`, `gleissInterchangeable_trans`:
  Gleiss interchangeability is an equivalence relation on `RelevantCycles G`.

## Source correspondence

Corresponds to `Exchangeable_Cycles_ArXiv.tex`:
* `\label{Lem:Relevant_MCB_Test}` (unguarded): `mem_relevantCycles_iff_exists_expand_eq_length`.
* Section 2.2.2 (`L1325`): `gleissInterchangeable_refl`, `gleissInterchangeable_symm`,
  `gleissInterchangeable_trans`.
* `\label{app:additional_lems}`, `\label{Lem:SmallCycs2MCB}`: `smallCycs_to_mcb`.
* `\label{def:mut_rel}`, `\label{Lem:mut_rel_2}`: `IsMutuallyRelevant`,
  `not_isMutuallyRelevant_iff`.

## Formalization Notes

None for the results in this module (`arXiv:2511.09732v1`).
-/

public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset

section MutualRelevance

variable {V : Type*} [DecidableEq V]

private lemma zmod2_add_self' {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h := add_smul (1 : ZMod 2) (1 : ZMod 2) x
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, zero_smul, one_smul] at h
  exact h.symm

private lemma zmod2_eq_zero_or_one' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Unguarded form of `relevant_mcb_test` (`Lem:Relevant_MCB_Test`): for every cycle `C` and MCB
`M`, `C ∈ RelevantCycles G` iff `∃ B ∈ expand M C, cycleLength B = cycleLength C` (both sides are
false for `C = 0`). -/
theorem mem_relevantCycles_iff_exists_expand_eq_length [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {M : Finset G.cycleSpace} (hM : IsMCB G M) (C : G.cycleSpace) :
    C ∈ RelevantCycles G ↔ ∃ B ∈ expand M C, cycleLength B = cycleLength C := by
  by_cases hC : C = 0
  · subst hC
    constructor
    · intro h
      exact absurd rfl (RelevantCycles.ne_zero h)
    · rintro ⟨B, hB, _⟩
      rw [expand_zero hM.1] at hB
      exact absurd hB (Finset.notMem_empty B)
  · exact (relevant_mcb_test hM C).2.1 hC

/-- Every relevant cycle has length at least `3`. -/
lemma RelevantCycles.three_le_cycleLength [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C : G.cycleSpace} (hC : C ∈ RelevantCycles G) : 3 ≤ cycleLength C := by
  obtain ⟨γ, rfl⟩ := RelevantCycles.exists_simpleCycle hC
  rw [cycleLength_simpleCycle]
  exact γ.three_le_length

/-- **Bounded-length replacement in an MCB (`Lem:SmallCycs2MCB`)**: if `Y` is a finite set of
cycles of length at most `k`, then `expand M (∑ C ∈ Y, C)` is a subset of `M` whose elements all
have length at most `k` and sum to `∑ C ∈ Y, C`. -/
theorem smallCycs_to_mcb [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {M : Finset G.cycleSpace} (hM : IsMCB G M) {k : ℕ} {Y : Finset G.cycleSpace}
    (hY : ∀ C ∈ Y, cycleLength C ≤ k) :
    ∃ Y' : Finset G.cycleSpace,
      Y' ⊆ M ∧ (∀ C' ∈ Y', cycleLength C' ≤ k) ∧ (∑ C' ∈ Y', C') = ∑ C ∈ Y, C := by
  refine ⟨expand M (∑ C ∈ Y, C), expand_subset hM.1 _, ?_, sum_expand hM.1 _⟩
  intro C' hC'
  have hbi := mem_expand_sum_mem_biUnion hM.1 Y id hC'
  obtain ⟨C, hCY, hC'C⟩ := Finset.mem_biUnion.mp hbi
  exact ((relevant_mcb_test hM C).1 C' hC'C).trans (hY C hCY)

/-- **Mutual relevance (`def:mut_rel`)**: a set of cycles `X` is *mutually relevant* if there
exists a minimum cycle basis `M` containing `X`. -/
def IsMutuallyRelevant (G : SimpleGraph V) [Fintype G.edgeSet]
    (X : Finset G.cycleSpace) : Prop :=
  ∃ M : Finset G.cycleSpace, IsMCB G M ∧ X ⊆ M

lemma isMutuallyRelevant_def (G : SimpleGraph V) [Fintype G.edgeSet]
    (X : Finset G.cycleSpace) :
    IsMutuallyRelevant G X ↔ ∃ M : Finset G.cycleSpace, IsMCB G M ∧ X ⊆ M := Iff.rfl

lemma IsMutuallyRelevant.subset {G : SimpleGraph V} [Fintype G.edgeSet]
    {X Y : Finset G.cycleSpace} (hY : IsMutuallyRelevant G Y) (hXY : X ⊆ Y) :
    IsMutuallyRelevant G X := by
  obtain ⟨M, hM, hYM⟩ := hY
  exact ⟨M, hM, hXY.trans hYM⟩

lemma isMutuallyRelevant_empty [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    IsMutuallyRelevant G ∅ := by
  obtain ⟨M, hM⟩ := exists_isMCB G
  exact ⟨M, hM, Finset.empty_subset M⟩

@[simp]
lemma isMutuallyRelevant_singleton_iff [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (C : G.cycleSpace) :
    IsMutuallyRelevant G {C} ↔ C ∈ RelevantCycles G := by
  simp [isMutuallyRelevant_def, mem_relevantCycles_iff]

lemma IsMutuallyRelevant.subset_relevantCycles [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {X : Finset G.cycleSpace} (hX : IsMutuallyRelevant G X) :
    X ⊆ RelevantCycles G := by
  obtain ⟨M, hM, hXM⟩ := hX
  intro C hC
  exact mem_relevantCycles_iff.mpr ⟨M, hM, hXM hC⟩

lemma IsMutuallyRelevant.linearIndependent {G : SimpleGraph V} [Fintype G.edgeSet]
    {X : Finset G.cycleSpace} (hX : IsMutuallyRelevant G X) :
    LinearIndependent (ZMod 2) (Subtype.val : X → G.cycleSpace) := by
  obtain ⟨M, hM, hXM⟩ := hX
  let f : ↥X → ↥M := fun x ↦ ⟨x.1, hXM x.2⟩
  have hf : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥M → G.cycleSpace) h)
  exact hM.1.1.comp f hf

private lemma exists_maximal_mutuallyRelevant_subset [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {X : Finset G.cycleSpace} (hnot : ¬ IsMutuallyRelevant G X) :
    ∃ Y : Finset G.cycleSpace, Y ⊆ X ∧ IsMutuallyRelevant G Y ∧
      ∃ C ∈ X, C ∉ Y ∧ ¬ IsMutuallyRelevant G (insert C Y) := by
  classical
  let cands := X.powerset.filter (IsMutuallyRelevant G)
  have hne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.empty_subset _), isMutuallyRelevant_empty G⟩⟩
  obtain ⟨Y, hYcands, hYmax⟩ := cands.exists_max_image Finset.card hne
  have hYX : Y ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hYcands).1
  have hYmr : IsMutuallyRelevant G Y := (Finset.mem_filter.mp hYcands).2
  have hneXY : Y ≠ X := by
    intro h
    subst h
    exact hnot hYmr
  have hss : Y ⊂ X := Finset.ssubset_iff_subset_ne.mpr ⟨hYX, hneXY⟩
  obtain ⟨C, hCX, hCY⟩ := Finset.exists_of_ssubset hss
  refine ⟨Y, hYX, hYmr, C, hCX, hCY, fun hins ↦ ?_⟩
  have hsubins : insert C Y ⊆ X := Finset.insert_subset_iff.mpr ⟨hCX, hYX⟩
  have hmemins : insert C Y ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubins, hins⟩
  have hle := hYmax (insert C Y) hmemins
  rw [Finset.card_insert_of_notMem hCY] at hle
  omega

/-- **Equal-length mutual relevance criterion (`Lem:mut_rel_2`)**: an equal-length subset
`X ⊆ RelevantCycles G` fails to be mutually relevant if and only if some nonempty subset `S ⊆ X`
sums to a sum of strictly shorter cycles. -/
theorem not_isMutuallyRelevant_iff [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {X : Finset G.cycleSpace} (hXrel : X ⊆ RelevantCycles G) {L : ℕ}
    (hXlen : ∀ C ∈ X, cycleLength C = L) :
    ¬ IsMutuallyRelevant G X ↔
      ∃ S : Finset G.cycleSpace, S ⊆ X ∧ S.Nonempty ∧
        ∃ Y : Finset G.cycleSpace, (∀ C' ∈ Y, cycleLength C' < L) ∧
          (∑ C ∈ S, C) = ∑ C' ∈ Y, C' := by
  classical
  constructor
  · intro hnot
    obtain ⟨Y, hYX, hYmr, C, hCX, hCY, hnotIns⟩ := exists_maximal_mutuallyRelevant_subset hnot
    obtain ⟨M, hM, hYM⟩ := hYmr
    have hCrel : C ∈ RelevantCycles G := hXrel hCX
    have hC_len : cycleLength C = L := hXlen C hCX
    have hExpLe : ∀ B ∈ expand M C, cycleLength B ≤ L := fun B hB ↦ by
      rw [← hC_len]
      exact (relevant_mcb_test hM C).1 B hB
    let S_eq : Finset G.cycleSpace := (expand M C).filter fun B ↦ cycleLength B = L
    let Y_lt : Finset G.cycleSpace := (expand M C).filter fun B ↦ cycleLength B < L
    have hS_eq_sub_Y : S_eq ⊆ Y := by
      intro B hB
      rw [Finset.mem_filter] at hB
      by_contra hnotY
      have hMCB' : IsMCB G (insert C (M.erase B)) :=
        (relevant_mcb_test hM C).2.2 B hB.1 (hB.2.trans hC_len.symm)
      refine hnotIns ⟨insert C (M.erase B), hMCB', ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxY
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun h ↦ hnotY (h ▸ hxY), hYM hxY⟩)
    have hUnion : S_eq ∪ Y_lt = expand M C := by
      ext B
      simp only [S_eq, Y_lt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro hB
        have hle := hExpLe B hB
        rcases eq_or_lt_of_le hle with h | h
        · exact Or.inl ⟨hB, h⟩
        · exact Or.inr ⟨hB, h⟩
    have hDisj : Disjoint S_eq Y_lt := by
      rw [Finset.disjoint_left]
      intro B h1 h2
      rw [Finset.mem_filter] at h1 h2
      omega
    have hsumC : C = (∑ B ∈ S_eq, B) + ∑ B ∈ Y_lt, B := by
      rw [← Finset.sum_union hDisj, hUnion, sum_expand hM.1 C]
    have hsum_eq : (∑ B ∈ insert C S_eq, B) = ∑ B ∈ Y_lt, B := by
      have hC_not_Seq : C ∉ S_eq := fun h ↦ hCY (hS_eq_sub_Y h)
      rw [Finset.sum_insert hC_not_Seq, hsumC]
      calc ((∑ B ∈ S_eq, B) + ∑ B ∈ Y_lt, B) + ∑ B ∈ S_eq, B
          = ((∑ B ∈ S_eq, B) + ∑ B ∈ S_eq, B) + ∑ B ∈ Y_lt, B := by abel
        _ = ∑ B ∈ Y_lt, B := by rw [zmod2_add_self', zero_add]
    refine ⟨insert C S_eq, ?_, Finset.insert_nonempty C S_eq, Y_lt, ?_, hsum_eq⟩
    · exact Finset.insert_subset_iff.mpr ⟨hCX, hS_eq_sub_Y.trans hYX⟩
    · intro B hB
      exact (Finset.mem_filter.mp hB).2
  · rintro ⟨S, hSX, ⟨C₁, hC₁S⟩, Y, hYlt, hsumEq⟩ ⟨M, hM, hXM⟩
    have hSM : S ⊆ M := hSX.trans hXM
    have hC₁M : C₁ ∈ M := hSM hC₁S
    have hS'_sub : S.erase C₁ ⊆ M := (Finset.erase_subset C₁ S).trans hSM
    have hsumC₁ : C₁ + ∑ C ∈ S.erase C₁, C = ∑ C' ∈ Y, C' := by
      rw [Finset.add_sum_erase S (fun C ↦ C) hC₁S, hsumEq]
    obtain ⟨Y', hY'M, hY'lt, hY'sum⟩ := smallCycs_to_mcb hM (k := L - 1) (Y := Y) (fun B hB ↦ by
      have hlt := hYlt B hB
      omega)
    have hY'len : ∀ B ∈ Y', cycleLength B < L := by
      intro B hB
      have hBM : B ∈ M := hY'M hB
      have hBpos : 3 ≤ cycleLength B :=
        RelevantCycles.three_le_cycleLength (mem_relevantCycles_iff.mpr ⟨M, hM, hBM⟩)
      have hle := hY'lt B hB
      omega
    have hsum_diff : (∑ B ∈ symmDiff (S.erase C₁) Y', B) = C₁ := by
      rw [sum_symmDiff_zmod2, hY'sum, ← hsumC₁]
      calc (∑ C ∈ S.erase C₁, C) + (C₁ + ∑ C ∈ S.erase C₁, C)
          = C₁ + ((∑ C ∈ S.erase C₁, C) + ∑ C ∈ S.erase C₁, C) := by abel
        _ = C₁ := by rw [zmod2_add_self', add_zero]
    have hsubM : symmDiff (S.erase C₁) Y' ⊆ M := by
      intro B hB
      rcases Finset.mem_symmDiff.mp hB with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hS'_sub h1
      · exact hY'M h2
    have hExp : expand M C₁ = symmDiff (S.erase C₁) Y' :=
      expand_eq_of_subset_sum_eq hM.1 hsubM hsum_diff
    rw [expand_mem hM.1 hC₁M] at hExp
    have hmem : C₁ ∈ symmDiff (S.erase C₁) Y' := by
      rw [← hExp]; exact Finset.mem_singleton_self C₁
    rcases Finset.mem_symmDiff.mp hmem with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact (Finset.mem_erase.mp h1).1 rfl
    · have h1 := hXlen C₁ (hSX hC₁S)
      have h2' := hY'len C₁ h2
      omega

end MutualRelevance

section GleissEquivalence

variable {V : Type*} [DecidableEq V]

private lemma linearIndependent_insert_of_notMem_span {M : Type*} [DecidableEq M]
    [AddCommGroup M] [Module (ZMod 2) M] {S : Finset M}
    (hS : LinearIndependent (ZMod 2) (Subtype.val : S → M))
    {x : M} (hx : x ∉ Submodule.span (ZMod 2) (S : Set M)) :
    LinearIndependent (ZMod 2) (Subtype.val : ↥(insert x S) → M) := by
  classical
  have hxS : x ∉ S := fun h ↦ hx (Submodule.subset_span (Finset.mem_coe.mpr h))
  rw [Fintype.linearIndependent_iff] at hS ⊢
  intro g hsum i
  let g' : M → M := fun y ↦ if hy : y ∈ insert x S then g ⟨y, hy⟩ • y else 0
  have h1 : (∑ j : ↥(insert x S), g j • j.1) = ∑ y ∈ insert x S, g' y := by
    refine Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ j.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ ?_)
    dsimp only [g']
    split_ifs with h
    · rfl
    · exact absurd j.2 h
  have h2 : (∑ j : ↥S, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • j.1) = ∑ y ∈ S, g' y := by
    refine Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ j.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ ?_)
    dsimp only [g']
    split_ifs with h
    · rfl
    · exact absurd (Finset.mem_insert_of_mem j.2) h
  have hsum_split : g ⟨x, Finset.mem_insert_self x S⟩ • x +
      ∑ j : ↥S, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • j.1 = 0 := by
    rw [← hsum, h1, Finset.sum_insert hxS, h2]
    dsimp only [g']
    split_ifs with h
    · rfl
    · exact absurd (Finset.mem_insert_self x S) h
  have hx0 : g ⟨x, Finset.mem_insert_self x S⟩ = 0 := by
    by_contra hne
    have hx1 : g ⟨x, Finset.mem_insert_self x S⟩ = 1 :=
      (zmod2_eq_zero_or_one' _).resolve_left hne
    rw [hx1, one_smul] at hsum_split
    have hx_eq : x = ∑ j : ↥S, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • j.1 := by
      calc x = x + 0 := (add_zero x).symm
        _ = x + ((∑ j : ↥S, _) + ∑ j : ↥S, _) := by rw [zmod2_add_self']
        _ = (x + ∑ j : ↥S, _) + ∑ j : ↥S, _ := (add_assoc _ _ _).symm
        _ = ∑ j : ↥S, _ := by rw [hsum_split, zero_add]
    refine hx ?_
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr j.2))
  have hsumS : (∑ j : ↥S, g ⟨j.1, Finset.mem_insert_of_mem j.2⟩ • j.1) = 0 := by
    rwa [hx0, zero_smul, zero_add] at hsum_split
  have hgS := hS _ hsumS
  rcases Finset.mem_insert.mp i.2 with hix | hiS
  · have hieq : i = ⟨x, Finset.mem_insert_self x S⟩ := Subtype.ext hix
    exact hieq ▸ hx0
  · exact hgS ⟨i.1, hiS⟩

private lemma linearIndependent_subset {M : Type*} {B S : Finset M} [AddCommGroup M]
    [Module (ZMod 2) M] (hB : LinearIndependent (ZMod 2) (Subtype.val : ↥B → M))
    (hSB : S ⊆ B) : LinearIndependent (ZMod 2) (Subtype.val : ↥S → M) := by
  let f : ↥S → ↥B := fun x ↦ ⟨x.1, hSB x.2⟩
  exact hB.comp f (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥B → M) h))

private lemma exists_subset_sum_eq_of_mem_span {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {S : Finset M} {v : M}
    (hv : v ∈ Submodule.span (ZMod 2) (S : Set M)) :
    ∃ T : Finset M, T ⊆ S ∧ (∑ x ∈ T, x) = v := by
  classical
  obtain ⟨f, hf⟩ := (Submodule.mem_span_finset' (R := ZMod 2)).mp hv
  let A : Finset ↥S := Finset.univ.filter fun a : ↥S ↦ f a = 1
  refine ⟨A.image Subtype.val, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact a.2
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), Finset.sum_filter, ← hf]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rcases zmod2_eq_zero_or_one' (f a) with h | h <;> simp [h]

private lemma subset_eq_of_subset_sum_eq {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] {B S₁ S₂ : Finset M}
    (hB : LinearIndependent (ZMod 2) (Subtype.val : ↥B → M))
    (hS₁ : S₁ ⊆ B) (hS₂ : S₂ ⊆ B) (hsum : (∑ x ∈ S₁, x) = ∑ x ∈ S₂, x) :
    S₁ = S₂ := by
  classical
  have hzero : (∑ x ∈ symmDiff S₁ S₂, x) = 0 := by
    rw [sum_symmDiff_zmod2, hsum, zmod2_add_self']
  have hsub : symmDiff S₁ S₂ ⊆ B := fun x hx ↦ by
    rcases Finset.mem_symmDiff.mp hx with ⟨h, _⟩ | ⟨h, _⟩
    · exact hS₁ h
    · exact hS₂ h
  let g : ↥B → ZMod 2 := fun i ↦ if i.1 ∈ symmDiff S₁ S₂ then 1 else 0
  have hlin : (∑ i : ↥B, g i • i.1) = 0 := by
    have hsum' : (∑ i : ↥B, g i • i.1) = ∑ x ∈ symmDiff S₁ S₂, x := by
      let f : ↥B → M := fun i ↦ g i • i.1
      have hf1 : (∑ i : ↥B, f i) = ∑ x ∈ B, if x ∈ symmDiff S₁ S₂ then x else 0 := by
        refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ i.2)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ ↦ ?_)
        by_cases hx : i.1 ∈ symmDiff S₁ S₂ <;> simp [f, g, hx]
      rw [hf1, ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun x ↦ ?_) (fun _ _ ↦ rfl)
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hx ↦ hsub hx
    rw [hsum', hzero]
  have hg := (Fintype.linearIndependent_iff.mp hB) g hlin
  have hemp : symmDiff S₁ S₂ = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have hxg := hg ⟨x, hsub hx⟩
    simp [g, hx] at hxg
  exact symmDiff_eq_bot.mp hemp

private lemma linearIndependent_union_subset_span {M : Type*} [DecidableEq M]
    [AddCommGroup M] [Module (ZMod 2) M] (B₀ T : Finset M)
    (hB₀ : LinearIndependent (ZMod 2) (Subtype.val : ↥B₀ → M)) :
    ∃ B : Finset M, B₀ ⊆ B ∧ B ⊆ B₀ ∪ T ∧
      LinearIndependent (ZMod 2) (Subtype.val : ↥B → M) ∧
      (T : Set M) ⊆ Submodule.span (ZMod 2) (B : Set M) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨B₀, Subset.rfl, Finset.subset_union_left, hB₀, by simp⟩
  | @insert t T' _ ih =>
    obtain ⟨B, hB₀B, hBB₀T, hBind, hTspan⟩ := ih
    by_cases htB : t ∈ Submodule.span (ZMod 2) (B : Set M)
    · refine ⟨B, hB₀B, hBB₀T.trans (Finset.union_subset_union_right
        (Finset.subset_insert _ _)), hBind, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxT
      · exact htB
      · exact hTspan (Finset.mem_coe.mpr hxT)
    · refine ⟨insert t B, hB₀B.trans (Finset.subset_insert _ _), ?_,
        linearIndependent_insert_of_notMem_span hBind htB, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · have hx' := hBB₀T hxB
          rcases Finset.mem_union.mp hx' with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)
      · intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxT
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        · exact Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
            (hTspan (Finset.mem_coe.mpr hxT))

private lemma linearIndependent_exchange_sum {M : Type*} [DecidableEq M]
    [AddCommGroup M] [Module (ZMod 2) M] {c₁ c₂ : M} {X : Finset M}
    (hc₂X : c₂ ∉ X)
    (hInd : LinearIndependent (ZMod 2) (Subtype.val : ↥(insert c₂ X) → M))
    (hsum : c₁ = c₂ + ∑ x ∈ X, x) :
    LinearIndependent (ZMod 2) (Subtype.val : ↥(insert c₁ X) → M) := by
  have hXind := linearIndependent_subset hInd (Finset.subset_insert c₂ X)
  have hc₁_not : c₁ ∉ Submodule.span (ZMod 2) (X : Set M) := by
    intro hmem
    have hc₂_eq : c₂ = c₁ + ∑ x ∈ X, x := by
      calc c₂ = c₂ + ((∑ x ∈ X, x) + ∑ x ∈ X, x) := by rw [zmod2_add_self', add_zero]
        _ = (c₂ + ∑ x ∈ X, x) + ∑ x ∈ X, x := (add_assoc _ _ _).symm
        _ = c₁ + ∑ x ∈ X, x := by rw [← hsum]
    have hc₂_mem : c₂ ∈ Submodule.span (ZMod 2) (X : Set M) := by
      rw [hc₂_eq]
      exact Submodule.add_mem _ hmem
        (Submodule.sum_mem _ fun x hx ↦ Submodule.subset_span (Finset.mem_coe.mpr hx))
    obtain ⟨S, hSX, hSsum⟩ := exists_subset_sum_eq_of_mem_span hc₂_mem
    have hSeq := subset_eq_of_subset_sum_eq hInd (hSX.trans (Finset.subset_insert c₂ X))
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self c₂ X))
      (by simpa using hSsum)
    exact hc₂X (hSX (hSeq ▸ Finset.mem_singleton_self c₂))
  exact linearIndependent_insert_of_notMem_span hXind hc₁_not

/-- Gleiss interchangeability is reflexive on `RelevantCycles G`. -/
theorem gleissInterchangeable_refl [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C : G.cycleSpace} (hC : C ∈ RelevantCycles G) : GleissInterchangeable G C C := by
  refine ⟨hC, hC, rfl, ∅, Finset.empty_subset _, Finset.notMem_empty _,
    Finset.notMem_empty _, ?_, by simp, by simp⟩
  have hEmpty : LinearIndependent (ZMod 2) (Subtype.val : ↥(∅ : Finset G.cycleSpace) →
      G.cycleSpace) := by
    rw [Fintype.linearIndependent_iff]
    intro g _ i
    exact absurd i.2 (Finset.notMem_empty _)
  exact linearIndependent_insert_of_notMem_span hEmpty (by simp [RelevantCycles.ne_zero hC])

/-- Gleiss interchangeability is symmetric (`def:intchg`). -/
theorem gleissInterchangeable_symm [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ : G.cycleSpace} (h : GleissInterchangeable G C₁ C₂) :
    GleissInterchangeable G C₂ C₁ := by
  rcases h with ⟨hC₁, hC₂, hlen, X, hXrel, hC₁X, hC₂X, hInd, hsum, hXlen⟩
  refine ⟨hC₂, hC₁, hlen.symm, X, hXrel, hC₂X, hC₁X,
    linearIndependent_exchange_sum hC₂X hInd hsum, ?_, fun C' hC' ↦ hlen ▸ hXlen C' hC'⟩
  calc C₂ = C₂ + ((∑ C' ∈ X, C') + ∑ C' ∈ X, C') := by rw [zmod2_add_self', add_zero]
    _ = (C₂ + ∑ C' ∈ X, C') + ∑ C' ∈ X, C' := (add_assoc _ _ _).symm
    _ = C₁ + ∑ C' ∈ X, C' := by rw [← hsum]

private lemma gleissInterchangeable_of_mem_expand [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {C₁ C₂ C₃ : G.cycleSpace}
    (hC₁ : C₁ ∈ RelevantCycles G) (hC₂ : C₂ ∈ RelevantCycles G)
    (hC₃rel : C₃ ∈ RelevantCycles G)
    (hlen₁₂ : cycleLength C₁ = cycleLength C₂) (hlen₁₃ : cycleLength C₁ = cycleLength C₃)
    (hC₁₂ : C₁ ≠ C₂) (hC₂₃ : C₂ ≠ C₃)
    {X : Finset G.cycleSpace} (hXrel : X ⊆ RelevantCycles G) (hC₁X : C₁ ∉ X)
    (hC₂X : C₂ ∉ X)
    (hInd : LinearIndependent (ZMod 2) (Subtype.val : ↥(insert C₂ X) → G.cycleSpace))
    (hsum : C₁ = C₂ + ∑ C' ∈ X, C') (hXlen : ∀ C' ∈ X, cycleLength C' ≤ cycleLength C₁)
    (hC₃X : C₃ ∈ X) : GleissInterchangeable G C₁ C₃ := by
  let Z := insert C₂ (X.erase C₃)
  refine ⟨hC₁, hC₃rel, hlen₁₃, Z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzX
    · exact hC₂
    · exact hXrel (Finset.mem_of_mem_erase hzX)
  · intro hC₁Z
    rcases Finset.mem_insert.mp hC₁Z with h12eq | hmem
    · exact hC₁₂ h12eq
    · exact hC₁X (Finset.mem_of_mem_erase hmem)
  · intro hC₃Z
    rcases Finset.mem_insert.mp hC₃Z with h23eq | hmem
    · exact hC₂₃ h23eq.symm
    · exact (Finset.mem_erase.mp hmem).1 rfl
  · have hEq : insert C₃ Z = insert C₂ X := by
      ext z
      simp only [Z, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | ⟨_, hz⟩)
        · exact Or.inr hC₃X
        · exact Or.inl rfl
        · exact Or.inr hz
      · rintro (rfl | hz)
        · exact Or.inr (Or.inl rfl)
        · by_cases hz3 : z = C₃
          · exact Or.inl hz3
          · exact Or.inr (Or.inr ⟨hz3, hz⟩)
    exact hEq ▸ hInd
  · have hC₂_not_erase : C₂ ∉ X.erase C₃ := fun h ↦ hC₂X (Finset.mem_of_mem_erase h)
    rw [Finset.sum_insert hC₂_not_erase, hsum]
    have hadd := Finset.add_sum_erase X (fun x ↦ x) hC₃X
    rw [← hadd]
    abel
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzX
    · exact hlen₁₂.symm.le
    · exact hXlen z (Finset.mem_of_mem_erase hzX)

/-- Gleiss interchangeability is transitive (`def:intchg`). -/
theorem gleissInterchangeable_trans [Finite V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {C₁ C₂ C₃ : G.cycleSpace}
    (h12 : GleissInterchangeable G C₁ C₂) (h23 : GleissInterchangeable G C₂ C₃) :
    GleissInterchangeable G C₁ C₃ := by
  by_cases h12eq : C₁ = C₂
  · subst h12eq; exact h23
  by_cases h23eq : C₂ = C₃
  · subst h23eq; exact h12
  rcases h12 with ⟨hC₁, hC₂, hlen₁₂, X, hXrel, hC₁X, hC₂X, hIndX, hsum₁, hXlen⟩
  rcases h23 with ⟨_, hC₃, hlen₂₃, Y, hYrel, hC₂Y, hC₃Y, hIndY, hsum₂, hYlen⟩
  have hlen₁₃ : cycleLength C₁ = cycleLength C₃ := hlen₁₂.trans hlen₂₃
  by_cases h13eq : C₁ = C₃
  · subst h13eq; exact gleissInterchangeable_refl hC₁
  by_cases hC₃X : C₃ ∈ X
  · exact gleissInterchangeable_of_mem_expand hC₁ hC₂ hC₃ hlen₁₂ hlen₁₃ h12eq h23eq
      hXrel hC₁X hC₂X hIndX hsum₁ hXlen hC₃X
  by_cases hC₁Y : C₁ ∈ Y
  · have hIndY_swap := linearIndependent_exchange_sum hC₃Y hIndY hsum₂
    have hsum₂_swap : C₃ = C₂ + ∑ C' ∈ Y, C' := by
      calc C₃ = C₃ + ((∑ C' ∈ Y, C') + ∑ C' ∈ Y, C') := by rw [zmod2_add_self', add_zero]
        _ = (C₃ + ∑ C' ∈ Y, C') + ∑ C' ∈ Y, C' := (add_assoc _ _ _).symm
        _ = C₂ + ∑ C' ∈ Y, C' := by rw [← hsum₂]
    have h31 := gleissInterchangeable_of_mem_expand hC₃ hC₂ hC₁ hlen₂₃.symm hlen₁₃.symm
      (Ne.symm h23eq) (Ne.symm h12eq) hYrel hC₃Y hC₂Y hIndY_swap hsum₂_swap
      (fun C' hC' ↦ hlen₂₃ ▸ hYlen C' hC') hC₁Y
    exact gleissInterchangeable_symm h31
  obtain ⟨B, hSB, hBU, hBind, hYspan⟩ :=
    linearIndependent_union_subset_span (insert C₂ X) Y hIndX
  let S₁ : Finset G.cycleSpace := insert C₂ X
  have hS₁_sum : (∑ x ∈ S₁, x) = C₁ := by
    rw [Finset.sum_insert hC₂X, ← hsum₁]
  have hC₃_spanB : C₃ ∈ Submodule.span (ZMod 2) (B : Set G.cycleSpace) := by
    have hC₃_eq : C₃ = C₂ + ∑ y ∈ Y, y := by
      calc C₃ = C₃ + ((∑ y ∈ Y, y) + ∑ y ∈ Y, y) := by rw [zmod2_add_self', add_zero]
        _ = (C₃ + ∑ y ∈ Y, y) + ∑ y ∈ Y, y := (add_assoc _ _ _).symm
        _ = C₂ + ∑ y ∈ Y, y := by rw [← hsum₂]
    rw [hC₃_eq]
    refine Submodule.add_mem _ (Submodule.subset_span (Finset.mem_coe.mpr
      (hSB (Finset.mem_insert_self C₂ X)))) ?_
    exact Submodule.sum_mem _ fun y hy ↦ hYspan (Finset.mem_coe.mpr hy)
  obtain ⟨S₃, hS₃B, hS₃_sum⟩ := exists_subset_sum_eq_of_mem_span hC₃_spanB
  let Z : Finset G.cycleSpace := symmDiff S₁ S₃
  have hZB : Z ⊆ B := fun z hz ↦ by
    rcases Finset.mem_symmDiff.mp hz with ⟨h1, _⟩ | ⟨h3, _⟩
    · exact hSB h1
    · exact hS₃B h3
  have hBsub_rel : ∀ z ∈ B, z ∈ RelevantCycles G ∧ cycleLength z ≤ cycleLength C₁ := by
    intro z hz
    rcases Finset.mem_union.mp (hBU hz) with hz1 | hz2
    · rcases Finset.mem_insert.mp hz1 with rfl | hzX
      · exact ⟨hC₂, hlen₁₂.symm.le⟩
      · exact ⟨hXrel hzX, hXlen z hzX⟩
    · exact ⟨hYrel hz2, (hYlen z hz2).trans hlen₁₂.symm.le⟩
  have hC₁B : C₁ ∉ B := by
    intro hmem
    rcases Finset.mem_union.mp (hBU hmem) with hz1 | hz2
    · rcases Finset.mem_insert.mp hz1 with h | h
      · exact h12eq h
      · exact hC₁X h
    · exact hC₁Y hz2
  have hC₃B : C₃ ∉ B := by
    intro hmem
    rcases Finset.mem_union.mp (hBU hmem) with hz1 | hz2
    · rcases Finset.mem_insert.mp hz1 with h | h
      · exact h23eq h.symm
      · exact hC₃X h
    · exact hC₃Y hz2
  refine ⟨hC₁, hC₃, hlen₁₃, Z, fun z hz ↦ (hBsub_rel z (hZB hz)).1, fun h ↦ hC₁B (hZB h),
    fun h ↦ hC₃B (hZB h), ?_, ?_, fun z hz ↦ (hBsub_rel z (hZB hz)).2⟩
  · refine linearIndependent_insert_of_notMem_span (linearIndependent_subset hBind hZB) ?_
    intro hC₃_spanZ
    obtain ⟨T, hTZ, hTsum⟩ := exists_subset_sum_eq_of_mem_span hC₃_spanZ
    have hEqTS₃ : S₃ = T :=
      subset_eq_of_subset_sum_eq hBind hS₃B (hTZ.trans hZB) (hS₃_sum.trans hTsum.symm)
    have hS₃Z : S₃ ⊆ Z := hEqTS₃ ▸ hTZ
    have hS₃Y : S₃ ⊆ Y := by
      intro z hz
      have hzZ := hS₃Z hz
      have hznotS₁ : z ∉ S₁ := by
        rcases Finset.mem_symmDiff.mp hzZ with ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd hz h
        · exact h
      rcases Finset.mem_union.mp (hBU (hS₃B hz)) with h1 | h2
      · exact absurd h1 hznotS₁
      · exact h2
    have hC₃_spanY : C₃ ∈ Submodule.span (ZMod 2) (Y : Set G.cycleSpace) := by
      rw [← hS₃_sum]
      exact Submodule.sum_mem _ fun z hz ↦ Submodule.subset_span (Finset.mem_coe.mpr (hS₃Y hz))
    obtain ⟨U, hUY, hUsum⟩ := exists_subset_sum_eq_of_mem_span hC₃_spanY
    have hEqU : U = {C₃} := subset_eq_of_subset_sum_eq hIndY
      (hUY.trans (Finset.subset_insert C₃ Y))
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self C₃ Y))
      (by simpa using hUsum)
    exact hC₃Y (hUY (hEqU ▸ Finset.mem_singleton_self C₃))
  · have hZsum : (∑ z ∈ Z, z) = C₁ + C₃ := by
      rw [sum_symmDiff_zmod2, hS₁_sum, hS₃_sum]
    calc C₁ = C₁ + (C₃ + C₃) := by rw [zmod2_add_self', add_zero]
      _ = C₃ + (C₁ + C₃) := by abel
      _ = C₃ + ∑ z ∈ Z, z := by rw [← hZsum]

/-- Gleiss interchangeability restricts to an equivalence relation on `RelevantCycles G`. -/
theorem gleissInterchangeable_equivalence [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    Equivalence (fun a b : RelevantCycles G ↦ GleissInterchangeable G a.1 b.1) :=
  ⟨fun a ↦ gleissInterchangeable_refl a.2, fun h ↦ gleissInterchangeable_symm h,
    fun h1 h2 ↦ gleissInterchangeable_trans h1 h2⟩

end GleissEquivalence

end Papers.arxiv_2511_09732

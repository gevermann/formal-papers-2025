module

/- Source paper attribution (adapted work):
   Adapted from: Jonathan Meddaugh and Elyssa Stephens,
   "Shadowing with small diameter sets of bounded cardinality",
   arXiv:2509.04312 (v1), https://arxiv.org/abs/2509.04312v1.
   Copyright (c) 2025 Jonathan Meddaugh and Elyssa Stephens. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2509_04312.SoficExamples
public import Papers.arxiv_2509_04312.SubshiftShadowing

/-!
# Two-Sided Sofic Subshift Witnesses, Language Bridges, and Section 4 Non-Vacuity

This module completes the quasi-finite type and neighborhood $2$-shadowing conclusions on forward
(`Subshift A ℕ`) and two-sided (`Subshift A ℤ`) sofic subshifts from Section 3 of Jonathan Meddaugh
and Elyssa Stephens, *"Shadowing with small diameter sets of bounded cardinality"*
(`arXiv:2509.04312v1`), and establishes intended-domain dynamical witnesses for Section 4:

1. **Forward QFT and neighborhood $2$-shadowing of `ex35GraphSubshift`**: completes Examples 3.4 and
   3.6 on `ℕ` via `ex35GraphSubshift_overlap_five` and Theorem 3.7.
2. **Two-sided vs. forward labeled edge-shift language bridge**: when every edge has a predecessor
   (in particular when `tgt` is surjective), `twoSidedLabeledEdgeShift src tgt ell` and
   `labeledEdgeShift src tgt ell` have identical allowable words of every length $n \in \mathbb{N}$
   and identical languages, transferring mixing numbers, QFT numbers, and SFT overlap between `ℤ`
   and `ℕ`.
3. **Two-sided disjoint-loop witness (`ex31TwoSidedSubshift`)**: proves two-sided and forward
   $2$-shadowing alongside failure of two-sided and forward neighborhood $N$-shadowing for all
   $N \in \mathbb{N}$ (and failure of standard shadowing).
4. **Two-sided even shift (`evenShiftTwoSidedSubshift`) and bridged witness
   (`ex35TwoSidedSubshift`)**: establishes a non-SFT mixing sofic subshift with mixing number $5$
   and two-sided neighborhood $2$-shadowing, and a non-mixing non-SFT sofic subshift of quasi-finite
   type (number $5$) with two-sided neighborhood $2$-shadowing.
5. **Specification, dense periodic points, and Section 4 non-vacuity**: proves that every two-sided
   subshift with a mixing number satisfies `Dynamics.HasOrbitSpecification` and
   `Dynamics.HasSpecification`, and shows that `(evenShiftTwoSidedSubshift, shiftHomeomorph)`
   jointly inhabits Lemma 4.1, Theorem 4.2, and Proposition 4.3 on a nontrivial non-SFT compact
   metric space.

## Main declarations

* `ex35GraphSubshift_isQuasiFiniteTypeNumberNat`,
  `ex35GraphSubshift_isQuasiFiniteTypeNat`, `ex35GraphSubshift_hasNeighborhoodNShadowing_two`,
  `ex35GraphSubshift_sofic_qft_not_mixing_not_sft_hasNeighborhoodTwoShadowing`.
* `wordsOfLengthZ_twoSidedLabeledEdgeShift_eq_wordsOfLengthNat`,
  `languageZ_twoSidedLabeledEdgeShift_eq_languageNat`.
* `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex31TwoSidedSubshift`,
  `ex31TwoSidedSubshift_isSofic`, `mem_ex31TwoSidedSubshift_iff`,
  `ex31TwoSidedSubshift_hasTwoSidedNShadowing_two`, `ex31TwoSidedSubshift_hasNShadowing_two`,
  `not_hasNeighborhoodNShadowing_ex31TwoSidedSubshift`,
  `not_hasTwoSidedNeighborhoodNShadowing_ex31TwoSidedSubshift`,
  `not_hasShadowing_ex31TwoSidedSubshift`, `not_hasTwoSidedShadowing_ex31TwoSidedSubshift`.
* `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.evenShiftTwoSidedSubshift`,
  `evenShiftTwoSidedSubshift_isSofic`, `evenShiftTwoSidedSubshift_isMixingNumberZ`,
  `evenShiftTwoSidedSubshift_isTopologicallyMixing`, `not_isOfFiniteType_evenShiftSubshift`,
  `not_isOfFiniteType_evenShiftTwoSidedSubshift`,
  `evenShiftTwoSidedSubshift_hasTwoSidedNeighborhoodNShadowing_two`.
* `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.ex35TwoSidedSubshift`,
  `ex35TwoSidedSubshift_isSofic`, `not_hasMixingNumberZ_ex35TwoSidedSubshift`,
  `not_isTopologicallyMixing_ex35TwoSidedSubshift`, `not_isOfFiniteType_ex35TwoSidedSubshift`,
  `ex35TwoSidedSubshift_isQuasiFiniteTypeNumberZ`, `ex35TwoSidedSubshift_isQuasiFiniteTypeZ`,
  `ex35TwoSidedSubshift_hasTwoSidedNeighborhoodNShadowing_two`,
  `ex35TwoSidedSubshift_hasNeighborhoodNShadowing_two`,
  `ex35TwoSidedSubshift_sofic_qft_not_mixing_not_sft_twoSidedNeighborhoodShadowing`.
* `Subshift.HasMixingNumberZ.hasOrbitSpecification`,
  `Subshift.HasMixingNumberZ.hasSpecification`,
  `Subshift.IsSofic.hasSpecification_of_isTopologicallyMixing`,
  `dense_periodicPts_evenShiftTwoSidedSubshift`,
  `evenShiftTwoSidedSubshift_hasDenseSmallPeriodicSets`,
  `evenShiftTwoSidedSubshift_section4_witness`.

## Source correspondence

Corresponds to `ShadowingBySmallSetsOfBoundedCardinality.tex`
(`arXiv:2509.04312v1`) inside namespace `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift`:
* Section 2 (`\label{sec:preliminaries}`, lines 201 & 211):
  `wordsOfLengthZ_twoSidedLabeledEdgeShift_eq_wordsOfLengthNat`,
  `languageZ_twoSidedLabeledEdgeShift_eq_languageNat`.
* Section 3:
  - Example 3.1 (`\label{ex:neighborhoodVsnon}`, lines 227–262): `ex31TwoSidedSubshift` and its
    two-sided / forward $2$-shadowing vs. non-neighborhood-$N$-shadowing theorems.
  - Theorem 3.2 (`\label{twosidedmixing}`, lines 269–296): `evenShiftTwoSidedSubshift` as a non-SFT
    mixing sofic witness.
  - Examples 3.4 & 3.6 and Theorem 3.7 (`\label{ex:NotMixing}`,
    lines 309–399): forward `ex35GraphSubshift` and two-sided `ex35TwoSidedSubshift` QFT and
    neighborhood $2$-shadowing theorems.
* Section 4 (`\label{sec:generalnshadow}`, line 405, Lemma 4.1 `\label{speclemma}`, Theorem 4.2,
  Proposition 4.3 `\label{weakmixingdensesmall}`):
  `Subshift.HasMixingNumberZ.hasOrbitSpecification`, `Subshift.HasMixingNumberZ.hasSpecification`,
  `dense_periodicPts_evenShiftTwoSidedSubshift`,
  `evenShiftTwoSidedSubshift_hasDenseSmallPeriodicSets`,
  `evenShiftTwoSidedSubshift_section4_witness`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2509_04312.SymbolicDynamics.FullShift

open Function Set _root_.SymbolicDynamics.FullShift

/-! ### 1. Forward QFT and neighborhood $2$-shadowing conclusions on `ex35GraphSubshift` -/

section ForwardEx35Conclusions

/-- The integer $5$ is a subshift of quasi-finite type number for `ex35GraphSubshift`. -/
theorem ex35GraphSubshift_isQuasiFiniteTypeNumberNat :
    (Subshift.IsQuasiFiniteTypeNumberNat ex35GraphSubshift) 5 :=
  Subshift.isQuasiFiniteTypeNumberNat_iff.mpr ⟨by norm_num, ex35GraphSubshift_overlap_five⟩

/-- The forward sofic subshift `ex35GraphSubshift` is a subshift of quasi-finite type. -/
theorem ex35GraphSubshift_isQuasiFiniteTypeNat : (Subshift.IsQuasiFiniteTypeNat
    ex35GraphSubshift) :=
  Subshift.isQuasiFiniteTypeNat_iff.mpr ⟨5, ex35GraphSubshift_isQuasiFiniteTypeNumberNat⟩

/-- `ex35GraphSubshift` has neighborhood $2$-shadowing under the one-sided cylinder metric. -/
theorem ex35GraphSubshift_hasNeighborhoodNShadowing_two :
    @Dynamics.HasNeighborhoodNShadowing ex35GraphSubshift
      (Subshift.oneSidedMetricSpace ex35GraphSubshift).toPseudoMetricSpace 2
      (ex35GraphSubshift.restrictShift 1) :=
  ex35GraphSubshift_isQuasiFiniteTypeNat.hasNeighborhoodNShadowing_two

/-- Combined properties of the forward subshift `ex35GraphSubshift`: it is sofic and of
quasi-finite type, is neither topologically mixing nor of finite type, and satisfies forward
neighborhood $2$-shadowing. -/
theorem ex35GraphSubshift_sofic_qft_not_mixing_not_sft_hasNeighborhoodTwoShadowing :
    ex35GraphSubshift.IsSofic ∧ (Subshift.IsQuasiFiniteTypeNat ex35GraphSubshift) ∧
      ¬ Dynamics.IsTopologicallyMixing (ex35GraphSubshift.restrictShift 1) ∧
      ¬ ex35GraphSubshift.IsOfFiniteType ∧
      @Dynamics.HasNeighborhoodNShadowing ex35GraphSubshift
        (Subshift.oneSidedMetricSpace ex35GraphSubshift).toPseudoMetricSpace 2
        (ex35GraphSubshift.restrictShift 1) :=
  ⟨ex35GraphSubshift_isSofic, ex35GraphSubshift_isQuasiFiniteTypeNat,
    not_isTopologicallyMixing_ex35GraphSubshift, not_isOfFiniteType_ex35GraphSubshift,
    ex35GraphSubshift_hasNeighborhoodNShadowing_two⟩
end ForwardEx35Conclusions

/-! ### 2. Two-sided vs. forward labeled edge-shift language bridge -/

section LabeledEdgeLanguageBridge

section EdgeWalkBridge
variable {E V A : Type*} [TopologicalSpace E] [DiscreteTopology E] [Finite E]
  [TopologicalSpace A] [T2Space A]

/-- Every allowable length-$n$ word of `twoSidedLabeledEdgeShift src tgt ell` is an allowable
length-$n$ word of `labeledEdgeShift src tgt ell` by restricting bi-infinite walks to `ℕ`. -/
theorem wordsOfLengthZ_twoSidedLabeledEdgeShift_subset_wordsOfLengthNat
    (src tgt : E → V) (ell : E → A) (n : ℕ) :
    Subshift.wordsOfLengthZ (twoSidedLabeledEdgeShift src tgt ell) n ⊆
      Subshift.wordsOfLengthNat (labeledEdgeShift src tgt ell) n := by
  rintro w ⟨x, hx, rfl⟩
  obtain ⟨ω, hω, rfl⟩ := mem_twoSidedLabeledEdgeShift_iff.mp hx
  let ξ : ℕ → E := fun k ↦ ω (k : ℤ)
  have hξ : ξ ∈ oneSidedEdgeShift src tgt := mem_oneSidedEdgeShift_iff.mpr fun k ↦ by
    simpa only [ξ, Int.natCast_add, Int.natCast_one] using mem_twoSidedEdgeShift_iff.mp hω (k : ℤ)
  refine Subshift.mem_wordsOfLengthNat_iff.mpr
    ⟨oneBlockCode ell ξ, mem_labeledEdgeShift_iff.mpr ⟨ξ, hξ, rfl⟩,
      prefixWord_eq_iff.mpr ⟨length_intSubword _ 0 n, fun i hi ↦ ?_⟩⟩
  rw [getElem_intSubword _ 0 n i hi, zero_add, oneBlockCode_apply, oneBlockCode_apply]

/-- If every edge in `(E, V, src, tgt)` admits a predecessor edge (`∀ e, ∃ e', tgt e' = src e`),
then `twoSidedLabeledEdgeShift src tgt ell` and `labeledEdgeShift src tgt ell` have the exact same
allowable words of length $n$ for every $n \in \mathbb{N}$. -/
theorem wordsOfLengthZ_twoSidedLabeledEdgeShift_eq_of_forall_exists_prev
    {src tgt : E → V} (hprev : ∀ e : E, ∃ e' : E, tgt e' = src e) (ell : E → A) (n : ℕ) :
    Subshift.wordsOfLengthZ (twoSidedLabeledEdgeShift src tgt ell) n =
      Subshift.wordsOfLengthNat (labeledEdgeShift src tgt ell) n := by
  refine Subset.antisymm
    (wordsOfLengthZ_twoSidedLabeledEdgeShift_subset_wordsOfLengthNat src tgt ell n) ?_
  rintro w ⟨y, hy, rfl⟩
  obtain ⟨ξ, hξ, rfl⟩ := mem_labeledEdgeShift_iff.mp hy
  classical
  choose prev hprev_eq using hprev
  let ω : ℤ → E
    | Int.ofNat k => ξ k
    | Int.negSucc m => prev^[m + 1] (ξ 0)
  have hω : ω ∈ twoSidedEdgeShift src tgt := mem_twoSidedEdgeShift_iff.mpr fun z ↦ by
    cases z with
    | ofNat k =>
      have hstep : Int.ofNat k + 1 = Int.ofNat (k + 1) := rfl
      rw [hstep]; exact mem_oneSidedEdgeShift_iff.mp hξ k
    | negSucc m =>
      cases m with
      | zero =>
        change tgt (prev (ξ 0)) = src (ω (-1 + 1))
        rw [neg_add_cancel]; exact hprev_eq (ξ 0)
      | succ m =>
        have hstep : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
        rw [hstep]
        change tgt (prev^[m + 2] (ξ 0)) = src (prev^[m + 1] (ξ 0))
        rw [Function.iterate_succ_apply']; exact hprev_eq (prev^[m + 1] (ξ 0))
  refine Subshift.mem_wordsOfLengthZ_iff.mpr
    ⟨oneBlockCode ell ω, mem_twoSidedLabeledEdgeShift_iff.mpr ⟨ω, hω, rfl⟩,
      intSubword_eq_iff.mpr ⟨length_prefixWord _ n, fun i hi ↦ ?_⟩⟩
  rw [getElem_prefixWord _ n i hi, zero_add, oneBlockCode_apply, oneBlockCode_apply]

/-- If `tgt : E → V` is surjective (every vertex has at least one incoming edge), then
`twoSidedLabeledEdgeShift src tgt ell` and `labeledEdgeShift src tgt ell` have identical allowable
words of length $n$ for every $n \in \mathbb{N}$. -/
theorem wordsOfLengthZ_twoSidedLabeledEdgeShift_eq_wordsOfLengthNat
    {src tgt : E → V} (htgt : Surjective tgt) (ell : E → A) (n : ℕ) :
    Subshift.wordsOfLengthZ (twoSidedLabeledEdgeShift src tgt ell) n =
      Subshift.wordsOfLengthNat (labeledEdgeShift src tgt ell) n :=
  wordsOfLengthZ_twoSidedLabeledEdgeShift_eq_of_forall_exists_prev (fun e ↦ htgt (src e)) ell n

/-- If `tgt : E → V` is surjective, then `twoSidedLabeledEdgeShift src tgt ell` and
`labeledEdgeShift src tgt ell` have identical languages of nonempty allowable words. -/
theorem languageZ_twoSidedLabeledEdgeShift_eq_languageNat
    {src tgt : E → V} (htgt : Surjective tgt) (ell : E → A) :
    Subshift.languageZ (twoSidedLabeledEdgeShift src tgt ell) =
      Subshift.languageNat (labeledEdgeShift src tgt ell) := by
  rw [Subshift.languageZ_def, Subshift.languageNat_def]
  simp_rw [wordsOfLengthZ_twoSidedLabeledEdgeShift_eq_wordsOfLengthNat htgt ell]
end EdgeWalkBridge

section LanguagePropertyTransfer
private lemma languageZ_eq_languageNat_of_wordsOfLength_eq {A : Type*} [TopologicalSpace A]
    {X : Subshift A ℤ} {Y : Subshift A ℕ}
    (hwords : ∀ n : ℕ, (Subshift.wordsOfLengthZ X) n = (Subshift.wordsOfLengthNat Y) n) :
    (Subshift.languageZ X) = (Subshift.languageNat Y) := by
  rw [Subshift.languageZ_def, Subshift.languageNat_def]; simp_rw [hwords]
private lemma isMixingNumberZ_iff_of_wordsOfLength_eq {A : Type*} [TopologicalSpace A]
    {X : Subshift A ℤ} {Y : Subshift A ℕ}
    (hwords : ∀ n : ℕ, (Subshift.wordsOfLengthZ X) n = (Subshift.wordsOfLengthNat Y) n) (M : ℕ) :
    (Subshift.IsMixingNumberZ X) M ↔ (Subshift.IsMixingNumberNat Y) M := by
  rw [Subshift.isMixingNumberZ_iff, Subshift.isMixingNumberNat_iff,
    languageZ_eq_languageNat_of_wordsOfLength_eq hwords]; simp_rw [hwords]
private lemma hasMixingNumberZ_iff_of_wordsOfLength_eq {A : Type*} [TopologicalSpace A]
    {X : Subshift A ℤ} {Y : Subshift A ℕ}
    (hwords : ∀ n : ℕ, (Subshift.wordsOfLengthZ X) n = (Subshift.wordsOfLengthNat Y) n) :
    (Subshift.HasMixingNumberZ X) ↔ (Subshift.HasMixingNumberNat Y) := by
  rw [Subshift.hasMixingNumberZ_iff, Subshift.hasMixingNumberNat_iff]
  exact exists_congr (isMixingNumberZ_iff_of_wordsOfLength_eq hwords)
private lemma isQuasiFiniteTypeNumberZ_iff_of_wordsOfLength_eq {A : Type*} [TopologicalSpace A]
    {X : Subshift A ℤ} {Y : Subshift A ℕ}
    (hwords : ∀ n : ℕ, (Subshift.wordsOfLengthZ X) n = (Subshift.wordsOfLengthNat Y) n) (M : ℕ) :
    (Subshift.IsQuasiFiniteTypeNumberZ X) M ↔ (Subshift.IsQuasiFiniteTypeNumberNat Y) M := by
  rw [Subshift.isQuasiFiniteTypeNumberZ_iff, Subshift.isQuasiFiniteTypeNumberNat_iff,
    languageZ_eq_languageNat_of_wordsOfLength_eq hwords]; simp_rw [hwords]
private lemma isQuasiFiniteTypeZ_iff_of_wordsOfLength_eq {A : Type*} [TopologicalSpace A]
    {X : Subshift A ℤ} {Y : Subshift A ℕ}
    (hwords : ∀ n : ℕ, (Subshift.wordsOfLengthZ X) n = (Subshift.wordsOfLengthNat Y) n) :
    (Subshift.IsQuasiFiniteTypeZ X) ↔ (Subshift.IsQuasiFiniteTypeNat Y) := by
  rw [Subshift.isQuasiFiniteTypeZ_iff, Subshift.isQuasiFiniteTypeNat_iff]
  exact exists_congr (isQuasiFiniteTypeNumberZ_iff_of_wordsOfLength_eq hwords)
private lemma isOfFiniteType_iff_of_wordsOfLength_eq {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [Inhabited A] {X : Subshift A ℤ} {Y : Subshift A ℕ}
    (hwords : ∀ n : ℕ, (Subshift.wordsOfLengthZ X) n = (Subshift.wordsOfLengthNat Y) n) :
    X.IsOfFiniteType ↔ Y.IsOfFiniteType := by
  rw [(Subshift.isOfFiniteType_iff_exists_overlapZ X),
      (Subshift.isOfFiniteType_iff_exists_overlapNat Y),
    languageZ_eq_languageNat_of_wordsOfLength_eq hwords]; simp_rw [hwords]
end LanguagePropertyTransfer

end LabeledEdgeLanguageBridge

/-! ### 3. Two-sided disjoint-loop sofic subshift (`ex31TwoSidedSubshift`) -/

section TwoSidedDisjointLoop

/-- Two-sided sofic subshift on `ℤ → Fin 3` presented by `(ex31Src, ex31Tgt, ex31Ell)`, realizing
$\{0, 1\}^{\mathbb{Z}} \cup \{0, 2\}^{\mathbb{Z}}$. -/
def ex31TwoSidedSubshift : Subshift (Fin 3) ℤ :=
  twoSidedLabeledEdgeShift ex31Src ex31Tgt ex31Ell
theorem ex31TwoSidedSubshift_def :
    ex31TwoSidedSubshift = twoSidedLabeledEdgeShift ex31Src ex31Tgt ex31Ell := rfl
/-- The two-sided disjoint-loop subshift `ex31TwoSidedSubshift` is sofic. -/
theorem ex31TwoSidedSubshift_isSofic : ex31TwoSidedSubshift.IsSofic :=
  twoSidedLabeledEdgeShift_isSofic ex31Src ex31Tgt ex31Ell
private lemma ex31Tgt_eq_src (e : Fin 4) : ex31Tgt e = ex31Src e := by fin_cases e <;> simp

private lemma ex31Src_const_of_twoSidedEdgeShift {ξ : ℤ → Fin 4}
    (hξ : ξ ∈ twoSidedEdgeShift ex31Src ex31Tgt) (i : ℤ) :
    ex31Src (ξ i) = ex31Src (ξ 0) := by
  have hstep : ∀ n : ℤ, ex31Src (ξ (n + 1)) = ex31Src (ξ n) := fun n ↦ by
    rw [← mem_twoSidedEdgeShift_iff.mp hξ n, ex31Tgt_eq_src]
  have hpos : ∀ m : ℕ, ex31Src (ξ (m : ℤ)) = ex31Src (ξ 0) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Int.natCast_succ, hstep, ih]
  have hneg : ∀ m : ℕ, ex31Src (ξ (-(m : ℤ))) = ex31Src (ξ 0) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      have h1 := hstep (-((m + 1 : ℕ) : ℤ))
      rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by omega] at h1
      exact h1.symm.trans ih
  rcases le_or_gt 0 i with hi | hi
  · simpa only [Int.toNat_of_nonneg hi] using hpos i.toNat
  · have h := hneg (-i).toNat; rwa [show -(((-i).toNat : ℕ) : ℤ) = i by omega] at h

/-- A bi-infinite configuration `x : ℤ → Fin 3` belongs to `ex31TwoSidedSubshift` if and only if
either every coordinate of `x` lies in `{0, 1}` or every coordinate of `x` lies in `{0, 2}`. -/
@[simp, grind =]
theorem mem_ex31TwoSidedSubshift_iff {x : ℤ → Fin 3} :
    x ∈ ex31TwoSidedSubshift ↔
      (∀ i : ℤ, x i = 0 ∨ x i = 1) ∨ (∀ i : ℤ, x i = 0 ∨ x i = 2) := by
  rw [ex31TwoSidedSubshift_def, mem_twoSidedLabeledEdgeShift_iff]
  refine ⟨fun ⟨ξ, hξ, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hx
    have hconst := ex31Src_const_of_twoSidedEdgeShift hξ
    rcases eq_or_ne (ex31Src (ξ 0)) 0 with h0 | h1
    · refine .inl fun i ↦ ?_
      rw [oneBlockCode_apply]
      have hi := (hconst i).trans h0; generalize ξ i = e at hi ⊢; fin_cases e <;> simp_all
    · refine .inr fun i ↦ ?_
      rw [oneBlockCode_apply]
      have hi : ex31Src (ξ i) = 1 := by
        have h0' := hconst i; generalize ex31Src (ξ 0) = v at h1 h0'; fin_cases v <;> simp_all
      generalize ξ i = e at hi ⊢; fin_cases e <;> simp_all
  · rcases h with h01 | h02
    · refine ⟨fun i ↦ if x i = 0 then 1 else 0, mem_twoSidedEdgeShift_iff.mpr fun _ ↦ ?_,
        funext fun i ↦ ?_⟩
      · split_ifs <;> simp
      · rw [oneBlockCode_apply]; rcases h01 i with h | h <;> simp [h]
    · refine ⟨fun i ↦ if x i = 0 then 3 else 2, mem_twoSidedEdgeShift_iff.mpr fun _ ↦ ?_,
        funext fun i ↦ ?_⟩
      · split_ifs <;> simp
      · rw [oneBlockCode_apply]; rcases h02 i with h | h <;> simp [h]

/-- The two-sided disjoint-loop subshift `ex31TwoSidedSubshift` has two-sided $2$-shadowing under
`ex31TwoSidedSubshift.shiftHomeomorph` with respect to `ex31TwoSidedSubshift.symmetricMetricSpace`.
-/
theorem ex31TwoSidedSubshift_hasTwoSidedNShadowing_two :
    @Dynamics.HasTwoSidedNShadowing ex31TwoSidedSubshift
      (Subshift.symmetricMetricSpace ex31TwoSidedSubshift).toPseudoMetricSpace 2
      (Subshift.shiftHomeomorph ex31TwoSidedSubshift) := by
  let _ : MetricSpace ex31TwoSidedSubshift := (Subshift.symmetricMetricSpace ex31TwoSidedSubshift)
  let f : ex31TwoSidedSubshift ≃ₜ ex31TwoSidedSubshift := (Subshift.shiftHomeomorph
      ex31TwoSidedSubshift)
  rw [Dynamics.hasTwoSidedNShadowing_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨(1 / 2 : ℝ) ^ K, by positivity, fun ξ hξ ↦ ?_⟩
  have hstep : ∀ (n k : ℤ), -(K : ℤ) ≤ k → k ≤ (K : ℤ) → (ξ n).1 (1 + k) = (ξ (n + 1)).1 k :=
    fun n k hlo hhi ↦ Subshift.symmetricDist_lt_two_inv_pow_iff.mp
      ((Dynamics.isTwoSidedPseudoOrbit_iff.mp hξ).2 n) k hlo hhi
  have hpos : ∀ m ≤ K, ∀ n : ℤ, (ξ n).1 (m : ℤ) = (ξ (n + (m : ℤ))).1 0 := fun m hm ↦ by
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      rw [show ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) by omega,
        hstep n (m : ℤ) (by omega) (by omega), ih (by omega) (n + 1)]
      exact congrArg (fun z : ℤ ↦ (ξ z).1 0) (by omega)
  have hneg : ∀ m ≤ K, ∀ n : ℤ, (ξ n).1 (-(m : ℤ)) = (ξ (n - (m : ℤ))).1 0 := fun m hm ↦ by
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      have h1 := hstep (n - 1) (-((m + 1 : ℕ) : ℤ)) (by omega) (by omega)
      rw [show 1 + -((m + 1 : ℕ) : ℤ) = -(m : ℤ) by omega, show n - 1 + 1 = n by omega] at h1
      rw [← h1, ih (by omega) (n - 1)]; exact congrArg (fun z : ℤ ↦ (ξ z).1 0) (by omega)
  have htrace : ∀ (n j : ℤ), -(K : ℤ) ≤ j → j ≤ (K : ℤ) → (ξ n).1 j = (ξ (n + j)).1 0 :=
    fun n j hlo hhi ↦ by
      rcases le_or_gt 0 j with hj | hj
      · have h := hpos j.toNat (by omega) n; rwa [Int.toNat_of_nonneg hj] at h
      · have h := hneg (-j).toNat (by omega) n
        rwa [show -(((-j).toNat : ℕ) : ℤ) = j by omega,
          show n - (((-j).toNat : ℕ) : ℤ) = n + j by omega] at h
  let c : ℤ → Fin 3 := fun i ↦ (ξ i).1 0
  let a : ex31TwoSidedSubshift := ⟨fun i ↦ if c i = 0 then 0 else 1,
    mem_ex31TwoSidedSubshift_iff.mpr (.inl fun _ ↦ by split_ifs <;> simp)⟩
  let b : ex31TwoSidedSubshift := ⟨fun i ↦ if c i = 0 then 0 else 2,
    mem_ex31TwoSidedSubshift_iff.mpr (.inr fun _ ↦ by split_ifs <;> simp)⟩
  refine ⟨{a, b}, (finite_singleton b).insert a,
    (Set.ncard_insert_le a {b}).trans (by rw [Set.ncard_singleton]),
    Dynamics.twoSidedSetShadows_iff.mpr ⟨hε, fun n ↦ ?_⟩⟩
  rcases mem_ex31TwoSidedSubshift_iff.mp (ξ n).2 with h01 | h02
  · refine ⟨a, mem_insert a {b},
      lt_of_le_of_lt (Subshift.symmetricDist_le_two_inv_pow_iff.mpr ?_) hK⟩
    intro j hj_lo hj_hi
    rw [(Subshift.coe_shiftHomeomorph_zpow ex31TwoSidedSubshift), shift_apply]
    change (if (ξ (n + j)).1 0 = 0 then (0 : Fin 3) else 1) = (ξ n).1 j
    rw [← htrace n j (by omega) (by omega)]; rcases h01 j with h | h <;> simp [h]
  · refine ⟨b, mem_insert_of_mem a rfl,
      lt_of_le_of_lt (Subshift.symmetricDist_le_two_inv_pow_iff.mpr ?_) hK⟩
    intro j hj_lo hj_hi
    rw [(Subshift.coe_shiftHomeomorph_zpow ex31TwoSidedSubshift), shift_apply]
    change (if (ξ (n + j)).1 0 = 0 then (0 : Fin 3) else 2) = (ξ n).1 j
    rw [← htrace n j (by omega) (by omega)]; rcases h02 j with h | h <;> simp [h]

/-- The two-sided disjoint-loop subshift `ex31TwoSidedSubshift` has forward $2$-shadowing under
`ex31TwoSidedSubshift.shiftHomeomorph` with respect to `ex31TwoSidedSubshift.symmetricMetricSpace`.
-/
theorem ex31TwoSidedSubshift_hasNShadowing_two :
    @Dynamics.HasNShadowing ex31TwoSidedSubshift
      (Subshift.symmetricMetricSpace ex31TwoSidedSubshift).toPseudoMetricSpace 2
      ⇑(Subshift.shiftHomeomorph ex31TwoSidedSubshift) := by
  let _ : MetricSpace ex31TwoSidedSubshift := (Subshift.symmetricMetricSpace ex31TwoSidedSubshift)
  exact ex31TwoSidedSubshift_hasTwoSidedNShadowing_two.hasNShadowing

/-- For every $N \in \mathbb{N}$, `ex31TwoSidedSubshift` fails forward neighborhood $N$-shadowing
under `ex31TwoSidedSubshift.shiftHomeomorph` with respect to
`ex31TwoSidedSubshift.symmetricMetricSpace`. -/
theorem not_hasNeighborhoodNShadowing_ex31TwoSidedSubshift (N : ℕ) :
    ¬ @Dynamics.HasNeighborhoodNShadowing ex31TwoSidedSubshift
      (Subshift.symmetricMetricSpace ex31TwoSidedSubshift).toPseudoMetricSpace N
      ⇑(Subshift.shiftHomeomorph ex31TwoSidedSubshift) := by
  let _ : MetricSpace ex31TwoSidedSubshift := (Subshift.symmetricMetricSpace ex31TwoSidedSubshift)
  let f : ex31TwoSidedSubshift → ex31TwoSidedSubshift := ⇑(Subshift.shiftHomeomorph
      ex31TwoSidedSubshift)
  intro hshad
  obtain ⟨δ, hδ_pos, hδ_shad⟩ :=
    Dynamics.hasNeighborhoodNShadowing_iff_pairwise_dist.mp hshad (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  let x0 : ex31TwoSidedSubshift := ⟨fun k : ℤ ↦ if k = 0 then 1 else 0,
    mem_ex31TwoSidedSubshift_iff.mpr (.inl fun _ ↦ by split_ifs <;> simp)⟩
  let x1 : ex31TwoSidedSubshift := ⟨fun k : ℤ ↦ if k = ((n + 1 : ℕ) : ℤ) then 2 else 0,
    mem_ex31TwoSidedSubshift_iff.mpr (.inr fun _ ↦ by split_ifs <;> simp)⟩
  let x : ℕ → ex31TwoSidedSubshift := fun i ↦
    if i ≤ n + 1 then f^[i] x0 else f^[i - (n + 2)] x1
  have hx : Dynamics.IsDeltaPseudoOrbit f δ x := Dynamics.isDeltaPseudoOrbit_iff.mpr fun i ↦ by
    rcases lt_trichotomy i (n + 1) with hlt | rfl | hgt
    · have heq : x (i + 1) = f (x i) := by
        dsimp only [x]
        rw [ite_eq_left (by omega), ite_eq_left (by omega), Function.iterate_succ_apply']
      rw [heq, dist_self]; exact hδ_pos
    · refine lt_of_lt_of_le (Subshift.symmetricDist_lt_two_inv_pow_iff.mpr fun k hk_lo hk_hi ↦ ?_)
        hn.le
      dsimp only [x]
      rw [ite_eq_left le_rfl, ite_eq_right (by omega), Nat.sub_self,
        Function.iterate_zero_apply, ← Function.iterate_succ_apply' f (n + 1) x0]
      dsimp only [f]
      rw [Subshift.coe_shiftHomeomorph_iterate ex31TwoSidedSubshift, shift_apply]
      dsimp only [x0, x1]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · have heq : x (i + 1) = f (x i) := by
        dsimp only [x]
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show i + 1 - (n + 2) = (i - (n + 2)) + 1 by omega, Function.iterate_succ_apply']
      rw [heq, dist_self]; exact hδ_pos
  obtain ⟨A, _, _, hpair, hA⟩ := hδ_shad x hx
  rw [Dynamics.setShadows_iff] at hA
  obtain ⟨a, haA, ha0⟩ := hA 0
  obtain ⟨y, hyA, hyn⟩ := hA (2 * n + 3)
  have ha_zero : a.1 0 = 1 := by
    have hlt : dist a (x 0) < (1 / 2 : ℝ) ^ 1 := by simpa using ha0
    simpa [x, x0] using Subshift.symmetricDist_lt_two_inv_pow_iff.mp hlt 0 (by omega) (by omega)
  have hy_zero : y.1 0 = 1 := by
    have hlt : dist y a < (1 / 2 : ℝ) ^ 1 := by simpa using hpair y hyA a haA
    exact (Subshift.symmetricDist_lt_two_inv_pow_iff.mp hlt 0 (by omega) (by omega)).trans ha_zero
  have hy_two : y.1 ((2 * n + 3 : ℕ) : ℤ) = 2 := by
    have hlt : dist (f^[2 * n + 3] y) (x (2 * n + 3)) < (1 / 2 : ℝ) ^ 1 := by
      simpa only [pow_one] using hyn
    have h0 := Subshift.symmetricDist_lt_two_inv_pow_iff.mp hlt 0 (by omega) (by omega)
    dsimp only [x, f] at h0
    rw [Subshift.coe_shiftHomeomorph_iterate ex31TwoSidedSubshift, shift_apply, add_zero,
      ite_eq_right (by omega), show 2 * n + 3 - (n + 2) = n + 1 by omega,
      Subshift.coe_shiftHomeomorph_iterate ex31TwoSidedSubshift, shift_apply, add_zero] at h0
    simpa [x1] using h0
  rcases mem_ex31TwoSidedSubshift_iff.mp y.2 with h01 | h02
  · rcases h01 ((2 * n + 3 : ℕ) : ℤ) with h | h <;> rw [hy_two] at h <;> exact absurd h (by decide)
  · rcases h02 0 with h | h <;> rw [hy_zero] at h <;> exact absurd h (by decide)

/-- `ex31TwoSidedSubshift` fails two-sided neighborhood $N$-shadowing for every $N \in \mathbb{N}$.
-/
theorem not_hasTwoSidedNeighborhoodNShadowing_ex31TwoSidedSubshift (N : ℕ) :
    ¬ @Dynamics.HasTwoSidedNeighborhoodNShadowing ex31TwoSidedSubshift
      (Subshift.symmetricMetricSpace ex31TwoSidedSubshift).toPseudoMetricSpace N
      (Subshift.shiftHomeomorph ex31TwoSidedSubshift) := by
  let _ : MetricSpace ex31TwoSidedSubshift := (Subshift.symmetricMetricSpace ex31TwoSidedSubshift)
  exact mt Dynamics.HasTwoSidedNeighborhoodNShadowing.hasNeighborhoodNShadowing
    (not_hasNeighborhoodNShadowing_ex31TwoSidedSubshift N)
/-- The two-sided subshift `ex31TwoSidedSubshift` does not have the forward shadowing property. -/
theorem not_hasShadowing_ex31TwoSidedSubshift :
    ¬ @Dynamics.HasShadowing ex31TwoSidedSubshift
      (Subshift.symmetricMetricSpace ex31TwoSidedSubshift).toPseudoMetricSpace
      ⇑(Subshift.shiftHomeomorph ex31TwoSidedSubshift) := by
  let _ : MetricSpace ex31TwoSidedSubshift := (Subshift.symmetricMetricSpace ex31TwoSidedSubshift)
  exact mt Dynamics.hasNeighborhoodNShadowing_one_iff_hasShadowing.mpr
    (not_hasNeighborhoodNShadowing_ex31TwoSidedSubshift 1)
/-- The two-sided subshift `ex31TwoSidedSubshift` does not have the two-sided shadowing property. -/
theorem not_hasTwoSidedShadowing_ex31TwoSidedSubshift :
    ¬ @Dynamics.HasTwoSidedShadowing ex31TwoSidedSubshift
      (Subshift.symmetricMetricSpace ex31TwoSidedSubshift).toPseudoMetricSpace
      (Subshift.shiftHomeomorph ex31TwoSidedSubshift) := by
  let _ : MetricSpace ex31TwoSidedSubshift := (Subshift.symmetricMetricSpace ex31TwoSidedSubshift)
  exact mt Dynamics.hasTwoSidedNeighborhoodNShadowing_one_iff_hasTwoSidedShadowing.mpr
    (not_hasTwoSidedNeighborhoodNShadowing_ex31TwoSidedSubshift 1)
end TwoSidedDisjointLoop

/-! ### 4. Two-sided even shift (`evenShiftTwoSidedSubshift`) and `ex35TwoSidedSubshift` -/

section TwoSidedEvenAndEx35

/-- The two-sided **even shift** on `ℤ → Fin 2`, presented by
`(evenShiftSrc, evenShiftTgt, evenShiftEll)`. -/
def evenShiftTwoSidedSubshift : Subshift (Fin 2) ℤ :=
  twoSidedLabeledEdgeShift evenShiftSrc evenShiftTgt evenShiftEll
theorem evenShiftTwoSidedSubshift_def :
    evenShiftTwoSidedSubshift = twoSidedLabeledEdgeShift evenShiftSrc evenShiftTgt evenShiftEll :=
  rfl
/-- The two-sided even shift `evenShiftTwoSidedSubshift` is sofic. -/
theorem evenShiftTwoSidedSubshift_isSofic : evenShiftTwoSidedSubshift.IsSofic :=
  twoSidedLabeledEdgeShift_isSofic evenShiftSrc evenShiftTgt evenShiftEll
private lemma surjective_evenShiftTgt : Surjective evenShiftTgt := fun v ↦ by
  fin_cases v
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
/-- `evenShiftTwoSidedSubshift` and `evenShiftSubshift` have identical length-$n$ words. -/
theorem wordsOfLengthZ_evenShiftTwoSidedSubshift (n : ℕ) :
    (Subshift.wordsOfLengthZ evenShiftTwoSidedSubshift) n = (Subshift.wordsOfLengthNat
        evenShiftSubshift) n := by
  rw [evenShiftTwoSidedSubshift_def, evenShiftSubshift_def]
  exact wordsOfLengthZ_twoSidedLabeledEdgeShift_eq_wordsOfLengthNat
    surjective_evenShiftTgt evenShiftEll n
/-- `evenShiftTwoSidedSubshift` and `evenShiftSubshift` have identical languages. -/
theorem languageZ_evenShiftTwoSidedSubshift :
    (Subshift.languageZ evenShiftTwoSidedSubshift) = (Subshift.languageNat evenShiftSubshift) :=
  languageZ_eq_languageNat_of_wordsOfLength_eq wordsOfLengthZ_evenShiftTwoSidedSubshift
/-- The integer $5$ is a mixing number for `evenShiftTwoSidedSubshift`. -/
theorem evenShiftTwoSidedSubshift_isMixingNumberZ :
    (Subshift.IsMixingNumberZ evenShiftTwoSidedSubshift) 5 :=
  (isMixingNumberZ_iff_of_wordsOfLength_eq wordsOfLengthZ_evenShiftTwoSidedSubshift 5).mpr
    evenShiftSubshift_isMixingNumberNat
/-- `evenShiftTwoSidedSubshift` admits a mixing number. -/
theorem evenShiftTwoSidedSubshift_hasMixingNumberZ :
    (Subshift.HasMixingNumberZ evenShiftTwoSidedSubshift) := ⟨5,
        evenShiftTwoSidedSubshift_isMixingNumberZ⟩
/-- `evenShiftTwoSidedSubshift` is topologically mixing under its shift homeomorphism. -/
theorem evenShiftTwoSidedSubshift_isTopologicallyMixing :
    Dynamics.IsTopologicallyMixing ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) :=
  evenShiftTwoSidedSubshift_hasMixingNumberZ.isTopologicallyMixing
/-- `evenShiftTwoSidedSubshift` has two-sided neighborhood $2$-shadowing. -/
theorem evenShiftTwoSidedSubshift_hasTwoSidedNeighborhoodNShadowing_two :
    @Dynamics.HasTwoSidedNeighborhoodNShadowing evenShiftTwoSidedSubshift
      (Subshift.symmetricMetricSpace evenShiftTwoSidedSubshift).toPseudoMetricSpace 2
      (Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) :=
  evenShiftTwoSidedSubshift_hasMixingNumberZ.hasTwoSidedNeighborhoodNShadowing_two
/-- `evenShiftTwoSidedSubshift` has forward neighborhood $2$-shadowing. -/
theorem evenShiftTwoSidedSubshift_hasNeighborhoodNShadowing_two :
    @Dynamics.HasNeighborhoodNShadowing evenShiftTwoSidedSubshift
      (Subshift.symmetricMetricSpace evenShiftTwoSidedSubshift).toPseudoMetricSpace 2
      ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) :=
  evenShiftTwoSidedSubshift_hasMixingNumberZ.hasNeighborhoodNShadowing_two

private lemma evenShift_zero_step_parity {e : Fin 3} (h : evenShiftEll e = 0) :
    (evenShiftSrc e = 0 ∧ evenShiftTgt e = 1) ∨ (evenShiftSrc e = 1 ∧ evenShiftTgt e = 0) := by
  fin_cases e <;> simp_all

/-- The forward even shift `evenShiftSubshift` is not of finite type (`1 0^{2M+1}` and `0^{2M+1} 1`
are allowable, whereas `1 0^{2M+1} 1` is forbidden). -/
theorem not_isOfFiniteType_evenShiftSubshift : ¬ evenShiftSubshift.IsOfFiniteType := by
  intro hsft
  obtain ⟨M, _, hover⟩ := (Subshift.isOfFiniteType_iff_exists_overlapNat evenShiftSubshift).mp hsft
  let n : ℕ := 2 * M + 1; have hn_def : n = 2 * M + 1 := rfl
  let w : List (Fin 2) := List.replicate n 0
  have hxL : (fun k : ℕ ↦ if k = 0 then (1 : Fin 2) else 0) ∈ evenShiftSubshift := by
    rw [evenShiftSubshift_def, mem_labeledEdgeShift_iff]
    refine ⟨fun k ↦ if k = 0 then 0 else if k % 2 = 1 then 1 else 2,
      mem_oneSidedEdgeShift_iff.mpr fun k ↦ ?_, funext fun k ↦ ?_⟩
    · rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rw [ite_eq_right hk0, ite_eq_right (Nat.succ_ne_zero k)]
        rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
        · have hsucc : (k + 1) % 2 = 1 := by omega
          simp [h0, hsucc]
        · have hsucc : (k + 1) % 2 = 0 := by omega
          simp [h1, hsucc]
    · rw [oneBlockCode_apply]; split_ifs <;> simp
  have hxR : (fun k : ℕ ↦ if k < n then (0 : Fin 2) else 1) ∈ evenShiftSubshift := by
    rw [evenShiftSubshift_def, mem_labeledEdgeShift_iff]
    refine ⟨fun k ↦ if k < n then (if k % 2 = 0 then 2 else 1) else 0,
      mem_oneSidedEdgeShift_iff.mpr fun k ↦ ?_, funext fun k ↦ ?_⟩
    · rcases lt_trichotomy (k + 1) n with hlt | heq | hgt
      · rw [ite_eq_left (by omega), ite_eq_left hlt]
        rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
        · have hsucc : (k + 1) % 2 = 1 := by omega
          simp [h0, hsucc]
        · have hsucc : (k + 1) % 2 = 0 := by omega
          simp [h1, hsucc]
      · have hk_even : k % 2 = 0 := by omega
        rw [ite_eq_left (by omega), ite_eq_left hk_even, ite_eq_right (by omega)]; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    · rw [oneBlockCode_apply]; split_ifs <;> simp
  have huw_eq : prefixWord (fun k : ℕ ↦ if k = 0 then (1 : Fin 2) else 0) (1 + n) = [1] ++ w := by
    refine prefixWord_eq_iff.mpr ⟨by simp [w]; omega, fun i hi ↦ ?_⟩
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · rw [ite_eq_right hi0, List.getElem_append_right (by simp; omega)]; simp [w]
  have hwv_eq : prefixWord (fun k : ℕ ↦ if k < n then (0 : Fin 2) else 1) (n + 1) = w ++ [1] := by
    refine prefixWord_eq_iff.mpr ⟨by simp [w], fun i hi ↦ ?_⟩
    rcases lt_or_ge i n with hin | hin
    · rw [ite_eq_left hin, List.getElem_append_left (by simpa [w] using hin)]; simp [w]
    · have hi_eq : i - w.length = 0 := by simp [w] at hi ⊢; omega
      rw [ite_eq_right (not_lt_of_ge hin), List.getElem_append_right (by simpa [w] using hin)]
      simp [hi_eq]
  have huw : [(1 : Fin 2)] ++ w ∈ (Subshift.languageNat evenShiftSubshift) := by
    rw [← huw_eq]
    simpa only [shift_zero] using (Subshift.prefixWord_mem_languageNat (X := evenShiftSubshift))
        hxL 0 (by omega)
  have hwv : w ++ [(1 : Fin 2)] ∈ (Subshift.languageNat evenShiftSubshift) := by
    rw [← hwv_eq]
    simpa only [shift_zero] using (Subshift.prefixWord_mem_languageNat (X := evenShiftSubshift))
        hxR 0 (by omega)
  have hu : [(1 : Fin 2)] ∈ (Subshift.languageNat evenShiftSubshift) :=
    Subshift.mem_languageNat_of_append_left huw (by simp)
  have hw : w ∈ (Subshift.wordsOfLengthNat evenShiftSubshift) n :=
    ((Subshift.mem_wordsOfLengthNat_iff_mem_languageNat (X := evenShiftSubshift)) (by omega)).mpr
      ⟨List.length_replicate,
        Subshift.mem_languageNat_of_append_right huw (by simp [w]; omega)⟩
  have huwv := hover [1] hu [1] hu n (by omega) w hw huw hwv
  obtain ⟨_, y, hy, hy_pre⟩ := Subshift.mem_languageNat_iff_length_pos_and_mem.mp huwv
  have hy_mem : y ∈ labeledEdgeShift evenShiftSrc evenShiftTgt evenShiftEll := by
    rw [← evenShiftSubshift_def]; exact hy
  obtain ⟨θ, hθ, rfl⟩ := mem_labeledEdgeShift_iff.mp hy_mem
  have hget := (prefixWord_eq_iff.mp hy_pre).2
  have hθ0_lbl : evenShiftEll (θ 0) = 1 := hget 0 (by simp [w])
  have hsrc1 : evenShiftSrc (θ 1) = 0 := by
    rw [← mem_oneSidedEdgeShift_iff.mp hθ 0]
    generalize θ 0 = e at hθ0_lbl ⊢; fin_cases e <;> simp_all
  have hparity : ∀ j ≤ n, evenShiftSrc (θ (1 + j)) = if j % 2 = 0 then 0 else 1 := fun j hj ↦ by
    induction j with
    | zero => simpa using hsrc1
    | succ j ih =>
      have hj_lbl : evenShiftEll (θ (1 + j)) = 0 := by
        have h := hget (1 + j) (by simp [w]; omega)
        rw [List.getElem_append_left (by simp [w]; omega),
          List.getElem_append_right (by simp)] at h; simpa [w] using h
      have hstep := mem_oneSidedEdgeShift_iff.mp hθ (1 + j); have ih' := ih (by omega)
      rw [show 1 + (j + 1) = 1 + j + 1 by omega, ← hstep]
      rcases evenShift_zero_step_parity hj_lbl with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
        rcases Nat.mod_two_eq_zero_or_one j with hm0 | hm1
      · rw [ht, show (j + 1) % 2 = 1 by omega]; rfl
      · rw [hs, hm1] at ih'; exact absurd ih' (by decide)
      · rw [hs, hm0] at ih'; exact absurd ih' (by decide)
      · rw [ht, show (j + 1) % 2 = 0 by omega]; rfl
  have hsrc_end : evenShiftSrc (θ (1 + n)) = 1 := by
    have h := hparity n le_rfl; have hodd : n % 2 = 1 := by omega
    simpa [hodd] using h
  have hend_lbl : evenShiftEll (θ (1 + n)) = 1 := by
    have h := hget (1 + n) (by simp [w]; omega)
    rw [List.getElem_append_right (by simp [w])] at h; simpa [w] using h
  generalize θ (1 + n) = e at hsrc_end hend_lbl; fin_cases e <;> simp_all

/-- The two-sided even shift `evenShiftTwoSidedSubshift` is not of finite type. -/
theorem not_isOfFiniteType_evenShiftTwoSidedSubshift :
    ¬ evenShiftTwoSidedSubshift.IsOfFiniteType :=
  mt (isOfFiniteType_iff_of_wordsOfLength_eq wordsOfLengthZ_evenShiftTwoSidedSubshift).mp
    not_isOfFiniteType_evenShiftSubshift

/-- Two-sided sofic subshift on `ℤ → Fin 5` presented by `(ex35Src, ex35Tgt, ex35Ell)`. -/
def ex35TwoSidedSubshift : Subshift (Fin 5) ℤ :=
  twoSidedLabeledEdgeShift ex35Src ex35Tgt ex35Ell
theorem ex35TwoSidedSubshift_def :
    ex35TwoSidedSubshift = twoSidedLabeledEdgeShift ex35Src ex35Tgt ex35Ell := rfl
/-- The $4$-vertex, $7$-edge two-sided subshift `ex35TwoSidedSubshift` is sofic. -/
theorem ex35TwoSidedSubshift_isSofic : ex35TwoSidedSubshift.IsSofic :=
  twoSidedLabeledEdgeShift_isSofic ex35Src ex35Tgt ex35Ell
private lemma surjective_ex35Tgt : Surjective ex35Tgt := fun v ↦ by
  fin_cases v
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨6, rfl⟩
/-- `ex35TwoSidedSubshift` and `ex35GraphSubshift` have identical length-$n$ words. -/
theorem wordsOfLengthZ_ex35TwoSidedSubshift (n : ℕ) :
    (Subshift.wordsOfLengthZ ex35TwoSidedSubshift) n = (Subshift.wordsOfLengthNat
        ex35GraphSubshift) n := by
  rw [ex35TwoSidedSubshift_def, ex35GraphSubshift_def]
  exact wordsOfLengthZ_twoSidedLabeledEdgeShift_eq_wordsOfLengthNat surjective_ex35Tgt ex35Ell n
/-- `ex35TwoSidedSubshift` and `ex35GraphSubshift` have identical languages. -/
theorem languageZ_ex35TwoSidedSubshift :
    (Subshift.languageZ ex35TwoSidedSubshift) = (Subshift.languageNat ex35GraphSubshift) :=
  languageZ_eq_languageNat_of_wordsOfLength_eq wordsOfLengthZ_ex35TwoSidedSubshift
/-- The two-sided sofic subshift `ex35TwoSidedSubshift` does not possess a mixing number. -/
theorem not_hasMixingNumberZ_ex35TwoSidedSubshift : ¬ (Subshift.HasMixingNumberZ
    ex35TwoSidedSubshift) :=
  mt (hasMixingNumberZ_iff_of_wordsOfLength_eq wordsOfLengthZ_ex35TwoSidedSubshift).mp
    not_hasMixingNumberNat_ex35GraphSubshift
/-- `ex35TwoSidedSubshift` is not topologically mixing under `ex35TwoSidedSubshift.shiftHomeomorph`.
-/
theorem not_isTopologicallyMixing_ex35TwoSidedSubshift :
    ¬ Dynamics.IsTopologicallyMixing ⇑(Subshift.shiftHomeomorph ex35TwoSidedSubshift) :=
  mt (Subshift.IsSofic.isTopologicallyMixing_iff_hasMixingNumberZ ex35TwoSidedSubshift_isSofic).mp
    not_hasMixingNumberZ_ex35TwoSidedSubshift
/-- The two-sided sofic subshift `ex35TwoSidedSubshift` is not of finite type. -/
theorem not_isOfFiniteType_ex35TwoSidedSubshift : ¬ ex35TwoSidedSubshift.IsOfFiniteType :=
  mt (isOfFiniteType_iff_of_wordsOfLength_eq wordsOfLengthZ_ex35TwoSidedSubshift).mp
    not_isOfFiniteType_ex35GraphSubshift
/-- The integer $5$ is a subshift of quasi-finite type number for `ex35TwoSidedSubshift`. -/
theorem ex35TwoSidedSubshift_isQuasiFiniteTypeNumberZ :
    (Subshift.IsQuasiFiniteTypeNumberZ ex35TwoSidedSubshift) 5 :=
  (isQuasiFiniteTypeNumberZ_iff_of_wordsOfLength_eq wordsOfLengthZ_ex35TwoSidedSubshift 5).mpr
    ex35GraphSubshift_isQuasiFiniteTypeNumberNat
/-- The two-sided sofic subshift `ex35TwoSidedSubshift` is a subshift of quasi-finite type. -/
theorem ex35TwoSidedSubshift_isQuasiFiniteTypeZ : (Subshift.IsQuasiFiniteTypeZ
    ex35TwoSidedSubshift) :=
  ⟨5, ex35TwoSidedSubshift_isQuasiFiniteTypeNumberZ⟩
/-- `ex35TwoSidedSubshift` has two-sided neighborhood $2$-shadowing. -/
theorem ex35TwoSidedSubshift_hasTwoSidedNeighborhoodNShadowing_two :
    @Dynamics.HasTwoSidedNeighborhoodNShadowing ex35TwoSidedSubshift
      (Subshift.symmetricMetricSpace ex35TwoSidedSubshift).toPseudoMetricSpace 2
      (Subshift.shiftHomeomorph ex35TwoSidedSubshift) :=
  ex35TwoSidedSubshift_isQuasiFiniteTypeZ.hasTwoSidedNeighborhoodNShadowing_two
/-- `ex35TwoSidedSubshift` has forward neighborhood $2$-shadowing. -/
theorem ex35TwoSidedSubshift_hasNeighborhoodNShadowing_two :
    @Dynamics.HasNeighborhoodNShadowing ex35TwoSidedSubshift
      (Subshift.symmetricMetricSpace ex35TwoSidedSubshift).toPseudoMetricSpace 2
      ⇑(Subshift.shiftHomeomorph ex35TwoSidedSubshift) :=
  ex35TwoSidedSubshift_isQuasiFiniteTypeZ.hasNeighborhoodNShadowing_two

/-- Combined properties of the two-sided subshift `ex35TwoSidedSubshift`: it is sofic and of
quasi-finite type, is neither topologically mixing nor of finite type, and satisfies two-sided
neighborhood $2$-shadowing. -/
theorem ex35TwoSidedSubshift_sofic_qft_not_mixing_not_sft_twoSidedNeighborhoodShadowing :
    ex35TwoSidedSubshift.IsSofic ∧ (Subshift.IsQuasiFiniteTypeZ ex35TwoSidedSubshift) ∧
      ¬ Dynamics.IsTopologicallyMixing ⇑(Subshift.shiftHomeomorph ex35TwoSidedSubshift) ∧
      ¬ ex35TwoSidedSubshift.IsOfFiniteType ∧
      @Dynamics.HasTwoSidedNeighborhoodNShadowing ex35TwoSidedSubshift
        (Subshift.symmetricMetricSpace ex35TwoSidedSubshift).toPseudoMetricSpace 2
        (Subshift.shiftHomeomorph ex35TwoSidedSubshift) :=
  ⟨ex35TwoSidedSubshift_isSofic, ex35TwoSidedSubshift_isQuasiFiniteTypeZ,
    not_isTopologicallyMixing_ex35TwoSidedSubshift, not_isOfFiniteType_ex35TwoSidedSubshift,
    ex35TwoSidedSubshift_hasTwoSidedNeighborhoodNShadowing_two⟩
end TwoSidedEvenAndEx35

/-! ### 5. Specification from mixing numbers and Section 4 non-vacuity on the even shift -/

namespace Subshift

private lemma exists_glued_word_of_isMixingNumberZ {A : Type*} [TopologicalSpace A]
    {X : Subshift A ℤ} {M₀ : ℕ} (hM₀ : (Subshift.IsMixingNumberZ X) M₀) (a len : ℕ → ℕ) (u : ℕ →
        List A)
    (r : ℕ) (hlen_pos : ∀ m ≤ r, 0 < len m) (hu_len : ∀ m ≤ r, (u m).length = len m)
    (hu_mem : ∀ m ≤ r, u m ∈ (Subshift.languageZ X)) (hgap : ∀ m < r, a m + len m + M₀ ≤ a (m +
        1)) :
    a 0 ≤ a r ∧ ∃ W : List A, W.length = a r + len r - a 0 ∧ W ∈ (Subshift.languageZ X) ∧
      ∀ (m : ℕ) (hm : m ≤ r) (d : ℕ) (hd : d < len m),
        ∃ hidx : a m - a 0 + d < W.length,
          W[a m - a 0 + d]'hidx = (u m)[d]'(by rw [hu_len m hm]; exact hd) := by
  have ⟨hM₀_pos, hmix⟩ := isMixingNumberZ_iff.mp hM₀
  induction r with
  | zero =>
    refine ⟨le_rfl, u 0, by rw [hu_len 0 le_rfl]; omega, hu_mem 0 le_rfl, fun m hm d hd ↦ ?_⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact ⟨by rw [hu_len 0 le_rfl]; omega, by simp only [Nat.sub_self, zero_add]⟩
  | succ r ih =>
    obtain ⟨ha0_le_r, W_r, hW_len, hW_mem, hW_get⟩ := ih
      (fun m hm ↦ hlen_pos m (Nat.le_succ_of_le hm))
      (fun m hm ↦ hu_len m (Nat.le_succ_of_le hm))
      (fun m hm ↦ hu_mem m (Nat.le_succ_of_le hm))
      (fun m hm ↦ hgap m (Nat.lt_succ_of_lt hm))
    have hgap_r : a r + len r + M₀ ≤ a (r + 1) := hgap r (Nat.lt_succ_self r)
    let g : ℕ := a (r + 1) - (a r + len r)
    obtain ⟨w, hw_words, hW_succ_mem⟩ :=
      hmix W_r hW_mem (u (r + 1)) (hu_mem (r + 1) le_rfl) g (by omega)
    have hw_len : w.length = g := (Subshift.length_of_mem_wordsOfLengthZ (X := X)) hw_words
    let W := W_r ++ w ++ u (r + 1)
    have hlen_succ : W.length = a (r + 1) + len (r + 1) - a 0 := by
      simp only [W, List.length_append, hW_len, hw_len, hu_len (r + 1) le_rfl]; omega
    refine ⟨by omega, W, hlen_succ, hW_succ_mem, fun m hm d hd ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · obtain ⟨hidx_r, hval_r⟩ := hW_get m (Nat.le_of_lt_succ hlt) d hd
      have hidx_uw : a m - a 0 + d < (W_r ++ w).length := by
        rw [List.length_append]; exact lt_of_lt_of_le hidx_r (Nat.le_add_right _ _)
      refine ⟨by rw [List.length_append]; exact lt_of_lt_of_le hidx_uw (Nat.le_add_right _ _), ?_⟩
      dsimp only [W]
      rw [List.getElem_append_left hidx_uw, List.getElem_append_left hidx_r]; exact hval_r
    · have hleft_len : (W_r ++ w).length = a (r + 1) - a 0 := by
        rw [List.length_append, hW_len, hw_len]; omega
      refine ⟨by rw [hlen_succ]; omega, ?_⟩
      dsimp only [W]
      rw [List.getElem_append_right (by rw [hleft_len]; omega)]; congr 1; rw [hleft_len]; omega

section SpecificationOfMixingNumber
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

/-- Over a discrete alphabet `A`, every two-sided subshift `X : Subshift A ℤ` with a mixing number
satisfies `Dynamics.HasOrbitSpecification` under `X.shiftHomeomorph` with respect to
`X.symmetricMetricSpace`. -/
theorem HasMixingNumberZ.hasOrbitSpecification {X : Subshift A ℤ} (hX :
    (Subshift.HasMixingNumberZ X)) :
    @Dynamics.HasOrbitSpecification X
      (Subshift.symmetricMetricSpace X).toPseudoMetricSpace ⇑(Subshift.shiftHomeomorph X) := by
  let _ : MetricSpace X := (Subshift.symmetricMetricSpace X)
  let f : X → X := ⇑(Subshift.shiftHomeomorph X)
  rcases hasMixingNumberZ_iff.mp hX with ⟨M₀, hM₀⟩
  have hM₀_pos : 0 < M₀ := (isMixingNumberZ_iff.mp hM₀).1
  rw [Dynamics.hasOrbitSpecification_iff_one_le]
  intro ε hε
  obtain ⟨K, hK_pos, hK_dist⟩ := (Subshift.exists_gt_symmetricDist_lt_of_agree X) hε 0
  refine ⟨2 * K + 1 + M₀, by omega, fun s hs y j k hjk hgap ↦ ?_⟩
  let r : ℕ := s - 1
  have hr_succ : r + 1 = s := Nat.sub_add_cancel hs
  let y' : Fin s → X := fun m ↦ X.restrictShift (-(K : ℤ)) (y m)
  let a : ℕ → ℕ := fun m ↦ if hm : m < s then j ⟨m, hm⟩ else 0
  let len : ℕ → ℕ := fun m ↦ if hm : m < s then k ⟨m, hm⟩ - j ⟨m, hm⟩ + 2 * K + 1 else 1
  let u : ℕ → List A := fun m ↦
    if hm : m < s then intSubword (y' ⟨m, hm⟩).1 (a m : ℤ) (len m) else []
  have ⟨_, W, hW_len, hW_mem, hW_get⟩ := exists_glued_word_of_isMixingNumberZ hM₀ a len u r
    (fun m hm ↦ by dsimp only [len]; rw [dite_eq_left (by omega)]; omega)
    (fun m hm ↦ by dsimp only [u]; rw [dite_eq_left (by omega), length_intSubword])
    (fun m hm ↦ by
      have hms : m < s := by omega
      dsimp only [u]; rw [dite_eq_left hms]
      exact (Subshift.intSubword_mem_languageZ (X := X)) (y' ⟨m, hms⟩).2 (a m : ℤ)
        (by dsimp only [len]; rw [dite_eq_left hms]; omega))
    (fun m hm ↦ by
      have hm1 : m + 1 < s := by omega
      have hms : m < s := Nat.lt_of_succ_lt hm1
      have hg := (hgap m hm1).2; have hjk_m := hjk ⟨m, hms⟩
      dsimp only [a, len]; rw [dite_eq_left hms, dite_eq_left hms, dite_eq_left hm1]; omega)
  obtain ⟨_, z₀, hz₀, hz_sub⟩ := Subshift.mem_languageZ_iff_length_pos_and_mem.mp hW_mem
  let z : X := ⟨shift (-(a 0 : ℤ)) z₀, X.mapsTo (-(a 0 : ℤ)) hz₀⟩
  let x : X := X.restrictShift (K : ℤ) z
  have ha_mono : ∀ p : ℕ, p < s → a 0 ≤ a p := fun p ↦ by
    induction p with
    | zero => intro _; exact le_rfl
    | succ p ihp =>
      intro hp1
      have hp : p < s := Nat.lt_of_succ_lt hp1
      have ih' := ihp hp; have hg := (hgap p hp1).1; have hjk_p := hjk ⟨p, hp⟩
      dsimp only [a] at ih' ⊢; rw [dite_eq_left hp] at ih'; rw [dite_eq_left hp1]; omega
  refine ⟨x, fun m i hji hik ↦ hK_dist (f^[i] x) (f^[i] (y m)) fun q hq_lo hq_hi ↦ ?_⟩
  have hm_le : m.1 ≤ r := by omega
  have ha_m : a m.1 = j m := dite_eq_left m.2
  have hlen_m : len m.1 = k m - j m + 2 * K + 1 := dite_eq_left m.2
  have ha_le : a 0 ≤ j m := ha_m ▸ ha_mono m.1 m.2
  let t : ℕ := i + (q + (K : ℤ)).toNat
  let d : ℕ := t - j m
  have hd_lt : d < len m.1 := by dsimp only [d, t]; rw [hlen_m]; omega
  obtain ⟨hidx, hval⟩ := hW_get m.1 hm_le d hd_lt
  have hsub_get := (intSubword_eq_iff.mp hz_sub).2 (a m.1 - a 0 + d) hidx
  rw [zero_add] at hsub_get
  have hu_eq : u m.1 = intSubword (y' m).1 (j m : ℤ) (len m.1) := by
    dsimp only [u]; rw [dite_eq_left m.2, ha_m]
  have hu_get : (u m.1)[d]'(by rw [hu_eq, length_intSubword]; exact hd_lt) =
      (y' m).1 ((j m : ℤ) + (d : ℤ)) := by simp only [hu_eq, getElem_intSubword]
  dsimp only [f]
  rw [Subshift.coe_shiftHomeomorph_iterate X, Subshift.coe_shiftHomeomorph_iterate X,
    shift_apply, shift_apply]
  change z₀ (-(a 0 : ℤ) + ((K : ℤ) + ((i : ℤ) + q))) = (y m).1 ((i : ℤ) + q)
  have harg1 : -(a 0 : ℤ) + ((K : ℤ) + ((i : ℤ) + q)) = ((a m.1 - a 0 + d : ℕ) : ℤ) := by
    rw [ha_m]; dsimp only [d, t]; omega
  have harg2 : -(K : ℤ) + ((j m : ℤ) + (d : ℤ)) = (i : ℤ) + q := by dsimp only [d, t]; omega
  rw [harg1, hsub_get, hval, hu_get]
  simpa only [y', X.coe_restrictShift, shift_apply] using congrArg (y m).1 harg2

/-- Over a discrete alphabet `A`, every two-sided subshift `X : Subshift A ℤ` with a mixing number
satisfies `Dynamics.HasSpecification` under `X.shiftHomeomorph` with respect to
`X.symmetricMetricSpace`. -/
theorem HasMixingNumberZ.hasSpecification {X : Subshift A ℤ} (hX : (Subshift.HasMixingNumberZ X)) :
    @Dynamics.HasSpecification X
      (Subshift.symmetricMetricSpace X).toPseudoMetricSpace ⇑(Subshift.shiftHomeomorph X) := by
  let _ : MetricSpace X := (Subshift.symmetricMetricSpace X)
  exact hX.hasOrbitSpecification.hasSpecification_of_surjective (Subshift.shiftHomeomorph
      X).surjective

/-- Over a discrete alphabet `A`, every topologically mixing two-sided sofic subshift
`X : Subshift A ℤ` satisfies `Dynamics.HasSpecification` under `X.shiftHomeomorph` with respect to
`X.symmetricMetricSpace`. -/
theorem IsSofic.hasSpecification_of_isTopologicallyMixing {X : Subshift A ℤ} (hX : X.IsSofic)
    (hmix : Dynamics.IsTopologicallyMixing ⇑(Subshift.shiftHomeomorph X)) :
    @Dynamics.HasSpecification X
      (Subshift.symmetricMetricSpace X).toPseudoMetricSpace ⇑(Subshift.shiftHomeomorph X) :=
  ((Subshift.IsSofic.isTopologicallyMixing_iff_hasMixingNumberZ hX).mp hmix).hasSpecification
end SpecificationOfMixingNumber

end Subshift

section EvenShiftSection4Witness

/-- `evenShiftTwoSidedSubshift` contains at least two distinct configurations (constant `0` and
constant `1`). -/
theorem evenShiftTwoSidedSubshift_nontrivial : Nontrivial evenShiftTwoSidedSubshift := by
  have h1 : (fun _ : ℤ ↦ (1 : Fin 2)) ∈ evenShiftTwoSidedSubshift := by
    rw [evenShiftTwoSidedSubshift_def, mem_twoSidedLabeledEdgeShift_iff]
    exact ⟨fun _ ↦ 0, mem_twoSidedEdgeShift_iff.mpr fun _ ↦ rfl, funext fun _ ↦ rfl⟩
  have h0 : (fun _ : ℤ ↦ (0 : Fin 2)) ∈ evenShiftTwoSidedSubshift := by
    rw [evenShiftTwoSidedSubshift_def, mem_twoSidedLabeledEdgeShift_iff]
    refine ⟨fun n ↦ if n % 2 = 0 then 1 else 2, mem_twoSidedEdgeShift_iff.mpr fun n ↦ ?_,
      funext fun n ↦ ?_⟩
    · rcases Int.emod_two_eq_zero_or_one n with hn | hn
      · have hn1 : (n + 1) % 2 = 1 := by omega
        simp [hn, hn1]
      · have hn1 : (n + 1) % 2 = 0 := by omega
        simp [hn, hn1]
    · rw [oneBlockCode_apply]; split_ifs <;> simp
  refine ⟨⟨⟨_, h0⟩, ⟨_, h1⟩, fun heq ↦ ?_⟩⟩
  have hval : (0 : Fin 2) = 1 := congrFun (congrArg Subtype.val heq) 0
  exact absurd hval (by decide)

/-- `evenShiftTwoSidedSubshift.shiftHomeomorph` satisfies `Dynamics.HasOrbitSpecification`. -/
theorem evenShiftTwoSidedSubshift_hasOrbitSpecification :
    @Dynamics.HasOrbitSpecification evenShiftTwoSidedSubshift
      (Subshift.symmetricMetricSpace evenShiftTwoSidedSubshift).toPseudoMetricSpace
      ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) :=
  evenShiftTwoSidedSubshift_hasMixingNumberZ.hasOrbitSpecification
/-- `evenShiftTwoSidedSubshift.shiftHomeomorph` satisfies `Dynamics.HasSpecification`. -/
theorem evenShiftTwoSidedSubshift_hasSpecification :
    @Dynamics.HasSpecification evenShiftTwoSidedSubshift
      (Subshift.symmetricMetricSpace evenShiftTwoSidedSubshift).toPseudoMetricSpace
      ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) :=
  evenShiftTwoSidedSubshift_hasMixingNumberZ.hasSpecification
/-- `evenShiftTwoSidedSubshift.shiftHomeomorph` is topologically weakly mixing. -/
theorem evenShiftTwoSidedSubshift_isTopologicallyWeaklyMixing :
    Dynamics.IsTopologicallyWeaklyMixing ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) :=
  evenShiftTwoSidedSubshift_isTopologicallyMixing.isTopologicallyWeaklyMixing

/-- Periodic points of `evenShiftTwoSidedSubshift.shiftHomeomorph` are dense in
`evenShiftTwoSidedSubshift`. -/
theorem dense_periodicPts_evenShiftTwoSidedSubshift :
    Dense (Function.periodicPts ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift)) := by
  let _ : MetricSpace evenShiftTwoSidedSubshift := (Subshift.symmetricMetricSpace
      evenShiftTwoSidedSubshift)
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨K, hK_pos, hK_dist⟩ :=
    (Subshift.exists_gt_symmetricDist_lt_of_agree evenShiftTwoSidedSubshift) hε 0
  have hx_mem : x.1 ∈ twoSidedLabeledEdgeShift evenShiftSrc evenShiftTgt evenShiftEll := by
    rw [← evenShiftTwoSidedSubshift_def]; exact x.2
  obtain ⟨ξ, hξ, hx_code⟩ := mem_twoSidedLabeledEdgeShift_iff.mp hx_mem
  let P : ℕ := 2 * K + 3
  have hP_pos : (0 : ℤ) < (P : ℤ) := by dsimp only [P]; omega
  let e₁ : Fin 3 := if evenShiftTgt (ξ (K : ℤ)) = 0 then 0 else 2
  let e₂ : Fin 3 := if evenShiftSrc (ξ (-(K : ℤ))) = 0 then 0 else 1
  have he₁ : evenShiftSrc e₁ = evenShiftTgt (ξ (K : ℤ)) ∧ evenShiftTgt e₁ = 0 := by
    dsimp only [e₁]; generalize evenShiftTgt (ξ (K : ℤ)) = v; fin_cases v <;> simp
  have he₂ : evenShiftSrc e₂ = 0 ∧ evenShiftTgt e₂ = evenShiftSrc (ξ (-(K : ℤ))) := by
    dsimp only [e₂]; generalize evenShiftSrc (ξ (-(K : ℤ))) = v; fin_cases v <;> simp
  let block : ℤ → Fin 3 := fun r ↦
    if r < ((2 * K + 1 : ℕ) : ℤ) then ξ (-(K : ℤ) + r)
    else if r = ((2 * K + 1 : ℕ) : ℤ) then e₁ else e₂
  let ζ : ℤ → Fin 3 := fun n ↦ block ((n + (K : ℤ)) % (P : ℤ))
  have hζ_edge : ζ ∈ twoSidedEdgeShift evenShiftSrc evenShiftTgt :=
    mem_twoSidedEdgeShift_iff.mpr fun n ↦ by
      let r : ℤ := (n + (K : ℤ)) % (P : ℤ)
      have hr_lo : 0 ≤ r := Int.emod_nonneg _ (by omega)
      have hr_hi : r < (P : ℤ) := Int.emod_lt_of_pos _ hP_pos
      have hn1 : n + 1 + (K : ℤ) = (n + (K : ℤ)) + 1 := by omega
      rcases lt_or_eq_of_le (show r + 1 ≤ (P : ℤ) by omega) with hr_lt | hr_eq
      · have hmod_succ : (n + 1 + (K : ℤ)) % (P : ℤ) = r + 1 := by
          rw [hn1, Int.add_emod, Int.emod_eq_of_lt zero_le_one (by dsimp only [P]; omega)]
          exact Int.emod_eq_of_lt (by omega) hr_lt
        change evenShiftTgt (block r) = evenShiftSrc (block ((n + 1 + (K : ℤ)) % (P : ℤ)))
        rw [hmod_succ]; dsimp only [block]
        rcases lt_trichotomy r ((2 * K : ℕ) : ℤ) with hlt | heq | hgt
        · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          simpa only [add_assoc] using mem_twoSidedEdgeShift_iff.mp hξ (-(K : ℤ) + r)
        · rw [heq, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), he₁.1]
          exact congrArg (fun z : ℤ ↦ evenShiftTgt (ξ z)) (by omega)
        · have hr_2k1 : r = ((2 * K + 1 : ℕ) : ℤ) := by dsimp only [P] at hr_lt; omega
          rw [hr_2k1, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
            ite_eq_right (by omega), he₁.2, he₂.1]
      · have hmod_wrap : (n + 1 + (K : ℤ)) % (P : ℤ) = 0 := by
          rw [hn1, Int.add_emod, Int.emod_eq_of_lt zero_le_one (by dsimp only [P]; omega),
            show (n + (K : ℤ)) % (P : ℤ) + 1 = (P : ℤ) from hr_eq, Int.emod_self]
        change evenShiftTgt (block r) = evenShiftSrc (block ((n + 1 + (K : ℤ)) % (P : ℤ)))
        rw [hmod_wrap]
        have hr_2k2 : r = ((2 * K + 2 : ℕ) : ℤ) := by dsimp only [P] at hr_eq; omega
        dsimp only [block]
        rw [hr_2k2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
          add_zero, he₂.2]
  have hz_mem : oneBlockCode evenShiftEll ζ ∈ evenShiftTwoSidedSubshift := by
    rw [evenShiftTwoSidedSubshift_def, mem_twoSidedLabeledEdgeShift_iff]; exact ⟨ζ, hζ_edge, rfl⟩
  let z : evenShiftTwoSidedSubshift := ⟨oneBlockCode evenShiftEll ζ, hz_mem⟩
  have hz_U : z ∈ U := hball <| Metric.mem_ball.mpr <| hK_dist z x fun k hk_lo hk_hi ↦ by
    have hmod_k : (k + (K : ℤ)) % (P : ℤ) = k + (K : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by dsimp only [P]; omega)
    dsimp only [z, ζ, block]
    rw [oneBlockCode_apply, hmod_k, ite_eq_left (by omega),
      show -(K : ℤ) + (k + (K : ℤ)) = k by omega, ← hx_code, oneBlockCode_apply]
  have hz_per : z ∈ Function.periodicPts ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) := by
    refine Function.mem_periodicPts.mpr
      ⟨P, by dsimp only [P]; omega, Subtype.ext (funext fun n ↦ ?_)⟩
    rw [Subshift.coe_shiftHomeomorph_iterate evenShiftTwoSidedSubshift, shift_apply]
    dsimp only [z, ζ]
    rw [oneBlockCode_apply, oneBlockCode_apply,
      show (P : ℤ) + n + (K : ℤ) = (n + (K : ℤ)) + (P : ℤ) by omega, Int.add_emod_right]
  exact ⟨z, hz_U, hz_per⟩

/-- `evenShiftTwoSidedSubshift.shiftHomeomorph` has dense small periodic sets. -/
theorem evenShiftTwoSidedSubshift_hasDenseSmallPeriodicSets :
    Dynamics.HasDenseSmallPeriodicSets ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) :=
  Dynamics.HasDenseSmallPeriodicSets.of_dense_periodicPts
    dense_periodicPts_evenShiftTwoSidedSubshift
/-- Intended-domain dynamical witness on `evenShiftTwoSidedSubshift`: it is a nontrivial compact
metric space on which the shift homeomorphism is continuous and surjective, sofic yet not of finite
type, and simultaneously satisfies specification, orbit-aligned specification, topological weak
mixing, dense small periodic sets, and neighborhood $2$-shadowing. -/
theorem evenShiftTwoSidedSubshift_section4_witness :
    Nontrivial evenShiftTwoSidedSubshift ∧ CompactSpace evenShiftTwoSidedSubshift ∧
      Continuous ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) ∧
      Surjective ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) ∧
      evenShiftTwoSidedSubshift.IsSofic ∧ ¬ evenShiftTwoSidedSubshift.IsOfFiniteType ∧
      @Dynamics.HasSpecification evenShiftTwoSidedSubshift
        (Subshift.symmetricMetricSpace evenShiftTwoSidedSubshift).toPseudoMetricSpace
        ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) ∧
      @Dynamics.HasOrbitSpecification evenShiftTwoSidedSubshift
        (Subshift.symmetricMetricSpace evenShiftTwoSidedSubshift).toPseudoMetricSpace
        ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) ∧
      Dynamics.IsTopologicallyWeaklyMixing ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) ∧
      Dynamics.HasDenseSmallPeriodicSets ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) ∧
      @Dynamics.HasNeighborhoodNShadowing evenShiftTwoSidedSubshift
        (Subshift.symmetricMetricSpace evenShiftTwoSidedSubshift).toPseudoMetricSpace 2
        ⇑(Subshift.shiftHomeomorph evenShiftTwoSidedSubshift) :=
  ⟨evenShiftTwoSidedSubshift_nontrivial, inferInstance,
    (Subshift.shiftHomeomorph evenShiftTwoSidedSubshift).continuous,
    (Subshift.shiftHomeomorph evenShiftTwoSidedSubshift).surjective,
    evenShiftTwoSidedSubshift_isSofic, not_isOfFiniteType_evenShiftTwoSidedSubshift,
    evenShiftTwoSidedSubshift_hasSpecification, evenShiftTwoSidedSubshift_hasOrbitSpecification,
    evenShiftTwoSidedSubshift_isTopologicallyWeaklyMixing,
    evenShiftTwoSidedSubshift_hasDenseSmallPeriodicSets,
    evenShiftTwoSidedSubshift_hasNeighborhoodNShadowing_two⟩
end EvenShiftSection4Witness
end Papers.arxiv_2509_04312.SymbolicDynamics.FullShift

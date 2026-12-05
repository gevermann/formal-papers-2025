module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Lovász, "Choquet extension of
   non-monotone submodular setfunctions", arXiv:2504.18873, https://arxiv.org/abs/2504.18873.
   Original paper copyright (c) 2025 László Lovász, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2504_18873.SubmodularBoundedVar

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.StrongLaw

/-!
# Lopsided Fubini Theorem for Submodular Setfunctions

This module formalizes Section 4 ("Lopsided Fubini Theorem") of Lovász's preprint
`arXiv:2504.18873` (submitted 2025-04-26), proving that the Choquet extension satisfies a
one-sided Fubini inequality for uniformly continuous submodular setfunctions on probability
spaces, together with an infinite non-monotone witness on `[0, 1]`.

Given a setfunction `φ` on a measurable space `(J, ℬ)` that is uniformly continuous with respect
to a finite measure `π` (`IsUniformlyContinuousOnWrt`), Saks's decomposition of a finite measure
into a finite union of `π`-atoms and small pieces shows that `φ` is automatically uniformly
bounded (`IsUniformlyContinuousOnWrt.bdd_of_isFiniteMeasure`). When `φ` is also submodular,
it automatically has bounded variation (`hasBoundedVariationOn_of_isUniformlyContinuousOnWrt`).

For a bounded measurable kernel `F : I × J → ℝ` on probability spaces `(I, lam)` and `(J, π)`:
1. **Claim 1**: `x ↦ choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)` is `lam`-a.e. strongly
   measurable (`aestronglyMeasurable_choquetExt_slice`), hence `lam`-null-measurable
   (`nullMeasurable_choquetExt_slice`) and `lam`-integrable (`integrable_choquetExt_slice`).
2. **Claim 2 & Main Inequality (`lopsided_fubini`)**: Applying the strong law of large numbers on
   `Measure.infinitePi (fun _ : ℕ ↦ lam)` simultaneously to `x ↦ F (x, y)` (integrated across
   `lamPow.prod π`) and to `x ↦ choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)` produces an i.i.d.
   sample sequence whose empirical averages `f_n` converge `π`-a.e. to `avgFun lam F` while
   `limsup choquetExt hℬ φ (f_n) ≤ ∫ x, choquetExt hℬ φ (sliceBd hF_meas hF_bdd x) ∂lam`.
   Subadditivity and dominated convergence on the signed superlevel integral conclude
   `choquetExt hℬ φ (avgFunBd lam hF_meas hF_bdd) ≤ ∫ x, choquetExt hℬ φ (sliceBd ...) ∂lam`.
   Notice that `lopsided_fubini` drops the redundant `φ ≥ 0` hypothesis from `THM:SUBMOD-UNCROSS3`,
   strictly generalizing the statement in the paper while keeping `φ ∅ = 0` explicit.

## Main declarations

- `Papers.arxiv_2504_18873.IsUniformlyContinuousOnWrt`,
  `Papers.arxiv_2504_18873.IsUniformlyContinuousOnWrt.dualSetFn`,
  `Papers.arxiv_2504_18873.IsUniformlyContinuousOnWrt.bdd_of_isFiniteMeasure`,
  `Papers.arxiv_2504_18873.hasBoundedVariationOn_of_isUniformlyContinuousOnWrt`: uniform
  continuity wrt a setfunction, duality invariance, Saks boundedness, and bounded variation.
- `Papers.arxiv_2504_18873.sliceBd`, `Papers.arxiv_2504_18873.avgFun`,
  `Papers.arxiv_2504_18873.avgFunBd`,
  `Papers.arxiv_2504_18873.aestronglyMeasurable_choquetExt_slice`,
  `Papers.arxiv_2504_18873.nullMeasurable_choquetExt_slice`,
  `Papers.arxiv_2504_18873.integrable_choquetExt_slice`: slice/average wrappers and
  measurability/integrability of slice Choquet integrals.
- `Papers.arxiv_2504_18873.lopsided_fubini`: the lopsided Fubini inequality in Lean with
  standard axioms.
- `Papers.arxiv_2504_18873.UnitClosedIvl`, `Papers.arxiv_2504_18873.unitClosedMeasure`,
  `Papers.arxiv_2504_18873.unitCutSetFn`, `Papers.arxiv_2504_18873.unitCutKernel`,
  `Papers.arxiv_2504_18873.lopsided_fubini_unitCutKernel`: infinite non-monotone witness
  exhibiting strict inequality `0 < 1 / 4`.

## Source correspondence

Corresponds to `arXiv:2504.18873` (submitted 2025-04-26), `main.tex` Section 4
(`SEC:FUBINI`, lines 722–853):
- Uniform continuity definition (`main.tex` lines 726–730): `IsUniformlyContinuousOnWrt`,
  `isUniformlyContinuousOnWrt_def`, `isUniformlyContinuousOnWrt_iff`,
  `IsUniformlyContinuousOnWrt.dualSetFn`, `IsUniformlyContinuousOnWrt.bdd_of_isFiniteMeasure`,
  `hasBoundedVariationOn_of_isUniformlyContinuousOnWrt`.
- `THM:SUBMOD-UNCROSS3` Claim 1 (`main.tex` lines 761–791): `sliceBd`, `avgFun`,
  `measurable_avgFun`, `abs_avgFun_le`, `avgFunBd`, `aestronglyMeasurable_choquetExt_slice`,
  `nullMeasurable_choquetExt_slice`, `integrable_choquetExt_slice`.
- `THM:SUBMOD-UNCROSS3`, `EQ:MAIN1` (`main.tex` lines 732–745, 795–853): `lopsided_fubini`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Function Interval symmDiff

namespace Papers.arxiv_2504_18873

section UniformContinuity

/-- A setfunction `φ : Set J → ℝ` is uniformly continuous on `ℬ` with respect to `ψ : Set J → ℝ`
if for every `ε > 0` there exists `δ > 0` such that `ψ (S ∆ T) < δ` implies
`|φ S - φ T| < ε` for all `S, T ∈ ℬ`. -/
def IsUniformlyContinuousOnWrt {J : Type*} (ℬ : Set (Set J)) (φ ψ : Set J → ℝ) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃S T : Set J⦄, S ∈ ℬ → T ∈ ℬ → ψ (S ∆ T) < δ → |φ S - φ T| < ε

/-- Definitional characterization of `IsUniformlyContinuousOnWrt`. -/
theorem isUniformlyContinuousOnWrt_def {J : Type*} {ℬ : Set (Set J)} {φ ψ : Set J → ℝ} :
    IsUniformlyContinuousOnWrt ℬ φ ψ ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃S T : Set J⦄, S ∈ ℬ → T ∈ ℬ → ψ (S ∆ T) < δ → |φ S - φ T| < ε :=
  Iff.rfl

/-- Characterization of `IsUniformlyContinuousOnWrt` with explicit quantifiers. -/
@[simp, grind =]
theorem isUniformlyContinuousOnWrt_iff {J : Type*} {ℬ : Set (Set J)} {φ ψ : Set J → ℝ} :
    IsUniformlyContinuousOnWrt ℬ φ ψ ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ S ∈ ℬ, ∀ T ∈ ℬ, ψ (S ∆ T) < δ → |φ S - φ T| < ε :=
  ⟨fun h _ hε ↦ let ⟨δ, hδ, h'⟩ := h hε; ⟨δ, hδ, fun _ hS _ hT hlt ↦ h' hS hT hlt⟩,
   fun h _ hε ↦ let ⟨δ, hδ, h'⟩ := h _ hε; ⟨δ, hδ, fun _ _ hS hT hlt ↦ h' _ hS _ hT hlt⟩⟩

/-- Uniform continuity on a set-algebra `ℬ` wrt `ψ` is preserved by the complement-dual
`dualSetFn φ`, since `(J \ S) ∆ (J \ T) = S ∆ T`. -/
theorem IsUniformlyContinuousOnWrt.dualSetFn {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ ψ : Set J → ℝ}
    (hφ : IsUniformlyContinuousOnWrt ℬ φ ψ) :
    IsUniformlyContinuousOnWrt ℬ (Papers.arxiv_2504_18873.dualSetFn φ) ψ := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hφ hε
  refine ⟨δ, hδ, fun S T hS hT hlt ↦ ?_⟩
  have hSc : Set.univ \ S ∈ ℬ := Set.compl_eq_univ_sdiff S ▸ hℬ.compl_mem hS
  have hTc : Set.univ \ T ∈ ℬ := Set.compl_eq_univ_sdiff T ▸ hℬ.compl_mem hT
  have hsymm : (Set.univ \ S) ∆ (Set.univ \ T) = S ∆ T := by
    ext x
    simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_univ, true_and]
    tauto
  have hdiff :
      Papers.arxiv_2504_18873.dualSetFn φ S - Papers.arxiv_2504_18873.dualSetFn φ T =
        -(φ (Set.univ \ S) - φ (Set.univ \ T)) := by
    simp only [dualSetFn_apply]
    ring
  rw [hdiff, abs_neg]
  exact h hSc hTc (hsymm ▸ hlt)

private noncomputable def smallMeasSup {J : Type*} [MeasurableSpace J]
    (π : Measure J) (δ : ℝ) (R : Set J) : ℝ :=
  sSup {r : ℝ | ∃ B : Set J, MeasurableSet B ∧ B ⊆ R ∧ π.real B < δ ∧ r = π.real B}

private noncomputable def saksPick {J : Type*} [MeasurableSpace J]
    (π : Measure J) {δ : ℝ} (hδ : 0 < δ) (R : Set J) :
    {B : Set J // MeasurableSet B ∧ B ⊆ R ∧ π.real B < δ ∧
      smallMeasSup π δ R / 2 ≤ π.real B} := by
  classical
  have hne :
      {r : ℝ | ∃ B : Set J, MeasurableSet B ∧ B ⊆ R ∧ π.real B < δ ∧ r = π.real B}.Nonempty :=
    ⟨0, ∅, MeasurableSet.empty, Set.empty_subset R, by simpa using hδ, by simp⟩
  have hex : ∃ B : Set J, MeasurableSet B ∧ B ⊆ R ∧ π.real B < δ ∧
      smallMeasSup π δ R / 2 ≤ π.real B := by
    by_cases h : 0 < smallMeasSup π δ R
    · obtain ⟨_, ⟨B, hBm, hBR, hBδ, rfl⟩, hr⟩ :=
        exists_lt_of_lt_csSup hne (half_lt_self h)
      exact ⟨B, hBm, hBR, hBδ, hr.le⟩
    · have hle0 : smallMeasSup π δ R ≤ 0 := not_lt.1 h
      exact ⟨∅, MeasurableSet.empty, Set.empty_subset R, by simpa using hδ,
        by simp only [measureReal_empty]; linarith⟩
  exact ⟨hex.choose, hex.choose_spec⟩

private noncomputable def saksUnion {J : Type*} [MeasurableSpace J]
    (π : Measure J) {δ : ℝ} (hδ : 0 < δ) : ℕ → Set J
  | 0 => ∅
  | k + 1 => saksUnion π hδ k ∪ (saksPick π hδ (saksUnion π hδ k)ᶜ).1

private noncomputable def saksComp {J : Type*} [MeasurableSpace J]
    (π : Measure J) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) : Set J :=
  (saksPick π hδ (saksUnion π hδ k)ᶜ).1

private theorem saksComp_pairwise_disjoint {J : Type*} [MeasurableSpace J]
    (π : Measure J) {δ : ℝ} (hδ : 0 < δ) :
    Pairwise (Disjoint on saksComp π hδ) := by
  intro i j hij
  wlog hlt : i < j
  · exact (this π hδ hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
  have hmono : Monotone (saksUnion π hδ) :=
    monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left
  have hi_sub : saksComp π hδ i ⊆ saksUnion π hδ j :=
    Set.subset_union_right.trans (hmono (Nat.succ_le_of_lt hlt))
  exact Set.disjoint_left.2 fun _ hxi hxj ↦ (saksPick π hδ _).2.2.1 hxj (hi_sub hxi)

private theorem saksUnion_subset_iUnion {J : Type*} [MeasurableSpace J]
    (π : Measure J) {δ : ℝ} (hδ : 0 < δ) :
    ∀ k : ℕ, saksUnion π hδ k ⊆ ⋃ i : ℕ, saksComp π hδ i
  | 0 => Set.empty_subset _
  | k + 1 => Set.union_subset (saksUnion_subset_iUnion π hδ k) (Set.subset_iUnion (saksComp π hδ) k)

private theorem saksRest_small_eq_zero {J : Type*} [MeasurableSpace J]
    (π : Measure J) [IsFiniteMeasure π] {δ : ℝ} (hδ : 0 < δ)
    {B : Set J} (hBm : MeasurableSet B) (hBR : B ⊆ (⋃ i : ℕ, saksComp π hδ i)ᶜ)
    (hBδ : π.real B < δ) :
    π.real B = 0 := by
  have hlim_C : Tendsto (fun k : ℕ ↦ π.real (saksComp π hδ k)) atTop (𝓝 0) :=
    (summable_measure_toReal (fun k ↦ (saksPick π hδ _).2.1)
      (saksComp_pairwise_disjoint π hδ)).tendsto_atTop_zero
  have hle_sup : ∀ k : ℕ, π.real B ≤ smallMeasSup π δ (saksUnion π hδ k)ᶜ := fun k ↦
    le_csSup ⟨δ, by rintro _ ⟨_, _, _, hlt, rfl⟩; exact hlt.le⟩
      ⟨B, hBm, hBR.trans (Set.compl_subset_compl.2 (saksUnion_subset_iUnion π hδ k)), hBδ, rfl⟩
  have hsup_le : ∀ k : ℕ, smallMeasSup π δ (saksUnion π hδ k)ᶜ ≤ 2 * π.real (saksComp π hδ k) :=
    fun k ↦ by
      have hhalf : smallMeasSup π δ (saksUnion π hδ k)ᶜ / 2 ≤ π.real (saksComp π hδ k) :=
        (saksPick π hδ (saksUnion π hδ k)ᶜ).2.2.2.2
      linarith
  have hlim_2C : Tendsto (fun k : ℕ ↦ 2 * π.real (saksComp π hδ k)) atTop (𝓝 0) := by
    simpa using hlim_C.const_mul 2
  exact le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_2C fun k ↦ (hle_sup k).trans (hsup_le k))
    measureReal_nonneg

private theorem exists_maximal_saks_atoms {J : Type*} [MeasurableSpace J]
    (π : Measure J) [IsFiniteMeasure π] {δ : ℝ} (hδ : 0 < δ) (R : Set J) :
    ∃ (m : ℕ) (A : Fin m → Set J),
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ R) ∧ Pairwise (Disjoint on A) ∧
      (∀ i, δ ≤ π.real (A i)) ∧
      ∀ (m' : ℕ) (A' : Fin m' → Set J),
        (∀ i, MeasurableSet (A' i)) → (∀ i, A' i ⊆ R) → Pairwise (Disjoint on A') →
        (∀ i, δ ≤ π.real (A' i)) → m' ≤ m := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ A : Fin m → Set J,
    (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ R) ∧ Pairwise (Disjoint on A) ∧
    (∀ i, δ ≤ π.real (A i))
  have hbound : ∀ m : ℕ, P m → m ≤ Nat.floor (π.real Set.univ / δ) + 1 := by
    rintro m ⟨A, hAm, _, hAdisj, hAδ⟩
    have hmul : (m : ℝ) * δ ≤ π.real Set.univ := by
      have hsum_le : (m : ℝ) * δ ≤ ∑ i : Fin m, π.real (A i) := by
        calc (m : ℝ) * δ = ∑ _ : Fin m, δ := by simp
          _ ≤ ∑ i : Fin m, π.real (A i) := Finset.sum_le_sum fun i _ ↦ hAδ i
      have hmeasure_eq : (∑ i : Fin m, π.real (A i)) = π.real (⋃ i : Fin m, A i) := by
        simp only [Measure.real]
        rw [measure_iUnion hAdisj hAm, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      exact (hsum_le.trans hmeasure_eq.le).trans (measureReal_mono (Set.subset_univ _))
    have hlt : (m : ℝ) < (Nat.floor (π.real Set.univ / δ) + 1 : ℕ) := by
      push_cast
      exact ((le_div_iff₀ hδ).2 hmul).trans_lt (Nat.lt_floor_add_one _)
    exact_mod_cast hlt.le
  let N : ℕ := Nat.floor (π.real Set.univ / δ) + 1
  let S : Finset ℕ := (Finset.range (N + 1)).filter P
  have h0S : 0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos N), Fin.elim0,
    fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  let m : ℕ := S.max' ⟨0, h0S⟩
  obtain ⟨A, hAm, hAR, hAdisj, hAδ⟩ := (Finset.mem_filter.1 (S.max'_mem ⟨0, h0S⟩)).2
  refine ⟨m, A, hAm, hAR, hAdisj, hAδ, fun m' A' hA'm hA'R hA'disj hA'δ ↦ ?_⟩
  have hm'P : P m' := ⟨A', hA'm, hA'R, hA'disj, hA'δ⟩
  exact S.le_max' m' (Finset.mem_filter.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hbound m' hm'P)), hm'P⟩)

private theorem saks_atom_dichotomy {J : Type*} [MeasurableSpace J]
    (π : Measure J) {δ : ℝ} {R : Set J}
    (hsmall : ∀ B : Set J, MeasurableSet B → B ⊆ R → π.real B < δ → π.real B = 0)
    {m : ℕ} {A : Fin m → Set J} (hAm : ∀ i, MeasurableSet (A i)) (hAR : ∀ i, A i ⊆ R)
    (hAdisj : Pairwise (Disjoint on A)) (hAδ : ∀ i, δ ≤ π.real (A i))
    (hmax : ∀ (m' : ℕ) (A' : Fin m' → Set J),
      (∀ i, MeasurableSet (A' i)) → (∀ i, A' i ⊆ R) → Pairwise (Disjoint on A') →
      (∀ i, δ ≤ π.real (A' i)) → m' ≤ m)
    {S : Set J} (hSm : MeasurableSet S) (i : Fin m) :
    π.real (S ∩ A i) = 0 ∨ π.real (A i \ S) = 0 := by
  by_contra! hboth
  have h1 : δ ≤ π.real (S ∩ A i) := by
    by_contra! hlt
    exact hboth.1 (hsmall _ (hSm.inter (hAm i)) (Set.inter_subset_right.trans (hAR i)) hlt)
  have h2 : δ ≤ π.real (A i \ S) := by
    by_contra! hlt
    exact hboth.2 (hsmall _ ((hAm i).diff hSm) (Set.sdiff_subset.trans (hAR i)) hlt)
  let A' : Fin (m + 1) → Set J := Fin.snoc (Function.update A i (S ∩ A i)) (A i \ S)
  have hA'm : ∀ j, MeasurableSet (A' j) := fun j ↦ by
    induction j using Fin.lastCases with
    | last => dsimp [A']; rw [Fin.snoc_last]; exact (hAm i).diff hSm
    | cast k =>
      dsimp [A']; rw [Fin.snoc_castSucc]
      by_cases hki : k = i
      · subst hki; simpa using hSm.inter (hAm k)
      · simpa [hki] using hAm k
  have hA'R : ∀ j, A' j ⊆ R := fun j ↦ by
    induction j using Fin.lastCases with
    | last => dsimp [A']; rw [Fin.snoc_last]; exact Set.sdiff_subset.trans (hAR i)
    | cast k =>
      dsimp [A']; rw [Fin.snoc_castSucc]
      by_cases hki : k = i
      · subst hki; simpa using Set.inter_subset_right.trans (hAR k)
      · simpa [hki] using hAR k
  have hA'disj : Pairwise (Disjoint on A') := by
    intro j₁ j₂ hne
    induction j₁ using Fin.lastCases with
    | last =>
      induction j₂ using Fin.lastCases with
      | last => exact absurd rfl hne
      | cast k₂ =>
        change Disjoint (A' (Fin.last m)) (A' k₂.castSucc)
        dsimp [A']; rw [Fin.snoc_last, Fin.snoc_castSucc]
        by_cases hk2 : k₂ = i
        · subst hk2; simp only [Function.update_self]
          exact Set.disjoint_left.2 fun _ hx1 hx2 ↦ hx1.2 hx2.1
        · simp only [Function.update_of_ne hk2]
          exact (hAdisj (Ne.symm hk2)).mono_left Set.sdiff_subset
    | cast k₁ =>
      induction j₂ using Fin.lastCases with
      | last =>
        change Disjoint (A' k₁.castSucc) (A' (Fin.last m))
        dsimp [A']; rw [Fin.snoc_castSucc, Fin.snoc_last]
        by_cases hk1 : k₁ = i
        · subst hk1; simp only [Function.update_self]
          exact Set.disjoint_left.2 fun _ hx1 hx2 ↦ hx2.2 hx1.1
        · simp only [Function.update_of_ne hk1]
          exact (hAdisj hk1).mono_right Set.sdiff_subset
      | cast k₂ =>
        have hne' : k₁ ≠ k₂ := fun heq ↦ hne (by subst heq; rfl)
        change Disjoint (A' k₁.castSucc) (A' k₂.castSucc)
        dsimp [A']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        by_cases hk1 : k₁ = i <;> by_cases hk2 : k₂ = i
        · exact absurd (hk1.trans hk2.symm) hne'
        · subst hk1; simp only [Function.update_self, Function.update_of_ne hk2]
          exact (hAdisj hne').mono_left Set.inter_subset_right
        · subst hk2; simp only [Function.update_of_ne hk1, Function.update_self]
          exact (hAdisj hne').mono_right Set.inter_subset_right
        · simp only [Function.update_of_ne hk1, Function.update_of_ne hk2]; exact hAdisj hne'
  have hA'δ : ∀ j, δ ≤ π.real (A' j) := fun j ↦ by
    induction j using Fin.lastCases with
    | last => dsimp [A']; rw [Fin.snoc_last]; exact h2
    | cast k =>
      dsimp [A']; rw [Fin.snoc_castSucc]
      by_cases hki : k = i
      · subst hki; simpa using h1
      · simpa [hki] using hAδ k
  exact absurd (hmax (m + 1) A' hA'm hA'R hA'disj hA'δ) (by omega)

/-- Every setfunction on the measurable sets that is uniformly continuous with respect to a
finite measure `π` is uniformly bounded. -/
theorem IsUniformlyContinuousOnWrt.bdd_of_isFiniteMeasure {J : Type*} [MeasurableSpace J]
    (π : Measure J) [IsFiniteMeasure π] {φ : Set J → ℝ}
    (huc : IsUniformlyContinuousOnWrt {S : Set J | MeasurableSet S} φ (fun S ↦ π.real S)) :
    ∃ M : ℝ, ∀ S : Set J, MeasurableSet S → |φ S| ≤ M := by
  classical
  obtain ⟨δ, hδ, hstep⟩ := huc zero_lt_one
  let C : ℕ → Set J := saksComp π hδ
  have hCm : ∀ k, MeasurableSet (C k) := fun k ↦ (saksPick π hδ _).2.1
  have hCdisj : Pairwise (Disjoint on C) := saksComp_pairwise_disjoint π hδ
  have hCδ : ∀ k, π.real (C k) < δ := fun k ↦ (saksPick π hδ _).2.2.2.1
  have hlim_tail : Tendsto (π ∘ fun n ↦ ⋃ k ≥ n, C k) atTop (𝓝 0) :=
    tendsto_measure_biUnion_Ici_zero_of_pairwise_disjoint
      (fun k ↦ (hCm k).nullMeasurableSet) hCdisj
  have hlim_tail_real : Tendsto (fun n ↦ π.real (⋃ k ≥ n, C k)) atTop (𝓝 0) := by
    have hcont : Tendsto ENNReal.toReal (𝓝 (0 : ℝ≥0∞)) (𝓝 (0 : ℝ)) := by
      simpa using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto
    exact hcont.comp hlim_tail
  obtain ⟨K, hK⟩ := ((tendsto_order.1 hlim_tail_real).2 δ hδ).exists
  let R_inf : Set J := (⋃ k : ℕ, C k)ᶜ
  have hR_meas : MeasurableSet R_inf := (MeasurableSet.iUnion hCm).compl
  have hsmall : ∀ B : Set J, MeasurableSet B → B ⊆ R_inf → π.real B < δ → π.real B = 0 :=
    fun B hBm hBR hBδ ↦ saksRest_small_eq_zero π hδ hBm hBR hBδ
  obtain ⟨m, A, hAm, hAR, hAdisj, hAδ, hmax⟩ := exists_maximal_saks_atoms π hδ R_inf
  let Z : Set J := R_inf \ ⋃ i : Fin m, A i
  have hZm : MeasurableSet Z := hR_meas.diff (MeasurableSet.iUnion hAm)
  have hZ_lt : π.real Z < δ := by
    by_contra! hZδ
    let A' : Fin (m + 1) → Set J := Fin.snoc A Z
    have hA'm : ∀ j, MeasurableSet (A' j) := fun j ↦ by
      induction j using Fin.lastCases with
      | last => dsimp [A']; rw [Fin.snoc_last]; exact hZm
      | cast i => dsimp [A']; rw [Fin.snoc_castSucc]; exact hAm i
    have hA'R : ∀ j, A' j ⊆ R_inf := fun j ↦ by
      induction j using Fin.lastCases with
      | last => dsimp [A']; rw [Fin.snoc_last]; exact Set.sdiff_subset
      | cast i => dsimp [A']; rw [Fin.snoc_castSucc]; exact hAR i
    have hA'disj : Pairwise (Disjoint on A') := by
      intro j₁ j₂ hne
      induction j₁ using Fin.lastCases with
      | last =>
        induction j₂ using Fin.lastCases with
        | last => exact absurd rfl hne
        | cast i₂ =>
          change Disjoint (A' (Fin.last m)) (A' i₂.castSucc)
          dsimp [A']; rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact Set.disjoint_left.2 fun _ hxZ hxA ↦ hxZ.2 (Set.mem_iUnion.2 ⟨i₂, hxA⟩)
      | cast i₁ =>
        induction j₂ using Fin.lastCases with
        | last =>
          change Disjoint (A' i₁.castSucc) (A' (Fin.last m))
          dsimp [A']; rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact Set.disjoint_right.2 fun _ hxZ hxA ↦ hxZ.2 (Set.mem_iUnion.2 ⟨i₁, hxA⟩)
        | cast i₂ =>
          have hne' : i₁ ≠ i₂ := fun heq ↦ hne (by subst heq; rfl)
          change Disjoint (A' i₁.castSucc) (A' i₂.castSucc)
          dsimp [A']; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hAdisj hne'
    have hA'δ : ∀ j, δ ≤ π.real (A' j) := fun j ↦ by
      induction j using Fin.lastCases with
      | last => dsimp [A']; rw [Fin.snoc_last]; exact hZδ
      | cast i => dsimp [A']; rw [Fin.snoc_castSucc]; exact hAδ i
    have hle := hmax (m + 1) A' hA'm hA'R hA'disj hA'δ
    omega
  have hZ0 : π.real Z = 0 := hsmall Z hZm Set.sdiff_subset hZ_lt
  let M₀ : ℝ := ∑ I : Finset (Fin m), |φ (⋃ i ∈ I, A i)|
  refine ⟨M₀ + (K : ℝ) + 1, fun S hSm ↦ ?_⟩
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ δ ≤ π.real (S ∩ A i)
  let T₀ : Set J := ⋃ i ∈ I, A i
  have hT₀m : MeasurableSet T₀ :=
    MeasurableSet.biUnion (Finset.countable_toSet I) fun i _ ↦ hAm i
  have hT₀_le : |φ T₀| ≤ M₀ := Finset.single_le_sum
    (f := fun I' : Finset (Fin m) ↦ |φ (⋃ i ∈ I', A i)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ I)
  let T_seq : ℕ → Set J := fun k ↦ Nat.rec T₀ (fun j T ↦ T ∪ (S ∩ C j)) k
  have hT_seq_m : ∀ k, MeasurableSet (T_seq k) := fun k ↦ by
    induction k with
    | zero => exact hT₀m
    | succ k ih => exact ih.union (hSm.inter (hCm k))
  have hT_seq_eq : ∀ k, T_seq k = T₀ ∪ ⋃ j ∈ Finset.range k, (S ∩ C j) := fun k ↦ by
    induction k with
    | zero => simp [T_seq]
    | succ k ih =>
      change T_seq k ∪ (S ∩ C k) = _
      rw [ih, Finset.range_add_one]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, Finset.mem_range, exists_prop]
      constructor
      · rintro ((h | ⟨i, hi, hxi⟩) | hxk)
        · exact Or.inl h
        · exact Or.inr ⟨i, Or.inr hi, hxi⟩
        · exact Or.inr ⟨k, Or.inl rfl, hxk⟩
      · rintro (h | ⟨i, rfl | hi, hxi⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr hxi
        · exact Or.inl (Or.inr ⟨i, hi, hxi⟩)
  have hT_seq_bound : ∀ k, |φ (T_seq k) - φ T₀| ≤ k := fun k ↦ by
    induction k with
    | zero => simp [T_seq]
    | succ k ih =>
      have hsymm : (T_seq (k + 1)) ∆ (T_seq k) ⊆ C k := by
        intro x hx
        change x ∈ (T_seq k ∪ (S ∩ C k)) ∆ (T_seq k) at hx
        rcases hx with ⟨hx1 | hx2, hnot⟩ | ⟨hx1, hnot⟩
        · exact False.elim (hnot hx1)
        · exact hx2.2
        · exact False.elim (hnot (Or.inl hx1))
      have h1 : |φ (T_seq (k + 1)) - φ (T_seq k)| < 1 :=
        hstep (hT_seq_m (k + 1)) (hT_seq_m k) ((measureReal_mono hsymm).trans_lt (hCδ k))
      calc |φ (T_seq (k + 1)) - φ T₀|
          = |(φ (T_seq (k + 1)) - φ (T_seq k)) + (φ (T_seq k) - φ T₀)| := by ring_nf
        _ ≤ |φ (T_seq (k + 1)) - φ (T_seq k)| + |φ (T_seq k) - φ T₀| := abs_add_le _ _
        _ ≤ 1 + (k : ℝ) := add_le_add h1.le ih
        _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have hdiff_sub : (T_seq K) ∆ S ⊆
      (⋃ k ≥ K, C k) ∪ Z ∪ (⋃ i ∈ I, (A i \ S)) ∪ (⋃ i ∈ Iᶜ, (S ∩ A i)) := by
    intro x hx
    rw [hT_seq_eq K] at hx
    rcases hx with ⟨hxT₀ | hxC, hxS⟩ | ⟨hxS, hxnot⟩
    · simp only [T₀, Set.mem_iUnion, exists_prop] at hxT₀
      obtain ⟨i, hi, hxAi⟩ := hxT₀
      exact Or.inl (Or.inr (Set.mem_biUnion hi ⟨hxAi, hxS⟩))
    · simp only [Finset.mem_range, Set.mem_iUnion, exists_prop] at hxC
      obtain ⟨_, _, hxk⟩ := hxC
      exact False.elim (hxS hxk.1)
    · by_cases hxC : x ∈ ⋃ k : ℕ, C k
      · obtain ⟨k, hxk⟩ := Set.mem_iUnion.1 hxC
        by_cases hk : K ≤ k
        · exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion₂.2 ⟨k, hk, hxk⟩)))
        · exact False.elim (hxnot (Or.inr
            (Set.mem_biUnion (Finset.mem_range.2 (not_le.1 hk)) ⟨hxS, hxk⟩)))
      · by_cases hxA : x ∈ ⋃ i : Fin m, A i
        · obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hxA
          have hi_not : i ∉ I := fun hiI ↦ hxnot (Or.inl (Set.mem_biUnion hiI hxi))
          exact Or.inr (Set.mem_biUnion (Finset.mem_compl.2 hi_not) ⟨hxS, hxi⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hxC, hxA⟩))
  have hI_zero : ∀ i ∈ I, π (A i \ S) = 0 := fun i hiI ↦ by
    have hδ_le : δ ≤ π.real (S ∩ A i) := (Finset.mem_filter.1 hiI).2
    rcases saks_atom_dichotomy π hsmall hAm hAR hAdisj hAδ hmax hSm i with h0 | h0
    · linarith
    · exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
  have hIc_zero : ∀ i ∈ Iᶜ, π (S ∩ A i) = 0 := fun i hiIc ↦ by
    have hlt : π.real (S ∩ A i) < δ := by
      by_contra! hle
      exact (Finset.mem_compl.1 hiIc) (Finset.mem_filter.2 ⟨Finset.mem_univ i, hle⟩)
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1
      (hsmall _ (hSm.inter (hAm i)) (Set.inter_subset_right.trans (hAR i)) hlt)
  have hZ_zero : π Z = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hZ0
  have hmeas_symm : π ((T_seq K) ∆ S) ≤ π (⋃ k ≥ K, C k) := by
    calc π ((T_seq K) ∆ S)
        ≤ π ((⋃ k ≥ K, C k) ∪ Z ∪ (⋃ i ∈ I, (A i \ S)) ∪ (⋃ i ∈ Iᶜ, (S ∩ A i))) :=
          measure_mono hdiff_sub
      _ ≤ ((π (⋃ k ≥ K, C k) + π Z) + ∑ i ∈ I, π (A i \ S)) + ∑ i ∈ Iᶜ, π (S ∩ A i) := by
          refine (measure_union_le _ _).trans (add_le_add ?_ (measure_biUnion_finset_le Iᶜ _))
          refine (measure_union_le _ _).trans (add_le_add ?_ (measure_biUnion_finset_le I _))
          exact measure_union_le _ _
      _ = π (⋃ k ≥ K, C k) := by
          simp [hZ_zero, Finset.sum_eq_zero hI_zero, Finset.sum_eq_zero hIc_zero]
  have hreal_symm : π.real ((T_seq K) ∆ S) < δ :=
    (ENNReal.toReal_mono (measure_ne_top _ _) hmeas_symm).trans_lt hK
  have hfinal : |φ (T_seq K) - φ S| < 1 := hstep (hT_seq_m K) hSm hreal_symm
  calc |φ S| = |φ T₀ + (φ (T_seq K) - φ T₀) - (φ (T_seq K) - φ S)| := by ring_nf
    _ ≤ |φ T₀| + |φ (T_seq K) - φ T₀| + |φ (T_seq K) - φ S| := by
        calc |φ T₀ + (φ (T_seq K) - φ T₀) - (φ (T_seq K) - φ S)|
            ≤ |φ T₀ + (φ (T_seq K) - φ T₀)| + |φ (T_seq K) - φ S| := abs_sub _ _
          _ ≤ |φ T₀| + |φ (T_seq K) - φ T₀| + |φ (T_seq K) - φ S| := by gcongr; exact abs_add_le _ _
    _ ≤ M₀ + (K : ℝ) + 1 := by linarith [hT₀_le, hT_seq_bound K, hfinal.le]

/-- Every submodular setfunction on the measurable sets of a finite measure space that is
uniformly continuous with respect to `π.real` has bounded variation. -/
theorem hasBoundedVariationOn_of_isUniformlyContinuousOnWrt {J : Type*} [MeasurableSpace J]
    (π : Measure J) [IsFiniteMeasure π] {φ : Set J → ℝ}
    (hsub : IsSubmodularOn {S : Set J | MeasurableSet S} φ)
    (huc : IsUniformlyContinuousOnWrt {S : Set J | MeasurableSet S} φ (fun S ↦ π.real S)) :
    HasBoundedVariationOn {S : Set J | MeasurableSet S} φ :=
  hasBoundedVariationOn_of_isSubmodularOn MeasureTheory.isSetAlgebra_measurableSet
    (huc.bdd_of_isFiniteMeasure π) hsub

end UniformContinuity

section SliceAndMeasurability

/-- The `y ↦ F (x, y)` slice of a bounded measurable function `F : I × J → ℝ`, packaged in `Bd`
for the measurable σ-algebra on `J`. -/
noncomputable def sliceBd {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    {F : I × J → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ p, |F p| ≤ C) (x : I) :
    Bd (MeasureTheory.isSetAlgebra_measurableSet (α := J)) :=
  Bd.ofFunction MeasureTheory.isSetAlgebra_measurableSet (fun y ↦ F (x, y))
    ((isSetAlgebraMeasurable_measurableSet_iff _).2 (hF_meas.comp measurable_prodMk_left))
    (let ⟨C, hC⟩ := hF_bdd; ⟨C, fun y ↦ hC (x, y)⟩)

@[simp] theorem sliceBd_apply {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    {F : I × J → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ p, |F p| ≤ C)
    (x : I) (y : J) :
    sliceBd hF_meas hF_bdd x y = F (x, y) := by
  simp [sliceBd]

/-- The marginal average `y ↦ ∫ x, F (x, y) ∂lam` of a function `F : I × J → ℝ`. -/
noncomputable def avgFun {I J : Type*} [MeasurableSpace I]
    (lam : Measure I) (F : I × J → ℝ) (y : J) : ℝ :=
  ∫ x, F (x, y) ∂lam

/-- Definitional formula for `avgFun`. -/
theorem avgFun_def {I J : Type*} [MeasurableSpace I]
    (lam : Measure I) (F : I × J → ℝ) (y : J) :
    avgFun lam F y = ∫ x, F (x, y) ∂lam :=
  rfl

/-- The marginal average `avgFun lam F` of a jointly measurable function `F : I × J → ℝ` is
measurable on `J`. -/
theorem measurable_avgFun {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (lam : Measure I) [SFinite lam] {F : I × J → ℝ} (hF_meas : Measurable F) :
    Measurable (avgFun lam F) :=
  hF_meas.stronglyMeasurable.integral_prod_left'.measurable

/-- If `|F p| ≤ C` everywhere on `I × J`, then `|avgFun lam F y| ≤ C` for every `y : J`. -/
theorem abs_avgFun_le {I J : Type*} [MeasurableSpace I]
    (lam : Measure I) [IsProbabilityMeasure lam]
    {F : I × J → ℝ} {C : ℝ} (hF_bdd : ∀ p, |F p| ≤ C) (y : J) :
    |avgFun lam F y| ≤ C := by
  have hI : Nonempty I := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : lam Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty]
    exact absurd (h0 ▸ measure_univ (μ := lam)) zero_ne_one
  obtain ⟨x₀⟩ := hI
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hF_bdd (x₀, y))
  dsimp [avgFun]
  by_cases hint : Integrable (fun x ↦ F (x, y)) lam
  · calc |∫ x, F (x, y) ∂lam|
        ≤ ∫ x, |F (x, y)| ∂lam := abs_integral_le_integral_abs
      _ ≤ ∫ _, C ∂lam :=
          integral_mono hint.abs (integrable_const C) fun x ↦ hF_bdd (x, y)
      _ = C := by simp
  · rw [integral_undef hint, abs_zero]
    exact hC0

/-- The marginal average `avgFun lam F` packaged in `Bd` for the measurable σ-algebra on `J`. -/
noncomputable def avgFunBd {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (lam : Measure I) [IsProbabilityMeasure lam]
    {F : I × J → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ p, |F p| ≤ C) :
    Bd (MeasureTheory.isSetAlgebra_measurableSet (α := J)) :=
  Bd.ofFunction MeasureTheory.isSetAlgebra_measurableSet (avgFun lam F)
    ((isSetAlgebraMeasurable_measurableSet_iff _).2 (measurable_avgFun lam hF_meas))
    (let ⟨C, hC⟩ := hF_bdd; ⟨C, fun y ↦ abs_avgFun_le lam hC y⟩)

@[simp] theorem avgFunBd_apply {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (lam : Measure I) [IsProbabilityMeasure lam]
    {F : I × J → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ p, |F p| ≤ C) (y : J) :
    avgFunBd lam hF_meas hF_bdd y = avgFun lam F y := by
  simp [avgFunBd]

private def measurableRects (I J : Type*) [MeasurableSpace I] [MeasurableSpace J] :
    Set (Set (I × J)) :=
  Set.image2 (· ×ˢ ·) {s : Set I | MeasurableSet s} {t : Set J | MeasurableSet t}

private theorem isSetSemiring_measurableRects (I J : Type*)
    [MeasurableSpace I] [MeasurableSpace J] :
    IsSetSemiring (measurableRects I J) where
  empty_mem := ⟨∅, MeasurableSet.empty, ∅, MeasurableSet.empty, Set.empty_prod⟩
  inter_mem := by
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ ∩ B₂, hB₁.inter hB₂, Set.prod_inter_prod.symm⟩
  sdiff_eq_sUnion' := by
    classical
    rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩
    let R₁ : Set (I × J) := (A₁ \ A₂) ×ˢ B₁
    let R₂ : Set (I × J) := (A₁ ∩ A₂) ×ˢ (B₁ \ B₂)
    refine ⟨{R₁, R₂}, ?_, ?_, ?_⟩
    · intro R hR
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hR
      rcases hR with rfl | rfl
      · exact ⟨A₁ \ A₂, hA₁.diff hA₂, B₁, hB₁, rfl⟩
      · exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ \ B₂, hB₁.diff hB₂, rfl⟩
    · have hdisj : Disjoint R₁ R₂ :=
        Set.disjoint_left.2 fun ⟨x, y⟩ h1 h2 ↦ h1.1.2 h2.1.2
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl huv
    · ext ⟨x, y⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert, Set.sUnion_singleton,
        Set.mem_sdiff, Set.mem_prod, Set.mem_union, R₁, R₂, Set.mem_inter_iff]
      tauto

private def rectAtom {I : Type*} {m : ℕ} (A : Fin m → Set I) (v : Fin m → Bool) : Set I :=
  ⋂ k : Fin m, if v k then A k else (A k)ᶜ

private theorem measurable_setFn_slice_of_finiteUnion_rects {I J : Type*}
    [MeasurableSpace I] (φ : Set J → ℝ) {m : ℕ}
    {A : Fin m → Set I} {B : Fin m → Set J}
    (hAm : ∀ k, MeasurableSet (A k)) :
    Measurable (fun x : I ↦ φ (Prod.mk x ⁻¹' (⋃ k : Fin m, A k ×ˢ B k))) := by
  classical
  have hAtom_m : ∀ v : Fin m → Bool, MeasurableSet (rectAtom A v) := fun v ↦
    MeasurableSet.iInter fun k ↦ by cases v k <;> simp [hAm k, (hAm k).compl]
  have hAtom_disj : ∀ {v w : Fin m → Bool}, v ≠ w → Disjoint (rectAtom A v) (rectAtom A w) := by
    intro v w hne
    obtain ⟨k, hk⟩ : ∃ k : Fin m, v k ≠ w k := by by_contra! h; exact hne (funext h)
    refine Set.disjoint_left.2 fun x hxv hxw ↦ ?_
    have hxk1 := Set.mem_iInter.1 hxv k
    have hxk2 := Set.mem_iInter.1 hxw k
    cases hv : v k <;> cases hw : w k
    · exact hk (hv.trans hw.symm)
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at hxk1
      simp only [hw, ↓reduceIte] at hxk2; exact hxk1 hxk2
    · simp only [hv, ↓reduceIte] at hxk1
      simp only [hw, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at hxk2; exact hxk2 hxk1
    · exact hk (hv.trans hw.symm)
  let Bv : (Fin m → Bool) → Set J := fun v ↦ ⋃ k ∈ Finset.univ.filter (fun k ↦ v k = true), B k
  have hslice_eq : ∀ {x : I} {v : Fin m → Bool}, x ∈ rectAtom A v →
      Prod.mk x ⁻¹' (⋃ k : Fin m, A k ×ˢ B k) = Bv v := by
    intro x v hxv; ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Bv, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨k, hxk, hyk⟩
      have hvk := Set.mem_iInter.1 hxv k
      cases hbool : v k
      · simp only [hbool, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at hvk
        exact False.elim (hvk hxk)
      · exact ⟨k, hbool, hyk⟩
    · rintro ⟨k, hvk, hyk⟩
      have hk_mem := Set.mem_iInter.1 hxv k
      simp only [hvk, ↓reduceIte] at hk_mem; exact ⟨k, hk_mem, hyk⟩
  have hfun_eq : (fun x : I ↦ φ (Prod.mk x ⁻¹' (⋃ k : Fin m, A k ×ˢ B k))) =
      fun x : I ↦ ∑ v : Fin m → Bool, (rectAtom A v).indicator (fun _ ↦ φ (Bv v)) x := by
    ext x
    let vx : Fin m → Bool := fun k ↦ decide (x ∈ A k)
    have hx_mem : x ∈ rectAtom A vx :=
      Set.mem_iInter.2 fun k ↦ by by_cases hxk : x ∈ A k <;> simp [vx, hxk]
    rw [Finset.sum_eq_single vx]
    · rw [Set.indicator_of_mem hx_mem, hslice_eq hx_mem]
    · exact fun v _ hne ↦ Set.indicator_of_notMem
        (fun hvx ↦ (hAtom_disj hne).notMem_of_mem_left hvx hx_mem) _
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ vx))
  rw [hfun_eq]
  exact Finset.measurable_sum _ fun v _ ↦ measurable_const.indicator (hAtom_m v)

private theorem measurable_setFn_slice_of_mem_supClosure {I J : Type*}
    [MeasurableSpace I] [MeasurableSpace J] (φ : Set J → ℝ) {W : Set (I × J)}
    (hW : W ∈ supClosure (measurableRects I J)) :
    Measurable (fun x : I ↦ φ (Prod.mk x ⁻¹' W)) := by
  classical
  rcases hW with ⟨t, ht, htC, rfl⟩
  let m : ℕ := t.card
  let R : Fin m → Set (I × J) := fun k ↦ (t.equivFin.symm k : Set (I × J))
  have hR_mem : ∀ k, R k ∈ measurableRects I J := fun k ↦ htC (t.equivFin.symm k).2
  choose A hAm B _ hAB using hR_mem
  have hW_eq : t.sup' ht id = ⋃ k : Fin m, A k ×ˢ B k := by
    ext p
    rw [Finset.sup'_eq_sup, Finset.sup_id_set_eq_sUnion]
    simp only [Set.mem_sUnion, Finset.mem_coe, Set.mem_iUnion]
    constructor
    · rintro ⟨r, hr, hpr⟩
      refine ⟨t.equivFin ⟨r, hr⟩, ?_⟩
      change p ∈ (fun x₁ x₂ ↦ x₁ ×ˢ x₂) (A (t.equivFin ⟨r, hr⟩)) (B (t.equivFin ⟨r, hr⟩))
      rw [hAB (t.equivFin ⟨r, hr⟩)]
      simpa [R] using hpr
    · rintro ⟨k, hpk⟩
      refine ⟨R k, (t.equivFin.symm k).2, ?_⟩
      rw [← hAB k]
      exact hpk
  rw [hW_eq]
  exact measurable_setFn_slice_of_finiteUnion_rects φ hAm

private theorem aestronglyMeasurable_setFn_slice {I J : Type*} [MeasurableSpace I]
    [MeasurableSpace J] (lam : Measure I) [IsFiniteMeasure lam]
    (π : Measure J) [IsFiniteMeasure π] {φ : Set J → ℝ}
    (huc : IsUniformlyContinuousOnWrt {S : Set J | MeasurableSet S} φ (fun S ↦ π.real S))
    {U : Set (I × J)} (hU : MeasurableSet U) :
    AEStronglyMeasurable (fun x : I ↦ φ (Prod.mk x ⁻¹' U)) lam := by
  have hSpan : ∃ D : Set (Set (I × J)), D.Countable ∧ D ⊆ measurableRects I J ∧
      (lam.prod π) (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ ×ˢ Set.univ}, Set.countable_singleton _, ?_, ?_⟩
    · simp only [Set.singleton_subset_iff]
      exact ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, rfl⟩
    · simp
  have happrox : ∀ n : ℕ, ∃ W ∈ supClosure (measurableRects I J),
      (lam.prod π) (W ∆ U) < (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦
    exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring (isSetSemiring_measurableRects I J)
      hSpan generateFrom_prod.symm hU (ENNReal.pow_pos (by norm_num) n)
  choose W hW_sup hW_lt using happrox
  have hW_meas : ∀ n : ℕ, MeasurableSet (W n) := fun n ↦ by
    rw [← generateFrom_prod]
    exact measurableSet_generateFrom_of_mem_supClosure (hW_sup n)
  have hg_meas : ∀ n : ℕ, Measurable (fun x : I ↦ π (Prod.mk x ⁻¹' (W n ∆ U))) := fun n ↦
    measurable_measure_prodMk_left ((hW_meas n).symmDiff hU)
  have hsum_top : ∫⁻ x, (∑' n : ℕ, π (Prod.mk x ⁻¹' (W n ∆ U))) ∂lam < ⊤ := by
    rw [lintegral_tsum (fun n ↦ (hg_meas n).aemeasurable)]
    have hprod_eq : ∀ n : ℕ,
        ∫⁻ x, π (Prod.mk x ⁻¹' (W n ∆ U)) ∂lam = (lam.prod π) (W n ∆ U) := fun n ↦
      (Measure.prod_apply ((hW_meas n).symmDiff hU)).symm
    simp_rw [hprod_eq]
    calc ∑' n : ℕ, (lam.prod π) (W n ∆ U)
        ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := by gcongr with n; exact (hW_lt n).le
      _ = 2 := ENNReal.tsum_geometric_two
      _ < ⊤ := by norm_num
  have hae_lt : ∀ᵐ x ∂lam, (∑' n : ℕ, π (Prod.mk x ⁻¹' (W n ∆ U))) < ⊤ :=
    ae_lt_top (Measurable.tsum hg_meas) hsum_top.ne
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (fun n ↦ (measurable_setFn_slice_of_mem_supClosure φ (hW_sup n)).aestronglyMeasurable) ?_
  filter_upwards [hae_lt] with x hx_lt
  have hsumm : Summable fun n : ℕ ↦ π.real (Prod.mk x ⁻¹' (W n ∆ U)) :=
    ENNReal.summable_toReal hx_lt.ne
  have hlim_symm : Tendsto (fun n : ℕ ↦ π.real ((Prod.mk x ⁻¹' W n) ∆ (Prod.mk x ⁻¹' U)))
      atTop (𝓝 0) := by
    simpa [Set.preimage_symmDiff] using hsumm.tendsto_atTop_zero
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hstep⟩ := huc hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim_symm) δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist : π.real ((Prod.mk x ⁻¹' W n) ∆ (Prod.mk x ⁻¹' U)) < δ := by
    have h0 := hN n hn
    simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using h0
  rw [Real.dist_eq]
  exact hstep (measurable_prodMk_left (hW_meas n)) (measurable_prodMk_left hU) hdist

private theorem aestronglyMeasurable_choquetExt_slice_nonneg {I J : Type*} [MeasurableSpace I]
    [MeasurableSpace J] (lam : Measure I) [IsFiniteMeasure lam]
    (π : Measure J) [IsFiniteMeasure π] {φ : Set J → ℝ}
    (hsub : IsSubmodularOn {S : Set J | MeasurableSet S} φ) (hφ0 : φ ∅ = 0)
    (huc : IsUniformlyContinuousOnWrt {S : Set J | MeasurableSet S} φ (fun S ↦ π.real S))
    {F : I × J → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ p, |F p| ≤ C)
    (hF_nn : ∀ p, 0 ≤ F p) :
    let hℬ := MeasureTheory.isSetAlgebra_measurableSet (α := J)
    AEStronglyMeasurable (fun x : I ↦ choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)) lam := by
  intro hℬ
  have hbv : HasBoundedVariationOn {S : Set J | MeasurableSet S} φ :=
    hasBoundedVariationOn_of_isUniformlyContinuousOnWrt π hsub huc
  let hℬ_prod := MeasureTheory.isSetAlgebra_measurableSet (α := I × J)
  let F_bd : Bd hℬ_prod := Bd.ofFunction hℬ_prod F
    ((isSetAlgebraMeasurable_measurableSet_iff F).2 hF_meas) hF_bdd
  have hF_bd_nn : F_bd ∈ bdNonneg hℬ_prod := (mem_bdNonneg hℬ_prod F_bd).2 fun p ↦ by
    simpa [F_bd] using hF_nn p
  have happrox : ∀ k : ℕ, ∃ (N M : ℕ) (C : Fin M → Set (I × J))
      (hC : ∀ j, C j ∈ {S : Set (I × J) | MeasurableSet S}),
      0 < N ∧ Antitone C ∧
      ‖((N : ℝ)⁻¹ • ∑ j : Fin M, Bd.indicator hℬ_prod (C j) (hC j)) - F_bd‖ ≤
        ((k : ℝ) + 1)⁻¹ :=
    fun k ↦ F_bd.exists_nested_indicator_approx hF_bd_nn (inv_pos.2 (Nat.cast_add_one_pos k))
  choose N M C hC hN hanti hnorm using happrox
  let G : ℕ → I → ℝ := fun k x ↦ (N k : ℝ)⁻¹ * ∑ j : Fin (M k), φ (Prod.mk x ⁻¹' C k j)
  have hG_meas : ∀ k : ℕ, AEStronglyMeasurable (G k) lam := fun k ↦ by
    have heq : G k =
        fun x : I ↦ (N k : ℝ)⁻¹ * (∑ j : Fin (M k), fun x' : I ↦ φ (Prod.mk x' ⁻¹' C k j)) x := by
      ext x; simp [G]
    rw [heq]
    exact (Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
      aestronglyMeasurable_setFn_slice lam π huc (hC k j)).const_mul (N k : ℝ)⁻¹
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop) hG_meas (Eventually.of_forall fun x ↦ ?_)
  have hlim_err : Tendsto (fun k : ℕ ↦ totalVariation {S : Set J | MeasurableSet S} φ *
      ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.mul hinv
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim_err
  let s_k : Bd hℬ := (N k : ℝ)⁻¹ • ∑ j : Fin (M k),
    Bd.indicator hℬ (Prod.mk x ⁻¹' C k j) (measurable_prodMk_left (hC k j))
  have hs_val : choquetExt hℬ φ s_k = G k x := by
    have hN_pos : (0 : ℝ) < (N k : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (hN k))
    have hchain : ∀ i j : Fin (M k),
        Prod.mk x ⁻¹' C k i ⊆ Prod.mk x ⁻¹' C k j ∨
        Prod.mk x ⁻¹' C k j ⊆ Prod.mk x ⁻¹' C k i := fun i j ↦ by
      rcases le_total i j with hij | hij
      · exact Or.inr (Set.preimage_mono (hanti k hij))
      · exact Or.inl (Set.preimage_mono (hanti k hij))
    have hsum_one :
        (∑ j : Fin (M k), Bd.indicator hℬ (Prod.mk x ⁻¹' C k j) (measurable_prodMk_left (hC k j))) =
        ∑ j : Fin (M k), ((1 : ℕ) : ℝ) •
          Bd.indicator hℬ (Prod.mk x ⁻¹' C k j) (measurable_prodMk_left (hC k j)) :=
      Finset.sum_congr rfl fun j _ ↦ by simp
    dsimp [s_k, G]
    rw [choquetExt_smul_fun_pos hℬ hbv hN_pos, hsum_one,
      choquetExt_sum_indicator_eq_of_chain hℬ hbv hφ0
        (fun j ↦ measurable_prodMk_left (hC k j)) hchain (fun _ ↦ 1)]
    simp
  have hs_norm : ‖s_k - sliceBd hF_meas hF_bdd x‖ ≤ ((k : ℝ) + 1)⁻¹ := by
    refine (Bd.norm_le (inv_pos.2 (Nat.cast_add_one_pos k)).le).2 fun y ↦ ?_
    have hpt := (Bd.abs_apply_le_norm
      (((N k : ℝ)⁻¹ • ∑ j : Fin (M k), Bd.indicator hℬ_prod (C k j) (hC k j)) - F_bd)
      (x, y)).trans (hnorm k)
    have hind : ∀ j : Fin (M k),
        (Prod.mk x ⁻¹' C k j).indicator (1 : J → ℝ) y =
        (C k j).indicator (1 : I × J → ℝ) (x, y) := fun j ↦ by
      by_cases h : (x, y) ∈ C k j <;> simp [h]
    simpa [s_k, F_bd, hind] using hpt
  calc ‖G k x - choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)‖
      = |choquetExt hℬ φ s_k - choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)| := by
        rw [hs_val, Real.norm_eq_abs]
    _ ≤ totalVariation {S : Set J | MeasurableSet S} φ * ‖s_k - sliceBd hF_meas hF_bdd x‖ :=
        abs_choquetExt_sub_le_totalVariation hℬ hbv s_k (sliceBd hF_meas hF_bdd x)
    _ ≤ totalVariation {S : Set J | MeasurableSet S} φ * ((k : ℝ) + 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hs_norm (totalVariation_nonneg _ _)

/-- Strong a.e. measurability of slice Choquet integrals: for a bounded jointly measurable kernel
`F` and a submodular setfunction `φ` with `φ ∅ = 0` that is uniformly continuous wrt `π.real`, the
slice Choquet integral `x ↦ choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)` is `lam`-a.e. strongly
measurable. -/
theorem aestronglyMeasurable_choquetExt_slice {I J : Type*} [MeasurableSpace I]
    [MeasurableSpace J] (lam : Measure I) [IsFiniteMeasure lam]
    (π : Measure J) [IsFiniteMeasure π] {φ : Set J → ℝ}
    (hsub : IsSubmodularOn {S : Set J | MeasurableSet S} φ) (hφ0 : φ ∅ = 0)
    (huc : IsUniformlyContinuousOnWrt {S : Set J | MeasurableSet S} φ (fun S ↦ π.real S))
    {F : I × J → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ p, |F p| ≤ C) :
    let hℬ := MeasureTheory.isSetAlgebra_measurableSet (α := J)
    AEStronglyMeasurable (fun x : I ↦ choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)) lam := by
  intro hℬ
  have hbv : HasBoundedVariationOn {S : Set J | MeasurableSet S} φ :=
    hasBoundedVariationOn_of_isUniformlyContinuousOnWrt π hsub huc
  have ⟨C₀, hC₀⟩ := hF_bdd
  let c : ℝ := Max.max C₀ 0
  have hc0 : 0 ≤ c := le_max_right C₀ 0
  let F' : I × J → ℝ := fun p ↦ F p + c
  have hF'_meas : Measurable F' := hF_meas.add measurable_const
  have hF'_bdd : ∃ C : ℝ, ∀ p, |F' p| ≤ C := ⟨2 * c, fun p ↦ by
    have hp := (hC₀ p).trans (le_max_left C₀ 0)
    calc |F p + c| ≤ |F p| + |c| := abs_add_le _ _
      _ = |F p| + c := by rw [abs_of_nonneg hc0]
      _ ≤ 2 * c := by linarith⟩
  have hF'_nn : ∀ p, 0 ≤ F' p := fun p ↦ by
    have hp := (abs_le.1 ((hC₀ p).trans (le_max_left C₀ 0))).1
    dsimp [F']
    linarith
  have haesm' := aestronglyMeasurable_choquetExt_slice_nonneg lam π hsub hφ0 huc
    hF'_meas hF'_bdd hF'_nn
  have heq : (fun x : I ↦ choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)) =
      fun x : I ↦ choquetExt hℬ φ (sliceBd hF'_meas hF'_bdd x) - c * φ Set.univ := by
    ext x
    have hslice : sliceBd hF'_meas hF'_bdd x = sliceBd hF_meas hF_bdd x + Bd.const hℬ c := by
      ext y; simp [sliceBd_apply, F']
    rw [hslice, choquetExt_add_const hℬ hbv hφ0]
    ring
  rw [heq]
  exact haesm'.sub aestronglyMeasurable_const

/-- Null-measurability of slice Choquet integrals: the slice Choquet integral
`x ↦ choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)` is measurable with respect to the
`lam`-completion (i.e., `NullMeasurable _ lam`). -/
theorem nullMeasurable_choquetExt_slice {I J : Type*} [MeasurableSpace I]
    [MeasurableSpace J] (lam : Measure I) [IsFiniteMeasure lam]
    (π : Measure J) [IsFiniteMeasure π] {φ : Set J → ℝ}
    (hsub : IsSubmodularOn {S : Set J | MeasurableSet S} φ) (hφ0 : φ ∅ = 0)
    (huc : IsUniformlyContinuousOnWrt {S : Set J | MeasurableSet S} φ (fun S ↦ π.real S))
    {F : I × J → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ p, |F p| ≤ C) :
    let hℬ := MeasureTheory.isSetAlgebra_measurableSet (α := J)
    NullMeasurable (fun x : I ↦ choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)) lam :=
  (aestronglyMeasurable_choquetExt_slice lam π hsub hφ0 huc hF_meas
    hF_bdd).aemeasurable.nullMeasurable

/-- Integrability of slice Choquet integrals: the slice Choquet integral
`x ↦ choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)` is `lam`-integrable. -/
theorem integrable_choquetExt_slice {I J : Type*} [MeasurableSpace I]
    [MeasurableSpace J] (lam : Measure I) [IsFiniteMeasure lam]
    (π : Measure J) [IsFiniteMeasure π] {φ : Set J → ℝ}
    (hsub : IsSubmodularOn {S : Set J | MeasurableSet S} φ) (hφ0 : φ ∅ = 0)
    (huc : IsUniformlyContinuousOnWrt {S : Set J | MeasurableSet S} φ (fun S ↦ π.real S))
    {F : I × J → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ p, |F p| ≤ C) :
    let hℬ := MeasureTheory.isSetAlgebra_measurableSet (α := J)
    Integrable (fun x : I ↦ choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)) lam := by
  intro hℬ
  have hbv : HasBoundedVariationOn {S : Set J | MeasurableSet S} φ :=
    hasBoundedVariationOn_of_isUniformlyContinuousOnWrt π hsub huc
  have ⟨C₀, hC₀⟩ := hF_bdd
  let c : ℝ := Max.max C₀ 0
  have hc0 : 0 ≤ c := le_max_right C₀ 0
  refine Integrable.of_bound
    (aestronglyMeasurable_choquetExt_slice lam π hsub hφ0 huc hF_meas hF_bdd)
    (totalVariation {S : Set J | MeasurableSet S} φ * c) (Eventually.of_forall fun x ↦ ?_)
  have hnorm : ‖sliceBd hF_meas hF_bdd x‖ ≤ c :=
    (Bd.norm_le hc0).2 fun y ↦ by
      rw [sliceBd_apply]
      exact (hC₀ (x, y)).trans (le_max_left C₀ 0)
  have hlip := abs_choquetExt_sub_le_totalVariation hℬ hbv (sliceBd hF_meas hF_bdd x) 0
  rw [choquetExt_zero, sub_zero, sub_zero] at hlip
  rw [Real.norm_eq_abs]
  exact hlip.trans (mul_le_mul_of_nonneg_left hnorm (totalVariation_nonneg _ _))

end SliceAndMeasurability

section LopsidedFubiniTheorem

private theorem exists_empirical_seq_tendsto {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (lam : Measure I) [IsProbabilityMeasure lam]
    (π : Measure J) [IsProbabilityMeasure π]
    {φ : Set J → ℝ}
    (hsub : IsSubmodularOn {S : Set J | MeasurableSet S} φ)
    (hφ0 : φ ∅ = 0)
    (huc : IsUniformlyContinuousOnWrt {S : Set J | MeasurableSet S} φ (fun S ↦ π.real S))
    {F : I × J → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ p, |F p| ≤ C) :
    let hℬ := MeasureTheory.isSetAlgebra_measurableSet (α := J)
    ∃ ω : ℕ → I,
      (∀ᵐ y ∂π, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, F (ω i, y))
        atTop (𝓝 (avgFun lam F y))) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          choquetExt hℬ φ (sliceBd hF_meas hF_bdd (ω i)))
        atTop (𝓝 (∫ x : I, choquetExt hℬ φ (sliceBd hF_meas hF_bdd x) ∂lam)) := by
  intro hℬ
  let lamPow : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ lam
  let XX : Set ((ℕ → I) × J) := {p |
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, F (p.1 i, p.2))
      atTop (𝓝 (avgFun lam F p.2))}
  have hXX_meas : MeasurableSet XX := by
    refine MeasureTheory.measurableSet_tendsto_fun (fun n ↦ ?_) ?_
    · refine (Finset.measurable_sum (Finset.range n) fun i _ ↦ ?_).const_smul (n : ℝ)⁻¹
      exact hF_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)
    · exact (measurable_avgFun lam hF_meas).comp measurable_snd
  have ⟨C₀, hC₀⟩ := hF_bdd
  have h_ae_y : ∀ y : J, ∀ᵐ ω ∂lamPow, (ω, y) ∈ XX := fun y ↦ by
    have hf_meas : Measurable (fun x : I ↦ F (x, y)) := hF_meas.comp measurable_prodMk_right
    have hf_int : Integrable (fun x : I ↦ F (x, y)) lam :=
      Integrable.of_bound hf_meas.aestronglyMeasurable C₀
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC₀ (x, y))
    simpa [XX, avgFun] using TauCeti.Probability.strong_law_ae_infinitePi lam hf_int
  have h_ae_prod : ∀ᵐ ω ∂lamPow, ∀ᵐ y ∂π, (ω, y) ∈ XX :=
    (Measure.ae_ae_comm (μ := lamPow) (ν := π) hXX_meas).2 (Eventually.of_forall h_ae_y)
  have h_slice_int :
      Integrable (fun x : I ↦ choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)) lam :=
    integrable_choquetExt_slice lam π hsub hφ0 huc hF_meas hF_bdd
  have h_ae_slice : ∀ᵐ ω ∂lamPow,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
          choquetExt hℬ φ (sliceBd hF_meas hF_bdd (ω i)))
        atTop (𝓝 (∫ x : I, choquetExt hℬ φ (sliceBd hF_meas hF_bdd x) ∂lam)) :=
    TauCeti.Probability.strong_law_ae_infinitePi lam h_slice_int
  exact (h_ae_prod.and h_ae_slice).exists

private theorem tendsto_choquetExt_sub_zero {J : Type*} [MeasurableSpace J]
    (π : Measure J) [IsProbabilityMeasure π] {φ : Set J → ℝ}
    (hbdd_φ : ∃ M : ℝ, ∀ S : Set J, MeasurableSet S → |φ S| ≤ M)
    (hbv : HasBoundedVariationOn {S : Set J | MeasurableSet S} φ)
    (hφ0 : φ ∅ = 0)
    (huc : IsUniformlyContinuousOnWrt {S : Set J | MeasurableSet S} φ (fun S ↦ π.real S))
    {K : ℝ} (hK : 0 ≤ K)
    {h : ℕ → Bd (MeasureTheory.isSetAlgebra_measurableSet (α := J))}
    (hh_norm : ∀ n, ‖h n‖ ≤ K)
    (hh_lim : ∀ᵐ y ∂π, Tendsto (fun n : ℕ ↦ h n y) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ choquetExt (MeasureTheory.isSetAlgebra_measurableSet (α := J)) φ (h n))
      atTop (𝓝 0) := by
  let hℬ := MeasureTheory.isSetAlgebra_measurableSet (α := J)
  obtain ⟨M, hM⟩ := hbdd_φ
  let M₀ : ℝ := Max.max M 0
  have hM₀ : ∀ S : Set J, MeasurableSet S → |φ S| ≤ M₀ :=
    fun S hS ↦ (hM S hS).trans (le_max_left M 0)
  have hh_meas : ∀ n : ℕ, Measurable (h n : J → ℝ) := fun n ↦
    (isSetAlgebraMeasurable_measurableSet_iff (h n : J → ℝ)).1 (h n).measurable
  have hpre_meas : ∀ (n : ℕ) (t : ℝ), MeasurableSet {y : J | t ≤ h n y} := fun n t ↦
    measurableSet_Ici.preimage (hh_meas n)
  have hg_int_seg : ∀ (n : ℕ) (a b : ℝ),
      IntervalIntegrable (fun t ↦ φ {y : J | t ≤ h n y}) volume a b := fun n a b ↦ by
    have hμ := isMonotoneOn_posVarPart hℬ hbv
    have hν := isMonotoneOn_negVarPart hℬ hbv
    have hanti_μ : Antitone fun t ↦ posVarPart {S : Set J | MeasurableSet S} φ {y | t ≤ h n y} :=
      fun _ _ hst ↦ hμ (hpre_meas n _) (hpre_meas n _) fun _ hy ↦ hst.trans hy
    have hanti_ν : Antitone fun t ↦ negVarPart {S : Set J | MeasurableSet S} φ {y | t ≤ h n y} :=
      fun _ _ hst ↦ hν (hpre_meas n _) (hpre_meas n _) fun _ hy ↦ hst.trans hy
    have heq : (fun t ↦ φ {y : J | t ≤ h n y}) =
        (fun t ↦ posVarPart {S : Set J | MeasurableSet S} φ {y | t ≤ h n y}) -
        (fun t ↦ negVarPart {S : Set J | MeasurableSet S} φ {y | t ≤ h n y}) := by
      ext t
      exact (posVarPart_sub_negVarPart hℬ hbv hφ0 (hpre_meas n t)).symm
    rw [heq]
    exact hanti_μ.intervalIntegrable.sub hanti_ν.intervalIntegrable
  have h_eq : ∀ n : ℕ, choquetExt hℬ φ (h n) =
      ((∫ t in (-K)..0, φ {y : J | t ≤ h n y}) +
        ∫ t in (0)..K, φ {y : J | t ≤ h n y}) - K * φ Set.univ := fun n ↦ by
    rw [choquetExt_eq_intervalIntegral_measurable hbv hφ0 (h n) (hh_norm n),
      ← intervalIntegral.integral_add_adjacent_intervals (hg_int_seg n (-K) 0) (hg_int_seg n 0 K)]
  have h_pos_t : ∀ t : ℝ, 0 < t →
      Tendsto (fun n : ℕ ↦ φ {y : J | t ≤ h n y}) atTop (𝓝 0) := by
    intro t ht
    have hpi_lim : Tendsto (fun n : ℕ ↦ π.real {y : J | t ≤ h n y}) atTop (𝓝 0) := by
      have hind_eq : ∀ n : ℕ, π.real {y : J | t ≤ h n y} =
          ∫ y : J, ({y : J | t ≤ h n y}).indicator (1 : J → ℝ) y ∂π := fun n ↦
        (integral_indicator_one (hpre_meas n t)).symm
      simp_rw [hind_eq]
      have hconv_zero : ∫ _ : J, (0 : ℝ) ∂π = 0 := by simp
      rw [← hconv_zero]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (measurable_const.indicator (hpre_meas n t)).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ Eventually.of_forall fun y ↦ ?_) ?_
      · by_cases hy : t ≤ h n y <;> simp [hy]
      · filter_upwards [hh_lim] with y hy
        rw [tendsto_atTop']
        intro s hs
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hy) t ht
        refine ⟨N, fun n hn ↦ ?_⟩
        have hlt : h n y < t := by
          have := (abs_lt.1 (by simpa [Real.dist_eq] using hN n hn)).2
          linarith
        simpa [not_le.2 hlt] using mem_of_mem_nhds hs
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hstep⟩ := huc hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hpi_lim) δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsymm_eq : ({y : J | t ≤ h n y} ∆ ∅) = {y : J | t ≤ h n y} := by
      ext y
      simp only [Set.mem_symmDiff, Set.mem_empty_iff_false, not_false_eq_true, and_true,
        false_and, or_false]
    have hsymm : π.real ({y : J | t ≤ h n y} ∆ ∅) < δ := by
      rw [hsymm_eq]
      simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hN n hn
    simpa [Real.dist_eq, hφ0] using hstep (hpre_meas n t) MeasurableSet.empty hsymm
  have h_neg_t : ∀ t : ℝ, t < 0 →
      Tendsto (fun n : ℕ ↦ φ {y : J | t ≤ h n y}) atTop (𝓝 (φ Set.univ)) := by
    intro t ht
    have hpi_lim : Tendsto (fun n : ℕ ↦ π.real {y : J | h n y < t}) atTop (𝓝 0) := by
      have hmeas_lt : ∀ n : ℕ, MeasurableSet {y : J | h n y < t} := fun n ↦
        measurableSet_Iio.preimage (hh_meas n)
      have hind_eq : ∀ n : ℕ, π.real {y : J | h n y < t} =
          ∫ y : J, ({y : J | h n y < t}).indicator (1 : J → ℝ) y ∂π := fun n ↦
        (integral_indicator_one (hmeas_lt n)).symm
      simp_rw [hind_eq]
      have hconv_zero : ∫ _ : J, (0 : ℝ) ∂π = 0 := by simp
      rw [← hconv_zero]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (measurable_const.indicator (hmeas_lt n)).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ Eventually.of_forall fun y ↦ ?_) ?_
      · by_cases hy : h n y < t <;> simp [hy]
      · filter_upwards [hh_lim] with y hy
        rw [tendsto_atTop']
        intro s hs
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hy) (-t) (neg_pos.2 ht)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hge : t ≤ h n y := by
          have := (abs_lt.1 (by simpa [Real.dist_eq] using hN n hn)).1
          linarith
        simpa [not_lt.2 hge] using mem_of_mem_nhds hs
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hstep⟩ := huc hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hpi_lim) δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsymm_set : ({y : J | t ≤ h n y} ∆ Set.univ) = {y : J | h n y < t} := by
      ext y
      simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, Set.mem_univ, not_true_eq_false, and_false,
        true_and, false_or, not_le]
    have hsymm : π.real ({y : J | t ≤ h n y} ∆ Set.univ) < δ := by
      rw [hsymm_set]
      simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hN n hn
    simpa [Real.dist_eq] using hstep (hpre_meas n t) MeasurableSet.univ hsymm
  have hint_pos :
      Tendsto (fun n : ℕ ↦ ∫ t in (0)..K, φ {y : J | t ≤ h n y}) atTop (𝓝 0) := by
    have hzero : (∫ _ in (0)..K, (0 : ℝ)) = 0 := by simp
    conv_rhs => rw [← hzero]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M₀)
      (Eventually.of_forall fun n ↦ by
        rw [Set.uIoc_of_le hK]
        exact (hg_int_seg n 0 K).1.aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun t _ ↦ by
        rw [Real.norm_eq_abs]; exact hM₀ _ (hpre_meas n t))
      intervalIntegrable_const ?_
    filter_upwards with t ht
    exact h_pos_t t (((Set.uIoc_of_le hK).symm ▸ ht).1)
  have hint_neg :
      Tendsto (fun n : ℕ ↦ ∫ t in (-K)..0, φ {y : J | t ≤ h n y})
        atTop (𝓝 (K * φ Set.univ)) := by
    have hconst : (∫ _ in (-K)..0, φ Set.univ) = K * φ Set.univ := by
      simp [intervalIntegral.integral_const]
    conv_rhs => rw [← hconst]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M₀)
      (Eventually.of_forall fun n ↦ by
        rw [Set.uIoc_of_le (neg_nonpos.2 hK)]
        exact (hg_int_seg n (-K) 0).1.aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun t _ ↦ by
        rw [Real.norm_eq_abs]; exact hM₀ _ (hpre_meas n t))
      intervalIntegrable_const ?_
    have hne0 : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne0] with t hne ht
    exact h_neg_t t (lt_of_le_of_ne (((Set.uIoc_of_le (neg_nonpos.2 hK)).symm ▸ ht).2) hne)
  simp_rw [h_eq]
  have hsum := (hint_neg.add hint_pos).sub (tendsto_const_nhds (x := K * φ Set.univ))
  rw [add_zero, sub_self] at hsum
  exact hsum

/-- **Lopsided Fubini Theorem** for submodular setfunctions: if `(I, lam)` and `(J, π)` are
probability spaces, `φ` is submodular on measurable subsets of `J` with `φ ∅ = 0` and uniformly
continuous with respect to `π.real`, and `F : I × J → ℝ` is bounded and jointly measurable,
then `x ↦ choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)` is `lam`-integrable and satisfies
`choquetExt hℬ φ (avgFunBd lam hF_meas hF_bdd) ≤ ∫ x, choquetExt hℬ φ (sliceBd ... x) ∂lam`.

Dropping the nonnegativity hypothesis `φ ≥ 0` from the paper's statement strictly generalizes the
theorem while keeping `φ ∅ = 0` explicit. -/
theorem lopsided_fubini {I J : Type*} [MeasurableSpace I] [MeasurableSpace J]
    (lam : Measure I) [IsProbabilityMeasure lam]
    (π : Measure J) [IsProbabilityMeasure π]
    {φ : Set J → ℝ}
    (hsub : IsSubmodularOn {S : Set J | MeasurableSet S} φ)
    (hφ0 : φ ∅ = 0)
    (huc : IsUniformlyContinuousOnWrt {S : Set J | MeasurableSet S} φ (fun S ↦ π.real S))
    {F : I × J → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ p, |F p| ≤ C) :
    let hℬ := MeasureTheory.isSetAlgebra_measurableSet (α := J)
    Integrable (fun x : I ↦ choquetExt hℬ φ (sliceBd hF_meas hF_bdd x)) lam ∧
      choquetExt hℬ φ (avgFunBd lam hF_meas hF_bdd) ≤
        ∫ x : I, choquetExt hℬ φ (sliceBd hF_meas hF_bdd x) ∂lam := by
  intro hℬ
  refine ⟨integrable_choquetExt_slice lam π hsub hφ0 huc hF_meas hF_bdd, ?_⟩
  have hbdd_φ : ∃ M : ℝ, ∀ S : Set J, MeasurableSet S → |φ S| ≤ M :=
    huc.bdd_of_isFiniteMeasure π
  have hbv : HasBoundedVariationOn {S : Set J | MeasurableSet S} φ :=
    hasBoundedVariationOn_of_isUniformlyContinuousOnWrt π hsub huc
  obtain ⟨ω, hω_ae, hω_int⟩ :=
    exists_empirical_seq_tendsto lam π hsub hφ0 huc hF_meas hF_bdd
  let f_n : ℕ → Bd hℬ := fun n ↦
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, sliceBd hF_meas hF_bdd (ω i)
  let h_n : ℕ → Bd hℬ := fun n ↦ avgFunBd lam hF_meas hF_bdd - f_n n
  have ⟨C₀, hC₀⟩ := hF_bdd
  let c : ℝ := Max.max C₀ 0
  have hc0 : 0 ≤ c := le_max_right C₀ 0
  have hf_norm : ∀ n : ℕ, ‖f_n n‖ ≤ c := fun n ↦ by
    refine (Bd.norm_le hc0).2 fun y ↦ ?_
    simp only [f_n, Bd.smul_apply, Bd.sum_apply, sliceBd_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc0]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hsum_le : |∑ i ∈ Finset.range n, F (ω i, y)| ≤ (n : ℝ) * c := by
        calc |∑ i ∈ Finset.range n, F (ω i, y)|
            ≤ ∑ i ∈ Finset.range n, |F (ω i, y)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range n, c :=
              Finset.sum_le_sum fun i _ ↦ (hC₀ (ω i, y)).trans (le_max_left C₀ 0)
          _ = (n : ℝ) * c := by simp
      calc |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, F (ω i, y)|
          = (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n, F (ω i, y)| := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hn_pos.le)]
        _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * c) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hn_pos.le)
        _ = c := by field_simp [hn_pos.ne']
  have havg_norm : ‖avgFunBd lam hF_meas hF_bdd‖ ≤ c :=
    (Bd.norm_le hc0).2 fun y ↦ by
      rw [avgFunBd_apply]
      exact abs_avgFun_le lam (fun p ↦ (hC₀ p).trans (le_max_left C₀ 0)) y
  have hh_norm : ∀ n : ℕ, ‖h_n n‖ ≤ 2 * c := fun n ↦
    (norm_sub_le _ _).trans (by linarith [havg_norm, hf_norm n])
  have hh_lim : ∀ᵐ y ∂π, Tendsto (fun n : ℕ ↦ h_n n y) atTop (𝓝 0) := by
    filter_upwards [hω_ae] with y hy
    have heq : (fun n : ℕ ↦ h_n n y) =
        fun n : ℕ ↦ avgFun lam F y - (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, F (ω i, y) := by
      ext n
      simp [h_n, f_n, Bd.sub_apply, Bd.smul_apply, Bd.sum_apply]
    rw [heq]
    have hsub := (tendsto_const_nhds (x := avgFun lam F y)).sub hy
    rwa [sub_self] at hsub
  have hh_choq : Tendsto (fun n : ℕ ↦ choquetExt hℬ φ (h_n n)) atTop (𝓝 0) :=
    tendsto_choquetExt_sub_zero π hbdd_φ hbv hφ0 huc (by linarith) hh_norm hh_lim
  have hineq : ∀ n : ℕ, choquetExt hℬ φ (avgFunBd lam hF_meas hF_bdd) -
      choquetExt hℬ φ (h_n n) ≤
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, choquetExt hℬ φ (sliceBd hF_meas hF_bdd (ω i)) := by
    intro n
    have hsplit : avgFunBd lam hF_meas hF_bdd = f_n n + h_n n := by ext y; simp [h_n]
    have hsubadd : choquetExt hℬ φ (avgFunBd lam hF_meas hF_bdd) ≤
        choquetExt hℬ φ (f_n n) + choquetExt hℬ φ (h_n n) := by
      conv_lhs => rw [hsplit]
      exact choquetExt_add_le hℬ hbdd_φ hsub hφ0 (f_n n) (h_n n)
    have hf_le : choquetExt hℬ φ (f_n n) ≤
        (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, choquetExt hℬ φ (sliceBd hF_meas hF_bdd (ω i)) := by
      have hinv0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg n)
      have hsum_le := choquetExt_sum_le hℬ hbdd_φ hsub hφ0 (Finset.range n)
        (fun i ↦ sliceBd hF_meas hF_bdd (ω i))
      calc choquetExt hℬ φ (f_n n)
          = (n : ℝ)⁻¹ * choquetExt hℬ φ (∑ i ∈ Finset.range n,
              sliceBd hF_meas hF_bdd (ω i)) := choquetExt_smul_fun_nonneg hℬ hbv hinv0 _
        _ ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
              choquetExt hℬ φ (sliceBd hF_meas hF_bdd (ω i)) :=
            mul_le_mul_of_nonneg_left hsum_le hinv0
        _ = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n,
              choquetExt hℬ φ (sliceBd hF_meas hF_bdd (ω i)) := rfl
    linarith
  have hlhs_lim :
      Tendsto (fun n : ℕ ↦ choquetExt hℬ φ (avgFunBd lam hF_meas hF_bdd) -
          choquetExt hℬ φ (h_n n))
        atTop (𝓝 (choquetExt hℬ φ (avgFunBd lam hF_meas hF_bdd))) := by
    simpa using tendsto_const_nhds.sub hh_choq
  exact le_of_tendsto_of_tendsto' hlhs_lim hω_int hineq

end LopsidedFubiniTheorem

section UnitCutWitness

/-- The closed unit interval `[0, 1]` as a subtype of `ℝ`. -/
abbrev UnitClosedIvl : Type := Set.Icc (0 : ℝ) 1

/-- Uniform Lebesgue probability measure on the closed unit interval `[0, 1]`. -/
noncomputable def unitClosedMeasure : Measure UnitClosedIvl :=
  Measure.comap Subtype.val (volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Definitional formula for `unitClosedMeasure`. -/
theorem unitClosedMeasure_def :
    unitClosedMeasure = Measure.comap Subtype.val (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  rfl

/-- `unitClosedMeasure` is a probability measure on `[0, 1]`. -/
instance instIsProbabilityMeasureUnitClosedMeasure : IsProbabilityMeasure unitClosedMeasure where
  measure_univ := by
    rw [unitClosedMeasure_def, comap_subtype_coe_apply measurableSet_Icc]
    have hsub : Subtype.val '' (Set.univ : Set UnitClosedIvl) = Set.Icc (0 : ℝ) 1 := by
      ext x; simp
    rw [hsub, Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
    norm_num

private theorem map_val_unitClosedMeasure :
    unitClosedMeasure.map Subtype.val = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [unitClosedMeasure_def, map_comap_subtype_coe measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, Set.inter_self]

private theorem measurableSet_unitHalfLeft :
    MeasurableSet {y : UnitClosedIvl | y.1 < 1 / 2} :=
  measurableSet_lt continuous_subtype_val.measurable measurable_const

private theorem measurableSet_unitHalfRight :
    MeasurableSet {y : UnitClosedIvl | 1 / 2 ≤ y.1} :=
  measurableSet_le measurable_const continuous_subtype_val.measurable

private theorem unitClosedMeasure_real_halfLeft :
    unitClosedMeasure.real {y : UnitClosedIvl | y.1 < 1 / 2} = 1 / 2 := by
  have hpre : {y : UnitClosedIvl | y.1 < 1 / 2} = Subtype.val ⁻¹' Set.Iio (1 / 2 : ℝ) := rfl
  have hinter : Set.Iio (1 / 2 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 / 2) := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, by linarith⟩⟩
  rw [Measure.real, hpre, ← Measure.map_apply measurable_subtype_coe measurableSet_Iio,
    map_val_unitClosedMeasure, Measure.restrict_apply measurableSet_Iio, hinter, Real.volume_Ico]
  norm_num

private theorem unitClosedMeasure_real_halfRight :
    unitClosedMeasure.real {y : UnitClosedIvl | 1 / 2 ≤ y.1} = 1 / 2 := by
  have hcompl : {y : UnitClosedIvl | 1 / 2 ≤ y.1} = {y : UnitClosedIvl | y.1 < 1 / 2}ᶜ := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  rw [hcompl, measureReal_compl measurableSet_unitHalfLeft,
    show unitClosedMeasure.real Set.univ = 1 by simp [Measure.real],
    unitClosedMeasure_real_halfLeft]
  norm_num

/-- Non-monotone symmetric cut setfunction `φ(S) = π(S) (1 - π(S))` on `[0, 1]`. -/
noncomputable def unitCutSetFn (S : Set UnitClosedIvl) : ℝ :=
  unitClosedMeasure.real S * (1 - unitClosedMeasure.real S)

/-- Definitional formula for `unitCutSetFn`. -/
theorem unitCutSetFn_def (S : Set UnitClosedIvl) :
    unitCutSetFn S = unitClosedMeasure.real S * (1 - unitClosedMeasure.real S) :=
  rfl

/-- `unitCutSetFn` vanishes on `∅`. -/
@[simp] theorem unitCutSetFn_empty : unitCutSetFn ∅ = 0 := by
  simp [unitCutSetFn]

/-- `unitCutSetFn` vanishes on `Set.univ`. -/
@[simp] theorem unitCutSetFn_univ : unitCutSetFn Set.univ = 0 := by
  simp [unitCutSetFn]

/-- `unitCutSetFn` is nonnegative on every subset of `[0, 1]`. -/
theorem unitCutSetFn_nonneg (S : Set UnitClosedIvl) : 0 ≤ unitCutSetFn S :=
  mul_nonneg measureReal_nonneg (sub_nonneg.2 (by simp))

/-- `unitCutSetFn` takes the value `1 / 4` on the lower half `{y | y < 1 / 2}`. -/
theorem unitCutSetFn_half_left :
    unitCutSetFn {y : UnitClosedIvl | y.1 < 1 / 2} = 1 / 4 := by
  rw [unitCutSetFn_def, unitClosedMeasure_real_halfLeft]; norm_num

/-- `unitCutSetFn` takes the value `1 / 4` on the upper half `{y | 1 / 2 ≤ y}`. -/
theorem unitCutSetFn_half_right :
    unitCutSetFn {y : UnitClosedIvl | 1 / 2 ≤ y.1} = 1 / 4 := by
  rw [unitCutSetFn_def, unitClosedMeasure_real_halfRight]; norm_num

/-- `unitCutSetFn` is strictly non-monotone: `φ(univ) = 0 < 1 / 4 = φ({y | y < 1 / 2})`. -/
theorem unitCutSetFn_half_gt_univ :
    unitCutSetFn Set.univ < unitCutSetFn {y : UnitClosedIvl | y.1 < 1 / 2} := by
  rw [unitCutSetFn_univ, unitCutSetFn_half_left]; norm_num

/-- `unitCutSetFn` is submodular on the measurable subsets of `[0, 1]`. -/
theorem isSubmodularOn_unitCutSetFn :
    IsSubmodularOn {S : Set UnitClosedIvl | MeasurableSet S} unitCutSetFn := by
  intro S T hSm hTm
  have hS_meas : MeasurableSet S := hSm
  have hT_meas : MeasurableSet T := hTm
  let a : ℝ := unitClosedMeasure.real (S ∩ T)
  let b : ℝ := unitClosedMeasure.real (S \ T)
  let c : ℝ := unitClosedMeasure.real (T \ S)
  have hb : 0 ≤ b := measureReal_nonneg
  have hc : 0 ≤ c := measureReal_nonneg
  have hS_eq : unitClosedMeasure.real S = a + b := by
    have hdisj : Disjoint (S ∩ T) (S \ T) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
    rw [← measureReal_union hdisj (hS_meas.diff hT_meas), Set.inter_union_sdiff S T]
  have hT_eq : unitClosedMeasure.real T = a + c := by
    have hsplit : T = (S ∩ T) ∪ (T \ S) := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hdisj : Disjoint (S ∩ T) (T \ S) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1
    rw [← measureReal_union hdisj (hT_meas.diff hS_meas), ← hsplit]
  have hU_eq : unitClosedMeasure.real (S ∪ T) = a + b + c := by
    have hsplit : S ∪ T = S ∪ (T \ S) := by
      ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
    rw [hsplit, measureReal_union disjoint_sdiff_self_right (hT_meas.diff hS_meas), hS_eq]
  have hid :
      unitCutSetFn S + unitCutSetFn T - unitCutSetFn (S ∪ T) - unitCutSetFn (S ∩ T) =
        2 * b * c := by
    simp only [unitCutSetFn_def]; rw [hS_eq, hT_eq, hU_eq]; ring
  have h2bc : 0 ≤ 2 * b * c := by positivity
  linarith

/-- `unitCutSetFn` is uniformly continuous (in fact 1-Lipschitz) with respect to
`unitClosedMeasure.real`. -/
theorem isUniformlyContinuousOnWrt_unitCutSetFn :
    IsUniformlyContinuousOnWrt {S : Set UnitClosedIvl | MeasurableSet S} unitCutSetFn
      (fun S ↦ unitClosedMeasure.real S) := by
  intro ε hε
  refine ⟨ε, hε, fun S T hSm hTm hlt ↦ ?_⟩
  have hS1 : unitClosedMeasure.real S ≤ 1 := by simp
  have hT1 : unitClosedMeasure.real T ≤ 1 := by simp
  have hfac : unitCutSetFn S - unitCutSetFn T =
      (unitClosedMeasure.real S - unitClosedMeasure.real T) *
        (1 - unitClosedMeasure.real S - unitClosedMeasure.real T) := by
    simp only [unitCutSetFn_def]; ring
  have hmid : |1 - unitClosedMeasure.real S - unitClosedMeasure.real T| ≤ 1 := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [measureReal_nonneg (μ := unitClosedMeasure) (s := S),
      measureReal_nonneg (μ := unitClosedMeasure) (s := T)]
  have hsymm : |unitClosedMeasure.real S - unitClosedMeasure.real T| ≤
      unitClosedMeasure.real (S ∆ T) :=
    abs_measureReal_sub_le_measureReal_symmDiff hSm.nullMeasurableSet hTm.nullMeasurableSet
  calc |unitCutSetFn S - unitCutSetFn T|
      = |unitClosedMeasure.real S - unitClosedMeasure.real T| *
          |1 - unitClosedMeasure.real S - unitClosedMeasure.real T| := by
        rw [hfac, abs_mul]
    _ ≤ |unitClosedMeasure.real S - unitClosedMeasure.real T| * 1 :=
        mul_le_mul_of_nonneg_left hmid (abs_nonneg _)
    _ = |unitClosedMeasure.real S - unitClosedMeasure.real T| := mul_one _
    _ ≤ unitClosedMeasure.real (S ∆ T) := hsymm
    _ < ε := hlt

/-- Block-diagonal kernel on `[0, 1] × [0, 1]` separating the average and slice Choquet integrals
of `unitCutSetFn`. -/
def unitCutKernel (p : UnitClosedIvl × UnitClosedIvl) : ℝ :=
  if p.1.1 < 1 / 2 then (if p.2.1 < 1 / 2 then 1 else 0)
  else (if 1 / 2 ≤ p.2.1 then 1 else 0)

/-- Definitional formula for `unitCutKernel`. -/
theorem unitCutKernel_def (p : UnitClosedIvl × UnitClosedIvl) :
    unitCutKernel p =
      if p.1.1 < 1 / 2 then (if p.2.1 < 1 / 2 then 1 else 0)
      else (if 1 / 2 ≤ p.2.1 then 1 else 0) :=
  rfl

/-- `unitCutKernel` is jointly measurable on `[0, 1] × [0, 1]`. -/
theorem measurable_unitCutKernel : Measurable unitCutKernel := by
  have h1 : MeasurableSet {p : UnitClosedIvl × UnitClosedIvl | p.1.1 < 1 / 2} :=
    measurableSet_lt (continuous_subtype_val.measurable.comp measurable_fst) measurable_const
  have h2 : MeasurableSet {p : UnitClosedIvl × UnitClosedIvl | p.2.1 < 1 / 2} :=
    measurableSet_lt (continuous_subtype_val.measurable.comp measurable_snd) measurable_const
  have h3 : MeasurableSet {p : UnitClosedIvl × UnitClosedIvl | 1 / 2 ≤ p.2.1} :=
    measurableSet_le measurable_const (continuous_subtype_val.measurable.comp measurable_snd)
  change Measurable fun p : UnitClosedIvl × UnitClosedIvl ↦ unitCutKernel p
  refine (measurable_const.ite h2 measurable_const).ite h1
    (measurable_const.ite h3 measurable_const)

/-- `unitCutKernel` is bounded in absolute value by `1`. -/
theorem abs_unitCutKernel_le_one (p : UnitClosedIvl × UnitClosedIvl) : |unitCutKernel p| ≤ 1 := by
  dsimp [unitCutKernel]
  split_ifs <;> norm_num

/-- Instantiation of `lopsided_fubini` on the infinite non-monotone system
`(unitClosedMeasure, unitCutSetFn, unitCutKernel)`, witnessing strict inequality `0 < 1 / 4`. -/
theorem lopsided_fubini_unitCutKernel :
    let hℬ := MeasureTheory.isSetAlgebra_measurableSet (α := UnitClosedIvl)
    let hF_bdd : ∃ C : ℝ, ∀ p, |unitCutKernel p| ≤ C := ⟨1, abs_unitCutKernel_le_one⟩
    Integrable (fun x : UnitClosedIvl ↦
        choquetExt hℬ unitCutSetFn (sliceBd measurable_unitCutKernel hF_bdd x))
      unitClosedMeasure ∧
      0 = choquetExt hℬ unitCutSetFn (avgFunBd unitClosedMeasure measurable_unitCutKernel hF_bdd) ∧
      choquetExt hℬ unitCutSetFn (avgFunBd unitClosedMeasure measurable_unitCutKernel hF_bdd) <
        1 / 4 ∧
      1 / 4 = ∫ x : UnitClosedIvl,
        choquetExt hℬ unitCutSetFn (sliceBd measurable_unitCutKernel hF_bdd x)
        ∂unitClosedMeasure := by
  intro hℬ hF_bdd
  have hmain := lopsided_fubini unitClosedMeasure unitClosedMeasure
    isSubmodularOn_unitCutSetFn unitCutSetFn_empty isUniformlyContinuousOnWrt_unitCutSetFn
    measurable_unitCutKernel hF_bdd
  have hbv : HasBoundedVariationOn {S : Set UnitClosedIvl | MeasurableSet S} unitCutSetFn :=
    hasBoundedVariationOn_of_isUniformlyContinuousOnWrt unitClosedMeasure
      isSubmodularOn_unitCutSetFn isUniformlyContinuousOnWrt_unitCutSetFn
  have havg_eq :
      avgFunBd unitClosedMeasure measurable_unitCutKernel hF_bdd = Bd.const hℬ (1 / 2) := by
    ext y
    rw [avgFunBd_apply, avgFun_def, Bd.const_apply]
    by_cases hy : y.1 < 1 / 2
    · have heq : (fun x : UnitClosedIvl ↦ unitCutKernel (x, y)) =
          ({x : UnitClosedIvl | x.1 < 1 / 2}).indicator (1 : UnitClosedIvl → ℝ) := by
        ext x
        dsimp [unitCutKernel]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        split_ifs <;> linarith
      rw [heq, integral_indicator_one measurableSet_unitHalfLeft, unitClosedMeasure_real_halfLeft]
    · have heq : (fun x : UnitClosedIvl ↦ unitCutKernel (x, y)) =
          ({x : UnitClosedIvl | 1 / 2 ≤ x.1}).indicator (1 : UnitClosedIvl → ℝ) := by
        ext x
        dsimp [unitCutKernel]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        split_ifs <;> linarith
      rw [heq, integral_indicator_one measurableSet_unitHalfRight,
        unitClosedMeasure_real_halfRight]
  have hchoq_avg : choquetExt hℬ unitCutSetFn
      (avgFunBd unitClosedMeasure measurable_unitCutKernel hF_bdd) = 0 := by
    rw [havg_eq, choquetExt_const hℬ hbv unitCutSetFn_empty, unitCutSetFn_univ, mul_zero]
  have hslice_eq : ∀ x : UnitClosedIvl,
      choquetExt hℬ unitCutSetFn (sliceBd measurable_unitCutKernel hF_bdd x) = 1 / 4 := by
    intro x
    by_cases hx : x.1 < 1 / 2
    · have heq : sliceBd measurable_unitCutKernel hF_bdd x =
          Bd.indicator hℬ {y : UnitClosedIvl | y.1 < 1 / 2} measurableSet_unitHalfLeft := by
        ext y
        rw [sliceBd_apply, Bd.indicator_apply]
        dsimp [unitCutKernel]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        split_ifs <;> linarith
      rw [heq, choquetExt_indicator hℬ hbv unitCutSetFn_empty measurableSet_unitHalfLeft,
        unitCutSetFn_half_left]
    · have heq : sliceBd measurable_unitCutKernel hF_bdd x =
          Bd.indicator hℬ {y : UnitClosedIvl | 1 / 2 ≤ y.1} measurableSet_unitHalfRight := by
        ext y
        rw [sliceBd_apply, Bd.indicator_apply]
        dsimp [unitCutKernel]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        split_ifs <;> linarith
      rw [heq, choquetExt_indicator hℬ hbv unitCutSetFn_empty measurableSet_unitHalfRight,
        unitCutSetFn_half_right]
  have hint_eq :
      (∫ x : UnitClosedIvl,
        choquetExt hℬ unitCutSetFn (sliceBd measurable_unitCutKernel hF_bdd x)
        ∂unitClosedMeasure) = 1 / 4 := by
    simp_rw [hslice_eq]
    simp
  refine ⟨hmain.1, hchoq_avg.symm, ?_, hint_eq.symm⟩
  rw [hchoq_avg]
  norm_num

end UnitCutWitness

end Papers.arxiv_2504_18873

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Mateusz Kula, "Center of distances and Bernstein sets",
arXiv:2502.06404 (2025-02-10), https://arxiv.org/abs/2502.06404. Original paper
copyright (c) 2025 Mateusz Kula, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
Papers/arxiv_2502_06404/README.md. -/

public import PaperLib.SetTheory.Descriptive.BernsteinSet
public import Papers.arxiv_2502_06404.CenterOfDistances

import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Linarith
import Papers.arxiv_2502_06404.Surjectivity

/-!
# Bernstein Sets with Prescribed Center of Distances

This module formalizes Section 4 of Mateusz Kula's paper, constructing Bernstein subsets of `ℝ`
with prescribed center of distances:
1. `Real.exists_bernsteinSet_centerOfDistances_Ici`: there exists a Bernstein set `X ⊆ ℝ` with
   `Metric.centerOfDistances X = Set.Ici 0`.
2. `Real.exists_bernsteinSet_centerOfDistances_eq`: for every `A ⊆ Set.Ici (0 : ℝ)` with `0 ∈ A`,
   there exists a Bernstein set `X ⊆ ℝ` with `Metric.centerOfDistances X = A`.

## Main declarations

- `Real.exists_bernsteinSet_centerOfDistances_Ici`: existence of a Bernstein set `X ⊆ ℝ` with
  center of distances `[0, ∞)`.
- `Real.exists_bernsteinSet_centerOfDistances_eq`: existence of a Bernstein set `X ⊆ ℝ` with
  center of distances `A`, for any `A ⊆ [0, ∞)` containing `0`.

## Source correspondence

- `main.tex` (`arXiv:2502.06404`, dated 2025-02-10):
  - Section 4: `Real.exists_bernsteinSet_centerOfDistances_Ici`.
  - Section 4: `Real.exists_bernsteinSet_centerOfDistances_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Real

open Set Cardinal

private abbrev ContOrd : Type := Cardinal.continuum.{0}.ord.ToType

private lemma card_Iic_contOrd_lt (α : ContOrd) : #{β : ContOrd // β ≤ α} < 𝔠 := by
  have hsub : Set.Iic α ⊆ Set.Iio α ∪ {α} := fun _ hβ ↦ by
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hβ) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hle1 : #(Set.Iic α : Set ContOrd) ≤ #(Set.Iio α : Set ContOrd) + 1 :=
    (Cardinal.mk_le_mk_of_subset hsub).trans
      ((Cardinal.mk_union_le _ _).trans_eq (by rw [Cardinal.mk_singleton]))
  exact hle1.trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
    (Descriptive.card_Iio_continuum_ord_toType_lt α)
    (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum))

private lemma card_bernsteinEnumClosed_carrier (α : ContOrd) :
    #(Descriptive.bernsteinEnumClosed α).carrier = 𝔠 :=
  Descriptive.card_eq_continuum_of_isClosed_not_countable_real
    (Descriptive.bernsteinEnumClosed α).isClosed
    (Descriptive.bernsteinEnumClosed α).not_countable

private lemma card_three_union_lt {S₁ S₂ S₃ : Set ℝ}
    (h₁ : #S₁ < 𝔠) (h₂ : #S₂ < 𝔠) (h₃ : #S₃ < 𝔠) :
    #(S₁ ∪ S₂ ∪ S₃ : Set ℝ) < 𝔠 := by
  have h₁₂ : #(S₁ ∪ S₂ : Set ℝ) < 𝔠 :=
    (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum h₁ h₂)
  exact (Cardinal.mk_union_le _ _).trans_lt
    (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum h₁₂ h₃)

section Prop1

private noncomputable def propStep (α : ContOrd)
    (prev : ∀ β : ContOrd, β < α → ℝ × ℝ) : ℝ × ℝ :=
  let F : Set ℝ := (Descriptive.bernsteinEnumClosed α).carrier
  have hF : #F = 𝔠 := card_bernsteinEnumClosed_carrier α
  let Sx : Set ℝ :=
    Set.range (fun β : {β : ContOrd // β < α} ↦ (prev β.1 β.2).1) ∪
      Set.range (fun β : {β : ContOrd // β < α} ↦ (prev β.1 β.2).2)
  have hSx : #Sx < 𝔠 := by
    calc
      #Sx ≤ #{β : ContOrd // β < α} + #{β : ContOrd // β < α} :=
        (Cardinal.mk_union_le _ _).trans (add_le_add Cardinal.mk_range_le Cardinal.mk_range_le)
      _ < 𝔠 := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
        (Descriptive.card_Iio_continuum_ord_toType_lt α)
        (Descriptive.card_Iio_continuum_ord_toType_lt α)
  let xα : ℝ := (exists_mem_notMem_span_rat_of_card_eq hF hSx).choose
  let Sy : Set ℝ := insert xα Sx
  have hSy : #Sy < 𝔠 :=
    (Cardinal.mk_insert_le).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hSx
        (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum))
  let yα : ℝ := (exists_mem_notMem_span_rat_of_card_eq hF hSy).choose
  (xα, yα)

private lemma propStep_spec (α : ContOrd) (prev : ∀ β : ContOrd, β < α → ℝ × ℝ) :
    let F : Set ℝ := (Descriptive.bernsteinEnumClosed α).carrier
    let Sx : Set ℝ :=
      Set.range (fun β : {β : ContOrd // β < α} ↦ (prev β.1 β.2).1) ∪
        Set.range (fun β : {β : ContOrd // β < α} ↦ (prev β.1 β.2).2)
    (propStep α prev).1 ∈ F ∧
    (propStep α prev).1 ∉ (Submodule.span ℚ Sx : Set ℝ) ∧
    (propStep α prev).2 ∈ F ∧
    (propStep α prev).2 ∉ (Submodule.span ℚ (insert (propStep α prev).1 Sx) : Set ℝ) := by
  dsimp [propStep]
  have hF : #(Descriptive.bernsteinEnumClosed α).carrier = 𝔠 :=
    card_bernsteinEnumClosed_carrier α
  let Sx' : Set ℝ :=
    Set.range (fun β : {β : ContOrd // β < α} ↦ (prev β.1 β.2).1) ∪
      Set.range (fun β : {β : ContOrd // β < α} ↦ (prev β.1 β.2).2)
  have hSx : #Sx' < 𝔠 :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
      (Cardinal.mk_range_le.trans_lt (Descriptive.card_Iio_continuum_ord_toType_lt α))
      (Cardinal.mk_range_le.trans_lt (Descriptive.card_Iio_continuum_ord_toType_lt α)))
  let Sy' : Set ℝ := insert (exists_mem_notMem_span_rat_of_card_eq hF hSx).choose Sx'
  have hSy : #Sy' < 𝔠 :=
    (Cardinal.mk_insert_le).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hSx
        (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum))
  exact ⟨(exists_mem_notMem_span_rat_of_card_eq hF hSx).choose_spec.1,
    (exists_mem_notMem_span_rat_of_card_eq hF hSx).choose_spec.2,
    (exists_mem_notMem_span_rat_of_card_eq hF hSy).choose_spec.1,
    (exists_mem_notMem_span_rat_of_card_eq hF hSy).choose_spec.2⟩

/-- There exists a Bernstein subset `X ⊆ ℝ` whose center of distances is `[0, ∞)`. -/
theorem exists_bernsteinSet_centerOfDistances_Ici :
    ∃ X : Set ℝ, Descriptive.IsBernsteinSet X ∧ Metric.centerOfDistances X = Set.Ici 0 := by
  classical
  let pairs : ContOrd → ℝ × ℝ := WellFoundedLT.fix propStep
  have hpairs_eq : ∀ α : ContOrd, pairs α = propStep α (fun β _ ↦ pairs β) :=
    fun α ↦ WellFoundedLT.fix_eq propStep α
  let x : ContOrd → ℝ := fun α ↦ (pairs α).1
  let y : ContOrd → ℝ := fun α ↦ (pairs α).2
  have hx_mem : ∀ α : ContOrd, x α ∈ (Descriptive.bernsteinEnumClosed α).carrier := fun α ↦ by
    simpa [x, hpairs_eq α] using (propStep_spec α (fun β _ ↦ pairs β)).1
  have hx_avoid : ∀ α : ContOrd, x α ∉
      (Submodule.span ℚ (Set.range (fun β : {β : ContOrd // β < α} ↦ x β.1) ∪
        Set.range (fun β : {β : ContOrd // β < α} ↦ y β.1)) : Set ℝ) := fun α ↦ by
    simpa [x, y, hpairs_eq α] using (propStep_spec α (fun β _ ↦ pairs β)).2.1
  have hy_mem : ∀ α : ContOrd, y α ∈ (Descriptive.bernsteinEnumClosed α).carrier := fun α ↦ by
    simpa [y, hpairs_eq α] using (propStep_spec α (fun β _ ↦ pairs β)).2.2.1
  have hy_avoid : ∀ α : ContOrd, y α ∉
      (Submodule.span ℚ (insert (x α)
        (Set.range (fun β : {β : ContOrd // β < α} ↦ x β.1) ∪
          Set.range (fun β : {β : ContOrd // β < α} ↦ y β.1))) : Set ℝ) := fun α ↦ by
    simpa [x, y, hpairs_eq α] using (propStep_spec α (fun β _ ↦ pairs β)).2.2.2
  let Y : Set ℝ := Set.range y
  let X : Set ℝ := (avgOpOmega ∅ Y)ᶜ
  have hCY : Disjoint (∅ : Set ℝ) Y := empty_disjoint Y
  have hcenter : Metric.centerOfDistances X = Set.Ici 0 := by
    refine Subset.antisymm (Metric.centerOfDistances_subset_Ici X) fun a ha ↦ ?_
    rw [Metric.mem_centerOfDistances_real_iff]
    refine ⟨ha, fun z hzX ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have hzplus : z + a ∈ avgOpOmega ∅ Y := by simpa [X] using hnot.1
    have hzminus : z - a ∈ avgOpOmega ∅ Y := by simpa [X] using hnot.2
    have hz_avg : z ∈ avgOpOmega ∅ Y := by
      rw [← avgOp_avgOpOmega hCY, mem_avgOp_iff]
      exact ⟨⟨z + a, hzplus, z - a, hzminus, by ring⟩, Set.notMem_empty z⟩
    exact hzX hz_avg
  have hx_not_span : ∀ α : ContOrd, x α ∉ (Submodule.span ℚ Y : Set ℝ) := by
    intro α hx_sp
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx_sp
    let S_supp : Finset ContOrd := insert α c.support
    have hS_ne : S_supp.Nonempty := ⟨α, Finset.mem_insert_self _ _⟩
    let γ : ContOrd := S_supp.sup' hS_ne id
    have hαγ : α ≤ γ := Finset.le_sup' id (Finset.mem_insert_self α _)
    by_cases hγc : γ ∈ c.support
    · have hcγ : c γ ≠ 0 := Finsupp.mem_support_iff.mp hγc
      let Vγ := Submodule.span ℚ (insert (x γ)
        (Set.range (fun β : {β : ContOrd // β < γ} ↦ x β.1) ∪
          Set.range (fun β : {β : ContOrd // β < γ} ↦ y β.1)))
      have hxα_in : x α ∈ Vγ := by
        rcases lt_or_eq_of_le hαγ with hlt | heq
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨⟨α, hlt⟩, rfl⟩))
        · rw [heq]
          exact Submodule.subset_span (Set.mem_insert _ _)
      have hrest_in : ∑ β ∈ c.support.erase γ, c β • y β ∈ Vγ := by
        refine Vγ.sum_mem fun β hβ ↦ Vγ.smul_mem _ ?_
        have hβne : β ≠ γ := (Finset.mem_erase.mp hβ).1
        have hβle : β ≤ γ :=
          Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_erase.mp hβ).2)
        have hβlt : β < γ := lt_of_le_of_ne hβle hβne
        exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨⟨β, hβlt⟩, rfl⟩))
      have hsum_split : c γ • y γ + ∑ β ∈ c.support.erase γ, c β • y β = x α := by
        rw [Finset.add_sum_erase _ (fun β ↦ c β • y β) hγc]
        simpa [Finsupp.sum] using hc
      have hcyγ : c γ • y γ ∈ Vγ := by
        have heq : c γ • y γ = x α - ∑ β ∈ c.support.erase γ, c β • y β := by linarith
        rw [heq]
        exact Vγ.sub_mem hxα_in hrest_in
      exact hcγ (eq_zero_of_smul_mem_span_rat (hy_avoid γ) hcyγ)
    · have hγ_eq_α : γ = α := by
        obtain ⟨δ, hδ, hγδ⟩ := Finset.exists_mem_eq_sup' hS_ne id
        have hγ_mem : γ ∈ S_supp := by simpa [γ, hγδ] using hδ
        rcases Finset.mem_insert.mp hγ_mem with h | h
        · exact h
        · exact absurd h hγc
      have hx_in : x α ∈ Submodule.span ℚ
          (Set.range (fun β : {β : ContOrd // β < α} ↦ x β.1) ∪
            Set.range (fun β : {β : ContOrd // β < α} ↦ y β.1)) := by
        rw [← hc]
        refine Submodule.sum_mem _ fun β hβ ↦ Submodule.smul_mem _ _ ?_
        have hβle : β ≤ α := hγ_eq_α ▸ Finset.le_sup' id (Finset.mem_insert_of_mem hβ)
        have hβne : β ≠ α := fun h ↦ hγc (hγ_eq_α ▸ h ▸ hβ)
        exact Submodule.subset_span (Or.inr ⟨⟨β, lt_of_le_of_ne hβle hβne⟩, rfl⟩)
      exact hx_avoid α hx_in
  have hBern : Descriptive.IsBernsteinSet X := by
    intro F hF hnc
    obtain ⟨α, hα⟩ := Descriptive.surjective_bernsteinEnumClosed ⟨F, hF, hnc⟩
    have hF_eq : (Descriptive.bernsteinEnumClosed α).carrier = F :=
      congrArg Descriptive.UncountableClosedReal.carrier hα
    have hxX : x α ∈ X := fun hx_avg ↦
      hx_not_span α (avgOpOmega_subset_span_rat ∅ Y hx_avg)
    have hyXc : y α ∈ Xᶜ := by
      rw [compl_compl]
      exact subset_avgOpOmega ∅ Y ⟨α, rfl⟩
    exact ⟨⟨x α, hF_eq ▸ hx_mem α, hxX⟩, ⟨y α, hF_eq ▸ hy_mem α, hyXc⟩⟩
  exact ⟨X, hBern, hcenter⟩

end Prop1

section Thm2

private noncomputable def bernStep (b : ContOrd → ℝ) (α : ContOrd)
    (prev : ∀ β : ContOrd, β < α → ℝ × ℝ) : ℝ × ℝ :=
  let F : Set ℝ := (Descriptive.bernsteinEnumClosed α).carrier
  have hF : #F = 𝔠 := card_bernsteinEnumClosed_carrier α
  let Bα : Set ℝ := Set.range (fun β : {β : ContOrd // β ≤ α} ↦ b β.1)
  let Xlt : Set ℝ := Set.range (fun β : {β : ContOrd // β < α} ↦ (prev β.1 β.2).1)
  let Ylt : Set ℝ := Set.range (fun β : {β : ContOrd // β < α} ↦ (prev β.1 β.2).2)
  have hBα : #Bα < 𝔠 := Cardinal.mk_range_le.trans_lt (card_Iic_contOrd_lt α)
  have hXlt : #Xlt < 𝔠 :=
    Cardinal.mk_range_le.trans_lt (Descriptive.card_Iio_continuum_ord_toType_lt α)
  have hYlt : #Ylt < 𝔠 :=
    Cardinal.mk_range_le.trans_lt (Descriptive.card_Iio_continuum_ord_toType_lt α)
  have hSx : #(Bα ∪ Xlt ∪ Ylt : Set ℝ) < 𝔠 := card_three_union_lt hBα hXlt hYlt
  let xα : ℝ := (exists_mem_notMem_span_rat_of_card_eq hF hSx).choose
  have hSy : #(insert xα (Bα ∪ Xlt ∪ Ylt) : Set ℝ) < 𝔠 :=
    (Cardinal.mk_insert_le).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hSx
        (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum))
  let yα : ℝ := (exists_mem_notMem_span_rat_of_card_eq hF hSy).choose
  (xα, yα)

private lemma bernStep_spec (b : ContOrd → ℝ) (α : ContOrd)
    (prev : ∀ β : ContOrd, β < α → ℝ × ℝ) :
    let F : Set ℝ := (Descriptive.bernsteinEnumClosed α).carrier
    let Bα : Set ℝ := Set.range (fun β : {β : ContOrd // β ≤ α} ↦ b β.1)
    let Xlt : Set ℝ := Set.range (fun β : {β : ContOrd // β < α} ↦ (prev β.1 β.2).1)
    let Ylt : Set ℝ := Set.range (fun β : {β : ContOrd // β < α} ↦ (prev β.1 β.2).2)
    (bernStep b α prev).1 ∈ F ∧
    (bernStep b α prev).1 ∉ (Submodule.span ℚ (Bα ∪ Xlt ∪ Ylt) : Set ℝ) ∧
    (bernStep b α prev).2 ∈ F ∧
    (bernStep b α prev).2 ∉
      (Submodule.span ℚ (insert (bernStep b α prev).1 (Bα ∪ Xlt ∪ Ylt)) : Set ℝ) := by
  dsimp [bernStep]
  have hF : #(Descriptive.bernsteinEnumClosed α).carrier = 𝔠 :=
    card_bernsteinEnumClosed_carrier α
  let Bα : Set ℝ := Set.range (fun β : {β : ContOrd // β ≤ α} ↦ b β.1)
  let Xlt : Set ℝ := Set.range (fun β : {β : ContOrd // β < α} ↦ (prev β.1 β.2).1)
  let Ylt : Set ℝ := Set.range (fun β : {β : ContOrd // β < α} ↦ (prev β.1 β.2).2)
  have hBα : #Bα < 𝔠 := Cardinal.mk_range_le.trans_lt (card_Iic_contOrd_lt α)
  have hXlt : #Xlt < 𝔠 :=
    Cardinal.mk_range_le.trans_lt (Descriptive.card_Iio_continuum_ord_toType_lt α)
  have hYlt : #Ylt < 𝔠 :=
    Cardinal.mk_range_le.trans_lt (Descriptive.card_Iio_continuum_ord_toType_lt α)
  have hSx : #(Bα ∪ Xlt ∪ Ylt : Set ℝ) < 𝔠 := card_three_union_lt hBα hXlt hYlt
  let Sy' : Set ℝ := insert (exists_mem_notMem_span_rat_of_card_eq hF hSx).choose (Bα ∪ Xlt ∪ Ylt)
  have hSy : #Sy' < 𝔠 :=
    (Cardinal.mk_insert_le).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hSx
        (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_continuum))
  exact ⟨(exists_mem_notMem_span_rat_of_card_eq hF hSx).choose_spec.1,
    (exists_mem_notMem_span_rat_of_card_eq hF hSx).choose_spec.2,
    (exists_mem_notMem_span_rat_of_card_eq hF hSy).choose_spec.1,
    (exists_mem_notMem_span_rat_of_card_eq hF hSy).choose_spec.2⟩

private lemma bern_disjoint {b x y : ContOrd → ℝ} (hb_ne_zero : ∀ α : ContOrd, b α ≠ 0)
    (hx_avoid : ∀ α : ContOrd, x α ∉
      (Submodule.span ℚ
        (Set.range (fun β : {β : ContOrd // β ≤ α} ↦ b β.1) ∪
          Set.range (fun β : {β : ContOrd // β < α} ↦ x β.1) ∪
          Set.range (fun β : {β : ContOrd // β < α} ↦ y β.1)) : Set ℝ))
    (hy_avoid : ∀ α : ContOrd, y α ∉
      (Submodule.span ℚ (insert (x α)
        (Set.range (fun β : {β : ContOrd // β ≤ α} ↦ b β.1) ∪
          Set.range (fun β : {β : ContOrd // β < α} ↦ x β.1) ∪
          Set.range (fun β : {β : ContOrd // β < α} ↦ y β.1))) : Set ℝ)) :
    Disjoint (Set.range x) (⋃ α : ContOrd, ({y α, x α + b α, x α - b α} : Set ℝ)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨γ, rfl⟩ hz
  rw [Set.mem_iUnion] at hz
  obtain ⟨α, hα⟩ := hz
  have hcases : x γ = y α ∨ x γ = x α + b α ∨ x γ = x α - b α := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hα
  rcases hcases with hy_eq | hpm
  · rcases le_or_gt γ α with hle | hgt
    · apply hy_avoid α
      rcases lt_or_eq_of_le hle with hlt | rfl
      · rw [← hy_eq]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨⟨γ, hlt⟩, rfl⟩)))
      · rw [← hy_eq]
        exact Submodule.subset_span (Set.mem_insert _ _)
    · apply hx_avoid γ
      rw [hy_eq]
      exact Submodule.subset_span (Or.inr ⟨⟨α, hgt⟩, rfl⟩)
  · rcases lt_trichotomy γ α with hlt | rfl | hgt
    · apply hx_avoid α
      have hb_in : b α ∈ Submodule.span ℚ
          (Set.range (fun β : {β : ContOrd // β ≤ α} ↦ b β.1) ∪
            Set.range (fun β : {β : ContOrd // β < α} ↦ x β.1) ∪
            Set.range (fun β : {β : ContOrd // β < α} ↦ y β.1)) :=
        Submodule.subset_span (Or.inl (Or.inl ⟨⟨α, le_rfl⟩, rfl⟩))
      have hxγ_in : x γ ∈ Submodule.span ℚ
          (Set.range (fun β : {β : ContOrd // β ≤ α} ↦ b β.1) ∪
            Set.range (fun β : {β : ContOrd // β < α} ↦ x β.1) ∪
            Set.range (fun β : {β : ContOrd // β < α} ↦ y β.1)) :=
        Submodule.subset_span (Or.inl (Or.inr ⟨⟨γ, hlt⟩, rfl⟩))
      rcases hpm with h | h
      · rw [show x α = x γ - b α by linarith]
        exact Submodule.sub_mem _ hxγ_in hb_in
      · rw [show x α = x γ + b α by linarith]
        exact Submodule.add_mem _ hxγ_in hb_in
    · rcases hpm with h | h <;> exact hb_ne_zero γ (by linarith)
    · apply hx_avoid γ
      have hb_in : b α ∈ Submodule.span ℚ
          (Set.range (fun β : {β : ContOrd // β ≤ γ} ↦ b β.1) ∪
            Set.range (fun β : {β : ContOrd // β < γ} ↦ x β.1) ∪
            Set.range (fun β : {β : ContOrd // β < γ} ↦ y β.1)) :=
        Submodule.subset_span (Or.inl (Or.inl ⟨⟨α, hgt.le⟩, rfl⟩))
      have hxα_in : x α ∈ Submodule.span ℚ
          (Set.range (fun β : {β : ContOrd // β ≤ γ} ↦ b β.1) ∪
            Set.range (fun β : {β : ContOrd // β < γ} ↦ x β.1) ∪
            Set.range (fun β : {β : ContOrd // β < γ} ↦ y β.1)) :=
        Submodule.subset_span (Or.inl (Or.inr ⟨⟨α, hgt⟩, rfl⟩))
      rcases hpm with h | h
      · rw [h]; exact Submodule.add_mem _ hxα_in hb_in
      · rw [h]; exact Submodule.sub_mem _ hxα_in hb_in

private lemma bern_isBernsteinSet {b x y : ContOrd → ℝ}
    (hx_mem : ∀ α : ContOrd, x α ∈ (Descriptive.bernsteinEnumClosed α).carrier)
    (hy_mem : ∀ α : ContOrd, y α ∈ (Descriptive.bernsteinEnumClosed α).carrier)
    (hCY : Disjoint (Set.range x) (⋃ α : ContOrd, ({y α, x α + b α, x α - b α} : Set ℝ))) :
    Descriptive.IsBernsteinSet
      ((avgOpOmega (Set.range x) (⋃ α : ContOrd, ({y α, x α + b α, x α - b α} : Set ℝ)))ᶜ) := by
  intro F hF hnc
  obtain ⟨α, hα⟩ := Descriptive.surjective_bernsteinEnumClosed ⟨F, hF, hnc⟩
  have hF_eq : (Descriptive.bernsteinEnumClosed α).carrier = F :=
    congrArg Descriptive.UncountableClosedReal.carrier hα
  have hxX : x α ∈
      ((avgOpOmega (Set.range x) (⋃ α : ContOrd, ({y α, x α + b α, x α - b α} : Set ℝ)))ᶜ) :=
    fun hx_avg ↦ Set.disjoint_left.mp (disjoint_avgOpOmega hCY) ⟨α, rfl⟩ hx_avg
  have hyXc : y α ∈
      ((avgOpOmega (Set.range x) (⋃ α : ContOrd, ({y α, x α + b α, x α - b α} : Set ℝ)))ᶜ)ᶜ := by
    rw [compl_compl]
    exact subset_avgOpOmega _ _ (Set.mem_iUnion.mpr ⟨α, Set.mem_insert _ _⟩)
  exact ⟨⟨x α, hF_eq ▸ hx_mem α, hxX⟩, ⟨y α, hF_eq ▸ hy_mem α, hyXc⟩⟩

private lemma bern_y_step_span (b x y : ContOrd → ℝ) (γ : ContOrd) {u : ℝ} {β : ContOrd}
    (hu : u ∈ ({y β, x β + b β, x β - b β} : Set ℝ)) (hβγ : β ≤ γ) :
    let Vy := Submodule.span ℚ (insert (x γ)
      (Set.range (fun δ : {δ : ContOrd // δ ≤ γ} ↦ b δ.1) ∪
        Set.range (fun δ : {δ : ContOrd // δ < γ} ↦ x δ.1) ∪
        Set.range (fun δ : {δ : ContOrd // δ < γ} ↦ y δ.1)))
    ((u = y γ ∧ β = γ) → u - y γ ∈ Vy) ∧ (¬ (u = y γ ∧ β = γ) → u ∈ Vy) := by
  intro Vy
  have hcases : u = y β ∨ u = x β + b β ∨ u = x β - b β := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hu
  have hb_in : b β ∈ Vy :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl (Or.inl ⟨⟨β, hβγ⟩, rfl⟩)))
  have hx_in : x β ∈ Vy := by
    rcases lt_or_eq_of_le hβγ with hlt | rfl
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨⟨β, hlt⟩, rfl⟩)))
    · exact Submodule.subset_span (Set.mem_insert _ _)
  constructor
  · rintro ⟨rfl, _⟩
    simp [Vy.zero_mem]
  · intro hnoty
    rcases hcases with rfl | rfl | rfl
    · have hβlt : β < γ := lt_of_le_of_ne hβγ (fun h ↦ hnoty ⟨congrArg y h, h⟩)
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨⟨β, hβlt⟩, rfl⟩))
    · exact Vy.add_mem hx_in hb_in
    · exact Vy.sub_mem hx_in hb_in

private lemma bern_sup_bounds {leaves : Type} [Fintype leaves]
    (α : ContOrd) (α₀ α₁ : leaves → ContOrd) :
    let S_idx : Finset ContOrd := insert α (Finset.univ.image α₀ ∪ Finset.univ.image α₁)
    let γ : ContOrd := S_idx.sup' ⟨α, Finset.mem_insert_self _ _⟩ id
    α ≤ γ ∧ (∀ f : leaves, α₀ f ≤ γ) ∧ (∀ f : leaves, α₁ f ≤ γ) := by
  refine ⟨Finset.le_sup' id (Finset.mem_insert_self α _), fun f ↦ ?_, fun f ↦ ?_⟩
  · exact Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ f))))
  · exact Finset.le_sup' id (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ f))))

private lemma bern_no_y_at_max {b x y : ContOrd → ℝ}
    (hy_avoid : ∀ α : ContOrd, y α ∉
      (Submodule.span ℚ (insert (x α)
        (Set.range (fun β : {β : ContOrd // β ≤ α} ↦ b β.1) ∪
          Set.range (fun β : {β : ContOrd // β < α} ↦ x β.1) ∪
          Set.range (fun β : {β : ContOrd // β < α} ↦ y β.1))) : Set ℝ))
    {leaves : Type} [Fintype leaves] {α : ContOrd} {u₀ u₁ : leaves → ℝ}
    {α₀ α₁ : leaves → ContOrd}
    (hα₀ : ∀ f : leaves, u₀ f ∈ ({y (α₀ f), x (α₀ f) + b (α₀ f), x (α₀ f) - b (α₀ f)} : Set ℝ))
    (hα₁ : ∀ f : leaves, u₁ f ∈ ({y (α₁ f), x (α₁ f) + b (α₁ f), x (α₁ f) - b (α₁ f)} : Set ℝ))
    (hsum_eq : (((2 * Fintype.card leaves : ℕ) : ℚ) • x α) = ∑ f : leaves, (u₀ f + u₁ f)) :
    let S_idx : Finset ContOrd := insert α (Finset.univ.image α₀ ∪ Finset.univ.image α₁)
    let γ : ContOrd := S_idx.sup' ⟨α, Finset.mem_insert_self _ _⟩ id
    ∀ f : leaves, ¬ (u₀ f = y γ ∧ α₀ f = γ) ∧ ¬ (u₁ f = y γ ∧ α₁ f = γ) := by
  classical
  intro S_idx γ
  obtain ⟨hαγ, hα₀γ, hα₁γ⟩ := bern_sup_bounds α α₀ α₁
  let Vy := Submodule.span ℚ (insert (x γ)
    (Set.range (fun β : {β : ContOrd // β ≤ γ} ↦ b β.1) ∪
      Set.range (fun β : {β : ContOrd // β < γ} ↦ x β.1) ∪
      Set.range (fun β : {β : ContOrd // β < γ} ↦ y β.1)))
  obtain ⟨ky, _, hky0, _, hsub_y⟩ := sum_pair_decomp_mem_span u₀ u₁
    (fun f ↦ u₀ f = y γ ∧ α₀ f = γ) (fun f ↦ u₁ f = y γ ∧ α₁ f = γ)
    (fun f ↦ bern_y_step_span b x y γ (hα₀ f) (hα₀γ f))
    (fun f ↦ bern_y_step_span b x y γ (hα₁ f) (hα₁γ f))
  have hLHS_y : ∑ f : leaves, (u₀ f + u₁ f) ∈ Vy := by
    rw [← hsum_eq]
    refine Vy.smul_mem _ ?_
    rcases lt_or_eq_of_le hαγ with hlt | heq
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨⟨α, hlt⟩, rfl⟩)))
    · rw [heq]
      exact Submodule.subset_span (Set.mem_insert _ _)
  have hky_mem : (ky : ℚ) • y γ ∈ Vy := by
    have h1 : (ky : ℚ) • y γ = ∑ f : leaves, (u₀ f + u₁ f) -
        ((∑ f : leaves, (u₀ f + u₁ f)) - (ky : ℚ) • y γ) := by ring
    rw [h1]
    exact Vy.sub_mem hLHS_y hsub_y
  have hky_zero : ky = 0 :=
    Nat.cast_eq_zero.mp (eq_zero_of_smul_mem_span_rat (hy_avoid γ) hky_mem)
  exact hky0.mp hky_zero

private lemma bern_x_step_span (b x y : ContOrd → ℝ) (γ : ContOrd) {u : ℝ} {β : ContOrd}
    (hu : u ∈ ({y β, x β + b β, x β - b β} : Set ℝ)) (hnoty : ¬ (u = y γ ∧ β = γ))
    (hβγ : β ≤ γ) :
    let Vx := Submodule.span ℚ
      (Set.range (fun δ : {δ : ContOrd // δ ≤ γ} ↦ b δ.1) ∪
        Set.range (fun δ : {δ : ContOrd // δ < γ} ↦ x δ.1) ∪
        Set.range (fun δ : {δ : ContOrd // δ < γ} ↦ y δ.1))
    (β = γ → u - x γ ∈ Vx) ∧ (β ≠ γ → u ∈ Vx) := by
  intro Vx
  have hcases : u = y β ∨ u = x β + b β ∨ u = x β - b β := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hu
  have hb_in : b β ∈ Vx := Submodule.subset_span (Or.inl (Or.inl ⟨⟨β, hβγ⟩, rfl⟩))
  constructor
  · rintro rfl
    rcases hcases with h | rfl | rfl
    · exact absurd ⟨h, rfl⟩ hnoty
    · simpa using hb_in
    · simpa using Vx.neg_mem hb_in
  · intro hneβ
    have hβlt : β < γ := lt_of_le_of_ne hβγ hneβ
    have hx_in : x β ∈ Vx := Submodule.subset_span (Or.inl (Or.inr ⟨⟨β, hβlt⟩, rfl⟩))
    have hy_in : y β ∈ Vx := Submodule.subset_span (Or.inr ⟨⟨β, hβlt⟩, rfl⟩)
    rcases hcases with rfl | rfl | rfl
    · exact hy_in
    · exact Vx.add_mem hx_in hb_in
    · exact Vx.sub_mem hx_in hb_in

private lemma bern_gamma_eq_alpha {b x y : ContOrd → ℝ}
    (hx_avoid : ∀ α : ContOrd, x α ∉
      (Submodule.span ℚ
        (Set.range (fun β : {β : ContOrd // β ≤ α} ↦ b β.1) ∪
          Set.range (fun β : {β : ContOrd // β < α} ↦ x β.1) ∪
          Set.range (fun β : {β : ContOrd // β < α} ↦ y β.1)) : Set ℝ))
    {leaves : Type} [Fintype leaves] {α : ContOrd} {u₀ u₁ : leaves → ℝ}
    {α₀ α₁ : leaves → ContOrd}
    (hα₀ : ∀ f : leaves, u₀ f ∈ ({y (α₀ f), x (α₀ f) + b (α₀ f), x (α₀ f) - b (α₀ f)} : Set ℝ))
    (hα₁ : ∀ f : leaves, u₁ f ∈ ({y (α₁ f), x (α₁ f) + b (α₁ f), x (α₁ f) - b (α₁ f)} : Set ℝ))
    (hsum_eq : (((2 * Fintype.card leaves : ℕ) : ℚ) • x α) = ∑ f : leaves, (u₀ f + u₁ f))
    (hno_y : let S_idx : Finset ContOrd := insert α (Finset.univ.image α₀ ∪ Finset.univ.image α₁)
      let γ : ContOrd := S_idx.sup' ⟨α, Finset.mem_insert_self _ _⟩ id
      ∀ f : leaves, ¬ (u₀ f = y γ ∧ α₀ f = γ) ∧ ¬ (u₁ f = y γ ∧ α₁ f = γ)) :
    let S_idx : Finset ContOrd := insert α (Finset.univ.image α₀ ∪ Finset.univ.image α₁)
    S_idx.sup' ⟨α, Finset.mem_insert_self _ _⟩ id = α := by
  classical
  let S_idx : Finset ContOrd := insert α (Finset.univ.image α₀ ∪ Finset.univ.image α₁)
  have hS_ne : S_idx.Nonempty := ⟨α, Finset.mem_insert_self _ _⟩
  let γ : ContOrd := S_idx.sup' hS_ne id
  change γ = α
  by_contra hne
  obtain ⟨hαγ, hα₀γ, hα₁γ⟩ := bern_sup_bounds α α₀ α₁
  have hlt : α < γ := lt_of_le_of_ne hαγ (Ne.symm hne)
  let Vx := Submodule.span ℚ
    (Set.range (fun β : {β : ContOrd // β ≤ γ} ↦ b β.1) ∪
      Set.range (fun β : {β : ContOrd // β < γ} ↦ x β.1) ∪
      Set.range (fun β : {β : ContOrd // β < γ} ↦ y β.1))
  obtain ⟨kx, _, hkx0, _, hsub_x⟩ := sum_pair_decomp_mem_span u₀ u₁
    (fun f ↦ α₀ f = γ) (fun f ↦ α₁ f = γ)
    (fun f ↦ bern_x_step_span b x y γ (hα₀ f) (hno_y f).1 (hα₀γ f))
    (fun f ↦ bern_x_step_span b x y γ (hα₁ f) (hno_y f).2 (hα₁γ f))
  have hLHS_x : ∑ f : leaves, (u₀ f + u₁ f) ∈ Vx := by
    rw [← hsum_eq]
    exact Vx.smul_mem _ (Submodule.subset_span (Or.inl (Or.inr ⟨⟨α, hlt⟩, rfl⟩)))
  have hkx_mem : (kx : ℚ) • x γ ∈ Vx := by
    have h1 : (kx : ℚ) • x γ = ∑ f : leaves, (u₀ f + u₁ f) -
        ((∑ f : leaves, (u₀ f + u₁ f)) - (kx : ℚ) • x γ) := by ring
    rw [h1]
    exact Vx.sub_mem hLHS_x hsub_x
  have hkx_zero : kx = 0 :=
    Nat.cast_eq_zero.mp (eq_zero_of_smul_mem_span_rat (hx_avoid γ) hkx_mem)
  have hnone : ∀ f : leaves, α₀ f ≠ γ ∧ α₁ f ≠ γ := hkx0.mp hkx_zero
  obtain ⟨δ, hδ, hγδ⟩ := Finset.exists_mem_eq_sup' hS_ne id
  have hγ_mem : γ ∈ S_idx := by simpa [γ, hγδ] using hδ
  simp only [S_idx, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at hγ_mem
  rcases hγ_mem with hγα | ⟨f, hf⟩ | ⟨f, hf⟩
  · exact hne hγα
  · exact (hnone f).1 hf
  · exact (hnone f).2 hf

private lemma bern_backward {A : Set ℝ} (hA : A ⊆ Set.Ici 0) {b x y : ContOrd → ℝ}
    (hb_mem : ∀ α : ContOrd, b α ∈ Set.Ici (0 : ℝ) \ A) (hb_pos : ∀ α : ContOrd, 0 < b α)
    (hx_avoid : ∀ α : ContOrd, x α ∉
      (Submodule.span ℚ
        (Set.range (fun β : {β : ContOrd // β ≤ α} ↦ b β.1) ∪
          Set.range (fun β : {β : ContOrd // β < α} ↦ x β.1) ∪
          Set.range (fun β : {β : ContOrd // β < α} ↦ y β.1)) : Set ℝ))
    (hy_avoid : ∀ α : ContOrd, y α ∉
      (Submodule.span ℚ (insert (x α)
        (Set.range (fun β : {β : ContOrd // β ≤ α} ↦ b β.1) ∪
          Set.range (fun β : {β : ContOrd // β < α} ↦ x β.1) ∪
          Set.range (fun β : {β : ContOrd // β < α} ↦ y β.1))) : Set ℝ))
    (hCY : Disjoint (Set.range x) (⋃ α : ContOrd, ({y α, x α + b α, x α - b α} : Set ℝ)))
    {a : ℝ} (ha : a ∈ A) :
    a ∈ Metric.centerOfDistances
      ((avgOpOmega (Set.range x) (⋃ α : ContOrd, ({y α, x α + b α, x α - b α} : Set ℝ)))ᶜ) := by
  classical
  let C : Set ℝ := Set.range x
  let Y : Set ℝ := ⋃ α : ContOrd, ({y α, x α + b α, x α - b α} : Set ℝ)
  let X : Set ℝ := (avgOpOmega C Y)ᶜ
  rw [Metric.mem_centerOfDistances_real_iff]
  refine ⟨hA ha, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨z, hzX, hzplus, hzminus⟩ := hnot
  have hzplus_avg : z + a ∈ avgOpOmega C Y := by simpa [X] using hzplus
  have hzminus_avg : z - a ∈ avgOpOmega C Y := by simpa [X] using hzminus
  have hz_in_C : z ∈ C := by
    by_contra hzC
    apply hzX
    rw [← avgOp_avgOpOmega hCY, mem_avgOp_iff]
    exact ⟨⟨z + a, hzplus_avg, z - a, hzminus_avg, by ring⟩, hzC⟩
  obtain ⟨α, rfl⟩ := hz_in_C
  obtain ⟨n₀, hn₀⟩ := mem_avgOpOmega_iff.mp hzminus_avg
  obtain ⟨n₁, hn₁⟩ := mem_avgOpOmega_iff.mp hzplus_avg
  let n := max n₀ n₁
  obtain ⟨d₀, hd₀_root, hd₀_mid, hd₀_leaf, _, _⟩ :=
    exists_binaryTree_of_mem_avgOpIter hCY (avgOpIter_mono hCY (le_max_left n₀ n₁) hn₀)
  obtain ⟨d₁, hd₁_root, hd₁_mid, hd₁_leaf, hd₁_avoid, _⟩ :=
    exists_binaryTree_of_mem_avgOpIter hCY (avgOpIter_mono hCY (le_max_right n₀ n₁) hn₁)
  let leaves := Fin n → Bool
  let u₀ : leaves → ℝ := fun f ↦ d₀ ⟨List.ofFn f, (List.length_ofFn (f := f)).le⟩
  let u₁ : leaves → ℝ := fun f ↦ d₁ ⟨List.ofFn f, (List.length_ofFn (f := f)).le⟩
  have hu₀_mem : ∀ f : leaves, u₀ f ∈ Y := fun f ↦ hd₀_leaf (List.ofFn f) List.length_ofFn
  have hu₁_mem : ∀ f : leaves, u₁ f ∈ Y := fun f ↦ hd₁_leaf (List.ofFn f) List.length_ofFn
  choose α₀ hα₀ using fun f : leaves ↦ Set.mem_iUnion.mp (hu₀_mem f)
  choose α₁ hα₁ using fun f : leaves ↦ Set.mem_iUnion.mp (hu₁_mem f)
  have hsum_eq : (((2 * Fintype.card leaves : ℕ) : ℚ) • x α) =
      ∑ f : leaves, (u₀ f + u₁ f) := by
    have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    have h0' : (2 : ℝ) ^ n * (x α - a) = ∑ f : leaves, u₀ f := by
      rw [← hd₀_root, eq_average_sum_of_binaryTree n d₀ hd₀_mid]
      change (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ n * ∑ f : leaves, u₀ f) = ∑ f : leaves, u₀ f
      field_simp
    have h1' : (2 : ℝ) ^ n * (x α + a) = ∑ f : leaves, u₁ f := by
      rw [← hd₁_root, eq_average_sum_of_binaryTree n d₁ hd₁_mid]
      change (2 : ℝ) ^ n * (1 / (2 : ℝ) ^ n * ∑ f : leaves, u₁ f) = ∑ f : leaves, u₁ f
      field_simp
    rw [Rat.smul_def, show Fintype.card leaves = 2 ^ n by simp [leaves]]
    push_cast
    rw [Finset.sum_add_distrib]
    linarith
  let S_idx : Finset ContOrd := insert α (Finset.univ.image α₀ ∪ Finset.univ.image α₁)
  let γ : ContOrd := S_idx.sup' ⟨α, Finset.mem_insert_self _ _⟩ id
  have hno_y := bern_no_y_at_max hy_avoid hα₀ hα₁ hsum_eq
  have hγ_eq_α : γ = α := bern_gamma_eq_alpha hx_avoid hα₀ hα₁ hsum_eq hno_y
  obtain ⟨_, hα₀γ, hα₁γ⟩ := bern_sup_bounds α α₀ α₁
  let Vx := Submodule.span ℚ
    (Set.range (fun β : {β : ContOrd // β ≤ γ} ↦ b β.1) ∪
      Set.range (fun β : {β : ContOrd // β < γ} ↦ x β.1) ∪
      Set.range (fun β : {β : ContOrd // β < γ} ↦ y β.1))
  obtain ⟨kx, _, _, hkxfull, hsub_x⟩ := sum_pair_decomp_mem_span u₀ u₁
    (fun f ↦ α₀ f = γ) (fun f ↦ α₁ f = γ)
    (fun f ↦ bern_x_step_span b x y γ (hα₀ f) (hno_y f).1 (hα₀γ f))
    (fun f ↦ bern_x_step_span b x y γ (hα₁ f) (hno_y f).2 (hα₁γ f))
  have hdiff_mem : (((2 * Fintype.card leaves : ℤ) - (kx : ℤ)) : ℚ) • x γ ∈ Vx := by
    have h1 : (((2 * Fintype.card leaves : ℤ) - (kx : ℤ)) : ℚ) • x γ =
        (∑ f : leaves, (u₀ f + u₁ f)) - (kx : ℚ) • x γ := by
      rw [← hsum_eq, hγ_eq_α]; simp [sub_smul]
    exact h1 ▸ hsub_x
  have hkx_eq : kx = 2 * Fintype.card leaves := by
    have hz : ((2 * Fintype.card leaves : ℕ) : ℚ) = (kx : ℚ) := by
      simpa using sub_eq_zero.mp (eq_zero_of_smul_mem_span_rat (hx_avoid γ) hdiff_mem)
    exact (Nat.cast_injective hz).symm
  have hall := hkxfull.mp hkx_eq
  have hd₁_pair : ∀ (s : List Bool) (hs : s.length = n),
      d₁ ⟨s, hs.le⟩ = x γ - b γ ∨ d₁ ⟨s, hs.le⟩ = x γ + b γ := by
    intro s hs
    let f : leaves := fun i ↦ s[i.1]'(hs.symm ▸ i.2)
    have hf_list : List.ofFn f = s :=
      List.ext_getElem (by simp [hs]) fun i _ _ ↦ by simp [f]
    have hmem := hα₁ f
    have hαf : α₁ f = γ := (hall f).2
    rw [hαf] at hmem
    have hu_eq : u₁ f = d₁ ⟨s, hs.le⟩ := by dsimp [u₁]; congr 2
    rw [hu_eq] at hmem
    rcases hmem with hy_eq | hpm
    · exact absurd ⟨hu_eq.trans hy_eq, hαf⟩ (hno_y f).2
    · rcases hpm with hplus | hminus
      · exact Or.inr hplus
      · exact Or.inl (by simpa [Set.mem_singleton_iff] using hminus)
  have hxγC : x γ ∈ C := ⟨γ, rfl⟩
  have hd₁_const := binaryTree_const_of_subset_pair hxγC hd₁_mid hd₁_pair hd₁_avoid
  have hxγ_root : d₁ ⟨[], Nat.zero_le n⟩ = x γ + a := by rw [hd₁_root, hγ_eq_α]
  rcases hd₁_const with hleft | hright
  · have : x γ + a = x γ - b γ := hxγ_root.symm.trans (hleft ⟨[], Nat.zero_le n⟩)
    have : 0 < b γ := hb_pos γ
    have : 0 ≤ a := hA ha
    linarith
  · have hab : a = b γ := by
      have : x γ + a = x γ + b γ := hxγ_root.symm.trans (hright ⟨[], Nat.zero_le n⟩)
      linarith
    exact (hb_mem γ).2 (hab ▸ ha)

/-- For any subset `A ⊆ [0, ∞)` with `0 ∈ A`, there exists a Bernstein set `X ⊆ ℝ` whose center of
distances equals `A`. -/
theorem exists_bernsteinSet_centerOfDistances_eq {A : Set ℝ} (hA0 : (0 : ℝ) ∈ A)
    (hA : A ⊆ Set.Ici 0) :
    ∃ X : Set ℝ, Descriptive.IsBernsteinSet X ∧ Metric.centerOfDistances X = A := by
  classical
  by_cases hfull : A = Set.Ici 0
  · rw [hfull]
    exact exists_bernsteinSet_centerOfDistances_Ici
  · let B : Set ℝ := Set.Ici (0 : ℝ) \ A
    have hB_ne : B.Nonempty := by
      by_contra hB_emp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hB_emp
      exact hfull (Subset.antisymm hA hB_emp)
    have hB_le : #B ≤ #ContOrd := by
      rw [Cardinal.mk_ord_toType 𝔠]
      exact (Cardinal.mk_set_le B).trans_eq Cardinal.mk_real
    obtain ⟨f⟩ := (Cardinal.le_def B ContOrd).mp hB_le
    let : Nonempty B := hB_ne.to_subtype
    let g : ContOrd → B := Function.invFun f
    have hg_surj : Function.Surjective g := Function.invFun_surjective f.injective
    let b : ContOrd → ℝ := fun α ↦ (g α).1
    have hb_mem : ∀ α : ContOrd, b α ∈ B := fun α ↦ (g α).2
    have hb_surj : ∀ r ∈ B, ∃ α : ContOrd, b α = r := fun r hr ↦ by
      obtain ⟨α, hα⟩ := hg_surj ⟨r, hr⟩
      exact ⟨α, congrArg Subtype.val hα⟩
    have hb_ne_zero : ∀ α : ContOrd, b α ≠ 0 := fun α h0 ↦ (hb_mem α).2 (h0 ▸ hA0)
    have hb_pos : ∀ α : ContOrd, 0 < b α := fun α ↦ lt_of_le_of_ne (hb_mem α).1 (hb_ne_zero α).symm
    let pairs : ContOrd → ℝ × ℝ := WellFoundedLT.fix (bernStep b)
    have hpairs_eq : ∀ α : ContOrd, pairs α = bernStep b α (fun β _ ↦ pairs β) :=
      fun α ↦ WellFoundedLT.fix_eq (bernStep b) α
    let x : ContOrd → ℝ := fun α ↦ (pairs α).1
    let y : ContOrd → ℝ := fun α ↦ (pairs α).2
    have hx_mem : ∀ α : ContOrd, x α ∈ (Descriptive.bernsteinEnumClosed α).carrier := fun α ↦ by
      simpa [x, hpairs_eq α] using (bernStep_spec b α (fun β _ ↦ pairs β)).1
    have hx_avoid : ∀ α : ContOrd, x α ∉
        (Submodule.span ℚ
          (Set.range (fun β : {β : ContOrd // β ≤ α} ↦ b β.1) ∪
            Set.range (fun β : {β : ContOrd // β < α} ↦ x β.1) ∪
            Set.range (fun β : {β : ContOrd // β < α} ↦ y β.1)) : Set ℝ) := fun α ↦ by
      simpa [x, y, hpairs_eq α] using (bernStep_spec b α (fun β _ ↦ pairs β)).2.1
    have hy_mem : ∀ α : ContOrd, y α ∈ (Descriptive.bernsteinEnumClosed α).carrier := fun α ↦ by
      simpa [y, hpairs_eq α] using (bernStep_spec b α (fun β _ ↦ pairs β)).2.2.1
    have hy_avoid : ∀ α : ContOrd, y α ∉
        (Submodule.span ℚ (insert (x α)
          (Set.range (fun β : {β : ContOrd // β ≤ α} ↦ b β.1) ∪
            Set.range (fun β : {β : ContOrd // β < α} ↦ x β.1) ∪
            Set.range (fun β : {β : ContOrd // β < α} ↦ y β.1))) : Set ℝ) := fun α ↦ by
      simpa [x, y, hpairs_eq α] using (bernStep_spec b α (fun β _ ↦ pairs β)).2.2.2
    let C : Set ℝ := Set.range x
    let Y : Set ℝ := ⋃ α : ContOrd, ({y α, x α + b α, x α - b α} : Set ℝ)
    let X : Set ℝ := (avgOpOmega C Y)ᶜ
    have hCY : Disjoint C Y := bern_disjoint hb_ne_zero hx_avoid hy_avoid
    have hCX : C ⊆ X := fun z hzC hz_avg ↦ Set.disjoint_left.mp (disjoint_avgOpOmega hCY) hzC hz_avg
    refine ⟨X, bern_isBernsteinSet hx_mem hy_mem hCY, ?_⟩
    ext a
    constructor
    · intro ha
      rw [Metric.mem_centerOfDistances_real_iff] at ha
      by_contra haA
      obtain ⟨α, hα⟩ := hb_surj a ⟨ha.1, haA⟩
      have hplus : x α + a ∉ X := by
        rw [Set.notMem_compl_iff]
        exact subset_avgOpOmega C Y (Set.mem_iUnion.mpr ⟨α, by simp [hα]⟩)
      have hminus : x α - a ∉ X := by
        rw [Set.notMem_compl_iff]
        exact subset_avgOpOmega C Y (Set.mem_iUnion.mpr ⟨α, by simp [hα]⟩)
      rcases ha.2 (x α) (hCX ⟨α, rfl⟩) with h1 | h2
      · exact hplus h1
      · exact hminus h2
    · exact fun ha ↦ bern_backward hA hb_mem hb_pos hx_avoid hy_avoid hCY ha

end Thm2

end Real

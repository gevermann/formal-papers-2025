module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetiana Manzhos, Tetiana Ianevych, Olga
   Melnyk, "Average Precision at Cutoff k under Random Rankings: Expectation and Variance",
   arXiv:2511.02571 (v1), https://arxiv.org/abs/2511.02571. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02571.Defs
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Papers.arxiv_2511_02571.WithoutReplacementMoments
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hypergeometric and Permutation Bridges for Offline Evaluation

This module connects the uniform $m$-subset relevance model `worMeasure N m` in Section 3 of
Manzhos, Ianevych, and Melnyk (`arXiv:2511.02571v1`) to the hypergeometric distribution and to
uniformly random permutations of $\mathrm{Fin}\ N$.

## Main declarations
- `map_prefixCount_worMeasure_eq_hypergeometric`: the prefix relevance count
  $\sum_{j=1}^i I_j$ pushes forward to `TauCeti.Probability.hypergeometricMeasure N m i`.
- `map_permRelevantSet_permMeasure_eq_worMeasure`: the uniform permutation ranking model pushes
  forward to `worMeasure N m`.

## Source correspondence
- `map_prefixCount_worMeasure_eq_hypergeometric`, `map_permRelevantSet_permMeasure_eq_worMeasure`:
  `ManzhosIanevychMelnyk.tex` Section 3, lines 157–167.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2511_02571

open MeasureTheory Finset
open scoped ENNReal

public section

private lemma card_worSubsets_prefix_eq {N m i k : ℕ}
    (hiN : i ≤ N) (hkm : k ≤ m) :
    #{S ∈ worSubsets N m | #{j ∈ Finset.Icc 1 i | j ∈ S} = k} =
      i.choose k * (N - i).choose (m - k) := by
  have hbij :
      #{S ∈ worSubsets N m | #{j ∈ Finset.Icc 1 i | j ∈ S} = k} =
        ((Finset.Icc 1 i).powersetCard k ×ˢ
          (Finset.Icc (i + 1) N).powersetCard (m - k)).card := by
    refine Finset.card_bij
      (fun S _ ↦ (S ∩ Finset.Icc 1 i, S ∩ Finset.Icc (i + 1) N)) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, worSubsets_def, Finset.mem_powersetCard] at hS
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      have hfilter : #{j ∈ Finset.Icc 1 i | j ∈ S} = (S ∩ Finset.Icc 1 i).card := by
        congr 1
        ext x
        simp [and_comm]
      have hdisj : Disjoint (S ∩ Finset.Icc 1 i) (S ∩ Finset.Icc (i + 1) N) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_inter, Finset.mem_Icc] at hx1 hx2
        omega
      have hunion : (S ∩ Finset.Icc 1 i) ∪ (S ∩ Finset.Icc (i + 1) N) = S := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Icc]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          have hxN := Finset.mem_Icc.mp (hS.1.1 hx)
          by_cases hxi : x ≤ i
          · exact Or.inl ⟨hx, hxN.1, hxi⟩
          · exact Or.inr ⟨hx, by omega, hxN.2⟩
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [← hfilter, hS.2, hunion, hS.1.2] at hsum
      dsimp only
      refine ⟨⟨Finset.inter_subset_right, by rw [← hfilter, hS.2]⟩,
        ⟨Finset.inter_subset_right, by omega⟩⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, worSubsets_def, Finset.mem_powersetCard] at hS₁ hS₂
      have heq1 := congrArg Prod.fst heq
      have heq2 := congrArg Prod.snd heq
      dsimp only at heq1 heq2
      have hunion1 : (S₁ ∩ Finset.Icc 1 i) ∪ (S₁ ∩ Finset.Icc (i + 1) N) = S₁ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Icc]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          have hxN := Finset.mem_Icc.mp (hS₁.1.1 hx)
          by_cases hxi : x ≤ i
          · exact Or.inl ⟨hx, hxN.1, hxi⟩
          · exact Or.inr ⟨hx, by omega, hxN.2⟩
      have hunion2 : (S₂ ∩ Finset.Icc 1 i) ∪ (S₂ ∩ Finset.Icc (i + 1) N) = S₂ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Icc]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          have hxN := Finset.mem_Icc.mp (hS₂.1.1 hx)
          by_cases hxi : x ≤ i
          · exact Or.inl ⟨hx, hxN.1, hxi⟩
          · exact Or.inr ⟨hx, by omega, hxN.2⟩
      rw [← hunion1, ← hunion2, heq1, heq2]
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
      have hdisj : Disjoint p.1 p.2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := Finset.mem_Icc.mp (hp.1.1 hx1)
        have h2 := Finset.mem_Icc.mp (hp.2.1 hx2)
        omega
      refine ⟨p.1 ∪ p.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, worSubsets_def, Finset.mem_powersetCard]
        have hsub : p.1 ∪ p.2 ⊆ Finset.Icc 1 N := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · have h1 := Finset.mem_Icc.mp (hp.1.1 hx1)
            exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
          · have h2 := Finset.mem_Icc.mp (hp.2.1 hx2)
            exact Finset.mem_Icc.mpr ⟨by omega, h2.2⟩
        have hcard : (p.1 ∪ p.2).card = m := by
          rw [Finset.card_union_of_disjoint hdisj, hp.1.2, hp.2.2, Nat.add_sub_of_le hkm]
        have hpref : #{j ∈ Finset.Icc 1 i | j ∈ p.1 ∪ p.2} = k := by
          have hset : {j ∈ Finset.Icc 1 i | j ∈ p.1 ∪ p.2} = p.1 := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨hxI, hx1 | hx2⟩
              · exact hx1
              · have h1 := Finset.mem_Icc.mp hxI
                have h2 := Finset.mem_Icc.mp (hp.2.1 hx2)
                omega
            · intro hx1
              exact ⟨hp.1.1 hx1, Or.inl hx1⟩
          rw [hset, hp.1.2]
        exact ⟨⟨hsub, hcard⟩, hpref⟩
      · ext1
        · dsimp only
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hx1 | hx2, hxI⟩
            · exact hx1
            · have h1 := Finset.mem_Icc.mp hxI
              have h2 := Finset.mem_Icc.mp (hp.2.1 hx2)
              omega
          · intro hx1
            exact ⟨Or.inl hx1, hp.1.1 hx1⟩
        · dsimp only
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hx1 | hx2, hxI⟩
            · have h1 := Finset.mem_Icc.mp (hp.1.1 hx1)
              have h2 := Finset.mem_Icc.mp hxI
              omega
            · exact hx2
          · intro hx2
            exact ⟨Or.inr hx2, hp.2.1 hx2⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Nat.card_Icc, Nat.add_sub_cancel, Nat.card_Icc]
  have hsub : N + 1 - (i + 1) = N - i := by omega
  rw [hsub]

private lemma choose_hypergeometric_symm {N m i k : ℕ}
    (hmN : m ≤ N) (hiN : i ≤ N) (hki : k ≤ i) (hkm : k ≤ m) :
    i.choose k * (N - i).choose (m - k) * N.choose i =
      m.choose k * (N - m).choose (i - k) * N.choose m := by
  by_cases hmi : m - k ≤ N - i
  · have him : i - k ≤ N - m := by omega
    have h1 := Nat.choose_mul (n := N) (k := i) (s := k) hki
    have h2 := Nat.choose_mul (n := N) (k := m) (s := k) hkm
    have h3 := Nat.choose_mul (n := N - k) (k := (i - k) + (m - k)) (s := i - k) (by omega)
    have h4 := Nat.choose_mul (n := N - k) (k := (m - k) + (i - k)) (s := m - k) (by omega)
    have hsub1 : N - k - (i - k) = N - i := by omega
    have hsub2 : N - k - (m - k) = N - m := by omega
    have hsub3 : (i - k) + (m - k) - (i - k) = m - k := by omega
    have hsub4 : (m - k) + (i - k) - (m - k) = i - k := by omega
    rw [hsub1, hsub3] at h3
    rw [hsub2, hsub4] at h4
    have hcomm : ((m - k) + (i - k)).choose (i - k) =
        ((m - k) + (i - k)).choose (m - k) := Nat.choose_symm_add.symm
    calc
      i.choose k * (N - i).choose (m - k) * N.choose i
        = (N.choose i * i.choose k) * (N - i).choose (m - k) := by ring
      _ = N.choose k * ((N - k).choose (i - k) * (N - i).choose (m - k)) := by rw [h1]; ring
      _ = N.choose k * ((N - k).choose ((i - k) + (m - k)) *
            ((i - k) + (m - k)).choose (i - k)) := by rw [← h3]
      _ = N.choose k * ((N - k).choose ((m - k) + (i - k)) *
            ((m - k) + (i - k)).choose (m - k)) := by rw [Nat.add_comm (i - k) (m - k), hcomm]
      _ = N.choose k * ((N - k).choose (m - k) * (N - m).choose (i - k)) := by rw [h4]
      _ = (N.choose m * m.choose k) * (N - m).choose (i - k) := by rw [h2]; ring
      _ = m.choose k * (N - m).choose (i - k) * N.choose m := by ring
  · have him : N - m < i - k := by omega
    rw [Nat.choose_eq_zero_of_lt (by omega : N - i < m - k),
      Nat.choose_eq_zero_of_lt him]
    ring

/-- The number of relevant items among the first `i` ranks under `worMeasure N m` follows the
hypergeometric distribution `TauCeti.Probability.hypergeometricMeasure N m i`. -/
theorem map_prefixCount_worMeasure_eq_hypergeometric {N m i : ℕ} (hmN : m ≤ N) (hiN : i ≤ N) :
    (worMeasure N m).map (fun S ↦ #{j ∈ Finset.Icc 1 i | j ∈ S}) =
      TauCeti.Probability.hypergeometricMeasure N m i := by
  classical
  refine Measure.ext_iff_singleton.mpr fun k ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton k),
    worMeasure_def, Measure.uniformOfFinset_apply, card_worSubsets,
    TauCeti.Probability.hypergeometricMeasure_singleton hmN k]
  have hpre :
      #{S ∈ worSubsets N m | S ∈ (fun S ↦ #{j ∈ Finset.Icc 1 i | j ∈ S}) ⁻¹' {k}} =
        #{S ∈ worSubsets N m | #{j ∈ Finset.Icc 1 i | j ∈ S} = k} := by
    congr 1
    ext S
    simp
  rw [hpre]
  by_cases hki : k ≤ i
  · rw [TauCeti.Probability.hypergeometricWeight_of_le hki]
    by_cases hkm : k ≤ m
    · rw [card_worSubsets_prefix_eq hiN hkm]
      have hNi : (N.choose i : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hiN).ne'
      have hNi_top : (N.choose i : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hNm : (N.choose m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmN).ne'
      have hNm_top : (N.choose m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [ENNReal.div_eq_div_iff hNi hNi_top hNm hNm_top]
      norm_cast
      rw [mul_comm (N.choose i), mul_comm (N.choose m)]
      exact choose_hypergeometric_symm hmN hiN hki hkm
    · have hempty : #{S ∈ worSubsets N m | #{j ∈ Finset.Icc 1 i | j ∈ S} = k} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro S hS hpref
        simp only [worSubsets_def, Finset.mem_powersetCard] at hS
        have hsub : {j ∈ Finset.Icc 1 i | j ∈ S} ⊆ S := fun x hx ↦ (Finset.mem_filter.mp hx).2
        have hle := Finset.card_le_card hsub
        omega
      simp [hempty, Nat.choose_eq_zero_of_lt (by omega : m < k)]
  · rw [TauCeti.Probability.hypergeometricWeight_of_not_le hki]
    have hempty : #{S ∈ worSubsets N m | #{j ∈ Finset.Icc 1 i | j ∈ S} = k} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S _ hpref
      have hle : #{j ∈ Finset.Icc 1 i | j ∈ S} ≤ i := by
        calc
          #{j ∈ Finset.Icc 1 i | j ∈ S} ≤ (Finset.Icc 1 i).card := Finset.card_filter_le _ _
          _ = i := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      omega
    simp [hempty]

private lemma permRelevantSet_mem_worSubsets {N m : ℕ} (hmN : m ≤ N) (σ : Equiv.Perm (Fin N)) :
    permRelevantSet N m σ ∈ worSubsets N m := by
  rw [worSubsets_def, Finset.mem_powersetCard, permRelevantSet_def]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨by omega, idx.2⟩
  · rw [Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (Nat.succ.inj hab))]
    have hbij :
        #{idx : Fin N | (σ idx).1 < m} = (Finset.range m).card := by
      refine Finset.card_bij (fun idx _ ↦ (σ idx).1) ?_ ?_ ?_
      · intro idx hidx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hidx).2
      · intro a _ b _ hab
        exact σ.injective (Fin.ext hab)
      · intro r hr
        have hrm : r < m := Finset.mem_range.mp hr
        refine ⟨σ.symm ⟨r, by omega⟩, ?_, ?_⟩
        · simp [hrm]
        · simp
    rw [hbij, Finset.card_range]

private lemma card_perm_fiber_eq {N m : ℕ} {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ∈ worSubsets N m) (hS₂ : S₂ ∈ worSubsets N m) :
    #{σ : Equiv.Perm (Fin N) | permRelevantSet N m σ = S₁} =
      #{σ : Equiv.Perm (Fin N) | permRelevantSet N m σ = S₂} := by
  simp only [worSubsets_def, Finset.mem_powersetCard] at hS₁ hS₂
  let T₁ : Finset (Fin N) := Finset.univ.filter fun idx : Fin N ↦ idx.1 + 1 ∈ S₁
  let T₂ : Finset (Fin N) := Finset.univ.filter fun idx : Fin N ↦ idx.1 + 1 ∈ S₂
  have hT₁_card : T₁.card = m := by
    have himg : T₁.image (fun idx : Fin N ↦ idx.1 + 1) = S₁ := by
      ext x
      simp only [T₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨idx, hidx, rfl⟩
        exact hidx
      · intro hx
        have hxI := Finset.mem_Icc.mp (hS₁.1 hx)
        refine ⟨⟨x - 1, by omega⟩, ?_, Nat.sub_add_cancel hxI.1⟩
        rwa [Nat.sub_add_cancel hxI.1]
    rw [← himg, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (Nat.succ.inj hab))] at hS₁
    exact hS₁.2
  have hT₂_card : T₂.card = m := by
    have himg : T₂.image (fun idx : Fin N ↦ idx.1 + 1) = S₂ := by
      ext x
      simp only [T₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨idx, hidx, rfl⟩
        exact hidx
      · intro hx
        have hxI := Finset.mem_Icc.mp (hS₂.1 hx)
        refine ⟨⟨x - 1, by omega⟩, ?_, Nat.sub_add_cancel hxI.1⟩
        rwa [Nat.sub_add_cancel hxI.1]
    rw [← himg, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (Nat.succ.inj hab))] at hS₂
    exact hS₂.2
  have hcT₁_card : (Finset.univ \ T₁ : Finset (Fin N)).card = N - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hT₁_card]
  have hcT₂_card : (Finset.univ \ T₂ : Finset (Fin N)).card = N - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hT₂_card]
  have e₁ : T₁ ≃ T₂ := Fintype.equivOfCardEq (by simp [hT₁_card, hT₂_card])
  have e₂ : (Finset.univ \ T₁ : Finset (Fin N)) ≃ (Finset.univ \ T₂ : Finset (Fin N)) :=
    Fintype.equivOfCardEq (by simp [hT₁_card, hT₂_card])
  let τ : Equiv.Perm (Fin N) :=
    { toFun := fun idx ↦ if h : idx ∈ T₁ then (e₁ ⟨idx, h⟩).1
        else (e₂ ⟨idx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx, h⟩⟩).1
      invFun := fun idx ↦ if h : idx ∈ T₂ then (e₁.symm ⟨idx, h⟩).1
        else (e₂.symm ⟨idx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx, h⟩⟩).1
      left_inv := fun idx ↦ by
        by_cases h : idx ∈ T₁
        · have h2 : (e₁ ⟨idx, h⟩).1 ∈ T₂ := (e₁ ⟨idx, h⟩).2
          simp [h, h2]
        · have h2 : (e₂ ⟨idx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx, h⟩⟩).1 ∉ T₂ :=
            (Finset.mem_sdiff.mp (e₂ ⟨idx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx, h⟩⟩).2).2
          simp [h, h2]
      right_inv := fun idx ↦ by
        by_cases h : idx ∈ T₂
        · have h1 : (e₁.symm ⟨idx, h⟩).1 ∈ T₁ := (e₁.symm ⟨idx, h⟩).2
          simp [h, h1]
        · have h1 : (e₂.symm ⟨idx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx, h⟩⟩).1 ∉ T₁ :=
            (Finset.mem_sdiff.mp
              (e₂.symm ⟨idx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx, h⟩⟩).2).2
          simp [h, h1] }
  have hτ_mem : ∀ idx : Fin N, (τ idx).1 + 1 ∈ S₂ ↔ idx.1 + 1 ∈ S₁ := by
    intro idx
    by_cases h : idx ∈ T₁
    · have h2 : (e₁ ⟨idx, h⟩).1 ∈ T₂ := (e₁ ⟨idx, h⟩).2
      have hS1' : idx.1 + 1 ∈ S₁ := (Finset.mem_filter.mp h).2
      have hS2' : (e₁ ⟨idx, h⟩).1.1 + 1 ∈ S₂ := (Finset.mem_filter.mp h2).2
      simp [τ, h, hS1', hS2']
    · have h2 : (e₂ ⟨idx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx, h⟩⟩).1 ∉ T₂ :=
        (Finset.mem_sdiff.mp (e₂ ⟨idx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx, h⟩⟩).2).2
      have hS1' : idx.1 + 1 ∉ S₁ := by simpa [T₁] using h
      have hS2' : (e₂ ⟨idx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ idx, h⟩⟩).1.1 + 1 ∉ S₂ := by
        simpa [T₂] using h2
      simp [τ, h, hS1', hS2']
  refine Finset.card_bij (fun σ _ ↦ σ * τ⁻¹) ?_ ?_ ?_
  · intro σ hσ
    have hσ1 : permRelevantSet N m σ = S₁ := (Finset.mem_filter.mp hσ).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    ext x
    simp only [permRelevantSet_def, Finset.mem_image, Equiv.Perm.coe_mul, Function.comp_apply]
    constructor
    · rintro ⟨idx, hlt, rfl⟩
      have hlt' : (σ (τ⁻¹ idx)).1 < m := (Finset.mem_filter.mp hlt).2
      have hmem1 : (τ⁻¹ idx).1 + 1 ∈ permRelevantSet N m σ := by
        rw [permRelevantSet_def]
        exact Finset.mem_image.mpr ⟨τ⁻¹ idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, rfl⟩
      rw [hσ1, ← hτ_mem (τ⁻¹ idx)] at hmem1
      simpa using hmem1
    · intro hx
      have hxI := Finset.mem_Icc.mp (hS₂.1 hx)
      let idx : Fin N := ⟨x - 1, by omega⟩
      have hidx : idx.1 + 1 ∈ S₂ := by simpa [idx, Nat.sub_add_cancel hxI.1] using hx
      have hidx1 : (τ⁻¹ idx).1 + 1 ∈ permRelevantSet N m σ := by
        rw [hσ1, ← hτ_mem (τ⁻¹ idx)]
        simpa using hidx
      rw [permRelevantSet_def] at hidx1
      obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hidx1
      have hj_fin : j = τ⁻¹ idx := Fin.ext (Nat.succ.inj hj_eq)
      rw [hj_fin] at hj
      refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, ?_⟩
      simp [idx, Nat.sub_add_cancel hxI.1]
  · intro σ₁ _ σ₂ _ heq
    exact mul_right_cancel heq
  · intro σ' hσ'
    have hσ2 : permRelevantSet N m σ' = S₂ := (Finset.mem_filter.mp hσ').2
    refine ⟨σ' * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_right σ' τ⟩
    ext x
    simp only [permRelevantSet_def, Finset.mem_image, Equiv.Perm.coe_mul, Function.comp_apply]
    constructor
    · rintro ⟨idx, hlt, rfl⟩
      have hlt' : (σ' (τ idx)).1 < m := (Finset.mem_filter.mp hlt).2
      have hmem2 : (τ idx).1 + 1 ∈ permRelevantSet N m σ' := by
        rw [permRelevantSet_def]
        exact Finset.mem_image.mpr ⟨τ idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, rfl⟩
      rw [hσ2, hτ_mem idx] at hmem2
      exact hmem2
    · intro hx
      have hxI := Finset.mem_Icc.mp (hS₁.1 hx)
      let idx : Fin N := ⟨x - 1, by omega⟩
      have hidx : (τ idx).1 + 1 ∈ permRelevantSet N m σ' := by
        rw [hσ2, hτ_mem idx]
        simpa [idx, Nat.sub_add_cancel hxI.1] using hx
      rw [permRelevantSet_def] at hidx
      obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp hidx
      have hj_fin : j = τ idx := Fin.ext (Nat.succ.inj hj_eq)
      rw [hj_fin] at hj
      refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, ?_⟩
      simp [idx, Nat.sub_add_cancel hxI.1]

/-- Pushing forward the uniform measure `permMeasure N` on permutations of `Fin N` along
`permRelevantSet N m` yields `worMeasure N m`. -/
theorem map_permRelevantSet_permMeasure_eq_worMeasure {N m : ℕ} (hmN : m ≤ N) :
    @Measure.map _ _ ⊤ _ (permRelevantSet N m) (permMeasure N) = worMeasure N m := by
  classical
  refine Measure.ext_iff_singleton.mpr fun S ↦ ?_
  rw [@Measure.map_apply _ _ ⊤ _ _ _ (fun _ _ ↦ trivial) {S} (MeasurableSet.singleton S),
    permMeasure_def, @Measure.uniformOfFinset_apply _ ⊤, worMeasure_def,
    Measure.uniformOfFinset_apply_singleton]
  have hpre :
      #{σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))) |
        σ ∈ permRelevantSet N m ⁻¹' {S}} =
        #{σ : Equiv.Perm (Fin N) | permRelevantSet N m σ = S} := by
    congr 1
    ext σ
    simp
  rw [hpre]
  split_ifs with hS
  · have hpart :
        (Finset.univ : Finset (Equiv.Perm (Fin N))).card =
          ∑ T ∈ worSubsets N m, #{σ : Equiv.Perm (Fin N) | permRelevantSet N m σ = T} := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp [permRelevantSet_mem_worSubsets hmN σ]
      · intro T₁ _ T₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum :
        (∑ T ∈ worSubsets N m, #{σ : Equiv.Perm (Fin N) | permRelevantSet N m σ = T}) =
          (worSubsets N m).card * #{σ : Equiv.Perm (Fin N) | permRelevantSet N m σ = S} := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun T hT ↦ card_perm_fiber_eq hT hS
    rw [div_eq_mul_inv, hpart, hsum, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (worSubsets_nonempty hmN).card_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top _))]
    have hc_pos : 0 < #{σ : Equiv.Perm (Fin N) | permRelevantSet N m σ = S} := by
      have huniv_pos : 0 < (Finset.univ : Finset (Equiv.Perm (Fin N))).card := Fintype.card_pos
      rw [hpart, hsum] at huniv_pos
      exact Nat.pos_of_mul_pos_left huniv_pos
    rw [mul_comm (((worSubsets N m).card : ℝ≥0∞)⁻¹), ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hc_pos.ne') (ENNReal.natCast_ne_top _), one_mul]
  · have hempty : #{σ : Equiv.Perm (Fin N) | permRelevantSet N m σ = S} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _ hEq
      exact hS (hEq ▸ permRelevantSet_mem_worSubsets hmN σ)
    simp [hempty]


end

end Papers.arxiv_2511_02571

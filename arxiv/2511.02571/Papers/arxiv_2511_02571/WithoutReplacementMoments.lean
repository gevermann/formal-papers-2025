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
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint Indicator Moments for Sampling Without Replacement

This module establishes probability normalization, square-integrability, and one- through
four-point joint relevance indicator expectations for the offline sampling-without-replacement
model (`worMeasure N m`) in Manzhos, Ianevych, and Melnyk (`arXiv:2511.02571v1`, Section 3).

## Main declarations
- `isProbabilityMeasure_worMeasure`, `isProbabilityMeasure_permMeasure`: probability measure
  normalization on $m$-subsets of $\{1, \dots, N\}$ and permutations of $\mathrm{Fin}\ N$.
- `memLp_worMeasure`, `integrable_worMeasure`: $L^2$ and Bochner integrability on `worMeasure`.
- `integral_worRel`, `integral_worRel_mul`, `integral_worRel_mul₃`, `integral_worRel_mul₄`:
  one- through four-point joint relevance indicator expectations under `worMeasure`.

## Source correspondence
- `integral_worRel`, `integral_worRel_mul`, `integral_worRel_mul₃`, `integral_worRel_mul₄`:
  `ManzhosIanevychMelnyk.tex` Section 3, lines 161–167, 299, 353, 361.

## Formalization Notes
None.
-/

namespace Papers.arxiv_2511_02571

open MeasureTheory Finset
open scoped ENNReal

public section

private lemma isProbabilityMeasure_uniformOfFinset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Finset α} (hs : s.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  rw [isProbabilityMeasure_iff, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hs.card_pos.ne') (ENNReal.natCast_ne_top _)

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (h : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (h : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂μ i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (h a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure s μ f fun i hi ↦ h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

private lemma integral_uniformOfFinset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (f : α → ℝ) :
    ∫ x, f x ∂Measure.uniformOfFinset s = (∑ x ∈ s, f x) / (s.card : ℝ) := by
  by_cases hs : s.Nonempty
  · rw [Measure.uniformOfFinset, integral_finset_sum_measure]
    · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        smul_eq_mul, inv_mul_eq_div, ← Finset.sum_div]
    · intro a _
      exact Integrable.smul_measure (integrable_dirac (by simp))
        (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr hs.card_pos)).ne
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    simp [Measure.uniformOfFinset]

private lemma memLp_uniformOfFinset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    MemLp f 2 (Measure.uniformOfFinset s) := by
  have hprob : IsProbabilityMeasure (Measure.uniformOfFinset s) :=
    isProbabilityMeasure_uniformOfFinset hs
  have haesm : AEStronglyMeasurable f (Measure.uniformOfFinset s) := by
    rw [Measure.uniformOfFinset]
    exact (integrable_finset_sum_measure s _ f fun a _ ↦
      Integrable.smul_measure (integrable_dirac (by simp))
        (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr hs.card_pos)).ne).aestronglyMeasurable
  refine MemLp.of_bound haesm (∑ a ∈ s, ‖f a‖) ?_
  rw [ae_iff]
  have hzero : (Measure.uniformOfFinset s) {x | x ∉ s} = 0 := by
    rw [Measure.uniformOfFinset_apply]
    simp
  refine measure_mono_null (fun x hx ↦ ?_) hzero
  simp only [Set.mem_ofPred_eq, not_le] at hx
  intro hxs
  exact not_lt_of_ge (Finset.single_le_sum (fun a _ ↦ norm_nonneg (f a)) hxs) hx

/-- Cardinality of `worSubsets N m` is $\binom{N}{m}$. -/
lemma card_worSubsets (N m : ℕ) : (worSubsets N m).card = N.choose m := by
  rw [worSubsets_def, Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]

/-- Nonemptiness of `worSubsets N m` whenever `m ≤ N`. -/
lemma worSubsets_nonempty {N m : ℕ} (hmN : m ≤ N) : (worSubsets N m).Nonempty :=
  Finset.card_pos.mp (by rw [card_worSubsets]; exact Nat.choose_pos hmN)

/-- The uniform measure `worMeasure N m` on `m`-element subsets of `{1, ..., N}` is a probability
measure whenever `m ≤ N`. -/
theorem isProbabilityMeasure_worMeasure {N m : ℕ} (hmN : m ≤ N) :
    IsProbabilityMeasure (worMeasure N m) := by
  rw [worMeasure_def]
  exact isProbabilityMeasure_uniformOfFinset (worSubsets_nonempty hmN)

/-- The uniform measure `permMeasure N` on permutations of `Fin N` is a probability measure. -/
theorem isProbabilityMeasure_permMeasure (N : ℕ) :
    @IsProbabilityMeasure _ ⊤ (permMeasure N) := by
  rw [permMeasure_def]
  exact @isProbabilityMeasure_uniformOfFinset (Equiv.Perm (Fin N)) ⊤
    (@MeasurableSingletonClass.mk _ ⊤ fun _ ↦ trivial) _ ⟨1, Finset.mem_univ _⟩


/-- Every real-valued function is square-integrable with respect to `worMeasure N m`. -/
theorem memLp_worMeasure {N m : ℕ} (hmN : m ≤ N) (f : Finset ℕ → ℝ) :
    MemLp f 2 (worMeasure N m) := by
  rw [worMeasure_def]
  exact memLp_uniformOfFinset (worSubsets_nonempty hmN) f

/-- Every real-valued function is Bochner integrable with respect to `worMeasure N m`. -/
theorem integrable_worMeasure {N m : ℕ} (hmN : m ≤ N) (f : Finset ℕ → ℝ) :
    Integrable f (worMeasure N m) := by
  have hprob : IsProbabilityMeasure (worMeasure N m) := isProbabilityMeasure_worMeasure hmN
  exact (memLp_worMeasure hmN f).integrable one_le_two

private lemma card_worSubsets_filter_superset {N m : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 N) (hTm : T.card ≤ m) :
    #{S ∈ worSubsets N m | T ⊆ S} = (N - T.card).choose (m - T.card) := by
  have hbij :
      #{S ∈ worSubsets N m | T ⊆ S} =
        (((Finset.Icc 1 N) \ T).powersetCard (m - T.card)).card := by
    refine Finset.card_bij (fun S _ ↦ S \ T) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, worSubsets_def, Finset.mem_powersetCard] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff hS.1.1 (Subset.refl T), ?_⟩
      rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
    · intro R hR
      rw [Finset.mem_powersetCard] at hR
      refine ⟨R ∪ T, ?_, ?_⟩
      · simp only [Finset.mem_filter, worSubsets_def, Finset.mem_powersetCard]
        have hdisj : Disjoint R T :=
          disjoint_left.mpr fun x hx hxT ↦ (Finset.mem_sdiff.mp (hR.1 hx)).2 hxT
        refine ⟨⟨Finset.union_subset (hR.1.trans Finset.sdiff_subset) hT, ?_⟩,
          Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hR.2, Nat.sub_add_cancel hTm]
      · have hdisj : Disjoint R T :=
          disjoint_left.mpr fun x hx hxT ↦ (Finset.mem_sdiff.mp (hR.1 hx)).2 hxT
        exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hT, Nat.card_Icc,
    Nat.add_sub_cancel]

private lemma card_worSubsets_filter_superset_of_lt {N m : ℕ} {T : Finset ℕ} (hmT : m < T.card) :
    #{S ∈ worSubsets N m | T ⊆ S} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS hTS
  simp only [worSubsets_def, Finset.mem_powersetCard] at hS
  have := Finset.card_le_card hTS
  omega

private lemma integral_worRel_indicator_superset (N m : ℕ) (T : Finset ℕ) :
    ∫ S, (∏ j ∈ T, worRel S j) ∂worMeasure N m =
      (#{S ∈ worSubsets N m | T ⊆ S} : ℝ) / (N.choose m : ℝ) := by
  rw [worMeasure_def, integral_uniformOfFinset, card_worSubsets]
  congr 1
  have hprod : ∀ S : Finset ℕ, (∏ j ∈ T, worRel S j) = if T ⊆ S then 1 else 0 := by
    intro S
    by_cases hTS : T ⊆ S
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hTS h)]
      exact Finset.prod_eq_one fun j hj ↦ worRel_of_mem (hTS hj)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hTS)]
      obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hTS
      exact Finset.prod_eq_zero hjT (worRel_of_notMem hjS)
  simp_rw [hprod]
  rw [Finset.sum_boole]

private lemma choose_ratio_one {N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ((N - 1).choose (m - 1) : ℝ) / (N.choose m : ℝ) = (m : ℝ) / (N : ℝ) := by
  have hnat : N * (N - 1).choose (m - 1) = m * N.choose m := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (m - 1)
    rw [Nat.sub_add_cancel hN, Nat.sub_add_cancel hm1, mul_comm (N.choose m) m] at h
    exact h
  have hreal : (N : ℝ) * ((N - 1).choose (m - 1) : ℝ) = (m : ℝ) * (N.choose m : ℝ) := by
    exact_mod_cast hnat
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : (N.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmN).ne'
  field_simp
  linarith

private lemma choose_ratio_two {N m : ℕ} (hN : 2 ≤ N) (hm2 : 2 ≤ m) (hmN : m ≤ N) :
    ((N - 2).choose (m - 2) : ℝ) / (N.choose m : ℝ) =
      ((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  have h1 := choose_ratio_one (by omega : 1 ≤ N) (by omega : 1 ≤ m) hmN
  have h2 :=
    choose_ratio_one (by omega : 1 ≤ N - 1) (by omega : 1 ≤ m - 1) (by omega : m - 1 ≤ N - 1)
  have hsubN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hsubm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hsubN2 : N - 1 - 1 = N - 2 := by omega
  have hsubm2 : m - 1 - 1 = m - 2 := by omega
  rw [hsubN2, hsubm2, hsubN1, hsubm1] at h2
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  have hc0 : (N.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmN).ne'
  have hc1 : ((N - 1).choose (m - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : m - 1 ≤ N - 1)).ne'
  field_simp at h1 h2 ⊢
  calc
    (N : ℝ) * ((N - 2).choose (m - 2) : ℝ) * ((N : ℝ) - 1)
      = (N : ℝ) * (((N - 2).choose (m - 2) : ℝ) * ((N : ℝ) - 1)) := by ring
    _ = (N : ℝ) * (((N - 1).choose (m - 1) : ℝ) * ((m : ℝ) - 1)) := by rw [h2]
    _ = (((N - 1).choose (m - 1) : ℝ) * (N : ℝ)) * ((m : ℝ) - 1) := by ring
    _ = ((N.choose m : ℝ) * (m : ℝ)) * ((m : ℝ) - 1) := by rw [h1]
    _ = (N.choose m : ℝ) * (m : ℝ) * ((m : ℝ) - 1) := by ring

private lemma choose_ratio_three {N m : ℕ} (hN : 3 ≤ N) (hm3 : 3 ≤ m) (hmN : m ≤ N) :
    ((N - 3).choose (m - 3) : ℝ) / (N.choose m : ℝ) =
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
  have h1 := choose_ratio_two (by omega : 2 ≤ N) (by omega : 2 ≤ m) hmN
  have h2 :=
    choose_ratio_one (by omega : 1 ≤ N - 2) (by omega : 1 ≤ m - 2) (by omega : m - 2 ≤ N - 2)
  have hsubN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ N)
  have hsubm2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub (by omega : 2 ≤ m)
  have hsubN3 : N - 2 - 1 = N - 3 := by omega
  have hsubm3 : m - 2 - 1 = m - 3 := by omega
  rw [hsubN3, hsubm3, hsubN2, hsubm2] at h2
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  have hN2 : (N : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 2))
  have hc0 : (N.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmN).ne'
  have hc2 : ((N - 2).choose (m - 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : m - 2 ≤ N - 2)).ne'
  field_simp at h1 h2 ⊢
  calc
    (N : ℝ) * ((N : ℝ) - 1) * ((N - 3).choose (m - 3) : ℝ) * ((N : ℝ) - 2)
      = (N : ℝ) * ((N : ℝ) - 1) * (((N - 3).choose (m - 3) : ℝ) * ((N : ℝ) - 2)) := by ring
    _ = (N : ℝ) * ((N : ℝ) - 1) * (((N - 2).choose (m - 2) : ℝ) * ((m : ℝ) - 2)) := by rw [h2]
    _ = (((N - 2).choose (m - 2) : ℝ) * (N : ℝ) * ((N : ℝ) - 1)) * ((m : ℝ) - 2) := by ring
    _ = ((N.choose m : ℝ) * (m : ℝ) * ((m : ℝ) - 1)) * ((m : ℝ) - 2) := by rw [h1]
    _ = (N.choose m : ℝ) * (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by ring

private lemma choose_ratio_four {N m : ℕ} (hN : 4 ≤ N) (hm4 : 4 ≤ m) (hmN : m ≤ N) :
    ((N - 4).choose (m - 4) : ℝ) / (N.choose m : ℝ) =
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := by
  have h1 := choose_ratio_three (by omega : 3 ≤ N) (by omega : 3 ≤ m) hmN
  have h2 :=
    choose_ratio_one (by omega : 1 ≤ N - 3) (by omega : 1 ≤ m - 3) (by omega : m - 3 ≤ N - 3)
  have hsubN3 : ((N - 3 : ℕ) : ℝ) = (N : ℝ) - 3 := Nat.cast_sub (by omega : 3 ≤ N)
  have hsubm3 : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := Nat.cast_sub (by omega : 3 ≤ m)
  have hsubN4 : N - 3 - 1 = N - 4 := by omega
  have hsubm4 : m - 3 - 1 = m - 4 := by omega
  rw [hsubN4, hsubm4, hsubN3, hsubm3] at h2
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 1))
  have hN2 : (N : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 2))
  have hN3 : (N : ℝ) - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : N ≠ 3))
  have hc0 : (N.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hmN).ne'
  have hc3 : ((N - 3).choose (m - 3) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : m - 3 ≤ N - 3)).ne'
  field_simp at h1 h2 ⊢
  calc
    (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N - 4).choose (m - 4) : ℝ) * ((N : ℝ) - 3)
      = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) *
          (((N - 4).choose (m - 4) : ℝ) * ((N : ℝ) - 3)) := by ring
    _ = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) *
          (((N - 3).choose (m - 3) : ℝ) * ((m : ℝ) - 3)) := by rw [h2]
    _ = (((N - 3).choose (m - 3) : ℝ) * (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) *
          ((m : ℝ) - 3) := by ring
    _ = ((N.choose m : ℝ) * (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) * ((m : ℝ) - 3) := by
      rw [h1]
    _ = (N.choose m : ℝ) * (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) := by ring

/-- One-point indicator expectation $\mathbb{E}_{WOR}[I_j] = m / N$ for $1 \le j \le N$. -/
theorem integral_worRel {N m j : ℕ}
    (hN : 2 ≤ N) (hmN : m ≤ N) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    ∫ S, worRel S j ∂worMeasure N m = (m : ℝ) / (N : ℝ) := by
  have hT : ({j} : Finset ℕ) ⊆ Finset.Icc 1 N := by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_Icc.mpr ⟨hj1, hjN⟩
  have h1 := integral_worRel_indicator_superset N m {j}
  simp only [Finset.prod_singleton] at h1
  rw [h1]
  by_cases hm1 : 1 ≤ m
  · rw [card_worSubsets_filter_superset hT (by simp [hm1])]
    simp only [Finset.card_singleton]
    exact choose_ratio_one (by omega) hm1 hmN
  · have hm0 : m = 0 := by omega
    subst hm0
    rw [card_worSubsets_filter_superset_of_lt (by simp)]
    simp

/-- Two-point joint indicator expectation
$\mathbb{E}_{WOR}[I_{j_1} I_{j_2}] = \frac{m(m-1)}{N(N-1)}$ for distinct
$j_1, j_2 \in \{1, \dots, N\}$. -/
theorem integral_worRel_mul {N m j₁ j₂ : ℕ}
    (hN : 2 ≤ N) (hmN : m ≤ N) (hj₁1 : 1 ≤ j₁) (hj₁N : j₁ ≤ N)
    (hj₂1 : 1 ≤ j₂) (hj₂N : j₂ ≤ N) (hne : j₁ ≠ j₂) :
    ∫ S, worRel S j₁ * worRel S j₂ ∂worMeasure N m =
      ((m : ℝ) * ((m : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  let T : Finset ℕ := {j₁, j₂}
  have hTcard : T.card = 2 := Finset.card_pair hne
  have hT : T ⊆ Finset.Icc 1 N := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_Icc.mpr ⟨hj₁1, hj₁N⟩
    · exact Finset.mem_Icc.mpr ⟨hj₂1, hj₂N⟩
  have h1 := integral_worRel_indicator_superset N m T
  have hprod : ∀ S : Finset ℕ, (∏ j ∈ T, worRel S j) = worRel S j₁ * worRel S j₂ := by
    intro S
    simp [T, Finset.prod_pair hne]
  simp_rw [hprod] at h1
  rw [h1]
  by_cases hm2 : 2 ≤ m
  · rw [card_worSubsets_filter_superset hT (by omega), hTcard]
    exact choose_ratio_two hN hm2 hmN
  · rw [card_worSubsets_filter_superset_of_lt (by omega)]
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl <;> simp

/-- Three-point joint indicator expectation
$\mathbb{E}_{WOR}[I_{j_1} I_{j_2} I_{j_3}] = \frac{m(m-1)(m-2)}{N(N-1)(N-2)}$ for pairwise
distinct $j_1, j_2, j_3 \in \{1, \dots, N\}$. -/
theorem integral_worRel_mul₃ {N m j₁ j₂ j₃ : ℕ}
    (hN : 3 ≤ N) (hmN : m ≤ N) (hj₁1 : 1 ≤ j₁) (hj₁N : j₁ ≤ N)
    (hj₂1 : 1 ≤ j₂) (hj₂N : j₂ ≤ N) (hj₃1 : 1 ≤ j₃) (hj₃N : j₃ ≤ N)
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃) :
    ∫ S, worRel S j₁ * worRel S j₂ * worRel S j₃ ∂worMeasure N m =
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
  let T : Finset ℕ := insert j₁ {j₂, j₃}
  have hj₁_not : j₁ ∉ ({j₂, j₃} : Finset ℕ) := by simp [h12, h13]
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem hj₁_not, Finset.card_pair h23]
  have hT : T ⊆ Finset.Icc 1 N := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_Icc.mpr ⟨hj₁1, hj₁N⟩
    · exact Finset.mem_Icc.mpr ⟨hj₂1, hj₂N⟩
    · exact Finset.mem_Icc.mpr ⟨hj₃1, hj₃N⟩
  have h1 := integral_worRel_indicator_superset N m T
  have hprod : ∀ S : Finset ℕ,
      (∏ j ∈ T, worRel S j) = worRel S j₁ * worRel S j₂ * worRel S j₃ := by
    intro S
    dsimp only [T]
    rw [Finset.prod_insert hj₁_not, Finset.prod_pair h23]
    ring
  simp_rw [hprod] at h1
  rw [h1]
  by_cases hm3 : 3 ≤ m
  · rw [card_worSubsets_filter_superset hT (by omega), hTcard]
    exact choose_ratio_three hN hm3 hmN
  · rw [card_worSubsets_filter_superset_of_lt (by omega)]
    have hm012 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm012 with rfl | rfl | rfl <;> simp

/-- Four-point joint indicator expectation
$\mathbb{E}_{WOR}[I_{j_1} I_{j_2} I_{j_3} I_{j_4}] = \frac{m(m-1)(m-2)(m-3)}{N(N-1)(N-2)(N-3)}$
for pairwise distinct $j_1, j_2, j_3, j_4 \in \{1, \dots, N\}$. -/
theorem integral_worRel_mul₄ {N m j₁ j₂ j₃ j₄ : ℕ}
    (hN : 4 ≤ N) (hmN : m ≤ N) (hj₁1 : 1 ≤ j₁) (hj₁N : j₁ ≤ N)
    (hj₂1 : 1 ≤ j₂) (hj₂N : j₂ ≤ N) (hj₃1 : 1 ≤ j₃) (hj₃N : j₃ ≤ N)
    (hj₄1 : 1 ≤ j₄) (hj₄N : j₄ ≤ N)
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h14 : j₁ ≠ j₄)
    (h23 : j₂ ≠ j₃) (h24 : j₂ ≠ j₄) (h34 : j₃ ≠ j₄) :
    ∫ S, worRel S j₁ * worRel S j₂ * worRel S j₃ * worRel S j₄ ∂worMeasure N m =
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := by
  let T : Finset ℕ := insert j₁ (insert j₂ {j₃, j₄})
  have hj₂_not : j₂ ∉ ({j₃, j₄} : Finset ℕ) := by simp [h23, h24]
  have hj₁_not : j₁ ∉ insert j₂ ({j₃, j₄} : Finset ℕ) := by simp [h12, h13, h14]
  have hTcard : T.card = 4 := by
    rw [Finset.card_insert_of_notMem hj₁_not, Finset.card_insert_of_notMem hj₂_not,
      Finset.card_pair h34]
  have hT : T ⊆ Finset.Icc 1 N := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Finset.mem_Icc.mpr ⟨hj₁1, hj₁N⟩
    · exact Finset.mem_Icc.mpr ⟨hj₂1, hj₂N⟩
    · exact Finset.mem_Icc.mpr ⟨hj₃1, hj₃N⟩
    · exact Finset.mem_Icc.mpr ⟨hj₄1, hj₄N⟩
  have h1 := integral_worRel_indicator_superset N m T
  have hprod : ∀ S : Finset ℕ,
      (∏ j ∈ T, worRel S j) = worRel S j₁ * worRel S j₂ * worRel S j₃ * worRel S j₄ := by
    intro S
    dsimp only [T]
    rw [Finset.prod_insert hj₁_not, Finset.prod_insert hj₂_not, Finset.prod_pair h34]
    ring
  simp_rw [hprod] at h1
  rw [h1]
  by_cases hm4 : 4 ≤ m
  · rw [card_worSubsets_filter_superset hT (by omega), hTcard]
    exact choose_ratio_four hN hm4 hmN
  · rw [card_worSubsets_filter_superset_of_lt (by omega)]
    have hm0123 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm0123 with rfl | rfl | rfl | rfl <;> simp


end

end Papers.arxiv_2511_02571

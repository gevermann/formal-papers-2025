module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Langeveld, David Ralston, "On a tree
   of rational functions related to continued fractions", arXiv:2512.11595 (v1),
   https://arxiv.org/abs/2512.11595. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Papers.arxiv_2512_11595.ForwardTree

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Forward Gauss Map: Invariant Measure, Exact Endomorphisms, and Inverse Branches

Formalizes the invariant-measure part of Proposition 2.1(1) of Niels Langeveld and David Ralston,
*On a tree of rational functions related to continued fractions* (`arXiv:2512.11595v1`), proved
under standard Lean axioms, together with the exactness definition and single/iterated inverse
Möbius branches used for cylinder intervals and bounded distortion.

## Main declarations

* `floor_div_sub_eq_iff_mem_Ioc`, `forwardDigit_eq_add_one_iff_mem_Ioc`,
  `forwardGaussMap_eq_sub_on_Ioc`: Branch characterization of `forwardGaussMap x` on `(0, 1]`.
* `measurePreserving_forwardGaussMap`, `measurePreserving_iterate_forwardGaussMap`: Invariance of
  `GenContFract.genGaussMeasure x` under `forwardGaussMap x` for every `x > 0`.
* `IsExactEndomorphism`, `IsExactEndomorphism.ergodic`: Exactness of a measure-preserving
  endomorphism and implication of ergodicity.
* `forwardBranch`, `forwardBranchIter`: Single and iterated inverse Möbius branches of
  `forwardGaussMap x` and their differentiability and monotonicity properties.
-/

public section

namespace Papers.arxiv_2512_11595

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Measure preservation of `forwardGaussMap x` for `x > 0` -/

section InvariantMeasure

/-- For `x > 0`, `t > 0`, and `j : ℕ`, `⌊x / t - x⌋ = j` iff
`t ∈ (x / (x + j + 1), x / (x + j)]`. -/
theorem floor_div_sub_eq_iff_mem_Ioc {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (j : ℕ) :
    ⌊x / t - x⌋ = (j : ℤ) ↔ t ∈ Ioc (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ))) := by
  have hj0 : 0 < x + (j : ℝ) := by positivity
  have hj1 : 0 < x + (j : ℝ) + 1 := by positivity
  rw [Int.floor_eq_iff, mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (j : ℝ) ≤ x / t - x := by exact_mod_cast h1
    have h2' : x / t - x < (j : ℝ) + 1 := by exact_mod_cast h2
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hj1]
      have hmul : x < (x + (j : ℝ) + 1) * t := (div_lt_iff₀ ht).mp (by linarith)
      linarith
    · rw [le_div_iff₀ hj0]
      have hmul : (x + (j : ℝ)) * t ≤ x := (le_div_iff₀ ht).mp (by linarith)
      linarith
  · rintro ⟨ht1, ht2⟩
    have hmul2 : t * (x + (j : ℝ)) ≤ x := (le_div_iff₀ hj0).mp ht2
    have hmul1 : x < t * (x + (j : ℝ) + 1) := (div_lt_iff₀ hj1).mp ht1
    have hdiv2 : x + (j : ℝ) ≤ x / t := (le_div_iff₀ ht).mpr (by linarith)
    have hdiv1 : x / t < x + (j : ℝ) + 1 := (div_lt_iff₀ ht).mpr (by linarith)
    exact ⟨by exact_mod_cast (by linarith : (j : ℝ) ≤ x / t - x),
      by exact_mod_cast (by linarith : x / t - x < (j : ℝ) + 1)⟩

/-- For `x > 0` and `t ∈ (0, 1]`, `forwardDigit x t = j + 1` iff
`t ∈ (x / (x + j + 1), x / (x + j)]`. -/
theorem forwardDigit_eq_add_one_iff_mem_Ioc {x t : ℝ} (hx : 0 < x) (ht : t ∈ Ioc 0 1) (j : ℕ) :
    forwardDigit x t = j + 1 ↔ t ∈ Ioc (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ))) := by
  have hnonneg : 0 ≤ x / t - x := by rw [sub_nonneg, le_div_iff₀ ht.1]; nlinarith [ht.2]
  rw [forwardDigit_of_ne_zero ht.1.ne', Nat.add_right_cancel_iff,
    ← floor_div_sub_eq_iff_mem_Ioc hx ht.1 j]
  constructor
  · intro h
    rw [← Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnonneg), h]
  · intro h
    rw [h, Int.toNat_natCast]

/-- On `Ioc (x / (x + j + 1)) (x / (x + j))`, `forwardGaussMap x t = x / t - x - j`. -/
theorem forwardGaussMap_eq_sub_on_Ioc {x t : ℝ} (hx : 0 < x) {j : ℕ}
    (ht : t ∈ Ioc (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ)))) :
    forwardGaussMap x t = x / t - x - (j : ℝ) := by
  have hj1 : 0 < x + (j : ℝ) + 1 := by positivity
  have ht0 : 0 < t := lt_trans (div_pos hx hj1) ht.1
  have hfl : ⌊x / t - x⌋ = (j : ℤ) := (floor_div_sub_eq_iff_mem_Ioc hx ht0 j).mpr ht
  rw [forwardGaussMap_of_ne_zero ht0.ne', hfl, Int.cast_natCast]

/-- For `x > 0`, `(⋃ j : ℕ, Ioc (x / (x + j + 1)) (x / (x + j))) = Ioc 0 1`. -/
theorem iUnion_Ioc_forwardBranch_eq_Ioc {x : ℝ} (hx : 0 < x) :
    (⋃ j : ℕ, Ioc (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ)))) = Ioc 0 1 := by
  ext t
  simp only [mem_iUnion, mem_Ioc]
  constructor
  · rintro ⟨j, hj1, hj2⟩
    have h0 : 0 < x + (j : ℝ) := by positivity
    have h1 : 0 < x + (j : ℝ) + 1 := by positivity
    refine ⟨lt_trans (div_pos hx h1) hj1, hj2.trans ?_⟩
    rw [div_le_one h0]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · rintro ⟨ht0, ht1⟩
    have hnonneg : 0 ≤ x / t - x := by rw [sub_nonneg, le_div_iff₀ ht0]; nlinarith
    refine ⟨Int.toNat ⌊x / t - x⌋, ?_⟩
    have hfl : ⌊x / t - x⌋ = ((Int.toNat ⌊x / t - x⌋ : ℕ) : ℤ) :=
      (Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnonneg)).symm
    exact (floor_div_sub_eq_iff_mem_Ioc hx ht0 _).mp hfl

/-- The branch intervals `Ioc (x / (x + j + 1)) (x / (x + j))` (`j : ℕ`) are pairwise disjoint. -/
theorem pairwiseDisjoint_Ioc_forwardBranch {x : ℝ} (hx : 0 < x) :
    Pairwise (Disjoint on fun j : ℕ ↦ Ioc (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ)))) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Function.onFun, Set.disjoint_iff]
  rintro t ⟨⟨hti, _⟩, ⟨_, htj⟩⟩
  have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hdi : 0 < x + (i : ℝ) + 1 := by positivity
  have hle : x / (x + (j : ℝ)) ≤ x / (x + (i : ℝ) + 1) :=
    div_le_div_of_nonneg_left hx.le hdi (by linarith)
  linarith

private lemma sep_Ioc_forwardGaussMap_le {x y : ℝ} (hx : 0 < x) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (j : ℕ) :
    {t : ℝ | t ∈ Ioc (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ))) ∧
        forwardGaussMap x t ≤ y} =
      Icc (x / (x + (j : ℝ) + y)) (x / (x + (j : ℝ))) := by
  have hjx : 0 < x + (j : ℝ) + y := by positivity
  have hj1 : 0 < x + (j : ℝ) + 1 := by positivity
  ext t
  simp only [mem_ofPred_eq, mem_Ioc, mem_Icc]
  constructor
  · rintro ⟨htIoc, hty⟩
    rw [forwardGaussMap_eq_sub_on_Ioc hx htIoc] at hty
    have ht0 : 0 < t := lt_trans (div_pos hx hj1) htIoc.1
    refine ⟨?_, htIoc.2⟩
    rw [div_le_iff₀ hjx]
    have hmul : x ≤ (x + (j : ℝ) + y) * t :=
      (div_le_iff₀ ht0).mp (by linarith : x / t ≤ x + (j : ℝ) + y)
    linarith
  · rintro ⟨ht1, ht2⟩
    have hstrict : x / (x + (j : ℝ) + 1) < x / (x + (j : ℝ) + y) :=
      div_lt_div_of_pos_left hx hjx (by linarith)
    have htIoc : t ∈ Ioc (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ))) :=
      ⟨lt_of_lt_of_le hstrict ht1, ht2⟩
    refine ⟨htIoc, ?_⟩
    rw [forwardGaussMap_eq_sub_on_Ioc hx htIoc]
    have ht0 : 0 < t := lt_trans (div_pos hx hj1) htIoc.1
    have hmul : x ≤ t * (x + (j : ℝ) + y) := (div_le_iff₀ hjx).mp ht1
    have hdiv : x / t ≤ x + (j : ℝ) + y := (div_le_iff₀ ht0).mpr (by linarith)
    linarith

/-- For `x > 0` and `y ∈ [0, 1)`, the sublevel preimage `(forwardGaussMap x ⁻¹' Iic y) ∩ [0, 1]`
equals `{0} ∪ ⋃ j : ℕ, [x / (x + j + y), x / (x + j)]`. -/
theorem preimage_forwardGaussMap_Iic_inter_Icc {x y : ℝ} (hx : 0 < x) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (forwardGaussMap x ⁻¹' Iic y) ∩ Icc 0 1 =
      {0} ∪ ⋃ j : ℕ, Icc (x / (x + (j : ℝ) + y)) (x / (x + (j : ℝ))) := by
  have hIcc : Icc (0 : ℝ) 1 = {0} ∪ Ioc (0 : ℝ) 1 := by
    ext t
    simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
    exact ⟨fun ⟨h0, h1⟩ ↦ h0.eq_or_lt.imp Eq.symm (fun hpos ↦ ⟨hpos, h1⟩),
      by rintro (rfl | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩⟩
  rw [hIcc, inter_union_distrib_left, ← iUnion_Ioc_forwardBranch_eq_Ioc hx, inter_iUnion]
  congr 1
  · ext t
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun ht ↦ ⟨by simpa [ht] using hy0, ht⟩⟩
  · refine iUnion_congr fun j ↦ ?_
    rw [inter_comm]
    exact sep_Ioc_forwardGaussMap_le hx hy0 hy1 j

private lemma pairwiseDisjoint_Icc_forward_sublevel {x y : ℝ} (hx : 0 < x) (hy0 : 0 ≤ y)
    (hy1 : y < 1) :
    Pairwise (Disjoint on fun j : ℕ ↦ Icc (x / (x + (j : ℝ) + y)) (x / (x + (j : ℝ)))) := by
  refine (pairwiseDisjoint_Ioc_forwardBranch hx).mono fun i j hd ↦ hd.mono ?_ ?_
  · intro t ht
    have hdx : 0 < x + (i : ℝ) + y := by positivity
    exact ⟨lt_of_lt_of_le (div_lt_div_of_pos_left hx hdx (by linarith)) ht.1, ht.2⟩
  · intro t ht
    have hdx : 0 < x + (j : ℝ) + y := by positivity
    exact ⟨lt_of_lt_of_le (div_lt_div_of_pos_left hx hdx (by linarith)) ht.1, ht.2⟩

/-- **Proposition 2.1(1) (invariant measure for `x > 0`).** `forwardGaussMap x` preserves
`GenContFract.genGaussMeasure x` for every `x > 0`. -/
theorem measurePreserving_forwardGaussMap {x : ℝ} (hx : 0 < x) :
    MeasurePreserving (forwardGaussMap x) (GenContFract.genGaussMeasure x)
      (GenContFract.genGaussMeasure x) := by
  have : IsProbabilityMeasure (GenContFract.genGaussMeasure x) :=
    GenContFract.isProbabilityMeasure_genGaussMeasure hx
  refine ⟨measurable_forwardGaussMap x, ?_⟩
  symm
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  rw [Measure.map_apply (measurable_forwardGaussMap x) measurableSet_Iic]
  rcases lt_or_ge y 0 with hyneg | hy0
  · rw [GenContFract.genGaussMeasure_Iic_of_neg x hyneg]
    have hemp : forwardGaussMap x ⁻¹' Iic y = ∅ := eq_empty_of_forall_notMem fun t ht ↦
      (forwardGaussMap_nonneg x t).not_gt (lt_of_le_of_lt ht hyneg)
    rw [hemp, measure_empty]
  rcases lt_or_ge y 1 with hy1 | hyge1
  · have hyIcc : y ∈ Icc (0 : ℝ) 1 := ⟨hy0, hy1.le⟩
    rw [GenContFract.genGaussMeasure_Iic hx hyIcc,
      ← GenContFract.genGaussMeasure_inter_Icc x (_ ⁻¹' _),
      preimage_forwardGaussMap_Iic_inter_Icc hx hy0 hy1]
    have h0_union :
        GenContFract.genGaussMeasure x
            ({0} ∪ ⋃ j : ℕ, Icc (x / (x + (j : ℝ) + y)) (x / (x + (j : ℝ)))) =
          GenContFract.genGaussMeasure x
            (⋃ j : ℕ, Icc (x / (x + (j : ℝ) + y)) (x / (x + (j : ℝ)))) := by
      refine le_antisymm ?_ (measure_mono subset_union_right)
      calc
        GenContFract.genGaussMeasure x
            ({0} ∪ ⋃ j : ℕ, Icc (x / (x + (j : ℝ) + y)) (x / (x + (j : ℝ)))) ≤
            GenContFract.genGaussMeasure x {0} +
              GenContFract.genGaussMeasure x
                (⋃ j : ℕ, Icc (x / (x + (j : ℝ) + y)) (x / (x + (j : ℝ)))) :=
          measure_union_le _ _
        _ = GenContFract.genGaussMeasure x
              (⋃ j : ℕ, Icc (x / (x + (j : ℝ) + y)) (x / (x + (j : ℝ)))) := by
          rw [GenContFract.genGaussMeasure_singleton, zero_add]
    rw [h0_union,
      measure_iUnion (pairwiseDisjoint_Icc_forward_sublevel hx hy0 hy1)
        (fun _ ↦ measurableSet_Icc)]
    have hterm : ∀ j : ℕ,
        GenContFract.genGaussMeasure x (Icc (x / (x + (j : ℝ) + y)) (x / (x + (j : ℝ)))) =
          ENNReal.ofReal
            (GenContFract.genGaussCDF x (x / (x + (j : ℝ))) -
              GenContFract.genGaussCDF x (x / (x + (j : ℝ) + y))) := by
      intro j
      have hdj : 0 < x + (j : ℝ) := by positivity
      have hdjy : 0 < x + (j : ℝ) + y := by positivity
      refine GenContFract.genGaussMeasure_Icc hx (div_nonneg hx.le hdjy.le) ?_ ?_
      · exact div_le_div_of_nonneg_left hx.le hdj (by linarith)
      · rw [div_le_one hdj]
        linarith [Nat.cast_nonneg (α := ℝ) j]
    simp_rw [hterm]
    have hsum := GenContFract.hasSum_genGaussCDF_sub_of_pos hx hy0
    have hnn : ∀ j : ℕ,
        0 ≤ GenContFract.genGaussCDF x (x / (x + (j : ℝ))) -
          GenContFract.genGaussCDF x (x / (x + (j : ℝ) + y)) := fun j ↦ by
      rw [sub_nonneg]
      have hdj : 0 < x + (j : ℝ) := by positivity
      have hdjy : 0 < x + (j : ℝ) + y := by positivity
      exact GenContFract.monotoneOn_genGaussCDF_Ici hx (div_nonneg hx.le hdjy.le)
        (div_nonneg hx.le hdj.le) (div_le_div_of_nonneg_left hx.le hdj (by linarith))
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq]
  · rw [GenContFract.genGaussMeasure_Iic_of_one_le hx hyge1]
    have huniv : forwardGaussMap x ⁻¹' Iic y = univ :=
      eq_univ_of_forall fun t ↦ (forwardGaussMap_lt_one x t).le.trans hyge1
    rw [huniv, measure_univ]

/-- Every iterate `(forwardGaussMap x)^[n]` preserves `GenContFract.genGaussMeasure x`
for `x > 0`. -/
theorem measurePreserving_iterate_forwardGaussMap {x : ℝ} (hx : 0 < x) (n : ℕ) :
    MeasurePreserving ((forwardGaussMap x)^[n]) (GenContFract.genGaussMeasure x)
      (GenContFract.genGaussMeasure x) :=
  (measurePreserving_forwardGaussMap hx).iterate n

end InvariantMeasure

/-! ### Exact endomorphisms and inverse Möbius branches -/

section ExactnessAndBranches

/-- A measure-preserving endomorphism `T` on `(X, μ)` is **exact** if its tail σ-algebra
`⋂ n, (T^[n]) ⁻¹' ℬ` is `μ`-trivial: every measurable set `A` satisfying `A = (T^[n]) ⁻¹' B` for
each `n` has measure `0` or `1`. -/
def IsExactEndomorphism {X : Type*} [MeasurableSpace X] (T : X → X) (μ : Measure X) : Prop :=
  MeasurePreserving T μ μ ∧
    ∀ ⦃A : Set X⦄, MeasurableSet A →
      (∀ n : ℕ, ∃ B : Set X, MeasurableSet B ∧ A = (T^[n]) ⁻¹' B) →
        μ A = 0 ∨ μ A = 1

/-- Definitional unfolding of `IsExactEndomorphism`. -/
theorem IsExactEndomorphism_def {X : Type*} [MeasurableSpace X] (T : X → X) (μ : Measure X) :
    IsExactEndomorphism T μ =
      (MeasurePreserving T μ μ ∧
        ∀ ⦃A : Set X⦄, MeasurableSet A →
          (∀ n : ℕ, ∃ B : Set X, MeasurableSet B ∧ A = (T^[n]) ⁻¹' B) →
            μ A = 0 ∨ μ A = 1) := by
  rfl

/-- Characterization of `IsExactEndomorphism`. -/
@[simp]
theorem IsExactEndomorphism_iff {X : Type*} [MeasurableSpace X] (T : X → X) (μ : Measure X) :
    IsExactEndomorphism T μ ↔
      MeasurePreserving T μ μ ∧
        ∀ ⦃A : Set X⦄, MeasurableSet A →
          (∀ n : ℕ, ∃ B : Set X, MeasurableSet B ∧ A = (T^[n]) ⁻¹' B) →
            μ A = 0 ∨ μ A = 1 := by
  rfl

/-- Every exact endomorphism on a probability space is ergodic. -/
theorem IsExactEndomorphism.ergodic {X : Type*} [MeasurableSpace X] {T : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hT : IsExactEndomorphism T μ) :
    Ergodic T μ := by
  refine Ergodic.of_preimage_eq hT.1 fun s hs hinv ↦ ?_
  have htail : ∀ n : ℕ, ∃ B : Set X, MeasurableSet B ∧ s = (T^[n]) ⁻¹' B := fun n ↦ by
    refine ⟨s, hs, ?_⟩
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ', Set.preimage_comp, hinv, ← ih]
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases hT.2 hs htail with h0 | h1
  · exact Or.inl (ae_eq_empty.mpr h0)
  · refine Or.inr (ae_eq_univ.mpr ?_)
    rwa [prob_compl_eq_zero_iff₀ hs.nullMeasurableSet]

/-- The `j`-th inverse Möbius branch `y ↦ x / (x + j + y)` of `forwardGaussMap x`. -/
noncomputable def forwardBranch (x : ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  x / (x + (j : ℝ) + y)

/-- Definitional unfolding of `forwardBranch`. -/
theorem forwardBranch_def (x : ℝ) (j : ℕ) (y : ℝ) :
    forwardBranch x j y = x / (x + (j : ℝ) + y) := by
  rfl

/-- Pointwise evaluation of `forwardBranch`. -/
@[simp]
theorem forwardBranch_apply (x : ℝ) (j : ℕ) (y : ℝ) :
    forwardBranch x j y = x / (x + (j : ℝ) + y) := by
  rfl

theorem measurable_forwardBranch (x : ℝ) (j : ℕ) : Measurable (forwardBranch x j) := by
  have heq : forwardBranch x j = fun y : ℝ ↦ x / (x + (j : ℝ) + y) := by ext y; rfl
  rw [heq]
  exact measurable_const.div (measurable_const.add measurable_id)

theorem strictAntiOn_forwardBranch {x : ℝ} (hx : 0 < x) (j : ℕ) :
    StrictAntiOn (forwardBranch x j) (Ici 0) := by
  intro y₁ hy₁ y₂ _ hlt
  have hd : 0 < x + (j : ℝ) + y₁ := by linarith [Nat.cast_nonneg (α := ℝ) j, mem_Ici.mp hy₁]
  exact div_lt_div_of_pos_left hx hd (by linarith)

theorem forwardBranch_mem_Ioo {x y : ℝ} (hx : 0 < x) (j : ℕ) (hy : y ∈ Ioo 0 1) :
    forwardBranch x j y ∈ Ioo (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ))) := by
  have hd0 : 0 < x + (j : ℝ) := by positivity
  have hdy : 0 < x + (j : ℝ) + y := by linarith [hy.1]
  exact ⟨div_lt_div_of_pos_left hx hdy (by linarith [hy.2]),
    div_lt_div_of_pos_left hx hd0 (by linarith [hy.1])⟩

theorem forwardBranch_mem_unit_Ioo {x y : ℝ} (hx : 0 < x) (j : ℕ) (hy : y ∈ Ioo 0 1) :
    forwardBranch x j y ∈ Ioo 0 1 := by
  have hm := forwardBranch_mem_Ioo hx j hy
  have hd1 : 0 < x + (j : ℝ) + 1 := by positivity
  have hd0 : 0 < x + (j : ℝ) := by positivity
  refine ⟨lt_trans (div_pos hx hd1) hm.1, lt_of_lt_of_le hm.2 ?_⟩
  rw [div_le_one hd0]
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem forwardBranch_mem_unit_Icc {x y : ℝ} (hx : 0 < x) (j : ℕ) (hy : y ∈ Icc 0 1) :
    forwardBranch x j y ∈ Icc 0 1 := by
  have hdy : 0 < x + (j : ℝ) + y := by linarith [hy.1, Nat.cast_nonneg (α := ℝ) j]
  rw [forwardBranch_apply]
  refine ⟨div_nonneg hx.le hdy.le, ?_⟩
  rw [div_le_one hdy]
  linarith [Nat.cast_nonneg (α := ℝ) j, hy.1]

theorem forwardBranch_mem_Ioc {x y : ℝ} (hx : 0 < x) (j : ℕ) (hy : y ∈ Ico 0 1) :
    forwardBranch x j y ∈ Ioc (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ))) := by
  have hd0 : 0 < x + (j : ℝ) := by positivity
  have hdy : 0 < x + (j : ℝ) + y := by linarith [hy.1]
  exact ⟨div_lt_div_of_pos_left hx hdy (by linarith [hy.2]),
    div_le_div_of_nonneg_left hx.le hd0 (by linarith [hy.1])⟩

theorem image_forwardBranch_Ioo {x : ℝ} (hx : 0 < x) (j : ℕ) :
    forwardBranch x j '' Ioo 0 1 = Ioo (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ))) := by
  ext t
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact forwardBranch_mem_Ioo hx j hy
  · rintro ⟨ht1, ht2⟩
    have hj0 : 0 < x + (j : ℝ) := by positivity
    have hj1 : 0 < x + (j : ℝ) + 1 := by positivity
    have ht0 : 0 < t := lt_trans (div_pos hx hj1) ht1
    refine ⟨x / t - x - (j : ℝ), ⟨?_, ?_⟩, ?_⟩
    · have hmul : t * (x + (j : ℝ)) < x := (lt_div_iff₀ hj0).mp ht2
      have hdiv : x + (j : ℝ) < x / t := (lt_div_iff₀ ht0).mpr (by linarith)
      linarith
    · have hmul : x < t * (x + (j : ℝ) + 1) := (div_lt_iff₀ hj1).mp ht1
      have hdiv : x / t < x + (j : ℝ) + 1 := (div_lt_iff₀ ht0).mpr (by linarith)
      linarith
    · simp only [forwardBranch_apply]
      have hx_ne : x ≠ 0 := hx.ne'
      have hden : x + (j : ℝ) + (x / t - x - (j : ℝ)) = x / t := by ring
      rw [hden, div_div_cancel₀ hx_ne]

theorem forwardGaussMap_forwardBranch {x y : ℝ} (hx : 0 < x) (j : ℕ) (hy : y ∈ Ico 0 1) :
    forwardGaussMap x (forwardBranch x j y) = y := by
  have ht := forwardBranch_mem_Ioc hx j hy
  rw [forwardGaussMap_eq_sub_on_Ioc hx ht, forwardBranch_apply]
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hx.ne']
  ring

theorem forwardDigit_forwardBranch {x y : ℝ} (hx : 0 < x) (j : ℕ) (hy : y ∈ Ico 0 1) :
    forwardDigit x (forwardBranch x j y) = j + 1 := by
  have ht := forwardBranch_mem_Ioc hx j hy
  have ht0 : 0 < forwardBranch x j y := lt_trans (div_pos hx (by positivity)) ht.1
  have ht1 : forwardBranch x j y ≤ 1 := (forwardBranch_mem_unit_Icc hx j ⟨hy.1, hy.2.le⟩).2
  exact (forwardDigit_eq_add_one_iff_mem_Ioc hx ⟨ht0, ht1⟩ j).mpr ht

theorem forwardBranch_forwardGaussMap_of_mem_Ioc {x t : ℝ} (hx : 0 < x) {j : ℕ}
    (ht : t ∈ Ioc (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ)))) :
    forwardBranch x j (forwardGaussMap x t) = t := by
  rw [forwardGaussMap_eq_sub_on_Ioc hx ht, forwardBranch_apply]
  have hden : x + (j : ℝ) + (x / t - x - (j : ℝ)) = x / t := by ring
  rw [hden, div_div_cancel₀ hx.ne']

theorem hasDerivAt_forwardBranch {x y : ℝ} (hx : 0 < x) (j : ℕ) (hy : 0 ≤ y) :
    HasDerivAt (forwardBranch x j) (-x / (x + (j : ℝ) + y) ^ 2) y := by
  have hden : x + (j : ℝ) + y ≠ 0 := by positivity
  have hd : HasDerivAt (fun z : ℝ ↦ x + (j : ℝ) + z) 1 y := by
    simpa using (hasDerivAt_id y).const_add (x + (j : ℝ))
  have hdiv := (hasDerivAt_const y x).fun_div hd hden
  convert hdiv using 1
  · funext z; rw [forwardBranch_apply]
  · ring

theorem hasDerivWithinAt_forwardBranch {x y : ℝ} (hx : 0 < x) (j : ℕ) (hy : 0 ≤ y) (s : Set ℝ) :
    HasDerivWithinAt (forwardBranch x j) (-x / (x + (j : ℝ) + y) ^ 2) s y :=
  (hasDerivAt_forwardBranch hx j hy).hasDerivWithinAt

/-- Iterated inverse Möbius branch `ψ_{x, u}(y)` along `u : Fin n → ℕ`. -/
noncomputable def forwardBranchIter (x : ℝ) : (n : ℕ) → (Fin n → ℕ) → ℝ → ℝ
  | 0, _, y => y
  | n + 1, u, y => forwardBranch x (u 0) (forwardBranchIter x n (u ∘ Fin.succ) y)

theorem forwardBranchIter_def (x : ℝ) :
    forwardBranchIter x = fun n u y ↦ match n with
      | 0 => y
      | m + 1 => forwardBranch x (u 0) (forwardBranchIter x m (u ∘ Fin.succ) y) := by
  funext n u y
  cases n <;> rfl

@[simp]
theorem forwardBranchIter_zero (x : ℝ) (u : Fin 0 → ℕ) (y : ℝ) :
    forwardBranchIter x 0 u y = y := by
  rfl

@[simp]
theorem forwardBranchIter_succ (x : ℝ) (n : ℕ) (u : Fin (n + 1) → ℕ) (y : ℝ) :
    forwardBranchIter x (n + 1) u y =
      forwardBranch x (u 0) (forwardBranchIter x n (u ∘ Fin.succ) y) := by
  rfl

theorem forwardBranchIter_snoc (x : ℝ) (n : ℕ) (u : Fin (n + 1) → ℕ) (y : ℝ) :
    forwardBranchIter x (n + 1) u y =
      forwardBranchIter x n (u ∘ Fin.castSucc) (forwardBranch x (u (Fin.last n)) y) := by
  induction n generalizing y with
  | zero =>
    simp [Fin.last]
  | succ n ih =>
    rw [forwardBranchIter_succ, ih (u ∘ Fin.succ) y]
    rfl

theorem forwardBranchIter_congr {x : ℝ} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {u₁ : Fin n₁ → ℕ} {u₂ : Fin n₂ → ℕ} (hu : ∀ i : Fin n₁, u₁ i = u₂ (Fin.cast hn i))
    (y : ℝ) :
    forwardBranchIter x n₁ u₁ y = forwardBranchIter x n₂ u₂ y := by
  subst hn
  have heq : u₁ = u₂ := funext fun i ↦ by simpa using hu i
  rw [heq]

theorem forwardBranchIter_mem_unit_Ioo {x : ℝ} (hx : 0 < x) (n : ℕ) (u : Fin n → ℕ) {y : ℝ}
    (hy : y ∈ Ioo 0 1) :
    forwardBranchIter x n u y ∈ Ioo 0 1 := by
  induction n generalizing y with
  | zero => simpa using hy
  | succ n ih =>
    rw [forwardBranchIter_succ]
    exact forwardBranch_mem_unit_Ioo hx (u 0) (ih (u ∘ Fin.succ) hy)

theorem forwardBranchIter_mem_unit_Icc {x : ℝ} (hx : 0 < x) (n : ℕ) (u : Fin n → ℕ) {y : ℝ}
    (hy : y ∈ Icc 0 1) :
    forwardBranchIter x n u y ∈ Icc 0 1 := by
  induction n generalizing y with
  | zero => simpa using hy
  | succ n ih =>
    rw [forwardBranchIter_succ]
    exact forwardBranch_mem_unit_Icc hx (u 0) (ih (u ∘ Fin.succ) hy)

theorem forwardBranchIter_nonneg {x : ℝ} (hx : 0 < x) :
    ∀ (m : ℕ) (u : Fin m → ℕ) {y : ℝ}, 0 ≤ y → 0 ≤ forwardBranchIter x m u y
  | 0, _, _, hy => hy
  | m + 1, u, y, hy => by
    rw [forwardBranchIter_succ, forwardBranch_apply]
    have hm := forwardBranchIter_nonneg hx m (u ∘ Fin.succ) hy
    have hden : 0 < x + (u 0 : ℝ) + forwardBranchIter x m (u ∘ Fin.succ) y := by positivity
    exact div_nonneg hx.le hden.le

theorem forwardBranchIter_pos_of_pos_len {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n)
    (u : Fin n → ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 < forwardBranchIter x n u y := by
  cases n with
  | zero => omega
  | succ m =>
    rw [forwardBranchIter_succ, forwardBranch_apply]
    have hm := forwardBranchIter_nonneg hx m (u ∘ Fin.succ) hy
    have hden : 0 < x + (u 0 : ℝ) + forwardBranchIter x m (u ∘ Fin.succ) y := by positivity
    exact div_pos hx hden

end ExactnessAndBranches

end Papers.arxiv_2512_11595

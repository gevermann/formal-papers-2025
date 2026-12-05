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

public import PaperLib.Dynamics.Ergodic.BilateralExtension
public import PaperLib.Dynamics.Ergodic.MixingCriterion
public import Papers.arxiv_2512_11595.ForwardNaturalExtension

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Fib.Basic

/-!
# Forward Natural Extension Isomorphism and Ergodicity (`arXiv:2512.11595`)

Completes Proposition 2.1(3) of Niels Langeveld and David Ralston, *On a tree of rational
functions related to continued fractions* (`arXiv:2512.11595v1`), proved under standard Lean
axioms.

## Main declarations

* `semiconj_fst_forwardNatExtMap`, `measurePreserving_fst_natExtMeasure`: Factor semiconjugacy
  from `(ForwardNatExtSpace, natExtMeasure x, forwardNatExtMap x)` onto `(forwardGaussMap x,
  GenContFract.genGaussMeasure x)`.
* `branchGoodIoo`, `goodU`, `goodV`, `goodUV`, `natExtGoodSet`: Full-measure invariant planar
  domain where `forwardNatExtMap x` and `backwardNatExtMap x` are exact mutual inverses.
* `natExtToBilateral`, `bilateralTailCoord`, `bilateralToNatExt`: Mod-0 conjugacy between the
  2D natural extension and `MeasureTheory.BilateralExtension (forwardGaussMap x)` for all `x > 0`.
* `isMeasurablyIsomorphic_forwardNatExtMap`, `ergodic_forwardNatExtMap`,
  `ergodic_backwardNatExtMap`: Measurable isomorphism with the Rokhlin bilateral extension for all
  `x > 0`, and ergodicity of `𝒯_x` and `𝒮_x` for `x ≥ 1`.
* `forwardGaussMapIcc`, `genGaussMeasureIcc`, `isMeasurablyIsomorphic_forwardGaussMapIcc`,
  `isExactEndomorphism_forwardGaussMapIcc`, `ergodic_forwardGaussMapIcc`: `[0, 1]`-subtype bridge.
-/

public section

namespace Papers.arxiv_2512_11595

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Factor semiconjugacy and coordinate marginals -/

/-- Factor semiconjugacy of `forwardNatExtMap x` onto `forwardGaussMap x` via the first
coordinate projection (`0 < x`). -/
theorem semiconj_fst_forwardNatExtMap {x : ℝ} (hx : 0 < x) :
    Function.Semiconj (fun p : ForwardNatExtSpace ↦ p.1.1) (forwardNatExtMap x)
      (forwardGaussMap x) := by
  intro p
  by_cases hp : p.1.1 = 0
  · rw [forwardNatExtMap_apply, dite_eq_right (fun h ↦ h.2 hp)]
    simp [hp]
  · rw [forwardNatExtMap_apply, dite_eq_left ⟨hx, hp⟩]

/-- The first coordinate projection is measure-preserving from `natExtMeasure x` to
`GenContFract.genGaussMeasure x`. -/
theorem measurePreserving_fst_natExtMeasure {x : ℝ} (hx : 0 < x) :
    MeasurePreserving (fun p : ForwardNatExtSpace ↦ p.1.1) (natExtMeasure x)
      (GenContFract.genGaussMeasure x) :=
  ⟨measurable_subtype_coe.comp measurable_fst, map_fst_natExtMeasure_eq_genGaussMeasure hx⟩

/-- The second coordinate projection is measure-preserving from `natExtMeasure x` to
`GenContFract.genGaussMeasure x`. -/
theorem measurePreserving_snd_natExtMeasure {x : ℝ} (hx : 0 < x) :
    MeasurePreserving (fun p : ForwardNatExtSpace ↦ p.2.1) (natExtMeasure x)
      (GenContFract.genGaussMeasure x) :=
  ⟨measurable_subtype_coe.comp measurable_snd, map_snd_natExtMeasure_eq_genGaussMeasure hx⟩

/-! ### 2. Full-measure invariant planar domain `natExtGoodSet x` -/

/-- Open `j`-th branch interval `(x / (x + j + 1), x / (x + j))`. -/
noncomputable def branchGoodIoo (x : ℝ) (j : ℕ) : Set ℝ :=
  Ioo (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ)))

theorem branchGoodIoo_def (x : ℝ) (j : ℕ) :
    branchGoodIoo x j = Ioo (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ))) := by rfl

@[simp]
theorem mem_branchGoodIoo_iff (x : ℝ) (j : ℕ) (t : ℝ) :
    t ∈ branchGoodIoo x j ↔ x / (x + (j : ℝ) + 1) < t ∧ t < x / (x + (j : ℝ)) := by rfl

/-- Domain `U` on which `forwardNatExtMap x` maps bijectively onto `goodV x`. -/
noncomputable def goodU (x : ℝ) : Set ForwardNatExtSpace :=
  {p | p.2.1 ∈ Ioo (0 : ℝ) 1 ∧ ∃ j : ℕ, p.1.1 ∈ branchGoodIoo x j}

theorem goodU_def (x : ℝ) :
    goodU x = {p : ForwardNatExtSpace | p.2.1 ∈ Ioo (0 : ℝ) 1 ∧
      ∃ j : ℕ, p.1.1 ∈ branchGoodIoo x j} := by rfl

theorem mem_goodU_iff (x : ℝ) (p : ForwardNatExtSpace) :
    p ∈ goodU x ↔ p.2.1 ∈ Ioo (0 : ℝ) 1 ∧ ∃ j : ℕ, p.1.1 ∈ branchGoodIoo x j := by rfl

/-- Domain `V` on which `backwardNatExtMap x` maps bijectively onto `goodU x`. -/
noncomputable def goodV (x : ℝ) : Set ForwardNatExtSpace :=
  {p | p.1.1 ∈ Ioo (0 : ℝ) 1 ∧ ∃ j : ℕ, p.2.1 ∈ branchGoodIoo x j}

theorem goodV_def (x : ℝ) :
    goodV x = {p : ForwardNatExtSpace | p.1.1 ∈ Ioo (0 : ℝ) 1 ∧
      ∃ j : ℕ, p.2.1 ∈ branchGoodIoo x j} := by rfl

theorem mem_goodV_iff (x : ℝ) (p : ForwardNatExtSpace) :
    p ∈ goodV x ↔ p.1.1 ∈ Ioo (0 : ℝ) 1 ∧ ∃ j : ℕ, p.2.1 ∈ branchGoodIoo x j := by rfl

/-- Intersection `goodU x ∩ goodV x` of the forward and backward good domains. -/
noncomputable def goodUV (x : ℝ) : Set ForwardNatExtSpace :=
  goodU x ∩ goodV x

theorem goodUV_def (x : ℝ) : goodUV x = goodU x ∩ goodV x := by rfl

theorem mem_goodUV_iff (x : ℝ) (p : ForwardNatExtSpace) :
    p ∈ goodUV x ↔ p ∈ goodU x ∧ p ∈ goodV x := by rfl

/-- Full-measure two-sided invariant planar domain on which `𝒯_x` and `𝒮_x` are exact mutual
inverses. -/
noncomputable def natExtGoodSet (x : ℝ) : Set ForwardNatExtSpace :=
  (⋂ n : ℕ, (forwardNatExtMap x)^[n] ⁻¹' goodUV x) ∩
    (⋂ n : ℕ, (backwardNatExtMap x)^[n] ⁻¹' goodUV x)

theorem natExtGoodSet_def (x : ℝ) :
    natExtGoodSet x =
      (⋂ n : ℕ, (forwardNatExtMap x)^[n] ⁻¹' goodUV x) ∩
        (⋂ n : ℕ, (backwardNatExtMap x)^[n] ⁻¹' goodUV x) := by rfl

theorem mem_natExtGoodSet_iff (x : ℝ) (p : ForwardNatExtSpace) :
    p ∈ natExtGoodSet x ↔
      (∀ n : ℕ, (forwardNatExtMap x)^[n] p ∈ goodUV x) ∧
        (∀ n : ℕ, (backwardNatExtMap x)^[n] p ∈ goodUV x) := by
  simp [natExtGoodSet_def]

theorem branchGoodIoo_subset_Ioo {x : ℝ} (hx : 0 < x) (j : ℕ) :
    branchGoodIoo x j ⊆ Ioo 0 1 := by
  intro t ht
  have hd0 : 0 < x + (j : ℝ) := by positivity
  have hd1 : 0 < x + (j : ℝ) + 1 := by positivity
  refine ⟨lt_trans (div_pos hx hd1) ht.1, lt_of_lt_of_le ht.2 ?_⟩
  rw [div_le_one hd0]
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem measurableSet_branchGoodIoo (x : ℝ) (j : ℕ) : MeasurableSet (branchGoodIoo x j) :=
  measurableSet_Ioo

theorem measurableSet_goodU (x : ℝ) : MeasurableSet (goodU x) := by
  have h1 : Measurable (fun p : ForwardNatExtSpace ↦ p.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  have h2 : Measurable (fun p : ForwardNatExtSpace ↦ p.2.1) :=
    measurable_subtype_coe.comp measurable_snd
  have heq : goodU x =
      ((fun p : ForwardNatExtSpace ↦ p.2.1) ⁻¹' Ioo 0 1) ∩
        ⋃ j : ℕ, (fun p : ForwardNatExtSpace ↦ p.1.1) ⁻¹' branchGoodIoo x j := by
    ext p; simp [goodU_def]
  rw [heq]
  exact (h2 measurableSet_Ioo).inter
    (MeasurableSet.iUnion fun j ↦ h1 (measurableSet_branchGoodIoo x j))

theorem measurableSet_goodV (x : ℝ) : MeasurableSet (goodV x) := by
  have h1 : Measurable (fun p : ForwardNatExtSpace ↦ p.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  have h2 : Measurable (fun p : ForwardNatExtSpace ↦ p.2.1) :=
    measurable_subtype_coe.comp measurable_snd
  have heq : goodV x =
      ((fun p : ForwardNatExtSpace ↦ p.1.1) ⁻¹' Ioo 0 1) ∩
        ⋃ j : ℕ, (fun p : ForwardNatExtSpace ↦ p.2.1) ⁻¹' branchGoodIoo x j := by
    ext p; simp [goodV_def]
  rw [heq]
  exact (h1 measurableSet_Ioo).inter
    (MeasurableSet.iUnion fun j ↦ h2 (measurableSet_branchGoodIoo x j))

theorem measurableSet_goodUV (x : ℝ) : MeasurableSet (goodUV x) :=
  (measurableSet_goodU x).inter (measurableSet_goodV x)

theorem measurableSet_natExtGoodSet (x : ℝ) : MeasurableSet (natExtGoodSet x) := by
  rw [natExtGoodSet_def]
  refine (MeasurableSet.iInter fun n ↦ ?_).inter (MeasurableSet.iInter fun n ↦ ?_)
  · exact (measurable_forwardNatExtMap x).iterate n (measurableSet_goodUV x)
  · exact (measurable_backwardNatExtMap x).iterate n (measurableSet_goodUV x)

private noncomputable def natExtBoundarySet (x : ℝ) : Set ℝ :=
  {0, 1} ∪ ⋃ j : ℕ, {x / (x + (j : ℝ))}

private lemma countable_natExtBoundarySet (x : ℝ) : (natExtBoundarySet x).Countable :=
  (Set.Countable.insert 0 (countable_singleton 1)).union
    (Set.countable_iUnion fun _ ↦ countable_singleton _)

private lemma genGaussMeasure_natExtBoundarySet (x : ℝ) :
    GenContFract.genGaussMeasure x (natExtBoundarySet x) = 0 := by
  rw [← Set.biUnion_of_singleton (natExtBoundarySet x),
    measure_biUnion_null_iff (countable_natExtBoundarySet x)]
  intro a _
  exact GenContFract.genGaussMeasure_singleton x a

private lemma mem_branchGoodIoo_of_mem_Icc_of_notMem {x t : ℝ} (hx : 0 < x)
    (ht : t ∈ Icc (0 : ℝ) 1) (hnb : t ∉ natExtBoundarySet x) :
    t ∈ Ioo (0 : ℝ) 1 ∧ ∃ j : ℕ, t ∈ branchGoodIoo x j := by
  have ht0 : t ≠ 0 := fun h ↦ hnb (Or.inl (Or.inl h))
  have ht1 : t ≠ 1 := fun h ↦ hnb (Or.inl (Or.inr h))
  have htIoc : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
  rw [← iUnion_Ioc_forwardBranch_eq_Ioc hx, mem_iUnion] at htIoc
  rcases htIoc with ⟨j, hj⟩
  have htj : t ≠ x / (x + (j : ℝ)) := fun h ↦ hnb (Or.inr (mem_iUnion.mpr ⟨j, h⟩))
  exact ⟨⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩,
    j, hj.1, lt_of_le_of_ne hj.2 htj⟩

theorem natExtMeasure_goodUV_compl_eq_zero {x : ℝ} (hx : 0 < x) :
    natExtMeasure x (goodUV x)ᶜ = 0 := by
  have hsub : (goodUV x)ᶜ ⊆
      ((fun p : ForwardNatExtSpace ↦ p.1.1) ⁻¹' natExtBoundarySet x) ∪
        ((fun p : ForwardNatExtSpace ↦ p.2.1) ⁻¹' natExtBoundarySet x) := by
    intro p hp
    by_contra hnot
    simp only [mem_union, mem_preimage, not_or] at hnot
    have h1 := mem_branchGoodIoo_of_mem_Icc_of_notMem hx (Ico_subset_Icc_self p.1.2) hnot.1
    have h2 := mem_branchGoodIoo_of_mem_Icc_of_notMem hx p.2.2 hnot.2
    exact hp ⟨⟨h2.1, h1.2⟩, ⟨h1.1, h2.2⟩⟩
  have hB_meas : MeasurableSet (natExtBoundarySet x) :=
    (countable_natExtBoundarySet x).measurableSet
  have hm1 : Measurable (fun p : ForwardNatExtSpace ↦ p.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  have hm2 : Measurable (fun p : ForwardNatExtSpace ↦ p.2.1) :=
    measurable_subtype_coe.comp measurable_snd
  have h1 :
      natExtMeasure x ((fun p : ForwardNatExtSpace ↦ p.1.1) ⁻¹' natExtBoundarySet x) = 0 := by
    rw [← Measure.map_apply hm1 hB_meas,
      map_fst_natExtMeasure_eq_genGaussMeasure hx, genGaussMeasure_natExtBoundarySet x]
  have h2 :
      natExtMeasure x ((fun p : ForwardNatExtSpace ↦ p.2.1) ⁻¹' natExtBoundarySet x) = 0 := by
    rw [← Measure.map_apply hm2 hB_meas,
      map_snd_natExtMeasure_eq_genGaussMeasure hx, genGaussMeasure_natExtBoundarySet x]
  exact measure_mono_null hsub (measure_union_null h1 h2)

theorem natExtMeasure_natExtGoodSet_compl_eq_zero {x : ℝ} (hx : 0 < x) :
    natExtMeasure x (natExtGoodSet x)ᶜ = 0 := by
  have hcompl : (natExtGoodSet x)ᶜ =
      (⋃ n : ℕ, (forwardNatExtMap x)^[n] ⁻¹' (goodUV x)ᶜ) ∪
        (⋃ n : ℕ, (backwardNatExtMap x)^[n] ⁻¹' (goodUV x)ᶜ) := by
    rw [natExtGoodSet_def, compl_inter, compl_iInter, compl_iInter]
    rfl
  rw [hcompl]
  refine measure_union_null (measure_iUnion_null fun n ↦ ?_) (measure_iUnion_null fun n ↦ ?_)
  · rw [((measurePreserving_forwardNatExtMap hx).iterate n).measure_preimage
      (measurableSet_goodUV x).compl.nullMeasurableSet]
    exact natExtMeasure_goodUV_compl_eq_zero hx
  · rw [((measurePreserving_backwardNatExtMap hx).iterate n).measure_preimage
      (measurableSet_goodUV x).compl.nullMeasurableSet]
    exact natExtMeasure_goodUV_compl_eq_zero hx

private lemma forwardGaussMap_mem_Ioo_of_mem_branchGoodIoo {x t : ℝ} (hx : 0 < x) {j : ℕ}
    (ht : t ∈ branchGoodIoo x j) : forwardGaussMap x t ∈ Ioo (0 : ℝ) 1 := by
  have hd0 : 0 < x + (j : ℝ) := by positivity
  have hd1 : 0 < x + (j : ℝ) + 1 := by positivity
  have ht0 : 0 < t := lt_trans (div_pos hx hd1) ht.1
  rw [forwardGaussMap_eq_sub_on_Ioc hx (Ioo_subset_Ioc_self ht)]
  have h1 : t * (x + (j : ℝ)) < x := (lt_div_iff₀ hd0).mp ht.2
  have h2 : x < t * (x + (j : ℝ) + 1) := (div_lt_iff₀ hd1).mp ht.1
  have hlow : x + (j : ℝ) < x / t := (lt_div_iff₀ ht0).mpr (by linarith)
  have hhigh : x / t < x + (j : ℝ) + 1 := (div_lt_iff₀ ht0).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

theorem natExtD1_eq_add_of_mem_branchGoodIoo {x t : ℝ} (hx : 0 < x) {j : ℕ}
    (ht : t ∈ branchGoodIoo x j) : natExtD1 x t = x + (j : ℝ) := by
  have htIoc : t ∈ Ioc (0 : ℝ) 1 := Ioo_subset_Ioc_self (branchGoodIoo_subset_Ioo hx j ht)
  have hdig : forwardDigit x t = j + 1 :=
    (forwardDigit_eq_add_one_iff_mem_Ioc hx htIoc j).mpr (Ioo_subset_Ioc_self ht)
  rw [natExtD1_apply, hdig]
  push_cast
  ring

theorem forwardNatExtMap_props_of_mem_goodU {x : ℝ} (hx : 0 < x) {p : ForwardNatExtSpace}
    (hp : p ∈ goodU x) {j : ℕ} (hj : p.1.1 ∈ branchGoodIoo x j) :
    natExtD1 x p.1.1 = x + (j : ℝ) ∧
      (forwardNatExtMap x p).1.1 = forwardGaussMap x p.1.1 ∧
      (forwardNatExtMap x p).2.1 = forwardBranch x j p.2.1 ∧
      forwardNatExtMap x p ∈ goodV x ∧
      backwardNatExtMap x (forwardNatExtMap x p) = p := by
  have ht0 : p.1.1 ≠ 0 := (branchGoodIoo_subset_Ioo hx j hj).1.ne'
  have hd1 : natExtD1 x p.1.1 = x + (j : ℝ) := natExtD1_eq_add_of_mem_branchGoodIoo hx hj
  have hfst : (forwardNatExtMap x p).1.1 = forwardGaussMap x p.1.1 :=
    semiconj_fst_forwardNatExtMap hx p
  have hsnd : (forwardNatExtMap x p).2.1 = forwardBranch x j p.2.1 := by
    rw [forwardNatExtMap_apply, dite_eq_left ⟨hx, ht0⟩]
    dsimp only
    rw [hd1, forwardBranch_apply]
  have hT_Ioo : (forwardNatExtMap x p).1.1 ∈ Ioo (0 : ℝ) 1 := by
    rw [hfst]
    exact forwardGaussMap_mem_Ioo_of_mem_branchGoodIoo hx hj
  have hB_Ioo : (forwardNatExtMap x p).2.1 ∈ branchGoodIoo x j := by
    rw [hsnd]
    exact forwardBranch_mem_Ioo hx j hp.1
  have hV : forwardNatExtMap x p ∈ goodV x := ⟨hT_Ioo, j, hB_Ioo⟩
  have hdig2 : forwardDigit x (forwardNatExtMap x p).2.1 = j + 1 := by
    rw [hsnd]
    exact forwardDigit_forwardBranch hx j (Ioo_subset_Ico_self hp.1)
  have hd2 : natExtD1 x (forwardNatExtMap x p).2.1 = x + (j : ℝ) := by
    rw [natExtD1_apply, hdig2]
    push_cast
    ring
  have hq2_ne : (forwardNatExtMap x p).2.1 ≠ 0 := (branchGoodIoo_subset_Ioo hx j hB_Ioo).1.ne'
  have hlt : x < natExtD1 x (forwardNatExtMap x p).2.1 + (forwardNatExtMap x p).1.1 := by
    rw [hd2]
    linarith [hT_Ioo.1, Nat.cast_nonneg (α := ℝ) j]
  have hinv : backwardNatExtMap x (forwardNatExtMap x p) = p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [backwardNatExtMap_apply, dite_eq_left ⟨hx, hq2_ne, hlt⟩]
      dsimp only
      rw [hd2, hfst, ← forwardBranch_apply]
      exact forwardBranch_forwardGaussMap_of_mem_Ioc hx (Ioo_subset_Ioc_self hj)
    · rw [backwardNatExtMap_apply, dite_eq_left ⟨hx, hq2_ne, hlt⟩]
      dsimp only
      rw [hsnd]
      exact forwardGaussMap_forwardBranch hx j (Ioo_subset_Ico_self hp.1)
  exact ⟨hd1, hfst, hsnd, hV, hinv⟩

theorem backwardNatExtMap_props_of_mem_goodV {x : ℝ} (hx : 0 < x) {p : ForwardNatExtSpace}
    (hp : p ∈ goodV x) {j : ℕ} (hj : p.2.1 ∈ branchGoodIoo x j) :
    natExtD1 x p.2.1 = x + (j : ℝ) ∧
      (backwardNatExtMap x p).2.1 = forwardGaussMap x p.2.1 ∧
      (backwardNatExtMap x p).1.1 = forwardBranch x j p.1.1 ∧
      forwardDigit x (backwardNatExtMap x p).1.1 = forwardDigit x p.2.1 ∧
      forwardGaussMap x (backwardNatExtMap x p).1.1 = p.1.1 ∧
      backwardNatExtMap x p ∈ goodU x ∧
      forwardNatExtMap x (backwardNatExtMap x p) = p := by
  have hy0 : p.2.1 ≠ 0 := (branchGoodIoo_subset_Ioo hx j hj).1.ne'
  have hd2 : natExtD1 x p.2.1 = x + (j : ℝ) := natExtD1_eq_add_of_mem_branchGoodIoo hx hj
  have hlt : x < natExtD1 x p.2.1 + p.1.1 := by
    rw [hd2]
    linarith [hp.1.1, Nat.cast_nonneg (α := ℝ) j]
  have hfst : (backwardNatExtMap x p).1.1 = forwardBranch x j p.1.1 := by
    rw [backwardNatExtMap_apply, dite_eq_left ⟨hx, hy0, hlt⟩]
    dsimp only
    rw [hd2, forwardBranch_apply]
  have hsnd : (backwardNatExtMap x p).2.1 = forwardGaussMap x p.2.1 := by
    rw [backwardNatExtMap_apply, dite_eq_left ⟨hx, hy0, hlt⟩]
  have hB_Ioo : (backwardNatExtMap x p).1.1 ∈ branchGoodIoo x j := by
    rw [hfst]
    exact forwardBranch_mem_Ioo hx j hp.1
  have hT_Ioo : (backwardNatExtMap x p).2.1 ∈ Ioo (0 : ℝ) 1 := by
    rw [hsnd]
    exact forwardGaussMap_mem_Ioo_of_mem_branchGoodIoo hx hj
  have hU : backwardNatExtMap x p ∈ goodU x := ⟨hT_Ioo, j, hB_Ioo⟩
  have hdig_eq : forwardDigit x (backwardNatExtMap x p).1.1 = forwardDigit x p.2.1 := by
    have h1 : forwardDigit x (backwardNatExtMap x p).1.1 = j + 1 := by
      rw [hfst]
      exact forwardDigit_forwardBranch hx j (Ioo_subset_Ico_self hp.1)
    have h2 : forwardDigit x p.2.1 = j + 1 :=
      (forwardDigit_eq_add_one_iff_mem_Ioc hx
        (Ioo_subset_Ioc_self (branchGoodIoo_subset_Ioo hx j hj)) j).mpr
        (Ioo_subset_Ioc_self hj)
    exact h1.trans h2.symm
  have hgauss_eq : forwardGaussMap x (backwardNatExtMap x p).1.1 = p.1.1 := by
    rw [hfst]
    exact forwardGaussMap_forwardBranch hx j (Ioo_subset_Ico_self hp.1)
  have hq1_ne : (backwardNatExtMap x p).1.1 ≠ 0 := (branchGoodIoo_subset_Ioo hx j hB_Ioo).1.ne'
  have hd1 : natExtD1 x (backwardNatExtMap x p).1.1 = x + (j : ℝ) :=
    natExtD1_eq_add_of_mem_branchGoodIoo hx hB_Ioo
  have hinv : forwardNatExtMap x (backwardNatExtMap x p) = p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact (semiconj_fst_forwardNatExtMap hx _).trans hgauss_eq
    · rw [forwardNatExtMap_apply, dite_eq_left ⟨hx, hq1_ne⟩]
      dsimp only
      rw [hd1, hsnd, ← forwardBranch_apply]
      exact forwardBranch_forwardGaussMap_of_mem_Ioc hx (Ioo_subset_Ioc_self hj)
  exact ⟨hd2, hsnd, hfst, hdig_eq, hgauss_eq, hU, hinv⟩

theorem backwardNatExtMap_forwardNatExtMap_of_mem_goodU {x : ℝ} (hx : 0 < x)
    {p : ForwardNatExtSpace} (hp : p ∈ goodU x) :
    backwardNatExtMap x (forwardNatExtMap x p) = p :=
  let ⟨_, _j, hj⟩ := hp
  (forwardNatExtMap_props_of_mem_goodU hx hp hj).2.2.2.2

theorem forwardNatExtMap_backwardNatExtMap_of_mem_goodV {x : ℝ} (hx : 0 < x)
    {p : ForwardNatExtSpace} (hp : p ∈ goodV x) :
    forwardNatExtMap x (backwardNatExtMap x p) = p :=
  let ⟨_, _j, hj⟩ := hp
  (backwardNatExtMap_props_of_mem_goodV hx hp hj).2.2.2.2.2.2

theorem mapsTo_forwardNatExtMap_natExtGoodSet {x : ℝ} (hx : 0 < x) :
    MapsTo (forwardNatExtMap x) (natExtGoodSet x) (natExtGoodSet x) := by
  intro p hp
  rw [mem_natExtGoodSet_iff] at hp ⊢
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [← Function.iterate_succ_apply (forwardNatExtMap x) n p]
    exact hp.1 (n + 1)
  · cases n with
    | zero => simpa using hp.1 1
    | succ m =>
      have hpU : p ∈ goodU x := by simpa using (hp.1 0).1
      rw [Function.iterate_succ_apply, backwardNatExtMap_forwardNatExtMap_of_mem_goodU hx hpU]
      exact hp.2 m

theorem mapsTo_backwardNatExtMap_natExtGoodSet {x : ℝ} (hx : 0 < x) :
    MapsTo (backwardNatExtMap x) (natExtGoodSet x) (natExtGoodSet x) := by
  intro p hp
  rw [mem_natExtGoodSet_iff] at hp ⊢
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · cases n with
    | zero => simpa using hp.2 1
    | succ m =>
      have hpV : p ∈ goodV x := by simpa using (hp.2 0).2
      rw [Function.iterate_succ_apply, forwardNatExtMap_backwardNatExtMap_of_mem_goodV hx hpV]
      exact hp.1 m
  · rw [← Function.iterate_succ_apply (backwardNatExtMap x) n p]
    exact hp.2 (n + 1)

theorem backwardNatExtMap_forwardNatExtMap_of_mem_natExtGoodSet {x : ℝ} (hx : 0 < x)
    {p : ForwardNatExtSpace} (hp : p ∈ natExtGoodSet x) :
    backwardNatExtMap x (forwardNatExtMap x p) = p :=
  backwardNatExtMap_forwardNatExtMap_of_mem_goodU hx ((mem_natExtGoodSet_iff x p).mp hp |>.1 0).1

theorem forwardNatExtMap_backwardNatExtMap_of_mem_natExtGoodSet {x : ℝ} (hx : 0 < x)
    {p : ForwardNatExtSpace} (hp : p ∈ natExtGoodSet x) :
    forwardNatExtMap x (backwardNatExtMap x p) = p :=
  forwardNatExtMap_backwardNatExtMap_of_mem_goodV hx ((mem_natExtGoodSet_iff x p).mp hp |>.2 0).2

/-! ### 3. Forward map `natExtToBilateral x` into `BilateralExtension (forwardGaussMap x)` -/

/-- Constant zero two-sided orbit in `BilateralExtension (forwardGaussMap x)`. -/
noncomputable def zeroOrbit (x : ℝ) : BilateralExtension (forwardGaussMap x) :=
  ⟨fun _ ↦ 0, fun _ ↦ forwardGaussMap_zero x⟩

theorem zeroOrbit_def (x : ℝ) :
    zeroOrbit x = ⟨fun _ ↦ 0, fun _ ↦ forwardGaussMap_zero x⟩ := by rfl

@[simp]
theorem zeroOrbit_apply_val (x : ℝ) (k : ℤ) : (zeroOrbit x).1 k = 0 := by rfl

private lemma natExtGoodSet_orbit_mem {x : ℝ} (hx : 0 < x) {p : ForwardNatExtSpace}
    (hp : p ∈ natExtGoodSet x) (k : ℤ) :
    forwardGaussMap x
      (match k with
        | Int.ofNat n => ((forwardNatExtMap x)^[n] p).1.1
        | Int.negSucc m => ((backwardNatExtMap x)^[m + 1] p).1.1) =
      match k + 1 with
        | Int.ofNat n => ((forwardNatExtMap x)^[n] p).1.1
        | Int.negSucc m => ((backwardNatExtMap x)^[m + 1] p).1.1 := by
  have hp' := (mem_natExtGoodSet_iff x p).mp hp
  cases k with
  | ofNat n =>
    change forwardGaussMap x ((forwardNatExtMap x)^[n] p).1.1 =
      ((forwardNatExtMap x)^[n + 1] p).1.1
    rw [Function.iterate_succ_apply']
    exact (semiconj_fst_forwardNatExtMap hx _).symm
  | negSucc m =>
    cases m with
    | zero =>
      change forwardGaussMap x ((backwardNatExtMap x)^[1] p).1.1 =
        ((forwardNatExtMap x)^[0] p).1.1
      rw [Function.iterate_one, Function.iterate_zero_apply]
      obtain ⟨_, j, hj⟩ := (hp'.2 0).2
      exact (backwardNatExtMap_props_of_mem_goodV hx (hp'.2 0).2 hj).2.2.2.2.1
    | succ m =>
      have hstep : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hstep]
      dsimp only
      rw [Function.iterate_succ_apply' (backwardNatExtMap x) (m + 1)]
      obtain ⟨_, j, hj⟩ := (hp'.2 (m + 1)).2
      exact (backwardNatExtMap_props_of_mem_goodV hx (hp'.2 (m + 1)).2 hj).2.2.2.2.1

/-- Forward conjugacy `ForwardNatExtSpace → BilateralExtension (forwardGaussMap x)`. -/
noncomputable def natExtToBilateral (x : ℝ) (p : ForwardNatExtSpace) :
    BilateralExtension (forwardGaussMap x) := by
  classical
  exact if h : 0 < x ∧ p ∈ natExtGoodSet x then
    ⟨fun k ↦ match k with
        | Int.ofNat n => ((forwardNatExtMap x)^[n] p).1.1
        | Int.negSucc m => ((backwardNatExtMap x)^[m + 1] p).1.1,
      natExtGoodSet_orbit_mem h.1 h.2⟩
  else zeroOrbit x

theorem natExtToBilateral_of_mem_ofNat {x : ℝ} (hx : 0 < x) {p : ForwardNatExtSpace}
    (hp : p ∈ natExtGoodSet x) (n : ℕ) :
    (natExtToBilateral x p).1 (Int.ofNat n) = ((forwardNatExtMap x)^[n] p).1.1 := by
  rw [natExtToBilateral, dite_eq_left ⟨hx, hp⟩]

theorem natExtToBilateral_of_mem_negSucc {x : ℝ} (hx : 0 < x) {p : ForwardNatExtSpace}
    (hp : p ∈ natExtGoodSet x) (m : ℕ) :
    (natExtToBilateral x p).1 (Int.negSucc m) = ((backwardNatExtMap x)^[m + 1] p).1.1 := by
  rw [natExtToBilateral, dite_eq_left ⟨hx, hp⟩]

theorem natExtToBilateral_of_mem_neg_nat {x : ℝ} (hx : 0 < x) {p : ForwardNatExtSpace}
    (hp : p ∈ natExtGoodSet x) (m : ℕ) :
    (natExtToBilateral x p).1 (-(m : ℤ)) = ((backwardNatExtMap x)^[m] p).1.1 := by
  cases m with
  | zero => simpa using natExtToBilateral_of_mem_ofNat hx hp 0
  | succ m => exact natExtToBilateral_of_mem_negSucc hx hp m

theorem measurable_natExtToBilateral (x : ℝ) : Measurable (natExtToBilateral x) := by
  classical
  by_cases hx : 0 < x
  · have hfst : Measurable (fun p : ForwardNatExtSpace ↦ p.1.1) :=
      measurable_subtype_coe.comp measurable_fst
    have hmeas_eval : ∀ k : ℤ,
        Measurable (fun p : ForwardNatExtSpace ↦ (natExtToBilateral x p).1 k) := by
      intro k
      have heq : (fun p : ForwardNatExtSpace ↦ (natExtToBilateral x p).1 k) =
          fun p ↦ if p ∈ natExtGoodSet x then
            (match k with
              | Int.ofNat n => ((forwardNatExtMap x)^[n] p).1.1
              | Int.negSucc m => ((backwardNatExtMap x)^[m + 1] p).1.1)
          else 0 := by
        ext p
        by_cases hp : p ∈ natExtGoodSet x
        · rw [ite_eq_left hp, natExtToBilateral, dite_eq_left ⟨hx, hp⟩]
        · rw [ite_eq_right hp, natExtToBilateral, dite_eq_right (fun h ↦ hp h.2),
            zeroOrbit_apply_val]
      rw [heq]
      refine Measurable.ite (measurableSet_natExtGoodSet x) ?_ measurable_const
      cases k with
      | ofNat n => exact hfst.comp ((measurable_forwardNatExtMap x).iterate n)
      | negSucc m => exact hfst.comp ((measurable_backwardNatExtMap x).iterate (m + 1))
    exact Measurable.subtype_mk (Measurable.of_eval hmeas_eval)
  · have heq : natExtToBilateral x = fun _ ↦ zeroOrbit x := by
      ext p k
      rw [natExtToBilateral, dite_eq_right (fun h ↦ hx h.1)]
    rw [heq]
    exact measurable_const

theorem natExtToBilateral_forwardNatExtMap_of_mem {x : ℝ} (hx : 0 < x)
    {p : ForwardNatExtSpace} (hp : p ∈ natExtGoodSet x) :
    natExtToBilateral x (forwardNatExtMap x p) =
      bilateralShift (forwardGaussMap x) (natExtToBilateral x p) := by
  have hp_fwd : forwardNatExtMap x p ∈ natExtGoodSet x :=
    mapsTo_forwardNatExtMap_natExtGoodSet hx hp
  have hinv : backwardNatExtMap x (forwardNatExtMap x p) = p :=
    backwardNatExtMap_forwardNatExtMap_of_mem_natExtGoodSet hx hp
  ext k
  rw [bilateralShift_apply_val]
  cases k with
  | ofNat n =>
    rw [natExtToBilateral_of_mem_ofNat hx hp_fwd n,
      show Int.ofNat n + 1 = Int.ofNat (n + 1) by rfl,
      natExtToBilateral_of_mem_ofNat hx hp (n + 1), Function.iterate_succ_apply]
  | negSucc m =>
    cases m with
    | zero =>
      rw [natExtToBilateral_of_mem_negSucc hx hp_fwd 0,
        show Int.negSucc 0 + 1 = Int.ofNat 0 by rfl, natExtToBilateral_of_mem_ofNat hx hp 0,
        Function.iterate_one, Function.iterate_zero_apply, hinv]
    | succ m =>
      rw [natExtToBilateral_of_mem_negSucc hx hp_fwd (m + 1),
        show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega,
        natExtToBilateral_of_mem_negSucc hx hp m, Function.iterate_succ_apply, hinv]

theorem natExtToBilateral_semiconj_ae {x : ℝ} (hx : 0 < x) :
    natExtToBilateral x ∘ forwardNatExtMap x =ᵐ[natExtMeasure x]
      bilateralShift (forwardGaussMap x) ∘ natExtToBilateral x := by
  have hae : ∀ᵐ p ∂natExtMeasure x, p ∈ natExtGoodSet x :=
    ae_iff.mpr (natExtMeasure_natExtGoodSet_compl_eq_zero hx)
  filter_upwards [hae] with p hp
  exact natExtToBilateral_forwardNatExtMap_of_mem hx hp

theorem measurePreserving_natExtToBilateral {x : ℝ} (hx : 0 < x) :
    MeasurePreserving (natExtToBilateral x) (natExtMeasure x)
      (@bilateralExtensionMeasure _ _ _ _ _
        (GenContFract.isProbabilityMeasure_genGaussMeasure hx)
        (measurePreserving_forwardGaussMap hx)) := by
  have hprob_gauss : IsProbabilityMeasure (GenContFract.genGaussMeasure x) :=
    GenContFract.isProbabilityMeasure_genGaussMeasure hx
  have hprob_nat : IsProbabilityMeasure (natExtMeasure x) :=
    isProbabilityMeasure_natExtMeasure hx
  have hmeas := measurable_natExtToBilateral x
  have hprob_map : IsProbabilityMeasure ((natExtMeasure x).map (natExtToBilateral x)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hprob_nat
  refine ⟨hmeas, bilateralExtensionMeasure_unique (measurePreserving_forwardGaussMap hx) ?_⟩
  intro k _
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
  have hproj_ae : bilateralProj (forwardGaussMap x) (-(m : ℤ)) ∘ natExtToBilateral x =ᵐ[
      natExtMeasure x] fun p ↦ ((backwardNatExtMap x)^[m] p).1.1 := by
    have hae : ∀ᵐ p ∂natExtMeasure x, p ∈ natExtGoodSet x :=
      ae_iff.mpr (natExtMeasure_natExtGoodSet_compl_eq_zero hx)
    filter_upwards [hae] with p hp
    exact natExtToBilateral_of_mem_neg_nat hx hp m
  rw [Measure.map_map (measurable_bilateralProj (forwardGaussMap x) (-(m : ℤ))) hmeas,
    Measure.map_congr hproj_ae]
  have hfst : Measurable (fun p : ForwardNatExtSpace ↦ p.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  have hcomp : (fun p : ForwardNatExtSpace ↦ ((backwardNatExtMap x)^[m] p).1.1) =
      (fun p : ForwardNatExtSpace ↦ p.1.1) ∘ (backwardNatExtMap x)^[m] := rfl
  rw [hcomp, ← Measure.map_map hfst ((measurable_backwardNatExtMap x).iterate m),
    ((measurePreserving_backwardNatExtMap hx).iterate m).map_eq,
    map_fst_natExtMeasure_eq_genGaussMeasure hx]

/-! ### 4. Universal convergence of branch tails and backward map `bilateralToNatExt x` -/

private lemma forwardBranchIter_add_split (x : ℝ) (m k : ℕ) (u : ℕ → ℕ) (y : ℝ) :
    forwardBranchIter x (m + k) (fun i : Fin (m + k) ↦ u i.1) y =
      forwardBranchIter x m (fun i : Fin m ↦ u i.1)
        (forwardBranchIter x k (fun i : Fin k ↦ u (m + i.1)) y) := by
  induction m generalizing u with
  | zero =>
    rw [forwardBranchIter_zero]
    exact forwardBranchIter_congr (Nat.zero_add k) (fun i ↦ by simp) y
  | succ m ih =>
    rw [forwardBranchIter_congr (Nat.succ_add m k)
        (u₁ := fun i : Fin (m + 1 + k) ↦ u i.1)
        (u₂ := fun i : Fin (m + k + 1) ↦ u i.1) (fun i ↦ by simp) y,
      forwardBranchIter_succ, forwardBranchIter_succ]
    refine congrArg (forwardBranch x (u 0)) ?_
    have h1 :
        forwardBranchIter x (m + k) ((fun i : Fin (m + k + 1) ↦ u i.1) ∘ Fin.succ) y =
          forwardBranchIter x (m + k) (fun i : Fin (m + k) ↦ u (i.1 + 1)) y :=
      forwardBranchIter_congr rfl (fun i ↦ by simp [Fin.val_succ]) y
    rw [h1, ih (fun j ↦ u (j + 1))]
    have hy :
        forwardBranchIter x k (fun i : Fin k ↦ u (m + i.1 + 1)) y =
          forwardBranchIter x k (fun i : Fin k ↦ u (m + 1 + i.1)) y :=
      forwardBranchIter_congr rfl (fun i ↦ by simp only [Fin.val_cast]; congr 1; omega) y
    rw [hy]
    exact forwardBranchIter_congr rfl (fun i ↦ by simp [Fin.val_succ]) _

private lemma forwardConvQ_two_step_ge {x : ℝ} (hx : 0 < x) (n : ℕ) (v : Fin (n + 2) → ℕ) :
    x * (forwardConvQ x (n + 1) (v ∘ Fin.castSucc) +
        forwardConvQ x n ((v ∘ Fin.castSucc) ∘ Fin.castSucc)) ≤
      forwardConvQ x (n + 2) v := by
  rw [forwardConvQ_succ x (n + 1) v, forwardConvQPrev_succ]
  have hq : 0 < forwardConvQ x (n + 1) (v ∘ Fin.castSucc) := forwardConvQ_pos hx _ _
  have hv : 0 ≤ (v (Fin.last (n + 1)) : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma forwardConvQ_even_odd_gt {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (∀ v : Fin (2 * k + 3) → ℕ, ((k + 2 : ℕ) : ℝ) * x ^ (k + 2) < forwardConvQ x (2 * k + 3) v) ∧
      (∀ v : Fin (2 * k + 4) → ℕ,
        ((k + 2 : ℕ) : ℝ) * x ^ (k + 3) + x ^ (k + 2) < forwardConvQ x (2 * k + 4) v) := by
  have h1 : ∀ v : Fin 1 → ℕ, x ≤ forwardConvQ x 1 v := fun v ↦ by
    rw [forwardConvQ_succ, forwardConvQ_zero, forwardConvQPrev_zero]
    linarith [Nat.cast_nonneg (α := ℝ) (v (Fin.last 0))]
  have h2 : ∀ v : Fin 2 → ℕ, x ^ 2 + x ≤ forwardConvQ x 2 v := fun v ↦ by
    have hstep := forwardConvQ_two_step_ge hx 0 v
    have h1' := h1 (v ∘ Fin.castSucc)
    rw [forwardConvQ_zero] at hstep
    nlinarith
  induction k with
  | zero =>
    have h3 : ∀ v : Fin 3 → ℕ, (2 : ℝ) * x ^ 2 < forwardConvQ x 3 v := fun v ↦ by
      have hstep := forwardConvQ_two_step_ge hx 1 v
      have h2' := h2 (v ∘ Fin.castSucc)
      have h1' := h1 ((v ∘ Fin.castSucc) ∘ Fin.castSucc)
      have hx3 : 0 < x ^ 3 := pow_pos hx 3
      nlinarith
    have h4 : ∀ v : Fin 4 → ℕ, (2 : ℝ) * x ^ 3 + x ^ 2 < forwardConvQ x 4 v := fun v ↦ by
      have hstep := forwardConvQ_two_step_ge hx 2 v
      have h3' := h3 (v ∘ Fin.castSucc)
      have h2' := h2 ((v ∘ Fin.castSucc) ∘ Fin.castSucc)
      have hx4 : 0 < x ^ 4 := pow_pos hx 4
      nlinarith
    exact ⟨fun v ↦ by simpa using h3 v, fun v ↦ by simpa using h4 v⟩
  | succ k ih =>
    obtain ⟨ih_odd, ih_even⟩ := ih
    have h_odd : ∀ v : Fin (2 * (k + 1) + 3) → ℕ,
        ((k + 3 : ℕ) : ℝ) * x ^ (k + 3) < forwardConvQ x (2 * (k + 1) + 3) v := by
      intro v
      change ((k + 3 : ℕ) : ℝ) * x ^ (k + 3) < forwardConvQ x (2 * k + 5) v
      have hstep :
          x * (forwardConvQ x (2 * k + 4) (v ∘ Fin.castSucc) +
              forwardConvQ x (2 * k + 3) ((v ∘ Fin.castSucc) ∘ Fin.castSucc)) ≤
            forwardConvQ x (2 * k + 5) v :=
        forwardConvQ_two_step_ge hx (2 * k + 3) v
      have he := ih_even (v ∘ Fin.castSucc)
      have ho := ih_odd ((v ∘ Fin.castSucc) ∘ Fin.castSucc)
      have hsum : ((k + 2 : ℕ) : ℝ) * x ^ (k + 3) + x ^ (k + 2) +
          ((k + 2 : ℕ) : ℝ) * x ^ (k + 2) <
          forwardConvQ x (2 * k + 4) (v ∘ Fin.castSucc) +
            forwardConvQ x (2 * k + 3) ((v ∘ Fin.castSucc) ∘ Fin.castSucc) := by linarith
      have hmul := mul_lt_mul_of_pos_left hsum hx
      have hpos : 0 < ((k + 2 : ℕ) : ℝ) * x ^ (k + 4) := by positivity
      have heq : x * (((k + 2 : ℕ) : ℝ) * x ^ (k + 3) + x ^ (k + 2) +
          ((k + 2 : ℕ) : ℝ) * x ^ (k + 2)) =
          ((k + 2 : ℕ) : ℝ) * x ^ (k + 4) + ((k + 3 : ℕ) : ℝ) * x ^ (k + 3) := by
        push_cast; ring
      linarith
    have h_even : ∀ v : Fin (2 * (k + 1) + 4) → ℕ,
        ((k + 3 : ℕ) : ℝ) * x ^ (k + 4) + x ^ (k + 3) < forwardConvQ x (2 * (k + 1) + 4) v := by
      intro v
      change ((k + 3 : ℕ) : ℝ) * x ^ (k + 4) + x ^ (k + 3) < forwardConvQ x (2 * k + 6) v
      have hstep :
          x * (forwardConvQ x (2 * k + 5) (v ∘ Fin.castSucc) +
              forwardConvQ x (2 * k + 4) ((v ∘ Fin.castSucc) ∘ Fin.castSucc)) ≤
            forwardConvQ x (2 * k + 6) v :=
        forwardConvQ_two_step_ge hx (2 * k + 4) v
      have ho : ((k + 3 : ℕ) : ℝ) * x ^ (k + 3) <
          forwardConvQ x (2 * k + 5) (v ∘ Fin.castSucc) :=
        h_odd (v ∘ Fin.castSucc)
      have he := ih_even ((v ∘ Fin.castSucc) ∘ Fin.castSucc)
      have hsum : ((k + 3 : ℕ) : ℝ) * x ^ (k + 3) +
          (((k + 2 : ℕ) : ℝ) * x ^ (k + 3) + x ^ (k + 2)) <
          forwardConvQ x (2 * k + 5) (v ∘ Fin.castSucc) +
            forwardConvQ x (2 * k + 4) ((v ∘ Fin.castSucc) ∘ Fin.castSucc) := by linarith
      have hmul := mul_lt_mul_of_pos_left hsum hx
      have hpos : 0 ≤ ((k + 2 : ℕ) : ℝ) * x ^ (k + 4) := by positivity
      have heq : x * (((k + 3 : ℕ) : ℝ) * x ^ (k + 3) +
          (((k + 2 : ℕ) : ℝ) * x ^ (k + 3) + x ^ (k + 2))) =
          ((k + 3 : ℕ) : ℝ) * x ^ (k + 4) + x ^ (k + 3) +
            ((k + 2 : ℕ) : ℝ) * x ^ (k + 4) := by
        push_cast; ring
      linarith
    exact ⟨h_odd, h_even⟩

private lemma pow_div_forwardConvQ_sq_le {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 3 ≤ m)
    (v : Fin m → ℕ) :
    x ^ m / (forwardConvQ x m v) ^ 2 ≤ max (1 / x) (1 / x ^ 2) / ((m / 2 : ℕ) : ℝ) := by
  have hhalf_pos : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m / 2)
  have hdecomp : (∃ k : ℕ, m = 2 * k + 4) ∨ (∃ k : ℕ, m = 2 * k + 3) := by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact Or.inl ⟨r - 2, by omega⟩
    · exact Or.inr ⟨r - 1, by omega⟩
  rcases hdecomp with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hq := (forwardConvQ_even_odd_gt hx k).2 v
    have hpos : 0 < ((k + 2 : ℕ) : ℝ) * x ^ (k + 3) + x ^ (k + 2) := by positivity
    have hsq : (((k + 2 : ℕ) : ℝ) * x ^ (k + 3) + x ^ (k + 2)) ^ 2 <
        (forwardConvQ x (2 * k + 4) v) ^ 2 := by nlinarith
    have h1 : x ^ (2 * k + 4) / (forwardConvQ x (2 * k + 4) v) ^ 2 <
        x ^ (2 * k + 4) / (((k + 2 : ℕ) : ℝ) * x ^ (k + 3) + x ^ (k + 2)) ^ 2 :=
      div_lt_div_of_pos_left (pow_pos hx _) (sq_pos_of_pos hpos) hsq
    have hden_eq : (((k + 2 : ℕ) : ℝ) * x ^ (k + 3) + x ^ (k + 2)) ^ 2 =
        x ^ (2 * k + 4) * (((k + 2 : ℕ) : ℝ) * x + 1) ^ 2 := by
      rw [show 2 * k + 4 = (k + 2) + (k + 2) by omega, pow_add, pow_succ]
      ring
    have hfrac : x ^ (2 * k + 4) / (((k + 2 : ℕ) : ℝ) * x ^ (k + 3) + x ^ (k + 2)) ^ 2 =
        1 / (((k + 2 : ℕ) : ℝ) * x + 1) ^ 2 := by
      rw [hden_eq, div_mul_eq_div_div, div_self (pow_pos hx _).ne']
    have hk_eq : ((2 * k + 4) / 2 : ℕ) = k + 2 := by omega
    have hkx : (((k + 2 : ℕ) : ℝ) * x) ^ 2 ≤ (((k + 2 : ℕ) : ℝ) * x + 1) ^ 2 := by
      have : 0 ≤ ((k + 2 : ℕ) : ℝ) * x := by positivity
      nlinarith
    have h2 : 1 / (((k + 2 : ℕ) : ℝ) * x + 1) ^ 2 ≤ 1 / (((k + 2 : ℕ) : ℝ) * x) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hkx
    have h3 : 1 / (((k + 2 : ℕ) : ℝ) * x) ^ 2 ≤ (1 / x ^ 2) / ((k + 2 : ℕ) : ℝ) := by
      rw [mul_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hge1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
      nlinarith [sq_nonneg ((k + 2 : ℕ) : ℝ), sq_pos_of_pos hx]
    have h4 : (1 / x ^ 2) / ((k + 2 : ℕ) : ℝ) ≤ max (1 / x) (1 / x ^ 2) / ((k + 2 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    rw [hk_eq]
    linarith
  · have hq := (forwardConvQ_even_odd_gt hx k).1 v
    have hpos : 0 < ((k + 2 : ℕ) : ℝ) * x ^ (k + 2) := by positivity
    have hsq : (((k + 2 : ℕ) : ℝ) * x ^ (k + 2)) ^ 2 <
        (forwardConvQ x (2 * k + 3) v) ^ 2 := by nlinarith
    have h1 : x ^ (2 * k + 3) / (forwardConvQ x (2 * k + 3) v) ^ 2 <
        x ^ (2 * k + 3) / (((k + 2 : ℕ) : ℝ) * x ^ (k + 2)) ^ 2 :=
      div_lt_div_of_pos_left (pow_pos hx _) (sq_pos_of_pos hpos) hsq
    have hden_eq : (((k + 2 : ℕ) : ℝ) * x ^ (k + 2)) ^ 2 =
        x ^ (2 * k + 3) * (((k + 2 : ℕ) : ℝ) ^ 2 * x) := by
      rw [mul_pow, ← pow_mul, show (k + 2) * 2 = 2 * k + 3 + 1 by omega, pow_succ]
      ring
    have hfrac : x ^ (2 * k + 3) / (((k + 2 : ℕ) : ℝ) * x ^ (k + 2)) ^ 2 =
        1 / (((k + 2 : ℕ) : ℝ) ^ 2 * x) := by
      rw [hden_eq, div_mul_eq_div_div, div_self (pow_pos hx _).ne']
    have hk_le : (((2 * k + 3) / 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
      have : (2 * k + 3) / 2 = k + 1 := by omega
      rw [this]
      push_cast
      nlinarith
    have h2 : 1 / (((k + 2 : ℕ) : ℝ) ^ 2 * x) ≤
        (1 / x) / (((2 * k + 3) / 2 : ℕ) : ℝ) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : (1 / x) / (((2 * k + 3) / 2 : ℕ) : ℝ) ≤
        max (1 / x) (1 / x ^ 2) / (((2 * k + 3) / 2 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith

private lemma tendsto_const_div_half_nat_zero (C : ℝ) :
    Tendsto (fun m : ℕ ↦ C / ((m / 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hq : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  exact (tendsto_const_div_atTop_nhds_zero_nat C).comp hq

theorem cauchySeq_forwardBranchIter {x : ℝ} (hx : 0 < x) (u : ℕ → ℕ) :
    CauchySeq (fun m ↦ forwardBranchIter x m (fun k : Fin m ↦ u k.1) 0) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N0, hN0⟩ := (tendsto_const_div_half_nat_zero (max (1 / x) (1 / x ^ 2))).eventually
    (gt_mem_nhds hε) |> eventually_atTop.mp
  refine ⟨max N0 3, fun n hn ↦ ?_⟩
  set N := max N0 3
  have hN3 : 3 ≤ N := le_max_right _ _
  have hN0_le : N0 ≤ N := le_max_left _ _
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [forwardBranchIter_add_split]
  set z := forwardBranchIter x k (fun i : Fin k ↦ u (N + i.1)) 0
  have hz_mem : z ∈ Icc (0 : ℝ) 1 :=
    forwardBranchIter_mem_unit_Icc hx k _ ⟨le_rfl, zero_le_one⟩
  have hdiff := abs_forwardBranchIter_sub_le hx N (fun i : Fin N ↦ u i.1)
    ⟨le_rfl, zero_le_one⟩ hz_mem
  have hq := forwardConvQ_pos hx N (fun i : Fin N ↦ u i.1)
  have hqp := forwardConvQPrev_nonneg hx N (fun i : Fin N ↦ u i.1)
  have hden_le : (forwardConvQ x N (fun i : Fin N ↦ u i.1)) ^ 2 ≤
      forwardConvQ x N (fun i : Fin N ↦ u i.1) *
        (forwardConvQ x N (fun i : Fin N ↦ u i.1) +
          forwardConvQPrev x N (fun i : Fin N ↦ u i.1)) := by nlinarith
  have h1 : x ^ N / (forwardConvQ x N (fun i : Fin N ↦ u i.1) *
        (forwardConvQ x N (fun i : Fin N ↦ u i.1) +
          forwardConvQPrev x N (fun i : Fin N ↦ u i.1))) ≤
      x ^ N / (forwardConvQ x N (fun i : Fin N ↦ u i.1)) ^ 2 :=
    div_le_div_of_nonneg_left (pow_nonneg hx.le N) (sq_pos_of_pos hq) hden_le
  have h2 := pow_div_forwardConvQ_sq_le hx hN3 (fun i : Fin N ↦ u i.1)
  have h3 := hN0 N hN0_le
  rw [Real.dist_eq]
  exact ((hdiff.trans h1).trans h2).trans_lt h3

theorem limUnder_forwardBranchIter_mem_Ioo {x : ℝ} (hx : 0 < x) (u : ℕ → ℕ) :
    limUnder atTop (fun m ↦ forwardBranchIter x m (fun k : Fin m ↦ u k.1) 0) ∈ Ioo (0 : ℝ) 1 := by
  let f : ℕ → ℝ := fun m ↦ forwardBranchIter x m (fun k : Fin m ↦ u k.1) 0
  let u2 : Fin 2 → ℕ := fun k ↦ u k.1
  let a : ℝ := forwardBranchIter x 2 u2 0
  let b : ℝ := forwardBranchIter x 2 u2 1
  have ha0 : 0 < a := by
    dsimp [a, u2]
    rw [forwardBranchIter_succ, forwardBranchIter_succ, forwardBranchIter_zero,
      forwardBranch_apply, forwardBranch_apply]
    positivity
  have hb1 : b < 1 := by
    dsimp [b, u2]
    rw [forwardBranchIter_succ, forwardBranchIter_succ, forwardBranchIter_zero,
      forwardBranch_apply, forwardBranch_apply]
    simp only [Function.comp_apply, Fin.val_succ, Fin.val_zero, zero_add]
    have hpos : 0 < x / (x + (u 1 : ℝ) + 1) := by positivity
    have hlt : x < x + (u 0 : ℝ) + x / (x + (u 1 : ℝ) + 1) := by
      linarith [Nat.cast_nonneg (α := ℝ) (u 0)]
    exact (div_lt_one (by linarith)).mpr hlt
  have hmem : ∀ m ≥ 2, f m ∈ Icc a b := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    dsimp [f]
    rw [forwardBranchIter_add_split]
    set z := forwardBranchIter x r (fun i : Fin r ↦ u (2 + i.1)) 0
    have hz : z ∈ Icc (0 : ℝ) 1 := forwardBranchIter_mem_unit_Icc hx r _ ⟨le_rfl, zero_le_one⟩
    have hmono := (strictMonoOn_forwardBranchIter_of_even hx (even_two : Even 2) u2).monotoneOn
    exact ⟨hmono le_rfl hz.1 hz.1, hmono hz.1 zero_le_one hz.2⟩
  have htend := (cauchySeq_forwardBranchIter hx u).tendsto_limUnder
  have hlim_Icc : limUnder atTop f ∈ Icc a b :=
    isClosed_Icc.mem_of_tendsto htend (eventually_atTop.mpr ⟨2, hmem⟩)
  exact ⟨lt_of_lt_of_le ha0 hlim_Icc.1, lt_of_le_of_lt hlim_Icc.2 hb1⟩

/-- Full-measure two-sided open-unit-interval orbit set in
`BilateralExtension (forwardGaussMap x)`. -/
def bilateralGoodSet (x : ℝ) : Set (BilateralExtension (forwardGaussMap x)) :=
  {ξ | ∀ k : ℤ, ξ.1 k ∈ Ioo (0 : ℝ) 1}

theorem bilateralGoodSet_def (x : ℝ) :
    bilateralGoodSet x = {ξ : BilateralExtension (forwardGaussMap x) |
      ∀ k : ℤ, ξ.1 k ∈ Ioo (0 : ℝ) 1} := by rfl

theorem mem_bilateralGoodSet_iff (x : ℝ) (ξ : BilateralExtension (forwardGaussMap x)) :
    ξ ∈ bilateralGoodSet x ↔ ∀ k : ℤ, ξ.1 k ∈ Ioo (0 : ℝ) 1 := by rfl

theorem measurableSet_bilateralGoodSet (x : ℝ) : MeasurableSet (bilateralGoodSet x) := by
  have heq : bilateralGoodSet x = ⋂ k : ℤ, bilateralProj (forwardGaussMap x) k ⁻¹' Ioo 0 1 := by
    ext ξ; simp [bilateralGoodSet_def]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    measurable_bilateralProj (forwardGaussMap x) k measurableSet_Ioo

theorem bilateralExtensionMeasure_bilateralGoodSet_compl_eq_zero {x : ℝ} (hx : 0 < x) :
    (@bilateralExtensionMeasure _ _ _ _ _
        (GenContFract.isProbabilityMeasure_genGaussMeasure hx)
        (measurePreserving_forwardGaussMap hx))
      (bilateralGoodSet x)ᶜ = 0 := by
  have hprob : IsProbabilityMeasure (GenContFract.genGaussMeasure x) :=
    GenContFract.isProbabilityMeasure_genGaussMeasure hx
  have heq : (bilateralGoodSet x)ᶜ =
      ⋃ k : ℤ, bilateralProj (forwardGaussMap x) k ⁻¹' (Ioo (0 : ℝ) 1)ᶜ := by
    ext ξ; simp [bilateralGoodSet_def]
  rw [heq]
  refine measure_iUnion_null fun k ↦ ?_
  rw [(measurePreserving_bilateralProj (measurePreserving_forwardGaussMap hx) k).measure_preimage
    measurableSet_Ioo.compl.nullMeasurableSet]
  have hsub : (Ioo (0 : ℝ) 1)ᶜ ⊆ (Icc (0 : ℝ) 1)ᶜ ∪ ({0} ∪ {1}) := by
    intro t ht
    by_cases hIcc : t ∈ Icc (0 : ℝ) 1
    · right
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      · exact Or.inr (eq_of_le_of_not_lt hIcc.2 fun ht1 ↦
          ht ⟨lt_of_le_of_ne hIcc.1 (Ne.symm ht0), ht1⟩)
    · exact Or.inl hIcc
  exact measure_mono_null hsub (measure_union_null (GenContFract.genGaussMeasure_compl_Icc x)
    (measure_union_null (GenContFract.genGaussMeasure_singleton x 0)
      (GenContFract.genGaussMeasure_singleton x 1)))

/-- Backward continued-fraction coordinate `y(ξ)` extracted from the past tail `k ≤ -1`. -/
noncomputable def bilateralTailCoord (x : ℝ)
    (ξ : BilateralExtension (forwardGaussMap x)) : ℝ :=
  limUnder atTop (fun m ↦
    forwardBranchIter x m (fun k : Fin m ↦ forwardDigit x (ξ.1 (-((k.1 : ℤ) + 1))) - 1) 0)

theorem bilateralTailCoord_def (x : ℝ) (ξ : BilateralExtension (forwardGaussMap x)) :
    bilateralTailCoord x ξ = limUnder atTop (fun m ↦
      forwardBranchIter x m (fun k : Fin m ↦ forwardDigit x (ξ.1 (-((k.1 : ℤ) + 1))) - 1) 0) := by
  rfl

theorem bilateralTailCoord_mem_Ioo {x : ℝ} (hx : 0 < x)
    (ξ : BilateralExtension (forwardGaussMap x)) :
    bilateralTailCoord x ξ ∈ Ioo (0 : ℝ) 1 := by
  rw [bilateralTailCoord_def]
  exact limUnder_forwardBranchIter_mem_Ioo hx
    (fun k ↦ forwardDigit x (ξ.1 (-((k : ℤ) + 1))) - 1)

theorem bilateralTailCoord_eq_forwardBranch_shiftInv {x : ℝ} (hx : 0 < x)
    (ξ : BilateralExtension (forwardGaussMap x)) :
    bilateralTailCoord x ξ =
      forwardBranch x (forwardDigit x (ξ.1 (-1)) - 1)
        (bilateralTailCoord x (bilateralShiftInv (forwardGaussMap x) ξ)) := by
  let u : ℕ → ℕ := fun k ↦ forwardDigit x (ξ.1 (-((k : ℤ) + 1))) - 1
  let f : ℕ → ℝ := fun m ↦ forwardBranchIter x m (fun k : Fin m ↦ u k.1) 0
  let v : ℕ → ℕ := fun k ↦ forwardDigit x ((bilateralShiftInv (forwardGaussMap x) ξ).1
    (-((k : ℤ) + 1))) - 1
  let g : ℕ → ℝ := fun m ↦ forwardBranchIter x m (fun k : Fin m ↦ v k.1) 0
  have hv : ∀ k : ℕ, v k = u (k + 1) := fun k ↦ by
    dsimp only [v, u]
    rw [bilateralShiftInv_apply_val]
    congr 3
  have hf_succ : ∀ m : ℕ, f (m + 1) = forwardBranch x (u 0) (g m) := fun m ↦ by
    dsimp only [f, g]
    rw [forwardBranchIter_succ]
    refine congrArg (forwardBranch x (u 0)) ?_
    exact forwardBranchIter_congr rfl (fun k ↦ (hv k.1).symm) 0
  have htend_f : Tendsto (fun m ↦ f (m + 1)) atTop (𝓝 (bilateralTailCoord x ξ)) := by
    rw [bilateralTailCoord_def]
    exact (tendsto_add_atTop_iff_nat 1).mpr (cauchySeq_forwardBranchIter hx u).tendsto_limUnder
  set L' := bilateralTailCoord x (bilateralShiftInv (forwardGaussMap x) ξ)
  have htend_g : Tendsto g atTop (𝓝 L') := by
    dsimp only [L']
    rw [bilateralTailCoord_def]
    exact (cauchySeq_forwardBranchIter hx v).tendsto_limUnder
  have hL'_Ioo : L' ∈ Ioo (0 : ℝ) 1 := bilateralTailCoord_mem_Ioo hx _
  have hcont : ContinuousAt (forwardBranch x (u 0)) L' := by
    have hden : x + (u 0 : ℝ) + L' ≠ 0 := by
      have : 0 < x + (u 0 : ℝ) + L' := by linarith [hL'_Ioo.1, Nat.cast_nonneg (α := ℝ) (u 0)]
      exact this.ne'
    have heq : forwardBranch x (u 0) = fun y ↦ x / (x + (u 0 : ℝ) + y) :=
      funext (forwardBranch_apply x _)
    rw [heq]
    exact continuousAt_const.div (continuousAt_const.add continuousAt_id) hden
  have htend_rhs : Tendsto (fun m ↦ f (m + 1)) atTop (𝓝 (forwardBranch x (u 0) L')) := by
    simp_rw [hf_succ]
    exact hcont.tendsto.comp htend_g
  have hres := tendsto_nhds_unique htend_f htend_rhs
  simpa [u] using hres

theorem bilateralTailCoord_bilateralShift {x : ℝ} (hx : 0 < x)
    (ξ : BilateralExtension (forwardGaussMap x)) :
    bilateralTailCoord x (bilateralShift (forwardGaussMap x) ξ) =
      forwardBranch x (forwardDigit x (ξ.1 0) - 1) (bilateralTailCoord x ξ) := by
  have h := bilateralTailCoord_eq_forwardBranch_shiftInv hx (bilateralShift (forwardGaussMap x) ξ)
  simpa [bilateralShift_apply_val, bilateralShiftInv_bilateralShift] using h

theorem measurable_bilateralTailCoord {x : ℝ} (hx : 0 < x) :
    Measurable (bilateralTailCoord x) := by
  let approx : ℕ → BilateralExtension (forwardGaussMap x) → ℝ := fun m ξ ↦
    forwardBranchIter x m (fun k : Fin m ↦ forwardDigit x (ξ.1 (-((k.1 : ℤ) + 1))) - 1) 0
  have happrox : ∀ m : ℕ, Measurable (approx m) := fun m ↦ by
    have hdig : Measurable (fun ξ : BilateralExtension (forwardGaussMap x) ↦
        (fun k : Fin m ↦ forwardDigit x (ξ.1 (-((k.1 : ℤ) + 1))) - 1)) :=
      Measurable.of_eval fun k ↦
        (measurable_from_top (f := fun n : ℕ ↦ n - 1)).comp
          ((measurable_forwardDigit x).comp
            (measurable_bilateralProj (forwardGaussMap x) (-((k.1 : ℤ) + 1))))
    exact (measurable_of_countable (fun u : Fin m → ℕ ↦ forwardBranchIter x m u 0)).comp hdig
  have hlim : Tendsto approx atTop (𝓝 (bilateralTailCoord x)) := by
    refine tendsto_pi_nhds.mpr fun ξ ↦ ?_
    rw [bilateralTailCoord_def]
    exact (cauchySeq_forwardBranchIter hx
      (fun k ↦ forwardDigit x (ξ.1 (-((k : ℤ) + 1))) - 1)).tendsto_limUnder
  exact measurable_of_tendsto_metrizable happrox hlim

/-- Backward conjugacy `BilateralExtension (forwardGaussMap x) → ForwardNatExtSpace`. -/
noncomputable def bilateralToNatExt (x : ℝ)
    (ξ : BilateralExtension (forwardGaussMap x)) : ForwardNatExtSpace := by
  classical
  exact if h : 0 < x ∧ ξ ∈ bilateralGoodSet x then
    (⟨ξ.1 0, Ioo_subset_Ico_self (h.2 0)⟩,
      ⟨bilateralTailCoord x ξ, Ioo_subset_Icc_self (bilateralTailCoord_mem_Ioo h.1 ξ)⟩)
  else
    (⟨0, left_mem_Ico.mpr zero_lt_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩)

theorem measurable_bilateralToNatExt (x : ℝ) : Measurable (bilateralToNatExt x) := by
  classical
  by_cases hx : 0 < x
  · have hgood := measurableSet_bilateralGoodSet x
    have h1 : Measurable (fun ξ : BilateralExtension (forwardGaussMap x) ↦
        (bilateralToNatExt x ξ).1) := by
      refine Measurable.subtype_mk ?_
      have heq : (fun ξ : BilateralExtension (forwardGaussMap x) ↦ (bilateralToNatExt x ξ).1.1) =
          fun ξ ↦ if ξ ∈ bilateralGoodSet x then ξ.1 0 else 0 := by
        ext ξ
        by_cases hξ : ξ ∈ bilateralGoodSet x
        · rw [ite_eq_left hξ, bilateralToNatExt, dite_eq_left ⟨hx, hξ⟩]
        · rw [ite_eq_right hξ, bilateralToNatExt, dite_eq_right (fun h ↦ hξ h.2)]
      rw [heq]
      exact Measurable.ite hgood (measurable_bilateralProj (forwardGaussMap x) 0) measurable_const
    have h2 : Measurable (fun ξ : BilateralExtension (forwardGaussMap x) ↦
        (bilateralToNatExt x ξ).2) := by
      refine Measurable.subtype_mk ?_
      have heq : (fun ξ : BilateralExtension (forwardGaussMap x) ↦ (bilateralToNatExt x ξ).2.1) =
          fun ξ ↦ if ξ ∈ bilateralGoodSet x then bilateralTailCoord x ξ else 0 := by
        ext ξ
        by_cases hξ : ξ ∈ bilateralGoodSet x
        · rw [ite_eq_left hξ, bilateralToNatExt, dite_eq_left ⟨hx, hξ⟩]
        · rw [ite_eq_right hξ, bilateralToNatExt, dite_eq_right (fun h ↦ hξ h.2)]
      rw [heq]
      exact Measurable.ite hgood (measurable_bilateralTailCoord hx) measurable_const
    exact h1.prodMk h2
  · have heq : bilateralToNatExt x =
        fun _ ↦ (⟨0, left_mem_Ico.mpr zero_lt_one⟩, ⟨0, left_mem_Icc.mpr zero_le_one⟩) := by
      funext ξ
      rw [bilateralToNatExt, dite_eq_right (fun h ↦ hx h.1)]
    rw [heq]
    exact measurable_const

theorem bilateralToNatExt_natExtToBilateral_of_mem {x : ℝ} (hx : 0 < x)
    {p : ForwardNatExtSpace} (hp : p ∈ natExtGoodSet x) :
    bilateralToNatExt x (natExtToBilateral x p) = p := by
  have hp' := (mem_natExtGoodSet_iff x p).mp hp
  set ξ := natExtToBilateral x p
  have hξ_good : ξ ∈ bilateralGoodSet x := by
    intro k
    cases k with
    | ofNat n =>
      rw [natExtToBilateral_of_mem_ofNat hx hp n]
      exact (hp'.1 n).2.1
    | negSucc m =>
      rw [natExtToBilateral_of_mem_negSucc hx hp m]
      exact (hp'.2 (m + 1)).2.1
  have hfst : (bilateralToNatExt x ξ).1.1 = p.1.1 := by
    rw [bilateralToNatExt, dite_eq_left ⟨hx, hξ_good⟩]
    exact natExtToBilateral_of_mem_ofNat hx hp 0
  have hsnd_iter :
      ∀ k : ℕ, (forwardGaussMap x)^[k] p.2.1 = ((backwardNatExtMap x)^[k] p).2.1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      obtain ⟨_, j, hj⟩ := (hp'.2 k).2
      exact (backwardNatExtMap_props_of_mem_goodV hx (hp'.2 k).2 hj).2.1.symm
  have hp2_Ioo : p.2.1 ∈ Ioo (0 : ℝ) 1 := (hp'.1 0).1.1
  let u : ℕ → ℕ := fun k ↦ forwardDigit x (ξ.1 (-((k : ℤ) + 1))) - 1
  have hcyl : ∀ m : ℕ, p.2.1 ∈ forwardCylinder x m (fun k : Fin m ↦ u k.1) := by
    intro m
    rw [mem_forwardCylinder_iff]
    refine ⟨Ioo_subset_Ioc_self hp2_Ioo, fun k ↦ ?_⟩
    rw [hsnd_iter k.1]
    have hidx : -((k.1 : ℤ) + 1) = Int.negSucc k.1 := by omega
    have hdig_eq : forwardDigit x (ξ.1 (-((k.1 : ℤ) + 1))) =
        forwardDigit x ((backwardNatExtMap x)^[k.1] p).2.1 := by
      rw [hidx]
      dsimp [ξ]
      rw [natExtToBilateral_of_mem_negSucc hx hp k.1, Function.iterate_succ_apply']
      obtain ⟨_, j, hj⟩ := (hp'.2 k.1).2
      exact (backwardNatExtMap_props_of_mem_goodV hx (hp'.2 k.1).2 hj).2.2.2.1
    have hpos_dig : 1 ≤ forwardDigit x ((backwardNatExtMap x)^[k.1] p).2.1 :=
      forwardDigit_pos (hp'.1 0 |> fun _ ↦ (hp'.2 k.1).1.1.1)
    dsimp [u]
    rw [hdig_eq]
    omega
  have htend_p2 : Tendsto
      (fun m ↦ forwardBranchIter x m (fun k : Fin m ↦ u k.1) 0) atTop (𝓝 p.2.1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := (tendsto_const_div_half_nat_zero (max (1 / x) (1 / x ^ 2))).eventually
      (gt_mem_nhds hε) |> eventually_atTop.mp
    refine ⟨max N0 3, fun m hm ↦ ?_⟩
    have hm3 : 3 ≤ m := le_trans (le_max_right N0 3) hm
    have hmN0 : N0 ≤ m := le_trans (le_max_left N0 3) hm
    have heq_m := eq_forwardBranchIter_iterate_of_mem_forwardCylinder hx (by omega : 1 ≤ m)
      (fun k : Fin m ↦ u k.1) (hcyl m)
    have hzm : (forwardGaussMap x)^[m] p.2.1 ∈ Icc (0 : ℝ) 1 := by
      rw [hsnd_iter m]
      exact ((backwardNatExtMap x)^[m] p).2.2
    have hdiff := abs_forwardBranchIter_sub_le hx m (fun k : Fin m ↦ u k.1)
      ⟨le_rfl, zero_le_one⟩ hzm
    have hq := forwardConvQ_pos hx m (fun k : Fin m ↦ u k.1)
    have hqp := forwardConvQPrev_nonneg hx m (fun k : Fin m ↦ u k.1)
    have hden_le : (forwardConvQ x m (fun k : Fin m ↦ u k.1)) ^ 2 ≤
        forwardConvQ x m (fun k : Fin m ↦ u k.1) *
          (forwardConvQ x m (fun k : Fin m ↦ u k.1) +
            forwardConvQPrev x m (fun k : Fin m ↦ u k.1)) := by nlinarith
    have h1 : x ^ m / (forwardConvQ x m (fun k : Fin m ↦ u k.1) *
          (forwardConvQ x m (fun k : Fin m ↦ u k.1) +
            forwardConvQPrev x m (fun k : Fin m ↦ u k.1))) ≤
        x ^ m / (forwardConvQ x m (fun k : Fin m ↦ u k.1)) ^ 2 :=
      div_le_div_of_nonneg_left (pow_nonneg hx.le m) (sq_pos_of_pos hq) hden_le
    have h2 := pow_div_forwardConvQ_sq_le hx hm3 (fun k : Fin m ↦ u k.1)
    have h3 := hN0 m hmN0
    rw [Real.dist_eq, abs_sub_comm, heq_m]
    exact ((hdiff.trans h1).trans h2).trans_lt h3
  have hsnd : (bilateralToNatExt x ξ).2.1 = p.2.1 := by
    rw [bilateralToNatExt, dite_eq_left ⟨hx, hξ_good⟩]
    exact tendsto_nhds_unique ((cauchySeq_forwardBranchIter hx u).tendsto_limUnder) htend_p2
  exact Prod.ext (Subtype.ext hfst) (Subtype.ext hsnd)

theorem bilateralToNatExt_comp_natExtToBilateral_ae {x : ℝ} (hx : 0 < x) :
    bilateralToNatExt x ∘ natExtToBilateral x =ᵐ[natExtMeasure x] id := by
  have hae : ∀ᵐ p ∂natExtMeasure x, p ∈ natExtGoodSet x :=
    ae_iff.mpr (natExtMeasure_natExtGoodSet_compl_eq_zero hx)
  filter_upwards [hae] with p hp
  exact bilateralToNatExt_natExtToBilateral_of_mem hx hp

theorem measurePreserving_bilateralToNatExt {x : ℝ} (hx : 0 < x) :
    MeasurePreserving (bilateralToNatExt x)
      (@bilateralExtensionMeasure _ _ _ _ _
        (GenContFract.isProbabilityMeasure_genGaussMeasure hx)
        (measurePreserving_forwardGaussMap hx))
      (natExtMeasure x) := by
  have hprob : IsProbabilityMeasure (GenContFract.genGaussMeasure x) :=
    GenContFract.isProbabilityMeasure_genGaussMeasure hx
  refine ⟨measurable_bilateralToNatExt x, ?_⟩
  calc
    (bilateralExtensionMeasure (measurePreserving_forwardGaussMap hx)).map
        (bilateralToNatExt x)
      = ((natExtMeasure x).map (natExtToBilateral x)).map (bilateralToNatExt x) := by
          rw [(measurePreserving_natExtToBilateral hx).map_eq]
    _ = (natExtMeasure x).map (bilateralToNatExt x ∘ natExtToBilateral x) :=
          Measure.map_map (measurable_bilateralToNatExt x) (measurable_natExtToBilateral x)
    _ = (natExtMeasure x).map id :=
          Measure.map_congr (bilateralToNatExt_comp_natExtToBilateral_ae hx)
    _ = natExtMeasure x := Measure.map_id

private lemma bilateralToNatExt_mem_goodUV {x : ℝ} (hx : 0 < x)
    {ξ : BilateralExtension (forwardGaussMap x)} (hξ : ξ ∈ bilateralGoodSet x) :
    bilateralToNatExt x ξ ∈ goodUV x := by
  have hval1 : (bilateralToNatExt x ξ).1.1 = ξ.1 0 := by
    rw [bilateralToNatExt, dite_eq_left ⟨hx, hξ⟩]
  have hval2 : (bilateralToNatExt x ξ).2.1 = bilateralTailCoord x ξ := by
    rw [bilateralToNatExt, dite_eq_left ⟨hx, hξ⟩]
  have hξ0_Ioc : ξ.1 0 ∈ Ioc (0 : ℝ) 1 := Ioo_subset_Ioc_self (hξ 0)
  let j₁ := forwardDigit x (ξ.1 0) - 1
  have hdig1 : forwardDigit x (ξ.1 0) = j₁ + 1 := by
    have := forwardDigit_pos (x := x) (hξ 0).1
    omega
  have hj1_Ioc := (forwardDigit_eq_add_one_iff_mem_Ioc hx hξ0_Ioc j₁).mp hdig1
  have hj1_ne : ξ.1 0 ≠ x / (x + (j₁ : ℝ)) := by
    intro heq
    have hgauss0 : forwardGaussMap x (ξ.1 0) = 0 := by
      rw [forwardGaussMap_eq_sub_on_Ioc hx hj1_Ioc, heq, div_div_eq_mul_div,
        mul_div_cancel_left₀ _ hx.ne']
      ring
    have h1_zero : ξ.1 1 = 0 := (ξ.2 0).symm.trans hgauss0
    exact (hξ 1).1.ne' h1_zero
  have hU : bilateralToNatExt x ξ ∈ goodU x := by
    refine ⟨?_, j₁, ?_⟩
    · rw [hval2]; exact bilateralTailCoord_mem_Ioo hx ξ
    · rw [hval1]; exact ⟨hj1_Ioc.1, lt_of_le_of_ne hj1_Ioc.2 hj1_ne⟩
  have hV : bilateralToNatExt x ξ ∈ goodV x := by
    refine ⟨?_, forwardDigit x (ξ.1 (-1)) - 1, ?_⟩
    · rw [hval1]; exact hξ 0
    · rw [hval2, bilateralTailCoord_eq_forwardBranch_shiftInv hx ξ]
      exact forwardBranch_mem_Ioo hx _ (bilateralTailCoord_mem_Ioo hx _)
  exact ⟨hU, hV⟩

private lemma forwardNatExtMap_bilateralToNatExt {x : ℝ} (hx : 0 < x)
    {ξ : BilateralExtension (forwardGaussMap x)} (hξ : ξ ∈ bilateralGoodSet x) :
    forwardNatExtMap x (bilateralToNatExt x ξ) =
      bilateralToNatExt x (bilateralShift (forwardGaussMap x) ξ) := by
  have hsh : bilateralShift (forwardGaussMap x) ξ ∈ bilateralGoodSet x := fun k ↦ hξ (k + 1)
  have h0_ne : ξ.1 0 ≠ 0 := (hξ 0).1.ne'
  have hdig0 : 1 ≤ forwardDigit x (ξ.1 0) := forwardDigit_pos (hξ 0).1
  have hcoe1 : (bilateralToNatExt x ξ).1.1 = ξ.1 0 := by
    rw [bilateralToNatExt, dite_eq_left ⟨hx, hξ⟩]
  have hcoe2 : (bilateralToNatExt x ξ).2.1 = bilateralTailCoord x ξ := by
    rw [bilateralToNatExt, dite_eq_left ⟨hx, hξ⟩]
  have h0_ne' : (bilateralToNatExt x ξ).1.1 ≠ 0 := hcoe1 ▸ h0_ne
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [forwardNatExtMap_apply, dite_eq_left ⟨hx, h0_ne'⟩]
    dsimp only
    rw [hcoe1, bilateralToNatExt, dite_eq_left ⟨hx, hsh⟩]
    exact ξ.2 0
  · rw [forwardNatExtMap_apply, dite_eq_left ⟨hx, h0_ne'⟩]
    dsimp only
    rw [hcoe1, hcoe2, bilateralToNatExt, dite_eq_left ⟨hx, hsh⟩]
    dsimp only
    rw [bilateralTailCoord_bilateralShift hx ξ, natExtD1_apply, forwardBranch_apply,
      Nat.cast_sub hdig0, Nat.cast_one]
    ring_nf

private lemma backwardNatExtMap_bilateralToNatExt {x : ℝ} (hx : 0 < x)
    {ξ : BilateralExtension (forwardGaussMap x)} (hξ : ξ ∈ bilateralGoodSet x) :
    backwardNatExtMap x (bilateralToNatExt x ξ) =
      bilateralToNatExt x (bilateralShiftInv (forwardGaussMap x) ξ) := by
  have hsh : bilateralShiftInv (forwardGaussMap x) ξ ∈ bilateralGoodSet x := fun k ↦ hξ (k - 1)
  set j := forwardDigit x (ξ.1 (-1)) - 1
  have hdig_m1 : forwardDigit x (ξ.1 (-1)) = j + 1 := by
    have := forwardDigit_pos (x := x) (hξ (-1)).1
    omega
  have hy_eq := bilateralTailCoord_eq_forwardBranch_shiftInv hx ξ
  have hy'_Ioo := bilateralTailCoord_mem_Ioo hx (bilateralShiftInv (forwardGaussMap x) ξ)
  have hy_ne : bilateralTailCoord x ξ ≠ 0 := (bilateralTailCoord_mem_Ioo hx ξ).1.ne'
  have hdig_y : forwardDigit x (bilateralTailCoord x ξ) = j + 1 := by
    rw [hy_eq]
    exact forwardDigit_forwardBranch hx j (Ioo_subset_Ico_self hy'_Ioo)
  have hd_y : natExtD1 x (bilateralTailCoord x ξ) = x + (j : ℝ) := by
    rw [natExtD1_apply, hdig_y]
    push_cast
    ring
  have hlt : x < natExtD1 x (bilateralTailCoord x ξ) + ξ.1 0 := by
    rw [hd_y]
    linarith [(hξ 0).1, Nat.cast_nonneg (α := ℝ) j]
  have hm1_Ioc : ξ.1 (-1) ∈ Ioc (x / (x + (j : ℝ) + 1)) (x / (x + (j : ℝ))) :=
    (forwardDigit_eq_add_one_iff_mem_Ioc hx (Ioo_subset_Ioc_self (hξ (-1))) j).mp hdig_m1
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [bilateralToNatExt, dite_eq_left ⟨hx, hξ⟩, bilateralToNatExt, dite_eq_left ⟨hx, hsh⟩,
      backwardNatExtMap_apply, dite_eq_left ⟨hx, hy_ne, hlt⟩]
    dsimp only
    rw [hd_y, ← forwardBranch_apply, bilateralShiftInv_apply_val,
      show (0 : ℤ) - 1 = -1 by rfl, show (0 : ℤ) = -1 + 1 by omega, ← ξ.2 (-1)]
    exact forwardBranch_forwardGaussMap_of_mem_Ioc hx hm1_Ioc
  · rw [bilateralToNatExt, dite_eq_left ⟨hx, hξ⟩, bilateralToNatExt, dite_eq_left ⟨hx, hsh⟩,
      backwardNatExtMap_apply, dite_eq_left ⟨hx, hy_ne, hlt⟩]
    dsimp only
    rw [hy_eq]
    exact forwardGaussMap_forwardBranch hx j (Ioo_subset_Ico_self hy'_Ioo)

theorem natExtToBilateral_bilateralToNatExt_of_mem {x : ℝ} (hx : 0 < x)
    {ξ : BilateralExtension (forwardGaussMap x)} (hξ : ξ ∈ bilateralGoodSet x) :
    natExtToBilateral x (bilateralToNatExt x ξ) = ξ := by
  have hfwd_iter : ∀ n : ℕ, ∀ η ∈ bilateralGoodSet x,
      (forwardNatExtMap x)^[n] (bilateralToNatExt x η) =
        bilateralToNatExt x ((bilateralShift (forwardGaussMap x))^[n] η) := by
    intro n
    induction n with
    | zero => intro η _; rfl
    | succ n ih =>
      intro η hη
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        forwardNatExtMap_bilateralToNatExt hx hη]
      exact ih _ (fun k ↦ hη (k + 1))
  have hbwd_iter : ∀ n : ℕ, ∀ η ∈ bilateralGoodSet x,
      (backwardNatExtMap x)^[n] (bilateralToNatExt x η) =
        bilateralToNatExt x ((bilateralShiftInv (forwardGaussMap x))^[n] η) := by
    intro n
    induction n with
    | zero => intro η _; rfl
    | succ n ih =>
      intro η hη
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        backwardNatExtMap_bilateralToNatExt hx hη]
      exact ih _ (fun k ↦ hη (k - 1))
  have hp_good : bilateralToNatExt x ξ ∈ natExtGoodSet x := by
    rw [mem_natExtGoodSet_iff]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [hfwd_iter n ξ hξ]
      exact bilateralToNatExt_mem_goodUV hx (fun k ↦ by
        rw [bilateralShift_iterate_val]; exact hξ (k + n))
    · rw [hbwd_iter n ξ hξ]
      exact bilateralToNatExt_mem_goodUV hx (fun k ↦ by
        rw [bilateralShiftInv_iterate_val]; exact hξ (k - n))
  ext k
  cases k with
  | ofNat n =>
    rw [natExtToBilateral_of_mem_ofNat hx hp_good n, hfwd_iter n ξ hξ]
    have hsh : (bilateralShift (forwardGaussMap x))^[n] ξ ∈ bilateralGoodSet x := fun j ↦ by
      rw [bilateralShift_iterate_val]; exact hξ (j + n)
    rw [bilateralToNatExt, dite_eq_left ⟨hx, hsh⟩]
    dsimp only
    rw [bilateralShift_iterate_val]
    exact congrArg ξ.1 (by simp)
  | negSucc m =>
    rw [natExtToBilateral_of_mem_negSucc hx hp_good m, hbwd_iter (m + 1) ξ hξ]
    have hsh : (bilateralShiftInv (forwardGaussMap x))^[m + 1] ξ ∈ bilateralGoodSet x :=
      fun j ↦ by rw [bilateralShiftInv_iterate_val]; exact hξ (j - (m + 1 : ℕ))
    rw [bilateralToNatExt, dite_eq_left ⟨hx, hsh⟩]
    dsimp only
    rw [bilateralShiftInv_iterate_val]
    exact congrArg ξ.1 (by omega)

theorem natExtToBilateral_comp_bilateralToNatExt_ae {x : ℝ} (hx : 0 < x) :
    natExtToBilateral x ∘ bilateralToNatExt x =ᵐ[
      @bilateralExtensionMeasure _ _ _ _ _
        (GenContFract.isProbabilityMeasure_genGaussMeasure hx)
        (measurePreserving_forwardGaussMap hx)] id := by
  have hprob : IsProbabilityMeasure (GenContFract.genGaussMeasure x) :=
    GenContFract.isProbabilityMeasure_genGaussMeasure hx
  have hae : ∀ᵐ ξ ∂bilateralExtensionMeasure (measurePreserving_forwardGaussMap hx),
      ξ ∈ bilateralGoodSet x :=
    ae_iff.mpr (bilateralExtensionMeasure_bilateralGoodSet_compl_eq_zero hx)
  filter_upwards [hae] with ξ hξ
  exact natExtToBilateral_bilateralToNatExt_of_mem hx hξ

/-! ### 5. Main Proposition 2.1(3) theorems and `[0, 1]`-subtype bridge -/

/-- **Proposition 2.1(3) (bilateral natural extension isomorphism).** For every `x > 0`,
`(ForwardNatExtSpace, natExtMeasure x, forwardNatExtMap x)` is measurably isomorphic (mod 0) to
the Rokhlin bilateral natural extension of
`(forwardGaussMap x, GenContFract.genGaussMeasure x)`. -/
theorem isMeasurablyIsomorphic_forwardNatExtMap {x : ℝ} (hx : 0 < x) :
    IsMeasurablyIsomorphic (forwardNatExtMap x) (natExtMeasure x)
      (bilateralShift (forwardGaussMap x))
      (@bilateralExtensionMeasure _ _ _ _ _
        (GenContFract.isProbabilityMeasure_genGaussMeasure hx)
        (measurePreserving_forwardGaussMap hx)) :=
  IsMeasurablyIsomorphic.of_ae_inv_pair
    (measurePreserving_forwardNatExtMap hx).quasiMeasurePreserving
    (measurePreserving_natExtToBilateral hx) (measurePreserving_bilateralToNatExt hx)
    (bilateralToNatExt_comp_natExtToBilateral_ae hx)
    (natExtToBilateral_comp_bilateralToNatExt_ae hx) (natExtToBilateral_semiconj_ae hx)

/-- **Proposition 2.1(3) (ergodicity of `𝒯_x`).** For every `x ≥ 1`, `forwardNatExtMap x` is
ergodic with respect to `natExtMeasure x`. -/
theorem ergodic_forwardNatExtMap {x : ℝ} (hx : 1 ≤ x) :
    Ergodic (forwardNatExtMap x) (natExtMeasure x) := by
  have hx0 : 0 < x := by linarith
  have hprob : IsProbabilityMeasure (GenContFract.genGaussMeasure x) :=
    GenContFract.isProbabilityMeasure_genGaussMeasure hx0
  have hErgB : Ergodic (bilateralShift (forwardGaussMap x))
      (bilateralExtensionMeasure (measurePreserving_forwardGaussMap hx0)) :=
    (ergodic_forwardGaussMap hx).bilateralShift
  exact ((isMeasurablyIsomorphic_forwardNatExtMap hx0).ergodic_iff
    (measurePreserving_forwardNatExtMap hx0)
    (measurePreserving_bilateralShift (measurePreserving_forwardGaussMap hx0))).mpr hErgB

/-- **Proposition 2.1(3) (ergodicity of `𝒮_x`).** For every `x ≥ 1`, `backwardNatExtMap x` is
ergodic with respect to `natExtMeasure x`. -/
theorem ergodic_backwardNatExtMap {x : ℝ} (hx : 1 ≤ x) :
    Ergodic (backwardNatExtMap x) (natExtMeasure x) := by
  have hx0 : 0 < x := by linarith
  refine Ergodic.of_preimage_eq (measurePreserving_backwardNatExtMap hx0) fun A hA hinv ↦ ?_
  have hfwd_inv : forwardNatExtMap x ⁻¹' A =ᵐ[natExtMeasure x] A := by
    filter_upwards [backwardNatExtMap_comp_forwardNatExtMap_ae hx0] with p hp
    have h1 : backwardNatExtMap x (forwardNatExtMap x p) ∈ A ↔ forwardNatExtMap x p ∈ A :=
      (congrArg (forwardNatExtMap x p ∈ ·) hinv).to_iff
    change backwardNatExtMap x (forwardNatExtMap x p) = p at hp
    rw [hp] at h1
    exact h1.symm
  rcases (ergodic_forwardNatExtMap hx).toPreErgodic.measure_self_or_compl_eq_zero
      hA.nullMeasurableSet hfwd_inv with h0 | hc0
  · exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using h0)))
  · exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr hc0))

/-- Restricted forward Gauss map `T_x : [0, 1] → [0, 1]` on the Borel subtype
`↑(Icc (0 : ℝ) 1)`. -/
noncomputable def forwardGaussMapIcc (x : ℝ) (t : ↑(Icc (0 : ℝ) 1)) : ↑(Icc (0 : ℝ) 1) :=
  ⟨forwardGaussMap x t.1, Ico_subset_Icc_self (forwardGaussMap_mem_Ico x t.1)⟩

theorem forwardGaussMapIcc_def (x : ℝ) :
    forwardGaussMapIcc x = fun t ↦
      ⟨forwardGaussMap x t.1, Ico_subset_Icc_self (forwardGaussMap_mem_Ico x t.1)⟩ := by rfl

@[simp]
theorem forwardGaussMapIcc_coe (x : ℝ) (t : ↑(Icc (0 : ℝ) 1)) :
    (forwardGaussMapIcc x t).1 = forwardGaussMap x t.1 := by rfl

/-- Restricted generalised Gauss measure on the Borel subtype `↑(Icc (0 : ℝ) 1)`. -/
noncomputable def genGaussMeasureIcc (x : ℝ) : Measure ↑(Icc (0 : ℝ) 1) :=
  (GenContFract.genGaussMeasure x).comap (Subtype.val : ↑(Icc (0 : ℝ) 1) → ℝ)

theorem genGaussMeasureIcc_def (x : ℝ) :
    genGaussMeasureIcc x =
      (GenContFract.genGaussMeasure x).comap (Subtype.val : ↑(Icc (0 : ℝ) 1) → ℝ) := by rfl

theorem map_coe_genGaussMeasureIcc (x : ℝ) :
    (genGaussMeasureIcc x).map Subtype.val = GenContFract.genGaussMeasure x := by
  ext A hA
  rw [Measure.map_apply measurable_subtype_coe hA, genGaussMeasureIcc_def,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Set.image_preimage_eq_inter_range, Subtype.range_coe, GenContFract.genGaussMeasure_inter_Icc]

theorem isProbabilityMeasure_genGaussMeasureIcc {x : ℝ} (hx : 0 < x) :
    IsProbabilityMeasure (genGaussMeasureIcc x) := by
  refine ⟨?_⟩
  have hprob := GenContFract.isProbabilityMeasure_genGaussMeasure hx
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ univ) (map_coe_genGaussMeasureIcc x)
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    hprob.measure_univ] at hmap
  exact hmap

theorem measurable_forwardGaussMapIcc (x : ℝ) : Measurable (forwardGaussMapIcc x) :=
  ((measurable_forwardGaussMap x).comp measurable_subtype_coe).subtype_mk

theorem measurePreserving_forwardGaussMapIcc {x : ℝ} (hx : 0 < x) :
    MeasurePreserving (forwardGaussMapIcc x) (genGaussMeasureIcc x) (genGaussMeasureIcc x) := by
  refine ⟨measurable_forwardGaussMapIcc x, ?_⟩
  ext S hS
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have hB : MeasurableSet (Subtype.val '' S) := hemb.measurableSet_image.mpr hS
  have hS_eq : S = Subtype.val ⁻¹' (Subtype.val '' S) :=
    (hemb.injective.preimage_image S).symm
  have hpre : forwardGaussMapIcc x ⁻¹' S =
      Subtype.val ⁻¹' (forwardGaussMap x ⁻¹' (Subtype.val '' S)) := by
    ext t
    simp only [mem_preimage]
    conv_lhs => rw [hS_eq, mem_preimage, forwardGaussMapIcc_coe]
  rw [Measure.map_apply (measurable_forwardGaussMapIcc x) hS, hpre,
    ← Measure.map_apply measurable_subtype_coe ((measurable_forwardGaussMap x) hB),
    map_coe_genGaussMeasureIcc x,
    (measurePreserving_forwardGaussMap hx).measure_preimage hB.nullMeasurableSet,
    ← map_coe_genGaussMeasureIcc x, Measure.map_apply measurable_subtype_coe hB, ← hS_eq]

theorem isMeasurablyIsomorphic_forwardGaussMapIcc {x : ℝ} (hx : 0 < x) :
    IsMeasurablyIsomorphic (forwardGaussMap x) (GenContFract.genGaussMeasure x)
      (forwardGaussMapIcc x) (genGaussMeasureIcc x) := by
  let φ : ℝ → ↑(Icc (0 : ℝ) 1) := fun t ↦
    ⟨if t ∈ Icc (0 : ℝ) 1 then t else 0, by
      split_ifs with h
      · exact h
      · exact left_mem_Icc.mpr zero_le_one⟩
  have hφ_meas : Measurable φ :=
    (Measurable.ite measurableSet_Icc measurable_id measurable_const).subtype_mk
  have hφ_comp_val : φ ∘ (Subtype.val : ↑(Icc (0 : ℝ) 1) → ℝ) = id := by
    ext t
    exact ite_eq_left t.2
  have hφ_mp : MeasurePreserving φ (GenContFract.genGaussMeasure x) (genGaussMeasureIcc x) := by
    refine ⟨hφ_meas, ?_⟩
    rw [← map_coe_genGaussMeasureIcc x, Measure.map_map hφ_meas measurable_subtype_coe,
      hφ_comp_val, Measure.map_id]
  have hψ_mp : MeasurePreserving (Subtype.val : ↑(Icc (0 : ℝ) 1) → ℝ)
      (genGaussMeasureIcc x) (GenContFract.genGaussMeasure x) :=
    ⟨measurable_subtype_coe, map_coe_genGaussMeasureIcc x⟩
  have hIcc_ae : ∀ᵐ t ∂GenContFract.genGaussMeasure x, t ∈ Icc (0 : ℝ) 1 :=
    ae_iff.mpr (GenContFract.genGaussMeasure_compl_Icc x)
  have hψφ : (Subtype.val : ↑(Icc (0 : ℝ) 1) → ℝ) ∘ φ =ᵐ[GenContFract.genGaussMeasure x] id := by
    filter_upwards [hIcc_ae] with t ht
    change (if t ∈ Icc (0 : ℝ) 1 then t else 0) = t
    exact ite_eq_left ht
  have hsemi : φ ∘ forwardGaussMap x =ᵐ[GenContFract.genGaussMeasure x]
      forwardGaussMapIcc x ∘ φ := by
    filter_upwards [hIcc_ae] with t ht
    apply Subtype.ext
    change (if forwardGaussMap x t ∈ Icc (0 : ℝ) 1 then forwardGaussMap x t else 0) =
      forwardGaussMap x (if t ∈ Icc (0 : ℝ) 1 then t else 0)
    rw [ite_eq_left (Ico_subset_Icc_self (forwardGaussMap_mem_Ico x t)), ite_eq_left ht]
  exact IsMeasurablyIsomorphic.of_ae_inv_pair
    (measurePreserving_forwardGaussMap hx).quasiMeasurePreserving hφ_mp hψ_mp
    hψφ (Eventually.of_forall fun t ↦ congrFun hφ_comp_val t) hsemi

theorem isExactEndomorphism_forwardGaussMapIcc {x : ℝ} (hx : 1 ≤ x) :
    IsExactEndomorphism (forwardGaussMapIcc x) (genGaussMeasureIcc x) := by
  have hx0 : 0 < x := by linarith
  rw [IsExactEndomorphism_iff]
  refine ⟨measurePreserving_forwardGaussMapIcc hx0, fun A hA htail ↦ ?_⟩
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  have hA'_meas : MeasurableSet (Subtype.val '' A) := hemb.measurableSet_image.mpr hA
  have hiter_coe : ∀ (n : ℕ) (t : ↑(Icc (0 : ℝ) 1)),
      ((forwardGaussMapIcc x)^[n] t).1 = (forwardGaussMap x)^[n] t.1 := by
    intro n
    induction n with
    | zero => intro t; rfl
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', forwardGaussMapIcc_coe, ih]
  have hIcc_ae : ∀ᵐ t ∂GenContFract.genGaussMeasure x, t ∈ Icc (0 : ℝ) 1 :=
    ae_iff.mpr (GenContFract.genGaussMeasure_compl_Icc x)
  have htail' : ∀ n : ℕ, ∃ B' : Set ℝ, MeasurableSet B' ∧
      (Subtype.val '' A) =ᵐ[GenContFract.genGaussMeasure x] (forwardGaussMap x)^[n] ⁻¹' B' := by
    intro n
    obtain ⟨B, hB, hAB⟩ := htail n
    refine ⟨Subtype.val '' B, hemb.measurableSet_image.mpr hB, ?_⟩
    filter_upwards [hIcc_ae] with t ht
    have h1 : t ∈ Subtype.val '' A ↔ (⟨t, ht⟩ : ↑(Icc (0 : ℝ) 1)) ∈ A :=
      hemb.injective.mem_set_image (a := ⟨t, ht⟩) (s := A)
    have h2 : (forwardGaussMap x)^[n] t ∈ Subtype.val '' B ↔
        (forwardGaussMapIcc x)^[n] ⟨t, ht⟩ ∈ B := by
      rw [← hiter_coe n ⟨t, ht⟩]
      exact ⟨fun ⟨s, hsB, hs⟩ ↦ (Subtype.ext hs) ▸ hsB, fun h ↦ ⟨_, h, rfl⟩⟩
    have h3 : (⟨t, ht⟩ : ↑(Icc (0 : ℝ) 1)) ∈ A ↔ (forwardGaussMapIcc x)^[n] ⟨t, ht⟩ ∈ B :=
      (congrArg (fun S : Set ↑(Icc (0 : ℝ) 1) ↦ (⟨t, ht⟩ : ↑(Icc (0 : ℝ) 1)) ∈ S) hAB).to_iff
    exact h1.trans (h3.trans h2.symm)
  have hres := genGaussMeasure_eq_zero_or_one_of_ae_tail hx hA'_meas htail'
  have hmeas_eq : genGaussMeasureIcc x A = GenContFract.genGaussMeasure x (Subtype.val '' A) := by
    have hA_eq : A = Subtype.val ⁻¹' (Subtype.val '' A) :=
      (hemb.injective.preimage_image A).symm
    conv_lhs => rw [hA_eq]
    rw [← Measure.map_apply measurable_subtype_coe hA'_meas, map_coe_genGaussMeasureIcc x]
  rwa [← hmeas_eq] at hres

theorem ergodic_forwardGaussMapIcc {x : ℝ} (hx : 1 ≤ x) :
    Ergodic (forwardGaussMapIcc x) (genGaussMeasureIcc x) := by
  have hx0 : 0 < x := by linarith
  have hprob : IsProbabilityMeasure (genGaussMeasureIcc x) :=
    isProbabilityMeasure_genGaussMeasureIcc hx0
  exact (isExactEndomorphism_forwardGaussMapIcc hx).ergodic

end Papers.arxiv_2512_11595

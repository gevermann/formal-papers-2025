module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Continuous Donoho-Elad
   Spark Uncertainty Principle", arXiv:2509.00001, https://arxiv.org/abs/2509.00001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FrameSpark
public import PaperLib.Analysis.Approximation.SparseRecovery.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2509_00001.ContinuousSpark
public import TauCeti.Analysis.InnerProductSpace.Frame

import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Bridge and `(ℝ, volume)` Non-Vacuity & Sharpness Witnesses

Bridges and concrete non-degenerate witnesses for *Continuous Donoho-Elad Spark Uncertainty
Principle* (`arXiv:2509.00001`, `CONTINUOUS_SPARK.tex`):

* Counting-measure specialization bridge (`continuousSpark_count_synthesisMap_eq_frameSpark`,
  `isUniqueMeasureL0Solution_count_synthesisMap_iff`): equipping a finite index type `ι` with
  `⊤` measurable structure and `Measure.count`, `continuousSpark` and
  `IsUniqueMeasureL0Solution` of `TauCeti.synthesisMap` recover `FiniteFrame.frameSpark` and
  `FiniteFrame.IsUniqueFrameL0Solution`.
* Non-degenerate `(ℝ, volume)` piecewise-constant witness (`stepThreeSubspace`,
  `stepThreeMomentMap`) with `continuousSpark volume (stepThreeMomentMap 𝕜) = 3`, jointly
  satisfying the Continuous Donoho--Elad Spark Sparsity Theorem (part i) at `r = 1`, part (ii)
  at `1 < 3 / 2`, and sharpness at `2 > 3 / 2`.

## Main declarations

* `Papers.arxiv_2509_00001.continuousSpark_count_synthesisMap_eq_frameSpark`
* `Papers.arxiv_2509_00001.isUniqueMeasureL0Solution_count_synthesisMap_iff`
* `Papers.arxiv_2509_00001.intervalIndicatorMeas`
* `Papers.arxiv_2509_00001.stepThreeSubspace`
* `Papers.arxiv_2509_00001.stepThreeMomentMap`
* `Papers.arxiv_2509_00001.continuousSpark_stepThreeMomentMap`
* `Papers.arxiv_2509_00001.exists_atmost_one_stepThreeMomentMap_le_one`
* `Papers.arxiv_2509_00001.isUniqueMeasureL0Solution_stepThreeMomentMap_one`
* `Papers.arxiv_2509_00001.not_isUniqueMeasureL0Solution_stepThreeMomentMap_two`

## Source correspondence

Corresponds to `CONTINUOUS_SPARK.tex`:
* Discrete-continuous connection (Section 1 & Section 2):
  `continuousSpark_count_synthesisMap_eq_frameSpark`,
  `isUniqueMeasureL0Solution_count_synthesisMap_iff`.
* Non-vacuity and threshold sharpness for Theorem `\label{ADE}` (lines 213–259):
  `stepThreeSubspace`, `stepThreeMomentMap`, `continuousSpark_stepThreeMomentMap`,
  `exists_atmost_one_stepThreeMomentMap_le_one`,
  `isUniqueMeasureL0Solution_stepThreeMomentMap_one`,
  `not_isUniqueMeasureL0Solution_stepThreeMomentMap_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set PaperLib.NormedSpace
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_00001

/-! ### Counting-Measure Bridge to Discrete Frame Spark -/

section DiscreteBridge

/-- Equipping a finite index type `ι` with the discrete measurable space `⊤` and counting
measure `Measure.count`, `continuousSpark` of the synthesis map `TauCeti.synthesisMap 𝕜 τ` on
`W = ⊤ ≤ measurableFunctions ι 𝕜` equals `(FiniteFrame.frameSpark 𝕜 τ : ℝ≥0∞)`. -/
theorem continuousSpark_count_synthesisMap_eq_frameSpark {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι] (τ : ι → E) :
    let _ : MeasurableSpace ι := ⊤
    let W : Submodule 𝕜 ↥(measurableFunctions ι 𝕜) := ⊤
    let S : W →ₗ[𝕜] E :=
      (TauCeti.synthesisMap 𝕜 τ).comp
        ((WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm.toLinearMap.comp
          ((measurableFunctions ι 𝕜).subtype.comp W.subtype))
    continuousSpark (Measure.count : Measure ι) S = (FiniteFrame.frameSpark 𝕜 τ : ℝ≥0∞) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  let W : Submodule 𝕜 ↥(measurableFunctions ι 𝕜) := ⊤
  let e := WithLp.linearEquiv 2 𝕜 (ι → 𝕜)
  have hmem_top (g : ι → 𝕜) : g ∈ measurableFunctions ι 𝕜 := by
    rw [mem_measurableFunctions_iff]
    exact fun _ _ ↦ trivial
  let toW : EuclideanSpace 𝕜 ι →ₗ[𝕜] W :=
    { toFun := fun d ↦ ⟨⟨(d : ι → 𝕜), hmem_top _⟩, trivial⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcnt (s : Set ι) : (Measure.count : Measure ι) s = (s.encard : ℝ≥0∞) :=
    Measure.count_apply MeasurableSpace.measurableSet_top
  let S : W →ₗ[𝕜] E :=
    (TauCeti.synthesisMap 𝕜 τ).comp
      (e.symm.toLinearMap.comp ((measurableFunctions ι 𝕜).subtype.comp W.subtype))
  change continuousSpark (Measure.count : Measure ι) S = (FiniteFrame.frameSpark 𝕜 τ : ℝ≥0∞)
  rw [FiniteFrame.frameSpark_eq_iInf_ker_synthesisMap]
  refine le_antisymm ?_ ?_
  · rw [ENat.toENNReal_iInf]
    refine le_iInf fun d ↦ ?_
    rw [ENat.toENNReal_iInf]
    refine le_iInf fun hd ↦ ?_
    rw [ENat.toENNReal_iInf]
    refine le_iInf fun hker ↦ ?_
    have htoW_ne : toW d ≠ 0 := fun h0 ↦
      hd (PiLp.ext fun j ↦
        congr_fun (congr_arg Subtype.val (congr_arg Subtype.val h0)) j)
    have hS_ker : S (toW d) = 0 := by
      change TauCeti.synthesisMap 𝕜 τ (e.symm (d : ι → 𝕜)) = 0
      simpa [e] using hker
    have hle := continuousSpark_le_of_apply_eq_zero (μ := Measure.count) htoW_ne hS_ker
    have hmeas :
        (Measure.count : Measure ι)
            (Function.support (((toW d : W) : ↥(measurableFunctions ι 𝕜)) : ι → 𝕜)) =
          ((l0Encard (d : ι → 𝕜) : ℕ∞) : ℝ≥0∞) := by
      rw [hcnt, l0Encard_def]
      rfl
    exact hmeas ▸ hle
  · rw [le_continuousSpark_iff]
    intro f hf hSf
    let d : EuclideanSpace 𝕜 ι := e.symm (((f : ↥(measurableFunctions ι 𝕜)) : ι → 𝕜))
    have hd_ne : d ≠ 0 := fun h0 ↦ hf (Subtype.ext (Subtype.ext (funext fun j ↦ by
      have hj := congrArg (fun v : EuclideanSpace 𝕜 ι ↦ v j) h0
      exact hj)))
    have hker : TauCeti.synthesisMap 𝕜 τ d = 0 := hSf
    have hle_d :
        ((⨅ (d : EuclideanSpace 𝕜 ι) (_ : d ≠ 0) (_ : TauCeti.synthesisMap 𝕜 τ d = 0),
          l0Encard (d : ι → 𝕜) : ℕ∞) : ℝ≥0∞) ≤
          ((l0Encard (d : ι → 𝕜) : ℕ∞) : ℝ≥0∞) :=
      ENat.toENNReal_mono (iInf₂_le_of_le d hd_ne (iInf_le _ hker))
    have hmeas :
        (Measure.count : Measure ι)
            (Function.support ((f : ↥(measurableFunctions ι 𝕜)) : ι → 𝕜)) =
          ((l0Encard (d : ι → 𝕜) : ℕ∞) : ℝ≥0∞) := by
      rw [hcnt, l0Encard_def]
      rfl
    exact hmeas ▸ hle_d

/-- Under counting measure on a finite index type `ι` with `⊤` measurable space,
`IsUniqueMeasureL0Solution` for `TauCeti.synthesisMap 𝕜 τ` on `W = ⊤` is equivalent to
`FiniteFrame.IsUniqueFrameL0Solution 𝕜 τ`. -/
theorem isUniqueMeasureL0Solution_count_synthesisMap_iff {𝕜 E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι] (τ : ι → E) (h : E)
    (c : EuclideanSpace 𝕜 ι) :
    let _ : MeasurableSpace ι := ⊤
    let W : Submodule 𝕜 ↥(measurableFunctions ι 𝕜) := ⊤
    let S : W →ₗ[𝕜] E :=
      (TauCeti.synthesisMap 𝕜 τ).comp
        ((WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).symm.toLinearMap.comp
          ((measurableFunctions ι 𝕜).subtype.comp W.subtype))
    let fc : W := ⟨⟨(c : ι → 𝕜), by rw [mem_measurableFunctions_iff]; exact fun _ _ ↦ trivial⟩,
      trivial⟩
    IsUniqueMeasureL0Solution (Measure.count : Measure ι) S h fc ↔
      FiniteFrame.IsUniqueFrameL0Solution 𝕜 τ h c := by
  classical
  let _ : MeasurableSpace ι := ⊤
  let W : Submodule 𝕜 ↥(measurableFunctions ι 𝕜) := ⊤
  let e := WithLp.linearEquiv 2 𝕜 (ι → 𝕜)
  have hmem_top (g : ι → 𝕜) : g ∈ measurableFunctions ι 𝕜 := by
    rw [mem_measurableFunctions_iff]
    exact fun _ _ ↦ trivial
  let S : W →ₗ[𝕜] E :=
    (TauCeti.synthesisMap 𝕜 τ).comp
      (e.symm.toLinearMap.comp ((measurableFunctions ι 𝕜).subtype.comp W.subtype))
  let fc : W := ⟨⟨(c : ι → 𝕜), hmem_top _⟩, trivial⟩
  change IsUniqueMeasureL0Solution (Measure.count : Measure ι) S h fc ↔
    FiniteFrame.IsUniqueFrameL0Solution 𝕜 τ h c
  have hcnt (s : Set ι) : (Measure.count : Measure ι) s = (s.encard : ℝ≥0∞) :=
    Measure.count_apply MeasurableSpace.measurableSet_top
  have hS_c : S fc = TauCeti.synthesisMap 𝕜 τ c := by
    change TauCeti.synthesisMap 𝕜 τ (e.symm (c : ι → 𝕜)) = TauCeti.synthesisMap 𝕜 τ c
    rfl
  rw [isUniqueMeasureL0Solution_iff, FiniteFrame.isUniqueFrameL0Solution_iff, hS_c]
  refine and_congr Iff.rfl ⟨fun hW d hd hne ↦ ?_, fun hF g hg hne ↦ ?_⟩
  · let fd : W := ⟨⟨(d : ι → 𝕜), hmem_top _⟩, trivial⟩
    have hS_d : S fd = h := by
      change TauCeti.synthesisMap 𝕜 τ (e.symm (d : ι → 𝕜)) = h
      exact hd
    have hne' : fd ≠ fc := fun h0 ↦
      hne (PiLp.ext fun j ↦
        congr_fun (congr_arg Subtype.val (congr_arg Subtype.val h0)) j)
    have hlt := hW fd hS_d hne'
    rw [hcnt, hcnt] at hlt
    exact_mod_cast hlt
  · let d : EuclideanSpace 𝕜 ι := e.symm (((g : ↥(measurableFunctions ι 𝕜)) : ι → 𝕜))
    have hne' : d ≠ c := fun h0 ↦ hne (Subtype.ext (Subtype.ext (funext fun j ↦ by
      have hj := congrArg (fun v : EuclideanSpace 𝕜 ι ↦ v j) h0
      exact hj)))
    have hlt := hF d hg hne'
    rw [hcnt, hcnt]
    exact_mod_cast hlt

end DiscreteBridge

/-! ### Non-Degenerate Witnesses on `(ℝ, volume)` -/

section StepThreeWitnesses

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Indicator function `1_{[a, b)}` viewed inside `measurableFunctions ℝ 𝕜`. -/
@[expose]
def intervalIndicatorMeas (a b : ℝ) : ↥(measurableFunctions ℝ 𝕜) :=
  ⟨Set.indicator (Ico a b) (fun _ ↦ (1 : 𝕜)), by
    let _ : MeasurableSpace 𝕜 := borel 𝕜
    rw [mem_measurableFunctions_iff]
    exact measurable_const.indicator measurableSet_Ico⟩

/-- Definitional equation for `intervalIndicatorMeas`. -/
theorem intervalIndicatorMeas_def (a b : ℝ) :
    (intervalIndicatorMeas 𝕜 a b : ℝ → 𝕜) = Set.indicator (Ico a b) (fun _ ↦ (1 : 𝕜)) := rfl

/-- Pointwise evaluation formula for `intervalIndicatorMeas`. -/
@[simp, grind =]
theorem intervalIndicatorMeas_apply (a b x : ℝ) :
    (intervalIndicatorMeas 𝕜 a b : ℝ → 𝕜) x = Set.indicator (Ico a b) (fun _ ↦ (1 : 𝕜)) x := rfl

/-- Three-interval piecewise constant subspace on `[0, 1)`, `[1, 2)`, `[2, 3)` inside
`measurableFunctions ℝ 𝕜`. -/
@[expose]
def stepThreeSubspace : Submodule 𝕜 ↥(measurableFunctions ℝ 𝕜) :=
  Submodule.span 𝕜
    {intervalIndicatorMeas 𝕜 0 1, intervalIndicatorMeas 𝕜 1 2, intervalIndicatorMeas 𝕜 2 3}

/-- Definitional equation for `stepThreeSubspace`. -/
theorem stepThreeSubspace_def :
    stepThreeSubspace 𝕜 =
      Submodule.span 𝕜
        {intervalIndicatorMeas 𝕜 0 1,
          intervalIndicatorMeas 𝕜 1 2,
          intervalIndicatorMeas 𝕜 2 3} := rfl

/-- Canonical midpoint-sample expansion for elements of `stepThreeSubspace 𝕜`. -/
theorem eq_sum_indicator_of_mem_stepThreeSubspace {f : ↥(measurableFunctions ℝ 𝕜)}
    (hf : f ∈ stepThreeSubspace 𝕜) (x : ℝ) :
    (f : ℝ → 𝕜) x =
      Set.indicator (Ico (0 : ℝ) 1) (fun _ ↦ (f : ℝ → 𝕜) (1 / 2)) x +
      Set.indicator (Ico (1 : ℝ) 2) (fun _ ↦ (f : ℝ → 𝕜) (3 / 2)) x +
      Set.indicator (Ico (2 : ℝ) 3) (fun _ ↦ (f : ℝ → 𝕜) (5 / 2)) x := by
  revert x
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro g (rfl | rfl | rfl) x <;>
      simp only [intervalIndicatorMeas_apply, Set.indicator_apply, Set.mem_Ico] <;>
      norm_num
  · intro x; simp
  · intro a b _ _ ha hb x
    simp only [Submodule.coe_add, Pi.add_apply, ha x, hb x, Set.indicator_apply]
    split_ifs <;> ring
  · intro c a _ ha x
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, ha x, Set.indicator_apply]
    split_ifs <;> ring

private lemma stepThree_ext {f : ↥(stepThreeSubspace 𝕜)}
    (h1 : ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (1 / 2) = 0)
    (h2 : ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (3 / 2) = 0)
    (h3 : ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (5 / 2) = 0) : f = 0 := by
  ext x
  change ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) x = 0
  rw [eq_sum_indicator_of_mem_stepThreeSubspace 𝕜 f.2 x, h1, h2, h3]
  simp

/-- Exact Lebesgue support measure formula on `stepThreeSubspace 𝕜`. -/
theorem volume_support_of_mem_stepThreeSubspace {f : ↥(measurableFunctions ℝ 𝕜)}
    (hf : f ∈ stepThreeSubspace 𝕜) :
    volume (Function.support (f : ℝ → 𝕜)) =
      (if (f : ℝ → 𝕜) (1 / 2) = 0 then (0 : ℝ≥0∞) else 1) +
      (if (f : ℝ → 𝕜) (3 / 2) = 0 then (0 : ℝ≥0∞) else 1) +
      (if (f : ℝ → 𝕜) (5 / 2) = 0 then (0 : ℝ≥0∞) else 1) := by
  have hdisj01 : Disjoint (Ico (0 : ℝ) 1) (Ico (1 : ℝ) 2) := Set.Ico_disjoint_Ico_same
  have hdisj02 : Disjoint (Ico (0 : ℝ) 1) (Ico (2 : ℝ) 3) :=
    Set.Ico_disjoint_Ico_same.mono_right (Set.Ico_subset_Ico_left (by norm_num))
  have hdisj12 : Disjoint (Ico (1 : ℝ) 2) (Ico (2 : ℝ) 3) := Set.Ico_disjoint_Ico_same
  have hsupp : Function.support (f : ℝ → 𝕜) =
      (if (f : ℝ → 𝕜) (1 / 2) = 0 then ∅ else Ico (0 : ℝ) 1) ∪
      (if (f : ℝ → 𝕜) (3 / 2) = 0 then ∅ else Ico (1 : ℝ) 2) ∪
      (if (f : ℝ → 𝕜) (5 / 2) = 0 then ∅ else Ico (2 : ℝ) 3) := by
    ext x
    rw [Function.mem_support, eq_sum_indicator_of_mem_stepThreeSubspace 𝕜 hf x]
    by_cases hx0 : x ∈ Ico (0 : ℝ) 1 <;> by_cases hx1 : x ∈ Ico (1 : ℝ) 2 <;>
      by_cases hx2 : x ∈ Ico (2 : ℝ) 3
    · exact absurd hx1 (Set.disjoint_left.mp hdisj01 hx0)
    · exact absurd hx1 (Set.disjoint_left.mp hdisj01 hx0)
    · exact absurd hx2 (Set.disjoint_left.mp hdisj02 hx0)
    · simp only [hx0, hx1, hx2, Set.indicator_of_mem, not_false_eq_true,
        Set.indicator_of_notMem, add_zero, Set.mem_union]
      split_ifs <;> simp_all
    · exact absurd hx2 (Set.disjoint_left.mp hdisj12 hx1)
    · simp only [hx0, hx1, hx2, Set.indicator_of_mem, not_false_eq_true,
        Set.indicator_of_notMem, zero_add, add_zero, Set.mem_union]
      split_ifs <;> simp_all
    · simp only [hx0, hx1, hx2, Set.indicator_of_mem, not_false_eq_true,
        Set.indicator_of_notMem, zero_add, Set.mem_union]
      split_ifs <;> simp_all
    · simp only [hx0, hx1, hx2, not_false_eq_true, Set.indicator_of_notMem, add_zero, ne_eq,
        not_true_eq_false, Set.mem_union, false_iff, not_or]
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> split_ifs <;> simp [hx0, hx1, hx2]
  have hdisjA : Disjoint (if (f : ℝ → 𝕜) (1 / 2) = 0 then ∅ else Ico (0 : ℝ) 1)
      (if (f : ℝ → 𝕜) (3 / 2) = 0 then ∅ else Ico (1 : ℝ) 2) := by
    split_ifs <;> simp [hdisj01]
  have hdisjB : Disjoint
      ((if (f : ℝ → 𝕜) (1 / 2) = 0 then ∅ else Ico (0 : ℝ) 1) ∪
       (if (f : ℝ → 𝕜) (3 / 2) = 0 then ∅ else Ico (1 : ℝ) 2))
      (if (f : ℝ → 𝕜) (5 / 2) = 0 then ∅ else Ico (2 : ℝ) 3) := by
    rw [Set.disjoint_union_left]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp [hdisj02, hdisj12]
  rw [hsupp, measure_union hdisjB (by split_ifs <;> measurability),
    measure_union hdisjA (by split_ifs <;> measurability)]
  simp only [apply_ite (volume : Set ℝ → ℝ≥0∞), measure_empty, Real.volume_Ico]
  norm_num

private lemma integrable_stepThree (f : ↥(measurableFunctions ℝ 𝕜))
    (hf : f ∈ stepThreeSubspace 𝕜) :
    Integrable (f : ℝ → 𝕜) volume := by
  let _ : MeasurableSpace 𝕜 := borel 𝕜
  have _ : BorelSpace 𝕜 := ⟨rfl⟩
  have heq : (f : ℝ → 𝕜) = fun x : ℝ ↦
      Set.indicator (Ico (0 : ℝ) 1) (fun _ ↦ (f : ℝ → 𝕜) (1 / 2)) x +
      Set.indicator (Ico (1 : ℝ) 2) (fun _ ↦ (f : ℝ → 𝕜) (3 / 2)) x +
      Set.indicator (Ico (2 : ℝ) 3) (fun _ ↦ (f : ℝ → 𝕜) (5 / 2)) x :=
    funext (eq_sum_indicator_of_mem_stepThreeSubspace 𝕜 hf)
  rw [heq]
  exact (((integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
    measurableSet_Ico).add ((integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
    measurableSet_Ico)).add ((integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
    measurableSet_Ico)

private lemma integrable_mul_indicator_Ico_const (a b : ℝ) (c : 𝕜) :
    Integrable (fun x : ℝ ↦ (x : 𝕜) * Set.indicator (Ico a b) (fun _ ↦ c) x) volume := by
  have hfun : (fun x : ℝ ↦ (x : 𝕜) * Set.indicator (Ico a b) (fun _ ↦ c) x) =
      Set.indicator (Ico a b) (fun x : ℝ ↦ (x : 𝕜) * c) := by
    ext x
    by_cases hx : x ∈ Ico a b <;> simp [hx]
  rw [hfun]
  have hcont : ContinuousOn (fun x : ℝ ↦ (x : 𝕜) * c) (Icc a b) := by fun_prop
  exact (hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self).integrable_indicator
    measurableSet_Ico

private lemma integrable_mul_stepThree (f : ↥(measurableFunctions ℝ 𝕜))
    (hf : f ∈ stepThreeSubspace 𝕜) :
    Integrable (fun x : ℝ ↦ (x : 𝕜) * (f : ℝ → 𝕜) x) volume := by
  have heq : (fun x : ℝ ↦ (x : 𝕜) * (f : ℝ → 𝕜) x) = fun x : ℝ ↦
      (x : 𝕜) * Set.indicator (Ico (0 : ℝ) 1) (fun _ ↦ (f : ℝ → 𝕜) (1 / 2)) x +
      (x : 𝕜) * Set.indicator (Ico (1 : ℝ) 2) (fun _ ↦ (f : ℝ → 𝕜) (3 / 2)) x +
      (x : 𝕜) * Set.indicator (Ico (2 : ℝ) 3) (fun _ ↦ (f : ℝ → 𝕜) (5 / 2)) x := by
    ext x
    rw [eq_sum_indicator_of_mem_stepThreeSubspace 𝕜 hf x]
    ring
  rw [heq]
  exact ((integrable_mul_indicator_Ico_const 𝕜 0 1 _).add
    (integrable_mul_indicator_Ico_const 𝕜 1 2 _)).add
    (integrable_mul_indicator_Ico_const 𝕜 2 3 _)

/-- Two-moment Lebesgue integral operator `f ↦ (∫ f, ∫ x * f x)` from `stepThreeSubspace 𝕜`
to `𝕜 × 𝕜`. -/
def stepThreeMomentMap : ↥(stepThreeSubspace 𝕜) →ₗ[𝕜] 𝕜 × 𝕜 where
  toFun f :=
    (∫ x : ℝ, ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) x,
      ∫ x : ℝ, (x : 𝕜) * ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) x)
  map_add' f g := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add]
    · simpa [Submodule.coe_add] using
        integral_add (integrable_stepThree 𝕜 f f.2) (integrable_stepThree 𝕜 g g.2)
    · simpa [Submodule.coe_add, mul_add] using
        integral_add (integrable_mul_stepThree 𝕜 f f.2) (integrable_mul_stepThree 𝕜 g g.2)
  map_smul' c f := by
    ext <;> simp only [RingHom.id_apply]
    · simpa [Submodule.coe_smul] using
        integral_smul c ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜)
    · have heq :
          (fun x : ℝ ↦
              (x : 𝕜) * (((c • f : ↥(stepThreeSubspace 𝕜)) :
                ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) x) =
            fun x : ℝ ↦
              c • ((x : 𝕜) * ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) x) := by
        ext x
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      simpa [smul_eq_mul] using
        integral_smul c (fun x : ℝ ↦ (x : 𝕜) * ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) x)

private lemma integral_indicator_Ico_const (a b : ℝ) (hab : a ≤ b) (c : 𝕜) :
    ∫ x : ℝ, Set.indicator (Ico a b) (fun _ ↦ c) x = ((b - a : ℝ) : 𝕜) * c := by
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico_of_le hab,
    ← RCLike.algebraMap_eq_ofReal, Algebra.smul_def]

private lemma integral_mul_indicator_Ico_const (a b : ℝ) (hab : a ≤ b) (c : 𝕜) :
    ∫ x : ℝ, (x : 𝕜) * Set.indicator (Ico a b) (fun _ ↦ c) x =
      ((((b ^ 2 - a ^ 2) / 2 : ℝ) : 𝕜)) * c := by
  have hfun : (fun x : ℝ ↦ (x : 𝕜) * Set.indicator (Ico a b) (fun _ ↦ c) x) =
      Set.indicator (Ico a b) (fun x : ℝ ↦ (x : 𝕜) * c) := by
    ext x
    by_cases hx : x ∈ Ico a b <;> simp [hx]
  have hr : ∫ x in a..b, (x : 𝕜) = (((b ^ 2 - a ^ 2) / 2 : ℝ) : 𝕜) := by
    have h1 : (fun x : ℝ ↦ (x : 𝕜)) = fun x : ℝ ↦ x • (1 : 𝕜) := by
      ext x
      rw [← RCLike.algebraMap_eq_ofReal, Algebra.smul_def, RCLike.algebraMap_eq_ofReal, mul_one]
    rw [h1, intervalIntegral.integral_smul_const, integral_id,
      ← RCLike.algebraMap_eq_ofReal, Algebra.smul_def, RCLike.algebraMap_eq_ofReal, mul_one]
  rw [hfun, integral_indicator measurableSet_Ico, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const, hr]

/-- Closed-form midpoint-sample formula for `stepThreeMomentMap 𝕜 f`. -/
@[simp, grind =]
theorem stepThreeMomentMap_apply (f : ↥(stepThreeSubspace 𝕜)) :
    stepThreeMomentMap 𝕜 f =
      (((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (1 / 2) +
          ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (3 / 2) +
          ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (5 / 2),
        ((1 / 2 : ℝ) : 𝕜) * ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (1 / 2) +
          ((3 / 2 : ℝ) : 𝕜) * ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (3 / 2) +
          ((5 / 2 : ℝ) : 𝕜) * ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (5 / 2)) := by
  let v : ℝ → 𝕜 := (f : ↥(measurableFunctions ℝ 𝕜))
  have hi0 : Integrable (Set.indicator (Ico (0 : ℝ) 1) (fun _ ↦ v (1 / 2))) volume :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
  have hi1 : Integrable (Set.indicator (Ico (1 : ℝ) 2) (fun _ ↦ v (3 / 2))) volume :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
  have hi2 : Integrable (Set.indicator (Ico (2 : ℝ) 3) (fun _ ↦ v (5 / 2))) volume :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
  have hm0 := integrable_mul_indicator_Ico_const 𝕜 0 1 (v (1 / 2))
  have hm1 := integrable_mul_indicator_Ico_const 𝕜 1 2 (v (3 / 2))
  have hm2 := integrable_mul_indicator_Ico_const 𝕜 2 3 (v (5 / 2))
  have hfst : ∫ x : ℝ, v x = v (1 / 2) + v (3 / 2) + v (5 / 2) := by
    have hfun : v = fun x : ℝ ↦
        (Set.indicator (Ico (0 : ℝ) 1) (fun _ ↦ v (1 / 2)) +
          Set.indicator (Ico (1 : ℝ) 2) (fun _ ↦ v (3 / 2))) x +
          Set.indicator (Ico (2 : ℝ) 3) (fun _ ↦ v (5 / 2)) x :=
      funext (eq_sum_indicator_of_mem_stepThreeSubspace 𝕜 f.2)
    rw [hfun, integral_add (hi0.add hi1) hi2,
      show ∫ a : ℝ, (Set.indicator (Ico (0 : ℝ) 1) (fun _ ↦ v (1 / 2)) +
          Set.indicator (Ico (1 : ℝ) 2) (fun _ ↦ v (3 / 2))) a =
          ∫ a : ℝ, Set.indicator (Ico (0 : ℝ) 1) (fun _ ↦ v (1 / 2)) a +
            Set.indicator (Ico (1 : ℝ) 2) (fun _ ↦ v (3 / 2)) a from rfl,
      integral_add hi0 hi1,
      integral_indicator_Ico_const 𝕜 0 1 (by norm_num),
      integral_indicator_Ico_const 𝕜 1 2 (by norm_num),
      integral_indicator_Ico_const 𝕜 2 3 (by norm_num)]
    norm_num
  have hsnd : ∫ x : ℝ, (x : 𝕜) * v x =
      ((1 / 2 : ℝ) : 𝕜) * v (1 / 2) + ((3 / 2 : ℝ) : 𝕜) * v (3 / 2) +
        ((5 / 2 : ℝ) : 𝕜) * v (5 / 2) := by
    have hmul : (fun x : ℝ ↦ (x : 𝕜) * v x) = fun x : ℝ ↦
        ((x : 𝕜) * Set.indicator (Ico (0 : ℝ) 1) (fun _ ↦ v (1 / 2)) x +
          (x : 𝕜) * Set.indicator (Ico (1 : ℝ) 2) (fun _ ↦ v (3 / 2)) x) +
          (x : 𝕜) * Set.indicator (Ico (2 : ℝ) 3) (fun _ ↦ v (5 / 2)) x := by
      ext x
      change (x : 𝕜) * ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) x = _
      rw [eq_sum_indicator_of_mem_stepThreeSubspace 𝕜 f.2 x]
      ring
    have hsplit : ∫ x : ℝ, (x : 𝕜) * v x =
        (∫ x : ℝ, (x : 𝕜) * Set.indicator (Ico (0 : ℝ) 1) (fun _ ↦ v (1 / 2)) x) +
        (∫ x : ℝ, (x : 𝕜) * Set.indicator (Ico (1 : ℝ) 2) (fun _ ↦ v (3 / 2)) x) +
        (∫ x : ℝ, (x : 𝕜) * Set.indicator (Ico (2 : ℝ) 3) (fun _ ↦ v (5 / 2)) x) := by
      rw [hmul]
      exact (integral_add (hm0.add hm1) hm2).trans
        (congrArg (· + _) (integral_add hm0 hm1))
    rw [hsplit,
      integral_mul_indicator_Ico_const 𝕜 0 1 (by norm_num),
      integral_mul_indicator_Ico_const 𝕜 1 2 (by norm_num),
      integral_mul_indicator_Ico_const 𝕜 2 3 (by norm_num)]
    norm_num
  exact Prod.ext hfst hsnd

private lemma mem_ker_stepThreeMomentMap_iff (f : ↥(stepThreeSubspace 𝕜)) :
    stepThreeMomentMap 𝕜 f = 0 ↔
      ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (3 / 2) =
        (-2 : 𝕜) * ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (1 / 2) ∧
      ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (5 / 2) =
        ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (1 / 2) := by
  rw [stepThreeMomentMap_apply, Prod.mk_eq_zero]
  set v0 : 𝕜 := ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (1 / 2)
  set v1 : 𝕜 := ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (3 / 2)
  set v2 : 𝕜 := ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (5 / 2)
  constructor
  · rintro ⟨h0, h1⟩
    have h1' : v0 + (3 : 𝕜) * v1 + (5 : 𝕜) * v2 = 0 := by
      have h2 := congrArg ((2 : 𝕜) * ·) h1
      have hd : (2 : 𝕜) * (((1 / 2 : ℝ) : 𝕜) * v0 +
          ((3 / 2 : ℝ) : 𝕜) * v1 + ((5 / 2 : ℝ) : 𝕜) * v2) =
          v0 + (3 : 𝕜) * v1 + (5 : 𝕜) * v2 := by
        rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat]
        push_cast
        ring
      rw [mul_zero] at h2
      rw [← hd, h2]
    have hsub : (2 : 𝕜) * v1 + (4 : 𝕜) * v2 = 0 := by
      linear_combination h1' - h0
    have hs5 : v2 = v0 := by
      have h2s : (2 : 𝕜) * v2 = (2 : 𝕜) * v0 := by
        linear_combination hsub - 2 * h0
      exact mul_left_cancel₀ two_ne_zero h2s
    have hs3 : v1 = (-2 : 𝕜) * v0 := by
      linear_combination h0 - hs5
    exact ⟨hs3, hs5⟩
  · rintro ⟨h3, h5⟩
    rw [h3, h5]
    refine ⟨by ring, ?_⟩
    rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat]
    push_cast
    ring

/-- The two-moment Lebesgue integral operator `stepThreeMomentMap 𝕜` has exact continuous
spark `3` with respect to Lebesgue measure `volume` on `ℝ`. -/
theorem continuousSpark_stepThreeMomentMap :
    continuousSpark (volume : Measure ℝ) (stepThreeMomentMap 𝕜) = 3 := by
  refine le_antisymm ?_ ?_
  · let k : ↥(stepThreeSubspace 𝕜) :=
      ⟨intervalIndicatorMeas 𝕜 0 1 + (-2 : 𝕜) • intervalIndicatorMeas 𝕜 1 2 +
        intervalIndicatorMeas 𝕜 2 3,
       add_mem (add_mem (Submodule.subset_span (by simp))
         (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
         (Submodule.subset_span (by simp))⟩
    have hk12 : ((k : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (1 / 2) = 1 := by
      norm_num [k, intervalIndicatorMeas_apply]
    have hk32 : ((k : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (3 / 2) = -2 := by
      norm_num [k, intervalIndicatorMeas_apply]
    have hk52 : ((k : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (5 / 2) = 1 := by
      norm_num [k, intervalIndicatorMeas_apply]
    have hkne : k ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun g : ↥(stepThreeSubspace 𝕜) ↦
        ((g : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (1 / 2)) h0
      rw [hk12] at h1
      exact one_ne_zero h1
    have hker : stepThreeMomentMap 𝕜 k = 0 :=
      (mem_ker_stepThreeMomentMap_iff 𝕜 k).mpr ⟨by rw [hk32, hk12, mul_one], by rw [hk52, hk12]⟩
    have hvol :
        volume (Function.support ((k : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜)) = 3 := by
      rw [volume_support_of_mem_stepThreeSubspace 𝕜 k.2, hk12, hk32, hk52]
      simp [show (-2 : 𝕜) ≠ 0 by norm_num]
      norm_num
    exact hvol ▸ continuousSpark_le_of_apply_eq_zero hkne hker
  · rw [le_continuousSpark_iff]
    intro f hf hAf
    obtain ⟨h3, h5⟩ := (mem_ker_stepThreeMomentMap_iff 𝕜 f).mp hAf
    have h12 : ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (1 / 2) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at h3
      rw [h0] at h5
      exact hf (stepThree_ext 𝕜 h0 h3 h5)
    have h32 : ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (3 / 2) ≠ 0 := by
      rw [h3]
      exact mul_ne_zero (by norm_num) h12
    have h52 : ((f : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (5 / 2) ≠ 0 := by
      rw [h5]
      exact h12
    rw [volume_support_of_mem_stepThreeSubspace 𝕜 f.2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h12,
      ite_eq_right_iff.mpr fun h ↦ absurd h h32,
      ite_eq_right_iff.mpr fun h ↦ absurd h h52]
    norm_num

/-- Joint non-vacuity of the Continuous Donoho--Elad Spark Sparsity Theorem (part i) on
`(ℝ, volume)`: since `2 * (1 : ℝ≥0) < 3 = continuousSpark volume (stepThreeMomentMap 𝕜)`, every
moment target `v : 𝕜 × 𝕜` admits at most one function `f ∈ stepThreeSubspace 𝕜` of support
measure `≤ 1`. -/
theorem exists_atmost_one_stepThreeMomentMap_le_one (v : 𝕜 × 𝕜) :
    ∀ g h : ↥(stepThreeSubspace 𝕜),
      stepThreeMomentMap 𝕜 g = v →
        volume (Function.support ((g : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜)) ≤ (1 : ℝ≥0) →
      stepThreeMomentMap 𝕜 h = v →
        volume (Function.support ((h : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜)) ≤ (1 : ℝ≥0) →
      g = h :=
  exists_atmost_one_measure_support_le_nnreal (stepThreeMomentMap 𝕜) (r := (1 : ℝ≥0)) (by
    rw [continuousSpark_stepThreeMomentMap]
    norm_num) v

/-- Positive non-vacuity witness: the unit-interval indicator `1_{[0, 1)} ∈ stepThreeSubspace 𝕜`
has Lebesgue support measure `1 < 3 / 2`, so it is the unique continuous `ℓ⁰`-solution to
`stepThreeMomentMap 𝕜 g = (1, 1 / 2)`. -/
theorem isUniqueMeasureL0Solution_stepThreeMomentMap_one :
    let f₀ : ↥(stepThreeSubspace 𝕜) :=
      ⟨intervalIndicatorMeas 𝕜 0 1, Submodule.subset_span (by simp)⟩
    IsUniqueMeasureL0Solution (volume : Measure ℝ) (stepThreeMomentMap 𝕜)
      (stepThreeMomentMap 𝕜 f₀) f₀ := by
  intro f₀
  refine isUniqueMeasureL0Solution_of_measure_support_lt_half (stepThreeMomentMap 𝕜) rfl ?_
  rw [continuousSpark_stepThreeMomentMap, volume_support_of_mem_stepThreeSubspace 𝕜 f₀.2]
  have hf12 : ((f₀ : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (1 / 2) = 1 := by
    norm_num [f₀, intervalIndicatorMeas_apply]
  have hf32 : ((f₀ : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (3 / 2) = 0 := by
    norm_num [f₀, intervalIndicatorMeas_apply]
  have hf52 : ((f₀ : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (5 / 2) = 0 := by
    norm_num [f₀, intervalIndicatorMeas_apply]
  rw [hf12, hf32, hf52]
  simp only [one_ne_zero, ↓reduceIte, add_zero]
  rw [show (3 : ℝ≥0∞) / 2 = ENNReal.ofReal (3 / 2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- Sharpness witness: on `stepThreeSubspace 𝕜`, `f₁ = 2 • 1_{[1, 2)} - 1_{[2, 3)}` has Lebesgue
support measure `2 > 3 / 2 = Spark / 2` and matches the moments `(1, 1 / 2)` of `1_{[0, 1)}`, so
`f₁` is not the unique continuous `ℓ⁰`-solution. -/
theorem not_isUniqueMeasureL0Solution_stepThreeMomentMap_two :
    let f₁ : ↥(stepThreeSubspace 𝕜) :=
      ⟨(2 : 𝕜) • intervalIndicatorMeas 𝕜 1 2 - intervalIndicatorMeas 𝕜 2 3,
       sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
         (Submodule.subset_span (by simp))⟩
    ¬ IsUniqueMeasureL0Solution (volume : Measure ℝ) (stepThreeMomentMap 𝕜)
      (stepThreeMomentMap 𝕜 f₁) f₁ := by
  intro f₁ huniq
  let f₀ : ↥(stepThreeSubspace 𝕜) :=
    ⟨intervalIndicatorMeas 𝕜 0 1, Submodule.subset_span (by simp)⟩
  have hf0_samples :
      ((f₀ : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (1 / 2) = 1 ∧
      ((f₀ : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (3 / 2) = 0 ∧
      ((f₀ : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (5 / 2) = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [f₀, intervalIndicatorMeas_apply]
  have hf1_samples :
      ((f₁ : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (1 / 2) = 0 ∧
      ((f₁ : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (3 / 2) = 2 ∧
      ((f₁ : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (5 / 2) = -1 := by
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [f₁, intervalIndicatorMeas_apply]
  have heq : stepThreeMomentMap 𝕜 f₀ = stepThreeMomentMap 𝕜 f₁ := by
    rw [stepThreeMomentMap_apply, stepThreeMomentMap_apply,
      hf0_samples.1, hf0_samples.2.1, hf0_samples.2.2,
      hf1_samples.1, hf1_samples.2.1, hf1_samples.2.2]
    ext
    · norm_num
    · rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_ofNat]
      push_cast
      ring
  have hne : f₀ ≠ f₁ := fun h ↦ by
    have hpt := congrArg (fun g : ↥(stepThreeSubspace 𝕜) ↦
      ((g : ↥(measurableFunctions ℝ 𝕜)) : ℝ → 𝕜) (1 / 2)) h
    rw [hf0_samples.1, hf1_samples.1] at hpt
    exact one_ne_zero hpt
  have hlt := huniq.lt_of_ne heq hne
  rw [volume_support_of_mem_stepThreeSubspace 𝕜 f₀.2,
    volume_support_of_mem_stepThreeSubspace 𝕜 f₁.2,
    hf0_samples.1, hf0_samples.2.1, hf0_samples.2.2,
    hf1_samples.1, hf1_samples.2.1, hf1_samples.2.2] at hlt
  simp only [one_ne_zero, ↓reduceIte, add_zero, zero_add] at hlt
  have h2 : (if (2 : 𝕜) = 0 then (0 : ℝ≥0∞) else 1) +
      (if (-1 : 𝕜) = 0 then (0 : ℝ≥0∞) else 1) = (2 : ℝ≥0∞) := by
    simp [show (2 : 𝕜) ≠ 0 by norm_num, show (-1 : 𝕜) ≠ 0 by norm_num]
    norm_num
  rw [h2] at hlt
  exact not_lt_of_ge (by norm_num : (1 : ℝ≥0∞) ≤ 2) hlt

end StepThreeWitnesses

end Papers.arxiv_2509_00001

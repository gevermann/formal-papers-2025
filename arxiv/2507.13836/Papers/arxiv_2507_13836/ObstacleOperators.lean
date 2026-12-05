module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Weigl, Ronny Bergmann, Anton Schiela,
   "Newton's method for nonlinear mappings into vector bundles Part II: Application to
   variational problems", arXiv:2507.13836, https://arxiv.org/abs/2507.13836v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13836.ObstacleProblem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Obstacle Problem Continuous Linear Operators on `C1Curve T E`

Formalization under standard Lean axioms of the continuous linear first-variation and
second-variation operators for the Moreau–Yosida penalized obstacle geodesic problem in Section
6.2 of Laura Weigl, Ronny Bergmann, and Anton Schiela,
*"Newton's method for nonlinear mappings into vector bundles Part II: Application to Variational
Problems"* (`arXiv:2507.13836v1`).

## Main declarations

- **Interval-integrability and uniform bound helpers**: `abs_posPartNewtonDeriv_le`,
  `norm_integral_le_of_nonneg_bound`, `intervalIntegrable_posPartNewtonDeriv_mul`,
  `intervalIntegrable_obstaclePenaltyDeriv`, `intervalIntegrable_obstaclePenaltySecondDeriv`,
  `intervalIntegrable_transportedDeriv`, `intervalIntegrable_covariantConn`.
- **Bounded first- and second-variation CLM operators**:
  `obstaclePenaltyDerivCLM`, `obstaclePenaltyDerivCLM_apply`,
  `obstaclePenaltyDerivCLM_ofContDiff`, `obstaclePenaltySecondDerivCLM`,
  `obstaclePenaltySecondDerivCLM_apply`, `obstaclePenaltySecondDerivCLM_ofContDiff`,
  `obstacleTransportedDerivCLM`, `obstacleTransportedDerivCLM_apply`,
  `obstacleTransportedDerivCLM_self`, `obstacleTransportedDerivCLM_ofContDiff`,
  `obstacleCovariantSecondDerivCLM`, `obstacleCovariantSecondDerivCLM_apply`,
  `obstacleCovariantSecondDerivCLM_ofContDiff`.

## Source correspondence

Anchored to `contentMain.tex` (`arXiv:2507.13836v1`),
Section 6.2 (`\label{sec:ObstacleProblemElasticGeodesics}`, lines 846–872).

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Set
open scoped InnerProductSpace Manifold Topology

namespace Papers.arxiv_2507_13836

section ObstacleOperators

private theorem exists_bound_uIcc_of_continuousOn {T : ℝ} {F : Type*} [NormedAddCommGroup F]
    (g : ℝ → F) (hg : ContinuousOn g (Set.uIcc 0 T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.uIcc (0 : ℝ) T, ‖g t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_uIcc.image_of_continuousOn hg).isBounded.exists_norm_le
  exact ⟨max M 0, le_max_right _ _, fun t ht ↦
    (hM _ (Set.mem_image_of_mem g ht)).trans (le_max_left _ _)⟩

/-- Pointwise bound `|posPartNewtonDeriv s x| ≤ max 1 |s|` for all `s x : ℝ`. -/
theorem abs_posPartNewtonDeriv_le (s x : ℝ) : |posPartNewtonDeriv s x| ≤ max 1 |s| := by
  rw [posPartNewtonDeriv_def]; split_ifs <;> simp

private theorem norm_integral_le_abs_mul {T C : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.uIcc (0 : ℝ) T, |f t| ≤ C) :
    ‖∫ t in (0 : ℝ)..T, f t‖ ≤ max C 0 * |T| := by
  have h1 : ‖∫ t in (0 : ℝ)..T, f t‖ ≤ max C 0 * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
      (hf t (Set.uIoc_subset_uIcc ht)).trans (le_max_left C 0)
  simpa only [sub_zero] using h1

/-- Interval-integral bound from a pointwise non-negative bound on `Set.uIcc 0 T`. -/
theorem norm_integral_le_of_nonneg_bound {T C : ℝ} {f : ℝ → ℝ} (hC : 0 ≤ C)
    (hf : ∀ t ∈ Set.uIcc (0 : ℝ) T, |f t| ≤ C) : |∫ t in (0 : ℝ)..T, f t| ≤ C * |T| := by
  simpa only [Real.norm_eq_abs, max_eq_left hC] using norm_integral_le_abs_mul hf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local `NormedAddCommGroup` instance on bilinear CLMs `E →L[ℝ] E →L[ℝ] E`. -/
noncomputable local instance instLocalOpCLM2NACG :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
/-- Local `NormedSpace` instance on bilinear CLMs `E →L[ℝ] E →L[ℝ] E`. -/
noncomputable local instance instLocalOpCLM2NS :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
/-- Local `NormedAddCommGroup` instance on trilinear CLMs `E →L[ℝ] E →L[ℝ] E →L[ℝ] E`. -/
noncomputable local instance instLocalOpCLM3NACG :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
/-- Local `NormedSpace` instance on trilinear CLMs `E →L[ℝ] E →L[ℝ] E →L[ℝ] E`. -/
noncomputable local instance instLocalOpCLM3NS :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
/-- Local `NormedAddCommGroup` instance on bilinear forms `E →L[ℝ] E →L[ℝ] ℝ`. -/
noncomputable local instance instLocalOpCLM2RNACG :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
/-- Local `NormedSpace` instance on bilinear forms `E →L[ℝ] E →L[ℝ] ℝ`. -/
noncomputable local instance instLocalOpCLM2RNS :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- Interval integrability of `posPartNewtonDeriv s (c (γ t)) * h t` when `c` and `h` are
continuous on `Set.uIcc 0 T`. -/
theorem intervalIntegrable_posPartNewtonDeriv_mul {T s : ℝ} {c : E → ℝ}
    (hc : Continuous c) (γ : C1Curve T E) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.uIcc 0 T)) :
    IntervalIntegrable (fun t ↦ posPartNewtonDeriv s (c (extUicc (c1CurveVal γ) t)) * h t)
      MeasureTheory.volume 0 T := by
  have hPosMeas : Measurable (posPartNewtonDeriv s) := by
    change Measurable (fun x : ℝ ↦ if x < 0 then (0 : ℝ) else if 0 < x then 1 else s)
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hcAem : AEMeasurable (fun t ↦ c (extUicc (c1CurveVal γ) t))
      (MeasureTheory.volume.restrict (Set.uIoc 0 T)) :=
    ((hc.comp_continuousOn (continuousOn_extUicc (c1CurveVal γ))).mono
      Set.uIoc_subset_uIcc).aemeasurable measurableSet_uIoc
  have hIndAesm : MeasureTheory.AEStronglyMeasurable
      (fun t ↦ posPartNewtonDeriv s (c (extUicc (c1CurveVal γ) t)))
      (MeasureTheory.volume.restrict (Set.uIoc 0 T)) :=
    (hPosMeas.comp_aemeasurable hcAem).aestronglyMeasurable
  have hhAesm : MeasureTheory.AEStronglyMeasurable h
      (MeasureTheory.volume.restrict (Set.uIoc 0 T)) :=
    hh.aestronglyMeasurable_of_subset_isCompact isCompact_uIcc measurableSet_uIoc
      Set.uIoc_subset_uIcc
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hh
  refine (intervalIntegrable_const : IntervalIntegrable
      (fun _ : ℝ ↦ max 1 |s| * max M 0) MeasureTheory.volume 0 T).mono_fun'
      (hIndAesm.mul hhAesm) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_posPartNewtonDeriv_le s _)
    ((hM t (Set.uIoc_subset_uIcc ht)).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  have h := IntervalIntegrable.sum s hf
  have hEq : (∑ i ∈ s, f i) = fun t ↦ ∑ i ∈ s, f i t := by ext t; simp
  rwa [← hEq]

/-- Interval integrability of the integrand of `obstaclePenaltyDerivCLM`. -/
theorem intervalIntegrable_obstaclePenaltyDeriv {T : ℝ} (p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (γ φ : C1Curve T E) :
    IntervalIntegrable
      (fun t ↦ ⟪extUicc (c1CurveVel γ) t, extUicc (c1CurveVel φ) t⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t))
      MeasureTheory.volume 0 T := by
  have h1c : ContinuousOn (fun t ↦ ⟪extUicc (c1CurveVel γ) t, extUicc (c1CurveVel φ) t⟫_ℝ)
      (Set.uIcc 0 T) :=
    (continuousOn_extUicc (c1CurveVel γ)).inner (continuousOn_extUicc (c1CurveVel φ))
  have h1 := h1c.intervalIntegrable (μ := MeasureTheory.volume)
  have hSum : ContinuousOn (fun t ↦ ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
      fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t)) (Set.uIcc 0 T) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      (((continuous_const.max continuous_id).comp (hc i).continuous).comp_continuousOn
        (continuousOn_extUicc (c1CurveVal γ))).mul
        ((((hc i).continuous_fderiv one_ne_zero).comp_continuousOn
          (continuousOn_extUicc (c1CurveVal γ))).clm_apply (continuousOn_extUicc (c1CurveVal φ)))
  exact h1.add (continuousOn_const.mul hSum).intervalIntegrable

/-- Interval integrability of the integrand of `obstaclePenaltySecondDerivCLM`. -/
theorem intervalIntegrable_obstaclePenaltySecondDeriv {T : ℝ} (p s : ℝ) {l : ℕ}
    (c : Fin l → E → ℝ) (hc : ∀ i, ContDiff ℝ 2 (c i)) (γ δγ φ : C1Curve T E) :
    IntervalIntegrable
      (fun t ↦ ⟪extUicc (c1CurveVel δγ) t, extUicc (c1CurveVel φ) t⟫_ℝ +
        p * ∑ i : Fin l,
          posPartNewtonDeriv s (c i (extUicc (c1CurveVal γ) t)) *
            fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) *
            fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t) +
        p * ∑ i : Fin l,
          posPart (c i (extUicc (c1CurveVal γ) t)) *
            fderiv ℝ (fderiv ℝ (c i)) (extUicc (c1CurveVal γ) t)
              (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ) t))
      MeasureTheory.volume 0 T := by
  have h1c : ContinuousOn (fun t ↦ ⟪extUicc (c1CurveVel δγ) t, extUicc (c1CurveVel φ) t⟫_ℝ)
      (Set.uIcc 0 T) :=
    (continuousOn_extUicc (c1CurveVel δγ)).inner (continuousOn_extUicc (c1CurveVel φ))
  have h1 := h1c.intervalIntegrable (μ := MeasureTheory.volume)
  have h2 : IntervalIntegrable (fun t ↦ p * ∑ i : Fin l,
      posPartNewtonDeriv s (c i (extUicc (c1CurveVal γ) t)) *
        fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) *
        fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t))
      MeasureTheory.volume 0 T := by
    refine (intervalIntegrable_finset_sum Finset.univ fun i _ ↦ ?_).const_mul p
    have hDc : ContinuousOn (fun t ↦
        fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) *
        fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t)) (Set.uIcc 0 T) :=
      ((((hc i).continuous_fderiv (by simp)).comp_continuousOn
        (continuousOn_extUicc (c1CurveVal γ))).clm_apply
        (continuousOn_extUicc (c1CurveVal δγ))).mul
        ((((hc i).continuous_fderiv (by simp)).comp_continuousOn
          (continuousOn_extUicc (c1CurveVal γ))).clm_apply (continuousOn_extUicc (c1CurveVal φ)))
    simpa only [mul_assoc] using intervalIntegrable_posPartNewtonDeriv_mul (hc i).continuous γ hDc
  have hSum3 : ContinuousOn (fun t ↦ ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
      fderiv ℝ (fderiv ℝ (c i)) (extUicc (c1CurveVal γ) t)
        (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ) t)) (Set.uIcc 0 T) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ by
      have hDci : ContDiff ℝ 1 (fderiv ℝ (c i)) := (hc i).fderiv_right (m := 1) le_rfl
      exact (((continuous_const.max continuous_id).comp (hc i).continuous).comp_continuousOn
        (continuousOn_extUicc (c1CurveVal γ))).mul
        (((((hDci.continuous_fderiv one_ne_zero).comp_continuousOn
          (continuousOn_extUicc (c1CurveVal γ))).clm_apply
          (continuousOn_extUicc (c1CurveVal δγ)))).clm_apply
          (continuousOn_extUicc (c1CurveVal φ)))
  exact (h1.add h2).add (continuousOn_const.mul hSum3).intervalIntegrable

/-- Interval integrability of the integrand of `obstacleTransportedDerivCLM`. -/
theorem intervalIntegrable_transportedDeriv {T : ℝ} (p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (P : E → E →L[ℝ] E) (hP : ContDiff ℝ 1 P)
    (γ φ : C1Curve T E) :
    IntervalIntegrable
      (fun t ↦ ⟪extUicc (c1CurveVel γ) t,
          fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
            (extUicc (c1CurveVal φ) t) +
          P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel φ) t)⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
            (P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t)))
      MeasureTheory.volume 0 T := by
  have hDP : ContinuousOn (fun t ↦
      fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
        (extUicc (c1CurveVal φ) t) +
      P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel φ) t)) (Set.uIcc 0 T) :=
    ((((hP.continuous_fderiv one_ne_zero).comp_continuousOn
      (continuousOn_extUicc (c1CurveVal γ))).clm_apply
      (continuousOn_extUicc (c1CurveVel γ))).clm_apply (continuousOn_extUicc (c1CurveVal φ))).add
      ((hP.continuous.comp_continuousOn (continuousOn_extUicc (c1CurveVal γ))).clm_apply
        (continuousOn_extUicc (c1CurveVel φ)))
  have hInnerC : ContinuousOn (fun t ↦ ⟪extUicc (c1CurveVel γ) t,
      fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
        (extUicc (c1CurveVal φ) t) +
      P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel φ) t)⟫_ℝ) (Set.uIcc 0 T) :=
    (continuousOn_extUicc (c1CurveVel γ)).inner hDP
  have hInner := hInnerC.intervalIntegrable (μ := MeasureTheory.volume)
  have hSum : ContinuousOn (fun t ↦ ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
      fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
        (P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t))) (Set.uIcc 0 T) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      (((continuous_const.max continuous_id).comp (hc i).continuous).comp_continuousOn
        (continuousOn_extUicc (c1CurveVal γ))).mul
        ((((hc i).continuous_fderiv one_ne_zero).comp_continuousOn
          (continuousOn_extUicc (c1CurveVal γ))).clm_apply
          ((hP.continuous.comp_continuousOn (continuousOn_extUicc (c1CurveVal γ))).clm_apply
            (continuousOn_extUicc (c1CurveVal φ))))
  exact hInner.add (continuousOn_const.mul hSum).intervalIntegrable

/-- Interval integrability of the connection-term integrand of
`obstacleCovariantSecondDerivCLM`. -/
theorem intervalIntegrable_covariantConn {T : ℝ} (p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (P : E → E →L[ℝ] E) (hP : ContDiff ℝ 2 P)
    (γ δγ φ : C1Curve T E) :
    IntervalIntegrable
      (fun t ↦ ⟪extUicc (c1CurveVel γ) t,
          fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
            (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ) t) +
          fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel δγ) t)
            (extUicc (c1CurveVal φ) t) +
          fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
            (extUicc (c1CurveVel φ) t)⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
            (fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
              (extUicc (c1CurveVal φ) t)))
      MeasureTheory.volume 0 T := by
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  have hT1 : ContinuousOn (fun t ↦ fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t)
      (extUicc (c1CurveVel γ) t) (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ) t))
      (Set.uIcc 0 T) :=
    ((((hDP.continuous_fderiv one_ne_zero).comp_continuousOn
      (continuousOn_extUicc (c1CurveVal γ))).clm_apply
      (continuousOn_extUicc (c1CurveVel γ))).clm_apply
      (continuousOn_extUicc (c1CurveVal δγ))).clm_apply (continuousOn_extUicc (c1CurveVal φ))
  have hT2 : ContinuousOn (fun t ↦ fderiv ℝ P (extUicc (c1CurveVal γ) t)
      (extUicc (c1CurveVel δγ) t) (extUicc (c1CurveVal φ) t)) (Set.uIcc 0 T) :=
    (((hP.continuous_fderiv (by simp)).comp_continuousOn
      (continuousOn_extUicc (c1CurveVal γ))).clm_apply
      (continuousOn_extUicc (c1CurveVel δγ))).clm_apply (continuousOn_extUicc (c1CurveVal φ))
  have hT3 : ContinuousOn (fun t ↦ fderiv ℝ P (extUicc (c1CurveVal γ) t)
      (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVel φ) t)) (Set.uIcc 0 T) :=
    (((hP.continuous_fderiv (by simp)).comp_continuousOn
      (continuousOn_extUicc (c1CurveVal γ))).clm_apply
      (continuousOn_extUicc (c1CurveVal δγ))).clm_apply (continuousOn_extUicc (c1CurveVel φ))
  have hInnerC : ContinuousOn (fun t ↦ ⟪extUicc (c1CurveVel γ) t,
      fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
        (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ) t) +
      fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel δγ) t)
        (extUicc (c1CurveVal φ) t) +
      fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
        (extUicc (c1CurveVel φ) t)⟫_ℝ) (Set.uIcc 0 T) :=
    (continuousOn_extUicc (c1CurveVel γ)).inner ((hT1.add hT2).add hT3)
  have hInner := hInnerC.intervalIntegrable (μ := MeasureTheory.volume)
  have hSum : ContinuousOn (fun t ↦ ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
      fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
        (fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
          (extUicc (c1CurveVal φ) t))) (Set.uIcc 0 T) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      (((continuous_const.max continuous_id).comp (hc i).continuous).comp_continuousOn
        (continuousOn_extUicc (c1CurveVal γ))).mul
        ((((hc i).continuous_fderiv one_ne_zero).comp_continuousOn
          (continuousOn_extUicc (c1CurveVal γ))).clm_apply
          ((((hP.continuous_fderiv (by simp)).comp_continuousOn
            (continuousOn_extUicc (c1CurveVal γ))).clm_apply
            (continuousOn_extUicc (c1CurveVal δγ))).clm_apply
            (continuousOn_extUicc (c1CurveVal φ))))
  exact hInner.add (continuousOn_const.mul hSum).intervalIntegrable

/-- First variation `f'(γ) ∈ (C1Curve T E)^*` of the penalized obstacle energy as a continuous
linear functional on `C1Curve T E`. -/
noncomputable def obstaclePenaltyDerivCLM (T p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (γ : C1Curve T E) : StrongDual ℝ (C1Curve T E) :=
  let L : C1Curve T E →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦
        ∫ t in (0 : ℝ)..T, (⟪extUicc (c1CurveVel γ) t, extUicc (c1CurveVel φ) t⟫_ℝ +
          p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
            fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t))
      map_add' := fun φ₁ φ₂ ↦ by
        rw [← intervalIntegral.integral_add (intervalIntegrable_obstaclePenaltyDeriv p c hc γ φ₁)
          (intervalIntegrable_obstaclePenaltyDeriv p c hc γ φ₂)]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [c1CurveVel_add, c1CurveVal_add, extUicc_add, inner_add_right, map_add,
          mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun a φ ↦ by
        simp only [RingHom.id_apply, c1CurveVel_smul, c1CurveVal_smul, extUicc_smul,
          inner_smul_right, map_smul, smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [mul_add, mul_left_comm a, Finset.mul_sum] }
  L.mkContinuousOfExistsBound <| by
    have hbd : ∀ i : Fin l, ∃ Mi ≥ 0, ∀ t ∈ Set.uIcc (0 : ℝ) T,
        ‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
          ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ ≤ Mi := fun i ↦ by
      obtain ⟨M, hM0, hM⟩ := exists_bound_uIcc_of_continuousOn (fun t ↦
          ‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
            ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖)
        ((((continuous_const.max continuous_id).comp (hc i).continuous).comp_continuousOn
          (continuousOn_extUicc (c1CurveVal γ))).norm.mul
          (((hc i).continuous_fderiv one_ne_zero).comp_continuousOn
            (continuousOn_extUicc (c1CurveVal γ))).norm)
      exact ⟨M, hM0, fun t ht ↦ by
        have hmt := hM t ht
        rwa [Real.norm_of_nonneg (by positivity)] at hmt⟩
    choose M hM0 hM using hbd
    refine ⟨(‖γ‖ + |p| * ∑ i : Fin l, M i) * |T|, fun φ ↦ ?_⟩
    have hC0 : 0 ≤ (‖γ‖ + |p| * ∑ i : Fin l, M i) * ‖φ‖ :=
      mul_nonneg (add_nonneg (norm_nonneg γ) (mul_nonneg (abs_nonneg p)
        (Finset.sum_nonneg fun i _ ↦ hM0 i))) (norm_nonneg φ)
    calc ‖L φ‖ ≤ (‖γ‖ + |p| * ∑ i : Fin l, M i) * ‖φ‖ * |T| := by
          change |∫ t in (0 : ℝ)..T, _| ≤ (‖γ‖ + |p| * ∑ i : Fin l, M i) * ‖φ‖ * |T|
          refine norm_integral_le_of_nonneg_bound hC0 fun t ht ↦ by
            have h1 : |⟪extUicc (c1CurveVel γ) t, extUicc (c1CurveVel φ) t⟫_ℝ| ≤ ‖γ‖ * ‖φ‖ :=
              (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_extUicc_vel_le γ ht)
                (norm_extUicc_vel_le φ ht) (norm_nonneg _) (norm_nonneg _))
            have h2 : |p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
                  fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t)| ≤
                (|p| * ∑ i : Fin l, M i) * ‖φ‖ := by
              rw [abs_mul, mul_assoc]
              refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
                (abs_nonneg p)
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, ← Real.norm_eq_abs (posPart _),
                ← Real.norm_eq_abs (fderiv ℝ (c i) _ _)]
              have h3 := (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_left (norm_extUicc_val_le φ ht)
                  (norm_nonneg (fderiv ℝ (c i) (extUicc (c1CurveVal γ) t))))
              calc _ ≤ ‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
                    (‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * ‖φ‖) :=
                    mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
                _ ≤ M i * ‖φ‖ := by
                    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hM i t ht) (norm_nonneg _)
            exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      _ = (‖γ‖ + |p| * ∑ i : Fin l, M i) * |T| * ‖φ‖ := by ring

theorem obstaclePenaltyDerivCLM_apply (T p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (γ φ : C1Curve T E) :
    obstaclePenaltyDerivCLM T p c hc γ φ =
      ∫ t in (0 : ℝ)..T, (⟪extUicc (c1CurveVel γ) t, extUicc (c1CurveVel φ) t⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t)) := rfl

@[simp]
theorem obstaclePenaltyDerivCLM_ofContDiff (T p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) {γ φ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (hφ : ContDiff ℝ 1 φ) :
    obstaclePenaltyDerivCLM T p c hc (c1CurveOfContDiff T γ hγ) (c1CurveOfContDiff T φ hφ) =
      obstaclePenaltyDeriv T p c (fun i x ↦ fderiv ℝ (c i) x) γ φ := by
  rw [obstaclePenaltyDerivCLM_apply, obstaclePenaltyDeriv_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  simp only [extUicc_of_mem _ ht, c1CurveVal_ofContDiff, c1CurveVel_ofContDiff]

/-- Ambient Euclidean Newton second derivative `f''_{\mathbb{R}^d}(γ) ∈ L(C1Curve T E,
(C1Curve T E)^*)` as a continuous bilinear map on `C1Curve T E`. -/
noncomputable def obstaclePenaltySecondDerivCLM (T p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 2 (c i)) (s : ℝ) (γ : C1Curve T E) :
    C1Curve T E →L[ℝ] StrongDual ℝ (C1Curve T E) :=
  let B : C1Curve T E →ₗ[ℝ] C1Curve T E →ₗ[ℝ] ℝ :=
    { toFun := fun δγ ↦
        { toFun := fun φ ↦
            ∫ t in (0 : ℝ)..T, (⟪extUicc (c1CurveVel δγ) t, extUicc (c1CurveVel φ) t⟫_ℝ +
              p * ∑ i : Fin l, posPartNewtonDeriv s (c i (extUicc (c1CurveVal γ) t)) *
                fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) *
                fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t) +
              p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
                fderiv ℝ (fderiv ℝ (c i)) (extUicc (c1CurveVal γ) t)
                  (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ) t))
          map_add' := fun φ₁ φ₂ ↦ by
            rw [← intervalIntegral.integral_add
              (intervalIntegrable_obstaclePenaltySecondDeriv p s c hc γ δγ φ₁)
              (intervalIntegrable_obstaclePenaltySecondDeriv p s c hc γ δγ φ₂)]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            simp only [c1CurveVel_add, c1CurveVal_add, extUicc_add, inner_add_right, map_add,
              mul_add, Finset.sum_add_distrib]
            ring
          map_smul' := fun a φ ↦ by
            simp only [RingHom.id_apply, c1CurveVel_smul, c1CurveVal_smul, extUicc_smul,
              inner_smul_right, map_smul, smul_eq_mul]
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            simp only [mul_add, mul_left_comm a, Finset.mul_sum] }
      map_add' := fun δ₁ δ₂ ↦ by
        ext φ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← intervalIntegral.integral_add
          (intervalIntegrable_obstaclePenaltySecondDeriv p s c hc γ δ₁ φ)
          (intervalIntegrable_obstaclePenaltySecondDeriv p s c hc γ δ₂ φ)]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [c1CurveVel_add, c1CurveVal_add, extUicc_add, inner_add_left, map_add,
          add_apply, add_mul, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun a δγ ↦ by
        ext φ
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [c1CurveVel_smul, c1CurveVal_smul, extUicc_smul, inner_smul_left,
          RCLike.conj_to_real, map_smul, smul_apply, smul_eq_mul, mul_add, mul_assoc,
          mul_left_comm a, Finset.mul_sum] }
  B.mkContinuousOfExistsBound₂ <| by
    have hbd1 : ∀ i : Fin l, ∃ Mi ≥ 0, ∀ t ∈ Set.uIcc (0 : ℝ) T,
        ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ ^ 2 ≤ Mi := fun i ↦ by
      obtain ⟨D, hD0, hD⟩ := exists_bound_uIcc_of_continuousOn
        (fun t ↦ fderiv ℝ (c i) (extUicc (c1CurveVal γ) t))
        (((hc i).continuous_fderiv (by simp)).comp_continuousOn
          (continuousOn_extUicc (c1CurveVal γ)))
      exact ⟨D ^ 2, by positivity, fun t ht ↦ by
        have hle := hD t ht
        nlinarith [norm_nonneg (fderiv ℝ (c i) (extUicc (c1CurveVal γ) t))]⟩
    have hbd2 : ∀ i : Fin l, ∃ Ni ≥ 0, ∀ t ∈ Set.uIcc (0 : ℝ) T,
        ‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
          ‖fderiv ℝ (fderiv ℝ (c i)) (extUicc (c1CurveVal γ) t)‖ ≤ Ni := fun i ↦ by
      have hDc : ContDiff ℝ 1 (fderiv ℝ (c i)) := (hc i).fderiv_right (m := 1) le_rfl
      obtain ⟨M, hM0, hM⟩ := exists_bound_uIcc_of_continuousOn (fun t ↦
          ‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
            ‖fderiv ℝ (fderiv ℝ (c i)) (extUicc (c1CurveVal γ) t)‖)
        ((((continuous_const.max continuous_id).comp (hc i).continuous).comp_continuousOn
          (continuousOn_extUicc (c1CurveVal γ))).norm.mul
          ((hDc.continuous_fderiv one_ne_zero).comp_continuousOn
            (continuousOn_extUicc (c1CurveVal γ))).norm)
      exact ⟨M, hM0, fun t ht ↦ by
        have hmt := hM t ht
        rwa [Real.norm_of_nonneg (by positivity)] at hmt⟩
    choose M1 hM10 hM1 using hbd1
    choose M2 hM20 hM2 using hbd2
    let K : ℝ := 1 + |p| * max 1 |s| * ∑ i : Fin l, M1 i + |p| * ∑ i : Fin l, M2 i
    refine ⟨K * |T|, fun δγ φ ↦ ?_⟩
    have hK0 : 0 ≤ K :=
      add_nonneg (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (abs_nonneg p) (by positivity))
        (Finset.sum_nonneg fun i _ ↦ hM10 i))) (mul_nonneg (abs_nonneg p)
          (Finset.sum_nonneg fun i _ ↦ hM20 i))
    have hC0 : 0 ≤ K * ‖δγ‖ * ‖φ‖ := mul_nonneg (mul_nonneg hK0 (norm_nonneg δγ)) (norm_nonneg φ)
    calc ‖B δγ φ‖ ≤ K * ‖δγ‖ * ‖φ‖ * |T| := by
          rw [Real.norm_eq_abs]
          dsimp only [B, LinearMap.coe_mk, AddHom.coe_mk]
          refine norm_integral_le_of_nonneg_bound hC0 fun t ht ↦ by
            have hδv := norm_extUicc_val_le δγ ht
            have hφv := norm_extUicc_val_le φ ht
            have h1 : |⟪extUicc (c1CurveVel δγ) t, extUicc (c1CurveVel φ) t⟫_ℝ| ≤ ‖δγ‖ * ‖φ‖ :=
              (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_extUicc_vel_le δγ ht)
                (norm_extUicc_vel_le φ ht) (norm_nonneg _) (norm_nonneg _))
            have h2 : |p * ∑ i : Fin l, posPartNewtonDeriv s (c i (extUicc (c1CurveVal γ) t)) *
                  fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) *
                  fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t)| ≤
                (|p| * max 1 |s| * ∑ i : Fin l, M1 i) * ‖δγ‖ * ‖φ‖ := by
              rw [abs_mul, mul_assoc (|p|), mul_assoc (|p|), mul_assoc (|p|)]
              refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
                (abs_nonneg p)
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_mul, ← Real.norm_eq_abs (fderiv ℝ (c i) _ _),
                ← Real.norm_eq_abs (fderiv ℝ (c i) _ _)]
              have ha := (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_left hδv
                  (norm_nonneg (fderiv ℝ (c i) (extUicc (c1CurveVal γ) t))))
              have hb := (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_left hφv
                  (norm_nonneg (fderiv ℝ (c i) (extUicc (c1CurveVal γ) t))))
              have hprod : ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
                    (extUicc (c1CurveVal δγ) t)‖ *
                  ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t)‖ ≤
                  M1 i * (‖δγ‖ * ‖φ‖) := by
                calc _ ≤ (‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * ‖δγ‖) *
                      (‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * ‖φ‖) :=
                      mul_le_mul ha hb (norm_nonneg _) (by positivity)
                  _ = ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ ^ 2 * (‖δγ‖ * ‖φ‖) := by ring
                  _ ≤ M1 i * (‖δγ‖ * ‖φ‖) := mul_le_mul_of_nonneg_right (hM1 i t ht)
                      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              rw [mul_assoc]
              calc _ ≤ max 1 |s| * (M1 i * (‖δγ‖ * ‖φ‖)) :=
                    mul_le_mul (abs_posPartNewtonDeriv_le s _) hprod
                      (by positivity) (by positivity)
                _ = max 1 |s| * M1 i * ‖δγ‖ * ‖φ‖ := by ring
            have h3 : |p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
                  fderiv ℝ (fderiv ℝ (c i)) (extUicc (c1CurveVal γ) t)
                    (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ) t)| ≤
                (|p| * ∑ i : Fin l, M2 i) * ‖δγ‖ * ‖φ‖ := by
              rw [abs_mul, mul_assoc (|p|), mul_assoc (|p|)]
              refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
                (abs_nonneg p)
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, ← Real.norm_eq_abs (posPart _),
                ← Real.norm_eq_abs (fderiv ℝ (fderiv ℝ (c i)) _ _ _)]
              have hf2 : ‖fderiv ℝ (fderiv ℝ (c i)) (extUicc (c1CurveVal γ) t)
                    (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ) t)‖ ≤
                  ‖fderiv ℝ (fderiv ℝ (c i)) (extUicc (c1CurveVal γ) t)‖ * ‖δγ‖ * ‖φ‖ :=
                (ContinuousLinearMap.le_opNorm₂ _ _ _).trans
                  (mul_le_mul (mul_le_mul_of_nonneg_left hδv (norm_nonneg _)) hφv
                    (norm_nonneg _) (by positivity))
              calc _ ≤ ‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
                    (‖fderiv ℝ (fderiv ℝ (c i)) (extUicc (c1CurveVal γ) t)‖ * ‖δγ‖ * ‖φ‖) :=
                    mul_le_mul_of_nonneg_left hf2 (norm_nonneg _)
                _ = (‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
                      ‖fderiv ℝ (fderiv ℝ (c i)) (extUicc (c1CurveVal γ) t)‖) * ‖δγ‖ * ‖φ‖ := by
                    ring
                _ ≤ M2 i * ‖δγ‖ * ‖φ‖ :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM2 i t ht)
                      (norm_nonneg _)) (norm_nonneg _)
            exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2))
              h3).trans_eq (by simp only [K]; ring))
      _ = K * |T| * ‖δγ‖ * ‖φ‖ := by ring

theorem obstaclePenaltySecondDerivCLM_apply (T p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 2 (c i)) (s : ℝ) (γ δγ φ : C1Curve T E) :
    obstaclePenaltySecondDerivCLM T p c hc s γ δγ φ =
      ∫ t in (0 : ℝ)..T, (⟪extUicc (c1CurveVel δγ) t, extUicc (c1CurveVel φ) t⟫_ℝ +
        p * ∑ i : Fin l, posPartNewtonDeriv s (c i (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t) *
          fderiv ℝ (c i) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ) t) +
        p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (fderiv ℝ (c i)) (extUicc (c1CurveVal γ) t)
            (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ) t)) := rfl

@[simp]
theorem obstaclePenaltySecondDerivCLM_ofContDiff (T p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 2 (c i)) (s : ℝ) {γ δγ φ : ℝ → E}
    (hγ : ContDiff ℝ 1 γ) (hδγ : ContDiff ℝ 1 δγ) (hφ : ContDiff ℝ 1 φ) :
    obstaclePenaltySecondDerivCLM T p c hc s (c1CurveOfContDiff T γ hγ)
        (c1CurveOfContDiff T δγ hδγ) (c1CurveOfContDiff T φ hφ) =
      obstaclePenaltySecondDeriv T p c (fun i x ↦ fderiv ℝ (c i) x)
        (fun i x ↦ fderiv ℝ (fderiv ℝ (c i)) x) s γ δγ φ := by
  rw [obstaclePenaltySecondDerivCLM_apply, obstaclePenaltySecondDeriv_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  simp only [extUicc_of_mem _ ht, c1CurveVal_ofContDiff, c1CurveVel_ofContDiff]

/-- Back-transported first variation `W(γ) = Q^*_{γ ← γStar} f'(γ)` on
`TangentC1Curve T P γStar`. -/
noncomputable def obstacleTransportedDerivCLM (T p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (P : E → E →L[ℝ] E) (hP : ContDiff ℝ 1 P)
    (γStar : C1Curve T E) (γ : C1Curve T E) : StrongDual ℝ (TangentC1Curve T P γStar) :=
  let L : TangentC1Curve T P γStar →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦
        ∫ t in (0 : ℝ)..T, (⟪extUicc (c1CurveVel γ) t,
            fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
              (extUicc (c1CurveVal φ.1) t) +
            P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel φ.1) t)⟫_ℝ +
          p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
            fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
              (P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ.1) t)))
      map_add' := fun φ₁ φ₂ ↦ by
        rw [← intervalIntegral.integral_add
          (intervalIntegrable_transportedDeriv p c hc P hP γ φ₁.1)
          (intervalIntegrable_transportedDeriv p c hc P hP γ φ₂.1)]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [Submodule.coe_add, c1CurveVel_add, c1CurveVal_add, extUicc_add, map_add,
          inner_add_right, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun a φ ↦ by
        simp only [RingHom.id_apply, SetLike.val_smul, c1CurveVel_smul, c1CurveVal_smul,
          extUicc_smul, map_smul, smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [inner_add_right, inner_smul_right, mul_add, mul_left_comm a, Finset.mul_sum] }
  L.mkContinuousOfExistsBound <| by
    obtain ⟨MP, hMP0, hMP⟩ := exists_bound_uIcc_of_continuousOn
      (fun t ↦ P (extUicc (c1CurveVal γ) t))
      (hP.continuous.comp_continuousOn (continuousOn_extUicc (c1CurveVal γ)))
    obtain ⟨MDP, hMDP0, hMDP⟩ := exists_bound_uIcc_of_continuousOn
      (fun t ↦ fderiv ℝ P (extUicc (c1CurveVal γ) t))
      ((hP.continuous_fderiv one_ne_zero).comp_continuousOn (continuousOn_extUicc (c1CurveVal γ)))
    have hbd : ∀ i : Fin l, ∃ Mi ≥ 0, ∀ t ∈ Set.uIcc (0 : ℝ) T,
        ‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
          ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * MP ≤ Mi := fun i ↦ by
      obtain ⟨M, hM0, hM⟩ := exists_bound_uIcc_of_continuousOn (fun t ↦
          ‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
            ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * MP)
        (((((continuous_const.max continuous_id).comp (hc i).continuous).comp_continuousOn
          (continuousOn_extUicc (c1CurveVal γ))).norm.mul
          (((hc i).continuous_fderiv one_ne_zero).comp_continuousOn
            (continuousOn_extUicc (c1CurveVal γ))).norm).mul continuousOn_const)
      exact ⟨M, hM0, fun t ht ↦ by
        have hmt := hM t ht
        rwa [Real.norm_of_nonneg (by positivity)] at hmt⟩
    choose M hM0 hM using hbd
    let K : ℝ := ‖γ‖ * (MDP * ‖γ‖ + MP) + |p| * ∑ i : Fin l, M i
    refine ⟨K * |T|, fun φ ↦ ?_⟩
    have hK0 : 0 ≤ K :=
      add_nonneg (mul_nonneg (norm_nonneg γ) (add_nonneg (mul_nonneg hMDP0 (norm_nonneg γ)) hMP0))
        (mul_nonneg (abs_nonneg p) (Finset.sum_nonneg fun i _ ↦ hM0 i))
    have hC0 : 0 ≤ K * ‖φ‖ := mul_nonneg hK0 (norm_nonneg φ)
    calc ‖L φ‖ ≤ K * ‖φ‖ * |T| := by
          change |∫ t in (0 : ℝ)..T, _| ≤ K * ‖φ‖ * |T|
          refine norm_integral_le_of_nonneg_bound hC0 fun t ht ↦ by
            have hφv := norm_extUicc_val_le φ.1 ht
            have hφd := norm_extUicc_vel_le φ.1 ht
            have hγd := norm_extUicc_vel_le γ ht
            have h1 : |⟪extUicc (c1CurveVel γ) t,
                  fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
                    (extUicc (c1CurveVal φ.1) t) +
                  P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel φ.1) t)⟫_ℝ| ≤
                ‖γ‖ * (MDP * ‖γ‖ + MP) * ‖φ‖ := by
              refine (abs_real_inner_le_norm _ _).trans ?_
              have hDP : ‖fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
                    (extUicc (c1CurveVal φ.1) t)‖ ≤ MDP * ‖γ‖ * ‖φ‖ :=
                (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul (mul_le_mul (hMDP t ht)
                  hγd (norm_nonneg _) hMDP0) hφv (norm_nonneg _) (by positivity))
              have hP' : ‖P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel φ.1) t)‖ ≤ MP * ‖φ‖ :=
                (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hMP t ht) hφd
                  (norm_nonneg _) hMP0)
              calc _ ≤ ‖γ‖ * (MDP * ‖γ‖ * ‖φ‖ + MP * ‖φ‖) :=
                    mul_le_mul hγd ((norm_add_le _ _).trans (add_le_add hDP hP'))
                      (norm_nonneg _) (norm_nonneg _)
                _ = ‖γ‖ * (MDP * ‖γ‖ + MP) * ‖φ‖ := by ring
            have h2 : |p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
                  fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
                    (P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ.1) t))| ≤
                (|p| * ∑ i : Fin l, M i) * ‖φ‖ := by
              rw [abs_mul, mul_assoc]
              refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
                (abs_nonneg p)
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, ← Real.norm_eq_abs (posPart _),
                ← Real.norm_eq_abs (fderiv ℝ (c i) _ _)]
              have hPφ : ‖P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ.1) t)‖ ≤ MP * ‖φ‖ :=
                (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hMP t ht) hφv
                  (norm_nonneg _) hMP0)
              have hdi : ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
                    (P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ.1) t))‖ ≤
                  ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * MP * ‖φ‖ := by
                rw [mul_assoc]
                exact (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_left hPφ (norm_nonneg _))
              calc _ ≤ ‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
                    (‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * MP * ‖φ‖) :=
                    mul_le_mul_of_nonneg_left hdi (norm_nonneg _)
                _ = (‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
                      ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * MP) * ‖φ‖ := by ring
                _ ≤ M i * ‖φ‖ := mul_le_mul_of_nonneg_right (hM i t ht) (norm_nonneg _)
            exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by simp only [K]; ring))
      _ = K * |T| * ‖φ‖ := by ring

theorem obstacleTransportedDerivCLM_apply (T p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (P : E → E →L[ℝ] E) (hP : ContDiff ℝ 1 P)
    (γStar γ : C1Curve T E) (φ : TangentC1Curve T P γStar) :
    obstacleTransportedDerivCLM T p c hc P hP γStar γ φ =
      ∫ t in (0 : ℝ)..T, (⟪extUicc (c1CurveVel γ) t,
          fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
            (extUicc (c1CurveVal φ.1) t) +
          P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel φ.1) t)⟫_ℝ +
        p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
          fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
            (P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal φ.1) t))) := rfl

/-- At the base point `γStar`, `obstacleTransportedDerivCLM` equals `obstaclePenaltyDerivCLM` on
every tangent test curve `φ : TangentC1Curve T P γStar`. -/
theorem obstacleTransportedDerivCLM_self (T p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (P : E → E →L[ℝ] E) (hP : ContDiff ℝ 1 P)
    (γStar : C1Curve T E) (φ : TangentC1Curve T P γStar) :
    obstacleTransportedDerivCLM T p c hc P hP γStar γStar φ =
      obstaclePenaltyDerivCLM T p c hc γStar φ.1 := by
  by_cases hT : T = 0
  · subst hT; simp [obstacleTransportedDerivCLM_apply, obstaclePenaltyDerivCLM_apply]
  rw [obstacleTransportedDerivCLM_apply, obstaclePenaltyDerivCLM_apply]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  obtain ⟨h1, h2⟩ := tangentC1Curve_deriv_eq hT P hP γStar φ ht
  rw [h1, h2]

@[simp]
theorem obstacleTransportedDerivCLM_ofContDiff (T p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 1 (c i)) (P : E → E →L[ℝ] E) (hP : ContDiff ℝ 1 P)
    (γStar : C1Curve T E) {γ φ : ℝ → E} (hγ : ContDiff ℝ 1 γ) (hφ : ContDiff ℝ 1 φ)
    (htan : ∀ t : Set.uIcc (0 : ℝ) T, P (c1CurveVal γStar t) (φ t) = φ t) :
    obstacleTransportedDerivCLM T p c hc P hP γStar (c1CurveOfContDiff T γ hγ)
        (tangentC1CurveOfContDiff T P γStar φ hφ htan) =
      obstaclePenaltyDeriv T p c (fun i x ↦ fderiv ℝ (c i) x) γ (fun t ↦ P (γ t) (φ t)) := by
  rw [obstacleTransportedDerivCLM_apply, obstaclePenaltyDeriv_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hd : deriv (fun s ↦ P (γ s) (φ s)) t =
      fderiv ℝ P (γ t) (deriv γ t) (φ t) + P (γ t) (deriv φ t) :=
    (((hP.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable one_ne_zero t).hasDerivAt).clm_apply
      (hφ.differentiable one_ne_zero t).hasDerivAt).deriv
  simp only [val_tangentC1CurveOfContDiff, extUicc_of_mem _ ht, c1CurveVal_ofContDiff,
    c1CurveVel_ofContDiff, hd]

/-- Covariant Newton second derivative `Q^*_{W(γ)} ∘ W'(γ) ∈ L(C1Curve T E,
(TangentC1Curve T P γStar)^*)` for the obstacle problem on an embedded submanifold. -/
noncomputable def obstacleCovariantSecondDerivCLM (T p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 2 (c i)) (P : E → E →L[ℝ] E) (hP : ContDiff ℝ 2 P)
    (s : ℝ) (γStar : C1Curve T E) (γ : C1Curve T E) :
    C1Curve T E →L[ℝ] StrongDual ℝ (TangentC1Curve T P γStar) :=
  let incl : TangentC1Curve T P γStar →L[ℝ] C1Curve T E :=
    (tangentC1CurveSubmodule T P γStar).subtypeL
  let baseB : C1Curve T E →ₗ[ℝ] TangentC1Curve T P γStar →ₗ[ℝ] ℝ :=
    { toFun := fun δγ ↦ (obstaclePenaltySecondDerivCLM T p c hc s γ δγ).toLinearMap.comp
        incl.toLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let baseTerm : C1Curve T E →L[ℝ] StrongDual ℝ (TangentC1Curve T P γStar) :=
    baseB.mkContinuousOfExistsBound₂
      ⟨‖obstaclePenaltySecondDerivCLM T p c hc s γ‖ * ‖incl‖, fun δγ φ ↦ by
        have h1 : ‖baseB δγ φ‖ ≤ ‖obstaclePenaltySecondDerivCLM T p c hc s γ δγ‖ * ‖incl φ‖ :=
          ContinuousLinearMap.le_opNorm (obstaclePenaltySecondDerivCLM T p c hc s γ δγ) (incl φ)
        have h2 : ‖obstaclePenaltySecondDerivCLM T p c hc s γ δγ‖ ≤
            ‖obstaclePenaltySecondDerivCLM T p c hc s γ‖ * ‖δγ‖ :=
          ContinuousLinearMap.le_opNorm _ _
        have h3 : ‖incl φ‖ ≤ ‖incl‖ * ‖φ‖ := ContinuousLinearMap.le_opNorm _ _
        calc ‖baseB δγ φ‖
            ≤ (‖obstaclePenaltySecondDerivCLM T p c hc s γ‖ * ‖δγ‖) * (‖incl‖ * ‖φ‖) :=
              h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
          _ = (‖obstaclePenaltySecondDerivCLM T p c hc s γ‖ * ‖incl‖) * ‖δγ‖ * ‖φ‖ := by ring⟩
  let connB : C1Curve T E →ₗ[ℝ] TangentC1Curve T P γStar →ₗ[ℝ] ℝ :=
    { toFun := fun δγ ↦
        { toFun := fun φ ↦
            ∫ t in (0 : ℝ)..T, (⟪extUicc (c1CurveVel γ) t,
                fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
                  (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ.1) t) +
                fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel δγ) t)
                  (extUicc (c1CurveVal φ.1) t) +
                fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
                  (extUicc (c1CurveVel φ.1) t)⟫_ℝ +
              p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
                fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
                  (fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
                    (extUicc (c1CurveVal φ.1) t)))
          map_add' := fun φ₁ φ₂ ↦ by
            rw [← intervalIntegral.integral_add
              (intervalIntegrable_covariantConn p c (fun i ↦ (hc i).of_le one_le_two) P hP
                γ δγ φ₁.1)
              (intervalIntegrable_covariantConn p c (fun i ↦ (hc i).of_le one_le_two) P hP
                γ δγ φ₂.1)]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            simp only [Submodule.coe_add, c1CurveVel_add, c1CurveVal_add, extUicc_add, map_add,
              inner_add_right, mul_add, Finset.sum_add_distrib]
            ring
          map_smul' := fun a φ ↦ by
            simp only [RingHom.id_apply, SetLike.val_smul, c1CurveVel_smul, c1CurveVal_smul,
              extUicc_smul, map_smul, smul_eq_mul]
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun t _ ↦ ?_
            simp only [inner_add_right, inner_smul_right, mul_add, mul_left_comm a,
              Finset.mul_sum] }
      map_add' := fun δ₁ δ₂ ↦ by
        ext φ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← intervalIntegral.integral_add
          (intervalIntegrable_covariantConn p c (fun i ↦ (hc i).of_le one_le_two) P hP γ δ₁ φ.1)
          (intervalIntegrable_covariantConn p c (fun i ↦ (hc i).of_le one_le_two) P hP γ δ₂ φ.1)]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [c1CurveVel_add, c1CurveVal_add, extUicc_add, map_add, add_apply,
          inner_add_right, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun a δγ ↦ by
        ext φ
        simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        simp only [c1CurveVel_smul, c1CurveVal_smul, extUicc_smul, map_smul, smul_apply,
          smul_eq_mul, inner_add_right, inner_smul_right, mul_add, mul_left_comm a,
          Finset.mul_sum] }
  let connCLM : C1Curve T E →L[ℝ] StrongDual ℝ (TangentC1Curve T P γStar) :=
    connB.mkContinuousOfExistsBound₂ <| by
      obtain ⟨MDP, hMDP0, hMDP⟩ := exists_bound_uIcc_of_continuousOn
        (fun t ↦ fderiv ℝ P (extUicc (c1CurveVal γ) t))
        ((hP.continuous_fderiv (by simp)).comp_continuousOn (continuousOn_extUicc (c1CurveVal γ)))
      have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
      obtain ⟨MD2P, hMD2P0, hMD2P⟩ := exists_bound_uIcc_of_continuousOn
        (fun t ↦ fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t))
        ((hDP.continuous_fderiv one_ne_zero).comp_continuousOn
          (continuousOn_extUicc (c1CurveVal γ)))
      have hbd : ∀ i : Fin l, ∃ Mi ≥ 0, ∀ t ∈ Set.uIcc (0 : ℝ) T,
          ‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
            ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * MDP ≤ Mi := fun i ↦ by
        obtain ⟨M, hM0, hM⟩ := exists_bound_uIcc_of_continuousOn (fun t ↦
            ‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
              ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * MDP)
          (((((continuous_const.max continuous_id).comp (hc i).continuous).comp_continuousOn
            (continuousOn_extUicc (c1CurveVal γ))).norm.mul
            (((hc i).continuous_fderiv (by simp)).comp_continuousOn
              (continuousOn_extUicc (c1CurveVal γ))).norm).mul continuousOn_const)
        exact ⟨M, hM0, fun t ht ↦ by
        have hmt := hM t ht
        rwa [Real.norm_of_nonneg (by positivity)] at hmt⟩
      choose M hM0 hM using hbd
      let K : ℝ := ‖γ‖ * (MD2P * ‖γ‖ + 2 * MDP) + |p| * ∑ i : Fin l, M i
      refine ⟨K * |T|, fun δγ φ ↦ ?_⟩
      have hK0 : 0 ≤ K :=
        add_nonneg (mul_nonneg (norm_nonneg γ) (add_nonneg (mul_nonneg hMD2P0 (norm_nonneg γ))
          (mul_nonneg two_pos.le hMDP0))) (mul_nonneg (abs_nonneg p)
            (Finset.sum_nonneg fun i _ ↦ hM0 i))
      have hC0 : 0 ≤ K * ‖δγ‖ * ‖φ‖ :=
        mul_nonneg (mul_nonneg hK0 (norm_nonneg δγ)) (norm_nonneg φ)
      calc ‖connB δγ φ‖ ≤ K * ‖δγ‖ * ‖φ‖ * |T| := by
            change |∫ t in (0 : ℝ)..T, _| ≤ K * ‖δγ‖ * ‖φ‖ * |T|
            refine norm_integral_le_of_nonneg_bound hC0 fun t ht ↦ by
              have hγd := norm_extUicc_vel_le γ ht
              have hδv := norm_extUicc_val_le δγ ht
              have hδd := norm_extUicc_vel_le δγ ht
              have hφv := norm_extUicc_val_le φ.1 ht
              have hφd := norm_extUicc_vel_le φ.1 ht
              have hT1' : ‖fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t)
                    (extUicc (c1CurveVel γ) t) (extUicc (c1CurveVal δγ) t)
                    (extUicc (c1CurveVal φ.1) t)‖ ≤ MD2P * ‖γ‖ * ‖δγ‖ * ‖φ‖ := by
                refine (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul ?_ hφv (norm_nonneg _) (by positivity))
                exact (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul (mul_le_mul
                  (hMD2P t ht) hγd (norm_nonneg _) hMD2P0) hδv (norm_nonneg _) (by positivity))
              have hT2 : ‖fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel δγ) t)
                    (extUicc (c1CurveVal φ.1) t)‖ ≤ MDP * ‖δγ‖ * ‖φ‖ :=
                (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul (mul_le_mul (hMDP t ht)
                  hδd (norm_nonneg _) hMDP0) hφv (norm_nonneg _) (by positivity))
              have hT3 : ‖fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
                    (extUicc (c1CurveVel φ.1) t)‖ ≤ MDP * ‖δγ‖ * ‖φ‖ :=
                (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul (mul_le_mul (hMDP t ht)
                  hδv (norm_nonneg _) hMDP0) hφd (norm_nonneg _) (by positivity))
              have h1 : |⟪extUicc (c1CurveVel γ) t,
                    fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
                      (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ.1) t) +
                    fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel δγ) t)
                      (extUicc (c1CurveVal φ.1) t) +
                    fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
                      (extUicc (c1CurveVel φ.1) t)⟫_ℝ| ≤
                  ‖γ‖ * (MD2P * ‖γ‖ + 2 * MDP) * ‖δγ‖ * ‖φ‖ := by
                refine (abs_real_inner_le_norm _ _).trans ?_
                have hsum := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
                  (add_le_add hT1' hT2)) hT3)
                calc _ ≤ ‖γ‖ * (MD2P * ‖γ‖ * ‖δγ‖ * ‖φ‖ + MDP * ‖δγ‖ * ‖φ‖ +
                      MDP * ‖δγ‖ * ‖φ‖) :=
                      mul_le_mul hγd hsum (norm_nonneg _) (norm_nonneg _)
                  _ = ‖γ‖ * (MD2P * ‖γ‖ + 2 * MDP) * ‖δγ‖ * ‖φ‖ := by ring
              have h2 : |p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
                    fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
                      (fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
                        (extUicc (c1CurveVal φ.1) t))| ≤
                  (|p| * ∑ i : Fin l, M i) * ‖δγ‖ * ‖φ‖ := by
                rw [abs_mul, mul_assoc (|p|), mul_assoc (|p|)]
                refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
                  (abs_nonneg p)
                rw [Finset.sum_mul, Finset.sum_mul]
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [abs_mul, ← Real.norm_eq_abs (posPart _),
                  ← Real.norm_eq_abs (fderiv ℝ (c i) _ _)]
                have hPφ : ‖fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
                      (extUicc (c1CurveVal φ.1) t)‖ ≤ MDP * ‖δγ‖ * ‖φ‖ :=
                  (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul (mul_le_mul (hMDP t ht)
                    hδv (norm_nonneg _) hMDP0) hφv (norm_nonneg _) (by positivity))
                have hdi : ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
                      (fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
                        (extUicc (c1CurveVal φ.1) t))‖ ≤
                    ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * MDP * ‖δγ‖ * ‖φ‖ := by
                  rw [mul_assoc _ MDP, mul_assoc _ (MDP * ‖δγ‖) ‖φ‖]
                  exact (ContinuousLinearMap.le_opNorm _ _).trans
                    (mul_le_mul_of_nonneg_left hPφ (norm_nonneg _))
                calc _ ≤ ‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
                      (‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * MDP * ‖δγ‖ * ‖φ‖) :=
                      mul_le_mul_of_nonneg_left hdi (norm_nonneg _)
                  _ = (‖posPart (c i (extUicc (c1CurveVal γ) t))‖ *
                        ‖fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)‖ * MDP) * ‖δγ‖ * ‖φ‖ := by ring
                  _ ≤ M i * ‖δγ‖ * ‖φ‖ :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM i t ht)
                        (norm_nonneg _)) (norm_nonneg _)
              exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by simp only [K]; ring))
        _ = K * |T| * ‖δγ‖ * ‖φ‖ := by ring
  baseTerm + connCLM

theorem obstacleCovariantSecondDerivCLM_apply (T p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 2 (c i)) (P : E → E →L[ℝ] E) (hP : ContDiff ℝ 2 P)
    (s : ℝ) (γStar γ δγ : C1Curve T E) (φ : TangentC1Curve T P γStar) :
    obstacleCovariantSecondDerivCLM T p c hc P hP s γStar γ δγ φ =
      obstaclePenaltySecondDerivCLM T p c hc s γ δγ φ.1 +
        ∫ t in (0 : ℝ)..T, (⟪extUicc (c1CurveVel γ) t,
            fderiv ℝ (fderiv ℝ P) (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel γ) t)
              (extUicc (c1CurveVal δγ) t) (extUicc (c1CurveVal φ.1) t) +
            fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVel δγ) t)
              (extUicc (c1CurveVal φ.1) t) +
            fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
              (extUicc (c1CurveVel φ.1) t)⟫_ℝ +
          p * ∑ i : Fin l, posPart (c i (extUicc (c1CurveVal γ) t)) *
            fderiv ℝ (c i) (extUicc (c1CurveVal γ) t)
              (fderiv ℝ P (extUicc (c1CurveVal γ) t) (extUicc (c1CurveVal δγ) t)
                (extUicc (c1CurveVal φ.1) t))) := rfl

@[simp]
theorem obstacleCovariantSecondDerivCLM_ofContDiff (T p : ℝ) {l : ℕ} (c : Fin l → E → ℝ)
    (hc : ∀ i, ContDiff ℝ 2 (c i)) (P : E → E →L[ℝ] E) (hP : ContDiff ℝ 2 P)
    (s : ℝ) (γStar : C1Curve T E) {γ δγ φ : ℝ → E}
    (hγ : ContDiff ℝ 1 γ) (hδγ : ContDiff ℝ 1 δγ) (hφ : ContDiff ℝ 1 φ)
    (htan : ∀ t : Set.uIcc (0 : ℝ) T, P (c1CurveVal γStar t) (φ t) = φ t) :
    obstacleCovariantSecondDerivCLM T p c hc P hP s γStar (c1CurveOfContDiff T γ hγ)
        (c1CurveOfContDiff T δγ hδγ) (tangentC1CurveOfContDiff T P γStar φ hφ htan) =
      obstacleCovariantSecondDeriv T p c (fun i x ↦ fderiv ℝ (c i) x)
        (fun i x ↦ fderiv ℝ (fderiv ℝ (c i)) x) (fderiv ℝ P) s γ δγ φ := by
  rw [obstacleCovariantSecondDerivCLM_apply, obstacleCovariantSecondDeriv_def]
  change obstaclePenaltySecondDerivCLM T p c hc s (c1CurveOfContDiff T γ hγ)
      (c1CurveOfContDiff T δγ hδγ) (c1CurveOfContDiff T φ hφ) + _ = _
  rw [obstaclePenaltySecondDerivCLM_ofContDiff, obstaclePenaltyDeriv_def]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  have hd1 : HasDerivAt (fun τ ↦ fderiv ℝ P (γ τ))
      (fderiv ℝ (fderiv ℝ P) (γ t) (deriv γ t)) t :=
    (hDP.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable one_ne_zero t).hasDerivAt
  have hd2 : HasDerivAt (fun τ ↦ fderiv ℝ P (γ τ) (δγ τ))
      (fderiv ℝ (fderiv ℝ P) (γ t) (deriv γ t) (δγ t) + fderiv ℝ P (γ t) (deriv δγ t)) t :=
    hd1.clm_apply (hδγ.differentiable one_ne_zero t).hasDerivAt
  have hd3 : deriv (fun τ ↦ fderiv ℝ P (γ τ) (δγ τ) (φ τ)) t =
      (fderiv ℝ (fderiv ℝ P) (γ t) (deriv γ t) (δγ t) + fderiv ℝ P (γ t) (deriv δγ t)) (φ t) +
        fderiv ℝ P (γ t) (δγ t) (deriv φ t) :=
    (hd2.clm_apply (hφ.differentiable one_ne_zero t).hasDerivAt).deriv
  simp only [val_tangentC1CurveOfContDiff, extUicc_of_mem _ ht, c1CurveVal_ofContDiff,
    c1CurveVel_ofContDiff, hd3, add_apply, add_assoc]

end ObstacleOperators

end Papers.arxiv_2507_13836

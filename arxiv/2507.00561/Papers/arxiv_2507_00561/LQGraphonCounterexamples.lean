module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00561.LQGraphon

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

/-!
# Unconditional Linear-Quadratic Graphon Corollaries and Unattained-Amplification Counterexample

Complements `Papers.«arxiv-2507.00561».LQGraphon` for Sections 4.2 and 7 of Neuman and Tuschmann,
*Stochastic Graphon Games with Interventions* (`arXiv:2507.00561`), under standard Lean axioms:

1. Unconditional corollaries of Theorem 4.11 and Corollary 4.13 (`0 ≤ β` and `w_tilde < -1 / 2`).
2. The Brownian-covariance graphon `minGraphon` (`W(x, y) = min x y`) and counterexample
   `counterexample_literal_thm_lq_graphon_unattained` (`β = -1`, `w = 1 / 2`) showing that without
   `HasAttainedMaxAmplification`, no multiplier and no optimal intervention exist.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00561

open MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits TauCeti.unitInterval
open InnerProductSpace Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace unitInterval

/-! ### 1. Unconditional corollaries of Theorem 4.11 and Corollary 4.13 -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Unconditional version of `thm_lq_graphon` when `0 ≤ β`. -/
theorem thm_lq_graphon_of_nonneg_beta (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ) (W : GraphonSpace)
    (θ : ActionProfileSpace ℱ P T) (C_B w_tilde : ℝ)
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ) (hCB : 0 < C_B)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hExt : AssumptionExternalityGraphon β Pext W θ C_B w_tilde) (hβ : 0 ≤ β)
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ) :
    let w := w_tilde + 1 / 2
    ∃ (θBar : ActionProfileSpace ℱ P T) (μ : ℝ),
      IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θBar ∧
      (∀ θ', IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θ' → θ' = θBar) ∧
      (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), w * graphonAmplification β lam < μ) ∧
      lqGraphonBudgetFn β w W θ μ = C_B ∧
      (∀ μ' : ℝ,
        (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), w * graphonAmplification β lam < μ') →
        lqGraphonBudgetFn β w W θ μ' = C_B → μ' = μ) ∧
      (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), ∀ j : GraphonEigenIndex W lam,
        graphonModeCoeff θBar
            (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) =
          (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)) •
            graphonModeCoeff θ
              (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval))) ∧
      (∀ᵐ p ∂progDomainMeasure ℱ P T,
        ∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), ∀ j : GraphonEigenIndex W lam,
          cosineSimilarity (evalGraphonAction W θBar p)
              (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) =
            (‖evalGraphonAction W θ p‖ / ‖evalGraphonAction W θBar p‖) *
              cosineSimilarity (evalGraphonAction W θ p)
                (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) *
              (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam))) :=
  thm_lq_graphon ℱ P T β Pext W θ C_B w_tilde hpos hCB hSpec hExt
    (hasAttainedMaxAmplification_of_nonneg_beta hSpec hβ) hNonzero

/-- Unconditional version of `thm_lq_graphon` when `w_tilde < -1 / 2` (`w < 0`), where
`HasAttainedMaxAmplification` holds automatically. -/
theorem thm_lq_graphon_of_neg_w (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ) (W : GraphonSpace)
    (θ : ActionProfileSpace ℱ P T) (C_B w_tilde : ℝ)
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ) (hCB : 0 < C_B)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hExt : AssumptionExternalityGraphon β Pext W θ C_B w_tilde) (hw : w_tilde < -(1 / 2 : ℝ))
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ) :
    let w := w_tilde + 1 / 2
    ∃ (θBar : ActionProfileSpace ℱ P T) (μ : ℝ),
      IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θBar ∧
      (∀ θ', IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θ' → θ' = θBar) ∧
      (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), w * graphonAmplification β lam < μ) ∧
      lqGraphonBudgetFn β w W θ μ = C_B ∧
      (∀ μ' : ℝ,
        (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), w * graphonAmplification β lam < μ') →
        lqGraphonBudgetFn β w W θ μ' = C_B → μ' = μ) ∧
      (∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), ∀ j : GraphonEigenIndex W lam,
        graphonModeCoeff θBar
            (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) =
          (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam)) •
            graphonModeCoeff θ
              (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval))) ∧
      (∀ᵐ p ∂progDomainMeasure ℱ P T,
        ∀ lam ∈ spectrum ℝ (graphonOp W.toSymmKernel), ∀ j : GraphonEigenIndex W lam,
          cosineSimilarity (evalGraphonAction W θBar p)
              (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) =
            (‖evalGraphonAction W θ p‖ / ‖evalGraphonAction W θBar p‖) *
              cosineSimilarity (evalGraphonAction W θ p)
                (graphonEigenBasis W lam j : Lp ℝ 2 (volume : Measure unitInterval)) *
              (w * graphonAmplification β lam / (μ - w * graphonAmplification β lam))) :=
  thm_lq_graphon ℱ P T β Pext W θ C_B w_tilde hpos hCB hSpec hExt
    (hasAttainedMaxAmplification_of_neg hSpec (by linarith)) hNonzero

/-- Unconditional version of `corollary_similarity_ratio_graphon` for `0 < β`. -/
theorem corollary_similarity_ratio_graphon_of_nonneg_beta (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ) (W : GraphonSpace)
    (θ : ActionProfileSpace ℱ P T) (C_B w_tilde : ℝ)
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ) (hCB : 0 < C_B)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hExt : AssumptionExternalityGraphon β Pext W θ C_B w_tilde) (hβ : 0 < β)
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ) :
    ∃ θBar : ActionProfileSpace ℱ P T,
      IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θBar ∧
      (∀ θ', IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θ' → θ' = θBar) ∧
      (∀ᵐ p ∂progDomainMeasure ℱ P T,
        ∀ lam₁ ∈ spectrum ℝ (graphonOp W.toSymmKernel),
        ∀ lam₂ ∈ spectrum ℝ (graphonOp W.toSymmKernel), lam₁ < lam₂ →
          ∀ (j₁ : GraphonEigenIndex W lam₁) (j₂ : GraphonEigenIndex W lam₂),
            |similarityRatio (evalGraphonAction W θBar p) (evalGraphonAction W θ p)
                (graphonEigenBasis W lam₁ j₁ : Lp ℝ 2 (volume : Measure unitInterval))| <
            |similarityRatio (evalGraphonAction W θBar p) (evalGraphonAction W θ p)
                (graphonEigenBasis W lam₂ j₂ : Lp ℝ 2 (volume : Measure unitInterval))|) := by
  obtain ⟨θBar, hopt, huniq, hpos_branch, _⟩ :=
    corollary_similarity_ratio_graphon ℱ P T β Pext W θ C_B w_tilde hpos hCB hSpec hExt
      (hasAttainedMaxAmplification_of_nonneg_beta hSpec hβ.le) hNonzero
  exact ⟨θBar, hopt, huniq, hpos_branch hβ⟩

/-- Unconditional version of `corollary_similarity_ratio_graphon` when `w_tilde < -1 / 2`. -/
theorem corollary_similarity_ratio_graphon_of_neg_w (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (T : ℝ≥0) (β : ℝ) (Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ) (W : GraphonSpace)
    (θ : ActionProfileSpace ℱ P T) (C_B w_tilde : ℝ)
    (hpos : 0 < progDomainMeasure ℱ P T Set.univ) (hCB : 0 < C_B)
    (hSpec : AssumptionSpectralRadiusGraphon β W)
    (hExt : AssumptionExternalityGraphon β Pext W θ C_B w_tilde) (hw : w_tilde < -(1 / 2 : ℝ))
    (hNonzero : AssumptionGraphonNonzeroProj ℱ P T W θ) :
    ∃ θBar : ActionProfileSpace ℱ P T,
      IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θBar ∧
      (∀ θ', IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility β Pext) θ W.toSymmKernel
        C_B θ' → θ' = θBar) ∧
      (0 < β → ∀ᵐ p ∂progDomainMeasure ℱ P T,
        ∀ lam₁ ∈ spectrum ℝ (graphonOp W.toSymmKernel),
        ∀ lam₂ ∈ spectrum ℝ (graphonOp W.toSymmKernel), lam₁ < lam₂ →
          ∀ (j₁ : GraphonEigenIndex W lam₁) (j₂ : GraphonEigenIndex W lam₂),
            |similarityRatio (evalGraphonAction W θBar p) (evalGraphonAction W θ p)
                (graphonEigenBasis W lam₁ j₁ : Lp ℝ 2 (volume : Measure unitInterval))| <
            |similarityRatio (evalGraphonAction W θBar p) (evalGraphonAction W θ p)
                (graphonEigenBasis W lam₂ j₂ : Lp ℝ 2 (volume : Measure unitInterval))|) ∧
      (β < 0 → ∀ᵐ p ∂progDomainMeasure ℱ P T,
        ∀ lam₁ ∈ spectrum ℝ (graphonOp W.toSymmKernel),
        ∀ lam₂ ∈ spectrum ℝ (graphonOp W.toSymmKernel), lam₁ < lam₂ →
          ∀ (j₁ : GraphonEigenIndex W lam₁) (j₂ : GraphonEigenIndex W lam₂),
            |similarityRatio (evalGraphonAction W θBar p) (evalGraphonAction W θ p)
                (graphonEigenBasis W lam₂ j₂ : Lp ℝ 2 (volume : Measure unitInterval))| <
            |similarityRatio (evalGraphonAction W θBar p) (evalGraphonAction W θ p)
                (graphonEigenBasis W lam₁ j₁ : Lp ℝ 2 (volume : Measure unitInterval))|) :=
  corollary_similarity_ratio_graphon ℱ P T β Pext W θ C_B w_tilde hpos hCB hSpec hExt
    (hasAttainedMaxAmplification_of_neg hSpec (by linarith)) hNonzero

/-! ### 2. The Brownian-covariance graphon `minGraphon` and its spectral properties -/

private abbrev L2I := Lp ℝ 2 (volume : Measure unitInterval)
private abbrev L2H (H : Type*) [NormedAddCommGroup H] := Lp H 2 (volume : Measure unitInterval)
private abbrev TotalEigenIdx (W : GraphonSpace) : Type := Σ lam : ℝ, GraphonEigenIndex W lam
private abbrev specW (W : GraphonSpace) : Set ℝ := spectrum ℝ (graphonOp W.toSymmKernel)
private def totalEigenFun (W : GraphonSpace) (p : TotalEigenIdx W) : L2I :=
  (graphonEigenBasis W p.1 p.2 : L2I)

/-- The Brownian-covariance graphon $W(x, y) = \min(x, y)$ on $[0, 1]^2$, whose integral operator
is positive definite and injective on $L^2([0, 1], \mathbb{R})$ with $0$ in its spectrum. -/
def minGraphon : GraphonSpace where
  toSymmKernel :=
    { toFun x y := min (x : ℝ) (y : ℝ)
      symm' x y := min_comm (x : ℝ) (y : ℝ)
      meas' := ((continuous_subtype_val.comp continuous_fst).min
        (continuous_subtype_val.comp continuous_snd)).measurable
      bdd' := ⟨1, fun x y ↦ by
        rw [abs_of_nonneg (le_min x.2.1 y.2.1)]; exact min_le_of_left_le x.2.2⟩ }
  mem01' x y := ⟨le_min x.2.1 y.2.1, min_le_of_left_le x.2.2⟩

/-- Underlying-function formula for `minGraphon`. -/
theorem minGraphon_def : ⇑minGraphon = fun x y : unitInterval ↦ min (x : ℝ) (y : ℝ) := by rfl

/-- Pointwise evaluation formula for `minGraphon`. -/
@[simp]
theorem minGraphon_apply (x y : unitInterval) : minGraphon x y = min (x : ℝ) (y : ℝ) := by rfl

private theorem vol_eq_image {s : Set unitInterval} (hs : MeasurableSet s) :
    (volume : Measure unitInterval) s = (volume : Measure ℝ) (Subtype.val '' s) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ ht ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr ht) _ hs

private theorem vol_singleton (t : unitInterval) :
    (volume : Measure unitInterval) ({t} : Set unitInterval) = 0 := by
  rw [vol_eq_image (measurableSet_singleton t), Set.image_singleton, Real.volume_singleton]

private theorem inner_minGraphon_eq_integral_sq (f : L2I) :
    ⟪graphonOp minGraphon.toSymmKernel f, f⟫_ℝ = ∫ t : unitInterval,
      (∫ x : unitInterval, (if (t : ℝ) ≤ (x : ℝ) then f x else 0) ∂volume) ^ 2 ∂volume := by
  let ind : unitInterval → unitInterval → ℝ := fun t x ↦ if (t : ℝ) ≤ (x : ℝ) then 1 else 0
  have hmin : ∀ x y : unitInterval,
      min (x : ℝ) (y : ℝ) = ∫ t : unitInterval, ind t x * ind t y ∂volume := fun x y ↦ by
    have hfun : (fun t : unitInterval ↦ ind t x * ind t y) =
        (Set.Iic (min x y)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t; dsimp only [ind]; by_cases h : t ≤ min x y
      · simp [le_trans h (min_le_left x y), le_trans h (min_le_right x y)]
      · rw [Set.indicator_of_notMem h]; by_cases hx : (t : ℝ) ≤ (x : ℝ)
        · simp [hx, show ¬ (t : ℝ) ≤ (y : ℝ) from fun hy ↦ h (le_min hx hy)]
        · simp [hx]
    have hvol : (volume : Measure unitInterval) (Set.Iic (min x y)) =
        ENNReal.ofReal ((min x y : unitInterval) : ℝ) := by
      rw [vol_eq_image measurableSet_Iic, show (Subtype.val : unitInterval → ℝ) ''
          Set.Iic (min x y) = Set.Icc (0 : ℝ) (min x y : unitInterval) by
        ext r; exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨t.2.1, ht⟩,
          fun ⟨h0, ha⟩ ↦ ⟨⟨r, h0, ha.trans (min x y).2.2⟩, ha, rfl⟩⟩, Real.volume_Icc, sub_zero]
    rw [hfun, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one,
      Measure.real, hvol, ENNReal.toReal_ofReal (min x y).2.1]; rfl
  have hind_m : Measurable (Function.uncurry ind) := measurable_const.ite (isClosed_le
    (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)).measurableSet measurable_const
  have htriple : Integrable (fun q : (unitInterval × unitInterval) × unitInterval ↦
      (ind q.2 q.1.1 * f q.1.1) * (ind q.2 q.1.2 * f q.1.2))
      ((volume.prod volume).prod volume) := by
    have hf_int := (Lp.memLp f).integrable one_le_two
    refine ((hf_int.mul_prod hf_int).abs.comp_fst (volume : Measure unitInterval)).mono' ?_
      (.of_forall fun q ↦ ?_)
    · exact ((hind_m.comp (measurable_snd.prodMk
          (measurable_fst.comp measurable_fst))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f).comp_fst.comp_fst).mul
        ((hind_m.comp (measurable_snd.prodMk
          (measurable_snd.comp measurable_fst))).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f).comp_snd.comp_fst)
    have hb : ∀ t x : unitInterval, |ind t x| ≤ 1 := fun _ _ ↦ by
      dsimp only [ind]; split_ifs <;> norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul]
    simpa [one_mul] using mul_le_mul (mul_le_mul_of_nonneg_right (hb q.2 q.1.1) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hb q.2 q.1.2) (abs_nonneg _)) (by positivity) (by positivity)
  rw [graphonOp_def, inner_kernelIntegralCLM_eq_prod]
  refine (integral_congr_ae (.of_forall fun p ↦ by
    change min (p.1 : ℝ) (p.2 : ℝ) * f p.2 * f p.1 = ∫ t : unitInterval,
      (ind t p.1 * f p.1) * (ind t p.2 * f p.2) ∂volume
    rw [hmin p.1 p.2, mul_assoc, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring))).trans ?_
  rw [integral_integral_swap htriple]
  exact integral_congr_ae (.of_forall fun t ↦ by
    dsimp only; rw [integral_prod_mul (fun x ↦ ind t x * f x) (fun y ↦ ind t y * f y), sq,
      show (fun x : unitInterval ↦ ind t x * f x) = fun x : unitInterval ↦
        if (t : ℝ) ≤ (x : ℝ) then f x else 0 by ext x; dsimp only [ind]; split_ifs <;> simp])

private theorem continuous_tailIntegral (f : L2I) :
    Continuous (fun t : unitInterval ↦
      ∫ x : unitInterval, (if (t : ℝ) ≤ (x : ℝ) then f x else 0) ∂volume) := by
  rw [continuous_iff_continuousAt]; intro t
  refine tendsto_integral_filter_of_dominated_convergence (fun x : unitInterval ↦ ‖f x‖)
    (.of_forall fun s ↦ by
      rw [show (fun x : unitInterval ↦ if (s : ℝ) ≤ (x : ℝ) then f x else 0) =
          (Set.Ici s).indicator f by ext x; by_cases h : s ≤ x <;> simp [Set.indicator, h]]
      exact (Lp.aestronglyMeasurable f).indicator measurableSet_Ici)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ by split_ifs <;> simp)
    ((Lp.memLp f).integrable one_le_two).norm ?_
  have hne : ∀ᵐ x : unitInterval ∂volume, x ≠ t := by
    rw [ae_iff, show {x : unitInterval | ¬ x ≠ t} = {t} by ext x; simp]; exact vol_singleton t
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact tendsto_const_nhds.congr' (by
      filter_upwards [Ioi_mem_nhds hlt] with _ hs; simp [not_le.mpr hlt, not_le.mpr hs])
  · exact tendsto_const_nhds.congr' (by
      filter_upwards [Iio_mem_nhds hgt] with _ hs; simp [le_of_lt hgt, le_of_lt hs])

private theorem eq_zero_of_forall_tailIntegral_eq_zero (f : L2I)
    (h0 : ∀ t : unitInterval,
      ∫ x : unitInterval, (if (t : ℝ) ≤ (x : ℝ) then f x else 0) ∂volume = 0) : f = 0 := by
  let g : unitInterval → ℝ := (Lp.aestronglyMeasurable f).mk f
  have hg_m : Measurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hg_ae : (f : unitInterval → ℝ) =ᵐ[volume] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_int : Integrable g volume := ((Lp.memLp f).integrable one_le_two).congr hg_ae
  have htail : ∀ c' : unitInterval, ∫ x in Set.Ici c', g x ∂volume = 0 := fun c' ↦ by
    rw [← integral_indicator measurableSet_Ici]
    refine (integral_congr_ae (hg_ae.mono fun x hx ↦ ?_)).trans (h0 c')
    by_cases h : c' ≤ x <;> simp [Set.indicator, h, hx]
  have hg_Ioi : ∀ c : ℝ,
      ∫ x in (Subtype.val ⁻¹' Set.Ioi c : Set unitInterval), g x ∂volume = 0 := fun c ↦ by
    by_cases hc0 : c < 0
    · rw [show (Subtype.val ⁻¹' Set.Ioi c : Set unitInterval) = Set.Ici 0 by
        ext x; exact ⟨fun _ ↦ x.2.1, fun _ ↦ hc0.trans_le x.2.1⟩]; exact htail 0
    · by_cases hc1 : 1 ≤ c
      · rw [show (Subtype.val ⁻¹' Set.Ioi c : Set unitInterval) = ∅ by
          ext x; exact ⟨fun h ↦ not_lt_of_ge (x.2.2.trans hc1) h, False.elim⟩, setIntegral_empty]
      · let c' : unitInterval := ⟨c, not_lt.mp hc0, le_of_not_ge hc1⟩
        rw [setIntegral_congr_set (ae_eq_set.mpr
          ⟨by rw [Set.sdiff_eq_empty.mpr (show _ ⊆ Set.Ici c' from fun _ hx ↦ le_of_lt hx),
            measure_empty],
           by rw [show (Set.Ici c' : Set unitInterval) \ (Subtype.val ⁻¹' Set.Ioi c) = {c'} by
             ext x; exact ⟨fun ⟨h1, h2⟩ ↦ Subtype.ext (le_antisymm (not_lt.mp h2) h1),
               fun h ↦ ⟨le_of_eq (congrArg Subtype.val h.symm),
                 not_lt_of_ge (le_of_eq (congrArg Subtype.val h))⟩⟩, vol_singleton]⟩)]
        exact htail c'
  let gp := fun x ↦ max (g x) 0; let gm := fun x ↦ max (-g x) 0
  have hgp : Integrable gp volume := hg_int.pos_part
  have hgm : Integrable gm volume := hg_int.neg.pos_part
  let νp : Measure unitInterval := volume.withDensity (fun x ↦ ENNReal.ofReal (gp x))
  let νm : Measure unitInterval := volume.withDensity (fun x ↦ ENNReal.ofReal (gm x))
  have hfin : ∀ {h : unitInterval → ℝ}, Integrable (fun x ↦ max (h x) 0) volume →
      IsFiniteMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (max (h x) 0))) := fun hi ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_congr fun _ ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (le_max_right _ _)]).trans_lt hi.hasFiniteIntegral⟩
  have : IsFiniteMeasure νp := hfin hgp; have : IsFiniteMeasure νm := hfin hgm
  have hmap_eq : νp.map (Subtype.val : unitInterval → ℝ) = νm.map Subtype.val := by
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    have hm : MeasurableSet (Subtype.val ⁻¹' Set.Ioc a b : Set unitInterval) :=
      measurableSet_Ioc.preimage measurable_subtype_coe
    have hIoc : ∫ x in (Subtype.val ⁻¹' Set.Ioc a b : Set unitInterval), g x ∂volume = 0 := by
      have hu : (Subtype.val ⁻¹' Set.Ioi a : Set unitInterval) =
          (Subtype.val ⁻¹' Set.Ioc a b) ∪ (Subtype.val ⁻¹' Set.Ioi b) := by
        ext x; exact ⟨fun h ↦ (le_or_gt (x : ℝ) b).imp (fun h1 ↦ ⟨h, h1⟩) id,
          fun h ↦ h.elim And.left (lt_of_le_of_lt hab.le)⟩
      have hadd := setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Subtype.val ⁻¹'
          Set.Ioc a b) (h2 : _ ∈ Subtype.val ⁻¹' Set.Ioi b) ↦ not_lt_of_ge h1.2 h2)
        (measurableSet_Ioi.preimage measurable_subtype_coe) hg_int.integrableOn hg_int.integrableOn
      rw [← hu, hg_Ioi a, hg_Ioi b, add_zero] at hadd; exact hadd.symm
    have hnn : ∀ {h : unitInterval → ℝ}, 0 ≤ᵐ[volume.restrict (Subtype.val ⁻¹' Set.Ioc a b)]
        fun x ↦ max (h x) 0 := .of_forall fun _ ↦ le_max_right _ _
    simp only [Measure.map_apply measurable_subtype_coe measurableSet_Ioc, νp, νm,
      withDensity_apply _ hm]
    rw [← ofReal_integral_eq_lintegral_ofReal hgp.integrableOn hnn,
      ← ofReal_integral_eq_lintegral_ofReal hgm.integrableOn hnn]; congr 1
    have hsub : ∫ x in (Subtype.val ⁻¹' Set.Ioc a b : Set unitInterval), (gp x - gm x) ∂volume =
        ∫ x in (Subtype.val ⁻¹' Set.Ioc a b : Set unitInterval), g x ∂volume :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only [gp, gm]; rcases le_total (g x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring)
    rw [integral_sub hgp.integrableOn hgm.integrableOn] at hsub; linarith
  have hν_eq : νp = νm := Measure.ext fun s hs ↦ by
    have himg := (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs
    simpa only [Measure.map_apply measurable_subtype_coe himg,
      Set.preimage_image_eq s Subtype.val_injective] using
      congrArg (fun m : Measure ℝ ↦ m (Subtype.val '' s)) hmap_eq
  have hae_le : ∀ {F : unitInterval → ℝ} (hF : Measurable F),
      volume.withDensity (fun r ↦ ENNReal.ofReal (max (F r) 0)) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (max (-F r) 0)) →
      ∀ᵐ r ∂(volume : Measure unitInterval), F r ≤ 0 := fun {F} hF heq ↦ by
    have hset : MeasurableSet {r | 0 < F r} := measurableSet_lt measurable_const hF
    have h0m : (volume : Measure unitInterval).withDensity
        (fun r ↦ ENNReal.ofReal (max (-F r) 0)) {r | 0 < F r} = 0 :=
      (withDensity_apply _ hset).trans <| (lintegral_congr_ae ((ae_restrict_mem hset).mono fun _
        hr ↦ by simp [max_eq_right (neg_nonpos.mpr (show 0 < F _ from hr).le)])).trans
        lintegral_zero
    have hae := (ae_restrict_iff' hset).mp <|
      (lintegral_eq_zero_iff (hF.max measurable_const).ennreal_ofReal).mp
        (by rw [← withDensity_apply _ hset, heq, h0m])
    filter_upwards [hae] with r hr; by_contra hlt
    linarith [le_max_left (F r) 0, ENNReal.ofReal_eq_zero.mp (hr (not_le.mp hlt)), not_le.mp hlt]
  refine Lp.ext ?_
  filter_upwards [hg_ae, hae_le hg_m hν_eq,
    hae_le hg_m.neg (by simpa [νp, νm, gp, gm] using hν_eq.symm),
    Lp.coeFn_zero ℝ 2 (volume : Measure unitInterval)] with x h1 h2 h3 h4
  rw [Pi.neg_apply] at h3; rw [h1, h4, Pi.zero_apply]; linarith

private theorem eigenvalue_minGraphon_pos {lam : ℝ}
    (hne : graphonEigenspace minGraphon lam ≠ ⊥) : 0 < lam := by
  obtain ⟨f, hf_mem, hf_ne⟩ : ∃ f ∈ graphonEigenspace minGraphon lam, f ≠ 0 := by
    by_contra h; push Not at h; exact hne ((Submodule.eq_bot_iff _).mpr h)
  have hf_eq := (mem_graphonEigenspace_iff minGraphon lam f).mp hf_mem
  have hnn : 0 ≤ lam * ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← hf_eq,
      inner_minGraphon_eq_integral_sq f]; exact integral_nonneg fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne (nonneg_of_mul_nonneg_left hnn (sq_pos_of_pos (norm_pos_iff.mpr hf_ne)))
    fun h0 ↦ hf_ne (eq_zero_of_forall_tailIntegral_eq_zero f fun t ↦ ?_)
  let g := fun s : unitInterval ↦ ∫ x : unitInterval, (if (s : ℝ) ≤ (x : ℝ) then f x else 0) ∂volume
  have hg := continuous_tailIntegral f
  have hae : g =ᵐ[volume] 0 := ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    ((hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
    (by rw [← inner_minGraphon_eq_integral_sq f, hf_eq, ← h0, zero_smul, inner_zero_left])).mono
    fun _ ht ↦ sq_eq_zero_iff.mp ht
  by_contra hgt
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne_fun hg continuous_const) t hgt
  let a := max (0 : ℝ) ((t : ℝ) - δ / 2); let b := min (1 : ℝ) ((t : ℝ) + δ / 2)
  have hab : a < b := by
    have := t.2.1; have := t.2.2
    simp only [a, b, lt_min_iff, max_lt_iff]; constructor <;> constructor <;> linarith
  have hS_sub : (Subtype.val ⁻¹' Set.Icc a b : Set unitInterval) ⊆ {s | g s ≠ 0} := fun s hs ↦
    hball <| by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right (0 : ℝ) ((t : ℝ) - δ / 2),
        min_le_right (1 : ℝ) ((t : ℝ) + δ / 2), hs.1, hs.2]
  have hS_pos : 0 < (volume : Measure unitInterval) (Subtype.val ⁻¹' Set.Icc a b) := by
    rw [vol_eq_image (measurableSet_Icc.preimage measurable_subtype_coe),
      show (Subtype.val : unitInterval → ℝ) '' (Subtype.val ⁻¹' Set.Icc a b) = Set.Icc a b by
        ext r; exact ⟨fun ⟨_, h, e⟩ ↦ e ▸ h, fun ⟨h1, h2⟩ ↦
          ⟨⟨r, (le_max_left _ _).trans h1, h2.trans (min_le_left _ _)⟩, ⟨h1, h2⟩, rfl⟩⟩,
      Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact hS_pos.ne' (le_antisymm ((measure_mono hS_sub).trans (ae_iff.mp (hae.mono fun _ h ↦ h)).le)
    bot_le)

private theorem assumptionSpectralRadiusGraphon_minGraphon :
    AssumptionSpectralRadiusGraphon (-1) minGraphon :=
  (assumptionSpectralRadiusGraphon_iff _ _).mpr fun lam hlam ↦ by
    rcases eq_or_ne lam 0 with rfl | hne
    · norm_num
    · have hc := isCompactOperator_kernelIntegralCLM minGraphon.toSymmKernel
      have hne_eig : graphonEigenspace minGraphon lam ≠ ⊥ :=
        graphonEigenspace_def minGraphon lam ▸ (hc.hasEigenvalue_iff_mem_spectrum hne).mpr hlam
      linarith [eigenvalue_minGraphon_pos hne_eig]

private theorem not_bounded_below_of_isCompactOperator {T : L2I →L[ℝ] L2I}
    (hT : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) : ¬ ∀ f : L2I, ε * ‖f‖ ≤ ‖T f‖ := by
  intro hbd
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp
    (hT.isCompact_closure_image_closedBall 1).totallyBounded (ε / 2) (half_pos hε)
  let s := ht_fin.toFinset; let N := s.card + 1; have : NeZero N := ⟨Nat.succ_ne_zero _⟩
  let e : Fin N → L2I := fun i ↦ Real.sqrt N • stepProfile (Pi.single i (1 : ℝ))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos _)
  have horth : Orthonormal ℝ e := ⟨fun i ↦ by
    have hsq : ‖e i‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hNpos.le,
        norm_stepProfile_sq, Finset.sum_eq_single i (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [hNpos.ne']
    nlinarith [norm_nonneg (e i)], fun i j hij ↦ by
      dsimp only [e]; rw [real_inner_smul_left, real_inner_smul_right, inner_stepProfile,
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hk : k = i
          · subst hk; simp [hij]
          · simp [Pi.single_eq_of_ne hk]]; simp⟩
  have hex : ∀ i : Fin N, ∃ c : s, T (e i) ∈ Metric.ball (c : L2I) (ε / 2) := fun i ↦ by
    rcases Set.mem_iUnion₂.mp (ht_cov (subset_closure
      ⟨e i, by rw [Metric.mem_closedBall, dist_zero_right, horth.1 i], rfl⟩)) with ⟨c, hct, hc⟩
    exact ⟨⟨c, ht_fin.mem_toFinset.mpr hct⟩, hc⟩
  choose f hf using hex
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [N])
  have hdu : ‖e i - e j‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, horth.1 i, horth.1 j, horth.2 hij]
    norm_num
  have hge : ε * Real.sqrt 2 ≤ dist (T (e i)) (T (e j)) := by
    rw [dist_eq_norm, ← map_sub, ← hdu]; exact hbd (e i - e j)
  nlinarith [Metric.mem_ball.mp (hf i), Metric.mem_ball.mp (hfeq ▸ hf j),
    dist_triangle_right (T (e i)) (T (e j)) (f i : L2I),
    show (1 : ℝ) < Real.sqrt 2 by rw [Real.lt_sqrt zero_le_one]; norm_num]

private theorem zero_mem_spectrum_minGraphon : (0 : ℝ) ∈ specW minGraphon := by
  rw [spectrum.mem_iff]; rintro ⟨U, hU⟩; let L := L2I →L[ℝ] L2I
  have hU_eq : (U : L) = -graphonOp minGraphon.toSymmKernel := by
    simpa [Algebra.algebraMap_eq_smul_one] using hU
  have hden : 0 < ‖((U⁻¹ : Lˣ) : L)‖ + 1 := by linarith [norm_nonneg ((U⁻¹ : Lˣ) : L)]
  refine not_bounded_below_of_isCompactOperator
    (isCompactOperator_kernelIntegralCLM minGraphon.toSymmKernel) (inv_pos.mpr hden) fun f ↦ ?_
  have hinv : ((U⁻¹ : Lˣ) : L) ((U : L) f) = f := congrArg (fun A : L ↦ A f) (Units.inv_mul U)
  rw [hU_eq, neg_apply, map_neg] at hinv; rw [inv_mul_le_iff₀ hden]
  have h2 : ‖f‖ = ‖((U⁻¹ : Lˣ) : L) (graphonOp minGraphon.toSymmKernel f)‖ := by
    conv_lhs => rw [← hinv, norm_neg]
  nlinarith [((U⁻¹ : Lˣ) : L).le_opNorm (graphonOp minGraphon.toSymmKernel f),
    norm_nonneg (graphonOp minGraphon.toSymmKernel f)]

private theorem not_hasAttainedMaxAmplification_minGraphon :
    ¬ HasAttainedMaxAmplification (-1) (0 + 1 / 2) minGraphon := by
  rw [hasAttainedMaxAmplification_iff]; rintro ⟨lamStar, _, hmax, heig⟩
  have hpos := eigenvalue_minGraphon_pos (heig (by norm_num))
  have hle := hmax 0 zero_mem_spectrum_minGraphon
  rw [graphonAmplification_def, graphonAmplification_def] at hle
  have h1 : (1 - (-1 : ℝ) * 0)⁻¹ ^ 2 = 1 := by norm_num
  have hinv : (1 - (-1 : ℝ) * lamStar)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; exact Or.inr (by linarith)
  nlinarith [inv_nonneg.mpr (show (0 : ℝ) ≤ 1 - (-1 : ℝ) * lamStar by linarith)]

private theorem orthonormal_totalEigenFun (W : GraphonSpace) : Orthonormal ℝ (totalEigenFun W) := by
  refine ⟨fun p ↦ (orthonormal_graphonEigenBasis W p.1).1 p.2, fun p q hpq ↦ ?_⟩
  by_cases hlam : p.1 = q.1
  · rcases p with ⟨lam, j⟩; rcases q with ⟨lam', k⟩; dsimp only at hlam; subst hlam
    exact (orthonormal_graphonEigenBasis W lam).2 (fun hjk ↦ hpq (congrArg (Sigma.mk lam) hjk))
  · exact inner_graphonEigenBasis_eq_zero_of_ne hlam p.2 q.2

private theorem norm_sq_finset_sum_orthogonal {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : ι → E} (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0)
    (s : Finset ι) : ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i (fun _ _ hji ↦ horth hji.symm) (fun h ↦ (h hi).elim),
    real_inner_self_eq_norm_sq]

private theorem graphonModeCoeff_sub_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (θ₁ θ₂ : L2H H) (e : L2I) :
    graphonModeCoeff (θ₁ - θ₂) e = graphonModeCoeff θ₁ e - graphonModeCoeff θ₂ e := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ θ₂, graphonModeCoeff_add_left, graphonModeCoeff_smul_left,
    neg_one_smul, ← sub_eq_add_neg]

private theorem graphonModeCoeff_modeProfile {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (c : H) (e₁ e₂ : L2I) :
    graphonModeCoeff (modeProfile c e₁) e₂ = ⟪e₂, e₁⟫_ℝ • c :=
  ext_inner_left ℝ fun _ ↦ by rw [← inner_modeProfile_right, inner_modeProfile,
    real_inner_smul_right]

private theorem summable_norm_sq_graphonModeCoeff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (W : GraphonSpace) (a : L2H H) :
    Summable (fun p : TotalEigenIdx W ↦ ‖graphonModeCoeff a (totalEigenFun W p)‖ ^ 2) := by
  refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := ‖a‖ ^ 2) fun s ↦ ?_
  set v := fun p : TotalEigenIdx W ↦
    modeProfile (graphonModeCoeff a (totalEigenFun W p)) (totalEigenFun W p)
  have hSn : ‖∑ p ∈ s, v p‖ ^ 2 = ∑ p ∈ s, ‖graphonModeCoeff a (totalEigenFun W p)‖ ^ 2 := by
    rw [norm_sq_finset_sum_orthogonal (fun _ _ hpq ↦ by
      dsimp only [v]; rw [inner_modeProfile, (orthonormal_totalEigenFun W).2 hpq, zero_mul]) s]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [v, norm_sq_modeProfile, (orthonormal_totalEigenFun W).1 p, one_pow, mul_one]
  have hSi : ⟪a, ∑ p ∈ s, v p⟫_ℝ = ∑ p ∈ s, ‖graphonModeCoeff a (totalEigenFun W p)‖ ^ 2 := by
    rw [real_inner_comm, sum_inner]; exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [v, inner_modeProfile_right, real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖a - ∑ p ∈ s, v p‖, norm_sub_sq_real a (∑ p ∈ s, v p)]

private theorem tsum_norm_sq_graphonModeCoeff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (W : GraphonSpace) (a : L2H H) :
    ∑' p : TotalEigenIdx W, ‖graphonModeCoeff a (totalEigenFun W p)‖ ^ 2 = ‖a‖ ^ 2 := by
  have hsig := (summable_sigma_of_nonneg (f := fun p : TotalEigenIdx W ↦
    ‖graphonModeCoeff a (totalEigenFun W p)‖ ^ 2) (fun _ ↦ sq_nonneg _)).mp
    (summable_norm_sq_graphonModeCoeff W a)
  rw [← tsum_graphonEigenspaceEnergy_eq_norm_sq W a,
    Summable.tsum_sigma' hsig.1 (summable_norm_sq_graphonModeCoeff W a)]
  exact tsum_congr fun _ ↦ by rw [graphonEigenspaceEnergy_def]; rfl

private theorem exists_totalEigenIdx_minGraphon_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ p : TotalEigenIdx minGraphon, p.1 < ε := by
  by_contra h; push Not at h
  refine not_bounded_below_of_isCompactOperator
    (isCompactOperator_kernelIntegralCLM minGraphon.toSymmKernel) hε fun f ↦ ?_
  have hsq : ε ^ 2 * ‖f‖ ^ 2 ≤ ‖graphonOp minGraphon.toSymmKernel f‖ ^ 2 := by
    rw [← tsum_norm_sq_graphonModeCoeff minGraphon f,
      ← tsum_norm_sq_graphonModeCoeff minGraphon (graphonOp minGraphon.toSymmKernel f),
      ← tsum_mul_left]
    refine ((summable_norm_sq_graphonModeCoeff minGraphon f).mul_left (ε ^ 2)).tsum_le_tsum
      (fun p ↦ ?_)
      (summable_norm_sq_graphonModeCoeff minGraphon (graphonOp minGraphon.toSymmKernel f))
    have hsymm : ⟪totalEigenFun minGraphon p, graphonOp minGraphon.toSymmKernel f⟫_ℝ =
        ⟪graphonOp minGraphon.toSymmKernel (totalEigenFun minGraphon p), f⟫_ℝ :=
      ((isSelfAdjoint_kernelIntegralCLM minGraphon.toSymmKernel).isSymmetric _ f).symm
    rw [graphonModeCoeff_real_eq_inner, graphonModeCoeff_real_eq_inner, hsymm, totalEigenFun,
      graphonOp_graphonEigenBasis minGraphon p.1 p.2, real_inner_smul_left, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le (h p) 2) (sq_nonneg _)
  nlinarith [sq_nonneg (‖graphonOp minGraphon.toSymmKernel f‖ - ε * ‖f‖),
    mul_nonneg hε.le (norm_nonneg f), norm_nonneg (graphonOp minGraphon.toSymmKernel f)]

/-! ### 3. Counterexample to literal Theorem 4.11 without attainment -/

private abbrev CeH := ActionSpace boolConstFiltration boolUniformMeasure 1
private abbrev CeProf := ActionProfileSpace boolConstFiltration boolUniformMeasure 1
private abbrev CeI := TotalEigenIdx minGraphon
private abbrev ceE (p : CeI) : L2I := totalEigenFun minGraphon p
private abbrev ceM (a : CeProf) (p : CeI) : CeH := graphonModeCoeff a (ceE p)
private abbrev ceEq (u : CeProf) : CeProf := lqGraphonEquilibrium (-1) minGraphon u

private def ceRaw : CeH := Lp.const 2 (progDomainMeasure boolConstFiltration boolUniformMeasure 1) 1
private def ceC : CeH := ‖ceRaw‖⁻¹ • ceRaw
private theorem countable_ceI : Countable CeI := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact (orthonormal_totalEigenFun minGraphon).countable_of_separableSpace
private def ceCode : CeI → ℕ := (@Encodable.ofCountable _ countable_ceI).encode
private theorem ceCode_inj : Function.Injective ceCode :=
  (@Encodable.ofCountable _ countable_ceI).encode_injective
private def ceAlpha (p : CeI) : ℝ := graphonAmplification (-1) p.1
private def ceR4 (p : CeI) : ℝ := ((4 : ℝ)⁻¹) ^ (ceCode p + 1)
private def ceCoeff (p : CeI) : ℝ := (1 - ceAlpha p) * (2 : ℝ)⁻¹ ^ (ceCode p + 1)
private def ceHCoeff (p : CeI) : ℝ := ceAlpha p * (2 : ℝ)⁻¹ ^ (ceCode p + 1)
private def ceTheta : CeProf := ∑' p : CeI, modeProfile (ceCoeff p • ceC) (ceE p)
private def ceH : CeProf := ∑' p : CeI, modeProfile (ceHCoeff p • ceC) (ceE p)
private def ceK0 : ℝ := ∑' p : CeI, (ceAlpha p / (1 - ceAlpha p)) * ‖ceM ceTheta p‖ ^ 2

private theorem norm_ceRaw_pos : 0 < ‖ceRaw‖ := by
  rw [ceRaw, Lp.norm_const' 2 (progDomainMeasure boolConstFiltration boolUniformMeasure 1) (1 : ℝ)
    two_ne_zero ENNReal.ofNat_ne_top]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos
    (ENNReal.toReal_pos progDomainMeasure_bool_univ_pos.ne' (measure_ne_top _ _)) _)

private theorem norm_ceC : ‖ceC‖ = 1 := by
  rw [ceC, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ norm_ceRaw_pos.ne']

private theorem ceAlpha_bounds (p : CeI) : 0 < p.1 ∧ 0 < ceAlpha p ∧ ceAlpha p < 1 := by
  have hpos := eigenvalue_minGraphon_pos fun hbot ↦ by
    have h0 : totalEigenFun minGraphon p = 0 :=
      (Submodule.mem_bot ℝ).mp (hbot ▸ (graphonEigenBasis minGraphon p.1 p.2).2)
    have h1 := (orthonormal_totalEigenFun minGraphon).1 p; rw [h0, norm_zero] at h1; norm_num at h1
  refine ⟨hpos, by rw [ceAlpha, graphonAmplification_def]; exact sq_pos_of_pos (inv_pos.mpr
    (by linarith)), ?_⟩
  rw [ceAlpha, graphonAmplification_def]
  have hinv : (1 - (-1 : ℝ) * p.1)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; exact Or.inr (by linarith)
  nlinarith [inv_nonneg.mpr (show (0 : ℝ) ≤ 1 - (-1 : ℝ) * p.1 by linarith)]

private theorem ceR4_summable_and_le : Summable ceR4 ∧ ∑' p, ceR4 p ≤ 1 / 3 := by
  have hgeom : Summable (fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hsumm : Summable ceR4 := hgeom.comp_injective ceCode_inj
  refine ⟨hsumm, (show ∑' n : ℕ, ((4 : ℝ)⁻¹) ^ (n + 1) = 1 / 3 by
    rw [show (fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ (n + 1)) = fun n ↦ (4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ n from
      funext fun n ↦ pow_succ' _ n, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num) ▸
    le_of_tendsto hsumm.hasSum (.of_forall fun s ↦ ?_)⟩
  classical
  rw [show ∑ p ∈ s, ceR4 p = ∑ n ∈ s.image ceCode, ((4 : ℝ)⁻¹) ^ (n + 1) from
    (Finset.sum_image (f := fun n : ℕ ↦ ((4 : ℝ)⁻¹) ^ (n + 1)) fun _ _ _ _ h ↦ ceCode_inj h).symm]
  exact hgeom.sum_le_tsum (s.image ceCode) fun _ _ ↦ by positivity

private theorem ceHalf_sq (p : CeI) : ((2 : ℝ)⁻¹ ^ (ceCode p + 1)) ^ 2 = ceR4 p := by
  dsimp only [ceR4]; rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num

private theorem ce_mode_of_bound {a : CeI → ℝ} (ha : ∀ p, a p ^ 2 ≤ ceR4 p) (p : CeI) :
    ceM (∑' q : CeI, modeProfile (a q • ceC) (ceE q)) p = a p • ceC := by
  have horth : Pairwise fun q r : CeI ↦
      ⟪modeProfile (a q • ceC) (ceE q), modeProfile (a r • ceC) (ceE r)⟫_ℝ = 0 := fun _ _ hqr ↦ by
    dsimp only; rw [inner_modeProfile, (orthonormal_totalEigenFun _).2 hqr, zero_mul]
  have hsq : Summable fun q : CeI ↦ ‖modeProfile (a q • ceC) (ceE q)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun q ↦ by
      rw [norm_sq_modeProfile, (orthonormal_totalEigenFun minGraphon).1 q, one_pow, mul_one,
        norm_smul, norm_ceC, mul_one, Real.norm_eq_abs, sq_abs]; exact ha q) ceR4_summable_and_le.1
  have hhas : HasSum (fun q : CeI ↦ modeProfile (a q • ceC) (ceE q)) _ :=
    (summable_iff_cauchySeq_finset.mpr (cauchySeq_finset_iff_vanishing_norm.mpr fun ε hε ↦ by
      obtain ⟨s, hs⟩ := (cauchySeq_finset_iff_vanishing_norm.mp
        (summable_iff_cauchySeq_finset.mp hsq)) (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨s, fun t ht ↦ ?_⟩; have hn := hs t ht
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ← norm_sq_finset_sum_orthogonal horth t] at hn
      by_contra hge; linarith [pow_le_pow_left₀ hε.le (not_lt.mp hge) 2])).hasSum
  have hmap : HasSum (fun q : CeI ↦ ceM (modeProfile (a q • ceC) (ceE q)) p)
      (ceM (∑' q : CeI, modeProfile (a q • ceC) (ceE q)) p) := by
    simpa only [Function.comp_def, graphonModeCoeffCLM_apply] using
      hhas.map (graphonModeCoeffCLM CeH (ceE p)) (graphonModeCoeffCLM CeH (ceE p)).continuous
  refine hmap.unique ((show ceM (modeProfile (a p • ceC) (ceE p)) p = a p • ceC by
    simp only [graphonModeCoeff_modeProfile, real_inner_self_eq_norm_sq,
      (orthonormal_totalEigenFun minGraphon).1 p, one_pow, one_smul]) ▸ hasSum_single p fun q hqp ↦
    by simp only [graphonModeCoeff_modeProfile, (orthonormal_totalEigenFun minGraphon).2 hqp.symm,
      zero_smul])

private theorem ceTheta_mode (p : CeI) : ceM ceTheta p = ceCoeff p • ceC :=
  ce_mode_of_bound (fun q ↦ by
    rw [ceCoeff, mul_pow, ceHalf_sq q]; have ⟨_, h0, h1⟩ := ceAlpha_bounds q
    exact mul_le_of_le_one_left (by dsimp only [ceR4]; positivity) (by nlinarith)) p

private theorem ceTheta_mode_norm_sq (p : CeI) :
    ‖ceM ceTheta p‖ ^ 2 = (1 - ceAlpha p) ^ 2 * ceR4 p := by
  rw [ceTheta_mode p, norm_smul, norm_ceC, mul_one, Real.norm_eq_abs, sq_abs, ceCoeff, mul_pow,
    ceHalf_sq p]

private theorem ceH_mode_and_norm : (∀ p, ceM ceH p = ceHCoeff p • ceC) ∧ ‖ceH‖ ^ 2 ≤ 1 / 3 := by
  have hle : ∀ q, ceHCoeff q ^ 2 ≤ ceR4 q := fun q ↦ by
    rw [ceHCoeff, mul_pow, ceHalf_sq q]; have ⟨_, h0, h1⟩ := ceAlpha_bounds q
    exact mul_le_of_le_one_left (by dsimp only [ceR4]; positivity) (by nlinarith)
  have hm : ∀ p, ceM ceH p = ceHCoeff p • ceC := ce_mode_of_bound hle
  refine ⟨hm, ?_⟩; rw [← tsum_norm_sq_graphonModeCoeff minGraphon ceH]
  exact ((summable_norm_sq_graphonModeCoeff minGraphon ceH).tsum_le_tsum (fun q ↦ by
    change ‖ceM ceH q‖ ^ 2 ≤ ceR4 q
    rw [hm q, norm_smul, norm_ceC, mul_one, Real.norm_eq_abs, sq_abs]; exact hle q)
    ceR4_summable_and_le.1).trans ceR4_summable_and_le.2

private theorem ceEq_isNash (u : CeProf) :
    IsGraphonNashEquilibrium (fun _ ↦ Set.univ) (lqUtility (-1) (fun _ _ ↦ 0)) u
      minGraphon.toSymmKernel (ceEq u) := by
  rw [isGraphonNashEquilibrium_lqUtility_iff]
  refine sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))
  rw [← tsum_norm_sq_graphonModeCoeff minGraphon, show (fun p : CeI ↦
      ‖ceM (ceEq u - (u + (-1 : ℝ) • graphonActionOp minGraphon.toSymmKernel (ceEq u))) p‖ ^ 2) =
      fun _ ↦ 0 from funext fun p ↦ by
    rw [sq_eq_zero_iff, norm_eq_zero, ceM, graphonModeCoeff_sub_left, graphonModeCoeff_add_left,
      graphonModeCoeff_smul_left]
    change graphonModeCoeff (ceEq u) (graphonEigenBasis minGraphon p.1 p.2 : L2I) -
      (graphonModeCoeff u (graphonEigenBasis minGraphon p.1 p.2 : L2I) + (-1 : ℝ) •
        graphonModeCoeff (graphonActionOp minGraphon.toSymmKernel (ceEq u))
          (graphonEigenBasis minGraphon p.1 p.2 : L2I)) = 0
    set v := graphonModeCoeff u (graphonEigenBasis minGraphon p.1 p.2 : L2I)
    rw [graphonModeCoeff_graphonActionOp,
      graphonModeCoeff_lqGraphonEquilibrium assumptionSpectralRadiusGraphon_minGraphon,
      smul_smul, smul_smul, show (1 - (-1 : ℝ) * p.1)⁻¹ • v -
        (v + ((-1 : ℝ) * p.1 * (1 - (-1 : ℝ) * p.1)⁻¹) • v) =
        ((1 - (-1 : ℝ) * p.1)⁻¹ - (1 + (-1 : ℝ) * p.1 * (1 - (-1 : ℝ) * p.1)⁻¹)) • v by
          rw [sub_smul, add_smul, one_smul], show (1 - (-1 : ℝ) * p.1)⁻¹ -
        (1 + (-1 : ℝ) * p.1 * (1 - (-1 : ℝ) * p.1)⁻¹) = 0 by
          have hne : 1 + p.1 ≠ 0 := by linarith [(ceAlpha_bounds p).1]
          rw [neg_one_mul, sub_neg_eq_add]; field_simp [hne]; ring, zero_smul], tsum_zero]

private theorem ce_no_multiplier :
    ¬ ∃ μ : ℝ, (∀ lam ∈ spectrum ℝ (graphonOp minGraphon.toSymmKernel),
        (0 + 1 / 2 : ℝ) * graphonAmplification (-1) lam < μ) ∧
      lqGraphonBudgetFn (-1) (0 + 1 / 2) minGraphon ceTheta μ = 2 := by
  rintro ⟨μ, hμ_gt, hμ_eq⟩
  have hμ_half : (1 / 2 : ℝ) < μ := by
    simpa [graphonAmplification_def] using hμ_gt 0 zero_mem_spectrum_minGraphon
  let term : CeI → ℝ := fun p ↦
    ((0 + 1 / 2 : ℝ) * ceAlpha p / (μ - (0 + 1 / 2 : ℝ) * ceAlpha p)) ^ 2 * ‖ceM ceTheta p‖ ^ 2
  have hterm_le : ∀ p, term p ≤ ceR4 p := fun p ↦ by
    have ⟨_, hα0, hα1⟩ := ceAlpha_bounds p; have h1α := sub_pos.mpr hα1
    have hdp : 0 < (1 / 2 : ℝ) * (1 - ceAlpha p) := by linarith
    have hd1 : (1 / 2 : ℝ) * (1 - ceAlpha p) < μ - (0 + 1 / 2 : ℝ) * ceAlpha p := by linarith
    have hfr := (div_le_div_of_nonneg_left (a := (0 + 1 / 2 : ℝ) * ceAlpha p) (by positivity) hdp
      hd1.le).trans_eq (show (0 + 1 / 2 : ℝ) * ceAlpha p / ((1 / 2 : ℝ) * (1 - ceAlpha p)) =
      ceAlpha p / (1 - ceAlpha p) by field_simp [h1α.ne']; ring)
    dsimp only [term]; rw [ceTheta_mode_norm_sq p]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (by positivity) (hdp.trans hd1).le) hfr 2)
      (mul_nonneg (sq_nonneg _) (by dsimp only [ceR4]; positivity))).trans ?_
    rw [show (ceAlpha p / (1 - ceAlpha p)) ^ 2 * ((1 - ceAlpha p) ^ 2 * ceR4 p) =
      ceAlpha p ^ 2 * ceR4 p by field_simp [h1α.ne']]
    exact mul_le_of_le_one_left (by dsimp only [ceR4]; positivity) (by nlinarith)
  have hsumm := Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hterm_le
    ceR4_summable_and_le.1
  have hbud_eq : lqGraphonBudgetFn (-1) (0 + 1 / 2) minGraphon ceTheta μ = ∑' p, term p := by
    rw [lqGraphonBudgetFn_apply, Summable.tsum_sigma' ((summable_sigma_of_nonneg (f := term)
      (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp hsumm).1 hsumm]
    exact tsum_congr fun _ ↦ by rw [graphonEigenspaceEnergy_def, ← tsum_mul_left]; rfl
  linarith [(hsumm.tsum_le_tsum hterm_le ceR4_summable_and_le.1).trans ceR4_summable_and_le.2]

private theorem ce_def_summable (θHat : CeProf) :
    Summable fun p : CeI ↦ (1 - ceAlpha p) * ‖ceM (θHat - ceH) p‖ ^ 2 :=
  Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (sub_pos.mpr (ceAlpha_bounds p).2.2).le (sq_nonneg _))
    (fun p ↦ mul_le_of_le_one_left (sq_nonneg _) (by linarith [(ceAlpha_bounds p).2.1]))
    (summable_norm_sq_graphonModeCoeff minGraphon (θHat - ceH))

private theorem ce_welfare_eq (θHat : CeProf) :
    graphonWelfare (lqUtility (-1) (fun _ _ ↦ 0)) minGraphon.toSymmKernel (ceTheta + θHat)
      (ceEq (ceTheta + θHat)) = (1 / 2 : ℝ) * (‖θHat‖ ^ 2 + ceK0 -
        ∑' p : CeI, (1 - ceAlpha p) * ‖ceM (θHat - ceH) p‖ ^ 2) := by
  have hSpec := assumptionSpectralRadiusGraphon_minGraphon
  have hPeq : AssumptionExternalityGraphonEq (-1) (fun (_ _ : CeH) ↦ (0 : ℝ)) minGraphon 0 :=
    (assumptionExternalityGraphonEq_iff _ _ _ _).mpr fun _ _ _ ↦ ⟨integrable_zero _ _ _, by simp⟩
  rw [graphonWelfare_lq_eq_mul_normSq (-1) _ minGraphon hSpec ceTheta 0 hPeq θHat]
  have hk0_s : Summable fun p : CeI ↦ (ceAlpha p / (1 - ceAlpha p)) * ‖ceM ceTheta p‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (div_nonneg (ceAlpha_bounds p).2.1.le
      (sub_pos.mpr (ceAlpha_bounds p).2.2).le) (sq_nonneg _)) (fun p ↦ by
        have ⟨_, h0, h1⟩ := ceAlpha_bounds p; have h1α := (sub_pos.mpr h1).ne'
        rw [ceTheta_mode_norm_sq p, show ceAlpha p / (1 - ceAlpha p) *
          ((1 - ceAlpha p) ^ 2 * ceR4 p) = ceAlpha p * (1 - ceAlpha p) * ceR4 p by field_simp [h1α]]
        exact mul_le_of_le_one_left (by dsimp only [ceR4]; positivity) (by nlinarith))
      ceR4_summable_and_le.1
  have heq_s : Summable fun p : CeI ↦ ceAlpha p * ‖ceM (ceTheta + θHat) p‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (ceAlpha_bounds p).2.1.le (sq_nonneg _))
      (fun p ↦ mul_le_of_le_one_left (sq_nonneg _) (ceAlpha_bounds p).2.2.le)
      (summable_norm_sq_graphonModeCoeff minGraphon (ceTheta + θHat))
  have heq_n : ‖ceEq (ceTheta + θHat)‖ ^ 2 =
      ∑' p : CeI, ceAlpha p * ‖ceM (ceTheta + θHat) p‖ ^ 2 := by
    rw [← tsum_norm_sq_graphonModeCoeff minGraphon]; refine tsum_congr fun p ↦ ?_
    change ‖graphonModeCoeff (ceEq (ceTheta + θHat))
      (graphonEigenBasis minGraphon p.1 p.2 : L2I)‖ ^ 2 = _
    rw [graphonModeCoeff_lqGraphonEquilibrium hSpec, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, ← graphonAmplification_def]; rfl
  have hsub : ‖ceEq (ceTheta + θHat)‖ ^ 2 - ‖θHat‖ ^ 2 =
      ceK0 - ∑' p : CeI, (1 - ceAlpha p) * ‖ceM (θHat - ceH) p‖ ^ 2 := by
    rw [ceK0, heq_n, ← tsum_norm_sq_graphonModeCoeff minGraphon θHat,
      ← heq_s.tsum_sub (summable_norm_sq_graphonModeCoeff minGraphon θHat),
      ← hk0_s.tsum_sub (ce_def_summable θHat)]
    refine tsum_congr fun p ↦ ?_
    have h1α := (sub_pos.mpr (ceAlpha_bounds p).2.2).ne'
    have hhp : graphonModeCoeff ceH (ceE p) =
        (ceAlpha p / (1 - ceAlpha p)) • graphonModeCoeff ceTheta (ceE p) := by
      change ceM ceH p = (ceAlpha p / (1 - ceAlpha p)) • ceM ceTheta p
      rw [ceH_mode_and_norm.1 p, ceTheta_mode p, smul_smul]; congr 1
      simp only [ceHCoeff, ceCoeff]; field_simp [h1α]
    simp only [ceM]
    set θp := graphonModeCoeff ceTheta (ceE p); set up := graphonModeCoeff θHat (ceE p)
    rw [graphonModeCoeff_add_left, graphonModeCoeff_sub_left, hhp, norm_add_sq_real,
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm up θp, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have hc : ceAlpha p / (1 - ceAlpha p) - (1 - ceAlpha p) * (ceAlpha p / (1 - ceAlpha p)) ^ 2 =
        ceAlpha p := by field_simp [h1α]
    have hx : (1 - ceAlpha p) * (2 * (ceAlpha p / (1 - ceAlpha p) * ⟪up, θp⟫_ℝ)) =
        2 * ceAlpha p * ⟪up, θp⟫_ℝ := by field_simp [h1α]
    linarith [congrArg (· * ‖θp‖ ^ 2) hc]
  linarith

private theorem ce_no_optimal_intervention :
    ¬ ∃ θBar : CeProf,
      IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility (-1) (fun _ _ ↦ 0)) ceTheta
        minGraphon.toSymmKernel 2 θBar := by
  rintro ⟨θBar, hopt⟩
  rcases (isOptimalGraphonIntervention_iff _ _ _ _ _ _).mp hopt with ⟨hBar_bud, aBar, haBar, hdom⟩
  have haBar_eq : aBar = ceEq (ceTheta + θBar) :=
    (existsUnique_isGraphonNashEquilibrium_lq (-1) _ minGraphon
      assumptionSpectralRadiusGraphon_minGraphon (ceTheta + θBar)).unique haBar
      (ceEq_isNash (ceTheta + θBar))
  have hlt_bar : graphonWelfare (lqUtility (-1) (fun _ _ ↦ 0)) minGraphon.toSymmKernel
      (ceTheta + θBar) aBar < (1 / 2 : ℝ) * (2 + ceK0) := by
    rw [haBar_eq, ce_welfare_eq θBar]
    rcases lt_or_eq_of_le hBar_bud with hlt | heq
    · have hnn : 0 ≤ ∑' p : CeI, (1 - ceAlpha p) * ‖ceM (θBar - ceH) p‖ ^ 2 :=
        tsum_nonneg fun p ↦ mul_nonneg (sub_pos.mpr (ceAlpha_bounds p).2.2).le (sq_nonneg _)
      linarith
    · obtain ⟨p0, hp0⟩ : ∃ p : CeI, ceM (θBar - ceH) p ≠ 0 := by
        by_contra hall; push Not at hall
        have h0 : ‖θBar - ceH‖ ^ 2 = 0 := by
          rw [← tsum_norm_sq_graphonModeCoeff minGraphon]; simp [hall]
        rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))] at heq
        linarith [ceH_mode_and_norm.2]
      linarith [lt_of_lt_of_le (mul_pos (sub_pos.mpr (ceAlpha_bounds p0).2.2)
        (sq_pos_of_pos (norm_pos_iff.mpr hp0))) ((ce_def_summable θBar).le_tsum p0 fun q _ ↦
          mul_nonneg (sub_pos.mpr (ceAlpha_bounds q).2.2).le (sq_nonneg _))]
  set ε : ℝ := (1 / 2 : ℝ) * (2 + ceK0) -
    graphonWelfare (lqUtility (-1) (fun _ _ ↦ 0)) minGraphon.toSymmKernel (ceTheta + θBar) aBar
  obtain ⟨p, hp_lt⟩ := exists_totalEigenIdx_minGraphon_lt
    (show (0 : ℝ) < ε / 4 from div_pos (sub_pos.mpr hlt_bar) (by norm_num))
  have h1α_lt : 1 - ceAlpha p < ε / 2 := by
    have hp_pos := (ceAlpha_bounds p).1; have hden : 0 < (1 - (-1 : ℝ) * p.1) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right
      (show (1 - (-1 : ℝ) * p.1) ^ 2 - 1 ≤ 2 * p.1 * (1 - (-1 : ℝ) * p.1) ^ 2 by
        nlinarith [sq_nonneg p.1, mul_nonneg hp_pos.le (sq_nonneg p.1)]) hden.le
    rw [sub_div, div_self hden.ne', mul_div_cancel_right₀ _ hden.ne', one_div, ← inv_pow] at hdiv
    rw [ceAlpha, graphonAmplification_def]; linarith
  have hh_pos : 0 < ceHCoeff p := mul_pos (ceAlpha_bounds p).2.1 (by positivity)
  set D : ℝ := ceHCoeff p ^ 2 + (2 - ‖ceH‖ ^ 2); set r : ℝ := -ceHCoeff p + Real.sqrt D
  have hD_pos : 0 < D := by dsimp only [D]; nlinarith [ceH_mode_and_norm.2, sq_nonneg (ceHCoeff p)]
  have hr_sq_eq : r ^ 2 + 2 * r * ceHCoeff p = 2 - ‖ceH‖ ^ 2 := by
    have hsq : (r + ceHCoeff p) ^ 2 = D := by
      rw [show r + ceHCoeff p = Real.sqrt D by dsimp only [r]; ring, Real.sq_sqrt hD_pos.le]
    dsimp only [D] at hsq; linarith
  have hr_pos : 0 < r := by
    have hgt : ceHCoeff p < Real.sqrt D := Real.sqrt_sq hh_pos.le ▸
      Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp only [D]; linarith [ceH_mode_and_norm.2])
    dsimp only [r]; linarith
  set θHat : CeProf := ceH + r • modeProfile ceC (ceE p)
  have hθHat_norm : ‖θHat‖ ^ 2 = 2 := by
    dsimp only [θHat]
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (modeProfile ceC (ceE p)) ceH,
      inner_modeProfile_right, show graphonModeCoeff ceH (ceE p) = ceHCoeff p • ceC from
        ceH_mode_and_norm.1 p, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_ceC,
      one_pow, mul_one, norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow, norm_sq_modeProfile,
      norm_ceC, (orthonormal_totalEigenFun minGraphon).1 p, one_pow, mul_one, mul_one]; linarith
  have hdef_eval : ∑' q : CeI, (1 - ceAlpha q) * ‖ceM (θHat - ceH) q‖ ^ 2 =
      (1 - ceAlpha p) * r ^ 2 := by
    rw [show θHat - ceH = r • modeProfile ceC (ceE p) by dsimp only [θHat]; abel, tsum_eq_single p]
    · rw [ceM, graphonModeCoeff_smul_left, graphonModeCoeff_modeProfile, real_inner_self_eq_norm_sq,
        (orthonormal_totalEigenFun minGraphon).1 p, one_pow, one_smul, norm_smul,
        Real.norm_of_nonneg hr_pos.le, norm_ceC, mul_one]
    · intro q hqp
      rw [ceM, graphonModeCoeff_smul_left, graphonModeCoeff_modeProfile,
        (orthonormal_totalEigenFun minGraphon).2 hqp, zero_smul, smul_zero, norm_zero,
        zero_pow two_ne_zero, mul_zero]
  have hdom_hat := hdom θHat hθHat_norm.le _ (ceEq_isNash (ceTheta + θHat))
  rw [ce_welfare_eq θHat, hθHat_norm, hdef_eval] at hdom_hat
  have hr_sq_le : r ^ 2 ≤ 2 := by nlinarith [sq_nonneg ‖ceH‖]
  dsimp only [ε] at h1α_lt; nlinarith [(sub_pos.mpr (ceAlpha_bounds p).2.2).le]

/-- Counterexample to the literal continuum Theorem 4.11 (`thm:LQ-graphon`) without
`HasAttainedMaxAmplification` (`β = -1`, `Pext = 0`, `w = 1 / 2`, `C_B = 2` on `minGraphon`):
every standing and local hypothesis holds, yet no multiplier and no optimal intervention exist. -/
theorem counterexample_literal_thm_lq_graphon_unattained :
    let ℱ := boolConstFiltration
    let P := boolUniformMeasure
    let T : ℝ≥0 := 1
    let Pext : ActionSpace ℱ P T → ActionSpace ℱ P T → ℝ := fun _ _ ↦ 0
    ∃ θ : ActionProfileSpace ℱ P T,
      0 < progDomainMeasure ℱ P T Set.univ ∧
      (0 : ℝ) < 2 ∧
      AssumptionSpectralRadiusGraphon (-1) minGraphon ∧
      AssumptionExternalityGraphon (-1) Pext minGraphon θ 2 0 ∧
      AssumptionGraphonNonzeroProj ℱ P T minGraphon θ ∧
      ¬ HasAttainedMaxAmplification (-1) (0 + 1 / 2) minGraphon ∧
      (¬ ∃ μ : ℝ,
        (∀ lam ∈ spectrum ℝ (graphonOp minGraphon.toSymmKernel),
          (0 + 1 / 2 : ℝ) * graphonAmplification (-1) lam < μ) ∧
        lqGraphonBudgetFn (-1) (0 + 1 / 2) minGraphon θ μ = 2) ∧
      (¬ ∃ θBar : ActionProfileSpace ℱ P T,
        IsOptimalGraphonIntervention (fun _ ↦ Set.univ) (lqUtility (-1) Pext) θ
          minGraphon.toSymmKernel 2 θBar) := by
  intro ℱ P T Pext
  have hExt : AssumptionExternalityGraphon (-1) Pext minGraphon ceTheta 2 0 :=
    (assumptionExternalityGraphon_iff _ _ _ _ _ _).mpr
      ⟨fun _ _ _ ↦ ⟨integrable_zero _ _ _, by simp [Pext]⟩, Or.inr (by norm_num)⟩
  have hNonzero : AssumptionGraphonNonzeroProj ℱ P T minGraphon ceTheta := by
    rw [assumptionGraphonNonzeroProj_def]; intro lam _ j
    set p : CeI := ⟨lam, j⟩
    change ∀ᵐ x ∂progDomainMeasure ℱ P T, (ceM ceTheta p : ActionSpace ℱ P T) x ≠ 0
    rw [ceTheta_mode p, ceC, smul_smul]
    filter_upwards [Lp.coeFn_smul (ceCoeff p * ‖ceRaw‖⁻¹) ceRaw,
      Lp.coeFn_const 2 (progDomainMeasure ℱ P T) (1 : ℝ)] with x hx1 hx2
    rw [hx1, Pi.smul_apply, ceRaw, hx2, Function.const_apply, smul_eq_mul, mul_one]
    exact mul_ne_zero (mul_pos (sub_pos.mpr (ceAlpha_bounds p).2.2) (by positivity)).ne'
      (inv_ne_zero norm_ceRaw_pos.ne')
  exact ⟨ceTheta, progDomainMeasure_bool_univ_pos, by norm_num,
    assumptionSpectralRadiusGraphon_minGraphon, hExt, hNonzero,
    not_hasAttainedMaxAmplification_minGraphon, ce_no_multiplier, ce_no_optimal_intervention⟩

end Papers.arxiv_2507_00561

end

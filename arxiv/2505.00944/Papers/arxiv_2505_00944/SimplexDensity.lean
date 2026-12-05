/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Melbourne, Michael Roysdon, Colin
   Tang, Tomasz Tkocz, "From simplex slicing to sharp reverse Hölder inequalities",
   arXiv:2505.00944v2, https://arxiv.org/abs/2505.00944v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.TwoSidedExponential.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2505_00944.LogConcaveMoments
import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
import PaperLib.InformationTheory.Renyi.Convolution
import PaperLib.InformationTheory.Renyi.LogConcave
import PaperLib.Probability.Density.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Convolution.Density
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exponential Linear Combination Densities and Negative Moments at Zero

This module formalizes the exponential linear combination law `∑_{j=0}^n a_j E_j` (`E_j ~ Exp(1)`
i.i.d.) and the negative-moment limit formula (`simplex-slicing.tex`, Section 1.1, lines 141–166)
from Melbourne–Roysdon–Tang–Tkocz (`arXiv:2505.00944`):

- The regular `n`-simplex `Δ_n ⊂ ℝ^{n+1}` embedded in `{x : ∑ x_j = 1}`, the scaled simplex
  `H_t = {x ∈ [0, ∞)^{n+1} | ∑ x_j = t}`, and the central hyperplane `{x : ⟪a, x⟫ = 0}`.
- The continuous bounded log-concave centered density `expLinearCombPDF a` of the weighted sum
  `∑ a_j E_j` of i.i.d. standard exponential random variables when `a ≠ 0` and `∑ a_j = 0`,
  together with the variance identity `Var[id; expLinearCombMeasure a] = ‖a‖ ^ 2`.
- The negative-moment limit identity `f(0) = lim_{p → -1⁺} ((1 + p) / 2) * ∫ |x|^p f(x) dx`
  for any integrable density continuous at `0`.

## Main declarations

- **Simplex and exponential-sum densities**: `regularSimplex`, `scaledSimplex`,
  `regularSimplex_eq_scaledSimplex`, `centralHyperplane`, `expLinearCombMeasure`,
  `isProbabilityMeasure_expLinearCombMeasure`, `exists_continuous_pdf_expLinearCombMeasure`,
  `expLinearCombPDF`, `continuous_expLinearCombPDF`, `expLinearCombPDF_nonneg`,
  `exists_bound_expLinearCombPDF`, `expLinearCombPDF_eq_withDensity`,
  `expLinearCombPDF_unique_of_continuous`, `isLogConcaveDensity_expLinearCombPDF`,
  `isCenteredDensity_expLinearCombPDF`, `variance_expLinearCombMeasure`.
- **Negative moments at `0`**: `tendsto_negative_moment_at_zero_of_continuous_density`.

## Source correspondence

- `simplex-slicing.tex`, Section 1.1 (lines 141–166).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability ContinuousLinearMap
open scoped ENNReal NNReal Topology RealInnerProductSpace Convolution Pointwise

namespace Papers.arxiv_2505_00944

private lemma measurable_abs_real_sd : Measurable (abs : ℝ → ℝ) := by fun_prop

/-! ### Section 1: Regular Simplex, Central Hyperplane, and Exponential Linear Combination Law -/

/-- The regular `n`-dimensional simplex `Δ_n` embedded in `{x ∈ ℝ^{n+1} | ∑ x_j = 1}`,
realized in `EuclideanSpace ℝ (Fin (n + 1))`. -/
def regularSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | (∑ j, x j) = 1 ∧ ∀ j, 0 ≤ x j}

theorem regularSimplex_def (n : ℕ) :
    regularSimplex n = {x | (∑ j, x j) = 1 ∧ ∀ j, 0 ≤ x j} := rfl

/-- The scaled simplex `H_t = {x ∈ [0, ∞)^{n+1} | ∑ x_j = t}` of coordinate sum `t`. -/
def scaledSimplex (n : ℕ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | (∑ j, x j) = t ∧ ∀ j, 0 ≤ x j}

theorem scaledSimplex_def (n : ℕ) (t : ℝ) :
    scaledSimplex n t = {x | (∑ j, x j) = t ∧ ∀ j, 0 ≤ x j} := rfl

theorem regularSimplex_eq_scaledSimplex (n : ℕ) :
    regularSimplex n = scaledSimplex n 1 := rfl

/-- The central hyperplane `a⊥ = {x ∈ ℝ^{n+1} | ⟪a, x⟫ = 0}` with normal `a`. -/
def centralHyperplane (n : ℕ) (a : EuclideanSpace ℝ (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | ⟪a, x⟫ = 0}

theorem centralHyperplane_def (n : ℕ) (a : EuclideanSpace ℝ (Fin (n + 1))) :
    centralHyperplane n a = {x | ⟪a, x⟫ = 0} := rfl

private lemma measurable_linearComb {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) :
    Measurable fun x : Fin (n + 1) → ℝ ↦ ∑ j : Fin (n + 1), a j * x j :=
  Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

/-- Probability distribution of `∑_{j=0}^n a_j E_j` for i.i.d. standard `Exp(1)` variables
`E_0, ..., E_n`. -/
def expLinearCombMeasure {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) : Measure ℝ :=
  (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).map fun x ↦ ∑ j : Fin (n + 1), a j * x j

theorem expLinearCombMeasure_def {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) :
    expLinearCombMeasure a =
      (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1).map fun x ↦ ∑ j : Fin (n + 1), a j * x j :=
  rfl

instance isProbabilityMeasure_expLinearCombMeasure {n : ℕ}
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    IsProbabilityMeasure (expLinearCombMeasure a) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure 1) :=
    Measure.pi.instIsProbabilityMeasure _
  rw [expLinearCombMeasure]
  exact ⟨by
    rw [Measure.map_apply (measurable_linearComb a) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩

private lemma expLinearCombMeasure_eq_piMeasureConv {n : ℕ}
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    expLinearCombMeasure a =
      InformationTheory.piMeasureConv fun j : Fin (n + 1) ↦ (expMeasure 1).map (a j * ·) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin (n + 1) ↦ expMeasure 1)
    (fun j ↦ (measurable_const_mul (a j)).aemeasurable)
  have hsum : Measurable fun y : Fin (n + 1) → ℝ ↦ ∑ j, y j :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  have hmul : Measurable fun x : Fin (n + 1) → ℝ ↦ fun j ↦ a j * x j :=
    Measurable.of_eval fun j ↦ measurable_const.mul (measurable_pi_apply j)
  rw [InformationTheory.piMeasureConv_def, ← hpi, Measure.map_map hsum hmul]
  rfl

/-- Real-valued density of `c * E` (`E ~ Exp(1)`) when `c ≠ 0`. -/
private def scaledExpPDF (c x : ℝ) : ℝ :=
  if 0 < x / c then |c|⁻¹ * Real.exp (-(x / c)) else 0

private lemma scaledExpPDF_nonneg (c x : ℝ) : 0 ≤ scaledExpPDF c x := by
  rw [scaledExpPDF]
  split_ifs <;> positivity

private lemma scaledExpPDF_le (c x : ℝ) : scaledExpPDF c x ≤ |c|⁻¹ := by
  rw [scaledExpPDF]
  split_ifs with h
  · exact mul_le_of_le_one_right (inv_nonneg.mpr (abs_nonneg _))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.le))
  · positivity

private lemma measurable_scaledExpPDF (c : ℝ) : Measurable (scaledExpPDF c) := by
  unfold scaledExpPDF
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_id.div_const c))
    (by fun_prop) measurable_const

private lemma map_const_mul_expMeasure_eq_withDensity {c : ℝ} (hc : c ≠ 0) :
    (expMeasure 1).map (c * ·) =
      volume.withDensity fun x ↦ ENNReal.ofReal (scaledExpPDF c x) := by
  have hae0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hpos : 0 < -c := neg_pos.mpr hc_neg
    have hmap : (expMeasure 1).map (c * ·) = ((expMeasure 1).map ((-c) * ·)).map Neg.neg := by
      rw [Measure.map_map measurable_neg (by fun_prop)]
      congr 1; ext x; simp
    have hneg_dens : ∀ (f : ℝ → ℝ≥0∞),
        (volume.withDensity f).map Neg.neg = volume.withDensity fun x ↦ f (-x) := fun f ↦ by
      have h := MeasurableEquiv.map_withDensity (MeasurableEquiv.neg ℝ) volume f
      have hvol : (volume : Measure ℝ).map (MeasurableEquiv.neg ℝ) = volume :=
        Measure.map_neg_eq_self (volume : Measure ℝ)
      rw [hvol] at h
      exact h
    rw [hmap, expMeasure_map_const_mul hpos, expMeasure_eq_withDensity, hneg_dens]
    refine withDensity_congr_ae ?_
    filter_upwards [hae0] with x hx0
    rw [exponentialPDF_eq]
    have hx_neg : (0 ≤ -x) ↔ (0 < x / c) := by
      constructor
      · intro h
        have hx_lt : x < 0 := lt_of_le_of_ne (by linarith) hx0
        exact div_pos_of_neg_of_neg hx_lt hc_neg
      · intro h
        have hx_lt : x < 0 := by
          rcases div_pos_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exfalso; linarith
          · exact h1
        linarith
    rw [scaledExpPDF]
    by_cases h1 : 0 ≤ -x
    · have h2 : 0 < x / c := hx_neg.mp h1
      rw [ite_eq_left h1, ite_eq_left h2]
      congr 1
      rw [one_div, abs_of_neg hc_neg]
      congr 2
      field_simp [hc]
    · have h2 : ¬ (0 < x / c) := fun h ↦ h1 (hx_neg.mpr h)
      rw [ite_eq_right h1, ite_eq_right h2]
  · rw [expMeasure_map_const_mul hc_pos, expMeasure_eq_withDensity]
    refine withDensity_congr_ae ?_
    filter_upwards [hae0] with x hx0
    rw [exponentialPDF_eq]
    have hx_pos : (0 ≤ x) ↔ (0 < x / c) := by
      constructor
      · intro h
        exact div_pos (lt_of_le_of_ne h (Ne.symm hx0)) hc_pos
      · intro h
        rcases div_pos_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1.le
        · exfalso; linarith
    rw [scaledExpPDF]
    by_cases h1 : 0 ≤ x
    · have h2 : 0 < x / c := hx_pos.mp h1
      rw [ite_eq_left h1, ite_eq_left h2]
      congr 1
      rw [one_div, abs_of_pos hc_pos]
      congr 2
      field_simp [hc]
    · have h2 : ¬ (0 < x / c) := fun h ↦ h1 (hx_pos.mpr h)
      rw [ite_eq_right h1, ite_eq_right h2]

private lemma integrable_scaledExpPDF {c : ℝ} (hc : c ≠ 0) :
    Integrable (scaledExpPDF c) volume := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure ((expMeasure 1).map (c * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact integrable_of_eq_withDensity (map_const_mul_expMeasure_eq_withDensity hc)
    (measurable_scaledExpPDF c).aemeasurable (ae_of_all _ (scaledExpPDF_nonneg c))

private lemma isLogConcaveMeasure_expMeasure_one : IsLogConcaveMeasure (expMeasure (1 : ℝ)) := by
  have hlc : IsLogConcaveDensity (twoSidedExpPDFReal 1 0) :=
    isLogConcaveDensity_twoSidedExpPDFReal zero_le_one le_rfl (by norm_num)
  have hm := hlc.isLogConcaveMeasure_withDensity
  rw [← funext (twoSidedExpPDF_eq_ofReal 1 0),
    ← twoSidedExpMeasure_eq_withDensity zero_le_one le_rfl (by norm_num)] at hm
  have hshift : expMeasure (1 : ℝ) = (twoSidedExpMeasure 1 0).map (fun x ↦ 1 + x) := by
    rw [twoSidedExpMeasure_zero_right one_pos, inv_one,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((fun x : ℝ ↦ 1 + x) ∘ fun x : ℝ ↦ x - 1) = id := by ext x; simp
    rw [hid, Measure.map_id]
  rw [hshift]
  exact hm.map_add_left 1

private lemma isLogConcaveMeasure_map_const_mul_expMeasure {c : ℝ} (hc : c ≠ 0) :
    IsLogConcaveMeasure ((expMeasure 1).map (c * ·)) := by
  have heq : (c * ·) = (LinearEquiv.smulOfNeZero ℝ ℝ c hc : ℝ → ℝ) := by
    ext x
    change c * x = c • x
    rw [smul_eq_mul]
  rw [heq]
  exact isLogConcaveMeasure_expMeasure_one.map_linearEquiv (LinearEquiv.smulOfNeZero ℝ ℝ c hc)

private lemma exists_two_nonzero_of_sum_eq_zero {n : ℕ} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (ha_ne : a ≠ 0) (hsum : ∑ j, a j = 0) :
    ∃ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ ∧ a i₁ ≠ 0 ∧ a i₂ ≠ 0 := by
  have hex1 : ∃ i₁ : Fin (n + 1), a i₁ ≠ 0 := by
    by_contra! hall
    apply ha_ne
    ext j
    exact hall j
  obtain ⟨i₁, hi₁⟩ := hex1
  have hex2 : ∃ i₂ : Fin (n + 1), i₂ ≠ i₁ ∧ a i₂ ≠ 0 := by
    by_contra! hall
    have hsum' : ∑ j : Fin (n + 1), a j = a i₁ := by
      rw [Finset.sum_eq_single i₁ (fun j _ hj ↦ hall j hj) (by simp)]
    exact hi₁ (hsum'.symm.trans hsum)
  obtain ⟨i₂, hi₂_ne, hi₂⟩ := hex2
  exact ⟨i₁, i₂, hi₂_ne.symm, hi₁, hi₂⟩

/-- Every `expLinearCombMeasure a` with at least two nonzero coordinates `a i₁ ≠ 0, a i₂ ≠ 0`
(`i₁ ≠ i₂`) is a log-concave probability measure admitting a continuous bounded nonnegative
Lebesgue density. -/
theorem exists_continuous_pdf_expLinearCombMeasure_of_two_nonzero {n : ℕ}
    {a : EuclideanSpace ℝ (Fin (n + 1))}
    (htwo : ∃ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ ∧ a i₁ ≠ 0 ∧ a i₂ ≠ 0) :
    (∃ p : ℝ → ℝ, Continuous p ∧ (∀ x, 0 ≤ p x) ∧ (∃ M, ∀ x, p x ≤ M) ∧
      expLinearCombMeasure a = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ∧
    IsLogConcaveMeasure (expLinearCombMeasure a) := by
  classical
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  obtain ⟨i₁, i₂, hi₁₂, hai₁, hai₂⟩ := htwo
  let μ : Fin (n + 1) → Measure ℝ := fun j ↦ (expMeasure 1).map (a j * ·)
  have hprob : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hcont_part : ∃ p : ℝ → ℝ, Continuous p ∧ (∀ x, 0 ≤ p x) ∧ (∃ M, ∀ x, p x ≤ M) ∧
      expLinearCombMeasure a = volume.withDensity fun x ↦ ENNReal.ofReal (p x) := by
    let pairSet : Finset (Fin (n + 1)) := {i₁, i₂}
    have hpair_split := InformationTheory.piMeasureConv_finset_compl pairSet (μ := μ)
    let ePair : Fin 2 ≃ {i // i ∈ pairSet} :=
      { toFun := fun k ↦ if k = 0 then ⟨i₁, by simp [pairSet]⟩ else ⟨i₂, by simp [pairSet]⟩
        invFun := fun i ↦ if (i : Fin (n + 1)) = i₁ then 0 else 1
        left_inv := fun k ↦ by
          fin_cases k
          · simp
          · simp [hi₁₂.symm]
        right_inv := fun ⟨i, hi⟩ ↦ by
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl | rfl
          · simp
          · simp [hi₁₂.symm] }
    have hpair_eq : InformationTheory.piMeasureConv (fun i : pairSet ↦ μ i) = μ i₁ ∗ μ i₂ := by
      rw [← InformationTheory.piMeasureConv_equiv ePair (μ := fun i : pairSet ↦ μ i),
        InformationTheory.piMeasureConv_fin_two]
      simp [ePair]
    let g₁ := scaledExpPDF (a i₁)
    let g₂ := scaledExpPDF (a i₂)
    let p₀ : ℝ → ℝ := g₁ ⋆[mul ℝ ℝ, volume] g₂
    have hg₁_int : Integrable g₁ volume := integrable_scaledExpPDF hai₁
    have hg₂_meas : Measurable g₂ := measurable_scaledExpPDF (a i₂)
    have hg₂_bdd : ∀ x, ‖g₂ x‖ ≤ |a i₂|⁻¹ := fun x ↦ by
      rw [Real.norm_of_nonneg (scaledExpPDF_nonneg _ _)]
      exact scaledExpPDF_le _ _
    have hp₀_cont : Continuous p₀ :=
      continuous_convolution_mul_of_integrable_of_bdd hg₁_int hg₂_meas.aestronglyMeasurable hg₂_bdd
    have hp₀_nn : ∀ x, 0 ≤ p₀ x := fun x ↦ by
      change 0 ≤ (g₁ ⋆[mul ℝ ℝ, volume] g₂) x
      rw [MeasureTheory.convolution_def]
      exact integral_nonneg fun t ↦ mul_nonneg (scaledExpPDF_nonneg _ _) (scaledExpPDF_nonneg _ _)
    have hp₀_le : ∀ x, p₀ x ≤ (∫ t, g₁ t) * |a i₂|⁻¹ := fun x ↦ by
      change (g₁ ⋆[mul ℝ ℝ, volume] g₂) x ≤ _
      rw [MeasureTheory.convolution_def, ← integral_mul_const]
      refine integral_mono_of_nonneg (.of_forall fun t ↦ mul_nonneg (scaledExpPDF_nonneg _ _)
        (scaledExpPDF_nonneg _ _)) (hg₁_int.mul_const _) (.of_forall fun t ↦ ?_)
      exact mul_le_mul_of_nonneg_left (scaledExpPDF_le _ _) (scaledExpPDF_nonneg _ _)
    have hconv_pair : μ i₁ ∗ μ i₂ = volume.withDensity fun x ↦ ENNReal.ofReal (p₀ x) := by
      dsimp only [μ]
      rw [map_const_mul_expMeasure_eq_withDensity hai₁,
        map_const_mul_expMeasure_eq_withDensity hai₂]
      exact conv_withDensity_ofReal_eq_withDensity_convolution (measurable_scaledExpPDF _)
        (measurable_scaledExpPDF _) (scaledExpPDF_nonneg _) (scaledExpPDF_nonneg _)
        (.of_forall fun x ↦ convolutionExists_of_integrable_of_ae_norm_le (mul ℝ ℝ)
          hg₁_int hg₂_meas.aestronglyMeasurable (.of_forall hg₂_bdd) x)
    let ν := InformationTheory.piMeasureConv (fun i : (pairSetᶜ : Finset (Fin (n + 1))) ↦ μ i)
    have _ : IsProbabilityMeasure ν := InformationTheory.isProbabilityMeasure_piMeasureConv
    let p : ℝ → ℝ := fun z ↦ ∫ y, p₀ (z - y) ∂ν
    have hp_cont : Continuous p := by
      refine continuous_of_dominated (bound := fun _ ↦ (∫ t, g₁ t) * |a i₂|⁻¹)
        (fun z ↦ (hp₀_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (fun z ↦ .of_forall fun y ↦ ?_) (integrable_const _)
        (.of_forall fun y ↦ hp₀_cont.comp (continuous_id.sub continuous_const))
      rw [Real.norm_of_nonneg (hp₀_nn _)]
      exact hp₀_le _
    have hp_nn : ∀ z, 0 ≤ p z := fun z ↦ integral_nonneg fun y ↦ hp₀_nn _
    have hp_le : ∀ z, p z ≤ (∫ t, g₁ t) * |a i₂|⁻¹ := fun z ↦ by
      calc ∫ y, p₀ (z - y) ∂ν
          ≤ ∫ _, (∫ t, g₁ t) * |a i₂|⁻¹ ∂ν :=
            integral_mono (integrable_const _ |>.mono'
              (hp₀_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
              (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hp₀_nn _)]; exact hp₀_le _))
              (integrable_const _) (fun y ↦ hp₀_le _)
        _ = (∫ t, g₁ t) * |a i₂|⁻¹ := by simp
    refine ⟨p, hp_cont, hp_nn, ⟨(∫ t, g₁ t) * |a i₂|⁻¹, hp_le⟩, ?_⟩
    rw [expLinearCombMeasure_eq_piMeasureConv, hpair_split, hpair_eq, hconv_pair,
      InformationTheory.conv_withDensity_left hp₀_cont.measurable.ennreal_ofReal ν]
    refine withDensity_congr_ae (.of_forall fun z ↦ ?_)
    have hint_z : Integrable (fun y ↦ p₀ (z - y)) ν :=
      (integrable_const ((∫ t, g₁ t) * |a i₂|⁻¹)).mono'
        (hp₀_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hp₀_nn _)]; exact hp₀_le _)
    exact (ofReal_integral_eq_lintegral_ofReal hint_z (.of_forall fun y ↦ hp₀_nn _)).symm
  have hlc_part : IsLogConcaveMeasure (expLinearCombMeasure a) := by
    let nzSet : Finset (Fin (n + 1)) := Finset.univ.filter (fun j ↦ a j ≠ 0)
    have hnz_split := InformationTheory.piMeasureConv_finset_compl nzSet (μ := μ)
    have hzero_compl : InformationTheory.piMeasureConv
        (fun i : (nzSetᶜ : Finset (Fin (n + 1))) ↦ μ i) = Measure.dirac 0 := by
      have hμ0 : ∀ i : (nzSetᶜ : Finset (Fin (n + 1))), μ i = Measure.dirac 0 := by
        rintro ⟨j, hj⟩
        have haj : a j = 0 := by simpa [nzSet] using hj
        dsimp only [μ]
        rw [haj]
        have hfn : ((0 : ℝ) * ·) = fun _ : ℝ ↦ (0 : ℝ) := by ext x; ring
        rw [hfn, Measure.map_const, measure_univ, one_smul]
      rw [InformationTheory.piMeasureConv_def]
      have hsum0 : (fun y : (nzSetᶜ : Finset (Fin (n + 1))) → ℝ ↦ ∑ i, y i) =ᵐ[Measure.pi
          (fun i : (nzSetᶜ : Finset (Fin (n + 1))) ↦ μ i)] fun _ ↦ 0 := by
        have hall : ∀ i : (nzSetᶜ : Finset (Fin (n + 1))),
            ∀ᵐ y : (nzSetᶜ : Finset (Fin (n + 1))) → ℝ ∂Measure.pi
              (fun k : (nzSetᶜ : Finset (Fin (n + 1))) ↦ μ k), y i = 0 := fun i ↦ by
          have hpres := MeasureTheory.measurePreserving_eval
            (fun k : (nzSetᶜ : Finset (Fin (n + 1))) ↦ μ k) i
          have hae_dirac : ∀ᵐ x : ℝ ∂(μ i), x = 0 := by
            rw [hμ0 i]
            exact ae_dirac_iff (measurableSet_singleton 0) |>.mpr rfl
          exact hpres.quasiMeasurePreserving.ae hae_dirac
        rw [← ae_all_iff] at hall
        filter_upwards [hall] with y hy
        exact Finset.sum_eq_zero fun i _ ↦ hy i
      rw [Measure.map_congr hsum0, Measure.map_const, measure_univ, one_smul]
    have _ : Nonempty {i // i ∈ nzSet} := ⟨⟨i₁, by simp [nzSet, hai₁]⟩⟩
    have hlc_nz : IsLogConcaveMeasure
        (InformationTheory.piMeasureConv (fun i : nzSet ↦ μ i)) :=
      IsLogConcaveMeasure.piMeasureConv fun ⟨j, hj⟩ ↦
        isLogConcaveMeasure_map_const_mul_expMeasure (by simpa [nzSet] using hj)
    rw [expLinearCombMeasure_eq_piMeasureConv, hnz_split, hzero_compl, Measure.conv_dirac_zero]
    exact hlc_nz
  exact ⟨hcont_part, hlc_part⟩

/-- Every `expLinearCombMeasure a` with `a ≠ 0` and `∑ a_j = 0` is a log-concave probability
measure admitting a continuous bounded nonnegative Lebesgue density. -/
theorem exists_continuous_pdf_expLinearCombMeasure {n : ℕ}
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha_ne : a ≠ 0) (hsum : ∑ j, a j = 0) :
    (∃ p : ℝ → ℝ, Continuous p ∧ (∀ x, 0 ≤ p x) ∧ (∃ M, ∀ x, p x ≤ M) ∧
      expLinearCombMeasure a = volume.withDensity fun x ↦ ENNReal.ofReal (p x)) ∧
    IsLogConcaveMeasure (expLinearCombMeasure a) :=
  exists_continuous_pdf_expLinearCombMeasure_of_two_nonzero
    (exists_two_nonzero_of_sum_eq_zero ha_ne hsum)

/-- Canonical continuous bounded probability density of `∑_{j=0}^n a_j E_j` (`E_j ~ Exp(1)` i.i.d.)
whenever `a` has at least two nonzero coordinates (in particular whenever `a ≠ 0` and `∑ a_j = 0`),
and `0` otherwise. -/
def expLinearCombPDF {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) : ℝ → ℝ :=
  if h : ∃ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ ∧ a i₁ ≠ 0 ∧ a i₂ ≠ 0 then
    Classical.choose (exists_continuous_pdf_expLinearCombMeasure_of_two_nonzero h).1
  else
    0

theorem continuous_expLinearCombPDF {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) :
    Continuous (expLinearCombPDF a) := by
  unfold expLinearCombPDF
  split_ifs with h
  · exact
      (Classical.choose_spec (exists_continuous_pdf_expLinearCombMeasure_of_two_nonzero h).1).1
  · exact continuous_const

theorem expLinearCombPDF_nonneg {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) (x : ℝ) :
    0 ≤ expLinearCombPDF a x := by
  unfold expLinearCombPDF
  split_ifs with h
  · exact
      (Classical.choose_spec (exists_continuous_pdf_expLinearCombMeasure_of_two_nonzero h).1).2.1 x
  · exact le_rfl

theorem exists_bound_expLinearCombPDF {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ M : ℝ, ∀ x, expLinearCombPDF a x ≤ M := by
  unfold expLinearCombPDF
  split_ifs with h
  · exact (Classical.choose_spec
      (exists_continuous_pdf_expLinearCombMeasure_of_two_nonzero h).1).2.2.1
  · exact ⟨0, fun _ ↦ le_rfl⟩

theorem expLinearCombPDF_eq_withDensity_of_two_nonzero {n : ℕ}
    {a : EuclideanSpace ℝ (Fin (n + 1))}
    (htwo : ∃ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ ∧ a i₁ ≠ 0 ∧ a i₂ ≠ 0) :
    expLinearCombMeasure a =
      volume.withDensity fun x ↦ ENNReal.ofReal (expLinearCombPDF a x) := by
  have hdef : expLinearCombPDF a =
      Classical.choose (exists_continuous_pdf_expLinearCombMeasure_of_two_nonzero htwo).1 := by
    unfold expLinearCombPDF
    exact dite_eq_left htwo
  rw [hdef]
  exact (Classical.choose_spec
    (exists_continuous_pdf_expLinearCombMeasure_of_two_nonzero htwo).1).2.2.2

theorem expLinearCombPDF_eq_withDensity {n : ℕ} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (ha_ne : a ≠ 0) (hsum : ∑ j, a j = 0) :
    expLinearCombMeasure a =
      volume.withDensity fun x ↦ ENNReal.ofReal (expLinearCombPDF a x) :=
  expLinearCombPDF_eq_withDensity_of_two_nonzero (exists_two_nonzero_of_sum_eq_zero ha_ne hsum)

/-- Uniqueness of continuous density: any continuous nonnegative density presenting
`expLinearCombMeasure a` agrees pointwise with `expLinearCombPDF a`. -/
theorem expLinearCombPDF_unique_of_continuous {n : ℕ} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (ha_ne : a ≠ 0) (hsum : ∑ j, a j = 0) {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_nn : ∀ x, 0 ≤ q x)
    (hq_law : expLinearCombMeasure a = volume.withDensity fun x ↦ ENNReal.ofReal (q x)) :
    expLinearCombPDF a = q :=
  continuous_eq_of_withDensity_ofReal_eq (continuous_expLinearCombPDF a) hq_cont
    (expLinearCombPDF_nonneg a) hq_nn
    ((expLinearCombPDF_eq_withDensity ha_ne hsum).symm.trans hq_law)

/-- Log-concavity of `expLinearCombPDF a` when `a ≠ 0` and `∑ a_j = 0`. -/
theorem isLogConcaveDensity_expLinearCombPDF {n : ℕ} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (ha_ne : a ≠ 0) (hsum : ∑ j, a j = 0) :
    IsLogConcaveDensity (expLinearCombPDF a) := by
  have hlc_meas := (exists_continuous_pdf_expLinearCombMeasure ha_ne hsum).2
  obtain ⟨φ, hφ_lc, hφ_eq⟩ :=
    (isLogConcaveMeasure_iff_exists_isLogConcaveDensity (expLinearCombMeasure a)).mp hlc_meas
  let φ₀ := openSupportDensity φ
  have hφ₀_lc : IsLogConcaveDensity φ₀ := isLogConcaveDensity_openSupportDensity hφ_lc
  have hφ₀_ae : φ₀ =ᵐ[volume] φ := openSupportDensity_ae_eq hφ_lc
  have hφ₀_meas : Measurable φ₀ := hφ_lc.measurable_indicator_interior_support
  have hp_cont : Continuous (expLinearCombPDF a) := continuous_expLinearCombPDF a
  have hp_nn : ∀ x, 0 ≤ expLinearCombPDF a x := expLinearCombPDF_nonneg a
  have hp_eq : expLinearCombMeasure a =
      volume.withDensity fun x ↦ ENNReal.ofReal (expLinearCombPDF a x) :=
    expLinearCombPDF_eq_withDensity ha_ne hsum
  have hae_enn : (fun x ↦ ENNReal.ofReal (expLinearCombPDF a x)) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (φ₀ x) := by
    refine (withDensity_eq_iff_of_sigmaFinite hp_cont.measurable.ennreal_ofReal.aemeasurable
      hφ₀_meas.ennreal_ofReal.aemeasurable).mp ?_
    rw [← hp_eq, hφ_eq]
    exact withDensity_congr_ae (hφ₀_ae.symm.mono fun x hx ↦ congrArg ENNReal.ofReal hx)
  have hae : expLinearCombPDF a =ᵐ[volume] φ₀ := hae_enn.mono fun x hx ↦
    (ENNReal.ofReal_eq_ofReal_iff (hp_nn x) (openSupportDensity_nonneg hφ_lc x)).mp hx
  let U := interior (Function.support φ)
  have hU_open : IsOpen U := isOpen_interior
  have hU_conv : Convex ℝ U := hφ_lc.convex_support.interior
  have hp_eq_on_U : EqOn (expLinearCombPDF a) φ₀ U :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) hU_open hp_cont.continuousOn
      (continuousOn_openSupportDensity hφ_lc)
  have hp_zero_ext : ∀ x ∉ closure U, expLinearCombPDF a x = 0 := by
    have hV_open : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
    have haeV : expLinearCombPDF a =ᵐ[volume.restrict (closure U)ᶜ] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hV_open.measurableSet] with x hx hxV
      have hxU : x ∉ U := fun h ↦ hxV (subset_closure h)
      exact hx.trans (indicator_of_notMem hxU φ)
    exact Measure.eqOn_open_of_ae_eq haeV hV_open hp_cont.continuousOn continuousOn_const
  have hp_eq_all : expLinearCombPDF a = φ₀ := by
    ext x
    by_cases hxU : x ∈ U
    · exact hp_eq_on_U hxU
    · have hφ₀_x : φ₀ x = 0 := indicator_of_notMem hxU φ
      rw [hφ₀_x]
      by_cases hcl : x ∈ closure U
      · have hside : (∀ y > x, y ∉ U) ∨ (∀ y < x, y ∉ U) := by
          by_contra! hboth
          obtain ⟨⟨y₁, hy₁_gt, hy₁U⟩, ⟨y₂, hy₂_lt, hy₂U⟩⟩ := hboth
          have hmem : x ∈ segment ℝ y₂ y₁ := by
            rw [segment_eq_Icc (hy₂_lt.trans hy₁_gt).le]
            exact ⟨hy₂_lt.le, hy₁_gt.le⟩
          exact hxU (hU_conv.segment_subset hy₂U hy₁U hmem)
        have hseq0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
        rcases hside with hright | hleft
        · have hray : ∀ z > x, z ∉ closure U := fun z hz hcl_z ↦ by
            obtain ⟨w, hw_ioo, hwU⟩ := mem_closure_iff.mp hcl_z (Ioi x) isOpen_Ioi hz
            exact hright w hw_ioo hwU
          have htend : Tendsto (fun k : ℕ ↦ x + ((k : ℝ) + 1)⁻¹) atTop (𝓝 x) := by
            simpa using tendsto_const_nhds.add hseq0
          have hp_lim := (hp_cont.tendsto x).comp htend
          have hp_seq : (expLinearCombPDF a ∘ fun k : ℕ ↦ x + ((k : ℝ) + 1)⁻¹) = fun _ ↦ 0 := by
            ext k
            exact hp_zero_ext _ (hray _ (lt_add_of_pos_right x (inv_pos.mpr (by positivity))))
          rw [hp_seq] at hp_lim
          exact tendsto_nhds_unique hp_lim tendsto_const_nhds
        · have hray : ∀ z < x, z ∉ closure U := fun z hz hcl_z ↦ by
            obtain ⟨w, hw_ioo, hwU⟩ := mem_closure_iff.mp hcl_z (Iio x) isOpen_Iio hz
            exact hleft w hw_ioo hwU
          have htend : Tendsto (fun k : ℕ ↦ x - ((k : ℝ) + 1)⁻¹) atTop (𝓝 x) := by
            simpa using tendsto_const_nhds.sub hseq0
          have hp_lim := (hp_cont.tendsto x).comp htend
          have hp_seq : (expLinearCombPDF a ∘ fun k : ℕ ↦ x - ((k : ℝ) + 1)⁻¹) = fun _ ↦ 0 := by
            ext k
            exact hp_zero_ext _ (hray _ (sub_lt_self x (inv_pos.mpr (by positivity))))
          rw [hp_seq] at hp_lim
          exact tendsto_nhds_unique hp_lim tendsto_const_nhds
      · exact hp_zero_ext x hcl
  rwa [hp_eq_all]

/-! ### Section 2: Mean and Variance of `expLinearCombMeasure` -/

/-- Centeredness (`IsCenteredDensity (expLinearCombPDF a)`) when `a ≠ 0` and `∑ a_j = 0`. -/
theorem isCenteredDensity_expLinearCombPDF {n : ℕ} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (ha_ne : a ≠ 0) (hsum : ∑ j, a j = 0) :
    IsCenteredDensity (expLinearCombPDF a) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let P := Measure.pi fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)
  have _ : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hlc := isLogConcaveDensity_expLinearCombPDF ha_ne hsum
  have hlc_meas := (exists_continuous_pdf_expLinearCombMeasure ha_ne hsum).2
  have hint_id : Integrable (id : ℝ → ℝ) (expLinearCombMeasure a) := hlc_meas.integrable_id
  have hp_eq := expLinearCombPDF_eq_withDensity ha_ne hsum
  have hint_mul : Integrable (fun x : ℝ ↦ expLinearCombPDF a x • x) volume := by
    rw [hp_eq] at hint_id
    exact (integrable_withDensity_ofReal_iff (continuous_expLinearCombPDF a).measurable.aemeasurable
      (.of_forall (expLinearCombPDF_nonneg a))).mp hint_id
  have hid1 : Integrable (fun x : ℝ ↦ x) (expMeasure (1 : ℝ)) := by
    simpa only [pow_one] using integrable_pow_expMeasure one_pos 1
  have hcoord_int : ∀ j : Fin (n + 1), Integrable (fun ω : Fin (n + 1) → ℝ ↦ a j * ω j) P := by
    intro j
    have hpres := MeasureTheory.measurePreserving_eval
      (fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)) j
    exact (hpres.integrable_comp_of_integrable hid1).const_mul (a j)
  have hmean0 : ∫ x, x ∂expLinearCombMeasure a = 0 := by
    have hmap_int := integral_map (μ := P) (φ := fun x : Fin (n + 1) → ℝ ↦ ∑ j, a j * x j)
      (measurable_linearComb a).aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
    rw [expLinearCombMeasure, hmap_int,
      integral_finsetSum Finset.univ fun j _ ↦ hcoord_int j]
    have hterm : ∀ j : Fin (n + 1), ∫ ω, a j * ω j ∂P = a j := fun j ↦ by
      have hpres := MeasureTheory.measurePreserving_eval
        (fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)) j
      rw [integral_const_mul]
      have heval : ∫ ω, ω j ∂P = ∫ x, x ∂expMeasure (1 : ℝ) := by
        have hm := integral_map (μ := P) (φ := Function.eval j)
          (measurable_pi_apply j).aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
        rw [hpres.map_eq] at hm
        exact hm.symm
      rw [heval, integral_id_expMeasure one_pos, inv_one, mul_one]
    simp_rw [hterm]
    exact hsum
  rw [isCenteredDensity_def]
  refine ⟨hlc.isProbabilityDensity, hint_mul, ?_⟩
  rw [InformationTheory.densityFirstMoment_def]
  have hid_eq : ∫ x, x ∂expLinearCombMeasure a = ∫ x, expLinearCombPDF a x • x := by
    rw [hp_eq]
    exact integral_withDensity_ofReal (continuous_expLinearCombPDF a).measurable.aemeasurable
      (.of_forall (expLinearCombPDF_nonneg a)) id
  exact hid_eq.symm.trans hmean0

/-- Variance identity `Var[id; expLinearCombMeasure a] = ‖a‖ ^ 2`. -/
theorem variance_expLinearCombMeasure {n : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1))) :
    Var[id; expLinearCombMeasure a] = ‖a‖ ^ 2 := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let P := Measure.pi fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)
  have _ : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hindep_eval : iIndepFun (fun j (ω : Fin (n + 1) → ℝ) ↦ ω j) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hindep : iIndepFun (fun j (ω : Fin (n + 1) → ℝ) ↦ a j * ω j) P :=
    hindep_eval.comp (fun j x ↦ a j * x) (fun j ↦ measurable_const_mul (a j))
  have hmem2 : ∀ j : Fin (n + 1), MemLp (fun ω : Fin (n + 1) → ℝ ↦ a j * ω j) 2 P := fun j ↦ by
    have hpres := MeasureTheory.measurePreserving_eval
      (fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)) j
    exact ((memLp_id_expMeasure one_pos).comp_measurePreserving hpres).const_mul (a j)
  have hvar_map : Var[id; expLinearCombMeasure a] =
      Var[fun ω : Fin (n + 1) → ℝ ↦ ∑ j, a j * ω j; P] := by
    rw [expLinearCombMeasure, variance_map aemeasurable_id (measurable_linearComb a).aemeasurable]
    rfl
  have hsum_fn : (fun ω : Fin (n + 1) → ℝ ↦ ∑ j, a j * ω j) =
      ∑ j : Fin (n + 1), fun ω : Fin (n + 1) → ℝ ↦ a j * ω j := by
    ext ω; simp
  rw [hvar_map, hsum_fn,
    IndepFun.variance_sum (fun j _ ↦ hmem2 j)
      (fun i _ j _ hij ↦ hindep.indepFun hij)]
  have hterm : ∀ j : Fin (n + 1), Var[fun ω : Fin (n + 1) → ℝ ↦ a j * ω j; P] = (a j) ^ 2 := by
    intro j
    have hpres := MeasureTheory.measurePreserving_eval
      (fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)) j
    rw [variance_const_mul]
    have heval : Var[fun ω : Fin (n + 1) → ℝ ↦ ω j; P] = Var[id; expMeasure (1 : ℝ)] := by
      rw [← hpres.map_eq, variance_map aemeasurable_id (measurable_pi_apply j).aemeasurable]
      rfl
    rw [heval, variance_id_expMeasure one_pos]
    norm_num
  simp_rw [hterm, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-! ### Section 3: Negative-Moment Limit Formula (`simplex-slicing.tex`, lines 162–166) -/

/-- For any integrable function `f : ℝ → ℝ` continuous at `0`,
`lim_{p → -1⁺} ((1 + p) / 2) * ∫ |x|^p * f(x) dx = f(0)`. -/
theorem tendsto_negative_moment_at_zero_of_continuous_density {f : ℝ → ℝ}
    (hf_int : Integrable f volume) (hf_cont : ContinuousAt f 0) :
    Tendsto (fun p : ℝ ↦ (1 + p) / 2 * ∫ x, |x| ^ p * f x) (𝓝[>] (-1)) (𝓝 (f 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hf_cont (ε / 4) hε4
  set δ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_near : ∀ x : ℝ, |x| ≤ δ → |f x - f 0| ≤ ε / 4 := fun x hx ↦ by
    have hd : dist x 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (hx.trans (min_le_left _ _)) (half_lt_self hδ₀_pos)
    exact (Real.dist_eq (f x) (f 0) ▸ hδ₀ hd).le
  set M_f := ∫ x, ‖f x‖
  have hint_rpow_Icc : ∀ {p : ℝ}, -1 < p →
      IntegrableOn (fun x : ℝ ↦ |x| ^ p) (Icc (-δ) δ) ∧
      ∫ x in Icc (-δ) δ, |x| ^ p = 2 * δ ^ (p + 1) / (p + 1) := by
    intro p hp
    have hIoo_pos : IntervalIntegrable (fun x : ℝ ↦ x ^ p) volume 0 δ :=
      intervalIntegral.intervalIntegrable_rpow' hp
    have h1 : IntegrableOn (fun x : ℝ ↦ |x| ^ p) (Ioc 0 δ) := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp hIoo_pos |>.congr_fun
        (fun x hx ↦ ?_) measurableSet_Ioc
      rw [abs_of_pos hx.1]
    have hIcc0 : IntegrableOn (fun x : ℝ ↦ |x| ^ p) (Icc 0 δ) := by
      have h0_sing : IntegrableOn (fun x : ℝ ↦ |x| ^ p) {0} :=
        integrableOn_singleton (by simp) (by simp)
      have hun0 : ({0} : Set ℝ) ∪ Ioc 0 δ = Icc 0 δ := by
        ext x; simp only [mem_union, mem_singleton_iff, mem_Ioc, mem_Icc]
        constructor
        · rintro (rfl | hx)
          · exact ⟨le_rfl, hδ_pos.le⟩
          · exact ⟨hx.1.le, hx.2⟩
        · rintro ⟨hx0, hxδ⟩
          rcases hx0.eq_or_lt with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr ⟨hgt, hxδ⟩
      rw [← hun0]
      exact h0_sing.union h1
    have h2 : IntegrableOn (fun x : ℝ ↦ |x| ^ p) (Icc (-δ) 0) := by
      have hneg := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun x : ℝ ↦ |x| ^ p) (s := Icc 0 δ)
      have hpre : Neg.neg ⁻¹' Icc (0 : ℝ) δ = Icc (-δ) 0 := by
        ext x; simp only [mem_preimage, mem_Icc]
        constructor <;> intro h <;> constructor <;> linarith
      have h2' := hneg.mpr hIcc0
      rw [hpre] at h2'
      exact h2'.congr_fun (fun x _ ↦ by simp [abs_neg]) measurableSet_Icc
    have hunion : Icc (-δ) 0 ∪ Ioc 0 δ = Icc (-δ) δ := Icc_union_Ioc_eq_Icc (by linarith) hδ_pos.le
    have hint_all : IntegrableOn (fun x : ℝ ↦ |x| ^ p) (Icc (-δ) δ) := by
      rw [← hunion]
      exact h2.union h1
    refine ⟨hint_all, ?_⟩
    have hval1 : ∫ x in Ioc 0 δ, |x| ^ p = δ ^ (p + 1) / (p + 1) := by
      have heq : ∫ x in Ioc 0 δ, |x| ^ p = ∫ x in (0 : ℝ)..δ, x ^ p := by
        rw [intervalIntegral.integral_of_le hδ_pos.le]
        exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
          rw [abs_of_pos hx.1]
      rw [heq, integral_rpow (Or.inl hp), Real.zero_rpow (by linarith), sub_zero]
    have hval2 : ∫ x in Icc (-δ) 0, |x| ^ p = δ ^ (p + 1) / (p + 1) := by
      rw [integral_Icc_eq_integral_Ioc]
      have h := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ ↦ |x| ^ p) (Ico 0 δ)
      have hpre : Neg.neg ⁻¹' Ico (0 : ℝ) δ = Ioc (-δ) 0 := by
        ext x; simp only [mem_preimage, mem_Ico, mem_Ioc]
        constructor <;> intro hx <;> constructor <;> linarith
      rw [← hpre]
      have hcongr : ∫ x in Neg.neg ⁻¹' Ico 0 δ, |x| ^ p =
          ∫ x in Neg.neg ⁻¹' Ico 0 δ, |-x| ^ p := by
        simp_rw [abs_neg]
      rw [hcongr, h, integral_Ico_eq_integral_Ioc, hval1]
    have hdisj : Disjoint (Icc (-δ) 0) (Ioc 0 δ) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1.2 hx2.1
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc h2 h1, hval2, hval1]
    ring
  let err : ℝ → ℝ := fun q ↦ |f 0| * |δ ^ q - 1| + q / 2 * δ⁻¹ * M_f
  have herr_cont : ContinuousAt err 0 := by
    have hc1 : ContinuousAt (fun q : ℝ ↦ δ ^ q) 0 :=
      ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hδ_pos.ne')
    exact (continuousAt_const.mul (hc1.sub continuousAt_const).abs).add
      (((continuousAt_id.div_const 2).mul continuousAt_const).mul continuousAt_const)
  have herr0 : err 0 = 0 := by simp [err]
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp herr_cont (ε / 2) (half_pos hε)
  refine ⟨min η₁ 1, lt_min hη₁_pos zero_lt_one, fun p hp_gt hp_dist ↦ ?_⟩
  have hp_gt' : -1 < p := hp_gt
  have hq_pos : 0 < 1 + p := by linarith
  have hdist_q : |1 + p| < min η₁ 1 := by
    rw [Real.dist_eq, sub_neg_eq_add, add_comm] at hp_dist
    exact hp_dist
  have hq_lt1 : 1 + p < 1 := (abs_of_pos hq_pos ▸ hdist_q).trans_le (min_le_right _ _)
  have hp_neg : p < 0 := by linarith
  have hq_lt_η₁ : dist (1 + p) 0 < η₁ := by
    rw [Real.dist_eq, sub_zero]
    exact hdist_q.trans_le (min_le_left _ _)
  have herr_lt : err (1 + p) < ε / 2 := by
    have h := hη₁ hq_lt_η₁
    rw [herr0, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hf_bdd_Icc : ∀ x ∈ Icc (-δ) δ, |f x| ≤ |f 0| + ε / 4 := fun x hx ↦ by
    have hnear := hδ_near x (abs_le.mpr hx)
    calc |f x| = |(f x - f 0) + f 0| := by ring_nf
      _ ≤ |f x - f 0| + |f 0| := abs_add_le _ _
      _ ≤ |f 0| + ε / 4 := by linarith
  have hint_in : IntegrableOn (fun x ↦ |x| ^ p * f x) (Icc (-δ) δ) := by
    refine ((hint_rpow_Icc hp_gt').1.mul_const (|f 0| + ε / 4)).mono'
      (((measurable_abs_real_sd.pow_const p).aestronglyMeasurable.restrict).mul
        hf_int.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]
    exact mul_le_mul_of_nonneg_left (hf_bdd_Icc x hx) (Real.rpow_nonneg (abs_nonneg x) p)
  have hrpow_le_inv : ∀ {x : ℝ}, δ < |x| → |x| ^ p ≤ δ⁻¹ := fun {x} habs_gt ↦ by
    calc |x| ^ p ≤ δ ^ p :=
          (Real.rpow_le_rpow_iff_of_neg (hδ_pos.trans habs_gt) hδ_pos hp_neg).mpr habs_gt.le
      _ ≤ δ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 hp_gt'.le
      _ = δ⁻¹ := Real.rpow_neg_one δ
  have hint_out : IntegrableOn (fun x ↦ |x| ^ p * f x) (Icc (-δ) δ)ᶜ := by
    have hdom_out : IntegrableOn (fun x ↦ δ⁻¹ * ‖f x‖) (Icc (-δ) δ)ᶜ :=
      (hf_int.norm.const_mul δ⁻¹).integrableOn
    refine hdom_out.mono'
      (((measurable_abs_real_sd.pow_const p).aestronglyMeasurable.restrict).mul
        hf_int.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    have habs_gt : δ < |x| := not_le.mp fun hle ↦ hx (abs_le.mp hle)
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]
    exact mul_le_mul_of_nonneg_right (hrpow_le_inv habs_gt) (norm_nonneg _)
  have hint_whole : Integrable (fun x ↦ |x| ^ p * f x) volume := by
    rw [← integrableOn_univ, ← union_compl_self (Icc (-δ) δ)]
    exact hint_in.union hint_out
  have hsplit : ∫ x, |x| ^ p * f x =
      (∫ x in Icc (-δ) δ, |x| ^ p * f x) + ∫ x in (Icc (-δ) δ)ᶜ, |x| ^ p * f x :=
    (integral_add_compl measurableSet_Icc hint_whole).symm
  have hint_f0 : IntegrableOn (fun x ↦ |x| ^ p * f 0) (Icc (-δ) δ) :=
    (hint_rpow_Icc hp_gt').1.mul_const (f 0)
  have hint_diff : IntegrableOn (fun x ↦ |x| ^ p * (f x - f 0)) (Icc (-δ) δ) := by
    have heq : (fun x ↦ |x| ^ p * (f x - f 0)) =
        fun x ↦ |x| ^ p * f x - |x| ^ p * f 0 := by ext x; ring
    rw [heq]
    exact hint_in.sub hint_f0
  have hin_eq : ∫ x in Icc (-δ) δ, |x| ^ p * f x =
      (∫ x in Icc (-δ) δ, |x| ^ p * (f x - f 0)) + f 0 * (2 * δ ^ (p + 1) / (p + 1)) := by
    have heq : (fun x ↦ |x| ^ p * f x) =
        fun x ↦ |x| ^ p * (f x - f 0) + (|x| ^ p * f 0) := by ext x; ring
    rw [heq, integral_add hint_diff hint_f0, integral_mul_const, (hint_rpow_Icc hp_gt').2,
      mul_comm]
  have hin_diff_le : |(1 + p) / 2 * ∫ x in Icc (-δ) δ, |x| ^ p * (f x - f 0)| ≤ ε / 4 := by
    rw [abs_mul, abs_of_pos (half_pos hq_pos), ← Real.norm_eq_abs]
    have hnorm_le : ‖∫ x in Icc (-δ) δ, |x| ^ p * (f x - f 0)‖ ≤
        ∫ x in Icc (-δ) δ, |x| ^ p * (ε / 4) := by
      refine norm_integral_le_of_norm_le ((hint_rpow_Icc hp_gt').1.mul_const (ε / 4)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p),
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hδ_near x (abs_le.mpr hx))
        (Real.rpow_nonneg (abs_nonneg x) p)
    have hmul := mul_le_mul_of_nonneg_left hnorm_le (half_pos hq_pos).le
    rw [integral_mul_const, (hint_rpow_Icc hp_gt').2] at hmul
    have hsimp : (1 + p) / 2 * (2 * δ ^ (p + 1) / (p + 1) * (ε / 4)) = δ ^ (p + 1) * (ε / 4) := by
      have hp1 : p + 1 ≠ 0 := by linarith
      field_simp [hp1]
      ring
    rw [hsimp] at hmul
    have hδ_pow_le1 : δ ^ (p + 1) ≤ 1 :=
      Real.rpow_le_one hδ_pos.le hδ_le1 (by linarith)
    exact hmul.trans (mul_le_of_le_one_left hε4.le hδ_pow_le1)
  have hout_le : |(1 + p) / 2 * ∫ x in (Icc (-δ) δ)ᶜ, |x| ^ p * f x| ≤
      (1 + p) / 2 * δ⁻¹ * M_f := by
    rw [abs_mul, abs_of_pos (half_pos hq_pos), ← Real.norm_eq_abs]
    have hnorm_le : ‖∫ x in (Icc (-δ) δ)ᶜ, |x| ^ p * f x‖ ≤ δ⁻¹ * M_f := by
      calc ‖∫ x in (Icc (-δ) δ)ᶜ, |x| ^ p * f x‖
          ≤ ∫ x in (Icc (-δ) δ)ᶜ, δ⁻¹ * ‖f x‖ := by
            refine norm_integral_le_of_norm_le (hf_int.norm.const_mul δ⁻¹).integrableOn ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
            have habs_gt : δ < |x| := not_le.mp fun hle ↦ hx (abs_le.mp hle)
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]
            exact mul_le_mul_of_nonneg_right (hrpow_le_inv habs_gt) (norm_nonneg _)
        _ ≤ ∫ x, δ⁻¹ * ‖f x‖ :=
            setIntegral_le_integral (hf_int.norm.const_mul δ⁻¹)
              (.of_forall fun x ↦ mul_nonneg (inv_nonneg.mpr hδ_pos.le) (norm_nonneg _))
        _ = δ⁻¹ * M_f := integral_const_mul δ⁻¹ _
    calc (1 + p) / 2 * ‖∫ x in (Icc (-δ) δ)ᶜ, |x| ^ p * f x‖
        ≤ (1 + p) / 2 * (δ⁻¹ * M_f) := mul_le_mul_of_nonneg_left hnorm_le (half_pos hq_pos).le
      _ = (1 + p) / 2 * δ⁻¹ * M_f := by ring
  rw [Real.dist_eq, hsplit, hin_eq]
  have halg : (1 + p) / 2 * ((∫ x in Icc (-δ) δ, |x| ^ p * (f x - f 0)) +
        f 0 * (2 * δ ^ (p + 1) / (p + 1)) + ∫ x in (Icc (-δ) δ)ᶜ, |x| ^ p * f x) - f 0 =
      ((1 + p) / 2 * ∫ x in Icc (-δ) δ, |x| ^ p * (f x - f 0)) +
        (f 0 * (δ ^ (1 + p) - 1) + (1 + p) / 2 * ∫ x in (Icc (-δ) δ)ᶜ, |x| ^ p * f x) := by
    have hp1 : p + 1 ≠ 0 := by linarith
    have h1p : p + 1 = 1 + p := add_comm p 1
    rw [h1p] at hp1 ⊢
    field_simp [hp1]
    ring
  rw [halg]
  have htri1 := abs_add_le ((1 + p) / 2 * ∫ x in Icc (-δ) δ, |x| ^ p * (f x - f 0))
    (f 0 * (δ ^ (1 + p) - 1) + (1 + p) / 2 * ∫ x in (Icc (-δ) δ)ᶜ, |x| ^ p * f x)
  have htri2 := abs_add_le (f 0 * (δ ^ (1 + p) - 1))
    ((1 + p) / 2 * ∫ x in (Icc (-δ) δ)ᶜ, |x| ^ p * f x)
  rw [abs_mul] at htri2
  have herr_def : err (1 + p) = |f 0| * |δ ^ (1 + p) - 1| + (1 + p) / 2 * δ⁻¹ * M_f := rfl
  linarith

end Papers.arxiv_2505_00944

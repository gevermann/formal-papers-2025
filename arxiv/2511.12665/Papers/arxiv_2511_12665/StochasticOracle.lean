/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saverio Salzo, "The iterates of FISTA
   converge even under inexact computations and stochastic gradients", arXiv:2511.12665 (v4),
   https://arxiv.org/abs/2511.12665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2511_12665.Defs
public import Papers.arxiv_2511_12665.StochasticDefs

import PaperLib.Analysis.Variational.MoreauDecomposition
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Stochastic Oracle Integrability, Lemma 3.12, and Remark 1.4

This module formalizes the `L^2` Hilbert probability inequalities, square-integrability of the
stochastic proximal-gradient mappings (Remark 1.4(i)), the properties of Assumption 2 in
Remark 1.4(ii)–(v) (including the Appendix A derivation of `\label{rmk:ass2_v}`), and Lemma 3.12
from `arXiv:2511.12665v4`:

* `L^2` Hilbert-space integral helpers: `sq_integral_le_integral_sq`,
  `integral_sqrt_le_sqrt_integral`, `integral_mul_le_sqrt_mul_sqrt`,
  `integral_inner_le_sqrt_mul_sqrt`, `sqrt_integral_norm_add_sq_le`,
  `integral_norm_sub_mean_sq_eq`.
* Integrability & optimality characterizations:
  `IsStochOracleBase.integrable_sq_sub_grad`, `IsStochOracleBase.integrable_sq_stochGradMap`
  (Remark 1.4(i)), `IsStochOracleBase.integrable_sq_inexactStochGradMap`,
  `exactGradMap_eq_zero_of_mem_optSet`.
* Lemma 3.12: `stochGradMap_inner_err_sandwich` (i),
  `stochGradMap_sq_integral_le_of_mem_optSet` (ii), `inexactStochGradMap_inner_err_bound` (iii).
* Remark 1.4: `sampleLoss_interpolation_of_zero_sigma`
  (ii), `isStochOracleAssump_vi_iff_of_pos_mem` &
  `isStochOracleAssump_vi_singleton_zero` (iii), `isStochOracleAssump_zero_reg_iff` (iv),
  `isStochOracleAssump_of_variance_growth` (v, Appendix A lines 2057–2081).

## Source correspondence

Read against `Iterates_of_Inexact_FISTA_v4.tex`
(`arXiv:2511.12665v4`, compiled up to `\end{document}` at line 2139):

* Remark 1.4 (`\label{rmk:ass2}`, lines 446–525, 2057–2081):
  `IsStochOracleBase.integrable_sq_stochGradMap`, `sampleLoss_interpolation_of_zero_sigma`,
  `isStochOracleAssump_vi_iff_of_pos_mem`, `isStochOracleAssump_vi_singleton_zero`,
  `isStochOracleAssump_zero_reg_iff`, `isStochOracleAssump_of_variance_growth`.
* Lemma 3.12 (`\label{lem:ass2}`, lines 1215–1284): `stochGradMap_inner_err_sandwich`,
  `stochGradMap_sq_integral_le_of_mem_optSet`, `inexactStochGradMap_inner_err_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_12665

/-! ### L² Hilbert probability inequalities -/

section ProbL2Inequalities

section ProbL2Measure

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section ProbOnly

variable [IsProbabilityMeasure P]

/-- **Jensen's inequality for squares:** `(∫ f ∂P)^2 ≤ ∫ f^2 ∂P` on a probability space. -/
lemma sq_integral_le_integral_sq {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  let t : ℝ := ∫ ω, f ω ∂P
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - 2 * t * f ω) P := hf2.sub (hf.const_mul (2 * t))
  have h0 : 0 ≤ ∫ ω, (f ω - t) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg (f ω - t)
  have heq : (fun ω ↦ (f ω - t) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * t * f ω + t ^ 2 := by
    ext ω; ring
  have hcalc : ∫ ω, (f ω ^ 2 - 2 * t * f ω + t ^ 2) ∂P =
      (∫ ω, f ω ^ 2 ∂P) - 2 * t * (∫ ω, f ω ∂P) + t ^ 2 := by
    rw [integral_add hsub (integrable_const (t ^ 2)), integral_sub hf2 (hf.const_mul (2 * t)),
      integral_const_mul, integral_const]
    simp
  rw [heq, hcalc] at h0
  dsimp only [t] at h0
  linarith

/-- **L¹–L² inequality:** `|∫ f ∂P| ≤ √(∫ f^2 ∂P)` on a probability space. -/
private lemma abs_integral_le_sqrt_integral_sq {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    |∫ ω, f ω ∂P| ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) :=
  Real.abs_le_sqrt (sq_integral_le_integral_sq hf hf2)

/-- **Jensen's inequality for square roots:** if `0 ≤ f` is integrable on a probability space,
then `√(f)` is integrable and `∫ √(f) ∂P ≤ √(∫ f ∂P)`. -/
lemma integral_sqrt_le_sqrt_integral {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f P) :
    Integrable (fun ω ↦ Real.sqrt (f ω)) P ∧
      ∫ ω, Real.sqrt (f ω) ∂P ≤ Real.sqrt (∫ ω, f ω ∂P) := by
  have hm : AEStronglyMeasurable (fun ω ↦ Real.sqrt (f ω)) P :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hint_sqrt : Integrable (fun ω ↦ Real.sqrt (f ω)) P := by
    refine ((hf.add (integrable_const (1 : ℝ))).div_const 2).mono' hm ?_
    filter_upwards with ω
    simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
    have hsq := sq_nonneg (Real.sqrt (f ω) - 1)
    rw [sub_sq, Real.sq_sqrt (hf0 ω)] at hsq
    linarith
  have hsq_eq : (fun ω ↦ (Real.sqrt (f ω)) ^ 2) = f := funext fun ω ↦ Real.sq_sqrt (hf0 ω)
  have hsq_int : Integrable (fun ω ↦ (Real.sqrt (f ω)) ^ 2) P := by simpa only [hsq_eq] using hf
  have hsq_le : (∫ ω, Real.sqrt (f ω) ∂P) ^ 2 ≤ ∫ ω, f ω ∂P := by
    have h1 := sq_integral_le_integral_sq hint_sqrt hsq_int
    simpa only [hsq_eq] using h1
  exact ⟨hint_sqrt, Real.le_sqrt_of_sq_le hsq_le⟩

end ProbOnly

/-- **Cauchy–Schwarz in L²(P):** for `u, v ∈ L²(P)`, `∫ u v ∂P ≤ √(∫ u^2 ∂P) * √(∫ v^2 ∂P)`
and similarly with absolute value. -/
lemma integral_mul_le_sqrt_mul_sqrt {u v : Ω → ℝ}
    (hu2 : Integrable (fun ω ↦ u ω ^ 2) P) (hv2 : Integrable (fun ω ↦ v ω ^ 2) P)
    (huv : Integrable (fun ω ↦ u ω * v ω) P) :
    |∫ ω, u ω * v ω ∂P| ≤ Real.sqrt (∫ ω, u ω ^ 2 ∂P) * Real.sqrt (∫ ω, v ω ^ 2 ∂P) := by
  let A : ℝ := ∫ ω, u ω ^ 2 ∂P
  let B : ℝ := ∫ ω, v ω ^ 2 ∂P
  let C : ℝ := ∫ ω, u ω * v ω ∂P
  have hA0 : 0 ≤ A := integral_nonneg fun ω ↦ sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun ω ↦ sq_nonneg _
  have hpoly : ∀ t : ℝ, 0 ≤ A - 2 * t * C + t ^ 2 * B := by
    intro t
    have h0 : 0 ≤ ∫ ω, (u ω - t * v ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have heq : (fun ω ↦ (u ω - t * v ω) ^ 2) =
        fun ω ↦ u ω ^ 2 - (2 * t) * (u ω * v ω) + t ^ 2 * v ω ^ 2 := by
      ext ω; ring
    have hsub : Integrable (fun ω ↦ u ω ^ 2 - (2 * t) * (u ω * v ω)) P :=
      hu2.sub (huv.const_mul (2 * t))
    rw [heq, integral_add hsub (hv2.const_mul (t ^ 2)), integral_sub hu2 (huv.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    dsimp only [A, B, C]
    linarith
  have hC_sq : C ^ 2 ≤ A * B := by
    rcases eq_or_lt_of_le hB0 with hB_eq | hB_pos
    · have hC0 : C = 0 := by
        by_contra hCne
        have hp := hpoly ((A + 1) / (2 * C))
        rw [← hB_eq, mul_zero, add_zero] at hp
        have hid : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by field_simp
        linarith
      simp [hC0, mul_nonneg hA0 hB0]
    · have hp := hpoly (C / B)
      have hmul := mul_le_mul_of_nonneg_left hp hB_pos.le
      have hid : B * (A - 2 * (C / B) * C + (C / B) ^ 2 * B) = A * B - C ^ 2 := by
        field_simp; ring
      linarith
  calc |C| ≤ Real.sqrt (A * B) := Real.abs_le_sqrt hC_sq
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA0 B

section HilbertL2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Integrability of `⟪u, v⟫` from square-integrability of `‖u‖` and `‖v‖`. -/
lemma integrable_inner_of_integrable_sq {u v : Ω → H}
    (hu_m : AEStronglyMeasurable u P) (hv_m : AEStronglyMeasurable v P)
    (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P) (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫) P := by
  refine ((hu2.add hv2).div_const 2).mono' (hu_m.inner hv_m) ?_
  filter_upwards with ω
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have hcs := abs_real_inner_le_norm (u ω) (v ω)
  linarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]

/-- **Cauchy–Schwarz in L²(P; H):** for `u, v ∈ L²(P; H)`,
`|∫ ⟪u, v⟫ ∂P| ≤ √(∫ ‖u‖^2 ∂P) * √(∫ ‖v‖^2 ∂P)`. -/
lemma integral_inner_le_sqrt_mul_sqrt {u v : Ω → H}
    (hu_m : AEStronglyMeasurable u P) (hv_m : AEStronglyMeasurable v P)
    (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P) (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P) :
    |∫ ω, ⟪u ω, v ω⟫ ∂P| ≤
      Real.sqrt (∫ ω, ‖u ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖v ω‖ ^ 2 ∂P) := by
  have huv_int := integrable_inner_of_integrable_sq hu_m hv_m hu2 hv2
  have hnorm_prod : Integrable (fun ω ↦ ‖u ω‖ * ‖v ω‖) P := by
    refine ((hu2.add hv2).div_const 2).mono' (hu_m.norm.mul hv_m.norm) ?_
    filter_upwards with ω
    simp only [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), Pi.add_apply]
    linarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]
  calc |∫ ω, ⟪u ω, v ω⟫ ∂P| = ‖∫ ω, ⟪u ω, v ω⟫ ∂P‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖⟪u ω, v ω⟫‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖u ω‖ * ‖v ω‖ ∂P := by
        refine integral_mono huv_int.norm hnorm_prod fun ω ↦ ?_
        exact norm_inner_le_norm _ _
    _ = |∫ ω, ‖u ω‖ * ‖v ω‖ ∂P| :=
        (abs_of_nonneg (integral_nonneg fun ω ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm
    _ ≤ Real.sqrt (∫ ω, ‖u ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖v ω‖ ^ 2 ∂P) :=
        integral_mul_le_sqrt_mul_sqrt hu2 hv2 hnorm_prod

/-- **Minkowski's inequality in L²(P; H):**
`√(∫ ‖u + v‖^2 ∂P) ≤ √(∫ ‖u‖^2 ∂P) + √(∫ ‖v‖^2 ∂P)`. -/
lemma sqrt_integral_norm_add_sq_le {u v : Ω → H}
    (hu_m : AEStronglyMeasurable u P) (hv_m : AEStronglyMeasurable v P)
    (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P) (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P) :
    Real.sqrt (∫ ω, ‖u ω + v ω‖ ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, ‖u ω‖ ^ 2 ∂P) + Real.sqrt (∫ ω, ‖v ω‖ ^ 2 ∂P) := by
  have hinner := integrable_inner_of_integrable_sq hu_m hv_m hu2 hv2
  have hcs := integral_inner_le_sqrt_mul_sqrt hu_m hv_m hu2 hv2
  have hexp : (fun ω ↦ ‖u ω + v ω‖ ^ 2) =
      fun ω ↦ ‖u ω‖ ^ 2 + 2 * ⟪u ω, v ω⟫ + ‖v ω‖ ^ 2 := by
    ext ω; exact norm_add_sq_real _ _
  have h12 : Integrable (fun ω ↦ ‖u ω‖ ^ 2 + 2 * ⟪u ω, v ω⟫) P :=
    hu2.add (hinner.const_mul 2)
  have hsum_eq : ∫ ω, ‖u ω + v ω‖ ^ 2 ∂P =
      (∫ ω, ‖u ω‖ ^ 2 ∂P) + 2 * (∫ ω, ⟪u ω, v ω⟫ ∂P) + (∫ ω, ‖v ω‖ ^ 2 ∂P) := by
    rw [hexp, integral_add h12 hv2, integral_add hu2 (hinner.const_mul 2), integral_const_mul]
  have hsq_le : ∫ ω, ‖u ω + v ω‖ ^ 2 ∂P ≤
      (Real.sqrt (∫ ω, ‖u ω‖ ^ 2 ∂P) + Real.sqrt (∫ ω, ‖v ω‖ ^ 2 ∂P)) ^ 2 := by
    have hA : Real.sqrt (∫ ω, ‖u ω‖ ^ 2 ∂P) ^ 2 = ∫ ω, ‖u ω‖ ^ 2 ∂P :=
      Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg _)
    have hB : Real.sqrt (∫ ω, ‖v ω‖ ^ 2 ∂P) ^ 2 = ∫ ω, ‖v ω‖ ^ 2 ∂P :=
      Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg _)
    have hC : ∫ ω, ⟪u ω, v ω⟫ ∂P ≤
        Real.sqrt (∫ ω, ‖u ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖v ω‖ ^ 2 ∂P) :=
      (le_abs_self _).trans hcs
    rw [hsum_eq]
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩

section CompleteProb

variable [CompleteSpace H] [IsProbabilityMeasure P]

/-- **Variance identity in L²(P; H):**
`∫ ‖X - E[X]‖^2 ∂P = ∫ ‖X‖^2 ∂P - ‖E[X]‖^2`. -/
lemma integral_norm_sub_mean_sq_eq {X : Ω → H} (hX : Integrable X P)
    (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P) :
    ∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 ∂P = (∫ ω, ‖X ω‖ ^ 2 ∂P) - ‖∫ ω, X ω ∂P‖ ^ 2 := by
  let μ : H := ∫ ω, X ω ∂P
  have hinter : ∫ ω, ⟪X ω, μ⟫ ∂P = ‖μ‖ ^ 2 := by
    have heq : (fun ω ↦ ⟪X ω, μ⟫) = fun ω ↦ (innerSL ℝ μ) (X ω) := by
      ext ω; rw [innerSL_apply_apply, real_inner_comm]
    rw [heq, (innerSL ℝ μ).integral_comp_comm hX, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hint_in : Integrable (fun ω ↦ ⟪X ω, μ⟫) P := by
    have heq : (fun ω ↦ ⟪X ω, μ⟫) = fun ω ↦ (innerSL ℝ μ) (X ω) := by
      ext ω; rw [innerSL_apply_apply, real_inner_comm]
    rw [heq]
    exact (innerSL ℝ μ).integrable_comp hX
  have hexp : (fun ω ↦ ‖X ω - μ‖ ^ 2) = fun ω ↦ ‖X ω‖ ^ 2 - 2 * ⟪X ω, μ⟫ + ‖μ‖ ^ 2 := by
    ext ω; rw [norm_sub_sq_real]
  have hsub : Integrable (fun ω ↦ ‖X ω‖ ^ 2 - 2 * ⟪X ω, μ⟫) P :=
    hX2.sub (hint_in.const_mul 2)
  rw [hexp, integral_add hsub (integrable_const _), integral_sub hX2 (hint_in.const_mul 2),
    integral_const_mul, hinter, integral_const]
  simp [μ]
  ring

/-- Centered inner product expectation against a constant vector vanishes:
`∫ ⟪w, X - E[X]⟫ ∂P = 0`. -/
lemma integral_const_inner_sub_mean_eq_zero (w : H) {X : Ω → H} (hX : Integrable X P) :
    ∫ ω, ⟪w, X ω - ∫ ω', X ω' ∂P⟫ ∂P = 0 := by
  have heq : (fun ω ↦ ⟪w, X ω - ∫ ω', X ω' ∂P⟫) =
      fun ω ↦ (innerSL ℝ w) (X ω - ∫ ω', X ω' ∂P) := by
    ext ω; simp [innerSL_apply_apply]
  have hX_sub : Integrable (fun ω ↦ X ω - ∫ ω', X ω' ∂P) P := hX.sub (integrable_const _)
  rw [heq, (innerSL ℝ w).integral_comp_comm hX_sub, integral_sub hX (integrable_const _),
    integral_const]
  simp

end CompleteProb

end HilbertL2

end ProbL2Measure

end ProbL2Inequalities

/-! ### Integrability of stochastic gradient mappings (Remark 1.3(i)) and optimality -/

section StochGradIntegrability

variable {H Ω Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
  [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]

namespace IsStochOracleBase

/-- Square-integrability and `L^1`-integrability of `uHat y (ζ ·) - ∇f y`. -/
theorem integrable_sq_sub_grad {f : H → ℝ} {g : H → EReal} {ζ : Ω → Z} {uHat : H → Z → H}
    {Δ Γ : Set ℝ} (h : IsStochOracleBase P f g ζ uHat Δ Γ) (y : H) :
    Integrable (fun ω ↦ ‖uHat y (ζ ω) - gradient f y‖ ^ 2) P ∧
      Integrable (fun ω ↦ uHat y (ζ ω) - gradient f y) P ∧
      Integrable (fun ω ↦ ‖uHat y (ζ ω) - gradient f y‖) P ∧
      ∫ ω, (uHat y (ζ ω) - gradient f y) ∂P = 0 := by
  have hm_u : AEStronglyMeasurable (fun ω ↦ uHat y (ζ ω)) P :=
    (h.measurable_uHat_comp y).stronglyMeasurable.aestronglyMeasurable
  have hm_sub : AEStronglyMeasurable (fun ω ↦ uHat y (ζ ω) - gradient f y) P :=
    hm_u.sub aestronglyMeasurable_const
  have hsq : Integrable (fun ω ↦ ‖uHat y (ζ ω) - gradient f y‖ ^ 2) P := by
    refine (((h.integrable_sq_uHat y).const_mul 2).add
      (integrable_const (2 * ‖gradient f y‖ ^ 2))).mono' (hm_sub.norm.pow 2) ?_
    filter_upwards with ω
    simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have h1 := norm_sub_le (uHat y (ζ ω)) (gradient f y)
    have h2 : (‖uHat y (ζ ω)‖ + ‖gradient f y‖) ^ 2 ≤
        2 * ‖uHat y (ζ ω)‖ ^ 2 + 2 * ‖gradient f y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖uHat y (ζ ω)‖ - ‖gradient f y‖)]
    nlinarith [norm_nonneg (uHat y (ζ ω) - gradient f y)]
  have hint_sub : Integrable (fun ω ↦ uHat y (ζ ω) - gradient f y) P :=
    (h.integrable_uHat y).sub (integrable_const _)
  have hint_norm : Integrable (fun ω ↦ ‖uHat y (ζ ω) - gradient f y‖) P := hint_sub.norm
  have hint_zero : ∫ ω, (uHat y (ζ ω) - gradient f y) ∂P = 0 := by
    rw [integral_sub (h.integrable_uHat y) (integrable_const _), h.integral_uHat y,
      integral_const]
    simp
  exact ⟨hsq, hint_sub, hint_norm, hint_zero⟩

/-- Under `IsStochOracleBase` and proper convex lower semicontinuous `g`,
`ω ↦ stochGradMap g uHat γ y (ζ ω)` is measurable, integrable, and square-integrable for every
`γ ∈ Γ` and `y : H`. -/
theorem integrable_sq_stochGradMap {f : H → ℝ} {g : H → EReal} {ζ : Ω → Z} {uHat : H → Z → H}
    {Δ Γ : Set ℝ} (h : IsStochOracleBase P f g ζ uHat Δ Γ)
    (hg_p : TauCeti.IsProper g) (hg_c : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_l : LowerSemicontinuous g) {γ : ℝ} (hγ : γ ∈ Γ) (y : H) :
    Measurable (fun ω ↦ stochGradMap g uHat γ y (ζ ω)) ∧
      Integrable (fun ω ↦ ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2) P ∧
      Integrable (fun ω ↦ stochGradMap g uHat γ y (ζ ω)) P := by
  have hγ_pos : 0 < γ := h.pos_of_mem_gamma hγ
  let γNN : ℝ≥0 := ⟨γ, hγ_pos.le⟩
  have hγNN : 0 < γNN := hγ_pos
  have hcont_prox : Continuous (TauCeti.proximalMap g γNN) :=
    (TauCeti.lipschitzWith_proximalMap hg_p hg_c hg_l hγNN).continuous
  have hmeas_u := h.measurable_uHat_comp y
  have heq : (fun ω ↦ stochGradMap g uHat γ y (ζ ω)) =
      fun ω ↦ γ⁻¹ • (y - TauCeti.proximalMap g γNN (y - γ • uHat y (ζ ω))) := by
    ext ω; exact stochGradMap_of_pos g uHat hγ_pos y (ζ ω)
  have hmeas_G : Measurable (fun ω ↦ stochGradMap g uHat γ y (ζ ω)) := by
    rw [heq]
    exact ((continuous_const.sub (hcont_prox.comp
      (continuous_const.sub (continuous_const.smul continuous_id)))).const_smul γ⁻¹).measurable.comp
      hmeas_u
  have hlip := TauCeti.lipschitzWith_proximalMap hg_p hg_c hg_l hγNN
  have hbound : ∀ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ≤
      ‖exactGradMap f g γ y‖ + ‖uHat y (ζ ω) - gradient f y‖ := by
    intro ω
    have hdiff : γ⁻¹ • (y - TauCeti.proximalMap g γNN (y - γ • uHat y (ζ ω))) -
        γ⁻¹ • (y - TauCeti.proximalMap g γNN (y - γ • gradient f y)) =
        γ⁻¹ • (TauCeti.proximalMap g γNN (y - γ • gradient f y) -
          TauCeti.proximalMap g γNN (y - γ • uHat y (ζ ω))) := by
      rw [← smul_sub]
      congr 1
      abel
    have hnorm_diff : ‖stochGradMap g uHat γ y (ζ ω) - exactGradMap f g γ y‖ ≤
        ‖uHat y (ζ ω) - gradient f y‖ := by
      rw [stochGradMap_of_pos g uHat hγ_pos y (ζ ω), exactGradMap_of_pos f g hγ_pos y, hdiff,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le)]
      have hdist := hlip.dist_le_mul (y - γ • gradient f y) (y - γ • uHat y (ζ ω))
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hdist
      have harg : (y - γ • gradient f y) - (y - γ • uHat y (ζ ω)) =
          γ • (uHat y (ζ ω) - gradient f y) := by rw [smul_sub]; abel
      rw [harg, norm_smul, Real.norm_of_nonneg hγ_pos.le] at hdist
      have hmul := mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hγ_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hγ_pos.ne', one_mul] at hmul
    calc ‖stochGradMap g uHat γ y (ζ ω)‖
        = ‖exactGradMap f g γ y + (stochGradMap g uHat γ y (ζ ω) - exactGradMap f g γ y)‖ := by
          congr 1; abel
      _ ≤ ‖exactGradMap f g γ y‖ + ‖stochGradMap g uHat γ y (ζ ω) - exactGradMap f g γ y‖ :=
          norm_add_le _ _
      _ ≤ ‖exactGradMap f g γ y‖ + ‖uHat y (ζ ω) - gradient f y‖ := by linarith
  have hErr := (h.integrable_sq_sub_grad y).1
  have hG_m : AEStronglyMeasurable (fun ω ↦ stochGradMap g uHat γ y (ζ ω)) P :=
    hmeas_G.stronglyMeasurable.aestronglyMeasurable
  have hsq : Integrable (fun ω ↦ ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2) P := by
    refine ((integrable_const (2 * ‖exactGradMap f g γ y‖ ^ 2)).add
      (hErr.const_mul 2)).mono' (hG_m.norm.pow 2) ?_
    filter_upwards with ω
    simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have h1 := hbound ω
    have h2 : (‖exactGradMap f g γ y‖ + ‖uHat y (ζ ω) - gradient f y‖) ^ 2 ≤
        2 * ‖exactGradMap f g γ y‖ ^ 2 + 2 * ‖uHat y (ζ ω) - gradient f y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖exactGradMap f g γ y‖ - ‖uHat y (ζ ω) - gradient f y‖)]
    nlinarith [norm_nonneg (stochGradMap g uHat γ y (ζ ω))]
  have hint : Integrable (fun ω ↦ stochGradMap g uHat γ y (ζ ω)) P := by
    refine ((hsq.add (integrable_const (1 : ℝ)))).mono' hG_m ?_
    filter_upwards with ω
    simp only [Pi.add_apply]
    nlinarith [norm_nonneg (stochGradMap g uHat γ y (ζ ω))]
  exact ⟨hmeas_G, hsq, hint⟩

/-- Measurability and square-integrability of the inexact stochastic gradient mapping
`ω ↦ γ⁻¹ • (y - p (y - γ • uHat y (ζ ω)))`. -/
theorem integrable_sq_inexactStochGradMap {f : H → ℝ} {g : H → EReal} {ζ : Ω → Z}
    {uHat : H → Z → H} {Δ Γ : Set ℝ} (h : IsStochOracleBase P f g ζ uHat Δ Γ)
    (hg_p : TauCeti.IsProper g) (hg_c : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_l : LowerSemicontinuous g) {γ δ : ℝ} (hγ : γ ∈ Γ) {p : H → H}
    (hp_m : Measurable p) (hp_prox : ∀ z : H, IsInexactProx (fun w ↦ (γ : EReal) * g w) z (p z) δ)
    (y : H) :
    Measurable (fun ω ↦ γ⁻¹ • (y - p (y - γ • uHat y (ζ ω)))) ∧
      Integrable (fun ω ↦ ‖γ⁻¹ • (y - p (y - γ • uHat y (ζ ω)))‖ ^ 2) P ∧
      Integrable (fun ω ↦ γ⁻¹ • (y - p (y - γ • uHat y (ζ ω)))) P := by
  have hγ_pos : 0 < γ := h.pos_of_mem_gamma hγ
  have hmeas : Measurable (fun ω ↦ γ⁻¹ • (y - p (y - γ • uHat y (ζ ω)))) :=
    (measurable_const.sub (hp_m.comp (measurable_const.sub
      ((h.measurable_uHat_comp y).const_smul γ)))).const_smul γ⁻¹
  obtain ⟨_, hG2, _⟩ := h.integrable_sq_stochGradMap hg_p hg_c hg_l hγ y
  have hdiff_bound : ∀ ω, ‖γ⁻¹ • (y - p (y - γ • uHat y (ζ ω))) -
      stochGradMap g uHat γ y (ζ ω)‖ ≤ δ / γ := by
    intro ω
    rw [stochGradMap_of_pos g uHat hγ_pos y (ζ ω)]
    have hid : γ⁻¹ • (y - p (y - γ • uHat y (ζ ω))) -
        γ⁻¹ • (y - TauCeti.proximalMap g (⟨γ, hγ_pos.le⟩ : ℝ≥0) (y - γ • uHat y (ζ ω))) =
        γ⁻¹ • (TauCeti.proximalMap g (⟨γ, hγ_pos.le⟩ : ℝ≥0) (y - γ • uHat y (ζ ω)) -
          p (y - γ • uHat y (ζ ω))) := by
      rw [← smul_sub]; congr 1; abel
    rw [hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le), norm_sub_rev,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (inexactProx_scaled_norm_sub_le hg_p hg_c hg_l hγ_pos (hp_prox _))
      (inv_nonneg.mpr hγ_pos.le)
  have hm_GD : AEStronglyMeasurable (fun ω ↦ γ⁻¹ • (y - p (y - γ • uHat y (ζ ω)))) P :=
    hmeas.stronglyMeasurable.aestronglyMeasurable
  have hsq : Integrable (fun ω ↦ ‖γ⁻¹ • (y - p (y - γ • uHat y (ζ ω)))‖ ^ 2) P := by
    refine ((hG2.const_mul 2).add (integrable_const (2 * (δ / γ) ^ 2))).mono'
      (hm_GD.norm.pow 2) ?_
    filter_upwards with ω
    simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have htri : ‖γ⁻¹ • (y - p (y - γ • uHat y (ζ ω)))‖ ≤
        ‖stochGradMap g uHat γ y (ζ ω)‖ + δ / γ := by
      have hid := norm_add_le (stochGradMap g uHat γ y (ζ ω))
        (γ⁻¹ • (y - p (y - γ • uHat y (ζ ω))) - stochGradMap g uHat γ y (ζ ω))
      have heq : stochGradMap g uHat γ y (ζ ω) +
          (γ⁻¹ • (y - p (y - γ • uHat y (ζ ω))) - stochGradMap g uHat γ y (ζ ω)) =
          γ⁻¹ • (y - p (y - γ • uHat y (ζ ω))) := by abel
      rw [heq] at hid
      linarith [hdiff_bound ω]
    have h2 : (‖stochGradMap g uHat γ y (ζ ω)‖ + δ / γ) ^ 2 ≤
        2 * ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 + 2 * (δ / γ) ^ 2 := by
      nlinarith [sq_nonneg (‖stochGradMap g uHat γ y (ζ ω)‖ - δ / γ)]
    nlinarith [norm_nonneg (γ⁻¹ • (y - p (y - γ • uHat y (ζ ω))))]
  have hint : Integrable (fun ω ↦ γ⁻¹ • (y - p (y - γ • uHat y (ζ ω)))) P := by
    refine (hsq.add (integrable_const (1 : ℝ))).mono' hm_GD ?_
    filter_upwards with ω
    simp only [Pi.add_apply]
    nlinarith [norm_nonneg (γ⁻¹ • (y - p (y - γ • uHat y (ζ ω))))]
  exact ⟨hmeas, hsq, hint⟩

end IsStochOracleBase

end StochGradIntegrability

section OptGradMapZero

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `y ∈ optSet f g` under `IsCompositeAssump` and `γ > 0`, then `exactGradMap f g γ y = 0`. -/
theorem exactGradMap_eq_zero_of_mem_optSet {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {γ : ℝ} (hγ : 0 < γ) {y : H} (hy : y ∈ optSet f g) :
    exactGradMap f g γ y = 0 := by
  let γNN : ℝ≥0 := Real.toNNReal γ
  have hγNN : 0 < γNN := Real.toNNReal_pos.mpr hγ
  have htfae := TauCeti.proxGradStep_fixedPoint_tfae hF.proper_g hF.lsc_g hF.convex_g hγNN
    hF.convex_f (fun x ↦ hF.smooth_f.hasFDerivAt x) y
  have hmin : ∀ z : H, TauCeti.erealCompositeObj f g y ≤ TauCeti.erealCompositeObj f g z :=
    fun z ↦ (mem_optSet_iff.mp hy) (mem_univ z)
  rw [exactGradMap_def]
  exact (htfae.out 4 2).mp hmin

end OptGradMapZero

/-! ### Lemma 3.12 -/

section Lemma312

variable {H Ω Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
  [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]

/-- For `D = Ĝ_γ(y, ζ) - G_γ(y)` and `Err = û(y, ζ) - ∇f(y)`,
`E[‖D‖^2] ≤ E[⟪D, Err⟫] = E[⟪Ĝ_γ(y, ζ), Err⟫] ≤ E[‖Err‖^2]`. -/
theorem stochGradMap_inner_err_sandwich {f : H → ℝ} {g : H → EReal} {ζ : Ω → Z}
    {uHat : H → Z → H} {Δ Γ : Set ℝ} (h : IsStochOracleBase P f g ζ uHat Δ Γ)
    (hg_p : TauCeti.IsProper g) (hg_c : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_l : LowerSemicontinuous g) {γ : ℝ} (hγ : γ ∈ Γ) (y : H) :
    let D : Ω → H := fun ω ↦ stochGradMap g uHat γ y (ζ ω) - exactGradMap f g γ y
    let Err : Ω → H := fun ω ↦ uHat y (ζ ω) - gradient f y
    (∫ ω, ‖D ω‖ ^ 2 ∂P ≤ ∫ ω, ⟪D ω, Err ω⟫ ∂P) ∧
      (∫ ω, ⟪D ω, Err ω⟫ ∂P = ∫ ω, ⟪stochGradMap g uHat γ y (ζ ω), Err ω⟫ ∂P) ∧
      (∫ ω, ⟪stochGradMap g uHat γ y (ζ ω), Err ω⟫ ∂P ≤ ∫ ω, ‖Err ω‖ ^ 2 ∂P) := by
  intro D Err
  have hγ_pos : 0 < γ := h.pos_of_mem_gamma hγ
  let γNN : ℝ≥0 := ⟨γ, hγ_pos.le⟩
  have hγNN : 0 < γNN := hγ_pos
  obtain ⟨hErr2, hErr_int, _, hErr_zero⟩ := h.integrable_sq_sub_grad y
  obtain ⟨hGm, hG2, _⟩ := h.integrable_sq_stochGradMap hg_p hg_c hg_l hγ y
  have hm_G : AEStronglyMeasurable (fun ω ↦ stochGradMap g uHat γ y (ζ ω)) P :=
    hGm.stronglyMeasurable.aestronglyMeasurable
  have hm_D : AEStronglyMeasurable D P := hm_G.sub aestronglyMeasurable_const
  have hm_Err : AEStronglyMeasurable Err P := hErr_int.aestronglyMeasurable
  have hD2 : Integrable (fun ω ↦ ‖D ω‖ ^ 2) P := by
    refine ((hG2.const_mul 2).add (integrable_const (2 * ‖exactGradMap f g γ y‖ ^ 2))).mono'
      (hm_D.norm.pow 2) ?_
    filter_upwards with ω
    simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have h1 := norm_sub_le (stochGradMap g uHat γ y (ζ ω)) (exactGradMap f g γ y)
    have h2 : (‖stochGradMap g uHat γ y (ζ ω)‖ + ‖exactGradMap f g γ y‖) ^ 2 ≤
        2 * ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 + 2 * ‖exactGradMap f g γ y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖stochGradMap g uHat γ y (ζ ω)‖ - ‖exactGradMap f g γ y‖)]
    nlinarith [norm_nonneg (D ω)]
  have hDE_int : Integrable (fun ω ↦ ⟪D ω, Err ω⟫) P :=
    integrable_inner_of_integrable_sq hm_D hm_Err hD2 hErr2
  have hGE_int : Integrable (fun ω ↦ ⟪stochGradMap g uHat γ y (ζ ω), Err ω⟫) P :=
    integrable_inner_of_integrable_sq hm_G hm_Err hG2 hErr2
  have hpt : ∀ ω, ‖D ω‖ ^ 2 ≤ ⟪D ω, Err ω⟫ := by
    intro ω
    dsimp only [D, Err]
    rw [stochGradMap_of_pos g uHat hγ_pos y (ζ ω), exactGradMap_of_pos f g hγ_pos y]
    have hid : γ⁻¹ • (y - TauCeti.proximalMap g γNN (y - γ • uHat y (ζ ω))) -
        γ⁻¹ • (y - TauCeti.proximalMap g γNN (y - γ • gradient f y)) =
        γ⁻¹ • (TauCeti.proximalMap g γNN (y - γ • gradient f y) -
          TauCeti.proximalMap g γNN (y - γ • uHat y (ζ ω))) := by
      rw [← smul_sub]; congr 1; abel
    rw [hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le), mul_pow,
      real_inner_smul_left]
    have hfirm := TauCeti.norm_proximalMap_sub_sq_le_inner hg_p hg_c hg_l hγNN
      (y - γ • gradient f y) (y - γ • uHat y (ζ ω))
    have harg : (y - γ • gradient f y) - (y - γ • uHat y (ζ ω)) =
        γ • (uHat y (ζ ω) - gradient f y) := by
      rw [smul_sub]; abel
    rw [harg, real_inner_smul_right] at hfirm
    have hmul := mul_le_mul_of_nonneg_left hfirm (sq_nonneg γ⁻¹)
    have hL : (γ⁻¹) ^ 2 * ‖TauCeti.proximalMap g γNN (y - γ • gradient f y) -
        TauCeti.proximalMap g γNN (y - γ • uHat y (ζ ω))‖ ^ 2 =
        (γ⁻¹) ^ 2 * ‖TauCeti.proximalMap g γNN (y - γ • gradient f y) -
          TauCeti.proximalMap g γNN (y - γ • uHat y (ζ ω))‖ ^ 2 := rfl
    have hR : (γ⁻¹) ^ 2 * (γ * ⟪TauCeti.proximalMap g γNN (y - γ • gradient f y) -
        TauCeti.proximalMap g γNN (y - γ • uHat y (ζ ω)), uHat y (ζ ω) - gradient f y⟫) =
        γ⁻¹ * ⟪TauCeti.proximalMap g γNN (y - γ • gradient f y) -
          TauCeti.proximalMap g γNN (y - γ • uHat y (ζ ω)), uHat y (ζ ω) - gradient f y⟫ := by
      field_simp [hγ_pos.ne']
    linarith
  have hfirst : ∫ ω, ‖D ω‖ ^ 2 ∂P ≤ ∫ ω, ⟪D ω, Err ω⟫ ∂P :=
    integral_mono hD2 hDE_int hpt
  have hmid : ∫ ω, ⟪D ω, Err ω⟫ ∂P = ∫ ω, ⟪stochGradMap g uHat γ y (ζ ω), Err ω⟫ ∂P := by
    have heq_sub : (fun ω ↦ ⟪D ω, Err ω⟫) =
        fun ω ↦ ⟪stochGradMap g uHat γ y (ζ ω), Err ω⟫ - ⟪exactGradMap f g γ y, Err ω⟫ := by
      ext ω; dsimp only [D]; rw [inner_sub_left]
    have hconst_int : Integrable (fun ω ↦ ⟪exactGradMap f g γ y, Err ω⟫) P := by
      have heq_f : (fun ω ↦ ⟪exactGradMap f g γ y, Err ω⟫) =
          fun ω ↦ (innerSL ℝ (exactGradMap f g γ y)) (Err ω) := by
        ext ω; simp [innerSL_apply_apply]
      rw [heq_f]
      exact (innerSL ℝ (exactGradMap f g γ y)).integrable_comp hErr_int
    have hzero_in : ∫ ω, ⟪exactGradMap f g γ y, Err ω⟫ ∂P = 0 := by
      have heq_f : (fun ω ↦ ⟪exactGradMap f g γ y, Err ω⟫) =
          fun ω ↦ (innerSL ℝ (exactGradMap f g γ y)) (Err ω) := by
        ext ω; simp [innerSL_apply_apply]
      rw [heq_f, (innerSL ℝ (exactGradMap f g γ y)).integral_comp_comm hErr_int, hErr_zero,
        map_zero]
    rw [heq_sub, integral_sub hGE_int hconst_int, hzero_in, sub_zero]
  have hlast : ∫ ω, ⟪stochGradMap g uHat γ y (ζ ω), Err ω⟫ ∂P ≤ ∫ ω, ‖Err ω‖ ^ 2 ∂P := by
    have hcs := (le_abs_self _).trans (integral_inner_le_sqrt_mul_sqrt hm_D hm_Err hD2 hErr2)
    have hle_sqrt : Real.sqrt (∫ ω, ‖D ω‖ ^ 2 ∂P) ≤
        Real.sqrt (∫ ω, ⟪D ω, Err ω⟫ ∂P) := Real.sqrt_le_sqrt hfirst
    have hDE_nonneg : 0 ≤ ∫ ω, ⟪D ω, Err ω⟫ ∂P :=
      (integral_nonneg fun ω ↦ sq_nonneg (‖D ω‖)).trans hfirst
    rw [← hmid]
    rcases eq_or_lt_of_le hDE_nonneg with h0 | hpos
    · rw [← h0]; exact integral_nonneg fun ω ↦ sq_nonneg _
    · have hprod : ∫ ω, ⟪D ω, Err ω⟫ ∂P ≤
          Real.sqrt (∫ ω, ⟪D ω, Err ω⟫ ∂P) * Real.sqrt (∫ ω, ‖Err ω‖ ^ 2 ∂P) := by
        calc ∫ ω, ⟪D ω, Err ω⟫ ∂P
            ≤ Real.sqrt (∫ ω, ‖D ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖Err ω‖ ^ 2 ∂P) := hcs
          _ ≤ Real.sqrt (∫ ω, ⟪D ω, Err ω⟫ ∂P) * Real.sqrt (∫ ω, ‖Err ω‖ ^ 2 ∂P) :=
              mul_le_mul_of_nonneg_right hle_sqrt (Real.sqrt_nonneg _)
      have hsq_pos : 0 < Real.sqrt (∫ ω, ⟪D ω, Err ω⟫ ∂P) := Real.sqrt_pos.mpr hpos
      have hsqrt_le : Real.sqrt (∫ ω, ⟪D ω, Err ω⟫ ∂P) ≤ Real.sqrt (∫ ω, ‖Err ω‖ ^ 2 ∂P) := by
        have hself : ∫ ω, ⟪D ω, Err ω⟫ ∂P =
            Real.sqrt (∫ ω, ⟪D ω, Err ω⟫ ∂P) * Real.sqrt (∫ ω, ⟪D ω, Err ω⟫ ∂P) :=
          (Real.mul_self_sqrt hDE_nonneg).symm
        conv_lhs at hprod => rw [hself]
        exact le_of_mul_le_mul_left hprod hsq_pos
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rwa [Real.sq_sqrt hDE_nonneg, Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg _)] at hsq
  exact ⟨hfirst, hmid, hlast⟩

/-- Under `IsCompositeAssump` and `IsStochOracleAssump`, every minimizer `y ∈ optSet f g`
satisfies `∫ ‖Ĝ_γ(y, ζ)‖^2 ∂P ≤ ρ * σ^2`. -/
theorem stochGradMap_sq_integral_le_of_mem_optSet {L : ℝ} {f : H → ℝ} {g : H → EReal}
    {ζ : Ω → Z} {uHat : H → Z → H} {Δ Γ : Set ℝ} {ρ σ τ χ : ℝ}
    (hF : IsCompositeAssump L f g) (hass : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ)
    {γ : ℝ} (hγ : γ ∈ Γ) {y : H} (hy : y ∈ optSet f g) :
    ∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P ≤ ρ * σ ^ 2 := by
  have hγ_pos : 0 < γ := hass.base.pos_of_mem_gamma hγ
  have hG0 : exactGradMap f g γ y = 0 := exactGradMap_eq_zero_of_mem_optSet hF hγ_pos hy
  have hs := stochGradMap_inner_err_sandwich hass.base hF.proper_g hF.convex_g hF.lsc_g hγ y
  have hD_eq : ∀ ω, stochGradMap g uHat γ y (ζ ω) - exactGradMap f g γ y =
      stochGradMap g uHat γ y (ζ ω) := fun ω ↦ by simp [hG0]
  have hs1 : ∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P ≤
      ∫ ω, ⟪stochGradMap g uHat γ y (ζ ω) - exactGradMap f g γ y,
        uHat y (ζ ω) - gradient f y⟫ ∂P := by
    simpa only [hD_eq] using hs.1
  have h1 : ∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P ≤
      ∫ ω, ⟪stochGradMap g uHat γ y (ζ ω), uHat y (ζ ω) - gradient f y⟫ ∂P :=
    hs1.trans_eq hs.2.1
  have h2 := hass.growth_bound hγ y
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hass.one_le_rho
  have hinv_le : ρ⁻¹ * ∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P ≤ σ ^ 2 := by
    linarith [show (1 - ρ⁻¹) * ∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P + σ ^ 2 =
      ∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P -
        ρ⁻¹ * ∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P + σ ^ 2 by ring]
  have hmul := mul_le_mul_of_nonneg_left hinv_le hρ_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul] at hmul

/-- For any measurable `δ`-inexact proximal map `p : H → H` (`(δ, γ) ∈ Δ × Γ`) and
`GDelta ω = γ⁻¹ • (y - p (y - γ • uHat y (ζ ω)))`, setting `ϑ = 1 - ρ⁻¹`, `A = 2 ϑ + τ`, and
`B = ϑ + τ`, we have
`∫ ⟪GDelta, Err⟫ ∂P ≤ ϑ ∫ ‖GDelta‖^2 ∂P + (A δ / γ) √(∫ ‖GDelta‖^2 ∂P) + B δ^2 / γ^2 +`
`σ^2 + χ δ / γ`. -/
theorem inexactStochGradMap_inner_err_bound {f : H → ℝ} {g : H → EReal} {ζ : Ω → Z}
    {uHat : H → Z → H} {Δ Γ : Set ℝ} {ρ σ τ χ : ℝ}
    (hass : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ)
    (hg_p : TauCeti.IsProper g) (hg_c : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_l : LowerSemicontinuous g) {δ γ : ℝ} (hδ : δ ∈ Δ) (hγ : γ ∈ Γ) {p : H → H}
    (hp_m : Measurable p) (hp_prox : ∀ z : H, IsInexactProx (fun w ↦ (γ : EReal) * g w) z (p z) δ)
    (y : H) :
    let GDelta : Ω → H := fun ω ↦ γ⁻¹ • (y - p (y - γ • uHat y (ζ ω)))
    let Err : Ω → H := fun ω ↦ uHat y (ζ ω) - gradient f y
    let ϑ : ℝ := 1 - ρ⁻¹
    let A : ℝ := 2 * ϑ + τ
    let B : ℝ := ϑ + τ
    ∫ ω, ⟪GDelta ω, Err ω⟫ ∂P ≤
      ϑ * (∫ ω, ‖GDelta ω‖ ^ 2 ∂P) + (A * δ / γ) * Real.sqrt (∫ ω, ‖GDelta ω‖ ^ 2 ∂P) +
        (B * δ ^ 2 / γ ^ 2) + σ ^ 2 + χ * δ / γ := by
  intro GDelta Err ϑ A B
  have hδ0 : 0 ≤ δ := hass.base.nonneg_of_mem_delta hδ
  have hγ_pos : 0 < γ := hass.base.pos_of_mem_gamma hγ
  have hϑ0 : 0 ≤ ϑ := by
    dsimp only [ϑ]
    linarith [inv_le_one_of_one_le₀ hass.one_le_rho]
  have hτ0 : 0 ≤ τ := hass.nonneg_tau
  obtain ⟨hErr2, hErr_int, hErr_norm_int, _⟩ := hass.base.integrable_sq_sub_grad y
  obtain ⟨hGm, hG2, _⟩ := hass.base.integrable_sq_stochGradMap hg_p hg_c hg_l hγ y
  obtain ⟨hGDm, hGD2, _⟩ := hass.base.integrable_sq_inexactStochGradMap hg_p hg_c hg_l hγ hp_m
    hp_prox y
  let G : Ω → H := fun ω ↦ stochGradMap g uHat γ y (ζ ω)
  let d : Ω → H := fun ω ↦
    p (y - γ • uHat y (ζ ω)) - TauCeti.proximalMap g (⟨γ, hγ_pos.le⟩ : ℝ≥0) (y - γ • uHat y (ζ ω))
  have hd_norm : ∀ ω, ‖d ω‖ ≤ δ := fun ω ↦
    inexactProx_scaled_norm_sub_le hg_p hg_c hg_l hγ_pos (hp_prox _)
  have hGDelta_eq : ∀ ω, GDelta ω = G ω - γ⁻¹ • d ω := fun ω ↦ by
    dsimp only [GDelta, G, d]
    rw [stochGradMap_of_pos g uHat hγ_pos y (ζ ω), ← smul_sub]
    congr 1; abel
  have hG_eq : ∀ ω, G ω = GDelta ω + γ⁻¹ • d ω := fun ω ↦ by
    rw [hGDelta_eq ω]; abel
  have hm_G : AEStronglyMeasurable G P := hGm.stronglyMeasurable.aestronglyMeasurable
  have hm_GD : AEStronglyMeasurable GDelta P := hGDm.stronglyMeasurable.aestronglyMeasurable
  have hm_Err : AEStronglyMeasurable Err P := hErr_int.aestronglyMeasurable
  have hm_d : AEStronglyMeasurable (fun ω ↦ γ⁻¹ • d ω) P := by
    have heq : (fun ω ↦ γ⁻¹ • d ω) = fun ω ↦ G ω - GDelta ω := by
      ext ω; rw [hGDelta_eq ω]; abel
    rw [heq]
    exact hm_G.sub hm_GD
  have hd2 : Integrable (fun ω ↦ ‖γ⁻¹ • d ω‖ ^ 2) P := by
    refine (integrable_const ((δ / γ) ^ 2)).mono' (hm_d.norm.pow 2) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le), ← div_eq_inv_mul]
    have h0 : 0 ≤ ‖d ω‖ / γ := div_nonneg (norm_nonneg _) hγ_pos.le
    exact pow_le_pow_left₀ h0 (div_le_div_of_nonneg_right (hd_norm ω) hγ_pos.le) 2
  have hGE_int : Integrable (fun ω ↦ ⟪G ω, Err ω⟫) P :=
    integrable_inner_of_integrable_sq hm_G hm_Err hG2 hErr2
  have hdE_int : Integrable (fun ω ↦ ⟪γ⁻¹ • d ω, Err ω⟫) P :=
    integrable_inner_of_integrable_sq hm_d hm_Err hd2 hErr2
  have hsplit_int : ∫ ω, ⟪GDelta ω, Err ω⟫ ∂P =
      ∫ ω, ⟪G ω, Err ω⟫ ∂P - ∫ ω, ⟪γ⁻¹ • d ω, Err ω⟫ ∂P := by
    have heq : (fun ω ↦ ⟪GDelta ω, Err ω⟫) = fun ω ↦ ⟪G ω, Err ω⟫ - ⟪γ⁻¹ • d ω, Err ω⟫ := by
      ext ω; rw [hGDelta_eq ω, inner_sub_left]
    rw [heq, integral_sub hGE_int hdE_int]
  have hdE_bound : -∫ ω, ⟪γ⁻¹ • d ω, Err ω⟫ ∂P ≤ (δ / γ) * ∫ ω, ‖Err ω‖ ∂P := by
    have hpt : ∀ ω, -⟪γ⁻¹ • d ω, Err ω⟫ ≤ (δ / γ) * ‖Err ω‖ := fun ω ↦ by
      calc -⟪γ⁻¹ • d ω, Err ω⟫ ≤ |⟪γ⁻¹ • d ω, Err ω⟫| := neg_le_abs _
        _ ≤ ‖γ⁻¹ • d ω‖ * ‖Err ω‖ := abs_real_inner_le_norm _ _
        _ ≤ (δ / γ) * ‖Err ω‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le), ← div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hd_norm ω) hγ_pos.le)
              (norm_nonneg _)
    calc -∫ ω, ⟪γ⁻¹ • d ω, Err ω⟫ ∂P = ∫ ω, -⟪γ⁻¹ • d ω, Err ω⟫ ∂P := (integral_neg _).symm
      _ ≤ ∫ ω, (δ / γ) * ‖Err ω‖ ∂P :=
          integral_mono hdE_int.neg (hErr_norm_int.const_mul (δ / γ)) hpt
      _ = (δ / γ) * ∫ ω, ‖Err ω‖ ∂P := integral_const_mul _ _
  have hG_growth : ∫ ω, ⟪G ω, Err ω⟫ ∂P ≤ ϑ * (∫ ω, ‖G ω‖ ^ 2 ∂P) + σ ^ 2 :=
    hass.growth_bound hγ y
  have hErr_growth : (δ / γ) * ∫ ω, ‖Err ω‖ ∂P ≤
      (δ / γ) * (τ * Real.sqrt (∫ ω, ‖G ω‖ ^ 2 ∂P) + χ) := by
    have hvi := hass.delta_norm_bound hγ hδ y
    have hdiv := div_le_div_of_nonneg_right hvi hγ_pos.le
    simpa only [mul_div_assoc', div_mul_eq_mul_div] using hdiv
  have hmink : Real.sqrt (∫ ω, ‖G ω‖ ^ 2 ∂P) ≤ Real.sqrt (∫ ω, ‖GDelta ω‖ ^ 2 ∂P) + δ / γ := by
    have heq_G : G = fun ω ↦ GDelta ω + γ⁻¹ • d ω := funext hG_eq
    rw [heq_G]
    have hm := sqrt_integral_norm_add_sq_le hm_GD hm_d hGD2 hd2
    have hd_sq_le : ∫ ω, ‖γ⁻¹ • d ω‖ ^ 2 ∂P ≤ (δ / γ) ^ 2 := by
      have hpt : ∀ ω, ‖γ⁻¹ • d ω‖ ^ 2 ≤ (δ / γ) ^ 2 := fun ω ↦ by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ_pos.le), ← div_eq_inv_mul]
        exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hγ_pos.le)
          (div_le_div_of_nonneg_right (hd_norm ω) hγ_pos.le) 2
      exact (integral_mono hd2 (integrable_const _) hpt).trans (by simp)
    have hsqrt_d : Real.sqrt (∫ ω, ‖γ⁻¹ • d ω‖ ^ 2 ∂P) ≤ δ / γ :=
      (Real.sqrt_le_sqrt hd_sq_le).trans_eq (Real.sqrt_sq (div_nonneg hδ0 hγ_pos.le))
    linarith
  let a : ℝ := Real.sqrt (∫ ω, ‖GDelta ω‖ ^ 2 ∂P)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hG2_nonneg : 0 ≤ ∫ ω, ‖G ω‖ ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hG_sq_le : ∫ ω, ‖G ω‖ ^ 2 ∂P ≤ (a + δ / γ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmink 2
    rwa [Real.sq_sqrt hG2_nonneg] at hsq
  have hGD_sq : a ^ 2 = ∫ ω, ‖GDelta ω‖ ^ 2 ∂P :=
    Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg _)
  calc ∫ ω, ⟪GDelta ω, Err ω⟫ ∂P
      = ∫ ω, ⟪G ω, Err ω⟫ ∂P - ∫ ω, ⟪γ⁻¹ • d ω, Err ω⟫ ∂P := hsplit_int
    _ ≤ ϑ * (∫ ω, ‖G ω‖ ^ 2 ∂P) + σ ^ 2 +
          (δ / γ) * (τ * Real.sqrt (∫ ω, ‖G ω‖ ^ 2 ∂P) + χ) := by linarith
    _ ≤ ϑ * (a + δ / γ) ^ 2 + σ ^ 2 + (δ / γ) * (τ * (a + δ / γ) + χ) := by
        have h1 : ϑ * (∫ ω, ‖G ω‖ ^ 2 ∂P) ≤ ϑ * (a + δ / γ) ^ 2 :=
          mul_le_mul_of_nonneg_left hG_sq_le hϑ0
        have h2 : (δ / γ) * (τ * Real.sqrt (∫ ω, ‖G ω‖ ^ 2 ∂P) + χ) ≤
            (δ / γ) * (τ * (a + δ / γ) + χ) :=
          mul_le_mul_of_nonneg_left
            (by linarith [mul_le_mul_of_nonneg_left hmink hτ0]) (div_nonneg hδ0 hγ_pos.le)
        linarith
    _ = ϑ * a ^ 2 + (A * δ / γ) * a + (B * δ ^ 2 / γ ^ 2) + σ ^ 2 + χ * δ / γ := by
        dsimp only [A, B]; ring
    _ = ϑ * (∫ ω, ‖GDelta ω‖ ^ 2 ∂P) + (A * δ / γ) * a +
          (B * δ ^ 2 / γ ^ 2) + σ ^ 2 + χ * δ / γ := by
        rw [hGD_sq]

end Lemma312

/-! ### Remark 1.4 (`\label{rmk:ass2}`, items (ii)–(v) and Appendix A) -/

section Remark13Min

variable {H Ω Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- When `Δ = {0}`, the `δ`-weighted first-moment bound on `‖uHat y (ζ ·) - gradient f y‖` holds
trivially. -/
theorem isStochOracleAssump_vi_singleton_zero {f : H → ℝ} {g : H → EReal} {ζ : Ω → Z}
    {uHat : H → Z → H} {Γ : Set ℝ} (τ χ : ℝ) :
    ∀ γ ∈ Γ, ∀ δ ∈ ({0} : Set ℝ), ∀ y : H,
      δ * (∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P) ≤
        δ * (τ * Real.sqrt (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) + χ) := by
  intro _ _ δ hδ _
  rw [mem_singleton_iff.mp hδ]
  simp

/-- If `Δ ⊆ [0, ∞)` contains a strictly positive tolerance, the `δ`-weighted first-moment bound is
equivalent to the unscaled first-moment bound on `‖uHat y (ζ ·) - gradient f y‖`. -/
theorem isStochOracleAssump_vi_iff_of_pos_mem {f : H → ℝ} {g : H → EReal} {ζ : Ω → Z}
    {uHat : H → Z → H} {Δ Γ : Set ℝ} (hΔ_nonneg : ∀ δ ∈ Δ, 0 ≤ δ)
    (hΔ_pos : ∃ δ ∈ Δ, 0 < δ) (τ χ : ℝ) :
    (∀ γ ∈ Γ, ∀ δ ∈ Δ, ∀ y : H,
      δ * (∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P) ≤
        δ * (τ * Real.sqrt (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) + χ)) ↔
      (∀ γ ∈ Γ, ∀ y : H,
        ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P ≤
          τ * Real.sqrt (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) + χ) := by
  constructor
  · intro h γ hγ y
    obtain ⟨δ, hδ, hδ_pos⟩ := hΔ_pos
    exact le_of_mul_le_mul_left (h γ hγ δ hδ y) hδ_pos
  · intro h γ hγ δ hδ y
    exact mul_le_mul_of_nonneg_left (h γ hγ y) (hΔ_nonneg δ hδ)

end Remark13Min

section Remark13

variable {H Ω Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
  [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Interpolation properties at `σ = 0`:** when `σ = 0` and `xStar ∈ optSet f g`,
`stochGradMap g uHat γ xStar (ζ ω) = 0` almost surely (hence `xStar ∈ optSet (fHat · (ζ ω)) g`
almost surely whenever `uHat x z = ∇_1 fHat(x, z)` for convex differentiable sample losses `fHat`).
Moreover, if `∃ δ ∈ Δ, 0 < δ`, then `E[‖û(x_*, ζ) - ∇f(x_*)‖] ≤ τ √ρ σ + χ` (so
`û(x_*, ζ) = ∇f(x_*)` almost surely when `σ = χ = 0`). -/
theorem sampleLoss_interpolation_of_zero_sigma {L : ℝ} {f : H → ℝ} {g : H → EReal}
    {ζ : Ω → Z} {uHat : H → Z → H} {Δ Γ : Set ℝ} {ρ σ τ χ : ℝ}
    (hF : IsCompositeAssump L f g) (hass : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ)
    {γ : ℝ} (hγ : γ ∈ Γ) {xStar : H} (hxStar : xStar ∈ optSet f g) :
    (σ = 0 → ∀ᵐ ω ∂P, stochGradMap g uHat γ xStar (ζ ω) = 0) ∧
      (∀ fHat : H → Z → ℝ, (∀ z, ConvexOn ℝ univ (fun w ↦ fHat w z)) →
        (∀ z x, HasFDerivAt (fun w ↦ fHat w z) (innerSL ℝ (uHat x z)) x) →
        σ = 0 → ∀ᵐ ω ∂P, xStar ∈ optSet (fun w ↦ fHat w (ζ ω)) g) ∧
      ((∃ δ ∈ Δ, 0 < δ) →
        ∫ ω, ‖uHat xStar (ζ ω) - gradient f xStar‖ ∂P ≤ τ * Real.sqrt ρ * σ + χ) ∧
      ((∃ δ ∈ Δ, 0 < δ) → σ = 0 → χ = 0 →
        ∀ᵐ ω ∂P, uHat xStar (ζ ω) = gradient f xStar) := by
  have hγ_pos : 0 < γ := hass.base.pos_of_mem_gamma hγ
  have hG_zero : σ = 0 → ∀ᵐ ω ∂P, stochGradMap g uHat γ xStar (ζ ω) = 0 := by
    intro hσ0
    have hle := stochGradMap_sq_integral_le_of_mem_optSet hF hass hγ hxStar
    rw [hσ0, zero_pow two_ne_zero, mul_zero] at hle
    have hsq_nonneg : 0 ≤ᵐ[P] fun ω ↦ ‖stochGradMap g uHat γ xStar (ζ ω)‖ ^ 2 :=
      ae_of_all P fun _ ↦ sq_nonneg _
    have hsq_int := (hass.base.integrable_sq_stochGradMap hF.proper_g hF.convex_g hF.lsc_g
      hγ xStar).2.1
    have heq0 : ∫ ω, ‖stochGradMap g uHat γ xStar (ζ ω)‖ ^ 2 ∂P = 0 :=
      le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hsq_nonneg hsq_int).mp heq0
    filter_upwards [hae0] with ω hω
    simpa [norm_eq_zero] using hω
  have hsample : ∀ fHat : H → Z → ℝ, (∀ z, ConvexOn ℝ univ (fun w ↦ fHat w z)) →
      (∀ z x, HasFDerivAt (fun w ↦ fHat w z) (innerSL ℝ (uHat x z)) x) →
      σ = 0 → ∀ᵐ ω ∂P, xStar ∈ optSet (fun w ↦ fHat w (ζ ω)) g := by
    intro fHat hconv hderiv hσ0
    filter_upwards [hG_zero hσ0] with ω hω
    let γNN : ℝ≥0 := Real.toNNReal γ
    have hγNN : 0 < γNN := Real.toNNReal_pos.mpr hγ_pos
    have htfae := TauCeti.proxGradStep_fixedPoint_tfae hF.proper_g hF.lsc_g hF.convex_g hγNN
      (hconv (ζ ω)) (hderiv (ζ ω)) xStar
    rw [stochGradMap_def] at hω
    have hmin := (htfae.out 2 4).mp hω
    exact mem_optSet_iff.mpr fun z _ ↦ hmin z
  have herr_bd : (∃ δ ∈ Δ, 0 < δ) →
      ∫ ω, ‖uHat xStar (ζ ω) - gradient f xStar‖ ∂P ≤ τ * Real.sqrt ρ * σ + χ := by
    rintro ⟨δ, hδ, hδ_pos⟩
    have hvi := hass.delta_norm_bound hγ hδ xStar
    have hErr_le := le_of_mul_le_mul_left hvi hδ_pos
    have hG_sq := stochGradMap_sq_integral_le_of_mem_optSet hF hass hγ hxStar
    have hsqrt_le : Real.sqrt (∫ ω, ‖stochGradMap g uHat γ xStar (ζ ω)‖ ^ 2 ∂P) ≤
        Real.sqrt ρ * σ := by
      calc Real.sqrt (∫ ω, ‖stochGradMap g uHat γ xStar (ζ ω)‖ ^ 2 ∂P)
          ≤ Real.sqrt (ρ * σ ^ 2) := Real.sqrt_le_sqrt hG_sq
        _ = Real.sqrt ρ * Real.sqrt (σ ^ 2) :=
            Real.sqrt_mul (zero_le_one.trans hass.one_le_rho) (σ ^ 2)
        _ = Real.sqrt ρ * σ := by rw [Real.sqrt_sq hass.nonneg_sigma]
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le hass.nonneg_tau
    linarith
  have herr_ae : (∃ δ ∈ Δ, 0 < δ) → σ = 0 → χ = 0 →
      ∀ᵐ ω ∂P, uHat xStar (ζ ω) = gradient f xStar := by
    intro hδ hσ0 hχ0
    have hle := herr_bd hδ
    rw [hσ0, hχ0, mul_zero, add_zero] at hle
    have hnorm_int := (hass.base.integrable_sq_sub_grad xStar).2.2.1
    have hnorm_nonneg : 0 ≤ᵐ[P] fun ω ↦ ‖uHat xStar (ζ ω) - gradient f xStar‖ :=
      ae_of_all P fun _ ↦ norm_nonneg _
    have heq0 : ∫ ω, ‖uHat xStar (ζ ω) - gradient f xStar‖ ∂P = 0 :=
      le_antisymm hle (integral_nonneg fun _ ↦ norm_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnorm_nonneg hnorm_int).mp heq0
    filter_upwards [hae0] with ω hω
    exact sub_eq_zero.mp (norm_eq_zero.mp hω)
  exact ⟨hG_zero, hsample, herr_bd, herr_ae⟩

/-- **Smooth specialization (`g = 0`) of `IsStochOracleAssump`:** when `g = 0`, the proximal
strong-growth bound is equivalent both to `E[‖û(y, ζ)‖^2] ≤ ρ ‖∇f(y)‖^2 + ρ σ^2` and to its
centered-variance form `E[‖û(y, ζ) - ∇f(y)‖^2] ≤ (ρ - 1) ‖∇f(y)‖^2 + ρ σ^2`, and automatically
yields `IsStochOracleAssump` with `τ = √(ρ - 1)` and `χ = √ρ σ`. -/
theorem isStochOracleAssump_zero_reg_iff {f : H → ℝ} {ζ : Ω → Z} {uHat : H → Z → H}
    {Δ Γ : Set ℝ} (h : IsStochOracleBase P f (0 : H → EReal) ζ uHat Δ Γ)
    {ρ σ : ℝ} (hρ : 1 ≤ ρ) (hσ : 0 ≤ σ) :
    ((∀ γ ∈ Γ, ∀ y : H,
        ∫ ω, ⟪stochGradMap (0 : H → EReal) uHat γ y (ζ ω), uHat y (ζ ω) - gradient f y⟫ ∂P ≤
          (1 - ρ⁻¹) * (∫ ω, ‖stochGradMap (0 : H → EReal) uHat γ y (ζ ω)‖ ^ 2 ∂P) + σ ^ 2) ↔
      (∀ y : H, ∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P ≤ ρ * ‖gradient f y‖ ^ 2 + ρ * σ ^ 2)) ∧
    ((∀ y : H, ∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P ≤ ρ * ‖gradient f y‖ ^ 2 + ρ * σ ^ 2) ↔
      (∀ y : H, ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P ≤
        (ρ - 1) * ‖gradient f y‖ ^ 2 + ρ * σ ^ 2)) ∧
    ((∀ y : H, ∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P ≤ ρ * ‖gradient f y‖ ^ 2 + ρ * σ ^ 2) →
      IsStochOracleAssump P f (0 : H → EReal) ζ uHat Δ Γ ρ σ
        (Real.sqrt (ρ - 1)) (Real.sqrt ρ * σ)) := by
  have hvar_id : ∀ y : H,
      ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P =
        (∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P) - ‖gradient f y‖ ^ 2 := by
    intro y
    have hmean : ∫ ω, uHat y (ζ ω) ∂P = gradient f y := h.integral_uHat y
    have hid := integral_norm_sub_mean_sq_eq (h.integrable_uHat y) (h.integrable_sq_uHat y)
    rwa [hmean] at hid
  have hinner_id : ∀ y : H,
      ∫ ω, ⟪uHat y (ζ ω), uHat y (ζ ω) - gradient f y⟫ ∂P =
        (∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P) - ‖gradient f y‖ ^ 2 := by
    intro y
    have hint_f : Integrable (fun ω ↦ ⟪uHat y (ζ ω), gradient f y⟫) P := by
      have heq : (fun ω ↦ ⟪uHat y (ζ ω), gradient f y⟫) =
          fun ω ↦ (innerSL ℝ (gradient f y)) (uHat y (ζ ω)) := by
        ext ω; rw [innerSL_apply_apply, real_inner_comm]
      rw [heq]
      exact (innerSL ℝ (gradient f y)).integrable_comp (h.integrable_uHat y)
    have hinter_g : ∫ ω, ⟪uHat y (ζ ω), gradient f y⟫ ∂P = ‖gradient f y‖ ^ 2 := by
      have heq : (fun ω ↦ ⟪uHat y (ζ ω), gradient f y⟫) =
          fun ω ↦ (innerSL ℝ (gradient f y)) (uHat y (ζ ω)) := by
        ext ω; rw [innerSL_apply_apply, real_inner_comm]
      rw [heq, (innerSL ℝ (gradient f y)).integral_comp_comm (h.integrable_uHat y),
        h.integral_uHat y, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    have hexp : (fun ω ↦ ⟪uHat y (ζ ω), uHat y (ζ ω) - gradient f y⟫) =
        fun ω ↦ ‖uHat y (ζ ω)‖ ^ 2 - ⟪uHat y (ζ ω), gradient f y⟫ := by
      ext ω; rw [inner_sub_right, real_inner_self_eq_norm_sq]
    rw [hexp, integral_sub (h.integrable_sq_uHat y) hint_f, hinter_g]
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have h1 : (∀ γ ∈ Γ, ∀ y : H,
      ∫ ω, ⟪stochGradMap (0 : H → EReal) uHat γ y (ζ ω), uHat y (ζ ω) - gradient f y⟫ ∂P ≤
        (1 - ρ⁻¹) * (∫ ω, ‖stochGradMap (0 : H → EReal) uHat γ y (ζ ω)‖ ^ 2 ∂P) + σ ^ 2) ↔
      (∀ y : H, ∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P ≤ ρ * ‖gradient f y‖ ^ 2 + ρ * σ ^ 2) := by
    constructor
    · intro hv y
      obtain ⟨γ, hγ⟩ := h.nonempty_gamma
      have hγ_pos := h.pos_of_mem_gamma hγ
      have hvy := hv γ hγ y
      simp_rw [stochGradMap_zero uHat hγ_pos] at hvy
      rw [hinner_id y] at hvy
      have hinv : ρ⁻¹ * ∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P ≤ ‖gradient f y‖ ^ 2 + σ ^ 2 := by
        linarith [show (1 - ρ⁻¹) * ∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P + σ ^ 2 =
          ∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P - ρ⁻¹ * ∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P + σ ^ 2 by ring]
      have hmul := mul_le_mul_of_nonneg_left hinv hρ_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul, mul_add] at hmul
    · intro hsg γ hγ y
      have hγ_pos := h.pos_of_mem_gamma hγ
      simp_rw [stochGradMap_zero uHat hγ_pos]
      rw [hinner_id y]
      have hinv := mul_le_mul_of_nonneg_left (hsg y) (inv_nonneg.mpr hρ_pos.le)
      have hinv' : ρ⁻¹ * ∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P ≤ ‖gradient f y‖ ^ 2 + σ ^ 2 := by
        have hid : ρ⁻¹ * (ρ * ‖gradient f y‖ ^ 2 + ρ * σ ^ 2) = ‖gradient f y‖ ^ 2 + σ ^ 2 := by
          field_simp [hρ_pos.ne']
        linarith
      linarith [show (1 - ρ⁻¹) * ∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P + σ ^ 2 =
        ∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P - ρ⁻¹ * ∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P + σ ^ 2 by ring]
  have h2 : (∀ y : H, ∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P ≤ ρ * ‖gradient f y‖ ^ 2 + ρ * σ ^ 2) ↔
      (∀ y : H, ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P ≤
        (ρ - 1) * ‖gradient f y‖ ^ 2 + ρ * σ ^ 2) := by
    constructor <;> intro hy y <;> have hvy := hy y <;> rw [hvar_id y] at * <;> linarith
  have h3 : (∀ y : H, ∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P ≤ ρ * ‖gradient f y‖ ^ 2 + ρ * σ ^ 2) →
      IsStochOracleAssump P f (0 : H → EReal) ζ uHat Δ Γ ρ σ
        (Real.sqrt (ρ - 1)) (Real.sqrt ρ * σ) := by
    intro hsg
    refine isStochOracleAssump_iff.mpr ⟨h, hρ, hσ, Real.sqrt_nonneg _,
      mul_nonneg (Real.sqrt_nonneg _) hσ, h1.mpr hsg, fun γ hγ δ hδ y ↦ ?_⟩
    have hγ_pos := h.pos_of_mem_gamma hγ
    have hδ0 : 0 ≤ δ := h.nonneg_of_mem_delta hδ
    have hvar := (h2.mp hsg) y
    have hErr_norm := (h.integrable_sq_sub_grad y).2.2.1
    have hErr_sq := (h.integrable_sq_sub_grad y).1
    have hjensen : ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P ≤
        Real.sqrt (∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P) := by
      have ha := abs_integral_le_sqrt_integral_sq hErr_norm hErr_sq
      rwa [abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at ha
    have hsub_add : Real.sqrt (∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P) ≤
        Real.sqrt (ρ - 1) * ‖gradient f y‖ + Real.sqrt ρ * σ := by
      have hle := Real.sqrt_le_sqrt hvar
      have hsq_rhs : (ρ - 1) * ‖gradient f y‖ ^ 2 + ρ * σ ^ 2 ≤
          (Real.sqrt (ρ - 1) * ‖gradient f y‖ + Real.sqrt ρ * σ) ^ 2 := by
        have ha : Real.sqrt (ρ - 1) ^ 2 = ρ - 1 := Real.sq_sqrt (sub_nonneg.mpr hρ)
        have hb : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ_pos.le
        have hcross : 0 ≤ 2 * (Real.sqrt (ρ - 1) * ‖gradient f y‖) * (Real.sqrt ρ * σ) := by
          positivity
        have hid : (Real.sqrt (ρ - 1) * ‖gradient f y‖ + Real.sqrt ρ * σ) ^ 2 =
            (Real.sqrt (ρ - 1) * ‖gradient f y‖) ^ 2 +
              2 * (Real.sqrt (ρ - 1) * ‖gradient f y‖) * (Real.sqrt ρ * σ) +
              (Real.sqrt ρ * σ) ^ 2 := by ring
        calc (ρ - 1) * ‖gradient f y‖ ^ 2 + ρ * σ ^ 2
            = (Real.sqrt (ρ - 1) * ‖gradient f y‖) ^ 2 + (Real.sqrt ρ * σ) ^ 2 := by
              rw [mul_pow, mul_pow, ha, hb]
          _ ≤ (Real.sqrt (ρ - 1) * ‖gradient f y‖ + Real.sqrt ρ * σ) ^ 2 := by linarith
      exact hle.trans (Real.sqrt_le_iff.mpr ⟨by positivity, hsq_rhs⟩)
    have hgrad_le : ‖gradient f y‖ ≤ Real.sqrt (∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P) := by
      have h1 : ‖gradient f y‖ ≤ ∫ ω, ‖uHat y (ζ ω)‖ ∂P := by
        rw [← h.integral_uHat y]
        exact norm_integral_le_integral_norm _
      have h2_int := abs_integral_le_sqrt_integral_sq (h.integrable_uHat y).norm
        (h.integrable_sq_uHat y)
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h2_int
      exact h1.trans h2_int
    simp_rw [stochGradMap_zero uHat hγ_pos]
    have hfinal : ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P ≤
        Real.sqrt (ρ - 1) * Real.sqrt (∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P) + Real.sqrt ρ * σ := by
      calc ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P
          ≤ Real.sqrt (ρ - 1) * ‖gradient f y‖ + Real.sqrt ρ * σ := hjensen.trans hsub_add
        _ ≤ Real.sqrt (ρ - 1) * Real.sqrt (∫ ω, ‖uHat y (ζ ω)‖ ^ 2 ∂P) + Real.sqrt ρ * σ := by
            gcongr
    exact mul_le_mul_of_nonneg_left hfinal hδ0
  exact ⟨h1, h2, h3⟩

/-- **Sufficient variance-growth condition for `IsStochOracleAssump`:** if
`E[‖û(y, ζ) - ∇f(y)‖^2] ≤ β^2 ‖G_γ(y)‖^2 + κ^2` for all `γ ∈ Γ` and `y ∈ H` with `β, κ ≥ 0` and
`β^2 < 1`, then `IsStochOracleAssump` holds with `ρ = (1 - β^2)⁻¹`, `σ = κ`, `τ = β (1 + β)`, and
`χ = κ (1 + β)`. -/
theorem isStochOracleAssump_of_variance_growth {f : H → ℝ} {g : H → EReal} {ζ : Ω → Z}
    {uHat : H → Z → H} {Δ Γ : Set ℝ} (h : IsStochOracleBase P f g ζ uHat Δ Γ)
    (hg_p : TauCeti.IsProper g) (hg_c : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_l : LowerSemicontinuous g) {β κ : ℝ} (hβ0 : 0 ≤ β) (hκ0 : 0 ≤ κ) (hβ1 : β ^ 2 < 1)
    (hvar : ∀ γ ∈ Γ, ∀ y : H,
      ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P ≤
        β ^ 2 * ‖exactGradMap f g γ y‖ ^ 2 + κ ^ 2) :
    IsStochOracleAssump P f g ζ uHat Δ Γ ((1 - β ^ 2)⁻¹) κ (β * (1 + β)) (κ * (1 + β)) := by
  have h1mb_pos : 0 < 1 - β ^ 2 := sub_pos.mpr hβ1
  have h1mb_le1 : 1 - β ^ 2 ≤ 1 := by linarith [sq_nonneg β]
  have hρ : 1 ≤ (1 - β ^ 2)⁻¹ := (one_le_inv₀ h1mb_pos).mpr h1mb_le1
  have hinv_rho : 1 - ((1 - β ^ 2)⁻¹)⁻¹ = β ^ 2 := by rw [inv_inv]; ring
  have hmain : ∀ γ ∈ Γ, ∀ y : H,
      ∫ ω, ⟪stochGradMap g uHat γ y (ζ ω), uHat y (ζ ω) - gradient f y⟫ ∂P ≤
        β ^ 2 * (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) + κ ^ 2 ∧
      ‖exactGradMap f g γ y‖ ≤
        (1 + β) * Real.sqrt (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) + κ := by
    intro γ hγ y
    let G : H := exactGradMap f g γ y
    let GHat : Ω → H := fun ω ↦ stochGradMap g uHat γ y (ζ ω)
    let D : Ω → H := fun ω ↦ GHat ω - G
    let Err : Ω → H := fun ω ↦ uHat y (ζ ω) - gradient f y
    obtain ⟨hGm, hG2, hG_int⟩ := h.integrable_sq_stochGradMap hg_p hg_c hg_l hγ y
    obtain ⟨hErr2, hErr_int, hErr_norm_int, hErr_zero⟩ := h.integrable_sq_sub_grad y
    have hm_G : AEStronglyMeasurable GHat P := hGm.stronglyMeasurable.aestronglyMeasurable
    have hm_D : AEStronglyMeasurable D P := hm_G.sub aestronglyMeasurable_const
    have hm_Err : AEStronglyMeasurable Err P := hErr_int.aestronglyMeasurable
    have hD_int : Integrable D P := hG_int.sub (integrable_const G)
    have hD2 : Integrable (fun ω ↦ ‖D ω‖ ^ 2) P := by
      refine ((hG2.const_mul 2).add (integrable_const (2 * ‖G‖ ^ 2))).mono'
        (hm_D.norm.pow 2) ?_
      filter_upwards with ω
      simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
      have h1 := norm_sub_le (GHat ω) G
      have h2 : (‖GHat ω‖ + ‖G‖) ^ 2 ≤ 2 * ‖GHat ω‖ ^ 2 + 2 * ‖G‖ ^ 2 := by
        nlinarith [sq_nonneg (‖GHat ω‖ - ‖G‖)]
      nlinarith [norm_nonneg (D ω)]
    let ED : H := ∫ ω, D ω ∂P
    let Dc : Ω → H := fun ω ↦ D ω - ED
    let ν2 : ℝ := ∫ ω, ‖Dc ω‖ ^ 2 ∂P
    have hν2_nonneg : 0 ≤ ν2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hν2_eq_D : ν2 = (∫ ω, ‖D ω‖ ^ 2 ∂P) - ‖ED‖ ^ 2 :=
      integral_norm_sub_mean_sq_eq hD_int hD2
    have hDc_eq_GHat : Dc = fun ω ↦ GHat ω - (G + ED) := by
      ext ω; dsimp only [Dc, D]; abel
    have hG_mean : ∫ ω, GHat ω ∂P = G + ED := by
      have hED : ED = ∫ ω, GHat ω ∂P - G := by
        dsimp only [ED, D]
        have hG_int' : Integrable GHat P := hG_int
        rw [integral_sub hG_int' (integrable_const G), integral_const]
        simp
      rw [hED]
      abel
    have hν2_eq_G : ν2 = (∫ ω, ‖GHat ω‖ ^ 2 ∂P) - ‖G + ED‖ ^ 2 := by
      have hG_int' : Integrable GHat P := hG_int
      have hG2' : Integrable (fun ω ↦ ‖GHat ω‖ ^ 2) P := hG2
      have hid := integral_norm_sub_mean_sq_eq hG_int' hG2'
      rw [hG_mean] at hid
      have heq_norm : (fun ω ↦ ‖Dc ω‖ ^ 2) = fun ω ↦ ‖GHat ω - (G + ED)‖ ^ 2 := by
        rw [hDc_eq_GHat]
      dsimp only [ν2]
      rw [heq_norm, hid]
    have hsand := stochGradMap_inner_err_sandwich h hg_p hg_c hg_l hγ y
    have hD_le_GE : ∫ ω, ‖D ω‖ ^ 2 ∂P ≤ ∫ ω, ⟪GHat ω, Err ω⟫ ∂P :=
      hsand.1.trans_eq hsand.2.1
    have hGE_nonneg : 0 ≤ ∫ ω, ⟪GHat ω, Err ω⟫ ∂P :=
      (integral_nonneg fun _ ↦ sq_nonneg _).trans hD_le_GE
    have hG2_nonneg : 0 ≤ ∫ ω, ‖GHat ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hG_nu_sq : ‖G‖ ^ 2 * ν2 ≤ (∫ ω, ‖GHat ω‖ ^ 2 ∂P) * ∫ ω, ⟪GHat ω, Err ω⟫ ∂P := by
      have htri : ‖G‖ * Real.sqrt ν2 ≤
          ‖G + ED‖ * Real.sqrt ν2 + Real.sqrt ν2 * ‖ED‖ := by
        have hG_tri : ‖G‖ ≤ ‖G + ED‖ + ‖ED‖ := by
          calc ‖G‖ = ‖(G + ED) - ED‖ := by congr 1; abel
            _ ≤ ‖G + ED‖ + ‖ED‖ := norm_sub_le _ _
        nlinarith [Real.sqrt_nonneg ν2]
      have halg : (‖G + ED‖ * Real.sqrt ν2 + Real.sqrt ν2 * ‖ED‖) ^ 2 ≤
          (‖G + ED‖ ^ 2 + ν2) * (ν2 + ‖ED‖ ^ 2) := by
        have hsqv : (‖G + ED‖ * Real.sqrt ν2 + Real.sqrt ν2 * ‖ED‖) ^ 2 =
            ν2 * (‖G + ED‖ + ‖ED‖) ^ 2 := by
          calc (‖G + ED‖ * Real.sqrt ν2 + Real.sqrt ν2 * ‖ED‖) ^ 2
              = Real.sqrt ν2 ^ 2 * (‖G + ED‖ + ‖ED‖) ^ 2 := by ring
            _ = ν2 * (‖G + ED‖ + ‖ED‖) ^ 2 := by rw [Real.sq_sqrt hν2_nonneg]
        rw [hsqv]
        nlinarith [sq_nonneg (‖G + ED‖ * ‖ED‖ - ν2)]
      have hsq_left : ‖G‖ ^ 2 * ν2 = (‖G‖ * Real.sqrt ν2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hν2_nonneg]
      have hsum_G : ‖G + ED‖ ^ 2 + ν2 = ∫ ω, ‖GHat ω‖ ^ 2 ∂P := by linarith [hν2_eq_G]
      have hsum_D : ν2 + ‖ED‖ ^ 2 = ∫ ω, ‖D ω‖ ^ 2 ∂P := by linarith [hν2_eq_D]
      calc ‖G‖ ^ 2 * ν2 = (‖G‖ * Real.sqrt ν2) ^ 2 := hsq_left
        _ ≤ (‖G + ED‖ * Real.sqrt ν2 + Real.sqrt ν2 * ‖ED‖) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) htri 2
        _ ≤ (‖G + ED‖ ^ 2 + ν2) * (ν2 + ‖ED‖ ^ 2) := halg
        _ = (∫ ω, ‖GHat ω‖ ^ 2 ∂P) * (∫ ω, ‖D ω‖ ^ 2 ∂P) := by rw [hsum_G, hsum_D]
        _ ≤ (∫ ω, ‖GHat ω‖ ^ 2 ∂P) * (∫ ω, ⟪GHat ω, Err ω⟫ ∂P) :=
            mul_le_mul_of_nonneg_left hD_le_GE hG2_nonneg
    have hm_Dc : AEStronglyMeasurable Dc P := hm_D.sub aestronglyMeasurable_const
    have hDc2 : Integrable (fun ω ↦ ‖Dc ω‖ ^ 2) P := by
      refine ((hD2.const_mul 2).add (integrable_const (2 * ‖ED‖ ^ 2))).mono'
        (hm_Dc.norm.pow 2) ?_
      filter_upwards with ω
      simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
      have h1 := norm_sub_le (D ω) ED
      have h2 : (‖D ω‖ + ‖ED‖) ^ 2 ≤ 2 * ‖D ω‖ ^ 2 + 2 * ‖ED‖ ^ 2 := by
        nlinarith [sq_nonneg (‖D ω‖ - ‖ED‖)]
      nlinarith [norm_nonneg (Dc ω)]
    have hDc_cs : (∫ ω, ⟪GHat ω, Err ω⟫ ∂P) ^ 2 ≤
        (β ^ 2 * (∫ ω, ‖GHat ω‖ ^ 2 ∂P) + κ ^ 2) * (∫ ω, ⟪GHat ω, Err ω⟫ ∂P) := by
      have hmean_eq : ∫ ω, ⟪GHat ω, Err ω⟫ ∂P = ∫ ω, ⟪Dc ω, Err ω⟫ ∂P := by
        have hGE_c : ∫ ω, ⟪GHat ω, Err ω⟫ ∂P = ∫ ω, ⟪D ω, Err ω⟫ ∂P := hsand.2.1.symm
        have heq_sub : (fun ω ↦ ⟪Dc ω, Err ω⟫) =
            fun ω ↦ ⟪D ω, Err ω⟫ - ⟪ED, Err ω⟫ := by
          ext ω; dsimp only [Dc]; rw [inner_sub_left]
        have hDE_int : Integrable (fun ω ↦ ⟪D ω, Err ω⟫) P :=
          integrable_inner_of_integrable_sq hm_D hm_Err hD2 hErr2
        have hED_int : Integrable (fun ω ↦ ⟪ED, Err ω⟫) P := by
          have heq_f : (fun ω ↦ ⟪ED, Err ω⟫) = fun ω ↦ (innerSL ℝ ED) (Err ω) := by
            ext ω; simp [innerSL_apply_apply]
          rw [heq_f]; exact (innerSL ℝ ED).integrable_comp hErr_int
        have hzero_ED : ∫ ω, ⟪ED, Err ω⟫ ∂P = 0 := by
          have heq_f : (fun ω ↦ ⟪ED, Err ω⟫) = fun ω ↦ (innerSL ℝ ED) (Err ω) := by
            ext ω; simp [innerSL_apply_apply]
          rw [heq_f, (innerSL ℝ ED).integral_comp_comm hErr_int, hErr_zero, map_zero]
        rw [hGE_c, heq_sub, integral_sub hDE_int hED_int, hzero_ED, sub_zero]
      have hcs := integral_inner_le_sqrt_mul_sqrt hm_Dc hm_Err hDc2 hErr2
      have hcs_sq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hν2_nonneg,
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), ← hmean_eq] at hcs_sq
      have hν2_le : ν2 ≤ ∫ ω, ⟪GHat ω, Err ω⟫ ∂P := by
        calc ν2 ≤ ν2 + ‖ED‖ ^ 2 := by linarith [sq_nonneg ‖ED‖]
          _ = ∫ ω, ‖D ω‖ ^ 2 ∂P := by linarith [hν2_eq_D]
          _ ≤ ∫ ω, ⟪GHat ω, Err ω⟫ ∂P := hD_le_GE
      calc (∫ ω, ⟪GHat ω, Err ω⟫ ∂P) ^ 2
          ≤ ν2 * (∫ ω, ‖Err ω‖ ^ 2 ∂P) := hcs_sq
        _ ≤ ν2 * (β ^ 2 * ‖G‖ ^ 2 + κ ^ 2) := mul_le_mul_of_nonneg_left (hvar γ hγ y) hν2_nonneg
        _ = β ^ 2 * (‖G‖ ^ 2 * ν2) + κ ^ 2 * ν2 := by ring
        _ ≤ β ^ 2 * ((∫ ω, ‖GHat ω‖ ^ 2 ∂P) * ∫ ω, ⟪GHat ω, Err ω⟫ ∂P) +
              κ ^ 2 * (∫ ω, ⟪GHat ω, Err ω⟫ ∂P) := by
            gcongr
        _ = (β ^ 2 * (∫ ω, ‖GHat ω‖ ^ 2 ∂P) + κ ^ 2) * (∫ ω, ⟪GHat ω, Err ω⟫ ∂P) := by ring
    have hfirst : ∫ ω, ⟪GHat ω, Err ω⟫ ∂P ≤ β ^ 2 * (∫ ω, ‖GHat ω‖ ^ 2 ∂P) + κ ^ 2 := by
      rcases eq_or_lt_of_le hGE_nonneg with h0 | hpos
      · rw [← h0]; positivity
      · rw [sq] at hDc_cs
        exact le_of_mul_le_mul_right hDc_cs hpos
    have hG_bd : ‖G‖ ≤ (1 + β) * Real.sqrt (∫ ω, ‖GHat ω‖ ^ 2 ∂P) + κ := by
      have hD_mean : ‖ED‖ ≤ Real.sqrt (∫ ω, ‖D ω‖ ^ 2 ∂P) := by
        have h1 : ‖ED‖ ≤ ∫ ω, ‖D ω‖ ∂P := norm_integral_le_integral_norm _
        have h2 := abs_integral_le_sqrt_integral_sq hD_int.norm hD2
        rw [abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h2
        exact h1.trans h2
      have hG_mean_norm : ‖G + ED‖ ≤ Real.sqrt (∫ ω, ‖GHat ω‖ ^ 2 ∂P) := by
        have h1 : ‖G + ED‖ ≤ ∫ ω, ‖GHat ω‖ ∂P := by
          rw [← hG_mean]; exact norm_integral_le_integral_norm _
        have h2 := abs_integral_le_sqrt_integral_sq hG_int.norm hG2
        rw [abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h2
        exact h1.trans h2
      have hD_le_bd : Real.sqrt (∫ ω, ‖D ω‖ ^ 2 ∂P) ≤
          β * Real.sqrt (∫ ω, ‖GHat ω‖ ^ 2 ∂P) + κ := by
        have hsq : ∫ ω, ‖D ω‖ ^ 2 ∂P ≤ (β * Real.sqrt (∫ ω, ‖GHat ω‖ ^ 2 ∂P) + κ) ^ 2 := by
          have ha : Real.sqrt (∫ ω, ‖GHat ω‖ ^ 2 ∂P) ^ 2 = ∫ ω, ‖GHat ω‖ ^ 2 ∂P :=
            Real.sq_sqrt hG2_nonneg
          have hcross : 0 ≤ 2 * (β * Real.sqrt (∫ ω, ‖GHat ω‖ ^ 2 ∂P)) * κ := by positivity
          have hid : (β * Real.sqrt (∫ ω, ‖GHat ω‖ ^ 2 ∂P) + κ) ^ 2 =
              β ^ 2 * Real.sqrt (∫ ω, ‖GHat ω‖ ^ 2 ∂P) ^ 2 +
                2 * (β * Real.sqrt (∫ ω, ‖GHat ω‖ ^ 2 ∂P)) * κ + κ ^ 2 := by ring
          calc ∫ ω, ‖D ω‖ ^ 2 ∂P ≤ ∫ ω, ⟪GHat ω, Err ω⟫ ∂P := hD_le_GE
            _ ≤ β ^ 2 * (∫ ω, ‖GHat ω‖ ^ 2 ∂P) + κ ^ 2 := hfirst
            _ = β ^ 2 * Real.sqrt (∫ ω, ‖GHat ω‖ ^ 2 ∂P) ^ 2 + κ ^ 2 := by rw [ha]
            _ ≤ (β * Real.sqrt (∫ ω, ‖GHat ω‖ ^ 2 ∂P) + κ) ^ 2 := by linarith
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      calc ‖G‖ = ‖(G + ED) - ED‖ := by congr 1; abel
        _ ≤ ‖G + ED‖ + ‖ED‖ := norm_sub_le _ _
        _ ≤ Real.sqrt (∫ ω, ‖GHat ω‖ ^ 2 ∂P) + (β * Real.sqrt (∫ ω, ‖GHat ω‖ ^ 2 ∂P) + κ) :=
            add_le_add hG_mean_norm (hD_mean.trans hD_le_bd)
        _ = (1 + β) * Real.sqrt (∫ ω, ‖GHat ω‖ ^ 2 ∂P) + κ := by ring
    exact ⟨hfirst, hG_bd⟩
  refine isStochOracleAssump_iff.mpr ⟨h, hρ, hκ0, mul_nonneg hβ0 (by linarith),
    mul_nonneg hκ0 (by linarith), fun γ hγ y ↦ ?_, fun γ hγ δ hδ y ↦ ?_⟩
  · rw [hinv_rho]
    exact (hmain γ hγ y).1
  · have hδ0 : 0 ≤ δ := h.nonneg_of_mem_delta hδ
    have hErr_norm := (h.integrable_sq_sub_grad y).2.2.1
    have hErr_sq := (h.integrable_sq_sub_grad y).1
    have hjensen : ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P ≤
        Real.sqrt (∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P) := by
      have ha := abs_integral_le_sqrt_integral_sq hErr_norm hErr_sq
      rwa [abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at ha
    have hvar_bd : Real.sqrt (∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P) ≤
        β * ‖exactGradMap f g γ y‖ + κ := by
      have hsq : ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P ≤
          (β * ‖exactGradMap f g γ y‖ + κ) ^ 2 := by
        have hcross : 0 ≤ 2 * (β * ‖exactGradMap f g γ y‖) * κ := by positivity
        have hid : (β * ‖exactGradMap f g γ y‖ + κ) ^ 2 =
            β ^ 2 * ‖exactGradMap f g γ y‖ ^ 2 + 2 * (β * ‖exactGradMap f g γ y‖) * κ +
              κ ^ 2 := by ring
        calc ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ^ 2 ∂P
            ≤ β ^ 2 * ‖exactGradMap f g γ y‖ ^ 2 + κ ^ 2 := hvar γ hγ y
          _ ≤ (β * ‖exactGradMap f g γ y‖ + κ) ^ 2 := by linarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have hG_bd := (hmain γ hγ y).2
    have hcomb : ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P ≤
        β * (1 + β) * Real.sqrt (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) +
          κ * (1 + β) := by
      calc ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P
          ≤ β * ‖exactGradMap f g γ y‖ + κ := hjensen.trans hvar_bd
        _ ≤ β * ((1 + β) * Real.sqrt (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) + κ) + κ := by
            linarith [mul_le_mul_of_nonneg_left hG_bd hβ0]
        _ = β * (1 + β) * Real.sqrt (∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P) +
              κ * (1 + β) := by ring
    exact mul_le_mul_of_nonneg_left hcomb hδ0

end Remark13

end Papers.arxiv_2511_12665

end

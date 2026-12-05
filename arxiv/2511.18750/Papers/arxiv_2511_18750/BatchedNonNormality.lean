module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Praharaj, Koulik Khamaru, "On
   Instability of Minimax Optimal Optimism-Based Bandit Algorithms", arXiv:2511.18750 (v1),
   https://arxiv.org/abs/2511.18750. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18750.BatchedWeakLimits
public import TauCeti.Probability.Distributions.Gaussian.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Non-Normality of Batched Bandit Limiting Distributions (Appendix B)

This module proves a unified MGF tail-bound and nonzero-mean criterion establishing non-normality
of the limiting distributions for `ε`-greedy ETC (`ε ∈ (0, 2) \ {1}`), batched UCB
(`π_max ∈ (1/2, 1]`), and clipped batched Thompson sampling (`0 < π_min < π_max < 1`) from
Appendix B (`main.tex:1700-1714`) of `arXiv:2511.18750v1`.

## Main declarations

* `Papers.«arxiv-2511.18750».mgf_linearDiff_eq`,
  `Papers.«arxiv-2511.18750».exp_neg_half_sq_mul_mgf_linearDiff_le`,
  `Papers.«arxiv-2511.18750».half_le_exp_neg_half_sq_mul_mgf_linearDiff_of_ge`,
  `Papers.«arxiv-2511.18750».half_le_exp_neg_half_sq_mul_mgf_linearDiff_of_le`,
  `Papers.«arxiv-2511.18750».integral_linearDiff_eq`: MGF identity, tail bounds, and expectation
  formula for `linearDiffRV`.
* `Papers.«arxiv-2511.18750».not_gaussianReal_of_linearDiff`,
  `Papers.«arxiv-2511.18750».etcLimitRV_not_gaussianReal`,
  `Papers.«arxiv-2511.18750».ucbLimitRV_not_gaussianReal`,
  `Papers.«arxiv-2511.18750».thompsonLimitRV_not_gaussianReal`,
  `Papers.«arxiv-2511.18750».not_tendstoInDistribution_gaussianReal_of_limit`: non-normality
  theorems for all three batched algorithms.

## Source correspondence

* Non-normality of batched limiting distributions (`main.tex:1700-1714`):
  `not_gaussianReal_of_linearDiff`, `etcLimitRV_not_gaussianReal`, `ucbLimitRV_not_gaussianReal`,
  `thompsonLimitRV_not_gaussianReal`, `not_tendstoInDistribution_gaussianReal_of_limit`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_18750

section NonNormalityEngine

private noncomputable def splitGauss4 (p : (ℝ × ℝ) × (ℝ × ℝ)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(p.1.1 + p.1.2) / √2, (p.1.2 - p.1.1) / √2, p.2.1, p.2.2]

private noncomputable def stdGaussProd4 : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))

private instance : IsProbabilityMeasure stdGaussProd4 := by
  dsimp [stdGaussProd4]; infer_instance

private theorem stdGaussProd4_map_splitGauss4 :
    stdGaussProd4.map splitGauss4 = stdGaussian (EuclideanSpace ℝ (Fin 4)) := by
  have hPhi : Continuous splitGauss4 := (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop)
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_map hPhi.measurable.aemeasurable (by fun_prop)]
  have hin (p : (ℝ × ℝ) × (ℝ × ℝ)) :
      inner ℝ (splitGauss4 p) t =
        ((t.ofLp 0 - t.ofLp 1) / √2) * p.1.1 + ((t.ofLp 0 + t.ofLp 1) / √2) * p.1.2 +
        (t.ofLp 2 * p.2.1 + t.ofLp 3 * p.2.2) := by
    simp only [splitGauss4, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, inner, RCLike.re_to_real, star_trivial]; ring
  simp_rw [hin]
  let g (c : ℝ) : ℝ → ℂ := fun x ↦ Complex.exp (↑c * ↑x * Complex.I)
  let f₁ : ℝ × ℝ → ℂ :=
    fun q ↦ g ((t.ofLp 0 - t.ofLp 1) / √2) q.1 * g ((t.ofLp 0 + t.ofLp 1) / √2) q.2
  let f₂ : ℝ × ℝ → ℂ := fun q ↦ g (t.ofLp 2) q.1 * g (t.ofLp 3) q.2
  have hsplit : (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ Complex.exp (↑(((t.ofLp 0 - t.ofLp 1) / √2) * p.1.1 +
      ((t.ofLp 0 + t.ofLp 1) / √2) * p.1.2 + (t.ofLp 2 * p.2.1 + t.ofLp 3 * p.2.2)) * Complex.I)) =
      fun p ↦ f₁ p.1 * f₂ p.2 := by
    ext p; dsimp [f₁, f₂, g]; push_cast; simp only [add_mul, mul_assoc, ← Complex.exp_add]
  dsimp [stdGaussProd4]
  rw [hsplit, integral_prod_mul (L := ℂ) f₁ f₂, integral_prod_mul (L := ℂ) (g _) (g _),
    integral_prod_mul (L := ℂ) (g _) (g _)]
  simp only [g, ← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_zero, mul_zero,
    zero_mul, zero_sub, NNReal.coe_one, Complex.ofReal_one, one_mul, ← Complex.exp_add]
  congr 1; simp_rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  have hs2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  push_cast; rw [div_pow, div_pow, hs2]; ring

private theorem integrable_exp_abs_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (c * |x|)) (gaussianReal 0 1) := by
  have hdom : Integrable (fun x : ℝ ↦ Real.exp (c * x) + Real.exp (-c * x)) (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))
  refine hdom.mono' ((Real.continuous_exp.measurable.comp
    (measurable_const.mul continuous_abs.measurable)).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-c * x)]
  · rw [abs_of_neg hx, show c * (-x) = -c * x by ring]; linarith [Real.exp_pos (c * x)]

private theorem integrable_linearDiffRV_exp {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hab : ∀ u, a u ^ 2 + b u ^ 2 = 1) (t : ℝ) :
    Integrable (fun p ↦ Real.exp (t * linearDiffRV a b (splitGauss4 p))) stdGaussProd4 := by
  have ha1 : ∀ u, |a u| ≤ 1 := fun u ↦ by
    have hsq : a u ^ 2 ≤ 1 := by linarith [sq_nonneg (b u), hab u]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hb1 : ∀ u, |b u| ≤ 1 := fun u ↦ by
    have hsq : b u ^ 2 ≤ 1 := by linarith [sq_nonneg (a u), hab u]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  let g₁ : ℝ × ℝ → ℝ := fun q ↦ Real.exp (|t| * |q.1|) * Real.exp (|t| * |q.2|)
  let g₂ : ℝ × ℝ → ℝ := fun q ↦ Real.exp (|t| * |q.1|) * (1 : ℝ)
  have hg1 : Integrable g₁ ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_exp_abs_gaussianReal |t|).mul_prod (integrable_exp_abs_gaussianReal |t|)
  have hg2 : Integrable g₂ ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_exp_abs_gaussianReal |t|).mul_prod (integrable_const 1)
  have hPhi : Measurable splitGauss4 :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦ by
      fin_cases i <;> dsimp <;> fun_prop)
  refine (hg1.mul_prod hg2).mono'
    ((Real.continuous_exp.measurable.comp
      (measurable_const.mul ((measurable_linearDiffRV ha hb).comp hPhi))).aestronglyMeasurable)
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hlin : t * linearDiffRV a b (splitGauss4 p) ≤
      |t| * |p.1.1| + |t| * |p.1.2| + |t| * |p.2.1| := by
    simp only [linearDiffRV_apply, splitGauss4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    set u := (p.1.1 + p.1.2) / √2 - (p.1.2 - p.1.1) / √2
    have h1 : |a u * ((p.1.1 + p.1.2) / √2)| ≤ |p.1.1| + |p.1.2| := by
      have hs1 : (1 : ℝ) ≤ √2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      calc |a u| * (|p.1.1 + p.1.2| / √2) ≤ 1 * (|p.1.1 + p.1.2| / 1) :=
            mul_le_mul (ha1 u) (div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hs1)
              (by positivity) zero_le_one
        _ ≤ |p.1.1| + |p.1.2| := by rw [one_mul, div_one]; exact abs_add_le _ _
    have h2 : |b u * p.2.1| ≤ |p.2.1| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hb1 u)
    calc t * (a u * ((p.1.1 + p.1.2) / √2) + b u * p.2.1)
        ≤ |t| * |a u * ((p.1.1 + p.1.2) / √2) + b u * p.2.1| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ |t| * ((|p.1.1| + |p.1.2|) + |p.2.1|) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
      _ = |t| * |p.1.1| + |t| * |p.1.2| + |t| * |p.2.1| := by ring
  calc Real.exp (t * linearDiffRV a b (splitGauss4 p))
      ≤ Real.exp (|t| * |p.1.1| + |t| * |p.1.2| + |t| * |p.2.1|) := Real.exp_le_exp.mpr hlin
    _ = g₁ p.1 * g₂ p.2 := by
        dsimp [g₁, g₂]; rw [mul_one, ← Real.exp_add, ← Real.exp_add]

private theorem integral_Ioi_exp_neg_half_sq (a : ℝ) :
    ∫ x in Ioi a, Real.exp (-(x - a) ^ 2 / 2) = √(2 * π) / 2 := by
  have hshift : ∫ x in Ioi a, Real.exp (-(x - a) ^ 2 / 2) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-x ^ 2 / 2) := by
    have h1 : ∀ f : ℝ → ℝ, ∫ x in Ioi a, f (x - a) = ∫ x in Ioi (0 : ℝ), f x := fun f ↦ by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have heq : (fun x ↦ (Ioi a).indicator (fun y ↦ f (y - a)) x) =
          fun x ↦ (Ioi (0 : ℝ)).indicator f (x - a) := by
        ext x; by_cases hx : 0 < x - a
        · simp [Set.indicator_of_mem, hx, show a < x by linarith]
        · simp [Set.indicator_of_notMem, hx, show ¬ (a < x) by linarith]
      rw [heq, integral_sub_right_eq_self]
    exact h1 (fun u ↦ Real.exp (-u ^ 2 / 2))
  rw [hshift, show (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) = fun x ↦ Real.exp (-(1 / 2) * x ^ 2) by
    ext x; ring_nf, integral_gaussian_Ioi]
  congr 1; rw [div_div_eq_mul_div, div_one, mul_comm]

private theorem integral_Iic_exp_neg_half_sq (a : ℝ) :
    ∫ x in Iic a, Real.exp (-(x - a) ^ 2 / 2) = √(2 * π) / 2 := by
  have hshift : ∫ x in Iic a, Real.exp (-(x - a) ^ 2 / 2) =
      ∫ x in Iic (0 : ℝ), Real.exp (-x ^ 2 / 2) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
    have heq : (fun x ↦ (Iic a).indicator (fun y ↦ Real.exp (-(y - a) ^ 2 / 2)) x) =
        fun x ↦ (Iic (0 : ℝ)).indicator (fun u ↦ Real.exp (-u ^ 2 / 2)) (x - a) := by
      ext x; by_cases hx : x - a ≤ 0
      · simp [Set.indicator_of_mem, hx, show x ≤ a by linarith]
      · simp [Set.indicator_of_notMem, hx, show ¬ (x ≤ a) by linarith]
    rw [heq, integral_sub_right_eq_self]
  have hneg : ∫ x in Iic (0 : ℝ), Real.exp (-x ^ 2 / 2) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-(-x) ^ 2 / 2) := by
    rw [← neg_zero (G := ℝ), ← integral_comp_neg_Ioi (0 : ℝ), neg_zero]
  rw [hshift, hneg]
  simp_rw [neg_sq]
  simpa using integral_Ioi_exp_neg_half_sq 0

/-- **MGF identity for `linearDiffRV`**: under `a(u)² + b(u)² = 1`, setting `α(w) = a(√2 w)/√2`,
`M_Y(t) = exp(t²/2) · (2π)^{-1/2} ∫ exp(-(w - t α(w))² / 2) dw`. -/
theorem mgf_linearDiff_eq {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hab : ∀ u, a u ^ 2 + b u ^ 2 = 1) (t : ℝ) :
    mgf (linearDiffRV a b) (stdGaussian (EuclideanSpace ℝ (Fin 4))) t =
      Real.exp (t ^ 2 / 2) *
        ((√(2 * π))⁻¹ * ∫ w : ℝ, Real.exp (-(w - t * (a (√2 * w) / √2)) ^ 2 / 2)) := by
  let α : ℝ → ℝ := fun w ↦ a (√2 * w) / √2
  let β : ℝ → ℝ := fun w ↦ b (√2 * w)
  have hαβ : ∀ w, 2 * α w ^ 2 + β w ^ 2 = 1 := fun w ↦ by
    dsimp [α, β]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hab (√2 * w)]
  have hPhi : Measurable splitGauss4 :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦ by
      fin_cases i <;> dsimp <;> fun_prop)
  have hint := integrable_linearDiffRV_exp ha hb hab t
  have hmgf_eq : mgf (linearDiffRV a b) (stdGaussian (EuclideanSpace ℝ (Fin 4))) t =
      ∫ p, Real.exp (t * linearDiffRV a b (splitGauss4 p)) ∂stdGaussProd4 := by
    rw [mgf, ← stdGaussProd4_map_splitGauss4, integral_map hPhi.aemeasurable]
    exact (Real.continuous_exp.measurable.comp
      ((measurable_linearDiffRV ha hb).const_mul t)).aestronglyMeasurable
  have hid (p : (ℝ × ℝ) × (ℝ × ℝ)) :
      linearDiffRV a b (splitGauss4 p) = α p.1.1 * p.1.1 + α p.1.1 * p.1.2 + β p.1.1 * p.2.1 := by
    have hp0 : (splitGauss4 p).ofLp 0 = (p.1.1 + p.1.2) / √2 := rfl
    have hp1 : (splitGauss4 p).ofLp 1 = (p.1.2 - p.1.1) / √2 := rfl
    have hp2 : (splitGauss4 p).ofLp 2 = p.2.1 := rfl
    rw [linearDiffRV_apply, hp0, hp1, hp2]
    have hdiff : (p.1.1 + p.1.2) / √2 - (p.1.2 - p.1.1) / √2 = √2 * p.1.1 := by
      have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      rw [hs2]; ring
    rw [hdiff]; dsimp [α, β]; ring
  rw [hmgf_eq]
  simp_rw [hid]
  have hint' : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      Real.exp (t * (α p.1.1 * p.1.1 + α p.1.1 * p.1.2 + β p.1.1 * p.2.1)))
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod
        ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
    change Integrable _ stdGaussProd4
    simpa only [hid] using hint
  dsimp [stdGaussProd4]
  rw [integral_prod _ hint']
  have h_in1 (p₁ : ℝ × ℝ) :
      (∫ p₂ : ℝ × ℝ, Real.exp (t * (α p₁.1 * p₁.1 + α p₁.1 * p₁.2 + β p₁.1 * p₂.1))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      Real.exp (t * (α p₁.1 * p₁.1) + (t * β p₁.1) ^ 2 / 2) *
        Real.exp (t * α p₁.1 * p₁.2) := by
    have heq : (fun p₂ : ℝ × ℝ ↦
        Real.exp (t * (α p₁.1 * p₁.1 + α p₁.1 * p₁.2 + β p₁.1 * p₂.1))) =
        fun p₂ ↦ (Real.exp (t * (α p₁.1 * p₁.1 + α p₁.1 * p₁.2)) *
          Real.exp ((t * β p₁.1) * p₂.1)) * (1 : ℝ) := by
      ext p₂; rw [mul_one, ← Real.exp_add]; congr 1; ring
    rw [heq, integral_prod_mul (L := ℝ) (fun u ↦ Real.exp (t * (α p₁.1 * p₁.1 + α p₁.1 * p₁.2)) *
        Real.exp ((t * β p₁.1) * u)) (fun _ ↦ (1 : ℝ)),
      integral_const, probReal_univ, one_smul, mul_one, integral_const_mul]
    have hmgf1 : ∫ u, Real.exp ((t * β p₁.1) * u) ∂(gaussianReal 0 1) =
        Real.exp ((t * β p₁.1) ^ 2 / 2) := by
      have h := mgf_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
      have h' := congrFun h (t * β p₁.1)
      simpa [mgf] using h'
    rw [hmgf1, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  simp_rw [h_in1]
  have hint_outer : Integrable (fun p₁ : ℝ × ℝ ↦
      Real.exp (t * (α p₁.1 * p₁.1) + (t * β p₁.1) ^ 2 / 2) * Real.exp (t * α p₁.1 * p₁.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have heq_fn : (fun p₁ : ℝ × ℝ ↦
        Real.exp (t * (α p₁.1 * p₁.1) + (t * β p₁.1) ^ 2 / 2) * Real.exp (t * α p₁.1 * p₁.2)) =
        fun p₁ ↦ ∫ p₂ : ℝ × ℝ, Real.exp (t * (α p₁.1 * p₁.1 + α p₁.1 * p₁.2 + β p₁.1 * p₂.1))
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := funext fun p₁ ↦ (h_in1 p₁).symm
    rw [heq_fn]
    exact hint'.integral_prod_left
  rw [integral_prod _ hint_outer]
  have h_in2 (w : ℝ) :
      (∫ s : ℝ, Real.exp (t * (α w * w) + (t * β w) ^ 2 / 2) * Real.exp (t * α w * s)
        ∂(gaussianReal 0 1)) =
      Real.exp (t ^ 2 / 2) * (Real.exp (-(w - t * α w) ^ 2 / 2) * Real.exp (w ^ 2 / 2)) := by
    rw [integral_const_mul]
    have hmgf2 : ∫ s, Real.exp ((t * α w) * s) ∂(gaussianReal 0 1) =
        Real.exp ((t * α w) ^ 2 / 2) := by
      have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := 1)) (t * α w)
      simpa [mgf] using h
    rw [hmgf2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    have h1 := hαβ w
    have h2 : β w ^ 2 + α w ^ 2 = 1 - α w ^ 2 := by linarith
    calc t * (α w * w) + (t * β w) ^ 2 / 2 + (t * α w) ^ 2 / 2
        = t * α w * w + t ^ 2 / 2 * (β w ^ 2 + α w ^ 2) := by ring
      _ = t * α w * w + t ^ 2 / 2 * (1 - α w ^ 2) := by rw [h2]
      _ = t ^ 2 / 2 + (-(w - t * α w) ^ 2 / 2 + w ^ 2 / 2) := by ring
  simp_rw [h_in2, integral_const_mul]
  congr 1
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero)]
  simp_rw [smul_eq_mul, gaussianPDFReal_zero_one, mul_assoc]
  rw [integral_const_mul]
  congr 1; refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only [α]; rw [mul_comm (Real.exp (-(w ^ 2 / 2))), mul_assoc, ← Real.exp_add]
  simp only [show w ^ 2 / 2 + -(w ^ 2 / 2) = 0 by ring, Real.exp_zero, mul_one]

/-- **MGF upper tail bound**: `exp(-t²/2) M_Y(t) ≤ 1 + |t| / √(2π)` for all `t : ℝ`. -/
theorem exp_neg_half_sq_mul_mgf_linearDiff_le {a b : ℝ → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hab : ∀ u, a u ^ 2 + b u ^ 2 = 1) (ha_mem : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) :
    Real.exp (-t ^ 2 / 2) * mgf (linearDiffRV a b) (stdGaussian (EuclideanSpace ℝ (Fin 4))) t ≤
      1 + |t| / √(2 * π) := by
  let α : ℝ → ℝ := fun w ↦ a (√2 * w) / √2
  have hα_bd : ∀ w, α w ∈ Set.Icc (0 : ℝ) 1 := fun w ↦ by
    have h1 := ha_mem (√2 * w)
    have hs1 : (1 : ℝ) ≤ √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    constructor
    · exact div_nonneg h1.1 (Real.sqrt_nonneg _)
    · exact (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr (h1.2.trans hs1)
  have hmgf := mgf_linearDiff_eq ha hb hab t
  have hcancel : Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show -t ^ 2 / 2 + t ^ 2 / 2 = 0 by ring, Real.exp_zero]
  rw [hmgf, ← mul_assoc, hcancel, one_mul]
  let l : ℝ := min 0 t
  let r : ℝ := max 0 t
  have hlr : l ≤ r := (min_le_left 0 t).trans (le_max_left 0 t)
  have hrl : r - l = |t| := by
    dsimp [l, r]; rcases le_or_gt 0 t with ht | ht
    · simp [min_eq_left ht, max_eq_right ht, abs_of_nonneg ht]
    · simp [min_eq_right ht.le, max_eq_left ht.le, abs_of_neg ht]
  let g1 : ℝ → ℝ := (Iic l).indicator (fun w ↦ Real.exp (-(w - l) ^ 2 / 2))
  let g2 : ℝ → ℝ := (Ioc l r).indicator (fun _ ↦ (1 : ℝ))
  let g3 : ℝ → ℝ := (Ioi r).indicator (fun w ↦ Real.exp (-(w - r) ^ 2 / 2))
  have hi_base : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (ae_of_all _ fun u ↦ by dsimp only; congr 1; ring)
  have hg1_int : Integrable g1 := by
    have hshift : Integrable (fun w ↦ (Iic (0 : ℝ)).indicator (fun u ↦ Real.exp (-u ^ 2 / 2))
        (w - l)) :=
      (hi_base.indicator measurableSet_Iic).comp_sub_right l
    refine hshift.congr (ae_of_all _ fun w ↦ ?_)
    by_cases hw : w ≤ l
    · simp [g1, hw, show w - l ≤ 0 by linarith]
    · simp [g1, hw, show ¬ (w - l ≤ 0) by linarith]
  have hg2_int : Integrable g2 :=
    (integrableOn_const (μ := volume) (s := Ioc l r)
      (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hg3_int : Integrable g3 := by
    have hshift : Integrable (fun w ↦ (Ioi (0 : ℝ)).indicator (fun u ↦ Real.exp (-u ^ 2 / 2))
        (w - r)) :=
      (hi_base.indicator measurableSet_Ioi).comp_sub_right r
    refine hshift.congr (ae_of_all _ fun w ↦ ?_)
    by_cases hw : r < w
    · simp [g3, hw, show 0 < w - r by linarith]
    · simp [g3, hw, show ¬ (0 < w - r) by linarith]
  have hpt : ∀ w, Real.exp (-(w - t * α w) ^ 2 / 2) ≤ g1 w + g2 w + g3 w := fun w ↦ by
    have hta : t * α w ∈ Set.Icc l r := by
      rcases le_or_gt 0 t with ht | ht
      · have h0 : l = 0 := min_eq_left ht
        have h1 : r = t := max_eq_right ht
        rw [h0, h1]; exact ⟨mul_nonneg ht (hα_bd w).1, mul_le_of_le_one_right ht (hα_bd w).2⟩
      · have h0 : l = t := min_eq_right ht.le
        have h1 : r = 0 := max_eq_left ht.le
        rw [h0, h1]; constructor
        · nlinarith [(hα_bd w).2]
        · exact mul_nonpos_of_nonpos_of_nonneg ht.le (hα_bd w).1
    have hg1_nn : 0 ≤ g1 w := Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
    have hg2_nn : 0 ≤ g2 w := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hg3_nn : 0 ≤ g3 w := Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
    rcases le_or_gt w l with hwl | hwl
    · have hle : Real.exp (-(w - t * α w) ^ 2 / 2) ≤ Real.exp (-(w - l) ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        have : (w - l) ^ 2 ≤ (w - t * α w) ^ 2 := by nlinarith [hta.1]
        linarith
      have h_ind : g1 w = Real.exp (-(w - l) ^ 2 / 2) := Set.indicator_of_mem hwl _
      linarith
    · rcases le_or_gt w r with hwr | hwr
      · have hle : Real.exp (-(w - t * α w) ^ 2 / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (w - t * α w)])
        have h_ind : g2 w = 1 := Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hwl, hwr⟩) _
        linarith
      · have hle : Real.exp (-(w - t * α w) ^ 2 / 2) ≤ Real.exp (-(w - r) ^ 2 / 2) := by
          apply Real.exp_le_exp.mpr
          have : (w - r) ^ 2 ≤ (w - t * α w) ^ 2 := by nlinarith [hta.2]
          linarith
        have h_ind : g3 w = Real.exp (-(w - r) ^ 2 / 2) := Set.indicator_of_mem hwr _
        linarith
  have hf_int : Integrable (fun w ↦ Real.exp (-(w - t * α w) ^ 2 / 2)) :=
    ((hg1_int.add hg2_int).add hg3_int).mono'
      ((Real.continuous_exp.measurable.comp (((measurable_id.sub
        ((ha.comp (measurable_const.mul measurable_id)).div_const √2 |>.const_mul t)).pow_const
        2).neg.div_const 2)).aestronglyMeasurable)
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hpt w)
  have hint_le : ∫ w : ℝ, Real.exp (-(w - t * α w) ^ 2 / 2) ≤ √(2 * π) + |t| := by
    have hg12_int : Integrable (fun w ↦ g1 w + g2 w) := hg1_int.add hg2_int
    have hmono := integral_mono hf_int (hg12_int.add hg3_int) hpt
    simp only [Pi.add_apply] at hmono
    rw [integral_add hg12_int hg3_int, integral_add hg1_int hg2_int] at hmono
    have hi1 : ∫ w, g1 w = √(2 * π) / 2 := by
      dsimp [g1]; rw [integral_indicator measurableSet_Iic, integral_Iic_exp_neg_half_sq]
    have hi2 : ∫ w, g2 w = |t| := by
      dsimp [g2]; rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, mul_one,
        Real.volume_real_Ioc_of_le hlr, hrl]
    have hi3 : ∫ w, g3 w = √(2 * π) / 2 := by
      dsimp [g3]; rw [integral_indicator measurableSet_Ioi, integral_Ioi_exp_neg_half_sq]
    linarith
  have hpi_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  calc (√(2 * π))⁻¹ * ∫ w : ℝ, Real.exp (-(w - t * α w) ^ 2 / 2)
      ≤ (√(2 * π))⁻¹ * (√(2 * π) + |t|) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 1 + |t| / √(2 * π) := by field_simp [hpi_pos.ne']

private theorem integrable_exp_neg_alpha_sq {a : ℝ → ℝ} (ha : Measurable a)
    (ha_mem : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun w : ℝ ↦ Real.exp (-(w - t * (a (√2 * w) / √2)) ^ 2 / 2)) := by
  let α : ℝ → ℝ := fun w ↦ a (√2 * w) / √2
  have hα_bd : ∀ w, α w ∈ Set.Icc (0 : ℝ) 1 := fun w ↦ by
    have h1 := ha_mem (√2 * w)
    have hs1 : (1 : ℝ) ≤ √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact ⟨div_nonneg h1.1 (Real.sqrt_nonneg _),
      (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr (h1.2.trans hs1)⟩
  let l : ℝ := min 0 t
  let r : ℝ := max 0 t
  let g : ℝ → ℝ := fun w ↦ Real.exp (-(w - l) ^ 2 / 2) +
    (Ioc l r).indicator (fun _ ↦ (1 : ℝ)) w + Real.exp (-(w - r) ^ 2 / 2)
  have hg_base : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (ae_of_all _ fun u ↦ by dsimp only; congr 1; ring)
  have hg1 : Integrable (fun w : ℝ ↦ Real.exp (-(w - l) ^ 2 / 2)) := hg_base.comp_sub_right l
  have hg2 : Integrable ((Ioc l r).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrableOn_const (μ := volume) (s := Ioc l r)
      (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hg3 : Integrable (fun w : ℝ ↦ Real.exp (-(w - r) ^ 2 / 2)) := hg_base.comp_sub_right r
  refine ((hg1.add hg2).add hg3).mono'
    ((Real.continuous_exp.measurable.comp (((measurable_id.sub
      ((ha.comp (measurable_const.mul measurable_id)).div_const √2 |>.const_mul t)).pow_const
      2).neg.div_const 2)).aestronglyMeasurable) (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hta : t * α w ∈ Set.Icc l r := by
    rcases le_or_gt 0 t with ht | ht
    · rw [show l = 0 from min_eq_left ht, show r = t from max_eq_right ht]
      exact ⟨mul_nonneg ht (hα_bd w).1, mul_le_of_le_one_right ht (hα_bd w).2⟩
    · rw [show l = t from min_eq_right ht.le, show r = 0 from max_eq_left ht.le]
      exact ⟨by nlinarith [(hα_bd w).2], mul_nonpos_of_nonpos_of_nonneg ht.le (hα_bd w).1⟩
  have hpos1 : 0 ≤ Real.exp (-(w - l) ^ 2 / 2) := (Real.exp_pos _).le
  have hpos2 : 0 ≤ (Ioc l r).indicator (fun _ ↦ (1 : ℝ)) w :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hpos3 : 0 ≤ Real.exp (-(w - r) ^ 2 / 2) := (Real.exp_pos _).le
  rcases le_or_gt w l with hwl | hwl
  · have : Real.exp (-(w - t * α w) ^ 2 / 2) ≤ Real.exp (-(w - l) ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hta.1])
    dsimp [g]; linarith
  · rcases le_or_gt w r with hwr | hwr
    · have : Real.exp (-(w - t * α w) ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (w - t * α w)])
      have hind : (Ioc l r).indicator (fun _ ↦ (1 : ℝ)) w = 1 :=
        Set.indicator_of_mem (s := Ioc l r) (Set.mem_Ioc.mpr ⟨hwl, hwr⟩) _
      dsimp [g]; linarith
    · have : Real.exp (-(w - t * α w) ^ 2 / 2) ≤ Real.exp (-(w - r) ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hta.2])
      dsimp [g]; linarith

/-- **MGF positive lower tail bound**: `1 / 2 ≤ exp(-t²/2) M_Y(t)` for `t ≥ W₀ / α₊`. -/
theorem half_le_exp_neg_half_sq_mul_mgf_linearDiff_of_ge {a b : ℝ → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hab : ∀ u, a u ^ 2 + b u ^ 2 = 1) (ha_mem : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1)
    {W₀ αp : ℝ} (hαp : 0 < αp) (htail : ∀ w ≥ W₀, a (√2 * w) / √2 = αp)
    {t : ℝ} (ht : W₀ / αp ≤ t) :
    1 / 2 ≤ Real.exp (-t ^ 2 / 2) *
      mgf (linearDiffRV a b) (stdGaussian (EuclideanSpace ℝ (Fin 4))) t := by
  have hcancel : Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show -t ^ 2 / 2 + t ^ 2 / 2 = 0 by ring, Real.exp_zero]
  rw [mgf_linearDiff_eq ha hb hab t, ← mul_assoc, hcancel, one_mul]
  have hint := integrable_exp_neg_alpha_sq ha ha_mem t
  have hge := setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (s := Ioi (t * αp))
  have hcongr : ∫ w in Ioi (t * αp), Real.exp (-(w - t * (a (√2 * w) / √2)) ^ 2 / 2) =
      ∫ w in Ioi (t * αp), Real.exp (-(w - t * αp) ^ 2 / 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    have hw_ge : W₀ ≤ w := le_trans ((div_le_iff₀ hαp).mp ht) (le_of_lt hw)
    rw [htail w hw_ge]
  rw [hcongr, integral_Ioi_exp_neg_half_sq] at hge
  have hpi_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  calc 1 / 2 = (√(2 * π))⁻¹ * (√(2 * π) / 2) := by field_simp [hpi_pos.ne']
    _ ≤ (√(2 * π))⁻¹ * ∫ w : ℝ, Real.exp (-(w - t * (a (√2 * w) / √2)) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hge (by positivity)

/-- **MGF negative lower tail bound**: `1 / 2 ≤ exp(-t²/2) M_Y(t)` for `t ≤ -W₀ / α₋`. -/
theorem half_le_exp_neg_half_sq_mul_mgf_linearDiff_of_le {a b : ℝ → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hab : ∀ u, a u ^ 2 + b u ^ 2 = 1) (ha_mem : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1)
    {W₀ αm : ℝ} (hαm : 0 < αm) (htail : ∀ w ≤ -W₀, a (√2 * w) / √2 = αm)
    {t : ℝ} (ht : t ≤ -W₀ / αm) :
    1 / 2 ≤ Real.exp (-t ^ 2 / 2) *
      mgf (linearDiffRV a b) (stdGaussian (EuclideanSpace ℝ (Fin 4))) t := by
  have hcancel : Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show -t ^ 2 / 2 + t ^ 2 / 2 = 0 by ring, Real.exp_zero]
  rw [mgf_linearDiff_eq ha hb hab t, ← mul_assoc, hcancel, one_mul]
  have hint := integrable_exp_neg_alpha_sq ha ha_mem t
  have hge := setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    (s := Iic (t * αm))
  have hcongr : ∫ w in Iic (t * αm), Real.exp (-(w - t * (a (√2 * w) / √2)) ^ 2 / 2) =
      ∫ w in Iic (t * αm), Real.exp (-(w - t * αm) ^ 2 / 2) := by
    refine setIntegral_congr_fun measurableSet_Iic fun w hw ↦ ?_
    have hw_le : w ≤ -W₀ := le_trans hw ((le_div_iff₀ hαm).mp ht)
    rw [htail w hw_le]
  rw [hcongr, integral_Iic_exp_neg_half_sq] at hge
  have hpi_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  calc 1 / 2 = (√(2 * π))⁻¹ * (√(2 * π) / 2) := by field_simp [hpi_pos.ne']
    _ ≤ (√(2 * π))⁻¹ * ∫ w : ℝ, Real.exp (-(w - t * (a (√2 * w) / √2)) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hge (by positivity)

/-- **Expectation identity for `linearDiffRV`**:
`E[Y] = (√2)⁻¹ ∫_{(0, ∞)} (a(√2 w) - a(-√2 w)) w dN(0, 1)(w)`. -/
theorem integral_linearDiff_eq {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hab : ∀ u, a u ^ 2 + b u ^ 2 = 1) :
    ∫ z, linearDiffRV a b z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) =
      (√2)⁻¹ * ∫ w in Ioi (0 : ℝ), (a (√2 * w) - a (-√2 * w)) * w ∂(gaussianReal 0 1) := by
  have ha1 : ∀ u, |a u| ≤ 1 := fun u ↦ by
    have hsq : a u ^ 2 ≤ 1 := by linarith [sq_nonneg (b u), hab u]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hb1 : ∀ u, |b u| ≤ 1 := fun u ↦ by
    have hsq : b u ^ 2 ≤ 1 := by linarith [sq_nonneg (a u), hab u]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  let α : ℝ → ℝ := fun w ↦ a (√2 * w) / √2
  let β : ℝ → ℝ := fun w ↦ b (√2 * w)
  have hPhi : Measurable splitGauss4 :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).measurable.comp (Measurable.of_eval fun i ↦ by
      fin_cases i <;> dsimp <;> fun_prop)
  have h_id_int : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h_abs_int : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) := h_id_int.abs
  have hf1_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ α p.1.1 * p.1.1) stdGaussProd4 := by
    have hm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ α p.1.1 * p.1.1) :=
      ((ha.comp (measurable_const.mul measurable_fst.fst)).div_const √2).mul measurable_fst.fst
    have hdom : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |p.1.1|) stdGaussProd4 :=
      ((h_abs_int.comp_fst (ν := gaussianReal 0 1)).comp_fst
        (ν := (gaussianReal 0 1).prod (gaussianReal 0 1)))
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hα1 : |α p.1.1| ≤ 1 := by
      dsimp [α]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      exact (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr
        ((ha1 _).trans (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)))
    exact mul_le_of_le_one_left (abs_nonneg _) hα1
  have hf2_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ α p.1.1 * p.1.2) stdGaussProd4 := by
    have hm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ α p.1.1 * p.1.2) :=
      ((ha.comp (measurable_const.mul measurable_fst.fst)).div_const √2).mul measurable_fst.snd
    have hdom : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |p.1.2|) stdGaussProd4 :=
      ((h_abs_int.comp_snd (μ := gaussianReal 0 1)).comp_fst
        (ν := (gaussianReal 0 1).prod (gaussianReal 0 1)))
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hα1 : |α p.1.1| ≤ 1 := by
      dsimp [α]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      exact (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr
        ((ha1 _).trans (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)))
    exact mul_le_of_le_one_left (abs_nonneg _) hα1
  have hf3_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ β p.1.1 * p.2.1) stdGaussProd4 := by
    have hm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ β p.1.1 * p.2.1) :=
      (hb.comp (measurable_const.mul measurable_fst.fst)).mul measurable_snd.fst
    have hdom : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |p.2.1|) stdGaussProd4 :=
      ((h_abs_int.comp_fst (ν := gaussianReal 0 1)).comp_snd
        (μ := (gaussianReal 0 1).prod (gaussianReal 0 1)))
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hb1 _)
  have hid (p : (ℝ × ℝ) × (ℝ × ℝ)) :
      linearDiffRV a b (splitGauss4 p) = α p.1.1 * p.1.1 + α p.1.1 * p.1.2 + β p.1.1 * p.2.1 := by
    have hp0 : (splitGauss4 p).ofLp 0 = (p.1.1 + p.1.2) / √2 := rfl
    have hp1 : (splitGauss4 p).ofLp 1 = (p.1.2 - p.1.1) / √2 := rfl
    have hp2 : (splitGauss4 p).ofLp 2 = p.2.1 := rfl
    rw [linearDiffRV_apply, hp0, hp1, hp2]
    have hdiff : (p.1.1 + p.1.2) / √2 - (p.1.2 - p.1.1) / √2 = √2 * p.1.1 := by
      have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      rw [hs2]; ring
    rw [hdiff]; dsimp [α, β]; ring
  rw [← stdGaussProd4_map_splitGauss4,
    integral_map hPhi.aemeasurable (measurable_linearDiffRV ha hb).aestronglyMeasurable]
  simp_rw [hid]
  have hf12_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ α p.1.1 * p.1.1 + α p.1.1 * p.1.2)
      stdGaussProd4 := hf1_int.add hf2_int
  rw [integral_add hf12_int hf3_int, integral_add hf1_int hf2_int]
  have hi2 : ∫ p, α p.1.1 * p.1.2 ∂stdGaussProd4 = 0 := by
    dsimp [stdGaussProd4]
    rw [integral_prod _ hf2_int]
    have hin : ∀ p₁ : ℝ × ℝ, ∫ _ : ℝ × ℝ, α p₁.1 * p₁.2
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = α p₁.1 * p₁.2 := fun p₁ ↦ by
      rw [integral_const, probReal_univ, one_smul]
    simp_rw [hin, integral_prod_mul (L := ℝ) α (fun s : ℝ ↦ s), integral_id_gaussianReal, mul_zero]
  have hi3 : ∫ p, β p.1.1 * p.2.1 ∂stdGaussProd4 = 0 := by
    dsimp [stdGaussProd4]
    rw [integral_prod_mul (L := ℝ) (fun p₁ : ℝ × ℝ ↦ β p₁.1) (fun p₂ : ℝ × ℝ ↦ p₂.1),
      show ∫ p₂ : ℝ × ℝ, p₂.1 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 from by
        rw [show (fun p₂ : ℝ × ℝ ↦ p₂.1) = fun p₂ ↦ p₂.1 * (1 : ℝ) from
              funext fun _ ↦ (mul_one _).symm,
          integral_prod_mul (L := ℝ) (fun u : ℝ ↦ u) (fun _ : ℝ ↦ (1 : ℝ)),
          integral_id_gaussianReal, zero_mul],
      mul_zero]
  have hi1 : ∫ p, α p.1.1 * p.1.1 ∂stdGaussProd4 = ∫ w, α w * w ∂(gaussianReal 0 1) := by
    dsimp [stdGaussProd4]
    rw [show (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ α p.1.1 * p.1.1) =
          fun p ↦ (α p.1.1 * p.1.1) * (1 : ℝ) from funext fun _ ↦ (mul_one _).symm,
      integral_prod_mul (L := ℝ) (fun p₁ : ℝ × ℝ ↦ α p₁.1 * p₁.1) (fun _ : ℝ × ℝ ↦ (1 : ℝ)),
      integral_const, probReal_univ, one_smul, mul_one,
      show (fun p₁ : ℝ × ℝ ↦ α p₁.1 * p₁.1) =
          fun p₁ ↦ (α p₁.1 * p₁.1) * (1 : ℝ) from funext fun _ ↦ (mul_one _).symm,
      integral_prod_mul (L := ℝ) (fun w : ℝ ↦ α w * w) (fun _ : ℝ ↦ (1 : ℝ)),
      integral_const, probReal_univ, one_smul, mul_one]
  rw [hi1, hi2, hi3, add_zero, add_zero]
  have hw_int : Integrable (fun w : ℝ ↦ α w * w) (gaussianReal 0 1) := by
    refine h_abs_int.mono'
      ((((ha.comp (measurable_const.mul measurable_id)).div_const √2).mul
        measurable_id).aestronglyMeasurable) (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hα1 : |α w| ≤ 1 := by
      dsimp [α]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      exact (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr
        ((ha1 _).trans (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)))
    exact mul_le_of_le_one_left (abs_nonneg _) hα1
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hw_int, compl_Ioi]
  have hi_sym : ∫ w in Iic (0 : ℝ), α w * w ∂(gaussianReal 0 1) =
      - ∫ w in Ioi (0 : ℝ), α (-w) * w ∂(gaussianReal 0 1) := by
    have h_l : ∀ f : ℝ → ℝ, Integrable f (gaussianReal 0 1) →
        ∫ w in Iic (0 : ℝ), f w ∂(gaussianReal 0 1) =
          ∫ w in Ioi (0 : ℝ), f (-w) ∂(gaussianReal 0 1) := fun f hf ↦ by
      rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioi,
        integral_gaussianReal_eq_integral_smul one_ne_zero,
        integral_gaussianReal_eq_integral_smul one_ne_zero]
      simp_rw [smul_eq_mul]
      have hsub : (fun x ↦ gaussianPDFReal 0 1 x * (Iic (0 : ℝ)).indicator f x) =
          fun x ↦ (Iic (0 : ℝ)).indicator (fun y ↦ gaussianPDFReal 0 1 y * f y) x := by
        ext x; by_cases hx : x ≤ 0 <;> simp [hx]
      have hsub2 : (fun x ↦ gaussianPDFReal 0 1 x * (Ioi (0 : ℝ)).indicator (fun y ↦ f (-y)) x) =
          fun x ↦ (Ioi (0 : ℝ)).indicator (fun y ↦ gaussianPDFReal 0 1 (-y) * f (-y)) x := by
        ext x; by_cases hx : 0 < x <;> simp [hx, gaussianPDFReal_zero_neg]
      rw [hsub, hsub2, integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
        ← neg_zero, ← integral_comp_neg_Ioi 0, neg_zero]
    rw [h_l _ hw_int, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by ring
  rw [hi_sym, ← sub_eq_add_neg,
    ← integral_sub hw_int.integrableOn (by
      have hm : Measurable fun w ↦ α (-w) * w :=
        ((ha.comp (measurable_const.mul measurable_neg)).div_const √2).mul measurable_id
      have hint : Integrable (fun w ↦ α (-w) * w) (gaussianReal 0 1) := by
        refine h_abs_int.mono' hm.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hα1 : |α (-w)| ≤ 1 := by
          dsimp [α]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
          exact (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr
            ((ha1 _).trans (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)))
        exact mul_le_of_le_one_left (abs_nonneg _) hα1
      exact hint.integrableOn)]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  dsimp [α]; rw [mul_neg, neg_mul]; ring

/-- **Unified Non-Normality Theorem**: if `Y = linearDiffRV a b` has `a(u)² + b(u)² = 1`,
`a(u) ∈ [0, 1]`, positive constant tails `α₊, α₋ > 0`, and nonzero expectation `E[Y] ≠ 0`, then the
law of `Y` under `stdGaussian` is NOT `gaussianReal μ σsq` for any `(μ, σsq)`. -/
theorem not_gaussianReal_of_linearDiff {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (hab : ∀ u, a u ^ 2 + b u ^ 2 = 1) (ha_mem : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1)
    {W₀ αp αm : ℝ} (hαp : 0 < αp) (hαm : 0 < αm)
    (htail_p : ∀ w ≥ W₀, a (√2 * w) / √2 = αp)
    (htail_m : ∀ w ≤ -W₀, a (√2 * w) / √2 = αm)
    (hmean_ne : ∫ z, linearDiffRV a b z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) ≠ 0) :
    ¬ ∃ (μ : ℝ) (σsq : ℝ≥0),
      (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (linearDiffRV a b) = gaussianReal μ σsq := by
  rintro ⟨μ, σsq, hlaw⟩
  have hmgf_eq : ∀ t : ℝ,
      Real.exp (-t ^ 2 / 2) * mgf (linearDiffRV a b) (stdGaussian (EuclideanSpace ℝ (Fin 4))) t =
        Real.exp (μ * t + ((σsq : ℝ) - 1) * t ^ 2 / 2) := fun t ↦ by
    have h1 := mgf_gaussianReal (X := linearDiffRV a b) (μ := μ) (v := σsq)
      (p := stdGaussian (EuclideanSpace ℝ (Fin 4)))
      ⟨(measurable_linearDiffRV ha hb).aemeasurable, hlaw⟩ t
    rw [h1, ← Real.exp_add]; congr 1; ring
  have h_ub : ∀ t : ℝ, Real.exp (μ * t + ((σsq : ℝ) - 1) * t ^ 2 / 2) ≤ 1 + |t| / √(2 * π) :=
    fun t ↦ hmgf_eq t ▸ exp_neg_half_sq_mul_mgf_linearDiff_le ha hb hab ha_mem t
  have h_lb_p : ∀ t, W₀ / αp ≤ t → 1 / 2 ≤ Real.exp (μ * t + ((σsq : ℝ) - 1) * t ^ 2 / 2) :=
    fun t ht ↦ hmgf_eq t ▸ half_le_exp_neg_half_sq_mul_mgf_linearDiff_of_ge ha hb hab ha_mem
      hαp htail_p ht
  have h_lb_m : ∀ t, t ≤ -W₀ / αm → 1 / 2 ≤ Real.exp (μ * t + ((σsq : ℝ) - 1) * t ^ 2 / 2) :=
    fun t ht ↦ hmgf_eq t ▸ half_le_exp_neg_half_sq_mul_mgf_linearDiff_of_le ha hb hab ha_mem
      hαm htail_m ht
  have hv_eq : (σsq : ℝ) = 1 := by
    rcases lt_trichotomy (σsq : ℝ) 1 with hv | hv | hv
    · let t : ℝ := max (W₀ / αp) (max 1 ((2 * |μ| + 2 * Real.log 2 + 2) / (1 - (σsq : ℝ))))
      have ht1 : 1 ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
      have htp : W₀ / αp ≤ t := le_trans (le_max_left _ _) le_rfl
      have htr : (2 * |μ| + 2 * Real.log 2 + 2) / (1 - (σsq : ℝ)) ≤ t :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have h1v : 0 < 1 - (σsq : ℝ) := sub_pos.mpr hv
      have hprod : 2 * |μ| + 2 * Real.log 2 + 2 ≤ (1 - (σsq : ℝ)) * t :=
        (div_le_iff₀ h1v).mp htr |>.trans (by rw [mul_comm])
      have hexp_lt : μ * t + ((σsq : ℝ) - 1) * t ^ 2 / 2 < -Real.log 2 := by
        have hmu : μ * t ≤ |μ| * t := mul_le_mul_of_nonneg_right (le_abs_self μ) (by linarith)
        have hmid : (Real.log 2 + 1) ≤ ((1 - (σsq : ℝ)) * t / 2 - |μ|) := by linarith
        have hmul : (Real.log 2 + 1) * 1 ≤ ((1 - (σsq : ℝ)) * t / 2 - |μ|) * t :=
          mul_le_mul hmid ht1 zero_le_one (by linarith [Real.log_pos one_lt_two])
        nlinarith
      have h_contra : Real.exp (μ * t + ((σsq : ℝ) - 1) * t ^ 2 / 2) < 1 / 2 := by
        calc Real.exp (μ * t + ((σsq : ℝ) - 1) * t ^ 2 / 2) < Real.exp (-Real.log 2) :=
              Real.exp_lt_exp.mpr hexp_lt
          _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
      linarith [h_lb_p t htp]
    · exact hv
    · let t : ℝ := max 1 ((2 * (|μ| + 4)) / ((σsq : ℝ) - 1))
      have ht1 : 1 ≤ t := le_max_left _ _
      have hv1 : 0 < (σsq : ℝ) - 1 := sub_pos.mpr hv
      have hprod : 2 * (|μ| + 4) ≤ ((σsq : ℝ) - 1) * t :=
        (div_le_iff₀ hv1).mp (le_max_right _ _) |>.trans (by rw [mul_comm])
      have hexp_ge : 4 * t ≤ μ * t + ((σsq : ℝ) - 1) * t ^ 2 / 2 := by
        have hmu : -|μ| * t ≤ μ * t :=
          mul_le_mul_of_nonneg_right (neg_abs_le μ) (by linarith)
        have hmid : 4 ≤ ((σsq : ℝ) - 1) * t / 2 - |μ| := by linarith
        have hmul : 4 * t ≤ (((σsq : ℝ) - 1) * t / 2 - |μ|) * t :=
          mul_le_mul_of_nonneg_right hmid (by linarith)
        nlinarith
      have h_sq : 1 + 4 * t + 4 * t ^ 2 ≤ Real.exp (4 * t) := by
        have h1 := Real.add_one_le_exp (2 * t)
        have hpow : (1 + 2 * t) ^ 2 ≤ Real.exp (2 * t) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        rw [← Real.exp_nat_mul] at hpow
        push_cast at hpow
        rw [show (2 : ℝ) * (2 * t) = 4 * t by ring] at hpow
        nlinarith
      have hpi_gt : 1 < √(2 * π) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.two_le_pi])
      have h_rhs : 1 + |t| / √(2 * π) ≤ 1 + t := by
        rw [abs_of_pos (by linarith)]
        linarith [div_le_self (by linarith : 0 ≤ t) hpi_gt.le]
      have htsq : t ≤ t ^ 2 := by nlinarith
      linarith [h_ub t, Real.exp_le_exp.mpr hexp_ge]
  have hμ_eq : μ = 0 := by
    rcases lt_trichotomy μ 0 with hmu | hmu | hmu
    · let t : ℝ := max (W₀ / αp) (-(Real.log 2 + 1) / μ)
      have htp : W₀ / αp ≤ t := le_max_left _ _
      have htr : -(Real.log 2 + 1) / μ ≤ t := le_max_right _ _
      have hmu_lt : μ * t + ((σsq : ℝ) - 1) * t ^ 2 / 2 < -Real.log 2 := by
        rw [hv_eq, sub_self, zero_mul, zero_div, add_zero]
        have h1 : μ * t ≤ -(Real.log 2 + 1) := by
          have := mul_le_mul_of_nonpos_left htr hmu.le
          rwa [mul_div_cancel₀ _ hmu.ne] at this
        linarith
      have h_contra : Real.exp (μ * t + ((σsq : ℝ) - 1) * t ^ 2 / 2) < 1 / 2 := by
        calc Real.exp (μ * t + ((σsq : ℝ) - 1) * t ^ 2 / 2) < Real.exp (-Real.log 2) :=
              Real.exp_lt_exp.mpr hmu_lt
          _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
      linarith [h_lb_p t htp]
    · exact hmu
    · let t : ℝ := min (-W₀ / αm) (-(Real.log 2 + 1) / μ)
      have htm : t ≤ -W₀ / αm := min_le_left _ _
      have htr : t ≤ -(Real.log 2 + 1) / μ := min_le_right _ _
      have hmu_lt : μ * t + ((σsq : ℝ) - 1) * t ^ 2 / 2 < -Real.log 2 := by
        rw [hv_eq, sub_self, zero_mul, zero_div, add_zero]
        have h1 : μ * t ≤ -(Real.log 2 + 1) := by
          have := mul_le_mul_of_nonneg_left htr hmu.le
          rwa [mul_div_cancel₀ _ hmu.ne'] at this
        linarith
      have h_contra : Real.exp (μ * t + ((σsq : ℝ) - 1) * t ^ 2 / 2) < 1 / 2 := by
        calc Real.exp (μ * t + ((σsq : ℝ) - 1) * t ^ 2 / 2) < Real.exp (-Real.log 2) :=
              Real.exp_lt_exp.mpr hmu_lt
          _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
      linarith [h_lb_m t htm]
  have hmean0 : ∫ z, linearDiffRV a b z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) = 0 := by
    have hi : ∫ x, x ∂((stdGaussian (EuclideanSpace ℝ (Fin 4))).map (linearDiffRV a b)) =
        ∫ z, linearDiffRV a b z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) :=
      integral_map (measurable_linearDiffRV ha hb).aemeasurable measurable_id.aestronglyMeasurable
    rw [← hi, hlaw, hμ_eq, integral_id_gaussianReal]
  exact hmean_ne hmean0

private theorem integral_Ioi_pos_of_nonneg_of_ge_pos_on_Ioi {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioi 0) (gaussianReal 0 1))
    (hf_nn : ∀ w > 0, 0 ≤ f w) {W c : ℝ} (hW : 0 ≤ W) (hc : 0 < c)
    (hge : ∀ w > W, c ≤ f w) :
    0 < ∫ w in Ioi (0 : ℝ), f w ∂(gaussianReal 0 1) := by
  have h_pos_m : 0 < (gaussianReal 0 1).real (Ioi W) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero W]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hsub : Ioi W ⊆ Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hW
  have hge_W : c * (gaussianReal 0 1).real (Ioi W) ≤
      ∫ w in Ioi W, f w ∂(gaussianReal 0 1) := by
    have h1 := setIntegral_mono_on (integrableOn_const (μ := gaussianReal 0 1) (s := Ioi W)
      (C := c) (hs := measure_ne_top _ _)) (hf_int.mono_set hsub) measurableSet_Ioi
      fun w hw ↦ hge w hw
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using h1
  have hle_tot : ∫ w in Ioi W, f w ∂(gaussianReal 0 1) ≤
      ∫ w in Ioi (0 : ℝ), f w ∂(gaussianReal 0 1) := by
    have h1 : (Ioi W : Set ℝ) ⊆ Ioi 0 := hsub
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine integral_mono ((hf_int.mono_set h1).integrable_indicator measurableSet_Ioi)
      (hf_int.integrable_indicator measurableSet_Ioi) fun w ↦ ?_
    by_cases hw : w ∈ Ioi W
    · simp [hw, h1 hw]
    · simp only [Set.indicator_of_notMem hw]
      exact Set.indicator_nonneg (fun _ h0 ↦ hf_nn _ h0) _
  exact lt_of_lt_of_le (mul_pos hc h_pos_m) (hge_W.trans hle_tot)

private theorem integrableOn_gaussianReal_mul_id {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∃ C : ℝ, ∀ w, |g w| ≤ C) :
    IntegrableOn (fun w : ℝ ↦ g w * w) (Ioi 0) (gaussianReal 0 1) := by
  rcases hg_bd with ⟨C, hC⟩
  have hid : Integrable (fun w : ℝ ↦ |C| * |w|) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl |>.abs.const_mul |C|
  refine (hid.mono' ((hg_meas.mul measurable_id).aestronglyMeasurable)
    (ae_of_all _ fun w ↦ ?_)).integrableOn
  rw [Real.norm_eq_abs]; change |g w * w| ≤ |C| * |w|; rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((hC w).trans (le_abs_self C)) (abs_nonneg w)

/-- **Nonzero expectation and non-normality of `etcLimitRV`**: for `ε ∈ (0, 2) \ {1}`,
`etcLimitRV eps` is not normally distributed (`< 0` mean for `ε ∈ (0, 1)`, `> 0` for `ε ∈ (1, 2)`).
-/
theorem etcLimitRV_not_gaussianReal {eps : ℝ} (heps : eps ∈ Set.Ioo (0 : ℝ) 2) (heps1 : eps ≠ 1) :
    ∫ z, etcLimitRV eps z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) ≠ 0 ∧
      ¬ ∃ (μ : ℝ) (σsq : ℝ≥0),
        (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (etcLimitRV eps) = gaussianReal μ σsq := by
  let a : ℝ → ℝ := fun u ↦ if 0 < u then √(1 / (3 - eps)) else √(1 / (1 + eps))
  let b : ℝ → ℝ := fun u ↦ if 0 < u then √((2 - eps) / (3 - eps)) else √(eps / (1 + eps))
  have ha : Measurable a := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const
  have hb : Measurable b := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const
  have hab : ∀ u, a u ^ 2 + b u ^ 2 = 1 := fun u ↦ by
    dsimp [a, b]; split_ifs
    · rw [Real.sq_sqrt (div_nonneg zero_le_one (by linarith [heps.2])),
        Real.sq_sqrt (div_nonneg (by linarith [heps.2]) (by linarith [heps.2])), ← add_div,
        show (1 : ℝ) + (2 - eps) = 3 - eps by ring, div_self (by linarith [heps.2])]
    · rw [Real.sq_sqrt (div_nonneg zero_le_one (by linarith [heps.1])),
        Real.sq_sqrt (div_nonneg heps.1.le (by linarith [heps.1])), ← add_div,
        div_self (by linarith [heps.1])]
  have ha_mem : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1 := fun u ↦ by
    dsimp [a]; split_ifs <;> constructor <;>
      first | exact Real.sqrt_nonneg _ | exact Real.sqrt_le_one.mpr (by
        first | exact (div_le_one (by linarith [heps.2])).mpr (by linarith [heps.2])
              | exact (div_le_one (by linarith [heps.1])).mpr (by linarith [heps.1]))
  let neg2Lin : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun z ↦ WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1, -z.ofLp 2, z.ofLp 3]
      invFun := fun z ↦ WithLp.toLp 2 ![z.ofLp 0, z.ofLp 1, -z.ofLp 2, z.ofLp 3]
      left_inv := fun z ↦ by ext i; fin_cases i <;> simp
      right_inv := fun z ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  let neg2 : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.ofBounds neg2Lin
      (fun x ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        change x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + (-x.ofLp 2) ^ 2 + x.ofLp 3 ^ 2 ≤
          x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 + x.ofLp 3 ^ 2
        rw [neg_sq])
      (fun y ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
        change y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + (-y.ofLp 2) ^ 2 + y.ofLp 3 ^ 2 ≤
          y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + y.ofLp 2 ^ 2 + y.ofLp 3 ^ 2
        rw [neg_sq])
  have hcomp_eq : linearDiffRV a b ∘ neg2 = etcLimitRV eps := by
    ext z
    have h0 : (neg2 z).ofLp 0 = z.ofLp 0 := rfl
    have h1 : (neg2 z).ofLp 1 = z.ofLp 1 := rfl
    have h2 : (neg2 z).ofLp 2 = -z.ofLp 2 := rfl
    simp only [Function.comp_apply, linearDiffRV_apply, a, b, etcLimitRV_apply, h0, h1, h2]
    by_cases h : z.ofLp 1 < z.ofLp 0
    · have h' : 0 < z.ofLp 0 - z.ofLp 1 := sub_pos.mpr h
      simp only [h, h', ↓reduceIte]
      have hsq : √((2 - eps) / (3 - eps)) = √(1 / (3 - eps)) * √(2 - eps) := by
        rw [← Real.sqrt_mul (div_nonneg zero_le_one (by linarith [heps.2])), one_div_mul_eq_div]
      rw [hsq]; ring
    · have h' : ¬ (0 < z.ofLp 0 - z.ofLp 1) := mt sub_pos.mp h
      simp only [h, h', ↓reduceIte]
      have hsq : √(eps / (1 + eps)) = √(1 / (1 + eps)) * √eps := by
        rw [← Real.sqrt_mul (div_nonneg zero_le_one (by linarith [heps.1])), one_div_mul_eq_div]
      rw [hsq]; ring
  have hmap_eq : (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (etcLimitRV eps) =
      (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (linearDiffRV a b) := by
    rw [← hcomp_eq, ← Measure.map_map (measurable_linearDiffRV ha hb) neg2.continuous.measurable,
      stdGaussian_map neg2]
  have hmean_eq : ∫ z, etcLimitRV eps z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) =
      ∫ z, linearDiffRV a b z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) := by
    have hi1 : ∫ x, x ∂((stdGaussian (EuclideanSpace ℝ (Fin 4))).map (etcLimitRV eps)) =
        ∫ z, etcLimitRV eps z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) :=
      integral_map (measurable_etcLimitRV eps).aemeasurable measurable_id.aestronglyMeasurable
    have hi2 : ∫ x, x ∂((stdGaussian (EuclideanSpace ℝ (Fin 4))).map (linearDiffRV a b)) =
        ∫ z, linearDiffRV a b z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) :=
      integral_map (measurable_linearDiffRV ha hb).aemeasurable measurable_id.aestronglyMeasurable
    rw [← hi1, hmap_eq, hi2]
  have hmean_val : ∫ z, linearDiffRV a b z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) =
      (√2)⁻¹ * (√(1 / (3 - eps)) - √(1 / (1 + eps))) *
        ∫ w in Ioi (0 : ℝ), w ∂(gaussianReal 0 1) := by
    rw [integral_linearDiff_eq ha hb hab, ← integral_const_mul]
    symm; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    have hp : 0 < √2 * w := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hw
    have hm : ¬ (0 < -√2 * w) := not_lt.mpr (by nlinarith [Real.sqrt_nonneg 2, hw])
    dsimp [a]; simp only [hp, hm, ↓reduceIte]; ring
  have hw_pos : 0 < ∫ w in Ioi (0 : ℝ), w ∂(gaussianReal 0 1) :=
    integral_Ioi_pos_of_nonneg_of_ge_pos_on_Ioi
      (integrableOn_gaussianReal_mul_id (measurable_const (a := (1 : ℝ)))
        ⟨1, fun _ ↦ by norm_num⟩ |>.congr_fun (fun w _ ↦ by simp) measurableSet_Ioi)
      (fun w hw ↦ hw.le) (W := 1) (c := 1) zero_le_one zero_lt_one (fun w hw ↦ hw.le)
  have hdiff_ne : √(1 / (3 - eps)) - √(1 / (1 + eps)) ≠ 0 := by
    intro h0
    have heq : √(1 / (3 - eps)) = √(1 / (1 + eps)) := sub_eq_zero.mp h0
    have hsq := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (div_nonneg zero_le_one (by linarith [heps.2])),
      Real.sq_sqrt (div_nonneg zero_le_one (by linarith [heps.1]))] at hsq
    field_simp [show (3 - eps : ℝ) ≠ 0 by linarith [heps.2],
      show (1 + eps : ℝ) ≠ 0 by linarith [heps.1]] at hsq
    exact heps1 (by linarith)
  have hmean_ne : ∫ z, linearDiffRV a b z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) ≠ 0 := by
    rw [hmean_val]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne') hdiff_ne)
      hw_pos.ne'
  refine ⟨hmean_eq ▸ hmean_ne, ?_⟩
  rw [hmap_eq]
  exact not_gaussianReal_of_linearDiff ha hb hab ha_mem (W₀ := 1)
    (αp := √(1 / (3 - eps)) / √2) (αm := √(1 / (1 + eps)) / √2)
    (div_pos (Real.sqrt_pos.mpr (div_pos zero_lt_one (by linarith [heps.2])))
      (Real.sqrt_pos.mpr (by norm_num)))
    (div_pos (Real.sqrt_pos.mpr (div_pos zero_lt_one (by linarith [heps.1])))
      (Real.sqrt_pos.mpr (by norm_num)))
    (fun w hw ↦ by
      have hp : 0 < √2 * w := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
      dsimp [a]; simp only [hp, ↓reduceIte])
    (fun w hw ↦ by
      have hm : ¬ (0 < √2 * w) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos
        (Real.sqrt_nonneg _) (by linarith))
      dsimp [a]; simp only [hm, ↓reduceIte])
    hmean_ne

/-- **Nonzero expectation and non-normality of `ucbLimitRV`**: for `π_max ∈ (1/2, 1]`,
`ucbLimitRV piMax` has negative mean and is not normally distributed. -/
theorem ucbLimitRV_not_gaussianReal {piMax : ℝ} (hpiMax : piMax ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    ∫ z, ucbLimitRV piMax z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) < 0 ∧
      ¬ ∃ (μ : ℝ) (σsq : ℝ≥0),
        (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (ucbLimitRV piMax) = gaussianReal μ σsq := by
  let a : ℝ → ℝ := fun u ↦ if 0 < u then
    √((1 / 2) / (1 / 2 + piMax)) else √((1 / 2) / (3 / 2 - piMax))
  let b : ℝ → ℝ := fun u ↦ if 0 < u then
    √(piMax / (1 / 2 + piMax)) else √((1 - piMax) / (3 / 2 - piMax))
  have ha : Measurable a := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const
  have hb : Measurable b := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const
  have hpi0 : 0 < piMax := by linarith [hpiMax.1]
  have hab : ∀ u, a u ^ 2 + b u ^ 2 = 1 := fun u ↦ by
    dsimp [a, b]; split_ifs
    · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div,
        div_self (by linarith)]
    · rw [Real.sq_sqrt (div_nonneg (by norm_num) (by linarith [hpiMax.2])),
        Real.sq_sqrt (div_nonneg (by linarith [hpiMax.2]) (by linarith [hpiMax.2])), ← add_div,
        show (1 / 2 : ℝ) + (1 - piMax) = 3 / 2 - piMax by ring,
        div_self (by linarith [hpiMax.2])]
  have ha_mem : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1 := fun u ↦ by
    dsimp [a]; split_ifs <;> constructor <;>
      first | exact Real.sqrt_nonneg _ | exact Real.sqrt_le_one.mpr (by
        first | exact (div_le_one (by linarith)).mpr (by linarith)
              | exact (div_le_one (by linarith [hpiMax.2])).mpr (by linarith [hpiMax.2]))
  have hrv_eq : ucbLimitRV piMax = linearDiffRV a b := by
    ext z; simp only [ucbLimitRV_apply, linearDiffRV_apply]; dsimp [a, b]
    by_cases h : z.ofLp 1 < z.ofLp 0
    · simp only [h, sub_pos.mpr h, ↓reduceIte]
    · simp only [h, mt sub_pos.mp h, ↓reduceIte]
  have hw_pos : 0 < ∫ w in Ioi (0 : ℝ), w ∂(gaussianReal 0 1) :=
    integral_Ioi_pos_of_nonneg_of_ge_pos_on_Ioi
      (integrableOn_gaussianReal_mul_id (measurable_const (a := (1 : ℝ)))
        ⟨1, fun _ ↦ by norm_num⟩ |>.congr_fun (fun w _ ↦ by simp) measurableSet_Ioi)
      (fun w hw ↦ hw.le) (W := 1) (c := 1) zero_le_one zero_lt_one (fun w hw ↦ hw.le)
  have hdiff_neg : √((1 / 2) / (1 / 2 + piMax)) - √((1 / 2) / (3 / 2 - piMax)) < 0 := by
    rw [sub_neg]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    exact div_lt_div_of_pos_left (by norm_num) (by linarith [hpiMax.2]) (by linarith [hpiMax.1])
  have hmean_neg : ∫ z, ucbLimitRV piMax z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) < 0 := by
    rw [hrv_eq, integral_linearDiff_eq ha hb hab]
    have hval : ∫ w in Ioi (0 : ℝ), (a (√2 * w) - a (-√2 * w)) * w ∂(gaussianReal 0 1) =
        (√((1 / 2) / (1 / 2 + piMax)) - √((1 / 2) / (3 / 2 - piMax))) *
          ∫ w in Ioi (0 : ℝ), w ∂(gaussianReal 0 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      have hp : 0 < √2 * w := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hw
      have hm : ¬ (0 < -√2 * w) := not_lt.mpr (by nlinarith [Real.sqrt_nonneg 2, hw])
      dsimp [a]; simp only [hp, hm, ↓reduceIte]
    rw [hval]
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos hdiff_neg hw_pos)
  refine ⟨hmean_neg, ?_⟩
  rw [hrv_eq]
  exact not_gaussianReal_of_linearDiff ha hb hab ha_mem (W₀ := 1)
    (αp := √((1 / 2) / (1 / 2 + piMax)) / √2) (αm := √((1 / 2) / (3 / 2 - piMax)) / √2)
    (div_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) (by linarith)))
      (Real.sqrt_pos.mpr (by norm_num)))
    (div_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) (by linarith [hpiMax.2])))
      (Real.sqrt_pos.mpr (by norm_num)))
    (fun w hw ↦ by
      have hp : 0 < √2 * w := mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
      dsimp [a]; simp only [hp, ↓reduceIte])
    (fun w hw ↦ by
      have hm : ¬ (0 < √2 * w) := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _)
        (by linarith))
      dsimp [a]; simp only [hm, ↓reduceIte])
    (hrv_eq ▸ hmean_neg.ne)

/-- **Nonzero expectation and non-normality of `thompsonLimitRV`**: for `0 < π_min < π_max < 1`,
`thompsonLimitRV piMin piMax` has strictly negative mean and is not normally distributed. -/
theorem thompsonLimitRV_not_gaussianReal {piMin piMax : ℝ} (h0 : 0 < piMin) (hlt : piMin < piMax)
    (h1 : piMax < 1) :
    ∫ z, thompsonLimitRV piMin piMax z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) < 0 ∧
      ¬ ∃ (μ : ℝ) (σsq : ℝ≥0),
        (stdGaussian (EuclideanSpace ℝ (Fin 4))).map (thompsonLimitRV piMin piMax) =
          gaussianReal μ σsq := by
  let clip : ℝ → ℝ := fun u ↦ max piMin (min piMax (cdf (gaussianReal 0 1) (u / √2)))
  let a : ℝ → ℝ := fun u ↦ √((1 / 2) / (1 / 2 + clip u))
  let b : ℝ → ℝ := fun u ↦ √(clip u / (1 / 2 + clip u))
  have hclip_meas : Measurable clip := measurable_const.max (measurable_const.min
    ((monotone_cdf (gaussianReal 0 1)).measurable.comp (measurable_id.div_const √2)))
  have hclip_mem : ∀ u, clip u ∈ Set.Icc piMin piMax := fun u ↦
    ⟨le_max_left _ _, max_le hlt.le (min_le_left _ _)⟩
  have ha : Measurable a :=
    Real.continuous_sqrt.measurable.comp (measurable_const.div (measurable_const.add hclip_meas))
  have hb : Measurable b :=
    Real.continuous_sqrt.measurable.comp (hclip_meas.div (measurable_const.add hclip_meas))
  have hab : ∀ u, a u ^ 2 + b u ^ 2 = 1 := fun u ↦ by
    have hc := hclip_mem u
    have hden : 0 < 1 / 2 + clip u := by linarith [hc.1]
    dsimp [a, b]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (div_nonneg (by linarith [hc.1])
      hden.le), ← add_div, div_self hden.ne']
  have ha_mem : ∀ u, a u ∈ Set.Icc (0 : ℝ) 1 := fun u ↦ by
    have hc := hclip_mem u
    have hden : 0 < 1 / 2 + clip u := by linarith [hc.1]
    dsimp [a]; exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr
      ((div_le_one hden).mpr (by linarith [hc.1]))⟩
  have hrv_eq : thompsonLimitRV piMin piMax = linearDiffRV a b := by
    ext z; simp only [thompsonLimitRV_apply, thompsonClipProb_def, linearDiffRV_apply, a, b, clip]
  obtain ⟨W₁, hW₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (Ioi_mem_nhds h1))
  obtain ⟨W₂, hW₂⟩ := Filter.eventually_atBot.mp
    ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually (Iio_mem_nhds h0))
  let W₀ : ℝ := max 1 (max W₁ (-W₂))
  have hW₀_ge1 : 1 ≤ W₀ := le_max_left _ _
  have hclip_p : ∀ w ≥ W₀, clip (√2 * w) = piMax := fun w hw ↦ by
    have hcdf : piMax ≤ cdf (gaussianReal 0 1) w :=
      (hW₁ w (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw)).le
    have hdiv : (√2 * w) / √2 = w := by
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    dsimp [clip]; rw [hdiv, min_eq_left hcdf, max_eq_right hlt.le]
  have hclip_m : ∀ w ≤ -W₀, clip (√2 * w) = piMin := fun w hw ↦ by
    have hcdf : cdf (gaussianReal 0 1) w ≤ piMin :=
      (hW₂ w (by linarith [le_trans (le_max_right W₁ (-W₂)) (le_max_right 1 _)])).le
    have hdiv : (√2 * w) / √2 = w := by
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    dsimp [clip]; rw [hdiv, min_eq_right (hcdf.trans hlt.le), max_eq_left hcdf]
  have hdiff_pos : 0 < √((1 / 2) / (1 / 2 + piMin)) - √((1 / 2) / (1 / 2 + piMax)) := by
    rw [sub_pos]; refine Real.sqrt_lt_sqrt (div_nonneg (by norm_num) (by linarith)) ?_
    exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  have hmean_neg :
      ∫ z, thompsonLimitRV piMin piMax z ∂(stdGaussian (EuclideanSpace ℝ (Fin 4))) < 0 := by
    rw [hrv_eq, integral_linearDiff_eq ha hb hab]
    have hpos_int : 0 < ∫ w in Ioi (0 : ℝ), (a (-√2 * w) - a (√2 * w)) * w ∂(gaussianReal 0 1) := by
      refine integral_Ioi_pos_of_nonneg_of_ge_pos_on_Ioi
        (integrableOn_gaussianReal_mul_id
          ((ha.comp (measurable_const.mul measurable_id)).sub
            (ha.comp (measurable_const.mul measurable_id)))
          ⟨2, fun w ↦ (abs_sub _ _).trans (by
            linarith [(ha_mem (-√2 * w)).2, abs_of_nonneg (ha_mem (-√2 * w)).1,
              (ha_mem (√2 * w)).2, abs_of_nonneg (ha_mem (√2 * w)).1])⟩)
        (fun w hw ↦ mul_nonneg (sub_nonneg.mpr <| by
          have hcm : clip (-√2 * w) ≤ clip (√2 * w) := by
            have hle_c : cdf (gaussianReal 0 1) ((-√2 * w) / √2) ≤
                cdf (gaussianReal 0 1) ((√2 * w) / √2) :=
              monotone_cdf (gaussianReal 0 1) (by
                have hs : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
                field_simp [hs.ne']; linarith)
            exact max_le_max_left _ (min_le_min_left _ hle_c)
          refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) ?_ (by linarith))
          linarith [(hclip_mem (-√2 * w)).1]) hw.le)
        (W := W₀) (c := (√((1 / 2) / (1 / 2 + piMin)) - √((1 / 2) / (1 / 2 + piMax))) * W₀)
        (by linarith) (mul_pos hdiff_pos (by linarith))
        (fun w hw ↦ by
          have hw_ge : W₀ ≤ w := hw.le
          have hwm_le : -w ≤ -W₀ := by linarith
          have h1 := hclip_p w hw_ge
          have h2 : clip (-√2 * w) = piMin := by
            rw [show -√2 * w = √2 * (-w) by ring]; exact hclip_m (-w) hwm_le
          have heq : a (-√2 * w) - a (√2 * w) =
              √((1 / 2) / (1 / 2 + piMin)) - √((1 / 2) / (1 / 2 + piMax)) := by
            dsimp [a]; rw [h1, h2]
          rw [heq]; exact mul_le_mul_of_nonneg_left hw_ge hdiff_pos.le)
    have hneg_eq : ∫ w in Ioi (0 : ℝ), (a (√2 * w) - a (-√2 * w)) * w ∂(gaussianReal 0 1) =
        - ∫ w in Ioi (0 : ℝ), (a (-√2 * w) - a (√2 * w)) * w ∂(gaussianReal 0 1) := by
      rw [← integral_neg]; refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by ring
    rw [hneg_eq]; exact mul_neg_of_pos_of_neg (by positivity) (neg_lt_zero.mpr hpos_int)
  refine ⟨hmean_neg, ?_⟩
  rw [hrv_eq]
  exact not_gaussianReal_of_linearDiff ha hb hab ha_mem (W₀ := W₀)
    (αp := √((1 / 2) / (1 / 2 + piMax)) / √2) (αm := √((1 / 2) / (1 / 2 + piMin)) / √2)
    (div_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) (by linarith)))
      (Real.sqrt_pos.mpr (by norm_num)))
    (div_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) (by linarith)))
      (Real.sqrt_pos.mpr (by norm_num)))
    (fun w hw ↦ by dsimp [a]; rw [hclip_p w hw])
    (fun w hw ↦ by dsimp [a]; rw [hclip_m w hw])
    (hrv_eq ▸ hmean_neg.ne)

/-- If `X T →^d Y` under `stdGaussian`, and `(stdGaussian _).map Y` is not any `gaussianReal`,
then `X T` cannot converge in distribution to any `gaussianReal μ σsq`. -/
theorem not_tendstoInDistribution_gaussianReal_of_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    {Y : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hX : TendstoInDistribution X atTop Y (fun _ ↦ P) (stdGaussian (EuclideanSpace ℝ (Fin 4))))
    (hnon : ¬ ∃ (μ : ℝ) (σsq : ℝ≥0),
      (stdGaussian (EuclideanSpace ℝ (Fin 4))).map Y = gaussianReal μ σsq) :
    ¬ ∃ (μ : ℝ) (σsq : ℝ≥0), TendstoInDistribution X atTop id (fun _ ↦ P) (gaussianReal μ σsq) := by
  rintro ⟨μ, σsq, hG⟩
  refine hnon ⟨μ, σsq, ?_⟩
  simpa using tendstoInDistribution_unique X hX hG

end NonNormalityEngine

end Papers.arxiv_2511_18750

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takumi Fujiyama, Yoshihiro Kanno,
   "Second-order cone programming for distributionally robust compliance optimization of trusses
   considering input distribution uncertainty", arXiv:2504.01678,
   https://arxiv.org/abs/2504.01678, DOI: https://doi.org/10.1007/s11081-025-10049-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01678.KernelDRO
public import PaperLib.Optimization.Conic.SecondOrderCone

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Uniform Kernel Evaluation and Second-Order Cone Reformulation

This module formalizes the uniform (rectangular) kernel specialization of the smoothed excess-loss
function `upsilonKernel` and its second-order cone programming (SOCP) reformulation from Section 4
and Appendix A.3 of Fujiyama and Kanno (arXiv:2504.01678), building on
`ProbabilityTheory.rectKernel`, `ProperCone.secondOrderCone`, and `upsilonKernel` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2504_01678.rectKernel_eq_ite`: piecewise form of the uniform kernel.
- `Papers.arxiv_2504_01678.kernelCdf_rectKernel_eq`,
  `Papers.arxiv_2504_01678.kernelFirstMoment_rectKernel_eq`,
  `Papers.arxiv_2504_01678.kernelPsi_rectKernel_eq`,
  `Papers.arxiv_2504_01678.upsilonKernel_rectKernel_eq`: closed-form piecewise evaluations of
  the tail integrals and smoothed excess-loss kernel for `rectKernel`.
- `Papers.arxiv_2504_01678.UniformUpsilonVariables`,
  `Papers.arxiv_2504_01678.UniformUpsilonFeasible`,
  `Papers.arxiv_2504_01678.uniformUpsilonObj`: decision variables, SOCP feasibility predicate,
  and linear objective for the uniform kernel SOCP epigraph representation.
- `Papers.arxiv_2504_01678.upsilonKernel_rectKernel_le_uniformUpsilonObj`,
  `Papers.arxiv_2504_01678.exists_uniformUpsilon_eq_upsilonKernel`,
  `Papers.arxiv_2504_01678.isLeast_uniformUpsilonObj`,
  `Papers.arxiv_2504_01678.upsilonKernel_rectKernel_eq_sInf_socp`: weak duality, attainability,
  and exact SOCP optimal-value identity for `upsilonKernel rectKernel`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01678

open MeasureTheory Filter Set ProbabilityTheory

/-! ### Uniform kernel piecewise characterization -/

/-- The rectangular kernel `ProbabilityTheory.rectKernel` equals `1 / 2` on `|y| ≤ 1` and `0`
otherwise. -/
theorem rectKernel_eq_ite (y : ℝ) :
    rectKernel y = if |y| ≤ 1 then (1 / 2 : ℝ) else 0 := by
  rw [rectKernel_apply]
  by_cases hy : |y| ≤ 1
  · have hmem : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy
    simp [hy, hmem]
  · have hmem : y ∉ Set.Icc (-1 : ℝ) 1 := fun h ↦ hy (abs_le.mpr h)
    simp [hy, hmem]

/-- On `|y| ≤ 1`, `ProbabilityTheory.rectKernel` takes the constant value `1 / 2`. -/
lemma rectKernel_eq_one_half_of_abs_le {y : ℝ} (hy : |y| ≤ 1) :
    rectKernel y = (1 / 2 : ℝ) := by
  rw [rectKernel_eq_ite]
  simp [hy]

/-- Outside `|y| ≤ 1`, `ProbabilityTheory.rectKernel` vanishes. -/
lemma rectKernel_eq_zero_of_one_lt_abs {y : ℝ} (hy : 1 < |y|) :
    rectKernel y = 0 := by
  rw [rectKernel_eq_ite]
  simp [not_le.mpr hy]

/-! ### Tail integrals and smoothed excess-loss kernel for the uniform kernel -/

private lemma setIntegral_Iic_mul_rectKernel_eq {t : ℝ} (g : ℝ → ℝ) :
    ∫ y in Set.Iic t, g y * rectKernel y =
      if t < -1 then 0
      else if t < 1 then ∫ y in (-1 : ℝ)..t, g y * (1 / 2 : ℝ)
      else ∫ y in (-1 : ℝ)..1, g y * (1 / 2 : ℝ) := by
  have hfun : (fun y ↦ g y * rectKernel y) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun y ↦ g y * (1 / 2 : ℝ)) := by
    ext y
    rw [rectKernel_apply]
    by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hy]
  rw [hfun, setIntegral_indicator measurableSet_Icc]
  split_ifs with ht1 ht2
  · have hinter : Set.Iic t ∩ Set.Icc (-1 : ℝ) 1 = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      intro hy
      linarith [hy.1, hy.2.1]
    rw [hinter, setIntegral_empty]
  · have hge1 : -1 ≤ t := not_lt.mp ht1
    have hinter : Set.Iic t ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) t := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun hy ↦ ⟨hy.2.1, hy.1⟩, fun hy ↦ ⟨hy.2, hy.1, hy.2.trans ht2.le⟩⟩
    rw [hinter, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hge1]
  · have hge2 : 1 ≤ t := not_lt.mp ht2
    have hinter : Set.Iic t ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun hy ↦ hy.2, fun hy ↦ ⟨hy.2.trans hge2, hy⟩⟩
    rw [hinter, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

/-- Tail cumulative integral `kernelCdf rectKernel t` of the uniform kernel. -/
theorem kernelCdf_rectKernel_eq (t : ℝ) :
    kernelCdf rectKernel t = if t < -1 then 0 else if t < 1 then (t + 1) / 2 else 1 := by
  rw [kernelCdf_apply]
  have h1 : ∫ y in Set.Iic t, rectKernel y = ∫ y in Set.Iic t, (1 : ℝ) * rectKernel y := by
    simp only [one_mul]
  rw [h1, setIntegral_Iic_mul_rectKernel_eq (fun _ ↦ (1 : ℝ))]
  split_ifs
  · rfl
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    ring

/-- Tail first moment `kernelFirstMoment rectKernel t` of the uniform kernel. -/
theorem kernelFirstMoment_rectKernel_eq (t : ℝ) :
    kernelFirstMoment rectKernel t =
      if t < -1 then 0 else if t < 1 then (t ^ 2 - 1) / 4 else 0 := by
  rw [kernelFirstMoment_apply, setIntegral_Iic_mul_rectKernel_eq (fun y ↦ y)]
  have hint : ∀ b : ℝ, ∫ y in (-1 : ℝ)..b, y * (1 / 2 : ℝ) = (b ^ 2 - 1) / 4 := fun b ↦ by
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) b,
        HasDerivAt (fun y : ℝ ↦ y ^ 2 / 4) (x * (1 / 2 : ℝ)) x := fun x _ ↦ by
      have hx := (hasDerivAt_pow 2 x).div_const 4
      convert hx using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.mul continuous_const).intervalIntegrable (-1) b)]
    ring
  split_ifs
  · rfl
  · exact hint t
  · rw [hint 1]
    ring

/-- Normalized smoothed excess-loss kernel `kernelPsi rectKernel t` of the uniform kernel. -/
theorem kernelPsi_rectKernel_eq (t : ℝ) :
    kernelPsi rectKernel t =
      if t < -1 then 0 else if t < 1 then (t + 1) ^ 2 / 4 else t := by
  rw [kernelPsi_apply, kernelCdf_rectKernel_eq, kernelFirstMoment_rectKernel_eq]
  split_ifs <;> ring

private lemma intervalIntegral_sub_mul_rectKernel_half (c h b : ℝ) :
    ∫ y in (-1 : ℝ)..b, (c - h * y) * (1 / 2 : ℝ) =
      ((1 / 2 : ℝ) * c * b - (1 / 4 : ℝ) * h * b ^ 2) -
        ((1 / 2 : ℝ) * c * (-1) - (1 / 4 : ℝ) * h * (-1 : ℝ) ^ 2) := by
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) b,
      HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * c * y - (1 / 4 : ℝ) * h * y ^ 2)
        ((c - h * x) * (1 / 2 : ℝ)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * c * y) ((1 / 2 : ℝ) * c * 1) x :=
      (hasDerivAt_id x).const_mul ((1 / 2 : ℝ) * c)
    have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℝ) * h * y ^ 2)
        ((1 / 4 : ℝ) * h * (2 * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul ((1 / 4 : ℝ) * h)
    convert h1.sub h2 using 1
    ring
  have hcont : Continuous (fun y : ℝ ↦ (c - h * y) * (1 / 2 : ℝ)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-1) b)

/-- Closed-form piecewise formula for `upsilonKernel rectKernel h c` when `0 < h`. -/
theorem upsilonKernel_rectKernel_eq {h : ℝ} (hh : 0 < h) (c : ℝ) :
    upsilonKernel rectKernel h c =
      if c < -h then 0 else if c < h then (c + h) ^ 2 / (4 * h) else c := by
  rw [upsilonKernel_eq_setIntegral isPaperKernel_rectKernel hh.ne' c,
    setIntegral_Iic_mul_rectKernel_eq (fun y ↦ c - h * y)]
  have hlt1 : c / h < -1 ↔ c < -h := by
    rw [div_lt_iff₀ hh]
    constructor <;> intro hlt <;> linarith
  have hlt2 : c / h < 1 ↔ c < h := by
    rw [div_lt_iff₀ hh, one_mul]
  simp only [hlt1, hlt2]
  split_ifs
  · rfl
  · rw [intervalIntegral_sub_mul_rectKernel_half c h (c / h)]
    field_simp
    ring
  · rw [intervalIntegral_sub_mul_rectKernel_half c h 1]
    ring

/-- For `c ≤ -h` and `0 < h`, `upsilonKernel rectKernel h c` vanishes. -/
theorem upsilonKernel_rectKernel_eq_zero_of_le_neg {h c : ℝ} (hh : 0 < h) (hc : c ≤ -h) :
    upsilonKernel rectKernel h c = 0 := by
  rw [upsilonKernel_rectKernel_eq hh c]
  split_ifs with h1 h2
  · rfl
  · have hch : c = -h := le_antisymm hc (not_lt.mp h1)
    rw [hch]
    ring
  · linarith

/-- For `-h ≤ c ≤ h` and `0 < h`, `upsilonKernel rectKernel h c = (c + h) ^ 2 / (4 * h)`. -/
theorem upsilonKernel_rectKernel_eq_sq_of_mem_Icc {h c : ℝ} (hh : 0 < h)
    (hc1 : -h ≤ c) (hc2 : c ≤ h) :
    upsilonKernel rectKernel h c = (c + h) ^ 2 / (4 * h) := by
  rw [upsilonKernel_rectKernel_eq hh c]
  split_ifs with h1 h2
  · linarith
  · rfl
  · have hch : c = h := le_antisymm hc2 (not_lt.mp h2)
    rw [hch]
    field_simp
    ring

/-- For `h ≤ c` and `0 < h`, `upsilonKernel rectKernel h c = c`. -/
theorem upsilonKernel_rectKernel_eq_self_of_le {h c : ℝ} (hh : 0 < h) (hc : h ≤ c) :
    upsilonKernel rectKernel h c = c := by
  rw [upsilonKernel_rectKernel_eq hh c]
  split_ifs with h1 h2
  · linarith
  · linarith
  · rfl

/-- For `0 < h`, `upsilonKernel rectKernel h c` is nonnegative everywhere. -/
theorem upsilonKernel_rectKernel_nonneg {h : ℝ} (hh : 0 < h) (c : ℝ) :
    0 ≤ upsilonKernel rectKernel h c := by
  rw [upsilonKernel_rectKernel_eq hh c]
  split_ifs with h1 h2
  · exact le_rfl
  · positivity
  · linarith [not_lt.mp h2]

/-! ### Second-order cone programming reformulation -/

/-- Decision variables `(c_a, c_q, s)` for the second-order cone programming reformulation of
`upsilonKernel rectKernel`. -/
@[ext]
structure UniformUpsilonVariables where
  /-- Linear excess component `c_a`. -/
  ca : ℝ
  /-- Quadratic-region component `c_q`. -/
  cq : ℝ
  /-- Epigraph auxiliary variable `s` bounding `c_q ^ 2 / (4 * h)`. -/
  s : ℝ

/-- Feasibility predicate for the second-order cone programming reformulation of
`upsilonKernel rectKernel h c` at variable triple `v`. -/
def UniformUpsilonFeasible (h c : ℝ) (v : UniformUpsilonVariables) : Prop :=
  WithLp.toLp 2 (v.s + h, (!₂[v.s - h, v.cq] : EuclideanSpace ℝ (Fin 2))) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
    c + h ≤ v.ca + v.cq ∧ 0 ≤ v.ca ∧ 0 ≤ v.cq ∧ v.cq ≤ 2 * h

/-- Unfolding formula for `UniformUpsilonFeasible`. -/
lemma uniformUpsilonFeasible_def (h c : ℝ) (v : UniformUpsilonVariables) :
    UniformUpsilonFeasible h c v =
      (WithLp.toLp 2 (v.s + h, (!₂[v.s - h, v.cq] : EuclideanSpace ℝ (Fin 2))) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        c + h ≤ v.ca + v.cq ∧ 0 ≤ v.ca ∧ 0 ≤ v.cq ∧ v.cq ≤ 2 * h) := by
  rfl

/-- Characterization of `UniformUpsilonFeasible`. -/
@[simp, grind =]
lemma uniformUpsilonFeasible_iff {h c : ℝ} {v : UniformUpsilonVariables} :
    UniformUpsilonFeasible h c v ↔
      WithLp.toLp 2 (v.s + h, (!₂[v.s - h, v.cq] : EuclideanSpace ℝ (Fin 2))) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        c + h ≤ v.ca + v.cq ∧ 0 ≤ v.ca ∧ 0 ≤ v.cq ∧ v.cq ≤ 2 * h := by
  exact Iff.rfl

/-- Linear objective function `c_a + s` of the uniform-kernel SOCP epigraph problem. -/
def uniformUpsilonObj (v : UniformUpsilonVariables) : ℝ :=
  v.ca + v.s

/-- Unfolding formula for `uniformUpsilonObj`. -/
lemma uniformUpsilonObj_def :
    uniformUpsilonObj = fun v : UniformUpsilonVariables ↦ v.ca + v.s := by
  rfl

/-- Pointwise evaluation of `uniformUpsilonObj`. -/
@[simp, grind =]
lemma uniformUpsilonObj_apply (v : UniformUpsilonVariables) :
    uniformUpsilonObj v = v.ca + v.s := by
  rfl

private lemma norm_fin_two_sq (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [PiLp.norm_eq_of_L2]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Fin.sum_univ_two]

/-- Equivalence between the rotated-quadratic inequality `cq ^ 2 / (4 * h) ≤ s` and membership of
`(s + h, ![s - h, cq])` in the Lorentz second-order cone when `0 < h`. -/
theorem uniformUpsilon_soc_iff {h s cq : ℝ} (hh : 0 < h) :
    WithLp.toLp 2 (s + h, (!₂[s - h, cq] : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      cq ^ 2 / (4 * h) ≤ s := by
  rw [ProperCone.mem_secondOrderCone_iff, WithLp.toLp_snd, WithLp.toLp_fst]
  have h4h : 0 < 4 * h := by positivity
  constructor
  · intro hnorm
    have hnonneg : 0 ≤ s + h := (norm_nonneg _).trans hnorm
    have hsq : ‖(!₂[s - h, cq] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ (s + h) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [norm_fin_two_sq] at hsq
    have hmul : cq ^ 2 ≤ 4 * h * s := by linarith
    exact (div_le_iff₀ h4h).mpr (by linarith)
  · intro hle
    have hmul : cq ^ 2 ≤ s * (4 * h) := (div_le_iff₀ h4h).mp hle
    have hs : 0 ≤ s := by
      have h0 : 0 ≤ cq ^ 2 / (4 * h) := by positivity
      exact h0.trans hle
    have hsh : 0 ≤ s + h := by linarith
    refine (sq_le_sq₀ (norm_nonneg _) hsh).mp ?_
    rw [norm_fin_two_sq]
    linarith

/-- Equivalence between `UniformUpsilonFeasible` and the convex quadratic constraint system
replacing the second-order cone constraint by `v.cq ^ 2 / (4 * h) ≤ v.s` when `0 < h`. -/
theorem uniformUpsilonFeasible_iff_quadratic {h : ℝ} (hh : 0 < h) {c : ℝ}
    {v : UniformUpsilonVariables} :
    UniformUpsilonFeasible h c v ↔
      v.cq ^ 2 / (4 * h) ≤ v.s ∧ c + h ≤ v.ca + v.cq ∧ 0 ≤ v.ca ∧ 0 ≤ v.cq ∧ v.cq ≤ 2 * h := by
  rw [uniformUpsilonFeasible_iff, uniformUpsilon_soc_iff hh]

/-- Weak duality lower bound: `upsilonKernel rectKernel h c` is bounded above by
`uniformUpsilonObj v` for every feasible `v`. -/
theorem upsilonKernel_rectKernel_le_uniformUpsilonObj {h : ℝ} (hh : 0 < h) {c : ℝ}
    {v : UniformUpsilonVariables} (hv : UniformUpsilonFeasible h c v) :
    upsilonKernel rectKernel h c ≤ uniformUpsilonObj v := by
  obtain ⟨hsoc, hsum, hca, hcq0, hcq2h⟩ := (uniformUpsilonFeasible_iff_quadratic hh).mp hv
  rw [uniformUpsilonObj_apply, upsilonKernel_rectKernel_eq hh c]
  have h4h : 0 < 4 * h := by positivity
  split_ifs with h1 h2
  · have hq0 : 0 ≤ v.cq ^ 2 / (4 * h) := by positivity
    linarith
  · have hch0 : 0 ≤ c + h := by linarith [not_lt.mp h1]
    have hch2 : c + h ≤ 2 * h := by linarith
    by_cases hcmp : c + h ≤ v.cq
    · have hsq : (c + h) ^ 2 ≤ v.cq ^ 2 :=
        pow_le_pow_left₀ hch0 hcmp 2
      have hdiv : (c + h) ^ 2 / (4 * h) ≤ v.cq ^ 2 / (4 * h) :=
        div_le_div_of_nonneg_right hsq h4h.le
      linarith
    · have hlt : v.cq < c + h := not_le.mp hcmp
      have hdiff : (c + h) - v.cq ≤ v.ca := by linarith
      have hsum_le : (c + h) + v.cq ≤ 4 * h := by linarith
      have hprod : ((c + h) - v.cq) * ((c + h) + v.cq) ≤ v.ca * (4 * h) :=
        mul_le_mul hdiff hsum_le (by positivity) hca
      have hquad : (c + h) ^ 2 - v.cq ^ 2 ≤ 4 * h * v.ca := by linarith
      have hdiv : (c + h) ^ 2 / (4 * h) ≤ v.ca + v.cq ^ 2 / (4 * h) := by
        rw [div_le_iff₀ h4h]
        have hmul_div : (v.ca + v.cq ^ 2 / (4 * h)) * (4 * h) = v.ca * (4 * h) + v.cq ^ 2 := by
          field_simp
        linarith
      linarith
  · have hdiff : 0 ≤ (v.cq - 2 * h) ^ 2 / (4 * h) := by positivity
    have hid : v.ca + v.cq ^ 2 / (4 * h) - c =
        (v.ca + v.cq - (c + h)) + (v.cq - 2 * h) ^ 2 / (4 * h) := by
      field_simp
      ring
    linarith

/-- Attainability: for every `0 < h` and `c : ℝ`, there exists a feasible variable triple `v`
achieving `uniformUpsilonObj v = upsilonKernel rectKernel h c`. -/
theorem exists_uniformUpsilon_eq_upsilonKernel {h : ℝ} (hh : 0 < h) (c : ℝ) :
    ∃ v, UniformUpsilonFeasible h c v ∧ uniformUpsilonObj v = upsilonKernel rectKernel h c := by
  rw [upsilonKernel_rectKernel_eq hh c]
  split_ifs with h1 h2
  · refine ⟨⟨0, 0, 0⟩, (uniformUpsilonFeasible_iff_quadratic hh).mpr ?_, ?_⟩
    · refine ⟨?_, by linarith, le_rfl, le_rfl, by linarith⟩
      norm_num
    · simp
  · refine ⟨⟨0, c + h, (c + h) ^ 2 / (4 * h)⟩,
      (uniformUpsilonFeasible_iff_quadratic hh).mpr ?_, ?_⟩
    · exact ⟨le_rfl, by linarith, le_rfl, by linarith [not_lt.mp h1], by linarith⟩
    · simp
  · refine ⟨⟨c - h, 2 * h, h⟩, (uniformUpsilonFeasible_iff_quadratic hh).mpr ?_, ?_⟩
    · refine ⟨?_, by linarith, by linarith [not_lt.mp h2], by linarith, le_rfl⟩
      have hid : (2 * h) ^ 2 / (4 * h) = h := by field_simp; norm_num
      exact hid.le
    · simp

/-- `upsilonKernel rectKernel h c` is the least objective value of the uniform-kernel SOCP
problem over all feasible `(c_a, c_q, s)`. -/
theorem isLeast_uniformUpsilonObj {h : ℝ} (hh : 0 < h) (c : ℝ) :
    IsLeast {z : ℝ | ∃ v, UniformUpsilonFeasible h c v ∧ z = uniformUpsilonObj v}
      (upsilonKernel rectKernel h c) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv, hobj⟩ := exists_uniformUpsilon_eq_upsilonKernel hh c
    exact ⟨v, hv, hobj.symm⟩
  · rintro z ⟨v, hv, rfl⟩
    exact upsilonKernel_rectKernel_le_uniformUpsilonObj hh hv

/-- Optimal-value characterization: `upsilonKernel rectKernel h c` equals the infimum of
`uniformUpsilonObj v` over all `v` satisfying `UniformUpsilonFeasible h c v`. -/
theorem upsilonKernel_rectKernel_eq_sInf_socp {h : ℝ} (hh : 0 < h) (c : ℝ) :
    upsilonKernel rectKernel h c =
      sInf {z : ℝ | ∃ v, UniformUpsilonFeasible h c v ∧ z = uniformUpsilonObj v} :=
  (isLeast_uniformUpsilonObj hh c).csInf_eq.symm

end Papers.arxiv_2504_01678

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Assunção, Flávio Figueiredo,
   Francisco N. Tinoco Júnior, Léo M. de Sá-Freire, Fábio Silva, "An Interpretable Measure for
   Quantifying Predictive Dependence between Continuous Random Variables -- Extended Version",
   arXiv:2501.10815 (v1), https://arxiv.org/abs/2501.10815. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10815.GridConditionalBounds

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zero-Mesh Convergence of Grid Conditional Rate and Grid PREDEP

This module proves the zero-mesh convergence of the grid-discretized conditional prediction rate
$B(\Delta_y, \Delta_x) \to S_{Y \mid X}$ and the grid-discretized PREDEP ratio
$\alpha(\Delta_x, \Delta_y) \to \alpha_{Y \mid X}$ as $(\Delta_x, \Delta_y) \to (0^+, 0^+)$ from
Assunção et al. (`arXiv:2501.10815v1`):

1. **Compact-support regularity of marginals and conditional squares**: continuity and compact
   support of `marginalDensityX f` and `marginalDensityY f`, and square/weighted integrability of
   `condPDF f` when `Function.uncurry f` is continuous and compactly supported.
2. **Cell-averaged kernel and zero-mesh conditional rate limit**: piecewise-constant kernel
   representation of `gridCondRate f Δx Δy`, Lebesgue differentiation along shrinking grid cells,
   and Fatou + Cauchy–Schwarz sandwiching (`tendsto_gridCondRate_of_tendsto_zero`,
   `tendsto_gridCondRate`).
3. **Grid-discretized PREDEP and zero-mesh limit** (`gridPredep`, `tendsto_gridPredep`,
   `tendsto_gridPredep_of_tendsto_zero`): convergence of
   $(B(\Delta_y, \Delta_x) - A(\Delta_y)) / B(\Delta_y, \Delta_x)$ to $\alpha_{Y \mid X}$ whenever
   $S_{Y \mid X} \ne 0$.

All results are proved under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2501.10815v1`):
  - Section 3 (lines 235–261, `\eqref{eq:SYX}`, `\eqref{eq:alpha}`):
    `tendsto_gridCondRate_of_tendsto_zero`, `tendsto_gridCondRate`, `gridPredep`, and
    `tendsto_gridPredep`.
-/

public section

namespace Papers.arxiv_2501_10815

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology

section GridConditionalLimit

private noncomputable def gridCellKernel (f : ℝ → ℝ → ℝ) (Δx Δy x y : ℝ) : ℝ :=
  let j : ℤ := ⌊x / Δx⌋
  let i : ℤ := ⌊y / Δy⌋
  if 0 < gridColProb f Δx j then
    (Δx * Δy ^ 2 * gridColProb f Δx j)⁻¹ * gridCellProb f Δx Δy j i ^ 2
  else 0

private lemma gridCellKernel_eq_on_bin {f : ℝ → ℝ → ℝ} {Δx Δy : ℝ}
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) (j i : ℤ) {x y : ℝ}
    (hx : x ∈ gridBin j Δx) (hy : y ∈ gridBin i Δy) :
    gridCellKernel f Δx Δy x y =
      if 0 < gridColProb f Δx j then
        (Δx * Δy ^ 2 * gridColProb f Δx j)⁻¹ * gridCellProb f Δx Δy j i ^ 2
      else 0 := by
  dsimp only [gridCellKernel]
  rw [(mem_gridBin_iff_floor hΔx j x).mp hx, (mem_gridBin_iff_floor hΔy i y).mp hy]

private lemma measurable_gridCellKernel (f : ℝ → ℝ → ℝ) (Δx Δy : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ gridCellKernel f Δx Δy p.1 p.2) := by
  let g : ℤ × ℤ → ℝ := fun k ↦
    if 0 < gridColProb f Δx k.1 then
      (Δx * Δy ^ 2 * gridColProb f Δx k.1)⁻¹ * gridCellProb f Δx Δy k.1 k.2 ^ 2
    else 0
  have hcomp : (fun p : ℝ × ℝ ↦ gridCellKernel f Δx Δy p.1 p.2) =
      g ∘ (fun p : ℝ × ℝ ↦ (⌊p.1 / Δx⌋, ⌊p.2 / Δy⌋)) := rfl
  rw [hcomp]
  exact (measurable_of_countable g).comp
    ((Int.measurable_floor.comp (measurable_fst.div_const Δx)).prodMk
      (Int.measurable_floor.comp (measurable_snd.div_const Δy)))

private lemma eq_zero_outside_box_of_compactSupport {f : ℝ → ℝ → ℝ}
    (hf_supp : HasCompactSupport (Function.uncurry f)) :
    ∃ R : ℝ, 0 < R ∧
      (∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) R → f p.1 p.2 = 0) ∧
      (∀ x y, (R < |x| ∨ R < |y|) → f x y = 0) := by
  obtain ⟨R, hR_pos, hR_sub⟩ := exists_radius_tsupport_subset hf_supp
  have hzero_out : ∀ p : ℝ × ℝ, p ∉ Metric.closedBall (0 : ℝ × ℝ) R → f p.1 p.2 = 0 :=
    fun p hp ↦ image_eq_zero_of_notMem_tsupport (f := Function.uncurry f) fun hm ↦ hp (hR_sub hm)
  refine ⟨R, hR_pos, hzero_out, fun x y hxy ↦ ?_⟩
  apply hzero_out (x, y)
  intro hball
  rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_zero_right,
    dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs, sup_le_iff] at hball
  rcases hxy with hx | hy <;> linarith

/-- Compact support of `marginalDensityX f` when `Function.uncurry f` is compactly supported. -/
lemma hasCompactSupport_marginalDensityX {f : ℝ → ℝ → ℝ}
    (hf_supp : HasCompactSupport (Function.uncurry f)) :
    HasCompactSupport (marginalDensityX f) := by
  obtain ⟨R, _, _, hsupp_box⟩ := eq_zero_outside_box_of_compactSupport hf_supp
  refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-R) R) isCompact_Icc fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  rw [mem_Icc, ← abs_le]
  by_contra hnot
  have hzero : marginalDensityX f x = 0 := by
    rw [marginalDensityX_apply]
    exact integral_eq_zero_of_ae
      (Eventually.of_forall fun y ↦ hsupp_box x y (Or.inl (lt_of_not_ge hnot)))
  exact hx hzero

/-- Compact support of `marginalDensityY f` when `Function.uncurry f` is compactly supported. -/
lemma hasCompactSupport_marginalDensityY {f : ℝ → ℝ → ℝ}
    (hf_supp : HasCompactSupport (Function.uncurry f)) :
    HasCompactSupport (marginalDensityY f) := by
  obtain ⟨R, _, _, hsupp_box⟩ := eq_zero_outside_box_of_compactSupport hf_supp
  refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-R) R) isCompact_Icc fun y hy ↦ ?_
  rw [Function.mem_support] at hy
  rw [mem_Icc, ← abs_le]
  by_contra hnot
  have hzero : marginalDensityY f y = 0 := by
    rw [marginalDensityY_apply]
    exact integral_eq_zero_of_ae
      (Eventually.of_forall fun x ↦ hsupp_box x y (Or.inr (lt_of_not_ge hnot)))
  exact hy hzero

/-- Continuity of `marginalDensityX f` when `Function.uncurry f` is continuous and compactly
supported. -/
lemma continuous_marginalDensityX_of_compactSupport {f : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hf_supp : HasCompactSupport (Function.uncurry f)) :
    Continuous (marginalDensityX f) := by
  obtain ⟨R, hR_pos, hzero_out, hsupp_box⟩ := eq_zero_outside_box_of_compactSupport hf_supp
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ, ‖f p.1 p.2‖ ≤ M := by
    obtain ⟨p₀, _, hp₀_max⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_isMaxOn
      ⟨(0, 0), Metric.mem_closedBall_self hR_pos.le⟩ hf_cont.norm.continuousOn
    refine ⟨max ‖f p₀.1 p₀.2‖ 0, le_max_right _ _, fun ⟨x, y⟩ ↦ ?_⟩
    by_cases hmem : (x, y) ∈ Metric.closedBall (0 : ℝ × ℝ) R
    · exact (hp₀_max hmem).trans (le_max_left _ _)
    · rw [hzero_out (x, y) hmem, norm_zero]; exact le_max_right _ _
  obtain ⟨M, _, hM_le⟩ := hM
  let bound : ℝ → ℝ := (Icc (-R) R).indicator (fun _ ↦ M)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
  rw [marginalDensityX_def]
  refine continuous_of_dominated ?_ ?_ hbound_int ?_
  · intro x
    exact (hf_cont.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
  · intro x
    refine Eventually.of_forall fun y ↦ ?_
    dsimp only [bound]
    by_cases hy : y ∈ Icc (-R) R
    · rw [indicator_of_mem hy]; exact hM_le (x, y)
    · rw [indicator_of_notMem hy]
      have hy' : R < |y| := by
        rw [mem_Icc, ← abs_le] at hy; exact lt_of_not_ge hy
      rw [hsupp_box x y (Or.inr hy'), norm_zero]
  · exact Eventually.of_forall fun y ↦ hf_cont.comp (continuous_id.prodMk continuous_const)

/-- Continuity of `marginalDensityY f` when `Function.uncurry f` is continuous and compactly
supported. -/
lemma continuous_marginalDensityY_of_compactSupport {f : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hf_supp : HasCompactSupport (Function.uncurry f)) :
    Continuous (marginalDensityY f) := by
  have hswap_eq : marginalDensityY f = marginalDensityX (fun y x ↦ f x y) :=
    funext fun y ↦ (marginalDensityX_swap f y).symm
  have hswap_cont : Continuous (Function.uncurry fun y x ↦ f x y) :=
    hf_cont.comp continuous_swap
  obtain ⟨R, _, _, hsupp_box⟩ := eq_zero_outside_box_of_compactSupport hf_supp
  have hswap_supp : HasCompactSupport (Function.uncurry fun y x ↦ f x y) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (K := Icc (-R) R ×ˢ Icc (-R) R) (isCompact_Icc.prod isCompact_Icc) fun ⟨y, x⟩ hmem ↦ ?_
    rw [Function.mem_support, Function.uncurry_apply_pair] at hmem
    refine ⟨?_, ?_⟩
    · rw [mem_Icc, ← abs_le]
      by_contra hnot
      exact hmem (hsupp_box x y (Or.inr (lt_of_not_ge hnot)))
    · rw [mem_Icc, ← abs_le]
      by_contra hnot
      exact hmem (hsupp_box x y (Or.inl (lt_of_not_ge hnot)))
  rw [hswap_eq]
  exact continuous_marginalDensityX_of_compactSupport hswap_cont hswap_supp

/-- Fiberwise square-integrability of `condPDF f x` and outer integrability of
`x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x` for any nonnegative continuous compactly
supported bivariate density `f`. -/
lemma integrable_condPDF_sq_and_prod_of_compactSupport {f : ℝ → ℝ → ℝ}
    (hf_nn : ∀ x y, 0 ≤ f x y) (hf_cont : Continuous (Function.uncurry f))
    (hf_supp : HasCompactSupport (Function.uncurry f)) :
    (∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume) ∧
      Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume := by
  obtain ⟨R, hR_pos, hzero_out, hsupp_box⟩ := eq_zero_outside_box_of_compactSupport hf_supp
  have hint_fib : ∀ x, Integrable (f x) volume := fun x ↦
    (hf_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (K := Icc (-R) R) isCompact_Icc fun y hy ↦ by
        rw [Function.mem_support] at hy
        rw [mem_Icc, ← abs_le]
        by_contra hnot
        exact hy (hsupp_box x y (Or.inr (lt_of_not_ge hnot))))
  have hy_int : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume := fun x ↦ by
    by_cases hx0 : ∫ t, f x t = 0
    · simp_rw [condPDF_of_integral_eq_zero hx0, zero_pow two_ne_zero]
      exact integrable_zero _ _ _
    · simp_rw [condPDF_of_integrable_of_integral_ne_zero (hint_fib x) hx0, div_pow]
      have hsq_int : Integrable (fun y ↦ f x y ^ 2) volume :=
        ((hf_cont.comp (continuous_const.prodMk continuous_id)).pow
          2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (K := Icc (-R) R) isCompact_Icc
            fun y hy ↦ by
              rw [Function.mem_support] at hy
              rw [mem_Icc, ← abs_le]
              by_contra hnot
              refine hy ?_
              dsimp only [Pi.pow_apply, Function.comp_apply, Function.uncurry_apply_pair, id_eq]
              rw [hsupp_box x y (Or.inr (lt_of_not_ge hnot)), zero_pow two_ne_zero])
      exact hsq_int.div_const _
  refine ⟨hy_int, ?_⟩
  obtain ⟨M, hM_nn, hM_le⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, f x y ≤ M := by
    obtain ⟨p₀, _, hp₀_max⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_isMaxOn
      ⟨(0, 0), Metric.mem_closedBall_self hR_pos.le⟩ hf_cont.continuousOn
    refine ⟨max (f p₀.1 p₀.2) 0, le_max_right _ _, fun x y ↦ ?_⟩
    by_cases hmem : (x, y) ∈ Metric.closedBall (0 : ℝ × ℝ) R
    · exact (hp₀_max hmem).trans (le_max_left _ _)
    · rw [hzero_out (x, y) hmem]; exact le_max_right _ _
  have hm_prod : Measurable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) := by
    have hm1 : Measurable (fun x ↦ ∫ y, condPDF f x y ^ 2) :=
      ((measurable_uncurry_condPDF hf_cont.measurable hf_nn).pow_const 2).stronglyMeasurable
        |>.integral_prod_right'.measurable
    have hm2 : Measurable (marginalDensityX f) :=
      (continuous_marginalDensityX_of_compactSupport hf_cont hf_supp).measurable
    exact hm1.mul hm2
  let bound : ℝ → ℝ := (Icc (-R) R).indicator (fun _ ↦ M)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
  refine hbound_int.mono' hm_prod.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hnn_x : 0 ≤ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x :=
    mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (marginalDensityX_nonneg hf_nn x)
  rw [Real.norm_of_nonneg hnn_x]
  dsimp only [bound]
  by_cases hx_mem : x ∈ Icc (-R) R
  · rw [indicator_of_mem hx_mem]
    by_cases hx0 : marginalDensityX f x = 0
    · rw [hx0, mul_zero]; exact hM_nn
    · have hx_pos : 0 < ∫ t, f x t := by
        rw [← marginalDensityX_apply]
        exact lt_of_le_of_ne (marginalDensityX_nonneg hf_nn x) (Ne.symm hx0)
      have h_pt : ∀ y, condPDF f x y ^ 2 * marginalDensityX f x ≤ M * condPDF f x y := fun y ↦ by
        rw [condPDF_of_integrable_of_integral_ne_zero (hint_fib x) hx_pos.ne',
          marginalDensityX_apply, sq, mul_assoc, div_mul_cancel₀ _ hx_pos.ne', mul_comm]
        exact mul_le_mul_of_nonneg_right (hM_le x y) (div_nonneg (hf_nn x y) hx_pos.le)
      calc (∫ y, condPDF f x y ^ 2) * marginalDensityX f x
          = ∫ y, condPDF f x y ^ 2 * marginalDensityX f x := (integral_mul_const _ _).symm
        _ ≤ ∫ y, M * condPDF f x y := integral_mono ((hy_int x).mul_const _)
            ((integrable_condPDF (hint_fib x)).const_mul M) h_pt
        _ = M * ∫ y, condPDF f x y := integral_const_mul _ _
        _ = M := by rw [integral_condPDF_eq_one (hint_fib x) hx_pos, mul_one]
  · rw [indicator_of_notMem hx_mem]
    have hx_abs : R < |x| := by
      rw [mem_Icc, ← abs_le] at hx_mem
      exact lt_of_not_ge hx_mem
    have hfx : marginalDensityX f x = 0 := by
      rw [marginalDensityX_apply]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ hsupp_box x y (Or.inl hx_abs))
    rw [hfx, mul_zero]

private lemma lintegral_gridCellKernel_eq {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ x y, 0 ≤ f x y)
    (hf_int : Integrable (Function.uncurry f) volume)
    (hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume)
    {Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (gridCellKernel f Δx Δy p.1 p.2) =
      ENNReal.ofReal (gridCondRate f Δx Δy) := by
  have hm_kernel : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (gridCellKernel f Δx Δy p.1 p.2)) :=
    (measurable_gridCellKernel f Δx Δy).ennreal_ofReal
  rw [Measure.volume_eq_prod, lintegral_prod _ hm_kernel.aemeasurable]
  nth_rw 1 [← Measure.restrict_univ (μ := volume)]
  rw [← iUnion_gridBin_eq_univ hΔx,
    lintegral_iUnion (fun j ↦ measurableSet_gridBin j Δx) (pairwiseDisjoint_gridBin hΔx)]
  have hj_eq : ∀ j : ℤ,
      (∫⁻ x in gridBin j Δx, ∫⁻ y, ENNReal.ofReal (gridCellKernel f Δx Δy x y)) =
        ENNReal.ofReal (Δy⁻¹ * (gridColProb f Δx j)⁻¹ *
          ∑' i : ℤ, gridCellProb f Δx Δy j i ^ 2) := fun j ↦ by
    have hinner : ∀ x ∈ gridBin j Δx,
        (∫⁻ y, ENNReal.ofReal (gridCellKernel f Δx Δy x y)) =
          ∑' i : ℤ, ENNReal.ofReal
            (if 0 < gridColProb f Δx j then
              (Δx * Δy ^ 2 * gridColProb f Δx j)⁻¹ * gridCellProb f Δx Δy j i ^ 2
            else 0) * ENNReal.ofReal Δy := fun x hx ↦ by
      rw [← Measure.restrict_univ (μ := volume), ← iUnion_gridBin_eq_univ hΔy,
        lintegral_iUnion (fun i ↦ measurableSet_gridBin i Δy) (pairwiseDisjoint_gridBin hΔy)]
      refine tsum_congr fun i ↦ ?_
      have hcongr : ∀ y ∈ gridBin i Δy, ENNReal.ofReal (gridCellKernel f Δx Δy x y) =
          ENNReal.ofReal
            (if 0 < gridColProb f Δx j then
              (Δx * Δy ^ 2 * gridColProb f Δx j)⁻¹ * gridCellProb f Δx Δy j i ^ 2
            else 0) := fun y hy ↦ by
        rw [gridCellKernel_eq_on_bin hΔx hΔy j i hx hy]
      rw [setLIntegral_congr_fun (measurableSet_gridBin i Δy) hcongr, setLIntegral_const,
        volume_gridBin Δy i]
    rw [setLIntegral_congr_fun (measurableSet_gridBin j Δx) hinner, setLIntegral_const,
      volume_gridBin Δx j]
    have hterm_eq : ∀ i : ℤ,
        (if 0 < gridColProb f Δx j then
          (Δx * Δy ^ 2 * gridColProb f Δx j)⁻¹ * gridCellProb f Δx Δy j i ^ 2
        else 0) * Δy * Δx =
          Δy⁻¹ * (gridColProb f Δx j)⁻¹ * gridCellProb f Δx Δy j i ^ 2 := fun i ↦ by
      split_ifs with hpj
      · field_simp [hΔx.ne', hΔy.ne', hpj.ne']
      · have hpj0 : gridColProb f Δx j = 0 :=
          le_antisymm (not_lt.mp hpj) (gridColProb_nonneg hf_nn Δx j)
        rw [hpj0, inv_zero, mul_zero, zero_mul, zero_mul, zero_mul]
    have hterm_ofReal : ∀ i : ℤ,
        ENNReal.ofReal
          (if 0 < gridColProb f Δx j then
            (Δx * Δy ^ 2 * gridColProb f Δx j)⁻¹ * gridCellProb f Δx Δy j i ^ 2
          else 0) * ENNReal.ofReal Δy * ENNReal.ofReal Δx =
          ENNReal.ofReal (Δy⁻¹ * (gridColProb f Δx j)⁻¹ *
            gridCellProb f Δx Δy j i ^ 2) := fun i ↦ by
      have hnn_term : 0 ≤ if 0 < gridColProb f Δx j then
          (Δx * Δy ^ 2 * gridColProb f Δx j)⁻¹ * gridCellProb f Δx Δy j i ^ 2 else 0 := by
        split_ifs with hpj
        · positivity
        · exact le_rfl
      rw [← ENNReal.ofReal_mul hnn_term, ← ENNReal.ofReal_mul (mul_nonneg hnn_term hΔy.le),
        hterm_eq i]
    rw [← ENNReal.tsum_mul_right]
    simp_rw [hterm_ofReal]
    have hcell_le : ∀ i : ℤ, gridCellProb f Δx Δy j i ≤ gridColProb f Δx j := fun i ↦ by
      rw [gridCellProb_apply, gridColProb_apply]
      have hae : ∀ᵐ x ∂volume, Integrable (f x) volume := by
        rw [Measure.volume_eq_prod] at hf_int; exact hf_int.prod_right_ae
      refine setIntegral_mono_ae_restrict ?_ ?_ ?_
      · have hint_prod : Integrable (Function.uncurry f)
            ((volume.restrict (gridBin j Δx)).prod (volume.restrict (gridBin i Δy))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          exact hf_int.integrableOn
        exact hint_prod.integral_prod_left
      · have hint_fX : Integrable (marginalDensityX f) volume := by
          rw [marginalDensityX_def]
          rw [Measure.volume_eq_prod] at hf_int
          exact hf_int.integral_prod_left
        exact hint_fX.integrableOn
      · filter_upwards [ae_restrict_of_ae hae] with x hx
        rw [marginalDensityX_apply]
        exact setIntegral_le_integral hx (Eventually.of_forall (hf_nn x))
    have hsum_i : Summable (fun i : ℤ ↦ Δy⁻¹ * (gridColProb f Δx j)⁻¹ *
        gridCellProb f Δx Δy j i ^ 2) := by
      have hsum_prod : IntegrableOn (Function.uncurry f) (gridBin j Δx ×ˢ univ) volume :=
        hf_int.integrableOn
      have hpart : (gridBin j Δx ×ˢ (univ : Set ℝ)) = ⋃ i : ℤ, gridBin j Δx ×ˢ gridBin i Δy := by
        rw [← prod_iUnion, iUnion_gridBin_eq_univ hΔy]
      have hdisj : Pairwise (fun i₁ i₂ : ℤ ↦
          Disjoint (gridBin j Δx ×ˢ gridBin i₁ Δy) (gridBin j Δx ×ˢ gridBin i₂ Δy)) := by
        intro i₁ i₂ hi
        exact disjoint_prod.mpr (Or.inr (pairwiseDisjoint_gridBin hΔy hi))
      have hhasSum_cell : HasSum (fun i : ℤ ↦ gridCellProb f Δx Δy j i) (gridColProb f Δx j) := by
        have h := hasSum_integral_iUnion (fun i ↦ (measurableSet_gridBin j Δx).prod
          (measurableSet_gridBin i Δy)) hdisj (hpart ▸ hsum_prod)
        have h_eq_i : ∀ i : ℤ, ∫ p in gridBin j Δx ×ˢ gridBin i Δy, Function.uncurry f p =
            gridCellProb f Δx Δy j i := fun i ↦ by
          rw [Measure.volume_eq_prod, setIntegral_prod _ hf_int.integrableOn, gridCellProb_apply]
          rfl
        have h_eq_tot : ∫ p in ⋃ i : ℤ, gridBin j Δx ×ˢ gridBin i Δy, Function.uncurry f p =
            gridColProb f Δx j := by
          rw [← hpart, Measure.volume_eq_prod, setIntegral_prod _ hf_int.integrableOn,
            gridColProb_apply]
          simp_rw [Function.uncurry_apply_pair, setIntegral_univ, ← marginalDensityX_apply]
        simpa only [h_eq_i, h_eq_tot] using h
      have hsum_sq : Summable (fun i : ℤ ↦ gridCellProb f Δx Δy j i ^ 2) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
          (hhasSum_cell.summable.mul_left (gridColProb f Δx j))
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hcell_le i) (gridCellProb_nonneg hf_nn Δx Δy j i)
      exact hsum_sq.mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hΔy.le)
      (inv_nonneg.mpr (gridColProb_nonneg hf_nn Δx j))) (sq_nonneg _)) hsum_i, tsum_mul_left]
  simp_rw [hj_eq]
  have hle_col : ∀ j : ℤ,
      Δy⁻¹ * (gridColProb f Δx j)⁻¹ * ∑' i : ℤ, gridCellProb f Δx Δy j i ^ 2 ≤
        ∫ x in gridBin j Δx, (∫ y, condPDF f x y ^ 2) * marginalDensityX f x := fun j ↦ by
    have hnn_int : 0 ≤ ∫ x in gridBin j Δx, (∫ y, condPDF f x y ^ 2) * marginalDensityX f x :=
      setIntegral_nonneg (measurableSet_gridBin j Δx) fun x _ ↦
        mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (marginalDensityX_nonneg hf_nn x)
    have hle_enn : ENNReal.ofReal (Δy⁻¹ * (gridColProb f Δx j)⁻¹ *
          ∑' i : ℤ, gridCellProb f Δx Δy j i ^ 2) ≤
        ENNReal.ofReal (∫ x in gridBin j Δx, (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) := by
      refine (ofReal_gridCondCol_le_setLIntegral hf_meas hf_nn hf_int hΔy j).trans_eq ?_
      have hcongr : ∀ x,
          (∫⁻ y, ENNReal.ofReal (condPDF f x y) ^ 2) * ENNReal.ofReal (marginalDensityX f x) =
            ENNReal.ofReal ((∫ y, condPDF f x y ^ 2) * marginalDensityX f x) := fun x ↦ by
        have hy : ∀ y, ENNReal.ofReal (condPDF f x y) ^ 2 = ENNReal.ofReal (condPDF f x y ^ 2) :=
          fun y ↦ (ENNReal.ofReal_pow (condPDF_nonneg (hf_nn x) y) 2).symm
        simp_rw [hy]
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_y x)
          (Eventually.of_forall fun y ↦ sq_nonneg (condPDF f x y)),
          ← ENNReal.ofReal_mul (integral_nonneg fun y ↦ sq_nonneg (condPDF f x y))]
      simp_rw [hcongr]
      exact (ofReal_integral_eq_lintegral_ofReal hint_x.integrableOn
        (Eventually.of_forall fun x ↦ mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
          (marginalDensityX_nonneg hf_nn x))).symm
    exact (ENNReal.ofReal_le_ofReal_iff hnn_int).mp hle_enn
  have hsum_rhs : Summable
      (fun j : ℤ ↦ ∫ x in gridBin j Δx, (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) :=
    (hasSum_integral_iUnion (fun j ↦ measurableSet_gridBin j Δx)
      (pairwiseDisjoint_gridBin hΔx) hint_x.integrableOn).summable
  have hsum_lhs : Summable
      (fun j : ℤ ↦ Δy⁻¹ * (gridColProb f Δx j)⁻¹ * ∑' i : ℤ, gridCellProb f Δx Δy j i ^ 2) :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hΔy.le)
        (inv_nonneg.mpr (gridColProb_nonneg hf_nn Δx j))) (tsum_nonneg fun _ ↦ sq_nonneg _))
      hle_col hsum_rhs
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hΔy.le)
      (inv_nonneg.mpr (gridColProb_nonneg hf_nn Δx j))) (tsum_nonneg fun _ ↦ sq_nonneg _))
    hsum_lhs, gridCondRate_apply, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun j ↦ by ring

private lemma tendsto_binAvg_marginalDensityX {f : ℝ → ℝ → ℝ}
    (hfX_cont : Continuous (marginalDensityX f)) (hfX_int : Integrable (marginalDensityX f) volume)
    {Δx : ℕ → ℝ} (hΔx_pos : ∀ n, 0 < Δx n) (hΔx_lim : Tendsto Δx atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n ↦ (Δx n)⁻¹ * gridColProb f (Δx n) ⌊x / Δx n⌋) atTop
      (𝓝 (marginalDensityX f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp hfX_cont.continuousAt (ε / 2)
    (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hΔx_lim δ hδ_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  have hΔn_pos : 0 < Δx n := hΔx_pos n
  have hΔn_lt : Δx n < δ := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos hΔn_pos] at this
  let j : ℤ := ⌊x / Δx n⌋
  have hx_bin : x ∈ gridBin j (Δx n) := mem_gridBin_floor hΔn_pos x
  have h_id : (Δx n)⁻¹ * gridColProb f (Δx n) j - marginalDensityX f x =
      (Δx n)⁻¹ * ∫ u in gridBin j (Δx n), (marginalDensityX f u - marginalDensityX f x) := by
    rw [gridColProb_apply,
      integral_sub hfX_int.integrableOn (integrableOn_const_gridBin j (marginalDensityX f x)),
      setIntegral_const, smul_eq_mul, volume_real_gridBin hΔn_pos.le j]
    field_simp [hΔn_pos.ne']
  have h_abs : |(Δx n)⁻¹ * gridColProb f (Δx n) j - marginalDensityX f x| ≤ ε / 2 := by
    rw [h_id, abs_mul, abs_of_nonneg (inv_nonneg.mpr hΔn_pos.le)]
    have h1 : |∫ u in gridBin j (Δx n), (marginalDensityX f u - marginalDensityX f x)| ≤
        ∫ u in gridBin j (Δx n), |marginalDensityX f u - marginalDensityX f x| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun u ↦ marginalDensityX f u - marginalDensityX f x)
    have h2 : ∫ u in gridBin j (Δx n), |marginalDensityX f u - marginalDensityX f x| ≤
        ∫ _ in gridBin j (Δx n), (ε / 2) := by
      refine setIntegral_mono_on
        (hfX_int.integrableOn.sub (integrableOn_const_gridBin j (marginalDensityX f x))).abs
        (integrableOn_const_gridBin j (ε / 2)) (measurableSet_gridBin j (Δx n)) fun u hu ↦ ?_
      have hdist : dist u x < δ := by
        rw [gridBin_apply, mem_Ico] at hu hx_bin
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      exact (hδ_cont hdist).le
    have h3 : ∫ _ in gridBin j (Δx n), (ε / 2) = Δx n * (ε / 2) := by
      rw [setIntegral_const, smul_eq_mul, volume_real_gridBin hΔn_pos.le j]
    calc (Δx n)⁻¹ * |∫ u in gridBin j (Δx n), (marginalDensityX f u - marginalDensityX f x)|
        ≤ (Δx n)⁻¹ * (Δx n * (ε / 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq h3)) (inv_nonneg.mpr hΔn_pos.le)
      _ = ε / 2 := by field_simp [hΔn_pos.ne']
  rw [Real.dist_eq]
  linarith

private lemma tendsto_binAvg_jointPDF {f : ℝ → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hf_int : Integrable (Function.uncurry f) volume)
    {Δx Δy : ℕ → ℝ} (hΔx_pos : ∀ n, 0 < Δx n) (hΔy_pos : ∀ n, 0 < Δy n)
    (hΔx_lim : Tendsto Δx atTop (𝓝 0)) (hΔy_lim : Tendsto Δy atTop (𝓝 0)) (x y : ℝ) :
    Tendsto (fun n ↦ (Δx n * Δy n)⁻¹ * gridCellProb f (Δx n) (Δy n) ⌊x / Δx n⌋ ⌊y / Δy n⌋)
      atTop (𝓝 (f x y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_cont⟩ := Metric.continuousAt_iff.mp
    (hf_cont.continuousAt (x := (x, y))) (ε / 2) (half_pos hε)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hΔx_lim δ hδ_pos
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hΔy_lim δ hδ_pos
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hΔxn_pos : 0 < Δx n := hΔx_pos n
  have hΔyn_pos : 0 < Δy n := hΔy_pos n
  have hΔxn_lt : Δx n < δ := by
    have := hN₁ n (le_of_max_le_left hn)
    rwa [Real.dist_eq, sub_zero, abs_of_pos hΔxn_pos] at this
  have hΔyn_lt : Δy n < δ := by
    have := hN₂ n (le_of_max_le_right hn)
    rwa [Real.dist_eq, sub_zero, abs_of_pos hΔyn_pos] at this
  let j : ℤ := ⌊x / Δx n⌋
  let i : ℤ := ⌊y / Δy n⌋
  let B := gridBin j (Δx n)
  let C := gridBin i (Δy n)
  have hx_bin : x ∈ B := mem_gridBin_floor hΔxn_pos x
  have hy_bin : y ∈ C := mem_gridBin_floor hΔyn_pos y
  have h_eq_prod : gridCellProb f (Δx n) (Δy n) j i =
      ∫ p in B ×ˢ C, Function.uncurry f p := by
    rw [gridCellProb_apply, Measure.volume_eq_prod, setIntegral_prod _ hf_int.integrableOn]
    rfl
  have hconst_prod : ∫ _ in B ×ˢ C, f x y = (Δx n * Δy n) * f x y := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Measure.volume_eq_prod,
      Measure.prod_prod, volume_gridBin, volume_gridBin, ← ENNReal.ofReal_mul hΔxn_pos.le,
      ENNReal.toReal_ofReal (mul_nonneg hΔxn_pos.le hΔyn_pos.le)]
  have hconst_on : IntegrableOn (fun _ : ℝ × ℝ ↦ f x y) (B ×ˢ C) volume :=
    integrableOn_const (by
      rw [Measure.volume_eq_prod, Measure.prod_prod, volume_gridBin, volume_gridBin]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have h_id : (Δx n * Δy n)⁻¹ * gridCellProb f (Δx n) (Δy n) j i - f x y =
      (Δx n * Δy n)⁻¹ * ∫ p in B ×ˢ C, (Function.uncurry f p - f x y) := by
    rw [h_eq_prod, integral_sub hf_int.integrableOn hconst_on, hconst_prod]
    field_simp [hΔxn_pos.ne', hΔyn_pos.ne']
  have h_abs : |(Δx n * Δy n)⁻¹ * gridCellProb f (Δx n) (Δy n) j i - f x y| ≤ ε / 2 := by
    rw [h_id, abs_mul, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hΔxn_pos.le hΔyn_pos.le))]
    have h1 : |∫ p in B ×ˢ C, (Function.uncurry f p - f x y)| ≤
        ∫ p in B ×ˢ C, |Function.uncurry f p - f x y| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun p ↦ Function.uncurry f p - f x y)
    have h2 : ∫ p in B ×ˢ C, |Function.uncurry f p - f x y| ≤ ∫ _ in B ×ˢ C, (ε / 2) := by
      refine setIntegral_mono_on (hf_int.integrableOn.sub hconst_on).abs
        (integrableOn_const (by
          rw [Measure.volume_eq_prod, Measure.prod_prod, volume_gridBin, volume_gridBin]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
        ((measurableSet_gridBin j (Δx n)).prod (measurableSet_gridBin i (Δy n))) ?_
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      have hdist : dist (u, v) (x, y) < δ := by
        rw [Prod.dist_eq, sup_lt_iff]
        dsimp only [B, C] at hu hx_bin hv hy_bin
        rw [gridBin_apply, mem_Ico] at hu hx_bin hv hy_bin
        exact ⟨by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩,
               by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩
      exact (hδ_cont hdist).le
    have h3 : ∫ _ in B ×ˢ C, (ε / 2) = (Δx n * Δy n) * (ε / 2) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Measure.volume_eq_prod,
        Measure.prod_prod, volume_gridBin, volume_gridBin, ← ENNReal.ofReal_mul hΔxn_pos.le,
        ENNReal.toReal_ofReal (mul_nonneg hΔxn_pos.le hΔyn_pos.le)]
    calc (Δx n * Δy n)⁻¹ * |∫ p in B ×ˢ C, (Function.uncurry f p - f x y)|
        ≤ (Δx n * Δy n)⁻¹ * ((Δx n * Δy n) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq h3))
            (inv_nonneg.mpr (mul_nonneg hΔxn_pos.le hΔyn_pos.le))
      _ = ε / 2 := by field_simp [hΔxn_pos.ne', hΔyn_pos.ne']
  rw [Real.dist_eq]
  linarith

/-- Sequential zero-mesh limit $B(\Delta_y^{(n)}, \Delta_x^{(n)}) \to S_{Y \mid X}$ for continuous
compactly supported $f \ge 0$, proved via the domination bound `gridCondRate ≤ condPredRate` and
Fatou's lemma on the cell-averaged kernel. -/
theorem tendsto_gridCondRate_of_tendsto_zero {f : ℝ → ℝ → ℝ} (hf_nn : ∀ x y, 0 ≤ f x y)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_supp : HasCompactSupport (Function.uncurry f))
    {Δx Δy : ℕ → ℝ} (hΔx_pos : ∀ n, 0 < Δx n) (hΔy_pos : ∀ n, 0 < Δy n)
    (hΔx_lim : Tendsto Δx atTop (𝓝 0)) (hΔy_lim : Tendsto Δy atTop (𝓝 0)) :
    Tendsto (fun n ↦ gridCondRate f (Δx n) (Δy n)) atTop (𝓝 (condPredRate f)) := by
  have hf_meas : Measurable (Function.uncurry f) := hf_cont.measurable
  have hf_int : Integrable (Function.uncurry f) volume :=
    hf_cont.integrable_of_hasCompactSupport hf_supp
  have hfX_cont : Continuous (marginalDensityX f) :=
    continuous_marginalDensityX_of_compactSupport hf_cont hf_supp
  have hfX_int : Integrable (marginalDensityX f) volume := by
    rw [marginalDensityX_def]
    rw [Measure.volume_eq_prod] at hf_int
    exact hf_int.integral_prod_left
  obtain ⟨hint_y, hint_x⟩ := integrable_condPDF_sq_and_prod_of_compactSupport hf_nn hf_cont hf_supp
  have h_le : ∀ n, gridCondRate f (Δx n) (Δy n) ≤ condPredRate f := fun n ↦
    gridCondRate_le_condPredRate_of_integrable hf_meas hf_nn hf_int hint_y hint_x
      (hΔx_pos n) (hΔy_pos n)
  obtain ⟨R, _, _, hsupp_box⟩ := eq_zero_outside_box_of_compactSupport hf_supp
  have h_liminf_pt : ∀ p : ℝ × ℝ,
      ENNReal.ofReal (condPDF f p.1 p.2 ^ 2 * marginalDensityX f p.1) ≤
        Filter.liminf (fun n ↦ ENNReal.ofReal (gridCellKernel f (Δx n) (Δy n) p.1 p.2))
          atTop := by
    rintro ⟨x, y⟩
    by_cases hx0 : marginalDensityX f x = 0
    · rw [hx0, mul_zero, ENNReal.ofReal_zero]; exact bot_le
    · have hx_pos : 0 < marginalDensityX f x :=
        lt_of_le_of_ne (marginalDensityX_nonneg hf_nn x) (Ne.symm hx0)
      have hcol_lim := tendsto_binAvg_marginalDensityX hfX_cont hfX_int hΔx_pos hΔx_lim x
      have hcell_lim := tendsto_binAvg_jointPDF hf_cont hf_int hΔx_pos hΔy_pos hΔx_lim hΔy_lim x y
      have hev_pos : ∀ᶠ n in atTop, 0 < gridColProb f (Δx n) ⌊x / Δx n⌋ := by
        filter_upwards [hcol_lim.eventually (Ioi_mem_nhds hx_pos)] with n hn
        have hmul : 0 < Δx n * ((Δx n)⁻¹ * gridColProb f (Δx n) ⌊x / Δx n⌋) :=
          mul_pos (hΔx_pos n) hn
        rwa [mul_inv_cancel_left₀ (hΔx_pos n).ne'] at hmul
      have h_kern_lim : Tendsto (fun n ↦ gridCellKernel f (Δx n) (Δy n) x y) atTop
          (𝓝 (f x y ^ 2 / marginalDensityX f x)) := by
        have hq : Tendsto (fun n ↦
            ((Δx n * Δy n)⁻¹ * gridCellProb f (Δx n) (Δy n) ⌊x / Δx n⌋ ⌊y / Δy n⌋) ^ 2 /
              ((Δx n)⁻¹ * gridColProb f (Δx n) ⌊x / Δx n⌋)) atTop
            (𝓝 (f x y ^ 2 / marginalDensityX f x)) :=
          (hcell_lim.pow 2).div hcol_lim hx_pos.ne'
        refine hq.congr' ?_
        filter_upwards [hev_pos] with n hn
        dsimp only [gridCellKernel]
        rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hn)]
        field_simp [(hΔx_pos n).ne', (hΔy_pos n).ne', hn.ne']
      have hint_fib_x : Integrable (f x) volume :=
        (hf_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (K := Icc (-R) R) isCompact_Icc
            fun v hv ↦ by
              rw [Function.mem_support] at hv
              rw [mem_Icc, ← abs_le]
              by_contra hnot
              exact hv (hsupp_box x v (Or.inr (lt_of_not_ge hnot))))
      have h_eq_target :
          condPDF f x y ^ 2 * marginalDensityX f x = f x y ^ 2 / marginalDensityX f x := by
        rw [condPDF_of_integrable_of_integral_ne_zero hint_fib_x
          (by simpa only [marginalDensityX_apply] using hx_pos.ne'), marginalDensityX_apply,
          div_pow, sq (∫ t, f x t), ← div_div, div_mul_cancel₀ _
          (by simpa only [marginalDensityX_apply] using hx_pos.ne')]
      rw [h_eq_target]
      have henn_lim : Tendsto (fun n ↦ ENNReal.ofReal (gridCellKernel f (Δx n) (Δy n) x y))
          atTop (𝓝 (ENNReal.ofReal (f x y ^ 2 / marginalDensityX f x))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_kern_lim
      rw [henn_lim.liminf_eq]
  have h_fatou : ENNReal.ofReal (condPredRate f) ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (gridCondRate f (Δx n) (Δy n))) atTop := by
    have hlhs : ENNReal.ofReal (condPredRate f) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (condPDF f p.1 p.2 ^ 2 * marginalDensityX f p.1) := by
      rw [← condPredRateENN_eq_ofReal hf_nn hint_y hint_x, condPredRateENN_def,
        Measure.volume_eq_prod, lintegral_prod]
      · refine lintegral_congr fun x ↦ ?_
        have hm_fib : Measurable (fun y ↦ ENNReal.ofReal (condPDF f x y) ^ 2) :=
          ((measurable_uncurry_condPDF hf_meas hf_nn).comp
            (measurable_prodMk_left (x := x))).ennreal_ofReal.pow_const 2
        rw [← lintegral_mul_const _ hm_fib]
        refine lintegral_congr fun y ↦ ?_
        rw [← ENNReal.ofReal_pow (condPDF_nonneg (hf_nn x) y) 2,
          ← ENNReal.ofReal_mul (sq_nonneg _)]
      · exact (((measurable_uncurry_condPDF hf_meas hf_nn).pow_const 2).mul
          (hfX_cont.measurable.comp measurable_fst)).ennreal_ofReal.aemeasurable
    have hrhs : ∀ n, ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (gridCellKernel f (Δx n) (Δy n) p.1 p.2) =
        ENNReal.ofReal (gridCondRate f (Δx n) (Δy n)) := fun n ↦
      lintegral_gridCellKernel_eq hf_meas hf_nn hf_int hint_y hint_x (hΔx_pos n) (hΔy_pos n)
    calc ENNReal.ofReal (condPredRate f)
        = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (condPDF f p.1 p.2 ^ 2 * marginalDensityX f p.1) := hlhs
      _ ≤ ∫⁻ p : ℝ × ℝ,
            Filter.liminf (fun n ↦ ENNReal.ofReal (gridCellKernel f (Δx n) (Δy n) p.1 p.2))
              atTop := lintegral_mono h_liminf_pt
      _ ≤ Filter.liminf (fun n ↦
            ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (gridCellKernel f (Δx n) (Δy n) p.1 p.2)) atTop :=
          lintegral_liminf_le fun n ↦ (measurable_gridCellKernel f (Δx n) (Δy n)).ennreal_ofReal
      _ = Filter.liminf (fun n ↦ ENNReal.ofReal (gridCondRate f (Δx n) (Δy n))) atTop := by
          simp_rw [hrhs]
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · by_cases ha0 : a < 0
    · exact Eventually.of_forall fun n ↦
        lt_of_lt_of_le ha0 (gridCondRate_nonneg hf_nn _ (hΔy_pos n).le)
    · have ha_nn : 0 ≤ a := not_lt.mp ha0
      have hc_pos : 0 < condPredRate f := lt_of_le_of_lt ha_nn ha
      have h_lt : ENNReal.ofReal a <
          Filter.liminf (fun n ↦ ENNReal.ofReal (gridCondRate f (Δx n) (Δy n))) atTop :=
        lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff hc_pos |>.mpr ha) h_fatou
      have hev := eventually_lt_of_lt_liminf h_lt
      filter_upwards [hev] with n hn
      exact (ENNReal.ofReal_lt_ofReal_iff
        (lt_of_le_of_lt ha_nn
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha_nn |>.mp hn))).mp hn
  · exact Eventually.of_forall fun n ↦ lt_of_le_of_lt (h_le n) hb

/-- Filter zero-mesh limit $B(\Delta_y, \Delta_x) \to S_{Y \mid X}$ along
$(\mathcal{N}_{>}(0)) \times (\mathcal{N}_{>}(0))$ for continuous compactly supported $f \ge 0$. -/
theorem tendsto_gridCondRate {f : ℝ → ℝ → ℝ} (hf_nn : ∀ x y, 0 ≤ f x y)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_supp : HasCompactSupport (Function.uncurry f)) :
    Tendsto (fun p : ℝ × ℝ ↦ gridCondRate f p.1 p.2) ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)))
      (𝓝 (condPredRate f)) := by
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  have hu1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝[>] (0 : ℝ)) := tendsto_fst.comp hu
  have hu2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝[>] (0 : ℝ)) := tendsto_snd.comp hu
  rw [tendsto_nhdsWithin_iff] at hu1 hu2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu1.2.and hu2.2)
  have hshift := tendsto_gridCondRate_of_tendsto_zero hf_nn hf_cont hf_supp
    (fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1)
    (fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2)
    (hu1.1.comp (tendsto_add_atTop_nat N))
    (hu2.1.comp (tendsto_add_atTop_nat N))
  exact (tendsto_add_atTop_iff_nat N).mp hshift

/-- Grid-discretized predictive dependence ratio
$\alpha(\Delta_x, \Delta_y) = (B(\Delta_y, \Delta_x) - A(\Delta_y)) / B(\Delta_y, \Delta_x)$. -/
noncomputable def gridPredep (f : ℝ → ℝ → ℝ) (Δx Δy : ℝ) : ℝ :=
  (gridCondRate f Δx Δy - gridMarginalRate (marginalDensityY f) Δy) / gridCondRate f Δx Δy

/-- Function-level unfolding of `gridPredep`. -/
lemma gridPredep_def (f : ℝ → ℝ → ℝ) :
    gridPredep f = fun Δx Δy ↦
      (gridCondRate f Δx Δy - gridMarginalRate (marginalDensityY f) Δy) /
        gridCondRate f Δx Δy := by
  rfl

/-- Pointwise evaluation of `gridPredep`. -/
@[simp, grind =]
lemma gridPredep_apply (f : ℝ → ℝ → ℝ) (Δx Δy : ℝ) :
    gridPredep f Δx Δy =
      (gridCondRate f Δx Δy - gridMarginalRate (marginalDensityY f) Δy) /
        gridCondRate f Δx Δy := by
  rfl

/-- Filter zero-mesh convergence of the grid-discretized PREDEP ratio `gridPredep f Δx Δy` to
`predep f` along $(\mathcal{N}_{>}(0)) \times (\mathcal{N}_{>}(0))$ for continuous compactly
supported $f \ge 0$ with `condPredRate f ≠ 0`. -/
theorem tendsto_gridPredep {f : ℝ → ℝ → ℝ} (hf_nn : ∀ x y, 0 ≤ f x y)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_supp : HasCompactSupport (Function.uncurry f))
    (hpos : condPredRate f ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ gridPredep f p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (predep f)) := by
  have hcond : Tendsto (fun p : ℝ × ℝ ↦ gridCondRate f p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (condPredRate f)) :=
    tendsto_gridCondRate hf_nn hf_cont hf_supp
  have hmarg : Tendsto (fun p : ℝ × ℝ ↦ gridMarginalRate (marginalDensityY f) p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 (marginalPredRateY f)) :=
    (tendsto_gridMarginalRate_marginalDensityY
      (continuous_marginalDensityY_of_compactSupport hf_cont hf_supp)
      (hasCompactSupport_marginalDensityY hf_supp)).comp tendsto_snd
  rw [predep_def]
  exact ((hcond.sub hmarg).div hcond hpos).congr fun p ↦ (gridPredep_apply f p.1 p.2).symm

/-- Sequential zero-mesh convergence of `gridPredep f (Δx n) (Δy n)` to `predep f` along any
positive mesh sequences $\Delta_x^{(n)} \to 0$, $\Delta_y^{(n)} \to 0$ for continuous compactly
supported $f \ge 0$ with `condPredRate f ≠ 0`. -/
theorem tendsto_gridPredep_of_tendsto_zero {f : ℝ → ℝ → ℝ} (hf_nn : ∀ x y, 0 ≤ f x y)
    (hf_cont : Continuous (Function.uncurry f))
    (hf_supp : HasCompactSupport (Function.uncurry f))
    (hpos : condPredRate f ≠ 0)
    {Δx Δy : ℕ → ℝ} (hΔx_pos : ∀ n, 0 < Δx n) (hΔy_pos : ∀ n, 0 < Δy n)
    (hΔx_lim : Tendsto Δx atTop (𝓝 0)) (hΔy_lim : Tendsto Δy atTop (𝓝 0)) :
    Tendsto (fun n ↦ gridPredep f (Δx n) (Δy n)) atTop (𝓝 (predep f)) := by
  have hprod : Tendsto (fun n ↦ (Δx n, Δy n)) atTop ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) :=
    (tendsto_nhdsWithin_iff.mpr ⟨hΔx_lim, Eventually.of_forall hΔx_pos⟩).prodMk
      (tendsto_nhdsWithin_iff.mpr ⟨hΔy_lim, Eventually.of_forall hΔy_pos⟩)
  exact (tendsto_gridPredep hf_nn hf_cont hf_supp hpos).comp hprod

end GridConditionalLimit

end Papers.arxiv_2501_10815

end

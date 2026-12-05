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

public import Papers.arxiv_2501_10815.GridMarginalAndConvolution

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Grid Conditional Prediction Rate and Cauchy–Schwarz Domination Bounds

This module formalizes the grid-discretized conditional prediction rate $B(\Delta_y, \Delta_x)$ and
its exact Cauchy–Schwarz upper bounds relative to the continuous conditional prediction rate
$S_{Y \mid X}$ from Assunção et al. (`arXiv:2501.10815v1`):

1. **Joint cell and column grid probabilities** (`gridCellProb`, `gridColProb`) and the
   grid-discretized conditional prediction rate (`gridCondRate`), together with nonnegativity
   properties and joint Borel measurability of `condPDF f`.
2. **Extended-real and real Cauchy–Schwarz domination bounds**:
   - `ofReal_gridCondRate_le_condPredRateENN` and
     `HasBivariatePDF.ofReal_gridCondRate_le_condPredRateENN`, proving unconditionally that
     $\mathrm{ofReal}(B(\Delta_y, \Delta_x)) \le S_{Y \mid X}^{\mathrm{ENN}}$ for all
     $\Delta_x > 0$, $\Delta_y > 0$.
   - `gridCondRate_le_condPredRate_of_integrable` and
     `HasBivariatePDF.gridCondRate_le_condPredRate`, deducing
     $B(\Delta_y, \Delta_x) \le S_{Y \mid X}$ whenever the conditional prediction rate is finite.

All results are proved under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2501.10815v1`):
  - Section 3 (lines 235–256, `\eqref{eq:SYX}`): `gridCellProb`, `gridColProb`, `gridCondRate`,
    `ofReal_gridCondRate_le_condPredRateENN`, and `gridCondRate_le_condPredRate`.
-/

public section

namespace Papers.arxiv_2501_10815

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology

section GridConditionalBounds

/-- Joint grid cell probability $p_{ij} = \int_{\mathrm{bin}_j(\Delta_x)}
\int_{\mathrm{bin}_i(\Delta_y)} f(x, y)\,dy\,dx$. -/
noncomputable def gridCellProb (f : ℝ → ℝ → ℝ) (Δx Δy : ℝ) (j i : ℤ) : ℝ :=
  ∫ x in gridBin j Δx, ∫ y in gridBin i Δy, f x y

/-- Function-level unfolding of `gridCellProb`. -/
lemma gridCellProb_def (f : ℝ → ℝ → ℝ) (Δx Δy : ℝ) :
    gridCellProb f Δx Δy = fun j i ↦ ∫ x in gridBin j Δx, ∫ y in gridBin i Δy, f x y := by rfl

/-- Pointwise evaluation of `gridCellProb`. -/
@[simp, grind =]
lemma gridCellProb_apply (f : ℝ → ℝ → ℝ) (Δx Δy : ℝ) (j i : ℤ) :
    gridCellProb f Δx Δy j i = ∫ x in gridBin j Δx, ∫ y in gridBin i Δy, f x y := by rfl

/-- Column marginal probability $p_{\cdot j} = \int_{\mathrm{bin}_j(\Delta_x)} f_X(x)\,dx$. -/
noncomputable def gridColProb (f : ℝ → ℝ → ℝ) (Δx : ℝ) (j : ℤ) : ℝ :=
  ∫ x in gridBin j Δx, marginalDensityX f x

/-- Function-level unfolding of `gridColProb`. -/
lemma gridColProb_def (f : ℝ → ℝ → ℝ) (Δx : ℝ) :
    gridColProb f Δx = fun j ↦ ∫ x in gridBin j Δx, marginalDensityX f x := by rfl

/-- Pointwise evaluation of `gridColProb`. -/
@[simp, grind =]
lemma gridColProb_apply (f : ℝ → ℝ → ℝ) (Δx : ℝ) (j : ℤ) :
    gridColProb f Δx j = ∫ x in gridBin j Δx, marginalDensityX f x := by rfl

/-- Grid-discretized conditional prediction rate
$B(\Delta_y, \Delta_x) = \Delta_y^{-1} \sum_{j \in \mathbb{Z}} p_{\cdot j}^{-1}
\sum_{i \in \mathbb{Z}} p_{ij}^2$, adopting `0⁻¹ = 0` on zero-mass columns. -/
noncomputable def gridCondRate (f : ℝ → ℝ → ℝ) (Δx Δy : ℝ) : ℝ :=
  Δy⁻¹ * ∑' j : ℤ, (gridColProb f Δx j)⁻¹ * ∑' i : ℤ, gridCellProb f Δx Δy j i ^ 2

/-- Function-level unfolding of `gridCondRate`. -/
lemma gridCondRate_def (f : ℝ → ℝ → ℝ) :
    gridCondRate f = fun Δx Δy ↦
      Δy⁻¹ * ∑' j : ℤ, (gridColProb f Δx j)⁻¹ * ∑' i : ℤ, gridCellProb f Δx Δy j i ^ 2 := by rfl

/-- Pointwise evaluation of `gridCondRate`. -/
@[simp, grind =]
lemma gridCondRate_apply (f : ℝ → ℝ → ℝ) (Δx Δy : ℝ) :
    gridCondRate f Δx Δy =
      Δy⁻¹ * ∑' j : ℤ, (gridColProb f Δx j)⁻¹ * ∑' i : ℤ, gridCellProb f Δx Δy j i ^ 2 := by rfl

/-- Nonnegativity of `gridCellProb` when `f ≥ 0`. -/
theorem gridCellProb_nonneg {f : ℝ → ℝ → ℝ} (hf : ∀ x y, 0 ≤ f x y) (Δx Δy : ℝ) (j i : ℤ) :
    0 ≤ gridCellProb f Δx Δy j i := by
  rw [gridCellProb_apply]
  exact setIntegral_nonneg (measurableSet_gridBin j Δx) fun x _ ↦
    setIntegral_nonneg (measurableSet_gridBin i Δy) fun y _ ↦ hf x y

/-- Nonnegativity of `gridColProb` when `f ≥ 0`. -/
theorem gridColProb_nonneg {f : ℝ → ℝ → ℝ} (hf : ∀ x y, 0 ≤ f x y) (Δx : ℝ) (j : ℤ) :
    0 ≤ gridColProb f Δx j := by
  rw [gridColProb_apply]
  exact setIntegral_nonneg (measurableSet_gridBin j Δx) fun x _ ↦ marginalDensityX_nonneg hf x

/-- Nonnegativity of `gridCondRate` when `f ≥ 0` and `0 ≤ Δy`. -/
theorem gridCondRate_nonneg {f : ℝ → ℝ → ℝ} (hf : ∀ x y, 0 ≤ f x y) (Δx : ℝ) {Δy : ℝ}
    (hΔy : 0 ≤ Δy) : 0 ≤ gridCondRate f Δx Δy := by
  rw [gridCondRate_apply]
  refine mul_nonneg (inv_nonneg.mpr hΔy) (tsum_nonneg fun j ↦ ?_)
  exact mul_nonneg (inv_nonneg.mpr (gridColProb_nonneg hf Δx j)) (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- Joint Borel measurability of `(x, y) ↦ condPDF f x y` for any nonnegative jointly measurable
density `f`. -/
lemma measurable_uncurry_condPDF {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ x y, 0 ≤ f x y) :
    Measurable (Function.uncurry (condPDF f)) := by
  classical
  have hlint : Measurable (fun x : ℝ ↦ ∫⁻ y, ENNReal.ofReal (f x y)) :=
    Measurable.lintegral_prod_right' hf_meas.ennreal_ofReal
  let S : Set ℝ :=
    {x | 0 < ∫⁻ y, ENNReal.ofReal (f x y) ∧ (∫⁻ y, ENNReal.ofReal (f x y)) < ⊤}
  have hSP : MeasurableSet (S ×ˢ (univ : Set ℝ)) :=
    ((measurableSet_lt measurable_const hlint).inter
      (measurableSet_lt hlint measurable_const)).prod MeasurableSet.univ
  have hnum : Measurable (fun p : ℝ × ℝ ↦
      f p.1 p.2 / (∫⁻ y, ENNReal.ofReal (f p.1 y)).toReal) :=
    hf_meas.div (hlint.comp measurable_fst).ennreal_toReal
  have heq : Function.uncurry (condPDF f) = fun p : ℝ × ℝ ↦
      if p ∈ S ×ˢ (univ : Set ℝ) then
        f p.1 p.2 / (∫⁻ y, ENNReal.ofReal (f p.1 y)).toReal
      else 0 := by
    ext ⟨x, y⟩
    rw [Function.uncurry_apply_pair]
    have hm_x : Measurable (f x) := hf_meas.comp measurable_prodMk_left
    have hint_iff : Integrable (f x) volume ↔ (∫⁻ t, ENNReal.ofReal (f x t)) < ⊤ := by
      rw [Integrable, and_iff_right hm_x.aestronglyMeasurable,
        hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hf_nn x))]
    by_cases hx : x ∈ S
    · have hint : Integrable (f x) volume := hint_iff.mpr hx.2
      have hof := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hf_nn x))
      have hpos : 0 < ∫ t, f x t := ENNReal.ofReal_pos.mp (hof.symm ▸ hx.1)
      rw [condPDF_of_integrable_of_integral_ne_zero hint hpos.ne',
        ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot ⟨hx, trivial⟩)),
        ← hof, ENNReal.toReal_ofReal hpos.le]
    · have hnot : ¬ (Integrable (f x) volume ∧ ∫ t, f x t ≠ 0) := by
        rintro ⟨hint, hne⟩
        have hpos : 0 < ∫ t, f x t := lt_of_le_of_ne (integral_nonneg (hf_nn x)) hne.symm
        have hof := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hf_nn x))
        exact hx ⟨hof ▸ ENNReal.ofReal_pos.mpr hpos, hint_iff.mp hint⟩
      rw [condPDF_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
        ite_eq_right_iff.mpr (fun hmem ↦ False.elim (hx hmem.1))]
  rw [heq]
  exact Measurable.ite hSP hnum measurable_const

private lemma lintegral_sq_le_measure_mul_lintegral_sq {α : Type*} [MeasurableSpace α]
    (ν : Measure α) {h : α → ℝ≥0∞} (hh : AEMeasurable h ν) :
    (∫⁻ a, h a ∂ν) ^ 2 ≤ ν univ * ∫⁻ a, h a ^ 2 ∂ν := by
  have h1 : AEMeasurable (fun _ : α ↦ (1 : ℝ≥0∞)) ν := aemeasurable_const
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two h1 hh
  simp only [Pi.mul_apply, one_mul, one_pow, lintegral_const, ENNReal.rpow_two, one_div] at hcs
  have hsq : (∫⁻ a, h a ∂ν) ^ 2 ≤
      ((ν univ) ^ (2 : ℝ)⁻¹ * (∫⁻ a, h a ^ 2 ∂ν) ^ (2 : ℝ)⁻¹) ^ 2 := by
    gcongr
  refine hsq.trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

private lemma ofReal_tsum_le {ι : Type*} (a : ι → ℝ) (ha : ∀ k, 0 ≤ a k) :
    ENNReal.ofReal (∑' k, a k) ≤ ∑' k, ENNReal.ofReal (a k) := by
  by_cases hs : Summable a
  · exact (ENNReal.ofReal_tsum_of_nonneg ha hs).le
  · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]; exact bot_le

private lemma lintegral_gridCellProb_eq {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ x y, 0 ≤ f x y)
    (hf_int : Integrable (Function.uncurry f) volume) {Δx Δy : ℝ} (j i : ℤ) :
    ENNReal.ofReal (gridCellProb f Δx Δy j i) =
      ∫⁻ x in gridBin j Δx,
        (∫⁻ y in gridBin i Δy, ENNReal.ofReal (condPDF f x y)) *
          ENNReal.ofReal (marginalDensityX f x) := by
  have hint_prod : Integrable (Function.uncurry f)
      ((volume.restrict (gridBin j Δx)).prod (volume.restrict (gridBin i Δy))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hf_int.integrableOn
  have hint_x : Integrable (fun x ↦ ∫ y in gridBin i Δy, f x y) (volume.restrict (gridBin j Δx)) :=
    hint_prod.integral_prod_left
  have hnn_x : ∀ x, 0 ≤ ∫ y in gridBin i Δy, f x y := fun x ↦
    setIntegral_nonneg (measurableSet_gridBin i Δy) fun y _ ↦ hf_nn x y
  rw [gridCellProb_apply, ofReal_integral_eq_lintegral_ofReal hint_x (Eventually.of_forall hnn_x)]
  have hae_right : ∀ᵐ x ∂volume, Integrable (f x) volume := by
    rw [Measure.volume_eq_prod] at hf_int
    exact hf_int.prod_right_ae
  refine setLIntegral_congr_fun_ae (measurableSet_gridBin j Δx) ?_
  filter_upwards [hae_right] with x hx _
  have hof : ENNReal.ofReal (∫ y in gridBin i Δy, f x y) =
      ∫⁻ y in gridBin i Δy, ENNReal.ofReal (f x y) :=
    ofReal_integral_eq_lintegral_ofReal hx.integrableOn (Eventually.of_forall (hf_nn x))
  rw [hof]
  by_cases hx0 : marginalDensityX f x = 0
  · rw [hx0, ENNReal.ofReal_zero, mul_zero]
    rw [marginalDensityX_apply] at hx0
    have hae0 : f x =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg (hf_nn x) hx).mp hx0
    have hcongr : (fun y ↦ ENNReal.ofReal (f x y)) =ᵐ[volume.restrict (gridBin i Δy)]
        fun _ ↦ 0 := by
      filter_upwards [ae_restrict_of_ae hae0] with y hy
      rw [hy, Pi.zero_apply, ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hcongr, lintegral_zero]
  · have hx_ne : ∫ t, f x t ≠ 0 := by simpa only [marginalDensityX_apply] using hx0
    have h_eq : ∀ y, ENNReal.ofReal (f x y) =
        ENNReal.ofReal (condPDF f x y) * ENNReal.ofReal (marginalDensityX f x) := fun y ↦ by
      rw [← ENNReal.ofReal_mul (condPDF_nonneg (hf_nn x) y),
        condPDF_of_integrable_of_integral_ne_zero hx hx_ne, marginalDensityX_apply,
        div_mul_cancel₀ _ hx_ne]
    simp_rw [h_eq]
    have hm_fib : Measurable fun y ↦ ENNReal.ofReal (condPDF f x y) :=
      ((measurable_uncurry_condPDF hf_meas hf_nn).comp measurable_prodMk_left).ennreal_ofReal
    exact lintegral_mul_const _ hm_fib

/-- Column-level extended-real Cauchy–Schwarz upper bound comparing the $j$-th column contribution
to `gridCondRate` against the Lebesgue integral over `gridBin j Δx`. -/
lemma ofReal_gridCondCol_le_setLIntegral {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ x y, 0 ≤ f x y)
    (hf_int : Integrable (Function.uncurry f) volume) {Δx Δy : ℝ}
    (hΔy : 0 < Δy) (j : ℤ) :
    ENNReal.ofReal (Δy⁻¹ * (gridColProb f Δx j)⁻¹ * ∑' i : ℤ, gridCellProb f Δx Δy j i ^ 2) ≤
      ∫⁻ x in gridBin j Δx,
        (∫⁻ y, ENNReal.ofReal (condPDF f x y) ^ 2) *
          ENNReal.ofReal (marginalDensityX f x) := by
  have hm_fX : Measurable (marginalDensityX f) := measurable_marginalDensityX hf_meas
  have hm_cond : Measurable (Function.uncurry (condPDF f)) :=
    measurable_uncurry_condPDF hf_meas hf_nn
  have hint_fX : Integrable (marginalDensityX f) volume := by
    rw [marginalDensityX_def]
    rw [Measure.volume_eq_prod] at hf_int
    exact hf_int.integral_prod_left
  have hcol_ofReal : ENNReal.ofReal (gridColProb f Δx j) =
      ∫⁻ x in gridBin j Δx, ENNReal.ofReal (marginalDensityX f x) := by
    rw [gridColProb_apply]
    exact ofReal_integral_eq_lintegral_ofReal hint_fX.integrableOn
      (Eventually.of_forall (marginalDensityX_nonneg hf_nn))
  have hcell_bound : ∀ i : ℤ,
      ENNReal.ofReal (Δy⁻¹ * (gridColProb f Δx j)⁻¹ * gridCellProb f Δx Δy j i ^ 2) ≤
        ∫⁻ x in gridBin j Δx,
          (∫⁻ y in gridBin i Δy, ENNReal.ofReal (condPDF f x y) ^ 2) *
            ENNReal.ofReal (marginalDensityX f x) := fun i ↦ by
    by_cases hpj : gridColProb f Δx j = 0
    · rw [hpj, inv_zero, mul_zero, zero_mul, ENNReal.ofReal_zero]; exact bot_le
    · have hpj_pos : 0 < gridColProb f Δx j :=
        lt_of_le_of_ne (gridColProb_nonneg hf_nn Δx j) (Ne.symm hpj)
      let ν : Measure ℝ :=
        (volume.restrict (gridBin j Δx)).withDensity
          (fun x ↦ ENNReal.ofReal (marginalDensityX f x))
      let Φ : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ y in gridBin i Δy, ENNReal.ofReal (condPDF f x y)
      have hΦ_meas : Measurable Φ := by
        have heq : (fun p : ℝ × ℝ ↦ (gridBin i Δy).indicator
              (fun y ↦ ENNReal.ofReal (condPDF f p.1 y)) p.2) =
            (univ ×ˢ gridBin i Δy).indicator
              (fun p : ℝ × ℝ ↦ ENNReal.ofReal (condPDF f p.1 p.2)) := by
          ext ⟨x, y⟩
          by_cases hy : y ∈ gridBin i Δy
          · rw [indicator_of_mem hy,
              indicator_of_mem (show (x, y) ∈ (univ : Set ℝ) ×ˢ gridBin i Δy from ⟨trivial, hy⟩)]
          · rw [indicator_of_notMem hy,
              indicator_of_notMem
                (show (x, y) ∉ (univ : Set ℝ) ×ˢ gridBin i Δy from fun hm ↦ hy hm.2)]
        have h' : Measurable (fun x : ℝ ↦ ∫⁻ y,
            ((univ : Set ℝ) ×ˢ gridBin i Δy).indicator
              (fun p : ℝ × ℝ ↦ ENNReal.ofReal (condPDF f p.1 p.2)) (x, y)) :=
          Measurable.lintegral_prod_right' (hm_cond.ennreal_ofReal.indicator
            (MeasurableSet.univ.prod (measurableSet_gridBin i Δy)))
        simp_rw [← heq] at h'
        simpa only [Φ, lintegral_indicator (measurableSet_gridBin i Δy)] using h'
      have hΦ_int : ∫⁻ x, Φ x ∂ν = ENNReal.ofReal (gridCellProb f Δx Δy j i) := by
        rw [lintegral_gridCellProb_eq hf_meas hf_nn hf_int j i]
        dsimp only [ν, Φ]
        rw [lintegral_withDensity_eq_lintegral_mul₀ hm_fX.ennreal_ofReal.aemeasurable.restrict
          hΦ_meas.aemeasurable]
        refine setLIntegral_congr_fun (measurableSet_gridBin j Δx) fun x _ ↦ ?_
        rw [Pi.mul_apply, mul_comm]
      have hν_univ : ν univ = ENNReal.ofReal (gridColProb f Δx j) := by
        dsimp only [ν]
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hcol_ofReal]
      have hcs1 := lintegral_sq_le_measure_mul_lintegral_sq ν hΦ_meas.aemeasurable
      rw [hΦ_int, hν_univ] at hcs1
      have hcs2 : ∀ x : ℝ, Φ x ^ 2 ≤
          ENNReal.ofReal Δy * ∫⁻ y in gridBin i Δy, ENNReal.ofReal (condPDF f x y) ^ 2 :=
        fun x ↦ by
          have h := lintegral_sq_le_measure_mul_lintegral_sq (volume.restrict (gridBin i Δy))
            (hm_cond.comp (measurable_prodMk_left (x := x))).ennreal_ofReal.aemeasurable
          rw [Measure.restrict_apply_univ, volume_gridBin Δy i] at h
          exact h
      have hΦ_sq_le : ∫⁻ x, Φ x ^ 2 ∂ν ≤
          ENNReal.ofReal Δy * ∫⁻ x in gridBin j Δx,
            (∫⁻ y in gridBin i Δy, ENNReal.ofReal (condPDF f x y) ^ 2) *
              ENNReal.ofReal (marginalDensityX f x) := by
        dsimp only [ν]
        rw [lintegral_withDensity_eq_lintegral_mul₀ hm_fX.ennreal_ofReal.aemeasurable.restrict
          (hΦ_meas.pow_const 2).aemeasurable,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x ↦ ?_
        rw [Pi.mul_apply, mul_comm (ENNReal.ofReal (marginalDensityX f x)), ← mul_assoc]
        have hc := hcs2 x
        gcongr
      have hprod_le : (ENNReal.ofReal (gridCellProb f Δx Δy j i)) ^ 2 ≤
          (∫⁻ x in gridBin j Δx,
            (∫⁻ y in gridBin i Δy, ENNReal.ofReal (condPDF f x y) ^ 2) *
              ENNReal.ofReal (marginalDensityX f x)) *
            (ENNReal.ofReal Δy * ENNReal.ofReal (gridColProb f Δx j)) := by
        calc (ENNReal.ofReal (gridCellProb f Δx Δy j i)) ^ 2
            ≤ ENNReal.ofReal (gridColProb f Δx j) * ∫⁻ x, Φ x ^ 2 ∂ν := hcs1
          _ ≤ ENNReal.ofReal (gridColProb f Δx j) * (ENNReal.ofReal Δy * ∫⁻ x in gridBin j Δx,
                (∫⁻ y in gridBin i Δy, ENNReal.ofReal (condPDF f x y) ^ 2) *
                  ENNReal.ofReal (marginalDensityX f x)) := by gcongr
          _ = (∫⁻ x in gridBin j Δx,
                (∫⁻ y in gridBin i Δy, ENNReal.ofReal (condPDF f x y) ^ 2) *
                  ENNReal.ofReal (marginalDensityX f x)) *
                (ENNReal.ofReal Δy * ENNReal.ofReal (gridColProb f Δx j)) := by ring
      have hdiv := ENNReal.div_le_of_le_mul hprod_le
      refine Eq.trans_le ?_ hdiv
      rw [ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hΔy.le) (inv_nonneg.mpr hpj_pos.le)),
        ENNReal.ofReal_mul (inv_nonneg.mpr hΔy.le),
        ENNReal.ofReal_inv_of_pos hΔy, ENNReal.ofReal_inv_of_pos hpj_pos,
        ENNReal.ofReal_pow (gridCellProb_nonneg hf_nn Δx Δy j i), div_eq_mul_inv,
        ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
        mul_comm _ (ENNReal.ofReal (gridCellProb f Δx Δy j i) ^ 2)]
  have h1 : ENNReal.ofReal (Δy⁻¹ * (gridColProb f Δx j)⁻¹ *
        ∑' i : ℤ, gridCellProb f Δx Δy j i ^ 2) =
      ENNReal.ofReal (∑' i : ℤ, Δy⁻¹ * (gridColProb f Δx j)⁻¹ *
        gridCellProb f Δx Δy j i ^ 2) := by
    rw [tsum_mul_left]
  rw [h1]
  refine (ofReal_tsum_le _ fun i ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hΔy.le)
    (inv_nonneg.mpr (gridColProb_nonneg hf_nn Δx j))) (sq_nonneg _)).trans ?_
  refine (Summable.tsum_le_tsum hcell_bound CompleteLattice.summable
    CompleteLattice.summable).trans_eq ?_
  have hm_fib : ∀ i : ℤ, Measurable (fun x : ℝ ↦
      (∫⁻ y in gridBin i Δy, ENNReal.ofReal (condPDF f x y) ^ 2) *
        ENNReal.ofReal (marginalDensityX f x)) := fun i ↦ by
    have hm_inner : Measurable (fun x : ℝ ↦
        ∫⁻ y in gridBin i Δy, ENNReal.ofReal (condPDF f x y) ^ 2) := by
      have heq : (fun p : ℝ × ℝ ↦ (gridBin i Δy).indicator
            (fun y ↦ ENNReal.ofReal (condPDF f p.1 y) ^ 2) p.2) =
          (univ ×ˢ gridBin i Δy).indicator
            (fun p : ℝ × ℝ ↦ ENNReal.ofReal (condPDF f p.1 p.2) ^ 2) := by
        ext ⟨x, y⟩
        by_cases hy : y ∈ gridBin i Δy
        · rw [indicator_of_mem hy,
            indicator_of_mem (show (x, y) ∈ (univ : Set ℝ) ×ˢ gridBin i Δy from ⟨trivial, hy⟩)]
        · rw [indicator_of_notMem hy,
            indicator_of_notMem
              (show (x, y) ∉ (univ : Set ℝ) ×ˢ gridBin i Δy from fun hm ↦ hy hm.2)]
      have h' : Measurable (fun x : ℝ ↦ ∫⁻ y,
          ((univ : Set ℝ) ×ˢ gridBin i Δy).indicator
            (fun p : ℝ × ℝ ↦ ENNReal.ofReal (condPDF f p.1 p.2) ^ 2) (x, y)) :=
        Measurable.lintegral_prod_right' ((hm_cond.ennreal_ofReal.pow_const 2).indicator
          (MeasurableSet.univ.prod (measurableSet_gridBin i Δy)))
      simp_rw [← heq] at h'
      simpa only [lintegral_indicator (measurableSet_gridBin i Δy)] using h'
    exact hm_inner.mul hm_fX.ennreal_ofReal
  rw [← lintegral_tsum fun i ↦ (hm_fib i).aemeasurable.restrict]
  refine setLIntegral_congr_fun (measurableSet_gridBin j Δx) fun x _ ↦ ?_
  rw [ENNReal.tsum_mul_right, ← lintegral_iUnion (fun i ↦ measurableSet_gridBin i Δy)
    (pairwiseDisjoint_gridBin hΔy), iUnion_gridBin_eq_univ hΔy, Measure.restrict_univ]

/-- Unconditional extended-real domination bound
$\mathrm{ofReal}(B(\Delta_y, \Delta_x)) \le S_{Y \mid X}^{\mathrm{ENN}}$ for any planar-integrable
nonnegative measurable density `f` and `Δx > 0`, `Δy > 0`. -/
theorem ofReal_gridCondRate_le_condPredRateENN {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ x y, 0 ≤ f x y)
    (hf_int : Integrable (Function.uncurry f) volume) {Δx Δy : ℝ}
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) :
    ENNReal.ofReal (gridCondRate f Δx Δy) ≤ condPredRateENN f := by
  rw [gridCondRate_apply]
  have h2 : ENNReal.ofReal (Δy⁻¹ * ∑' j : ℤ, (gridColProb f Δx j)⁻¹ *
        ∑' i : ℤ, gridCellProb f Δx Δy j i ^ 2) =
      ENNReal.ofReal (∑' j : ℤ, Δy⁻¹ * (gridColProb f Δx j)⁻¹ *
        ∑' i : ℤ, gridCellProb f Δx Δy j i ^ 2) := by
    rw [← tsum_mul_left]
    congr 1
    exact tsum_congr fun j ↦ by ring
  rw [h2]
  refine (ofReal_tsum_le _ fun j ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hΔy.le)
    (inv_nonneg.mpr (gridColProb_nonneg hf_nn Δx j))) (tsum_nonneg fun _ ↦ sq_nonneg _)).trans ?_
  refine (Summable.tsum_le_tsum
    (ofReal_gridCondCol_le_setLIntegral hf_meas hf_nn hf_int hΔy)
    CompleteLattice.summable CompleteLattice.summable).trans_eq ?_
  rw [← lintegral_iUnion (fun j ↦ measurableSet_gridBin j Δx) (pairwiseDisjoint_gridBin hΔx),
    iUnion_gridBin_eq_univ hΔx, Measure.restrict_univ, condPredRateENN_def]

/-- Under `HasBivariatePDF`, the extended-real domination bound
$\mathrm{ofReal}(B(\Delta_y, \Delta_x)) \le S_{Y \mid X}^{\mathrm{ENN}}$ holds unconditionally
for all `Δx > 0`, `Δy > 0`. -/
theorem HasBivariatePDF.ofReal_gridCondRate_le_condPredRateENN {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f) {Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy) :
    ENNReal.ofReal (gridCondRate f Δx Δy) ≤ condPredRateENN f :=
  Papers.arxiv_2501_10815.ofReal_gridCondRate_le_condPredRateENN
    h.measurable_uncurry h.nonneg h.integrable_uncurry hΔx hΔy

/-- Real domination bound $B(\Delta_y, \Delta_x) \le S_{Y \mid X}$ for `Δx > 0`, `Δy > 0`
under finite integrability of the conditional prediction rate. -/
theorem gridCondRate_le_condPredRate_of_integrable {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ x y, 0 ≤ f x y)
    (hf_int : Integrable (Function.uncurry f) volume)
    (hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume)
    {Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy) :
    gridCondRate f Δx Δy ≤ condPredRate f := by
  have hle := ofReal_gridCondRate_le_condPredRateENN hf_meas hf_nn hf_int hΔx hΔy
  rw [condPredRateENN_eq_ofReal hf_nn hint_y hint_x] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (condPredRate_nonneg hf_nn)).mp hle

/-- Under `HasBivariatePDF` and finite integrability of the conditional prediction rate,
$B(\Delta_y, \Delta_x) \le S_{Y \mid X}$ for all `Δx > 0`, `Δy > 0`. -/
theorem HasBivariatePDF.gridCondRate_le_condPredRate {Ω : Type*} [MeasurableSpace Ω]
    {X Y : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ → ℝ} [IsFiniteMeasure P]
    (h : HasBivariatePDF X Y P f)
    (hint_y : ∀ x, Integrable (fun y ↦ condPDF f x y ^ 2) volume)
    (hint_x : Integrable (fun x ↦ (∫ y, condPDF f x y ^ 2) * marginalDensityX f x) volume)
    {Δx Δy : ℝ} (hΔx : 0 < Δx) (hΔy : 0 < Δy) :
    gridCondRate f Δx Δy ≤ condPredRate f :=
  gridCondRate_le_condPredRate_of_integrable h.measurable_uncurry h.nonneg h.integrable_uncurry
    hint_y hint_x hΔx hΔy

end GridConditionalBounds

end Papers.arxiv_2501_10815

end

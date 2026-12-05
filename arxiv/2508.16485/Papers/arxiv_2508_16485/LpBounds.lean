module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.Assumptions
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# `L_p` Norm Inequalities, Cauchy–Schwarz–Young, and Hölder Derivative Bounds

This module formalizes the `MeasureTheory.lpNorm` inequalities used throughout the error analysis
of QUICSORT: the Cauchy–Schwarz–Young inequality, Minkowski's integral inequality for interval
Bochner integrals, bilinear and trilinear `lpNorm` Hölder bounds, and the six Hessian and
third-derivative `L_p` bounds (`eq:n2_f_x_v`–`eq:n3_f_x1_x2_v1_v2`), all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».cauchy_schwarz_young`: `⟪x, y⟫ ≤ (c / 2) ‖x‖² + (1 / (2c)) ‖y‖²`.
* `Papers.«arxiv-2508.16485».lpNorm_intervalIntegral_le`: Minkowski's integral inequality for
  interval Bochner integrals.
* `Papers.«arxiv-2508.16485».lpNorm_le_mul_lpNorm_two_mul`,
  `Papers.«arxiv-2508.16485».lpNorm_le_mul_lpNorm_three_mul`: bilinear and trilinear `lpNorm`
  Hölder bounds.
* `Papers.«arxiv-2508.16485».lpNorm_hessian_bounds`,
  `Papers.«arxiv-2508.16485».lpNorm_hessian_sub_right_le`,
  `Papers.«arxiv-2508.16485».lpNorm_hessian_sub_left_le`,
  `Papers.«arxiv-2508.16485».lpNorm_thirdDeriv_le`,
  `Papers.«arxiv-2508.16485».lpNorm_thirdDeriv_sub_right_le`,
  `Papers.«arxiv-2508.16485».lpNorm_thirdDeriv_sub_left_le`: `L_p` derivative bounds.

## Source correspondence

* `thm:cauchy_schartz_young_inequality`, `eq:cauchy_schwarz_young_inequality`, and
  `eq:n2_f_x_v`–`eq:n3_f_x1_x2_v1_v2` in `arXiv:2508.16485v1`.

## Formalization notes

* `eq:n2_f_x_v` (`Underdamped_Langevin_MCMC_with_third_order_convergence.tex:217–218, 989–993`)
  additionally requires twice differentiability `Differentiable ℝ (gradient f)` alongside `(A.1)`
  and `(A.2)`; see `erratum_hessian_bounds_requires_twice_diff` in `ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2508_16485

open MeasureTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

/-- Cauchy–Schwarz–Young inequality: for any `c > 0` and vectors `x, y`,
`⟪x, y⟫ ≤ (c / 2) * ‖x‖ ^ 2 + (1 / (2 * c)) * ‖y‖ ^ 2`. -/
theorem cauchy_schwarz_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (x y : E) :
    ⟪x, y⟫ ≤ (c / 2) * ‖x‖ ^ 2 + (1 / (2 * c)) * ‖y‖ ^ 2 := by
  have h1 := real_inner_le_norm x y
  have hsq : 0 ≤ (√c * ‖x‖ - (√c)⁻¹ * ‖y‖) ^ 2 := sq_nonneg _
  have hsq_c : √c ^ 2 = c := Real.sq_sqrt hc.le
  have hne : √c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have hid : (√c * ‖x‖ - (√c)⁻¹ * ‖y‖) ^ 2 =
      c * ‖x‖ ^ 2 + c⁻¹ * ‖y‖ ^ 2 - 2 * ‖x‖ * ‖y‖ := by
    calc (√c * ‖x‖ - (√c)⁻¹ * ‖y‖) ^ 2
        = √c ^ 2 * ‖x‖ ^ 2 + (√c ^ 2)⁻¹ * ‖y‖ ^ 2 - 2 * (√c * (√c)⁻¹) * ‖x‖ * ‖y‖ := by
            ring
      _ = c * ‖x‖ ^ 2 + c⁻¹ * ‖y‖ ^ 2 - 2 * 1 * ‖x‖ * ‖y‖ := by
            rw [hsq_c, mul_inv_cancel₀ hne]
      _ = c * ‖x‖ ^ 2 + c⁻¹ * ‖y‖ ^ 2 - 2 * ‖x‖ * ‖y‖ := by ring
  nlinarith [show 1 / (2 * c) = (1 / 2) * c⁻¹ by field_simp]

/-- Squared `L₂` norm equals the second moment `∫ ω, ‖X ω‖ ^ 2 ∂P`. -/
theorem lpNorm_two_sq_eq_integral {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {X : Ω → E} (hX : AEStronglyMeasurable X P) :
    lpNorm X 2 P ^ 2 = ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  have h := lpNorm_nnreal_eq_integral_norm_rpow (p := 2) (by norm_num) hX
  rw [NNReal.coe_ofNat] at h
  change lpNorm X ((2 : ℝ≥0) : ℝ≥0∞) P ^ 2 = ∫ ω, ‖X ω‖ ^ 2 ∂P
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  norm_num

/-- `L_p` norm agrees with the explicit moment root `(∫ ω, ‖X ω‖ ^ p ∂P) ^ (1 / p)` for
`0 < p`. -/
theorem lpNorm_eq_integral_rpow {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ} (hp : 0 < p) {X : Ω → E} (hX : AEStronglyMeasurable X P) :
    lpNorm X (ENNReal.ofReal p) P = (∫ ω, ‖X ω‖ ^ p ∂P) ^ (1 / p) := by
  have h := lpNorm_eq_integral_norm_rpow_toReal
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hX
  simpa [ENNReal.toReal_ofReal hp.le, one_div] using h

/-- Jensen bound `‖∫ ω, X ω ∂P‖ ≤ lpNorm X 2 P` on a probability space. -/
theorem norm_integral_le_lpNorm_two {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → E} (hX : MemLp X 2 P) :
    ‖∫ ω, X ω ∂P‖ ≤ lpNorm X 2 P := by
  have h1 : ‖∫ ω, X ω ∂P‖ ≤ ∫ ω, ‖X ω‖ ∂P := norm_integral_le_integral_norm X
  have h2 : lpNorm X 1 P ≤ lpNorm X 2 P := by
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
      (by norm_num) hX.aestronglyMeasurable (μ := P)
    rw [measure_univ] at hle
    simp only [one_div, ENNReal.one_rpow, mul_one] at hle
    simpa [lpNorm] using ENNReal.toReal_mono hX.eLpNorm_ne_top hle
  rw [lpNorm_one_eq_integral_norm hX.aestronglyMeasurable] at h2
  exact h1.trans h2

/-- Bilinear `L_{2p}`–`L_{2p}` Hölder bound for `lpNorm`: if `‖h ω‖ ≤ C * ‖f ω‖ * ‖g ω‖`,
then `MemLp h p P` and `lpNorm h p P ≤ C * lpNorm f (2 * p) P * lpNorm g (2 * p) P`. -/
theorem lpNorm_le_mul_lpNorm_two_mul {Ω E F G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {P : Measure Ω} {p : ℝ≥0∞}
    {C : ℝ} (hC : 0 ≤ C) {h : Ω → G} {f : Ω → E} {g : Ω → F}
    (hh_meas : AEStronglyMeasurable h P)
    (hf : MemLp f (2 * p) P) (hg : MemLp g (2 * p) P)
    (hbd : ∀ ω, ‖h ω‖ ≤ C * ‖f ω‖ * ‖g ω‖) :
    MemLp h p P ∧ lpNorm h p P ≤ C * lpNorm f (2 * p) P * lpNorm g (2 * p) P := by
  have ht : ENNReal.HolderTriple (2 * p) (2 * p) p := by
    refine ⟨?_⟩
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
      ← mul_assoc]
    have hinv : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top
    rw [hinv, one_mul]
  let Cnn : ℝ≥0 := C.toNNReal
  have hCnn : (Cnn : ℝ) = C := Real.coe_toNNReal C hC
  let b : E → F → ℝ := fun x y ↦ C * ‖x‖ * ‖y‖
  have he1 : eLpNorm h p P ≤ eLpNorm (fun ω ↦ b (f ω) (g ω)) p P := by
    refine eLpNorm_mono_real hh_meas fun ω ↦ ?_
    simpa [b] using hbd ω
  have he2 : eLpNorm (fun ω ↦ b (f ω) (g ω)) p P ≤
      (Cnn : ℝ≥0∞) * eLpNorm f (2 * p) P * eLpNorm g (2 * p) P := by
    refine eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm b Cnn (by fun_prop)
      hf.aestronglyMeasurable hg.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hb_nn : 0 ≤ b (f ω) (g ω) := by
      dsimp only [b]; positivity
    rw [Real.norm_of_nonneg hb_nn, hCnn]
  have he := he1.trans he2
  have hfin : (Cnn : ℝ≥0∞) * eLpNorm f (2 * p) P * eLpNorm g (2 * p) P < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hf) hg
  refine ⟨he.trans_lt hfin, ?_⟩
  have htr := ENNReal.toReal_mono hfin.ne he
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, hCnn] at htr
  simpa only [lpNorm] using htr

/-- Trilinear `L_{3p}`–`L_{3p}`–`L_{3p}` Hölder bound for `lpNorm`. -/
theorem lpNorm_le_mul_lpNorm_three_mul {Ω E₁ E₂ E₃ G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    [NormedAddCommGroup E₃] [NormedAddCommGroup G]
    {P : Measure Ω} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C) {h : Ω → G} {f₁ : Ω → E₁} {f₂ : Ω → E₂} {f₃ : Ω → E₃}
    (hh_meas : AEStronglyMeasurable h P)
    (hf₁ : MemLp f₁ (3 * p) P) (hf₂ : MemLp f₂ (3 * p) P) (hf₃ : MemLp f₃ (3 * p) P)
    (hbd : ∀ ω, ‖h ω‖ ≤ C * ‖f₁ ω‖ * ‖f₂ ω‖ * ‖f₃ ω‖) :
    MemLp h p P ∧
      lpNorm h p P ≤ C * lpNorm f₁ (3 * p) P * lpNorm f₂ (3 * p) P * lpNorm f₃ (3 * p) P := by
  let q12 : ℝ≥0∞ := (3 * p) / 2
  have ht1 : ENNReal.HolderTriple (3 * p) (3 * p) q12 := by
    refine ⟨?_⟩
    change (3 * p)⁻¹ + (3 * p)⁻¹ = ((3 * p) / 2)⁻¹
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by simp [hp0]))
      (Or.inl (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp_top)), inv_inv, mul_comm _ (2 : ℝ≥0∞),
      two_mul]
  have ht2 : ENNReal.HolderTriple q12 (3 * p) p := by
    refine ⟨?_⟩
    change ((3 * p) / 2)⁻¹ + (3 * p)⁻¹ = p⁻¹
    rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by simp [hp0]))
      (Or.inl (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp_top)), inv_inv,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
    calc ((3 : ℝ≥0∞)⁻¹ * p⁻¹) * 2 + (3 : ℝ≥0∞)⁻¹ * p⁻¹
        = (2 + 1 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ * p⁻¹ := by ring
      _ = 3 * (3 : ℝ≥0∞)⁻¹ * p⁻¹ := by norm_num
      _ = p⁻¹ := by rw [ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
  let g12 : Ω → ℝ := fun ω ↦ ‖f₁ ω‖ * ‖f₂ ω‖
  have hg12_meas : AEStronglyMeasurable g12 P :=
    (hf₁.aestronglyMeasurable.norm).mul (hf₂.aestronglyMeasurable.norm)
  have hnorm12' : eLpNorm g12 q12 P ≤ eLpNorm f₁ (3 * p) P * eLpNorm f₂ (3 * p) P := by
    have hraw := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 3 * p) (q := 3 * p) (r := q12)
      (fun (x : E₁) (y : E₂) ↦ ‖x‖ * ‖y‖) (1 : ℝ≥0) (by fun_prop)
      hf₁.aestronglyMeasurable hf₂.aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
          NNReal.coe_one, one_mul]) (hpqr := ht1)
    simpa [g12] using hraw
  have hfin12 : eLpNorm f₁ (3 * p) P * eLpNorm f₂ (3 * p) P < ∞ := ENNReal.mul_lt_top hf₁ hf₂
  have hg12_mem : MemLp g12 q12 P := hnorm12'.trans_lt hfin12
  have hg12_bd : lpNorm g12 q12 P ≤ lpNorm f₁ (3 * p) P * lpNorm f₂ (3 * p) P := by
    have htr := ENNReal.toReal_mono hfin12.ne hnorm12'
    simpa [lpNorm, ENNReal.toReal_mul] using htr
  let Cnn : ℝ≥0 := C.toNNReal
  have hCnn : (Cnn : ℝ) = C := Real.coe_toNNReal C hC
  let b : ℝ → E₃ → ℝ := fun r z ↦ C * r * ‖z‖
  have he1 : eLpNorm h p P ≤ eLpNorm (fun ω ↦ b (g12 ω) (f₃ ω)) p P := by
    refine eLpNorm_mono_real hh_meas fun ω ↦ ?_
    simpa [b, g12, mul_assoc] using hbd ω
  have he2 : eLpNorm (fun ω ↦ b (g12 ω) (f₃ ω)) p P ≤
      (Cnn : ℝ≥0∞) * eLpNorm g12 q12 P * eLpNorm f₃ (3 * p) P := by
    refine eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm b Cnn (by fun_prop) hg12_meas
      hf₃.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hg12_nn : 0 ≤ g12 ω := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hb_nn : 0 ≤ b (g12 ω) (f₃ ω) := mul_nonneg (mul_nonneg hC hg12_nn) (norm_nonneg _)
    rw [Real.norm_of_nonneg hb_nn, Real.norm_of_nonneg hg12_nn, hCnn]
  have he := he1.trans he2
  have hfin : (Cnn : ℝ≥0∞) * eLpNorm g12 q12 P * eLpNorm f₃ (3 * p) P < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hg12_mem) hf₃
  refine ⟨he.trans_lt hfin, ?_⟩
  have htr := ENNReal.toReal_mono hfin.ne he
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, hCnn] at htr
  have htr' : lpNorm h p P ≤ C * lpNorm g12 q12 P * lpNorm f₃ (3 * p) P := by
    simpa only [lpNorm] using htr
  calc lpNorm h p P
      ≤ C * lpNorm g12 q12 P * lpNorm f₃ (3 * p) P := htr'
    _ ≤ C * (lpNorm f₁ (3 * p) P * lpNorm f₂ (3 * p) P) * lpNorm f₃ (3 * p) P := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg12_bd hC)
          ENNReal.toReal_nonneg
    _ = C * lpNorm f₁ (3 * p) P * lpNorm f₂ (3 * p) P * lpNorm f₃ (3 * p) P := by ring

/-- Minkowski's integral inequality for interval Bochner integrals:
`lpNorm (fun ω ↦ ∫ t in a..b, X t ω) p P ≤ ∫ t in a..b, lpNorm (X t) p P`. -/
theorem lpNorm_intervalIntegral_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [SFinite P] {a b : ℝ} (hab : a ≤ b) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {X : ℝ → Ω → E}
    (hX_meas : AEStronglyMeasurable (Function.uncurry X)
      ((volume.restrict (Set.Ioc a b)).prod P))
    (hX_mem : ∀ t ∈ Set.Ioc a b, MemLp (X t) p P)
    (hX_int : IntegrableOn (fun t ↦ lpNorm (X t) p P) (Set.Ioc a b) volume) :
    lpNorm (fun ω ↦ ∫ t in a..b, X t ω) p P ≤ ∫ t in a..b, lpNorm (X t) p P := by
  have hp0 : p ≠ 0 := by positivity
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  let μI : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hX_swap : AEStronglyMeasurable (fun z : Ω × ℝ ↦ X z.2 z.1) (P.prod μI) :=
    hX_meas.comp_quasiMeasurePreserving (Measure.measurePreserving_swap.quasiMeasurePreserving)
  have hmeas_int : AEStronglyMeasurable (fun ω ↦ ∫ t in a..b, X t ω) P := by
    simp_rw [intervalIntegral.integral_of_le hab]
    exact hX_swap.integral_prod_right'
  have hmink : eLpNorm (fun ω ↦ ∫ t in a..b, X t ω) p P ≤
      ∫⁻ t, (∫⁻ ω, ‖X t ω‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal) ∂μI := by
    rw [eLpNorm_eq_eLpNorm' hp0 hp_top hmeas_int, eLpNorm'_eq_lintegral_eNorm]
    have h1 : (∫⁻ ω, ‖∫ t in a..b, X t ω‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal) ≤
        (∫⁻ ω, (∫⁻ t, ‖X t ω‖ₑ ∂μI) ^ p.toReal ∂P) ^ (1 / p.toReal) := by
      refine ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ?_) (by positivity)
      refine ENNReal.rpow_le_rpow ?_ hp_pos.le
      rw [intervalIntegral.integral_of_le hab]
      exact eNorm_integral_le_lintegral_eNorm _
    refine h1.trans ?_
    exact TauCeti.lintegral_Lp_lintegral_le (f := fun ω t ↦ ‖X t ω‖ₑ)
      hX_swap.eNorm hp1
  have hrhs_eq : ∫⁻ t, (∫⁻ ω, ‖X t ω‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal) ∂μI =
      ENNReal.ofReal (∫ t in a..b, lpNorm (X t) p P) := by
    have hae : (fun t ↦ (∫⁻ ω, ‖X t ω‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal)) =ᵐ[μI]
        fun t ↦ ENNReal.ofReal (lpNorm (X t) p P) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hmem := hX_mem t ht
      rw [ofReal_lpNorm hmem, eLpNorm_eq_eLpNorm' hp0 hp_top hmem.aestronglyMeasurable,
        eLpNorm'_eq_lintegral_eNorm]
    rw [lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal hX_int (.of_forall fun _ ↦ lpNorm_nonneg),
      intervalIntegral.integral_of_le hab]
  rw [hrhs_eq] at hmink
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmink
  rw [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hab fun _ _ ↦ lpNorm_nonneg)] at htr
  simpa only [lpNorm] using htr

section DerivativeLpBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

/-- `L_p` lower and upper Hessian bounds (`eq:n2_f_x_v`) under `(A.1)`, `(A.2)`, and
`Differentiable ℝ (gradient f)`. -/
theorem lpNorm_hessian_bounds {m M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (hdiff2 : Differentiable ℝ (gradient f))
    {p : ℝ≥0∞} {x v : Ω → EuclideanSpace ℝ (Fin d)}
    (hh : AEStronglyMeasurable (fun ω ↦ hessian f (x ω) (v ω)) P)
    (hmem : MemLp v p P) :
    m * lpNorm v p P ≤ lpNorm (fun ω ↦ hessian f (x ω) (v ω)) p P ∧
      lpNorm (fun ω ↦ hessian f (x ω) (v ω)) p P ≤ M₁ * lpNorm v p P := by
  have hb := fun ω ↦ norm_hessian_apply_bounds ha1 ha2 hdiff2 (x ω) (v ω)
  let mnn : ℝ≥0 := m.toNNReal
  let Mnn : ℝ≥0 := M₁.toNNReal
  have hm_eq : (mnn : ℝ) = m := Real.coe_toNNReal m ha1.pos.le
  have hM_eq : (Mnn : ℝ) = M₁ := Real.coe_toNNReal M₁ ha2.nonneg
  have he1 : (mnn : ℝ≥0∞) * eLpNorm v p P ≤
      eLpNorm (fun ω ↦ hessian f (x ω) (v ω)) p P := by
    have hsm : eLpNorm (fun ω ↦ (mnn : ℝ) • v ω) p P = (mnn : ℝ≥0∞) * eLpNorm v p P := by
      have h0 := eLpNorm_const_smul (mnn : ℝ) v p P
      change eLpNorm (fun ω ↦ (mnn : ℝ) • v ω) p P = _ at h0
      simpa [ENNReal.ofReal_coe_nnreal] using h0
    rw [← hsm]
    refine eLpNorm_mono_ae (hmem.aestronglyMeasurable.const_smul (mnn : ℝ)) (.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg mnn), hm_eq]
    exact (hb ω).1
  have he2 : eLpNorm (fun ω ↦ hessian f (x ω) (v ω)) p P ≤ (Mnn : ℝ≥0∞) * eLpNorm v p P := by
    have hsm : eLpNorm (fun ω ↦ (Mnn : ℝ) • v ω) p P = (Mnn : ℝ≥0∞) * eLpNorm v p P := by
      have h0 := eLpNorm_const_smul (Mnn : ℝ) v p P
      change eLpNorm (fun ω ↦ (Mnn : ℝ) • v ω) p P = _ at h0
      simpa [ENNReal.ofReal_coe_nnreal] using h0
    rw [← hsm]
    refine eLpNorm_mono_ae hh (.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg Mnn), hM_eq]
    exact (hb ω).2
  have hfin2 : (Mnn : ℝ≥0∞) * eLpNorm v p P < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top hmem
  have hmem_h : MemLp (fun ω ↦ hessian f (x ω) (v ω)) p P := he2.trans_lt hfin2
  refine ⟨?_, ?_⟩
  · have htr := ENNReal.toReal_mono hmem_h.ne he1
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hm_eq] at htr
    simpa only [lpNorm] using htr
  · have htr := ENNReal.toReal_mono hfin2.ne he2
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hM_eq] at htr
    simpa only [lpNorm] using htr

/-- `L_p` Hessian difference in vector argument (`eq:n2_f_x_v1_v2`) under `(A.2)`. -/
theorem lpNorm_hessian_sub_right_le {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha2 : HasPotentialA2 M₁ f)
    {p : ℝ≥0∞} {x v₁ v₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hh : AEStronglyMeasurable (fun ω ↦ hessian f (x ω) (v₁ ω) - hessian f (x ω) (v₂ ω)) P)
    (hmem : MemLp (v₁ - v₂) p P) :
    lpNorm (fun ω ↦ hessian f (x ω) (v₁ ω) - hessian f (x ω) (v₂ ω)) p P ≤
      M₁ * lpNorm (v₁ - v₂) p P := by
  let Mnn : ℝ≥0 := M₁.toNNReal
  have hM_eq : (Mnn : ℝ) = M₁ := Real.coe_toNNReal M₁ ha2.nonneg
  have he : eLpNorm (fun ω ↦ hessian f (x ω) (v₁ ω) - hessian f (x ω) (v₂ ω)) p P ≤
      (Mnn : ℝ≥0∞) * eLpNorm (v₁ - v₂) p P := by
    have hsm : eLpNorm (fun ω ↦ (Mnn : ℝ) • (v₁ ω - v₂ ω)) p P =
        (Mnn : ℝ≥0∞) * eLpNorm (v₁ - v₂) p P := by
      have h0 := eLpNorm_const_smul (Mnn : ℝ) (v₁ - v₂) p P
      change eLpNorm (fun ω ↦ (Mnn : ℝ) • (v₁ ω - v₂ ω)) p P = _ at h0
      simpa [ENNReal.ofReal_coe_nnreal] using h0
    rw [← hsm]
    refine eLpNorm_mono_ae hh (.of_forall fun ω ↦ ?_)
    rw [← map_sub, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg Mnn), hM_eq]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ha2.norm_hessian_le (x ω)) (norm_nonneg _))
  have hfin : (Mnn : ℝ≥0∞) * eLpNorm (v₁ - v₂) p P < ∞ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top hmem
  have htr := ENNReal.toReal_mono hfin.ne he
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hM_eq] at htr
  simpa only [lpNorm] using htr

/-- `L_p` Hessian difference in base point (`eq:n2_f_x1_x2_v`) under `(A.3)`. -/
theorem lpNorm_hessian_sub_left_le {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) {p : ℝ≥0∞}
    {x₁ x₂ v : Ω → EuclideanSpace ℝ (Fin d)}
    (hh : AEStronglyMeasurable (fun ω ↦ hessian f (x₁ ω) (v ω) - hessian f (x₂ ω) (v ω)) P)
    (hx : MemLp (x₁ - x₂) (2 * p) P) (hv : MemLp v (2 * p) P) :
    lpNorm (fun ω ↦ hessian f (x₁ ω) (v ω) - hessian f (x₂ ω) (v ω)) p P ≤
      M₂ * lpNorm (x₁ - x₂) (2 * p) P * lpNorm v (2 * p) P :=
  (lpNorm_le_mul_lpNorm_two_mul ha3.nonneg hh hx hv fun ω ↦
    ha3.lipschitz (x₁ ω) (x₂ ω) (v ω)).2

/-- `L_p` third-derivative bilinear bound (`eq:n3_f_x_v1_v2`) under `(A.3)`. -/
theorem lpNorm_thirdDeriv_le {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) {p : ℝ≥0∞}
    {x v₁ v₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hh : AEStronglyMeasurable (fun ω ↦ thirdDeriv f (x ω) (v₁ ω) (v₂ ω)) P)
    (hv₁ : MemLp v₁ (2 * p) P) (hv₂ : MemLp v₂ (2 * p) P) :
    lpNorm (fun ω ↦ thirdDeriv f (x ω) (v₁ ω) (v₂ ω)) p P ≤
      M₂ * lpNorm v₁ (2 * p) P * lpNorm v₂ (2 * p) P :=
  (lpNorm_le_mul_lpNorm_two_mul ha3.nonneg hh hv₁ hv₂ fun ω ↦
    ha3.norm_thirdDeriv_apply_le (x ω) (v₁ ω) (v₂ ω)).2

/-- `L_p` third-derivative difference in second vector argument (`eq:n3_f_x_v1_v2_v3`) under
`(A.3)`. -/
theorem lpNorm_thirdDeriv_sub_right_le {M₂ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha3 : HasPotentialA3 M₂ f) {p : ℝ≥0∞}
    {x v₁ v₂ v₃ : Ω → EuclideanSpace ℝ (Fin d)}
    (hh : AEStronglyMeasurable
      (fun ω ↦ thirdDeriv f (x ω) (v₁ ω) (v₂ ω) - thirdDeriv f (x ω) (v₁ ω) (v₃ ω)) P)
    (hv₁ : MemLp v₁ (2 * p) P) (hv₂₃ : MemLp (v₂ - v₃) (2 * p) P) :
    lpNorm (fun ω ↦ thirdDeriv f (x ω) (v₁ ω) (v₂ ω) - thirdDeriv f (x ω) (v₁ ω) (v₃ ω)) p P ≤
      M₂ * lpNorm v₁ (2 * p) P * lpNorm (v₂ - v₃) (2 * p) P :=
  (lpNorm_le_mul_lpNorm_two_mul ha3.nonneg hh hv₁ hv₂₃ fun ω ↦ by
    rw [← map_sub]
    exact ha3.norm_thirdDeriv_apply_le (x ω) (v₁ ω) (v₂ ω - v₃ ω)).2

/-- `L_p` third-derivative difference in base point (`eq:n3_f_x1_x2_v1_v2`) under `(A.4)`. -/
theorem lpNorm_thirdDeriv_sub_left_le {M₃ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha4 : HasPotentialA4 M₃ f) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {x₁ x₂ v₁ v₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hh : AEStronglyMeasurable
      (fun ω ↦ thirdDeriv f (x₁ ω) (v₁ ω) (v₂ ω) - thirdDeriv f (x₂ ω) (v₁ ω) (v₂ ω)) P)
    (hx : MemLp (x₁ - x₂) (3 * p) P)
    (hv₁ : MemLp v₁ (3 * p) P) (hv₂ : MemLp v₂ (3 * p) P) :
    lpNorm
      (fun ω ↦ thirdDeriv f (x₁ ω) (v₁ ω) (v₂ ω) - thirdDeriv f (x₂ ω) (v₁ ω) (v₂ ω)) p P ≤
      M₃ * lpNorm (x₁ - x₂) (3 * p) P * lpNorm v₁ (3 * p) P * lpNorm v₂ (3 * p) P :=
  (lpNorm_le_mul_lpNorm_three_mul hp0 hp_top ha4.nonneg hh hx hv₁ hv₂ fun ω ↦
    ha4.lipschitz (x₁ ω) (x₂ ω) (v₁ ω) (v₂ ω)).2

end DerivativeLpBounds

end Papers.arxiv_2508_16485

end

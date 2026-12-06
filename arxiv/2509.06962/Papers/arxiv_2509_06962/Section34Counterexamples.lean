module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elvin Rada, "Fixed Point Theorems for Kannan and Chatterjea-type Mappings in Probabilistic Cone
Metric Spaces", arXiv:2509.06962, https://arxiv.org/abs/2509.06962v1.
Original paper copyright (c) 2025 Elvin Rada, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2509_06962.FixedPointTheorems

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Section 3.4 Non-Reducibility Counterexamples (`arXiv:2509.06962`)

This module establishes compiling counterexamples on canonical `Mathlib` and `PaperLib`
carriers for the Section 3.4 Non-Reducibility Example (`F_{u, v}(t)` on `EuclideanSpace ℝ (Fin 2)`)
of Elvin Rada, *"Fixed Point Theorems for Kannan and Chatterjea-type Mappings in Probabilistic Cone
Metric Spaces"* (`arXiv:2509.06962`):

- Defines `sec34DistFunWith δ` for arbitrary off-cone weights `δ` (specializing at `δ = 1 / 2` to
  `sec34DistFun`) and the piecewise linear rotation-average map `sec34Map`.
- Proves `sec34_no_delta_isProbConeMetric`, showing that for every `δ`, real normed space `E`,
  cone `P : Set E`, embedding `ι : ℝ → E`, and `T`, `sec34DistFunWith δ` fails both
  `IsProbConeMetric P ι` and `IsStdProbConeMetric`.
- Exhibits explicit vectors showing the `δ = 1 / 2` instance fails `F u u t = 1`, symmetry,
  `lim_{t→∞} F u v t = 1`, the Menger triangle inequality (`tNormMin` and `tNormProd`), and the
  probabilistic Kannan contraction condition for `sec34Map`.

## Main declarations

- `Papers.arxiv_2509_06962.stdNormalCdf`, `Papers.arxiv_2509_06962.sec34DistFunWith`,
  `Papers.arxiv_2509_06962.sec34DistFun`, `Papers.arxiv_2509_06962.sec34Map`.
- `Papers.arxiv_2509_06962.sec34_no_delta_isProbConeMetric`,
  `Papers.arxiv_2509_06962.sec34_self_ne_one`, `Papers.arxiv_2509_06962.sec34_not_symm`,
  `Papers.arxiv_2509_06962.sec34_not_tendsto_one`,
  `Papers.arxiv_2509_06962.sec34_triangle_fails_min_and_prod`,
  `Papers.arxiv_2509_06962.sec34_kannan_fails`.

## Source correspondence

- `arXiv:2509.06962` (main compiled TeX source):
  - Section 3.4, Non-Reducibility Example (lines 299–311):
    `Papers.arxiv_2509_06962.sec34_no_delta_isProbConeMetric`,
    `Papers.arxiv_2509_06962.sec34_self_ne_one`, `Papers.arxiv_2509_06962.sec34_not_symm`,
    `Papers.arxiv_2509_06962.sec34_not_tendsto_one`,
    `Papers.arxiv_2509_06962.sec34_triangle_fails_min_and_prod`,
    `Papers.arxiv_2509_06962.sec34_kannan_fails`.

## Formalization notes

See `README.md` for full mathematical exposition of each discrepancy.
-/

public section

namespace Papers.arxiv_2509_06962

open PaperLib.ConeMetric Filter MeasureTheory PaperLib.ProbabilisticMetric Real Set
open scoped ENNReal NNReal Topology

section Section34NonReducibility

/-- Standard normal cumulative distribution function `Φ(x) = P(N(0, 1) < x)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def stdNormalCdf (x : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).real (Set.Iio x)

/-- Parameterized piecewise formula from the non-reducibility example on `EuclideanSpace ℝ (Fin 2)`
with positive-quadrant cone `P = {v | 0 ≤ v 0 ∧ 0 ≤ v 1}` and arbitrary off-cone weight
`δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sec34DistFunWith
    (δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (u v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  if 0 ≤ (u - v) 0 ∧ 0 ≤ (u - v) 1 then stdNormalCdf (t - ‖u - v‖)
  else stdNormalCdf t * δ u v

/-- Specialization of `sec34DistFunWith` at the constant off-cone weight `δ u v = 1 / 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sec34DistFun :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
  sec34DistFunWith (fun _ _ ↦ 1 / 2)

/-- Linear map `T u = (u + (‖u‖ / ‖A u‖) • A u) / 2`, where `A` is counterclockwise rotation by
`π / 2`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def sec34Map (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let Au : EuclideanSpace ℝ (Fin 2) := !₂[-(u 1), u 0]
  (1 / 2 : ℝ) • (u + (‖u‖ / ‖Au‖) • Au)

private lemma stdNormalCdf_zero : stdNormalCdf 0 = 1 / 2 := by
  rw [stdNormalCdf, measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral _ one_ne_zero]
  have hint_pos :
      ∫ x in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x =
        ∫ x in Set.Iio (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (ProbabilityTheory.gaussianPDFReal 0 1)
    rw [neg_zero, ← setIntegral_congr_set Iio_ae_eq_Iic] at hcomp
    calc
      ∫ x in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x
          = ∫ x in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 (-x) := by
              refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
              simp [ProbabilityTheory.gaussianPDFReal]
      _ = ∫ x in Set.Iio (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x := hcomp
  have hfull : ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x = 1 := by
    have hl := ProbabilityTheory.lintegral_gaussianPDFReal_eq_one 0 one_ne_zero
    rw [← ofReal_integral_eq_lintegral_ofReal
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1)
      (ae_of_all _ (ProbabilityTheory.gaussianPDFReal_nonneg 0 1))] at hl
    exact ENNReal.ofReal_eq_one.mp hl
  have hadd : (∫ x in Set.Iio (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x) +
      (∫ x in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x) = 1 := by
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦
        lt_irrefl x ((Set.mem_Iio.mp hx1).trans (Set.mem_Ioi.mp hx2))
    have hunion : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) =ᵐ[volume] (Set.univ : Set ℝ) := by
      rw [ae_eq_univ]
      have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi 0)ᶜ = {(0 : ℝ)} := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          Set.mem_singleton_iff]
        exact not_or.trans ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) (not_lt.mp h1),
          fun hx ↦ hx ▸ ⟨lt_irrefl x, lt_irrefl x⟩⟩
      rw [hcompl]
      simp
    have h1 := setIntegral_union hdisj measurableSet_Ioi
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
    rw [← h1, setIntegral_congr_set hunion, setIntegral_univ, hfull]
  have hval : ∫ x in Set.Iio (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x = 1 / 2 := by
    linarith
  rw [hval]
  norm_num

private lemma stdNormalCdf_lt_one (x : ℝ) : stdNormalCdf x < 1 := by
  rw [stdNormalCdf, measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral _ one_ne_zero]
  have hl : ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x = 1 := by
    have hl' := ProbabilityTheory.lintegral_gaussianPDFReal_eq_one 0 one_ne_zero
    rw [← ofReal_integral_eq_lintegral_ofReal
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1)
      (ae_of_all _ (ProbabilityTheory.gaussianPDFReal_nonneg 0 1))] at hl'
    exact ENNReal.ofReal_eq_one.mp hl'
  have hcompl_pos :
      0 < ∫ y in (Set.Iio x)ᶜ, ProbabilityTheory.gaussianPDFReal 0 1 y := by
    rw [compl_Iio]
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun y ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y)
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn).mpr ?_
    have hsupp : Function.support (ProbabilityTheory.gaussianPDFReal 0 1) ∩ Set.Ici x =
        Set.Ici x := by
      ext y
      simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ici, and_iff_right_iff_imp]
      intro _
      exact (ProbabilityTheory.gaussianPDFReal_pos 0 1 y one_ne_zero).ne'
    rw [hsupp]
    simp
  have hadd := integral_add_compl (measurableSet_Iio : MeasurableSet (Set.Iio x))
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1)
  have hlt1 : ∫ y in Set.Iio x, ProbabilityTheory.gaussianPDFReal 0 1 y < 1 := by linarith
  have hnonneg : 0 ≤ ∫ y in Set.Iio x, ProbabilityTheory.gaussianPDFReal 0 1 y :=
    setIntegral_nonneg measurableSet_Iio fun y _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y
  rw [ENNReal.toReal_ofReal hnonneg]
  exact hlt1

private lemma stdNormalCdf_mono : Monotone stdNormalCdf := fun x y hxy ↦ by
  rw [stdNormalCdf, stdNormalCdf]
  exact measureReal_mono (Set.Iio_subset_Iio hxy)

private lemma stdNormalCdf_tendsto_atTop : Tendsto stdNormalCdf atTop (𝓝 1) := by
  have hUnion : (⋃ n : ℕ, Set.Iio (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_univ, iff_true]
    exact exists_nat_gt x
  have hmono : Monotone (fun n : ℕ ↦ Set.Iio (n : ℝ)) := fun m n hmn ↦
    Set.Iio_subset_Iio (by exact_mod_cast hmn)
  have hlim := tendsto_measure_iUnion_atTop (μ := ProbabilityTheory.gaussianReal 0 1) hmono
  rw [hUnion, measure_univ] at hlim
  have hreal : Tendsto (fun n : ℕ ↦ stdNormalCdf (n : ℝ)) atTop (𝓝 1) := by
    have hto :
        Tendsto (fun n : ℕ ↦ ((ProbabilityTheory.gaussianReal 0 1) (Set.Iio (n : ℝ))).toReal)
          atTop (𝓝 1) := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim
    simpa only [stdNormalCdf, measureReal_def, ENNReal.toReal_one] using hto
  rw [Metric.tendsto_atTop] at hreal ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hreal ε hε
  refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
  have hmono_t : stdNormalCdf (N : ℝ) ≤ stdNormalCdf t := stdNormalCdf_mono ht
  have hle1 : stdNormalCdf t ≤ 1 := (stdNormalCdf_lt_one t).le
  have hN1 := hN N le_rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (stdNormalCdf_lt_one (N : ℝ)).le), neg_sub]
    at hN1
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
  linarith

private lemma stdNormalCdf_neg_three_lt_sixteenth : stdNormalCdf (-3) < 1 / 16 := by
  rw [stdNormalCdf, measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral _ one_ne_zero]
  have hnonneg : 0 ≤ ∫ x in Set.Iio (-3 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x :=
    setIntegral_nonneg measurableSet_Iio fun y _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 y
  rw [ENNReal.toReal_ofReal hnonneg]
  have hle : ∫ x in Set.Iio (-3 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 x ≤
      ∫ x in Set.Iio (-3 : ℝ), (-x / 3) * ProbabilityTheory.gaussianPDFReal 0 1 x := by
    refine setIntegral_mono_on (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn ?_
      measurableSet_Iio fun x hx ↦ ?_
    · refine Integrable.integrableOn ?_
      have hi := (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (-(1 / (3 * √(2 * π * 1))))
      refine hi.congr (ae_of_all _ fun y ↦ ?_)
      simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      ring_nf
    · have hge : 1 ≤ -x / 3 := by linarith [Set.mem_Iio.mp hx]
      exact le_mul_of_one_le_left (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x) hge
  have hbound :
      ∫ x in Set.Iio (-3 : ℝ), (-x / 3) * ProbabilityTheory.gaussianPDFReal 0 1 x =
        (3 * √(2 * π))⁻¹ * Real.exp (-9 / 2) := by
    have hcomp := integral_comp_neg_Ioi (3 : ℝ)
      (fun x ↦ (-x / 3) * ProbabilityTheory.gaussianPDFReal 0 1 x)
    rw [← setIntegral_congr_set Iio_ae_eq_Iic] at hcomp
    have hsym : ∫ x in Set.Iio (-3 : ℝ), (-x / 3) * ProbabilityTheory.gaussianPDFReal 0 1 x =
        ∫ x in Set.Ioi (3 : ℝ), (x / 3) * ProbabilityTheory.gaussianPDFReal 0 1 x := by
      rw [← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp [ProbabilityTheory.gaussianPDFReal]
    rw [hsym]
    have hderiv : ∀ x : ℝ, HasDerivAt
        (fun y : ℝ ↦ -(3 * √(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2))
        ((x / 3) * ProbabilityTheory.gaussianPDFReal 0 1 x) x := fun x ↦ by
      have hd := ((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))).exp.const_mul
        (-(3 * √(2 * π))⁻¹)
      convert hd using 1
      · ext y; ring_nf
      · simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
        ring_nf
    have hlim : Tendsto (fun y : ℝ ↦ -(3 * √(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2))
        atTop (𝓝 0) := by
      have hneg : (fun y : ℝ ↦ -(3 * √(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2)) =
          fun y : ℝ ↦ -(3 * √(2 * π))⁻¹ * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
        ext y; ring_nf
      rw [hneg]
      simpa using (tendsto_const_nhds (x := -(3 * √(2 * π))⁻¹)).mul
        (Real.tendsto_exp_atBot.comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg
            (by norm_num : (-(1 / 2 : ℝ)) < 0)))
    have hint_pos : IntegrableOn
        (fun x ↦ (x / 3) * ProbabilityTheory.gaussianPDFReal 0 1 x) (Set.Ioi 3) := by
      refine Integrable.integrableOn ?_
      have hi := (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        ((1 / (3 * √(2 * π))))
      refine hi.congr (ae_of_all _ fun y ↦ ?_)
      simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      ring_nf
    have hIoi := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x) hint_pos hlim
    rw [hIoi]
    ring_nf
  have hsqrt : 2 ≤ √(2 * π) := by
    have h4 : (4 : ℝ) ≤ 2 * π := by have := Real.two_le_pi; linarith
    have hsq := Real.sqrt_le_sqrt h4
    rwa [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (x := (2 : ℝ)) (by norm_num)] at hsq
  have hexp : Real.exp (-9 / 2 : ℝ) < 1 / 16 := by
    have hexp4 : Real.exp (-4 : ℝ) < 1 / 16 := by
      have hpow : (Real.exp (-1 : ℝ)) ^ 4 < (1 / 2 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ Real.exp_neg_one_lt_half (Real.exp_pos _).le (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢; exact hpow
    exact (Real.exp_le_exp.mpr (by norm_num : (-9 / 2 : ℝ) ≤ -4)).trans_lt hexp4
  have hnum : (3 * √(2 * π))⁻¹ * Real.exp (-9 / 2) < 1 / 16 := by
    have hinv : (3 * √(2 * π))⁻¹ ≤ 1 / 6 := by
      rw [show (1 / 6 : ℝ) = (6 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith)
    nlinarith [Real.exp_pos (-9 / 2 : ℝ)]
  exact (hle.trans_eq hbound).trans_lt hnum

/-- General refutation for the non-reducibility example: for every off-cone weighting function
`δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ`, every real normed space `E`, cone
`P : Set E`, embedding `ι : ℝ → E`, and `T : ℝ → ℝ → ℝ`, `sec34DistFunWith δ` fails both
`IsProbConeMetric P ι` and `IsStdProbConeMetric` (via `hF.isMengerSpace.eq_iff` at `u = v = 0`
and `t = 1`, since `sec34DistFunWith δ 0 0 1 = stdNormalCdf 1 < 1`). -/
theorem sec34_no_delta_isProbConeMetric
    (δ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (ι : ℝ → E) (T : ℝ → ℝ → ℝ) :
    ¬ IsProbConeMetric P ι (sec34DistFunWith δ) T ∧
      ¬ IsStdProbConeMetric (sec34DistFunWith δ) T := by
  have h00 : sec34DistFunWith δ 0 0 1 < 1 := by
    rw [sec34DistFunWith]
    have h0 : 0 ≤ ((0 : EuclideanSpace ℝ (Fin 2)) - 0) 0 ∧
        0 ≤ ((0 : EuclideanSpace ℝ (Fin 2)) - 0) 1 := by simp
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, sub_self, norm_zero, sub_zero]
    exact stdNormalCdf_lt_one 1
  refine ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · have h1 := (hF.isMengerSpace.eq_iff 0 0).mpr rfl 1 zero_lt_one; linarith
  · have h1 := (hF.isMengerSpace.eq_iff 0 0).mpr rfl 1 zero_lt_one; linarith

/-- Diagonal axiom failure: `F_{u, u}(t) < 1` for every `t : ℝ`. -/
theorem sec34_self_ne_one (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    sec34DistFun u u t < 1 := by
  rw [sec34DistFun, sec34DistFunWith]
  have h0 : 0 ≤ (u - u) 0 ∧ 0 ≤ (u - u) 1 := by simp
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, sub_self, norm_zero, sub_zero]
  exact stdNormalCdf_lt_one t

/-- Symmetry failure: `sec34DistFun u v 1 ≠ sec34DistFun v u 1` for `u = (1, 0)` and
`v = (0, 0)`. -/
theorem sec34_not_symm :
    let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    sec34DistFun u v 1 ≠ sec34DistFun v u 1 := by
  intro u v
  simp only [sec34DistFun, sec34DistFunWith]
  have huv : 0 ≤ (u - v) 0 ∧ 0 ≤ (u - v) 1 := by norm_num [u, v]
  have hvu : ¬ (0 ≤ (v - u) 0 ∧ 0 ≤ (v - u) 1) := by norm_num [u, v]
  have hnorm : ‖u - v‖ = 1 := by rw [EuclideanSpace.norm_eq]; norm_num [u, v]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd huv h, ite_eq_right_iff.mpr fun h ↦ absurd h hvu,
    hnorm, sub_self, stdNormalCdf_zero]
  intro heq; have h1 := stdNormalCdf_lt_one 1; linarith

/-- Upper-limit failure: off-cone pairs satisfy `lim_{t → ∞} F_{u, v}(t) = 1 / 2 ≠ 1`. -/
theorem sec34_not_tendsto_one :
    let u : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    Tendsto (sec34DistFun u v) atTop (𝓝 (1 / 2 : ℝ)) ∧
      ¬ Tendsto (sec34DistFun u v) atTop (𝓝 1) := by
  intro u v
  have hvu : ¬ (0 ≤ (u - v) 0 ∧ 0 ≤ (u - v) 1) := by norm_num [u, v]
  have heq : sec34DistFun u v = fun t ↦ stdNormalCdf t * (1 / 2) := by
    ext t; rw [sec34DistFun, sec34DistFunWith, ite_eq_right_iff.mpr fun h ↦ absurd h hvu]
  have hlim : Tendsto (sec34DistFun u v) atTop (𝓝 (1 / 2 : ℝ)) := by
    rw [heq]; simpa using stdNormalCdf_tendsto_atTop.mul tendsto_const_nhds
  refine ⟨hlim, fun h1 ↦ ?_⟩
  have heq1 := tendsto_nhds_unique hlim h1; norm_num at heq1

/-- Menger triangle inequality failure under both `tNormProd` and `tNormMin` at `u = (5, 0)`,
`w = (-1, 1)`, `v = (0, 0)` and `t = s = 1`. -/
theorem sec34_triangle_fails_min_and_prod :
    let u : EuclideanSpace ℝ (Fin 2) := !₂[5, 0]
    let w : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]
    let v : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    sec34DistFun u v (1 + 1) < tNormProd (sec34DistFun u w 1) (sec34DistFun w v 1) ∧
      sec34DistFun u v (1 + 1) < tNormMin (sec34DistFun u w 1) (sec34DistFun w v 1) := by
  intro u w v
  have huv_pos : 0 ≤ (u - v) 0 ∧ 0 ≤ (u - v) 1 := by norm_num [u, v]
  have huw_neg : ¬ (0 ≤ (u - w) 0 ∧ 0 ≤ (u - w) 1) := by norm_num [u, w]
  have hwv_neg : ¬ (0 ≤ (w - v) 0 ∧ 0 ≤ (w - v) 1) := by norm_num [w, v]
  have hnorm_uv : ‖u - v‖ = 5 := by
    rw [EuclideanSpace.norm_eq]; norm_num [u, v]
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have huv_eq : sec34DistFun u v (1 + 1) = stdNormalCdf (-3) := by
    rw [sec34DistFun, sec34DistFunWith, ite_eq_left_iff.mpr fun h ↦ absurd huv_pos h, hnorm_uv]
    norm_num
  have huw_eq : sec34DistFun u w 1 = stdNormalCdf 1 * (1 / 2) := by
    rw [sec34DistFun, sec34DistFunWith, ite_eq_right_iff.mpr fun h ↦ absurd h huw_neg]
  have hwv_eq : sec34DistFun w v 1 = stdNormalCdf 1 * (1 / 2) := by
    rw [sec34DistFun, sec34DistFunWith, ite_eq_right_iff.mpr fun h ↦ absurd h hwv_neg]
  have hcdf1 : 1 / 2 ≤ stdNormalCdf 1 := by
    rw [← stdNormalCdf_zero]; exact stdNormalCdf_mono zero_le_one
  have hprod : sec34DistFun u v (1 + 1) < tNormProd (sec34DistFun u w 1) (sec34DistFun w v 1) := by
    rw [tNormProd_apply, huv_eq, huw_eq, hwv_eq]
    have hlt := stdNormalCdf_neg_three_lt_sixteenth; nlinarith
  have hmin : sec34DistFun u v (1 + 1) < tNormMin (sec34DistFun u w 1) (sec34DistFun w v 1) := by
    rw [tNormMin_apply, huv_eq, huw_eq, hwv_eq, min_self]
    have hlt := stdNormalCdf_neg_three_lt_sixteenth; linarith
  exact ⟨hprod, hmin⟩

/-- Probabilistic Kannan contraction failure: `sec34Map` fails
`IsProbKannanContraction sec34DistFun α sec34Map` for every `α : ℝ`, witnessed at `u = (10, 0)`
and `v = (-10, 0)` with `t = 1`. -/
theorem sec34_kannan_fails :
    ∀ α : ℝ, ¬ IsProbKannanContraction sec34DistFun α sec34Map := by
  intro α ⟨hα0, hα1, hkan⟩
  let u : EuclideanSpace ℝ (Fin 2) := !₂[10, 0]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[-10, 0]
  have h := hkan u v 1 zero_lt_one
  have hnorm10 : ∀ w : EuclideanSpace ℝ (Fin 2), w 0 ^ 2 + w 1 ^ 2 = 100 → ‖w‖ = 10 := by
    intro w hw
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, hw, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hTu : sec34Map u = !₂[5, 5] := by
    have hAu : (!₂[-(u 1), u 0] : EuclideanSpace ℝ (Fin 2)) = !₂[0, 10] := by
      ext i; fin_cases i <;> simp [u]
    ext i
    rw [sec34Map]; dsimp only
    rw [hnorm10 u (by norm_num [u]), hnorm10 _ (by rw [hAu]; norm_num), hAu]
    fin_cases i <;> simp [u] <;> ring_nf
  have hTv : sec34Map v = !₂[-5, -5] := by
    have hAv : (!₂[-(v 1), v 0] : EuclideanSpace ℝ (Fin 2)) = !₂[0, -10] := by
      ext i; fin_cases i <;> simp [v]
    ext i
    rw [sec34Map]; dsimp only
    rw [hnorm10 v (by norm_num [v]), hnorm10 _ (by rw [hAv]; norm_num), hAv]
    fin_cases i <;> simp [v] <;> ring_nf
  have huTu_neg : ¬ (0 ≤ (u - sec34Map u) 0 ∧ 0 ≤ (u - sec34Map u) 1) := by rw [hTu]; norm_num [u]
  have hvTv_neg : ¬ (0 ≤ (v - sec34Map v) 0 ∧ 0 ≤ (v - sec34Map v) 1) := by rw [hTv]; norm_num [v]
  have hTuTv_cone : 0 ≤ (sec34Map u - sec34Map v) 0 ∧ 0 ≤ (sec34Map u - sec34Map v) 1 := by
    rw [hTu, hTv]; norm_num
  have hnorm_diff : ‖sec34Map u - sec34Map v‖ = 10 * √2 := by
    rw [hTu, hTv, EuclideanSpace.norm_eq]
    norm_num
    rw [show (200 : ℝ) = 10 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h1_lt : (1 : ℝ) < 1 / (2 * α) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hcdf_ge : 1 / 4 ≤ sec34DistFun u (sec34Map u) (1 / (2 * α)) ∧
      1 / 4 ≤ sec34DistFun v (sec34Map v) (1 / (2 * α)) := by
    have h12 : 1 / 2 ≤ stdNormalCdf (1 / (2 * α)) := by
      rw [← stdNormalCdf_zero]
      exact stdNormalCdf_mono (by positivity)
    simp only [sec34DistFun, sec34DistFunWith]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h huTu_neg,
      ite_eq_right_iff.mpr fun h ↦ absurd h hvTv_neg]
    exact ⟨by linarith, by linarith⟩
  have hmin_ge : 1 / 4 ≤ min (sec34DistFun u (sec34Map u) (1 / (2 * α)))
      (sec34DistFun v (sec34Map v) (1 / (2 * α))) := le_min hcdf_ge.1 hcdf_ge.2
  have hTuTv_lt : sec34DistFun (sec34Map u) (sec34Map v) 1 < 1 / 4 := by
    rw [sec34DistFun, sec34DistFunWith, ite_eq_left_iff.mpr fun h ↦ absurd hTuTv_cone h, hnorm_diff]
    have hle_neg3 : 1 - 10 * √2 ≤ -3 := by
      have hrt2 : (1 : ℝ) < √2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      nlinarith
    exact ((stdNormalCdf_mono hle_neg3).trans_lt stdNormalCdf_neg_three_lt_sixteenth).trans
      (by norm_num)
  linarith

end Section34NonReducibility

end Papers.arxiv_2509_06962

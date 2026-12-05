module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Erraoui and José Luís da Silva,
"Identification of the residual term in multiplicative self-decomposition using Fox H-functions",
arXiv:2507.23467 (v2), https://arxiv.org/abs/2507.23467. Original paper copyright (c) 2025-2026
Mohamed Erraoui and José Luís da Silva, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2507_23467.Defs
public import Papers.arxiv_2507_23467.Mainardi
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.Density

/-!
# Multiplicative Self-Decomposition and Characterization of the Exponential Distribution

Formalizes the exponential self-decomposition and characterization results in Section 2
(`\label{sec:decomp-exp}`) of Erraoui and da Silva (`arXiv:2507.23467v2`) under standard Lean
axioms, building on `Papers.«arxiv-2507.23467».Mainardi`:

1. **Weibull power pushforward and multiplicative self-decomposition (`thm:self-decomp-exp`)**:
   identification of $Y_0^\beta$ with `TauCeti.Probability.weibullMeasure β⁻¹ 1`
   (`rpowPDFReal_exponentialPDFReal_one_eq_weibullPDFReal`,
   `map_rpow_expMeasure_one_eq_weibullMeasure`), Mellin transform `mellin_weibullPDFReal_inv_one`
   and `mellin_rpowPDFReal_exponentialPDFReal_one`, measure-level decomposition
   `expMeasure_selfDecomp_step` and `expMeasure_selfDecomp_step_weibull`, random-variable
   decomposition `identDistrib_exp_rpow_mul_mainardi`,
   and `isMulSelfDecomposableLaw_expMeasure_one`.
2. **Section 2 Remark Laplace–Mittag-Leffler integral (`\eqref{eq:LT-Mbeta}` Remark)**:
   - `integral_exp_neg_mul_mittagLeffler_rpow` ($0 < \beta < 1$, $0 \le t$);
   - Sharp repair `integral_exp_neg_mul_mittagLeffler_rpow_of_pos_le_one` ($0 < \beta \le 1$,
     $0 \le t$)
     and `integral_exp_neg_mul_mittagLeffler_zero_of_lt_one` ($\beta = 0$, $0 \le t < 1$);
   - Series-divergence erratum `not_summable_mittagLeffler_zero_of_one_le` and concrete `t = 1`
     witness `not_summable_mittagLeffler_zero_at_one` showing that for $\beta = 0$ and $t \ge 1$
     the defining Mittag-Leffler series in `\eqref{eq:LT-Mbeta}` diverges.
3. **Characterization of the exponential distribution (`prop:characterization-exp`) and joint
   non-vacuity**: `withDensity_eq_expMeasure_one_of_selfDecomp`,
   `hasLaw_expMeasure_one_of_selfDecomp`, `identDistrib_expMeasure_one_of_selfDecomp`, and the
   unconditional joint non-vacuity witness `nonvacuity_hasLaw_expMeasure_one_of_selfDecomp`.

## Source correspondence

* Section 2 Theorem `thm:self-decomp-exp` (`\eqref{exp-decomp}`) and Weibull identification:
  `rpowPDFReal_exponentialPDFReal_one_eq_weibullPDFReal`,
  `map_rpow_expMeasure_one_eq_weibullMeasure`, `mellin_weibullPDFReal_inv_one`,
  `mellin_rpowPDFReal_exponentialPDFReal_one`, `expMeasure_selfDecomp_step`,
  `expMeasure_selfDecomp_step_weibull`, `identDistrib_exp_rpow_mul_mainardi`,
  `isMulSelfDecomposableLaw_expMeasure_one`.
* Section 2 Remark on $\int_0^\infty \mathrm{e}^{-x} E_\beta(-x^\beta t)\,\mathrm{d}x =
  (1 + t)^{-1}$:
  `integral_exp_neg_mul_mittagLeffler_rpow`,
  `integral_exp_neg_mul_mittagLeffler_rpow_of_pos_le_one`,
  `integral_exp_neg_mul_mittagLeffler_zero_of_lt_one`,
  `not_summable_mittagLeffler_zero_of_one_le`,
  `not_summable_mittagLeffler_zero_at_one`.
* Section 2 Assumption `(H)` (`\label{assumptionH}`) and Proposition `prop:characterization-exp`:
  `withDensity_eq_expMeasure_one_of_selfDecomp`, `hasLaw_expMeasure_one_of_selfDecomp`,
  `identDistrib_expMeasure_one_of_selfDecomp`, `nonvacuity_hasLaw_expMeasure_one_of_selfDecomp`.

-/

public section

noncomputable section

open Filter MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal Nat Topology

namespace Papers.arxiv_2507_23467

/-! ### 1. Weibull Power Pushforward and Self-Decomposition (`thm:self-decomp-exp`) -/

private def expOnePDFPos (x : ℝ) : ℝ := if 0 < x then exponentialPDFReal 1 x else 0

private lemma expOnePDFPos_of_pos {x : ℝ} (hx : 0 < x) : expOnePDFPos x = Real.exp (-x) := by
  simp [expOnePDFPos, hx, exponentialPDFReal, gammaPDFReal, hx.le]

private lemma expOnePDFPos_of_nonpos {x : ℝ} (hx : x ≤ 0) : expOnePDFPos x = 0 := by
  simp [expOnePDFPos, not_lt.mpr hx]

private lemma expOnePDFPos_nonneg (x : ℝ) : 0 ≤ expOnePDFPos x := by
  rw [expOnePDFPos]; split_ifs with hx
  · exact exponentialPDFReal_nonneg zero_lt_one x
  · exact le_rfl

private lemma measurable_expOnePDFPos : Measurable expOnePDFPos := by
  have heq : expOnePDFPos = (Ioi (0 : ℝ)).indicator (exponentialPDFReal 1) := by
    ext x; by_cases hx : 0 < x <;> simp [expOnePDFPos, hx]
  rw [heq]; exact (measurable_exponentialPDFReal 1).indicator measurableSet_Ioi

private lemma expOnePDFPos_ae_eq_exponentialPDFReal :
    expOnePDFPos =ᵐ[volume] exponentialPDFReal 1 := by
  have hdiff : {x : ℝ | expOnePDFPos x ≠ exponentialPDFReal 1 x} ⊆ {0} := by
    intro x hx; simp only [mem_ofPred_eq, ne_eq] at hx
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact False.elim (hx (by simp [expOnePDFPos, exponentialPDFReal, gammaPDFReal, hlt.not_ge]))
    · exact mem_singleton 0
    · exact False.elim (hx (by simp [expOnePDFPos, hgt]))
  rw [EventuallyEq, ae_iff]
  exact measure_mono_null hdiff (measure_singleton 0)

private lemma expMeasure_one_eq_withDensity :
    expMeasure 1 = volume.withDensity (fun x ↦ ENNReal.ofReal (exponentialPDFReal 1 x)) := rfl

private lemma expMeasure_one_eq_withDensity_pos :
    expMeasure 1 = volume.withDensity (fun x ↦ ENNReal.ofReal (expOnePDFPos x)) := by
  rw [expMeasure_one_eq_withDensity]
  exact withDensity_congr_ae
    (expOnePDFPos_ae_eq_exponentialPDFReal.symm.mono fun x hx ↦ congrArg ENNReal.ofReal hx)

private lemma mellin_expOnePDFPos {z : ℂ} (hz : 0 < z.re) :
    mellin (fun x : ℝ ↦ (expOnePDFPos x : ℂ)) z = Complex.Gamma z := by
  have hcongr : mellin (fun x : ℝ ↦ (expOnePDFPos x : ℂ)) z =
      mellin (fun x : ℝ ↦ (exponentialPDFReal 1 x : ℂ)) z :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      have hx0 : 0 < x := hx
      simp [expOnePDFPos, hx0]
  rw [hcongr, mellin_exponentialPDFReal_one hz]

private lemma isMellinStripIntegrable_expOnePDFPos (b : ℝ) :
    IsMellinStripIntegrable 0 b expOnePDFPos := by
  rw [isMellinStripIntegrable_iff_mellinConvergent]; intro z haz _
  refine ((hasMellin_exponentialPDFReal_one haz).1).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := hx; simp [expOnePDFPos, hx0]

/-- Identification of the positive-power pushforward density `rpowPDFReal β (exponentialPDFReal 1)`
with the canonical Weibull density `TauCeti.Probability.weibullPDFReal β⁻¹ 1` for `0 < β`
(Section 2, `thm:self-decomp-exp` proof). -/
theorem rpowPDFReal_exponentialPDFReal_one_eq_weibullPDFReal {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    rpowPDFReal β (exponentialPDFReal 1) x = TauCeti.Probability.weibullPDFReal β⁻¹ 1 x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [rpowPDFReal_of_nonpos hx, TauCeti.Probability.weibullPDFReal_of_nonpos hx]
  · have hβ_inv : 0 < β⁻¹ := inv_pos.mpr hβ
    have hx_pow : 0 < x ^ β⁻¹ := Real.rpow_pos_of_pos hx _
    rw [rpowPDFReal_of_pos hβ hx,
      TauCeti.Probability.weibullPDFReal_of_pos hβ_inv zero_lt_one hx]
    simp [exponentialPDFReal, gammaPDFReal, hx_pow.le]

/-- Pushing `expMeasure 1` forward along `x ↦ x ^ β` (`0 < β`) yields
`TauCeti.Probability.weibullMeasure β⁻¹ 1` (Section 2, `thm:self-decomp-exp` proof). -/
theorem map_rpow_expMeasure_one_eq_weibullMeasure {β : ℝ} (hβ : 0 < β) :
    (expMeasure 1).map (fun x : ℝ ↦ x ^ β) = TauCeti.Probability.weibullMeasure β⁻¹ 1 := by
  rw [expMeasure_one_eq_withDensity_pos,
    map_rpow_withDensity_eq_withDensity_rpowPDFReal hβ (fun _ hx ↦ expOnePDFPos_of_nonpos hx),
    TauCeti.Probability.weibullMeasure_def]
  refine withDensity_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp only [not_not, ofPred_eq_eq_singleton]; exact measure_singleton (0 : ℝ)
  filter_upwards [hne] with x hx
  rw [TauCeti.Probability.weibullPDF_eq_ofReal]
  congr 1
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [rpowPDFReal_of_nonpos hlt.le, TauCeti.Probability.weibullPDFReal_of_nonpos hlt.le]
  · rw [rpowPDFReal_of_pos hβ hgt, ← rpowPDFReal_exponentialPDFReal_one_eq_weibullPDFReal hβ,
      rpowPDFReal_of_pos hβ hgt]
    have hx_pow : 0 < x ^ β⁻¹ := Real.rpow_pos_of_pos hgt _
    rw [expOnePDFPos_of_pos hx_pow]
    simp [exponentialPDFReal, gammaPDFReal, hx_pow.le]

/-- Mellin transform of `rpowPDFReal β (exponentialPDFReal 1)` for `0 < β` and `0 < z.re` (or
`0 < (β * (z - 1) + 1).re`): `Complex.Gamma ((β : ℂ) * (z - 1) + 1)`. -/
theorem mellin_rpowPDFReal_exponentialPDFReal_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {z : ℂ}
    (hz : 0 < z.re) :
    mellin (fun x : ℝ ↦ (rpowPDFReal β (exponentialPDFReal 1) x : ℂ)) z =
      Complex.Gamma ((β : ℂ) * (z - 1) + 1) := by
  have hw_re : 0 < ((β : ℂ) * (z - 1) + 1).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have h1β : 0 < 1 - β := sub_pos.mpr hβ1
    nlinarith
  rw [mellin_ofReal_rpowPDFReal hβ0, mellin_exponentialPDFReal_one hw_re]

/-- Mellin transform of `TauCeti.Probability.weibullPDFReal β⁻¹ 1` for `0 < β < 1` and
`0 < z.re`: `Complex.Gamma ((β : ℂ) * (z - 1) + 1)`. -/
theorem mellin_weibullPDFReal_inv_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {z : ℂ}
    (hz : 0 < z.re) :
    mellin (fun x : ℝ ↦ (TauCeti.Probability.weibullPDFReal β⁻¹ 1 x : ℂ)) z =
      Complex.Gamma ((β : ℂ) * (z - 1) + 1) := by
  have hcongr : mellin (fun x : ℝ ↦ (TauCeti.Probability.weibullPDFReal β⁻¹ 1 x : ℂ)) z =
      mellin (fun x : ℝ ↦ (rpowPDFReal β (exponentialPDFReal 1) x : ℂ)) z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    dsimp only
    rw [rpowPDFReal_exponentialPDFReal_one_eq_weibullPDFReal hβ0 x]
  rw [hcongr, mellin_rpowPDFReal_exponentialPDFReal_one hβ0 hβ1 hz]

/-- **Theorem `thm:self-decomp-exp` (measure level, `\eqref{exp-decomp}`)**: for `0 < β < 1`,
`expMeasure 1 = ((expMeasure 1).map (fun x : ℝ ↦ x ^ β)) ∗ₘ mainardiMeasure β`. -/
theorem expMeasure_selfDecomp_step {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    expMeasure 1 = ((expMeasure 1).map (fun x : ℝ ↦ x ^ β)) ∗ₘ mainardiMeasure β := by
  rw [expMeasure_one_eq_withDensity_pos, mainardiMeasure_def]
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  refine (withDensity_eq_map_rpow_mconv_iff_mellin_eq_div (a := 0) (b := 2) zero_lt_one one_lt_two
    ⟨hβ0, hβ1⟩ measurable_expOnePDFPos expOnePDFPos_nonneg (fun _ hx ↦ expOnePDFPos_of_nonpos hx)
    (isMellinStripIntegrable_expOnePDFPos 2)
    (fun z haz _ ↦ by
      have hw : 0 < ((β : ℂ) * (z - 1) + 1).re := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.sub_re,
          Complex.one_re, Complex.ofReal_im, zero_mul, sub_zero]
        nlinarith
      rw [Function.comp_def, mellin_expOnePDFPos hw]
      exact Complex.Gamma_ne_zero_of_re_pos hw)
    (measurable_mainardiPDFReal β) (mainardiPDFReal_nonneg hβ0.le hβ1)
    (fun _ hx ↦ mainardiPDFReal_of_nonpos β hx)
    (isMellinStripIntegrable_mainardiPDFReal hβ0 hβ1 2)).mpr fun z haz _ ↦ ?_
  have hw : 0 < ((β : ℂ) * (z - 1) + 1).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.one_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  simp only [Function.comp_def]
  rw [mellin_mainardiPDFReal hβ0 hβ1 haz, mellin_expOnePDFPos haz, mellin_expOnePDFPos hw]

/-- **Theorem `thm:self-decomp-exp` (canonical Weibull residual decomposition)**: for
`0 < β < 1`, `expMeasure 1 = TauCeti.Probability.weibullMeasure β⁻¹ 1 ∗ₘ mainardiMeasure β`. -/
theorem expMeasure_selfDecomp_step_weibull {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    expMeasure 1 = TauCeti.Probability.weibullMeasure β⁻¹ 1 ∗ₘ mainardiMeasure β := by
  rw [← map_rpow_expMeasure_one_eq_weibullMeasure hβ0]
  exact expMeasure_selfDecomp_step hβ0 hβ1

/-- **Theorem `thm:self-decomp-exp` (random-variable level, `\eqref{exp-decomp}`)**: for any
probability space `(Ω, P)`, `0 < β < 1`, and independent `Y₀, Yβ : Ω → ℝ` with
`HasLaw Y₀ (expMeasure 1) P` and `HasLaw Yβ (mainardiMeasure β) P`,
`IdentDistrib Y₀ (fun ω ↦ Y₀ ω ^ β * Yβ ω) P P`. -/
theorem identDistrib_exp_rpow_mul_mainardi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {Y₀ Yβ : Ω → ℝ}
    (hind : Y₀ ⟂ᵢ[P] Yβ) (hY₀ : HasLaw Y₀ (expMeasure 1) P)
    (hYβ : HasLaw Yβ (mainardiMeasure β) P) :
    IdentDistrib Y₀ (fun ω ↦ Y₀ ω ^ β * Yβ ω) P P := by
  rw [identDistrib_rpow_mul_iff_map_eq_mconv hY₀.aemeasurable hYβ.aemeasurable hind β,
    hY₀.map_eq, hYβ.map_eq]
  exact expMeasure_selfDecomp_step hβ0 hβ1

/-- The standard exponential distribution `expMeasure 1` is multiplicatively self-decomposable. -/
theorem isMulSelfDecomposableLaw_expMeasure_one : IsMulSelfDecomposableLaw (expMeasure 1) := by
  have hIic : (expMeasure 1) (Iic (0 : ℝ)) = 0 := by
    rw [expMeasure_one_eq_withDensity_pos, withDensity_apply _ measurableSet_Iic]
    have h0 : EqOn (fun x : ℝ ↦ ENNReal.ofReal (expOnePDFPos x)) 0 (Iic (0 : ℝ)) :=
      fun x (hx : x ≤ 0) ↦ by simp [expOnePDFPos_of_nonpos hx]
    rw [setLIntegral_congr_fun measurableSet_Iic h0]; simp
  exact ⟨isProbabilityMeasure_expMeasure zero_lt_one, hIic, fun β hβ ↦
    ⟨mainardiMeasure β, isProbabilityMeasure_mainardiMeasure hβ.1.le hβ.2,
      mainardiMeasure_Iic_zero β, expMeasure_selfDecomp_step hβ.1 hβ.2⟩⟩

/-! ### 2. Section 2 Remark: Laplace–Mittag-Leffler Integral, Sharp Repair, and Erratum -/

/-- **Remark (Laplace-Mittag-Leffler integral identity)**: for `0 < β < 1` and `0 ≤ t`,
`∫ x in Ioi 0, Real.exp (-x) * Real.mittagLeffler β 1 (-x ^ β * t) = (1 + t)⁻¹`. -/
theorem integral_exp_neg_mul_mittagLeffler_rpow {β t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ht : 0 ≤ t) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.mittagLeffler β 1 (-x ^ β * t)) = (1 + t)⁻¹ := by
  have hprob_exp : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have hprob_main : IsProbabilityMeasure (mainardiMeasure β) :=
    isProbabilityMeasure_mainardiMeasure hβ0.le hβ1
  have hprob_map : IsProbabilityMeasure ((expMeasure 1).map (fun x : ℝ ↦ x ^ β)) :=
    (isProbabilityMeasure_map_iff (by fun_prop)).mpr hprob_exp
  have hdecomp := expMeasure_selfDecomp_step hβ0 hβ1
  let psi : ℝ → ℝ := fun z ↦ Real.exp (-t * z)
  have hpsi_meas : Measurable psi := by fun_prop
  have hpsi_lhs : (∫ z : ℝ, psi z ∂(expMeasure 1)) = (1 + t)⁻¹ := by
    rw [expMeasure_one_eq_withDensity_pos,
      TauCeti.Probability.integral_withDensity_ofReal measurable_expOnePDFPos.aemeasurable
        (.of_forall expOnePDFPos_nonneg)]
    simp_rw [smul_eq_mul]
    have hind_eq : (fun x : ℝ ↦ expOnePDFPos x * psi x) =
        (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ expOnePDFPos x * psi x) := by
      ext x; by_cases hx : 0 < x
      · simp [hx]
      · simp [hx, expOnePDFPos_of_nonpos (not_lt.mp hx)]
    rw [hind_eq, integral_indicator measurableSet_Ioi]
    have hcongr : (∫ z in Ioi (0 : ℝ), expOnePDFPos z * psi z) =
        ∫ z in Ioi (0 : ℝ), Real.exp (-(1 + t) * z) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      have hz0 : 0 < z := hz
      rw [expOnePDFPos_of_pos hz0]; dsimp only [psi]; rw [← Real.exp_add]; congr 1; ring
    have hgamma1 : (∫ z in Ioi (0 : ℝ), Real.exp (-(1 + t) * z)) = (1 + t)⁻¹ := by
      have hsc := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u)) 0
        (by linarith : 0 < 1 + t)
      rw [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one] at hsc
      simpa only [neg_mul] using hsc
    rw [hcongr, hgamma1]
  have hIic_exp : (expMeasure 1) (Iic (0 : ℝ)) = 0 :=
    isMulSelfDecomposableLaw_expMeasure_one.measure_Iic_zero
  have hae_pos_exp : ∀ᵐ x ∂(expMeasure 1), 0 < x := by
    rw [ae_iff]; simpa only [not_lt, ← Iic_def] using hIic_exp
  have hae_pos_prod : ∀ᵐ p : ℝ × ℝ ∂((expMeasure 1).prod (mainardiMeasure β)),
      0 < p.1 ∧ 0 < p.2 := by
    rw [ae_iff]
    have hsub : {p : ℝ × ℝ | ¬(0 < p.1 ∧ 0 < p.2)} ⊆
        (Iic (0 : ℝ) ×ˢ univ) ∪ (univ ×ˢ Iic (0 : ℝ)) := by
      rintro ⟨x, y⟩ hp
      simp only [mem_ofPred_eq, not_and_or, not_lt, mem_union, mem_prod, mem_Iic, mem_univ,
        and_true, true_and] at hp ⊢
      exact hp
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hIic_exp, zero_mul]
    · rw [Measure.prod_prod, mainardiMeasure_Iic_zero β, mul_zero]
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ psi (p.1 ^ β * p.2))
      ((expMeasure 1).prod (mainardiMeasure β)) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [hae_pos_prod] with p hp
    dsimp only [psi]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have hmul_nn : 0 ≤ p.1 ^ β * p.2 := mul_nonneg (Real.rpow_nonneg hp.1.le β) hp.2.le
    nlinarith
  have hpsi_rhs :
      (∫ z : ℝ, psi z ∂(((expMeasure 1).map (fun x : ℝ ↦ x ^ β)) ∗ₘ mainardiMeasure β)) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.mittagLeffler β 1 (-x ^ β * t) := by
    have hprod_map : (((expMeasure 1).map (fun x : ℝ ↦ x ^ β)).prod (mainardiMeasure β)) =
        ((expMeasure 1).prod (mainardiMeasure β)).map (fun p : ℝ × ℝ ↦ (p.1 ^ β, p.2)) := by
      rw [← Measure.map_id (μ := mainardiMeasure β),
        Measure.map_prod_map (expMeasure 1) (mainardiMeasure β)
          (by fun_prop : Measurable fun x : ℝ ↦ x ^ β) measurable_id,
        Measure.map_id]
      congr 1
    rw [Measure.mconv, hprod_map,
      Measure.map_map measurable_mul (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1 ^ β, p.2)),
      integral_map (by fun_prop) hpsi_meas.aestronglyMeasurable]
    dsimp only [Function.comp_def]
    rw [integral_prod _ hprod_int]
    have hinner : ∀ᵐ x ∂(expMeasure 1),
        (∫ y : ℝ, psi (x ^ β * y) ∂(mainardiMeasure β)) = Real.mittagLeffler β 1 (-x ^ β * t) := by
      filter_upwards [hae_pos_exp] with x hx
      rw [mainardiMeasure_def,
        TauCeti.Probability.integral_withDensity_ofReal (measurable_mainardiPDFReal β).aemeasurable
          (.of_forall (mainardiPDFReal_nonneg hβ0.le hβ1))]
      simp_rw [smul_eq_mul]
      have hind_y : (fun y : ℝ ↦ mainardiPDFReal β y * psi (x ^ β * y)) =
          (Ioi (0 : ℝ)).indicator (fun y : ℝ ↦ mainardiPDFReal β y * psi (x ^ β * y)) := by
        ext y; by_cases hy : 0 < y
        · simp [hy]
        · simp [hy, mainardiPDFReal_of_nonpos β (not_lt.mp hy)]
      rw [hind_y, integral_indicator measurableSet_Ioi]
      have hcongr_y : (∫ y in Ioi (0 : ℝ), mainardiPDFReal β y * psi (x ^ β * y)) =
          ∫ y in Ioi (0 : ℝ), Real.exp (-(x ^ β * t) * y) * mainardiPDFReal β y :=
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [psi]; ring_nf
      rw [hcongr_y, integral_exp_neg_mul_mainardiPDFReal hβ0 hβ1
        (mul_nonneg (Real.rpow_nonneg hx.le β) ht)]
      ring_nf
    rw [integral_congr_ae hinner, expMeasure_one_eq_withDensity_pos,
      TauCeti.Probability.integral_withDensity_ofReal measurable_expOnePDFPos.aemeasurable
        (.of_forall expOnePDFPos_nonneg)]
    simp_rw [smul_eq_mul]
    have hind_x : (fun x : ℝ ↦ expOnePDFPos x * Real.mittagLeffler β 1 (-x ^ β * t)) =
        (Ioi (0 : ℝ)).indicator
          (fun x : ℝ ↦ expOnePDFPos x * Real.mittagLeffler β 1 (-x ^ β * t)) := by
      ext x; by_cases hx : 0 < x
      · simp [hx]
      · simp [hx, expOnePDFPos_of_nonpos (not_lt.mp hx)]
    rw [hind_x, integral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [expOnePDFPos_of_pos hx]
  calc (∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.mittagLeffler β 1 (-x ^ β * t))
      = ∫ z : ℝ, psi z ∂(((expMeasure 1).map (fun x : ℝ ↦ x ^ β)) ∗ₘ mainardiMeasure β) :=
          hpsi_rhs.symm
    _ = ∫ z : ℝ, psi z ∂(expMeasure 1) := by rw [← hdecomp]
    _ = (1 + t)⁻¹ := hpsi_lhs

/-- **Sharp repair of Section 2 Remark (`0 < β ≤ 1`, `0 ≤ t`)**: extends
`integral_exp_neg_mul_mittagLeffler_rpow` to the boundary `β = 1`. -/
theorem integral_exp_neg_mul_mittagLeffler_rpow_of_pos_le_one {β t : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (ht : 0 ≤ t) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.mittagLeffler β 1 (-x ^ β * t)) = (1 + t)⁻¹ := by
  rcases hβ1.eq_or_lt with rfl | hβ_lt
  · have hcongr : (∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.mittagLeffler 1 1 (-x ^ (1 : ℝ) * t)) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-((1 + t) * x)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Real.rpow_one, Real.mittagLeffler_one_one, ← Real.exp_add]
      congr 1; ring
    have hsc := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u)) 0
      (by linarith : 0 < 1 + t)
    rw [mul_zero, integral_exp_neg_Ioi_zero, smul_eq_mul, mul_one] at hsc
    rw [hcongr]
    simpa only [neg_mul] using hsc
  · exact integral_exp_neg_mul_mittagLeffler_rpow hβ0 hβ_lt ht

private lemma mittagLeffler_zero_eq_of_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.mittagLeffler 0 1 (-t) = (1 + t)⁻¹ := by
  rw [Real.mittagLeffler_def, Complex.mittagLeffler_def]
  simp only [Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, zero_mul, zero_add,
    Complex.Gamma_one, div_one]
  have hnorm : ‖-(t : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact ht1
  rw [(hasSum_geometric_of_norm_lt_one hnorm).tsum_eq, sub_neg_eq_add]
  have hof : (1 + (t : ℂ))⁻¹ = (((1 + t)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [hof, Complex.ofReal_re]

/-- **Sharp repair of Section 2 Remark (`β = 0`, `0 ≤ t < 1`)**: when `β = 0` and `0 ≤ t < 1`,
`Real.mittagLeffler 0 1 (-x ^ 0 * t) = (1 + t)⁻¹` and the integral evaluates to `(1 + t)⁻¹`. -/
theorem integral_exp_neg_mul_mittagLeffler_zero_of_lt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.mittagLeffler 0 1 (-x ^ (0 : ℝ) * t)) =
      (1 + t)⁻¹ := by
  have hcongr :
      (∫ x in Ioi (0 : ℝ), Real.exp (-x) * Real.mittagLeffler 0 1 (-x ^ (0 : ℝ) * t)) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-x) * (1 + t)⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Real.rpow_zero, neg_one_mul, mittagLeffler_zero_eq_of_lt_one ht0 ht1]
  rw [hcongr, integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

/-- **Section 2 Remark erratum (series divergence for `β = 0`, `1 ≤ t`)**: the defining series
`∑' n, (-t) ^ n / Gamma (0 * n + 1)` of `Complex.mittagLeffler 0 1 (-t)` diverges whenever
`1 ≤ t`. -/
theorem not_summable_mittagLeffler_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    ¬ Summable fun n : ℕ ↦ ((-t : ℂ) ^ n) / Complex.Gamma ((0 : ℂ) * n + 1) := by
  intro hsum
  have ht0 : 0 ≤ t := by linarith
  have hcongr : (fun n : ℕ ↦ ((-t : ℂ) ^ n) / Complex.Gamma ((0 : ℂ) * n + 1)) =
      fun n : ℕ ↦ (-t : ℂ) ^ n := funext fun n ↦ by
    rw [zero_mul, zero_add, Complex.Gamma_one, div_one]
  rw [hcongr] at hsum
  have hlim : Tendsto (fun n : ℕ ↦ (-t : ℂ) ^ n) cofinite (𝓝 0) :=
    hsum.tendsto_cofinite_zero
  have hlim_top : Tendsto (fun n : ℕ ↦ (-t : ℂ) ^ n) atTop (𝓝 0) :=
    hlim.mono_left Nat.cofinite_eq_atTop.ge
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim_top) (1 / 2) (by norm_num)
  have hlt := hN N le_rfl
  rw [dist_zero_right, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0] at hlt
  have hge : (1 : ℝ) ≤ t ^ N := one_le_pow₀ ht
  linarith

/-- **Section 2 Remark erratum concrete witness (`β = 0`, `t = 1`)**: the defining series
`∑' n, (-1) ^ n / Gamma (0 * n + 1)` of `Complex.mittagLeffler 0 1 (-1)` diverges. -/
theorem not_summable_mittagLeffler_zero_at_one :
    ¬ Summable fun n : ℕ ↦ ((-1 : ℂ) ^ n) / Complex.Gamma ((0 : ℂ) * n + 1) := by
  simpa only [Complex.ofReal_one] using not_summable_mittagLeffler_zero_of_one_le le_rfl

/-! ### 3. Characterization of the Exponential Distribution (`prop:characterization-exp`) -/

/-- **Proposition `prop:characterization-exp` (measure/density level)**: if `0 < a < 1 < b`,
`β ∈ (0, 1)`, and `ρ_Y : ℝ → ℝ` satisfies Assumption `(H)` (`IsMellinStripIntegrable a b ρ_Y`,
nonnegative, measurable, vanishing on `(-∞, 0]`, integrating to `1`) together with the
self-decomposition identity with residual `mainardiMeasure β`, then the law of `ρ_Y` equals
`expMeasure 1`. -/
theorem withDensity_eq_expMeasure_one_of_selfDecomp {a b β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 1 < b) (hβ : β ∈ Ioo (0 : ℝ) 1) {ρ_Y : ℝ → ℝ} (hρ_meas : Measurable ρ_Y)
    (hρ_nn : ∀ x, 0 ≤ ρ_Y x) (hρ_zero : ∀ x ≤ 0, ρ_Y x = 0)
    (hρ_one : ∫ x in Ioi (0 : ℝ), ρ_Y x = 1) (hρ_strip : IsMellinStripIntegrable a b ρ_Y)
    (hdecomp : volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_Y x)) =
      ((volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_Y x))).map (fun x : ℝ ↦ x ^ β)) ∗ₘ
        mainardiMeasure β) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_Y x)) = expMeasure 1 := by
  have hβ0 : 0 < β := hβ.1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hρ₀_one : (∫ x in Ioi (0 : ℝ), expOnePDFPos x) = 1 := by
    have hcongr : (∫ x in Ioi (0 : ℝ), expOnePDFPos x) =
        ∫ x in Ioi (0 : ℝ), exponentialPDFReal 1 x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        have hx0 : 0 < x := hx; simp [expOnePDFPos, hx0]
    rw [hcongr, integral_exponentialPDFReal_one]
  rw [expMeasure_one_eq_withDensity_pos]
  exact withDensity_eq_of_selfDecomp_strip ha1 hb hβ hρ_meas hρ_nn hρ_zero hρ_one hρ_strip
    hρ₀_one ((isMellinStripIntegrable_expOnePDFPos b).mono ha0.le le_rfl)
    (fun z haz _ ↦ by
      rw [mellin_expOnePDFPos (ha0.trans haz)]
      exact Complex.Gamma_ne_zero_of_re_pos (ha0.trans haz))
    (measurable_mainardiPDFReal β) (mainardiPDFReal_nonneg hβ.1.le hβ.2)
    (fun _ hx ↦ mainardiPDFReal_of_nonpos β hx)
    (fun z haz _ ↦ (hasMellin_mainardiPDFReal hβ.1 hβ.2 (ha0.trans haz)).1)
    (fun z haz _ ↦ by
      have hz : 0 < z.re := ha0.trans haz
      have hw : 0 < ((β : ℂ) * (z - 1) + 1).re := by
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.sub_re,
          Complex.one_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hrew : β * (z.re - 1) + 1 = β * z.re + (1 - β) := by ring
        rw [hrew]
        positivity
      rw [mellin_mainardiPDFReal hβ.1 hβ.2 hz, mellin_expOnePDFPos hz, mellin_expOnePDFPos hw])
    hdecomp (fun _ hx ↦ expOnePDFPos_of_nonpos hx)

/-- **Proposition `prop:characterization-exp` (random-variable `HasLaw` form)**: any positive
random variable `Y` with density `ρ_Y` satisfying Assumption `(H)` (`0 < a < 1 < b`) and
`Y ≟ Y ^ β * Yβ` with independent `Yβ ~ mainardiMeasure β` (`0 < β < 1`) has law `expMeasure 1`. -/
theorem hasLaw_expMeasure_one_of_selfDecomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (hβ : β ∈ Ioo (0 : ℝ) 1) {ρ_Y : ℝ → ℝ} (hρ_meas : Measurable ρ_Y)
    (hρ_nn : ∀ x, 0 ≤ ρ_Y x) (hρ_zero : ∀ x ≤ 0, ρ_Y x = 0)
    (hρ_one : ∫ x in Ioi (0 : ℝ), ρ_Y x = 1) (hρ_strip : IsMellinStripIntegrable a b ρ_Y)
    {Y Yβ : Ω → ℝ} (hind : Y ⟂ᵢ[P] Yβ)
    (hY : HasLaw Y (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_Y x))) P)
    (hYβ : HasLaw Yβ (mainardiMeasure β) P)
    (hident : IdentDistrib Y (fun ω ↦ Y ω ^ β * Yβ ω) P P) :
    HasLaw Y (expMeasure 1) P := by
  have hmap := (identDistrib_rpow_mul_iff_map_eq_mconv hY.aemeasurable hYβ.aemeasurable hind β).mp
    hident
  rw [hY.map_eq, hYβ.map_eq] at hmap
  exact ⟨hY.aemeasurable, hY.map_eq.trans
    (withDensity_eq_expMeasure_one_of_selfDecomp ha0 ha1 hb hβ hρ_meas hρ_nn hρ_zero hρ_one
      hρ_strip hmap)⟩

/-- **Proposition `prop:characterization-exp` (`IdentDistrib` form)**: if `Y` satisfies
Assumption `(H)` and `Y ≟ Y ^ β * Yβ` for some `β ∈ (0, 1)`, and `Y₀` has law `expMeasure 1`,
then `IdentDistrib Y Y₀ P Q`. -/
theorem identDistrib_expMeasure_one_of_selfDecomp {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    {a b β : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 1 < b) (hβ : β ∈ Ioo (0 : ℝ) 1)
    {ρ_Y : ℝ → ℝ} (hρ_meas : Measurable ρ_Y) (hρ_nn : ∀ x, 0 ≤ ρ_Y x)
    (hρ_zero : ∀ x ≤ 0, ρ_Y x = 0) (hρ_one : ∫ x in Ioi (0 : ℝ), ρ_Y x = 1)
    (hρ_strip : IsMellinStripIntegrable a b ρ_Y) {Y Yβ : Ω → ℝ} (hind : Y ⟂ᵢ[P] Yβ)
    (hY : HasLaw Y (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_Y x))) P)
    (hYβ : HasLaw Yβ (mainardiMeasure β) P)
    (hident : IdentDistrib Y (fun ω ↦ Y ω ^ β * Yβ ω) P P)
    {Y₀ : Ω' → ℝ} (hY₀ : HasLaw Y₀ (expMeasure 1) Q) :
    IdentDistrib Y Y₀ P Q :=
  (hasLaw_expMeasure_one_of_selfDecomp ha0 ha1 hb hβ hρ_meas hρ_nn hρ_zero hρ_one hρ_strip
    hind hY hYβ hident).identDistrib hY₀

/-- Unconditional joint non-vacuity witness for `hasLaw_expMeasure_one_of_selfDecomp` at
`a = 1 / 2`, `b = 2`, `β = 1 / 2` on `P = (expMeasure 1).prod (mainardiMeasure (1 / 2))`. -/
theorem nonvacuity_hasLaw_expMeasure_one_of_selfDecomp :
    let P : Measure (ℝ × ℝ) := (expMeasure 1).prod (mainardiMeasure (1 / 2))
    let ρ_Y : ℝ → ℝ := fun x ↦ if 0 < x then exponentialPDFReal 1 x else 0
    IsProbabilityMeasure P ∧
      Measurable ρ_Y ∧ (∀ x, 0 ≤ ρ_Y x) ∧ (∀ x ≤ 0, ρ_Y x = 0) ∧
      (∫ x in Ioi (0 : ℝ), ρ_Y x) = 1 ∧
      IsMellinStripIntegrable (1 / 2 : ℝ) 2 ρ_Y ∧
      HasLaw (Prod.fst : ℝ × ℝ → ℝ)
        (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_Y x))) P ∧
      HasLaw (Prod.snd : ℝ × ℝ → ℝ) (mainardiMeasure (1 / 2)) P ∧
      (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] (Prod.snd : ℝ × ℝ → ℝ) ∧
      IdentDistrib (Prod.fst : ℝ × ℝ → ℝ) (fun p : ℝ × ℝ ↦ p.1 ^ (1 / 2 : ℝ) * p.2) P P ∧
      HasLaw (Prod.fst : ℝ × ℝ → ℝ) (expMeasure 1) P := by
  intro P ρ_Y
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (mainardiMeasure (1 / 2)) :=
    isProbabilityMeasure_mainardiMeasure (by norm_num) (by norm_num)
  have hP : IsProbabilityMeasure P := inferInstance
  have hρ_meas : Measurable ρ_Y := measurable_expOnePDFPos
  have hρ_nn : ∀ x, 0 ≤ ρ_Y x := expOnePDFPos_nonneg
  have hρ_zero : ∀ x ≤ 0, ρ_Y x = 0 := fun _ hx ↦ expOnePDFPos_of_nonpos hx
  have hρ_one : (∫ x in Ioi (0 : ℝ), ρ_Y x) = 1 := by
    have hcongr : (∫ x in Ioi (0 : ℝ), ρ_Y x) = ∫ x in Ioi (0 : ℝ), exponentialPDFReal 1 x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        have hx0 : 0 < x := hx; simp [ρ_Y, hx0]
    rw [hcongr, integral_exponentialPDFReal_one]
  have hρ_strip : IsMellinStripIntegrable (1 / 2 : ℝ) 2 ρ_Y := by
    rw [isMellinStripIntegrable_iff_mellinConvergent]; intro z haz _
    refine (Complex.GammaIntegral_convergent (by linarith : 0 < z.re)).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioi
    have hx0 : 0 < x := hx
    simp [ρ_Y, hx0, exponentialPDFReal, gammaPDFReal, hx0.le, smul_eq_mul, mul_comm]
  have hfst_exp : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (expMeasure 1) P :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hY : HasLaw (Prod.fst : ℝ × ℝ → ℝ)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_Y x))) P :=
    ⟨measurable_fst.aemeasurable, hfst_exp.map_eq.trans expMeasure_one_eq_withDensity_pos⟩
  have hYβ : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (mainardiMeasure (1 / 2)) P :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hind : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] (Prod.snd : ℝ × ℝ → ℝ) := by
    have hfst : P.map Prod.fst = expMeasure 1 := by
      dsimp only [P]; rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hsnd : P.map Prod.snd = mainardiMeasure (1 / 2) := by
      dsimp only [P]; rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hσ₁ : SigmaFinite (P.map Prod.fst) := hfst ▸ inferInstance
    have hσ₂ : SigmaFinite (P.map Prod.snd) := hsnd ▸ inferInstance
    rw [indepFun_iff_map_prod_eq_prod_map_map' measurable_fst.aemeasurable
      measurable_snd.aemeasurable hσ₁ hσ₂, hfst, hsnd]
    exact Measure.map_id
  have hident : IdentDistrib (Prod.fst : ℝ × ℝ → ℝ)
      (fun p : ℝ × ℝ ↦ p.1 ^ (1 / 2 : ℝ) * p.2) P P :=
    (identDistrib_fst_rpow_mul_snd_iff (1 / 2)).mpr
      (expMeasure_selfDecomp_step (by norm_num) (by norm_num))
  exact ⟨hP, hρ_meas, hρ_nn, hρ_zero, hρ_one, hρ_strip, hY, hYβ, hind, hident,
    hasLaw_expMeasure_one_of_selfDecomp (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hρ_meas hρ_nn hρ_zero hρ_one hρ_strip hind hY hYβ hident⟩

end Papers.arxiv_2507_23467

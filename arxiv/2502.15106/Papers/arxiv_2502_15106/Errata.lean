/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2502_15106.Defs
public import Papers.arxiv_2502_15106.ModelExamples

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2502_15106.Existence
import Papers.arxiv_2502_15106.GroundStateProperties
import Papers.arxiv_2502_15106.Nonlinearity
import Papers.arxiv_2502_15106.QuadraticAndInfimum
import Papers.arxiv_2502_15106.SobolevTools

/-!
# Higher-Order Boussinesq System: Compiled Statement Discrepancy Counterexamples

Genuine-carrier counterexamples on `EnergySpace = H²(ℝ) × H²(ℝ)` documenting compiled
statement discrepancies in `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`), together with
references to their repaired formulations in `ModelExamples.lean`, `QuadraticAndInfimum.lean`, and
`GroundStateProperties.lean`.

## Main declarations

* `Papers.arxiv_2502_15106.printedRemark22SecondRHS`,
  `Papers.arxiv_2502_15106.erratum_remark_2_2_second_counterexample`: strict inequality
  between the printed line-416 sum-of-squares expression (where `|a|` and `|c|` appear in
  swapped positions) and `I_ω` when `a ≠ c` (repaired in `remark_2_2_second_repaired`).
* `Papers.arxiv_2502_15106.erratum_remark_2_4_unbounded_below`: unboundedness below of the
  unshifted action `J_ω` on `{u ≠ 0 : P_ω(u) ≤ 0}` in Remark 2.4 line 513 for a homogeneous
  potential (repaired by `J_{ω,p}` in `lemma_2_3_ii` and `remark_2_4_Sω_eq_inf_Iω`).
* `Papers.arxiv_2502_15106.erratum_lemma_2_10_ii_outside_omegaMax`: failure of coercivity and
  Nehari infimum positivity on `[ω₁, ω₂] ⊂ (0, 1)` when `omegaMax < 1` in Lemma 2.10 (ii) line
  844 (repaired on `[ω₁, ω₂] ⊂ (0, omegaMax)` in `lemma_2_10_ii_repaired`).
* `Papers.arxiv_2502_15106.quarticAsymF`,
  `Papers.arxiv_2502_15106.erratum_lemma_2_10_iii_nondifferentiable`: non-uniqueness of
  `I₂(u)` on `G_{1/2}` and non-differentiability of `ω ↦ S(ω)` at `ω = 1 / 2` (`0 < |ω| < 1`)
  for an asymmetric homogeneous potential in Lemma 2.10 (iii) lines 846, 908–920 (repaired by
  `lemma_2_10_iii_envelope_upper` and `lemma_2_10_iii_deriv_of_differentiableAt`).

Counterexamples for Section 2 Example (c) (`line 401`) are in `ErrataExamples.lean`.

## Source correspondence

* `5-KdV-existence-numerics-R2.tex` (`arXiv:2502.15106`):
  * Remark 2.2 (`\label{rmk22}`, line 416): `printedRemark22SecondRHS`,
    `erratum_remark_2_2_second_counterexample`.
  * Remark 2.4 (line 513): `erratum_remark_2_4_unbounded_below`.
  * Lemma 2.10 (ii) (`\label{estd}`, line 844): `erratum_lemma_2_10_ii_outside_omegaMax`.
  * Lemma 2.10 (iii) (`\label{estd}`, lines 846, 908–920):
    `erratum_lemma_2_10_iii_nondifferentiable`.

## Formalization Notes

All items above are documented under `## Formalization Notes` in
`Papers/arxiv_2502_15106/README.md`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2502_15106

/-! ### Helper Properties of the Gaussian Witness `realLineGaussianH2` -/

private def coordR4 (i : Fin 4) : R4 →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma coordR4_apply (i : Fin 4) (v : R4) : coordR4 i v = v i := rfl

private lemma h2DerivL_realLineGaussianH2_ne_zero :
    h2DerivL TauCeti.realLineGaussianH2 ≠ 0 := by
  intro h0
  have hinf := norm_h2ToLInftyL_sq_le TauCeti.realLineGaussianH2
  rw [h0, norm_zero, mul_zero] at hinf
  have hinf0 : h2ToLInftyL TauCeti.realLineGaussianH2 = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hinf (sq_nonneg _)))
  have hae := (h2ToLInftyL_ae_eq TauCeti.realLineGaussianH2).trans
    h2ValueL_realLineGaussianH2_ae
  rw [hinf0] at hae
  have hzero : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume] fun x ↦ Real.exp (-x ^ 2) := by
    filter_upwards [hae] with x hx
    simpa using hx
  obtain ⟨x, hx⟩ := hzero.exists
  exact (Real.exp_pos (-x ^ 2)).ne hx

private lemma integral_sq_h2DerivL_realLineGaussianH2_pos :
    0 < ∫ x, h2DerivL TauCeti.realLineGaussianH2 x ^ 2 := by
  have hint : Integrable (fun x ↦ h2DerivL TauCeti.realLineGaussianH2 x ^ 2) volume :=
    (L2.integrable_inner (𝕜 := ℝ) (μ := volume)
      (h2DerivL TauCeti.realLineGaussianH2) (h2DerivL TauCeti.realLineGaussianH2)).congr
      (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial, sq])
  have hnn : 0 ≤ ∫ x, h2DerivL TauCeti.realLineGaussianH2 x ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hae : (fun x ↦ h2DerivL TauCeti.realLineGaussianH2 x ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp h0.symm
  refine h2DerivL_realLineGaussianH2_ne_zero (MeasureTheory.Lp.ext ?_)
  filter_upwards [hae, Lp.coeFn_zero ℝ (2 : ENNReal) (volume : Measure ℝ)] with y hy hz
  rw [hz, Pi.zero_apply]
  exact sq_eq_zero_iff.mp hy

private lemma integrable_rpow_four_realLineGaussianH2 :
    Integrable (fun x ↦ (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4) volume := by
  refine (integrable_norm_jet1_rpow (by norm_num : (0 : ℝ) ≤ 2)
    (energyMk TauCeti.realLineGaussianH2 0)).mono'
    ((Lp.aestronglyMeasurable (h2ValueL TauCeti.realLineGaussianH2)).pow 4)
    (Eventually.of_forall fun x ↦ ?_)
  have hle : |h2ValueL TauCeti.realLineGaussianH2 x| ≤
      ‖jet1 (energyMk TauCeti.realLineGaussianH2 0) x‖ := by
    have hsq : |h2ValueL TauCeti.realLineGaussianH2 x| ^ 2 ≤
        ‖jet1 (energyMk TauCeti.realLineGaussianH2 0) x‖ ^ 2 := by
      rw [norm_sq_jet1, energyMk_fst, energyMk_snd, sq_abs]
      nlinarith [sq_nonneg (h2DerivL TauCeti.realLineGaussianH2 x),
        sq_nonneg (h2ValueL (0 : H2R) x), sq_nonneg (h2DerivL (0 : H2R) x)]
    nlinarith [norm_nonneg (jet1 (energyMk TauCeti.realLineGaussianH2 0) x),
      abs_nonneg (h2ValueL TauCeti.realLineGaussianH2 x)]
  rw [Real.norm_eq_abs, abs_pow, show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]
  exact pow_le_pow_left₀ (abs_nonneg _) hle 4

private lemma integral_rpow_four_realLineGaussianH2_pos :
    0 < ∫ x, (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4 := by
  have hint : Integrable (fun x ↦ (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4) volume :=
    integrable_rpow_four_realLineGaussianH2
  have hset : ∫ x in Icc (0 : ℝ) 1, (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4 ≤
      ∫ x, (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4 :=
    setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ by positivity)
  set c₀ := Real.exp (-1) ^ 4
  have hc₀ : 0 < c₀ := pow_pos (Real.exp_pos _) 4
  have hlow : ∫ _ in Icc (0 : ℝ) 1, c₀ ≤
      ∫ x in Icc (0 : ℝ) 1, (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4 := by
    refine setIntegral_mono_ae_restrict (integrableOn_const (by simp)) hint.integrableOn ?_
    filter_upwards [ae_restrict_of_ae h2ValueL_realLineGaussianH2_ae,
      ae_restrict_mem measurableSet_Icc] with x hx hxI
    rw [hx]
    have hexp : Real.exp (-1) ≤ Real.exp (-x ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [hxI.1, hxI.2])
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp 4
  have hvol : ∫ _ in Icc (0 : ℝ) 1, c₀ = c₀ := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
      sub_zero, one_smul]
  linarith

/-! ### 1. Remark 2.2 (Line 416): Swapped `|a|` and `|c|` in Second Sum of Squares -/

/-- Pointwise integrand printed on line 416 of `5-KdV-existence-numerics-R2.tex`
(with `|a|` and `|c|` in swapped positions in the first-derivative terms). -/
def printedRemark22SecondDensity (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) (x : ℝ) : ℝ :=
  (h2ValueL u.snd x - ω * h2ValueL u.fst x) ^ 2 +
    (Real.sqrt |c| * h2DerivL u.snd x - b * ω / Real.sqrt |c| * h2DerivL u.fst x) ^ 2 +
    (1 - |ω| ^ 2) * h2ValueL u.fst x ^ 2 +
    (|a| - b ^ 2 * ω ^ 2 / |c|) * h2DerivL u.fst x ^ 2 +
    a₂ * (h2SecondDerivL u.snd x - ω * b₂ / a₂ * h2SecondDerivL u.fst x) ^ 2 +
    (c₂ - ω ^ 2 * b₂ ^ 2 / a₂) * h2SecondDerivL u.fst x ^ 2

/-- Expansion of `printedRemark22SecondDensity`. -/
theorem printedRemark22SecondDensity_def (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) (x : ℝ) :
    printedRemark22SecondDensity a b c a₂ b₂ c₂ ω u x =
      (h2ValueL u.snd x - ω * h2ValueL u.fst x) ^ 2 +
        (Real.sqrt |c| * h2DerivL u.snd x - b * ω / Real.sqrt |c| * h2DerivL u.fst x) ^ 2 +
        (1 - |ω| ^ 2) * h2ValueL u.fst x ^ 2 +
        (|a| - b ^ 2 * ω ^ 2 / |c|) * h2DerivL u.fst x ^ 2 +
        a₂ * (h2SecondDerivL u.snd x - ω * b₂ / a₂ * h2SecondDerivL u.fst x) ^ 2 +
        (c₂ - ω ^ 2 * b₂ ^ 2 / a₂) * h2SecondDerivL u.fst x ^ 2 := (rfl)

/-- Exact integral expression printed on line 416 of `5-KdV-existence-numerics-R2.tex`
(with `|a|` and `|c|` in swapped positions in the first-derivative terms). -/
def printedRemark22SecondRHS (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) : ℝ :=
  ∫ x, printedRemark22SecondDensity a b c a₂ b₂ c₂ ω u x

/-- Expansion of `printedRemark22SecondRHS` to its full integral formula. -/
theorem printedRemark22SecondRHS_def (a b c a₂ b₂ c₂ ω : ℝ) (u : EnergySpace) :
    printedRemark22SecondRHS a b c a₂ b₂ c₂ ω u =
      ∫ x, ((h2ValueL u.snd x - ω * h2ValueL u.fst x) ^ 2 +
        (Real.sqrt |c| * h2DerivL u.snd x - b * ω / Real.sqrt |c| * h2DerivL u.fst x) ^ 2 +
        (1 - |ω| ^ 2) * h2ValueL u.fst x ^ 2 +
        (|a| - b ^ 2 * ω ^ 2 / |c|) * h2DerivL u.fst x ^ 2 +
        a₂ * (h2SecondDerivL u.snd x - ω * b₂ / a₂ * h2SecondDerivL u.fst x) ^ 2 +
        (c₂ - ω ^ 2 * b₂ ^ 2 / a₂) * h2SecondDerivL u.fst x ^ 2) := (rfl)

/-- **Counterexample to Remark 2.2 (line 416)**: for `a = -1, b = 1, c = -2, a₂ = b₂ = c₂ = 1`
and `ω = 1 / 2` (satisfying `0 < |ω| < omegaMax = 1`, `|ω| < √(ac)/b`, and `|ω| < √(a₂c₂)/b₂`),
on `u = (e^{-x²}, 0)` the printed line-416 RHS is strictly smaller than `I_ω(u)`. -/
theorem erratum_remark_2_2_second_counterexample :
    let a : ℝ := -1
    let b : ℝ := 1
    let c : ℝ := -2
    let a₂ : ℝ := 1
    let b₂ : ℝ := 1
    let c₂ : ℝ := 1
    let ω : ℝ := 1 / 2
    let u : EnergySpace := energyMk TauCeti.realLineGaussianH2 0
    |ω| < omegaMax a b c a₂ b₂ c₂ ∧
      printedRemark22SecondRHS a b c a₂ b₂ c₂ ω u < Iω a b c a₂ b₂ c₂ ω u := by
  intro a b c a₂ b₂ c₂ ω u
  refine ⟨?_, ?_⟩
  · norm_num [a, b, c, a₂, b₂, c₂, ω, omegaMax_def]
  · set φ := TauCeti.realLineGaussianH2
    have h1 : Integrable (fun x ↦ h2ValueL φ x ^ 2) volume :=
      (L2.integrable_inner (𝕜 := ℝ) (μ := volume) (h2ValueL φ) (h2ValueL φ)).congr
        (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial, sq])
    have h2 : Integrable (fun x ↦ h2DerivL φ x ^ 2) volume :=
      (L2.integrable_inner (𝕜 := ℝ) (μ := volume) (h2DerivL φ) (h2DerivL φ)).congr
        (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial, sq])
    have h3 : Integrable (fun x ↦ h2SecondDerivL φ x ^ 2) volume :=
      (L2.integrable_inner (𝕜 := ℝ) (μ := volume)
        (h2SecondDerivL φ) (h2SecondDerivL φ)).congr
        (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial, sq])
    have hrhs : printedRemark22SecondRHS a b c a₂ b₂ c₂ ω u =
        ∫ x, (h2ValueL φ x ^ 2 + h2DerivL φ x ^ 2 + h2SecondDerivL φ x ^ 2) := by
      rw [printedRemark22SecondRHS_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ (2 : ENNReal) (volume : Measure ℝ)] with x hz
      dsimp only [u]
      rw [energyMk_fst, energyMk_snd]
      simp only [map_zero, hz, Pi.zero_apply]
      have habs_a : |a| = 1 := by norm_num [a]
      have habs_c : |c| = 2 := by norm_num [c]
      have habs_w : |ω| = 1 / 2 := by norm_num [ω]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [habs_a, habs_c, habs_w]
      dsimp only [b, a₂, b₂, c₂, ω]
      have hterm1 : (0 - 1 / 2 * h2ValueL φ x) ^ 2 + (1 - (1 / 2) ^ 2) * h2ValueL φ x ^ 2 =
          h2ValueL φ x ^ 2 := by ring
      have hterm2 : (Real.sqrt 2 * 0 - 1 * (1 / 2) / Real.sqrt 2 * h2DerivL φ x) ^ 2 +
          (1 - 1 ^ 2 * (1 / 2) ^ 2 / 2) * h2DerivL φ x ^ 2 = h2DerivL φ x ^ 2 := by
        have hdiv : (1 * (1 / 2) / Real.sqrt 2) ^ 2 = 1 / 8 := by
          rw [div_pow, hsq2]; norm_num
        calc (Real.sqrt 2 * 0 - 1 * (1 / 2) / Real.sqrt 2 * h2DerivL φ x) ^ 2 +
              (1 - 1 ^ 2 * (1 / 2) ^ 2 / 2) * h2DerivL φ x ^ 2
            = (1 * (1 / 2) / Real.sqrt 2) ^ 2 * h2DerivL φ x ^ 2 +
                (1 - 1 ^ 2 * (1 / 2) ^ 2 / 2) * h2DerivL φ x ^ 2 := by ring
          _ = h2DerivL φ x ^ 2 := by rw [hdiv]; ring
      have hterm3 : 1 * (0 - 1 / 2 * 1 / 1 * h2SecondDerivL φ x) ^ 2 +
          (1 - (1 / 2) ^ 2 * 1 ^ 2 / 1) * h2SecondDerivL φ x ^ 2 =
          h2SecondDerivL φ x ^ 2 := by ring
      linarith
    have hlhs : Iω a b c a₂ b₂ c₂ ω u =
        ∫ x, (h2ValueL φ x ^ 2 + 2 * h2DerivL φ x ^ 2 + h2SecondDerivL φ x ^ 2) := by
      rw [Iω_eq_integral_rhoDensity]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ (2 : ENNReal) (volume : Measure ℝ)] with x hz
      dsimp only [u, a, b, c, a₂, b₂, c₂, ω]
      rw [rhoDensity_def, energyMk_fst, energyMk_snd]
      simp only [map_zero, hz, Pi.zero_apply]
      ring
    rw [hrhs, hlhs]
    have hdiff : (∫ x, (h2ValueL φ x ^ 2 + 2 * h2DerivL φ x ^ 2 + h2SecondDerivL φ x ^ 2)) =
        ∫ x, ((h2ValueL φ x ^ 2 + h2DerivL φ x ^ 2 + h2SecondDerivL φ x ^ 2) +
          h2DerivL φ x ^ 2) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      ring
    have hadd : ∫ x, ((h2ValueL φ x ^ 2 + h2DerivL φ x ^ 2 + h2SecondDerivL φ x ^ 2) +
        h2DerivL φ x ^ 2) =
        (∫ x, (h2ValueL φ x ^ 2 + h2DerivL φ x ^ 2 + h2SecondDerivL φ x ^ 2)) +
          ∫ x, h2DerivL φ x ^ 2 :=
      integral_add ((h1.add h2).add h3) h2
    have hlt : ∫ x, (h2ValueL φ x ^ 2 + h2DerivL φ x ^ 2 + h2SecondDerivL φ x ^ 2) <
        ∫ x, ((h2ValueL φ x ^ 2 + h2DerivL φ x ^ 2 + h2SecondDerivL φ x ^ 2) +
          h2DerivL φ x ^ 2) := by
      rw [hadd]
      linarith [integral_sq_h2DerivL_realLineGaussianH2_pos]
    exact hlt.trans_eq hdiff.symm

/-! ### Homogeneous Quartic Potentials for Counterexamples 2, 3, and 4 -/

/-- Decoupled quartic potential `F_hom(q, r, s, t) = (q⁴ + s⁴) / 4` (`p = 2`). -/
def quarticDecoupledF (w : R4) : ℝ :=
  (w 0 ^ 4 + w 2 ^ 4) / 4

private lemma contDiff_quarticDecoupledF : ContDiff ℝ 2 quarticDecoupledF := by
  have heq : quarticDecoupledF = fun w : R4 ↦
      ((coordR4 0 w) ^ 4 + (coordR4 2 w) ^ 4) / 4 := by
    ext w
    rfl
  rw [heq]
  exact (((coordR4 0).contDiff.pow 4).add ((coordR4 2).contDiff.pow 4)).div_const 4

private lemma hasFDerivAt_quarticDecoupledF (w : R4) :
    HasFDerivAt quarticDecoupledF
      ((w 0 ^ 3) • coordR4 0 + (w 2 ^ 3) • coordR4 2) w := by
  have heq : quarticDecoupledF = fun y : R4 ↦
      ((coordR4 0 y) ^ 4 + (coordR4 2 y) ^ 4) * (1 / 4 : ℝ) := by
    ext y
    change (y 0 ^ 4 + y 2 ^ 4) / 4 = (y 0 ^ 4 + y 2 ^ 4) * (1 / 4)
    ring
  rw [heq]
  have h0 := ((coordR4 0).hasFDerivAt (x := w)).pow 4
  have h2 := ((coordR4 2).hasFDerivAt (x := w)).pow 4
  refine ((h0.add h2).mul_const (1 / 4 : ℝ)).congr_fderiv (by
    ext h
    simp only [add_apply, smul_apply, smul_eq_mul, coordR4_apply]
    ring)

private lemma radialDeriv_quarticDecoupledF (w : R4) :
    radialDeriv quarticDecoupledF w = w 0 ^ 4 + w 2 ^ 4 := by
  rw [radialDeriv_def, (hasFDerivAt_quarticDecoupledF w).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, coordR4_apply]
  ring

private lemma hasFDerivAt_fderiv_quarticDecoupledF (w : R4) :
    HasFDerivAt (fderiv ℝ quarticDecoupledF)
      (((3 * w 0 ^ 2) • coordR4 0).smulRight (coordR4 0) +
        ((3 * w 2 ^ 2) • coordR4 2).smulRight (coordR4 2)) w := by
  have heq : fderiv ℝ quarticDecoupledF = fun y : R4 ↦
      (y 0 ^ 3) • coordR4 0 + (y 2 ^ 3) • coordR4 2 :=
    funext fun y ↦ (hasFDerivAt_quarticDecoupledF y).fderiv
  rw [heq]
  have h0 := (((coordR4 0).hasFDerivAt (x := w)).pow 3).smul_const (coordR4 0)
  have h2 := (((coordR4 2).hasFDerivAt (x := w)).pow 3).smul_const (coordR4 2)
  refine (h0.add h2).congr_fderiv (by
    ext h₁ h₂
    simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply]
    ring)

private lemma quarticDecoupledF_cond_a (w : R4) :
    ((2 : ℝ) + 2) * radialDeriv quarticDecoupledF w ≤
      radialDeriv (radialDeriv quarticDecoupledF) w := by
  rw [radialDeriv_radialDeriv_eq contDiff_quarticDecoupledF w, radialDeriv_quarticDecoupledF w,
    (hasFDerivAt_fderiv_quarticDecoupledF w).fderiv]
  simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply]
  linarith [show 3 * w 0 ^ 2 * w 0 * w 0 + 3 * w 2 ^ 2 * w 2 * w 2 =
    3 * (w 0 ^ 4 + w 2 ^ 4) by ring]

private lemma quarticDecoupledF_cond_b (w : R4) :
    ‖fderiv ℝ (fderiv ℝ quarticDecoupledF) w‖ ≤ (3 : ℝ) * (‖w‖ ^ (2 : ℝ) + ‖w‖ ^ (2 : ℝ)) := by
  rw [(hasFDerivAt_fderiv_quarticDecoupledF w).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₁ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₂ ↦ ?_
  simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply, Real.norm_eq_abs]
  have hc : ∀ (i : Fin 4) (v : R4), |v i| ≤ ‖v‖ := fun i v ↦ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have h0sq : w 0 ^ 2 ≤ ‖w‖ ^ (2 : ℝ) := by
    rw [Real.rpow_two, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hc 0 w)
  have h2sq : w 2 ^ 2 ≤ ‖w‖ ^ (2 : ℝ) := by
    rw [Real.rpow_two, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hc 2 w)
  have hb0 : |3 * w 0 ^ 2 * h₁ 0 * h₂ 0| ≤ 3 * ‖w‖ ^ (2 : ℝ) * ‖h₁‖ * ‖h₂‖ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h0sq (by norm_num))
      (hc 0 h₁) (abs_nonneg _) (by positivity)) (hc 0 h₂) (abs_nonneg _) (by positivity)
  have hb2 : |3 * w 2 ^ 2 * h₁ 2 * h₂ 2| ≤ 3 * ‖w‖ ^ (2 : ℝ) * ‖h₁‖ * ‖h₂‖ := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2sq (by norm_num))
      (hc 2 h₁) (abs_nonneg _) (by positivity)) (hc 2 h₂) (abs_nonneg _) (by positivity)
  calc |3 * w 0 ^ 2 * h₁ 0 * h₂ 0 + 3 * w 2 ^ 2 * h₁ 2 * h₂ 2|
      ≤ |3 * w 0 ^ 2 * h₁ 0 * h₂ 0| + |3 * w 2 ^ 2 * h₁ 2 * h₂ 2| := abs_add_le _ _
    _ ≤ 3 * (‖w‖ ^ (2 : ℝ) + ‖w‖ ^ (2 : ℝ)) * ‖h₁‖ * ‖h₂‖ := by linarith

private lemma quarticDecoupledF_cond_c :
    ∃ u : EnergySpace, 0 < K quarticDecoupledF u := by
  let u := energyMk TauCeti.realLineGaussianH2 0
  refine ⟨u, ?_⟩
  rw [K_def]
  have heq : (fun x ↦ quarticDecoupledF (jet1 u x)) =ᵐ[volume]
      fun x ↦ (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4 / 4 := by
    filter_upwards [Lp.coeFn_zero ℝ (2 : ENNReal) (volume : Measure ℝ)] with x hz
    dsimp only [u]
    rw [quarticDecoupledF, jet1_apply_0, jet1_apply_2, energyMk_fst, energyMk_snd, map_zero, hz]
    simp only [Pi.zero_apply]
    ring
  rw [integral_congr_ae heq, integral_div]
  exact div_pos integral_rpow_four_realLineGaussianH2_pos (by norm_num)

/-! ### 2. Remark 2.4 (Line 513): Unshifted `J_ω` Unbounded Below on `{P_ω ≤ 0}` -/

/-- **Counterexample to Remark 2.4 (line 513)**: for the `4`-homogeneous potential
`quarticDecoupledF` (`p = 2`) and admissible parameters `a = -2, b = 2, c = -2, a₂ = b₂ = c₂ = 2,
ω = 1 / 2`, `S(ω) > 0` while the unshifted action `J_ω` (without subtracting `(1/(p+2)) P_ω`) is
unbounded below on `{u ≠ 0 : P_ω(u) ≤ 0}`. -/
theorem erratum_remark_2_4_unbounded_below :
    let a : ℝ := -2
    let b : ℝ := 2
    let c : ℝ := -2
    let a₂ : ℝ := 2
    let b₂ : ℝ := 2
    let c₂ : ℝ := 2
    let ω : ℝ := 1 / 2
    0 < Sω a b c a₂ b₂ c₂ ω quarticDecoupledF ∧
      ¬ BddBelow (Jω a b c a₂ b₂ c₂ ω quarticDecoupledF ''
        {u : EnergySpace | u ≠ 0 ∧ Pω a b c a₂ b₂ c₂ ω quarticDecoupledF u ≤ 0}) := by
  intro a b c a₂ b₂ c₂ ω
  have hω : |ω| < omegaMax a b c a₂ b₂ c₂ := by norm_num [a, b, c, a₂, b₂, c₂, ω, omegaMax_def]
  have hF0 : quarticDecoupledF 0 = 0 := by simp [quarticDecoupledF]
  have hhom : ∀ (t : ℝ) (w : R4), 0 < t →
      quarticDecoupledF (t • w) = t ^ ((2 : ℝ) + 2) * quarticDecoupledF w := fun t w _ ↦ by
    rw [show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]
    simp only [quarticDecoupledF, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨Sω_pos (by norm_num) (by norm_num) hω contDiff_quarticDecoupledF hF0
    (by norm_num) quarticDecoupledF_cond_a (by norm_num) le_rfl (by norm_num)
    quarticDecoupledF_cond_b quarticDecoupledF_cond_c, ?_⟩
  exact not_bddBelow_Jω_on_Pω_nonpos_of_homogeneous contDiff_quarticDecoupledF hF0
    (by norm_num) quarticDecoupledF_cond_c hhom

/-! ### 3. Lemma 2.10 (ii) (Line 844): `[ω₁, ω₂] ⊂ (0, 1)` Exceeding `omegaMax` -/

/-- **Counterexample to Lemma 2.10 (ii) (line 844)**: when `a = -1, b = 2, c = -1, a₂ = 1,
b₂ = 2, c₂ = 1`, we have `omegaMax = 1 / 2 < 1`; the interval `[1 / 4, 3 / 4] ⊂ (0, 1)`
contains `ω = 3 / 4 > omegaMax`, where `I_{3/4}` loses coercivity (`I_{3/4}(φ, φ) < 0`) and
`J_{3/4, p}` is unbounded below on `{u ≠ 0 : P_{3/4}(u) ≤ 0}`. -/
theorem erratum_lemma_2_10_ii_outside_omegaMax :
    let a : ℝ := -1
    let b : ℝ := 2
    let c : ℝ := -1
    let a₂ : ℝ := 1
    let b₂ : ℝ := 2
    let c₂ : ℝ := 1
    let ω₁ : ℝ := 1 / 4
    let ω₂ : ℝ := 3 / 4
    let ω : ℝ := 3 / 4
    let u_diag : EnergySpace := energyMk TauCeti.realLineGaussianH2 TauCeti.realLineGaussianH2
    0 < ω₁ ∧ ω₁ < ω₂ ∧ ω₂ < 1 ∧ ω ∈ Icc ω₁ ω₂ ∧
      omegaMax a b c a₂ b₂ c₂ < ω ∧
      Iω a b c a₂ b₂ c₂ ω u_diag < 0 ∧
      ¬ BddBelow (Jωp a b c a₂ b₂ c₂ ω quarticDecoupledF 2 ''
        {u : EnergySpace | u ≠ 0 ∧ Pω a b c a₂ b₂ c₂ ω quarticDecoupledF u ≤ 0}) := by
  intro a b c a₂ b₂ c₂ ω₁ ω₂ ω u_diag
  have hI_neg : Iω a b c a₂ b₂ c₂ ω u_diag < 0 := by
    rw [Iω_eq_integral_rhoDensity]
    have hae : rhoDensity a b c a₂ b₂ c₂ ω u_diag =ᵐ[volume]
        fun x ↦ (-16 * (x ^ 2 - 3 / 8) ^ 2 - 5 / 4) * (Real.exp (-x ^ 2)) ^ 2 := by
      filter_upwards [h2ValueL_realLineGaussianH2_ae, h2DerivL_realLineGaussianH2_ae,
        h2SecondDerivL_realLineGaussianH2_ae] with x h0 h1 h2
      dsimp only [u_diag, a, b, c, a₂, b₂, c₂, ω]
      rw [rhoDensity_def, energyMk_fst, energyMk_snd, h0, h1, h2]
      ring
    rw [integral_congr_ae hae]
    have hint_eq : Integrable (fun x ↦ (-16 * (x ^ 2 - 3 / 8) ^ 2 - 5 / 4) *
        (Real.exp (-x ^ 2)) ^ 2) volume :=
      (integrable_rhoDensity a b c a₂ b₂ c₂ ω u_diag).congr hae
    have hnonpos : ∀ x : ℝ,
        (-16 * (x ^ 2 - 3 / 8) ^ 2 - 5 / 4) * (Real.exp (-x ^ 2)) ^ 2 ≤ 0 := fun x ↦ by
      nlinarith [sq_nonneg (x ^ 2 - 3 / 8), sq_nonneg (Real.exp (-x ^ 2))]
    have hsplit := integral_add_compl (s := Icc (0 : ℝ) 1) measurableSet_Icc hint_eq
    have hcompl_le : ∫ x in (Icc (0 : ℝ) 1)ᶜ,
        (-16 * (x ^ 2 - 3 / 8) ^ 2 - 5 / 4) * (Real.exp (-x ^ 2)) ^ 2 ≤ 0 :=
      setIntegral_nonpos measurableSet_Icc.compl fun x _ ↦ hnonpos x
    set c₀ := (-5 / 4 : ℝ) * (Real.exp (-1)) ^ 2
    have hc₀ : c₀ < 0 := by
      dsimp only [c₀]
      have : 0 < (Real.exp (-1)) ^ 2 := sq_pos_of_pos (Real.exp_pos _)
      linarith
    have hbox : ∫ x in Icc (0 : ℝ) 1,
        (-16 * (x ^ 2 - 3 / 8) ^ 2 - 5 / 4) * (Real.exp (-x ^ 2)) ^ 2 ≤
        ∫ _ in Icc (0 : ℝ) 1, c₀ := by
      refine setIntegral_mono_on hint_eq.integrableOn (integrableOn_const (by simp))
        measurableSet_Icc fun x hxI ↦ ?_
      have hexp : (Real.exp (-1)) ^ 2 ≤ (Real.exp (-x ^ 2)) ^ 2 :=
        (sq_le_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le).mpr
          (Real.exp_le_exp.mpr (by nlinarith [hxI.1, hxI.2]))
      dsimp only [c₀]
      nlinarith [sq_nonneg (x ^ 2 - 3 / 8)]
    have hvol : ∫ _ in Icc (0 : ℝ) 1, c₀ = c₀ := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
        sub_zero, one_smul]
    linarith
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    by norm_num [a, b, c, a₂, b₂, c₂, ω, omegaMax_def], hI_neg, ?_⟩
  have hu_ne : u_diag ≠ 0 := fun h0 ↦ by rw [h0, Iω_zero] at hI_neg; linarith
  have hN_pos : 0 < N quarticDecoupledF u_diag := by
    rw [N_def]
    have heq : (fun x ↦ radialDeriv quarticDecoupledF (jet1 u_diag x)) =
        fun x ↦ 2 * (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4 := by
      ext x
      dsimp only [u_diag]
      rw [radialDeriv_quarticDecoupledF, jet1_apply_0, jet1_apply_2, energyMk_fst, energyMk_snd]
      ring
    rw [heq, integral_const_mul]
    linarith [integral_rpow_four_realLineGaussianH2_pos]
  rintro ⟨B, hB⟩
  set t := max 1 (Real.sqrt ((4 * (|B| + 1)) / (-Iω a b c a₂ b₂ c₂ ω u_diag)))
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht_sq : (4 * (|B| + 1)) / (-Iω a b c a₂ b₂ c₂ ω u_diag) ≤ t ^ 2 := by
    have hnn : 0 ≤ (4 * (|B| + 1)) / (-Iω a b c a₂ b₂ c₂ ω u_diag) :=
      div_nonneg (by positivity) (by linarith)
    calc (4 * (|B| + 1)) / (-Iω a b c a₂ b₂ c₂ ω u_diag)
        = (Real.sqrt ((4 * (|B| + 1)) / (-Iω a b c a₂ b₂ c₂ ω u_diag))) ^ 2 :=
          (Real.sq_sqrt hnn).symm
      _ ≤ t ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg _) ht_pos.le).mpr (le_max_right _ _)
  have hN_smul : N quarticDecoupledF (t • u_diag) = t ^ 4 * N quarticDecoupledF u_diag := by
    rw [N_def, N_def, ← integral_const_mul]
    refine integral_congr_ae ((jet1_smul_ae t u_diag).mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, radialDeriv_quarticDecoupledF, radialDeriv_quarticDecoupledF]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have hK_smul : K quarticDecoupledF (t • u_diag) = t ^ 4 * K quarticDecoupledF u_diag := by
    rw [K_def, K_def, ← integral_const_mul]
    refine integral_congr_ae ((jet1_smul_ae t u_diag).mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, quarticDecoupledF, quarticDecoupledF]
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have hNK : N quarticDecoupledF u_diag = 4 * K quarticDecoupledF u_diag := by
    rw [N_def, K_def, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [radialDeriv_quarticDecoupledF, quarticDecoupledF]
    ring
  have hP_le : Pω a b c a₂ b₂ c₂ ω quarticDecoupledF (t • u_diag) ≤ 0 := by
    rw [Pω_def, Iω_smul, hN_smul]
    nlinarith [sq_pos_of_pos ht_pos, pow_pos ht_pos 4]
  have hJp_lt : Jωp a b c a₂ b₂ c₂ ω quarticDecoupledF 2 (t • u_diag) < B := by
    rw [Jωp_eq_split (by norm_num : (2 : ℝ) + 2 ≠ 0), Iω_smul, hN_smul, hK_smul, hNK]
    have hcalc : (2 : ℝ) / (2 * (2 + 2)) * (t ^ 2 * Iω a b c a₂ b₂ c₂ ω u_diag) +
        1 / (2 + 2) * (t ^ 4 * (4 * K quarticDecoupledF u_diag)) -
        t ^ 4 * K quarticDecoupledF u_diag =
        -(1 / 4) * t ^ 2 * (-Iω a b c a₂ b₂ c₂ ω u_diag) := by ring
    rw [hcalc]
    have hmul : 4 * (|B| + 1) ≤ t ^ 2 * (-Iω a b c a₂ b₂ c₂ ω u_diag) :=
      (div_le_iff₀ (by linarith)).mp ht_sq
    linarith [neg_abs_le B]
  have hmem : Jωp a b c a₂ b₂ c₂ ω quarticDecoupledF 2 (t • u_diag) ∈
      Jωp a b c a₂ b₂ c₂ ω quarticDecoupledF 2 ''
        {v : EnergySpace | v ≠ 0 ∧ Pω a b c a₂ b₂ c₂ ω quarticDecoupledF v ≤ 0} :=
    ⟨t • u_diag, ⟨smul_ne_zero ht_pos.ne' hu_ne, hP_le⟩, rfl⟩
  linarith [hB hmem]

/-! ### 4. Lemma 2.10 (iii) (Lines 846, 908–920): Non-Differentiability of `S(ω)` at `ω = 1 / 2` -/

/-- Asymmetric quartic potential `F_asym(q, r, s, t) = ((q + s)⁴ + 9 (q - s)⁴) / 4` (`p = 2`). -/
def quarticAsymF (w : R4) : ℝ :=
  ((w 0 + w 2) ^ 4 + 9 * (w 0 - w 2) ^ 4) / 4

private lemma contDiff_quarticAsymF : ContDiff ℝ 2 quarticAsymF := by
  have heq : quarticAsymF = fun w : R4 ↦
      ((coordR4 0 w + coordR4 2 w) ^ 4 + 9 * (coordR4 0 w - coordR4 2 w) ^ 4) / 4 := by
    ext w
    rfl
  rw [heq]
  exact (((((coordR4 0).contDiff.add (coordR4 2).contDiff).pow 4)).add
    (((((coordR4 0).contDiff.sub (coordR4 2).contDiff).pow 4)).const_smul (9 : ℝ))).div_const 4

private lemma hasFDerivAt_quarticAsymF (w : R4) :
    HasFDerivAt quarticAsymF
      (((w 0 + w 2) ^ 3 + 9 * (w 0 - w 2) ^ 3) • coordR4 0 +
        ((w 0 + w 2) ^ 3 - 9 * (w 0 - w 2) ^ 3) • coordR4 2) w := by
  have heq : quarticAsymF = fun y : R4 ↦
      ((coordR4 0 y + coordR4 2 y) ^ 4 + 9 * (coordR4 0 y - coordR4 2 y) ^ 4) * (1 / 4 : ℝ) := by
    ext y
    change ((y 0 + y 2) ^ 4 + 9 * (y 0 - y 2) ^ 4) / 4 =
      ((y 0 + y 2) ^ 4 + 9 * (y 0 - y 2) ^ 4) * (1 / 4)
    ring
  rw [heq]
  have hp := (((coordR4 0).hasFDerivAt (x := w)).add ((coordR4 2).hasFDerivAt (x := w))).pow 4
  have hm := ((((coordR4 0).hasFDerivAt (x := w)).sub
    ((coordR4 2).hasFDerivAt (x := w))).pow 4).const_mul (9 : ℝ)
  refine ((hp.add hm).mul_const (1 / 4 : ℝ)).congr_fderiv (by
    ext h
    simp only [add_apply, sub_apply, Pi.add_apply, Pi.sub_apply,
      smul_apply, smul_eq_mul, coordR4_apply]
    ring)

private lemma radialDeriv_quarticAsymF (w : R4) :
    radialDeriv quarticAsymF w = (w 0 + w 2) ^ 4 + 9 * (w 0 - w 2) ^ 4 := by
  rw [radialDeriv_def, (hasFDerivAt_quarticAsymF w).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, coordR4_apply]
  ring

private lemma hasFDerivAt_fderiv_quarticAsymF (w : R4) :
    HasFDerivAt (fderiv ℝ quarticAsymF)
      (((3 * (w 0 + w 2) ^ 2 + 27 * (w 0 - w 2) ^ 2) • coordR4 0 +
        (3 * (w 0 + w 2) ^ 2 - 27 * (w 0 - w 2) ^ 2) • coordR4 2).smulRight (coordR4 0) +
       ((3 * (w 0 + w 2) ^ 2 - 27 * (w 0 - w 2) ^ 2) • coordR4 0 +
        (3 * (w 0 + w 2) ^ 2 + 27 * (w 0 - w 2) ^ 2) • coordR4 2).smulRight (coordR4 2)) w := by
  have heq : fderiv ℝ quarticAsymF = fun y : R4 ↦
      ((coordR4 0 y + coordR4 2 y) ^ 3 + 9 * (coordR4 0 y - coordR4 2 y) ^ 3) • coordR4 0 +
      ((coordR4 0 y + coordR4 2 y) ^ 3 - 9 * (coordR4 0 y - coordR4 2 y) ^ 3) • coordR4 2 :=
    funext fun y ↦ (hasFDerivAt_quarticAsymF y).fderiv
  rw [heq]
  have hp := (((coordR4 0).hasFDerivAt (x := w)).add ((coordR4 2).hasFDerivAt (x := w))).pow 3
  have hm := ((((coordR4 0).hasFDerivAt (x := w)).sub
    ((coordR4 2).hasFDerivAt (x := w))).pow 3).const_mul (9 : ℝ)
  refine (((hp.add hm).smul_const (coordR4 0)).add
    ((hp.sub hm).smul_const (coordR4 2))).congr_fderiv (by
    ext h₁ h₂
    simp only [add_apply, sub_apply, Pi.add_apply, Pi.sub_apply,
      smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply]
    ring)

private lemma quarticAsymF_cond_a (w : R4) :
    ((2 : ℝ) + 2) * radialDeriv quarticAsymF w ≤ radialDeriv (radialDeriv quarticAsymF) w := by
  rw [radialDeriv_radialDeriv_eq contDiff_quarticAsymF w, radialDeriv_quarticAsymF w,
    (hasFDerivAt_fderiv_quarticAsymF w).fderiv]
  simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply]
  linarith [show (((3 * (w 0 + w 2) ^ 2 + 27 * (w 0 - w 2) ^ 2) * w 0 +
      (3 * (w 0 + w 2) ^ 2 - 27 * (w 0 - w 2) ^ 2) * w 2) * w 0 +
     ((3 * (w 0 + w 2) ^ 2 - 27 * (w 0 - w 2) ^ 2) * w 0 +
      (3 * (w 0 + w 2) ^ 2 + 27 * (w 0 - w 2) ^ 2) * w 2) * w 2) =
    3 * ((w 0 + w 2) ^ 4 + 9 * (w 0 - w 2) ^ 4) by ring]

private lemma quarticAsymF_cond_b (w : R4) :
    ‖fderiv ℝ (fderiv ℝ quarticAsymF) w‖ ≤ (216 : ℝ) * (‖w‖ ^ (2 : ℝ) + ‖w‖ ^ (2 : ℝ)) := by
  rw [(hasFDerivAt_fderiv_quarticAsymF w).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₁ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₂ ↦ ?_
  simp only [add_apply, smulRight_apply, smul_apply, smul_eq_mul, coordR4_apply, Real.norm_eq_abs]
  have hc : ∀ (i : Fin 4) (v : R4), |v i| ≤ ‖v‖ := fun i v ↦ by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have h0sq : w 0 ^ 2 ≤ ‖w‖ ^ (2 : ℝ) := by
    rw [Real.rpow_two, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hc 0 w)
  have h2sq : w 2 ^ 2 ≤ ‖w‖ ^ (2 : ℝ) := by
    rw [Real.rpow_two, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hc 2 w)
  have hw0 : |w 0| ≤ ‖w‖ := hc 0 w
  have hw2 : |w 2| ≤ ‖w‖ := hc 2 w
  have hww : |w 0| * |w 2| ≤ ‖w‖ ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq]
    exact mul_le_mul hw0 hw2 (abs_nonneg _) (norm_nonneg _)
  have hexp : ((3 * (w 0 + w 2) ^ 2 + 27 * (w 0 - w 2) ^ 2) * h₁ 0 +
      (3 * (w 0 + w 2) ^ 2 - 27 * (w 0 - w 2) ^ 2) * h₁ 2) * h₂ 0 +
    ((3 * (w 0 + w 2) ^ 2 - 27 * (w 0 - w 2) ^ 2) * h₁ 0 +
      (3 * (w 0 + w 2) ^ 2 + 27 * (w 0 - w 2) ^ 2) * h₁ 2) * h₂ 2 =
    (30 * (w 0 ^ 2 + w 2 ^ 2) - 48 * w 0 * w 2) * h₁ 0 * h₂ 0 +
      (60 * w 0 * w 2 - 24 * (w 0 ^ 2 + w 2 ^ 2)) * h₁ 2 * h₂ 0 +
      (60 * w 0 * w 2 - 24 * (w 0 ^ 2 + w 2 ^ 2)) * h₁ 0 * h₂ 2 +
      (30 * (w 0 ^ 2 + w 2 ^ 2) - 48 * w 0 * w 2) * h₁ 2 * h₂ 2 := by ring
  rw [hexp]
  have hdiag_coeff : |30 * (w 0 ^ 2 + w 2 ^ 2) - 48 * w 0 * w 2| ≤ 108 * ‖w‖ ^ (2 : ℝ) := by
    calc |30 * (w 0 ^ 2 + w 2 ^ 2) - 48 * w 0 * w 2|
        ≤ |30 * (w 0 ^ 2 + w 2 ^ 2)| + |48 * w 0 * w 2| := abs_sub _ _
      _ = 30 * (w 0 ^ 2 + w 2 ^ 2) + 48 * (|w 0| * |w 2|) := by
          rw [abs_of_nonneg (by positivity), abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 48), mul_assoc]
      _ ≤ 108 * ‖w‖ ^ (2 : ℝ) := by linarith
  have hoff_coeff : |60 * w 0 * w 2 - 24 * (w 0 ^ 2 + w 2 ^ 2)| ≤ 108 * ‖w‖ ^ (2 : ℝ) := by
    have hnn24 : 0 ≤ 24 * (w 0 ^ 2 + w 2 ^ 2) := by positivity
    calc |60 * w 0 * w 2 - 24 * (w 0 ^ 2 + w 2 ^ 2)|
        ≤ |60 * w 0 * w 2| + |24 * (w 0 ^ 2 + w 2 ^ 2)| := abs_sub _ _
      _ = 60 * (|w 0| * |w 2|) + 24 * (w 0 ^ 2 + w 2 ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60), mul_assoc,
            abs_of_nonneg hnn24]
      _ ≤ 108 * ‖w‖ ^ (2 : ℝ) := by linarith
  have h10 : |(30 * (w 0 ^ 2 + w 2 ^ 2) - 48 * w 0 * w 2) * h₁ 0 * h₂ 0| ≤
      108 * ‖w‖ ^ (2 : ℝ) * ‖h₁‖ * ‖h₂‖ := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hdiag_coeff (hc 0 h₁) (abs_nonneg _) (by positivity))
      (hc 0 h₂) (abs_nonneg _) (by positivity)
  have h12 : |(60 * w 0 * w 2 - 24 * (w 0 ^ 2 + w 2 ^ 2)) * h₁ 2 * h₂ 0| ≤
      108 * ‖w‖ ^ (2 : ℝ) * ‖h₁‖ * ‖h₂‖ := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hoff_coeff (hc 2 h₁) (abs_nonneg _) (by positivity))
      (hc 0 h₂) (abs_nonneg _) (by positivity)
  have h21 : |(60 * w 0 * w 2 - 24 * (w 0 ^ 2 + w 2 ^ 2)) * h₁ 0 * h₂ 2| ≤
      108 * ‖w‖ ^ (2 : ℝ) * ‖h₁‖ * ‖h₂‖ := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hoff_coeff (hc 0 h₁) (abs_nonneg _) (by positivity))
      (hc 2 h₂) (abs_nonneg _) (by positivity)
  have h22 : |(30 * (w 0 ^ 2 + w 2 ^ 2) - 48 * w 0 * w 2) * h₁ 2 * h₂ 2| ≤
      108 * ‖w‖ ^ (2 : ℝ) * ‖h₁‖ * ‖h₂‖ := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hdiag_coeff (hc 2 h₁) (abs_nonneg _) (by positivity))
      (hc 2 h₂) (abs_nonneg _) (by positivity)
  have htri : |(30 * (w 0 ^ 2 + w 2 ^ 2) - 48 * w 0 * w 2) * h₁ 0 * h₂ 0 +
      (60 * w 0 * w 2 - 24 * (w 0 ^ 2 + w 2 ^ 2)) * h₁ 2 * h₂ 0 +
      (60 * w 0 * w 2 - 24 * (w 0 ^ 2 + w 2 ^ 2)) * h₁ 0 * h₂ 2 +
      (30 * (w 0 ^ 2 + w 2 ^ 2) - 48 * w 0 * w 2) * h₁ 2 * h₂ 2| ≤
      |(30 * (w 0 ^ 2 + w 2 ^ 2) - 48 * w 0 * w 2) * h₁ 0 * h₂ 0| +
      |(60 * w 0 * w 2 - 24 * (w 0 ^ 2 + w 2 ^ 2)) * h₁ 2 * h₂ 0| +
      |(60 * w 0 * w 2 - 24 * (w 0 ^ 2 + w 2 ^ 2)) * h₁ 0 * h₂ 2| +
      |(30 * (w 0 ^ 2 + w 2 ^ 2) - 48 * w 0 * w 2) * h₁ 2 * h₂ 2| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have hrhs_eq : (216 : ℝ) * (‖w‖ ^ (2 : ℝ) + ‖w‖ ^ (2 : ℝ)) * ‖h₁‖ * ‖h₂‖ =
      432 * ‖w‖ ^ (2 : ℝ) * ‖h₁‖ * ‖h₂‖ := by ring
  linarith

private lemma quarticAsymF_cond_c :
    ∃ u : EnergySpace, 0 < K quarticAsymF u := by
  let u := energyMk TauCeti.realLineGaussianH2 0
  refine ⟨u, ?_⟩
  rw [K_def]
  have heq : (fun x ↦ quarticAsymF (jet1 u x)) =ᵐ[volume]
      fun x ↦ (5 / 2 : ℝ) * (h2ValueL TauCeti.realLineGaussianH2 x) ^ 4 := by
    filter_upwards [Lp.coeFn_zero ℝ (2 : ENNReal) (volume : Measure ℝ)] with x hz
    dsimp only [u]
    rw [quarticAsymF, jet1_apply_0, jet1_apply_2, energyMk_fst, energyMk_snd, map_zero, hz]
    simp only [Pi.zero_apply]
    ring
  rw [integral_congr_ae heq, integral_const_mul]
  exact mul_pos (by norm_num) integral_rpow_four_realLineGaussianH2_pos

private lemma integrable_rpow_four_h2ValueL (h : H2R) :
    Integrable (fun x ↦ h2ValueL h x ^ 4) volume := by
  refine (integrable_norm_jet1_rpow (by norm_num : (0 : ℝ) ≤ 2) (energyMk h 0)).mono'
    ((Lp.aestronglyMeasurable (h2ValueL h)).pow 4) (Eventually.of_forall fun x ↦ ?_)
  have hle : |h2ValueL h x| ≤ ‖jet1 (energyMk h 0) x‖ := by
    have hsq : |h2ValueL h x| ^ 2 ≤ ‖jet1 (energyMk h 0) x‖ ^ 2 := by
      rw [norm_sq_jet1, energyMk_fst, energyMk_snd, sq_abs]
      nlinarith [sq_nonneg (h2DerivL h x), sq_nonneg (h2ValueL (0 : H2R) x),
        sq_nonneg (h2DerivL (0 : H2R) x)]
    nlinarith [norm_nonneg (jet1 (energyMk h 0) x), abs_nonneg (h2ValueL h x)]
  rw [Real.norm_eq_abs, abs_pow, show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast]
  exact pow_le_pow_left₀ (abs_nonneg _) hle 4

private lemma errata_integrable_sq_lp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Integrable (fun x ↦ f x ^ 2) (volume : Measure ℝ) :=
  (L2.integrable_inner (𝕜 := ℝ) (μ := (volume : Measure ℝ)) f f).congr
    (Eventually.of_forall fun _ ↦ by simp only [RCLike.inner_apply, conj_trivial, sq])

private lemma errata_norm_sq_lp_eq (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def (𝕜 := ℝ)]
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, sq]

private lemma errata_integrable_h2_density (h : H2R) :
    Integrable (fun x ↦ h2ValueL h x ^ 2 + h2DerivL h x ^ 2 + h2SecondDerivL h x ^ 2) volume :=
  ((errata_integrable_sq_lp (h2ValueL h)).add (errata_integrable_sq_lp (h2DerivL h))).add
    (errata_integrable_sq_lp (h2SecondDerivL h))

private lemma errata_norm_sq_h2_eq_int (h : H2R) :
    ‖h‖ ^ 2 = ∫ x, (h2ValueL h x ^ 2 + h2DerivL h x ^ 2 + h2SecondDerivL h x ^ 2) := by
  rw [norm_sq_h2_eq, errata_norm_sq_lp_eq, errata_norm_sq_lp_eq, errata_norm_sq_lp_eq]
  have h1 := errata_integrable_sq_lp (h2ValueL h)
  have h2 := errata_integrable_sq_lp (h2DerivL h)
  have h3 := errata_integrable_sq_lp (h2SecondDerivL h)
  symm
  calc ∫ x, (h2ValueL h x ^ 2 + h2DerivL h x ^ 2 + h2SecondDerivL h x ^ 2)
      = (∫ x, (h2ValueL h x ^ 2 + h2DerivL h x ^ 2)) +
          ∫ x, h2SecondDerivL h x ^ 2 := integral_add (h1.add h2) h3
    _ = ((∫ x, h2ValueL h x ^ 2) + ∫ x, h2DerivL h x ^ 2) +
          ∫ x, h2SecondDerivL h x ^ 2 := by rw [integral_add h1 h2]

private def diagPlusH2 (h : H2R) : EnergySpace :=
  energyMk ((1 / Real.sqrt 2) • h) ((1 / Real.sqrt 2) • h)

private def diagMinusH2 (h : H2R) : EnergySpace :=
  energyMk ((1 / Real.sqrt 2) • h) (-((1 / Real.sqrt 2) • h))

private def fOfEnergy (u : EnergySpace) : H2R :=
  (1 / Real.sqrt 2) • (u.fst + u.snd)

private def gOfEnergy (u : EnergySpace) : H2R :=
  (1 / Real.sqrt 2) • (u.fst - u.snd)

private def i4H2 (h : H2R) : ℝ :=
  ∫ x, h2ValueL h x ^ 4

private lemma i4H2_nonneg (h : H2R) : 0 ≤ i4H2 h :=
  integral_nonneg fun _ ↦ by positivity

private lemma r2_sq_eq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private lemma r2_four_eq : (1 / Real.sqrt 2 : ℝ) ^ 4 = 1 / 4 := by
  calc (1 / Real.sqrt 2 : ℝ) ^ 4 = ((1 / Real.sqrt 2 : ℝ) ^ 2) ^ 2 := by ring
    _ = 1 / 4 := by rw [r2_sq_eq]; ring

private lemma Iω_diagPlusH2 (ω' : ℝ) (h : H2R) :
    Iω (-1) 1 (-1) 1 1 1 ω' (diagPlusH2 h) = (1 - ω') * ‖h‖ ^ 2 := by
  set r₂ : ℝ := 1 / Real.sqrt 2
  rw [Iω_eq_integral_rhoDensity, errata_norm_sq_h2_eq_int h, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul r₂ (h2ValueL h), Lp.coeFn_smul r₂ (h2DerivL h),
    Lp.coeFn_smul r₂ (h2SecondDerivL h)] with x h0 h1' h2'
  dsimp only [diagPlusH2]
  rw [rhoDensity_def, energyMk_fst, energyMk_snd, map_smul, map_smul, map_smul,
    h0, h1', h2']
  simp only [Pi.smul_apply, smul_eq_mul]
  have hcalc : (r₂ * h2ValueL h x) ^ 2 - -1 * (r₂ * h2DerivL h x) ^ 2 +
        1 * (r₂ * h2SecondDerivL h x) ^ 2 + (r₂ * h2ValueL h x) ^ 2 -
        -1 * (r₂ * h2DerivL h x) ^ 2 + 1 * (r₂ * h2SecondDerivL h x) ^ 2 -
        2 * ω' * (r₂ * h2ValueL h x * (r₂ * h2ValueL h x) +
          1 * (r₂ * h2DerivL h x) * (r₂ * h2DerivL h x) +
          1 * (r₂ * h2SecondDerivL h x) * (r₂ * h2SecondDerivL h x)) =
      (2 * r₂ ^ 2) * (1 - ω') *
        (h2ValueL h x ^ 2 + h2DerivL h x ^ 2 + h2SecondDerivL h x ^ 2) := by ring
  rw [hcalc, r2_sq_eq]
  ring

private lemma Iω_diagMinusH2 (ω' : ℝ) (h : H2R) :
    Iω (-1) 1 (-1) 1 1 1 ω' (diagMinusH2 h) = (1 + ω') * ‖h‖ ^ 2 := by
  set r₂ : ℝ := 1 / Real.sqrt 2
  rw [Iω_eq_integral_rhoDensity, errata_norm_sq_h2_eq_int h, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul r₂ (h2ValueL h), Lp.coeFn_smul r₂ (h2DerivL h),
    Lp.coeFn_smul r₂ (h2SecondDerivL h),
    Lp.coeFn_neg (r₂ • h2ValueL h), Lp.coeFn_neg (r₂ • h2DerivL h),
    Lp.coeFn_neg (r₂ • h2SecondDerivL h)] with x h0 h1' h2' hn0 hn1 hn2
  dsimp only [diagMinusH2]
  rw [rhoDensity_def, energyMk_fst, energyMk_snd, map_neg, map_neg, map_neg,
    map_smul, map_smul, map_smul, hn0, hn1, hn2]
  simp only [Pi.neg_apply]
  rw [h0, h1', h2']
  simp only [Pi.smul_apply, smul_eq_mul]
  have hcalc : (r₂ * h2ValueL h x) ^ 2 - -1 * (r₂ * h2DerivL h x) ^ 2 +
        1 * (r₂ * h2SecondDerivL h x) ^ 2 + (-(r₂ * h2ValueL h x)) ^ 2 -
        -1 * (-(r₂ * h2DerivL h x)) ^ 2 + 1 * (-(r₂ * h2SecondDerivL h x)) ^ 2 -
        2 * ω' * (r₂ * h2ValueL h x * -(r₂ * h2ValueL h x) +
          1 * (r₂ * h2DerivL h x) * -(r₂ * h2DerivL h x) +
          1 * (-(r₂ * h2SecondDerivL h x)) * (r₂ * h2SecondDerivL h x)) =
      (2 * r₂ ^ 2) * (1 + ω') *
        (h2ValueL h x ^ 2 + h2DerivL h x ^ 2 + h2SecondDerivL h x ^ 2) := by ring
  rw [hcalc, r2_sq_eq]
  ring

private lemma I₂_diagPlusH2 (h : H2R) :
    I₂ 1 1 (diagPlusH2 h) = (1 / 2) * ‖h‖ ^ 2 := by
  set r₂ : ℝ := 1 / Real.sqrt 2
  rw [I₂_eq_integral, errata_norm_sq_h2_eq_int h, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul r₂ (h2ValueL h), Lp.coeFn_smul r₂ (h2DerivL h),
    Lp.coeFn_smul r₂ (h2SecondDerivL h)] with x h0 h1' h2'
  dsimp only [diagPlusH2]
  rw [energyMk_fst, energyMk_snd, map_smul, map_smul, map_smul, h0, h1', h2']
  simp only [Pi.smul_apply, smul_eq_mul]
  have hcalc : r₂ * h2ValueL h x * (r₂ * h2ValueL h x) +
        1 * (r₂ * h2DerivL h x) * (r₂ * h2DerivL h x) +
        1 * (r₂ * h2SecondDerivL h x) * (r₂ * h2SecondDerivL h x) =
      r₂ ^ 2 * (h2ValueL h x ^ 2 + h2DerivL h x ^ 2 + h2SecondDerivL h x ^ 2) := by ring
  rw [hcalc, r2_sq_eq]

private lemma I₂_diagMinusH2 (h : H2R) :
    I₂ 1 1 (diagMinusH2 h) = -(1 / 2) * ‖h‖ ^ 2 := by
  set r₂ : ℝ := 1 / Real.sqrt 2
  rw [I₂_eq_integral, errata_norm_sq_h2_eq_int h, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul r₂ (h2ValueL h), Lp.coeFn_smul r₂ (h2DerivL h),
    Lp.coeFn_smul r₂ (h2SecondDerivL h),
    Lp.coeFn_neg (r₂ • h2ValueL h), Lp.coeFn_neg (r₂ • h2DerivL h),
    Lp.coeFn_neg (r₂ • h2SecondDerivL h)] with x h0 h1' h2' hn0 hn1 hn2
  dsimp only [diagMinusH2]
  rw [energyMk_fst, energyMk_snd, map_neg, map_neg, map_neg,
    map_smul, map_smul, map_smul, hn0, hn1, hn2]
  simp only [Pi.neg_apply]
  rw [h0, h1', h2']
  simp only [Pi.smul_apply, smul_eq_mul]
  have hcalc : r₂ * h2ValueL h x * -(r₂ * h2ValueL h x) +
        1 * (r₂ * h2DerivL h x) * -(r₂ * h2DerivL h x) +
        1 * -(r₂ * h2SecondDerivL h x) * (r₂ * h2SecondDerivL h x) =
      -(r₂ ^ 2) * (h2ValueL h x ^ 2 + h2DerivL h x ^ 2 + h2SecondDerivL h x ^ 2) := by ring
  rw [hcalc, r2_sq_eq]

private lemma K_diagPlusH2 (h : H2R) :
    K quarticAsymF (diagPlusH2 h) = i4H2 h := by
  set r₂ : ℝ := 1 / Real.sqrt 2
  rw [K_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul r₂ (h2ValueL h)] with x h0
  dsimp only [diagPlusH2, i4H2]
  rw [quarticAsymF, jet1_apply_0, jet1_apply_2, energyMk_fst, energyMk_snd, map_smul, h0]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hcalc : ((r₂ * h2ValueL h x + r₂ * h2ValueL h x) ^ 4 +
      9 * (r₂ * h2ValueL h x - r₂ * h2ValueL h x) ^ 4) / 4 =
      4 * r₂ ^ 4 * h2ValueL h x ^ 4 := by ring
  rw [hcalc, r2_four_eq]
  ring

private lemma K_diagMinusH2 (h : H2R) :
    K quarticAsymF (diagMinusH2 h) = 9 * i4H2 h := by
  set r₂ : ℝ := 1 / Real.sqrt 2
  dsimp only [i4H2]
  rw [K_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul r₂ (h2ValueL h), Lp.coeFn_neg (r₂ • h2ValueL h)] with x h0 hn0
  dsimp only [diagMinusH2]
  rw [quarticAsymF, jet1_apply_0, jet1_apply_2, energyMk_fst, energyMk_snd,
    map_neg, map_smul, hn0]
  simp only [Pi.neg_apply]
  rw [h0]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hcalc : ((r₂ * h2ValueL h x + -(r₂ * h2ValueL h x)) ^ 4 +
      9 * (r₂ * h2ValueL h x - -(r₂ * h2ValueL h x)) ^ 4) / 4 =
      36 * r₂ ^ 4 * h2ValueL h x ^ 4 := by ring
  rw [hcalc, r2_four_eq]
  ring

private lemma Iω_split_energy (ω' : ℝ) (u : EnergySpace) :
    Iω (-1) 1 (-1) 1 1 1 ω' u = (1 - ω') * ‖fOfEnergy u‖ ^ 2 + (1 + ω') * ‖gOfEnergy u‖ ^ 2 := by
  set r₂ : ℝ := 1 / Real.sqrt 2
  rw [Iω_eq_integral_rhoDensity, errata_norm_sq_h2_eq_int (fOfEnergy u),
    errata_norm_sq_h2_eq_int (gOfEnergy u), ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((errata_integrable_h2_density (fOfEnergy u)).const_mul (1 - ω'))
      ((errata_integrable_h2_density (gOfEnergy u)).const_mul (1 + ω'))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul r₂ (h2ValueL (u.fst + u.snd)),
    Lp.coeFn_smul r₂ (h2DerivL (u.fst + u.snd)),
    Lp.coeFn_smul r₂ (h2SecondDerivL (u.fst + u.snd)),
    Lp.coeFn_smul r₂ (h2ValueL (u.fst - u.snd)),
    Lp.coeFn_smul r₂ (h2DerivL (u.fst - u.snd)),
    Lp.coeFn_smul r₂ (h2SecondDerivL (u.fst - u.snd)),
    Lp.coeFn_add (h2ValueL u.fst) (h2ValueL u.snd),
    Lp.coeFn_add (h2DerivL u.fst) (h2DerivL u.snd),
    Lp.coeFn_add (h2SecondDerivL u.fst) (h2SecondDerivL u.snd),
    Lp.coeFn_sub (h2ValueL u.fst) (h2ValueL u.snd),
    Lp.coeFn_sub (h2DerivL u.fst) (h2DerivL u.snd),
    Lp.coeFn_sub (h2SecondDerivL u.fst) (h2SecondDerivL u.snd)] with
    x sf0 sf1 sf2 sg0 sg1 sg2 af0 af1 af2 sg0' sg1' sg2'
  dsimp only [fOfEnergy, gOfEnergy]
  rw [rhoDensity_def, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    sf0, sf1, sf2, sg0, sg1, sg2]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [map_add, map_add, map_add, map_sub, map_sub, map_sub,
    af0, af1, af2, sg0', sg1', sg2']
  simp only [Pi.add_apply, Pi.sub_apply]
  have hcalc : (1 - ω') * ((r₂ * (h2ValueL u.fst x + h2ValueL u.snd x)) ^ 2 +
        (r₂ * (h2DerivL u.fst x + h2DerivL u.snd x)) ^ 2 +
        (r₂ * (h2SecondDerivL u.fst x + h2SecondDerivL u.snd x)) ^ 2) +
      (1 + ω') * ((r₂ * (h2ValueL u.fst x - h2ValueL u.snd x)) ^ 2 +
        (r₂ * (h2DerivL u.fst x - h2DerivL u.snd x)) ^ 2 +
        (r₂ * (h2SecondDerivL u.fst x - h2SecondDerivL u.snd x)) ^ 2) =
      (2 * r₂ ^ 2) *
        (h2ValueL u.fst x ^ 2 + h2DerivL u.fst x ^ 2 + h2SecondDerivL u.fst x ^ 2 +
          h2ValueL u.snd x ^ 2 + h2DerivL u.snd x ^ 2 + h2SecondDerivL u.snd x ^ 2 -
          2 * ω' * (h2ValueL u.fst x * h2ValueL u.snd x +
            h2DerivL u.fst x * h2DerivL u.snd x +
            h2SecondDerivL u.snd x * h2SecondDerivL u.fst x)) := by ring
  rw [hcalc, r2_sq_eq]
  ring

private lemma K_split_energy (u : EnergySpace) :
    K quarticAsymF u = i4H2 (fOfEnergy u) + 9 * i4H2 (gOfEnergy u) := by
  set r₂ : ℝ := 1 / Real.sqrt 2
  dsimp only [i4H2]
  rw [K_def, ← integral_const_mul (9 : ℝ),
    ← integral_add (integrable_rpow_four_h2ValueL (fOfEnergy u))
      ((integrable_rpow_four_h2ValueL (gOfEnergy u)).const_mul 9)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul r₂ (h2ValueL (u.fst + u.snd)),
    Lp.coeFn_smul r₂ (h2ValueL (u.fst - u.snd)),
    Lp.coeFn_add (h2ValueL u.fst) (h2ValueL u.snd),
    Lp.coeFn_sub (h2ValueL u.fst) (h2ValueL u.snd)] with x sf sg af ag
  dsimp only [fOfEnergy, gOfEnergy]
  rw [quarticAsymF, jet1_apply_0, jet1_apply_2, map_smul, map_smul, sf, sg]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [map_add, map_sub, af, ag]
  simp only [Pi.add_apply, Pi.sub_apply]
  have hcalc : (r₂ * (h2ValueL u.fst x + h2ValueL u.snd x)) ^ 4 +
      9 * (r₂ * (h2ValueL u.fst x - h2ValueL u.snd x)) ^ 4 =
      4 * r₂ ^ 4 * (((h2ValueL u.fst x + h2ValueL u.snd x) ^ 4 +
        9 * (h2ValueL u.fst x - h2ValueL u.snd x) ^ 4) / 4) := by ring
  rw [hcalc, r2_four_eq]
  ring

private lemma quarticAsymF_N_eq_four_mul_K (u : EnergySpace) :
    N quarticAsymF u = 4 * K quarticAsymF u := by
  rw [N_def, K_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [radialDeriv_quarticAsymF, quarticAsymF]
  ring

private lemma quarticAsymF_K_smul (t : ℝ) (u : EnergySpace) :
    K quarticAsymF (t • u) = t ^ 4 * K quarticAsymF u := by
  rw [K_def, K_def, ← integral_const_mul]
  refine integral_congr_ae ((jet1_smul_ae t u).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, quarticAsymF, quarticAsymF]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private lemma quarticAsymF_N_smul (t : ℝ) (u : EnergySpace) :
    N quarticAsymF (t • u) = t ^ 4 * N quarticAsymF u := by
  rw [quarticAsymF_N_eq_four_mul_K, quarticAsymF_N_eq_four_mul_K, quarticAsymF_K_smul]
  ring

private lemma quarticAsymF_J_split (ω' : ℝ) (u : EnergySpace) :
    Jωp (-1) 1 (-1) 1 1 1 ω' quarticAsymF 2 u = (1 / 4) * Iω (-1) 1 (-1) 1 1 1 ω' u := by
  rw [Jωp_eq_split (by norm_num : (2 : ℝ) + 2 ≠ 0), quarticAsymF_N_eq_four_mul_K]
  ring

private lemma quarticAsymF_I4_le (h : H2R) :
    16 * (9 * Sω (-1) 1 (-1) 1 1 1 0 quarticAsymF) * i4H2 h ≤ ‖h‖ ^ 4 := by
  rcases (i4H2_nonneg h).eq_or_lt with hI4_zero | hI4_pos
  · rw [← hI4_zero, mul_zero]
    positivity
  · have hω0 : |(0 : ℝ)| < omegaMax (-1) 1 (-1) 1 1 1 := by
      norm_num [omegaMax_def]
    have hF0 : quarticAsymF 0 = 0 := by simp [quarticAsymF]
    have hh_ne : h ≠ 0 := by
      intro h0
      have : i4H2 h = 0 := by
        dsimp only [i4H2]
        rw [h0, map_zero]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ (2 : ENNReal) (volume : Measure ℝ)] with x hx
        rw [hx, Pi.zero_apply]
        norm_num
      linarith
    have hnorm_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh_ne)
    let dm : EnergySpace := diagMinusH2 h
    have hI_dm : Iω (-1) 1 (-1) 1 1 1 0 dm = ‖h‖ ^ 2 := by
      rw [Iω_diagMinusH2]
      ring
    have hdm_ne : dm ≠ 0 := by
      intro h0
      have : Iω (-1) 1 (-1) 1 1 1 0 dm = 0 := by rw [h0, Iω_zero]
      linarith
    have hN_dm : N quarticAsymF dm = 36 * i4H2 h := by
      rw [quarticAsymF_N_eq_four_mul_K, K_diagMinusH2]
      ring
    set t : ℝ := Real.sqrt (‖h‖ ^ 2 / (36 * i4H2 h))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hnorm_pos (by positivity))
    have ht_sq : t ^ 2 = ‖h‖ ^ 2 / (36 * i4H2 h) :=
      Real.sq_sqrt (div_nonneg hnorm_pos.le (by positivity))
    have hP0 : Pω (-1) 1 (-1) 1 1 1 0 quarticAsymF (t • dm) ≤ 0 := by
      rw [Pω_def, Iω_smul, hI_dm, quarticAsymF_N_smul, hN_dm]
      have heq : t ^ 2 * ‖h‖ ^ 2 - t ^ 4 * (36 * i4H2 h) =
          t ^ 2 * (‖h‖ ^ 2 - t ^ 2 * (36 * i4H2 h)) := by ring
      rw [heq, ht_sq, div_mul_cancel₀ _ (by positivity), sub_self, mul_zero]
    have hS_le := Sω_le_Jωp_of_Pω_le_zero (by norm_num) (by norm_num) hω0
      contDiff_quarticAsymF hF0 (by norm_num) quarticAsymF_cond_a (by norm_num) le_rfl
      (by norm_num) quarticAsymF_cond_b (smul_ne_zero ht_pos.ne' hdm_ne) hP0
    rw [quarticAsymF_J_split, Iω_smul, hI_dm, ht_sq] at hS_le
    have hS_le' : Sω (-1) 1 (-1) 1 1 1 0 quarticAsymF ≤ ‖h‖ ^ 4 / (144 * i4H2 h) := by
      calc Sω (-1) 1 (-1) 1 1 1 0 quarticAsymF
          ≤ 1 / 4 * (‖h‖ ^ 2 / (36 * i4H2 h) * ‖h‖ ^ 2) := hS_le
        _ = ‖h‖ ^ 4 / (144 * i4H2 h) := by ring
    have hc₀_le : 9 * Sω (-1) 1 (-1) 1 1 1 0 quarticAsymF ≤ ‖h‖ ^ 4 / (16 * i4H2 h) := by
      calc 9 * Sω (-1) 1 (-1) 1 1 1 0 quarticAsymF
          ≤ 9 * (‖h‖ ^ 4 / (144 * i4H2 h)) := by linarith
        _ = ‖h‖ ^ 4 / (16 * i4H2 h) := by ring
    have hmul := (le_div_iff₀ (by positivity : 0 < 16 * i4H2 h)).mp hc₀_le
    linarith

/-- **Counterexample to Lemma 2.10 (iii) (lines 846, 908–920)**: for `a = c = -1`,
`b = a₂ = b₂ = c₂ = 1`, the asymmetric `4`-homogeneous potential
`quarticAsymF(q, r, s, t) = ((q + s)⁴ + 9 (q - s)⁴) / 4` (`p = 2`), and wave speed `ω = 1 / 2`
(satisfying `0 < |ω| < omegaMax = 1`), there exist two ground states `u₁, u₂ ∈ G_{1/2}` with
`I₂(u₁) ≠ I₂(u₂)`, and hence `ω' ↦ S(ω')` is not differentiable at `ω = 1 / 2`. -/
theorem erratum_lemma_2_10_iii_nondifferentiable :
    let a : ℝ := -1
    let b : ℝ := 1
    let c : ℝ := -1
    let a₂ : ℝ := 1
    let b₂ : ℝ := 1
    let c₂ : ℝ := 1
    let ω : ℝ := 1 / 2
    0 < |ω| ∧ |ω| < omegaMax a b c a₂ b₂ c₂ ∧
    (∃ u₁ u₂ : EnergySpace,
      u₁ ∈ groundStateSet a b c a₂ b₂ c₂ ω quarticAsymF ∧
      u₂ ∈ groundStateSet a b c a₂ b₂ c₂ ω quarticAsymF ∧
      I₂ b b₂ u₂ ≠ I₂ b b₂ u₁) ∧
    ¬ DifferentiableAt ℝ (fun ω' ↦ Sω a b c a₂ b₂ c₂ ω' quarticAsymF) ω := by
  intro a b c a₂ b₂ c₂ ω
  have hω_pos : 0 < |ω| := by norm_num [ω]
  have hω : |ω| < omegaMax a b c a₂ b₂ c₂ := by
    norm_num [a, b, c, a₂, b₂, c₂, ω, omegaMax_def]
  have hω0 : |(0 : ℝ)| < omegaMax a b c a₂ b₂ c₂ := by
    norm_num [a, b, c, a₂, b₂, c₂, omegaMax_def]
  have hF0 : quarticAsymF 0 = 0 := by simp [quarticAsymF]
  refine ⟨hω_pos, hω, ?_⟩
  have hS0_pos : 0 < Sω a b c a₂ b₂ c₂ 0 quarticAsymF :=
    Sω_pos (by norm_num) (by norm_num) hω0 contDiff_quarticAsymF hF0
      (by norm_num) quarticAsymF_cond_a (by norm_num) le_rfl (by norm_num)
      quarticAsymF_cond_b quarticAsymF_cond_c
  set c₀ : ℝ := 9 * Sω a b c a₂ b₂ c₂ 0 quarticAsymF
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨u₀, hu₀⟩ := nonempty_groundStateSet (by norm_num) (by norm_num) hω0
    contDiff_quarticAsymF hF0 (by norm_num) quarticAsymF_cond_a (by norm_num) le_rfl
    (by norm_num) quarticAsymF_cond_b quarticAsymF_cond_c
  obtain ⟨_, hJu₀, hPu₀⟩ := (mem_groundStateSet_iff _ _ _ _ _ _ _ _ _).mp hu₀
  set f₀ := fOfEnergy u₀
  set g₀ := gOfEnergy u₀
  have hI0_u₀ : Iω a b c a₂ b₂ c₂ 0 u₀ = 4 * Sω a b c a₂ b₂ c₂ 0 quarticAsymF := by
    rw [← hJu₀, ← Jωp_eq_Jω_of_Pω_eq_zero (p := 2) hPu₀, quarticAsymF_J_split]
    ring
  have hN0_u₀ : N quarticAsymF u₀ = Iω a b c a₂ b₂ c₂ 0 u₀ := by
    rw [Pω_def] at hPu₀; linarith
  have hK0_u₀ : i4H2 f₀ + 9 * i4H2 g₀ = Sω a b c a₂ b₂ c₂ 0 quarticAsymF := by
    have h4 : 4 * (i4H2 f₀ + 9 * i4H2 g₀) = 4 * Sω a b c a₂ b₂ c₂ 0 quarticAsymF := by
      rw [← K_split_energy, ← quarticAsymF_N_eq_four_mul_K, hN0_u₀, hI0_u₀]
    linarith
  have hnorm0_u₀ : ‖f₀‖ ^ 2 + ‖g₀‖ ^ 2 = 4 * Sω a b c a₂ b₂ c₂ 0 quarticAsymF := by
    have h1 := Iω_split_energy 0 u₀
    simp only [sub_zero, add_zero, one_mul] at h1
    linarith
  have hf₀_norm : ‖f₀‖ = 0 := by
    have hb1 := quarticAsymF_I4_le f₀
    have hb2 := quarticAsymF_I4_le g₀
    have hlhs : 16 * c₀ * (i4H2 f₀ + 9 * i4H2 g₀) = 9 * (‖f₀‖ ^ 2 + ‖g₀‖ ^ 2) ^ 2 := by
      rw [hK0_u₀, hnorm0_u₀]
      dsimp only [c₀]
      ring
    have hrhs : 16 * c₀ * (i4H2 f₀ + 9 * i4H2 g₀) ≤ ‖f₀‖ ^ 4 + 9 * ‖g₀‖ ^ 4 := by
      calc 16 * c₀ * (i4H2 f₀ + 9 * i4H2 g₀)
          = 16 * c₀ * i4H2 f₀ + 9 * (16 * c₀ * i4H2 g₀) := by ring
        _ ≤ ‖f₀‖ ^ 4 + 9 * ‖g₀‖ ^ 4 := by linarith
    have hsq_le : 8 * (‖f₀‖ ^ 2) ^ 2 + 18 * ‖f₀‖ ^ 2 * ‖g₀‖ ^ 2 ≤ 0 := by
      linarith [show 9 * (‖f₀‖ ^ 2 + ‖g₀‖ ^ 2) ^ 2 =
          9 * (‖f₀‖ ^ 2) ^ 2 + 18 * ‖f₀‖ ^ 2 * ‖g₀‖ ^ 2 + 9 * (‖g₀‖ ^ 2) ^ 2 by ring,
        show ‖f₀‖ ^ 4 = (‖f₀‖ ^ 2) ^ 2 by ring,
        show ‖g₀‖ ^ 4 = (‖g₀‖ ^ 2) ^ 2 by ring]
    have hnonneg1 : 0 ≤ 18 * ‖f₀‖ ^ 2 * ‖g₀‖ ^ 2 := by positivity
    have hpow_le : (‖f₀‖ ^ 2) ^ 2 ≤ 0 := by linarith
    have hpow_eq : (‖f₀‖ ^ 2) ^ 2 = 0 := le_antisymm hpow_le (sq_nonneg _)
    have hsq_eq : ‖f₀‖ ^ 2 = 0 := sq_eq_zero_iff.mp hpow_eq
    exact sq_eq_zero_iff.mp hsq_eq
  have hf₀_I4 : i4H2 f₀ = 0 := by
    have hb := quarticAsymF_I4_le f₀
    rw [hf₀_norm, zero_pow (by norm_num)] at hb
    exact le_antisymm (nonpos_of_mul_nonpos_right hb (by positivity)) (i4H2_nonneg f₀)
  have hg₀_norm_sq : ‖g₀‖ ^ 2 = 4 * c₀ / 9 := by
    rw [hf₀_norm, zero_pow (by norm_num), zero_add] at hnorm0_u₀
    dsimp only [c₀]
    linarith
  have hg₀_I4 : i4H2 g₀ = c₀ / 81 := by
    rw [hf₀_I4, zero_add] at hK0_u₀
    dsimp only [c₀]
    linarith
  let u₁ : EnergySpace := (3 / Real.sqrt 2) • diagPlusH2 g₀
  let u₂ : EnergySpace := Real.sqrt (3 / 2) • diagMinusH2 g₀
  have hu₁_I : Iω a b c a₂ b₂ c₂ ω u₁ = c₀ := by
    dsimp only [u₁]
    rw [Iω_smul, Iω_diagPlusH2, hg₀_norm_sq, div_pow, Real.sq_sqrt (by norm_num)]
    dsimp only [ω]
    ring
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    have : Iω a b c a₂ b₂ c₂ ω u₁ = 0 := by rw [h0, Iω_zero]
    linarith
  have hu₁_K : K quarticAsymF u₁ = c₀ / 4 := by
    dsimp only [u₁]
    rw [quarticAsymF_K_smul, K_diagPlusH2, hg₀_I4]
    have hp4 : (3 / Real.sqrt 2 : ℝ) ^ 4 = 81 / 4 := by
      rw [div_pow, show (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]
      ring
    rw [hp4]
    ring
  have hu₁_P : Pω a b c a₂ b₂ c₂ ω quarticAsymF u₁ = 0 := by
    rw [Pω_def, hu₁_I, quarticAsymF_N_eq_four_mul_K, hu₁_K]
    ring
  have hu₁_J : Jω a b c a₂ b₂ c₂ ω quarticAsymF u₁ = Sω a b c a₂ b₂ c₂ ω quarticAsymF := by
    have hle : Sω a b c a₂ b₂ c₂ ω quarticAsymF ≤ Jω a b c a₂ b₂ c₂ ω quarticAsymF u₁ := by
      rw [← Jωp_eq_Jω_of_Pω_eq_zero (p := 2) hu₁_P]
      exact Sω_le_Jωp_of_Pω_le_zero (by norm_num) (by norm_num) hω contDiff_quarticAsymF hF0
        (by norm_num) quarticAsymF_cond_a (by norm_num) le_rfl (by norm_num) quarticAsymF_cond_b
        hu₁_ne hu₁_P.le
    have hge : Jω a b c a₂ b₂ c₂ ω quarticAsymF u₁ ≤ Sω a b c a₂ b₂ c₂ ω quarticAsymF := by
      have hne : {v : EnergySpace | v ≠ 0 ∧ Pω a b c a₂ b₂ c₂ ω quarticAsymF v ≤ 0}.Nonempty :=
        ⟨u₁, hu₁_ne, hu₁_P.le⟩
      have hS_lower : c₀ / 4 ≤ Sω a b c a₂ b₂ c₂ ω quarticAsymF := by
        rw [(lemma_2_3_ii (by norm_num) (by norm_num) hω contDiff_quarticAsymF hF0
          (by norm_num) quarticAsymF_cond_a (by norm_num) le_rfl (by norm_num)
          quarticAsymF_cond_b quarticAsymF_cond_c).2]
        refine le_csInf (hne.image _) ?_
        rintro _ ⟨v, ⟨hv_ne, hv_P⟩, rfl⟩
        rw [quarticAsymF_J_split]
        have hIv_pos : 0 < Iω a b c a₂ b₂ c₂ ω v :=
          Iω_pos_of_ne_zero (by norm_num) (by norm_num) hω hv_ne
        have hIv_le_N : Iω a b c a₂ b₂ c₂ ω v ≤ N quarticAsymF v := by
          rw [Pω_def] at hv_P; linarith
        have hI_val : Iω a b c a₂ b₂ c₂ ω v =
            (1 / 2) * ‖fOfEnergy v‖ ^ 2 + (3 / 2) * ‖gOfEnergy v‖ ^ 2 := by
          rw [Iω_split_energy]
          dsimp only [ω]
          ring
        have h16 : 16 * c₀ * Iω a b c a₂ b₂ c₂ ω v ≤ 16 * (Iω a b c a₂ b₂ c₂ ω v) ^ 2 := by
          calc 16 * c₀ * Iω a b c a₂ b₂ c₂ ω v
              ≤ 16 * c₀ * N quarticAsymF v := mul_le_mul_of_nonneg_left hIv_le_N (by positivity)
            _ = 4 * (16 * c₀ * i4H2 (fOfEnergy v)) + 36 * (16 * c₀ * i4H2 (gOfEnergy v)) := by
                rw [quarticAsymF_N_eq_four_mul_K, K_split_energy]; ring
            _ ≤ 4 * ‖fOfEnergy v‖ ^ 4 + 36 * ‖gOfEnergy v‖ ^ 4 := by
                linarith [quarticAsymF_I4_le (fOfEnergy v), quarticAsymF_I4_le (gOfEnergy v)]
            _ ≤ 4 * (‖fOfEnergy v‖ ^ 2) ^ 2 + 24 * ‖fOfEnergy v‖ ^ 2 * ‖gOfEnergy v‖ ^ 2 +
                  36 * (‖gOfEnergy v‖ ^ 2) ^ 2 := by
                nlinarith [sq_nonneg (‖fOfEnergy v‖ ^ 2), sq_nonneg (‖gOfEnergy v‖ ^ 2)]
            _ = 16 * (Iω a b c a₂ b₂ c₂ ω v) ^ 2 := by rw [hI_val]; ring
        have hc_le_I : c₀ ≤ Iω a b c a₂ b₂ c₂ ω v := by nlinarith
        linarith
      have heq : Jω a b c a₂ b₂ c₂ ω quarticAsymF u₁ = c₀ / 4 := by
        rw [← Jωp_eq_Jω_of_Pω_eq_zero (p := 2) hu₁_P, quarticAsymF_J_split, hu₁_I]
        ring
      linarith
    linarith
  have hu₁_mem : u₁ ∈ groundStateSet a b c a₂ b₂ c₂ ω quarticAsymF :=
    (mem_groundStateSet_iff _ _ _ _ _ _ _ _ _).mpr ⟨hu₁_ne, hu₁_J, hu₁_P⟩
  have hu₂_I : Iω a b c a₂ b₂ c₂ ω u₂ = c₀ := by
    dsimp only [u₂]
    rw [Iω_smul, Iω_diagMinusH2, hg₀_norm_sq, Real.sq_sqrt (by norm_num)]
    dsimp only [ω]
    ring
  have hu₂_ne : u₂ ≠ 0 := by
    intro h0
    have : Iω a b c a₂ b₂ c₂ ω u₂ = 0 := by rw [h0, Iω_zero]
    linarith
  have hu₂_K : K quarticAsymF u₂ = c₀ / 4 := by
    dsimp only [u₂]
    rw [quarticAsymF_K_smul, K_diagMinusH2, hg₀_I4]
    have hp4 : (Real.sqrt (3 / 2 : ℝ)) ^ 4 = 9 / 4 := by
      rw [show (Real.sqrt (3 / 2 : ℝ)) ^ 4 = ((Real.sqrt (3 / 2 : ℝ)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]
      ring
    rw [hp4]
    ring
  have hu₂_P : Pω a b c a₂ b₂ c₂ ω quarticAsymF u₂ = 0 := by
    rw [Pω_def, hu₂_I, quarticAsymF_N_eq_four_mul_K, hu₂_K]
    ring
  have hu₂_J : Jω a b c a₂ b₂ c₂ ω quarticAsymF u₂ = Sω a b c a₂ b₂ c₂ ω quarticAsymF := by
    have hle : Sω a b c a₂ b₂ c₂ ω quarticAsymF ≤ Jω a b c a₂ b₂ c₂ ω quarticAsymF u₂ := by
      rw [← Jωp_eq_Jω_of_Pω_eq_zero (p := 2) hu₂_P]
      exact Sω_le_Jωp_of_Pω_le_zero (by norm_num) (by norm_num) hω contDiff_quarticAsymF hF0
        (by norm_num) quarticAsymF_cond_a (by norm_num) le_rfl (by norm_num) quarticAsymF_cond_b
        hu₂_ne hu₂_P.le
    have heq : Jω a b c a₂ b₂ c₂ ω quarticAsymF u₂ = Jω a b c a₂ b₂ c₂ ω quarticAsymF u₁ := by
      rw [← Jωp_eq_Jω_of_Pω_eq_zero (p := 2) hu₂_P, ← Jωp_eq_Jω_of_Pω_eq_zero (p := 2) hu₁_P,
        quarticAsymF_J_split, quarticAsymF_J_split, hu₂_I, hu₁_I]
    linarith
  have hu₂_mem : u₂ ∈ groundStateSet a b c a₂ b₂ c₂ ω quarticAsymF :=
    (mem_groundStateSet_iff _ _ _ _ _ _ _ _ _).mpr ⟨hu₂_ne, hu₂_J, hu₂_P⟩
  have hI₂_u₁ : I₂ b b₂ u₁ = c₀ := by
    dsimp only [u₁]
    rw [I₂_smul, I₂_diagPlusH2, hg₀_norm_sq, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hI₂_u₂ : I₂ b b₂ u₂ = -(1 / 3) * c₀ := by
    dsimp only [u₂]
    rw [I₂_smul, I₂_diagMinusH2, hg₀_norm_sq, Real.sq_sqrt (by norm_num)]
    ring
  have hI₂_distinct : I₂ b b₂ u₂ ≠ I₂ b b₂ u₁ := by
    rw [hI₂_u₁, hI₂_u₂]
    linarith
  refine ⟨⟨u₁, u₂, hu₁_mem, hu₂_mem, hI₂_distinct⟩, fun hdiff ↦ ?_⟩
  have hd1 := lemma_2_10_iii_deriv_of_differentiableAt (by norm_num) (by norm_num) hω
    contDiff_quarticAsymF hF0 (by norm_num) quarticAsymF_cond_a (by norm_num) le_rfl
    (by norm_num) quarticAsymF_cond_b hu₁_mem hdiff
  have hd2 := lemma_2_10_iii_deriv_of_differentiableAt (by norm_num) (by norm_num) hω
    contDiff_quarticAsymF hF0 (by norm_num) quarticAsymF_cond_a (by norm_num) le_rfl
    (by norm_num) quarticAsymF_cond_b hu₂_mem hdiff
  apply hI₂_distinct
  linarith

end Papers.arxiv_2502_15106


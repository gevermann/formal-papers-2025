module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djalil Chafaï, Max Fathi, Nikita Simonov,
   "On the cutoff phenomenon for fast diffusion and porous medium equations", arXiv:2503.11770,
   https://arxiv.org/abs/2503.11770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2503_11770.BarenblattAsymptotics
public import Papers.arxiv_2503_11770.BarenblattMoments
public import Papers.arxiv_2503_11770.Defs
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.MultivariateT.PDF
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Multivariate Student-t and Projected Spherical Identifications for Barenblatt Profiles

Formalization of Remark 3.2 and Remark 4.3 from Djalil Chafaï, Max Fathi, and Nikita Simonov,
*On the cutoff phenomenon for fast diffusion and porous medium equations*
(`arXiv:2503.11770v2`, `cutfast-arxiv2.tex`), together with historical `v1` counterexamples
documented in `README.md#formalization-notes`, proved under standard Lean axioms.

## Main declarations

- Multivariate Student $t$-distribution (Remark 3.2):
  `fullSpaceBarenblatt_eq_multivariateTPDFReal`,
  `withDensity_fullSpaceBarenblatt_eq_multivariateTMeasure`,
  `fullSpaceBarenblatt_student_secondMoment`,
  `tendsto_studentScaleSq_criticalSobolev`.
- Projected spherical distribution (Remark 4.3):
  `projectedSphereBarenblattDensity`,
  `projectedSphereBarenblattDensity_eq_compactBarenblatt`,
  `projectedSphereBarenblattDensity_flat_ball`,
  `integral_projectedSphereBarenblattDensity_eq_one`,
  `uniformSphereMeasure_map_take_eq_withDensity`,
  `stdGaussian_map_sphereDirection_take_eq_withDensity`.
- Historical `v1` counterexamples (corrected in `cutfast-arxiv2.tex` `v2`):
  `erratum_eqBac_not_integrable_of_pos`, `erratum_eqBac_not_integrable_of_neg`,
  `erratum_rkSpherical_const_ne_one`.
-/

@[expose] public section

public noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_11770

/-! ### Multivariate Student-t identification (`\label{rk:student}`) -/

private lemma rpow_scale_balance {c₁ A p q : ℝ}
    (hc₁ : 0 < c₁) (hA : 0 < A) (hp : p ≠ 0) (h2pq : 2 * p - q ≠ 0) :
    c₁ * ((c₁ / A) ^ ((2 * p - q) / (2 * p))) ^ (-(q / (2 * p - q))) =
      ((c₁ / A) ^ ((2 * p - q) / (2 * p))) * A := by
  rw [← rpow_mul (by positivity),
    show (2 * p - q) / (2 * p) * -(q / (2 * p - q)) = -(q / (2 * p)) by field_simp [h2pq, hp],
    div_rpow hc₁.le hA.le, div_eq_mul_inv, ← rpow_neg hA.le, ← mul_assoc]
  have h1 : c₁ * c₁ ^ (-(q / (2 * p))) = c₁ ^ ((2 * p - q) / (2 * p)) := by
    nth_rw 1 [← rpow_one c₁]; rw [← rpow_add hc₁]; congr 1; field_simp [hp]; ring
  have h2 : A ^ (-(-(q / (2 * p)))) = A ^ (-((2 * p - q) / (2 * p))) * A := by
    nth_rw 3 [← rpow_one A]; rw [← rpow_add hA]; congr 1; field_simp [hp]; ring
  rw [h1, h2, ← mul_assoc, rpow_neg hA.le, ← div_eq_mul_inv, ← div_rpow hc₁.le hA.le]

/-- An isotropic centered multivariate Student $t$-density with $\nu > 0$ degrees of freedom
and scale $\sigma^2 I_d$ ($\sigma > 0$) coincides pointwise with `fullSpaceBarenblatt` of shape
$p = (\nu + d)/2$ (`\label{rk:student}`). -/
theorem fullSpaceBarenblatt_eq_multivariateTPDFReal {d : ℕ} {ν σ : ℝ}
    (hd : 1 ≤ d) (hν : 0 < ν) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    let p := (ν + (d : ℝ)) / 2
    let b := (fullSpaceBarenblattConst d p 1 / (ν * σ ^ 2)) ^ ((2 * p - (d : ℝ)) / (2 * p))
    fullSpaceBarenblatt d p b x =
      TauCeti.Probability.multivariateTPDFReal 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
        ν x := by
  intro p b; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hp : (d : ℝ) / 2 < p := by dsimp only [p]; linarith
  have hp0 : 0 < p := by linarith
  have h2pd : 2 * p - (d : ℝ) = ν := by dsimp only [p]; ring
  have hc1 := fullSpaceBarenblattConst_pos hp zero_lt_one
  have hb : 0 < b := rpow_pos_of_pos (div_pos hc1 (by positivity)) _
  have hc1_eq : fullSpaceBarenblattConst d p 1 =
      (π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / Gamma p) ^ (2 / (2 * p - (d : ℝ))) := by
    simpa using fullSpaceBarenblattConst_of_ne (d := d) (p := p) (b := 1) (by linarith)
  have hcb : fullSpaceBarenblattConst d p b = b * (ν * σ ^ 2) := by
    rw [fullSpaceBarenblattConst_of_ne (d := d) (p := p) (b := b) (by linarith),
      div_mul_eq_div_div_swap, div_rpow (by positivity) (rpow_nonneg hb.le _),
      ← hc1_eq, ← rpow_mul hb.le, div_eq_mul_inv, ← rpow_neg hb.le,
      show -((d : ℝ) / 2 * (2 / (2 * p - (d : ℝ)))) = -((d : ℝ) / (2 * p - (d : ℝ))) by ring]
    exact rpow_scale_balance hc1 (by positivity) hp0.ne' (by linarith)
  have hS : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  rw [fullSpaceBarenblatt_def, TauCeti.Probability.multivariateTPDFReal_of_posDef 0 hν hS,
    Fintype.card_fin]
  have hquad : ⟪x - 0, (((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹).toEuclideanLin (x - 0)⟫ =
      ‖x‖ ^ 2 / σ ^ 2 := by
    have hinv : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
        (σ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      simpa [Units.smul_def] using Matrix.inv_smul' (1 : Matrix (Fin d) (Fin d) ℝ)
        (Units.mk0 (σ ^ 2) (sq_pos_of_pos hσ).ne') (by simp)
    have hid : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
      ext i; simp [Matrix.toEuclideanLin]
    rw [sub_zero, hinv, map_smul, LinearMap.smul_apply, hid, inner_smul_right,
      real_inner_self_eq_norm_sq, div_eq_inv_mul]
  have hdet : √(((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) = σ ^ d := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul, mul_comm 2 d,
      pow_mul, sqrt_sq (pow_nonneg hσ.le d)]
  have hbase_lhs : fullSpaceBarenblattConst d p b + b * ‖x‖ ^ 2 =
      fullSpaceBarenblattConst d p b * (1 + ‖x‖ ^ 2 / (ν * σ ^ 2)) := by
    rw [hcb]; field_simp [hν.ne', hσ.ne']
  rw [hquad, hdet, hbase_lhs, mul_rpow (fullSpaceBarenblattConst_pos hp hb).le (by positivity)]
  have hpref : (fullSpaceBarenblattConst d p b) ^ (-p) =
      Gamma ((ν + (d : ℝ)) / 2) / (Gamma (ν / 2) * (ν * π) ^ ((d : ℝ) / 2) * σ ^ d) := by
    rw [hcb, mul_rpow hb.le (by positivity)]
    have hbp : b ^ (-p) =
        (fullSpaceBarenblattConst d p 1 / (ν * σ ^ 2)) ^ (-((2 * p - (d : ℝ)) / 2)) := by
      dsimp only [b]; rw [← rpow_mul (by positivity)]; congr 1; field_simp [hp0.ne']
    rw [hbp, div_rpow (by positivity) (by positivity), hc1_eq, ← rpow_mul (by positivity),
      show 2 / (2 * p - (d : ℝ)) * -((2 * p - (d : ℝ)) / 2) = -1 by field_simp [h2pd, hν.ne'],
      rpow_neg_one, inv_div, div_eq_mul_inv, ← rpow_neg (by positivity), neg_neg,
      mul_assoc, ← rpow_add (by positivity),
      show (2 * p - (d : ℝ)) / 2 + -p = -((d : ℝ) / 2) by ring,
      rpow_neg (by positivity), mul_rpow hν.le pi_nonneg, mul_rpow hν.le (sq_nonneg σ),
      ← rpow_natCast σ 2, ← rpow_mul hσ.le, Nat.cast_ofNat, div_mul_eq_mul_div,
      show 2 * ((d : ℝ) / 2) = (d : ℝ) by ring, rpow_natCast,
      show p = (ν + (d : ℝ)) / 2 from rfl,
      show p - (d : ℝ) / 2 = ν / 2 by dsimp only [p]; ring]; field_simp
  rw [hpref, div_div]; congr 2; ring

/-- Measure-level equality of the full-space Barenblatt law and the centered isotropic
multivariate Student $t$-distribution `TauCeti.Probability.multivariateTMeasure`
(`\label{rk:student}`). -/
theorem withDensity_fullSpaceBarenblatt_eq_multivariateTMeasure {d : ℕ} {ν σ : ℝ}
    (hd : 1 ≤ d) (hν : 0 < ν) (hσ : 0 < σ) :
    let p := (ν + (d : ℝ)) / 2
    let b := (fullSpaceBarenblattConst d p 1 / (ν * σ ^ 2)) ^ ((2 * p - (d : ℝ)) / (2 * p))
    volume.withDensity (fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (fullSpaceBarenblatt d p b x)) =
      TauCeti.Probability.multivariateTMeasure 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) ν := by
  intro p b
  have hS : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  rw [TauCeti.Probability.multivariateTMeasure_eq_withDensity 0 hν hS]
  congr 1; funext x
  rw [TauCeti.Probability.multivariateTPDF_eq_ofReal,
    fullSpaceBarenblatt_eq_multivariateTPDFReal hd hν hσ x]

/-- Isotropic Student $t$-covariance trace identity (`\eqref{eq:x0Sigma}`, `\label{rk:student}`):
for $\nu > 2$, the second moment of `multivariateTMeasure 0 (σ² I_d) ν` equals
$\mathrm{Tr}(\frac{\nu}{\nu - 2} \sigma^2 I_d) = d \frac{\nu}{\nu - 2} \sigma^2$. -/
theorem fullSpaceBarenblatt_student_secondMoment {d : ℕ} {ν σ : ℝ}
    (hd : 1 ≤ d) (hν : 2 < ν) (hσ : 0 < σ) :
    let p := (ν + (d : ℝ)) / 2
    let b := (fullSpaceBarenblattConst d p 1 / (ν * σ ^ 2)) ^ ((2 * p - (d : ℝ)) / (2 * p))
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 * fullSpaceBarenblatt d p b x =
      (d : ℝ) * (ν / (ν - 2)) * σ ^ 2 := by
  intro p b
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hν0 : 0 < ν := by linarith
  have hp : (d : ℝ) / 2 + 1 < p := by dsimp only [p]; linarith
  have hp0 : 0 < p := by linarith
  have h2pd : 2 * p - (d : ℝ) = ν := by dsimp only [p]; ring
  have hc1 := fullSpaceBarenblattConst_pos (by linarith : (d : ℝ) / 2 < p) zero_lt_one
  have hb : 0 < b := rpow_pos_of_pos (div_pos hc1 (by positivity)) _
  have hc1_eq : fullSpaceBarenblattConst d p 1 =
      (π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / Gamma p) ^ (2 / (2 * p - (d : ℝ))) := by
    simpa using fullSpaceBarenblattConst_of_ne (d := d) (p := p) (b := 1) (by linarith)
  have hcb : fullSpaceBarenblattConst d p b = b * (ν * σ ^ 2) := by
    have hnum_nn : 0 ≤ π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / Gamma p :=
      div_nonneg (mul_nonneg (rpow_nonneg pi_nonneg _) (Gamma_pos_of_pos (by linarith)).le)
        (Gamma_pos_of_pos hp0).le
    rw [fullSpaceBarenblattConst_of_ne (d := d) (p := p) (b := b) (by linarith),
      div_mul_eq_div_div_swap, div_rpow hnum_nn (rpow_nonneg hb.le _),
      ← hc1_eq, ← rpow_mul hb.le, div_eq_mul_inv, ← rpow_neg hb.le,
      show -((d : ℝ) / 2 * (2 / (2 * p - (d : ℝ)))) = -((d : ℝ) / (2 * p - (d : ℝ))) by ring]
    exact rpow_scale_balance hc1 (by positivity) hp0.ne' (by linarith)
  have hbase : (π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / (b ^ p * Gamma p)) ^
      (2 / (2 * p - (d : ℝ))) = ν * σ ^ 2 := by
    have hsplit : π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / (b ^ p * Gamma p) =
        b ^ (-(2 * p - (d : ℝ)) / 2) *
          (π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / (b ^ ((d : ℝ) / 2) * Gamma p)) := by
      have hbp : b ^ (-(2 * p - (d : ℝ)) / 2) / b ^ ((d : ℝ) / 2) = (b ^ p)⁻¹ := by
        rw [div_eq_mul_inv, ← rpow_neg hb.le, ← rpow_add hb, ← rpow_neg hb.le]
        congr 1; ring
      calc
        π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / (b ^ p * Gamma p) =
            (b ^ p)⁻¹ * (π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / Gamma p) := by ring
        _ = (b ^ (-(2 * p - (d : ℝ)) / 2) / b ^ ((d : ℝ) / 2)) *
              (π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) / Gamma p) := by rw [hbp]
        _ = _ := by ring
    have hquot_nn : 0 ≤ π ^ ((d : ℝ) / 2) * Gamma (p - (d : ℝ) / 2) /
        (b ^ ((d : ℝ) / 2) * Gamma p) :=
      div_nonneg (mul_nonneg (rpow_nonneg pi_nonneg _) (Gamma_pos_of_pos (by linarith)).le)
        (mul_nonneg (rpow_nonneg hb.le _) (Gamma_pos_of_pos hp0).le)
    rw [hsplit, mul_rpow (rpow_nonneg hb.le _) hquot_nn, ← rpow_mul hb.le,
      show -(2 * p - (d : ℝ)) / 2 * (2 / (2 * p - (d : ℝ))) = -1 by field_simp [h2pd, hν0.ne'],
      rpow_neg_one, ← fullSpaceBarenblattConst_of_ne (by linarith), hcb,
      inv_mul_cancel_left₀ hb.ne']
  rw [integral_fullSpaceBarenblatt_secondMoment hd hp hb, hbase,
    show (d : ℝ) / (2 * p - (d : ℝ) - 2) = (d : ℝ) / (ν - 2) by rw [h2pd]]
  ring

/-- High-dimensional Student-$t$ scale asymptotic $\sigma^2 \to 2\pi e$ in the Sobolev critical
case $\alpha = 1$, $m = (d - 1)/d$, $r = d$ (`\label{rk:student}`). -/
theorem tendsto_studentScaleSq_criticalSobolev :
    Tendsto (fun d : ℕ ↦ ((d : ℝ) - 2) / ((d : ℝ) ^ 2) * fdeSecondMomentFormula d 1)
      atTop (𝓝 (2 * Real.pi * Real.exp 1)) := by
  have h1 : Tendsto (fun d : ℕ ↦ ((d : ℝ) - 2) / (d : ℝ)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun d : ℕ ↦ (1 : ℝ) - 2 / (d : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hd0]
  have h2 := tendsto_fdeSecondMomentFormula_div_dim (α := 1) (by norm_num)
  rw [show 2 * (1 : ℝ) - 1 = 1 by ring, rpow_one] at h2
  have hprod := h1.mul h2
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d _
  ring

/-! ### Projected spherical law (`\label{rk:spherical}`) -/

/-- Projected density on $\mathbb{R}^n$ ($1 \le n < d$) obtained by projecting the uniform
distribution on the centered sphere $\{x \in \mathbb{R}^d : \|x\| = R\}$ onto the first $n$
coordinates (`\label{rk:spherical}`, with the exact normalization factor
$\Gamma(n/2) / \pi^{n/2}$). -/
def projectedSphereBarenblattDensity (d n : ℕ) (R : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖y‖ < R then
    (Real.Gamma ((n : ℝ) / 2) / (Real.pi ^ ((n : ℝ) / 2) * R ^ ((d : ℝ) - 2) *
        ProbabilityTheory.beta ((n : ℝ) / 2) (((d : ℝ) - (n : ℝ)) / 2))) *
      (R ^ 2 - ‖y‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) - 2) / 2)
  else 0

theorem projectedSphereBarenblattDensity_def (d n : ℕ) (R : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    projectedSphereBarenblattDensity d n R y =
      if ‖y‖ < R then
        (Real.Gamma ((n : ℝ) / 2) / (Real.pi ^ ((n : ℝ) / 2) * R ^ ((d : ℝ) - 2) *
            ProbabilityTheory.beta ((n : ℝ) / 2) (((d : ℝ) - (n : ℝ)) / 2))) *
          (R ^ 2 - ‖y‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) - 2) / 2)
      else 0 := rfl

theorem projectedSphereBarenblattDensity_nonneg {d n : ℕ} {R : ℝ}
    (hn : 1 ≤ n) (hd : n + 1 ≤ d) (hR : 0 < R) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ projectedSphereBarenblattDensity d n R y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdn : (n : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hbeta := ProbabilityTheory.beta_pos (by positivity : 0 < (n : ℝ) / 2)
    (by linarith : 0 < ((d : ℝ) - (n : ℝ)) / 2)
  rw [projectedSphereBarenblattDensity_def]
  split_ifs with hy
  · have hpos : 0 < R ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    positivity
  · exact le_rfl

@[fun_prop]
theorem measurable_projectedSphereBarenblattDensity (d n : ℕ) (R : ℝ) :
    Measurable (projectedSphereBarenblattDensity d n R) := by
  have heq : projectedSphereBarenblattDensity d n R = fun y ↦
      if ‖y‖ < R then
        (Real.Gamma ((n : ℝ) / 2) / (Real.pi ^ ((n : ℝ) / 2) * R ^ ((d : ℝ) - 2) *
            ProbabilityTheory.beta ((n : ℝ) / 2) (((d : ℝ) - (n : ℝ)) / 2))) *
          (R ^ 2 - ‖y‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) - 2) / 2)
      else 0 := funext (projectedSphereBarenblattDensity_def d n R)
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    (measurable_const.mul ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const _))
    measurable_const

/-- For $n + 2 < d$, `projectedSphereBarenblattDensity` coincides pointwise with
`compactBarenblatt` of shape parameter $p = (d - n - 2)/2$. -/
theorem projectedSphereBarenblattDensity_eq_compactBarenblatt {d n : ℕ} {R : ℝ}
    (hn : 1 ≤ n) (hd : n + 2 < d) (hR : 0 < R) (y : EuclideanSpace ℝ (Fin n)) :
    let p := ((d : ℝ) - (n : ℝ) - 2) / 2
    let b := (compactBarenblattConst n p 1 / R ^ 2) ^ ((2 * p + (n : ℝ)) / (2 * p))
    projectedSphereBarenblattDensity d n R y = compactBarenblatt n p b y := by
  intro p b; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdn : (n : ℝ) + 2 < (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hp : 0 < p := by dsimp only [p]; linarith
  have hc1 := compactBarenblattConst_pos (d := n) hp zero_lt_one
  have hb : 0 < b := rpow_pos_of_pos (div_pos hc1 (sq_pos_of_pos hR)) _
  have hc1_eq : compactBarenblattConst n p 1 =
      (Gamma (p + 1 + (n : ℝ) / 2) / (π ^ ((n : ℝ) / 2) * Gamma (p + 1))) ^
        (2 / (2 * p + (n : ℝ))) := by
    simpa using compactBarenblattConst_of_ne (d := n) (p := p) (b := 1) (by positivity)
  have hcb : compactBarenblattConst n p b = b * R ^ 2 := by
    rw [compactBarenblattConst_of_ne (d := n) (p := p) (b := b) (by positivity),
      mul_div_assoc, mul_rpow (rpow_nonneg hb.le ((n : ℝ) / 2)) (by positivity),
      ← hc1_eq, ← rpow_mul hb.le, mul_comm (b ^ _) _,
      show (n : ℝ) / 2 * (2 / (2 * p + (n : ℝ))) = -(-(n : ℝ) / (2 * p - -(n : ℝ))) by ring]
    simpa [sub_neg_eq_add] using
      rpow_scale_balance (q := -(n : ℝ)) hc1 (sq_pos_of_pos hR) hp.ne' (by linarith)
  rw [projectedSphereBarenblattDensity_def, compactBarenblatt_def]
  by_cases hyR : ‖y‖ < R
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyR h]
    have hdiff : compactBarenblattConst n p b - b * ‖y‖ ^ 2 = b * (R ^ 2 - ‖y‖ ^ 2) := by
      rw [hcb]; ring
    have hpos : 0 < R ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    rw [hdiff, max_eq_left (by positivity), mul_rpow hb.le hpos.le]; congr 1
    have hbp : b ^ p = (compactBarenblattConst n p 1 / R ^ 2) ^ ((2 * p + (n : ℝ)) / 2) := by
      dsimp only [b]; rw [← rpow_mul (by positivity)]; congr 1; field_simp [hp.ne']
    rw [hbp, div_rpow (by positivity) (sq_nonneg R), hc1_eq, ← rpow_mul (by positivity),
      show 2 / (2 * p + (n : ℝ)) * ((2 * p + (n : ℝ)) / 2) = 1 by field_simp,
      rpow_one, ← rpow_natCast R 2, ← rpow_mul hR.le, Nat.cast_ofNat,
      show 2 * ((2 * p + (n : ℝ)) / 2) = (d : ℝ) - 2 by dsimp only [p]; ring]
    dsimp only [beta]
    rw [show p + 1 = ((d : ℝ) - (n : ℝ)) / 2 by dsimp only [p]; ring,
      add_comm (((d : ℝ) - (n : ℝ)) / 2),
      show (n : ℝ) / 2 + ((d : ℝ) - (n : ℝ)) / 2 = (d : ℝ) / 2 by ring]; field_simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyR]
    have hle : compactBarenblattConst n p b - b * ‖y‖ ^ 2 ≤ 0 := by
      rw [hcb]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (by nlinarith [not_lt.mp hyR]) hb.le)
    rw [max_eq_right hle, zero_rpow hp.ne']

/-- Boundary case $n + 2 = d$ of `projectedSphereBarenblattDensity`: the uniform density on
the open Euclidean ball $B_n(0, R)$ (`\label{rk:spherical}`). -/
theorem projectedSphereBarenblattDensity_flat_ball {n : ℕ} {R : ℝ}
    (hn : 1 ≤ n) (hR : 0 < R) (y : EuclideanSpace ℝ (Fin n)) :
    projectedSphereBarenblattDensity (n + 2) n R y =
      if ‖y‖ < R then ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 R))⁻¹ else 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 R) =
      Real.pi ^ ((n : ℝ) / 2) * R ^ (n : ℝ) / (((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)) := by
    rw [measureReal_def, EuclideanSpace.volume_ball (Fin n) 0 R, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
      ENNReal.toReal_ofReal (by positivity), sqrt_eq_rpow,
      ← rpow_natCast (π ^ (1 / 2 : ℝ)) n, ← rpow_mul pi_nonneg,
      one_div_mul_eq_div, rpow_natCast,
      Real.Gamma_add_one (by positivity : (n : ℝ) / 2 ≠ 0)]
    ring
  have hbeta : ProbabilityTheory.beta ((n : ℝ) / 2) (((((n + 2 : ℕ) : ℝ) - (n : ℝ)) / 2)) =
      2 / (n : ℝ) := by
    rw [show (((n + 2 : ℕ) : ℝ) - (n : ℝ)) / 2 = 1 by push_cast; ring, ProbabilityTheory.beta,
      Real.Gamma_one, mul_one, Real.Gamma_add_one (by positivity : (n : ℝ) / 2 ≠ 0)]
    field_simp [hn_pos.ne']
  rw [projectedSphereBarenblattDensity_def]
  by_cases hy : ‖y‖ < R
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h, ite_eq_left_iff.mpr fun h ↦ absurd hy h,
      show (((n + 2 : ℕ) : ℝ) - (n : ℝ) - 2) / 2 = 0 by push_cast; ring, rpow_zero, mul_one,
      show ((n + 2 : ℕ) : ℝ) - 2 = (n : ℝ) by push_cast; ring, hbeta, hvol, inv_div]
    field_simp [hn_pos.ne', (Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) / 2)).ne',
      (Real.rpow_pos_of_pos Real.pi_pos _).ne', (Real.rpow_pos_of_pos hR _).ne']
  · simp [hy]

private lemma integrable_projectedSphereBarenblattDensity {d n : ℕ} {R : ℝ}
    (hn : 1 ≤ n) (hd : n + 1 ≤ d) (hR : 0 < R) :
    Integrable (projectedSphereBarenblattDensity d n R) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin n), projectedSphereBarenblattDensity d n R y = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdn : (n : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hq : 0 < ((d : ℝ) - (n : ℝ)) / 2 := by linarith
  set C := Gamma ((n : ℝ) / 2) /
    (π ^ ((n : ℝ) / 2) * R ^ ((d : ℝ) - 2) * beta ((n : ℝ) / 2) (((d : ℝ) - (n : ℝ)) / 2))
  let g : ℝ → ℝ := fun r ↦ if r < R then C * (R ^ 2 - r ^ 2) ^ (((d : ℝ) - (n : ℝ) - 2) / 2) else 0
  have hrew : ∀ r ∈ Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) * g r =
      (Ioo (0 : ℝ) R).indicator
        (fun r ↦ C * (r ^ ((n : ℝ) - 1) * (R ^ 2 - r ^ 2) ^ (((d : ℝ) - (n : ℝ)) / 2 - 1))) r := by
    intro r hr; rw [mem_Ioi] at hr
    by_cases hrR : r < R
    · rw [indicator_of_mem (mem_Ioo.mpr ⟨hr, hrR⟩)]; dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrR h,
        show ((d : ℝ) - (n : ℝ)) / 2 - 1 = ((d : ℝ) - (n : ℝ) - 2) / 2 by ring]; ring
    · rw [indicator_of_notMem (fun h ↦ hrR (mem_Ioo.mp h).2)]; dsimp only [g]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrR, mul_zero]
  have hsub : IntegrableOn
      (fun r : ℝ ↦ C * (r ^ ((n : ℝ) - 1) * (R ^ 2 - r ^ 2) ^ (((d : ℝ) - (n : ℝ)) / 2 - 1)))
      (Ioo 0 R) := (integrableOn_Ioo_beta_rad hR hn_pos hq).const_mul C
  have hint := integrable_radial_of_Ioi hn ((hsub.integrable_indicator measurableSet_Ioo)
    |>.integrableOn.congr_fun (fun r hr ↦ (hrew r hr).symm) measurableSet_Ioi)
  refine ⟨hint, ?_⟩
  change ∫ y : EuclideanSpace ℝ (Fin n), g ‖y‖ = 1
  rw [integral_radial_euclideanSpace hn g hint, setIntegral_congr_fun measurableSet_Ioi hrew,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    integral_const_mul, integral_Ioo_beta_rad hR hn_pos hq,
    show (n : ℝ) + 2 * (((d : ℝ) - (n : ℝ)) / 2 - 1) = (d : ℝ) - 2 by ring]
  dsimp only [C]; field_simp; rw [div_self (beta_pos (by positivity) hq).ne']

/-- Unit-mass normalization of `projectedSphereBarenblattDensity` for all $1 \le n < d$ and
$R > 0$. -/
theorem integral_projectedSphereBarenblattDensity_eq_one {d n : ℕ} {R : ℝ}
    (hn : 1 ≤ n) (hd : n + 1 ≤ d) (hR : 0 < R) :
    ∫ y : EuclideanSpace ℝ (Fin n), projectedSphereBarenblattDensity d n R y = 1 :=
  (integrable_projectedSphereBarenblattDensity hn hd hR).2

private lemma norm_take_sq_eq_sum_sq {d n : ℕ} (hn_le : n ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖EuclideanSpace.take hn_le x‖ ^ 2 =
      ∑ j ∈ Finset.univ.image (Fin.castLE hn_le), x j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hn_le h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.take_apply]

private lemma map_take_stdGaussian {d n : ℕ} (hn_le : n ≤ d) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (EuclideanSpace.take hn_le) =
      stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  let ι_n : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hn_le)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, charFun_apply,
    integral_map (EuclideanSpace.continuous_take hn_le).measurable.aemeasurable (by fun_prop)]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪EuclideanSpace.take hn_le x, t⟫ = ⟪x, ι_n t⟫ := fun x ↦ by
    rw [← EuclideanSpace.adjoint_piLpExtendByZero_castLEEmb_apply hn_le x,
      ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hint_eq : (∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (↑⟪EuclideanSpace.take hn_le x, t⟫ * Complex.I) ∂stdGaussian _) =
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (↑⟪x, ι_n t⟫ * Complex.I) ∂stdGaussian _ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [hinner x]
  rw [hint_eq, ← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian,
    ι_n.norm_map]

private lemma starProjection_take_subspace {d n : ℕ} (hn_le : n ≤ d) :
    let ι_n : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hn_le)
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      LinearMap.range ι_n.toLinearMap
    ∀ x : EuclideanSpace ℝ (Fin d), V.starProjection x = ι_n (EuclideanSpace.take hn_le x) := by
  intro ι_n V x
  have hmem : ι_n (EuclideanSpace.take hn_le x) ∈ V := ⟨EuclideanSpace.take hn_le x, rfl⟩
  have hortho : x - ι_n (EuclideanSpace.take hn_le x) ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rcases hw with ⟨u, rfl⟩
    dsimp only [LinearIsometry.coe_toLinearMap]
    rw [inner_sub_right, ι_n.inner_map_map,
      ← EuclideanSpace.adjoint_piLpExtendByZero_castLEEmb_apply hn_le x,
      ContinuousLinearMap.adjoint_inner_right]
    exact sub_self _
  have hsplit : x = ι_n (EuclideanSpace.take hn_le x) + (x - ι_n (EuclideanSpace.take hn_le x)) :=
    (add_sub_cancel _ _).symm
  calc
    V.starProjection x =
        V.starProjection (ι_n (EuclideanSpace.take hn_le x) +
          (x - ι_n (EuclideanSpace.take hn_le x))) := by conv_lhs => rw [hsplit]
    _ = V.starProjection (ι_n (EuclideanSpace.take hn_le x)) +
          V.starProjection (x - ι_n (EuclideanSpace.take hn_le x)) := map_add _ _ _
    _ = ι_n (EuclideanSpace.take hn_le x) + 0 := by
        rw [V.starProjection_eq_self_iff.mpr hmem, V.starProjection_apply_eq_zero_iff.mpr hortho]
    _ = ι_n (EuclideanSpace.take hn_le x) := add_zero _

private lemma norm_sq_eq_norm_take_sq_add_orthogonal {d n : ℕ} (hn_le : n ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    let ι_n : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hn_le)
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      LinearMap.range ι_n.toLinearMap
    ‖x‖ ^ 2 = ‖EuclideanSpace.take hn_le x‖ ^ 2 + ‖Vᗮ.orthogonalProjectionOnto x‖ ^ 2 := by
  intro ι_n V
  have hsum : (V.starProjection x) + (Vᗮ.starProjection x) = x :=
    Submodule.starProjection_add_starProjection_orthogonal x
  have hv2 : Vᗮ.starProjection x = x - ι_n (EuclideanSpace.take hn_le x) := by
    rw [eq_sub_of_add_eq' hsum, starProjection_take_subspace hn_le]
  have hortho : ⟪V.starProjection x, Vᗮ.starProjection x⟫ = 0 := by
    rw [starProjection_take_subspace hn_le, hv2, inner_sub_right, ι_n.inner_map_map,
      ← EuclideanSpace.adjoint_piLpExtendByZero_castLEEmb_apply hn_le x,
      ContinuousLinearMap.adjoint_inner_right]
    exact sub_self _
  have hpyth : ‖x‖ ^ 2 = ‖V.starProjection x‖ ^ 2 + ‖Vᗮ.starProjection x‖ ^ 2 := by
    conv_lhs => rw [← hsum]
    rw [norm_add_sq_real, hortho, mul_zero, add_zero]
  rw [hpyth, starProjection_take_subspace hn_le, ι_n.norm_map]
  rfl

private lemma sphereDirection_smul_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : sphere (0 : E) 1) {c : ℝ} (hc : 0 < c) (y : E) :
    TauCeti.sphereDirection e (c • y) = TauCeti.sphereDirection e y := by
  by_cases hy : y = 0
  · simp [hy]
  · have hy_pos : 0 < c * ‖y‖ := mul_pos hc (norm_pos_iff.mpr hy)
    have heq : c • y = (c * ‖y‖) • (TauCeti.sphereDirection e y : E) := by
      rw [mul_smul, TauCeti.norm_smul_sphereDirection]
    rw [heq, TauCeti.sphereDirection_smul_of_pos e hy_pos]

private lemma ae_ne_zero_stdGaussian {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))), z ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    infer_instance
  rw [show {a : EuclideanSpace ℝ (Fin d) | a = 0} = {0} by ext; simp,
    TauCeti.Probability.stdGaussian_eq_withDensity, withDensity_apply _ (MeasurableSet.singleton 0),
    lintegral_singleton, measure_singleton (0 : EuclideanSpace ℝ (Fin d)), mul_zero]

private theorem sfiniteOfProb {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : SFinite μ := inferInstance

private lemma map_sphereDirection_prod_norm_projected {d n : ℕ}
    (hn : 1 ≤ n) (hd : n + 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (e_n : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    let E_d := EuclideanSpace ℝ (Fin d)
    let E_n := EuclideanSpace ℝ (Fin n)
    let hn_le : n ≤ d := by omega
    let μ_proj : Measure E_n :=
      (TauCeti.Probability.uniformSphereMeasure E_d).map
        (fun u : sphere (0 : E_d) 1 ↦ R • EuclideanSpace.take hn_le (u : E_d))
    μ_proj.map (fun y ↦ (TauCeti.sphereDirection e_n y, ‖y‖)) =
      (TauCeti.Probability.uniformSphereMeasure E_n).prod (μ_proj.map (‖·‖)) := by
  intro E_d E_n hn_le μ_proj
  let e_d : sphere (0 : E_d) 1 := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_of_nonneg zero_le_one]⟩
  let ι_n : E_n →ₗᵢ[ℝ] E_d := LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hn_le)
  let V : Submodule ℝ E_d := LinearMap.range ι_n.toLinearMap
  let K : Bool → Submodule ℝ E_d := fun b ↦ if b then V else Vᗮ
  have hK : Pairwise fun a b : Bool ↦ K a ⟂ K b := by
    intro a b hab
    cases a <;> cases b
    · exact absurd rfl hab
    · exact Submodule.isOrtho_orthogonal_left V
    · exact Submodule.isOrtho_orthogonal_right V
    · exact absurd rfl hab
  have hind := TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian K hK
  have hind_pair : IndepFun (K true).orthogonalProjectionOnto (K false).orthogonalProjectionOnto
      (stdGaussian E_d) :=
    hind.indepFun (by decide : (true : Bool) ≠ false)
  let Z₀ : E_d → E_n := EuclideanSpace.take hn_le
  let Z₁ : E_d → Vᗮ := Vᗮ.orthogonalProjectionOnto
  have hZ₀_eq : Z₀ = (fun v : V ↦ EuclideanSpace.take hn_le (v : E_d)) ∘
      V.orthogonalProjectionOnto := by
    funext x
    rw [Function.comp_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      starProjection_take_subspace hn_le, EuclideanSpace.take_piLpExtendByZero_castLEEmb]
  have hind_Z : IndepFun Z₀ Z₁ (stdGaussian E_d) := by
    rw [hZ₀_eq]
    exact hind_pair.comp (EuclideanSpace.continuous_take hn_le |>.comp
      continuous_subtype_val).measurable measurable_id
  have hZ₀_law : HasLaw Z₀ (stdGaussian E_n) (stdGaussian E_d) :=
    ⟨(EuclideanSpace.continuous_take hn_le).measurable.aemeasurable, map_take_stdGaussian hn_le⟩
  have hZ₁_law : HasLaw Z₁ (stdGaussian Vᗮ) (stdGaussian E_d) :=
    ⟨Vᗮ.orthogonalProjectionOnto.continuous.measurable.aemeasurable,
      Vᗮ.map_orthogonalProjectionOnto_stdGaussian⟩
  have hjoint : (stdGaussian E_d).map (fun x ↦ (Z₀ x, Z₁ x)) =
      (stdGaussian E_n).prod (stdGaussian Vᗮ) :=
    (indepFun_iff_hasLaw_prodMk_prod hZ₀_law hZ₁_law).mp hind_Z |>.map_eq
  let Φ₁ : E_n → sphere (0 : E_n) 1 × ℝ := fun y ↦ (TauCeti.sphereDirection e_n y, ‖y‖)
  have hΦ₁_meas : Measurable Φ₁ := (TauCeti.measurable_sphereDirection e_n).prodMk measurable_norm
  have hZ_meas : Measurable (fun x ↦ (Z₀ x, Z₁ x)) :=
    (EuclideanSpace.continuous_take hn_le).measurable.prodMk
      Vᗮ.orthogonalProjectionOnto.continuous.measurable
  have mkSFinite : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α),
      IsProbabilityMeasure μ → SFinite μ := fun μ h ↦ @sfiniteOfProb _ _ μ h
  have hprob_norm : IsProbabilityMeasure ((stdGaussian E_n).map (‖·‖)) :=
    ⟨by rw [Measure.map_apply measurable_norm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsfin_norm : SFinite ((stdGaussian E_n).map (‖·‖)) := mkSFinite _ hprob_norm
  have hprob_chi : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (Module.finrank ℝ E_n) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (by positivity) zero_lt_one
  have hsfin_chi : SFinite (TauCeti.Probability.chiMeasure (Module.finrank ℝ E_n) 1) :=
    mkSFinite _ hprob_chi
  have hn_ne : NeZero n := ⟨by omega⟩
  have hprob_sph : IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure E_n) :=
    (inferInstance : IsProbabilityMeasure
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
  have hstep1 : (stdGaussian E_d).map (fun x ↦ (Φ₁ (Z₀ x), Z₁ x)) =
      ((TauCeti.Probability.uniformSphereMeasure E_n).prod
        ((stdGaussian E_n).map (‖·‖))).prod (stdGaussian Vᗮ) := by
    have hmap0 : (stdGaussian E_d).map (fun x ↦ (Φ₁ (Z₀ x), Z₁ x)) =
        ((stdGaussian E_d).map (fun x ↦ (Z₀ x, Z₁ x))).map (Prod.map Φ₁ id) := by
      rw [Measure.map_map (hΦ₁_meas.prodMap measurable_id) hZ_meas]; rfl
    rw [hmap0, hjoint]
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    have hnorm_chi : (stdGaussian E_n).map (‖·‖) =
        TauCeti.Probability.chiMeasure (Module.finrank ℝ E_n) 1 := by
      have h2 := congrArg (Measure.map Prod.snd)
        (TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e_n)
      rw [Measure.map_map measurable_snd hΦ₁_meas, Measure.map_snd_prod,
        @measure_univ _ _ _ hprob_sph, one_smul] at h2
      exact h2
    have hprod_lhs : ((stdGaussian E_n).prod (stdGaussian Vᗮ)) ((Φ₁ ⁻¹' s) ×ˢ t) =
        (stdGaussian E_n) (Φ₁ ⁻¹' s) * (stdGaussian Vᗮ) t := Measure.prod_prod _ _
    rw [Measure.map_apply (hΦ₁_meas.prodMap measurable_id) (hs.prod ht),
      show Prod.map Φ₁ id ⁻¹' (s ×ˢ t) = (Φ₁ ⁻¹' s) ×ˢ t by ext p; simp,
      hprod_lhs, hnorm_chi,
      ← TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e_n,
      Measure.map_apply hΦ₁_meas hs]
  let assoc : (sphere (0 : E_n) 1 × ℝ) × Vᗮ → sphere (0 : E_n) 1 × (ℝ × Vᗮ) :=
    fun p ↦ (p.1.1, (p.1.2, p.2))
  have hassoc_meas : Measurable assoc :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have h1_meas : Measurable (fun x ↦ (Φ₁ (Z₀ x), Z₁ x)) :=
    (hΦ₁_meas.comp (EuclideanSpace.continuous_take hn_le).measurable).prodMk
      Vᗮ.orthogonalProjectionOnto.continuous.measurable
  have hprob_prod :
      IsProbabilityMeasure (((stdGaussian E_n).map (‖·‖)).prod (stdGaussian Vᗮ)) :=
    ⟨by rw [← univ_prod_univ, @Measure.prod_prod _ _ _ _ _ _ inferInstance univ univ,
      @measure_univ _ _ _ hprob_norm, measure_univ, mul_one]⟩
  have hsfin_prod :
      SFinite (((stdGaussian E_n).map (‖·‖)).prod (stdGaussian Vᗮ)) :=
    mkSFinite _ hprob_prod
  have hstep2 :
      (stdGaussian E_d).map (fun x ↦ (TauCeti.sphereDirection e_n (Z₀ x), (‖Z₀ x‖, Z₁ x))) =
      (TauCeti.Probability.uniformSphereMeasure E_n).prod
        (((stdGaussian E_n).map (‖·‖)).prod (stdGaussian Vᗮ)) := by
    have hmap1 :
        (stdGaussian E_d).map (fun x ↦ (TauCeti.sphereDirection e_n (Z₀ x), (‖Z₀ x‖, Z₁ x))) =
        ((stdGaussian E_d).map (fun x ↦ (Φ₁ (Z₀ x), Z₁ x))).map assoc := by
      rw [Measure.map_map hassoc_meas h1_meas]; rfl
    rw [hmap1, hstep1]
    refine (Measure.prod_eq fun s tu hs htu ↦ ?_).symm
    have h_ind : ∀ u : Set (ℝ × Vᗮ), MeasurableSet u →
        ((TauCeti.Probability.uniformSphereMeasure E_n).prod
          (((stdGaussian E_n).map (‖·‖)).prod (stdGaussian Vᗮ))) (s ×ˢ u) =
        (((TauCeti.Probability.uniformSphereMeasure E_n).prod
          ((stdGaussian E_n).map (‖·‖))).prod (stdGaussian Vᗮ)).map assoc (s ×ˢ u) := by
      refine MeasurableSpace.induction_on_inter
        (C := fun u _ ↦
          ((TauCeti.Probability.uniformSphereMeasure E_n).prod
            (((stdGaussian E_n).map (‖·‖)).prod (stdGaussian Vᗮ))) (s ×ˢ u) =
          (((TauCeti.Probability.uniformSphereMeasure E_n).prod
            ((stdGaussian E_n).map (‖·‖))).prod (stdGaussian Vᗮ)).map assoc (s ×ˢ u))
        generateFrom_prod.symm isPiSystem_prod
        (by simp)
        (by
          rintro _ ⟨t, ht, u, hu, rfl⟩
          rw [Measure.map_apply hassoc_meas (hs.prod (ht.prod hu)),
            show assoc ⁻¹' (s ×ˢ (t ×ˢ u)) = (s ×ˢ t) ×ˢ u by ext p; simp [assoc]; tauto,
            @Measure.prod_prod _ _ _ _ _ _ hsfin_prod s (t ×ˢ u),
            @Measure.prod_prod _ _ _ _ _ _ inferInstance t u,
            @Measure.prod_prod _ _ _ _ _ _ inferInstance (s ×ˢ t) u,
            @Measure.prod_prod _ _ _ _ _ _ hsfin_norm s t, mul_assoc])
        (by
          intro u hu ih
          have hcomp : s ×ˢ uᶜ = (s ×ˢ univ) \ (s ×ˢ u) := by ext p; simp; tauto
          have hsub : s ×ˢ u ⊆ s ×ˢ univ := prod_mono_right (subset_univ u)
          have hfin1 : ((TauCeti.Probability.uniformSphereMeasure E_n).prod
              (((stdGaussian E_n).map (‖·‖)).prod (stdGaussian Vᗮ))) (s ×ˢ u) ≠ ⊤ :=
            measure_ne_top _ _
          have hfin2 : (((TauCeti.Probability.uniformSphereMeasure E_n).prod
              ((stdGaussian E_n).map (‖·‖))).prod (stdGaussian Vᗮ)).map assoc (s ×ˢ u) ≠ ⊤ :=
            measure_ne_top _ _
          rw [hcomp, measure_sdiff hsub (hs.prod hu).nullMeasurableSet hfin1,
            measure_sdiff hsub (hs.prod hu).nullMeasurableSet hfin2, ih]
          congr 1
          rw [Measure.map_apply hassoc_meas (hs.prod MeasurableSet.univ),
            show assoc ⁻¹' (s ×ˢ univ) = (s ×ˢ univ) ×ˢ univ by ext p; simp [assoc],
            @Measure.prod_prod _ _ _ _ _ _ hsfin_prod s univ,
            ← univ_prod_univ,
            @Measure.prod_prod _ _ _ _ _ _ inferInstance univ univ,
            @Measure.prod_prod _ _ _ _ _ _ inferInstance (s ×ˢ univ) univ,
            @Measure.prod_prod _ _ _ _ _ _ hsfin_norm s univ, mul_assoc])
        (by
          intro f hdisj hf ih
          have hunion : s ×ˢ ⋃ i, f i = ⋃ i, (s ×ˢ f i) := prod_iUnion
          have hdisj' : Pairwise fun i j ↦ Disjoint (s ×ˢ f i) (s ×ˢ f j) :=
            fun i j hij ↦ Set.disjoint_prod.mpr (Or.inr (hdisj hij))
          rw [hunion, measure_iUnion hdisj' (fun i ↦ hs.prod (hf i)),
            measure_iUnion hdisj' (fun i ↦ hs.prod (hf i))]
          exact tsum_congr fun i ↦ ih i)
    rw [← h_ind tu htu, @Measure.prod_prod _ _ _ _ _ _ hsfin_prod s tu]
  let ψ : ℝ × Vᗮ → ℝ := fun q ↦
    if 0 < Real.sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2) then R * q.1 / Real.sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2) else 0
  have hψ_meas : Measurable ψ := by
    have hrad : Measurable fun q : ℝ × Vᗮ ↦ Real.sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2) :=
      Real.continuous_sqrt.measurable.comp
        ((measurable_fst.pow_const 2).add ((measurable_norm.comp measurable_snd).pow_const 2))
    exact Measurable.ite (measurableSet_lt measurable_const hrad)
      ((measurable_const.mul measurable_fst).div hrad) measurable_const
  have h2_meas : Measurable (fun x ↦ (TauCeti.sphereDirection e_n (Z₀ x), (‖Z₀ x‖, Z₁ x))) :=
    ((TauCeti.measurable_sphereDirection e_n).comp
      (EuclideanSpace.continuous_take hn_le).measurable)
      |>.prodMk (measurable_norm.comp (EuclideanSpace.continuous_take hn_le).measurable |>.prodMk
      Vᗮ.orthogonalProjectionOnto.continuous.measurable)
  have hprob_ψ :
      IsProbabilityMeasure ((((stdGaussian E_n).map (‖·‖)).prod (stdGaussian Vᗮ)).map ψ) :=
    ⟨by rw [Measure.map_apply hψ_meas MeasurableSet.univ, Set.preimage_univ,
      @measure_univ _ _ _ hprob_prod]⟩
  have hsfin_ψ :
      SFinite ((((stdGaussian E_n).map (‖·‖)).prod (stdGaussian Vᗮ)).map ψ) :=
    mkSFinite _ hprob_ψ
  have hstep3 : (stdGaussian E_d).map (fun x ↦
        (TauCeti.sphereDirection e_n (Z₀ x), ψ (‖Z₀ x‖, Z₁ x))) =
      (TauCeti.Probability.uniformSphereMeasure E_n).prod
        ((((stdGaussian E_n).map (‖·‖)).prod (stdGaussian Vᗮ)).map ψ) := by
    have hmap2 : (stdGaussian E_d).map (fun x ↦
          (TauCeti.sphereDirection e_n (Z₀ x), ψ (‖Z₀ x‖, Z₁ x))) =
        ((stdGaussian E_d).map (fun x ↦
          (TauCeti.sphereDirection e_n (Z₀ x), (‖Z₀ x‖, Z₁ x)))).map (Prod.map id ψ) := by
      rw [Measure.map_map (measurable_id.prodMap hψ_meas) h2_meas]; rfl
    rw [hmap2, hstep2]
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    have hprod_l : ((TauCeti.Probability.uniformSphereMeasure E_n).prod
        (((stdGaussian E_n).map (‖·‖)).prod (stdGaussian Vᗮ))) (s ×ˢ (ψ ⁻¹' t)) =
        (TauCeti.Probability.uniformSphereMeasure E_n) s *
          (((stdGaussian E_n).map (‖·‖)).prod (stdGaussian Vᗮ)) (ψ ⁻¹' t) :=
      @Measure.prod_prod _ _ _ _ _ _ hsfin_prod s (ψ ⁻¹' t)
    rw [Measure.map_apply (measurable_id.prodMap hψ_meas) (hs.prod ht),
      show Prod.map id ψ ⁻¹' (s ×ˢ t) = s ×ˢ (ψ ⁻¹' t) by ext p; simp,
      hprod_l, Measure.map_apply hψ_meas ht]
  have hZ₀_smul : ∀ (c : ℝ) (v : E_d), Z₀ (c • v) = c • Z₀ v := fun c v ↦ by
    ext i
    dsimp only [Z₀]
    rw [EuclideanSpace.take_apply, PiLp.smul_apply, PiLp.smul_apply, EuclideanSpace.take_apply]
  have hmap_lhs : μ_proj.map (fun y ↦ (TauCeti.sphereDirection e_n y, ‖y‖)) =
      (stdGaussian E_d).map (fun x ↦
        (TauCeti.sphereDirection e_n (Z₀ x), ψ (‖Z₀ x‖, Z₁ x))) := by
    have hT_meas : Measurable (fun u : sphere (0 : E_d) 1 ↦ R • Z₀ (u : E_d)) :=
      (continuous_const_smul R |>.comp (EuclideanSpace.continuous_take hn_le) |>.comp
        continuous_subtype_val).measurable
    dsimp only [μ_proj]
    rw [← TauCeti.Probability.stdGaussian_map_sphereDirection e_d,
      Measure.map_map hΦ₁_meas hT_meas,
      Measure.map_map (hΦ₁_meas.comp hT_meas) (TauCeti.measurable_sphereDirection e_d)]
    refine Measure.map_congr ?_
    filter_upwards [ae_ne_zero_stdGaussian (by omega : 1 ≤ d)] with x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsqrt_pos : 0 < Real.sqrt (‖Z₀ x‖ ^ 2 + ‖Z₁ x‖ ^ 2) := by
      rw [← norm_sq_eq_norm_take_sq_add_orthogonal hn_le x, Real.sqrt_sq (norm_nonneg x)]
      exact hx_pos
    have hdir : TauCeti.sphereDirection e_n (R • Z₀ (TauCeti.sphereDirection e_d x : E_d)) =
        TauCeti.sphereDirection e_n (Z₀ x) := by
      rw [TauCeti.coe_sphereDirection_of_ne_zero e_d hx, NormedSpace.normalize,
        hZ₀_smul, smul_smul]
      exact sphereDirection_smul_pos e_n (mul_pos hR (inv_pos.mpr hx_pos)) (Z₀ x)
    have hnorm_val : ‖R • Z₀ (TauCeti.sphereDirection e_d x : E_d)‖ = ψ (‖Z₀ x‖, Z₁ x) := by
      rw [TauCeti.coe_sphereDirection_of_ne_zero e_d hx, NormedSpace.normalize,
        hZ₀_smul, smul_smul, norm_smul,
        Real.norm_of_nonneg (mul_nonneg hR.le (inv_nonneg.mpr hx_pos.le))]
      dsimp only [ψ]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsqrt_pos h,
        ← norm_sq_eq_norm_take_sq_add_orthogonal hn_le x, Real.sqrt_sq (norm_nonneg x)]
      ring
    exact Prod.ext hdir hnorm_val
  have hmarg : ((((stdGaussian E_n).map (‖·‖)).prod (stdGaussian Vᗮ)).map ψ) =
      μ_proj.map (‖·‖) := by
    have h2 := congrArg (Measure.map Prod.snd) (hmap_lhs.trans hstep3)
    let _ : Nontrivial E_n := ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
      have h0 := congrArg (fun v : E_n ↦ v.ofLp ⟨0, hn⟩) h
      simp at h0⟩⟩
    have : IsFiniteMeasure ((stdGaussian E_n).map (‖·‖)) :=
      Measure.isFiniteMeasure_map _ (‖·‖)
    have : IsFiniteMeasure ((((stdGaussian E_n).map (‖·‖)).prod (stdGaussian Vᗮ)).map ψ) :=
      Measure.isFiniteMeasure_map _ ψ
    rw [Measure.map_map measurable_snd hΦ₁_meas,
      Measure.map_snd_prod, measure_univ, one_smul] at h2
    exact h2.symm
  rw [hmap_lhs, hstep3, hmarg]

private lemma map_norm_sq_div_projected {d n : ℕ}
    (hn : 1 ≤ n) (hd : n + 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    let E_d := EuclideanSpace ℝ (Fin d)
    let E_n := EuclideanSpace ℝ (Fin n)
    let hn_le : n ≤ d := by omega
    let μ_proj : Measure E_n :=
      (TauCeti.Probability.uniformSphereMeasure E_d).map
        (fun u : sphere (0 : E_d) 1 ↦ R • EuclideanSpace.take hn_le (u : E_d))
    μ_proj.map (fun y ↦ ‖y‖ ^ 2 / R ^ 2) =
      ProbabilityTheory.betaMeasure ((n : ℝ) / 2) (((d : ℝ) - (n : ℝ)) / 2) := by
  intro E_d E_n hn_le μ_proj
  let s : Finset (Fin d) := Finset.univ.image (Fin.castLE hn_le)
  have hs_ne : s.Nonempty :=
    ⟨Fin.castLE hn_le ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hsc_ne : sᶜ.Nonempty := by
    refine ⟨⟨n, hd⟩, Finset.mem_compl.mpr ?_⟩
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_castLE]
    rintro ⟨i, hi⟩
    omega
  have hs_card : (s.card : ℝ) / 2 = (n : ℝ) / 2 := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hn_le), Finset.card_univ,
      Fintype.card_fin]
  have hsc_card : (sᶜ.card : ℝ) / 2 = ((d : ℝ) - (n : ℝ)) / 2 := by
    rw [Finset.card_compl, Fintype.card_fin,
      Finset.card_image_of_injective _ (Fin.castLE_injective hn_le), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega)]
  have hT_meas : Measurable (fun u : sphere (0 : E_d) 1 ↦
      R • EuclideanSpace.take hn_le (u : E_d)) :=
    (continuous_const_smul R |>.comp (EuclideanSpace.continuous_take hn_le) |>.comp
      continuous_subtype_val).measurable
  have hsq_meas : Measurable (fun y : E_n ↦ ‖y‖ ^ 2 / R ^ 2) := by fun_prop
  dsimp only [μ_proj]
  rw [Measure.map_map hsq_meas hT_meas]
  have hcomp : ((fun y : E_n ↦ ‖y‖ ^ 2 / R ^ 2) ∘
      fun u : sphere (0 : E_d) 1 ↦ R • EuclideanSpace.take hn_le (u : E_d)) =
      fun u : sphere (0 : E_d) 1 ↦ ∑ j ∈ s, (u.val j) ^ 2 := by
    funext u
    simp only [Function.comp_apply, norm_smul, Real.norm_of_nonneg hR.le, mul_pow]
    rw [mul_div_cancel_left₀ _ (sq_pos_of_pos hR).ne', norm_take_sq_eq_sum_sq hn_le]
  rw [hcomp, TauCeti.Probability.map_sum_sq_uniformSphereMeasure hs_ne hsc_ne, hs_card, hsc_card]

private lemma map_norm_sq_div_withDensity_projected {d n : ℕ}
    (hn : 1 ≤ n) (hd : n + 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    let E_n := EuclideanSpace ℝ (Fin n)
    let ν : Measure E_n :=
      volume.withDensity (fun y ↦ ENNReal.ofReal (projectedSphereBarenblattDensity d n R y))
    ν.map (fun y ↦ ‖y‖ ^ 2 / R ^ 2) =
      ProbabilityTheory.betaMeasure ((n : ℝ) / 2) (((d : ℝ) - (n : ℝ)) / 2) := by
  intro E_n ν
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdn : (n : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd
  set a : ℝ := (n : ℝ) / 2
  set b : ℝ := ((d : ℝ) - (n : ℝ)) / 2
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; linarith
  have hsq_meas : Measurable (fun y : E_n ↦ ‖y‖ ^ 2 / R ^ 2) := by fun_prop
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    obtain ⟨hint, hmass⟩ := integrable_projectedSphereBarenblattDensity hn hd hR
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall (projectedSphereBarenblattDensity_nonneg hn hd hR)),
      hmass, ENNReal.ofReal_one]
  have hbeta_prob : IsProbabilityMeasure (ProbabilityTheory.betaMeasure a b) :=
    ProbabilityTheory.isProbabilityMeasureBeta ha hb
  ext s hs
  have hfin_lhs : (ν.map (fun y ↦ ‖y‖ ^ 2 / R ^ 2)) s ≠ ⊤ := measure_ne_top _ s
  have hfin_rhs : ProbabilityTheory.betaMeasure a b s ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (hbeta_prob.measure_univ ▸ measure_mono (subset_univ s))
  rw [← ENNReal.ofReal_toReal hfin_lhs, ← ENNReal.ofReal_toReal hfin_rhs]
  congr 1
  change (ν.map (fun y ↦ ‖y‖ ^ 2 / R ^ 2)).real s = (ProbabilityTheory.betaMeasure a b).real s
  have hrhs : (ProbabilityTheory.betaMeasure a b).real s =
      (1 / ProbabilityTheory.beta a b) *
        ∫ t in Ioo (0 : ℝ) 1,
          (t ^ (a - 1) * (1 - t) ^ (b - 1)) * s.indicator (fun _ ↦ (1 : ℝ)) t := by
    have h1 := TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha hb
      (s.indicator (fun _ ↦ (1 : ℝ)))
    rw [integral_indicator_const 1 hs, smul_eq_mul, mul_one] at h1
    simpa only [smul_eq_mul] using h1
  set C := Gamma ((n : ℝ) / 2) /
    (π ^ ((n : ℝ) / 2) * R ^ ((d : ℝ) - 2) * beta ((n : ℝ) / 2) (((d : ℝ) - (n : ℝ)) / 2))
  let g : ℝ → ℝ := fun r ↦
    (if r < R then C * (R ^ 2 - r ^ 2) ^ (((d : ℝ) - (n : ℝ) - 2) / 2) else 0) *
      s.indicator (fun _ ↦ (1 : ℝ)) (r ^ 2 / R ^ 2)
  have hg_meas : Measurable g := by
    dsimp only [g]
    exact (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_const.mul ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _))
      measurable_const).mul ((measurable_const.indicator hs).comp (by fun_prop))
  have hg_int : Integrable (fun y : E_n ↦ g ‖y‖) volume := by
    refine (integrable_projectedSphereBarenblattDensity hn hd hR).1.mono'
      (hg_meas.comp measurable_norm).aestronglyMeasurable (.of_forall fun y ↦ ?_)
    have hnn := projectedSphereBarenblattDensity_nonneg hn hd hR y
    rw [projectedSphereBarenblattDensity_def] at hnn ⊢
    dsimp only [g, C]
    rw [Real.norm_of_nonneg (mul_nonneg hnn (indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
    by_cases hmem : ‖y‖ ^ 2 / R ^ 2 ∈ s
    · simp [hmem]
    · simp [hmem, hnn]
  have hlhs : (ν.map (fun y ↦ ‖y‖ ^ 2 / R ^ 2)).real s =
      (2 * π ^ ((n : ℝ) / 2) / Gamma ((n : ℝ) / 2)) *
        ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) * g r := by
    have h1 : (ν.map (fun y ↦ ‖y‖ ^ 2 / R ^ 2)).real s =
        ∫ t, s.indicator (fun _ ↦ (1 : ℝ)) t ∂(ν.map (fun y ↦ ‖y‖ ^ 2 / R ^ 2)) := by
      rw [integral_indicator_const 1 hs, smul_eq_mul, mul_one]
    have hν_nn : ν = volume.withDensity fun y : E_n ↦
        ((projectedSphereBarenblattDensity d n R y).toNNReal : ℝ≥0∞) := by
      dsimp only [ν]; congr 1
    rw [h1, integral_map hsq_meas.aemeasurable
        ((measurable_const.indicator hs).aestronglyMeasurable),
      hν_nn, integral_withDensity_eq_integral_smul
        (measurable_projectedSphereBarenblattDensity d n R).real_toNNReal]
    have hpt : ∀ y : E_n,
        (projectedSphereBarenblattDensity d n R y).toNNReal •
          s.indicator (fun _ ↦ (1 : ℝ)) (‖y‖ ^ 2 / R ^ 2) = g ‖y‖ := by
      intro y
      rw [NNReal.smul_def, smul_eq_mul,
        Real.coe_toNNReal _ (projectedSphereBarenblattDensity_nonneg hn hd hR y),
        projectedSphereBarenblattDensity_def]
    simp_rw [hpt]
    exact integral_radial_euclideanSpace hn g hg_int
  have hrew : ∀ r ∈ Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) * g r =
      (Ioo (0 : ℝ) R).indicator (fun r ↦
        C * (r ^ ((n : ℝ) - 1) * (R ^ 2 - r ^ 2) ^ (b - 1) *
          s.indicator (fun _ ↦ (1 : ℝ)) (r ^ 2 / R ^ 2))) r := by
    intro r hr; rw [mem_Ioi] at hr
    by_cases hrR : r < R
    · rw [indicator_of_mem (mem_Ioo.mpr ⟨hr, hrR⟩)]; dsimp only [g, b]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hrR h,
        show ((d : ℝ) - (n : ℝ)) / 2 - 1 = ((d : ℝ) - (n : ℝ) - 2) / 2 by ring]; ring
    · rw [indicator_of_notMem (fun h ↦ hrR (mem_Ioo.mp h).2)]; dsimp only [g]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrR, zero_mul, mul_zero]
  let φ : ℝ → ℝ := fun t ↦ R * Real.sqrt t
  have himg : φ '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) R := by
    ext r; simp only [mem_image, mem_Ioo, φ]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨mul_pos hR (sqrt_pos.mpr ht0), by nlinarith [sqrt_lt_sqrt ht0.le ht1, sqrt_one]⟩
    · rintro ⟨hr0, hrR⟩
      refine ⟨(r / R) ^ 2, ⟨sq_pos_of_pos (div_pos hr0 hR), ?_⟩, ?_⟩
      · have hlt1 : r / R < 1 := (div_lt_one hR).mpr hrR
        nlinarith [div_nonneg hr0.le hR.le]
      · rw [sqrt_sq (div_nonneg hr0.le hR.le), mul_div_cancel₀ r hR.ne']
  have hinj : InjOn φ (Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ h
    dsimp only [φ] at h
    have hsq : Real.sqrt t₁ = Real.sqrt t₂ := mul_left_cancel₀ hR.ne' h
    have hsq2 := congrArg (· ^ 2) hsq
    simpa [sq_sqrt ht₁.1.le, sq_sqrt ht₂.1.le] using hsq2
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (R * (2 * Real.sqrt t)⁻¹) (Ioo 0 1) t := by
    intro t ht
    convert ((Real.hasDerivAt_sqrt ht.1.ne').const_mul R).hasDerivWithinAt using 1
    ring
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    hderiv hinj (fun r : ℝ ↦ C * (r ^ ((n : ℝ) - 1) * (R ^ 2 - r ^ 2) ^ (b - 1) *
      s.indicator (fun _ ↦ (1 : ℝ)) (r ^ 2 / R ^ 2)))
  rw [himg] at hsub
  rw [hlhs, hrhs, setIntegral_congr_fun measurableSet_Ioi hrew,
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self, hsub,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  have hsq_t : (φ t) ^ 2 / R ^ 2 = t := by
    dsimp only [φ]; rw [mul_pow, sq_sqrt ht0.le, mul_div_cancel_left₀ _ (sq_pos_of_pos hR).ne']
  have hR2_t : R ^ 2 - (φ t) ^ 2 = R ^ 2 * (1 - t) := by
    dsimp only [φ]; rw [mul_pow, sq_sqrt ht0.le]; ring
  have habs_d : |R * (2 * Real.sqrt t)⁻¹| = (1 / 2) * R * t ^ (-(1 / 2 : ℝ)) := by
    rw [abs_of_pos (by positivity), sqrt_eq_rpow, mul_inv, ← rpow_neg ht0.le]; ring
  have hrt_pow : (φ t) ^ ((n : ℝ) - 1) * t ^ (-(1 / 2 : ℝ)) = R ^ ((n : ℝ) - 1) * t ^ (a - 1) := by
    dsimp only [φ, a]
    rw [mul_rpow hR.le (sqrt_nonneg t), sqrt_eq_rpow, ← rpow_mul ht0.le, mul_assoc,
      ← rpow_add ht0]
    congr 2; ring
  have hR2_pow :
      (R ^ 2 - (φ t) ^ 2) ^ (b - 1) = R ^ (((d : ℝ) - (n : ℝ)) - 2) * (1 - t) ^ (b - 1) := by
    rw [hR2_t, mul_rpow (sq_nonneg R) ht1.le, ← rpow_natCast R 2, ← rpow_mul hR.le, Nat.cast_ofNat]
    congr 2; dsimp only [b]; ring
  have hR_tot : R ^ ((n : ℝ) - 1) * R ^ (((d : ℝ) - (n : ℝ)) - 2) * R = R ^ ((d : ℝ) - 2) := by
    nth_rw 3 [← rpow_one R]
    rw [← rpow_add hR, ← rpow_add hR]
    congr 1; ring
  rw [smul_eq_mul, hsq_t, habs_d, hR2_pow]
  calc
    (2 * π ^ ((n : ℝ) / 2) / Gamma ((n : ℝ) / 2)) *
        ((1 / 2) * R * t ^ (-(1 / 2 : ℝ)) *
          (C * ((φ t) ^ ((n : ℝ) - 1) * (R ^ (((d : ℝ) - (n : ℝ)) - 2) * (1 - t) ^ (b - 1)) *
            s.indicator (fun _ ↦ (1 : ℝ)) t))) =
      (2 * π ^ ((n : ℝ) / 2) / Gamma ((n : ℝ) / 2)) * C * (1 / 2) *
        (R ^ (((d : ℝ) - (n : ℝ)) - 2) * R *
          ((φ t) ^ ((n : ℝ) - 1) * t ^ (-(1 / 2 : ℝ)))) *
        (1 - t) ^ (b - 1) * s.indicator (fun _ ↦ (1 : ℝ)) t := by ring
    _ = (2 * π ^ ((n : ℝ) / 2) / Gamma ((n : ℝ) / 2)) * C * (1 / 2) *
        (R ^ ((n : ℝ) - 1) * R ^ (((d : ℝ) - (n : ℝ)) - 2) * R) *
        (t ^ (a - 1) * (1 - t) ^ (b - 1)) * s.indicator (fun _ ↦ (1 : ℝ)) t := by
      rw [hrt_pow]; ring
    _ = 1 / beta a b * ((t ^ (a - 1) * (1 - t) ^ (b - 1)) * s.indicator (fun _ ↦ (1 : ℝ)) t) := by
      rw [hR_tot]
      dsimp only [C, a, b]
      have hΓ : Gamma ((n : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
      have hpi : π ^ ((n : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
      have hR' : R ^ ((d : ℝ) - 2) ≠ 0 := (rpow_pos_of_pos hR _).ne'
      have hb' : beta ((n : ℝ) / 2) (((d : ℝ) - (n : ℝ)) / 2) ≠ 0 := (beta_pos ha hb).ne'
      field_simp [hΓ, hpi, hR', hb']

/-- Pushforward of `TauCeti.Probability.uniformSphereMeasure` on the unit sphere of
$\mathbb{R}^d$ ($1 \le n < d$) under scaled projection $u \mapsto R (u_1, \dots, u_n)$
(`R > 0`) equals the Barenblatt / radial symmetric Beta measure with density
`projectedSphereBarenblattDensity d n R` (`\label{rk:spherical}`). -/
theorem uniformSphereMeasure_map_take_eq_withDensity {d n : ℕ}
    (hn : 1 ≤ n) (hd : n + 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    let hn_le : n ≤ d := by omega
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          R • EuclideanSpace.take hn_le (u : EuclideanSpace ℝ (Fin d))) =
      volume.withDensity
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (projectedSphereBarenblattDensity d n R y)) := by
  intro hn_le
  let E_n := EuclideanSpace ℝ (Fin n)
  let μ_proj : Measure E_n :=
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        R • EuclideanSpace.take hn_le (u : EuclideanSpace ℝ (Fin d)))
  let ν : Measure E_n :=
    volume.withDensity (fun y ↦ ENNReal.ofReal (projectedSphereBarenblattDensity d n R y))
  have hnt_n : Nontrivial E_n := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    infer_instance
  let e_n : sphere (0 : E_n) 1 := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_of_nonneg zero_le_one]⟩
  let invSqrt : ℝ → ℝ := fun t ↦ R * Real.sqrt t
  have hinv_meas : Measurable invSqrt := by fun_prop
  have hsq_meas : Measurable (fun y : E_n ↦ ‖y‖ ^ 2 / R ^ 2) := by fun_prop
  have hnorm_eq : (invSqrt ∘ fun y : E_n ↦ ‖y‖ ^ 2 / R ^ 2) = (‖·‖) := by
    funext y
    dsimp only [Function.comp_apply, invSqrt]
    rw [sqrt_div (sq_nonneg ‖y‖), sqrt_sq (norm_nonneg y), sqrt_sq hR.le,
      mul_div_cancel₀ _ hR.ne']
  have hrad_eq : μ_proj.map (‖·‖) = ν.map (‖·‖) := by
    rw [← hnorm_eq, ← Measure.map_map hinv_meas hsq_meas,
      ← Measure.map_map hinv_meas hsq_meas,
      map_norm_sq_div_projected hn hd hR, map_norm_sq_div_withDensity_projected hn hd hR]
  let φ : ℝ → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal (if r < R then
      (Real.Gamma ((n : ℝ) / 2) / (Real.pi ^ ((n : ℝ) / 2) * R ^ ((d : ℝ) - 2) *
        ProbabilityTheory.beta ((n : ℝ) / 2) (((d : ℝ) - (n : ℝ)) / 2))) *
        (R ^ 2 - r ^ 2) ^ (((d : ℝ) - (n : ℝ) - 2) / 2)
    else 0)
  have hφ_meas : Measurable φ :=
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_const.mul ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _))
      measurable_const).ennreal_ofReal
  have hν_eq : ν = volume.withDensity fun y : E_n ↦ φ ‖y‖ := rfl
  have hν_fin : IsFiniteMeasure (volume.withDensity fun y : E_n ↦ φ ‖y‖) := by
    rw [← hν_eq]
    refine ⟨?_⟩
    obtain ⟨hint, hmass⟩ := integrable_projectedSphereBarenblattDensity hn hd hR
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (.of_forall (projectedSphereBarenblattDensity_nonneg hn hd hR)),
      hmass, ENNReal.ofReal_one]
    exact ENNReal.one_lt_top
  have hjoint_eq : μ_proj.map (fun y ↦ (TauCeti.sphereDirection e_n y, ‖y‖)) =
      ν.map (fun y ↦ (TauCeti.sphereDirection e_n y, ‖y‖)) := by
    rw [map_sphereDirection_prod_norm_projected hn hd hR e_n, hrad_eq, hν_eq,
      TauCeti.Probability.map_sphereDirection_prod_norm_withDensity e_n hφ_meas]
  let recov : sphere (0 : E_n) 1 × ℝ → E_n := fun p ↦ p.2 • (p.1 : E_n)
  have hrecov_meas : Measurable recov :=
    (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable
  have hrecov_id : (recov ∘ fun y : E_n ↦ (TauCeti.sphereDirection e_n y, ‖y‖)) = id := by
    funext y
    exact TauCeti.norm_smul_sphereDirection e_n y
  have hΦ₁_meas : Measurable (fun y : E_n ↦ (TauCeti.sphereDirection e_n y, ‖y‖)) :=
    (TauCeti.measurable_sphereDirection e_n).prodMk measurable_norm
  have hcongr := congrArg (Measure.map recov) hjoint_eq
  rw [Measure.map_map hrecov_meas hΦ₁_meas,
    Measure.map_map hrecov_meas hΦ₁_meas,
    hrecov_id, Measure.map_id, Measure.map_id] at hcongr
  exact hcongr

/-- Gaussian-normalized spherical projection construction (`\label{rk:spherical}`, lines 760–762):
if $Z \sim \mathcal{N}(0, I_d)$ on $\mathbb{R}^d$ ($1 \le n < d$) and $R > 0$, then
$R (Z / \|Z\|)_{1 \dots n}$ has density `projectedSphereBarenblattDensity d n R`. -/
theorem stdGaussian_map_sphereDirection_take_eq_withDensity {d n : ℕ}
    (hn : 1 ≤ n) (hd : n + 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (e_d : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    let hn_le : n ≤ d := by omega
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z : EuclideanSpace ℝ (Fin d) ↦ R • EuclideanSpace.take hn_le
          (TauCeti.sphereDirection e_d z : EuclideanSpace ℝ (Fin d))) =
      volume.withDensity
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (projectedSphereBarenblattDensity d n R y)) := by
  intro hn_le
  have hT_meas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      R • EuclideanSpace.take hn_le (u : EuclideanSpace ℝ (Fin d))) :=
    (continuous_const_smul R |>.comp (EuclideanSpace.continuous_take hn_le) |>.comp
      continuous_subtype_val).measurable
  have hcomp : (fun z : EuclideanSpace ℝ (Fin d) ↦
      R • EuclideanSpace.take hn_le (TauCeti.sphereDirection e_d z : EuclideanSpace ℝ (Fin d))) =
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        R • EuclideanSpace.take hn_le (u : EuclideanSpace ℝ (Fin d))) ∘
        TauCeti.sphereDirection e_d := rfl
  rw [hcomp, ← Measure.map_map hT_meas (TauCeti.measurable_sphereDirection e_d),
    TauCeti.Probability.stdGaussian_map_sphereDirection e_d]
  exact uniformSphereMeasure_map_take_eq_withDensity hn hd hR

/-! ### Historical `v1` counterexamples (corrected in `cutfast-arxiv2.tex` `v2`) -/

/-- Counterexample to the `v1` upper range of eq. (3.2) (`a > d - 2p` without `a < 2p - d`,
corrected to `-d < a < 2p - d` in `cutfast-arxiv2.tex` `v2`):
for $d = 3, p = 2, b = 1, a = 2$, we have $a = 2 > -1 = d - 2p$, yet $|x|^2 B(x)$ is not
integrable on $\mathbb{R}^3$. -/
theorem erratum_eqBac_not_integrable_of_pos :
    let d : ℕ := 3
    let p : ℝ := 2
    let b : ℝ := 1
    let a : ℝ := 2
    1 ≤ d ∧ (d : ℝ) / 2 < p ∧ 0 < b ∧ (d : ℝ) - 2 * p < a ∧
      ¬ Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ a * fullSpaceBarenblatt d p b x)
        volume := by
  intro d p b a
  refine ⟨by norm_num, by norm_num [d, p], by norm_num [b], by norm_num [d, p, a], ?_⟩
  intro hint
  have hint_rad : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (fun r : ℝ ↦ r ^ a * fullSpaceBarenblatt d p b
        (EuclideanSpace.single ⟨0, by norm_num [d]⟩ r)) ‖x‖) volume := by
    refine hint.congr (.of_forall fun x ↦ ?_)
    simp [fullSpaceBarenblatt_def]
  have hrad := (MeasureTheory.integrable_fun_norm_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f := fun r : ℝ ↦ r ^ a * fullSpaceBarenblatt d p b
      (EuclideanSpace.single ⟨0, by norm_num [d]⟩ r))).mp hint_rad
  rw [finrank_euclideanSpace_fin] at hrad
  set c := fullSpaceBarenblattConst d p b
  have hc : 0 < c := fullSpaceBarenblattConst_pos (by norm_num [d, p]) (by norm_num [b])
  set R₀ := max (1 : ℝ) (Real.sqrt c)
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsub : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) • (r ^ a * fullSpaceBarenblatt d p b
      (EuclideanSpace.single ⟨0, by norm_num [d]⟩ r))) (Ioi R₀) :=
    hrad.mono_set (Ioi_subset_Ioi hR₀.le)
  have hdom : IntegrableOn (fun r : ℝ ↦ (1 / 4 : ℝ) * r ^ (0 : ℝ)) (Ioi R₀) := by
    refine hsub.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
    rw [mem_Ioi] at hr
    have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr
    have hrc : Real.sqrt c < r := lt_of_le_of_lt (le_max_right _ _) hr
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have hcsq : c ≤ r ^ 2 := by
      calc
        c = Real.sqrt c ^ 2 := (sq_sqrt hc.le).symm
        _ ≤ r ^ 2 := by nlinarith [sqrt_nonneg c]
    have hbase : c + 1 * r ^ 2 ≤ 2 * r ^ 2 := by linarith
    have hpow : (2 * r ^ 2) ^ (-(2 : ℝ)) ≤ (c + 1 * r ^ 2) ^ (-(2 : ℝ)) :=
      rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num)
    have hval : (1 / 4 : ℝ) * r ^ (0 : ℝ) ≤
        r ^ (d - 1) • (r ^ a * fullSpaceBarenblatt d p b
          (EuclideanSpace.single ⟨0, by norm_num [d]⟩ r)) := by
      simp only [d, p, b, a, Nat.reduceSub, smul_eq_mul, fullSpaceBarenblatt_def,
        PiLp.norm_single, Real.norm_of_nonneg hr0.le, rpow_zero, mul_one]
      have h2r : (2 * r ^ 2) ^ (-(2 : ℝ)) = (1 / 4 : ℝ) * r ^ (-(4 : ℝ)) := by
        rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, rpow_intCast,
          show (-(4 : ℝ)) = ((-4 : ℤ) : ℝ) by norm_num, rpow_intCast]
        field_simp [hr0.ne']
        norm_num
      have hrr : r ^ (2 : ℕ) * (r ^ (2 : ℝ) * ((1 / 4 : ℝ) * r ^ (-(4 : ℝ)))) = 1 / 4 := by
        rw [show (-(4 : ℝ)) = ((-4 : ℤ) : ℝ) by norm_num, rpow_intCast, rpow_two]
        field_simp [hr0.ne']
      dsimp only [c, d, p, b, a] at hpow
      calc
        (1 / 4 : ℝ) =
            r ^ (2 : ℕ) * (r ^ (2 : ℝ) * ((2 * r ^ 2) ^ (-(2 : ℝ)))) := by
          rw [h2r, hrr]
        _ ≤ r ^ (2 : ℕ) * (r ^ (2 : ℝ) *
              ((fullSpaceBarenblattConst 3 2 1 + 1 * r ^ 2) ^ (-(2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hval
  have hdom' : IntegrableOn (fun r : ℝ ↦ r ^ (0 : ℝ)) (Ioi R₀) := by
    refine (hdom.const_mul (4 : ℝ)).congr (.of_forall fun r ↦ ?_)
    dsimp only
    ring
  have hnot := (integrableOn_Ioi_rpow_iff (s := (0 : ℝ)) hR₀).mp hdom'
  norm_num at hnot

/-- Counterexample to the `v1` lower range of eq. (3.2) (`a > d - 2p` without `a > -d`,
corrected to `-d < a < 2p - d` in `cutfast-arxiv2.tex` `v2`):
for $d = 3, p = 4, b = 1, a = -4$, we have $a = -4 > -5 = d - 2p$, yet $|x|^{-4} B(x)$ is not
integrable near the origin on $\mathbb{R}^3$. -/
theorem erratum_eqBac_not_integrable_of_neg :
    let d : ℕ := 3
    let p : ℝ := 4
    let b : ℝ := 1
    let a : ℝ := -4
    1 ≤ d ∧ (d : ℝ) / 2 < p ∧ 0 < b ∧ (d : ℝ) - 2 * p < a ∧
      ¬ Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ a * fullSpaceBarenblatt d p b x)
        volume := by
  intro d p b a
  refine ⟨by norm_num, by norm_num [d, p], by norm_num [b], by norm_num [d, p, a], ?_⟩
  intro hint
  have hint_rad : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (fun r : ℝ ↦ r ^ a * fullSpaceBarenblatt d p b
        (EuclideanSpace.single ⟨0, by norm_num [d]⟩ r)) ‖x‖) volume := by
    refine hint.congr (.of_forall fun x ↦ ?_)
    simp [fullSpaceBarenblatt_def]
  have hrad := (MeasureTheory.integrable_fun_norm_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f := fun r : ℝ ↦ r ^ a * fullSpaceBarenblatt d p b
      (EuclideanSpace.single ⟨0, by norm_num [d]⟩ r))).mp hint_rad
  rw [finrank_euclideanSpace_fin] at hrad
  set c := fullSpaceBarenblattConst d p b
  have hc : 0 < c := fullSpaceBarenblattConst_pos (by norm_num [d, p]) (by norm_num [b])
  have hsub : IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) • (r ^ a * fullSpaceBarenblatt d p b
      (EuclideanSpace.single ⟨0, by norm_num [d]⟩ r))) (Ioo 0 1) :=
    hrad.mono_set (fun _ hr ↦ (mem_Ioo.mp hr).1)
  have hdom : IntegrableOn (fun r : ℝ ↦ (c + 1) ^ (-(4 : ℝ)) * r ^ (-(2 : ℝ))) (Ioo 0 1) := by
    refine hsub.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_)
    rw [mem_Ioo] at hr
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 := hr.2
    have hbase : c + 1 * r ^ 2 ≤ c + 1 := by nlinarith
    have hpow : (c + 1) ^ (-(4 : ℝ)) ≤ (c + 1 * r ^ 2) ^ (-(4 : ℝ)) :=
      rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num)
    have hval : (c + 1) ^ (-(4 : ℝ)) * r ^ (-(2 : ℝ)) ≤
        r ^ (d - 1) • (r ^ a * fullSpaceBarenblatt d p b
          (EuclideanSpace.single ⟨0, by norm_num [d]⟩ r)) := by
      simp only [d, p, b, a, Nat.reduceSub, smul_eq_mul, fullSpaceBarenblatt_def,
        PiLp.norm_single, Real.norm_of_nonneg hr0.le]
      have hrr : r ^ (2 : ℕ) * (r ^ (-(4 : ℝ)) * (c + 1) ^ (-(4 : ℝ))) =
          (c + 1) ^ (-(4 : ℝ)) * r ^ (-(2 : ℝ)) := by
        rw [show (-(4 : ℝ)) = -4 by norm_num, show (-(2 : ℝ)) = -2 by norm_num,
          rpow_neg hr0.le, rpow_neg hr0.le,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          rpow_natCast, rpow_natCast]
        field_simp [hr0.ne']
      have hnonneg : 0 ≤ r ^ (2 : ℕ) * r ^ (-(4 : ℝ)) := by positivity
      dsimp only [c, d, p, b, a] at hpow
      calc
        (c + 1) ^ (-(4 : ℝ)) * r ^ (-(2 : ℝ)) =
            (r ^ (2 : ℕ) * r ^ (-(4 : ℝ))) * (c + 1) ^ (-(4 : ℝ)) := by rw [← hrr]; ring
        _ ≤ (r ^ (2 : ℕ) * r ^ (-(4 : ℝ))) * (c + 1 * r ^ 2) ^ (-(4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow hnonneg
        _ = _ := by ring
    rw [Real.norm_of_nonneg (by positivity)]
    exact hval
  have hdom' : IntegrableOn (fun r : ℝ ↦ r ^ (-(2 : ℝ))) (Ioo 0 1) := by
    have hpos : (c + 1) ^ (-(4 : ℝ)) ≠ 0 := (rpow_pos_of_pos (by positivity) _).ne'
    refine (hdom.const_mul ((c + 1) ^ (-(4 : ℝ)))⁻¹).congr (.of_forall fun r ↦ ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  have hnot := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(2 : ℝ)) zero_lt_one).mp hdom'
  norm_num at hnot

/-- Counterexample to the `v1` unscaled constant $C = 2 / (R^{d-2} \mathrm{Beta}(n/2, (d-n)/2))$
in Remark 4.3 (corrected to $C = \Gamma(n/2) / (\pi^{n/2} R^{d-2} \mathrm{Beta}(n/2, (d-n)/2))$ in
`cutfast-arxiv2.tex` `v2`): for $d = 4, n = 1, R = 1$, the density with that prefactor integrates to
$2 \ne 1$ on $\mathbb{R}^1$ (missing the factor $1/2$ in dimension $n = 1$, where
$\Gamma(1/2) / \pi^{1/2} = 1$). -/
theorem erratum_rkSpherical_const_ne_one :
    let d : ℕ := 4
    let n : ℕ := 1
    let R : ℝ := 1
    let rawC := 2 / (R ^ (d - 2) * ProbabilityTheory.beta ((n : ℝ) / 2) (((d : ℝ) - (n : ℝ)) / 2))
    (∫ y : EuclideanSpace ℝ (Fin n),
        if ‖y‖ < R then rawC * (R ^ 2 - ‖y‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) - 2) / 2) else 0) =
      (2 : ℝ) ∧
    (∫ y : EuclideanSpace ℝ (Fin n),
        if ‖y‖ < R then rawC * (R ^ 2 - ‖y‖ ^ 2) ^ (((d : ℝ) - (n : ℝ) - 2) / 2) else 0) ≠ 1 := by
  intro d n R rawC
  have h1 := integral_projectedSphereBarenblattDensity_eq_one (d := 4) (n := 1) (R := 1)
    (by norm_num) (by norm_num) zero_lt_one
  have hratio : rawC = (2 : ℝ) *
      (Real.Gamma ((1 : ℝ) / 2) / (Real.pi ^ ((1 : ℝ) / 2) * (1 : ℝ) ^ ((4 : ℝ) - 2) *
        ProbabilityTheory.beta ((1 : ℝ) / 2) (((4 : ℝ) - (1 : ℝ)) / 2))) := by
    dsimp only [rawC, d, n, R]
    norm_num [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos,
      (ProbabilityTheory.beta_pos (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 3 / 2)).ne']
  have hrew : ∀ y : EuclideanSpace ℝ (Fin 1),
      (if ‖y‖ < 1 then rawC * (1 ^ 2 - ‖y‖ ^ 2) ^ (((4 : ℝ) - (1 : ℝ) - 2) / 2) else 0) =
        (2 : ℝ) * projectedSphereBarenblattDensity 4 1 1 y := by
    intro y
    rw [projectedSphereBarenblattDensity_def]
    split_ifs with hy
    · rw [hratio]; push_cast; ring
    · ring
  dsimp only [d, n, R]
  push_cast
  simp_rw [hrew]
  rw [integral_const_mul, h1, mul_one]
  exact ⟨rfl, by norm_num⟩

end Papers.arxiv_2503_11770
end

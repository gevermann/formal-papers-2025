module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris, "Ergodic Mutual Information and Outage
   Probability for SIM-Assisted Holographic MIMO Communications", arXiv:2510.20307 (v1),
   https://arxiv.org/abs/2510.20307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.KroneckerFixedPoint
public import Papers.arxiv_2510_20307.Defs
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Finite-SNR Diversity-Multiplexing Trade-off for SIM-Assisted HMIMO

This module formalizes the finite-SNR multiplexing gain, implicit SNR differentiation of the
Kronecker deterministic fixed-point parameters, resolvent matrices, variance components,
deterministic log-determinant equivalent, fluctuation variance, and SNR ratio `G(z)`, together
with the closed-form finite-SNR diversity-multiplexing trade-off (DMT) formula, its dual-SIM
specialization, and qualitative trade-off properties with an unconditional isotropic witness.

## Main definitions

* `Papers.arxiv_2510_20307.exactMultiplexingGain`,
  `Papers.arxiv_2510_20307.approxMultiplexingGain`,
  `Papers.arxiv_2510_20307.rateOfMultiplexingGain`: exact and deterministic-equivalent
  finite-SNR multiplexing gain and its inverse rate threshold.
* `Papers.arxiv_2510_20307.kroneckerStabilityDenom`,
  `Papers.arxiv_2510_20307.kroneckerFixedPointDerivFst`,
  `Papers.arxiv_2510_20307.kroneckerFixedPointDerivSnd`,
  `Papers.arxiv_2510_20307.kroneckerGammaRDeriv`,
  `Papers.arxiv_2510_20307.kroneckerGammaTDeriv`,
  `Papers.arxiv_2510_20307.kroneckerVarianceDeriv`: explicit closed-form SNR derivatives of
  the coupled Kronecker fixed-point parameters, squared-resolvent traces, and variance.
* `Papers.arxiv_2510_20307.snrRatioG`, `Papers.arxiv_2510_20307.snrRatioGDeriv`:
  deterministic mean-to-standard-deviation SNR ratio and its SNR derivative.
* `Papers.arxiv_2510_20307.outageAtMultiplexingGain`,
  `Papers.arxiv_2510_20307.finiteSNRDiversityGain`,
  `Papers.arxiv_2510_20307.simFiniteSNRDiversityGain`: approximated outage probability at fixed
  multiplexing gain and finite-SNR diversity gain for general Kronecker and dual-SIM channels.

## Main results

* `Papers.arxiv_2510_20307.approxMultiplexingGain_rateOfMultiplexingGain`,
  `Papers.arxiv_2510_20307.rateOfMultiplexingGain_approxMultiplexingGain`: reciprocity of the
  approximated multiplexing gain and rate threshold.
* `Papers.arxiv_2510_20307.hasDerivAt_kroneckerFixedPoint_fst`,
  `Papers.arxiv_2510_20307.hasDerivAt_kroneckerFixedPoint_snd`,
  `Papers.arxiv_2510_20307.kroneckerFixedPointDeriv_linearSystem`,
  `Papers.arxiv_2510_20307.kroneckerFixedPointDeriv_unique`,
  `Papers.arxiv_2510_20307.kroneckerFixedPointDerivFst_neg`,
  `Papers.arxiv_2510_20307.kroneckerFixedPointDerivSnd_neg`: implicit SNR differentiation of
  the canonical Kronecker fixed point, unique linear system characterization, and strict
  negativity of both derivatives.
* `Papers.arxiv_2510_20307.hasDerivAt_kroneckerResolventR`,
  `Papers.arxiv_2510_20307.hasDerivAt_kroneckerResolventT`,
  `Papers.arxiv_2510_20307.hasDerivAt_kroneckerGammaR`,
  `Papers.arxiv_2510_20307.hasDerivAt_kroneckerGammaT`,
  `Papers.arxiv_2510_20307.hasDerivAt_kroneckerDetEquiv`,
  `Papers.arxiv_2510_20307.hasDerivAt_kroneckerVariance`,
  `Papers.arxiv_2510_20307.hasDerivAt_snrRatioG`: exact SNR derivatives of the resolvents,
  variance components, deterministic log-determinant equivalent, variance, and SNR ratio.
* `Papers.arxiv_2510_20307.hasDerivAt_log_outageAtMultiplexingGain`,
  `Papers.arxiv_2510_20307.finiteSNRDiversityGain_eq`,
  `Papers.arxiv_2510_20307.simFiniteSNRDiversityGain_eq`,
  `Papers.arxiv_2510_20307.finiteSNRDiversityGain_pos`,
  `Papers.arxiv_2510_20307.finiteSNRDiversityGain_at_max_multiplexing`,
  `Papers.arxiv_2510_20307.snrRatioGDeriv_one_one_pos`,
  `Papers.arxiv_2510_20307.finiteSNRDiversityGain_one_one_pos`: closed-form finite-SNR DMT
  identity, dual-SIM specialization, positivity below maximum spatial multiplexing, vanishing at
  full multiplexing, and unconditional isotropic witness.

## Source correspondence

* `arXiv:2510.20307v1`, finite-SNR multiplexing gain, finite-SNR DMT closed
  form, and implicit SNR differentiation.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_20307

open Matrix MeasureTheory ProbabilityTheory Filter Topology Unitary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Finite-SNR Multiplexing Gain and Rate Reciprocity -/

/-- Exact finite-SNR multiplexing gain `min(M, N) * R / E[C(ρ)]` under the Rayleigh fading law. -/
noncomputable def exactMultiplexingGain {Nr Nt N M : ℕ}
    (D : Matrix (Fin Nr) (Fin N) ℂ) (RR : Matrix (Fin N) (Fin N) ℂ)
    (RT : Matrix (Fin M) (Fin M) ℂ) (P : Matrix (Fin M) (Fin Nt) ℂ)
    (β ρ R : ℝ) : ℝ :=
  (min M N : ℝ) * R /
    (∫ G_tilde, mutualInfo ρ (totalChannel D RR RT P G_tilde) ∂rayleighChannelLaw N M β)

/-- Explicit formula for `exactMultiplexingGain`. -/
theorem exactMultiplexingGain_def {Nr Nt N M : ℕ}
    (D : Matrix (Fin Nr) (Fin N) ℂ) (RR : Matrix (Fin N) (Fin N) ℂ)
    (RT : Matrix (Fin M) (Fin M) ℂ) (P : Matrix (Fin M) (Fin Nt) ℂ)
    (β ρ R : ℝ) :
    exactMultiplexingGain D RR RT P β ρ R =
      (min M N : ℝ) * R /
        (∫ G_tilde, mutualInfo ρ (totalChannel D RR RT P G_tilde)
          ∂rayleighChannelLaw N M β) := by rfl

/-- Approximated deterministic-equivalent finite-SNR multiplexing gain `min(M, N) * R / Cbar`. -/
noncomputable def approxMultiplexingGain (M N : ℕ) (Cbar R : ℝ) : ℝ := (min M N : ℝ) * R / Cbar

/-- Explicit formula for `approxMultiplexingGain`. -/
theorem approxMultiplexingGain_def (M N : ℕ) (Cbar R : ℝ) :
    approxMultiplexingGain M N Cbar R = (min M N : ℝ) * R / Cbar := by rfl

/-- Transmission rate threshold `w * Cbar / min(M, N)` corresponding to multiplexing gain `w`. -/
noncomputable def rateOfMultiplexingGain (M N : ℕ) (Cbar w : ℝ) : ℝ := w * Cbar / (min M N : ℝ)

/-- Explicit formula for `rateOfMultiplexingGain`. -/
theorem rateOfMultiplexingGain_def (M N : ℕ) (Cbar w : ℝ) :
    rateOfMultiplexingGain M N Cbar w = w * Cbar / (min M N : ℝ) := by rfl

/-- At zero rate, the approximated multiplexing gain vanishes. -/
@[simp] theorem approxMultiplexingGain_zero_rate (M N : ℕ) (Cbar : ℝ) :
    approxMultiplexingGain M N Cbar 0 = 0 := by simp [approxMultiplexingGain_def]

/-- At zero multiplexing gain, the rate threshold vanishes. -/
@[simp] theorem rateOfMultiplexingGain_zero (M N : ℕ) (Cbar : ℝ) :
    rateOfMultiplexingGain M N Cbar 0 = 0 := by simp [rateOfMultiplexingGain_def]

/-- Reciprocity: `approxMultiplexingGain` recovers `w` from `rateOfMultiplexingGain`. -/
theorem approxMultiplexingGain_rateOfMultiplexingGain {M N : ℕ} {Cbar : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hCbar : 0 < Cbar) (w : ℝ) :
    approxMultiplexingGain M N Cbar (rateOfMultiplexingGain M N Cbar w) = w := by
  have hq : (0 : ℝ) < (min M N : ℝ) := by exact_mod_cast (lt_min hM hN)
  rw [approxMultiplexingGain_def, rateOfMultiplexingGain_def]; field_simp [hq.ne', hCbar.ne']

/-- Inverse reciprocity: `rateOfMultiplexingGain` recovers `R` from `approxMultiplexingGain`. -/
theorem rateOfMultiplexingGain_approxMultiplexingGain {M N : ℕ} {Cbar : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hCbar : 0 < Cbar) (R : ℝ) :
    rateOfMultiplexingGain M N Cbar (approxMultiplexingGain M N Cbar R) = R := by
  have hq : (0 : ℝ) < (min M N : ℝ) := by exact_mod_cast (lt_min hM hN)
  rw [rateOfMultiplexingGain_def, approxMultiplexingGain_def]; field_simp [hq.ne', hCbar.ne']

/-- Normalized outage threshold `(R(w) - Cbar) / s` equals `-((q - w) / q) * (Cbar / s)`. -/
theorem rateOfMultiplexingGain_sub_div_eq {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (Cbar s w : ℝ) :
    (rateOfMultiplexingGain M N Cbar w - Cbar) / s =
      -(((min M N : ℝ) - w) / (min M N : ℝ)) * (Cbar / s) := by
  have hq : (0 : ℝ) < (min M N : ℝ) := by exact_mod_cast (lt_min hM hN)
  rw [rateOfMultiplexingGain_def]
  by_cases hs : s = 0; · simp [hs]
  field_simp [hq.ne', hs]; ring

/-! ### 2. Explicit Derivative Formulas and Spectral Differentiation Helpers -/

section KroneckerCalculus

variable {ιR ιT : Type*} [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]

/-- Stability denominator `1 - ρ² γ γ̃` of the coupled Kronecker fixed-point system. -/
noncomputable def kroneckerStabilityDenom
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ) : ℝ :=
  1 - ρ ^ 2 * kroneckerGammaR RbarR RbarT α ρ * kroneckerGammaT RbarR RbarT α ρ

/-- Explicit formula for `kroneckerStabilityDenom`. -/
theorem kroneckerStabilityDenom_def
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ) :
    kroneckerStabilityDenom RbarR RbarT α ρ =
      1 - ρ ^ 2 * kroneckerGammaR RbarR RbarT α ρ * kroneckerGammaT RbarR RbarT α ρ := by rfl

/-- Closed-form SNR derivative `f'(ρ) = (-γ f̃ + ρ γ γ̃ f) / Δ` of the first fixed-point
component. -/
noncomputable def kroneckerFixedPointDerivFst
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ) : ℝ :=
  let p := kroneckerFixedPoint RbarR RbarT α ρ
  let γ := kroneckerGammaR RbarR RbarT α ρ
  let γt := kroneckerGammaT RbarR RbarT α ρ
  (-γ * p.2 + ρ * γ * γt * p.1) / kroneckerStabilityDenom RbarR RbarT α ρ

/-- Explicit formula for `kroneckerFixedPointDerivFst`. -/
theorem kroneckerFixedPointDerivFst_def
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ) :
    kroneckerFixedPointDerivFst RbarR RbarT α ρ =
      (-kroneckerGammaR RbarR RbarT α ρ * (kroneckerFixedPoint RbarR RbarT α ρ).2 +
        ρ * kroneckerGammaR RbarR RbarT α ρ * kroneckerGammaT RbarR RbarT α ρ *
          (kroneckerFixedPoint RbarR RbarT α ρ).1) /
        kroneckerStabilityDenom RbarR RbarT α ρ := by rfl

/-- Closed-form SNR derivative `f̃'(ρ) = (-γ̃ f + ρ γ γ̃ f̃) / Δ` of the second fixed-point
component. -/
noncomputable def kroneckerFixedPointDerivSnd
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ) : ℝ :=
  let p := kroneckerFixedPoint RbarR RbarT α ρ
  let γ := kroneckerGammaR RbarR RbarT α ρ
  let γt := kroneckerGammaT RbarR RbarT α ρ
  (-γt * p.1 + ρ * γ * γt * p.2) / kroneckerStabilityDenom RbarR RbarT α ρ

/-- Explicit formula for `kroneckerFixedPointDerivSnd`. -/
theorem kroneckerFixedPointDerivSnd_def
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ) :
    kroneckerFixedPointDerivSnd RbarR RbarT α ρ =
      (-kroneckerGammaT RbarR RbarT α ρ * (kroneckerFixedPoint RbarR RbarT α ρ).1 +
        ρ * kroneckerGammaR RbarR RbarT α ρ * kroneckerGammaT RbarR RbarT α ρ *
          (kroneckerFixedPoint RbarR RbarT α ρ).2) /
        kroneckerStabilityDenom RbarR RbarT α ρ := by rfl

/-- Closed-form SNR derivative `γ'(ρ) = -2 α Re Tr((RbarR S)³) (f̃ + ρ f̃')`. -/
noncomputable def kroneckerGammaRDeriv
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ) : ℝ :=
  (-2 * α * ((RbarR * kroneckerResolventR RbarR
      (ρ * (kroneckerFixedPoint RbarR RbarT α ρ).2)) ^ 3).trace.re) *
    ((kroneckerFixedPoint RbarR RbarT α ρ).2 +
      ρ * kroneckerFixedPointDerivSnd RbarR RbarT α ρ)

/-- Explicit formula for `kroneckerGammaRDeriv`. -/
theorem kroneckerGammaRDeriv_def
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ) :
    kroneckerGammaRDeriv RbarR RbarT α ρ =
      -2 * α * ((RbarR * kroneckerResolventR RbarR
        (ρ * (kroneckerFixedPoint RbarR RbarT α ρ).2)) ^ 3).trace.re *
        ((kroneckerFixedPoint RbarR RbarT α ρ).2 +
          ρ * kroneckerFixedPointDerivSnd RbarR RbarT α ρ) := by rfl

/-- Closed-form SNR derivative `γ̃'(ρ) = -2 α Re Tr((RbarT S̃)³) (f + ρ f')`. -/
noncomputable def kroneckerGammaTDeriv
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ) : ℝ :=
  (-2 * α * ((RbarT * kroneckerResolventR RbarT
      (ρ * (kroneckerFixedPoint RbarR RbarT α ρ).1)) ^ 3).trace.re) *
    ((kroneckerFixedPoint RbarR RbarT α ρ).1 +
      ρ * kroneckerFixedPointDerivFst RbarR RbarT α ρ)

/-- Explicit formula for `kroneckerGammaTDeriv`. -/
theorem kroneckerGammaTDeriv_def
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ) :
    kroneckerGammaTDeriv RbarR RbarT α ρ =
      -2 * α * ((RbarT * kroneckerResolventR RbarT
        (ρ * (kroneckerFixedPoint RbarR RbarT α ρ).1)) ^ 3).trace.re *
        ((kroneckerFixedPoint RbarR RbarT α ρ).1 +
          ρ * kroneckerFixedPointDerivFst RbarR RbarT α ρ) := by rfl

/-- Closed-form SNR derivative `V'(ρ) = (2 ρ γ γ̃ + ρ² (γ' γ̃ + γ γ̃')) / (1 - ρ² γ γ̃)`. -/
noncomputable def kroneckerVarianceDeriv
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ) : ℝ :=
  let γ := kroneckerGammaR RbarR RbarT α ρ
  let γt := kroneckerGammaT RbarR RbarT α ρ
  let γ' := kroneckerGammaRDeriv RbarR RbarT α ρ
  let γt' := kroneckerGammaTDeriv RbarR RbarT α ρ
  (2 * ρ * γ * γt + ρ ^ 2 * (γ' * γt + γ * γt')) / kroneckerStabilityDenom RbarR RbarT α ρ

/-- Explicit formula for `kroneckerVarianceDeriv`. -/
theorem kroneckerVarianceDeriv_def
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ) :
    kroneckerVarianceDeriv RbarR RbarT α ρ =
      (2 * ρ * kroneckerGammaR RbarR RbarT α ρ * kroneckerGammaT RbarR RbarT α ρ +
        ρ ^ 2 * (kroneckerGammaRDeriv RbarR RbarT α ρ * kroneckerGammaT RbarR RbarT α ρ +
          kroneckerGammaR RbarR RbarT α ρ * kroneckerGammaTDeriv RbarR RbarT α ρ)) /
        kroneckerStabilityDenom RbarR RbarT α ρ := by rfl

/-- Mean-to-standard-deviation deterministic SNR ratio `G(z) = C̄(z) / √V(z)`. -/
noncomputable def snrRatioG
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α z : ℝ) : ℝ :=
  kroneckerDetEquiv RbarR RbarT α z / Real.sqrt (kroneckerVariance RbarR RbarT α z)

/-- Explicit formula for `snrRatioG`. -/
theorem snrRatioG_def
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α z : ℝ) :
    snrRatioG RbarR RbarT α z =
      kroneckerDetEquiv RbarR RbarT α z / Real.sqrt (kroneckerVariance RbarR RbarT α z) := by rfl

/-- Closed-form SNR derivative `G'(ρ) = (C̄'(ρ) V(ρ) - (1/2) C̄(ρ) V'(ρ)) / V(ρ)^(3/2)`. -/
noncomputable def snrRatioGDeriv
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ) : ℝ :=
  let p := kroneckerFixedPoint RbarR RbarT α ρ
  let Cbar := kroneckerDetEquiv RbarR RbarT α ρ
  let V := kroneckerVariance RbarR RbarT α ρ
  (((1 / α) * p.1 * p.2) * V - (1 / 2 : ℝ) * Cbar * kroneckerVarianceDeriv RbarR RbarT α ρ) /
    V ^ (3 / 2 : ℝ)

/-- Explicit formula for `snrRatioGDeriv`. -/
theorem snrRatioGDeriv_def
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α ρ : ℝ) :
    snrRatioGDeriv RbarR RbarT α ρ =
      (((1 / α) * (kroneckerFixedPoint RbarR RbarT α ρ).1 *
          (kroneckerFixedPoint RbarR RbarT α ρ).2) * kroneckerVariance RbarR RbarT α ρ -
        (1 / 2 : ℝ) * kroneckerDetEquiv RbarR RbarT α ρ *
          kroneckerVarianceDeriv RbarR RbarT α ρ) /
        kroneckerVariance RbarR RbarT α ρ ^ (3 / 2 : ℝ) := by rfl

/-- Trace identity `kroneckerGammaRDeriv = 2 α Re Tr(RbarR S RbarR S')`. -/
theorem kroneckerGammaRDeriv_eq_trace
    {RbarR : Matrix ιR ιR ℂ} {RbarT : Matrix ιT ιT ℂ} {α ρ : ℝ} :
    let p := kroneckerFixedPoint RbarR RbarT α ρ
    let S := kroneckerResolventR RbarR (ρ * p.2)
    let S' := -((p.2 + ρ * kroneckerFixedPointDerivSnd RbarR RbarT α ρ : ℝ) : ℂ) •
      (S * RbarR * S)
    kroneckerGammaRDeriv RbarR RbarT α ρ = 2 * α * (RbarR * S * RbarR * S').trace.re := by
  dsimp only; rw [kroneckerGammaRDeriv_def]
  set c := (kroneckerFixedPoint RbarR RbarT α ρ).2 +
    ρ * kroneckerFixedPointDerivSnd RbarR RbarT α ρ
  set S := kroneckerResolventR RbarR (ρ * (kroneckerFixedPoint RbarR RbarT α ρ).2)
  have hmul : RbarR * S * RbarR * (-((c : ℝ) : ℂ) • (S * RbarR * S)) =
      (((-c : ℝ) : ℂ)) • ((RbarR * S) ^ 3) := by
    rw [Matrix.mul_smul, pow_three, Complex.ofReal_neg]; simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring

/-- Trace identity `kroneckerGammaTDeriv = 2 α Re Tr(RbarT S̃ RbarT S̃')`. -/
theorem kroneckerGammaTDeriv_eq_trace
    {RbarR : Matrix ιR ιR ℂ} {RbarT : Matrix ιT ιT ℂ} {α ρ : ℝ} :
    let p := kroneckerFixedPoint RbarR RbarT α ρ
    let St := kroneckerResolventR RbarT (ρ * p.1)
    let St' := -((p.1 + ρ * kroneckerFixedPointDerivFst RbarR RbarT α ρ : ℝ) : ℂ) •
      (St * RbarT * St)
    kroneckerGammaTDeriv RbarR RbarT α ρ = 2 * α * (RbarT * St * RbarT * St').trace.re := by
  dsimp only; rw [kroneckerGammaTDeriv_def]
  set c := (kroneckerFixedPoint RbarR RbarT α ρ).1 +
    ρ * kroneckerFixedPointDerivFst RbarR RbarT α ρ
  set St := kroneckerResolventR RbarT (ρ * (kroneckerFixedPoint RbarR RbarT α ρ).1)
  have hmul : RbarT * St * RbarT * (-((c : ℝ) : ℂ) • (St * RbarT * St)) =
      (((-c : ℝ) : ℂ)) • ((RbarT * St) ^ 3) := by
    rw [Matrix.mul_smul, pow_three, Complex.ofReal_neg]; simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring

private lemma one_add_smul_eq_conjStarAlgAut_local {R : Matrix ιR ιR ℂ}
    (hR : R.PosSemidef) (c : ℝ) :
    1 + (c : ℂ) • R = conjStarAlgAut ℂ _ hR.isHermitian.eigenvectorUnitary
      (diagonal fun i ↦ ((1 + c * hR.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
  have hdiag : (diagonal fun i ↦ ((1 + c * hR.isHermitian.eigenvalues i : ℝ) : ℂ)) =
      1 + (c : ℂ) • diagonal (RCLike.ofReal ∘ hR.isHermitian.eigenvalues) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, map_add, map_one, map_smul, ← hR.isHermitian.spectral_theorem]

private lemma kroneckerResolventR_eq_conj_local {R : Matrix ιR ιR ℂ}
    (hR : R.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    kroneckerResolventR R c = conjStarAlgAut ℂ _ hR.isHermitian.eigenvectorUnitary
      (diagonal fun i ↦ (((1 + c * hR.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) := by
  rw [kroneckerResolventR_def]; refine Matrix.inv_eq_right_inv ?_
  rw [one_add_smul_eq_conjStarAlgAut_local hR c, ← map_mul, diagonal_mul_diagonal]
  have hdiag : (diagonal fun i ↦ ((1 + c * hR.isHermitian.eigenvalues i : ℝ) : ℂ) *
      (((1 + c * hR.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij
      have hne : (1 : ℂ) + (c : ℂ) * (hR.isHermitian.eigenvalues i : ℂ) ≠ 0 := by
        exact_mod_cast (by nlinarith [hR.eigenvalues_nonneg i] :
          0 < 1 + c * hR.isHermitian.eigenvalues i).ne'
      simp [hne]
    · simp [hij]
  rw [hdiag, map_one]

private lemma trace_mul_kroneckerResolventR_cube_re {R : Matrix ιR ιR ℂ}
    (hR : R.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((R * kroneckerResolventR R c) ^ 3).trace.re =
      ∑ i, (hR.isHermitian.eigenvalues i / (1 + c * hR.isHermitian.eigenvalues i)) ^ 3 := by
  have hRS : R * kroneckerResolventR R c = conjStarAlgAut ℂ _ hR.isHermitian.eigenvectorUnitary
      (diagonal fun i ↦ ((hR.isHermitian.eigenvalues i /
        (1 + c * hR.isHermitian.eigenvalues i) : ℝ) : ℂ)) := by
    rw [kroneckerResolventR_eq_conj_local hR hc]
    conv_lhs => arg 1; rw [hR.isHermitian.spectral_theorem]
    rw [← map_mul, diagonal_mul_diagonal]; congr 2; ext i; simp [div_eq_mul_inv]
  have hpow : (R * kroneckerResolventR R c) ^ 3 =
      conjStarAlgAut ℂ _ hR.isHermitian.eigenvectorUnitary
        (diagonal fun i ↦ (((hR.isHermitian.eigenvalues i /
          (1 + c * hR.isHermitian.eigenvalues i)) ^ 3 : ℝ) : ℂ)) := by
    rw [hRS, pow_three, ← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2; ext i; push_cast; ring
  rw [hpow, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re]

private lemma resolvent_mul_self_eq_conj {R : Matrix ιR ιR ℂ}
    (hR : R.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    kroneckerResolventR R c * R * kroneckerResolventR R c =
      conjStarAlgAut ℂ _ hR.isHermitian.eigenvectorUnitary
        (diagonal fun i ↦ ((hR.isHermitian.eigenvalues i /
          (1 + c * hR.isHermitian.eigenvalues i) ^ 2 : ℝ) : ℂ)) := by
  rw [kroneckerResolventR_eq_conj_local hR hc]
  conv_lhs => arg 1; arg 2; rw [hR.isHermitian.spectral_theorem]
  rw [← map_mul, ← map_mul, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 2; ext i; simp [div_eq_mul_inv, sq]; ring

private lemma hasStrictFDerivAt_spectralSum {ι : Type*} [Fintype ι]
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (α : ℝ) {z x : ℝ} (hz : 0 < z) (hx : 0 < x) :
    HasStrictFDerivAt (fun u : ℝ × ℝ ↦ α * ∑ i : ι, lam i / (1 + u.1 * u.2 * lam i))
      ((-α * ∑ i : ι, (lam i / (1 + z * x * lam i)) ^ 2) •
        (x • ContinuousLinearMap.fst ℝ ℝ ℝ + z • ContinuousLinearMap.snd ℝ ℝ ℝ)) (z, x) := by
  have hterm : ∀ i : ι, HasStrictFDerivAt (fun u : ℝ × ℝ ↦ lam i / (1 + u.1 * u.2 * lam i))
      ((-(lam i / (1 + z * x * lam i)) ^ 2) •
        (x • ContinuousLinearMap.fst ℝ ℝ ℝ + z • ContinuousLinearMap.snd ℝ ℝ ℝ)) (z, x) := by
    intro i
    have hden_pos : 0 < 1 + z * x * lam i := by nlinarith [hlam i, mul_pos hz hx]
    have hprod := (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (z, x))).mul
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (z, x)))
    have hden : HasStrictFDerivAt (fun u : ℝ × ℝ ↦ 1 + u.1 * u.2 * lam i)
        (lam i • (z • ContinuousLinearMap.snd ℝ ℝ ℝ + x • ContinuousLinearMap.fst ℝ ℝ ℝ))
        (z, x) :=
      ((hasStrictFDerivAt_const (1 : ℝ) (z, x)).add (hprod.mul_const (lam i))).congr_fderiv
        (by rw [zero_add])
    have hinv : HasStrictFDerivAt (fun u : ℝ × ℝ ↦ (1 + u.1 * u.2 * lam i)⁻¹)
        ((-(1 + z * x * lam i) ^ 2)⁻¹ •
          (lam i • (z • ContinuousLinearMap.snd ℝ ℝ ℝ + x • ContinuousLinearMap.fst ℝ ℝ ℝ)))
        (z, x) := by
      refine ((hasStrictDerivAt_inv hden_pos.ne').hasStrictFDerivAt.comp (z, x) hden).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.comp_apply]; ring)
    refine ((hinv.const_mul (lam i)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_))
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by simp [div_eq_mul_inv])
    simp only [smul_apply, add_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']
    field_simp [hden_pos.ne']; ring
  have hsum := (HasStrictFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul α
  refine (hsum.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ by simp)
  simp only [smul_apply, add_apply, sum_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  calc
    α * ∑ i, -((lam i / (1 + z * x * lam i)) ^ 2) * (x * v.1 + z * v.2)
        = (α * ∑ i, -((lam i / (1 + z * x * lam i)) ^ 2)) * (x * v.1 + z * v.2) := by
          rw [← Finset.sum_mul, mul_assoc]
    _ = (-α * ∑ i, (lam i / (1 + z * x * lam i)) ^ 2) * (x * v.1 + z * v.2) := by
          rw [Finset.sum_neg_distrib]; ring

private lemma hasDerivAt_kroneckerResolvent_of_hasDerivAt {R : Matrix ιR ιR ℂ}
    (hR : R.PosSemidef) {c : ℝ → ℝ} {c' ρ : ℝ} (hc : HasDerivAt c c' ρ) (hc0 : 0 < c ρ) :
    HasDerivAt (fun z ↦ kroneckerResolventR R (c z))
      (-((c' : ℝ) : ℂ) • (kroneckerResolventR R (c ρ) * R * kroneckerResolventR R (c ρ))) ρ := by
  let lam := hR.isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hR.eigenvalues_nonneg
  let U : Matrix ιR ιR ℂ := hR.isHermitian.eigenvectorUnitary
  let Ustar : Matrix ιR ιR ℂ := star (hR.isHermitian.eigenvectorUnitary : Matrix ιR ιR ℂ)
  let E : ιR → Matrix ιR ιR ℂ := fun k ↦
    U * diagonal (fun i ↦ if i = k then (1 : ℂ) else 0) * Ustar
  have hdiag_decomp : ∀ v : ιR → ℝ,
      U * diagonal (fun i ↦ (v i : ℂ)) * Ustar = ∑ k : ιR, v k • E k := by
    intro v
    have hd : diagonal (fun i ↦ (v i : ℂ)) =
        ∑ k : ιR, v k • diagonal (fun i ↦ if i = k then (1 : ℂ) else 0) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.sum_apply, Complex.real_smul]
      · simp [Matrix.sum_apply, hij]
    rw [hd, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [E]
  have h_ev : (fun z ↦ kroneckerResolventR R (c z)) =ᶠ[𝓝 ρ]
      fun z ↦ ∑ k : ιR, ((1 + c z * lam k)⁻¹ : ℝ) • E k := by
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hc0)] with z hz
    rw [kroneckerResolventR_eq_conj_local hR hz.le, Unitary.conjStarAlgAut_apply]
    exact hdiag_decomp (fun k ↦ (1 + c z * lam k)⁻¹)
  have hterm : ∀ k : ιR, HasDerivAt (fun z : ℝ ↦ ((1 + c z * lam k)⁻¹ : ℝ) • E k)
      ((-(c' * lam k) / (1 + c ρ * lam k) ^ 2) • E k) ρ := by
    intro k
    have hden : 0 < 1 + c ρ * lam k := by nlinarith [hlam k]
    have hreal : HasDerivAt (fun z ↦ (1 + c z * lam k)⁻¹)
        (-(c' * lam k) / (1 + c ρ * lam k) ^ 2) ρ :=
      ((hasDerivAt_inv hden.ne').comp ρ ((hc.mul_const (lam k)).const_add 1)).congr_deriv (by ring)
    exact hreal.smul_const (E k)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  refine (hsum.congr_of_eventuallyEq h_ev).congr_deriv ?_
  rw [← hdiag_decomp (fun k ↦ -(c' * lam k) / (1 + c ρ * lam k) ^ 2),
    resolvent_mul_self_eq_conj hR hc0.le, ← map_smul, Unitary.conjStarAlgAut_apply]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]; push_cast; ring
  · simp [hij]

private lemma hasDerivAt_spectralSqSum {R : Matrix ιR ιR ℂ}
    (hR : R.PosSemidef) {c : ℝ → ℝ} {c' ρ : ℝ} (α : ℝ)
    (hc : HasDerivAt c c' ρ) (hc0 : 0 < c ρ) :
    HasDerivAt (fun z ↦ α * ((R * kroneckerResolventR R (c z)) ^ 2).trace.re)
      (-2 * α * ((R * kroneckerResolventR R (c ρ)) ^ 3).trace.re * c') ρ := by
  let lam := hR.isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hR.eigenvalues_nonneg
  have h_ev : (fun z ↦ α * ((R * kroneckerResolventR R (c z)) ^ 2).trace.re) =ᶠ[𝓝 ρ]
      fun z ↦ α * ∑ i, (lam i / (1 + c z * lam i)) ^ 2 := by
    filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hc0)] with z hz
    rw [trace_mul_kroneckerResolventR_sq_re hR hz.le]
  have hterm : ∀ i : ιR, HasDerivAt (fun z ↦ (lam i / (1 + c z * lam i)) ^ 2)
      (-2 * (lam i / (1 + c ρ * lam i)) ^ 3 * c') ρ := by
    intro i
    have hden : 0 < 1 + c ρ * lam i := by nlinarith [hlam i]
    have hdiv : HasDerivAt (fun z ↦ lam i / (1 + c z * lam i))
        (-(lam i * (c' * lam i)) / (1 + c ρ * lam i) ^ 2) ρ :=
      (((hasDerivAt_inv hden.ne').comp ρ ((hc.mul_const (lam i)).const_add 1)).const_mul
        (lam i)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp [div_eq_mul_inv]) |>.congr_deriv (by ring)
    refine (hdiv.pow 2).congr_deriv ?_
    norm_num; field_simp [hden.ne']
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul α
  refine (hsum.congr_of_eventuallyEq h_ev).congr_deriv ?_
  rw [trace_mul_kroneckerResolventR_cube_re hR hc0.le, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hasDerivAt_logSum {R : Matrix ιR ιR ℂ}
    (hR : R.PosSemidef) {c : ℝ → ℝ} {c' ρ : ℝ} (hc : HasDerivAt c c' ρ) (hc0 : 0 < c ρ) :
    HasDerivAt (fun z ↦ ∑ i, Real.log (1 + c z * hR.isHermitian.eigenvalues i))
      (c' * (R * kroneckerResolventR R (c ρ)).trace.re) ρ := by
  let lam := hR.isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hR.eigenvalues_nonneg
  have hterm : ∀ i : ιR, HasDerivAt (fun z ↦ Real.log (1 + c z * lam i))
      (c' * (lam i / (1 + c ρ * lam i))) ρ := fun i ↦
    (((hc.mul_const (lam i)).const_add 1).log (by nlinarith [hlam i] :
      0 < 1 + c ρ * lam i).ne').congr_deriv (by ring)
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).congr_deriv ?_
  rw [trace_mul_kroneckerResolventR_re hR hc0.le, Finset.mul_sum]

/-! ### 3. SNR Derivatives of the Fixed Point, Resolvents, Variance, and Deterministic Equivalent -/

section CanonicalHypotheses

variable {RbarR : Matrix ιR ιR ℂ} {RbarT : Matrix ιT ιT ℂ} {α ρ : ℝ}
  (hRR : RbarR.PosSemidef) (hRR_ne : RbarR ≠ 0)
  (hRT : RbarT.PosSemidef) (hRT_ne : RbarT ≠ 0) (hα : 0 < α) (hρ : 0 < ρ)
include hRR hRR_ne hRT hRT_ne hα hρ

/-- Strict positivity of `kroneckerStabilityDenom` under the canonical hypotheses. -/
theorem kroneckerStabilityDenom_pos : 0 < kroneckerStabilityDenom RbarR RbarT α ρ := by
  rw [kroneckerStabilityDenom_def]
  linarith [sq_mul_kroneckerGamma_lt_one hRR hRR_ne hRT hRT_ne hα hρ]

/-- Strict positivity of `snrRatioG` under the canonical hypotheses. -/
theorem snrRatioG_pos : 0 < snrRatioG RbarR RbarT α ρ := by
  rw [snrRatioG_def]
  exact div_pos (kroneckerDetEquiv_pos hRR hRR_ne hRT hRT_ne hα hρ)
    (Real.sqrt_pos.mpr (kroneckerVariance_pos hRR hRR_ne hRT hRT_ne hα hρ))

private lemma hasDerivAt_kroneckerFixedPoint_pair :
    HasDerivAt (fun z ↦ kroneckerFixedPoint RbarR RbarT α z)
      (kroneckerFixedPointDerivFst RbarR RbarT α ρ,
        kroneckerFixedPointDerivSnd RbarR RbarT α ρ) ρ := by
  let lamR := hRR.isHermitian.eigenvalues; let lamT := hRT.isHermitian.eigenvalues
  set p := kroneckerFixedPoint RbarR RbarT α ρ; set f := p.1; set ft := p.2
  have hf_pos := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hft_pos := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hρ
  set γ := kroneckerGammaR RbarR RbarT α ρ; set γt := kroneckerGammaT RbarR RbarT α ρ
  set Δ := kroneckerStabilityDenom RbarR RbarT α ρ
  have hΔ_pos := kroneckerStabilityDenom_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hγ_sum : γ = α * ∑ i, (lamR i / (1 + ρ * ft * lamR i)) ^ 2 := by
    change kroneckerGammaR RbarR RbarT α ρ = _
    rw [kroneckerGammaR_def, trace_mul_kroneckerResolventR_sq_re hRR (mul_pos hρ hft_pos).le]
  have hγt_sum : γt = α * ∑ j, (lamT j / (1 + ρ * f * lamT j)) ^ 2 := by
    change kroneckerGammaT RbarR RbarT α ρ = _
    rw [kroneckerGammaT_def, trace_mul_kroneckerResolventR_sq_re hRT (mul_pos hρ hf_pos).le]
  let F : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun w ↦
    (w.2.1 - α * ∑ i, lamR i / (1 + w.1 * w.2.2 * lamR i),
      w.2.2 - α * ∑ j, lamT j / (1 + w.1 * w.2.1 * lamT j))
  let π₁ : ℝ × (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let π₂₁ : ℝ × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let π₂₂ : ℝ × (ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let L₁ : ℝ × (ℝ × ℝ) →L[ℝ] ℝ := π₂₁ + γ • (ft • π₁ + ρ • π₂₂)
  let L₂ : ℝ × (ℝ × ℝ) →L[ℝ] ℝ := π₂₂ + γt • (f • π₁ + ρ • π₂₁)
  let L : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ := L₁.prod L₂
  have hF₁ : HasStrictFDerivAt (fun w ↦ (F w).1) L₁ (ρ, (f, ft)) := by
    have hcomp := (hasStrictFDerivAt_spectralSum lamR hRR.eigenvalues_nonneg α hρ hft_pos).comp
      (ρ, (f, ft))
      ((hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (ρ, (f, ft)))).prodMk
        ((hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (f, ft))).comp (ρ, (f, ft))
          (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (ρ, (f, ft))))))
    refine (((hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (f, ft))).comp (ρ, (f, ft))
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (ρ, (f, ft))))).sub
      hcomp).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [L₁, π₁, π₂₁, π₂₂, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    rw [hγ_sum]; ring
  have hF₂ : HasStrictFDerivAt (fun w ↦ (F w).2) L₂ (ρ, (f, ft)) := by
    have hcomp := (hasStrictFDerivAt_spectralSum lamT hRT.eigenvalues_nonneg α hρ hf_pos).comp
      (ρ, (f, ft))
      ((hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (ρ, (f, ft)))).prodMk
        ((hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (f, ft))).comp (ρ, (f, ft))
          (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (ρ, (f, ft))))))
    refine (((hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (f, ft))).comp (ρ, (f, ft))
      (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := (ρ, (f, ft))))).sub
      hcomp).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [L₂, π₁, π₂₁, π₂₂, add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    rw [hγt_sum]; ring
  have hF : HasStrictFDerivAt F L (ρ, (f, ft)) := hF₁.prodMk hF₂
  let M : ℝ × ℝ →L[ℝ] ℝ × ℝ := L.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))
  let Minv : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((Δ⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ - (ρ * γ) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (Δ⁻¹ • (-(ρ * γt) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)))
  have hΔ' : Δ = 1 - ρ ^ 2 * γ * γt := kroneckerStabilityDenom_def RbarR RbarT α ρ
  have hΔ1 : 1 - ρ ^ 2 * γ * γt ≠ 0 := hΔ' ▸ hΔ_pos.ne'
  have hM_right : M.comp Minv = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    apply ContinuousLinearMap.ext; intro v; ext <;>
    · simp only [M, Minv, L, L₁, L₂, π₁, π₂₁, π₂₂, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, add_apply, sub_apply, smul_apply, neg_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, neg_smul]
      rw [hΔ']; field_simp [hΔ1]; ring
  have hM_left : Minv.comp M = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    apply ContinuousLinearMap.ext; intro v; ext <;>
    · simp only [M, Minv, L, L₁, L₂, π₁, π₂₁, π₂₂, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, add_apply, sub_apply, smul_apply, neg_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, neg_smul]
      rw [hΔ']; field_simp [hΔ1]; ring
  have hM_inv : M.IsInvertible := ContinuousLinearMap.IsInvertible.of_inverse hM_right hM_left
  let ψ := hF.implicitFunctionOfProdDomain hM_inv
  have hF_zero : F (ρ, (f, ft)) = (0, 0) := by
    have h1 := kroneckerFixedPoint_fst_eq hRR hRR_ne hRT hRT_ne hα hρ
    have h2 := kroneckerFixedPoint_snd_eq hRR hRR_ne hRT hRT_ne hα hρ
    rw [trace_mul_kroneckerResolventR_re hRR (mul_pos hρ hft_pos).le] at h1
    rw [trace_mul_kroneckerResolventR_re hRT (mul_pos hρ hf_pos).le] at h2
    ext <;> dsimp [F] <;> linarith
  have hψ_tendsto := hF.tendsto_implicitFunctionOfProdDomain hM_inv
  have hψ_eq : (fun z ↦ kroneckerFixedPoint RbarR RbarT α z) =ᶠ[𝓝 ρ] ψ := by
    filter_upwards [hF.eventually_apply_implicitFunctionOfProdDomain hM_inv,
      (continuous_fst.continuousAt.tendsto.comp hψ_tendsto).eventually (Ioi_mem_nhds hf_pos),
      (continuous_snd.continuousAt.tendsto.comp hψ_tendsto).eventually (Ioi_mem_nhds hft_pos),
      Ioi_mem_nhds hρ] with z hz h1 h2 hz0
    dsimp only [Function.comp_apply] at h1 h2
    rw [hF_zero] at hz
    have h1eq : (ψ z).1 = α * (RbarR * kroneckerResolventR RbarR (z * (ψ z).2)).trace.re := by
      rw [trace_mul_kroneckerResolventR_re hRR (mul_pos hz0 h2).le]
      have := congrArg Prod.fst hz; dsimp [F] at this; linarith
    have h2eq : (ψ z).2 = α * (RbarT * kroneckerResolventR RbarT (z * (ψ z).1)).trace.re := by
      rw [trace_mul_kroneckerResolventR_re hRT (mul_pos hz0 h1).le]
      have := congrArg Prod.snd hz; dsimp [F] at this; linarith
    exact (kroneckerFixedPoint_unique hRR hRR_ne hRT hRT_ne hα hz0
      ((isKroneckerFixedPoint_iff RbarR RbarT α z (ψ z)).mpr ⟨h1, h2, h1eq, h2eq⟩)).symm
  have hMinv_eq : M.inverse = Minv := by
    calc M.inverse = M.inverse.comp (M.comp Minv) := by rw [hM_right, ContinuousLinearMap.comp_id]
      _ = (M.inverse.comp M).comp Minv := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = Minv := by rw [hM_inv.inverse_comp_self, ContinuousLinearMap.id_comp]
  refine (((hF.hasStrictFDerivAt_implicitFunctionOfProdDomain
    hM_inv).hasFDerivAt.hasDerivAt).congr_deriv ?_).congr_of_eventuallyEq hψ_eq
  change (-(M.inverse.comp (L.comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))))) 1 =
    (kroneckerFixedPointDerivFst RbarR RbarT α ρ, kroneckerFixedPointDerivSnd RbarR RbarT α ρ)
  rw [hMinv_eq]; ext
  · simp only [kroneckerFixedPointDerivFst_def, Minv, L, L₁, L₂, π₁, π₂₁, π₂₂, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, neg_smul,
      Prod.fst_neg, Prod.fst_zero, Prod.snd_zero]
    change _ = (-γ * ft + ρ * γ * γt * f) / Δ; rw [div_eq_inv_mul]; ring
  · simp only [kroneckerFixedPointDerivSnd_def, Minv, L, L₁, L₂, π₁, π₂₁, π₂₂, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.prod_apply, add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, neg_smul,
      Prod.snd_neg, Prod.fst_zero, Prod.snd_zero]
    change _ = (-γt * f + ρ * γ * γt * ft) / Δ; rw [div_eq_inv_mul]; ring

/-- Exact SNR derivative of the first canonical Kronecker fixed-point parameter `f(ρ)`. -/
theorem hasDerivAt_kroneckerFixedPoint_fst :
    HasDerivAt (fun z ↦ (kroneckerFixedPoint RbarR RbarT α z).1)
      (kroneckerFixedPointDerivFst RbarR RbarT α ρ) ρ :=
  (hasStrictFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
    (p := kroneckerFixedPoint RbarR RbarT α ρ)).hasFDerivAt.comp_hasDerivAt ρ
    (hasDerivAt_kroneckerFixedPoint_pair hRR hRR_ne hRT hRT_ne hα hρ)

/-- Exact SNR derivative of the second canonical Kronecker fixed-point parameter `f̃(ρ)`. -/
theorem hasDerivAt_kroneckerFixedPoint_snd :
    HasDerivAt (fun z ↦ (kroneckerFixedPoint RbarR RbarT α z).2)
      (kroneckerFixedPointDerivSnd RbarR RbarT α ρ) ρ :=
  (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
    (p := kroneckerFixedPoint RbarR RbarT α ρ)).hasFDerivAt.comp_hasDerivAt ρ
    (hasDerivAt_kroneckerFixedPoint_pair hRR hRR_ne hRT hRT_ne hα hρ)

/-- The pair `(f'(ρ), f̃'(ρ))` satisfies the coupled linear system
`f' = -γ (f̃ + ρ f̃')` and `f̃' = -γ̃ (f + ρ f')`. -/
theorem kroneckerFixedPointDeriv_linearSystem :
    let p := kroneckerFixedPoint RbarR RbarT α ρ
    let γ := kroneckerGammaR RbarR RbarT α ρ
    let γt := kroneckerGammaT RbarR RbarT α ρ
    let fp := kroneckerFixedPointDerivFst RbarR RbarT α ρ
    let ftp := kroneckerFixedPointDerivSnd RbarR RbarT α ρ
    fp = -γ * (p.2 + ρ * ftp) ∧ ftp = -γt * (p.1 + ρ * fp) := by
  have hΔ := (kroneckerStabilityDenom_pos hRR hRR_ne hRT hRT_ne hα hρ).ne'
  dsimp only; rw [kroneckerFixedPointDerivFst_def, kroneckerFixedPointDerivSnd_def]
  constructor <;> (field_simp [hΔ]; rw [kroneckerStabilityDenom_def]; ring)

/-- Uniqueness of the solution to the coupled linear SNR-derivative system. -/
theorem kroneckerFixedPointDeriv_unique {fp ftp : ℝ}
    (h1 : fp = -kroneckerGammaR RbarR RbarT α ρ *
      ((kroneckerFixedPoint RbarR RbarT α ρ).2 + ρ * ftp))
    (h2 : ftp = -kroneckerGammaT RbarR RbarT α ρ *
      ((kroneckerFixedPoint RbarR RbarT α ρ).1 + ρ * fp)) :
    fp = kroneckerFixedPointDerivFst RbarR RbarT α ρ ∧
      ftp = kroneckerFixedPointDerivSnd RbarR RbarT α ρ := by
  have hΔ := (kroneckerStabilityDenom_pos hRR hRR_ne hRT hRT_ne hα hρ).ne'
  rw [kroneckerFixedPointDerivFst_def, kroneckerFixedPointDerivSnd_def]
  set γ := kroneckerGammaR RbarR RbarT α ρ; set γt := kroneckerGammaT RbarR RbarT α ρ
  set f := (kroneckerFixedPoint RbarR RbarT α ρ).1
  set ft := (kroneckerFixedPoint RbarR RbarT α ρ).2
  constructor
  · rw [eq_div_iff hΔ, kroneckerStabilityDenom_def]
    calc fp * (1 - ρ ^ 2 * γ * γt) = fp - ρ ^ 2 * γ * γt * fp := by ring
      _ = -γ * (ft + ρ * (-γt * (f + ρ * fp))) - ρ ^ 2 * γ * γt * fp := by rw [← h2, ← h1]
      _ = -γ * ft + ρ * γ * γt * f := by ring
  · rw [eq_div_iff hΔ, kroneckerStabilityDenom_def]
    calc ftp * (1 - ρ ^ 2 * γ * γt) = ftp - ρ ^ 2 * γ * γt * ftp := by ring
      _ = -γt * (f + ρ * (-γ * (ft + ρ * ftp))) - ρ ^ 2 * γ * γt * ftp := by rw [← h1, ← h2]
      _ = -γt * f + ρ * γ * γt * ft := by ring

/-- Strict negativity of `f'(ρ)` under the canonical hypotheses. -/
theorem kroneckerFixedPointDerivFst_neg :
    kroneckerFixedPointDerivFst RbarR RbarT α ρ < 0 := by
  rw [kroneckerFixedPointDerivFst_def]
  have hΔ := kroneckerStabilityDenom_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hγ := kroneckerGammaR_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hsub := mul_fst_mul_kroneckerGammaT_lt_snd hRR hRR_ne hRT hRT_ne hα hρ
  exact div_neg_of_neg_of_pos (by nlinarith) hΔ

/-- Strict negativity of `f̃'(ρ)` under the canonical hypotheses. -/
theorem kroneckerFixedPointDerivSnd_neg :
    kroneckerFixedPointDerivSnd RbarR RbarT α ρ < 0 := by
  rw [kroneckerFixedPointDerivSnd_def]
  have hΔ := kroneckerStabilityDenom_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hγt := kroneckerGammaT_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hsub := mul_snd_mul_kroneckerGammaR_lt_fst hRR hRR_ne hRT hRT_ne hα hρ
  exact div_neg_of_neg_of_pos (by nlinarith) hΔ

/-- Strict positivity of `f̃ + ρ f̃'` under the canonical hypotheses. -/
theorem snd_add_mul_kroneckerFixedPointDerivSnd_pos :
    0 < (kroneckerFixedPoint RbarR RbarT α ρ).2 +
      ρ * kroneckerFixedPointDerivSnd RbarR RbarT α ρ := by
  have hlin := (kroneckerFixedPointDeriv_linearSystem hRR hRR_ne hRT hRT_ne hα hρ).1
  have hneg := kroneckerFixedPointDerivFst_neg hRR hRR_ne hRT hRT_ne hα hρ
  have hγ := kroneckerGammaR_pos hRR hRR_ne hRT hRT_ne hα hρ
  nlinarith

/-- Strict positivity of `f + ρ f'` under the canonical hypotheses. -/
theorem fst_add_mul_kroneckerFixedPointDerivFst_pos :
    0 < (kroneckerFixedPoint RbarR RbarT α ρ).1 +
      ρ * kroneckerFixedPointDerivFst RbarR RbarT α ρ := by
  have hlin := (kroneckerFixedPointDeriv_linearSystem hRR hRR_ne hRT hRT_ne hα hρ).2
  have hneg := kroneckerFixedPointDerivSnd_neg hRR hRR_ne hRT hRT_ne hα hρ
  have hγt := kroneckerGammaT_pos hRR hRR_ne hRT hRT_ne hα hρ
  nlinarith

/-- Matrix SNR derivative of the receive resolvent `S(z) = (I + z f̃(z) RbarR)⁻¹`. -/
theorem hasDerivAt_kroneckerResolventR :
    let p := kroneckerFixedPoint RbarR RbarT α ρ
    let S := kroneckerResolventR RbarR (ρ * p.2)
    HasDerivAt
      (fun z ↦ kroneckerResolventR RbarR (z * (kroneckerFixedPoint RbarR RbarT α z).2))
      (-((p.2 + ρ * kroneckerFixedPointDerivSnd RbarR RbarT α ρ : ℝ) : ℂ) •
        (S * RbarR * S)) ρ :=
  let hid : HasDerivAt (fun z : ℝ ↦ z) 1 ρ := hasDerivAt_id ρ
  hasDerivAt_kroneckerResolvent_of_hasDerivAt hRR
    ((hid.fun_mul (hasDerivAt_kroneckerFixedPoint_snd hRR hRR_ne hRT hRT_ne hα hρ)).congr_deriv
      (by ring))
    (mul_pos hρ (kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hρ))

/-- Matrix SNR derivative of the transmit resolvent `S̃(z) = (I + z f(z) RbarT)⁻¹`. -/
theorem hasDerivAt_kroneckerResolventT :
    let p := kroneckerFixedPoint RbarR RbarT α ρ
    let St := kroneckerResolventR RbarT (ρ * p.1)
    HasDerivAt
      (fun z ↦ kroneckerResolventR RbarT (z * (kroneckerFixedPoint RbarR RbarT α z).1))
      (-((p.1 + ρ * kroneckerFixedPointDerivFst RbarR RbarT α ρ : ℝ) : ℂ) •
        (St * RbarT * St)) ρ :=
  let hid : HasDerivAt (fun z : ℝ ↦ z) 1 ρ := hasDerivAt_id ρ
  hasDerivAt_kroneckerResolvent_of_hasDerivAt hRT
    ((hid.fun_mul (hasDerivAt_kroneckerFixedPoint_fst hRR hRR_ne hRT hRT_ne hα hρ)).congr_deriv
      (by ring))
    (mul_pos hρ (kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα hρ))

/-- Exact SNR derivative of `kroneckerGammaR`. -/
theorem hasDerivAt_kroneckerGammaR :
    HasDerivAt (kroneckerGammaR RbarR RbarT α) (kroneckerGammaRDeriv RbarR RbarT α ρ) ρ := by
  have hid : HasDerivAt (fun z : ℝ ↦ z) 1 ρ := hasDerivAt_id ρ
  have hc : HasDerivAt (fun z : ℝ ↦ z * (kroneckerFixedPoint RbarR RbarT α z).2)
      ((kroneckerFixedPoint RbarR RbarT α ρ).2 +
        ρ * kroneckerFixedPointDerivSnd RbarR RbarT α ρ) ρ :=
    (hid.fun_mul (hasDerivAt_kroneckerFixedPoint_snd hRR hRR_ne hRT hRT_ne hα hρ)).congr_deriv
      (by ring)
  exact ((hasDerivAt_spectralSqSum hRR α hc
    (mul_pos hρ (kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hρ))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ kroneckerGammaR_def RbarR RbarT α z)).congr_deriv
    (kroneckerGammaRDeriv_def RbarR RbarT α ρ).symm

/-- Exact SNR derivative of `kroneckerGammaT`. -/
theorem hasDerivAt_kroneckerGammaT :
    HasDerivAt (kroneckerGammaT RbarR RbarT α) (kroneckerGammaTDeriv RbarR RbarT α ρ) ρ := by
  have hid : HasDerivAt (fun z : ℝ ↦ z) 1 ρ := hasDerivAt_id ρ
  have hc : HasDerivAt (fun z : ℝ ↦ z * (kroneckerFixedPoint RbarR RbarT α z).1)
      ((kroneckerFixedPoint RbarR RbarT α ρ).1 +
        ρ * kroneckerFixedPointDerivFst RbarR RbarT α ρ) ρ :=
    (hid.fun_mul (hasDerivAt_kroneckerFixedPoint_fst hRR hRR_ne hRT hRT_ne hα hρ)).congr_deriv
      (by ring)
  exact ((hasDerivAt_spectralSqSum hRT α hc
    (mul_pos hρ (kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα hρ))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ kroneckerGammaT_def RbarR RbarT α z)).congr_deriv
    (kroneckerGammaTDeriv_def RbarR RbarT α ρ).symm

/-- Envelope theorem for `kroneckerDetEquiv`: its SNR derivative equals `(1 / α) * f * f̃`. -/
theorem hasDerivAt_kroneckerDetEquiv :
    HasDerivAt (kroneckerDetEquiv RbarR RbarT α)
      ((1 / α) * (kroneckerFixedPoint RbarR RbarT α ρ).1 *
        (kroneckerFixedPoint RbarR RbarT α ρ).2) ρ := by
  set p := kroneckerFixedPoint RbarR RbarT α ρ
  have hid : HasDerivAt (fun z : ℝ ↦ z) 1 ρ := hasDerivAt_id ρ
  have hf := hasDerivAt_kroneckerFixedPoint_fst hRR hRR_ne hRT hRT_ne hα hρ
  have hft := hasDerivAt_kroneckerFixedPoint_snd hRR hRR_ne hRT hRT_ne hα hρ
  have hczT : HasDerivAt (fun z : ℝ ↦ z * (kroneckerFixedPoint RbarR RbarT α z).1)
      (p.1 + ρ * kroneckerFixedPointDerivFst RbarR RbarT α ρ) ρ :=
    (hid.fun_mul hf).congr_deriv (by ring)
  have hczR : HasDerivAt (fun z : ℝ ↦ z * (kroneckerFixedPoint RbarR RbarT α z).2)
      (p.2 + ρ * kroneckerFixedPointDerivSnd RbarR RbarT α ρ) ρ :=
    (hid.fun_mul hft).congr_deriv (by ring)
  have hlogT := hasDerivAt_logSum hRT hczT
    (mul_pos hρ (kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα hρ))
  have hlogR := hasDerivAt_logSum hRR hczR
    (mul_pos hρ (kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hρ))
  have hprod := ((hid.div_const α).fun_mul hf).fun_mul hft
  have h_ev : kroneckerDetEquiv RbarR RbarT α =ᶠ[𝓝 ρ]
      fun z ↦ (∑ j, Real.log (1 + z * (kroneckerFixedPoint RbarR RbarT α z).1 *
          hRT.isHermitian.eigenvalues j)) +
        (∑ i, Real.log (1 + z * (kroneckerFixedPoint RbarR RbarT α z).2 *
          hRR.isHermitian.eigenvalues i)) -
        (z / α) * (kroneckerFixedPoint RbarR RbarT α z).1 *
          (kroneckerFixedPoint RbarR RbarT α z).2 := by
    filter_upwards [Ioi_mem_nhds hρ] with z hz
    exact kroneckerDetEquiv_eq_sum hRR hRR_ne hRT hRT_ne hα hz
  have htrT : (RbarT * kroneckerResolventR RbarT (ρ * p.1)).trace.re = p.2 / α := by
    rw [eq_div_iff hα.ne']; linarith [kroneckerFixedPoint_snd_eq hRR hRR_ne hRT hRT_ne hα hρ]
  have htrR : (RbarR * kroneckerResolventR RbarR (ρ * p.2)).trace.re = p.1 / α := by
    rw [eq_div_iff hα.ne']; linarith [kroneckerFixedPoint_fst_eq hRR hRR_ne hRT hRT_ne hα hρ]
  refine (((hlogT.fun_add hlogR).fun_sub hprod).congr_of_eventuallyEq h_ev).congr_deriv ?_
  rw [htrT, htrR]; field_simp [hα.ne']; ring

/-- Expanded trace-and-product identity for the SNR derivative of `kroneckerDetEquiv`. -/
theorem kroneckerDetEquivDeriv_eq_expanded :
    let p := kroneckerFixedPoint RbarR RbarT α ρ
    let fp := kroneckerFixedPointDerivFst RbarR RbarT α ρ
    let ftp := kroneckerFixedPointDerivSnd RbarR RbarT α ρ
    let S := kroneckerResolventR RbarR (ρ * p.2)
    let St := kroneckerResolventR RbarT (ρ * p.1)
    (1 / α) * p.1 * p.2 =
      (p.1 + ρ * fp) * (RbarT * St).trace.re + (p.2 + ρ * ftp) * (RbarR * S).trace.re -
        ((1 / α) * p.1 * p.2 + (ρ / α) * (fp * p.2 + p.1 * ftp)) := by
  dsimp only
  have htrT : (RbarT * kroneckerResolventR RbarT
      (ρ * (kroneckerFixedPoint RbarR RbarT α ρ).1)).trace.re =
      (kroneckerFixedPoint RbarR RbarT α ρ).2 / α := by
    rw [eq_div_iff hα.ne']; linarith [kroneckerFixedPoint_snd_eq hRR hRR_ne hRT hRT_ne hα hρ]
  have htrR : (RbarR * kroneckerResolventR RbarR
      (ρ * (kroneckerFixedPoint RbarR RbarT α ρ).2)).trace.re =
      (kroneckerFixedPoint RbarR RbarT α ρ).1 / α := by
    rw [eq_div_iff hα.ne']; linarith [kroneckerFixedPoint_fst_eq hRR hRR_ne hRT hRT_ne hα hρ]
  rw [htrT, htrR]; field_simp [hα.ne']; ring

/-- Strict positivity of the SNR derivative of `kroneckerDetEquiv`. -/
theorem kroneckerDetEquivDeriv_pos :
    0 < (1 / α) * (kroneckerFixedPoint RbarR RbarT α ρ).1 *
      (kroneckerFixedPoint RbarR RbarT α ρ).2 := by
  have hf := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hft := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hρ
  positivity

/-- Exact SNR derivative of `kroneckerVariance`:
`V'(ρ) = (2 ρ γ γ̃ + ρ² (γ' γ̃ + γ γ̃')) / (1 - ρ² γ γ̃)`. -/
theorem hasDerivAt_kroneckerVariance :
    HasDerivAt (kroneckerVariance RbarR RbarT α) (kroneckerVarianceDeriv RbarR RbarT α ρ) ρ := by
  have hγ := hasDerivAt_kroneckerGammaR hRR hRR_ne hRT hRT_ne hα hρ
  have hγt := hasDerivAt_kroneckerGammaT hRR hRR_ne hRT hRT_ne hα hρ
  have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * ρ) ρ := by simpa using hasDerivAt_pow 2 ρ
  have hprod := (hsq.fun_mul hγ).fun_mul hγt
  have hΔ_ne : 1 - ρ ^ 2 * kroneckerGammaR RbarR RbarT α ρ *
      kroneckerGammaT RbarR RbarT α ρ ≠ 0 := by
    simpa [kroneckerStabilityDenom_def] using
      (kroneckerStabilityDenom_pos hRR hRR_ne hRT hRT_ne hα hρ).ne'
  refine (((hprod.const_sub 1).log hΔ_ne).neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ kroneckerVariance_def RbarR RbarT α z)).congr_deriv ?_
  rw [kroneckerVarianceDeriv_def, kroneckerStabilityDenom_def]
  field_simp [hΔ_ne]; ring

/-- Exact SNR derivative of `G(z) = C̄(z) / √V(z)`:
`G'(ρ) = (C̄'(ρ) V(ρ) - (1/2) C̄(ρ) V'(ρ)) / V(ρ)^(3/2)`. -/
theorem hasDerivAt_snrRatioG :
    HasDerivAt (snrRatioG RbarR RbarT α) (snrRatioGDeriv RbarR RbarT α ρ) ρ := by
  have hC := hasDerivAt_kroneckerDetEquiv hRR hRR_ne hRT hRT_ne hα hρ
  have hV := hasDerivAt_kroneckerVariance hRR hRR_ne hRT hRT_ne hα hρ
  have hVpos := kroneckerVariance_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hsqrt := (Real.hasDerivAt_sqrt hVpos.ne').comp ρ hV
  refine ((hC.fun_div hsqrt (Real.sqrt_pos.mpr hVpos).ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ snrRatioG_def RbarR RbarT α z)).congr_deriv ?_
  rw [snrRatioGDeriv_def]
  set V := kroneckerVariance RbarR RbarT α ρ
  have hpow : V ^ (3 / 2 : ℝ) = V * Real.sqrt V := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hVpos.le (by norm_num)]; norm_num
  simp only [Function.comp_apply]; rw [hpow, Real.sq_sqrt hVpos.le]
  field_simp [hVpos.ne', (Real.sqrt_pos.mpr hVpos).ne']
  have hsq : Real.sqrt (kroneckerVariance RbarR RbarT α ρ) * Real.sqrt V = V :=
    Real.mul_self_sqrt hVpos.le
  linear_combination
    (kroneckerFixedPoint RbarR RbarT α ρ).1 * (kroneckerFixedPoint RbarR RbarT α ρ).2 * 2 * hsq

end CanonicalHypotheses

/-- Strict monotonicity of `kroneckerDetEquiv` in SNR on `(0, ∞)`. -/
theorem strictMonoOn_kroneckerDetEquiv
    {RbarR : Matrix ιR ιR ℂ} {RbarT : Matrix ιT ιT ℂ} {α : ℝ}
    (hRR : RbarR.PosSemidef) (hRR_ne : RbarR ≠ 0)
    (hRT : RbarT.PosSemidef) (hRT_ne : RbarT ≠ 0) (hα : 0 < α) :
    StrictMonoOn (kroneckerDetEquiv RbarR RbarT α) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun z hz ↦ (hasDerivAt_kroneckerDetEquiv hRR hRR_ne hRT hRT_ne hα
      hz).continuousAt.continuousWithinAt) fun z hz ↦ ?_
  have hz' : 0 < z := by simpa [interior_Ioi] using hz
  rw [(hasDerivAt_kroneckerDetEquiv hRR hRR_ne hRT hRT_ne hα hz').deriv]
  exact kroneckerDetEquivDeriv_pos hRR hRR_ne hRT hRT_ne hα hz'

/-! ### 4. Finite-SNR Diversity-Multiplexing Trade-off and SIM Specialization -/

/-- Approximated outage probability at fixed multiplexing gain `w` and maximum spatial degrees
of freedom `min M N`, evaluated at SNR `z`. -/
noncomputable def outageAtMultiplexingGain (M N : ℕ)
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α w z : ℝ) : ℝ :=
  cdf (gaussianReal 0 1)
    ((rateOfMultiplexingGain M N (kroneckerDetEquiv RbarR RbarT α z) w -
        kroneckerDetEquiv RbarR RbarT α z) /
      Real.sqrt (kroneckerVariance RbarR RbarT α z))

/-- Explicit formula for `outageAtMultiplexingGain`. -/
theorem outageAtMultiplexingGain_def (M N : ℕ)
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α w z : ℝ) :
    outageAtMultiplexingGain M N RbarR RbarT α w z =
      cdf (gaussianReal 0 1)
        ((rateOfMultiplexingGain M N (kroneckerDetEquiv RbarR RbarT α z) w -
            kroneckerDetEquiv RbarR RbarT α z) /
          Real.sqrt (kroneckerVariance RbarR RbarT α z)) := by rfl

/-- Simplified Gaussian-CDF form `Φ(-((q - w) / q) * G(z))` of `outageAtMultiplexingGain`. -/
theorem outageAtMultiplexingGain_eq_cdf_snrRatioG {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α w z : ℝ) :
    outageAtMultiplexingGain M N RbarR RbarT α w z =
      cdf (gaussianReal 0 1)
        (-(((min M N : ℝ) - w) / (min M N : ℝ)) * snrRatioG RbarR RbarT α z) := by
  rw [outageAtMultiplexingGain_def, snrRatioG_def, rateOfMultiplexingGain_sub_div_eq hM hN]

/-- Strict positivity of `outageAtMultiplexingGain`. -/
theorem outageAtMultiplexingGain_pos (M N : ℕ)
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α w z : ℝ) :
    0 < outageAtMultiplexingGain M N RbarR RbarT α w z :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _

/-- Finite-SNR diversity gain `d(w, ρ) = -ρ * (d/dρ) log P_out(w, ρ)`
(`= -∂ log P_out / ∂ log ρ`). -/
noncomputable def finiteSNRDiversityGain (M N : ℕ)
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α w ρ : ℝ) : ℝ :=
  -ρ * deriv (fun u ↦ Real.log (outageAtMultiplexingGain M N RbarR RbarT α w u)) ρ

/-- Explicit formula for `finiteSNRDiversityGain`. -/
theorem finiteSNRDiversityGain_def (M N : ℕ)
    (RbarR : Matrix ιR ιR ℂ) (RbarT : Matrix ιT ιT ℂ) (α w ρ : ℝ) :
    finiteSNRDiversityGain M N RbarR RbarT α w ρ =
      -ρ * deriv (fun u ↦ Real.log (outageAtMultiplexingGain M N RbarR RbarT α w u)) ρ := by rfl

section DMTTheorems

variable {M N : ℕ} {RbarR : Matrix ιR ιR ℂ} {RbarT : Matrix ιT ιT ℂ} {α w ρ : ℝ}
  (hM : 1 ≤ M) (hN : 1 ≤ N)
  (hRR : RbarR.PosSemidef) (hRR_ne : RbarR ≠ 0)
  (hRT : RbarT.PosSemidef) (hRT_ne : RbarT ≠ 0) (hα : 0 < α) (hρ : 0 < ρ)
include hM hN hRR hRR_ne hRT hRT_ne hα hρ

/-- Exact SNR derivative of `log P_out(w, u)` at `u = ρ`. -/
theorem hasDerivAt_log_outageAtMultiplexingGain :
    let q : ℝ := (min M N : ℝ)
    let G := snrRatioG RbarR RbarT α ρ
    let G' := snrRatioGDeriv RbarR RbarT α ρ
    HasDerivAt (fun u ↦ Real.log (outageAtMultiplexingGain M N RbarR RbarT α w u))
      (-((q - w) / (q * Real.sqrt (2 * Real.pi))) *
        (Real.exp (-((q - w) ^ 2 * G ^ 2) / (2 * q ^ 2)) * G') /
        cdf (gaussianReal 0 1) (-((q - w) / q) * G)) ρ := by
  dsimp only
  set q : ℝ := (min M N : ℝ); set c : ℝ := -((q - w) / q)
  set G := snrRatioG RbarR RbarT α ρ; set G' := snrRatioGDeriv RbarR RbarT α ρ
  have hq_pos : 0 < q := lt_min (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hcdf := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (c * G)).comp ρ
    ((hasDerivAt_snrRatioG hRR hRR_ne hRT hRT_ne hα hρ).const_mul c)
  have hlog := hcdf.log (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (c * G)).ne'
  refine (hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
    simp only [Function.comp_apply, c, q]
    rw [outageAtMultiplexingGain_eq_cdf_snrRatioG hM hN])).congr_deriv ?_
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hsq_arg : -(c * G) ^ 2 / 2 = -((q - w) ^ 2 * G ^ 2) / (2 * q ^ 2) := by
    dsimp only [c]; field_simp [hq_pos.ne']
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  change (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(c * G) ^ 2 / 2) * (c * G') /
      cdf (gaussianReal 0 1) (c * G) = _
  rw [hsq_arg]; dsimp only [c]; field_simp [hq_pos.ne', hpi]

/-- **Closed-form finite-SNR diversity-multiplexing trade-off.** -/
theorem finiteSNRDiversityGain_eq :
    let q : ℝ := (min M N : ℝ)
    let G := snrRatioG RbarR RbarT α ρ
    let G' := snrRatioGDeriv RbarR RbarT α ρ
    finiteSNRDiversityGain M N RbarR RbarT α w ρ =
      (ρ * ((q - w) / (q * Real.sqrt (2 * Real.pi)))) *
        (Real.exp (-((q - w) ^ 2 * G ^ 2) / (2 * q ^ 2)) * G') /
        cdf (gaussianReal 0 1) (-((q - w) / q) * G) := by
  dsimp only
  rw [finiteSNRDiversityGain_def,
    (hasDerivAt_log_outageAtMultiplexingGain hM hN hRR hRR_ne hRT hRT_ne hα hρ).deriv]
  ring

/-- Strict positivity of the finite-SNR diversity gain below maximum spatial multiplexing
`w < min M N` whenever `G'(ρ) > 0`. -/
theorem finiteSNRDiversityGain_pos (hw : w < (min M N : ℝ))
    (hG' : 0 < snrRatioGDeriv RbarR RbarT α ρ) :
    0 < finiteSNRDiversityGain M N RbarR RbarT α w ρ := by
  rw [finiteSNRDiversityGain_eq hM hN hRR hRR_ne hRT hRT_ne hα hρ]
  have hq : (0 : ℝ) < (min M N : ℝ) := by exact_mod_cast (lt_min hM hN)
  have hcdf := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero
    (-(((min M N : ℝ) - w) / (min M N : ℝ)) * snrRatioG RbarR RbarT α ρ)
  have hsub : 0 < (min M N : ℝ) - w := sub_pos.mpr hw
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hexp : 0 < Real.exp
      (-(((min M N : ℝ) - w) ^ 2 * snrRatioG RbarR RbarT α ρ ^ 2) /
        (2 * (min M N : ℝ) ^ 2)) := Real.exp_pos _
  positivity

/-- Vanishing of the finite-SNR diversity gain at full spatial multiplexing `w = min M N`. -/
theorem finiteSNRDiversityGain_at_max_multiplexing :
    finiteSNRDiversityGain M N RbarR RbarT α (min M N : ℝ) ρ = 0 := by
  rw [finiteSNRDiversityGain_eq hM hN hRR hRR_ne hRT hRT_ne hα hρ]; simp

end DMTTheorems

/-- Dual-SIM finite-SNR diversity gain evaluated at the effective correlation matrices
`equivRxCorr RR (arch.rxMatrix ψ)` and `equivTxCorr RT (arch.txMatrix φ)`. -/
noncomputable def simFiniteSNRDiversityGain {Nr Nt M N L K : ℕ}
    (arch : SIMArchitecture Nr Nt M N L K)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ)
    (RR : Matrix (Fin N) (Fin N) ℂ) (RT : Matrix (Fin M) (Fin M) ℂ) (α w ρ : ℝ) : ℝ :=
  finiteSNRDiversityGain M N
    (equivRxCorr RR (arch.rxMatrix ψ)) (equivTxCorr RT (arch.txMatrix φ)) α w ρ

/-- Explicit formula for `simFiniteSNRDiversityGain`. -/
theorem simFiniteSNRDiversityGain_def {Nr Nt M N L K : ℕ}
    (arch : SIMArchitecture Nr Nt M N L K)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ)
    (RR : Matrix (Fin N) (Fin N) ℂ) (RT : Matrix (Fin M) (Fin M) ℂ) (α w ρ : ℝ) :
    simFiniteSNRDiversityGain arch φ ψ RR RT α w ρ =
      finiteSNRDiversityGain M N
        (equivRxCorr RR (arch.rxMatrix ψ)) (equivTxCorr RT (arch.txMatrix φ)) α w ρ := by rfl

/-- Closed-form finite-SNR DMT specialization for dual-SIM HMIMO architectures. -/
theorem simFiniteSNRDiversityGain_eq {Nr Nt M N L K : ℕ}
    (arch : SIMArchitecture Nr Nt M N L K)
    (φ : Fin L → Fin M → ℂ) (ψ : Fin K → Fin N → ℂ)
    {RR : Matrix (Fin N) (Fin N) ℂ} {RT : Matrix (Fin M) (Fin M) ℂ} {α w ρ : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hRR : RR.PosSemidef) (hRR_ne : equivRxCorr RR (arch.rxMatrix ψ) ≠ 0)
    (hRT : RT.PosSemidef) (hRT_ne : equivTxCorr RT (arch.txMatrix φ) ≠ 0)
    (hα : 0 < α) (hρ : 0 < ρ) :
    let RbarR := equivRxCorr RR (arch.rxMatrix ψ)
    let RbarT := equivTxCorr RT (arch.txMatrix φ)
    let q : ℝ := (min M N : ℝ)
    let G := snrRatioG RbarR RbarT α ρ
    let G' := snrRatioGDeriv RbarR RbarT α ρ
    simFiniteSNRDiversityGain arch φ ψ RR RT α w ρ =
      (ρ * ((q - w) / (q * Real.sqrt (2 * Real.pi)))) *
        (Real.exp (-((q - w) ^ 2 * G ^ 2) / (2 * q ^ 2)) * G') /
        cdf (gaussianReal 0 1) (-((q - w) / q) * G) :=
  finiteSNRDiversityGain_eq hM hN
    (posSemidef_equivRxCorr hRR _) hRR_ne (posSemidef_equivTxCorr hRT _) hRT_ne hα hρ

end KroneckerCalculus

/-! ### 5. Unconditional Isotropic Positivity Witness -/

section IsotropicWitness

private lemma one_matrix_ne_zero_local {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hcard : Fintype.card ι = n) (hn : 1 ≤ n) : (1 : Matrix ι ι ℂ) ≠ 0 := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  intro hzero; have h10 := congr_fun (congr_fun hzero i₀) i₀; simp at h10

private lemma trace_one_mul_kroneckerResolventR_one_cube_re {ι : Type*}
    [Fintype ι] [DecidableEq ι] {n : ℕ} (hcard : Fintype.card ι = n) {c : ℝ} (hc : 0 ≤ c) :
    (((1 : Matrix ι ι ℂ) * kroneckerResolventR (1 : Matrix ι ι ℂ) c) ^ 3).trace.re =
      (n : ℝ) / (1 + c) ^ 3 := by
  have hdiag : kroneckerResolventR (1 : Matrix ι ι ℂ) c =
      diagonal fun _ ↦ (((1 + c)⁻¹ : ℝ) : ℂ) := by
    rw [kroneckerResolventR_def]; refine Matrix.inv_eq_right_inv ?_
    have hc_ne : (1 : ℂ) + (c : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 0 < 1 + c).ne'
    ext i j; by_cases hij : i = j; · subst hij; simp [hc_ne]
    · simp [hij]
  rw [one_mul, hdiag, pow_three, diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal,
    Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp [(by linarith : 1 + c ≠ 0)]

private lemma kroneckerVarianceDeriv_one_one {ιR ιT : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {n : ℕ} {ρ : ℝ} (hcardR : Fintype.card ιR = n) (hcardT : Fintype.card ιT = n)
    (hn : 1 ≤ n) (hρ : 0 < ρ) :
    let f₀ := isotropicKroneckerFactor ρ
    kroneckerVarianceDeriv (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ =
      2 * ρ * f₀ ^ 4 / (1 + ρ * f₀ ^ 2) ^ 2 := by
  dsimp only; set f₀ := isotropicKroneckerFactor ρ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf₀_pos : 0 < f₀ := isotropicKroneckerFactor_pos hρ
  have h1 : 1 - ρ * f₀ ^ 2 = f₀ := by linarith [isotropicKroneckerFactor_quadratic hρ]
  have h2 : 0 < 1 + ρ * f₀ ^ 2 := by positivity
  have h1c : 1 / (1 + ρ * f₀) = f₀ := (isotropicKroneckerFactor_eq_one_div hρ).symm
  have h1c_pos : 0 < 1 + ρ * f₀ := by positivity
  have hcube : 1 / (1 + ρ * f₀) ^ 3 = f₀ ^ 3 := by rw [← _root_.one_div_pow, h1c]
  have hΔ : kroneckerStabilityDenom (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ =
      f₀ * (1 + ρ * f₀ ^ 2) := by
    rw [kroneckerStabilityDenom_def, kroneckerGammaR_one_one hcardR hcardT hn hρ,
      kroneckerGammaT_one_one hcardR hcardT hn hρ]
    change 1 - ρ ^ 2 * f₀ ^ 2 * f₀ ^ 2 = f₀ * (1 + ρ * f₀ ^ 2)
    calc 1 - ρ ^ 2 * f₀ ^ 2 * f₀ ^ 2 = (1 - ρ * f₀ ^ 2) * (1 + ρ * f₀ ^ 2) := by ring
      _ = f₀ * (1 + ρ * f₀ ^ 2) := by rw [h1]
  have hnum : -f₀ ^ 2 * f₀ + ρ * f₀ ^ 2 * f₀ ^ 2 * f₀ = -f₀ ^ 4 := by
    calc -f₀ ^ 2 * f₀ + ρ * f₀ ^ 2 * f₀ ^ 2 * f₀ = -f₀ ^ 3 * (1 - ρ * f₀ ^ 2) := by ring
      _ = -f₀ ^ 4 := by rw [h1]; ring
  have hfp : kroneckerFixedPointDerivFst (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ)
      (1 / (n : ℝ)) ρ = -f₀ ^ 3 / (1 + ρ * f₀ ^ 2) := by
    rw [kroneckerFixedPointDerivFst_def, kroneckerFixedPoint_one_one hcardR hcardT hn hρ,
      kroneckerGammaR_one_one hcardR hcardT hn hρ, kroneckerGammaT_one_one hcardR hcardT hn hρ, hΔ]
    change (-f₀ ^ 2 * f₀ + ρ * f₀ ^ 2 * f₀ ^ 2 * f₀) / (f₀ * (1 + ρ * f₀ ^ 2)) = _
    rw [hnum]; field_simp [hf₀_pos.ne', h2.ne']
  have hftp : kroneckerFixedPointDerivSnd (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ)
      (1 / (n : ℝ)) ρ = -f₀ ^ 3 / (1 + ρ * f₀ ^ 2) := by
    rw [kroneckerFixedPointDerivSnd_def, kroneckerFixedPoint_one_one hcardR hcardT hn hρ,
      kroneckerGammaR_one_one hcardR hcardT hn hρ, kroneckerGammaT_one_one hcardR hcardT hn hρ, hΔ]
    change (-f₀ ^ 2 * f₀ + ρ * f₀ ^ 2 * f₀ ^ 2 * f₀) / (f₀ * (1 + ρ * f₀ ^ 2)) = _
    rw [hnum]; field_simp [hf₀_pos.ne', h2.ne']
  have hc' : f₀ + ρ * (-f₀ ^ 3 / (1 + ρ * f₀ ^ 2)) = f₀ / (1 + ρ * f₀ ^ 2) := by
    field_simp [h2.ne']; ring
  have hstep : -2 * (1 / (n : ℝ)) * ((n : ℝ) / (1 + ρ * f₀) ^ 3) *
      (f₀ + ρ * (-f₀ ^ 3 / (1 + ρ * f₀ ^ 2))) = -2 * f₀ ^ 4 / (1 + ρ * f₀ ^ 2) := by
    rw [hc']
    calc -2 * (1 / (n : ℝ)) * ((n : ℝ) / (1 + ρ * f₀) ^ 3) * (f₀ / (1 + ρ * f₀ ^ 2))
        = -2 * (1 / (1 + ρ * f₀) ^ 3) * (f₀ / (1 + ρ * f₀ ^ 2)) := by
          field_simp [hn_pos.ne', h1c_pos.ne', h2.ne']
      _ = -2 * f₀ ^ 4 / (1 + ρ * f₀ ^ 2) := by rw [hcube]; ring
  have hγ' : kroneckerGammaRDeriv (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ =
      -2 * f₀ ^ 4 / (1 + ρ * f₀ ^ 2) := by
    rw [kroneckerGammaRDeriv_def, kroneckerFixedPoint_one_one hcardR hcardT hn hρ, hftp,
      trace_one_mul_kroneckerResolventR_one_cube_re hcardR (mul_pos hρ hf₀_pos).le]
    exact hstep
  have hγt' : kroneckerGammaTDeriv (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ =
      -2 * f₀ ^ 4 / (1 + ρ * f₀ ^ 2) := by
    rw [kroneckerGammaTDeriv_def, kroneckerFixedPoint_one_one hcardR hcardT hn hρ, hfp,
      trace_one_mul_kroneckerResolventR_one_cube_re hcardT (mul_pos hρ hf₀_pos).le]
    exact hstep
  rw [kroneckerVarianceDeriv_def, kroneckerGammaR_one_one hcardR hcardT hn hρ,
    kroneckerGammaT_one_one hcardR hcardT hn hρ, hγ', hγt', hΔ]
  change (2 * ρ * f₀ ^ 2 * f₀ ^ 2 +
      ρ ^ 2 * (-2 * f₀ ^ 4 / (1 + ρ * f₀ ^ 2) * f₀ ^ 2 +
        f₀ ^ 2 * (-2 * f₀ ^ 4 / (1 + ρ * f₀ ^ 2)))) / (f₀ * (1 + ρ * f₀ ^ 2)) =
    2 * ρ * f₀ ^ 4 / (1 + ρ * f₀ ^ 2) ^ 2
  field_simp [hf₀_pos.ne', h2.ne']; linarith [h1]

private lemma isotropic_GDeriv_num_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < (2 - u) ^ 2 * (-Real.log (u * (2 - u))) -
      (1 - u) * (2 * Real.log (1 / u) - (1 - u)) := by
  let h : ℝ → ℝ := fun t ↦
    (2 - t) ^ 2 * (-Real.log (t * (2 - t))) - (1 - t) * (2 * Real.log (1 / t) - (1 - t))
  have hh1 : h 1 = 0 := by norm_num [h]
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt h (-2 * (2 - t) * (-Real.log (t * (2 - t))) +
        2 * Real.log (1 / t) - 2 * (1 - t) / t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1; have h2t : 0 < 2 - t := by linarith [ht.2]
    have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have hsq : HasDerivAt (fun s : ℝ ↦ (2 - s) ^ 2) (-2 * (2 - t)) t :=
      ((hid.const_sub 2).pow 2).congr_deriv (by ring)
    have hlog1 : HasDerivAt (fun s : ℝ ↦ -Real.log (s * (2 - s)))
        (-(2 - 2 * t) / (t * (2 - t))) t :=
      (((hid.fun_mul (hid.const_sub 2)).log (mul_pos ht0 h2t).ne').neg).congr_deriv (by ring)
    have hlog2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.log (1 / s) - (1 - s)) (-2 / t + 1) t := by
      have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / t ^ 2) t :=
        ((hasDerivAt_inv ht0.ne').congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ by rw [one_div])).congr_deriv (by ring)
      have hl : HasDerivAt (fun s : ℝ ↦ Real.log (1 / s)) (-1 / t) t :=
        (hinv.log (one_div_pos.mpr ht0).ne').congr_deriv (by field_simp [ht0.ne'])
      exact ((hl.const_mul 2).fun_sub (hid.const_sub 1)).congr_deriv (by ring)
    refine ((hsq.fun_mul hlog1).fun_sub ((hid.const_sub 1).fun_mul hlog2)).congr_deriv ?_
    field_simp [ht0.ne', h2t.ne']; ring
  have hderiv_neg : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      -2 * (2 - t) * (-Real.log (t * (2 - t))) + 2 * Real.log (1 / t) - 2 * (1 - t) / t < 0 := by
    intro t ht
    have ht0 : 0 < t := ht.1; have ht1 : t < 1 := ht.2; have h2t : 0 < 2 - t := by linarith
    have hlog_t := Real.log_lt_sub_one_of_pos ht0 ht1.ne
    have hlog_2t : Real.log (2 - t) < 1 - t := by
      linarith [Real.log_lt_sub_one_of_pos h2t (by linarith : 2 - t ≠ 1)]
    rw [Real.log_mul ht0.ne' h2t.ne', one_div, Real.log_inv]
    have h1 : 2 * (1 - t) * Real.log t < 2 * (1 - t) * (t - 1) :=
      mul_lt_mul_of_pos_left hlog_t (by linarith)
    have h2 : 2 * (2 - t) * Real.log (2 - t) < 2 * (2 - t) * (1 - t) :=
      mul_lt_mul_of_pos_left hlog_2t (by linarith)
    have h3 : 2 * (1 - t) < 2 * (1 - t) / t :=
      (lt_div_iff₀ ht0).mpr (by nlinarith)
    nlinarith
  have hanti : StrictAntiOn h (Set.Icc u 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc u 1) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · have ht0 : 0 < t := lt_of_lt_of_le hu0 ht.1; have h2t : 0 < 2 - t := by linarith [ht.2]
      have hc1 : ContinuousAt (fun s : ℝ ↦ (2 - s) ^ 2 * (-Real.log (s * (2 - s)))) t :=
        ((continuousAt_const.sub continuousAt_id).pow 2).mul
          ((Real.continuousAt_log (mul_pos ht0 h2t).ne').comp
            (f := fun s : ℝ ↦ s * (2 - s))
            (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))).neg
      have hc2 : ContinuousAt (fun s : ℝ ↦ (1 - s) * (2 * Real.log (1 / s) - (1 - s))) t :=
        (continuousAt_const.sub continuousAt_id).mul
          ((continuousAt_const.mul ((Real.continuousAt_log (one_div_pos.mpr ht0).ne').comp
            (f := fun s : ℝ ↦ 1 / s) (continuousAt_const.div continuousAt_id ht0.ne'))).sub
            (continuousAt_const.sub continuousAt_id))
      exact (hc1.sub hc2).continuousWithinAt
    · rw [interior_Icc] at ht
      have hmem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hu0 ht.1, ht.2⟩
      rw [(hderiv t hmem).deriv]; exact hderiv_neg t hmem
  have hlt := hanti ⟨le_rfl, hu1.le⟩ ⟨hu1.le, le_rfl⟩ hu1
  rwa [hh1] at hlt

/-- Unconditional strict positivity of `G'(ρ)` in the equal-dimension isotropic Kronecker regime
for every dimension `n ≥ 1` and SNR `ρ > 0`. -/
theorem snrRatioGDeriv_one_one_pos {ιR ιT : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {n : ℕ} {ρ : ℝ} (hcardR : Fintype.card ιR = n) (hcardT : Fintype.card ιT = n)
    (hn : 1 ≤ n) (hρ : 0 < ρ) :
    0 < snrRatioGDeriv (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hVpos : 0 < kroneckerVariance (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ :=
    kroneckerVariance_pos PosSemidef.one (one_matrix_ne_zero_local hcardR hn)
      PosSemidef.one (one_matrix_ne_zero_local hcardT hn) (one_div_pos.mpr hn_pos) hρ
  rw [snrRatioGDeriv_def]; refine div_pos ?_ (Real.rpow_pos_of_pos hVpos _)
  rw [kroneckerFixedPoint_one_one hcardR hcardT hn hρ,
    kroneckerDetEquiv_one_one hcardR hcardT hn hρ,
    kroneckerVariance_one_one hcardR hcardT hn hρ,
    kroneckerVarianceDeriv_one_one hcardR hcardT hn hρ]
  set f₀ := isotropicKroneckerFactor ρ
  have hf₀_pos : 0 < f₀ := isotropicKroneckerFactor_pos hρ
  have h1 : ρ * f₀ ^ 2 = 1 - f₀ := by linarith [isotropicKroneckerFactor_quadratic hρ]
  have hf₀_lt1 : f₀ < 1 := by
    have hpos : 0 < ρ * f₀ ^ 2 := by positivity
    linarith
  have h2 : 1 + ρ * f₀ ^ 2 = 2 - f₀ := by linarith
  have h2_pos : 0 < 2 - f₀ := by linarith
  have h1c : 1 + ρ * f₀ = 1 / f₀ := by
    have heq := isotropicKroneckerFactor_eq_one_div hρ
    have hd : 0 < 1 + ρ * f₀ := by positivity
    field_simp [hd.ne', hf₀_pos.ne'] at heq ⊢; linarith [mul_comm f₀ (1 + ρ * f₀)]
  have hvar_arg : 1 - ρ ^ 2 * f₀ ^ 4 = f₀ * (2 - f₀) := by
    calc 1 - ρ ^ 2 * f₀ ^ 4 = (1 - ρ * f₀ ^ 2) * (1 + ρ * f₀ ^ 2) := by ring
      _ = f₀ * (2 - f₀) := by rw [h2, h1]; ring
  have hmain := isotropic_GDeriv_num_pos hf₀_pos hf₀_lt1
  have hrhs :
      1 / (1 / (n : ℝ)) * f₀ * f₀ * (-Real.log (1 - ρ ^ 2 * f₀ ^ 4)) -
        1 / 2 * (2 * (n : ℝ) * Real.log (1 + ρ * f₀) - (n : ℝ) * ρ * f₀ ^ 2) *
          (2 * ρ * f₀ ^ 4 / (1 + ρ * f₀ ^ 2) ^ 2) =
      ((n : ℝ) * f₀ ^ 2 / (2 - f₀) ^ 2) *
        ((2 - f₀) ^ 2 * (-Real.log (f₀ * (2 - f₀))) -
          (1 - f₀) * (2 * Real.log (1 / f₀) - (1 - f₀))) := by
    rw [hvar_arg, h1c, h2]
    have hmul_n : (n : ℝ) * ρ * f₀ ^ 2 = (n : ℝ) * (1 - f₀) := by rw [mul_assoc, h1]
    have h2rho : 2 * ρ * f₀ ^ 4 = 2 * (1 - f₀) * f₀ ^ 2 := by
      calc 2 * ρ * f₀ ^ 4 = 2 * (ρ * f₀ ^ 2) * f₀ ^ 2 := by ring
        _ = 2 * (1 - f₀) * f₀ ^ 2 := by rw [h1]
    rw [hmul_n, h2rho]; field_simp [hn_pos.ne', h2_pos.ne']
  rw [hrhs]; positivity

/-- Unconditional strict positivity of `finiteSNRDiversityGain` below maximum spatial multiplexing
in the equal-dimension isotropic Kronecker regime (`n ≥ 1`, `ρ > 0`, `w < min M N`). -/
theorem finiteSNRDiversityGain_one_one_pos {ιR ιT : Type*}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {M N n : ℕ} {w ρ : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hcardR : Fintype.card ιR = n) (hcardT : Fintype.card ιT = n)
    (hn : 1 ≤ n) (hρ : 0 < ρ) (hw : w < (min M N : ℝ)) :
    0 < finiteSNRDiversityGain M N (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) w ρ :=
  finiteSNRDiversityGain_pos hM hN
    PosSemidef.one (one_matrix_ne_zero_local hcardR hn)
    PosSemidef.one (one_matrix_ne_zero_local hcardT hn)
    (one_div_pos.mpr (Nat.cast_pos.mpr (by omega))) hρ hw
    (snrRatioGDeriv_one_one_pos hcardR hcardT hn hρ)

/-- Joint dual-SIM witness: a single-layer identity SIM architecture with unit-modulus phases and
isotropic correlation matrices achieves strictly positive finite-SNR diversity gain for all
`w < n` and `ρ > 0`. -/
theorem simFiniteSNRDiversityGain_isotropic_pos {n : ℕ} {w ρ : ℝ}
    (hn : 1 ≤ n) (hρ : 0 < ρ) (hw : w < (n : ℝ)) :
    let arch : SIMArchitecture n n n n 1 1 := ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
    0 < simFiniteSNRDiversityGain arch (fun _ ↦ 1) (fun _ ↦ 1) 1 1 (1 / (n : ℝ)) w ρ := by
  dsimp only
  rw [simFiniteSNRDiversityGain_def]
  let arch : SIMArchitecture n n n n 1 1 := ⟨1, fun _ ↦ 1, 1, fun _ ↦ 1⟩
  have hrx : equivRxCorr (1 : Matrix (Fin n) (Fin n) ℂ)
      (arch.rxMatrix (fun _ : Fin 1 ↦ (1 : Fin n → ℂ))) = 1 := by
    simp [arch, equivRxCorr_def, SIMArchitecture.rxMatrix_def]
  have htx : equivTxCorr (1 : Matrix (Fin n) (Fin n) ℂ)
      (arch.txMatrix (fun _ : Fin 1 ↦ (1 : Fin n → ℂ))) = 1 := by
    simp [arch, equivTxCorr_def, SIMArchitecture.txMatrix_def]
  change 0 < finiteSNRDiversityGain n n
    (equivRxCorr (1 : Matrix (Fin n) (Fin n) ℂ)
      (arch.rxMatrix (fun _ : Fin 1 ↦ (1 : Fin n → ℂ))))
    (equivTxCorr (1 : Matrix (Fin n) (Fin n) ℂ)
      (arch.txMatrix (fun _ : Fin 1 ↦ (1 : Fin n → ℂ)))) (1 / (n : ℝ)) w ρ
  rw [hrx, htx]
  exact finiteSNRDiversityGain_one_one_pos hn hn (Fintype.card_fin n) (Fintype.card_fin n)
    hn hρ (by simpa using hw)

end IsotropicWitness

end Papers.arxiv_2510_20307

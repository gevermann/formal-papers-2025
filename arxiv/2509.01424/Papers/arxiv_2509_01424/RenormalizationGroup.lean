module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir R. Asadi, "Hierarchical Maximum
   Entropy via the Renormalization Group", arXiv:2509.01424 (v1),
   https://arxiv.org/abs/2509.01424. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01424.Preliminaries
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Renormalization Group and Hierarchical Maximum Entropy

This module formalizes Section 4 of Amir R. Asadi, "Hierarchical Maximum Entropy via the
Renormalization Group" (`arXiv:2509.01424v1`), establishing the renormalization (escort) operator,
the variational identity relating entropy and relative entropy under escort renormalization, the
forward-backward renormalization group algorithm, the hierarchical Gibbs variational identity,
uniqueness of the hierarchical maximum-entropy distribution, and the first-order stationarity
condition characterizing the optimal Lagrange multiplier.

## Main declarations

- **Escort renormalization**: `renormalizeZ`, `renormalizeMeasure`, `renormalizeZ_pos`,
  `isProbabilityMeasure_renormalizeMeasure`, `renormalizeMeasure_ac`,
  `ac_of_renormalizeMeasure_ac`, `renormalizeMeasure_rnDeriv_ae`,
  `renormalizeMeasure_withDensity`, `renormalizeMeasure_count_singleton`.
- **Variational escort identity**: `shannon_entropy_kl_sum_real`,
  `exists_bool_shannon_entropy_kl_sum_paper_false`.
- **Renormalization group algorithm**: `forwardPair`, `forwardDist`, `forwardZ`,
  `forwardPushforward`, `ValidRenormSchedule`, `validRenormSchedule_of_fintype`,
  `isProbabilityMeasure_forwardDist`, `forwardZ_pos`, `backwardStep`, `backwardFrom`,
  `backwardDisintegratedLaw`, `isProbabilityMeasure_backwardDisintegratedLaw`,
  `levelLaw_backwardDisintegratedLaw`.
- **Hierarchical chain rules, Gibbs variational identity & optimality**: `hierKLDiv_chain_rule`,
  `hierKLDivReal_chain_rule`, `hierEntropyReal_eq_sum_condEntropyCountReal`,
  `hierEntropyReal_eq_sum_condEntropyProdReal`, `max_hierarchical_shannon_entropy`,
  `exists_bool_max_hier_entropy_paper_false`, `hierEntropyReal_sub_expect_le`,
  `hierEntropyReal_sub_expect_eq_iff`, `isMaxOn_hierEntropyReal_sub_expect`,
  `optimal_lambda_envelope_deriv`, `optimal_lambda_deriv_cond`, `optimal_lambda_deriv_eq`.

## Source correspondence

- `\label{sec:renormalizations}` (`Hierarchical_Maximum_Entropy.tex`,
  Definition 6): `renormalizeZ`, `renormalizeMeasure`, `renormalizeZ_pos`,
  `isProbabilityMeasure_renormalizeMeasure`, `renormalizeMeasure_ac`,
  `ac_of_renormalizeMeasure_ac`, `renormalizeMeasure_rnDeriv_ae`,
  `renormalizeMeasure_withDensity`, `renormalizeMeasure_count_singleton`.
- `\label{Shannon entropy KL sum}` (Lemma 4, line 278): `shannon_entropy_kl_sum_real`,
  `exists_bool_shannon_entropy_kl_sum_paper_false`.
- `\label{Hierarchical Entropy Algorithm}` and `\label{eq: definition of P star}` (Algorithm 1):
  `forwardPair`, `forwardDist`, `forwardZ`, `forwardPushforward`, `ValidRenormSchedule`,
  `validRenormSchedule_of_fintype`, `isProbabilityMeasure_forwardDist`, `forwardZ_pos`,
  `backwardStep`, `backwardFrom`, `backwardDisintegratedLaw`,
  `isProbabilityMeasure_backwardDisintegratedLaw`, `levelLaw_backwardDisintegratedLaw`.
- `\label{lem: based on chain rule of entropy}` (Corollary 6): `hierKLDiv_chain_rule`,
  `hierKLDivReal_chain_rule`, `hierEntropyReal_eq_sum_condEntropyCountReal`,
  `hierEntropyReal_eq_sum_condEntropyProdReal`.
- `\label{Max hierarchical Shannon entropy}` and `\label{eq: definition of Z}` (Theorem 7,
  lines 257 and 338): `max_hierarchical_shannon_entropy`,
  `exists_bool_max_hier_entropy_paper_false`.
- `\label{cor: maximization solution}` (Corollary 8): `hierEntropyReal_sub_expect_le`,
  `hierEntropyReal_sub_expect_eq_iff`, `isMaxOn_hierEntropyReal_sub_expect`.
- `\label{thm: the optimal lambda}` (Theorem 9): `optimal_lambda_deriv_cond`,
  `optimal_lambda_deriv_eq`.
- Envelope-theorem interpretation (Remark 1, lines 411–413): `optimal_lambda_envelope_deriv`.

## Formalization Notes

Two algebraic scaling discrepancies in Section 4 of `arXiv:2509.01424v1` are formalized together
with their repaired statements and counterexample witnesses on `Bool`:

1. **Lemma 4 (`\label{Shannon entropy KL sum}`, line 278)**: The identity states
   `H(X) - \theta D(P_X \| Q_X) = \log \tilde{Z} - (1 + \theta) D(P_X \| \tilde{Q}_X)` without
   the factor `(1 + \theta)` multiplying `\log \tilde{Z}`. On `Bool` with uniform `P = Q`,
   counting reference measure, and `\theta = 1`, the left-hand side is `\log 2` while the
   right-hand side is `(1 / 2) \log 2` (`exists_bool_shannon_entropy_kl_sum_paper_false`). The
   sharp identity with `(1 + \theta) \log \tilde{Z}` is proved in `shannon_entropy_kl_sum_real`.
2. **Theorem 7 (`\label{Max hierarchical Shannon entropy}`, line 338, and
   `\label{eq: definition of Z}`, line 257)**: Defining `\log Z(\lambda) = \sum_{i=1}^d \log Z_i`
   omits the accumulated weight `\bar{\sigma}_i` multiplying each `\log Z_i` (stemming from
   omitting `\sigma_1` in the base case line 349 and the `(1 + \theta)` factor of Lemma 4 in the
   inductive step line 364). For `d = 1` on `Bool` with `\sigma_0 = 2`, `L = 0`, `\lambda = 0`,
   and uniform `P`, the left-hand side is `2 \log 2` while `\log Z_0` is `\log 2`
   (`exists_bool_max_hier_entropy_paper_false`). The repaired identity with
   `\sum_{i=0}^{d-1} \bar{\sigma}_i \log Z_i` is established in `max_hierarchical_shannon_entropy`
   and propagated to Corollary 8 and Theorem 9.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2509_01424

/-! ### 1. Renormalization (escort) operator -/

section RenormalizationOperator

variable {α : Type*} [MeasurableSpace α]

/-- Normalization constant `Z = ∫ (dP/dm)^θ dm` of the escort renormalization operator. -/
def renormalizeZ (m P : Measure α) (θ : ℝ) : ℝ :=
  ∫ x, ((P.rnDeriv m x).toReal) ^ θ ∂m

/-- Definitional unfolding of `renormalizeZ`. -/
theorem renormalizeZ_def (m P : Measure α) (θ : ℝ) :
    renormalizeZ m P θ = ∫ x, ((P.rnDeriv m x).toReal) ^ θ ∂m := rfl

/-- Escort renormalization operator `R(P; θ)` with density `(dP/dm)^θ / Z` relative to `m`. -/
def renormalizeMeasure (m P : Measure α) (θ : ℝ) : Measure α :=
  m.withDensity (fun x ↦ ENNReal.ofReal (((P.rnDeriv m x).toReal) ^ θ / renormalizeZ m P θ))

/-- Definitional unfolding of `renormalizeMeasure`. -/
theorem renormalizeMeasure_def (m P : Measure α) (θ : ℝ) :
    renormalizeMeasure m P θ =
      m.withDensity (fun x ↦ ENNReal.ofReal (((P.rnDeriv m x).toReal) ^ θ / renormalizeZ m P θ)) :=
  rfl

instance instSigmaFiniteRenormalizeMeasure (m P : Measure α) [SigmaFinite m] (θ : ℝ) :
    SigmaFinite (renormalizeMeasure m P θ) :=
  SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

private lemma renormalizeZ_nonneg (m P : Measure α) (θ : ℝ) : 0 ≤ renormalizeZ m P θ :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg θ

private lemma isProbabilityMeasure_renormalizeMeasure_of_pos (m P : Measure α) (θ : ℝ)
    (hZ : 0 < renormalizeZ m P θ) : IsProbabilityMeasure (renormalizeMeasure m P θ) := by
  have hint : Integrable (fun x ↦ ((P.rnDeriv m x).toReal) ^ θ) m := by
    by_contra hnot; have := integral_undef hnot; linarith [renormalizeZ_def m P θ]
  constructor
  rw [renormalizeMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (ae_of_all _ fun _ ↦ div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg θ) hZ.le)]
  simp only [div_eq_mul_inv, integral_mul_const]
  rw [← renormalizeZ_def, mul_inv_cancel₀ hZ.ne', ENNReal.ofReal_one]

instance instIsZeroOrProbabilityMeasureRenormalizeMeasure (m P : Measure α) (θ : ℝ) :
    IsZeroOrProbabilityMeasure (renormalizeMeasure m P θ) := by
  rcases (renormalizeZ_nonneg m P θ).eq_or_lt with hZ0 | hZpos
  · have h0 : renormalizeMeasure m P θ = 0 := by rw [renormalizeMeasure_def, ← hZ0]; simp
    rw [h0]; infer_instance
  · have := isProbabilityMeasure_renormalizeMeasure_of_pos m P θ hZpos; infer_instance

instance instIsFiniteMeasureRenormalizeMeasure (m P : Measure α) (θ : ℝ) :
    IsFiniteMeasure (renormalizeMeasure m P θ) := inferInstance

/-- Positivity of `renormalizeZ m P θ` for a probability measure `P ≪ m` and exponent `θ > 0`. -/
theorem renormalizeZ_pos (m P : Measure α) [SigmaFinite m] [IsProbabilityMeasure P]
    (hPm : P ≪ m) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x ↦ ((P.rnDeriv m x).toReal) ^ θ) m) :
    0 < renormalizeZ m P θ := by
  rcases (renormalizeZ_nonneg m P θ).eq_or_lt with h0 | hpos
  · exfalso
    have hae_pow : (fun x ↦ ((P.rnDeriv m x).toReal) ^ θ) =ᵐ[m] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg θ) hint).mp
        h0.symm
    have hae_zero : ∀ᵐ x ∂m, P.rnDeriv m x = 0 := by
      filter_upwards [hae_pow, Measure.rnDeriv_lt_top P m] with x hx hlt
      have htr : (P.rnDeriv m x).toReal = 0 :=
        (Real.rpow_eq_zero ENNReal.toReal_nonneg hθ.ne').mp hx
      exact (ENNReal.toReal_eq_zero_iff _).mp htr |>.resolve_right hlt.ne
    have hfalse : ∀ᵐ x ∂P, False := by
      filter_upwards [hPm.ae_eq hae_zero, Measure.rnDeriv_pos hPm] with x hx1 hx2
      exact hx2.ne' hx1
    have huniv : P Set.univ = 0 := by rw [ae_iff] at hfalse; simp at hfalse
    exact one_ne_zero ((measure_univ (μ := P)).symm.trans huniv)
  · exact hpos

/-- For `P ≪ m`, `θ > 0`, and `m`-integrable `(dP/dm)^θ`, `renormalizeMeasure m P θ` is a
probability measure. -/
theorem isProbabilityMeasure_renormalizeMeasure (m P : Measure α) [SigmaFinite m]
    [IsProbabilityMeasure P] (hPm : P ≪ m) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x ↦ ((P.rnDeriv m x).toReal) ^ θ) m) :
    IsProbabilityMeasure (renormalizeMeasure m P θ) :=
  isProbabilityMeasure_renormalizeMeasure_of_pos m P θ (renormalizeZ_pos m P hPm hθ hint)

/-- Every renormalized measure is absolutely continuous with respect to its reference measure `m`.
-/
theorem renormalizeMeasure_ac (m P : Measure α) (θ : ℝ) : renormalizeMeasure m P θ ≪ m :=
  withDensity_absolutelyContinuous _ _

/-- For `P ≪ m` and `θ > 0`, `renormalizeMeasure m P θ` is absolutely continuous with respect to
`P`. -/
theorem renormalizeMeasure_ac_of_ac (m P : Measure α) [SigmaFinite m] [SigmaFinite P]
    (hPm : P ≪ m) {θ : ℝ} (hθ : 0 < θ) : renormalizeMeasure m P θ ≪ P := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hPs ↦ ?_
  rw [renormalizeMeasure_def, withDensity_apply _ hs]
  have hint0 : ∫⁻ x in s, P.rnDeriv m x ∂m = 0 := by
    rw [Measure.setLIntegral_rnDeriv' hPm hs, hPs]
  have hae0 := (lintegral_eq_zero_iff (Measure.measurable_rnDeriv P m)).mp hint0
  have hae_dens : (fun x ↦ ENNReal.ofReal (((P.rnDeriv m x).toReal) ^ θ / renormalizeZ m P θ))
      =ᵐ[m.restrict s] 0 := by filter_upwards [hae0] with x hx; simp [hx, Real.zero_rpow hθ.ne']
  simp [lintegral_congr_ae hae_dens]

/-- Mutual absolute continuity: for `P ≪ m`, `θ > 0`, and `m`-integrable `(dP/dm)^θ`, `P` is
absolutely continuous with respect to `renormalizeMeasure m P θ`. -/
theorem ac_of_renormalizeMeasure_ac (m P : Measure α) [SigmaFinite m] [IsProbabilityMeasure P]
    (hPm : P ≪ m) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun x ↦ ((P.rnDeriv m x).toReal) ^ θ) m) :
    P ≪ renormalizeMeasure m P θ := by
  have hZ : 0 < renormalizeZ m P θ := renormalizeZ_pos m P hPm hθ hint
  have hdens_meas : Measurable (fun x ↦
      ENNReal.ofReal (((P.rnDeriv m x).toReal) ^ θ / renormalizeZ m P θ)) :=
    (((Measure.measurable_rnDeriv P m).ennreal_toReal.pow_const θ).div_const _).ennreal_ofReal
  refine Measure.AbsolutelyContinuous.mk fun s hs hRs ↦ ?_
  rw [renormalizeMeasure_def, withDensity_apply _ hs, lintegral_eq_zero_iff hdens_meas] at hRs
  have hae_zero : ∀ᵐ x ∂m.restrict s, P.rnDeriv m x = 0 := by
    filter_upwards [hRs, ae_restrict_of_ae (Measure.rnDeriv_lt_top P m)] with x hx hlt
    have ha_nonpos : ((P.rnDeriv m x).toReal) ^ θ ≤ 0 :=
      (div_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp hx)).elim
        (fun h ↦ absurd h.2 hZ.not_ge) And.left
    have hpow := le_antisymm ha_nonpos (Real.rpow_nonneg ENNReal.toReal_nonneg θ)
    exact (ENNReal.toReal_eq_zero_iff _).mp
      ((Real.rpow_eq_zero ENNReal.toReal_nonneg hθ.ne').mp hpow) |>.resolve_right hlt.ne
  rw [← Measure.setLIntegral_rnDeriv' (μ := P) hPm hs, lintegral_congr_ae hae_zero, lintegral_zero]

/-- Almost-everywhere Radon–Nikodym derivative of `renormalizeMeasure m P θ` with respect to `m`. -/
theorem renormalizeMeasure_rnDeriv_ae (m P : Measure α) [SigmaFinite m] (θ : ℝ) :
    (renormalizeMeasure m P θ).rnDeriv m =ᵐ[m]
      fun x ↦ ENNReal.ofReal (((P.rnDeriv m x).toReal) ^ θ / renormalizeZ m P θ) :=
  Measure.rnDeriv_withDensity m
    ((((Measure.measurable_rnDeriv P m).ennreal_toReal.pow_const θ).div_const _).ennreal_ofReal)

/-- Real-valued Radon–Nikodym derivative of `renormalizeMeasure m P θ` with respect to `m`. -/
theorem toReal_renormalizeMeasure_rnDeriv_ae (m P : Measure α) [SigmaFinite m] (θ : ℝ) :
    (fun x ↦ ((renormalizeMeasure m P θ).rnDeriv m x).toReal) =ᵐ[m]
      fun x ↦ ((P.rnDeriv m x).toReal) ^ θ / renormalizeZ m P θ := by
  filter_upwards [renormalizeMeasure_rnDeriv_ae m P θ] with x hx
  rw [hx, ENNReal.toReal_ofReal
    (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg θ) (renormalizeZ_nonneg m P θ))]

/-- Normalization constant `renormalizeZ` of a measure given by a density `p` w.r.t. `m`. -/
theorem renormalizeZ_withDensity (m : Measure α) [SigmaFinite m] {p : α → ℝ}
    (hp_meas : AEMeasurable p m) (hp_nonneg : 0 ≤ᵐ[m] p) (θ : ℝ) :
    renormalizeZ m (m.withDensity fun x ↦ ENNReal.ofReal (p x)) θ = ∫ x, (p x) ^ θ ∂m := by
  rw [renormalizeZ_def]; refine integral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ m hp_meas.ennreal_ofReal, hp_nonneg] with x hx hpx
  rw [hx, ENNReal.toReal_ofReal hpx]

/-- Escort renormalization of a measure `m.withDensity (ofReal ∘ p)` with density `p` w.r.t. `m`. -/
theorem renormalizeMeasure_withDensity (m : Measure α) [SigmaFinite m] {p : α → ℝ}
    (hp_meas : AEMeasurable p m) (hp_nonneg : 0 ≤ᵐ[m] p) (θ : ℝ) :
    renormalizeMeasure m (m.withDensity fun x ↦ ENNReal.ofReal (p x)) θ =
      m.withDensity (fun x ↦ ENNReal.ofReal ((p x) ^ θ / ∫ y, (p y) ^ θ ∂m)) := by
  rw [renormalizeMeasure_def, renormalizeZ_withDensity m hp_meas hp_nonneg θ]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ m hp_meas.ennreal_ofReal, hp_nonneg] with x hx hpx
  rw [hx, ENNReal.toReal_ofReal hpx]

/-- Escort normalization constant on a finite counting space. -/
theorem renormalizeZ_count [Fintype α] [MeasurableSingletonClass α] (P : Measure α) (θ : ℝ) :
    renormalizeZ Measure.count P θ = ∑ x : α, (P.real {x}) ^ θ := by
  rw [renormalizeZ_def, integral_fintype (μ := Measure.count) Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hc1 : (Measure.count : Measure α) {x} = 1 := Measure.count_singleton x
  rw [Measure.rnDeriv_eq_measure_singleton_div (by simp [hc1]) (by simp [hc1])]
  simp [Measure.real, hc1]

/-- Escort singleton probability on a finite counting space. -/
theorem renormalizeMeasure_count_singleton [Fintype α] [MeasurableSingletonClass α]
    (P : Measure α) (θ : ℝ) (x : α) :
    (renormalizeMeasure Measure.count P θ).real {x} =
      (P.real {x}) ^ θ / ∑ y : α, (P.real {y}) ^ θ := by
  have hc1 : (Measure.count : Measure α) {x} = 1 := Measure.count_singleton x
  have hrn : P.rnDeriv Measure.count x = P {x} := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (by simp [hc1]) (by simp [hc1]), hc1, div_one]
  rw [Measure.real, renormalizeMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton, hc1, mul_one, hrn, renormalizeZ_count P θ]; simp only [Measure.real]
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg θ)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg θ))]

end RenormalizationOperator

/-! ### 2. Escort variational identity and counterexample -/

section EscortVariational

variable {α : Type*} [MeasurableSpace α]

private lemma mul_exp_neg_div_log_eq_rpow {y θ : ℝ} (hy : 0 ≤ y) (hθ : 0 < θ) :
    y * Real.exp (-(1 / (1 + θ)) * Real.log y) = y ^ (θ / (1 + θ)) := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · rw [zero_mul, Real.zero_rpow (div_pos hθ (by linarith)).ne']
  · have h1θ : (1 + θ) ≠ 0 := by linarith
    calc y * Real.exp (-(1 / (1 + θ)) * Real.log y)
        = y ^ (1 : ℝ) * y ^ (-(1 / (1 + θ))) := by
          rw [Real.rpow_one, Real.rpow_def_of_pos hy_pos, mul_comm (Real.log y)]
      _ = y ^ (1 + -(1 / (1 + θ))) := (Real.rpow_add hy_pos _ _).symm
      _ = y ^ (θ / (1 + θ)) := by congr 1; field_simp; ring

/-- The escort renormalized measure `renormalizeMeasure m Q (θ / (1 + θ))` coincides with the
exponentially tilted measure
`Q.tilted (fun x ↦ -(1 / (1 + θ)) * Real.log ((Q.rnDeriv m x).toReal))`. -/
theorem renormalizeMeasure_eq_tilted (m Q : Measure α) [SigmaFinite m] [IsProbabilityMeasure Q]
    (hQm : Q ≪ m) {θ : ℝ} (hθ : 0 < θ) :
    renormalizeMeasure m Q (θ / (1 + θ)) =
      Q.tilted (fun x ↦ -(1 / (1 + θ)) * Real.log ((Q.rnDeriv m x).toReal)) := by
  let g : α → ℝ := fun x ↦ -(1 / (1 + θ)) * Real.log ((Q.rnDeriv m x).toReal)
  have hg_meas : Measurable g :=
    measurable_const.mul (Measure.measurable_rnDeriv Q m).ennreal_toReal.log
  have hZ_eq : ∫ x, Real.exp (g x) ∂Q = renormalizeZ m Q (θ / (1 + θ)) :=
    (integral_toReal_rnDeriv_mul hQm (f := fun x ↦ Real.exp (g x))).symm.trans
      (integral_congr_ae (ae_of_all _ fun _ ↦ mul_exp_neg_div_log_eq_rpow ENNReal.toReal_nonneg hθ))
  have hQ_wd :
      Q.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (g x) / renormalizeZ m Q (θ / (1 + θ)))) =
        (m.withDensity (Q.rnDeriv m)).withDensity
          (fun x ↦ ENNReal.ofReal (Real.exp (g x) / renormalizeZ m Q (θ / (1 + θ)))) := by
    congr 1; exact (Measure.withDensity_rnDeriv_eq Q m hQm).symm
  rw [Measure.tilted, hZ_eq, hQ_wd, ← withDensity_mul m (Measure.measurable_rnDeriv Q m)
    ((hg_meas.exp.div_const _).ennreal_ofReal), renormalizeMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top Q m] with x hx; simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_toReal hx.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_div_assoc',
    mul_exp_neg_div_log_eq_rpow ENNReal.toReal_nonneg hθ,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

/-- **Repaired escort variational identity**: for `σ`-finite `m`, probability measures `P, Q` with
`Q ≪ m`, `θ ≥ 0`, `m`-integrable `(dQ/dm)^(θ/(1+θ))`, finite entropy `HasFiniteEntropy m P`, and
`klDiv P Q ≠ ⊤`, the KL divergence `klDiv P (renormalizeMeasure m Q (θ / (1 + θ)))` is finite and
satisfies
`H_m(P) - θ D(P ‖ Q) = (1 + θ) log Z_tilde - (1 + θ) D(P ‖ Q_tilde)`. -/
theorem shannon_entropy_kl_sum_real (m Q P : Measure α) [SigmaFinite m] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hQm : Q ≪ m) {θ : ℝ} (hθ : 0 ≤ θ)
    (hint : Integrable (fun x ↦ ((Q.rnDeriv m x).toReal) ^ (θ / (1 + θ))) m)
    (hP : HasFiniteEntropy m P) (hPQ : InformationTheory.klDiv P Q ≠ ⊤) :
    InformationTheory.klDiv P (renormalizeMeasure m Q (θ / (1 + θ))) ≠ ⊤ ∧
      entropyReal m P - θ * klDivReal P Q =
        (1 + θ) * Real.log (renormalizeZ m Q (θ / (1 + θ))) -
          (1 + θ) * klDivReal P (renormalizeMeasure m Q (θ / (1 + θ))) := by
  rcases hθ.eq_or_lt with rfl | hθ
  · have hexp0 : Integrable (fun _ : α ↦ Real.exp (-(0 : ℝ) * (0 : ℝ))) m := by simpa using hint
    have hZ0 : renormalizeZ m Q ((0 : ℝ) / (1 + 0)) =
        ∫ _, Real.exp (-(0 : ℝ) * (0 : ℝ)) ∂m := by simp [renormalizeZ_def]
    have hR0 : renormalizeMeasure m Q ((0 : ℝ) / (1 + 0)) =
        m.tilted (fun _ : α ↦ -(0 : ℝ) * (0 : ℝ)) := by
      simp [renormalizeMeasure_def, renormalizeZ_def, Measure.tilted]
    rw [hZ0, hR0]
    refine ⟨klDiv_tilted_ne_top_of_hasFiniteEntropy m P (f := fun _ ↦ 0) 0 hP hexp0
      (integrable_zero _ _ _), ?_⟩
    simpa using gibbs_variational_real m P (f := fun _ ↦ 0) 0 hP hexp0 (integrable_zero _ _ _)
  let g : α → ℝ := fun x ↦ -(1 / (1 + θ)) * Real.log ((Q.rnDeriv m x).toReal)
  have hexpQ : Integrable (fun x ↦ Real.exp (g x)) Q :=
    (integrable_toReal_rnDeriv_mul_iff hQm (f := fun x ↦ Real.exp (g x))).mp
      (hint.congr (ae_of_all _ fun x ↦
        (mul_exp_neg_div_log_eq_rpow ENNReal.toReal_nonneg hθ).symm))
  have hZ_eq : ∫ x, Real.exp (g x) ∂Q = renormalizeZ m Q (θ / (1 + θ)) :=
    (integral_toReal_rnDeriv_mul hQm (f := fun x ↦ Real.exp (g x))).symm.trans
      (integral_congr_ae (ae_of_all _ fun _ ↦ mul_exp_neg_div_log_eq_rpow ENNReal.toReal_nonneg hθ))
  have hPQ_ac : P ≪ Q := (InformationTheory.klDiv_ne_top_iff.mp hPQ).1
  have hPQ_llr : Integrable (llr P Q) P := (InformationTheory.klDiv_ne_top_iff.mp hPQ).2
  have hPm_llr : Integrable (llr P m) P := (integrable_rnDeriv_mul_log_iff hP.1).mp hP.2
  have h_llr_split : (fun x ↦ Real.log ((Q.rnDeriv m x).toReal)) =ᵐ[P]
      fun x ↦ llr P m x - llr P Q x := by
    filter_upwards [hP.1.ae_eq (Measure.rnDeriv_mul_rnDeriv hPQ_ac),
      Measure.rnDeriv_pos hPQ_ac, hPQ_ac.ae_le (Measure.rnDeriv_lt_top P Q),
      hPQ_ac.ae_le (Measure.rnDeriv_pos hQm), hP.1.ae_le (Measure.rnDeriv_lt_top Q m)]
      with x hmul h1 h2 h3 h4
    have hmul' : (P.rnDeriv Q x).toReal * (Q.rnDeriv m x).toReal = (P.rnDeriv m x).toReal := by
      rw [← ENNReal.toReal_mul]; exact congrArg ENNReal.toReal hmul
    simp only [llr_def]
    rw [← hmul', Real.log_mul (ENNReal.toReal_pos h1.ne' h2.ne).ne'
      (ENNReal.toReal_pos h3.ne' h4.ne).ne']; ring
  have hgP : Integrable g P :=
    ((hPm_llr.sub hPQ_llr).congr h_llr_split.symm).const_mul (-(1 / (1 + θ)))
  have h_tilt := renormalizeMeasure_eq_tilted m Q hQm hθ
  have h_ac_tilde : P ≪ Q.tilted g := hPQ_ac.trans (absolutelyContinuous_tilted hexpQ)
  have h_llr_tilde : Integrable (llr P (Q.tilted g)) P :=
    integrable_llr_tilted_right hPQ_ac hgP hPQ_llr hexpQ
  refine ⟨by rw [h_tilt]; exact InformationTheory.klDiv_ne_top h_ac_tilde h_llr_tilde, ?_⟩
  have : IsProbabilityMeasure (Q.tilted g) := isProbabilityMeasure_tilted hexpQ
  have hkl_tilde : klDivReal P (renormalizeMeasure m Q (θ / (1 + θ))) =
      ∫ x, llr P (Q.tilted g) x ∂P := by
    rw [h_tilt, klDivReal_def, InformationTheory.toReal_klDiv h_ac_tilde h_llr_tilde]
    simp [probReal_univ]
  have hkl_PQ : klDivReal P Q = ∫ x, llr P Q x ∂P := by
    rw [klDivReal_def, InformationTheory.toReal_klDiv hPQ_ac hPQ_llr]; simp [probReal_univ]
  have h_int_g : ∫ x, g x ∂P = -(1 / (1 + θ)) * (-entropyReal m P - klDivReal P Q) := by
    rw [integral_const_mul (-(1 / (1 + θ))) _, integral_congr_ae h_llr_split,
      integral_sub hPm_llr hPQ_llr, entropyReal_eq_neg_integral_llr hP, hkl_PQ]; ring
  rw [hkl_tilde, integral_llr_tilted_right hPQ_ac hgP hexpQ hPQ_llr, ← hkl_PQ, h_int_g, hZ_eq]
  have h1θ : (1 + θ) ≠ 0 := by linarith
  field_simp; ring

private lemma measure_eq_of_real_singleton {β : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : β, μ.real {x} = ν.real {x}) : μ = ν := by
  ext s _
  let sf := (Set.toFinite s).toFinset
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton (s := sf),
    ← sum_measure_singleton (s := sf)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := h x
  rwa [Measure.real, Measure.real,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hx

/-- Counterexample on `Bool` refuting the unscaled escort identity
`H(P) - θ D(P ‖ Q) = log Z_tilde - (1 + θ) D(P ‖ Q_tilde)`: for uniform `P = Q` on `Bool`,
counting measure `m = Measure.count`, and `θ = 1`, the left-hand side is `log 2` while the
right-hand side is `(1 / 2) log 2`. -/
theorem exists_bool_shannon_entropy_kl_sum_paper_false :
    ∃ (P Q : Measure Bool) (θ : ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P ≪ Measure.count ∧ Q ≪ Measure.count ∧ 0 < θ ∧
      Integrable (fun x ↦ ((Q.rnDeriv Measure.count x).toReal) ^ (θ / (1 + θ)))
        Measure.count ∧
      HasFiniteEntropy Measure.count P ∧ InformationTheory.klDiv P Q ≠ ⊤ ∧
      entropyReal Measure.count P - θ * klDivReal P Q ≠
        Real.log (renormalizeZ Measure.count Q (θ / (1 + θ))) -
          (1 + θ) * klDivReal P (renormalizeMeasure Measure.count Q (θ / (1 + θ))) := by
  let P : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  refine ⟨P, P, 1, PMF.toMeasure.isProbabilityMeasure _, PMF.toMeasure.isProbabilityMeasure _,
    (hasFiniteEntropy_count_of_fintype P).1, (hasFiniteEntropy_count_of_fintype P).1,
    zero_lt_one, Integrable.of_finite, hasFiniteEntropy_count_of_fintype P, by simp, ?_⟩
  have hP_ent : entropyReal Measure.count P = Real.log 2 := by
    rw [entropyReal_count_eq_shannonEntropyReal, InformationTheory.shannonEntropyReal_toMeasure,
      (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]; norm_num
  have hP_sing : ∀ x : Bool, P.real {x} = 1 / 2 := fun x ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      PMF.uniformFintype_apply]; simp [ENNReal.toReal_inv]
  have hhalf_eq : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
  have hZ : renormalizeZ Measure.count P ((1 : ℝ) / (1 + 1)) = 2 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) := by
    rw [hhalf_eq, renormalizeZ_count P (1 / 2), Fintype.sum_bool]; simp only [hP_sing]; ring
  have hR_eq : renormalizeMeasure Measure.count P ((1 : ℝ) / (1 + 1)) = P := by
    rw [hhalf_eq]
    refine measure_eq_of_real_singleton fun x ↦ ?_
    have hsing := renormalizeMeasure_count_singleton P (1 / 2) x
    rw [Fintype.sum_bool] at hsing; simp only [hP_sing] at hsing
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    rw [hsing, hP_sing]; field_simp [hpos.ne']; ring
  rw [hP_ent, klDivReal_self P, hR_eq, klDivReal_self P, hZ]
  simp only [mul_zero, sub_zero]
  have hlog_z : Real.log (2 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ))) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
      Real.log_rpow (by norm_num), one_div, Real.log_inv]; ring
  rw [hlog_z]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  intro h_eq; apply hlog2; linarith

end EscortVariational

/-! ### 3. Renormalization group algorithm and backward disintegration -/

section RenormalizationGroupAlgorithm

/-- Forward renormalization group iteration producing `(P^{(i)}, Z_i)` at each level `i < d`. -/
def forwardPair {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) :
    ∀ (i : ℕ) (hi : i < d), Measure (H.space ⟨i, hi⟩) × ℝ
  | 0, h0 =>
    ((H.refMeasure ⟨0, h0⟩).tilted (fun x ↦ -(lam / σ ⟨0, h0⟩) * L x),
      ∫ x, Real.exp (-(lam / σ ⟨0, h0⟩) * L x) ∂(H.refMeasure ⟨0, h0⟩))
  | i + 1, hi =>
    let U := (forwardPair H L σ lam i (Nat.lt_of_succ_lt hi)).1.map (H.map i hi)
    let r := accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi
    (renormalizeMeasure (H.refMeasure ⟨i + 1, hi⟩) U r,
      renormalizeZ (H.refMeasure ⟨i + 1, hi⟩) U r)

/-- Level-`i` renormalized distribution `P^{(i)}_{X^{(i)}}` generated by the forward pass. -/
def forwardDist {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i < d) :
    Measure (H.space ⟨i, hi⟩) :=
  (forwardPair H L σ lam i hi).1

/-- Level-`i` partition function `Z_i` generated by the forward pass. -/
def forwardZ {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i < d) : ℝ :=
  (forwardPair H L σ lam i hi).2

/-- Coarse-grained pushforward measure `U^{(i)}_{X^{(i+1)}} = (T_i)_# P^{(i)}_{X^{(i)}}`. -/
def forwardPushforward {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i + 1 < d) :
    Measure (H.space ⟨i + 1, hi⟩) :=
  (forwardDist H L σ lam i (Nat.lt_of_succ_lt hi)).map (H.map i hi)

/-- Definitional unfolding of `forwardDist` at level `0`. -/
@[simp, grind =]
theorem forwardDist_zero {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) (h0 : 0 < d) :
    forwardDist H L σ lam 0 h0 =
      (H.refMeasure ⟨0, h0⟩).tilted (fun x ↦ -(lam / σ ⟨0, h0⟩) * L x) := rfl

/-- Definitional unfolding of `forwardZ` at level `0`. -/
@[simp, grind =]
theorem forwardZ_zero {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) (h0 : 0 < d) :
    forwardZ H L σ lam 0 h0 =
      ∫ x, Real.exp (-(lam / σ ⟨0, h0⟩) * L x) ∂(H.refMeasure ⟨0, h0⟩) := rfl

/-- Definitional unfolding of `forwardDist` at level `i + 1`. -/
@[simp, grind =]
theorem forwardDist_succ {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i + 1 < d) :
    forwardDist H L σ lam (i + 1) hi =
      renormalizeMeasure (H.refMeasure ⟨i + 1, hi⟩) (forwardPushforward H L σ lam i hi)
        (accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi) := rfl

/-- Definitional unfolding of `forwardZ` at level `i + 1`. -/
@[simp, grind =]
theorem forwardZ_succ {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i + 1 < d) :
    forwardZ H L σ lam (i + 1) hi =
      renormalizeZ (H.refMeasure ⟨i + 1, hi⟩) (forwardPushforward H L σ lam i hi)
        (accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi) := rfl

/-- Definitional unfolding of `forwardPushforward`. -/
theorem forwardPushforward_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i + 1 < d) :
    forwardPushforward H L σ lam i hi =
      (forwardDist H L σ lam i (Nat.lt_of_succ_lt hi)).map (H.map i hi) := rfl

instance instIsZeroOrProbabilityMeasureForwardDist {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i < d) :
    IsZeroOrProbabilityMeasure (forwardDist H L σ lam i hi) := by
  cases i with
  | zero => rw [forwardDist_zero]; infer_instance
  | succ _ => rw [forwardDist_succ]; infer_instance

instance instIsFiniteMeasureForwardDist {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i < d) :
    IsFiniteMeasure (forwardDist H L σ lam i hi) := inferInstance

instance instIsFiniteMeasureForwardPushforward {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) (i : ℕ) (hi : i + 1 < d) :
    IsFiniteMeasure (forwardPushforward H L σ lam i hi) := by
  rw [forwardPushforward_def]; exact Measure.isFiniteMeasure_map _ _

/-- Regularity and integrability schedule ensuring that each forward renormalization step is
well-defined and produces normalized probability distributions. -/
def ValidRenormSchedule {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) : Prop :=
  Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x))
    (H.refMeasure ⟨0, NeZero.pos d⟩) ∧
  ∀ (i : ℕ) (hi : i + 1 < d),
    forwardPushforward H L σ lam i hi ≪ H.refMeasure ⟨i + 1, hi⟩ ∧
    Integrable (fun y ↦
      (((forwardPushforward H L σ lam i hi).rnDeriv (H.refMeasure ⟨i + 1, hi⟩) y).toReal) ^
        (accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi))
      (H.refMeasure ⟨i + 1, hi⟩)

/-- Definitional equation for `ValidRenormSchedule`. -/
theorem validRenormSchedule_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) :
    ValidRenormSchedule H L σ lam =
      (Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x))
        (H.refMeasure ⟨0, NeZero.pos d⟩) ∧
      ∀ (i : ℕ) (hi : i + 1 < d),
        forwardPushforward H L σ lam i hi ≪ H.refMeasure ⟨i + 1, hi⟩ ∧
        Integrable (fun y ↦
          (((forwardPushforward H L σ lam i hi).rnDeriv (H.refMeasure ⟨i + 1, hi⟩) y).toReal) ^
            (accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi))
          (H.refMeasure ⟨i + 1, hi⟩)) := rfl

/-- Equivalence characterization of `ValidRenormSchedule`. -/
@[simp, grind =]
theorem validRenormSchedule_iff {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) :
    ValidRenormSchedule H L σ lam ↔
      Integrable (fun x ↦ Real.exp (-(lam / σ ⟨0, NeZero.pos d⟩) * L x))
        (H.refMeasure ⟨0, NeZero.pos d⟩) ∧
      ∀ (i : ℕ) (hi : i + 1 < d),
        forwardPushforward H L σ lam i hi ≪ H.refMeasure ⟨i + 1, hi⟩ ∧
        Integrable (fun y ↦
          (((forwardPushforward H L σ lam i hi).rnDeriv (H.refMeasure ⟨i + 1, hi⟩) y).toReal) ^
            (accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi))
          (H.refMeasure ⟨i + 1, hi⟩) := Iff.rfl

/-- Every finite counting hierarchy satisfies `ValidRenormSchedule` for any loss function `L`,
weights `σ`, and multiplier `lam`. -/
theorem validRenormSchedule_of_fintype {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, Finite (H.space i)] [∀ i : Fin d, MeasurableSingletonClass (H.space i)]
    (href : ∀ i : Fin d, H.refMeasure i = Measure.count)
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) :
    ValidRenormSchedule H L σ lam := by
  refine ⟨by rw [href ⟨0, NeZero.pos d⟩]; exact Integrable.of_finite, fun i hi ↦ ?_⟩
  rw [href ⟨i + 1, hi⟩]
  exact ⟨(hasFiniteEntropy_count_of_fintype _).1, Integrable.of_finite⟩

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma forwardDist_prob_and_Z_pos {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hsched : ValidRenormSchedule H L σ lam) :
    ∀ (i : ℕ) (hi : i < d),
      IsProbabilityMeasure (forwardDist H L σ lam i hi) ∧ 0 < forwardZ H L σ lam i hi
  | 0, h0 => by
    rw [forwardDist_zero, forwardZ_zero]
    exact ⟨isProbabilityMeasure_tilted hsched.1, integral_exp_pos hsched.1⟩
  | i + 1, hi => by
    obtain ⟨hprob_i, _⟩ := forwardDist_prob_and_Z_pos H L hσ lam hsched i (Nat.lt_of_succ_lt hi)
    have hU_prob : IsProbabilityMeasure (forwardPushforward H L σ lam i hi) := by
      rw [forwardPushforward_def]
      exact isProbabilityMeasure_map_of_measurable _ (H.measurable_map i hi)
    have hr_pos : 0 < accumWeight σ i (Nat.lt_of_succ_lt hi) / accumWeight σ (i + 1) hi :=
      div_pos (accumWeight_pos hσ i (Nat.lt_of_succ_lt hi)) (accumWeight_pos hσ (i + 1) hi)
    obtain ⟨hU_ac, hU_int⟩ := hsched.2 i hi
    rw [forwardDist_succ, forwardZ_succ]
    exact ⟨isProbabilityMeasure_renormalizeMeasure _ _ hU_ac hr_pos hU_int,
      renormalizeZ_pos _ _ hU_ac hr_pos hU_int⟩

/-- Under `ValidRenormSchedule` and positive weights `σ`, each forward distribution
`forwardDist H L σ lam i hi` is a probability measure. -/
theorem isProbabilityMeasure_forwardDist {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hsched : ValidRenormSchedule H L σ lam) (i : ℕ) (hi : i < d) :
    IsProbabilityMeasure (forwardDist H L σ lam i hi) :=
  (forwardDist_prob_and_Z_pos H L hσ lam hsched i hi).1

/-- Under `ValidRenormSchedule` and positive weights `σ`, each forward partition function
`forwardZ H L σ lam i hi` is strictly positive. -/
theorem forwardZ_pos {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hsched : ValidRenormSchedule H L σ lam) (i : ℕ) (hi : i < d) :
    0 < forwardZ H L σ lam i hi :=
  (forwardDist_prob_and_Z_pos H L hσ lam hsched i hi).2

/-- Single backward disintegration step transporting a distribution `ν` at level `i + 1` back to
level `i` along the conditional kernel of `graphMeasure (H.map i hi) (forwardDist ...)`. -/
def backwardStep {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    (i : ℕ) (hi : i + 1 < d) (ν : Measure (H.space ⟨i + 1, hi⟩)) :
    Measure (H.space ⟨i, Nat.lt_of_succ_lt hi⟩) :=
  (ν ⊗ₘ (graphMeasure (H.map i hi)
    (forwardDist H L σ lam i (Nat.lt_of_succ_lt hi))).condKernel).snd

/-- Backward-disintegrated marginal distribution at level `k < d`, defined by downward induction
on `d - 1 - k` from the top-level forward distribution `P^{(d-1)}`. -/
def backwardFrom {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    (k : ℕ) (hk : k < d) : Measure (H.space ⟨k, hk⟩) :=
  if h : k + 1 < d then backwardStep H L σ lam k h (backwardFrom H L σ lam (k + 1) h)
  else forwardDist H L σ lam k hk
termination_by d - 1 - k

instance instIsFiniteMeasureBackwardFrom {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    (k : ℕ) (hk : k < d) : IsFiniteMeasure (backwardFrom H L σ lam k hk) := by
  rw [backwardFrom]; split_ifs with h
  · have := instIsFiniteMeasureBackwardFrom H L σ lam (k + 1) h; rw [backwardStep]; infer_instance
  · infer_instance
termination_by d - 1 - k

/-- Unfolding of `backwardFrom` for `k + 1 < d`. -/
theorem backwardFrom_of_lt {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) (k : ℕ) (hk : k + 1 < d) :
    backwardFrom H L σ lam k (Nat.lt_of_succ_lt hk) =
      backwardStep H L σ lam k hk (backwardFrom H L σ lam (k + 1) hk) := by
  rw [backwardFrom, dite_eq_left hk]

/-- Unfolding of `backwardStep`. -/
theorem backwardStep_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    (i : ℕ) (hi : i + 1 < d) (ν : Measure (H.space ⟨i + 1, hi⟩)) :
    backwardStep H L σ lam i hi ν =
      (ν ⊗ₘ (graphMeasure (H.map i hi)
        (forwardDist H L σ lam i (Nat.lt_of_succ_lt hi))).condKernel).snd := rfl

/-- Unfolding of `backwardFrom` when `¬ k + 1 < d`. -/
theorem backwardFrom_of_not_lt {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    (k : ℕ) (hk : k < d) (hnot : ¬ k + 1 < d) :
    backwardFrom H L σ lam k hk = forwardDist H L σ lam k hk := by
  rw [backwardFrom, dite_eq_right hnot]

/-- Unfolding of `backwardFrom` at the top level `d - 1`. -/
theorem backwardFrom_last {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) :
    backwardFrom H L σ lam (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one) =
      forwardDist H L σ lam (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one) :=
  backwardFrom_of_not_lt H L σ lam _ _ (by omega)

/-- The backward-disintegrated candidate solution `\tilde{P}^{[\lambda]}_X` on the base space
`H.space ⟨0, NeZero.pos d⟩`. -/
def backwardDisintegratedLaw {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) :
    Measure (H.space ⟨0, NeZero.pos d⟩) :=
  backwardFrom H L σ lam 0 (NeZero.pos d)

/-- Definitional unfolding of `backwardDisintegratedLaw`. -/
theorem backwardDisintegratedLaw_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) :
    backwardDisintegratedLaw H L σ lam = backwardFrom H L σ lam 0 (NeZero.pos d) := rfl

instance instIsFiniteMeasureBackwardDisintegratedLaw {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ) :
    IsFiniteMeasure (backwardDisintegratedLaw H L σ lam) :=
  instIsFiniteMeasureBackwardFrom H L σ lam 0 (NeZero.pos d)

private lemma backwardStep_ae_graph {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    (i : ℕ) (hi : i + 1 < d) {ν : Measure (H.space ⟨i + 1, hi⟩)}
    (hν_ac : ν ≪ forwardPushforward H L σ lam i hi) :
    let γ := graphMeasure (H.map i hi) (forwardDist H L σ lam i (Nat.lt_of_succ_lt hi))
    ν ⊗ₘ γ.condKernel ≪ γ ∧
      (fun p : H.space ⟨i + 1, hi⟩ × H.space ⟨i, Nat.lt_of_succ_lt hi⟩ ↦ H.map i hi p.2)
        =ᵐ[ν ⊗ₘ γ.condKernel] Prod.fst := by
  intro γ
  have hcomp_ac : ν ⊗ₘ γ.condKernel ≪ γ := by
    have h1 : ν ⊗ₘ γ.condKernel ≪ γ.fst ⊗ₘ γ.condKernel := by
      rw [fst_graphMeasure (H.measurable_map i hi)]
      exact Measure.AbsolutelyContinuous.compProd_left hν_ac γ.condKernel
    rwa [γ.disintegrate γ.condKernel] at h1
  refine ⟨hcomp_ac, hcomp_ac.ae_eq ?_⟩
  dsimp only [γ]; rw [Filter.EventuallyEq, graphMeasure_def]
  exact (ae_map_iff ((H.measurable_map i hi).prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun ((H.measurable_map i hi).comp measurable_snd) measurable_fst)).mpr
    (ae_of_all _ fun _ ↦ rfl)

private lemma backwardStep_map_eq {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    (i : ℕ) (hi : i + 1 < d) {ν : Measure (H.space ⟨i + 1, hi⟩)} [IsFiniteMeasure ν]
    (hν_ac : ν ≪ forwardPushforward H L σ lam i hi) :
    (backwardStep H L σ lam i hi ν).map (H.map i hi) = ν := by
  obtain ⟨_, hae⟩ := backwardStep_ae_graph H L σ lam i hi hν_ac
  rw [backwardStep, Measure.snd, Measure.map_map (H.measurable_map i hi) measurable_snd]
  change (_ ⊗ₘ _).map (fun p ↦ H.map i hi p.2) = ν
  rw [Measure.map_congr hae, ← Measure.fst, Measure.fst_compProd]

private lemma backwardStep_graphMeasure_eq {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) (σ : Fin d → ℝ) (lam : ℝ)
    (i : ℕ) (hi : i + 1 < d) {ν : Measure (H.space ⟨i + 1, hi⟩)}
    (hν_ac : ν ≪ forwardPushforward H L σ lam i hi) :
    graphMeasure (H.map i hi) (backwardStep H L σ lam i hi ν) =
      ν ⊗ₘ (graphMeasure (H.map i hi)
        (forwardDist H L σ lam i (Nat.lt_of_succ_lt hi))).condKernel := by
  obtain ⟨_, hae⟩ := backwardStep_ae_graph H L σ lam i hi hν_ac
  let γ := graphMeasure (H.map i hi) (forwardDist H L σ lam i (Nat.lt_of_succ_lt hi))
  have hae_pair : ((fun x ↦ (H.map i hi x, id x)) ∘ Prod.snd) =ᵐ[ν ⊗ₘ γ.condKernel] id := by
    filter_upwards [hae] with p hp; exact Prod.ext hp rfl
  rw [graphMeasure_def, backwardStep, Measure.snd]
  exact (Measure.map_map ((H.measurable_map i hi).prodMk measurable_id) measurable_snd).trans
    ((Measure.map_congr hae_pair).trans Measure.map_id)

private lemma backwardFrom_invariants {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hsched : ValidRenormSchedule H L σ lam) :
    ∀ (n k : ℕ) (hk : k < d), d - 1 - k = n →
      IsProbabilityMeasure (backwardFrom H L σ lam k hk) ∧
        backwardFrom H L σ lam k hk ≪ forwardDist H L σ lam k hk ∧
        forwardDist H L σ lam k hk ≪ backwardFrom H L σ lam k hk
  | 0, k, hk, hn => by
    have hnot : ¬ k + 1 < d := by omega
    rw [backwardFrom, dite_eq_right hnot]
    exact ⟨isProbabilityMeasure_forwardDist H L hσ lam hsched k hk,
      Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
  | n + 1, k, hk, hn => by
    have hlt : k + 1 < d := by omega
    rw [backwardFrom, dite_eq_left hlt]
    obtain ⟨hprob_next, hac1_next, hac2_next⟩ :=
      backwardFrom_invariants H L hσ lam hsched n (k + 1) hlt (by omega)
    have hU_prob : IsProbabilityMeasure (forwardPushforward H L σ lam k hlt) := by
      have := isProbabilityMeasure_forwardDist H L hσ lam hsched k (Nat.lt_of_succ_lt hlt)
      rw [forwardPushforward_def]
      exact isProbabilityMeasure_map_of_measurable _ (H.measurable_map k hlt)
    have hr_pos : 0 < accumWeight σ k (Nat.lt_of_succ_lt hlt) / accumWeight σ (k + 1) hlt :=
      div_pos (accumWeight_pos hσ k (Nat.lt_of_succ_lt hlt)) (accumWeight_pos hσ (k + 1) hlt)
    obtain ⟨hU_ac, hU_int⟩ := hsched.2 k hlt
    have hP_ac_U : forwardDist H L σ lam (k + 1) hlt ≪ forwardPushforward H L σ lam k hlt := by
      rw [forwardDist_succ]; exact renormalizeMeasure_ac_of_ac _ _ hU_ac hr_pos
    have hU_ac_P : forwardPushforward H L σ lam k hlt ≪ forwardDist H L σ lam (k + 1) hlt := by
      rw [forwardDist_succ]; exact ac_of_renormalizeMeasure_ac _ _ hU_ac hr_pos hU_int
    let γ := graphMeasure (H.map k hlt) (forwardDist H L σ lam k (Nat.lt_of_succ_lt hlt))
    have hcomp_prob : IsProbabilityMeasure (backwardFrom H L σ lam (k + 1) hlt ⊗ₘ γ.condKernel) :=
      inferInstance
    have hstep_prob : IsProbabilityMeasure
        (backwardStep H L σ lam k hlt (backwardFrom H L σ lam (k + 1) hlt)) := by
      rw [backwardStep]; infer_instance
    obtain ⟨hcomp_ac_γ, _⟩ := backwardStep_ae_graph H L σ lam k hlt (hac1_next.trans hP_ac_U)
    have hγ_ac_comp : γ ≪ backwardFrom H L σ lam (k + 1) hlt ⊗ₘ γ.condKernel := by
      conv_lhs => rw [← γ.disintegrate γ.condKernel, fst_graphMeasure (H.measurable_map k hlt)]
      exact Measure.AbsolutelyContinuous.compProd_left (hU_ac_P.trans hac2_next) γ.condKernel
    have hγ_snd : γ.snd = forwardDist H L σ lam k (Nat.lt_of_succ_lt hlt) :=
      snd_graphMeasure (H.measurable_map k hlt) _
    have h1 : (backwardFrom H L σ lam (k + 1) hlt ⊗ₘ γ.condKernel).snd ≪ γ.snd :=
      hcomp_ac_γ.map measurable_snd
    have h2 : γ.snd ≪ (backwardFrom H L σ lam (k + 1) hlt ⊗ₘ γ.condKernel).snd :=
      hγ_ac_comp.map measurable_snd
    rw [hγ_snd] at h1 h2
    exact ⟨hstep_prob, h1, h2⟩

/-- Under `ValidRenormSchedule` and positive weights `σ`, `backwardDisintegratedLaw H L σ lam`
is a probability measure on `H.space ⟨0, NeZero.pos d⟩`. -/
theorem isProbabilityMeasure_backwardDisintegratedLaw {d : ℕ} [NeZero d]
    (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hsched : ValidRenormSchedule H L σ lam) :
    IsProbabilityMeasure (backwardDisintegratedLaw H L σ lam) :=
  (backwardFrom_invariants H L hσ lam hsched (d - 1 - 0) 0 (NeZero.pos d) rfl).1

/-- Marginal consistency of `backwardDisintegratedLaw`: for every level `k < d`, pushing
`backwardDisintegratedLaw H L σ lam` forward through `T_0, ..., T_{k-1}` recovers
`backwardFrom H L σ lam k hk`. -/
theorem levelLaw_backwardDisintegratedLaw {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hsched : ValidRenormSchedule H L σ lam) :
    ∀ (k : ℕ) (hk : k < d),
      H.levelLaw (backwardDisintegratedLaw H L σ lam) k hk = backwardFrom H L σ lam k hk
  | 0, _ => rfl
  | k + 1, hk => by
    rw [HierarchicalSystem.levelLaw_succ,
      levelLaw_backwardDisintegratedLaw H L hσ lam hsched k (Nat.lt_of_succ_lt hk),
      backwardFrom_of_lt H L σ lam k hk]
    obtain ⟨_, hac1_next, _⟩ :=
      backwardFrom_invariants H L hσ lam hsched (d - 1 - (k + 1)) (k + 1) hk rfl
    have hU_prob : IsProbabilityMeasure (forwardPushforward H L σ lam k hk) := by
      have := isProbabilityMeasure_forwardDist H L hσ lam hsched k (Nat.lt_of_succ_lt hk)
      rw [forwardPushforward_def]
      exact isProbabilityMeasure_map_of_measurable _ (H.measurable_map k hk)
    have hr_pos : 0 < accumWeight σ k (Nat.lt_of_succ_lt hk) / accumWeight σ (k + 1) hk :=
      div_pos (accumWeight_pos hσ k (Nat.lt_of_succ_lt hk)) (accumWeight_pos hσ (k + 1) hk)
    obtain ⟨hU_ac, _⟩ := hsched.2 k hk
    have hν_ac_U : backwardFrom H L σ lam (k + 1) hk ≪ forwardPushforward H L σ lam k hk := by
      refine hac1_next.trans ?_
      rw [forwardDist_succ]; exact renormalizeMeasure_ac_of_ac _ _ hU_ac hr_pos
    exact backwardStep_map_eq H L σ lam k hk hν_ac_U

end RenormalizationGroupAlgorithm

/-! ### 4. Chain-rule corollaries, hierarchical Gibbs identity, and optimal multiplier -/

section HierarchicalMaxEntropy

/-- **Extended-real hierarchical KL chain rule**: telescoping representation of `hierKLDiv`
in terms of conditional KL divergences along the coarse-graining hierarchy. -/
theorem hierKLDiv_chain_rule {d : ℕ} [NeZero d] (H : HierarchicalSystem d) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 ≤ σ i)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (P Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hierKLDiv H σ P Q =
      (∑ j : Fin (d - 1),
        ENNReal.ofReal (accumWeight σ j.1 (by omega)) *
          condKLDivMap (H.map j.1 (by omega)) (H.levelLaw P j.1 _) (H.levelLaw Q j.1 _)) +
        ENNReal.ofReal (accumWeight σ (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one)) *
          InformationTheory.klDiv (H.levelLaw P (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one))
            (H.levelLaw Q (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one)) :=
  hierKLDiv_eq_sum_condKLDivMap H hσ P Q

/-- **Real-valued hierarchical KL chain rule**: telescoping representation of `hierKLDivReal`
when `hierKLDiv H σ P Q ≠ ⊤`. -/
theorem hierKLDivReal_chain_rule {d : ℕ} [NeZero d] (H : HierarchicalSystem d) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 < σ i)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    {P Q : Measure (H.space ⟨0, NeZero.pos d⟩)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hfin : hierKLDiv H σ P Q ≠ ⊤) :
    hierKLDivReal H σ P Q =
      (∑ j : Fin (d - 1),
        accumWeight σ j.1 (by omega) *
          condKLDivMapReal (H.map j.1 (by omega)) (H.levelLaw P j.1 _) (H.levelLaw Q j.1 _)) +
        accumWeight σ (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one) *
          klDivReal (H.levelLaw P (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one))
            (H.levelLaw Q (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one)) :=
  hierKLDivReal_eq_sum_condKLDivMap H hσ hfin

private lemma abel_sum_real : ∀ (k : ℕ) (σ : Fin (k + 1) → ℝ)
    (Hvals : Fin (k + 1) → ℝ) (Cvals : Fin k → ℝ),
    (∀ j : Fin k, Hvals j.castSucc = Hvals j.succ + Cvals j) →
    (∑ i : Fin (k + 1), σ i * Hvals i) =
      (∑ j : Fin k, accumWeight σ j.1 (by omega) * Cvals j) +
        accumWeight σ k (by omega) * Hvals (Fin.last k)
  | 0, _, _, _, _ => by simp [Fin.last]
  | k + 1, σ, Hvals, Cvals, hHC => by
    let σ' : Fin (k + 1) → ℝ := Fin.cons (σ 0 + σ 1) (fun m : Fin k ↦ σ m.succ.succ)
    have haccum : ∀ (m : ℕ) (hm : m < k + 1),
        accumWeight σ' m hm = accumWeight σ (m + 1) (by omega) := by
      intro m; induction m with
      | zero => intro _; rw [accumWeight_zero, accumWeight_succ, accumWeight_zero]; rfl
      | succ m ih =>
        intro hm
        rw [accumWeight_succ, ih (Nat.lt_of_succ_lt hm), accumWeight_succ (i := m + 1),
          accumWeight_succ,
          show (⟨m + 1, hm⟩ : Fin (k + 1)) = (⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin k).succ
            from rfl]
        simp only [σ', Fin.cons_succ]; rfl
    have ih := abel_sum_real k σ' (fun i ↦ Hvals i.succ) (fun j ↦ Cvals j.succ) fun j ↦ hHC j.succ
    rw [Fin.sum_univ_succ, ← Fin.castSucc_zero, hHC 0, mul_add]
    simp only [Fin.castSucc_zero]
    have h_eq : σ 0 * Hvals (0 : Fin (k + 1)).succ + σ 0 * Cvals 0 +
        ∑ i : Fin (k + 1), σ i.succ * Hvals i.succ =
        σ 0 * Cvals 0 + ∑ i : Fin (k + 1), σ' i * Hvals i.succ := by
      simp only [Fin.sum_univ_succ, σ', Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one,
        add_mul]
      change _ = σ 0 * Cvals 0 + ((σ 0 * Hvals 1 + σ 1 * Hvals 1) +
        ∑ m : Fin k, σ m.succ.succ * Hvals m.succ.succ)
      ring
    rw [h_eq, ih, Fin.sum_univ_succ (f := fun j : Fin (k + 1) ↦
      accumWeight σ j.1 (by omega) * Cvals j)]
    simp only [Fin.val_zero, accumWeight_zero, Fin.val_succ, haccum, Fin.mk_zero]
    rw [show (Fin.last k).succ = Fin.last (k + 1) from rfl]; ring

/-- **Discrete hierarchical entropy chain rule**: on a finite counting hierarchy, `hierEntropyReal`
decomposes into conditional Shannon entropies weighted by accumulated coefficients `accumWeight`.
-/
theorem hierEntropyReal_eq_sum_condEntropyCountReal {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Finite (H.space i)]
    [∀ i : Fin d, MeasurableSingletonClass (H.space i)]
    (href : ∀ i : Fin d, H.refMeasure i = Measure.count) (σ : Fin d → ℝ)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure P] :
    hierEntropyReal H σ P =
      (∑ j : Fin (d - 1),
        accumWeight σ j.1 (by omega) *
          condEntropyCountReal (H.map j.1 (by omega)) (H.levelLaw P j.1 _)) +
        accumWeight σ (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one) *
          entropyReal Measure.count
            (H.levelLaw P (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, (Nat.sub_add_cancel (NeZero.pos d)).symm⟩
  simp only [Nat.add_sub_cancel]; rw [hierEntropyReal_def]
  rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ by rw [href i]]
  refine abel_sum_real k σ (fun i ↦ entropyReal Measure.count (H.levelLaw P i.1 i.2))
    (fun j ↦ condEntropyCountReal (H.map j.1 (by omega)) (H.levelLaw P j.1 _)) fun j ↦ ?_
  have := instIsProbabilityMeasureLevelLaw H P j.1 j.castSucc.2
  simpa only [Fin.val_castSucc, Fin.val_succ, HierarchicalSystem.levelLaw_succ] using
    chain_rule_entropy_count (H.map j.1 (by omega)) (H.levelLaw P j.1 j.castSucc.2)

/-- **Continuous product-decimation hierarchical entropy chain rule**: when each coarse-graining
step splits `H.space ⟨j, _⟩ ≃ᵐ H.space ⟨j + 1, _⟩ × Fiber j` compatibly with product reference
measures and first-coordinate projections, `hierEntropyReal` decomposes into conditional
differential entropies weighted by accumulated coefficients `accumWeight`. -/
theorem hierEntropyReal_eq_sum_condEntropyProdReal {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    {Fiber : Fin (d - 1) → Type*} [∀ j, MeasurableSpace (Fiber j)]
    [∀ j, StandardBorelSpace (Fiber j)] [∀ j, Nonempty (Fiber j)]
    (mFiber : ∀ j, Measure (Fiber j)) [∀ j, SigmaFinite (mFiber j)]
    (e : ∀ j : Fin (d - 1), H.space ⟨j.1, by omega⟩ ≃ᵐ H.space ⟨j.1 + 1, by omega⟩ × Fiber j)
    (href : ∀ j : Fin (d - 1),
      (H.refMeasure ⟨j.1, by omega⟩).map (e j) =
        (H.refMeasure ⟨j.1 + 1, by omega⟩).prod (mFiber j))
    (hmap : ∀ (j : Fin (d - 1)) (x : H.space ⟨j.1, by omega⟩),
      (e j x).1 = H.map j.1 (by omega) x)
    (σ : Fin d → ℝ) (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure P]
    (hP : HasFiniteHierEntropy H P) :
    hierEntropyReal H σ P =
      (∑ j : Fin (d - 1),
        accumWeight σ j.1 (by omega) *
          condEntropyProdReal (mFiber j) ((H.levelLaw P j.1 (by omega)).map (e j))) +
        accumWeight σ (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one) *
          entropyReal (H.refMeasure ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩)
            (H.levelLaw P (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one)) := by
  have hstep : ∀ j : Fin (d - 1),
      entropyReal (H.refMeasure ⟨j.1, by omega⟩) (H.levelLaw P j.1 (by omega)) =
        entropyReal (H.refMeasure ⟨j.1 + 1, by omega⟩) (H.levelLaw P (j.1 + 1) (by omega)) +
          condEntropyProdReal (mFiber j) ((H.levelLaw P j.1 (by omega)).map (e j)) := fun j ↦ by
    let Pj := H.levelLaw P j.1 (by omega)
    have : IsProbabilityMeasure Pj := instIsProbabilityMeasureLevelLaw H P j.1 (by omega)
    have : IsProbabilityMeasure (Pj.map (e j)) :=
      isProbabilityMeasure_map_of_measurable Pj (e j).measurable
    have hfst : (Pj.map (e j)).fst = H.levelLaw P (j.1 + 1) (by omega) := by
      rw [Measure.fst, Measure.map_map measurable_fst (e j).measurable]
      exact Measure.map_congr (ae_of_all _ (hmap j))
    have hPj_fin : HasFiniteEntropy
        ((H.refMeasure ⟨j.1 + 1, by omega⟩).prod (mFiber j)) (Pj.map (e j)) := by
      rw [← href j, hasFiniteEntropy_map_measurableEmbedding (e j).measurableEmbedding]
      exact hP ⟨j.1, by omega⟩
    calc entropyReal (H.refMeasure ⟨j.1, _⟩) Pj
        = entropyReal ((H.refMeasure ⟨j.1, _⟩).map (e j)) (Pj.map (e j)) :=
          (entropyReal_map_measurableEmbedding (e j).measurableEmbedding).symm
      _ = entropyReal ((H.refMeasure ⟨j.1 + 1, by omega⟩).prod (mFiber j)) (Pj.map (e j)) := by
          rw [href j]
      _ = entropyReal (H.refMeasure ⟨j.1 + 1, _⟩) (H.levelLaw P (j.1 + 1) (by omega)) +
            condEntropyProdReal (mFiber j) (Pj.map (e j)) := by
          rw [chain_rule_entropy_prod _ _ _ hPj_fin (hfst ▸ hP ⟨j.1 + 1, by omega⟩), hfst]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, (Nat.sub_add_cancel (NeZero.pos d)).symm⟩
  rw [hierEntropyReal_def, abel_sum_real k σ
    (fun i ↦ entropyReal (H.refMeasure i) (H.levelLaw P i.1 i.2))
    (fun j ↦ condEntropyProdReal (mFiber ⟨j.1, by omega⟩)
      ((H.levelLaw P j.1 (by omega)).map (e ⟨j.1, by omega⟩)))
    (fun j ↦ hstep ⟨j.1, by omega⟩)]
  refine congrArg₂ (· + ·) ?_ rfl
  exact (Finset.sum_equiv (finCongr (show k = k + 1 - 1 by omega)) (by simp) (fun _ _ ↦ rfl)).symm

private lemma condKLDivMap_congr_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace α] [Nonempty α] (T : α → β) (P Q₁ Q₂ : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂] (h : Q₁ = Q₂) :
    condKLDivMap T P Q₁ = condKLDivMap T P Q₂ := by subst h; rfl

private lemma klDiv_congr_right {α : Type*} [MeasurableSpace α] (P Q₁ Q₂ : Measure α)
    (h : Q₁ = Q₂) : InformationTheory.klDiv P Q₁ = InformationTheory.klDiv P Q₂ := by subst h; rfl

private lemma condKernel_congr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] {ρ₁ ρ₂ : Measure (α × β)}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] (h : ρ₁ = ρ₂) :
    ρ₁.condKernel = ρ₂.condKernel := by subst h; rfl

private lemma condKLDivMap_backwardFrom_eq {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hsched : ValidRenormSchedule H L σ lam) (k : ℕ) (hk : k + 1 < d)
    (μ : Measure (H.space ⟨k, Nat.lt_of_succ_lt hk⟩)) [IsFiniteMeasure μ]
    (hμ_ac : μ.map (H.map k hk) ≪ backwardFrom H L σ lam (k + 1) hk) :
    condKLDivMap (H.map k hk) μ (backwardFrom H L σ lam k (Nat.lt_of_succ_lt hk)) =
      condKLDivMap (H.map k hk) μ (forwardDist H L σ lam k (Nat.lt_of_succ_lt hk)) := by
  obtain ⟨_, hac1_next, _⟩ :=
    backwardFrom_invariants H L hσ lam hsched (d - 1 - (k + 1)) (k + 1) hk rfl
  have hU_prob : IsProbabilityMeasure (forwardPushforward H L σ lam k hk) := by
    have := isProbabilityMeasure_forwardDist H L hσ lam hsched k (Nat.lt_of_succ_lt hk)
    rw [forwardPushforward_def]
    exact isProbabilityMeasure_map_of_measurable _ (H.measurable_map k hk)
  have hr_pos : 0 < accumWeight σ k (Nat.lt_of_succ_lt hk) / accumWeight σ (k + 1) hk :=
    div_pos (accumWeight_pos hσ k (Nat.lt_of_succ_lt hk)) (accumWeight_pos hσ (k + 1) hk)
  obtain ⟨hU_ac, _⟩ := hsched.2 k hk
  have hν_ac_U : backwardFrom H L σ lam (k + 1) hk ≪ forwardPushforward H L σ lam k hk :=
    hac1_next.trans (by rw [forwardDist_succ]; exact renormalizeMeasure_ac_of_ac _ _ hU_ac hr_pos)
  let γ := graphMeasure (H.map k hk) (forwardDist H L σ lam k (Nat.lt_of_succ_lt hk))
  have hgraph_eq : graphMeasure (H.map k hk) (backwardFrom H L σ lam k (Nat.lt_of_succ_lt hk)) =
      backwardFrom H L σ lam (k + 1) hk ⊗ₘ γ.condKernel := by
    rw [backwardFrom_of_lt H L σ lam k hk]
    exact backwardStep_graphMeasure_eq H L σ lam k hk hν_ac_U
  have hae_ck :
      (graphMeasure (H.map k hk)
        (backwardFrom H L σ lam k (Nat.lt_of_succ_lt hk))).condKernel =ᵐ[
          backwardFrom H L σ lam (k + 1) hk] γ.condKernel := by
    rw [condKernel_congr hgraph_eq]
    exact condKernel_compProd (backwardFrom H L σ lam (k + 1) hk) γ.condKernel
  rw [condKLDivMap_def, condKLDivMap_def, condKLDiv_def, condKLDiv_def,
    fst_graphMeasure (H.measurable_map k hk)]
  exact lintegral_congr_ae ((hμ_ac.ae_eq hae_ck).mono fun _ hy ↦ by dsimp only; rw [hy])

private lemma max_hier_induction {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hsched : ValidRenormSchedule H L σ lam)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure P]
    (hP : HasFiniteHierEntropy H P) (hLP : Integrable L P) :
    ∀ (k : ℕ) (hk : k < d),
      InformationTheory.klDiv (H.levelLaw P k hk) (forwardDist H L σ lam k hk) ≠ ⊤ ∧
      (∀ (j : ℕ) (hj : j < k),
        condKLDivMap (H.map j (by omega)) (H.levelLaw P j _)
          (backwardFrom H L σ lam j _) ≠ ⊤) ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ k),
          σ i * entropyReal (H.refMeasure i) (H.levelLaw P i.1 i.2)) -
        lam * ∫ x, L x ∂P =
        (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ k),
          accumWeight σ i.1 i.2 * Real.log (forwardZ H L σ lam i.1 i.2)) -
        accumWeight σ k hk * klDivReal (H.levelLaw P k hk) (forwardDist H L σ lam k hk) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin (d - 1) ↦ j.1 < k),
          accumWeight σ j.1 (by omega) *
            condKLDivMapReal (H.map j.1 (by omega)) (H.levelLaw P j.1 _)
              (backwardFrom H L σ lam j.1 _)
  | 0, h0 => by
    have hkl0 := klDiv_tilted_ne_top_of_hasFiniteEntropy (H.refMeasure ⟨0, h0⟩) P
      (lam / σ ⟨0, h0⟩) (hP ⟨0, h0⟩) hsched.1 hLP
    have hgibbs := gibbs_variational_real (H.refMeasure ⟨0, h0⟩) P
      (lam / σ ⟨0, h0⟩) (hP ⟨0, h0⟩) hsched.1 hLP
    have hfilt0 : Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ 0) = {⟨0, h0⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega
    have hfilt_empty : Finset.univ.filter (fun j : Fin (d - 1) ↦ j.1 < 0) = ∅ := by ext j; simp
    refine ⟨hkl0, fun j hj ↦ absurd hj (Nat.not_lt_zero j), ?_⟩
    rw [hfilt0, hfilt_empty, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty,
      sub_zero, accumWeight_zero, HierarchicalSystem.levelLaw_zero, forwardDist_zero, forwardZ_zero]
    have hσ0 : σ ⟨0, h0⟩ ≠ 0 := (hσ ⟨0, h0⟩).ne'
    have hmul := congrArg (fun t : ℝ ↦ σ ⟨0, h0⟩ * t) hgibbs
    have h_lhs : σ ⟨0, h0⟩ * (entropyReal (H.refMeasure ⟨0, h0⟩) P -
        (lam / σ ⟨0, h0⟩) * ∫ x, L x ∂P) =
        σ ⟨0, h0⟩ * entropyReal (H.refMeasure ⟨0, h0⟩) P - lam * ∫ x, L x ∂P := by
      field_simp [hσ0]
    linarith
  | k + 1, hk => by
    have hk_lt : k < d := Nat.lt_of_succ_lt hk
    obtain ⟨hkl_k, hcond_prev, heq_k⟩ := max_hier_induction H L hσ lam hsched P hP hLP k hk_lt
    have hPk_prob := instIsProbabilityMeasureLevelLaw H P k hk_lt
    have hFk_prob := isProbabilityMeasure_forwardDist H L hσ lam hsched k hk_lt
    have hchain := chain_rule_klDivMap (H.measurable_map k hk)
      (H.levelLaw P k hk_lt) (forwardDist H L σ lam k hk_lt)
    rw [← HierarchicalSystem.levelLaw_succ H P k hk, ← forwardPushforward_def H L σ lam k hk]
      at hchain
    have hkl_U_ne : InformationTheory.klDiv (H.levelLaw P (k + 1) hk)
        (forwardPushforward H L σ lam k hk) ≠ ⊤ := by
      rw [hchain] at hkl_k; exact (ENNReal.add_ne_top.mp hkl_k).1
    have hchain_real := chain_rule_klDivMapReal (H.measurable_map k hk)
      (P := H.levelLaw P k hk_lt) (Q := forwardDist H L σ lam k hk_lt) hkl_k
    rw [← HierarchicalSystem.levelLaw_succ H P k hk, ← forwardPushforward_def H L σ lam k hk]
      at hchain_real
    have hP_ac_U : H.levelLaw P (k + 1) hk ≪ forwardPushforward H L σ lam k hk :=
      (InformationTheory.klDiv_ne_top_iff.mp hkl_U_ne).1
    have hU_prob : IsProbabilityMeasure (forwardPushforward H L σ lam k hk) := by
      rw [forwardPushforward_def]
      exact isProbabilityMeasure_map_of_measurable _ (H.measurable_map k hk)
    have hP1_prob := instIsProbabilityMeasureLevelLaw H P (k + 1) hk
    obtain ⟨hU_ac_m, hU_int⟩ := hsched.2 k hk
    obtain ⟨_, _, hac2_next⟩ :=
      backwardFrom_invariants H L hσ lam hsched (d - 1 - (k + 1)) (k + 1) hk rfl
    have hr_pos : 0 < accumWeight σ k hk_lt / accumWeight σ (k + 1) hk :=
      div_pos (accumWeight_pos hσ k hk_lt) (accumWeight_pos hσ (k + 1) hk)
    have hU_ac_bw : forwardPushforward H L σ lam k hk ≪ backwardFrom H L σ lam (k + 1) hk :=
      (ac_of_renormalizeMeasure_ac _ _ hU_ac_m hr_pos hU_int).trans
        (by rw [← forwardDist_succ]; exact hac2_next)
    have hP1_ac_bw : (H.levelLaw P k hk_lt).map (H.map k hk) ≪
        backwardFrom H L σ lam (k + 1) hk := by
      rw [← HierarchicalSystem.levelLaw_succ H P k hk]; exact hP_ac_U.trans hU_ac_bw
    have hcond_eq := condKLDivMap_backwardFrom_eq H L hσ lam hsched k hk
      (H.levelLaw P k hk_lt) hP1_ac_bw
    have hcond_bw_ne : condKLDivMap (H.map k hk) (H.levelLaw P k hk_lt)
        (backwardFrom H L σ lam k hk_lt) ≠ ⊤ := by
      rw [hcond_eq]; rw [hchain] at hkl_k; exact (ENNReal.add_ne_top.mp hkl_k).2
    have hcond_real_eq : condKLDivMapReal (H.map k hk) (H.levelLaw P k hk_lt)
        (backwardFrom H L σ lam k hk_lt) =
        condKLDivMapReal (H.map k hk) (H.levelLaw P k hk_lt) (forwardDist H L σ lam k hk_lt) := by
      simp only [condKLDivMapReal_def, hcond_eq]
    let θ : ℝ := accumWeight σ k hk_lt / σ ⟨k + 1, hk⟩
    have hθ_pos : 0 < θ := div_pos (accumWeight_pos hσ k hk_lt) (hσ ⟨k + 1, hk⟩)
    have hσ_succ : σ ⟨k + 1, hk⟩ ≠ 0 := (hσ ⟨k + 1, hk⟩).ne'
    have hθ_ratio : θ / (1 + θ) = accumWeight σ k hk_lt / accumWeight σ (k + 1) hk := by
      simp only [θ, accumWeight_succ]; field_simp [hσ_succ]; ring
    have h1θ_eq : 1 + θ = accumWeight σ (k + 1) hk / σ ⟨k + 1, hk⟩ := by
      simp only [θ, accumWeight_succ]; field_simp [hσ_succ]; ring
    have hint_θ : Integrable (fun y ↦
        (((forwardPushforward H L σ lam k hk).rnDeriv (H.refMeasure ⟨k + 1, hk⟩) y).toReal) ^
          (θ / (1 + θ))) (H.refMeasure ⟨k + 1, hk⟩) := by
      simpa only [hθ_ratio] using hU_int
    have hlem4 := shannon_entropy_kl_sum_real (H.refMeasure ⟨k + 1, hk⟩)
      (forwardPushforward H L σ lam k hk) (H.levelLaw P (k + 1) hk)
      hU_ac_m hθ_pos.le hint_θ (hP ⟨k + 1, hk⟩) hkl_U_ne
    have hkl_succ_ne : InformationTheory.klDiv (H.levelLaw P (k + 1) hk)
        (forwardDist H L σ lam (k + 1) hk) ≠ ⊤ := by
      rw [forwardDist_succ, ← hθ_ratio]; exact hlem4.1
    refine ⟨hkl_succ_ne, fun j hj ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
      · exact hcond_prev j hj_lt
      · exact hcond_bw_ne
    · have hfilt_le : Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ k + 1) =
          insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hfilt_lt : Finset.univ.filter (fun j : Fin (d - 1) ↦ j.1 < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin (d - 1) ↦ j.1 < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt_le, hfilt_lt, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp)]
      have hlem4_eq : entropyReal (H.refMeasure ⟨k + 1, hk⟩) (H.levelLaw P (k + 1) hk) -
          θ * klDivReal (H.levelLaw P (k + 1) hk) (forwardPushforward H L σ lam k hk) =
          (1 + θ) * Real.log (forwardZ H L σ lam (k + 1) hk) -
            (1 + θ) * klDivReal (H.levelLaw P (k + 1) hk) (forwardDist H L σ lam (k + 1) hk) := by
        rw [forwardZ_succ, forwardDist_succ, ← hθ_ratio]; exact hlem4.2
      have hscaled := congrArg (fun t : ℝ ↦ σ ⟨k + 1, hk⟩ * t) hlem4_eq
      have h1 : σ ⟨k + 1, hk⟩ * (entropyReal (H.refMeasure ⟨k + 1, hk⟩) (H.levelLaw P (k + 1) hk) -
          θ * klDivReal (H.levelLaw P (k + 1) hk) (forwardPushforward H L σ lam k hk)) =
          σ ⟨k + 1, hk⟩ * entropyReal (H.refMeasure ⟨k + 1, hk⟩) (H.levelLaw P (k + 1) hk) -
            accumWeight σ k hk_lt *
              klDivReal (H.levelLaw P (k + 1) hk) (forwardPushforward H L σ lam k hk) := by
        simp only [θ]; field_simp [hσ_succ]
      have h2 : σ ⟨k + 1, hk⟩ * ((1 + θ) * Real.log (forwardZ H L σ lam (k + 1) hk) -
          (1 + θ) * klDivReal (H.levelLaw P (k + 1) hk) (forwardDist H L σ lam (k + 1) hk)) =
          accumWeight σ (k + 1) hk * Real.log (forwardZ H L σ lam (k + 1) hk) -
            accumWeight σ (k + 1) hk *
              klDivReal (H.levelLaw P (k + 1) hk) (forwardDist H L σ lam (k + 1) hk) := by
        rw [h1θ_eq]; field_simp [hσ_succ]
      rw [h1, h2] at hscaled
      have hchain_scaled :
          accumWeight σ k hk_lt * klDivReal (H.levelLaw P k hk_lt) (forwardDist H L σ lam k hk_lt) =
            accumWeight σ k hk_lt *
              klDivReal (H.levelLaw P (k + 1) hk) (forwardPushforward H L σ lam k hk) +
            accumWeight σ k hk_lt *
              condKLDivMapReal (H.map k hk) (H.levelLaw P k hk_lt)
                (backwardFrom H L σ lam k hk_lt) := by
        rw [← hcond_real_eq] at hchain_real; rw [hchain_real]; ring
      dsimp only at heq_k ⊢; linarith

private lemma neZero_refMeasure_zero {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure P]
    (hP : HasFiniteHierEntropy H P) :
    NeZero (H.refMeasure ⟨0, NeZero.pos d⟩) :=
  ⟨fun h0 ↦ one_ne_zero ((measure_univ (μ := P)).symm.trans ((hP ⟨0, NeZero.pos d⟩).1
    (by rw [h0]; rfl)))⟩

/-- Finiteness of `hierKLDiv H σ P (backwardDisintegratedLaw H L σ lam)` under
`ValidRenormSchedule` and `HasFiniteHierEntropy H P`. -/
theorem hierKLDiv_backwardDisintegratedLaw_ne_top {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hsched : ValidRenormSchedule H L σ lam)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure P]
    (hP : HasFiniteHierEntropy H P) (hLP : Integrable L P) :
    hierKLDiv H σ P (backwardDisintegratedLaw H L σ lam) ≠ ⊤ := by
  have : NeZero (H.refMeasure ⟨0, NeZero.pos d⟩) := neZero_refMeasure_zero H P hP
  let ν₀ := backwardDisintegratedLaw H L σ lam
  have hd_pos : 0 < d := NeZero.pos d
  obtain ⟨hkl_last, hcond_all, _⟩ :=
    max_hier_induction H L hσ lam hsched P hP hLP (d - 1) (Nat.sub_lt hd_pos zero_lt_one)
  rw [hierKLDiv_eq_sum_condKLDivMap H (fun i ↦ (hσ i).le) P ν₀]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun j _ ↦ ?_, ?_⟩
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [condKLDivMap_congr_right _ _ _ _
      (levelLaw_backwardDisintegratedLaw H L hσ lam hsched j.1 _)]
    exact hcond_all j.1 (by omega)
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [klDiv_congr_right _ _ _
      (levelLaw_backwardDisintegratedLaw H L hσ lam hsched (d - 1)
        (Nat.sub_lt hd_pos zero_lt_one)), backwardFrom_last H L σ lam]
    exact hkl_last

/-- **Hierarchical Gibbs variational identity**: for positive weights `σ`, a valid
renormalization schedule `ValidRenormSchedule H L σ lam`, finite hierarchical entropy `hP`, and
`P`-integrable loss `L`, `hierKLDiv H σ P (backwardDisintegratedLaw H L σ lam)` is finite and
`H_{(σ, T)}(P) - λ E_P[L] = ∑_{i=0}^{d-1} \bar{σ}_i log Z_i - D_{(σ, T)}(P ‖ \tilde{P}^{[λ]}_X)`.
-/
theorem max_hierarchical_shannon_entropy {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hsched : ValidRenormSchedule H L σ lam)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure P]
    (hP : HasFiniteHierEntropy H P) (hLP : Integrable L P) :
    hierKLDiv H σ P (backwardDisintegratedLaw H L σ lam) ≠ ⊤ ∧
      hierEntropyReal H σ P - lam * ∫ x, L x ∂P =
        (∑ i : Fin d, accumWeight σ i.1 i.2 * Real.log (forwardZ H L σ lam i.1 i.2)) -
          hierKLDivReal H σ P (backwardDisintegratedLaw H L σ lam) := by
  have : NeZero (H.refMeasure ⟨0, NeZero.pos d⟩) := neZero_refMeasure_zero H P hP
  let ν₀ := backwardDisintegratedLaw H L σ lam
  have hfin : hierKLDiv H σ P ν₀ ≠ ⊤ :=
    hierKLDiv_backwardDisintegratedLaw_ne_top H L hσ lam hsched P hP hLP
  refine ⟨hfin, ?_⟩
  have hd_pos : 0 < d := NeZero.pos d
  obtain ⟨_, _, heq_last⟩ :=
    max_hier_induction H L hσ lam hsched P hP hLP (d - 1) (Nat.sub_lt hd_pos zero_lt_one)
  have hfilt_all : Finset.univ.filter (fun i : Fin d ↦ i.1 ≤ d - 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hfilt_j : Finset.univ.filter (fun j : Fin (d - 1) ↦ j.1 < d - 1) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [hfilt_all, hfilt_j, ← hierEntropyReal_def H σ P] at heq_last
  have hkl_real := hierKLDivReal_eq_sum_condKLDivMap H hσ (P := P) (Q := ν₀) hfin
  have h_sum_cond : (∑ j : Fin (d - 1), accumWeight σ j.1 (by omega) *
      condKLDivMapReal (H.map j.1 (by omega)) (H.levelLaw P j.1 _) (H.levelLaw ν₀ j.1 _)) =
      ∑ j : Fin (d - 1), accumWeight σ j.1 (by omega) *
        condKLDivMapReal (H.map j.1 (by omega)) (H.levelLaw P j.1 _)
          (backwardFrom H L σ lam j.1 _) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [condKLDivMapReal_def, condKLDivMapReal_def, condKLDivMap_congr_right _ _ _ _
        (levelLaw_backwardDisintegratedLaw H L hσ lam hsched j.1 _)]
  have h_last_kl : klDivReal (H.levelLaw P (d - 1) (Nat.sub_lt hd_pos zero_lt_one))
      (H.levelLaw ν₀ (d - 1) (Nat.sub_lt hd_pos zero_lt_one)) =
      klDivReal (H.levelLaw P (d - 1) (Nat.sub_lt hd_pos zero_lt_one))
        (forwardDist H L σ lam (d - 1) (Nat.sub_lt hd_pos zero_lt_one)) := by
    rw [klDivReal_def, klDivReal_def, klDiv_congr_right _ _ _
      (levelLaw_backwardDisintegratedLaw H L hσ lam hsched (d - 1)
        (Nat.sub_lt hd_pos zero_lt_one)), backwardFrom_last H L σ lam]
  rw [h_sum_cond, h_last_kl] at hkl_real; linarith

/-- Counterexample for `d = 1` on `Bool` refuting the unweighted log-partition identity
`H_{(σ, T)}(P) - λ E_P[L] = ∑_{i=0}^{d-1} log Z_i - D_{(σ, T)}(P ‖ \tilde{P}^{[λ]}_X)`:
for `σ_0 = 2`, `L = 0`, `λ = 0`, and uniform `P` on `Bool`, the left-hand side is `2 log 2`
while the right-hand side is `log 2`. -/
theorem exists_bool_max_hier_entropy_paper_false :
    ∃ (H : HierarchicalSystem.{0} 1)
      (_ : ∀ i : Fin 1, StandardBorelSpace (H.space i))
      (_ : ∀ i : Fin 1, Nonempty (H.space i))
      (σ : Fin 1 → ℝ) (L : H.space ⟨0, zero_lt_one⟩ → ℝ)
      (lam : ℝ) (P : Measure (H.space ⟨0, zero_lt_one⟩)),
      (∀ i, 0 < σ i) ∧ IsProbabilityMeasure P ∧ ValidRenormSchedule H L σ lam ∧
      HasFiniteHierEntropy H P ∧ Integrable L P ∧
      hierEntropyReal H σ P - lam * ∫ x, L x ∂P ≠
        (∑ i : Fin 1, Real.log (forwardZ H L σ lam i.1 i.2)) -
          hierKLDivReal H σ P (backwardDisintegratedLaw H L σ lam) := by
  let H : HierarchicalSystem.{0} 1 := {
    space := fun _ ↦ Bool
    instMeasurableSpace := fun _ ↦ inferInstanceAs (MeasurableSpace Bool)
    refMeasure := fun _ ↦ (Measure.count : Measure Bool)
    instSigmaFinite := fun _ ↦ inferInstanceAs (SigmaFinite (Measure.count : Measure Bool))
    map := fun _ hi ↦ absurd hi (by omega)
    measurable_map := fun _ hi ↦ absurd hi (by omega)
  }
  have hsb : ∀ i : Fin 1, StandardBorelSpace (H.space i) :=
    fun _ ↦ inferInstanceAs (StandardBorelSpace Bool)
  have hne : ∀ i : Fin 1, Nonempty (H.space i) := fun _ ↦ inferInstanceAs (Nonempty Bool)
  let σ : Fin 1 → ℝ := fun _ ↦ 2
  let L : H.space ⟨0, zero_lt_one⟩ → ℝ := fun _ ↦ 0
  let P : Measure (H.space ⟨0, zero_lt_one⟩) := (PMF.uniformFintype Bool).toMeasure
  refine ⟨H, hsb, hne, σ, L, 0, P, fun _ ↦ by norm_num, PMF.toMeasure.isProbabilityMeasure _,
    validRenormSchedule_of_fintype H (fun _ ↦ rfl) L σ 0,
    fun i ↦ by fin_cases i; exact hasFiniteEntropy_count_of_fintype P, Integrable.of_finite, ?_⟩
  have hP_ent : entropyReal Measure.count P = Real.log 2 := by
    change entropyReal Measure.count (PMF.uniformFintype Bool).toMeasure = Real.log 2
    rw [entropyReal_count_eq_shannonEntropyReal, InformationTheory.shannonEntropyReal_toMeasure,
      (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]; norm_num
  have hZ0 : forwardZ H L σ 0 0 zero_lt_one = 2 := by
    rw [forwardZ_zero, integral_fintype (μ := Measure.count) Integrable.of_finite]
    change ∑ x : Bool, (Measure.count : Measure Bool).real {x} • Real.exp (-(0 / 2) * 0) = 2
    simp [Measure.real]
  have hbw_eq : backwardDisintegratedLaw H L σ 0 = P := by
    rw [backwardDisintegratedLaw_def]
    change backwardFrom H L σ 0 (1 - 1) (Nat.sub_lt zero_lt_one zero_lt_one) = P
    rw [backwardFrom_last]
    change (Measure.count : Measure Bool).tilted (fun _ : Bool ↦ -(0 / (2 : ℝ)) * 0) =
      (PMF.uniformFintype Bool).toMeasure
    refine measure_eq_of_real_singleton fun x ↦ ?_
    have h1 := tilted_count_real_singleton (fun _ : Bool ↦ -(0 / (2 : ℝ)) * 0) x
    have h2 : (PMF.uniformFintype Bool).toMeasure.real {x} = 1 / 2 := by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        PMF.uniformFintype_apply]; simp [ENNReal.toReal_inv]
    simp only [zero_div, neg_zero, zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h1 ⊢
    rw [h1, h2]
  rw [hierEntropyReal_def, Fin.sum_univ_one, Fin.sum_univ_one, hbw_eq, hierKLDivReal_self H σ P]
  simp only [Fin.val_zero, zero_mul, sub_zero, HierarchicalSystem.levelLaw_zero]
  change σ 0 * entropyReal Measure.count P ≠ Real.log (forwardZ H L σ 0 0 zero_lt_one)
  rw [hP_ent, hZ0]; simp only [σ]
  intro h_eq; exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' (by linarith)

/-- **Hierarchical variational upper bound**: for every feasible probability measure `P`,
`H_{(σ, T)}(P) - λ E_P[L] ≤ ∑_{i=0}^{d-1} \bar{σ}_i log Z_i`. -/
theorem hierEntropyReal_sub_expect_le {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hsched : ValidRenormSchedule H L σ lam)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure P]
    (hP : HasFiniteHierEntropy H P) (hLP : Integrable L P) :
    hierEntropyReal H σ P - lam * ∫ x, L x ∂P ≤
      ∑ i : Fin d, accumWeight σ i.1 i.2 * Real.log (forwardZ H L σ lam i.1 i.2) := by
  have heq := (max_hierarchical_shannon_entropy H L hσ lam hsched P hP hLP).2
  linarith [hierKLDivReal_nonneg H σ P (backwardDisintegratedLaw H L σ lam)]

/-- **Uniqueness of the hierarchical maximum-entropy distribution**: equality
`H_{(σ, T)}(P) - λ E_P[L] = ∑_{i=0}^{d-1} \bar{σ}_i log Z_i` holds if and only if
`P = \tilde{P}^{[λ]}_X`. -/
theorem hierEntropyReal_sub_expect_eq_iff {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hsched : ValidRenormSchedule H L σ lam)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure P]
    (hP : HasFiniteHierEntropy H P) (hLP : Integrable L P) :
    hierEntropyReal H σ P - lam * ∫ x, L x ∂P =
        ∑ i : Fin d, accumWeight σ i.1 i.2 * Real.log (forwardZ H L σ lam i.1 i.2) ↔
      P = backwardDisintegratedLaw H L σ lam := by
  have : NeZero (H.refMeasure ⟨0, NeZero.pos d⟩) := neZero_refMeasure_zero H P hP
  obtain ⟨hfin, heq⟩ := max_hierarchical_shannon_entropy H L hσ lam hsched P hP hLP
  rw [heq, sub_eq_self, hierKLDivReal_eq_zero_iff H hσ hfin]

/-- **Global optimality on the feasible set**: when `backwardDisintegratedLaw H L σ lam` has
finite hierarchical entropy and integrable loss `L`, it maximizes
`P ↦ H_{(σ, T)}(P) - λ E_P[L]` over all feasible probability measures. -/
theorem isMaxOn_hierEntropyReal_sub_expect {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) (lam : ℝ)
    (hsched : ValidRenormSchedule H L σ lam)
    (hbw_fin : HasFiniteHierEntropy H (backwardDisintegratedLaw H L σ lam))
    (hbw_int : Integrable L (backwardDisintegratedLaw H L σ lam)) :
    IsMaxOn (fun P ↦ hierEntropyReal H σ P - lam * ∫ x, L x ∂P)
      {P | IsProbabilityMeasure P ∧ HasFiniteHierEntropy H P ∧ Integrable L P}
      (backwardDisintegratedLaw H L σ lam) := by
  intro P ⟨_, hP_fin, hP_int⟩
  have : IsProbabilityMeasure (backwardDisintegratedLaw H L σ lam) :=
    isProbabilityMeasure_backwardDisintegratedLaw H L hσ lam hsched
  have hbw_val := (hierEntropyReal_sub_expect_eq_iff H L hσ lam hsched
    (backwardDisintegratedLaw H L σ lam) hbw_fin hbw_int).mpr rfl
  exact (hierEntropyReal_sub_expect_le H L hσ lam hsched P hP_fin hP_int).trans_eq hbw_val.symm

/-- **Envelope-theorem vanishing of optimizer variation**: if `ValidRenormSchedule`,
`HasFiniteHierEntropy`, and `Integrable L` hold for `backwardDisintegratedLaw H L σ lam` in a
neighborhood of `lamStar`, and both `λ ↦ H_{(σ, T)}(\tilde{P}^{[λ]}_X)` and
`λ ↦ ∫ L d\tilde{P}^{[λ]}_X` are differentiable at `lamStar`, then
`λ ↦ H_{(σ, T)}(\tilde{P}^{[λ]}_X) - lamStar * ∫ L d\tilde{P}^{[λ]}_X` has zero derivative at
`lamStar`. -/
theorem optimal_lambda_envelope_deriv {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i)
    {lamStar : ℝ}
    (hsched : ∀ᶠ lam in 𝓝 lamStar, ValidRenormSchedule H L σ lam)
    (hfin : ∀ᶠ lam in 𝓝 lamStar, HasFiniteHierEntropy H (backwardDisintegratedLaw H L σ lam))
    (hint : ∀ᶠ lam in 𝓝 lamStar, Integrable L (backwardDisintegratedLaw H L σ lam))
    (hdiff_ent : DifferentiableAt ℝ
      (fun lam ↦ hierEntropyReal H σ (backwardDisintegratedLaw H L σ lam)) lamStar)
    (hdiff_exp : DifferentiableAt ℝ
      (fun lam ↦ ∫ x, L x ∂(backwardDisintegratedLaw H L σ lam)) lamStar) :
    HasDerivAt
      (fun lam ↦ hierEntropyReal H σ (backwardDisintegratedLaw H L σ lam) -
        lamStar * ∫ x, L x ∂(backwardDisintegratedLaw H L σ lam))
      0 lamStar := by
  let hEnt : ℝ → ℝ := fun lam ↦ hierEntropyReal H σ (backwardDisintegratedLaw H L σ lam)
  let eLoss : ℝ → ℝ := fun lam ↦ ∫ x, L x ∂(backwardDisintegratedLaw H L σ lam)
  let g : ℝ → ℝ := fun lam ↦ hEnt lam - lamStar * eLoss lam
  have hsched_star : ValidRenormSchedule H L σ lamStar := hsched.self_of_nhds
  have : IsProbabilityMeasure (backwardDisintegratedLaw H L σ lamStar) :=
    isProbabilityMeasure_backwardDisintegratedLaw H L hσ lamStar hsched_star
  have hval_star := (hierEntropyReal_sub_expect_eq_iff H L hσ lamStar hsched_star
    (backwardDisintegratedLaw H L σ lamStar) hfin.self_of_nhds hint.self_of_nhds).mpr rfl
  have hg_max : IsLocalMax g lamStar := by
    filter_upwards [hsched, hfin, hint] with lam hsched_lam hfin_lam hint_lam
    have : IsProbabilityMeasure (backwardDisintegratedLaw H L σ lam) :=
      isProbabilityMeasure_backwardDisintegratedLaw H L hσ lam hsched_lam
    exact (hierEntropyReal_sub_expect_le H L hσ lamStar hsched_star
      (backwardDisintegratedLaw H L σ lam) hfin_lam hint_lam).trans_eq hval_star.symm
  have hg_deriv : HasDerivAt g (deriv hEnt lamStar - lamStar * deriv eLoss lamStar) lamStar :=
    hdiff_ent.hasDerivAt.sub (hdiff_exp.hasDerivAt.const_mul lamStar)
  rwa [hg_max.hasDerivAt_eq_zero hg_deriv] at hg_deriv

/-- **Stationarity condition for the optimal Lagrange multiplier**: if `ValidRenormSchedule`,
`HasFiniteHierEntropy`, and `Integrable L` hold for `backwardDisintegratedLaw H L σ lam` in a
neighborhood of `lamStar`, `∫ L d\tilde{P}^{[λ*]}_X = μ`, and both
`λ ↦ H_{(σ, T)}(\tilde{P}^{[λ]}_X)` and `λ ↦ ∫ L d\tilde{P}^{[λ]}_X` are differentiable at
`lamStar`, then `Φ(λ) = ∑_{i=0}^{d-1} \bar{σ}_i log Z_i(λ)` has derivative `-μ` at `lamStar`. -/
theorem optimal_lambda_deriv_cond {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i)
    {lamStar μ : ℝ}
    (hsched : ∀ᶠ lam in 𝓝 lamStar, ValidRenormSchedule H L σ lam)
    (hfin : ∀ᶠ lam in 𝓝 lamStar, HasFiniteHierEntropy H (backwardDisintegratedLaw H L σ lam))
    (hint : ∀ᶠ lam in 𝓝 lamStar, Integrable L (backwardDisintegratedLaw H L σ lam))
    (hmean : ∫ x, L x ∂(backwardDisintegratedLaw H L σ lamStar) = μ)
    (hdiff_ent : DifferentiableAt ℝ
      (fun lam ↦ hierEntropyReal H σ (backwardDisintegratedLaw H L σ lam)) lamStar)
    (hdiff_exp : DifferentiableAt ℝ
      (fun lam ↦ ∫ x, L x ∂(backwardDisintegratedLaw H L σ lam)) lamStar) :
    HasDerivAt
      (fun lam ↦ ∑ i : Fin d, accumWeight σ i.1 i.2 * Real.log (forwardZ H L σ lam i.1 i.2))
      (-μ) lamStar := by
  let hEnt : ℝ → ℝ := fun lam ↦ hierEntropyReal H σ (backwardDisintegratedLaw H L σ lam)
  let eLoss : ℝ → ℝ := fun lam ↦ ∫ x, L x ∂(backwardDisintegratedLaw H L σ lam)
  have henv := optimal_lambda_envelope_deriv H L hσ hsched hfin hint hdiff_ent hdiff_exp
  have hg_zero : deriv hEnt lamStar - lamStar * deriv eLoss lamStar = 0 :=
    (hdiff_ent.hasDerivAt.sub (hdiff_exp.hasDerivAt.const_mul lamStar)).unique henv
  have hphi_deriv : HasDerivAt (fun lam ↦ hEnt lam - lam * eLoss lam) (-μ) lamStar := by
    refine (hdiff_ent.hasDerivAt.sub ((hasDerivAt_id lamStar).mul hdiff_exp.hasDerivAt)).congr_deriv
      ?_
    dsimp only [id_eq, hEnt, eLoss] at hg_zero hmean ⊢; linarith
  refine hphi_deriv.congr_of_eventuallyEq ?_
  filter_upwards [hsched, hfin, hint] with lam hsched_lam hfin_lam hint_lam
  have : IsProbabilityMeasure (backwardDisintegratedLaw H L σ lam) :=
    isProbabilityMeasure_backwardDisintegratedLaw H L hσ lam hsched_lam
  exact ((hierEntropyReal_sub_expect_eq_iff H L hσ lam hsched_lam
    (backwardDisintegratedLaw H L σ lam) hfin_lam hint_lam).mpr rfl).symm

/-- Derivative form of the stationarity condition for the optimal Lagrange multiplier `lamStar`. -/
theorem optimal_lambda_deriv_eq {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    [NeZero (H.refMeasure ⟨0, NeZero.pos d⟩)]
    (L : H.space ⟨0, NeZero.pos d⟩ → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) {lamStar μ : ℝ}
    (hsched : ∀ᶠ lam in 𝓝 lamStar, ValidRenormSchedule H L σ lam)
    (hfin : ∀ᶠ lam in 𝓝 lamStar, HasFiniteHierEntropy H (backwardDisintegratedLaw H L σ lam))
    (hint : ∀ᶠ lam in 𝓝 lamStar, Integrable L (backwardDisintegratedLaw H L σ lam))
    (hmean : ∫ x, L x ∂(backwardDisintegratedLaw H L σ lamStar) = μ)
    (hdiff_ent : DifferentiableAt ℝ
      (fun lam ↦ hierEntropyReal H σ (backwardDisintegratedLaw H L σ lam)) lamStar)
    (hdiff_exp : DifferentiableAt ℝ
      (fun lam ↦ ∫ x, L x ∂(backwardDisintegratedLaw H L σ lam)) lamStar) :
    deriv (fun lam ↦ ∑ i : Fin d, accumWeight σ i.1 i.2 * Real.log (forwardZ H L σ lam i.1 i.2))
      lamStar = -μ :=
  (optimal_lambda_deriv_cond H L hσ hsched hfin hint hmean hdiff_ent hdiff_exp).deriv

end HierarchicalMaxEntropy

end Papers.arxiv_2509_01424

end

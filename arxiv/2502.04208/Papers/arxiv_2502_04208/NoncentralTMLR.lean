module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Grünwald, Wouter M. Koolen,
   "Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient",
   arXiv:2502.04208, https://arxiv.org/abs/2502.04208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.StochasticOrder
public import Papers.arxiv_2502_04208.NoncentralTRadial

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kruskal's Monotone Likelihood Ratio Theorem for Noncentral Student-`t`

This module proves Kruskal's (1954) strict monotone likelihood ratio theorem for the family of
noncentral Student-`t` distributions and deduces likelihood-ratio dominance and first-order
stochastic dominance under standard Lean axioms.

Differentiating the exponential-radial moment
`noncentralTRadialMoment ν θ = ∫ r in Set.Ioi 0, r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r)` under the
integral sign, integrating by parts on `(0, ∞)` to obtain the three-term recurrence
`(ν + 1) * M_ν(θ) + θ * M_{ν + 1}(θ) = M_{ν + 2}(θ)`, and symmetrizing the product double integral
on `(0, ∞) × (0, ∞)` yields strict monotonicity of `θ ↦ θ * (M_{ν + 1}(θ) / M_ν(θ))`. Combining
this with the polar density factorization from `Papers.«arxiv-2502.04208».NoncentralTRadial` gives
strict monotonicity of `t ↦ noncentralTPDFReal ν lamPlus t / noncentralTPDFReal ν lam₀ t` whenever
`lam₀ < lamPlus`, implying `ProbabilityTheory.IsLikelihoodRatioDominated` and
`ProbabilityTheory.IsStochasticallyDominated` for `TauCeti.Probability.noncentralTMeasure`.

## Main declarations

* `Papers.«arxiv-2502.04208».hasDerivAt_noncentralTRadialMoment`,
  `Papers.«arxiv-2502.04208».noncentralTRadialMoment_recurrence_of_gt_neg_one`,
  `Papers.«arxiv-2502.04208».noncentralTRadialMoment_recurrence`,
  `Papers.«arxiv-2502.04208».noncentralTRadialMoment_add_two_mul_lt`,
  `Papers.«arxiv-2502.04208».strictMono_mul_noncentralTRadialMoment_succ_div`
* `Papers.«arxiv-2502.04208».hasDerivAt_log_noncentralTRadialMoment_sub`,
  `Papers.«arxiv-2502.04208».strictMono_log_noncentralTRadialMoment_sub`,
  `Papers.«arxiv-2502.04208».monotone_log_noncentralTRadialMoment_sub`
* `Papers.«arxiv-2502.04208».strictMono_noncentralTPDFReal_div`,
  `Papers.«arxiv-2502.04208».monotone_noncentralTPDFReal_div`,
  `Papers.«arxiv-2502.04208».isLikelihoodRatioDominated_noncentralTPDFReal`,
  `Papers.«arxiv-2502.04208».isLikelihoodRatioDominated_noncentralTPDFReal_iff`,
  `Papers.«arxiv-2502.04208».isStochasticallyDominated_noncentralTMeasure`,
  `Papers.«arxiv-2502.04208».noncentralTMLR_cauchy_sanity_check`

## Source correspondence

* `\label{ex:t2}` and `\label{eq:t-test}` (Kruskal's 1954 monotone likelihood ratio property and
  stochastic dominance for noncentral Student-`t` laws):
  `strictMono_noncentralTPDFReal_div`, `monotone_noncentralTPDFReal_div`,
  `isLikelihoodRatioDominated_noncentralTPDFReal`,
  `isLikelihoodRatioDominated_noncentralTPDFReal_iff`,
  `isStochasticallyDominated_noncentralTMeasure`.
* Radial-moment derivative and integration-by-parts recurrence:
  `hasDerivAt_noncentralTRadialMoment`, `noncentralTRadialMoment_recurrence_of_gt_neg_one`,
  `noncentralTRadialMoment_recurrence`, `noncentralTRadialMoment_add_two_mul_lt`,
  `strictMono_mul_noncentralTRadialMoment_succ_div`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_04208

/-! ### Kruskal's (1954) Monotone Likelihood Ratio Theorem -/

/-- Differentiation under the integral sign: `(d/dθ) M_ν(θ) = M_{ν + 1}(θ)` for `0 < ν`. -/
theorem hasDerivAt_noncentralTRadialMoment {ν : ℝ} (hν : 0 < ν) (θ : ℝ) :
    HasDerivAt (noncentralTRadialMoment ν) (noncentralTRadialMoment (ν + 1) θ) θ :=
  hasDerivAt_noncentralTRadialMoment_of_gt_neg_one (by linarith) θ

/-- Integration-by-parts three-term recurrence
`(ν + 1) * M_ν(θ) + θ * M_{ν + 1}(θ) = M_{ν + 2}(θ)` valid for all `ν > -1` and `θ : ℝ`. -/
theorem noncentralTRadialMoment_recurrence_of_gt_neg_one {ν : ℝ} (hν : -1 < ν) (θ : ℝ) :
    (ν + 1) * noncentralTRadialMoment ν θ + θ * noncentralTRadialMoment (ν + 1) θ =
      noncentralTRadialMoment (ν + 2) θ := by
  have hν1 : 0 < ν + 1 := by linarith
  let F : ℝ → ℝ := fun r ↦ r ^ (ν + 1) * Real.exp (-r ^ 2 / 2 + θ * r)
  let F' : ℝ → ℝ := fun r ↦
    (ν + 1) * (r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r)) +
      θ * (r ^ (ν + 1) * Real.exp (-r ^ 2 / 2 + θ * r)) -
      r ^ (ν + 2) * Real.exp (-r ^ 2 / 2 + θ * r)
  have hF_cont : Continuous F :=
    (Real.continuous_rpow_const hν1.le).mul (by fun_prop)
  have hF0 : F 0 = 0 := by
    simp [F, Real.zero_rpow hν1.ne']
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (F' r) r := by
    intro r hr
    rw [mem_Ioi] at hr
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (ν + 1)) ((ν + 1) * r ^ ν) r := by
      simpa using hasDerivAt_rpow_const (p := ν + 1) (Or.inl hr.ne')
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2 + θ * x))
        ((-r + θ) * Real.exp (-r ^ 2 / 2 + θ * r)) r := by
      have hpoly : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2 + θ * x) (-r + θ) r := by
        have hq : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-r) r := by
          convert ((hasDerivAt_pow 2 r).neg).div_const 2 using 1
          ring
        have hl : HasDerivAt (fun x : ℝ ↦ θ * x) θ r := by
          simpa using (hasDerivAt_id r).const_mul θ
        exact hq.add hl
      simpa [mul_comm] using hpoly.exp
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp [F']
    have hr_add : r ^ (ν + 1) * r = r ^ (ν + 2) :=
      (Real.rpow_add_one hr.ne' (ν + 1)).symm.trans (by ring_nf)
    calc
      (ν + 1) * r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r) +
          r ^ (ν + 1) * ((-r + θ) * Real.exp (-r ^ 2 / 2 + θ * r)) =
          (ν + 1) * (r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r)) +
            θ * (r ^ (ν + 1) * Real.exp (-r ^ 2 / 2 + θ * r)) -
            (r ^ (ν + 1) * r) * Real.exp (-r ^ 2 / 2 + θ * r) := by
        ring
      _ = (ν + 1) * (r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r)) +
            θ * (r ^ (ν + 1) * Real.exp (-r ^ 2 / 2 + θ * r)) -
            r ^ (ν + 2) * Real.exp (-r ^ 2 / 2 + θ * r) := by
        rw [hr_add]
  have hint0 := integrableOn_noncentralTRadialMoment_integrand hν θ
  have hint1 := integrableOn_noncentralTRadialMoment_integrand (by linarith : -1 < ν + 1) θ
  have hint2 := integrableOn_noncentralTRadialMoment_integrand (by linarith : -1 < ν + 2) θ
  have hF'_eq : F' =
      ((fun r ↦ (ν + 1) * (r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r))) +
        fun r ↦ θ * (r ^ (ν + 1) * Real.exp (-r ^ 2 / 2 + θ * r))) -
      fun r ↦ r ^ (ν + 2) * Real.exp (-r ^ 2 / 2 + θ * r) := rfl
  have hF'_int : IntegrableOn F' (Ioi (0 : ℝ)) := by
    rw [hF'_eq]
    exact ((hint0.const_mul (ν + 1)).add (hint1.const_mul θ)).sub hint2
  have htop : Tendsto F atTop (𝓝 0) := by
    have hdom : Tendsto
        (fun r : ℝ ↦ Real.exp (θ ^ 2) * (r ^ (ν + 1) * Real.exp (-(1 / 4 : ℝ) * r)))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (ν + 1) (1 / 4)
        (by norm_num)).const_mul (Real.exp (θ ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      dsimp [F]
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hr0 : 0 < r := zero_lt_one.trans_le hr
      have hr_sq : r ≤ r ^ 2 := by nlinarith
      dsimp [F]
      calc
        r ^ (ν + 1) * Real.exp (-r ^ 2 / 2 + θ * r) ≤
            r ^ (ν + 1) * Real.exp (-r ^ 2 / 4 + θ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (by have hsq : 0 ≤ (r / 2 - θ) ^ 2 := sq_nonneg _; linarith))
            (Real.rpow_nonneg hr0.le (ν + 1))
        _ ≤ r ^ (ν + 1) * Real.exp (-(1 / 4 : ℝ) * r + θ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
            (Real.rpow_nonneg hr0.le (ν + 1))
        _ = Real.exp (θ ^ 2) * (r ^ (ν + 1) * Real.exp (-(1 / 4 : ℝ) * r)) := by
          rw [Real.exp_add]
          ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont.continuousWithinAt hderiv hF'_int htop
  rw [hF0, sub_zero] at hftc
  have hsplit : ∫ r in Ioi (0 : ℝ), F' r =
      (ν + 1) * noncentralTRadialMoment ν θ + θ * noncentralTRadialMoment (ν + 1) θ -
        noncentralTRadialMoment (ν + 2) θ := by
    have hF'r : ∀ r : ℝ,
        F' r = (ν + 1) * (r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r)) +
          θ * (r ^ (ν + 1) * Real.exp (-r ^ 2 / 2 + θ * r)) -
          r ^ (ν + 2) * Real.exp (-r ^ 2 / 2 + θ * r) := fun _ ↦ rfl
    simp_rw [hF'r]
    rw [integral_sub
        (f := fun r ↦ (ν + 1) * (r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r)) +
          θ * (r ^ (ν + 1) * Real.exp (-r ^ 2 / 2 + θ * r)))
        (g := fun r ↦ r ^ (ν + 2) * Real.exp (-r ^ 2 / 2 + θ * r))
        ((hint0.const_mul (ν + 1)).add (hint1.const_mul θ)) hint2,
      integral_add
        (f := fun r ↦ (ν + 1) * (r ^ ν * Real.exp (-r ^ 2 / 2 + θ * r)))
        (g := fun r ↦ θ * (r ^ (ν + 1) * Real.exp (-r ^ 2 / 2 + θ * r)))
        (hint0.const_mul (ν + 1)) (hint1.const_mul θ),
      integral_const_mul, integral_const_mul, ← noncentralTRadialMoment_def,
      ← noncentralTRadialMoment_def, ← noncentralTRadialMoment_def]
  linarith [hftc, hsplit]

/-- Integration-by-parts three-term recurrence
`(ν + 1) * M_ν(θ) + θ * M_{ν + 1}(θ) = M_{ν + 2}(θ)` for `0 < ν`. -/
theorem noncentralTRadialMoment_recurrence {ν : ℝ} (hν : 0 < ν) (θ : ℝ) :
    (ν + 1) * noncentralTRadialMoment ν θ + θ * noncentralTRadialMoment (ν + 1) θ =
      noncentralTRadialMoment (ν + 2) θ :=
  noncentralTRadialMoment_recurrence_of_gt_neg_one (by linarith) θ

/-- **Strict Chebyshev / product double-integral inequality for radial moments.**
For `0 < ν` and `θ₁ < θ₂`, `M_{ν + 2}(θ₁) * M_ν(θ₂) < M_{ν + 2}(θ₂) * M_ν(θ₁)`. -/
theorem noncentralTRadialMoment_add_two_mul_lt {ν θ₁ θ₂ : ℝ} (hν : 0 < ν) (hθ : θ₁ < θ₂) :
    noncentralTRadialMoment (ν + 2) θ₁ * noncentralTRadialMoment ν θ₂ <
      noncentralTRadialMoment (ν + 2) θ₂ * noncentralTRadialMoment ν θ₁ := by
  let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  have hS_meas : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioi
  let f₂ : ℝ → ℝ := fun r ↦ r ^ (ν + 2) * Real.exp (-r ^ 2 / 2 + θ₂ * r)
  let g₁ : ℝ → ℝ := fun s ↦ s ^ ν * Real.exp (-s ^ 2 / 2 + θ₁ * s)
  let f₁ : ℝ → ℝ := fun r ↦ r ^ (ν + 2) * Real.exp (-r ^ 2 / 2 + θ₁ * r)
  let g₂ : ℝ → ℝ := fun s ↦ s ^ ν * Real.exp (-s ^ 2 / 2 + θ₂ * s)
  have hf₂ : IntegrableOn f₂ (Ioi 0) :=
    integrableOn_noncentralTRadialMoment_integrand (by linarith) θ₂
  have hg₁ : IntegrableOn g₁ (Ioi 0) :=
    integrableOn_noncentralTRadialMoment_integrand (by linarith) θ₁
  have hf₁ : IntegrableOn f₁ (Ioi 0) :=
    integrableOn_noncentralTRadialMoment_integrand (by linarith) θ₁
  have hg₂ : IntegrableOn g₂ (Ioi 0) :=
    integrableOn_noncentralTRadialMoment_integrand (by linarith) θ₂
  let I₂₁ : ℝ × ℝ → ℝ := fun z ↦ f₂ z.1 * g₁ z.2
  let I₁₂ : ℝ × ℝ → ℝ := fun z ↦ f₁ z.1 * g₂ z.2
  let J₂₁ : ℝ × ℝ → ℝ := fun z ↦ g₁ z.1 * f₂ z.2
  let J₁₂ : ℝ × ℝ → ℝ := fun z ↦ g₂ z.1 * f₁ z.2
  have hI₂₁ : IntegrableOn I₂₁ S volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hf₂.mul_prod hg₁
  have hI₁₂ : IntegrableOn I₁₂ S volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hf₁.mul_prod hg₂
  have hJ₂₁ : IntegrableOn J₂₁ S volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hg₁.mul_prod hf₂
  have hJ₁₂ : IntegrableOn J₁₂ S volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hg₂.mul_prod hf₁
  let K : ℝ × ℝ → ℝ := (I₂₁ - I₁₂) + (J₂₁ - J₁₂)
  have hK_int : IntegrableOn K S volume := (hI₂₁.sub hI₁₂).add (hJ₂₁.sub hJ₁₂)
  have hK_eval :
      ∫ z in S, K z =
        2 * (noncentralTRadialMoment (ν + 2) θ₂ * noncentralTRadialMoment ν θ₁ -
          noncentralTRadialMoment (ν + 2) θ₁ * noncentralTRadialMoment ν θ₂) := by
    have hKz : ∀ z : ℝ × ℝ, K z = (I₂₁ z - I₁₂ z) + (J₂₁ z - J₁₂ z) := fun _ ↦ rfl
    simp_rw [hKz]
    rw [integral_add (f := fun z ↦ I₂₁ z - I₁₂ z) (g := fun z ↦ J₂₁ z - J₁₂ z)
        (hI₂₁.sub hI₁₂) (hJ₂₁.sub hJ₁₂),
      integral_sub (f := I₂₁) (g := I₁₂) hI₂₁ hI₁₂,
      integral_sub (f := J₂₁) (g := J₁₂) hJ₂₁ hJ₁₂]
    have eI₂₁ : ∫ z in S, I₂₁ z =
        noncentralTRadialMoment (ν + 2) θ₂ * noncentralTRadialMoment ν θ₁ := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_mul f₂ g₁ (Ioi 0) (Ioi 0)
    have eI₁₂ : ∫ z in S, I₁₂ z =
        noncentralTRadialMoment (ν + 2) θ₁ * noncentralTRadialMoment ν θ₂ := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_mul f₁ g₂ (Ioi 0) (Ioi 0)
    have eJ₂₁ : ∫ z in S, J₂₁ z =
        noncentralTRadialMoment ν θ₁ * noncentralTRadialMoment (ν + 2) θ₂ := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_mul g₁ f₂ (Ioi 0) (Ioi 0)
    have eJ₁₂ : ∫ z in S, J₁₂ z =
        noncentralTRadialMoment ν θ₂ * noncentralTRadialMoment (ν + 2) θ₁ := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod_mul g₂ f₁ (Ioi 0) (Ioi 0)
    rw [eI₂₁, eI₁₂, eJ₂₁, eJ₁₂]
    ring
  have hK_factor : ∀ z ∈ S,
      K z = z.1 ^ ν * z.2 ^ ν * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / 2) *
        ((z.1 ^ 2 - z.2 ^ 2) *
          (Real.exp (θ₂ * z.1 + θ₁ * z.2) - Real.exp (θ₂ * z.2 + θ₁ * z.1))) := by
    intro ⟨r, s⟩ hz
    have hr : 0 < r := hz.1
    have hs : 0 < s := hz.2
    simp only [K, Pi.add_apply, Pi.sub_apply, I₂₁, I₁₂, J₂₁, J₁₂, f₂, g₁, f₁, g₂]
    have hr2 : r ^ (ν + 2) = r ^ ν * r ^ 2 := by
      rw [Real.rpow_add hr, Real.rpow_two]
    have hs2 : s ^ (ν + 2) = s ^ ν * s ^ 2 := by
      rw [Real.rpow_add hs, Real.rpow_two]
    have hexp_a :
        Real.exp (-r ^ 2 / 2 + θ₂ * r) * Real.exp (-s ^ 2 / 2 + θ₁ * s) =
          Real.exp (-(r ^ 2 + s ^ 2) / 2) * Real.exp (θ₂ * r + θ₁ * s) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hexp_b :
        Real.exp (-r ^ 2 / 2 + θ₁ * r) * Real.exp (-s ^ 2 / 2 + θ₂ * s) =
          Real.exp (-(r ^ 2 + s ^ 2) / 2) * Real.exp (θ₂ * s + θ₁ * r) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hr2, hs2]
    calc
      r ^ ν * r ^ 2 * Real.exp (-r ^ 2 / 2 + θ₂ * r) * (s ^ ν * Real.exp (-s ^ 2 / 2 + θ₁ * s)) -
          r ^ ν * r ^ 2 * Real.exp (-r ^ 2 / 2 + θ₁ * r) *
            (s ^ ν * Real.exp (-s ^ 2 / 2 + θ₂ * s)) +
          (r ^ ν * Real.exp (-r ^ 2 / 2 + θ₁ * r) *
              (s ^ ν * s ^ 2 * Real.exp (-s ^ 2 / 2 + θ₂ * s)) -
            r ^ ν * Real.exp (-r ^ 2 / 2 + θ₂ * r) *
              (s ^ ν * s ^ 2 * Real.exp (-s ^ 2 / 2 + θ₁ * s))) =
          r ^ ν * s ^ ν *
            (r ^ 2 * (Real.exp (-r ^ 2 / 2 + θ₂ * r) * Real.exp (-s ^ 2 / 2 + θ₁ * s)) -
              r ^ 2 * (Real.exp (-r ^ 2 / 2 + θ₁ * r) * Real.exp (-s ^ 2 / 2 + θ₂ * s)) +
              s ^ 2 * (Real.exp (-r ^ 2 / 2 + θ₁ * r) * Real.exp (-s ^ 2 / 2 + θ₂ * s)) -
              s ^ 2 * (Real.exp (-r ^ 2 / 2 + θ₂ * r) * Real.exp (-s ^ 2 / 2 + θ₁ * s))) := by
        ring
      _ = r ^ ν * s ^ ν * Real.exp (-(r ^ 2 + s ^ 2) / 2) *
            ((r ^ 2 - s ^ 2) *
              (Real.exp (θ₂ * r + θ₁ * s) - Real.exp (θ₂ * s + θ₁ * r))) := by
        rw [hexp_a, hexp_b]
        ring
  have hK_pos_of_ne : ∀ z ∈ S, z.1 ≠ z.2 → 0 < K z := by
    intro ⟨r, s⟩ hz hne
    have hr : 0 < r := hz.1
    have hs : 0 < s := hz.2
    rw [hK_factor (r, s) hz]
    have hpref : 0 < r ^ ν * s ^ ν * Real.exp (-(r ^ 2 + s ^ 2) / 2) := by positivity
    refine mul_pos hpref ?_
    rcases lt_or_gt_of_ne hne with hrs | hsr
    · have hsq : r ^ 2 - s ^ 2 < 0 := by nlinarith
      have hexp : Real.exp (θ₂ * r + θ₁ * s) - Real.exp (θ₂ * s + θ₁ * r) < 0 :=
        sub_neg.2 (Real.exp_lt_exp.2 (by nlinarith))
      exact mul_pos_of_neg_of_neg hsq hexp
    · have hsq : 0 < r ^ 2 - s ^ 2 := by nlinarith
      have hexp : 0 < Real.exp (θ₂ * r + θ₁ * s) - Real.exp (θ₂ * s + θ₁ * r) :=
        sub_pos.2 (Real.exp_lt_exp.2 (by nlinarith))
      exact mul_pos hsq hexp
  have hK_nonneg : 0 ≤ᵐ[volume.restrict S] K := by
    filter_upwards [ae_restrict_mem hS_meas] with z hz
    simp only [Pi.zero_apply]
    by_cases hne : z.1 = z.2
    · rw [hK_factor z hz, hne, sub_self, zero_mul, mul_zero]
    · exact (hK_pos_of_ne z hz hne).le
  have hK_int_pos : 0 < ∫ z in S, K z := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hK_nonneg hK_int]
    let B : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (1 : ℝ) 2
    have hB_sub : B ⊆ Function.support K ∩ S := by
      intro ⟨r, s⟩ hB
      have hr0 : 0 < r := hB.1.1
      have hr1 : r < 1 := hB.1.2
      have hs1 : 1 < s := hB.2.1
      have hzS : (r, s) ∈ S := ⟨hr0, zero_lt_one.trans hs1⟩
      exact ⟨(hK_pos_of_ne (r, s) hzS (by linarith)).ne', hzS⟩
    have hB_pos : 0 < volume B := by
      dsimp [B]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      norm_num
    exact hB_pos.trans_le (measure_mono hB_sub)
  linarith [hK_eval, hK_int_pos]

/-- Strict monotonicity of `θ ↦ θ * (M_{ν + 1}(θ) / M_ν(θ))` on `ℝ` for `0 < ν`. -/
theorem strictMono_mul_noncentralTRadialMoment_succ_div {ν : ℝ} (hν : 0 < ν) :
    StrictMono fun θ ↦ θ * (noncentralTRadialMoment (ν + 1) θ / noncentralTRadialMoment ν θ) := by
  intro θ₁ θ₂ hθ
  have hpos₁ : 0 < noncentralTRadialMoment ν θ₁ := noncentralTRadialMoment_pos (by linarith) θ₁
  have hpos₂ : 0 < noncentralTRadialMoment ν θ₂ := noncentralTRadialMoment_pos (by linarith) θ₂
  have hid : ∀ θ : ℝ, 0 < noncentralTRadialMoment ν θ →
      θ * (noncentralTRadialMoment (ν + 1) θ / noncentralTRadialMoment ν θ) =
        noncentralTRadialMoment (ν + 2) θ / noncentralTRadialMoment ν θ - (ν + 1) := by
    intro θ hpos
    have hrec := noncentralTRadialMoment_recurrence hν θ
    field_simp [hpos.ne']
    linarith
  dsimp only
  rw [hid θ₁ hpos₁, hid θ₂ hpos₂, sub_lt_sub_iff_right, div_lt_div_iff₀ hpos₁ hpos₂]
  exact noncentralTRadialMoment_add_two_mul_lt hν hθ

/-- Exact derivative of the log-radial-moment difference
`ψ ↦ log M_ν(lamPlus * ψ) - log M_ν(lam₀ * ψ)` for `0 < ν`. -/
theorem hasDerivAt_log_noncentralTRadialMoment_sub {ν : ℝ} (hν : 0 < ν) (lam₀ lamPlus ψ : ℝ) :
    HasDerivAt
      (fun u ↦ Real.log (noncentralTRadialMoment ν (lamPlus * u)) -
        Real.log (noncentralTRadialMoment ν (lam₀ * u)))
      (lamPlus * (noncentralTRadialMoment (ν + 1) (lamPlus * ψ) /
          noncentralTRadialMoment ν (lamPlus * ψ)) -
        lam₀ * (noncentralTRadialMoment (ν + 1) (lam₀ * ψ) /
          noncentralTRadialMoment ν (lam₀ * ψ))) ψ := by
  have hd : ∀ c : ℝ,
      HasDerivAt (fun u ↦ Real.log (noncentralTRadialMoment ν (c * u)))
        (c * (noncentralTRadialMoment (ν + 1) (c * ψ) /
          noncentralTRadialMoment ν (c * ψ))) ψ := by
    intro c
    have hlin : HasDerivAt (fun u : ℝ ↦ c * u) c ψ := by
      simpa using (hasDerivAt_id ψ).const_mul c
    have hM : HasDerivAt (fun u : ℝ ↦ noncentralTRadialMoment ν (c * u))
        (noncentralTRadialMoment (ν + 1) (c * ψ) * c) ψ :=
      (hasDerivAt_noncentralTRadialMoment hν (c * ψ)).comp ψ hlin
    have hpos : noncentralTRadialMoment ν (c * ψ) ≠ 0 :=
      (noncentralTRadialMoment_pos (by linarith) (c * ψ)).ne'
    refine (hM.log hpos).congr_deriv ?_
    ring
  exact (hd lamPlus).sub (hd lam₀)

/-- Strict monotonicity of `ψ ↦ log M_ν(lamPlus * ψ) - log M_ν(lam₀ * ψ)` when `0 < ν` and
`lam₀ < lamPlus`. -/
theorem strictMono_log_noncentralTRadialMoment_sub {ν lam₀ lamPlus : ℝ}
    (hν : 0 < ν) (hlam : lam₀ < lamPlus) :
    StrictMono fun ψ ↦
      Real.log (noncentralTRadialMoment ν (lamPlus * ψ)) -
        Real.log (noncentralTRadialMoment ν (lam₀ * ψ)) := by
  refine strictMono_of_deriv_pos ?_
  intro ψ
  rw [(hasDerivAt_log_noncentralTRadialMoment_sub hν lam₀ lamPlus ψ).deriv]
  have hR := strictMono_mul_noncentralTRadialMoment_succ_div hν
  rcases lt_trichotomy ψ 0 with hψ_neg | rfl | hψ_pos
  · have hlt : lamPlus * ψ < lam₀ * ψ := mul_lt_mul_of_neg_right hlam hψ_neg
    have hR_lt := hR hlt
    have hprod :
        ψ * (lamPlus * (noncentralTRadialMoment (ν + 1) (lamPlus * ψ) /
            noncentralTRadialMoment ν (lamPlus * ψ)) -
          lam₀ * (noncentralTRadialMoment (ν + 1) (lam₀ * ψ) /
            noncentralTRadialMoment ν (lam₀ * ψ))) < 0 := by
      dsimp only at hR_lt
      linarith
    nlinarith
  · simp only [mul_zero]
    have h0 : 0 < noncentralTRadialMoment (ν + 1) 0 / noncentralTRadialMoment ν 0 :=
      div_pos (noncentralTRadialMoment_pos (by linarith) 0)
        (noncentralTRadialMoment_pos (by linarith) 0)
    nlinarith
  · have hlt : lam₀ * ψ < lamPlus * ψ := mul_lt_mul_of_pos_right hlam hψ_pos
    have hR_lt := hR hlt
    have hprod :
        0 < ψ * (lamPlus * (noncentralTRadialMoment (ν + 1) (lamPlus * ψ) /
            noncentralTRadialMoment ν (lamPlus * ψ)) -
          lam₀ * (noncentralTRadialMoment (ν + 1) (lam₀ * ψ) /
            noncentralTRadialMoment ν (lam₀ * ψ))) := by
      dsimp only at hR_lt
      linarith
    nlinarith

/-- Monotonicity of `ψ ↦ log M_ν(lamPlus * ψ) - log M_ν(lam₀ * ψ)` when `0 < ν` and
`lam₀ ≤ lamPlus`. -/
theorem monotone_log_noncentralTRadialMoment_sub {ν lam₀ lamPlus : ℝ}
    (hν : 0 < ν) (hlam : lam₀ ≤ lamPlus) :
    Monotone fun ψ ↦
      Real.log (noncentralTRadialMoment ν (lamPlus * ψ)) -
        Real.log (noncentralTRadialMoment ν (lam₀ * ψ)) := by
  rcases hlam.eq_or_lt with rfl | hlt
  · intro _ _ _
    simp
  · exact (strictMono_log_noncentralTRadialMoment_sub hν hlt).monotone

/-- **Kruskal's (1954) Strict Monotone Likelihood Ratio Theorem.**
For `0 < ν` and `lam₀ < lamPlus`, the noncentral Student-`t` density ratio
`t ↦ noncentralTPDFReal ν lamPlus t / noncentralTPDFReal ν lam₀ t` is strictly increasing on `ℝ`. -/
theorem strictMono_noncentralTPDFReal_div {ν lam₀ lamPlus : ℝ}
    (hν : 0 < ν) (hlam : lam₀ < lamPlus) :
    StrictMono fun t ↦ noncentralTPDFReal ν lamPlus t / noncentralTPDFReal ν lam₀ t := by
  intro t₁ t₂ ht
  dsimp only
  rw [noncentralTPDFReal_div_eq_radialMoment hν lam₀ lamPlus t₁,
    noncentralTPDFReal_div_eq_radialMoment hν lam₀ lamPlus t₂]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  have hlog_eq : ∀ ψ : ℝ,
      noncentralTRadialMoment ν (lamPlus * ψ) / noncentralTRadialMoment ν (lam₀ * ψ) =
        Real.exp (Real.log (noncentralTRadialMoment ν (lamPlus * ψ)) -
          Real.log (noncentralTRadialMoment ν (lam₀ * ψ))) := by
    intro ψ
    rw [Real.exp_sub,
      Real.exp_log (noncentralTRadialMoment_pos (by linarith) (lamPlus * ψ)),
      Real.exp_log (noncentralTRadialMoment_pos (by linarith) (lam₀ * ψ))]
  rw [hlog_eq (noncentralTPsi ν t₁), hlog_eq (noncentralTPsi ν t₂)]
  exact Real.exp_lt_exp.2
    (strictMono_log_noncentralTRadialMoment_sub hν hlam (strictMono_noncentralTPsi hν ht))

/-- **Kruskal's (1954) Monotone Likelihood Ratio Theorem.**
For `0 < ν` and `lam₀ ≤ lamPlus`, the noncentral Student-`t` density ratio
`t ↦ noncentralTPDFReal ν lamPlus t / noncentralTPDFReal ν lam₀ t` is monotone increasing on `ℝ`. -/
theorem monotone_noncentralTPDFReal_div {ν lam₀ lamPlus : ℝ}
    (hν : 0 < ν) (hlam : lam₀ ≤ lamPlus) :
    Monotone fun t ↦ noncentralTPDFReal ν lamPlus t / noncentralTPDFReal ν lam₀ t := by
  rcases hlam.eq_or_lt with rfl | hlt
  · intro x y _
    dsimp only
    have hx : noncentralTPDFReal ν lam₀ x ≠ 0 := (noncentralTPDFReal_pos hν lam₀ x).ne'
    have hy : noncentralTPDFReal ν lam₀ y ≠ 0 := (noncentralTPDFReal_pos hν lam₀ y).ne'
    rw [div_self hx, div_self hy]
  · exact (strictMono_noncentralTPDFReal_div hν hlt).monotone

/-- **Likelihood-ratio dominance of noncentral Student-`t` densities.**
For `0 < ν` and `lam₀ ≤ lamPlus`, `noncentralTPDFReal ν lam₀` is likelihood-ratio dominated by
`noncentralTPDFReal ν lamPlus`. -/
theorem isLikelihoodRatioDominated_noncentralTPDFReal {ν lam₀ lamPlus : ℝ}
    (hν : 0 < ν) (hlam : lam₀ ≤ lamPlus) :
    IsLikelihoodRatioDominated (noncentralTPDFReal ν lam₀) (noncentralTPDFReal ν lamPlus) :=
  isLikelihoodRatioDominated_of_monotone_div
    (noncentralTPDFReal_pos hν lam₀)
    (noncentralTPDFReal_nonneg ν lamPlus)
    (monotone_noncentralTPDFReal_div hν hlam)

/-- **Sharp characterization of likelihood-ratio dominance for noncentral Student-`t` densities.**
For `0 < ν`, `IsLikelihoodRatioDominated (noncentralTPDFReal ν lam₀) (noncentralTPDFReal ν lamPlus)`
holds if and only if `lam₀ ≤ lamPlus`. -/
theorem isLikelihoodRatioDominated_noncentralTPDFReal_iff {ν lam₀ lamPlus : ℝ} (hν : 0 < ν) :
    IsLikelihoodRatioDominated (noncentralTPDFReal ν lam₀) (noncentralTPDFReal ν lamPlus) ↔
      lam₀ ≤ lamPlus := by
  refine ⟨fun hlr ↦ ?_, isLikelihoodRatioDominated_noncentralTPDFReal hν⟩
  by_contra! hlt
  have hstrict :
      noncentralTPDFReal ν lam₀ 0 / noncentralTPDFReal ν lamPlus 0 <
        noncentralTPDFReal ν lam₀ 1 / noncentralTPDFReal ν lamPlus 1 :=
    strictMono_noncentralTPDFReal_div hν hlt (zero_lt_one : (0 : ℝ) < 1)
  have hcross := hlr.mul_le_mul (zero_le_one : (0 : ℝ) ≤ 1)
  have h0_pos : 0 < noncentralTPDFReal ν lamPlus 0 := noncentralTPDFReal_pos hν lamPlus 0
  have h1_pos : 0 < noncentralTPDFReal ν lamPlus 1 := noncentralTPDFReal_pos hν lamPlus 1
  have hdiv :
      noncentralTPDFReal ν lam₀ 1 / noncentralTPDFReal ν lamPlus 1 ≤
        noncentralTPDFReal ν lam₀ 0 / noncentralTPDFReal ν lamPlus 0 := by
    rw [div_le_div_iff₀ h1_pos h0_pos]
    linarith
  exact not_lt_of_ge hdiv hstrict

/-- **First-order stochastic dominance of noncentral Student-`t` laws.**
For `0 < ν` and `lam₀ ≤ lamPlus`, `noncentralTMeasure ν lam₀` is stochastically dominated by
`noncentralTMeasure ν lamPlus`. -/
theorem isStochasticallyDominated_noncentralTMeasure {ν lam₀ lamPlus : ℝ}
    (hν : 0 < ν) (hlam : lam₀ ≤ lamPlus) :
    IsStochasticallyDominated (noncentralTMeasure ν lam₀) (noncentralTMeasure ν lamPlus) := by
  have hpdf₀ : (fun x ↦ ENNReal.ofReal (noncentralTPDFReal ν lam₀ x)) = noncentralTPDF ν lam₀ :=
    funext fun x ↦ (noncentralTPDF_eq_ofReal ν lam₀ x).symm
  have hpdfPlus :
      (fun x ↦ ENNReal.ofReal (noncentralTPDFReal ν lamPlus x)) = noncentralTPDF ν lamPlus :=
    funext fun x ↦ (noncentralTPDF_eq_ofReal ν lamPlus x).symm
  let _ : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (noncentralTPDFReal ν lam₀ x)) := by
    rw [hpdf₀, ← noncentralTMeasure_eq_withDensity]
    exact isProbabilityMeasure_noncentralTMeasure hν lam₀
  let _ : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (noncentralTPDFReal ν lamPlus x)) := by
    rw [hpdfPlus, ← noncentralTMeasure_eq_withDensity]
    exact isProbabilityMeasure_noncentralTMeasure hν lamPlus
  rw [noncentralTMeasure_eq_withDensity ν lam₀, noncentralTMeasure_eq_withDensity ν lamPlus,
    ← hpdf₀, ← hpdfPlus]
  exact (isLikelihoodRatioDominated_noncentralTPDFReal hν hlam)
    |>.isStochasticallyDominated_volume_withDensity
      (measurable_noncentralTPDFReal ν lam₀) (measurable_noncentralTPDFReal ν lamPlus)

/-! ### Concrete Non-Vacuity & Reverse-Direction Sharpness Check (`ν = 1`) -/

/-- Concrete Cauchy / noncentral-`t` (`ν = 1, lam₀ = 0, lamPlus = 1`) sanity check: the density
ratio is strictly greater at `t = 1` than at `t = 0`, forward likelihood-ratio and stochastic
dominance hold, and likelihood-ratio dominance fails in the reverse direction `1` vs `0`. -/
theorem noncentralTMLR_cauchy_sanity_check :
    noncentralTPDFReal 1 1 0 / noncentralTPDFReal 1 0 0 <
        noncentralTPDFReal 1 1 1 / noncentralTPDFReal 1 0 1 ∧
      IsLikelihoodRatioDominated (noncentralTPDFReal 1 0) (noncentralTPDFReal 1 1) ∧
      IsStochasticallyDominated (noncentralTMeasure 1 0) (noncentralTMeasure 1 1) ∧
      ¬ IsLikelihoodRatioDominated (noncentralTPDFReal 1 1) (noncentralTPDFReal 1 0) := by
  refine ⟨strictMono_noncentralTPDFReal_div one_pos zero_lt_one zero_lt_one,
    isLikelihoodRatioDominated_noncentralTPDFReal one_pos zero_le_one,
    isStochasticallyDominated_noncentralTMeasure one_pos zero_le_one, ?_⟩
  rw [isLikelihoodRatioDominated_noncentralTPDFReal_iff one_pos]
  norm_num

end Papers.arxiv_2502_04208

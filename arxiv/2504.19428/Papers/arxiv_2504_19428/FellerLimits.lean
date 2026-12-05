/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden, Robert C. Griffiths, "The
   Feller diffusion conditioned on a single ancestral founder", arXiv:2504.19428,
   https://arxiv.org/abs/2504.19428, DOI: https://doi.org/10.1016/j.tpb.2025.09.001. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19428.FellerSemigroup
public import Papers.arxiv_2504_19428.MuBetaAsymptotics

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Single-Founder Conditioning Limits and Intermediate-Time Convolution Identities

Develops the small-initial-population ($x_0 \to 0^+$) single-founder conditioning limits and
intermediate-time convolution identities for the Feller branching diffusion regular transition
density `fellerRegularDensity` from Burden and Griffiths, *The Feller diffusion conditioned on a
single ancestral founder* (`arXiv:2504.19428`).

## Main declarations

* `Papers.«arxiv-2504.19428».fellerTerm_div_x0_tendsto_one`,
  `Papers.«arxiv-2504.19428».fellerRegularDensity_div_x0_tendsto`,
  `Papers.«arxiv-2504.19428».fellerSurvivalProb_div_x0_tendsto`: exact small-$x_0$ asymptotics of
  $f_1(x_0, x; t) / x_0$, $f(x_0, x; t) / x_0$, and $(1 - e^{-x_0 \mu(t; \alpha)}) / x_0$.
* `Papers.«arxiv-2504.19428».fellerConditionedDensity_tendsto`: convergence as $x_0 \to 0^+$ of
  the density of $X(t)$ conditioned on non-extinction to the exponential density
  $\beta(t; \alpha)^{-1} e^{-x / \beta(t; \alpha)}$.
* `Papers.«arxiv-2504.19428».integral_exp_mul_fellerTerm`,
  `Papers.«arxiv-2504.19428».tendsto_intermediateAncestorProb`: intermediate-time integral
  identity and $x_0 \to 0^+$ limit for the shifted-Poisson ancestor distribution.
* `Papers.«arxiv-2504.19428».tendsto_pastPopnDensity`: $x_0 \to 0^+$ limit and
  $\alpha \leftrightarrow |\alpha|$ sign symmetry of the intermediate-time population density.
* `Papers.«arxiv-2504.19428».integral_fellerRegularDensity_mul_fellerTerm_one`: intermediate
  convolution identity between `fellerRegularDensity` and `fellerTerm α 1`.

## Source correspondence

* Section 3 (`\label{lemma:OConnell}`): `fellerTerm_div_x0_tendsto_one`,
  `fellerRegularDensity_div_x0_tendsto`, `fellerSurvivalProb_div_x0_tendsto`,
  `fellerConditionedDensity_tendsto`.
* Section 3.1 (`\label{lemma:IntermediateAncestors}`): `integral_exp_mul_fellerTerm`,
  `tendsto_intermediateAncestorProb`.
* Section 3.4 (`\label{theorem:pastPopn}`): `tendsto_pastPopnDensity`.
* Section 7 (`\label{jointMRCAgivenT1}`): `integral_fellerRegularDensity_mul_fellerTerm_one`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2504_19428

/-! ### Small-$x_0$ Single-Founder Asymptotics -/

/-- Small-$x_0$ limit of the $l = 1$ Poisson-gamma term divided by $x_0$:
$$\lim_{x_0 \to 0^+} \frac{f_1(x_0, x; t)}{x_0} = \frac{\mu(t; \alpha)}{\beta(t; \alpha)}
e^{-x / \beta(t; \alpha)}.$$ -/
theorem fellerTerm_div_x0_tendsto_one (α : ℝ) {x t : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun x₀ ↦ fellerTerm α 1 x₀ x t / x₀) (𝓝[>] 0)
      (𝓝 (fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t))) := by
  have hcont : Continuous (fun x₀ : ℝ ↦
      fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t) *
        Real.exp (-x₀ * fellerMu α t)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))
  have hlim : Tendsto (fun x₀ : ℝ ↦
      fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t) *
        Real.exp (-x₀ * fellerMu α t)) (𝓝[>] 0)
      (𝓝 (fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t))) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
  rw [fellerTerm_apply α le_rfl x₀ hx t]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Nat.sub_self, pow_zero, one_mul,
    Nat.factorial_zero, mul_one]
  field_simp [hx₀.ne']

/-- Small-$x_0$ limit of the regular transition density divided by $x_0$: for $x > 0$ and $t > 0$,
$$\lim_{x_0 \to 0^+} \frac{f(x_0, x; t)}{x_0} = \frac{\mu(t; \alpha)}{\beta(t; \alpha)}
e^{-x / \beta(t; \alpha)}.$$ -/
theorem fellerRegularDensity_div_x0_tendsto (α : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Tendsto (fun x₀ ↦ fellerRegularDensity α x₀ x t / x₀) (𝓝[>] 0)
      (𝓝 (fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t))) := by
  have hmu := fellerMu_pos α ht
  have hbeta := fellerBeta_pos α ht
  have hB_lim : Tendsto
      (fun w : ℝ ↦ (w / 2) ^ (-(1 : ℝ)) * Real.besselI 1 w) (𝓝[>] 0) (𝓝 (Real.Gamma (1 + 1))⁻¹) :=
    Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero 1
  have hgam : (Real.Gamma ((1 : ℝ) + 1))⁻¹ = 1 := by
    have h2 : (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 := by norm_num
    rw [h2, Real.Gamma_nat_eq_factorial]; simp
  rw [hgam] at hB_lim
  have hw_tend : Tendsto (fun x₀ ↦ 2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t))
      (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun x₀ : ℝ ↦ 2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t)) :=
        continuous_const.mul (Real.continuous_sqrt.comp
          (((continuous_const.mul continuous_id).mul continuous_const).div_const _))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
      exact Set.mem_Ioi.mpr (by positivity)
  have hB_comp := hB_lim.comp hw_tend
  have hexp_lim : Tendsto (fun x₀ : ℝ ↦
      Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) * (fellerMu α t / fellerBeta α t))
      (𝓝[>] 0) (𝓝 (fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t))) := by
    have hc : Continuous (fun x₀ : ℝ ↦
        Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) * (fellerMu α t / fellerBeta α t)) :=
      (Real.continuous_exp.comp ((continuous_id.neg.mul continuous_const).sub continuous_const)).mul
        continuous_const
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hval :
        Real.exp (-0 * fellerMu α t - x / fellerBeta α t) * (fellerMu α t / fellerBeta α t) =
        fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t) := by
      have hexp0 : -0 * fellerMu α t - x / fellerBeta α t = -x / fellerBeta α t := by ring
      rw [hexp0, mul_comm]
    rwa [hval] at h0
  have hprod : Tendsto (fun x₀ : ℝ ↦
      (Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) * (fellerMu α t / fellerBeta α t)) *
        ((2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t) / 2) ^ (-(1 : ℝ)) *
          Real.besselI 1 (2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t))))
      (𝓝[>] 0) (𝓝 (fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t))) := by
    simpa using hexp_lim.mul hB_comp
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
  rw [fellerRegularDensity_eq_besselI α hx₀ hx ht]
  have hw : 2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t) / 2 =
      Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t) := by ring
  rw [hw, Real.rpow_neg_one]
  have hsqrt : Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)) / x₀ =
      (fellerMu α t / fellerBeta α t) *
        (Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t))⁻¹ := by
    have hs1 : 0 < Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t) := by positivity
    rw [div_eq_iff hx₀.ne']
    have hmul : Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)) *
        Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t) =
        x₀ * (fellerMu α t / fellerBeta α t) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hEq : x₀ * fellerMu α t / (x * fellerBeta α t) *
          (x * x₀ * fellerMu α t / fellerBeta α t) =
          (x₀ * (fellerMu α t / fellerBeta α t)) ^ 2 := by field_simp [hx.ne', hbeta.ne']
      rw [hEq, Real.sqrt_sq (by positivity)]
    have hEq2 : Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)) =
        x₀ * (fellerMu α t / fellerBeta α t) *
          (Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t))⁻¹ := by
      rw [← hmul, mul_assoc, mul_inv_cancel₀ hs1.ne', mul_one]
    rw [hEq2]; ring
  calc
    Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) * (fellerMu α t / fellerBeta α t) *
        ((Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t))⁻¹ *
          Real.besselI 1 (2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t)))
      = Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) *
          ((fellerMu α t / fellerBeta α t) *
            (Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t))⁻¹) *
          Real.besselI 1 (2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t)) := by ring
    _ = Real.exp (-x₀ * fellerMu α t - x / fellerBeta α t) *
          (Real.sqrt (x₀ * fellerMu α t / (x * fellerBeta α t)) / x₀) *
          Real.besselI 1 (2 * Real.sqrt (x * x₀ * fellerMu α t / fellerBeta α t)) := by rw [hsqrt]
    _ = _ := by ring

/-- Small-$x_0$ limit of the survival probability divided by $x_0$:
$$\lim_{x_0 \to 0^+} \frac{1 - e^{-x_0 \mu(t; \alpha)}}{x_0} = \mu(t; \alpha).$$ -/
theorem fellerSurvivalProb_div_x0_tendsto (α t : ℝ) :
    Tendsto (fun x₀ ↦ (1 - Real.exp (-x₀ * fellerMu α t)) / x₀) (𝓝[>] 0)
      (𝓝 (fellerMu α t)) := by
  have hderiv : HasDerivAt (fun x₀ ↦ 1 - Real.exp (-x₀ * fellerMu α t)) (fellerMu α t) 0 := by
    have h1 : HasDerivAt (fun x₀ ↦ -x₀ * fellerMu α t) (-fellerMu α t) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const (fellerMu α t)
    have h2 : HasDerivAt (fun x₀ ↦ Real.exp (-x₀ * fellerMu α t)) (-fellerMu α t) 0 := by
      simpa using h1.exp
    simpa using h2.const_sub (1 : ℝ)
  have hslope : Tendsto (fun x₀ ↦ (1 - Real.exp (-x₀ * fellerMu α t)) / x₀)
      (𝓝[≠] 0) (𝓝 (fellerMu α t)) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x₀ _
    simp [smul_eq_mul, inv_mul_eq_div]
  exact hslope.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)

/-- Conditioned on non-extinction, the $x_0 \to 0^+$ limiting density of $X(t)$ for $x > 0$ and
$t > 0$ is exponential with mean $\beta(t; \alpha)$:
$$\lim_{x_0 \to 0^+} \frac{f(x_0, x; t)}{1 - e^{-x_0 \mu(t; \alpha)}} =
\frac{1}{\beta(t; \alpha)} e^{-x / \beta(t; \alpha)}.$$ -/
theorem fellerConditionedDensity_tendsto (α : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Tendsto (fun x₀ ↦ fellerRegularDensity α x₀ x t / (1 - Real.exp (-x₀ * fellerMu α t)))
      (𝓝[>] 0) (𝓝 ((fellerBeta α t)⁻¹ * Real.exp (-x / fellerBeta α t))) := by
  have hmu := fellerMu_pos α ht
  have hdiv := (fellerRegularDensity_div_x0_tendsto α hx ht).div
    (fellerSurvivalProb_div_x0_tendsto α t) hmu.ne'
  have hval : fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t) / fellerMu α t =
      (fellerBeta α t)⁻¹ * Real.exp (-x / fellerBeta α t) := by
    field_simp [hmu.ne', (fellerBeta_pos α ht).ne']
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
  dsimp only [Pi.div_apply]; field_simp [hx₀.ne']

/-! ### Intermediate-Time Integral Identities and Single-Founder Conditioning Limits -/

/-- Intermediate-time integral identity against the $k$-th Poisson-gamma mixture component:
for $0 < s < t$, $x > 0$, and $k \ge 1$,
$$\int_0^\infty \frac{\mu(t - s; \alpha)}{\beta(t - s; \alpha)} e^{-z / \beta(t - s; \alpha)}
f_k(z, x; s)\,dz = \frac{\mu(t; \alpha)}{\beta(t; \alpha)}
\frac{(x / \beta(s; \alpha) - x / \beta(t; \alpha))^{k - 1}}{(k - 1)!}
e^{-x / \beta(s; \alpha)}.$$ -/
theorem integral_exp_mul_fellerTerm (α : ℝ) {s t x : ℝ} (hs : 0 < s) (hst : s < t) (hx : 0 < x)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ z in Set.Ioi (0 : ℝ),
        (fellerMu α (t - s) / fellerBeta α (t - s) * Real.exp (-z / fellerBeta α (t - s))) *
          fellerTerm α k z x s =
      (fellerMu α t / fellerBeta α t) *
        ((x / fellerBeta α s - x / fellerBeta α t) ^ (k - 1) / ((k - 1)! : ℝ)) *
        Real.exp (-x / fellerBeta α s) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hU := fellerU_pos α hs hst
  have hβts := fellerBeta_pos α hts
  have hβs := fellerBeta_pos α hs
  have hμs := fellerMu_pos α hs
  have hcongr : Set.EqOn
      (fun z ↦ (fellerMu α (t - s) / fellerBeta α (t - s) * Real.exp (-z / fellerBeta α (t - s))) *
        fellerTerm α k z x s)
      (fun z ↦ ((fellerMu α (t - s) / fellerBeta α (t - s)) * (fellerMu α s ^ k / (k ! : ℝ)) *
        (x ^ (k - 1) * Real.exp (-x / fellerBeta α s) / (fellerBeta α s ^ k * ((k - 1)! : ℝ)))) *
          (z ^ k * Real.exp (-(fellerU α t s * z))))
      (Set.Ioi 0) := by
    intro z _; dsimp only
    rw [fellerTerm_apply α hk z hx.le s]
    have hexp : Real.exp (-z / fellerBeta α (t - s)) * Real.exp (-z * fellerMu α s) =
        Real.exp (-(fellerU α t s * z)) := by
      rw [← Real.exp_add, fellerU_def]; congr 1; field_simp [hβts.ne']; ring
    calc
      (fellerMu α (t - s) / fellerBeta α (t - s) * Real.exp (-z / fellerBeta α (t - s))) *
          ((z * fellerMu α s) ^ k / (k ! : ℝ) * Real.exp (-z * fellerMu α s) *
            (x ^ (k - 1) * Real.exp (-x / fellerBeta α s) /
              (fellerBeta α s ^ k * ((k - 1)! : ℝ))))
        = (fellerMu α (t - s) / fellerBeta α (t - s)) * (fellerMu α s ^ k / (k ! : ℝ)) *
            (x ^ (k - 1) * Real.exp (-x / fellerBeta α s) /
              (fellerBeta α s ^ k * ((k - 1)! : ℝ))) *
            (z ^ k * (Real.exp (-z / fellerBeta α (t - s)) * Real.exp (-z * fellerMu α s))) := by
          rw [mul_pow]; ring
      _ = _ := by rw [hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_pow_mul_exp_neg_Ioi k hU]
  have hId1 := fellerMu_div_fellerBeta_mul_fellerU α hs hst
  have hId2 := fellerU_identity2 α hs hst
  have hx_sub : x / fellerBeta α s - x / fellerBeta α t =
      x * (fellerMu α s / fellerBeta α s / fellerU α t s) := by rw [hId1]; ring
  rw [hx_sub, mul_pow, div_pow, div_pow]
  have hpow_μ : fellerMu α s ^ k = fellerMu α s * fellerMu α s ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  have hpow_β : fellerBeta α s ^ k = fellerBeta α s * fellerBeta α s ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  have hpow_U : fellerU α t s ^ (k + 1) = fellerU α t s ^ 2 * fellerU α t s ^ (k - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow_μ, hpow_β, hpow_U, ← hId2]
  have hkfac : (k ! : ℝ) ≠ 0 := by positivity
  have hk1fac : ((k - 1)! : ℝ) ≠ 0 := by positivity
  have hβs_p : fellerBeta α s ^ (k - 1) ≠ 0 := by positivity
  have hU_p : fellerU α t s ^ (k - 1) ≠ 0 := by positivity
  field_simp [hkfac, hk1fac, hβs.ne', hβts.ne', hU.ne', hβs_p, hU_p]

/-- Small-$x_0$ limit of the conditional probability of having $k \ge 1$ ancestors at time $t - s$
($0 < s < t$) given $X(t) = x > 0$, yielding the shifted-Poisson law with parameter
$x / \beta(s; |\alpha|) - x / \beta(t; |\alpha|)$:
$$\lim_{x_0 \to 0^+} \frac{\int_0^\infty f(x_0, z; t - s)\,f_k(z, x; s)\,dz}{f(x_0, x; t)} =
\frac{(x / \beta(s; |\alpha|) - x / \beta(t; |\alpha|))^{k - 1}}{(k - 1)!}
e^{-(x / \beta(s; |\alpha|) - x / \beta(t; |\alpha|))}.$$ -/
theorem tendsto_intermediateAncestorProb (α : ℝ) {s t x : ℝ} (hs : 0 < s) (hst : s < t)
    (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto
      (fun x₀ ↦ (∫ z in Set.Ioi (0 : ℝ), fellerRegularDensity α x₀ z (t - s) *
        fellerTerm α k z x s) / fellerRegularDensity α x₀ x t)
      (𝓝[>] 0)
      (𝓝 (((x / fellerBeta |α| s - x / fellerBeta |α| t) ^ (k - 1) / ((k - 1)! : ℝ)) *
        Real.exp (-(x / fellerBeta |α| s - x / fellerBeta |α| t)))) := by
  have ht : 0 < t := lt_trans hs hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hμts := fellerMu_pos α hts
  have hβts := fellerBeta_pos α hts
  have hμs := fellerMu_pos α hs
  have hβs := fellerBeta_pos α hs
  have hμt := fellerMu_pos α ht
  have hβt := fellerBeta_pos α ht
  have hU := fellerU_pos α hs hst
  let δ : ℝ := fellerU α t s * fellerBeta α (t - s) / (2 * fellerMu α (t - s))
  have hδ : 0 < δ := by positivity
  have hbound : ∀ {x₀ z : ℝ}, 0 < x₀ → x₀ ≤ δ → 0 < z →
      fellerRegularDensity α x₀ z (t - s) / x₀ ≤
        (fellerMu α (t - s) / fellerBeta α (t - s)) *
          Real.exp (-z / fellerBeta α (t - s) + fellerU α t s / 2 * z) := by
    intro x₀ z hx₀ hx₀δ hz
    have hsum := hasSum_fellerRegularDensity α hx₀ hz hts
    rw [fellerRegularDensity_def, ← tsum_div_const]
    let y : ℝ := x₀ * fellerMu α (t - s) * z / fellerBeta α (t - s)
    have hle_exp : HasSum
        (fun l : ℕ ↦ if l = 0 then (0 : ℝ) else
          (fellerMu α (t - s) / fellerBeta α (t - s)) * Real.exp (-z / fellerBeta α (t - s)) *
            (y ^ (l - 1) / ((l - 1)! : ℝ)))
        ((fellerMu α (t - s) / fellerBeta α (t - s)) *
          Real.exp (-z / fellerBeta α (t - s) + y)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, sub_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      have hE : HasSum (fun j : ℕ ↦ ((fellerMu α (t - s) / fellerBeta α (t - s)) *
          Real.exp (-z / fellerBeta α (t - s))) * (y ^ j / (j ! : ℝ)))
          (((fellerMu α (t - s) / fellerBeta α (t - s)) *
            Real.exp (-z / fellerBeta α (t - s))) * Real.exp y) := by
        have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y).mul_left
          ((fellerMu α (t - s) / fellerBeta α (t - s)) * Real.exp (-z / fellerBeta α (t - s)))
        simpa only [Real.exp_eq_exp_ℝ] using h
      rw [mul_assoc, ← Real.exp_add] at hE; exact hE
    have htsum_le : ∑' l : ℕ, fellerTerm α l x₀ z (t - s) / x₀ ≤
        (fellerMu α (t - s) / fellerBeta α (t - s)) *
          Real.exp (-z / fellerBeta α (t - s) + y) := by
      rw [← hle_exp.tsum_eq]
      refine (hsum.summable.div_const x₀).tsum_le_tsum (fun l ↦ ?_) hle_exp.summable
      cases l with
      | zero => simp
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [fellerTerm_apply α (Nat.succ_le_succ (Nat.zero_le j)) x₀ hz.le (t - s)]
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        have hexp_le : Real.exp (-x₀ * fellerMu α (t - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have hfac_ge : (1 : ℝ) ≤ ((j + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (j + 1)
        have hj1_ne : ((j + 1)! : ℝ) ≠ 0 := by positivity
        have hj_ne : (j ! : ℝ) ≠ 0 := by positivity
        have hβ_p : fellerBeta α (t - s) ^ j ≠ 0 := by positivity
        have hEq : (x₀ * fellerMu α (t - s)) ^ (j + 1) / ((j + 1)! : ℝ) *
            Real.exp (-x₀ * fellerMu α (t - s)) *
            (z ^ j * Real.exp (-z / fellerBeta α (t - s)) /
              (fellerBeta α (t - s) ^ (j + 1) * (j ! : ℝ))) / x₀ =
            (Real.exp (-x₀ * fellerMu α (t - s)) / ((j + 1)! : ℝ)) *
              ((fellerMu α (t - s) / fellerBeta α (t - s)) *
                Real.exp (-z / fellerBeta α (t - s)) * (y ^ j / (j ! : ℝ))) := by
          dsimp only [y]; rw [pow_succ, pow_succ, div_pow, mul_pow, mul_pow, mul_pow]
          field_simp [hx₀.ne', hβts.ne', hj_ne, hj1_ne, hβ_p]
        rw [hEq]; refine mul_le_of_le_one_left (by positivity) ?_
        rw [div_le_one (by positivity)]; exact hexp_le.trans hfac_ge
    refine htsum_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hcoeff : x₀ * fellerMu α (t - s) / fellerBeta α (t - s) ≤ fellerU α t s / 2 := by
      have h1 : x₀ * fellerMu α (t - s) ≤ δ * fellerMu α (t - s) :=
        mul_le_mul_of_nonneg_right hx₀δ hμts.le
      have h2 : δ * fellerMu α (t - s) / fellerBeta α (t - s) = fellerU α t s / 2 := by
        dsimp only [δ]; field_simp [hμts.ne', hβts.ne']
      exact (div_le_div_of_nonneg_right h1 hβts.le).trans_eq h2
    have hmul_z : y ≤ fellerU α t s / 2 * z := by
      calc
        y = (x₀ * fellerMu α (t - s) / fellerBeta α (t - s)) * z := by dsimp [y]; ring
        _ ≤ fellerU α t s / 2 * z := mul_le_mul_of_nonneg_right hcoeff hz.le
    linarith
  let dom : ℝ → ℝ := fun z ↦
    (fellerMu α (t - s) / fellerBeta α (t - s)) *
      Real.exp (-z / fellerBeta α (t - s) + fellerU α t s / 2 * z) * fellerTerm α k z x s
  have hdom_int : IntegrableOn dom (Set.Ioi 0) := by
    have hr : 0 < fellerU α t s / 2 := by positivity
    have hbase : IntegrableOn (fun z : ℝ ↦
        ((fellerMu α (t - s) / fellerBeta α (t - s)) * (fellerMu α s ^ k / (k ! : ℝ)) *
          (x ^ (k - 1) * Real.exp (-x / fellerBeta α s) /
            (fellerBeta α s ^ k * ((k - 1)! : ℝ)))) *
          (z ^ k * Real.exp (-(fellerU α t s / 2 * z)))) (Set.Ioi 0) :=
      (integrableOn_pow_mul_exp_neg_Ioi k hr).const_mul _
    refine hbase.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
    dsimp only [dom]; rw [fellerTerm_apply α hk z hx.le s]
    have hexp : Real.exp (-z / fellerBeta α (t - s) + fellerU α t s / 2 * z) *
        Real.exp (-z * fellerMu α s) = Real.exp (-(fellerU α t s / 2 * z)) := by
      rw [← Real.exp_add, fellerU_def]; congr 1; field_simp [hβts.ne']; ring
    rw [← hexp, mul_pow]; ring
  have hnum_tend : Tendsto
      (fun x₀ ↦ ∫ z in Set.Ioi (0 : ℝ), (fellerRegularDensity α x₀ z (t - s) / x₀) *
        fellerTerm α k z x s)
      (𝓝[>] 0)
      (𝓝 (∫ z in Set.Ioi (0 : ℝ),
        (fellerMu α (t - s) / fellerBeta α (t - s) * Real.exp (-z / fellerBeta α (t - s))) *
          fellerTerm α k z x s)) := by
    refine tendsto_integral_filter_of_dominated_convergence dom ?_ ?_ hdom_int ?_
    · refine Filter.Eventually.of_forall fun x₀ ↦ ?_
      have hm1 : Measurable (fun z ↦ fellerRegularDensity α x₀ z (t - s) / x₀) :=
        (measurable_fellerRegularDensity_x α x₀ (t - s)).div_const x₀
      have hm2 : Measurable (fun z ↦ fellerTerm α k z x s) := by
        have hk0 : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
        have hfun : (fun z ↦ fellerTerm α k z x s) = fun z ↦
            (z * fellerMu α s) ^ k / (k ! : ℝ) * Real.exp (-z * fellerMu α s) *
              (x ^ (k - 1) * Real.exp (-x / fellerBeta α s) /
                (fellerBeta α s ^ k * ((k - 1)! : ℝ))) := by
          ext z; simp [fellerTerm_def, hk0, hx.le]
        rw [hfun]
        exact (((measurable_id.mul measurable_const).pow_const k).div_const _ |>.mul
          (Real.measurable_exp.comp (measurable_id.neg.mul measurable_const))).mul measurable_const
      exact (hm1.mul hm2).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT hδ] with x₀ hx₀
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz_pos : 0 < z := Set.mem_Ioi.mp hz
      have hnn1 : 0 ≤ fellerRegularDensity α x₀ z (t - s) / x₀ :=
        div_nonneg (fellerRegularDensity_nonneg α hx₀.1.le z hts) hx₀.1.le
      have hnn2 : 0 ≤ fellerTerm α k z x s := fellerTerm_nonneg α k hz_pos.le x hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn1 hnn2)]
      exact mul_le_mul_of_nonneg_right (hbound hx₀.1 hx₀.2 hz_pos) hnn2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact (fellerRegularDensity_div_x0_tendsto α (Set.mem_Ioi.mp hz) hts).mul_const _
  rw [integral_exp_mul_fellerTerm α hs hst hx hk] at hnum_tend
  have hden_lim := fellerRegularDensity_div_x0_tendsto α hx ht
  have hden_ne : fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t) ≠ 0 := by
    positivity
  have hquot := hnum_tend.div hden_lim hden_ne
  have hlim_eq :
      (fellerMu α t / fellerBeta α t) *
          ((x / fellerBeta α s - x / fellerBeta α t) ^ (k - 1) / ((k - 1)! : ℝ)) *
          Real.exp (-x / fellerBeta α s) /
        (fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t)) =
      ((x / fellerBeta |α| s - x / fellerBeta |α| t) ^ (k - 1) / ((k - 1)! : ℝ)) *
        Real.exp (-(x / fellerBeta |α| s - x / fellerBeta |α| t)) := by
    have hsub_abs : x / fellerBeta α s - x / fellerBeta α t =
        x / fellerBeta |α| s - x / fellerBeta |α| t := by
      have h := inv_fellerBeta_sub_abs α hs ht
      calc
        x / fellerBeta α s - x / fellerBeta α t
          = x * ((fellerBeta α s)⁻¹ - (fellerBeta α t)⁻¹) := by ring
        _ = x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹) := by rw [h]
        _ = x / fellerBeta |α| s - x / fellerBeta |α| t := by ring
    have hexp_div : Real.exp (-x / fellerBeta α s) / Real.exp (-x / fellerBeta α t) =
        Real.exp (-(x / fellerBeta |α| s - x / fellerBeta |α| t)) := by
      rw [← Real.exp_sub, ← hsub_abs]; congr 1; ring
    rw [hsub_abs, ← hexp_div]
    have hmb_ne : fellerMu α t / fellerBeta α t ≠ 0 := by positivity
    field_simp [hmb_ne, (Real.exp_pos _).ne']
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
  dsimp only [Pi.div_apply]
  have hpull : ∫ z in Set.Ioi (0 : ℝ), (fellerRegularDensity α x₀ z (t - s) / x₀) *
      fellerTerm α k z x s =
      (∫ z in Set.Ioi (0 : ℝ),
        fellerRegularDensity α x₀ z (t - s) * fellerTerm α k z x s) / x₀ := by
    simp_rw [div_mul_eq_mul_div, integral_div]
  rw [hpull, div_div_div_cancel_right₀ hx₀.ne']

/-- Conditioned on a single founder and current population $X(t) = x > 0$, the $x_0 \to 0^+$
limiting intermediate-time population density at time $t - s$ ($0 < s < t$) at state $z > 0$ is
symmetric in $\alpha \leftrightarrow -\alpha$ and equals
$$\frac{\mu(t - s; |\alpha|)}{\beta(t - s; |\alpha|)}
\frac{\beta(t; |\alpha|)}{\mu(t; |\alpha|)}
e^{-z / \beta(t - s; |\alpha|)} e^{x / \beta(t; |\alpha|)} f(z, x; s; |\alpha|).$$ -/
theorem tendsto_pastPopnDensity (α : ℝ) {s t z x : ℝ} (hs : 0 < s) (hst : s < t) (hz : 0 < z)
    (hx : 0 < x) :
    Tendsto
      (fun x₀ ↦ fellerRegularDensity α x₀ z (t - s) * fellerRegularDensity α z x s /
        fellerRegularDensity α x₀ x t)
      (𝓝[>] 0)
      (𝓝 ((fellerMu |α| (t - s) / fellerBeta |α| (t - s)) *
        (fellerBeta |α| t / fellerMu |α| t) *
        Real.exp (-z / fellerBeta |α| (t - s)) * Real.exp (x / fellerBeta |α| t) *
        fellerRegularDensity |α| z x s)) := by
  have ht : 0 < t := lt_trans hs hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hnum := (fellerRegularDensity_div_x0_tendsto α hz hts).mul_const
    (fellerRegularDensity α z x s)
  have hden := fellerRegularDensity_div_x0_tendsto α hx ht
  have hden_ne : fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t) ≠ 0 := by
    have := fellerMu_pos α ht
    have := fellerBeta_pos α ht
    positivity
  have hquot := hnum.div hden hden_ne
  have hsymm :
      (fellerMu α (t - s) / fellerBeta α (t - s) * Real.exp (-z / fellerBeta α (t - s))) *
          fellerRegularDensity α z x s /
        (fellerMu α t / fellerBeta α t * Real.exp (-x / fellerBeta α t)) =
      (fellerMu |α| (t - s) / fellerBeta |α| (t - s)) *
        (fellerBeta |α| t / fellerMu |α| t) *
        Real.exp (-z / fellerBeta |α| (t - s)) * Real.exp (x / fellerBeta |α| t) *
        fellerRegularDensity |α| z x s := by
    rw [fellerRegularDensity_eq_besselI α hz hx hs, fellerRegularDensity_eq_besselI |α| hz hx hs,
      fellerMu_div_fellerBeta_abs α hts, fellerMu_div_fellerBeta_abs α ht]
    have hmb_s := fellerMu_div_fellerBeta_abs α hs
    have hU_eq := fellerU_abs α hs hst
    have hsub_eq := inv_fellerBeta_sub_abs α hs ht
    have hsqrt1 : z * fellerMu α s / (x * fellerBeta α s) =
        z * fellerMu |α| s / (x * fellerBeta |α| s) := by
      have h1 : z * fellerMu α s / (x * fellerBeta α s) =
          (z / x) * (fellerMu α s / fellerBeta α s) := by ring
      have h2 : z * fellerMu |α| s / (x * fellerBeta |α| s) =
          (z / x) * (fellerMu |α| s / fellerBeta |α| s) := by ring
      rw [h1, h2, hmb_s]
    have hsqrt2 : x * z * fellerMu α s / fellerBeta α s =
        x * z * fellerMu |α| s / fellerBeta |α| s := by
      have h1 : x * z * fellerMu α s / fellerBeta α s =
          (x * z) * (fellerMu α s / fellerBeta α s) := by ring
      have h2 : x * z * fellerMu |α| s / fellerBeta |α| s =
          (x * z) * (fellerMu |α| s / fellerBeta |α| s) := by ring
      rw [h1, h2, hmb_s]
    rw [hsqrt1, hsqrt2]
    have hexp_eq :
        Real.exp (-z / fellerBeta α (t - s)) * Real.exp (-z * fellerMu α s - x / fellerBeta α s) /
          Real.exp (-x / fellerBeta α t) =
        Real.exp (-z / fellerBeta |α| (t - s)) * Real.exp (x / fellerBeta |α| t) *
          Real.exp (-z * fellerMu |α| s - x / fellerBeta |α| s) := by
      rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]; congr 1
      have hz_part : -z / fellerBeta α (t - s) + -z * fellerMu α s =
          -z / fellerBeta |α| (t - s) + -z * fellerMu |α| s := by
        have h1 : -z / fellerBeta α (t - s) + -z * fellerMu α s = -z * fellerU α t s := by
          rw [fellerU_def]; ring
        have h2 : -z / fellerBeta |α| (t - s) + -z * fellerMu |α| s = -z * fellerU |α| t s := by
          rw [fellerU_def]; ring
        rw [h1, h2, hU_eq]
      have hx_part : -x / fellerBeta α s - -x / fellerBeta α t =
          x / fellerBeta |α| t - x / fellerBeta |α| s := by
        have h1 : -x / fellerBeta α s - -x / fellerBeta α t =
            -x * ((fellerBeta α s)⁻¹ - (fellerBeta α t)⁻¹) := by ring
        have h2 : x / fellerBeta |α| t - x / fellerBeta |α| s =
            -x * ((fellerBeta |α| s)⁻¹ - (fellerBeta |α| t)⁻¹) := by ring
        rw [h1, h2, hsub_eq]
      have hrearr1 :
          -z / fellerBeta α (t - s) + (-z * fellerMu α s - x / fellerBeta α s) -
              -x / fellerBeta α t =
            (-z / fellerBeta α (t - s) + -z * fellerMu α s) +
              (-x / fellerBeta α s - -x / fellerBeta α t) := by ring
      have hrearr2 :
          -z / fellerBeta |α| (t - s) + x / fellerBeta |α| t +
              (-z * fellerMu |α| s - x / fellerBeta |α| s) =
            (-z / fellerBeta |α| (t - s) + -z * fellerMu |α| s) +
              (x / fellerBeta |α| t - x / fellerBeta |α| s) := by ring
      rw [hrearr1, hrearr2, hz_part, hx_part]
    have hμt_ne := fellerMu_ne_zero |α| ht
    have hβt_ne := fellerBeta_ne_zero |α| ht
    have hβts_ne := fellerBeta_ne_zero |α| hts
    calc
      fellerMu |α| (t - s) / fellerBeta |α| (t - s) * Real.exp (-z / fellerBeta α (t - s)) *
          (Real.exp (-z * fellerMu α s - x / fellerBeta α s) *
            Real.sqrt (z * fellerMu |α| s / (x * fellerBeta |α| s)) *
            Real.besselI 1 (2 * Real.sqrt (x * z * fellerMu |α| s / fellerBeta |α| s))) /
          (fellerMu |α| t / fellerBeta |α| t * Real.exp (-x / fellerBeta α t))
        = (fellerMu |α| (t - s) / fellerBeta |α| (t - s)) * (fellerBeta |α| t / fellerMu |α| t) *
            (Real.exp (-z / fellerBeta α (t - s)) *
              Real.exp (-z * fellerMu α s - x / fellerBeta α s) /
              Real.exp (-x / fellerBeta α t)) *
            Real.sqrt (z * fellerMu |α| s / (x * fellerBeta |α| s)) *
            Real.besselI 1 (2 * Real.sqrt (x * z * fellerMu |α| s / fellerBeta |α| s)) := by
          field_simp [hμt_ne, hβt_ne, hβts_ne, (Real.exp_pos _).ne']
      _ = _ := by rw [hexp_eq]; ring
  rw [hsymm] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₀ (hx₀ : 0 < x₀)
  dsimp only [Pi.div_apply]; field_simp [hx₀.ne']

/-- Intermediate convolution identity between `fellerRegularDensity` and the $l = 1$ component
`fellerTerm α 1`: for $0 < u < s$, $z > 0$, and $x > 0$,
$$\int_0^\infty f(z, \zeta; s - u)\,f_1(\zeta, x; u)\,d\zeta =
\frac{\mu(s; \alpha)}{\beta(s; \alpha)} z\,e^{-z\mu(s; \alpha)} e^{-x / \beta(u; \alpha)}.$$ -/
theorem integral_fellerRegularDensity_mul_fellerTerm_one (α : ℝ) {u s z x : ℝ} (hu : 0 < u)
    (hus : u < s) (hz : 0 < z) (hx : 0 < x) :
    ∫ ζ in Set.Ioi (0 : ℝ), fellerRegularDensity α z ζ (s - u) * fellerTerm α 1 ζ x u =
      (fellerMu α s / fellerBeta α s) * z * Real.exp (-z * fellerMu α s) *
        Real.exp (-x / fellerBeta α u) := by
  have hsu : 0 < s - u := sub_pos.mpr hus
  have hU := fellerU_pos α hu hus
  have hβsu := fellerBeta_pos α hsu
  have hμsu := fellerMu_pos α hsu
  have hβu := fellerBeta_pos α hu
  have hμu := fellerMu_pos α hu
  have hl_term : ∀ l : ℕ,
      ∫⁻ ζ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (fellerTerm α l z ζ (s - u) * fellerTerm α 1 ζ x u) =
        ENNReal.ofReal (if l = 0 then 0 else
          (fellerMu α u / fellerBeta α u) * (fellerU α s u ^ 2)⁻¹ *
            (fellerMu α (s - u) / fellerBeta α (s - u)) * z *
            Real.exp (-z * fellerMu α (s - u) - x / fellerBeta α u) *
            ((z * (fellerMu α (s - u) / fellerBeta α (s - u) / fellerU α s u)) ^ (l - 1) /
              ((l - 1)! : ℝ))) := by
    intro l
    cases l with
    | zero => simp
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hbase : IntegrableOn (fun ζ : ℝ ↦
          (((z * fellerMu α (s - u)) ^ (j + 1) / ((j + 1)! : ℝ) *
              Real.exp (-z * fellerMu α (s - u)) /
              (fellerBeta α (s - u) ^ (j + 1) * (j ! : ℝ))) *
            (fellerMu α u / fellerBeta α u * Real.exp (-x / fellerBeta α u))) *
            (ζ ^ (j + 1) * Real.exp (-(fellerU α s u * ζ)))) (Set.Ioi 0) :=
        (integrableOn_pow_mul_exp_neg_Ioi (j + 1) hU).const_mul _
      have heqOn : Set.EqOn
          (fun ζ ↦ (((z * fellerMu α (s - u)) ^ (j + 1) / ((j + 1)! : ℝ) *
              Real.exp (-z * fellerMu α (s - u)) /
              (fellerBeta α (s - u) ^ (j + 1) * (j ! : ℝ))) *
            (fellerMu α u / fellerBeta α u * Real.exp (-x / fellerBeta α u))) *
            (ζ ^ (j + 1) * Real.exp (-(fellerU α s u * ζ))))
          (fun ζ ↦ fellerTerm α (j + 1) z ζ (s - u) * fellerTerm α 1 ζ x u)
          (Set.Ioi 0) := by
        intro ζ hζ; dsimp only
        rw [fellerTerm_apply α (Nat.succ_le_succ (Nat.zero_le j)) z (Set.mem_Ioi.mp hζ).le (s - u),
          fellerTerm_apply α le_rfl ζ hx.le u]
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_one, Nat.factorial_one,
          Nat.cast_one, div_one, Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, mul_one]
        have hexp : Real.exp (-ζ / fellerBeta α (s - u)) * Real.exp (-ζ * fellerMu α u) =
            Real.exp (-(fellerU α s u * ζ)) := by
          rw [← Real.exp_add, fellerU_def]; congr 1; field_simp [hβsu.ne']; ring
        rw [← hexp, pow_succ]; ring
      have hint : IntegrableOn (fun ζ ↦ fellerTerm α (j + 1) z ζ (s - u) * fellerTerm α 1 ζ x u)
          (Set.Ioi 0) := hbase.congr_fun heqOn measurableSet_Ioi
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun ζ hζ ↦
          mul_nonneg (fellerTerm_nonneg α (j + 1) hz.le ζ hsu)
            (fellerTerm_nonneg α 1 (Set.mem_Ioi.mp hζ).le x hu)))]
      congr 1
      rw [setIntegral_congr_fun measurableSet_Ioi heqOn.symm, integral_const_mul,
        integral_pow_mul_exp_neg_Ioi (j + 1) hU]
      have hexp2 : Real.exp (-z * fellerMu α (s - u) - x / fellerBeta α u) =
          Real.exp (-z * fellerMu α (s - u)) * Real.exp (-x / fellerBeta α u) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp2, pow_succ, pow_succ, mul_pow, mul_pow, div_pow, div_pow,
        show j + 1 + 1 = j + 2 by omega, pow_add]
      have hj1 : ((j + 1)! : ℝ) ≠ 0 := by positivity
      have hj : (j ! : ℝ) ≠ 0 := by positivity
      have hβsu_p : fellerBeta α (s - u) ^ j ≠ 0 := by positivity
      have hU_p : fellerU α s u ^ j ≠ 0 := by positivity
      field_simp [hj1, hj, hβsu.ne', hβu.ne', hU.ne', hβsu_p, hU_p]
  have hm_t1 : Measurable (fun ζ ↦ fellerTerm α 1 ζ x u) := by
    have hfun : (fun ζ ↦ fellerTerm α 1 ζ x u) = fun ζ ↦
        (ζ * fellerMu α u) ^ 1 / (1 ! : ℝ) * Real.exp (-ζ * fellerMu α u) *
          (x ^ 0 * Real.exp (-x / fellerBeta α u) / (fellerBeta α u ^ 1 * (0 ! : ℝ))) := by
      ext ζ; simp [hx.le]
    rw [hfun]
    exact (((measurable_id.mul measurable_const).pow_const 1).div_const _ |>.mul
      (Real.measurable_exp.comp (measurable_id.neg.mul measurable_const))).mul measurable_const
  have hlint : ∫⁻ ζ in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (fellerRegularDensity α z ζ (s - u) * fellerTerm α 1 ζ x u) =
      ENNReal.ofReal ((fellerMu α s / fellerBeta α s) * z * Real.exp (-z * fellerMu α s) *
        Real.exp (-x / fellerBeta α u)) := by
    have hpt : ∀ ζ ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (fellerRegularDensity α z ζ (s - u) * fellerTerm α 1 ζ x u) =
        ∑' l : ℕ, ENNReal.ofReal (fellerTerm α l z ζ (s - u) * fellerTerm α 1 ζ x u) := by
      intro ζ hζ
      rw [fellerRegularDensity_def, ← tsum_mul_right]
      exact ENNReal.ofReal_tsum_of_nonneg
        (fun l ↦ mul_nonneg (fellerTerm_nonneg α l hz.le ζ hsu)
          (fellerTerm_nonneg α 1 (Set.mem_Ioi.mp hζ).le x hu))
        ((summable_fellerTerm α hz.le ζ hsu).mul_right _)
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      lintegral_tsum (f := fun l ζ ↦ ENNReal.ofReal
        (fellerTerm α l z ζ (s - u) * fellerTerm α 1 ζ x u))
        fun l ↦ (ENNReal.measurable_ofReal.comp
          ((measurable_fellerTerm_x α l z (s - u)).mul hm_t1)).aemeasurable]
    simp_rw [hl_term]
    let y : ℝ := z * (fellerMu α (s - u) / fellerBeta α (s - u) / fellerU α s u)
    have hsum : HasSum
        (fun l : ℕ ↦ if l = 0 then (0 : ℝ) else
          (fellerMu α u / fellerBeta α u) * (fellerU α s u ^ 2)⁻¹ *
            (fellerMu α (s - u) / fellerBeta α (s - u)) * z *
            Real.exp (-z * fellerMu α (s - u) - x / fellerBeta α u) *
            (y ^ (l - 1) / ((l - 1)! : ℝ)))
        ((fellerMu α s / fellerBeta α s) * z * Real.exp (-z * fellerMu α s) *
          Real.exp (-x / fellerBeta α u)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, sub_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      have hE : HasSum (fun j : ℕ ↦
          ((fellerMu α u / fellerBeta α u) * (fellerU α s u ^ 2)⁻¹ *
            (fellerMu α (s - u) / fellerBeta α (s - u)) * z *
            Real.exp (-z * fellerMu α (s - u) - x / fellerBeta α u)) * (y ^ j / (j ! : ℝ)))
          (((fellerMu α u / fellerBeta α u) * (fellerU α s u ^ 2)⁻¹ *
            (fellerMu α (s - u) / fellerBeta α (s - u)) * z *
            Real.exp (-z * fellerMu α (s - u) - x / fellerBeta α u)) * Real.exp y) := by
        have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y).mul_left
          ((fellerMu α u / fellerBeta α u) * (fellerU α s u ^ 2)⁻¹ *
            (fellerMu α (s - u) / fellerBeta α (s - u)) * z *
            Real.exp (-z * fellerMu α (s - u) - x / fellerBeta α u))
        simpa only [Real.exp_eq_exp_ℝ] using h
      have hId2 := fellerU_identity2 α hu hus
      have hId1 : fellerMu α (s - u) / fellerBeta α (s - u) / fellerU α s u =
          fellerMu α (s - u) - fellerMu α s := by
        rw [fellerU_symm α hu hus, fellerMu_div_fellerBeta_mul_fellerU α hsu (sub_lt_self s hu),
          inv_fellerBeta_sub_eq_fellerMu_sub α hsu (lt_trans hu hus)]
      have hval :
          (fellerMu α u / fellerBeta α u) * (fellerU α s u ^ 2)⁻¹ *
              (fellerMu α (s - u) / fellerBeta α (s - u)) * z *
              Real.exp (-z * fellerMu α (s - u) - x / fellerBeta α u) * Real.exp y =
          (fellerMu α s / fellerBeta α s) * z * Real.exp (-z * fellerMu α s) *
            Real.exp (-x / fellerBeta α u) := by
        rw [hId2]
        have hexp : Real.exp (-z * fellerMu α (s - u) - x / fellerBeta α u) * Real.exp y =
            Real.exp (-z * fellerMu α s) * Real.exp (-x / fellerBeta α u) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [y]; rw [hId1]; ring
        calc
          fellerMu α s / fellerBeta α s * z *
              Real.exp (-z * fellerMu α (s - u) - x / fellerBeta α u) * Real.exp y
            = fellerMu α s / fellerBeta α s * z *
                (Real.exp (-z * fellerMu α (s - u) - x / fellerBeta α u) * Real.exp y) := by ring
          _ = _ := by rw [hexp]; ring
      rwa [hval] at hE
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by split_ifs <;> positivity) hsum.summable,
      hsum.tsum_eq]
  rw [integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun ζ hζ ↦
      mul_nonneg (fellerRegularDensity_nonneg α hz.le ζ hsu)
        (fellerTerm_nonneg α 1 (Set.mem_Ioi.mp hζ).le x hu)))
    ((measurable_fellerRegularDensity_x α z (s - u)).mul hm_t1).aestronglyMeasurable,
    hlint, ENNReal.toReal_ofReal]
  have hμs := fellerMu_pos α (lt_trans hu hus)
  have hβs := fellerBeta_pos α (lt_trans hu hus)
  positivity

end Papers.arxiv_2504_19428
